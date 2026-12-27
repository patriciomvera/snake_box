import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211583) (lf 286725) (lf 286725)) (lf 106113677893785) (lf 1613893) (lf 6778806307)) (node (node (lf 918820095555379332) (lf 15436144742) (lf 918820095555379332) (lf 918820095555379332)) (lf 1450151) (lf 876635) (lf 4501501009324950700074)) (node (node (lf 46730922074117) (lf 123157382692916) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 14698569875) (lf 2023651)) (node (node (lf 120409073868947) (lf 13422420040) (lf 120409073868947) (lf 120409073868947)) (lf 549471593488007194) (lf 68725987057755) (lf 9445881518900173848766))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (lf 3422871587) (lf 125908377247941) (lf 486445941139456036)) (node (node (lf 1695903) (lf 123155503644696) (lf 1695903) (lf 1695903)) (lf 129204227498147) (lf 5436448781) (lf 15906726117)) (node (node (lf 117108525703317) (lf 15436529766) (lf 117108525703317) (lf 117108525703317)) (lf 12953460909) (lf 972894631594852500) (lf 2056315)) (node (node (lf 720662262378037388) (lf 15435874383) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956091) (lf 105181121531399715726917660) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3244383) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 8486466157489704943750) (lf 468430992672604198)) (node (node (lf 10805715081) (lf 117658213859356) (lf 10805715081) (lf 10805715081)) (lf 486415151055323172) (lf 909391) (lf 9298226494919463764140)) (node (node (lf 118208171548823) (lf 12885450816) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 9076770979996205891734) (lf 17114816699)) (node (node (lf 12819112095) (lf 125359358771296) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 123710025195679) (lf 3244303))) (node (node (node (lf 13490069641) (lf 10201653272) (lf 13490069641) (lf 13490069641)) (lf 125906229502117) (lf 119311039013063) (lf 128108608659657)) (node (node (lf 12013707411) (lf 117659287601196) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 14027399313) (lf 17248886993)) (node (node (lf 13745371906056) (lf 1597519) (lf 13745371906056) (lf 13745371906056)) (lf 16577454263) (lf 1008925627771322520) (lf 2089087)) (node (lf 53328528777241) (lf 35738289045536) (lf 53332622835744) (lf 3178789)))) (node (node (node (node (lf 1161964990027153412) (lf 3350935) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 123708011454621) (lf 55530236715013) (lf 15504023779)) (node (node (lf 647185) (lf 94568200896536) (lf 647185) (lf 647185)) (lf 1908901) (lf 1794253) (lf 16040943787)) (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622125) (lf 46734814781461) (lf 2056403)) (node (node (lf 1286173) (lf 125357748158536) (lf 1286173) (lf 1286173)) (lf 138001528610971) (lf 68725718605853) (lf 141304359002305))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (lf 11476967587) (lf 7822338331541218279556) (lf 130307497681093)) (node (node (lf 3288473613) (lf 139648178307096) (lf 3288473613) (lf 3288473613)) (lf 129205167022243) (lf 7315496973) (lf 130307900350637)) (node (node (lf 117108525670533) (lf 12482797626) (lf 117108525670533) (lf 117108525670533)) (lf 12953460881) (lf 52232641470487) (lf 8389615675)) (node (node (lf 86321998758028) (lf 17046683727) (lf 86321998758028) (lf 86321998758028)) (lf 69823216705567) (lf 69825498701915) (lf 3326211))) (node (node (node (lf 1368199) (lf 3178861) (lf 1368199) (lf 1368199)) (lf 12148056227) (lf 44535120453641) (lf 131407143297191)) (node (node (lf 14027202705) (lf 138548935098396) (lf 14027202705) (lf 14027202705)) (lf 97318390292621) (lf 1958095) (lf 13503516619794991923246)) (node (node (lf 118209782210711) (lf 13893107776) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 119311441764553) (lf 68727732019293)) (node (node (lf 14966579355) (lf 126459138850916) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 140202699612375) (lf 3178773))) (node (node (node (lf 24740957888517) (lf 1491079) (lf 24740957888517) (lf 24740957888517)) (lf 161631296610338) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 14161240211) (lf 138550008840236) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 5839167571) (lf 1071986469257216176)) (node (node (lf 10268893321) (lf 14362001475) (lf 10268893321) (lf 10268893321)) (lf 1581239) (lf 8255152219) (lf 69827176546366)) (node (lf 35736342700049) (lf 17248559295) (lf 141302345490593) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (lf 8265006124671624773784) (lf 97926681079912863791333380) (lf 15504007331)) (node (node (lf 1216014783430770704) (lf 105563317338136) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 32438613270563) (lf 1794243) (lf 68726792478821)) (node (node (lf 86321931657363) (lf 1597622) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 46734747664404) (lf 1728691)) (node (node (lf 3394345040695296950284) (lf 14227767375) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 1126004372998078634) (lf 68725987057741) (lf 17249050849))) (node (node (node (lf 4630814725) (lf 3277139) (lf 4630814725) (lf 4630814725)) (lf 8338730055520019054755) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 15906480325) (lf 15906676909)) (node (node (lf 7822230218758660702340) (lf 13893058618) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187603) (lf 47834259308566) (lf 8255266875)) (node (node (lf 6375612447) (lf 125358553464916) (lf 6375612447) (lf 6375612447)) (lf 106115691405487) (lf 69825498701855) (lf 3227913))) (node (node (node (lf 40133852274697) (lf 3211631) (lf 40133852274697) (lf 40133852274697)) (lf 125906229436579) (lf 57729796874249) (lf 9076843046387410583718)) (node (node (lf 1812111379) (lf 102266124582956) (lf 1812111379) (lf 1812111379)) (lf 130304007577741) (lf 12396576851988690042896) (lf 17114718439)) (node (node (lf 7896026205551489900678) (lf 125357211287616) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3557179428) (lf 119311441666201) (lf 68727664902236)) (node (node (lf 8191210140627843104918) (lf 139653412798566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371810785588751483038) (lf 9371954918371161129118) (lf 3277079))) (node (node (node (lf 95117487743109) (lf 1597575) (lf 95117487743109) (lf 95117487743109)) (lf 15503515811) (lf 8560262142083443753096) (lf 1908937)) (node (node (lf 29138736029715) (lf 105565196386356) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 5839151123) (lf 1007715)) (node (node (lf 10404369013426501148690) (lf 15301640259) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1482905) (lf 6376087579) (lf 141304358887647)) (node (lf 87046200935750735069642768) (lf 565315) (lf 1013431976446263456) (lf 3326251)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 2617548835) (lf 112713432342661) (lf 59930430971941)) (node (node (lf 1695889) (lf 10201194520) (lf 1695889) (lf 1695889)) (lf 10994736881380318601250) (lf 1679437) (lf 68726792429613)) (node (node (lf 117108525670547) (lf 14228570196) (lf 117108525670547) (lf 117108525670547)) (lf 12953460911) (lf 117112149942421) (lf 17114783927)) (node (node (lf 88521223397525) (lf 15033172047) (lf 88521223397525) (lf 88521223397525)) (lf 9224227823600260169882) (lf 51132995575837) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3244381) (lf 10000375941) (lf 10000375941)) (lf 55528894275619) (lf 12027736550504854511682) (lf 1062977070777794724)) (node (node (lf 2951695242168969035784) (lf 109961632350236) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 26941055082509) (lf 1695823) (lf 139104127590605)) (node (node (lf 1252017190694215698) (lf 125356808634426) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12282405043) (lf 122609976533143) (lf 16980599003)) (node (node (lf 6375596055) (lf 125358687682646) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 105785658228184424664121374) (lf 3244301))) (node (node (node (lf 110510650499205) (lf 3342703) (lf 110510650499205) (lf 110510650499205)) (lf 12148056197) (lf 468418346611163144) (lf 57731273498697)) (node (node (lf 3422740499) (lf 109962706092076) (lf 3422740499) (lf 3422740499)) (lf 8707655931444491223180) (lf 15101206733) (lf 140203773452463)) (node (node (lf 18143619768329) (lf 13422362691) (lf 18143619768329) (lf 18143619768329)) (lf 3557064724) (lf 123709622395033) (lf 140754468946156)) (node (lf 35736342749209) (lf 35738356162593) (lf 53332555735073) (lf 3277083))) (node (node (node (lf 95118293049477) (lf 14228185172) (lf 95118293049477) (lf 95118293049477)) (lf 127005875298467) (lf 745551) (lf 7315742763)) (node (node (lf 46732801122323) (lf 12080242740) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 14698586323) (lf 811059)) (node (node (lf 102814874558611) (lf 16912449603) (lf 102814874558611) (lf 102814874558611)) (lf 279255615845777434) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 123705863954589) (lf 1614019) (lf 1153045214162190496) (lf 3260721))))) (node (node (node (node (node (lf 548869) (lf 3244351) (lf 548869) (lf 548869)) (lf 123705863938201) (lf 55530505183301) (lf 7181492323)) (node (node (lf 918828891648401540) (lf 16912539772) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879637129) (lf 12175328519692063703106) (lf 16040960235)) (node (node (lf 46732801155093) (lf 125356405981236) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 8043744303020015894674) (lf 2023635)) (node (node (lf 837756402579759250) (lf 13893173320) (lf 837756402579759250) (lf 837756402579759250)) (lf 4501284809600976371738) (lf 53332555816989) (lf 9408965512754617893054))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (lf 3422904355) (lf 117111747289221) (lf 468429893160960036)) (node (node (lf 927837191354318982) (lf 125354526933016) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 6241755205) (lf 16980484331)) (node (node (lf 117108257235077) (lf 16912924796) (lf 117108257235077) (lf 117108257235077)) (lf 11879686289) (lf 117112082825364) (lf 8523849851)) (node (node (lf 720662262378037388) (lf 15436734566) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956079) (lf 105181121517887267174711324) (lf 3260675))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10773132750418740527108) (lf 1646665) (lf 495452590436827174)) (node (node (lf 14026940553) (lf 123155772080156) (lf 14026940553) (lf 14026940553)) (lf 486415151055323148) (lf 1712335) (lf 1957999)) (node (node (lf 118209782161559) (lf 13087801408) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 9076798002144061472918) (lf 16846250171)) (node (node (lf 14966595743) (lf 126458870415456) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 140202833862871) (lf 3260687))) (node (node (node (lf 13490135177) (lf 10470088732) (lf 13490135177) (lf 13490135177)) (lf 125905692565637) (lf 114912455614601) (lf 15638257893)) (node (node (lf 14161191059) (lf 123156845821996) (lf 14161191059) (lf 14161191059)) (lf 3288719403) (lf 15101206673) (lf 17248886961)) (node (node (lf 17593863946248) (lf 1695939) (lf 17593863946248) (lf 17593863946248)) (lf 9076653868811560468630) (lf 1794139) (lf 69827243663423)) (node (lf 35736342732817) (lf 35738289045536) (lf 53332488618016) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 55531042086981) (lf 15772459235)) (node (node (lf 385055) (lf 98966247473176) (lf 385055) (lf 385055)) (lf 1908873) (lf 1925325) (lf 15772442795)) (node (node (lf 46732801122309) (lf 12483739706) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605713) (lf 51132995510293) (lf 2056371)) (node (node (lf 18143888236565) (lf 126457259802696) (lf 18143888236565) (lf 18143888236565)) (lf 102816351084699) (lf 53332555767885) (lf 17249067233))) (node (node (node (lf 4630618117) (lf 3162451) (lf 4630618117) (lf 4630618117)) (lf 11476983971) (lf 8412634141899923931268) (lf 125909316706469)) (node (node (lf 5435957261) (lf 94568469331996) (lf 5435957261) (lf 5435957261)) (lf 837765199746654370) (lf 14027432133) (lf 139104127639725)) (node (node (lf 117110136348821) (lf 13087752250) (lf 117110136348821) (lf 117110136348821)) (lf 1466419) (lf 52232641372183) (lf 8523833451)) (node (node (lf 87971467526284) (lf 17047347326) (lf 87971467526284) (lf 87971467526284)) (lf 11732417495893935505438) (lf 53332690034719) (lf 3350935))) (node (node (node (lf 1630343) (lf 3244397) (lf 1630343) (lf 1630343)) (lf 15369281699) (lf 57729259986953) (lf 9076870068535266394310)) (node (node (lf 7674638256168252833928) (lf 139648446742556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 95119232770189) (lf 1712209) (lf 13503584176538449985582)) (node (node (lf 6715326495144419672198) (lf 116561118134336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 6863008549520194945170) (lf 119311441764505) (lf 68727664902236)) (node (node (lf 12819095703) (lf 138553766936676) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 140202699612319) (lf 3227925))) (node (node (node (lf 9887797112474236461060) (lf 12483354682) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 161635054764071) (lf 8560226109437932765320) (lf 15638241481)) (node (node (lf 7748434236364146507923) (lf 139649520484396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243499) (lf 6107603027) (lf 1153052362329948336)) (node (node (lf 14563942553) (lf 14362894422) (lf 14563942553) (lf 14563942553)) (lf 12953510041) (lf 6241869851) (lf 69827176415294)) (node (lf 53328528744465) (lf 17248559265) (lf 123709622460577) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (lf 8265006124671624741008) (lf 97926681115943859833552900) (lf 15772442787)) (node (node (lf 1187975) (lf 10201096216) (lf 1187975) (lf 1187975)) (lf 58826892337187) (lf 1925315) (lf 59930565189677)) (node (node (lf 99516071190675) (lf 13423263816) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783085) (lf 50583239688212) (lf 1126035161941164210)) (node (node (lf 414348759850500116) (lf 14228774996) (lf 414348759850500116) (lf 414348759850500116)) (lf 1126004372998078618) (lf 53332555702301) (lf 17249050817))) (node (node (node (lf 9463472261) (lf 3293523) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 56630687899719) (lf 8707908163813707907236)) (node (node (lf 3288604689) (lf 105563585773596) (lf 3288604689) (lf 3288604689)) (lf 26941055131685) (lf 13758931085) (lf 16980484301)) (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 51682885550102) (lf 8255135803)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 106115691405471) (lf 69825364451415) (lf 3293449))) (node (node (node (lf 1188963496839159812) (lf 3244399) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 12148121765) (lf 468418346611163204) (lf 9076870068535266164902)) (node (node (lf 3422724115) (lf 105564659515436) (lf 3422724115) (lf 3422724115)) (lf 130303739076749) (lf 12396644407632502292496) (lf 16040911023)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 3557179412) (lf 123709622493385) (lf 8389492828)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 9371810785588483047582) (lf 9371954918370892693662) (lf 3326231))) (node (node (node (lf 95118293082253) (lf 13422878792) (lf 95118293082253) (lf 95118293082253)) (lf 12282355879) (lf 647245) (lf 1925227)) (node (node (lf 46730922074131) (lf 12080144436) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 6107586579) (lf 1007699)) (node (node (lf 87421711769747) (lf 15302418532) (lf 87421711769747) (lf 87421711769747)) (lf 1581209) (lf 14967070931) (lf 140204578824415)) (node (lf 87046201075363972919820304) (lf 581699) (lf 1153045214564909216) (lf 3178801)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 2885984291) (lf 125908377215173) (lf 57731139018789)) (node (node (lf 1302663) (lf 13892780056) (lf 1302663) (lf 1302663)) (lf 96218878664867) (lf 5436448837) (lf 59930162339885)) (node (node (lf 117110136283283) (lf 14362787926) (lf 117110136283283) (lf 117110136283283)) (lf 11879686289) (lf 119311307415701) (lf 16577781975)) (node (node (lf 88521223397517) (lf 15034081376) (lf 88521223397517) (lf 88521223397517)) (lf 1564735) (lf 68725718556701) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 29140078338053) (lf 127008023060679) (lf 1892455)) (node (node (lf 9731940489) (lf 10469629980) (lf 9731940489) (lf 9731940489)) (lf 59926672416805) (lf 663631) (lf 139104127590573)) (node (node (lf 1252047977422446610) (lf 126456320278586) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12550840499) (lf 9076798002144061571270) (lf 16980598971)) (node (node (lf 6375858207) (lf 126458199326806) (lf 6375858207) (lf 6375858207)) (lf 140200686117047) (lf 105785658223678075989245982) (lf 3326221))) (node (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (lf 15369412773) (lf 468418346611146760) (lf 7047274569)) (node (node (lf 5570224147) (lf 11543371820) (lf 5570224147) (lf 5570224147)) (lf 1062946280693907596) (lf 14027432081) (lf 9372022478413690945710)) (node (node (lf 18143619751945) (lf 13423370312) (lf 18143619751945) (lf 18143619751945)) (lf 12148170901) (lf 1008925627905638552) (lf 17181942010)) (node (lf 53330676293663) (lf 35738289045536) (lf 53332622934096) (lf 3326235))) (node (node (node (lf 112710479093893) (lf 14362402902) (lf 112710479093893) (lf 112710479093893)) (lf 127005875364007) (lf 876623) (lf 7449960547)) (node (node (lf 29139004497941) (lf 13893009460) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 14295916691) (lf 679987)) (node (node (lf 120407060603027) (lf 16913031292) (lf 120407060603027) (lf 120407060603027)) (lf 549473243359494186) (lf 16846119067) (lf 9445881521099734106302)) (node (lf 123705863954585) (lf 1630403) (lf 1859683) (lf 3309873))))) (node (node (node (node (node (lf 286739) (lf 3277119) (lf 286739) (lf 286739)) (lf 106113677893777) (lf 55531042054213) (lf 6913024035)) (node (node (lf 918828892453707908) (lf 17046757502) (lf 918828892453707908) (lf 918828892453707908)) (lf 1368201) (lf 1695949) (lf 15906726059)) (node (node (lf 29139004465157) (lf 126455917625396) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715651750) (lf 1744981) (lf 2023603)) (node (node (lf 981871590655615122) (lf 116561655005256) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 68725718605909) (lf 17249067261))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (lf 3615787041520735256611) (lf 125907840311429) (lf 486444291670442020)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 7315497029) (lf 15906726061)) (node (node (lf 117110136316053) (lf 17047142526) (lf 117110136316053) (lf 117110136316053)) (lf 1581233) (lf 118761551593620) (lf 8389615723)) (node (node (lf 87971467575444) (lf 16912449615) (lf 87971467575444) (lf 87971467575444)) (lf 69823350956063) (lf 1826911) (lf 3285391))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (lf 10773348923200854310916) (lf 44535120453701) (lf 131407143526599)) (node (node (lf 11879587985) (lf 125354795368476) (lf 11879587985) (lf 11879587985)) (lf 486413501586505740) (lf 1695943) (lf 69826438324327)) (node (node (lf 100615985488019) (lf 109964048269376) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 9076798001593970114710) (lf 16846119099)) (node (node (lf 10671579287) (lf 138553498501216) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 123710025162911) (lf 3293455))) (node (node (node (lf 7379382255801213173892) (lf 11543830572) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125906229436549) (lf 119311039013061) (lf 15638257865)) (node (node (lf 10403111059) (lf 125355869110316) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 8265082710607389065360) (lf 1153052362330144976)) (node (node (lf 17593863929864) (lf 14227767363) (lf 17593863929864) (lf 17593863929864)) (lf 1499317) (lf 6376104027) (lf 69826438225983)) (node (lf 53328528777233) (lf 4362469408) (lf 123710025179297) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (lf 123708011454609) (lf 55531042021381) (lf 15369789603)) (node (node (lf 647199) (lf 12215058456) (lf 647199) (lf 647199)) (lf 1044931881714614408) (lf 1794255) (lf 9224444023324234498218)) (node (node (lf 83418980732527781374738436) (lf 12886392896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1369121227842879504) (lf 50583239802948) (lf 1859795)) (node (node (lf 51129505521685) (lf 138551887888456) (lf 51129505521685) (lf 51129505521685)) (lf 138001260044443) (lf 68725987057749) (lf 17249067201))) (node (node (node (lf 2483200005) (lf 3195219) (lf 2483200005) (lf 2483200005)) (lf 12013854883) (lf 8412670170696942895236) (lf 130307497435301)) (node (node (lf 2214731785) (lf 98966515908636) (lf 2214731785) (lf 2214731785)) (lf 1053937981860438178) (lf 15906513101) (lf 16980484325)) (node (node (lf 117110136283269) (lf 109963645616186) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 51682885648454) (lf 8523833435)) (node (node (lf 2214846491) (lf 117661971955796) (lf 2214846491) (lf 2214846491)) (lf 11732696719070832476190) (lf 69825498701911) (lf 3178761))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (lf 99517413499043) (lf 44535120437257) (lf 9076870068535266394278)) (node (node (lf 1204243) (lf 98967589650476) (lf 1204243) (lf 1204243)) (lf 130303739125925) (lf 53331750395977) (lf 16040943847)) (node (node (lf 7895918115861830975622) (lf 117660629778496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 123709622509769) (lf 8389607532)) (node (node (lf 14966579351) (lf 139653278580836) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 140202699579551) (lf 3211543))) (node (node (node (lf 9887797121270329483268) (lf 12886007872) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419427) (lf 8560262138234951729288) (lf 1908965)) (node (node (lf 1220629) (lf 12215287860) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 5704933395) (lf 1153052362061512880)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 1499289) (lf 6376087635) (lf 69826371108926)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 141302345441441) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1335431) (lf 1335431)) (lf 8265006124671490523280) (lf 117111747322053) (lf 1876069)) (node (node (lf 1302673) (lf 13087473688) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 1925339) (lf 68726792478765)) (node (node (lf 117108257235091) (lf 1491023) (lf 117108257235091) (lf 117108257235091)) (lf 12953460911) (lf 119311307530437) (lf 17114783975)) (node (node (lf 414348759850500108) (lf 14362001487) (lf 414348759850500108) (lf 414348759850500108)) (lf 1126004372998013082) (lf 68725987057693) (lf 17248821441))) (node (node (node (lf 10000343173) (lf 3178845) (lf 10000343173) (lf 10000343173)) (lf 29140078338083) (lf 12027664488512367419458) (lf 1044961022799544484)) (node (node (lf 5436088337) (lf 10469531676) (lf 5436088337) (lf 5436088337)) (lf 59926672416811) (lf 15906480269) (lf 16980484269)) (node (node (lf 47830433718291) (lf 117660227125306) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 122610110881991) (lf 17114833147)) (node (node (lf 4228112411) (lf 138552693194836) (lf 4228112411) (lf 4228112411)) (lf 140200686117051) (lf 69825364418591) (lf 3326217))) (node (node (node (lf 1188989885118226436) (lf 3285391) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 11611185285) (lf 360328107062231048) (lf 1908841)) (node (node (lf 5570207763) (lf 11543273516) (lf 5570207763) (lf 5570207763)) (lf 792728653582860428) (lf 14027432137) (lf 17114718383)) (node (node (lf 18143619768341) (lf 138551351017536) (lf 18143619768341) (lf 18143619768341)) (lf 29140413874196) (lf 123709622493337) (lf 141304224768237)) (node (lf 18144022470681) (lf 9371806279240076607646) (lf 1843297) (lf 3195163))) (node (node (node (lf 112710479126669) (lf 1105999) (lf 112710479126669) (lf 112710479126669)) (lf 15503581351) (lf 630851) (lf 7449976939)) (node (node (lf 29139004465171) (lf 13087703092) (lf 29139004465171) (lf 29139004465171)) (lf 12819243183) (lf 102157552558725185994768402) (lf 1007667)) (node (node (lf 102815008792731) (lf 15435874371) (lf 102815008792731) (lf 102815008792731)) (lf 105565331554456) (lf 16846151899) (lf 140204578824383)) (node (lf 88521357631641) (lf 680003) (lf 1153045214564843680) (lf 3211569)))) (node (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (lf 6644080675) (lf 117111478853765) (lf 59930162274341)) (node (node (lf 1433735) (lf 116558433779736) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 6241787981) (lf 68726792233005)) (node (node (lf 86321931657349) (lf 15033876576) (lf 86321931657349) (lf 86321931657349)) (lf 1450157) (lf 118761551708356) (lf 16577781943)) (node (node (lf 86322065875085) (lf 15301640271) (lf 86322065875085) (lf 86322065875085)) (lf 35738356244527) (lf 68725718491165) (lf 3195139))) (node (node (node (lf 11074183301) (lf 3342685) (lf 11074183301) (lf 11074183301)) (lf 55528894341157) (lf 7896134315035445444742) (lf 495453140528414790)) (node (node (lf 10805715085) (lf 13892812828) (lf 10805715085) (lf 10805715085)) (lf 59926403915789) (lf 647239) (lf 130307497500845)) (node (node (lf 87421443301523) (lf 138550948364346) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 8191327264458147414166) (lf 17114816747)) (node (node (lf 10805829787) (lf 138552827412566) (lf 10805829787) (lf 10805829787)) (lf 140200686117039) (lf 123710025195735) (lf 3162383))) (node (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (lf 15369281669) (lf 114912455614661) (lf 7047258185)) (node (node (lf 10134659219) (lf 13892943916) (lf 10134659219) (lf 10134659219)) (lf 1062944631225090188) (lf 15101206729) (lf 17248936173)) (node (node (lf 144128933447761928) (lf 647235) (lf 144128933447761928) (lf 144128933447761928)) (lf 12148056213) (lf 977398781112287384) (lf 16980590828)) (node (lf 18143888220177) (lf 4362584112) (lf 53332622934048) (lf 3178785))) (node (node (node (lf 112711552835717) (lf 15033491552) (lf 112711552835717) (lf 112711552835717)) (lf 8486322024707295297670) (lf 745539) (lf 8255299691)) (node (node (lf 46731190542357) (lf 116560312827956) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 14698602707) (lf 67076786634802)) (node (node (lf 120409073885339) (lf 17046683715) (lf 120409073885339) (lf 120409073885339)) (lf 549473243359494170) (lf 1126021967331868826) (lf 9445881521099733975230)) (node (lf 123708011454623) (lf 1728707) (lf 6913040483) (lf 3326257))))) (node (node (node (node (node (lf 548899) (lf 3326271) (lf 548899) (lf 548899)) (lf 123705863938193) (lf 46734143692805) (lf 7181459491)) (node (node (lf 253969) (lf 85772107743256) (lf 253969) (lf 253969)) (lf 1908903) (lf 1679555) (lf 16846282987)) (node (node (lf 46731190509573) (lf 138550545711156) (lf 46731190509573) (lf 46731190509573)) (lf 1450033) (lf 51132995624981) (lf 2056419)) (node (node (lf 981886983952621714) (lf 117661166649416) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 51133398294557) (lf 141304359002337))) (node (node (node (lf 4630585349) (lf 3293521) (lf 4630585349) (lf 4630585349)) (lf 11208532131) (lf 125908377182341) (lf 486445941139210276)) (node (node (lf 2214731789) (lf 138548666662936) (lf 2214731789) (lf 2214731789)) (lf 129205167055019) (lf 7315628109) (lf 139104127639781)) (node (node (lf 99516339626117) (lf 105565599039546) (lf 99516339626117) (lf 99516339626117)) (lf 1450129) (lf 1761367) (lf 8389615707)) (node (node (lf 87971467575436) (lf 16913129596) (lf 87971467575436) (lf 87971467575436)) (lf 69823216705583) (lf 53332690034775) (lf 3293443))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (lf 11611185315) (lf 40136939708425) (lf 135805726941383)) (node (node (lf 14027071633) (lf 126454307012636) (lf 14027071633) (lf 14027071633)) (lf 486415151055273996) (lf 1827023) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 12885549120) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 123709622509781) (lf 2072701)) (node (node (lf 12819095707) (lf 139653010145376) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 140202833862815) (lf 3326223))) (node (node (node (lf 24740957921293) (lf 12080701492) (lf 24740957921293) (lf 24740957921293)) (lf 1368103) (lf 128107668906181) (lf 1908967)) (node (node (lf 12013756563) (lf 126455380754476) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 1728595) (lf 1153052362330144944)) (node (node (lf 88520954929301) (lf 14228676692) (lf 88520954929301) (lf 88520954929301)) (lf 12282405017) (lf 6241869907) (lf 69827176546398)) (node (lf 53330676293661) (lf 12953575585) (lf 123710025113761) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (lf 7084274890716363292816) (lf 97926090784102505085681668) (lf 15772475619)) (node (node (lf 647215) (lf 102264782405656) (lf 647215) (lf 647215)) (lf 1400875) (lf 1925327) (lf 1941613)) (node (node (lf 83418980840616371454885892) (lf 1491011) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11215908654132681342992) (lf 50583239802900) (lf 1859763)) (node (node (lf 144131132739452940) (lf 139651399532616) (lf 144131132739452940) (lf 144131132739452940)) (lf 855786745484361882) (lf 53332555767837) (lf 141304358772929))) (node (node (node (lf 4630683653) (lf 3227987) (lf 4630683653) (lf 4630683653)) (lf 15235113123) (lf 8412670172895966150788) (lf 1062977070778040516)) (node (node (lf 3288473609) (lf 12215091228) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 14027432077) (lf 15906676941)) (node (node (lf 6641530511650192507012) (lf 12482895930) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 51682885648406) (lf 8523833403)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (lf 106115691405495) (lf 53332690001951) (lf 3211529))) (node (node (node (lf 40133852209157) (lf 3162479) (lf 40133852209157) (lf 40133852209157)) (lf 125905692565667) (lf 57729259970569) (lf 8781695141208057757862)) (node (node (lf 1543675923) (lf 12215222316) (lf 1543675923) (lf 1543675923)) (lf 130303739125901) (lf 53331750363153) (lf 17114718443)) (node (node (lf 7896026202252887867526) (lf 123158187999296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 29140480991253) (lf 123709622509721) (lf 8389607516)) (node (node (lf 14966841503) (lf 138553901154406) (lf 14966841503) (lf 14966841503)) (lf 7084410014100092207262) (lf 8265145767599913156766) (lf 3227927))) (node (node (node (lf 86321394720901) (lf 1105987) (lf 86321394720901) (lf 86321394720901)) (lf 12282290339) (lf 8560262142083443769480) (lf 15638241481)) (node (node (lf 15944596496403) (lf 102266661453876) (lf 15944596496403) (lf 15944596496403)) (lf 4228243495) (lf 6107619411) (lf 1153051262549885104)) (node (node (lf 10404368998033204142098) (lf 15033983072) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1581237) (lf 8255168603) (lf 141304358985967)) (node (lf 53330676293649) (lf 1597507) (lf 1153045214564909264) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (lf 1335331) (lf 125907840344261) (lf 59930162520101)) (node (node (lf 1433745) (lf 109961363914776) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 1053962173398220994) (lf 68726792429645)) (node (node (lf 99516339626131) (lf 1695926) (lf 99516339626131) (lf 99516339626131)) (lf 1450159) (lf 119311307530389) (lf 17114783959)) (node (node (lf 414348759850450956) (lf 14362992726) (lf 414348759850450956) (lf 414348759850450956)) (lf 1126002723126591642) (lf 68725718556749) (lf 1157564759124213952))) (node (node (node (lf 13221568645) (lf 3195229) (lf 13221568645) (lf 13221568645)) (lf 55528357404707) (lf 12027736546106405347394) (lf 1062975421309026468)) (node (node (lf 5436219409) (lf 13087506460) (lf 5436219409) (lf 5436219409)) (lf 59926403964965) (lf 1062963875027648652) (lf 15906480301)) (node (node (lf 47830836387863) (lf 123157785346106) (lf 47830836387863) (lf 47830836387863)) (lf 11289668610479358230546) (lf 122610110881943) (lf 16980599019)) (node (node (lf 4228112407) (lf 139652204838996) (lf 4228112407) (lf 4228112407)) (lf 106115691372719) (lf 105784551419033653416149022) (lf 3178765))) (node (node (node (lf 9731907717) (lf 3309935) (lf 9731907717) (lf 9731907717)) (lf 15369347237) (lf 468414498119122952) (lf 7047274597)) (node (node (lf 1812127763) (lf 13087637548) (lf 1812127763) (lf 1812127763)) (lf 1062946280693907620) (lf 114912724066449) (lf 140203773485287)) (node (node (lf 13745439023113) (lf 139650862661696) (lf 13745439023113) (lf 13745439023113)) (lf 29140413874196) (lf 119311307448473) (lf 140754468946156)) (node (lf 35736342749213) (lf 1581121) (lf 53332690051105) (lf 3244315))) (node (node (node (lf 112711552868493) (lf 1695879) (lf 112711552868493) (lf 112711552868493)) (lf 15503646887) (lf 745549) (lf 7315742819)) (node (node (lf 46731190509587) (lf 109963242962996) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 14430150867) (lf 811091)) (node (node (lf 120407194837147) (lf 15436636262) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 14967070875) (lf 140204578693311)) (node (lf 106113677910173) (lf 811075) (lf 9445746397715736690848) (lf 3244337)))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (lf 2886000675) (lf 125907571875973) (lf 486445941139456068)) (node (node (lf 1433759) (lf 117657945423896) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 7315529805) (lf 13429720636300764741676)) (node (node (lf 99516339658901) (lf 15302312036) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 118761551708308) (lf 16577650871)) (node (node (lf 88521223348365) (lf 15302516836) (lf 88521223348365) (lf 88521223348365)) (lf 35738356244511) (lf 105180088500219139439820828) (lf 3227907))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (lf 55528357404677) (lf 8486430125394151096454) (lf 495453140528414758)) (node (node (lf 14026940557) (lf 116558702215196) (lf 14026940557) (lf 14026940557)) (lf 216197523944275980) (lf 778319) (lf 139104127393965)) (node (node (lf 118207768879251) (lf 139650460008506) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 9076798002144061571222) (lf 17114816731)) (node (node (lf 10805829783) (lf 139652339056726) (lf 10805829783) (lf 10805829783)) (lf 140200686117023) (lf 140202833862875) (lf 3211535))) (node (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (lf 99517413499013) (lf 119310502125765) (lf 15638257893)) (node (node (lf 10403094675) (lf 116559775957036) (lf 10403094675) (lf 10403094675)) (lf 1062946280693858444) (lf 123709085524113) (lf 16040960209)) (node (node (lf 17593863946260) (lf 1695811) (lf 17593863946260) (lf 17593863946260)) (lf 99517749035156) (lf 1008925627905540248) (lf 17181941996)) (node (lf 35736342732825) (lf 4362584096) (lf 436900847076114464) (lf 3277089))) (node (node (node (lf 112711552966797) (lf 15301927012) (lf 112711552966797) (lf 112711552966797)) (lf 1368229) (lf 876611) (lf 7449960491)) (node (node (lf 29138736029701) (lf 117659824472116) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 14430134419) (lf 2056439)) (node (node (lf 120409073901723) (lf 17047249022) (lf 120409073901723) (lf 120409073901723)) (lf 549473243359428634) (lf 53332555817045) (lf 9445881521099197104318)) (node (lf 88521223381137) (lf 1859779) (lf 7181475939) (lf 3309875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17724eac41b0a39 0x724ebc5830b4e 0x7e405144938926 0xe1c16d49d9840e) (w 0x1ef442e87f293b7 0x2cc4eec091061a 0x278618e86e693bf 0xa324f1c7290e99)) (q (w 0x1eac3d449e58186 0xc9c37647a98012 0xc1c1ee49e789c6 0x27ae347874c93d3) (w 0x120c3cf885b1039 0x25c1e749ed8012 0x13f42a249ef812a 0x27ce196835093e3))) (q (q (w 0x243cfc7a10f3d 0x1e7442f87be8f43 0xf7a4fac0090122 0x1cc16f49f783ce) (w 0x17d24fdc32713f3 0x7b41ef49fd89c6 0xb6c11482ae93ff 0xcb41a94a0185be)) (q (w 0x1ac413086309407 0x281e3478750940b 0xa32504c32107d9 0x8ac13e4a0b84ce) (w 0x283e11e8350941b 0x1772508c23306a1 0x1eac3e34a138b2a 0x4ac1af47ab8122)))) (q (q (q (w 0x1ef442e87ac8f8f 0x143a50ac09100aa 0x28662748a178b36 0x244a50dc20b0145) (w 0x166c3a74a1d86da 0x45427d851e943f 0x288e27b853a9443 0x72512c4f70a7d)) (q (w 0xf92513c25104ca 0x16b42ee4a2983be 0x1824331864c9457 0x28be3368630945b) (w 0x1772518c73b0e25 0x1502519c58f03ce 0x1cd43ac4a3589ee 0x1c3428a8634946f))) (q (q (w 0x1efc42f881a9473 0x61251dc0910906 0xc943764a3d8392 0x24ac435801c947f) (w 0x290627d80ea9257 0x28a521c1150039 0x1472522c8791326 0x195c3114a478e1a)) (q (w 0x13742374a498bfa 0x259e4b3801c9497 0x29361b8837311e1 0x1fb2527c70b0eb9) (w 0x163c28947ed90be 0x95c337828c94a3 0x295635d875894a7 0x295e18e832511a5))))) (q (q (q (q (w 0x1f343eac85f0fa9 0x296e21d865094b3 0x144252ec7170a7d 0x290c2904a5f89d2) (w 0x147a521c70d0c1a 0x1ad43ac4a6189f2 0xc5618a80a294c7 0x299617a81c10145)) (q (w 0x11b21d9c3b30145 0x299e00e83f907f6 0x29a61dd87190ef5 0xa32535c73b0725) (w 0x106c31a426d84da 0x29be37f839294db 0x1d32538c7290e9d 0x29d63918a738d32))) (q (q (w 0x29de21d871b0a81 0x205253cc7410731 0x1b443bd481590aa 0x29f6012835894f7) (w 0x1bba53fc4b10ead 0x18c2540c31d0d6a 0x1aec3184a838d5a 0x2a1e126835e950b)) (q (w 0x28a544c6090c5d 0xd1c00e4a8b85f6 0xa7c16b4a8d8692 0xef41df80a2951f) (w 0x13742ac85f89523 0x1ce424b4a938406 0x147a54bc737152b 0x19e414c4a998e1a)))) (q (q (q (w 0x28a14cc2bf058e 0x70454542c78622 0x6f4545c393072e 0x2a762d6876a9537) (w 0x274a1d9c3b10765 0x125a54fc73b0e82 0x13dc28f4aa182fa 0xe5a552c1211547)) (q (w 0x2bc1f24aa7853e 0x2aae2c685129553 0x28a556c7090a7d 0x1c5c3be4aaf82ea) (w 0x2ace3c38ab18b86 0x28a55ac02306b1 0x69a55bc3c70792 0xf041c84ab9859e))) (q (q (w 0x2af612d835e9577 0x18c255fc81b0905 0x4642914ac18c1a 0x2b1620d862e9587) (w 0x2aea557c29d155d 0xf0c1c94abb853a 0x2aec0518ac782ea 0x2b2e37a874e9593)) (q (w 0x253a566c6c50ecd 0x1bb2567c2010406 0x26ba568c6d5062e 0x1bd43b54ad38f22) (w 0x2b5e397837a95ab 0xdb401980bb00c9 0x1bec2884033851a 0x2b6e0818ad986a6)))))) (q (q (q (q (q (w 0x2b7622b80b108a5 0x174256fc4e90a5d 0x187a570c1c90aee 0x9a2571c6750cf6) (w 0x25410a4ae58432 0x1acc54a42118422 0x1d7c3ad82158d46 0x2b9e391874c952b)) (q (w 0x2ba61c985770f05 0x1882575c85f0f39 0x10ec2a04aed8bfa 0x20642414aef8286) (w 0xbdc051479b8f36 0x13840514af1818a 0xc56194831495e7 0x29ea57ac6710ddd))) (q (q (w 0x1c1c3bd4a7b8e6a 0x1b4413b864c95ef 0x17420e846c95f3 0x2bf6091852095f7) (w 0x2bfe350860b0c5d 0x18c2580c3170145 0x13e428e4b038496 0x16f427e853a960b)) (q (w 0x1b34307864a960f 0x2c2e0a0853e9613 0x2c3612e84270c69 0x182420d86610c69) (w 0x2c4627c8522961f 0x1f22589c4210a39 0x24086879910ba 0x2c5606280a28f93)))) (q (q (q (w 0x21544024b178386 0x2441d68b198f86 0x2c7608183589637 0x188458fc6f10e99) (w 0x10ec33086509643 0x286a591c6090e36 0x198c5814a1b83f6 0x1bc43104b038c12)) (q (w 0x1c1c3ab4b258ea2 0xbe411582ae964f 0x10542a4851c9653 0x1fc16f4b2b8e12) (w 0x2cbe1338640965b 0x1e9624187a5103d 0x1e444e3481f9076 0x2cce21086369663))) (q (q (w 0xf9259ac3250ddd 0x26ac10a4b3783a6 0x273210ac73512fe 0xd44119823d145e) (w 0xe0259cc8eb0e0e 0x6a416e816d051e 0x4245014b3b80fe 0x232c39d8735127e)) (q (w 0x187a59ec7351212 0x1a3c35c89cd080a 0x1cd44bf89ab152e 0x2d063c98a94967f) (w 0x6aa5a1c1030a21 0x198c3184b4580fe 0x23ac11e89cd168f 0x8cc07682151676))))) (q (q (q (q (w 0x1c8438389f306a6 0x25fc4d5832d152e 0x242439d8735127e 0x273210ac735167a) (w 0x2a5c35c8b3f0bfa 0x2cfe39a897f1356 0x8cc0768b3b1671 0x196c59f89f306a6)) (q (w 0x1c844c7821513a2 0x1cec49f832d152e 0x25fc4d58b3d1212 0x19bc31842158e6a) (w 0x1c1c11e89cd1673 0xc1c59b4b3b8466 0x23ac03f82df0356 0xd4c11980ed1676))) (q (q (w 0x26ac1968a9713e6 0x1cec39a893f12fe 0x2cee3838b38966f 0x1cd459e8b371211) (w 0x26ac54b86b3042a 0x2d0210ac73512fe 0x255c39a897f1356 0x144a10ac735042a)) (q (w 0x101452f4b37880a 0x188c37b8510967b 0x2d060f6815e967f 0xf7a5a4c5fd0c3d) (w 0x20742414b4b83be 0x2d362598636903b 0x143a5a7c26106bd 0xd944924b5189d2)))) (q (q (q (w 0x85639a821516a7 0x2cb25aac1e707c9 0x4fc0754b578d7e 0x2d6e03f82dc96b3) (w 0xd4a5aec23d13e5 0x2d862918b5f81da 0x2a525b1c5fd0c79 0x2d9639a89ab12fe)) (q (w 0x289a3dfc7bf0121 0xcb45af4a278236 0x148c513890916cf 0x1c2438384210c6e) (w 0x2a5c39d893f110a 0x26ac4bf8215136e 0x289e5b287550e6a 0x1cec54bca03127d))) (q (q (w 0x1cd448480ed0e6a 0xc4c0514b6996a6 0x10cc3204b6b863e 0x2dbe37d850e96db) (w 0x10145a44b7186aa 0x2dd6379850e96e7 0x2dde301860513d9 0x1d425bcc4050a21)) (q (w 0x40c0b247518dea 0x2df61cd836296f7 0x29ca5bfc6890dd1 0x133c22c4a738e52) (w 0x2e0e2a985249703 0x2e1627b85490a3d 0x1d4a5c3c0fb06a5 0xcec1af4b898d1e))))))) (q (q (q (q (q (q (w 0x1a0e34186ec9717 0x1d3a411c8230905 0x2e3e3948b8d8b2a 0x148c29284f70abd) (w 0x2dbe5b783529723 0x1acc3ab4b938212 0x1c543088712972b 0x1c54368864a972f)) (q (w 0x2e6e218852c9733 0x20323d8c85b0f61 0x1e64004480d90b6 0x7fc0d54b9d90ba) (w 0x1c8c3b54b9f80e6 0x13bc2d3852c9743 0x2e960bc81a49747 0xb525d3c29f0461))) (q (q (w 0x18c25d4c247053e 0x1a241564bab84ba 0x182430586da975b 0x1c641e2877c975f) (w 0x249c4ab890d0e82 0x2ece56583529763 0x247a5dac10316dd 0x2ede38087190c62)) (q (w 0x2e625dcc86b0145 0x1c8c3a74bbb8c12 0x2efe335862e977b 0x2f0613a86d90c99) (w 0x14325e1c4e90a61 0x2f1e3a78bc58de6 0x18c25e4c3410725 0x2f363508bcb8c16)))) (q (q (q (w 0x4241a94bcf8cda 0x1e0437f877e97a3 0x1e0611e88a28eff 0xf2e1e583cd0145) (w 0x28a5e9c3691121 0x14ba1dbc3b9076e 0x1b0c3b443b98266 0x2f5e336863897ab)) (q (w 0x18ce12b86090c65 0x188a5ecc13f0a7d 0x1d2a284c6f70a12 0x1d0c24b4bdb8de6) (w 0x1534556877c97bb 0x11ba556c7170b86 0x1a943754bdf809a 0x1840654be18d9e))) (q (q (w 0x2f960e983ec97c7 0x2f9e33286d10dd9 0x10ba5f4c3b507d9 0x40c443442f87f2) (w 0x2fb635b86ea97d7 0xb6a5f7c0730341 0x281c16f4bf1955e 0xe54385838e97e7)) (q (w 0x1b4457b8b98872b 0x2fd6295864095ef 0x2423e1c8550f85 0x10ec2a14b199632) (w 0x1c0c2a14bf78e36 0x130c2fb453d8a7a 0x281c16d4543898e 0x25c04a83d4940f))))) (q (q (q (q (w 0x2fe60818bb287ab 0x2fee35882570c71 0x2443de885d0fb9 0x1e3436886e697fb) (w 0xd1c5d6877a97ff 0x5d41ca83930e0a 0xed418c878d062a 0x14242864c018e82)) (q (w 0x16d42d98a3a9807 0x301e336899e980b 0xe42604c66d0ddd 0x8b43894c0b8e0a) (w 0x30066008be8845b 0x72606c6b10c71 0x40c5b84c0f853e 0x304e367877a9823))) (q (q (w 0x30563a182a30721 0x24c45dc4c178682 0x30660a1853c9773 0x124442871906c5) (w 0x21543ef4c1b808e 0xe1c16a47df8ff2 0x13742f847f9834e 0x217c4284c1d8ab2)) (q (w 0x206e24186c91036 0x5bc004879f0fad 0x307e18d80a28f3f 0x3aa610c58d14e1) (w 0x5d4088813d0a02 0x2a34051801d092e 0x1e414e829f0546 0x4f616f82d7165a)))) (q (q (q (w 0x4f2611c7430721 0xe5209ec2df00e6 0x1a9424b817d1572 0x2abc16a4ab98d6e) (w 0x5f45ee4aaf834e 0x2f7654683950722 0x303a167c079059e 0x2e7c16d8111023a)) (q (w 0x2fc40d34c0f80e6 0x1e41658bdc97e3 0x4f46078bf100fe 0x2f7614f8390827b) (w 0xb1a09ecab90279 0x1d141c942c78646 0x7424b8a8d02f2 0xb7c14f82a300f2))) (q (q (w 0x32a546c2d7165a 0x4c424b8035095a 0xb540be81790d0a 0x2abe55781ab034e) (w 0x17ba167c07f059d 0x2ae62e184dd0a9a 0x22cc5f8c59b1725 0x1adc3528aa0984b)) (q (w 0x28c0398c0f034e 0x309409e83c10786 0x243443689491286 0x125c03f8a06827b) (w 0x1c843a28743053a 0x7d42c68ac90146 0x25244a18acf03fe 0x2434612834110da)))))) (q (q (q (q (q (w 0x19dc4f6413d827a 0x1bf43a68351043a 0x3e42838729065a 0x161419683530216) (w 0x212434f4a078b2e 0x2066241881910ba 0x29c44a38941140d 0x1f8209ec13d124e)) (q (w 0x24122879910ba 0xf40bc81308f33 0x1fe4503c1ab034e 0xf0c05187f980e6) (w 0x280c4934aa18782 0x14141a68aa1159f 0x40c486886d1292 0x2eca550c13d1122))) (q (q (w 0x2aba607c1030b36 0xe3a557ca8d059e 0x1fc165849702fa 0xd0460b8aaf140e) (w 0x303c4598aa1159e 0x25244a18505069a 0x2244081890d10da 0x8cc5f94a07827a)) (q (w 0x2f44a7858d1822 0x255c05189d90e46 0x21b44a483c50782 0x224460788b3121a) (w 0x2b3c50381c1027a 0x2a8609e88910206 0x2b225f9c7230e95 0x7425880430182)))) (q (q (q (w 0x5f40bc8199092e 0x2fcc4ab87410726 0x1a3c16782d5053e 0x250c6088233151a) (w 0xd04503886d1292 0x303c4598aa1182e 0x306486813d1122 0xb6a167c6f90c41)) (q (w 0x125c0cd8a8d8d6e 0x2b2414e8745071e 0x16344a7820713b2 0x250c1a08c170182) (w 0x281c486886d1292 0x4f44488c0f1166 0x1c1c32640c19542 0x40c0608ace871f))) (q (q (w 0x8c2060c13d1122 0x314532413d8c1a 0x29961408362940f 0x3061588a570181) (w 0x114a550c58d16e1 0xdcc0604b71880a 0x30961198aa0981f 0x18fa613c58d0e95)) (q (w 0xa8416b4c298d86 0x7462e081d09857 0xeca616c68f05ad 0x40c61247f98ff2) (w 0x2444446891d155e 0xd343fc8505069a 0x30844854aaf8a0a 0x303c0608aaf123a))))) (q (q (q (q (w 0x1fe43ca83ec955f 0x303c0608505069a 0x1e7400447f9955e 0x2abe0818a028f3b) (w 0x303c3fc888d1216 0x303e38086368ff3 0x3023fcc9170ff1 0xeaa3fcc7f906d2)) (q (w 0x1d043c14b199632 0x1e345f44c258e32 0x2457587cc97d3 0x1f0e3e1809095d7) (w 0x30be38d843b0c95 0xda43fc8bf1115d 0x170c2f940c18182 0x30c62fe863e8ff3))) (q (q (w 0x2b82619c4df0145 0x1cd45b44ae1898e 0x2eb617e8bac96d3 0x10fa0a7c047029d) (w 0x132436d443f87f6 0x10f61fd843c8db7 0x174a220c3fb0881 0x131c2e745d3898e)) (q (w 0x10b61fc842c8b9f 0x140a215c3f90855 0x131c2e8450387fa 0x9f6024827c8ba3) (w 0x542506c2f91419 0x11c0a54151808e 0x536023814c8297 0x192272c4c309c9)))) (q (q (q (w 0xfe42144065808a 0x2c5e2638b168853 0x3092578c4c915e1 0x13245d74c25878a) (w 0x134e25d84d2975f 0x104a207c3f1081d 0x12fc2dc441387e2 0x16de25f85b68b73)) (q (w 0x1b222ddc4bf0b75 0xfc420846c98982 0x134625d84d08823 0x13d2365c4c10d95) (w 0xcf454344f587ea 0x2aee1a08aba950f 0x2bea61ac65715d9 0x13e42be4afb8aae))) (q (q (w 0x18ce3318632986f 0x2fa25e0c7151781 0xffc5214be98642 0x2a6e0508a9a9487) (w 0x2a52574c74515d1 0xfdc5bb4a9587f2 0x206e260881a96ef 0x3002564c3411591)) (q (w 0x1e8c0044be997d2 0x263d380088f47 0x2423d3c7c10121 0x1f1404847bd8f7a) (w 0xcde3ff83368123 0x13d2241c8210905 0x20c427a47c1905a 0x1ffe41584f48f8b)))))))) (q (q (q (q (q (q (q (w 0x13d2410c82f09e9 0x217442744f59066 0x1ef642e87bc9057 0x20da3ffc85d0ffd) (w 0x217c3ce482d90be 0x20be42f8abe8f3b 0x204a3e0c85f0f81 0x216c3e5481390b6)) (q (w 0x1f3e42d87ce8f97 0x20823f3c85b0fcd 0x21543d1482190b6 0x1ece42287b28f47) (w 0x22413c845104d 0x21140484009908a 0x120e42284828123 0x1ed227ac84509e9))) (q (q (w 0x20243dd47b59012 0x1f4e40487d28f77 0x1faa3edc8090fb5 0x20243f847eb9012) (w 0x1ff640487fc8fe3 0x72403c809100d 0xfe400e43ff87fe 0x121e243801c87f3)) (q (w 0x721fec3fd0039 0xfec00e43ef87de 0x1246248801c87f7 0x72404c9610039) (w 0x256c00e483192c6 0x20de46b801c9067 0x72422c97f0039 0x22dc00e484f92e6)))) (q (q (q (w 0x216e4bb801c90ab 0x7242ec96b0039 0x250c00e485f91ea 0x235e488801c916f) (w 0x7244ac8950039 0x25bc00e48f592f6 0x6600c8496803b 0x125a008c011092d)) (q (w 0x21c424b401b8036 0x10d61f98434892f 0x10e221bc3f3086d 0x12f421a443987e6) (w 0x10de25e8436886b 0x20c221cc4bd0871 0x131421f483190ee 0x10f6262843c887f))) (q (q (w 0x2832220c4c50881 0x21bc1f748718092 0xfee02583fa87df 0x125a404c8751011) (w 0x1ce461b449790ee 0x20ce43988329223 0x211241bc865106d 0x21fc4274845910a)) (q (w 0x21564318854909f 0x217242dc88110b5 0x21e44b3485d90f6 0x217e433885e90c7) (w 0x235a432c86d116d 0x218444a487990d2 0x22de44188f4912b 0x2a6a00ec87d0039))))) (q (q (q (q (w 0x1e345f448d78136 0x250e00c886491eb 0x1f8440e86970489 0x28a4adcb9d0f42) (w 0x20c614e829f1062 0xd1c4b0c3f90a45 0x6443149638e22 0xa7c151801112cf)) (q (w 0x604248496b9326 0x193c380865292df 0x194e38885228c9f 0x20724b9c347072d) (w 0x1d342c4859d0e4a 0x5d41ca49778ea6 0x29024bdc3b30146 0x180437e497f8692))) (q (q (w 0x208c3d287c50f52 0x29ba3e2c5a90b5a 0x17fc37e4a0d8e0a 0xc4c18f897a94df) (w 0x2a6e3a083908627 0xe4a55fc341078a 0x148a5f4c74512de 0x12cc2914c018962)) (q (w 0xcbc19887a0986f 0x2d6608a8b589873 0x30ee1a483470921 0x29e61a083c514f1) (w 0x10fa61ec60b0e25 0x30fe29e853f0e36 0x6a620c7450af9 0x211a621c29f1846)))) (q (q (q (w 0x15942db80b30f56 0xf7c1ee874f0362 0x1bba622c7231742 0x17e2623c4e30f16) (w 0x147a624c4e30f16 0x1cc16a4c4b8e12 0x1c5436b864a989b 0x18c42588428989f)) (q (w 0x16943be4c518c6a 0x315642185b698a7 0x21524b3c01b12cd 0x24aa62bc01b0032) (w 0x1afc62cc01b0032 0x1d6c3af87370e72 0x6c00c889498b7 0x6400d883698bb))) (q (q (w 0x1ce435f801098bf 0x31863ad875f0e6e 0xa5e00487ef052d 0x192a3f7c1270355) (w 0x318462d4c638e1a 0x15043b88c6298b7 0x40c1a94c638a7a 0x316e4988c5a98cb)) (q (w 0x250a633c57102dd 0x1aac4a48c610036 0x1d6c39c875f0d7e 0x6400888649287) (w 0x4442f4c618036 0x1ce4634c01b0032 0x1d7c3ad86a30d66 0x13b42874c6b91f6)))))) (q (q (q (q (q (w 0x31be00c884e98db 0x1acc62fc01118bd 0x16c451d4c7191ba 0x1ad43af4c738b52) (w 0x31660088c5898eb 0x10da63bc5fd0c81 0x31ca21bc7a71026 0x208a63cc4cf099a)) (q (w 0x31ee3d4857f0b16 0x2a7263eca9d1235 0x6443c4c7f8e5e 0x320648b801b0022) (w 0x320e0f681df1185 0x2a72634c8fb18d1 0x2092642c72f0742 0x1e9a643c4d10f36))) (q (q (w 0x4ea644c3a3074a 0x1b0c3254c8b8b62 0x4462b4c8d8862 0x31864a48c6098af) (w 0x259a647c3a11695 0x1a9c3ae49678022 0x19843174c918e6e 0x105c5df4c93882e)) (q (w 0xea61d4876a977f 0x1daa413c8270fd1 0x16c41d44c958742 0xfdc37e43a98e5e) (w 0x12fc3b34c9787ea 0x2ff40f94c998982 0x6bc0d8876a83e7 0x2bae575813a9937)))) (q (q (q (w 0x4ea64ec4e909da 0x15942874c9f8b5a 0x6e40af4ca189d6 0x1aec3ae4ca383b2) (w 0x329e3c88998994b 0x32a60ec839f07bd 0x32ae1fa83f10a21 0x1682656cca10b6d)) (q (w 0x13a452f850f0946 0x1f0c41a88430b6e 0x1682650cca10f7a 0x1442657c7a51076) (w 0x1782658c50f0946 0x1c4a659c4bb097e 0x144a65ac3fd07fe 0x2cc265bc49d0936))) (q (q (w 0x15fc2ee4b318f0a 0x32ee17487689973 0xdf2657ccb1195d 0x1ce462e4cbd865a) (w 0x57a62ec89b0e6e 0x30e440e4cbf836e 0x330e0f683e49983 0x31a24a1c94311a5)) (q (w 0x2312662c7370e72 0x1ab44724cc78d5a 0x332e26e85f49993 0x1acc00d801118dd) (w 0x13642fa4c6f933e 0x333e3598c60999b 0x1ce4637c6ad18dd 0x1ce46304cd18e6e))))) (q (q (q (q (w 0x1ab43ab4cd38e6e 0x226c0088c5c99ab 0x259a62ec7390e6e 0x16943b549679326) (w 0x4400c88b699af 0x12da66cc9a70036 0x12a40354cdb80fe 0x18da254c2c1057e)) (q (w 0x7a43d34cdd8c1a 0x338609d815e99bf 0x1df2671c05102c9 0x13f43894ce58e32) (w 0x33a62a685f299cf 0x33ae4ce89711475 0x1432676ccab1475 0x21e2677c3f507e2))) (q (q (w 0x12fc2ed4cf1867e 0x49c00e4cf38976 0x167a67ac8c3022e 0x87437e481f903e) (w 0x27043c589cc99ef 0x33ee0f483e499f3 0x193267ec4eb0a19 0x33fe38e861104f2)) (q (w 0x33a2680c3210181 0x18043d04ce98b86 0x1cf43bc4d03903a 0x1bdc3204d058d9e) (w 0x3426362863c9a0f 0x206a685c5ff0c3d 0x6b41be4d0d85d2 0x343e3948a1e835b)))) (q (q (q (w 0x3446093811710c5 0xf7a689c35d05bd 0x14420d6c39f035a 0xc7c4fc4d1589da) (w 0x345e3048a04863f 0x1d3a68cc6c30ecd 0xe6c3bf4d1b8b1a 0x347e2cd8bbc9a3b)) (q (w 0xd7a33dc67b0df9 0x13fc53b4d21822e 0x49c43c4d23828e 0x16143a74d25915e) (w 0x5bc3ed88229a4f 0x34a61bd837d0cf2 0x1432695c60d1409 0x1d9a696c61f0dee))) (q (q (w 0x1d9a646c52d191a 0x1c342904d2f8b5a 0xf1438c8c129a63 0x288a699c7430f16) (w 0x34c431a4d358b86 0x136c5f64d378836 0x4d44fa4bed8646 0xaa41184d39826e)) (q (w 0x34f626586e89a77 0x34fe38f81431469 0x350627784f113d9 0x17cc2fc85c71865) (w 0x350e01f842a9867 0x351e28e8d458a3e 0x52a6a4c4dd08e1 0x204c40e4d4b837e))))))) (q (q (q (q (q (q (w 0x1cbc49e4d4d886a 0x2c061938b009a9f 0xe4a6a8c22b0559 0x2f726a9c34902f2) (w 0x9041aa4bdd868e 0x354617c8d509aab 0xf7a6abc4d5096d 0x1ca44914d5983b6)) (q (w 0x155c2904d5b9216 0x2a0e3368a829abb 0x147a6afcb6519a9 0x18243284d618e22) (w 0x93c13184929ac7 0x2a54383862e9acb 0x57a6b3c6ad0eb2 0x1ce43ad4d6983c2))) (q (q (w 0x1a8c3598c591ad7 0x23426b6c9310ebe 0x1ea44074c5b98b6 0x10cc31e480f8822) (w 0x177e0f385de9adf 0x1bbc37282f70db5 0x35c620e8afc85ef 0x1c4a6b9c72d0ecd)) (q (w 0x1bdc31e4d758c1e 0x28ea6bcc52d1aef 0x13dc28e4d7b8e5a 0x35fe2048c389afb) (w 0x35ea6c0c4e90a59 0x1edc0354d7b8e56 0x3740a54d838f7a 0x36162a0853b039a)))) (q (q (q (w 0x1d2a6c3c4010c3d 0x16945114d898de2 0x363621984589b17 0x284a6c7c0cf0271) (w 0x1a141574d9183c2 0x1e46c9c2df05aa 0xe9451d4d9584aa 0x1a4440e4d978746)) (q (w 0x36266c4861e9b33 0xd4a6cdc2cf06a1 0x1e9c3ce8c3901e2 0x3fc61c4d9d8f7e) (w 0x36861ac83511b3f 0x187a6d1c0ed0a3d 0x169c51d4da58de2 0x7bc1f245a78b5e))) (q (q (w 0x36a62c0881c9b4f 0x36ae3a7874d094e 0x16046d6c7270e9d 0x3cc080879c9b5f) (w 0x36ce2c685dc9b63 0x10ec6314db583da 0x36de6d1835298c7 0x36e62c08591105d)) (q (w 0x14ca6ddc83f0b71 0x8e41a84dbd8866 0x1c9434a874c9b7f 0x370e10c83509b83) (w 0x14326e2c2351b39 0x1842354bdb97b6 0x372633886ec9b8f 0x17826e5c1770af9))))) (q (q (q (q (w 0x1dea6e6c0b1015a 0x1b4438a8779039e 0x170c3c587789b9f 0x36966d2874c9ba3) (w 0x2bca5ddc65f1775 0x18c2579cbe71b9e 0x374e30486b104ae 0x28a6eac5491445)) (q (w 0xc745964dd783ee 0x1b34307864c9bb3 0x1b343078c2e9bb7 0x375e1028dd69bbb) (w 0x345a6efc6b30eb9 0x197c5444d178cbe 0x378e3c2875a9bc3 0x8f41864de58e6a))) (q (q (w 0x37a611c87a09bcf 0x37ae1a886f90c45 0x1e746f6c0f506a5 0x37be11c82411872) (w 0x29ea540c7911501 0x242a6f8c7850e2a 0x37d64478df386da 0x1be41a98df781f6)) (q (w 0x24cc0848b789bf3 0x2b625bcc4e709ee 0x37f60848dfb880a 0x57c1ef813316f9) (w 0x1c746f9888f03be 0xd4c195890b04ee 0x18fa5bec93b1bee 0x37b26ffc2e905ca)))) (q (q (q (w 0x37fc3d387a11872 0x38061ef81d703c6 0x63c0cb856b02e1 0x2a604381e30152) (w 0x30e43eb87f71bce 0x37fc12083530662 0x19746ff8de69c07 0x152c2904e059bf2)) (q (w 0x1004219893516f2 0x2dc057845b08b2 0x2444787fb1c0a 0x380c07680f501f6) (w 0x8e432e8df91252 0x2de66fe89330482 0xbcc13487e70f4d 0x24d4219863d0c82))) (q (q (w 0x223c2aa890b1a7e 0xf740eb81df03c6 0x2d5449b892f07ca 0x10fc6fe893316f2) (w 0x21ac11c8b7d0c76 0x75e496865d1bf2 0x223c0f1c5550a49 0x42407d84011266)) (q (w 0x24dc1ac862301da 0x24b432e8df916aa 0x6ec3d3486b83ae 0xb9c2f185dd016e) (w 0x2df63c2875696f3 0x148c6978709127e 0x20742a58675126a 0x16542c18525127a)))))) (q (q (q (q (q (w 0x24dc0f383df16f2 0x1bd4494892f03c6 0x1e84499888f0d1e 0x3ec08284010806) (w 0xcbc19880ed0212 0xd441ac86230c42 0x24b432e8df91252 0xd620ebc86b03ae)) (q (w 0x2bc58d41e39bee 0x34fe70083dc90d7 0x1546ce81b702b9 0x1e743eb87af0152) (w 0xf941988c391bfe 0x223c07d81df06a6 0x24bc32b8d3f1be6 0x75c2218df91252))) (q (q (w 0x2a60f182410472 0xa34099804d02b9 0x242c13b871d06c6 0x75c33482330656) (w 0xf94183839b01f6 0x2a449d81df07be 0x37d407d835303c6 0x5762c78b928153)) (q (w 0x75e5ce880b081d 0x29ec18a83bd15e5 0x78e39a8dcf0e2a 0xd4453dc6f50e99) (w 0x3662579c23d0d32 0x1e843a685890b3a 0x41437a832f1596 0x2e4e1ac835101ea)))) (q (q (q (w 0x2eca69fc5891b59 0x242a6ccc59501f6 0x2a6054892706d2 0x50c38f854b1469) (w 0x340e2ff8d029b5b 0x160e2c185a90bb9 0x37d628886f70c3d 0x1a646fbc23d1b35)) (q (w 0x1c94348874c9bf3 0x38065ba874a9bfb 0x4424b834b1969 0x37c2be4e038032) (w 0x6c7014e058a02 0x14ec2a7814a9c07 0x21742e187170a8a 0x6400d83fd07f6))) (q (q (w 0x1c5c6734e07892e 0xbfc1184ce78e7e 0x1d1466c4e0985f6 0x6f458a4e0b8e76) (w 0x22f645e8c56962b 0x194262bc33b0725 0x182412e824b07f6 0x383e3918b8c9c1b)) (q (w 0x227260fc2f5183d 0xfea708c10901f6 0x1cfc3be4e138686 0x13c0b24e158b7e) (w 0x155c292404f81fe 0x7140a64e178242 0x1d643838636829b 0x27d270cc6ad152a))))) (q (q (q (q (w 0xf641bd821b05c6 0x131c3bc49f583de 0xcfc4324e1b8992 0x387e2d8876a9c3b) (w 0x1dea1dcc5a50771 0x388e1de8e218daa 0xfe2712c2fb0559 0x389e28f851d0236)) (q (w 0x10ba714c43b08d9 0x1cec62b442f8962 0x38ae25886ee98af 0x38b61d186c70ed1) (w 0x1e820a6c0e50299 0x107c2354e2f846a 0x341c2984e3180be 0x13ec06e85229a0f))) (q (q (w 0x38d638685229c67 0x178a71bcb0d0252 0x38da71cc1e10b2a 0x9641fe4e37884e) (w 0xf143bd4e3b8492 0x1c8c3b34e3d8e82 0x2a74379852c9c7f 0x10244f64e418b5a)) (q (w 0x29d44534e438806 0x391e267845a9c8b 0x2db2724cdfd1b55 0x6a25b6c6590bfa) (w 0x133c2f04e4b82f2 0x133c0f785e29c9b 0x13fc0a385449c9f 0x31de32c8c769ca3)))) (q (q (q (w 0x394e30882710c99 0x147c01f80dd07fd 0x12c21e4e558a3a 0x358e3318d62887b) (w 0x395e1a1834510bd 0x35362d685a91a99 0x396613b871d1ac5 0x14c272dc7010c61)) (q (w 0x38941cb4d779aee 0x5c006849517d2 0xab2712c1810692 0x39761d883970452) (w 0x1c402082cd096d 0x397e355875e859b 0x39862fe86590c41 0x2112731c58d17f1))) (q (q (w 0x39964d5801b0032 0x399e20482410c45 0xe5a734c31d0dd1 0x10143114e6b8546) (w 0x3992736c5fd0cb2 0x2112732c9ab0022 0x6ac0d2807902f2 0xbec181868c9cdf)) (q (w 0x1ca414883829ce3 0x30ae1278c2a8707 0x110221fc04b087d 0x1d0c70544418096) (w 0x31664988c589c17 0x313a62fc8dd18bd 0x1e4c63a4c4f8c1e 0x332635a8cc89ce7))))))))) (q (q (q (q (q (q (q (q (w 0x3782688c12b1a21 0x19946ee4de18d5a 0x394638f8e509bbb 0x31c246bc09511ad) (w 0x13fc5ac4c718d6a 0x2efe3578bbe96b3 0x3482649c6091925 0xd1c69d4d21867e)) (q (w 0x2d1e3048b469a77 0x388a6e8c7171ba1 0x19bc7184e238f1a 0x2dce32c8b729c63) (w 0x30aa712c7451c49 0xd244b14c2b8d52 0x2fa661d8be892c7 0x349a73ac32d170d))) (q (q (w 0x1c5457b4e778e4e 0x376635b8dd895ef 0x2bba706c6631c19 0xccc1c14aef8aa2) (w 0x310e1a38c428707 0x78a6a0c3f51a81 0x3c6ca41e38f0a 0x318e38a8c629b2b)) (q (w 0x374a0ebc3f103ad 0x1c3472a4dd38cbe 0x353625f8d4c9cab 0x30ca639c4bf18e5) (w 0x12fc60245438a86 0x169e25f85a6980b 0x390a619c4bf18f1 0x32cc5bc4c7987e2)))) (q (q (q (w 0x328625f8ca096f3 0x2ef23e2c4bf0f89 0x13243274e438b1a 0x1cfc62c4e79898a) (w 0x34ea73dc7410e7a 0x4c7124d3b8c26 0x2bbe38f8aee9c4b 0x353264ec3f51939)) (q (w 0x3f450b4d4d87e6 0x1f1664b87c4942f 0x18ba73ecb650ead 0x1c343174e7f9a62) (w 0x3a0e0be8c409d03 0xa8c35286cd0d19 0x3a1e0be81a89d0b 0x3a2635b86a519b1))) (q (q (w 0xd1c3088247174d 0x93412f88b6974f 0x2ff65fe81f09d17 0x3a3635786a119b1) (w 0xd641a88d9f1c91 0x1a5c2c08a3a9b3f 0x1c8c6fe8ae70e9e 0x3a462c887529d1f)) (q (w 0x1f4409d4e938d2e 0x2cac48c4e958f86 0x33c09d4b2b8b1a 0x2ef274bc16302ca) (w 0x1d14640891b1656 0x242c39d89230e86 0x1c1c5df4b2b8742 0x242c3a187451902))))) (q (q (q (q (w 0x7b42ee4e998742 0x256a595cb2b0b5a 0x2bcc5738dfd0482 0x85c1a983311b3e) (w 0x46409488ed10f2 0x105429180ed0256 0x16542c08919115e 0x3a6448f8b2b0b1a)) (q (w 0x245448787210e12 0x248c3a187451902 0x2cae1d0890b0e76 0x44e08982031749) (w 0x1d625ecc4ff17b1 0x1a8c6404e998d46 0x3a763c9875a9d37 0x1e4c3af4e9f8e76))) (q (q (w 0x1a8c6b58c809d43 0x3a8e3c98ea10d66 0x814752c06f0355 0x308e3428c229d4f) (w 0x388c3bf87170b9d 0x3aae0be83929d53 0xa7416a4ead8e8a 0x25ce3a189729d5f)) (q (w 0x354c1c882a910f1 0x1b9c33884e49d63 0xa9c1ca4eb38dd6 0x1cf46094eb58766) (w 0x3ade1b788ec9827 0x215a75cc25910f1 0xbcc3b34ebb8122 0xcf46784ebd8ed6)))) (q (q (q (w 0x3afe03c82de99e3 0x1dfa760cd1b1231 0x1d7a761c78d0d9e 0xc941f64ec58d46) (w 0xe0414887a09d8f 0x3c42c88581103a 0x22341968353177a 0x24741b7837311da)) (q (w 0x3b1c3c987951246 0x19cc76189250e5e 0x5dc0e3890b1902 0x245448781c902ea) (w 0x7c0d2816d119e 0xe443298ec09d87 0x61c1d98743054e 0xec00681a5092a))) (q (q (w 0x245c43480a30356 0x248c3918795123a 0xa9e3c689250f26 0x3b0668d85231231) (w 0x1c8c1538c810af2 0x1e544918925123a 0xec0d287930f1a 0x1a7440e42a78356)) (q (w 0x370457383350f42 0x2454487837d0706 0x3a7449189250e5e 0x242c0c385630af6) (w 0xfb41cd8a910766 0x7c7618315054e 0x21a448b8083001a 0x6940b681ab119e)))))) (q (q (q (q (q (w 0xfa418186ea854f 0x1e54760891c8707 0x61c074838307da 0x21a448b83150146) (w 0x244a074c90b0e52 0x206c48f8433177e 0x34bc75e8a751b82 0x2ef42d685810a5a)) (q (w 0x139c48c84f71236 0x24747608d1b0e1a 0x243c3c68795124a 0x71c76387290932) (w 0x12240d288cf01d2 0xa9c25784b50966 0x3a84491890b0356 0x3a615381ab096a))) (q (q (w 0xe4448e87091d81 0xfb41a382a50f2a 0xc5405188790e46 0xecc0ba8179124a) (w 0x21a448b80e911ea 0x248c03d84b3034a 0xa9c0d584b51d42 0x3a611e835880f7)) (q (w 0x18da0c3c0ed1d6e 0x12d4156860d0452 0xe4041848b0966 0xc640ba897b034e) (w 0x8a45a64039862a 0x3c0d383950106 0x1b8431742a78c1a 0x2aac48c4319896e)))) (q (q (q (w 0x320418c84010842 0x28c15283910e86 0xa9c0ce817502fa 0xd1c0768869122e) (w 0x5f40d342a78c1a 0x1a8435780831902 0x2fa2153c00f054e 0x309c64089190252)) (q (w 0x21a434786a10d5e 0xf401f8bd68633 0x16345d9438390f2 0x45c08c88ed1232) (w 0x247415383190706 0x247c01c83ed0f2a 0x3a7c4918723030e 0x245c47a83b3124a))) (q (q (w 0x1ec07688cf10d2 0x242c5b3807a8073 0x37d201cceb70072 0x61e32e807b880a) (w 0x245c47a8a031215 0xa32153c0ed10d2 0x39741cb822b0cda 0x38943a28c3b10f2)) (q (w 0x247c60486a11902 0x67405d80bf01d2 0x3b4434807500de 0xca41f683d5119e) (w 0x1be47682a70072 0x183412582850461 0x3a401a891f10f2 0x23b407683290196))))) (q (q (q (q (w 0xa1611d8c388177 0x2f5434643199b56 0x1d3448f868f0c16 0xe0e640872314ea) (w 0xe241c280bb09b6 0x69c06f817d070e 0xfb41cd83d500de 0x249446780390652)) (q (w 0x3a8c49188ed054e 0xd646e0831880df 0x1bc3ca891d06a6 0x23b415389250e46) (w 0x3b44678915121e 0x2e82037cea31246 0x27f41f685a50736 0x1ba05dc3290f2a))) (q (q (w 0xe241c1406f86de 0xe6c1ea817d070e 0x1d0c75842a78ec2 0x1d3218cc17d1902) (w 0xcb41c08351056e 0x258c1538318856f 0x346c48c82b71216 0x1c8c0b68ea710d2)) (q (w 0x6ac03a8eb7123a 0xe403788cf034a 0xf5205dc0390176 0x3b141f68c8102fa) (w 0x1d8405d89230f26 0x6ac03a81a50652 0x3a7201cc03900de 0x2ee492878d16ca)))) (q (q (q (w 0x5b475b82b7119d 0x242c05d89231ab6 0x69448b886911ea 0xe601c892500de) (w 0x242c1b78b6711d9 0xa3c1198c2c80df 0xc841c083510e9a 0xdbc476832d1ab6)) (q (w 0xe44858e731246 0x1be03781a502da 0x2ee35b86a51901 0x1cc0d389db02fa) (w 0xc8443489170766 0x21e2153c06f0072 0x6ac09481191752 0x21e414f83948707))) (q (q (w 0xe1603c8119033a 0x69418cc9630631 0xe0c03f8079070a 0xe0e43480c11232) (w 0x3ada0cec19d1a25 0x248c03782a70706 0xf5c01c83211ce6 0x66c05d82da8073)) (q (w 0x1be14e839502fa 0x248c7118ae71249 0x1d0c61186a30e0a 0x1b4c49040bb8d1e) (w 0xa9e32a86570dda 0xfac1538df91d6d 0x1acc256891f1246 0x233c05d8c810d5e))))))) (q (q (q (q (q (q (w 0x375c0fb831500de 0xe40be8869122e 0x2e443358e808177 0x109c18c42a78a46) (w 0x2bcc48f82a70842 0x24744348d1b1232 0x1d0475443198e46 0x10fc2a243838daa)) (q (w 0x233c18c8eb6870b 0x8040cc831500de 0x375c0be8383124a 0x7dc1048869122e) (w 0xe41f5875f1246 0x12b437340bb8176 0x1d0471143198dda 0xe2601d86528707))) (q (q (w 0x346c07689190352 0x23b4491872306a6 0xcac19d88790eb6 0x21a448b8a8b1aa6) (w 0x37e4336891e87ab 0xc6475b83e98caa 0x1cec3a289231902 0x82448e83eb07aa)) (q (w 0x2eb41028eb5119e 0xc540378395054a 0x28341c1892503ee 0x245c01c8dd70176) (w 0x109c329406f90d2 0xb5c17e8eb28177 0x248c6ad8dd913d6 0xc541028dd71ce6)))) (q (q (q (w 0x82448b886903ee 0xe0e037803907d6 0x370437e88211039 0x3fc0788b771a5e) (w 0x346c1a985810b22 0x1b4c4928921177a 0xfa437386c30daa 0x243c3af89231ab6)) (q (w 0x242c196888d122a 0xfa634789e287ab 0x248c3568a0f123d 0xcb448e83d507d2) (w 0xe0c467890b11da 0x7dc18a8dd706de 0x824100891710d2 0x80601c83eb00de))) (q (q (w 0x8cc1c1c9f31215 0x804037836f11da 0x1d6a01cc03907ce 0xec41ca406f842a) (w 0xec61da8a9a8403 0xd521eac0f318d9 0x30ec55342cf859e 0x1d721f3c17d0e8a)) (q (w 0x30e21f5c6bb0e72 0x2f404144af820a 0xd7a041c1a50352 0x3ec1ac44b5949e) (w 0x25ee63e891c8dc3 0x6a4edc6bd0035 0x28a527c6bf0d56 0x184c4b98e09038e))))) (q (q (q (q (w 0x2ea4626807f0036 0x3c1f38347048e 0x1a3254dc29f002a 0xf4c704830305a6) (w 0x25cc3a181c71592 0x6c1d98ab70c26 0xf9c1a3807f00e6 0xb4e14f8015001e)) (q (w 0x2cca4b9c6a913b5 0x1d6a4edc24f0d7a 0x281c54d4aa78e76 0x307c5d44a9b802a) (w 0x5454d81a7038e 0x8cc3104a9b85a6 0x2aae16d82d50d1e 0x5d400a82c71751))) (q (q (w 0x2a6c621839500fe 0xa7c00a800f07ce 0x2cce1388ba69537 0xf9c03f82d31885) (w 0xb72169c015001e 0xb4e14f82d3048e 0xf9c1698a4f1d11 0x1e72169c015001e)) (q (w 0x10f216eccef01f2 0xb1c54643e78b86 0x2a3657389aa949f 0x39e2498c3e91261) (w 0x269a5a6c9a30cce 0x309454649319262 0x1a3c48b84c70992 0xf72498c9a71262)))) (q (q (q (w 0xd9448b4a8d8736 0x30d411e88fb174f 0x8f461a4bd58d1e 0x2d365ea8b4c97d3) (w 0x23ea5eac36f11f5 0x386a604c23d06ca 0x31ba60fc7350f0a 0x2d36246848f169a)) (q (w 0x1ca462c8c25122d 0x1324573874d1356 0x123424784c7090a 0x2d344984c2d8d1e) (w 0xe841ee493191ba 0x310e3478ae6969b 0x268a63ec30b1475 0x245c13b8c09186a))) (q (q (w 0x123c61689a718de 0x24c446e868f091a 0x1ad46168e889263 0x288a498c931091a) (w 0x30944d54c098e3e 0x1324394872318b2 0x123424784c7090a 0x344e2738522985b)) (q (w 0x256a6fac4050c4d 0xd4437e823901aa 0x39246fe874d1872 0x257c25c8df91cce) (w 0x2f54704c5810bfa 0x2f563918949177a 0x12e47248c3906a5 0x95475f4e1b92be)))))) (q (q (q (q (q (w 0x23ec7338e1a9cbb 0x17f44a48bd506de 0x26ac4cd89a70e46 0x1bac3c687950f26) (w 0xc944cf89a31306 0x252433686670ce2 0x195449884c30992 0x39e62028bc697ab)) (q (w 0xb2c0d04e9f8b1a 0x3a8e0f787aa8343 0x1bac3bf83071519 0x130c26384c90f16) (w 0x74c2fa4a8d9262 0x131c18386e307ca 0x35bc4d146e38986 0x267c335865f1306))) (q (q (w 0x195433b86750d22 0x30b661689169d4f 0x382470d4ea98e9e 0x268c4c185fd1cce) (w 0x19b43338671133e 0x2e9c47d899b1d52 0xe6c4ff499f8caa 0x267e616899e9347)) (q (w 0x19dc75387ff0df9 0x3c42cf881f106a 0x129c4af84b901f6 0x3d411c89ec8fff) (w 0x265c753881f1032 0xd3c3ff889b1b5a 0x129c4af84c50972 0xe942db47ff8a0a)))) (q (q (q (w 0x19d475387690ece 0x30e442085b7903a 0x257c25c87ff06a2 0x265a3ffc4a70e46) (w 0x190429284330a8e 0x188c1348401081e 0x202c3f4869f0d92 0x2e74004884b10a6)) (q (w 0x1be419783311872 0x1414076895f06a2 0x3343d4884c985b 0x87430b88310d3e) (w 0xb5c16f86fd00f2 0x31646168233069e 0x2e8475e87670742 0x159c69f8565117a))) (q (q (w 0x123c24287ff0902 0x21dc24680a10132 0xac432a893112be 0x1c8c48b86e30baa) (w 0x2a344d58ae7094e 0x30e46df87a08fff 0x265c753881d1032 0x226c10185f10a9e)) (q (w 0x3e40818585117a 0x12143ff89930212 0x123424784c3098e 0x129c158895f0972) (w 0x1ffe54689ab15ce 0x1c8c4af84b90b6d 0x39444cb45b79082 0x1e44c184331062))))) (q (q (q (q (w 0xb5c16f86710c82 0x3af43b386c904d2 0x120469f8565117a 0x2442987e90b6e) (w 0xcbc1988c390466 0xd4c1ac8c590df2 0x131c24287ff1406 0x12340508099091e)) (q (w 0x24c44af8877098a 0x245c37185d50caa 0x26ac57384a70e46 0x151c6044099951a) (w 0x592050c4c5098e 0x226c371c0ff14fa 0x3aea3ffc1d30406 0x10cc02786c903d2))) (q (q (w 0x154c296889b1306 0x265c3ff85f10aaa 0x1d9c4c983a50142 0x161445e8ba11d7a) (w 0x12042b38d3f0aca 0x123c26184c7090a 0x1ffe39184b9091a 0x265a426c241180d)) (q (w 0x36b4082881f1d4e 0x3684085889b1326 0x1ffc2db884d06b2 0x245c57384a70132) (w 0x267c2ea8a8d1356 0x257c26284b91d52 0x2665ea8ba711f6 0x26446e8af3180d)))) (q (q (q (w 0x369a04ccba711f6 0x16de64484c58616 0x27d23ffc719183d 0xb41ee83df01a2) (w 0x280c1d0872f06fa 0xea619683a913e6 0x1d72426c95f0972 0x316449888778e76)) (q (w 0x266c3ff89ab109a 0x2136247848d090a 0x2d024cfc28706c5 0x213447d49f58206) (w 0x26448b89a706ca 0x94c5c5484d97aa 0x29f639d875891f7 0x1ffc4d58b4d18b2))) (q (q (w 0x12342478485122e 0x13243c886eb060e 0x269c42684c31262 0x245a04ccbd50132) (w 0x330c44d448586da 0x266c4a48307090a 0x1ba437287930f22 0x26449884c30992)) (q (w 0x130c2648e68891b 0x2522247c0991262 0x74c2f847ff864a 0x131e26184c707ca) (w 0x1b22426cdb10f7d 0x260c3b3852d0866 0x12042b38565132e 0x264c2cf80a10aa6)))))))) (q (q (q (q (q (q (q (w 0x161441e88590baa 0x245c34e8a3b0f56 0xf745738dc10746 0xf940ef81e903b2) (w 0x123c46e84c7177a 0x1e2c4a489ab0e46 0xc1c4af84b90f2a 0x24c404c86e50dd2)) (q (w 0x12344d384c90986 0x330a050c4851136 0x2844cd87ff060e 0x130c49880990dd2) (w 0x266242889b0992 0x14ca050c25b1505 0x13ec1fe44858266 0x1e408e81aa891b))) (q (q (w 0x12be2578358891f 0x6a225cc59d0ea5 0x14b2261c12700f2 0x111c31e44c78866) (w 0x3c407f87a88993 0x226e020842a8fff 0x395246ec4051685 0x152453b8917808e)) (q (w 0xf7a498c6110e1a 0x12742f049498742 0x106c292495f8bba 0x332435888e89307) (w 0x107e20f83f89327 0x35c0b78a590275 0x265e27e8e8281af 0x3a124cdc54913a9)))) (q (q (q (w 0x1c4a4d3c60f0e86 0x29fc6a149ab8aea 0x147a52cc51d0a3e 0x149253fc51d007e) (w 0x9541468037006a 0x2a3611c895a806f 0x2d3631284010a49 0x2e9e09484230a49)) (q (w 0x16420c84d708e1 0xb5401e81aa97ab 0x10647144c0780fe 0x2644ec4c1f80be) (w 0x28e04c80a293b3 0x2b221d9c0990765 0x2645454ac98132 0x286e04c8a1a9517))) (q (q (w 0xc5254ac0991529 0x26416343158132 0x23d604c88f4858f 0x2ada548c0991521) (w 0x2641e54ab78132 0x281e04c8a068797 0x6a1dbc099076d 0x264189401b8132)) (q (w 0x2dae04c8b6a8627 0x4200cc0990031 0x26458040118132 0x30b604c8d669603) (w 0x375a0f1c09903c5 0x2647014cc98132 0x359e04c8e069a87 0x2c526d3c0991c31))))) (q (q (q (q (w 0x26454d4b158132 0xb4e04c82d29537 0x293a4b9c09912e5 0x13dc4cd40998132) (w 0x2da462589b69337 0x8ec6e24a4f842a 0x178c2b285ba96d3 0x375e42385ba9b8b)) (q (w 0x3362701c1ed02c5 0x1cd452a4e078e7a 0x193252ac9b511be 0x5341c94e098da2) (w 0x386e1738d9c9c33 0x58a714c0ed02bd 0x2d943ad4e55836e 0x3a164ec85429cd3))) (q (q (w 0x28a753c43f0a75 0x1dec2e68ea98daa 0x1502758c3cb0efa 0x3352759c0470096) (w 0x1a8c6674eb58f0a 0x3afe1a08712999f 0x3afa760c01b1065 0x19945cc4ebf8e82)) (q (w 0x3b2609981629d87 0x3b2e36886650dc9 0x1b446e84ecd89ba 0x108435e86389d9f) (w 0x3b4630687128d7b 0x216a3c4c7890eb5 0x6400d8ed38022 0x1e343688a689dab)))) (q (q (q (w 0x6400d83f894d3 0x108476cc4971daf 0x3b42914edb884e 0x7276ec7091406) (w 0x3b7e00c80110036 0x4400c801b10b9 0x3b8e27e857c9dc3 0x296a709c3451c25)) (q (w 0x2f410949319262 0x296e0d281a9037e 0x18d2728c5c91ca1 0x10045884ee59db6) (w 0x9dc7098d629dcf 0xf141a083629ac7 0x3ba625184529c27 0x18245868d630e25))) (q (q (w 0x117c2914d638cc6 0x1afc4fc4eeb8a3e 0x35e0d980d69ddb 0x22ba0d9c31b1dd9) (w 0xe3c6e840398072 0x199c368864e871f 0x1b44333838e9ddb 0x1cd43c38778871f)) (q (w 0x3bc602b80429ddf 0x3b6a686c6751a19 0x9e43284ef3987a 0x32606486e69deb) (w 0x446b34ef78dca 0x6400d884e9acf 0x6444a4ef98022 0x3bf62a58aa49df7)))))) (q (q (q (q (q (w 0x11b4138813f083d 0x10ec0318b2318c6 0x2a1220fc6630aa2 0x17244cb4a8584ae) (w 0x3bfe1cd83de98c7 0x1de2780c2750145 0x2782781c73f0b92 0x98c31b49e18cce)) (q (w 0x1d046a94f05884e 0x1cfc2e487829e0f 0x3c2e29c87829e13 0x198421d841708d9) (w 0x3c3e2708be69e1b 0x114a57ec42715f9 0x2f540084f118996 0x9e42e683fd0146))) (q (q (w 0x313c27e804904f6 0x348c3308b2317ee 0x50e0a1843b15de 0x6a13dc1750145) (w 0x3bea2e6c73d0e7e 0x50a577c0110036 0x2b7402941438aa2 0x5e40754bd588ae)) (q (w 0xbfc58580a297ef 0xe3c4f3877f0e12 0x1b44333878b1d9e 0x32d2585c54f0b86) (w 0x2a8a77dc11b025a 0x184477a4aa38256 0x3c4e39b8d749deb 0x218a78ac4f91d05)))) (q (q (q (w 0x1d9a78bc111023a 0x177240dcebd1036 0x300c59b4f1983b6 0x280c4954b37880a) (w 0x300e0908f169257 0x206a78bc6b50eb9 0xe844fb4f1b8cea 0x12be25783509e3b)) (q (w 0x10da78fc72b1039 0x16b46c04437897a 0x4e406c83529e43 0xe946ac4d8f9b1e) (w 0x37b61988dec9e47 0x21642d184810d91 0x7947264f25907a 0x2a6054893883cb))) (q (q (w 0x8ae1b1822b0721 0x28a59cc6ad1671 0x2fbe009817917de 0x6a726c30b07c9) (w 0xe440be82a91bbe 0x6a793c73b0726 0x10cc45c4f2982fa 0x1d72796c8c71e57)) (q (w 0x16b42964f2f8d5a 0x3cc61f983f512d2 0x3cce45f8e0f1369 0x3cd635882c705bd) (w 0x3cba64ac72f1929 0xff44b04f378e76 0x3ce6219845692c3 0x2dc6bd8acd1475))))) (q (q (q (q (w 0x36f449a4acd8746 0x9644324dbd925a 0x1f941344f3b8492 0xc245fe4f3d8f3a) (w 0x3cfe1ef83dd0166 0x3d0627880cf0a61 0x2a2a7a1c8510d95 0x16a465c4f459c16)) (q (w 0x3d1e72189069973 0xf947a4c0b70bc1 0x3c8c3628a3b03de 0x16442c08e2d1c7e) (w 0x3d2e39185ad177a 0x17844af89d71599 0x16b41f28f2307be 0x12940eb49d783ce))) (q (q (w 0x3d36625875c959b 0x3d3e20d866b08d1 0x363a7a8c0a51591 0x3cbc4814d8f8fa2) (w 0x3d5628884051ea7 0x11ba7abc1b70a5d 0x139c2964f5989c2 0x3d7620086269eb7)) (q (w 0x3d627afc1d31dfd 0x48428f4f598ce2 0x2eac214862e9ec3 0x106c337846c9757) (w 0x36e43df4f6380c6 0x37aa6dccdc10e9e 0x13fc5fb4f65847a 0x3d9e1d0890a97ef)))) (q (q (q (w 0x248a132c26510f1 0x3aa7b4c9191c86 0x3dae0bc8d530e12 0x29f27a4c0b31e91) (w 0x7041e946bb8d76 0x3db61a48bf687a7 0x2fde1a4813f17ed 0x340a7b7cf3712a9)) (q (w 0x10aa7b8c4a70aca 0x1cec78b4f738076 0x3dde76d85229eeb 0x3cbc64887090e72) (w 0x99612882649ef3 0x24da751c1db1d45 0x4445fb4f7b8e76 0x3df612f835e97ef))) (q (q (w 0x3dba126c24d151d 0x39ac00c4a8f8b1a 0x31c2735c34902f2 0xf4c0d24c718d46) (w 0x5e46a98397053a 0xf4e39d81110692 0x14f27b7c6a312cd 0x71c0c24f7f8282)) (q (w 0x31b607c8c6c9f03 0x3e0e30883471461 0x3e061c88f81072d 0x3e164bc8723192d) (w 0xe445d382a30021 0x1c2427c84fb07fa 0x1d727c3ca9b0e22 0x1a8c76f4f89999e))))))) (q (q (q (q (q (q (w 0x30e411a83509f17 0x2dbc08582dd1f1b 0x175c6bd876a85bb 0x1e9c3df82dd0b16) (w 0xf741ef83090616 0x92c43c42dd9e46 0x1e7426287be9f1f 0xd6419783310216)) (q (w 0x3cbc48f823d06a2 0x3c8c39d82dd0746 0x245448783a91216 0x92475c44c5921a) (w 0x3e461b888ec9d73 0x28c7c9c3111d5d 0x1e40d58b9f03ea 0xf4c43c8255023a))) (q (q (w 0x233c1d4890b05a6 0x1d1c0ae84c5115e 0x24344348915121e 0xdb448c8f9106da) (w 0x7d612b8e5a823b 0xf4e12a824710f1 0x1f22262c25d1f1d 0x1db25cfc2350476)) (q (w 0x34527c7c4c1097e 0xdc447f4d1581f2 0x3e5e1b888fc9f2b 0x292278cc5b11e31) (w 0x197459b4f99847e 0x2d8e32b8b62966f 0x47608e836d1ed1 0x3d2429787c31b1d)))) (q (q (q (w 0x1db41ee86f305d2 0x246c2d6891512f6 0x19746fb497b9e46 0x3c5c347891f119e) (w 0x242c39d875d1e5e 0x4742ab89130752 0x363e1b68915121e 0x41425082b900d9)) (q (w 0x1edc0b88193032a 0x12bc3e187bd0fb2 0x1b62f18b79016e 0x3b448f80e9119d) (w 0x1cec28f8f2f1e2e 0x64e0f383df1ece 0x1efc3d38def095d 0x2a940c988ae8943))) (q (q (w 0xdb408e8d8f09ee 0x1acc6118c808fb3 0x3d843ae871109f2 0x3232552c73b115e) (w 0x243c0f28d7b0cce 0x7962d6895f122a 0x7947a484370a59 0x248438684e70e06)) (q (w 0x79c4eb819307ca 0xe941d18f67154a 0x246c4bd85ad0736 0x245448781530fb2) (w 0x64e1b6811d1b1e 0x22b20f2cd451af9 0x64c476443786e2 0x2b9a0c9c37106da))))) (q (q (q (q (w 0x16442c08d2f1e36 0x1c8c5de85ad1e96 0x243c48a89231236 0x22ba4bdc54b0fb3) (w 0x248c27b8e0f1ec2 0x4741b6819312f6 0x4760c9836d0fb2 0x24320c9c65d15c5)) (q (w 0xdb448e836d023a 0x1f661b88900823b 0xa324bdc36d1239 0x290a4ebc24704e2) (w 0xdb44924aa58246 0x3dda08ec11d191b 0x351638487450e86 0xfc44b28b431125))) (q (q (w 0x16a43b54d8f87ea 0x1e444a4def8e5a 0x27e25f7cbef0356 0x218c35f8df7859a) (w 0x305c6a9839112ce 0x2aec522874705a6 0x3c6e1a0873b158e 0x225457782551bb1)) (q (w 0x305c1c98d5302fa 0x1d1c16983410e76 0x3d8678b88889e97 0x1540438c9f1b99) (w 0x10343ce87af0f9a 0xcbc19888dd1686 0x3c84645440d8df6 0x104422684470bc2)))) (q (q (q (w 0x1e745ce87cd1016 0xcbc1988b43004e 0x1cec7b048dd8df6 0x9545ab4c8b823a) (w 0xe440be886312d6 0xb4c39d83931aa6 0x30e41a84f778e8e 0xb762db82dc9f37)) (q (w 0x1cec1a88c391ec2 0x33cc08583a9111e 0x4745b781031b1e 0x8d43d082dc8b6f) (w 0x2fbc7af8f4a9ec3 0x1cec1a08ac71576 0x2234169c74705a6 0x223c2db8f611112))) (q (q (w 0x31b407681030216 0x363c67983a916de 0x2da46d045b7823a 0xe4c0be8f1b11be) (w 0x2dc26589190682 0xe6c1d1830716f2 0x27fc39d83e50bc6 0x16dc44e893303da)) (q (w 0x363c67983a91e46 0x2fac5b745b7823a 0xe8c0364b6982ba 0x27fc6f683e50b06) (w 0x2da444e88bf03da 0x363c67983a90b6e 0x2222036c11d1e46 0x42c3d082dd05a6)))))) (q (q (q (q (q (w 0x2234197833101da 0xea4447835106b2 0x322a169c11d1132 0x3cbc45182d3047a) (w 0x22641d4888f0e76 0x103446e42d3823a 0x7b45bd8c6513ea 0xb74169888685bb)) (q (w 0x57608e815d0b16 0x3d243e68c9f02c5 0x3fc644879d015e 0xd646d0832f0662) (w 0x237a169c1ed06a2 0x3cbc4d8823d1eee 0x946ce45b78e76 0x59419788dd815e))) (q (q (w 0x16dc45f80fb06a6 0xc1c48c834105a6 0xf941cd83a31266 0x26440f689ff0752) (w 0x3c8c036815d113a 0x238a036c11d1b1e 0x2b5411e8c891ea2 0x168479785651382)) (q (w 0x21f44cc87470312 0x32220aec8390e76 0xf7c1f28165015e 0xc461c815d1906) (w 0x1bec48e8cb11686 0x24dc1a9835916de 0x25b44d78103155e 0x47403688a11332)))) (q (q (q (w 0x57672188a680db 0x25e416e858b16dd 0x5760ae8e630206 0x20743f08dc10489) (w 0xc430e8c39173a 0x165c1ac8b4315ce 0x1bec19783310b0a 0x2714081835317f2)) (q (w 0x574450899912da 0x2b1a0aec06d023a 0xa744b58a450e8a 0x237c16b8b2d13f2) (w 0xb4c34782bb0466 0xd0479189ff15ce 0xea47b483071266 0x26d40f683e51e66))) (q (q (w 0x22744d789651322 0x1b608e806d02ba 0x2c720aec6bf0eb9 0x3302142cc65050a) (w 0xb4e5d983530b0a 0x99c16ec04d0519 0x25ae4fd8ac88b6f 0x1bf2169cdc105a5)) (q (w 0x31f2410cc391042 0x10344a849f59b82 0x2192206c15f02ca 0x1ed441449fb80f2) (w 0x32dc22684d100aa 0x144c2f181650162 0x4745da88908163 0x175c547840c96d3))))) (q (q (q (q (w 0xd4c5578ad5124e 0x2244081894116d2 0x1b408e894f1296 0x2b5636186e8881b) (w 0x252c08e8b1d1121 0x1afc6304b6980da 0x2fbe177863e97d7 0x1ad45ee89fb05bd)) (q (w 0x254411e88d314ae 0x163c4598d53151e 0xe6c448873b176a 0x4745b48233081a) (w 0x2b3c036894f1296 0x1b44a588910206 0x398c4a5440d823a 0xe4a4fdc94f1122))) (q (q (w 0x2a3e3a2817d1876 0x1b420689fb12a9 0xd94446406d823a 0x10324fdc88b081b) (w 0x4744fd4acf823a 0x1acc3af4b6980da 0x4040798c7a976b 0x188c59f86010bfe)) (q (w 0x2cfe48184050cba 0x3d4a636c9ff1201 0x2cfa59bc73b166e 0x23bc39d8b371e5e) (w 0x23e44798c6d0742 0x377c6344b379202 0x2dfa59fc73b132e 0xbf436d4b7f8d46)))) (q (q (q (w 0x23fc5bf8b3e98db 0x17742f185ad0996 0x1cec5638b010ce2 0x1d725bfc8670682) (w 0x31ee39d8b3f0d46 0x217c265805f08dd 0x3c8479385e10862 0x31ec47f855b0b5a)) (q (w 0x1cec6a9839315c2 0xe8447688ef0682 0x23dc33883df0736 0x2da40f6811d166e) (w 0x2c202fc06d1202 0x29440b2855b804e 0x22b407e8b378b1e 0x24045b481ed00be))) (q (q (w 0x345c753405f80da 0x15862b088d9130e 0x19ac5df8a0518bd 0x1c2437f87390ac2) (w 0x15867978c910e0e 0x1ba263dccbb13b9 0x2da263ec6ad0cda 0x340c3124c8b93fe)) (q (w 0x3c5c3ae88e50d1e 0x32de4ee83e4993f 0x7b465983a3074a 0x32ec05b83e49977) (w 0x2da464581ed0bc6 0x1d6c39d8c5a9977 0x345e6618b689983 0x115422d865b0871)))))))))) (q (q (q (q (q (w 0x234439d8c9e9d4f 0x94c25a4c9f91aa 0x3a9c2b08c9f0d6a 0x142c09d87d1102a) (w 0x58c076810101e6 0x2bc2d285ad02ca 0x32dc68b80b71e92 0xe8c1d2811d1966)) (q (w 0x15fc2c58b6903da 0x17c64583a11976 0x1bec13582248a17 0x1124228850d0c7a) (w 0xa4c30384d1089a 0x2852149ccef18e6 0x1d942f18293099a 0x58c3d588290fce))) (q (q (w 0x4ec5a08db10202 0x17742d68c890f9e 0xe8c3df8cef07aa 0x39340f68cb3074a) (w 0x142c5b48c8b03da 0x11461b28f668527 0xb12010c0211b05 0xe443ae828f0d1e)) (q (w 0xa3e228873b0676 0xb161cd810100d6 0xb140b28021051d 0x330c18587bd0f6e) (w 0xe941cd81ed1966 0xa4c2c5858f0746 0x322c5b4805f0a16 0x5942ad85128043)))) (q (q (q (w 0xa4e6578b74851f 0x17c162c3651239 0xbf450040218042 0x142e348874a80bf) (w 0x248a2adc127116d 0x3d1c721856186ca 0x14fa010c06d0042 0x1bba303c4ff028e)) (q (w 0x98c79a47b78d62 0x2d3c3878a04902b 0xf5c28280209683 0xec21440218ec2) (w 0x2b3e1eb8ace96eb 0x3ca2645c1ed0161 0x22bc69286b31846 0x94645858f0eba))) (q (q (w 0x37c076836502ca 0x158462b873b06be 0x8cc19d8acf03da 0x1d840108e430736) (w 0x156c4644acf88a2 0xf5c2828b688ab7 0x2b3e56789ff0ec2 0x5f456481b318d1)) (q (w 0x322a0d9c73b10ce 0x163c0c88a510056 0x6ca015c1ed01fa 0x1cec1a08393182e) (w 0x30cc3398b3e8323 0x16b45bf88ff11ee 0x7b447985dd0bc6 0x1cec1a083910746))))) (q (q (q (w 0xe6c1d088ef11da 0xcdc78f86fc8367 0x8dc68187a10012 0x162c2838f2f1206) (w 0x23cc07981010366 0x233457081ed1972 0x5b401588ad0322 0x23e439d83410726)) (q (w 0x23bc476811d1116 0x390c483839b0742 0x141403680210466 0x6ce567876107ae) (w 0xc5c17c86710519 0x23dc50a80a50146 0x240c11b8c9d1eaa 0x59402680251e5e))) (q (q (w 0x64446681b302be 0x5b401588ad158e 0x1cec1a083930722 0xe8c1d288ef11da) (w 0x84119839b0742 0x23e44338e43120e 0x1b408e888b03da 0x2b3c3b083d70a0a)) (w 0x474567888b13fe 0x1d841eb850500da 0x43 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1823994135250616324),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,1008876142029611073),(25,574464631271698234794514161798),(27,70125667490451823923609733),(28,12953501724),(39,328791912003870725),(47,591806674035683027318484590732),(50,900803498022609028),(54,9371954912322101698613),(55,140754467930197),(61,3984965149813551734804),(65,7527046287531403542660),(72,1824000733125787664),(76,7563944286425543966854),(80,139103590695093),(81,95668115996806),(84,1026922973514604573),(88,29319845709387882234544132),(93,1031441424669900933),(96,435807185773713844138603446325),(100,9445804952208547651729),(107,405371247342608407),(116,55528894341140),(137,8301877105815956168851),(142,139653010686105),(158,8449410519962276364451),(161,77077544427637189358575769),(165,819742003801809042),(166,117658147291287),(167,963870386017198226),(168,963870386419859607),(174,139104999809197),(195,486444290798067732),(201,499958389288804420),(206,71333301871346456875720853),(208,52292351227987830456402068),(214,549474892626935839),(232,68010157882999076663017622),(235,25390246441303525124358148),(241,9408979015304679530630),(242,68916741679864737452097736),(249,237708063957665923211175624720),(250,1112518865903722669),(256,869297544165146778),(264,1008911880453062808),(266,139105066270805),(277,619044375591201458901015093398),(278,9224480046622017118371),(294,8707705475438841536675),(306,1031424382374027410),(310,8560081979953923776648),(317,6899865996224600604806),(318,1035927981531652258),(322,14647097636781151330329),(327,3579082728196762968084),(329,168800493023393800637966816430639993290772),(331,262463237301822896466661883908),(332,737829794609565677363315097612),(339,71335072974972307956236436),(347,4612235490021077262362),(354,15033868384),(355,97318390186118),(358,62871706564247692854304901),(359,3984965149811403948052),(361,2535511673839995002491327505137668),(366,1044931881714614281),(379,77380624464303882124443856),(393,58337570675921678262050950),(394,106114751643782),(396,1153052362061488304),(399,8707732492637753811089),(449,102266795630628),(450,74357424408490929508909206),(452,959365136853868677),(455,9408947490108898730150),(458,104466155389082),(468,38386973792431835131109429),(472,1148524020402372778),(473,869299743993495686),(475,869299743725060230),(476,122605680648274),(485,1148522920622030982),(489,100067169312914),(490,50583239335955),(499,1148541615004516551),(500,15905824827),(501,139103590637741),(503,89070240825411),(508,887298196832829572),(509,109412279795844),(510,950348591616016516),(511,1022406185653944452),(518,12147949592),(519,11953868503918762827780),(520,11953940561512800755716),(521,11953940565911115702276),(527,636378257737113098487508181126),(532,954875284611965060),(533,1026932878649892996),(534,1026937276696404100),(535,1067478470241067140),(538,179226167279687),(539,85772175048732),(540,179227241136199),(542,14362935495),(543,15436677319),(544,15436792007),(552,837769045016584255),(577,14942340130748496445506),(578,83019436843078),(579,923326993851793540),(582,959382729979379844),(583,779210707002663045),(584,986377388634980484),(585,1058434982672908420),(587,128657491853447),(592,250087464424338234599222255632),(596,663550369827195340507324743684),(599,1787965339506868253),(602,1139540460244861076),(604,68726725124125),(609,815246650847215749),(610,125906296545426),(611,463922444504809545),(612,33249297426094276479590409),(616,1513254010118275088),(617,1513262256791060496),(626,1008921229187940496),(634,14942268070955837972498),(641,981902380739747986),(644,3837377677628765667349),(645,563017030812082268),(670,999917878962077846),(673,633902377437122854559646220422),(685,76169005086741383913373724),(688,16912916604),(705,572010485097168925),(723,262472608284899501994368417808),(731,1044931881579372553),(732,12913288357932669026334),(733,12913288357382577635358),(742,140204578537635),(743,1008928926708973726),(744,1144037465621479582),(745,1144037465621446814),(751,3579091739247529959453),(771,9076798002144061350035),(793,1062976521021980845),(807,1071984270166769830),(809,117111143162004),(829,549500184615862322),(833,9445800448059164459184),(861,1153060608197222573),(862,8560320691627646886052),(868,1648378493627318318),(869,1648386740300103726),(877,1144045712696983726),(880,29139474292761),(881,29139205824517),(936,68726725247027),(959,1153061708313116862),(960,8412399873894994190360),(964,140204713132225),(972,30225580658762185879732228),(973,14352044320389790793794),(974,1769950939722170372),(975,222849155601905811259270512644),(976,1787965338231652356),(977,1805979736741134340),(978,14794766178158820032578),(979,1783468336479453200),(980,1842008533760098308),(981,1842015131635269648),(984,3252489),(985,3318025),(986,3350793),(987,9445777926760881848493),(989,3350797),(990,1751943139087859728),(991,1765453937969971216),(992,14499546213186808733714),(993,1805986334616305680),(994,172883715272957970601425180759861584084996),(995,959366238378950813),(996,207993875130472238561800372228),(997,3252501),(999,3252503),(1001,3350807),(1002,3219739),(1004,123155570753588),(1005,3350811),(1007,2498849),(1011,3252519),(1013,3350823),(1014,3219755),(1015,815239504021520517),(1016,3350827),(1020,9445881507353825304736),(1022,3350833),(1023,15089733919009159716885),(1027,3350847),(1028,89070240825423),(1030,3252549),(1031,247610980104290664208773824516),(1033,3252551),(1034,8449387995365324669061),(1036,269902968788186869195566759980),(1037,314473646127153998485709750338),(1038,14610298737421724516418),(1039,2150173130585465956269840052797468),(1040,65965413987461547400737329301910863876),(1041,15053020595190753755202),(1043,2760999),(1045,3187055),(1046,3219805),(1047,14499618272979467206722),(1048,463041867043928677747883294852),(1049,900808995714924616),(1051,774708206148550700),(1058,1144003375592931454),(1062,1724197954905493782593444966998032),(1063,1026909785281298532),(1066,729668911339962396),(1069,1035916984536039526),(1070,963859390498111574),(1071,810737003167514676),(1073,954852191243370580),(1074,864780198695960640),(1077,311984466277949303550399201289),(1080,126456052408487),(1083,16980476091),(1084,100066430959748),(1098,729666712316706840),(1101,1026932878649893029),(1115,1134996176338190460),(1118,1053962173263609884),(1131,1126002723126517919),(1134,12961311729173225973867794364218155017),(1146,9408708775135029731462),(1149,102816485318804),(1160,1139532766214004890),(1163,1022435876964417687),(1173,6862918458832794853396),(1176,74357498235999621194784934),(1185,1153060605713186860),(1188,69823350923296),(1197,170159296342070071981092702356696322949124),(1199,53332622811168),(1200,7859042639913562456196),(1201,7859155246946811166852),(1203,1053962173800874068),(1205,619041353165953937988813824134),(1207,8080516166485946712196),(1209,1067479020399337635),(1211,14610384315710249123869),(1213,15033639008),(1215,7859155233203050152083),(1217,1031443076219478164),(1225,1067479014090506284),(1227,999919528229429405),(1229,125908511531209),(1231,9076847527444163739798),(1233,105009870544921),(1235,129208119943341),(1237,9076816020391130185906),(1258,1031443076219551945),(1259,8560329678483788947592),(1260,1013405584475791494),(1261,8449626716386507464867),(1262,2877912777172151681040),(1263,2877912777172151705630),(1264,1153052362330136749),(1265,8389492795),(1266,8560230599291517042833),(1267,1153052362061652113),(1268,11878801470),(1269,15905824890),(1270,262470492037476332791580999684),(1271,864796144299327633),(1272,9076798003793328914582),(1273,3959857188),(1274,20771013044145257318815120054641074206),(1275,53330676531229),(1276,8707655931444088512657),(1277,10200973336),(1278,1153045214564450449),(1279,53330676531225),(1280,71335257271255916770336908),(1281,3959857172),(1282,1044961022799421613),(1283,105015240040582),(1284,1153027620231028896),(1285,1044931881580167207),(1286,135802438246554),(1287,55528894382125),(1288,11073396786),(1289,563003286043754525),(1290,23576710020813959689478148),(1291,562996688168656921),(1292,562997787881611284),(1293,1013405584475758726),(1294,13423026248),(1295,68727664713757),(1296,118761551241363),(1297,9076798002144061595846),(1298,9076798002144061595798),(1299,139105067114622),(1300,35737349365785),(1301,572010485164728352),(1302,1108016365720871078),(1303,129757741858980),(1304,9335160511064274591922),(1305,436900846606229533),(1306,9076770979996407218326),(1307,140754603188460),(1308,8560320693827207323812),(1309,262470492037476332792386404368),(1310,1004422574141300882),(1311,1153052362061512897),(1312,7859114700806403817619),(1313,567045152502920110435027959940),(1314,954858789118541908),(1315,124809067012292),(1316,56631627382820),(1317,8560302678878136615048),(1318,10268180532),(1319,1144053410419114110),(1320,436895897662758932),(1321,8449514106052710547592),(1322,77380661326254730275094572),(1323,11878793260),(1324,633901773896604302375019757768),(1325,67706930155293352345657492),(1326,9408839395470833500310),(1327,47834460618772),(1328,120411020501140),(1329,140754468946093),(1330,9076653868811560558742),(1331,574469467638996418572978274436),(1332,1148555359436677303),(1333,1139515171880190106),(1334,8560320698775009566884),(1335,549497985189953586),(1336,8389361723),(1337,68726255214637),(1338,69827377799213),(1339,8523368657784919367830),(1340,1148520721598988442),(1341,8389492787),(1342,140754468831419),(1343,118761551708293),(1344,1139538264174756013),(1345,139103590695076),(1346,1139538264443338925),(1347,99517413482644),(1348,1062977070912282820),(1349,75564763609927145485369478),(1350,1393944955634461165888940118117492518557990916),(1351,8080529691028858388612),(1352,1148524020670529670),(1353,1153045213155139737),(1354,17181941957),(1355,1144016568389640212),(1356,124809067012244),(1357,102815948365981),(1358,572024229395619902),(1359,138001259675772),(1360,4612122914324044087316),(1361,972895731307683997),(1362,567045152502920110435028082822),(1363,17181941947),(1364,35736275525641),(1365,53199119402182096639008866),(1366,77380661308241986201305238),(1367,46733204037657),(1368,9445881521098324631742),(1369,9408979025751650787518),(1370,29139474128901),(1371,1148522920890466438),(1372,1153061707440644297),(1373,1126002723462176941),(1374,125906229543060),(1375,140200283398314),(1376,1062977070777532579),(1377,959382182505455763),(1378,8707908163813708046537),(1379,9224214310602354712733),(1380,75564763632451740893315206),(1381,8389361715),(1382,32946327961800136819097604),(1384,1153061707910348975),(1385,1157564206682996820),(1386,1062977069368344687),(1387,571991241496346666),(1388,46733808017428),(1389,46733808017433),(1390,468414498119122961),(1391,51682885672982),(1392,139653010940059),(1393,499958389490360388),(1394,161631296610341),(1395,8523849836),(1396,77078097870493995576549554),(1397,25994340245071138465660932),(1398,486445941273698340),(1399,1053962173263577112),(1400,1076457628526428294),(1401,68726255165485),(1402,1153051260939215024),(1403,9445881511203122495678),(1404,9408947490659057287351),(1405,8560248627436069265541),(1406,8449581680390569140357),(1407,129208187396292),(1408,11879563398),(1409,129757876101283),(1410,120411020501188),(1411,9076811514592278274246),(1412,1108014716520554694),(1413,77078097838972098397282438),(1414,1044961022799683717),(1415,1040457422299799716),(1416,120410819035284),(1417,1031443076219551949),(1418,797232802361991302),(1419,1004400035360940166),(1420,23576414949485369178177552),(1421,38084041293694983142096912),(1422,46732801245209),(1423,8389492835),(1424,563009334029361188),(1425,1040457422434017446),(1426,4612172464368527310884),(1427,140754468831459),(1428,128655344099495),(1429,621506654958883386429018726425),(1430,8707786537483153735837),(1431,752158319288533062),(1432,141304223744096),(1433,127006143783075),(1434,1153051262549885121),(1435,3579051173862111911956),(1436,1139536614974365860),(1437,1130533264211648676),(1438,454911396825079828),(1440,1044961019779457172),(1441,382851052867067929),(1442,923333042105458836),(1443,129757876101284),(1444,486445941273698372),(1445,35738288889881),(1446,65289853238757500960653348),(1447,1031423832416952468),(1448,50583374045204),(1449,17047134334),(1450,53330676416541),(1451,9334975835989278490781),(1452,7933059316282608001171),(1453,8707786535833684967581),(1454,55529297059885),(1455,9999654962),(1456,959382182504603698),(1457,60480052568134),(1458,140754468954238),(1459,9999704117),(1461,869292046472691846),(1462,463926292795432998),(1463,50583239565332),(1464,3837377677628564643910),(1465,486445391383535689),(1466,954875284611965069),(1467,31133492715770148257153028),(1468,14610258206123582955552),(1469,382835107532316680),(1470,140204713132268),(1472,3837359656632313847816),(1473,1013427027637207188),(1474,118211795820692),(1475,29140413816857),(1476,15905824860),(1477,102816485245076),(1478,68727664812061),(1479,68725986779165),(1480,8265100721706826399892),(1481,37782658456577109414674461),(1482,140754468946125),(1483,9408965504506401276067),(1484,1148545463832297670),(1485,109407715909714),(1486,1751936541212688388),(1487,1703885830811853469316907203207186),(1488,69827377741886),(1489,53332421566534),(1490,842261101785809043),(1491,972894631258988677),(1492,842269898952695948),(1493,71335183677961896250147016),(1494,131403183644834),(1495,1144045712361414830),(1496,9445732870418139185210),(1497,68725651185684),(1498,17181941965),(1499,9408951996457774514276),(1500,837765198806908986),(1501,140203236565190),(1502,8523849820),(1503,125909249663177),(1504,1148545463832297647),(1505,47834460635158),(1506,67626139820100),(1507,68725651447876),(1508,1126004372998119578),(1509,1062978720246833316),(1510,129208187396260),(1511,15772459172),(1512,46732801359901),(1513,100615515013144),(1514,79792941346134117385961476),(1515,129757741613220),(1516,9076798002144061104275),(1517,563009333223923780),(1518,1126004372998037667),(1519,8560262142083443769353),(1520,9445881512850846253229),(1521,7674750854956036792460),(1522,1153027620231053345),(1523,9445881510651823202480),(1524,486445391383273517),(1525,76473302901278406086074432),(1526,1153052360249286801),(1527,4058752127208773902383),(1528,68725181423645),(1529,69827377856604),(1530,31435871780664538833403927),(1531,968376734759198867),(1532,563000536660877337),(1533,127558718357677),(1534,237708063293524588113074257936),(1535,9408902454662783312048),(1536,1067470223769706644),(1537,729669461565677652),(1538,314468810017979606455774724112),(1539,61963942288379895728021637),(1540,8191327264458348740791),(1541,1126035709280870570),(1542,1044961020786090148),(1543,1112518865702125732),(1544,414377898519330841),(1545,1153061708850094270),(1546,1058450378587521197),(1547,1058450378587562157),(1548,8191327264457341984921),(1549,855784546460819582),(1550,1013431975439237273),(1551,70126220906306276716781701),(1552,68725986992187),(1553,1067482317055287474),(1554,1148548761762881719),(1555,563017030879158357),(1556,1076417492459208742),(1557,1058471818326024355),(1558,140754468798693),(1559,8781695141208057897161),(1560,495453140528439334),(1561,314468810091802614296880889902),(1562,59380540940324),(1563,959382183109361805),(1564,1787965339506991108),(1565,986391134744920196),(1566,9224480051571094864050),(1567,67103352950441143751065734),(1568,999919527893885082),(1569,15905841277),(1570,314474552452511761591590961198),(1571,9408902454662380519569),(1572,1148541614534426769),(1573,138003206545556),(1574,6494033130150792765585),(1575,1148547113166889158),(1576,70126147164364328548991108),(1577,9445881521099733712991),(1578,14757827656764711682078),(1579,1139515171880214682),(1580,1053962173263855674),(1581,1153060605310484524),(1582,1139548708125474840),(1583,1053962173263740972),(1584,1053962173263904832),(1585,1148538315932655773),(1586,46732801359897),(1587,10404391516031340994578),(1588,1053962173263806516),(1589,140754468372532),(1590,1144045712696983723),(1591,1139541013557887076),(1592,139104127500332),(1593,314468810091802611547631894544),(1594,17181941933),(1595,463926291855884326),(1596,262473817026211141840735059986),(1597,314473645093956161630781030416),(1598,1139541562978074800),(1599,572010484828979259),(1600,128657491853494),(1601,1008892082800304153),(1602,572010484829003835),(1603,262470492148165809933201719312),(1604,14610393306415957008400),(1606,17046904958),(1607,571992890763616281),(1608,16980467941),(1609,1062976521022054601),(1610,69825297129531),(1611,8187830322),(1612,8523825231),(1613,69827175915551),(1616,2515256504055474295104290727034896),(1617,427877700808679444),(1618,139105000005805),(1619,141304223498319),(1620,35738087579673),(1621,5704802324),(1622,105784551419031454325391380),(1624,46734747738132),(1625,6510207008),(1626,75566940325728392431321220),(1627,23576451766404625411063824),(1630,549473243359518746),(1631,283744370790965268),(1632,140754467373100),(1633,53330676416537),(1634,1139548708125704244),(1635,1139541008322428956),(1636,869290396399935622),(1637,1153045214564786336),(1638,1153045214564819104),(1639,1139541012483932224),(1640,139105067180132),(1641,1139548708125802560),(1642,140754468946149),(1643,122604070322238),(1644,1135035763589218428),(1645,8707800064226498027677),(1646,1062975419295498403),(1647,119686534126683053747322905),(1648,84023517447329088113115154),(1649,328780366661976081),(1650,9445881521098123100343),(1651,1148542164492017842),(1652,9445881507353758081184),(1653,564532698138107373520033136656),(1654,2150158272886700134573121592262672),(1655,6174711875),(1656,100067706298500),(1657,6510313551),(1658,8264956585624875040796),(1659,549484237871685667),(1660,1157550457016320096),(1661,35737349333009),(1662,50583642480708),(1663,1071984270166646947),(1664,477897147109416773485173669941),(1665,250093812170447533426222448644),(1666,1153061708850094302),(1667,3837386685926659637270),(1668,4685954937063872413766),(1669,486447590608248900),(1670,33551713343930673396203569),(1671,68725181472797),(1672,815240603533221972),(1673,117111142907987),(1674,46733808017427),(1676,131400163344478),(1677,68727664812117),(1678,1153061708313116735),(1679,69827377668125),(1680,99516809453715),(1681,8523368657784315240595),(1682,6715430083433273114652),(1683,68727664762965),(1684,1360493835177742709519972781484735790412169234),(1685,1044961019779457187),(1686,3984965149814021595204),(1687,572024230268117079),(1688,1022435876964696212),(1689,1148547112696766647),(1690,77078097811945552831226054),(1691,70126147119328882098208916),(1692,1764762774112797123438590556241924),(1693,1058448727910678691),(1694,1071986469256953937),(1695,8389353501),(1696,32039744327098153717481476),(1697,619044377214654560521313239220),(1698,1130529414847094932),(1699,8412688192243150454984),(1700,8560302678878136598664),(1701,819743653069250706),(1702,38387305919409498479984711),(1703,1135009369202589819),(1704,128654404575399),(1705,1126004372997906579),(1706,454892702778163205),(1707,1062962225491771532),(1708,53330676531231),(1709,138550948839547),(1710,7859258841836089974932),(1711,140754468774014),(1712,118761551454356),(1713,75566940564456010818404535),(1714,8671001134076987064454),(1715,631420150498008126055739801686),(1716,436865108451442708),(1717,17181941979),(1718,140754468421690),(1719,4058752127208774099017),(1720,7969952822025367265413),(1721,69826371108955),(1722,9224480051571229081778),(1723,4058752127208035762198),(1724,4058752127208505663558),(1725,314473947325474125028840947728),(1726,118761685950660),(1727,119989614167855545297838131),(1728,51682885673030),(1729,193141617416327579002919297028),(1730,609131789255712101706524459157),(1731,887268507200036962),(1732,4612172464368527310916),(1733,9076770979996407218271),(1734,3837386685927331012616),(1735,116558433640501),(1736,563003286043729945),(1737,56221544649715656311455884),(1738,6862981524623493144709),(1739,2576128490155799620174094575067152),(1740,563003283292266521),(1741,486445941139087396),(1742,1582191373189980326751671811178500),(1743,2535603288355000400717226487087129),(1744,1787965339506868249),(1745,118761551708181),(1746,563009334029361220),(1747,140754468774052),(1748,980486293957030778804621639746),(1749,119688268377364150849486914),(1750,968391031162069145),(1751,8389402715),(1752,14499523684190199685141),(1753,563003286044188704),(1754,4612122919273994133529),(1755,972894631593680946),(1756,2535603287145373550773605167775760),(1757,14462814860124271362078),(1758,64684910884738306515877910),(1759,55528894382115),(1760,8389484589),(1761,29140413898787),(1762,866596112242180292797012377630),(1763,8560226109437932765329),(1764,1153052360450842800),(1765,9224371956382669463709),(1766,53332622319625),(1767,1153061709118496927),(1768,1148555359906701527),(1769,15504023725),(1770,9076798001594171465926),(1771,15053110669932885622814),(1772,112711553024157),(1773,1108014716520554662),(1774,129208120172745),(1775,16980590797),(1776,139103724937412),(1777,17114833146),(1778,2089213),(1779,91882088771732427979923472),(1780,119989614136321549866778628),(1781,468429891147571236),(1782,3557007379),(1783,69825498669118),(1784,140204712976574),(1785,12483502138),(1786,3984965149813551734820),(1787,4787163711482079226626354621587589),(1788,563007134804385837),(1789,454910296507981844),(1790,8389484645),(1791,468430992672432175),(1792,563009333223923732),(1793,436884899660742664),(1794,1126021967331369107),(1795,9408974522701309378684),(1796,9408947490659057287334),(1797,138002401026172),(1798,9076838541684244783250),(1799,69827377766429),(1800,954846687443263509),(1801,9408947465916823945366),(1802,9445881518899301408958),(1803,959377234703130777),(1804,75565759788164616591442071),(1805,12961311753933235796061965935391670276),(1806,7084364974254185283648),(1807,572024229395415071),(1808,9445881521099733713071),(1809,1148555360443310255),(1810,120409074008211),(1811,65289853518020814125973636),(1812,81915763957782),(1813,9445777915215808602288),(1814,572024229798092847),(1815,119988322805685196995837956),(1816,1031438677367636101),(1817,117111142932627),(1818,124808865546388),(1819,1044961021926809733),(1820,563003285104205849),(1821,950359038251647110),(1822,9445881518900173562039),(1823,69827377872990),(1824,572010484829044798),(1825,69827377766485),(1826,9297843630118741057560),(1827,3837359656632179630088),(1828,119688268377361402070417474),(1829,842259451914379404),(1830,35737148063761),(1831,436899746289295377),(1832,9408825884121054503059),(1833,1108016365787996323),(1834,283744370790965256),(1835,824257699868868660),(1836,127008962560183),(1837,1112518865903722660),(1838,1062946280693801093),(1839,140754468823213),(1840,486445391383437348),(1841,563003285439946777),(1842,1144042962843959422),(1843,3837377684774920298501),(1844,17181941886),(1845,75565907425167600715538579),(1846,463926292661215268),(1847,628930063622343284177279025278),(1848,9224435015574619676847),(1849,16980123821),(1850,32439150026777),(1851,8389353557),(1852,563005484933226569),(1853,140204578537530),(1854,140754468831358),(1855,71335183677956398759051412),(1856,1062977070777917636),(1857,999919527893885085),(1858,633902377437122854559646195846),(1859,986391133268639884),(1860,1135037412856406140),(1861,9297974259800998035580),(1862,1135037413594972284),(1863,2576175535202539453846769914593296),(1864,68726725288013),(1865,68726255525965),(1866,25994783020972103023345680),(1867,10256777032144664076296),(1868,140754468946155),(1869,1139541012484030646),(1870,16980590785),(1871,563005485268770889),(1872,16980476097),(1873,15089873544343584096289),(1874,720662261975359621),(1875,12027664489611946131464),(1876,1148549307223376006),(1877,9224358429639325401245),(1878,986392784549593245),(1879,6899875013320668119180),(1880,633902378359595173931130159238),(1881,1108004270019068039),(1882,140204713132261),(1883,12953501748),(1884,100067706183826),(1885,1652863947285708816),(1886,69827176415279),(1887,9408947487359112798391),(1888,70730204146716229030150216),(1889,1148544913740734662),(1890,17181941995),(1891,140750441922720),(1892,83015275585544),(1893,9445881513402145833161),(1894,9445881513402145972425),(1895,1148555359436939479),(1896,9224480048271284650147),(1897,70730646931626592939688038),(1898,1053968771273293926),(1899,8634058123378244501636),(1900,1053962173263945860),(1901,1053968221517553861),(1902,1130520617612173365),(1903,1053965472738410592),(1904,1053962173935091798),(1905,1126021967331909786),(1906,70730720768154582065520804),(1907,120410818641989),(1908,3837341646082565283910),(1909,959382182841344148),(1910,140203236311206),(1911,9408979023553500029150),(1912,7231862348606625382533),(1913,619044377030187124733630783666),(1914,9076843046385531412643),(1915,1153052362330144913),(1916,1053967671761666148),(1917,619044376439724661944037318790),(1918,118211795460249),(1919,12818325536),(1920,1040423333747884166),(1921,9445881518900173824215),(1922,8707894651364685750405),(1923,1148522371134759059),(1924,9408947493956786774206),(1925,631424986976139913709242269847),(1926,69823915664426324584898696),(1927,9445881510651353235601),(1928,941309501624598596),(1929,9335160516013486391474),(1930,999919528095211677),(1931,16980590765),(1932,572010485164548127),(1934,572010483352559645),(1937,69825498456095),(1938,8275530160971079356256599788601372),(1941,7379400247656378327068),(1942,8486403079599613861916),(1943,16980590821),(1944,117656267792451),(1947,16980418747),(1948,3837386685926861209608),(1949,864790645331607616),(1950,2435177404755278446596),(1951,237708063994631475549702422552),(1952,47833453600787),(1953,1765480330611736622),(1954,505136059878268190525427335292),(1956,53332622581777),(1958,1139540462594072724),(1959,8449581680390435315910),(1963,423386199232077855),(1964,972888033719361672),(1965,116004785676358),(1966,887268507200036900),(1969,8449581680389965529241),(1970,468429891147571245),(1971,837769594772398143),(1973,57430876315705508573118611),(1974,7932942211147155800211),(1975,9335119974269716103252),(1976,2211032740610387058739507630325764),(1977,1026932878649893005),(1978,16980074669),(1980,139103590588564),(1981,1139548709467193402),(1982,815249400699977861),(1983,8191327264457341788313),(1984,75565907348601459046580370),(1985,9335160513813053661347),(1986,138546988474418),(1987,534854480056560543610554261638),(1988,1139548159309512768),(1989,9335119977568653639776),(1990,14647012061240868757508),(1991,8523472958),(1992,12215066676),(1993,842269349196890252),(1994,117658012532788),(1995,116558500888628),(1996,463926291520135173),(1997,1787965339506868228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc38485011cd5 0x5e452d8e4b01d6 0x6461288ac08057 0x27720d9c1e90f7d) (w 0xb14480433785d2 0xf5c282806d0a03 0x27d2010c0210ec2 0xf741ef830903b2)) (q (w 0x296e27484c68b17 0x2b061f983f70c79 0x292a567c54f1831 0x1a3c61a4a4b8ce2) (w 0x1ab4593862e967f 0x369a593c7910cda 0x2dfe12d8b698f22 0x5160a2817301d5))) (q (q (w 0x22bc6908d251715 0x39ac3a1801882e7 0x30e2645c7451833 0x3aac66c4c9d8062) (w 0x5e442f4c9f9c16 0x2a6c0d581a500f2 0xa744ec81a6995f 0xfdc30f4cb9872a)) (q (w 0x243c4174cbb87e2 0x232408b855a9a2f 0x337e0ec8cde8ab7 0x30626d3c1b117f9) (w 0x21e4735ce4b00fe 0x2a6c0b9825f06ba 0x2e2a78dc8af119e 0x81c5454f1f84be)))) (q (q (q (w 0xd743a2817d034a 0xcec54d81731e36 0x1d7a78dc8cf10d2 0x447604f218d7e) (w 0x1ae462f4ec18032 0x6ce0ec81b298bf 0x3c9e741807f18d1 0x327a53ec6b514f9)) (q (w 0x2a6c60b855b168a 0xa4a2adc8c90676 0xa4e395872d0de6 0x365a794c3651115) (w 0x224a799c3e503d2 0x27d44ef4f3586da 0xf741ef85b505d2 0x165c3918ba10ed2))) (q (q (w 0x31124efcbbd0b0a 0x277c1ee8c4585d2 0x1c8c3b480210baa 0x12bc64e835293bf) (w 0x11c0a480a29e8f 0x3d4619883529e97 0x123c43c4f5381f2 0x2a12247cd5317ba)) (q (w 0xce46784a858c12 0x3d562598f7299e3 0x3a22746c6ad1d19 0x18544c94e898d6a) (w 0x3bd638e8ef49327 0x3c0a709c7191c25 0x1c5c7844f038e2e 0x181e38f86069e13))))) (q (q (q (q (w 0x3afa4edc60d13b5 0x1e2c7664ebf8e32 0x3d660308f589d9b 0x2b1a6b8c5571ae1) (w 0xd140a24ac78682 0x307e3348c1e828b 0x3daa1c7c717071d 0x2c40a4f5f8692)) (q (w 0x39be54d8e6e902b 0x3ac2585c7171615 0x1c746b14eb18e32 0x340e1fb8d029ac7) (w 0x2a9a115c3430455 0xfdc7b84f618f22 0x3d1e1f88f469ed3 0x1d7a149c7230525))) (q (q (w 0x1cd45274f6b895a 0x1e2639a8788949f 0xada7b8c7931859 0x19746fa42b78e52) (w 0x3da625f8f689beb 0x27d278dcf1b115d 0x2cc6d349f58612 0x2a126d3c3df07ba)) (q (w 0x51c7b646638cc6 0x4400d8cb4950b 0x3db60bc885a996b 0x3dce0d5807910f1) (w 0x63c0cb858702e1 0xa143eb8c8900ce 0xe947a980fd03be 0x5c637a8c9880cf)))) (q (q (q (w 0xa1638e827706c5 0x26223ebc7eb10b1 0x22527bbc65b0cae 0x22527cec12d0236) (w 0x2bba7cfc1190252 0x3e861a08c171d5a 0x147274dc6b31d35 0x1c243a187451db6)) (q (w 0xff44ed801a9f47 0x13e476d85250246 0x3e9e11a89ec9f4b 0x34da7d4c04107f1) (w 0x106c3378a6d154a 0x136435b8cda954b 0x1594277852c99b7 0x29fc08c83f89f57))) (q (q (w 0x29fc7134fad8a3a 0x464094801c9c4f 0x3ec635b86ee9f5f 0x6aa7d9cf4913b9) (w 0x3a245964fb58252 0x147a64fcead193e 0x180c31e4fad9f5a 0x1d1476d4fb78cea)) (q (w 0x3eee3a287129f73 0x134a7dec6af0c5d 0x148a412c7bd104a 0x1d0c61e4fbf9eaa) (w 0x1a7434a8822987b 0x3f0e253881e9f83 0x3f165738bbd1b82 0x40c56d840705a5)))))) (q (q (q (q (q (w 0x3f261c681a89f8f 0x1f1a7e5c5811f81 0x158c76d4fcd8676 0x34327e8c6391f9f) (w 0x2b9c5de84a70aca 0x3f4e35786389a1b 0xfea7eac23306b1 0x3f665188fd78692)) (q (w 0x3f627edc05108b1 0xe8c4ee4fd99f06 0x18447134fdd874a 0x306442d4fdf8e1a) (w 0x3b627f0c8e71536 0x3b6653f851d082a 0x349c5fc85970b15 0x3f8e2cb88189a4f))) (q (q (w 0x285605783091429 0x248a7f2ca751369 0x3ca27f3c36514ea 0x3dca1b3c34d06ce) (w 0x80c08f81131536 0x248c4678d1f115e 0xd9c44689191ece 0x10147b241139fce)) (q (w 0xd9e53a898d120e 0x39141b3865d1439 0x3f245ad43679fca 0x2c020803f1592) (w 0x1fc66d80a5085a 0x1a5c3488fa11b2e 0x1d3473b88870d1e 0x229c44487231a3e)))) (q (q (q (w 0xe6c4498899111e 0x10b608983670742 0x340c37e834f0c45 0x13a42028b3d0216) (w 0x10b61b6842c967b 0x10b45adc36d1139 0x2fdc1e98dd8885b 0x1d0c3a2891b1902)) (q (w 0x165c101848f167a 0x2ef468a8e77115e 0x19742028d1f0e46 0x3d9c48a8923119e) (w 0x2234489891911da 0x44c1cd8367085a 0xd9e1b688a28227 0x44e08983d3923e))) (q (q (w 0x32e2216cd1f114d 0x22540098b3d82f2 0x2a6c03f8cdb0832 0x222468f88871f42) (w 0xe84447839b14ea 0x2fde44e88a7111a 0x6ac20c811110f1 0x1d14640807f19b6)) (q (w 0x80c54d848f0e86 0x29d44678d1f115e 0xe6c1b68f671246 0x123e1b689188223) (w 0x4460898bf70222 0xf4a089c36d123d 0x8444e41118222 0xf4e3b083d7023a))))) (q (q (q (q (w 0x2a0444441118222 0x13741ac823d0ce2 0x2fde7088dfb112e 0xe841e98f61111d) (w 0x1e445494cb98222 0x32e61b68cb89527 0x8f43388a81119d 0x37ec48984dd06b2)) (q (w 0x3d847b34a818212 0x4441e98cb91c8b 0x32e65ad89188223 0x3f26009800b1129) (w 0x2264449811113bd 0x7c27f2c36d114e 0x2cc64d830d0fbe 0x1da41ee83df05d2))) (q (q (w 0x2dcc15d8e6c8fbf 0x2fde5fb83d29cdb 0xf7c1a886f51935 0x31d4444823d1e7e) (w 0x1e441b2888b17ee 0xf4c2ea88991146 0xc325fbcfe50222 0x1f743f981f10116)) (q (w 0x8e4120823d173a 0xf741ef8deb0166 0x31d46f5823d11aa 0x101468a87910baa) (w 0xdb45fb41f18cba 0x1fce2c28cfc8fbb 0x347c4918a811f21 0x243c48a89de9503)))) (q (q (q (w 0x7c47c84bf79246 0x22bc5fb8a931226 0x1f7444683d31502 0x31d446641118222) (w 0x44448f41f18f22 0x29d44d841118fba 0x4460888cb88fbb 0x121a540c4171fa5)) (q (w 0x336c03f8425167a 0x10964308a9b1f42 0xa62549cf8d0f41 0x29c54980010476) (w 0x3f0451d881d0fe2 0x3d4c5738dc107ca 0x2ef42c2859713ea 0x2cf611d83588fe3))) (q (q (w 0x222a5fbca930216 0x109444483650fe2 0xe941d1888f111a 0x4441e9839b0742) (w 0x221c45388991126 0x224c45389df085a 0x27cc44744259132 0x8cc5bf888b154e)) (q (w 0x4441e9879116d2 0xdb44874425884a 0xe941d087f1085b 0x3e423f8c4250746) (w 0x32643f889df86da 0x248a3f8c723084a 0x17140c24b7f86da 0x2a6c24a8399183a))))))) (q (q (q (q (q (q (w 0x11044388017068e 0x192450d827d0db6 0x1ba45258a530602 0x156426e80631676) (w 0xc7412b86b10cda 0xb7c03c8428830b 0x61468f88af1bb2 0x1ac412b831d181a)) (q (w 0x1d841b68869119e 0x1fc41cd81110cda 0x37cc1e9842516fe 0x2ff20c2c4250742) (w 0xf7c18583091936 0x17543918d1f07ba 0x6143918c9907a6 0x4247a38ad88733))) (q (q (w 0x248c1b684248c93 0x347c3ef43998732 0x6141e985d50e46 0x6162128b7f0732) (w 0x30b21ccca9b10b5 0x2a5459347df8cd6 0x61408883d30f22 0x294e134863e8fe3)) (q (w 0x322a259c4b316e9 0x392c1038a8b00fe 0x219c1a48179195e 0x69c0718f26952b) (w 0xa740bc89d9152a 0x1fc02082db10be 0x3ab46348cdb1bb2 0x16944768341182e)))) (q (q (q (w 0xc743b487670736 0x31d2071ca9b10ce 0xb2c1af4b278f22 0x2cee08b8f5e8597) (w 0x69403f80731e89 0x27640d04b758352 0xcec1ca829d06be 0x307605789dc8343)) (q (w 0xb2e19d82cb0729 0xd7a19bcca3066d 0x94c1af4c8b8492 0x1da419b876a9947) (w 0xf7c1b28e44866f 0x1daa67ec02103be 0x82650c2931942 0x192447c4e459ec2))) (q (q (w 0x2bc18689dd0fee 0xf940b283a50746 0x19260ef80fd07be 0xf7c632817100cd) (w 0x19e07e8cab03be 0x5c66448cdf1c99 0x2c9c468872f18f5 0x32ac6504c7b9f1e)) (q (w 0xa4456b4f279f1e 0xd9448542918666 0x33ba6d8cdb10522 0x36c423a847d0b42) (w 0x1d1c0d9882d1e4e 0x175463d83091f1e 0x841ef80b303b2 0x391467e845107ba))))) (q (q (q (q (w 0x192403388ee98f7 0x19e63d8e45191e 0x8cc11e8b691271 0x23bc5938b1d11a2) (w 0x3284148884c8c93 0x23cc0f880b305d2 0x3e3c1ee83df0ed2 0xe843978aaf1952)) (q (w 0x391463d80670c92 0x19e01085d50e8e 0x7c60338d1f0ac1 0x305c426ce8b193d) (w 0x232449188e91676 0x2bc7ee4b3b8676 0x326263dc3e502ca 0x4cc59d8c7b0e46))) (q (q (w 0xe6c0f8806702be 0x213264fc3e5060e 0x2cec60b81a101ca 0x2324441892311d2) (w 0x156c47440e58676 0x1c8c4d241a19246 0x21a413d455b9932 0xd94165829d115e)) (q (w 0x9ee12982df05ae 0x9ec165c365119d 0x394573827b8d1e 0xc1c4ee80ed014a) (w 0xe6c01083e5193e 0x19c2ad83a3074a 0xd9445740e583e2 0x9341b28172909b)))) (q (q (q (w 0x1a3c1658253063a 0x3940e981a115ce 0x3960f880670736 0x27d40b9c365121d) (w 0x2af20f8c3e50343 0x7a46768ceb01da 0x29d42c2859703e2 0xe8c1d28bbd1b82)) (q (w 0x39419d80670ab6 0x217a072c0670ac2 0x233454d8e5d152a 0xc1c0768103115a) (w 0x156c01083e518f6 0x2b9c34780e500ce 0x22b465788cc83e3 0x2c7254ac0ed0206))) (q (q (w 0x38c4564b3b993a 0x297c37e8b3b119a 0x210c3b38cad09d2 0x337c3e186770cea) (w 0x7a454a8cab19da 0x842ea81f103a6 0xe8c1d280670ab6 0x165c2c2872301ca)) (q (w 0x38e573868f177a 0xaec4fa8b1d11e5 0x2b9c033855b07ca 0x7c65de85970b0a) (w 0x33b408188f31b2d 0x38c6e081f103d2 0x156c5de85850b2e 0x3941d183a500ce)))))) (q (q (q (q (q (w 0xf940578b7a81c7 0xc459d8d9d19be 0x2c746328ad9065e 0x156c48389790206) (w 0x39407181f180ce 0x7c468f83a50746 0x38e1d283a301ca 0x277453a8abd19d5)) (q (w 0x19d467680ed0676 0x1da42c2859705d2 0x156c3918bbd15ce 0x7641ee80b300ce) (w 0x19c2b080e307be 0x2a5447989f481cb 0xba433a8ced0206 0x2b9c3b485850b2e))) (q (q (w 0x19c2ad8723177a 0x77c0e983dd0166 0x39407183df03b2 0xc241498336952b) (w 0x241c4bc81f10206 0x77c0ec80e5152a 0x38c1ee83df0166 0x19c2ad80210baa)) (q (w 0x3cca072c45101c7 0x7c61d28dc113ea 0x2b6463d8b3b19bd 0x394477810318ca) (w 0x2ef42c2859703e2 0xe841d18929127a 0x39607180670ab6 0x165c17481a113b9)))) (q (q (q (w 0x1c8c5de87690b0a 0xf7405980670ab6 0x68607283df03b2 0x1f541998c6706f9) (w 0x6cc07981010f42 0x1dac1748f2719be 0x24f44bc872f0ed2 0x19c2ad80210baa)) (q (w 0x77c1ee80b301c6 0x8607283df03b2 0x33b408188f31475 0x16142cb867505d2) (w 0x2ef457381a10ed2 0x2cc0ec80210e46 0x156c07283dd07be 0x20041d6402180ce))) (q (q (w 0x1d32033c377105e 0x3b41cd872504f6 0x19c47d88d481c7 0x29407180ed0b2e) (w 0x1d4c252806681cb 0x38c0728bc719de 0xf941838e77014a 0x247a033ccb70042)) (q (w 0xcec5a780e386ca 0x6863c58ab081cb 0x238c47081f18e82 0xd9468b427b91d6) (w 0x1fd413d80e51bfa 0x3941654293861a 0x3b473b829281cb 0x165c2058bc68527))))) (q (q (q (q (w 0x3b407282930597 0x841f28adf1b66 0x19c04381b70376 0x12943d240678736) (w 0x1d4c5e38cef0e4a 0x27b2072ce770e9e 0xa4e73b8acb044a 0xf94199cc1d02c9)) (q (w 0x19e0338cbf00ce 0x28ea19bc6970ea5 0xb2e73b8dfd0596 0x19c228c2e707c9) (w 0xeb4072880480cf 0x287c3798a1681cb 0x25a2033c0670fab 0x1fd64b6897d0342))) (q (q (w 0x37443bd87191235 0x2eb45a982c50f16 0x1fd440e87a1042e 0x3704158833b0722) (w 0x163473b80f30202 0x2d4a080c15f0b2e 0x2b7c08047f58e82 0xe6c58d81b70376)) (q (w 0x1322080c7f506ee 0x104413586cb089e 0xa4c3f48857101a 0xf54241881d0046) (w 0x6dc1f8816302be 0xaec15a8b1b178e 0x1d4c378869d0d32 0x39dc6e081010e9e)))) (q (q (q (w 0x19c010830b06ee 0x1d4a033c45107ca 0x1a246a841018d3a 0xb04014806a84d7) (w 0x8bc38940298586 0x1dec1c88503175a 0x1ae3a08ead1aa6 0x3994422807f0fdd)) (q (w 0x2f741518ead1aa6 0x2112117c8eb1196 0x39bc0d380df024e 0x232c7328a9b00fe) (w 0x1d043a1874511d6 0xb062cb81008527 0x72161c9691475 0xb121eaccf51d4a))) (q (q (w 0x3a92227c39b0342 0x21740518451824e 0x1c6458d822b05c2 0x113c48d814d1836) (w 0xddc0a98d5302ea 0x113e19d839b0726 0x132664181a11181 0x77c0e98021089e)) (q (w 0x19c0f681e903b2 0x113e0108b530736 0x9942008c0f00d5 0x55448f85110f16) (w 0xa456f868f0d32 0x208c41f87bb0b72 0xcec282890f105e 0x39dc27485270562)))))))) (q (q (q (q (q (q (q (w 0x124a014c2c11b82 0x8ac05182ad08a2 0x74c0148c1b0e32 0x149c0a683910562) (w 0xe4c0ba8d5302a6 0x8ac1ea40298676 0x21f448e80a30e32 0x74c6a981750052)) (q (w 0x149c19d8393029a 0x34cc156402982a6 0x320c45787190456 0x7640ef80210052) (w 0xe4415881ed03d2 0x149c19d8393029a 0xbac0108b5302a6 0x842278b1b05c2))) (q (q (w 0x7a40ec83770736 0x843fa806707b2 0x359c6928b448053 0x1fbc42e406b923a) (w 0x306c56480730342 0x2f741c882a300d6 0x3ab46a9839302ea 0x6aa132c2930676)) (q (w 0x2b24039826519ea 0x2f74151806b1836 0x3ab46a9817504f6 0xcec14983910726) (w 0x7b401082930992 0x20da035c1d303be 0x1c6411580a308a2 0x5d46a988cf1836)))) (q (q (q (w 0x3dca115c33b0726 0x8ac5ee83651a4a 0x53442682931aa6 0x2c6c170806b0a4e) (w 0x7a40ec837702a6 0x77c01482930726 0xe6c010806703a6 0xa4c1c8822f0676)) (q (w 0x19c0e981df0052 0xa619d839b0042 0x3df2033c5a51b69 0x15dc51e406b824e) (w 0x36040f889948457 0x844d484bd097e 0x8be0f68cb283e3 0xa41cd81f11332))) (q (q (w 0x7c65808be28053 0x320403986b71401 0x1b5436782c70146 0xe6c0d0426590d2) (w 0x9ee014890a8343 0x37044fa8cfb1475 0x38542e382648527 0x9963c5877d0ef6)) (q (w 0x1cc00d81d10145 0x53c150829b033e 0xb5c16f819d1a4a 0xc746ec835f1a42) (w 0x53e457886904a6 0xa4c46782650e0a 0x2454457868f0b2e 0x39dc3a6874f121e))))) (q (q (q (q (w 0x1ca41ce839f1a1e 0xe6c0a981a104f6 0x308448e419d8052 0x6760ce819f84f6) (w 0x1df43bd85c71d51 0x8407241d18f16 0x6ec6d940e58b1a 0x7b466182e701ca)) (q (w 0x12f46c0899481cb 0x9ee03a81f084cb 0x845a983650339 0x1c245568384833b) (w 0x276214dc5c30dfe 0x13643bf85f50daa 0x1b44023829a870b 0x1e2c2e1877f070a))) (q (q (w 0xa6c3ea88ae8537 0xf5639e873f1902 0x1dcc46782c70dd5 0xe14149868f0b8e) (w 0x343c4578e770e9a 0x21a4487849909b2 0xe741cf8c81122a 0xa41cd878b1216)) (q (w 0x67439e873f0e42 0xa6c3ea88b08053 0xd94014419d9cf6 0xa41b2819e8053) (w 0x1572014c02116a6 0x1d603a8c4903e2 0x23e447982cb1205 0xb0e4ca82c2833f)))) (q (q (q (w 0xb2e4768e631239 0x190c31f844b0869 0x336c70a8c808897 0x233c3398c0f0f16) (w 0x1a3c16989ed123e 0x8cc01884010c3a 0x22bc58e8ad90e9a 0xcc42c285970b36)) (q (w 0xd4c5d986f5065e 0x23b448a890f0206 0xa416580290736 0x11467568010889f) (w 0x311a264ce7713d9 0x67c46686b10cd6 0x23e418382e713ea 0x140e73b80a511e6))) (q (q (w 0x28a40e9827b1159 0x126447b850307ca 0x241463481b70866 0x1b443678d8115be) (w 0x25427188ff0b4a 0x3854558877d0ef6 0x1c641cd878b03a2 0x9ee0148867089e)) (q (w 0xc62281cd0f1159 0x4cc1b182871602 0x16942e3877315be 0x1e2c14d838511fe) (w 0x31a438588670e32 0x23bc281873f0e7a 0x113c1cd827b0e82 0x6bc65f427b8052)))))) (q (q (q (q (q (w 0x14460dd8f568a07 0x9923b9c3410509 0x3f1c1224265897e 0x202c1d68411011e) (w 0x245ce88010fc6 0x1d34018861d0f3a 0x2c742818d8f15b2 0xcb419783310b2e)) (q (w 0x54c1a98bb30dea 0x2608180210a0a 0x23e4072424584f6 0x308401482451202) (w 0x39601482451202 0x1a3c169896b11c5 0x2b643a682330062 0x166c49b88c3163a))) (q (q (w 0x2ecc37a832d0b2e 0x21f44cc810306a6 0x3ec213dce6312da 0x392191c4db0646) (w 0x113e122844f04f6 0x1eee0e485770b9d 0x3947318aaf126d 0x396122844f0e82)) (q (w 0x19cc66d8ead1cc9 0x100416989ed11d6 0x232c58e8ad90062 0x166c195832f0662) (w 0x2ecc63285850b2e 0x271c081897d1352 0x2422122c0211cc6 0x8401480e50012)))) (q (q (q (w 0x1cd43a0893c8013 0x246f289228053 0x241c004856081cb 0x8546f142d38012) (w 0x6465a444f8042 0x1f8e275850e8fab 0x248a169c44f05a5 0x1d466c47ef8012)) (q (w 0x138c3bd8e150d9e 0x7443c58095040e 0x1c6444185270a0a 0x1fd62d28ade80eb) (w 0x26f23eac4970fa9 0x2dea0d0c0090342 0xb9c281880190d6 0x21ae1a983e5065a))) (q (q (w 0x840d089c503da 0x244d282d30206 0x296c30d84108343 0x4cc3b989cf0c7e) (w 0x7b42d0856515be 0xbcc17782e707ca 0x200c41c880b075a 0x32c40188b3b173a)) (q (w 0xcc449e8b1d15b2 0x2dbc37c832d065e 0x25e41cd802106a6 0x40c00484e90a22) (w 0x1fbc0c481a105a6 0xcb417388008823 0x269401083531452 0x13a428881df0012))))) (q (q (q (q (w 0x104446481a10206 0xa20d0c00905a6 0x40c00481a11406 0x136c6fb41a185a6) (w 0x28c7568e89058e 0xe4c0ba8391053a 0x40c010886a8823 0xa1c14086ee8c37)) (q (w 0x186c169428786c6 0x85455989990fdf 0x20061cd80210342 0x20041698cb30c35) (w 0x27e435f8cb49003 0x306c13f82810146 0xe4c0ba8f071c26 0x1fba435c3910546))) (q (q (w 0x270a3f7c801132a 0x4ec0b0844b1be2 0x1e8c3d487d1102e 0x2c7401882f305de) (w 0xcbc1988b431636 0xd4c37c86fb065a 0xb4c081896d1332 0x1fbc0f681e903b2)) (q (w 0x112e1cd81a10042 0x3b841b18f211aa1 0xe441c98689029a 0x1c6449a8e150ef6) (w 0xd4c48d832b065a 0x54c22587871566 0x85416981030736 0x173a225c0210342)))) (q (q (q (w 0x9ac3c1877b0f0e 0x1c645638ead10d6 0x2afc70982730682 0x12f425f8d808d13) (w 0x2afa3e8c61b0f47 0x742135c6b504d6 0x3dac76f47ef988e 0x1b3c13582870fde)) (q (w 0x1c641a0899f0ef6 0xe4a135ce130502 0xd0460d826b0aee 0xb4a135c7190efa) (w 0x31d2140c44b0fa2 0x1a2464142878f0a 0x9ae0f6826b0f0e 0x4cc1358649126d))) (q (q (w 0x20e42d0856515be 0x363c56c8cb11676 0x3941a9832d16de 0x13a414081df03da) (w 0x14140a9844b0a4e 0x40c1a680090736 0x840d0821505a6 0x68635988bc81cb)) (q (w 0xd9401080e51249 0xa060f6861a84d7 0xa02169c1330509 0xa0601080e51352) (w 0x2cc2225c0211249 0x39400489d30502 0x1bc4e942818042 0xa04010800901ca))))))) (q (q (q (q (q (q (w 0x394010826b1212 0xb0473b89f48013 0x2472135c3dd01cb 0x1c5c558877d00ce) (w 0xa063c5891c80cf 0x248c48d89ff00ce 0x1b3c6b340678012 0x170c4ec89fc89d3)) (q (w 0x168648d88af10d2 0x168430dc9ff1239 0xf1c0048869156e 0x192600489fe8b43) (w 0x316230dc0090c35 0x1de43678ccd1dc6 0x2ee2344c7170b86 0x2ac418181c713de))) (q (q (w 0x74c3c58dd10d12 0x24d4324893707be 0x2712344c00907ae 0x1e2c30d47d193fe) (w 0x1a2403385a10c37 0x74c3c58ccc80cf 0x24d449b85c307be 0x19c3a08e7b13fe)) (q (w 0x2ac448d40678012 0x10fc4f88c808b43 0x33a476786cf199a 0xc0c1e789d90396) (w 0x22bc38b85c30ef2 0xf5c2d0891b10d2 0xe122d0c06706ee 0x21a44578c810b86)))) (q (q (q (w 0x168439e873f1236 0x136450386ea870b 0x32043a6868f199a 0x1dd43bb868990d2) (w 0x168439f873d070a 0x27fc48e80670e52 0xa6c70340678012 0xa6e38b8ab11c2a)) (q (w 0x19e30d80671245 0x73c665855d0be5 0x33c4039814f0146 0x94c72e82e105be) (w 0x356c3a6868f13ba 0x394467878b1e36 0x245443488af123a 0x7a40f68307121e))) (q (q (w 0xf7c1ee81d303b2 0x149c004850502a6 0x19e1b2892300ce 0x32020a7c3d51561) (w 0x27640e38ccd1dc6 0x1b3c36a8869079e 0x53c2e183d71ba2 0x1cf43ba8688870b)) (q (w 0x53c1c287210e7e 0x1b920a7c78b0b86 0x27721c2c6af0cd6 0xf740ec81e901ca) (w 0xf7a1eac00907be 0xf2427445a18012 0x1d044cb8ab11ba2 0x53c2e185270f16))))) (q (q (q (q (w 0x170c2d081d3199a 0x16942f9414f8f16 0x248448984331b02 0x157448d85a103a6) (w 0x22ba274c50502a6 0x40c6fd414f829e 0x23b4489891f0c37 0x53c21e84e91776)) (q (w 0x16fc640414f8f16 0x233c6658cdb17c2 0x40c56c80e50802 0xc1c476890f122a) (w 0xf7c1ee81d303b2 0x22bc00484dd0f16 0x53e03382cb029e 0x180c3a78fe30e99))) (q (q (w 0xb2e73b86f10bfa 0x3941658dff07a9 0x196c1ef83dd03b2 0x23e447988f7120a) (w 0x1b3c3ea43d58012 0x1c4438484fd1ba2 0x27741708f4b0a8a 0x27f42fa858b09b2)) (q (w 0x1c645fc85850b2e 0xf742e1878b087e 0x241ef81e903a6 0x1d04196819c89d3) (w 0x21d41e58eb118ca 0xf7c0e989fd09d2 0x6762e1878b0012 0x672274c3f115b5)))) (q (q (q (w 0x2427483df03b2 0x37fc2038d9c833b 0xf7c56d81d903d2 0xf7432d86f9065e) (w 0x26544b4898718ca 0x676004819d1376 0x24ec4408ac911cd 0x10cc699892c880f)) (q (w 0x349c73d84070faa 0x1bd419684bd1e5a 0x13646328d810656 0x17e462485a50b7e) (w 0x241ef81d30be6 0x149c2ae878b0e32 0xf542828153033a 0x33a20cec3d509d2))) (q (q (w 0x16406543d58f16 0x2b246a9885f00e6 0x1ca447783c51536 0x233443388ad0e42) (w 0x19ac6ff819e80b3 0x1d3434786ef0caa 0xc1c07282cb00b2 0xf740e981d903d2)) (q (w 0x23e4479890507be 0x119c37740598012 0xc430e880e81cb 0xcc458e8ad90e9a) (w 0x165c63286f5065e 0x67e081844317f2 0x67c1f88a5f12d1 0x241ef81d307aa)))))) (q (q (q (q (q (w 0x1e2c55c419f8206 0x1e2c0cf80588597 0x31a202cc19d09ba 0x3b3c7818ccd0e7a) (w 0x676368878b0b86 0x297c2f981550fe9 0x23fc5dd8903080a 0x74c0ce855d087a)) (q (w 0x23dc3c5850502a6 0x2f9a0cec00907be 0x240ce84dd13d2 0x1d044b5419d8f16) (w 0x231443f88e51272 0x187434782bb168e 0x2c7456c874d0466 0x31941ee86f5065a))) (q (q (w 0x1640ce81030012 0x24da02cc14f00ce 0x319413d832d0e82 0x53c02c86491202) (w 0xa6c4de405980ce 0xa449e83c500ea 0x54c632878b065a 0x23243e889071246)) (q (w 0x166004806700b2 0x31ba033c1c1079d 0x113c02c40758d46 0x53e196890a80b3) (w 0x16820cec20713f9 0x16602c819f83be 0x70638c83cb03a1 0x28620e8c4e115e9)))) (q (q (q (w 0x2adc710427b81fa 0xb941ee429b8146 0x112e02c844a85cb 0x242d081d904d5) (w 0x8402c897d1352 0x112e1b2844a84d7 0x8cc34789f90145 0x2c743a682e10786)) (q (w 0x249449f89dd048a 0xc1c0ec81e911d6 0x168413586f5065a 0x112c4848c6507ba) (w 0x232c44289a90012 0x2602c8021033e 0x274c3248b3100dd 0x2601080590012))) (q (q (w 0x8602b82550085 0x692021c2cd12d5 0xa3a02bc1a9017a 0x25cc31b40598b1a) (w 0x67e119896a80df 0x37a2122c5cb1b95 0x2b44742426b8482 0x112e2a38d34851f)) (q (w 0x259c19386af188d 0x113e36a86cf148a 0x1a64233c23d1cc1 0x162e156839689d3) (w 0x2eb22d0c2190f31 0x3c454945cb8c1a 0x164440e861d86a6 0x37043a687530dea))))) (q (q (q (q (w 0x1cd475a46498e4e 0x3afc2e58a788d13 0x1d322e5c4f902fa 0x29ec1a980ff0c92) (w 0x20742c0874e8c93 0x1dd61a88da10dea 0x1dde34e86950576 0x36aa30ecc390c39)) (q (w 0x330a3e8c81d0e4e 0x3bb2324c6490eee 0x3b6c7de477784ee 0x95c20d8c0c8fdf) (w 0x154c14747f58ce2 0x1fe2147c67109ba 0x21042dd47f98a8e 0x3d242f187cf0aca))) (q (q (w 0x3652400c0b70276 0xc6e10980970636 0x1aa45e5480f837a 0xae1a4802a902f) (w 0x376474386a50021 0x21ae12a80791cba 0x194c0d588d70145 0x3e4c00584230042)) (q (w 0x12424cbc25500f2 0x27663878345161a 0xd944f4c0091231 0x27c635786ee93df) (w 0x113a4fecca91b71 0x1df43bd8e150b8e 0x19b438c8741078a 0x15ac34e881e889f)))) (q (q (q (w 0xadc5388e750e9a 0x24ca503cdc10e52 0x26442ea8a07089e 0x237c57989b112ca) (w 0x19244d7444f8012 0x27a44f788fd089e 0x26d446f89651322 0x16047d3444f8012)) (q (w 0x17743ba80ff01e2 0x7b40dd850312be 0x187407f8a028c93 0x370432487a71636) (w 0xf94185830913fe 0xd9447e464983da 0x24643c589af0c92 0x259446f89b5089e))) (q (q (w 0x113e3b080091322 0x10fc2718f01071d 0x1fe416585ef037e 0x297438b8eb30896) (w 0xe3e2a385c309ee 0x193c34c8c351101 0x2eb41fd884f12c2 0xe44783828904fe)) (q (w 0x8cc12d824904b2 0xcec3a0812b1f9a 0x96c3368a0a8493 0xad46a0891f044a) (w 0x1d342ce86990576 0x1bec37986f70e9e 0x58c2978023009a 0x2c6c0db81bb0a06))))))))) (q (q (q (q (q (q (q (q (w 0xc1c185830907be 0x246c12488af07ca 0x1d8477f89151216 0xc241ee42259b82) (w 0x4ac5d28eb88493 0x77c48588af1f9a 0x18e2112c22503a6 0x96c3368bcd1db6)) (q (w 0x1a647e0891f0ac6 0x32a43a687ab0d1e 0x24541f2830b0612 0x248215ac729121e) (w 0x207c5dd8fab0866 0x1d3434c869d123e 0x10f44898dc10e9e 0x245448d88af051e))) (q (q (w 0xad40ef8869121e 0x175400482250e52 0x896227838f119e 0xad61f983f50a61) (w 0x187630e823b1b41 0xf5c3bac15306e9 0x2a2a112c2250ff3 0x89449149e980ae)) (q (w 0x27be06a86fc844b 0x3ae2503c1e91c99 0x284c4578fcd1e0e 0x1d841bb8b1b0376) (w 0x27f2505c39b122a 0x243c505890b1ab6 0xc2418581ed122a 0x23b44fec9ff1986)))) (q (q (q (w 0x2454467891d0c92 0x8942278761121e 0x3aec36542259246 0x128c30f4a0b8982) (w 0x1e2c4fe891c942f 0x192414049fd919e 0x243c3b089fd11da 0x89422788cf122a)) (q (w 0x27f60998e288503 0x19020d7c1af1ca9 0x311250cc4330cb6 0x1c8c3b483dd13fe) (w 0x28f639f857c943f 0xfe252ec73d1ae9 0x1d4a0a2c09b028a 0x37044724a5f8d32))) (q (q (w 0x1cd43ae4a799bfa 0x2ab634c8b20952b 0x1dac467839b1791 0x168c41d87a50e56) (w 0x3a0c2d285dd12be 0x31c42b184f902fa 0xea4468873b0eba 0x7b43a388db11aa)) (q (w 0x2c6a558c8df0312 0x178c65981bb016e 0x330c1738b8f1b22 0x2ace0f68595177a) (w 0x20143a787290759 0x17740dd8cb30f86 0x199c57c480583da 0x19b43db4ab98e32))))) (q (q (q (q (w 0x2af608d8b8a8f6f 0x36aa015c1190055 0xb9c6bd4ac79b82 0x3cea56fc7670eda) (w 0x151c6be4af98236 0x2efc3508c60963b 0x106c38684f91d02 0x23c40768fd49677)) (q (w 0x1c547044af995f2 0xbb43b44b438cce 0x2192176c3a706f6 0xe9e54d802b0252) (w 0x1cfc2df819d0381 0x27be30b89ee833b 0x1d3412082390f92 0x30844f98a03171e))) (q (q (w 0x1e825a2c32d0e52 0x27be724874d13de 0x441518abf1119 0x22544cb80791d0e) (w 0x3d444e88871536 0x265e07680cd01f2 0x265c4f6895b1d21 0x1c8439387231152)) (q (w 0xd4c120823913de 0x22246fe889906a2 0x224c5a2888f15e6 0x2a6c0158894932f) (w 0x227461c8887003e 0x2b2c68d8e490b2a 0x222444789970dea 0x22644498af3168a)))) (q (q (q (w 0x6aa4cbc8a107ae 0x1e4261833b101e 0x38d431b406b80d6 0x9443068a828987) (w 0x27be2df8eee901f 0x806664829d0401 0x2d163a985911039 0x3f344434b4f9b82)) (q (w 0x2a0c3838f2e96df 0x8f445188a70466 0x20625d2c40d1116 0x1d343a784a71f6e) (w 0x1096212889c9793 0x3222498c71d1261 0x22245d2830b095e 0x27dc1f288a71eea))) (q (q (w 0xea444781e71c1e 0x12be45088931132 0x2e945e5c65d1b35 0x1d7444488a30d1e) (w 0x229c39d8f751e5e 0x22641d4888f112e 0xf925d2c8a11126 0x37044fa881b0bae)) (q (w 0x16042c887231e46 0x3e7c2138b909037 0x22240158a9b112a 0x265c5de88a31036) (w 0x12bc44383d7174a 0x224c44c83a9111e 0x18ec4fd84251142 0xe6c3b9888c895f)))))) (q (q (q (q (q (w 0x223c2998e410266 0x10ec44f85ad0752 0x228444c88930862 0x1dce206888b095e) (w 0x1bcc1cd82d30a5d 0x1b0c2d68d2f0eda 0x1944327889f0e1e 0x1c7433482771262)) (q (w 0x1dcc25788a1084a 0x92c24642d3911a 0x182458789d5161a 0x1c4c19e8e26891b) (w 0xf72257c71b09ee 0x1c8c5d087691a1a 0x3b437c8b4c8cd3 0x22223b9c35906a2))) (q (q (w 0xe8433449319536 0x2e9627086ec969b 0x3ee2285c7250a15 0x21ac4324be18e86) (w 0xe9e54d802b074e 0x255a06fc0df0725 0x295c1d3486b80da 0x27cc49343a791a6)) (q (w 0x14d629a843c97c7 0x58a5f5c6ab17d5 0x2620f5c05103d6 0x1fc0d4838d02ea) (w 0x2fe63688e3c871b 0x10aa607c02d1b39 0x1cdc2918c010022 0x1f52215c7090e72)))) (q (q (q (w 0xff428e4c1d8e06 0x6c008801907f2 0x293c3ad4c45892e 0x293e2ea8b310aa6) (w 0x312620d8fd50c6d 0x3d8c586824b07f5 0x3b5a633caa50cde 0x352a63dc41d082a)) (q (w 0xa5a0b3c16701ba 0x1da433f821b01a2 0xbb40168ad706fa 0x2dd403c8c3a852f) (w 0x150233fc17d0352 0x1bf209fc4ff027e 0x4722a0c32d0e5e 0x13f429d8b070b92))) (q (q (w 0x327e57c8522993b 0x254459d841b0c72 0x39dc40e4b3b8ce2 0x1bf2160cdc10582) (w 0x207c30b8ca18ace 0x29c46fe874d094e 0x3194655c729065a 0x3d4c2644cad865a)) (q (w 0x32be0788f508993 0x1bf25c1c41b1705 0x5e44f44cb18cee 0x1c5452e49e98692) (w 0x148c23280e4996f 0x128479240e58a3e 0x3d2456f8e8f0f56 0xf944af8a2b0746))))) (q (q (q (q (w 0x16b479181ed13fe 0x2aa40b244658012 0x3ec0ef84a11553 0x39241358d9e997f) (w 0x32d2666c7231997 0x5f43ae8ddf0d46 0x273c39d8a6b02f2 0x11944dd871f199a)) (q (w 0xd041cd8caf1102 0x231c49083a11276 0x26841d283a3197e 0x9ac6d0446592ea) (w 0x1d9c364885314d7 0x37f434b881f0aca 0x273c3918ae7177a 0x32fc23289c31ec2))) (q (q (w 0x32bc00489a112ea 0xe8449d83a3074a 0x2fec5f0896a88cb 0x220430e88e70cda) (w 0x336600489b312ea 0xf9424082bb0d3d 0x20e44258cdf0b3e 0x244d0823319b2)) (q (w 0x129c34781890c2a 0x3514185840699b3 0x337c07680a507ca 0x25d46d083591912) (w 0xe8c00489b31342 0x336e1d0893b1242 0x17545de8ae719b2 0x24841d0893b0746)))) (q (q (q (w 0xcca66cc9750cd2 0xf942ce85890526 0x2d2c1d283a3177a 0x336446380fb03be) (w 0x59266cc9a112ea 0xe8c197835911ba 0x2d2c1a983e5074a 0x1d3246ec1df01f6)) (q (w 0x3b4a674c74f1f96 0xd0460b8f071d5a 0xff2676ca9b078a 0x1be38684fb00de) (w 0x424b9c97319b9 0x32c266ec6a10d5e 0x1d3c25384c90a0e 0x1a7a283ca03065a))) (q (q (w 0x1d0c76a4cb19096 0x1c844f54cf18e8a 0x33d4508863099eb 0x33d6196866d0e0e) (w 0x33c433687070fdd 0x33d449d87450e86 0x33ee10081a699eb 0x3ed267ec3651241)) (q (w 0x2acc4fb4d0d80f2 0x13e428c806e9a2f 0x348634c8da480df 0x14ba692c7170ef5) (w 0x154c7a74d278376 0x16043a54d3589ba 0x96c31c4d4b8e4e 0x354e3358ac49aa3))))))) (q (q (q (q (q (q (w 0x2a3a6adc58d0ea5 0x1cc03f8fe1156e 0x2a3e473888100f2 0x6dc05780251c35) (w 0x57c0b283df07ca 0xd4c197835903da 0x35d61b689209acf 0x35ee473823d1391)) (q (w 0x1cd43c28c7519aa 0x273a63accfd120a 0x10c42d4d959bc6 0x25404c86b709b6) (w 0x2a3c0158ced1536 0xddc44088e7080e 0x19246ca40438e82 0x26844ba87410086))) (q (q (w 0x33f448283d70baa 0x244d989d11242 0x3da440c4043914a 0x200429486fd0cee) (w 0x27747a480af02c6 0x29c43a685910b02 0x31d44e787290c92 0x24ec1968ca913e6)) (q (w 0x3fc17388c70086 0x359c1ef83e501f6 0x35d445281ed195e 0x24144d0897513a2) (w 0x67c473404399fa 0x33d440d868f19b6 0x24844408bbd15ce 0x231c03683a91276)))) (q (q (q (w 0x27244ba89a111ba 0x47445289ff08ca 0x24142ea83d70ec2 0x273a0cfc04319fa) (w 0x2724076819f1ef2 0x22944ff84651ace 0x10c3b0811d00da 0xf5c2ea89a112ea)) (q (w 0x2cf2021ccfd120a 0x1874563419f81fe 0x206e196838088cb 0x2a3e27b854b0a3d) (w 0x10e021836912a5 0x2482563ccaf1995 0x34347b640438086 0xe6259eca9b034a))) (q (q (w 0x8021ccc1290232 0x9ac40e41998332 0x332e54982c098eb 0x42c56c803106b1) (w 0x336e2ab8f6295b3 0x104c017803106ad 0x35d6397829699db 0x35d26cacaa71275)) (q (w 0x2da46bd4d9f8742 0x270c4f98233164e 0x365467e89050086 0x27ac6234b698f22) (w 0x33644e881c1064e 0x270c4408cf50cda 0x33f448288a50086 0x27a403f8cf09af7))))) (q (q (q (q (w 0x2cf472e885b1c96 0x216e44083991536 0x9044f685891765 0x32bc1a98359065e) (w 0x365607d86910d2e 0x254c6d8c3691241 0x101a6d9c8a50012 0x216c10386b719e2)) (q (w 0xdd4158831d167a 0x10c4e18cfd1b62 0x101e1bb8db31366 0x1e2c147865d1315) (w 0x8f434c89d11642 0x10c4e1888114ea 0x33f44828db31366 0xcb46558350851f))) (q (q (w 0x10c4d0897510b7 0x62467e89051b66 0x24ec1cc84069317 0x26cc14788e71316) (w 0x1abc76a428f9b66 0x6741938c471a66 0x1ca43c581c11276 0x19b466c8d7b13a2)) (q (w 0x220414789c919ea 0x26cc45280431386 0x36c44a983751b66 0xd4a0ceccfd120a) (w 0x36cc4d98d7b0dea 0x3ec6d8895306ea 0x2414452819d118e 0x144465f41c199fa)))) (q (q (q (w 0xd4c5a582e70df6 0x2742147c0fb1452 0x270c1c7839991ba 0x272414789bb0086) (w 0x254c0ce88c70382 0x33f448288a51b62 0x36cc4d989751342 0x7043c583988383)) (q (w 0x26844ba819d118e 0x241445280431386 0x67667e8db112a6 0x270c0ce8b69139d) (w 0x286c2fa40438086 0x16fc4f786d50dbe 0x24841b68042833b 0xd1c11583928087))) (q (q (w 0xd2411541c1802e 0x7045d68391072a 0x7063a0877b0efa 0xd4c08580f91995) (w 0xd4411c850681f3 0xcb46fd874d0216 0xda4434422b8e52 0x321c7a48cc2851f)) (q (w 0x17844af86c50b02 0x21d44418e3f1456 0x21940f685ad10de 0xe5600a80130016) (w 0x377c7568c23092d 0x237442a83998eba 0x21941ca836510ce 0x21d42af8443051e)))))) (q (q (q (q (q (w 0x10c37f834110de 0x2ee470988850e3a 0x12404d8093013a 0x2c009801d008e) (w 0x21a438f887b002a 0x3b46b3439582a6 0x2194036851f080f 0x4c00e886f10ea)) (q (w 0xda444280150016 0x24c04e8bb91c26 0x1c0c02380490136 0x219a1cac39510d2) (w 0x21a41ca849786ca 0x21841b5811c872b 0x2745dc8e13072a 0x11c024809b0126))) (q (q (w 0xdb4430439590d2 0x207c3018d088a0f 0x21d432d84331f56 0x154c525488190de) (w 0x2ef4253888110e6 0x6241cc888315ce 0x29142ea804b008a 0x24c04e809b0012)) (q (w 0x54009800b10ca 0xe6446e88548733 0x2194437887510ce 0xd9400a80130016) (w 0x12470988850682 0x1c7402186ff008e 0xda438f887b0a0e 0x24c04e8bb9072a)))) (q (q (q (w 0x1fc21cac8690136 0x141e43183998012 0x1fc600a8b4b1f91 0xd8643483610729) (w 0x6245de8fc315cd 0x2a74004886f10ea 0x1da4362876b0b66 0x4c00583af10ca)) (q (w 0xd8c1cd8723002a 0x12470988850682 0x1fc442a8669008e 0x21ec1cd886f1f92) (w 0xd041b183af10ca 0x221400a80130016 0xdb402380491c26 0xe547b08882872b))) (q (q (w 0xe544ff801c872b 0x21941b68fc90736 0x11c0248363075e 0x54009800b0682) (w 0x12547ba858a872b 0x151c2a28ae10ba2 0x245228a3509ee 0x12c39d836d1f92)) (q (w 0x219404e809b0126 0x2c1a08363075e 0x12470980150026 0x3f222c5c395008e) (w 0x21d400a8dad143e 0x219428385270096 0x220c00a80130016 0xe6c1d783950b16))))) (q (q (q (q (w 0x384c442836106c6 0x1240238bb90682 0x21a404e809b0126 0xe561b2886886c3) (w 0x27fc661839d1f65 0x21d4232832d035a 0xb5a2c5c72910de 0x20641908673055e)) (q (w 0x129c2c0858b10da 0x1d3c56388370d1e 0x169411984650e9a 0x3f242a2801d06a2) (w 0x28d46d684f70a8e 0x5400580470026 0x274025886f10ea 0xcb4394837710d2))) (q (q (w 0xabe1b0839510ce 0xd841ca8aaf10cd 0x4c00582af10c6 0xdac4304395802a) (w 0x2b3a1b5c869072a 0x211468d887d0b86 0x21940048861030a 0x4c157886306d6)) (q (w 0x21a402580150016 0x6161b088830e52 0x18f2157c36d10d1 0x3eac40f8b770cea) (w 0x10c43984330cb6 0x32b443f8e591706 0x12c43788750baa 0x27404d8a4510d2)))) (q (q (q (w 0xd8473a84a70126 0x19c42af8db68097 0xc1c60d828d0e22 0xea44ff8cc30736) (w 0x3fc119804b003a 0xd4c65789f301da 0x1144378875065a 0x2452288690092)) (q (w 0x1d34049809d0136 0x3f24009800b0e9e 0xd84394887b002a 0x220c43482af092e) (w 0xa3c4364045830a 0x1e147348045808a 0x540058013108a 0xacc14b4045808a))) (q (q (w 0xd4c56b83dd13e6 0x12e1d0872f10de 0xd8c195833910ce 0x2194022876107a2) (w 0x5400580470026 0x21a404e809b0092 0x116147836106ee 0x11e37f879314c5)) (q (w 0xa3c432832d0095 0xd8400a80130016 0x21a40228719110a 0x3542005c869092e) (w 0x3fc6aa40138d5a 0x30d4018861e802b 0x12620d8522808b 0x1b92025c5850fc5)))))))) (q (q (q (q (q (q (w 0x1d0469240938d42 0x197c021409b876a 0x61631d843e813b 0x1102147c63b0db5) (w 0x182402142af8c76 0xdae307804286c3 0x10a1cac6470085 0x192c02143d18da2)) (q (w 0x11063288042887f 0x10a24bc64d0085 0x18ec13e458b8c9e 0x174631d887084fb) (w 0x10a304c6650085 0x1c74021460f8cc2 0x192e33380428c8f 0x10a326c71b0085))) (q (q (w 0x9dc021464f8e2a 0x1846308804284ef 0x10a322c6450085 0x1b5c02146518d9a) (w 0x198636c80428cbf 0x10a332c6d30085 0x9e4021443b8876 0x9c6138804284f3)) (q (w 0x10a13ac2750085 0x2c8c021466794ee 0x1b4658780428d9b 0x10a369cb030085) (w 0x2e5c02146d79732 0x1b6e5f380428db3 0x10a319c6330085 0x313c02147159782)))) (q (q (q (w 0x1c7667f80428e37 0x10a3f1cbff0085 0x348c02147f19926 0x219e5dd804290c3) (w 0x10a0f1c1e30085 0x378402148699b9e 0x21be5a3804290db 0x10a438cddb0085)) (q (w 0x2a2402148739bba 0x21ee57b804290eb 0x10a43ecc2f0085 0x18ec17b487f9ba6) (w 0x2206706804285ef 0x10a441cb330085 0x307c0214885934e 0x231e77a8042914b))) (q (q (w 0x10a473ca690085 0x3b0c02149059616 0x24ee6b180429243 0x10a4a9cecd0085) (w 0x278402149759d96 0x268678780429317 0x10a4d3ca2d0085 0x50c02149b39e1a)) (q (w 0x107e20f80428287 0x10a4ddcf130085 0x275c02149c39f06 0x198e33180429393) (w 0x10a4e7ce590085 0xa1402149d19ca6 0x275e5848042850b 0x10a4f0cfdf0085))))) (q (q (q (q (w 0x1ddc02149ef9fb2 0x287e52e80428eef 0x10a515cb430085 0x32dc0214a2d9572) (w 0x12be2578042948b 0x10a169c2d30085 0x12340214a4b97f2 0x123631d8c6c8087)) (q (w 0x166c084875106ad 0x1b541de877e8213 0x18ee391846486af 0x2c1fe85471c4d) (w 0x13c46df8f3c94bb 0xfbc3b2852d0df6 0x1a5c7d5881e94c7 0x22dc3918ae70e9e))) (q (q (w 0x3b40748837164e 0x1b145318b4b12c2 0x17f4733863d0d8e 0x20241f7843316da) (w 0x19742ea800910c6 0x9dc2204a638016 0x371a534c64b0c8e 0x258253bc67109c2)) (q (w 0x359a544c00b01da 0x218c544880907de 0x7255cc8650012 0x2ae65538ab90f22) (w 0x217a563cebf10f1 0x218c544892b1572 0x24ae42f88650012 0x3112544c71910f1)))) (q (q (q (w 0xd6c0984ab98aaa 0x4ac1a9885e8263 0x4ba567c32b01da 0x4c60988acf06b6) (w 0x31641fe83ff158d 0x211424984870922 0x298c5344ac78016 0x154c31b8833109e)) (q (w 0x359c1ac801d0466 0x21e4622896101da 0x124c1fd8ae70d1e 0x20241f783f90922) (w 0x2443183ff090e 0xa4c4ee48338016 0xf7c1738137015e 0x28a469f815f02ca))) (q (q (w 0x3b4688885503be 0x2ef457384a712c2 0x24431880907de 0xa4e005883310be) (w 0x345c42a812b12c1 0x244318a5d003a 0x2c45b829310ba 0x2584203801c9067)) (q (w 0x2174419885f163a 0x20241f783f90526 0x2c45b800910c6 0x24ac1b288788527) (w 0xa4e149840787ae 0xd4400a87271519 0x2bcc565874f0ea6 0x2b1a419cdfd195e)))))) (q (q (q (q (q (w 0xa4c4b080ed1406 0x2176005800910c6 0x2c004896110c5 0x2ca41ae82d690c7) (w 0x1a3c7e08363106e 0xddc394874d10f2 0x4c45638a890f56 0xe6c28180af0266)) (q (w 0x5940af830705ce 0x77c69f83e507be 0x218c0768d1110aa 0x54c40483ef0926) (w 0x211442e885f0012 0x22da098c00b0526 0x141a098c131080e 0x121c24884931572))) (q (q (w 0x4c444a8761023a 0x35a2203c00b07ae 0x152429d449381f6 0x16c464d85dc8a0f) (w 0x217601c890c8b63 0x922431c423096d 0xd4c6548c0f073a 0x9261968351046a)) (q (w 0x29c415b856b1f81 0x92252ec7290e9a 0x33443af4249940e 0x9c42c54a078eb6) (w 0x2a262ca875294c7 0xc52546c59b0ea5 0x16545c443158016 0x28e00580a29573)))) (q (q (q (w 0xeca521c00b1485 0x2c56443b38016 0x2a2e0058a8a958f 0x2c5a50dc00b1435) (w 0x2c0194ac98016 0x2b3e0058af08067 0x23d2163c00b058d 0x2c54848f58016)) (q (w 0x2ade0058ab69523 0xeda1e5c00b0795 0x2c06043b78016 0x2b860058c3e8183) (w 0xc4a243c00b090d 0x2c1fe43138016 0x299e0058a6687fb 0xffa248c00b0921))) (q (q (w 0x2c1fc43ff8016 0x258e005896287f3 0x2daa418c00b1061 0x2c61d4af18016) (w 0x25be005896e95ef 0x150a580c00b1601 0x2c6b245438016 0x78e00581e29607)) (q (w 0x38ea584c00b1991 0x2c58a4b0b8016 0x2660058098961f 0x241258ac00b1df5) (w 0x2c20f49058016 0x25860058960883f 0x25aa58bc00b1f0d 0x2c713496b8016))))) (q (q (q (q (w 0x2c8e0058fa4963b 0x2782552c00b1549 0x2c0f849e18016 0x2c9e0058fac83e3) (w 0x2dd2599c00b1969 0x2c4ec4b3d8016 0xa6e005829a93b3 0x3402208c00b0821)) (q (w 0x2c6334b438016 0x2da60058fa8968f 0x12ba5b5c00b18f5 0x2c10044af8016) (w 0x19fe005867e8403 0x27a2021c00b0085 0x2c1c649e98016 0x2dd60058cfa871b))) (q (q (w 0x662037c00b00dd 0x2c0ce41998016 0x13dc32687128017 0x2e0e3238362833b) (w 0x5c14f8a9b1f01 0x2e060288b80972f 0x2e6668a810b1a05 0xe4a5dcc0a50145)) (q (w 0xda448e4bbb8766 0xbd41e583ce9783 0x1b9c77b81cf156e 0xf44325877b0ef2) (w 0x2f9e4bd88a0879f 0x2f044d7894f0012 0x2ffe2ab804297f3 0x1aac7d7867f1dbd)))) (q (q (q (w 0x1cec3ae888302ba 0x10747aa46ab938a 0x101c7d78b111d0e 0x28340e785d2981f) (w 0x2cc460789c30c9a 0x5f47128f150f0a 0x3e2c27c86ad154e 0x27cc49b49c38d66)) (q (w 0x1ab44e0823d1386 0x237416949c391c6 0x230c6f289c7023a 0xf5c4b689991386) (w 0x2cc632783ce9387 0x303e1248f7b0eb9 0x2a544e3811d05a6 0x238c1eb896d1332))) (q (w 0x1cd459849c39386 0xa5c5014b318f0a 0x1c8419689f30742 0x230c355875d126e) (w 0xac44b6899911ba 0x2cc44e3811d05a6 0xf5c5fc89c30d6a 0x297938a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,5704785945),(5,633902378470275650470834561177),(8,128657491853445),(9,1139538264443093173),(10,454892702778204165),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,7231902881003271716997),(20,140204577882170),(21,554661519984136834711439999123),(25,70125077059533475927064717),(27,70125667490451823923609733),(28,12953501724),(33,8560320693277451427942),(34,3984965150914137309189),(35,139104798384301),(36,1031441426750709908),(37,68725584338964),(39,328791912003870725),(43,86321998758033),(44,4612122914322634711060),(47,591806674035683027318484590732),(50,900803498022609028),(51,7084410014100092207265),(53,554655172717692429095450869893),(54,9371954912322101698613),(55,69218862436267560658968708),(58,139104127500388),(61,3984965149813551734804),(65,7527046287531403542660),(72,1824000733125787664),(73,9445804951658792001744),(76,923333042776555660),(77,9445881514500583596219),(78,15638241382),(80,139103590695093),(81,11678236816),(84,1026922973514604573),(88,29319845709387882234544132),(93,1031441424669900933),(96,53199119357137852752724021),(100,9445804952208547651729),(107,405371247342608407),(111,9224227823600259997843),(113,15302303844),(114,77379960277921240930713748),(116,55528894341140),(124,37782068160766750709137453),(128,68725651382317),(132,4612172453919945162781),(136,1026937271796375576),(137,15302074468),(142,139653010686105),(152,729663412841750553),(158,8449410519962276364451),(159,9076770979995400216723),(161,77077470577602801947582566),(162,519994362848713737483528077444),(165,819742003801809042),(166,117658147291287),(167,102266795630643),(168,963870386419859607),(174,139104999809197),(179,100066363891861),(184,980486897386778786308576092185),(185,1482819),(194,13423403111),(195,486444290798067732),(200,1062977070777671843),(201,499958389288804420),(204,7121285480700766822549),(206,9224389968582357172326),(207,29140078239749),(208,9335119983066211385372),(214,549474892626935839),(215,34636696854536),(217,14462598670296438546457),(224,77380661402803833541066908),(232,1153051260469248145),(235,25390246441303525124358148),(241,1148557006690852966),(242,68916741679864737452097736),(245,436889297707253777),(248,7674750846159809552524),(249,237708063957665923211175624720),(250,1112518865903722669),(256,7121285480700766822554),(264,1008911880453062808),(266,139105066270805),(274,77380661429821032251269145),(277,309515538334588151549605142581),(278,9224480046622017118371),(279,53331616079897),(290,9408965497909331353757),(292,23576488745469413496823833),(294,8707705475438841536675),(306,14361993295),(309,14647169694375189192722),(310,8560081979953923776648),(312,11208515686),(314,11745419366),(315,12282290278),(316,100616522457190),(317,562997787881611289),(318,819750800901554279),(320,77078318979195458072092697),(322,855784546460942438),(323,17114833069),(327,1144045712696524903),(328,571991241496305699),(329,5977402678003781607449),(331,8264699847457209065525),(332,737829794609565677363315097612),(333,77380661420849018376011920),(339,71335072974972307956236436),(343,14362927207),(346,5839020054),(347,562982392571469850),(352,14610384303065865404461),(353,529870376669163829950157144080),(354,15033868384),(355,11879686302),(357,140202833797321),(358,62871706564247692854304901),(359,3984965149811403948052),(361,8264825961991073439768),(366,1044931881714614281),(370,35738289037351),(374,572024226845179951),(379,77380624464303882124263527),(393,7121285482900595490973),(394,12953460894),(396,1153052362061488304),(397,4543735176414493671685917643047045),(399,8707732492637753811089),(401,1153049061714403473),(409,193133457167108232850736095252),(411,68726255485005),(427,1153061707239137455),(432,15369789542),(435,125356607307800),(437,15772442726),(449,102266795630628),(450,9445804948358646309065),(452,959365136853868677),(454,9261188865741754179732),(455,1153061707440644309),(458,135805726679142),(460,116556756066369),(467,554661519984136825915010711596),(468,38386973792431835131109429),(472,1148524020402372778),(473,106115691405456),(475,106115691372688),(476,122605680648274),(485,140200551833744),(487,77380661420849021664624742),(488,17114718310),(489,1008922873286893592),(490,1148541614467653792),(499,1148541615004516551),(500,15905824827),(501,139103590637741),(503,89070240825411),(508,108312768168068),(509,109412279795844),(510,116009349562500),(511,124805442584708),(515,729663412842258497),(518,12147949592),(519,11953868503918762827780),(520,5071110013759900927613826598215804),(521,11953940565911115702276),(527,77682892781160042004160614),(530,954846692409614360),(532,954875284611965060),(533,76473819423628767803277460),(534,1253443),(535,1067478470241067140),(538,179226167279687),(539,85772175048732),(540,179227241136199),(541,118210990497894),(542,14362935495),(543,9076870068534930620518),(544,9076843043636752203878),(549,9408947486809692741830),(551,9408974501257744490521),(552,70729687574824625701625989),(562,309521885637862982272638361625),(563,3984960646213118894125),(577,14942340130748496445506),(578,83019436843078),(579,112710814679172),(582,1144045712696500327),(583,14228332628),(584,120407396073604),(585,436878302859436054),(587,9076870068534930358374),(592,250087464424338234599222255632),(596,663550369827195340507324743684),(599,75566202627131371444150374),(601,116561655931021),(602,1139540460244861076),(604,68726725124125),(609,8707894644216719245460),(610,125906296545426),(611,463922444504809545),(612,2535563669437339004807912798568452),(616,1513254010118275088),(617,1513262256791060496),(626,1008921229187940496),(628,4612149944719243649069),(634,14942268070955837972498),(640,15033172020),(641,34636696854548),(643,74357129229059453252870342),(644,3837377677628765667349),(645,68726658211932),(648,47834259251231),(666,122610110759111),(670,999917878962077846),(672,572011034249224245),(673,77380661308242535956988064),(685,16912474191),(688,16912916604),(705,572010485097168925),(709,1071984267951915110),(720,30225580658763285592686596),(723,262472608284899501994368417808),(728,572024229395660831),(731,1044931881579372553),(732,12913288357932669026334),(733,12913288357382577635358),(741,5172606253489038176089293144293533),(742,140204578537635),(743,1008928926708973726),(744,100067035111527),(745,1144037465621446814),(751,3579091739247529959453),(771,999917878961954963),(772,15638012006),(775,128108474212454),(776,15235047526),(781,454910296507981849),(782,1787965339506941977),(793,1062975419295572070),(797,314474552489369214344115888153),(802,131406874861670),(803,16577388646),(804,2555893124389260933489647711264793),(805,1908838),(806,16577650790),(807,17114783846),(808,16040943718),(809,117111143162004),(815,140203773485158),(816,140203772993638),(817,139103590260838),(818,16040452198),(819,7969961829224621981798),(820,4686036000755170156606),(829,549500184615862322),(831,8080516172533394997372),(833,9445800448059164459184),(836,17114833125),(861,1153060608197222573),(862,8560320691627646886052),(868,1648378493627318318),(869,1648386740300103726),(870,1031442525658071142),(872,1031441426146426982),(873,129757741342822),(875,1148545463496523878),(876,9408965492959381577830),(877,9445881498006969516134),(880,29139474292761),(881,29139205824517),(906,1148545463496335462),(909,1148547113166618726),(910,1071984266945257574),(936,68726725247027),(953,7969952765943562543140),(954,105565331554329),(955,140201021595750),(959,1153061708313116862),(960,8412399873894994190360),(964,17114833089),(972,30225580658762185879732228),(973,14352044320389790793794),(974,1769950939722170372),(975,222849155601905811259270512644),(976,1787965338231652356),(977,5839167567),(978,14794766178158820032578),(979,1783468336479453200),(980,1842008533760098308),(981,1842015131635269648),(984,3252489),(985,3318025),(986,3350793),(987,1153047412648313005),(989,123160269340827),(990,1751943139087859728),(991,1765453937969971216),(992,14499546213186808733714),(993,1805986334616305680),(994,172883715272957970601425180759861584084996),(995,959366238378950813),(996,207993875130472238561800372228),(997,3252501),(999,3252503),(1000,119688268305301607734149186),(1001,3350807),(1002,9224480051020600803506),(1003,3006759),(1004,123155570753588),(1005,3350811),(1006,8412670130559935741997),(1007,140754468774089),(1009,9408902454660233035878),(1011,3252519),(1013,3350823),(1014,3219755),(1015,70730720768154582065520845),(1016,1062975419899781222),(1017,68725584339012),(1018,125908377215149),(1020,100067638255641),(1022,3350833),(1023,15089733919009159716885),(1024,2555823796421444883956117178302481),(1026,2555893124389777437819011969785872),(1027,3350847),(1028,89070240825423),(1030,3252549),(1031,139103590326435),(1033,3252551),(1034,1031419433027993733),(1035,1058473471150235812),(1036,269902968788186869195566759980),(1037,549471593689333786),(1038,14610298737421724516418),(1039,2150173130585465956269840052797468),(1040,65965413987461547400737329301910863876),(1041,15053020595190753755202),(1042,29017208394613596604317712),(1043,2760999),(1045,3187055),(1046,3219805),(1047,14499618272979467206722),(1048,56523665410635824920395908),(1049,37782658519634102140182553),(1051,774708206148550700),(1058,1144003375592931454),(1062,12147982364),(1063,1026909785281298532),(1066,729668911339962396),(1069,2535551293361713524881478209937436),(1070,12214337564),(1071,810737003167514676),(1072,7969961824275611672678),(1073,8707822583874506031237),(1074,864780198695960640),(1075,140203102093414),(1076,1153061709117907046),(1077,9371954912322101182517),(1078,139103590449254),(1079,129757741351014),(1080,1108014716520022118),(1081,129207046316134),(1082,1062977070777794662),(1083,16980476091),(1084,100066430959748),(1085,9445881511200907837542),(1086,8781695138458540515430),(1087,15369347174),(1088,9076829499850306502758),(1089,102815948365926),(1090,129205167038566),(1098,729666712316706840),(1101,1026932878649893029),(1106,7969961826475842773094),(1115,1134996176338190460),(1118,1053962173263609884),(1123,1044943977483362406),(1131,1126002723126517919),(1134,38386272762113288078336025),(1139,1148555356886458470),(1146,1148524020402225309),(1149,102816485318804),(1154,1148541614467260518),(1160,1139532766214004890),(1163,1022435876964417687),(1168,1148542163283918950),(1173,76471642451086602935500825),(1176,6899816456628497383448),(1181,9224403478281526370406),(1185,1153060605713186860),(1188,69823350923296),(1193,1148547662452695142),(1197,170159296342070071981092702356696322949124),(1199,53332622811168),(1200,959355791005073540),(1201,959369536980811908),(1203,1053962173800874068),(1205,75566571431390861570900125),(1207,986391133604241540),(1209,8449590678241492107427),(1210,9445881513400602271846),(1211,14610384315710249123869),(1213,15033639008),(1215,7859155233203050152083),(1217,1031443076219478164),(1221,1153052362329661542),(1225,130307496837164),(1227,67705454271623124608262168),(1229,125908511531209),(1231,9076847527444163739798),(1232,9445881494157000843366),(1233,105009870544921),(1235,1108016365586137190),(1237,9076816020391130185906),(1241,69218973134763996094726246),(1245,9335160516012076843110),(1252,8560081978854344818790),(1255,125907370434662),(1256,1108016365787439206),(1258,1031443076219551945),(1259,1108014716520284262),(1260,70126147132839679772483746),(1261,1031441426414936227),(1262,2877912777172151681040),(1263,1253428),(1264,1022435876964573286),(1265,8389492795),(1266,8560230599291517042833),(1267,1153052362061652113),(1268,9224214298506317430931),(1269,15905824890),(1270,262470492037476332791580999684),(1271,626472017155182905445623824486),(1272,9445777926760882086064),(1273,3959857188),(1274,2535524053240387856300673834786846),(1275,53330676531229),(1276,8707655931444088512657),(1277,10200973336),(1278,83023127379993),(1279,53330676531225),(1280,71335257271255916770336908),(1281,3959857172),(1282,1044961022799421613),(1283,17181941860),(1284,1153027620231028896),(1285,4649079464410648657936),(1286,135802438246554),(1287,55528894382125),(1288,11073396786),(1289,563003286043754525),(1290,193140409191569816914415919108),(1291,3984965149814424313933),(1292,463924643527991334),(1293,123706736386201),(1294,13423026248),(1295,9408947492306915049574),(1296,118761551241363),(1297,9076798002144061595846),(1298,9076798002144061595798),(1299,139105067114622),(1300,35737349365785),(1301,140202900504678),(1302,140202900643942),(1303,129757741858980),(1304,9335160511064274591922),(1305,436900846606229533),(1306,9076770979996407218326),(1307,140754603188460),(1308,8560320693827207323812),(1309,262470492037476332792386404368),(1310,1148539965468721306),(1311,1153052362061512897),(1312,7859114700806403817619),(1313,69219378967641615043338372),(1314,1148547111690059878),(1315,124809067012292),(1316,56631627382820),(1317,9445881518896750977126),(1318,10268180532),(1319,1139534415078695038),(1320,436895897662758932),(1321,88860106493802453114667042),(1322,77380661326254730275094572),(1323,11878793260),(1324,633901773896604302375019757768),(1325,463922444504834121),(1326,123315045638027661986406445),(1327,68726255484973),(1328,120411020501140),(1329,1071984267951890534),(1330,9076653868811560558742),(1331,70125667436400930001584260),(1332,124258102992998),(1333,14647169694375189094418),(1334,8560320698775009566884),(1335,549497985189953586),(1336,8389361723),(1337,68726255214637),(1338,69827377799213),(1339,110514207752337),(1340,125355869315179),(1341,8389492787),(1342,140754468429997),(1343,118761551708293),(1344,1044961021390299300),(1345,139103590695076),(1346,7932942225441276723347),(1347,99517413482644),(1348,68726725287965),(1349,9224214307852434751632),(1350,68726725189661),(1351,118211795427476),(1352,140200686117008),(1353,14647012061240868618244),(1354,17114833132),(1355,1144016568389640212),(1356,124809067012244),(1357,102815948365981),(1358,572024229395619902),(1359,138001259675772),(1360,4612122914324044087316),(1361,972895731307683997),(1362,8449581680389965250713),(1363,17181941947),(1364,292751569643012113),(1365,53199119402182096639008866),(1366,563007134804320292),(1367,46733204037657),(1368,42040324329901351877324676409246187545),(1369,4612122903329598840857),(1370,29139474128901),(1371,140200551866512),(1372,130300517294109),(1373,1126002723462176941),(1374,959369537115160723),(1375,140200283398314),(1376,60480119693379),(1377,959382182505455763),(1378,8707908163813708046537),(1379,9224214310602019152016),(1380,122607426191521),(1381,8389361715),(1382,32946327961800136819097604),(1383,131403519107230),(1384,1153061707910348975),(1385,1157564206682996820),(1386,1062977069368344687),(1387,571991241496346666),(1388,5704687621),(1389,46733808017433),(1390,468414498119122961),(1391,2576138394885039722830921868754960),(1392,8191327264458147430550),(1393,499958389490360388),(1394,161631296610341),(1395,8523849836),(1396,77078097870493995576549554),(1397,25994340245071138465660932),(1398,486445941273698340),(1399,1053962173263577112),(1400,106114751766686),(1401,68726255165485),(1402,1153051260939215024),(1403,120409074065540),(1404,959372284820365376),(1405,8560248627436069265541),(1406,8449581680390569140357),(1407,129208187396292),(1408,1450142),(1409,1058471818124632210),(1410,120411020501188),(1411,9076811514592278274246),(1412,106114550341789),(1413,116010624786578),(1414,1044961022799683717),(1415,97318457319579),(1416,120410819035284),(1417,1031443076219551949),(1418,75566940483364826897465493),(1419,65289853522529363233710237),(1420,23576414949485369178177552),(1421,38084041293694983142096912),(1422,972894631594729634),(1423,8389492835),(1424,563009334029361188),(1425,579425157358683728746286096530),(1426,4612172464368527310884),(1427,972894631594573981),(1428,128655344099495),(1429,621506654958883386429018726425),(1430,8707786537483153735837),(1431,752158319288533062),(1433,75566940577960761782321298),(1434,1153051262549885121),(1435,3579051173862111911956),(1436,1139536614974365860),(1437,8707822580025342591040),(1438,56523849887083212051742844),(1439,130299040931876),(1440,1044961019779457172),(1441,58337054090500026745225269),(1442,980486294030858289695934758978),(1443,69219342074153467959779474),(1444,486445941273698372),(1445,35738288889881),(1446,4686036000755170156603),(1447,980486294030817753450192322605),(1448,50583374045204),(1449,17047134334),(1450,53330676416541),(1451,9334975835989278490781),(1452,7933059316282608001171),(1453,116560514154520),(1454,55529297059885),(1455,9999654962),(1456,959382182504603698),(1457,60480052568134),(1458,140754468954238),(1459,9999704117),(1460,108312969625746),(1461,1053962173867958469),(1462,463926292795432998),(1463,64382199792004273633722392),(1464,3837377677628564643910),(1465,486445391383535689),(1466,7121285480700498362508),(1467,31133492715770148257153028),(1468,14610258206123582955552),(1469,382835107532316680),(1470,140204713132268),(1471,16912687228),(1472,3837359656632313913361),(1473,7010587004609114587238),(1474,118211795820692),(1475,29140413816857),(1476,15905824860),(1477,102816485245076),(1478,68727664812061),(1479,68725986779165),(1480,8265100721706826399892),(1481,37782658456577109414674461),(1482,140754468946125),(1483,9224353924389826568355),(1484,2048768509300564457257346401738773),(1485,109407715909714),(1486,1751936541212688388),(1487,1703885830811853469316907203207186),(1488,69827377741886),(1489,53332421566534),(1490,9445804950007443751057),(1491,972894631258988677),(1492,842269898952695948),(1493,71335183677961896250147016),(1494,131403183644834),(1495,1144045712361414830),(1496,9445732870418139185210),(1497,68725651185684),(1498,17181941965),(1499,9408951996457774514276),(1500,11678236689),(1501,9224241334399142150288),(1502,8523849820),(1503,125909249663177),(1504,15033966688),(1505,47834460635158),(1506,67626139820100),(1507,68725651447876),(1508,20771662145633617718882062355829112876),(1509,486444289992597540),(1510,129208187396260),(1511,15772459172),(1512,46732801359901),(1513,100615515013144),(1514,79792941346134117385961476),(1515,129757741613220),(1516,9076798002144061104275),(1517,563009333223923780),(1518,1126004372998037667),(1519,8560262142083443769353),(1520,1130529414847176891),(1521,864793387331919908),(1522,1153027620231053345),(1523,15033171992),(1524,486445391383273517),(1525,9335119974268373672000),(1526,1153052360249286801),(1527,4058752127208773902383),(1528,68725181423645),(1529,69827377856604),(1530,31435871780664538833403927),(1531,14647097636781151330322),(1533,127558718357677),(1534,237708063293524588113074257936),(1535,8560320691627378286694),(1536,1067470223769706644),(1537,729669461565677652),(1538,314468810017979606455774724112),(1539,61963942288379895728021637),(1540,8191327264458348740791),(1541,1126035709280870570),(1542,1044961020786090148),(1543,42041622569990580972313412899451543577),(1544,414377898519330841),(1545,1153061708850094270),(1546,1058450378587521197),(1547,1058450378587562157),(1548,8043699253277296402579),(1550,9224425999028509573298),(1552,68725986992187),(1554,1148548761762881719),(1555,563017030879158357),(1556,1076417492459208742),(1557,1058471818326024355),(1558,140754468798693),(1560,495453140528439334),(1561,314468810091802614296880889902),(1562,59380540940324),(1563,959382183109361805),(1564,1787965339506991108),(1566,9076856556085707235506),(1568,999919527893885082),(1569,15905841277),(1572,71335072983979507545710612),(1573,138003206545556),(1574,6494033130150792765585),(1576,70126147164364328548991108),(1577,9445881521099733712991),(1578,14757827656764711682078),(1579,1139515171880214682),(1580,1053962173263855674),(1581,1153060605310484524),(1582,1139548708125474840),(1583,76473302901284455144849452),(1584,1053962173263904832),(1585,1148538315932655773),(1586,46732801359897),(1588,1053962173263806516),(1589,140754468372532),(1591,1139541013557887076),(1592,139104127500332),(1593,314468810091802611547631894544),(1594,2150185509078721687468452501299218),(1595,463926291855884326),(1596,262473817026211141840735059986),(1598,1139541562978074800),(1599,572010484828979259),(1600,128657491853494),(1601,1008892082800304153),(1602,572010484829003835),(1603,262470492148165809933201719312),(1604,14610393306415957008400),(1605,99517749026964),(1606,17046904958),(1607,571992890763616281),(1608,16980467941),(1610,69825297129531),(1611,8187830322),(1612,8523825231),(1613,69827175915551),(1614,74357018553099709329178777),(1615,7859258839087042568256),(1616,549493036850831410),(1617,99517749108884),(1618,139105000005805),(1619,141304223498319),(1620,35738087579673),(1622,20771236195217343364346261286015959065),(1623,3556974611),(1624,14610312257018176045100),(1625,6510207008),(1628,14227767320),(1629,59380608049219),(1630,549473243359518746),(1632,140754467373100),(1633,53330676416537),(1634,1139548708125704244),(1635,1139541008322428956),(1638,2576175535202539453846770384314386),(1639,1139541012483932224),(1641,1139548708125802560),(1642,140754468946149),(1643,122604070322238),(1645,1031441426146705561),(1646,130307497607301),(1647,14610172622886114959385),(1648,84023517447329088113115154),(1649,328780366661976081),(1650,9445881521098123100343),(1651,1148542164492017842),(1652,123315045836203089296113709),(1653,564532698138107373520033136656),(1654,97926681115943859833446450),(1655,6174711875),(1657,6510313551),(1659,549484237871685667),(1660,1157550457016320096),(1665,30529029805962833669799940),(1666,1153061708850094302),(1667,3837386685926659637270),(1669,486447590608248900),(1670,959361839124422789),(1671,68725181472797),(1673,117111142907987),(1674,46733808017427),(1675,563003284097572889),(1676,131400163344478),(1678,1153061708313116735),(1679,69827377668125),(1680,563007134804508717),(1683,391858251786084374),(1684,1360493835177742709519972781484735790412169234),(1685,1044961019779457187),(1686,3984965149814021595204),(1687,572024230268117079),(1688,1022435876964696212),(1690,1031448024021803206),(1691,70126147119328882098208916),(1692,1764762774112797123438590556241924),(1693,1058448727910678691),(1694,1071986469256953937),(1695,8389353501),(1696,32039744327098153717481476),(1697,619044377214654560521313239220),(1698,1130529414847094932),(1699,8412688192243150454984),(1700,8560302678878136598664),(1701,68726725288027),(1702,38387305919409498479984711),(1703,1135009369202589819),(1705,1062975421309165769),(1707,1062962225491771532),(1708,53330676531231),(1709,68726725288021),(1710,7859258841836089974932),(1711,140754468774014),(1712,118761551454356),(1715,29319329115003569268006932),(1717,17181941979),(1718,140754468421690),(1719,4058752127208774099017),(1720,959382182840967301),(1721,69826371108955),(1722,314456719542172236214503251989),(1723,4058752127208035762198),(1724,4058752127208505663558),(1726,118761685950660),(1727,119989614167855545297838131),(1728,51682885673030),(1729,193141617416327579002919297028),(1730,609131789255712101706524459157),(1731,887268507200036962),(1732,4612172464368527310916),(1733,9076770979996407218271),(1734,3837386685927331012616),(1735,116558433640501),(1736,563003286043729945),(1737,56221544649715656311455884),(1738,309517956776523187317496848409),(1739,2576128490155799620174094575067152),(1740,563003283292266521),(1741,486445941139087396),(1742,1582191373189980326751671811178500),(1743,314456719652852700656760561685),(1744,1787965339506868249),(1745,118761551708181),(1746,563009334029361220),(1747,237713202408993703785947955224),(1748,980486293957030778804621639746),(1749,119688268377364150849486914),(1751,8389402715),(1755,972894631593680946),(1757,14462814860124271362078),(1758,64684910884738306515877910),(1760,8389484589),(1761,29140413898787),(1762,866596112242180292797012377630),(1764,1153052360450842800),(1766,53332622319625),(1770,9076798001594171465926),(1771,15053110669932885622814),(1772,112711553024157),(1775,16980590797),(1779,91882088771732427979923472),(1781,468429891147571236),(1782,3557007379),(1783,69825498669118),(1785,12483502138),(1786,486444290798067748),(1788,563007134804385837),(1790,8389484645),(1791,468430992672432175),(1792,563009333223923732),(1793,436884899660742664),(1794,1126021967331369107),(1797,138002401026172),(1799,69827377766429),(1800,954846687443263509),(1801,1148520721598955670),(1803,959377234703130777),(1804,75565759788164616591442071),(1806,7084364974254185283648),(1807,572024229395415071),(1809,1148555360443310255),(1810,120409074008211),(1813,9445777915215808602288),(1814,572024229798092847),(1815,119988322805685196995837956),(1816,1031438677367636101),(1817,117111142932627),(1819,1044961021926809733),(1820,563003285104205849),(1822,9445881518900173562039),(1823,69827377872990),(1825,69827377766485),(1827,3837359656632179630088),(1828,119688268377361402070417474),(1829,842259451914379404),(1831,436899746289295377),(1832,9408825884121054503059),(1835,824257699868868660),(1837,1112518865903722660),(1838,1062946280693801093),(1839,140754468823213),(1842,1144042962843959422),(1843,3837377684774920298501),(1844,17181941886),(1845,8043622684385975894163),(1846,3800484189480675581997),(1847,76773689407023226968768638),(1848,9224435015574619676847),(1849,16980123821),(1850,32439150026777),(1851,8389353557),(1852,563005484933226569),(1853,140204578537530),(1854,140754468831358),(1855,71335183677956398759051412),(1856,1062977070777917636),(1857,999919527893885085),(1859,986391133268639884),(1860,130306759041148),(1862,130307497607292),(1863,2576175535202539453846769914593296),(1865,68726255525965),(1866,25994783020972103023345680),(1867,10256777032144664076296),(1868,140754468946155),(1869,139104127500470),(1870,16980590785),(1871,563005485268770889),(1872,16980476097),(1873,15089873544343584096289),(1875,12027664489611946131464),(1877,9224358429639325401245),(1878,986392784549593245),(1879,6899875013320668119180),(1883,12953501748),(1884,100067706183826),(1886,69827176415279),(1887,1148542163887808695),(1888,1053962173263970376),(1890,17181941995),(1891,140750441922720),(1892,83015275585544),(1896,9224480048271284650147),(1900,8634058129976388632777),(1901,1053968221517553861),(1902,1130520617612173365),(1903,1053965472738410592),(1904,1053962173935091798),(1906,70730720768154582065520804),(1907,120410818641989),(1908,3837341646082565283910),(1909,959382182841344148),(1912,7231862348606625382533),(1913,619044377030187124733630783666),(1915,1153052362330144913),(1916,1053967671761666148),(1918,118211795460249),(1919,12818325536),(1921,1153061708313092311),(1922,8707894651364685750405),(1923,1148522371134759059),(1924,1148548761561784510),(1925,631424986976139913709242269847),(1928,941309501624598596),(1930,999919528095211677),(1931,16980590765),(1932,572010485164548127),(1934,572010483352559645),(1935,842272647731642501),(1937,69825498456095),(1940,100615514914840),(1941,7379400247656378327068),(1943,16980590821),(1944,117656267792451),(1946,12281471000),(1947,16980418747),(1948,3837386685926861209608),(1949,864790645331607616),(1950,2435177404755278446596),(1951,237708063994631475549702422552),(1952,47833453600787),(1953,1765480330611736622),(1956,53332622581777),(1957,968374536876777616),(1958,1139540462594072724),(1959,8449581680390435315910),(1960,3556933651),(1961,5704687635),(1962,125357748953229),(1963,423386199232077855),(1964,118760746303633),(1965,116004785676358),(1966,887268507200036900),(1968,16980385979),(1970,468429891147571245),(1971,837769594772398143),(1975,9335119974269716103252),(1976,139103792046273),(1978,16980074669),(1979,125357748199527),(1980,139103590588564),(1983,8191327264457341788313),(1986,138546988474418),(1988,1139548159309512768),(1990,14647012061240868757508),(1991,8523472958),(1992,12215066676),(1993,842269349196890252),(1994,117658012532788),(1995,116558500888628),(1996,463926291520135173),(1997,1787965339506868228),(1998,7859128216003466666008),(1999,7859042644861767557144),(2000,505136966904773384462115471384),(2001,1130529415048634555),(2005,51133398310982),(2007,8265100700813488201824),(2013,9076816018191502762162),(2015,8412674679794329354381),(2016,123315045777652445849600045),(2018,2576175533691123951939647688777756),(2023,1053968221181878363),(2024,71335257478450639304687707),(2027,896319142197739652),(2029,3837283095438648614929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b7c1968a111bb1 0x21dc39c8737126e 0x2282355c6b50eba 0x2a541eb811d1cea) (w 0x1aac46186b5126e 0x24da355c6b510ee 0x1a2455389c116ba 0x2fa44e049c38f0a)) (q (w 0x303a598c68f0d5a 0x2284598896d1332 0x1aac47189c3023a 0xa5e1eb89c5052e) (w 0x1b9a355c557168d 0x1e4c19286a30ca2 0x106c43649c38c96 0x2cc61b4894e938b))) (q (q (w 0xa5e14b8b47923a 0x24025fcc7391d39 0x15243334c0f86de 0x307e325858a9837) (w 0x1de214bc2970a01 0x1ab4437450187a2 0x30be38686369847 0x7261dc43b027d)) (q (w 0x2dd261fc33d067e 0xc4c57882c902ea 0x31161b087128593 0x1dea623c2551899) (w 0x148a626c64f07a2 0x28e620d8d371472 0x3b7c76d86af054d 0x319e30683fe989f)))) (q (q (q (w 0x1482636cce71db5 0xabc53384f7022a 0x2a9466d824b04ba 0x1b2a552c41b00c6) (w 0xaec1ac4c7b85e6 0x320c07d897707ca 0x25b430e89991186 0x3f447e04977852e)) (q (w 0x1d343d48bcd0d1e 0x1bd419782330476 0x324e657835306b2 0x172c28f8f090abd) (w 0x2da22e5c3c509f2 0x2f3431784fb0496 0x19b4350860b187a 0x13e402485ca9957))) (q (q (w 0x324c0768cab189e 0x92449b834112ee 0x1c645e0894f089e 0xa5c3a3899912da) (w 0x19b4450891d11c6 0x3af40b88b308093 0x1a7440e85651742 0x1c8c5de8ae71b82)) (q (w 0x25b430e8049138e 0x247414b88e31332 0x2bcc4e040499142 0x25ec14b88e30092) (w 0x8f432b8b208093 0x33b456e45cb8d32 0x14c436386fb180a 0x4e248ec4331aee))))) (q (q (q (q (w 0x16d47e2891d1bda 0x20744068fc10fa6 0x196c6e08ae70d3a 0x29d4471491d8b66) (w 0x25ee781843c92ef 0x28e23ecc0490fb1 0x9c45154b318cd6 0x25dc14b4a2b8c22)) (q (w 0x29b63358a6c92ef 0x1a3c5e0c59b1c01 0x303e0248c0e989f 0x1d1c649c3650501) (w 0x2284607894f052e 0x32d602489010fb2 0x3bda65bcae7052d 0x10842728097051e))) (q (q (w 0x1a3c31c82f70836 0x32d44e38797196e 0x1d1c12d866d179a 0x253c00489af052e) (w 0x24043ec88a1181e 0x324c4e342f78092 0xbdc4e08a75138f 0x253c3ec88a111c6)) (q (w 0x240414b8747181e 0x310c43742f78092 0x25dc4e088e384b6 0xbdc0248901052e) (w 0x240414b8747138e 0x2284607894f0092 0x6dc19940498fb2 0xac41f283df05ce)))) (q (q (q (w 0x3ec4cc815f0092 0x320c46182c51202 0x290429b857c858b 0x2c9c7d7817b0abe) (w 0x1c34387860d07f2 0x18c471b8edb0e0e 0x2f343fa86b1181a 0x54c02482570cda)) (q (w 0xbde1628009135e 0x4ac3e3806b187d 0x5dc18d406b8092 0x3b7c68681a91d0e) (w 0x4a472e82d50d0a 0x720bbc04900f2 0x760248a9b0056 0x24dc18dccad13e5))) (q (q (w 0x37640bb801d803a 0x62414b899912da 0x1ac48082f71382 0x26bc1628049063a) (w 0x1ae1eb81530012 0x94c12a801d1201 0x62417b89c100d6 0x54c00489af058a)) (q (w 0x12414b899912da 0x8ac42d401d87ae 0x7600e8be68093 0x1ae4fc8ab71e0d) (w 0x15e02b8a8b0349 0x19b416b82fd0dcd 0x36120bbc2570d62 0x2d1a115c64d0876)))))) (q (q (q (q (q (w 0x2ca4146401d803a 0x2fe05f80c305b2 0x30e0e88b3f1341 0x7dc5848af11d5d) (w 0xa5e18982d483a3 0xb161f281d31a19 0x290a17bc12d1e3d 0xc3a189c41b0aae)) (q (w 0x22c04381af07be 0x1482045c16315d6 0x22a2187c46108ba 0x1eda199cd991c1e) (w 0xa9c20d842109ca 0x231407689dd014a 0x32bc6668d671156 0xc1c4ff83a30c76))) (q (q (w 0x22ec6618f230d1e 0x22d4573801d110e 0xccc45988cb00da 0x1d1c3cb811d003a) (w 0x1f1e1d38be28667 0x13923eccc751031 0x19b43db86bd017e 0x19cc6fe89511676)) (q (w 0x8cc1d38a570fb2 0x1604253868f0f8e 0x234c6578bbd15ce 0x2504448872308ca) (w 0x255c4358947003a 0x47419987470f2e 0x119635b8862874f 0x3ab40988e6500f2)))) (q (q (q (w 0x2a6c0158c170996 0x24fc2f0834111d6 0xe7c0dd89250c92 0x32cc4ff839b0666) (w 0x741d381ed023a 0x1e40ba81a88f8f 0xac73781310426 0x14a437e485b9536)) (q (w 0x1f6440086771143 0x1ca419689f313c6 0x16042c8885b127e 0x2bc05b81630bc6) (w 0x23ac4ee80a51e92 0xf944ff82e70666 0x32cc6b380ed195e 0x741d381ed023a))) (q (q (w 0x7b465986490f8e 0x1bf2324c01d074e 0x4ec19787cd0f82 0x19dc2d6816315d6) (w 0x277440c8f49015e 0x2b9c66685810b22 0x1c8c5de83a50c76 0x246b380ff0c92)) (q (w 0x32bc1f289ff05ce 0x741d381ed1966 0xac72e82928c77 0xfe2324c8d51536) (w 0x38dc5428d451da2 0xd6433680ed054e 0xc2c57982bb19d6 0x243c347871f0c92))))) (q (q (q (q (w 0x2b9c49484f70656 0x15047988f85074a 0x11d423e847f12fa 0x1d1c31d83f507ee) (w 0xc1c4ff82e70666 0x4741d381ed07ca 0x1b44db463b803a 0x18ee1d380090c76)) (q (w 0x16042c88f2313e9 0x224c00e8649977a 0x37046cb47c19132 0x16442eb81ef1742) (w 0x1f045de83e50b02 0x1f0644c8893003a 0x98c563830713f1 0x3e7c4b08d45058a))) (q (q (w 0x2b9c54d802b0d1e 0xea4451888d111e 0x2264449801d132e 0x22a43e0888907a6) (w 0x47419983a70c76 0x1a3c5f488a284c7 0x3dd43ae8f2f1112 0xb4c1d4888f0e76)) (q (w 0x224c45388991152 0xb1600e8263023a 0x359c07f8f8d1b39 0x7b41f2830b1966) (w 0x190c3b285dc85a7 0x11d423e82690b46 0xb4c1f9800707ee 0x5c43df87e7105a)))) (q (q (q (w 0x27fc1f282e70616 0x7b465980091e46 0xb140048ab08667 0x46449543a7803a) (w 0x27c1098d0d0356 0xb6c5008229012e 0xc74114c07f16ae 0x1cdc39c875518b2)) (q (w 0xe9c7ba8cc11e2e 0x98c1a68333074f 0xb140f689490312 0xcce036801d023a) (w 0x7b44a4834d074d 0x1b400e811d058a 0x26ec75687d4874f 0x1c7c39d8ddf0682))) (q (q (w 0x3cc4494890f09ee 0xe6c173817105a6 0xe9c79189ff07ca 0x32cc03689490666) (w 0x1b600e82c503da 0x3994507832b1d59 0x1d746ef89cd0d46 0xe6c076873b1ef2)) (q (w 0x9241ef8d67127e 0x25f400e81ed1966 0xb14004806d136e 0xf9418382288667) (w 0x1ad439b87391cca 0xccc4758f751e2e 0x4741a6806d136e 0xb14004801d03da))))))) (q (q (q (q (q (q (w 0x382c211852280db 0x1192199c1290e12 0x2e4446b821309ae 0x1e42118d0d0ca6) (w 0x244da83330252 0x84c0628c46874f 0x1e468681a902ea 0xe9c00882a30252)) (q (w 0xa4c09480791d0e 0x244da802b1536 0x7b44a4893d11d2 0x47416289d3003a) (w 0x5c2015c26300da 0xf9417380c585a6 0x25e40158f2313fe 0x32cc131806d13a6))) (q (q (w 0xae00e82c503da 0x1b6464897911b9 0xb9c7918cb30189 0x3160f683e513fe) (w 0x22c40628f751155 0xac036894911ba 0xb1413181ed1966 0x2bc74a406d803a)) (q (w 0x124c07d852702ca 0xb9c03688b51e62 0x3c8c4ff83e5195e 0x7416281ed1966) (w 0x3ec6b3406d8056 0xac03688cb12fa 0x7416281ed1966 0x1b62818e1e8057)))) (q (q (q (w 0x2a746e68ebd1631 0x940368aeb0b5a 0x5941ac86f5065e 0x39d407d81e106a6) (w 0x2542036ccaf0926 0x3dd479788d3047a 0xcb449381718e76 0xac4aa835306b2)) (q (w 0x3b9c312421384c6 0x1d744a8868f199e 0xd3c493873b1e5e 0x255443586f9065a) (w 0x84c07682630056 0x98c0b889548527 0x5c6015829306a2 0x6ac0d48311161d))) (q (q (w 0x334c5f5807f0452 0x234c78b87370e72 0xd347bc8951047a 0x251c4a0806d1166) (w 0x3b4131895510d6 0x255c14983510426 0x47400e802b1122 0xd1c432402b82e2)) (q (w 0x39743528e6482e3 0x178a109c31d1bb2 0x2c9a114c4cd0b22 0x2d12131ca9b162e) (w 0x32bc53542939bfa 0x278c64b87d8858b 0xb4e394832d13e6 0x24e4119866d102d))))) (q (q (q (q (w 0x23443e882c51b42 0x32bc33982d31252 0x16042c881ed1966 0x58c29585ba858b) (w 0x21c0578f490c86 0x215c10c830d0d96 0x18746d088430ff6 0x1e9424189ed16ee)) (q (w 0xb9c2c885810fa2 0x3fc65783e513fe 0xb4e0f68cb31ace 0x1c9c24f861d1031) (w 0x1d3c2f18b791066 0xf944ff82d30ea6 0xfba169c1ed1966 0x2a6c60c86a51cba))) (q (q (w 0x22d424a848b11aa 0x2de42c88da88623 0x130431e43a79966 0x266c15743d3897a) (w 0x11964c883ef9a6a 0x286c1ea447d8012 0xf5626e878b15a2 0x251a241c3991321)) (q (w 0xf544d4848306e6 0x18c26e846f055e 0xf563368559154a 0xa9a249c36d1229) (w 0x278c20d80ed0d1e 0x163449789911406 0x357c45d89a511ea 0x33cc2f081d303c2)))) (q (q (q (w 0x226400e84bf0976 0x8bc4a389a90f1a 0xa9e00e84931132 0xfbc4c882cb04c9) (w 0xaa153c9a9054e 0x22647b8894708fa 0xf541b9811c8597 0xa9c3b0855b0596)) (q (w 0x19b41e9865b1302 0x267432b83d2823b 0x19b4616411d823a 0x4742fe899d054f) (w 0x4743788c988597 0x1e743d7805287df 0x31947a98459005a 0x112c4c8835106a6))) (q (q (w 0x196c26389950e2e 0x12f425d81851302 0x1be44ae8089097e 0xfbc4d486050dee) (w 0x244c84053823a 0x31941ea88988897 0x17f44ce80530df2 0x155c55243d5823a)) (q (w 0x14c1ea846488fb 0x14e08e85fd133a 0x24ba1eaca1114d9 0x17ec1ea44659d7e) (w 0x4742fe899d0df2 0x26a43c282ca87ab 0x16342ed42cb87de 0xf544c882cb134a)))))) (q (q (q (q (q (w 0x14c00e84bf0976 0x264427b8b608597 0x12fc25d85db0b1a 0x1a244d243d58802) (w 0x131c4ca845307aa 0x7416589810cb6 0x26741f789a900a6 0x47437c86f70bfa)) (q (w 0x14e25f84bd0976 0xf4a08ec18d06a5 0xb2e296818d8dee 0x12f425d865916e1) (w 0xfbe2a58d7c87ab 0x47429181211175 0x12fc25d85db1966 0x135e2c68cf28927))) (q (q (w 0x14c26b886d1349 0x190e32e8b708c77 0x12f425d863b133a 0x26941f4892e8c77) (w 0xc943c488f50fc6 0x124a1f4c0530c96 0xfbc4ca852d09ce 0xfa44a3822f1132)) (q (w 0x264425e811d1176 0x12ec2ed89a90c76 0x47665981d3097e 0x1ddc61285391c25) (w 0x24bc48a899504ee 0x12f437d832d0a5a 0x47402983d1097e 0x28b448a411d9352)))) (q (q (q (w 0x114a1f7c36107d3 0x1004249c4bd0976 0xfbc4ce411d823a 0x26a4029811d0cba) (w 0x1e4c1cd8be4823b 0xc942ad8f8f1966 0x175408e87610056 0x1cbc7b0892e823b)) (q (w 0x47400e855b1932 0x21ec1f3877e87df 0x22621f3c78b07a2 0x24141c7844b8896) (w 0x21a4051438f8f16 0x1b5c2c5870704ea 0x2a444a3838f087a 0xf443c589e707ce))) (q (q (w 0x14c32583ef1352 0x47608e801d0886 0x78a1c7c25710dd 0x4744c089a900a6) (w 0x1acc008842e83c7 0x254c6a486a30016 0x2444c855900c6 0x193c30481e3128e)) (q (w 0x26444d4878700a6 0x2e08e8981149e 0x78e326843b0881 0x1c2439b87391db1) (w 0xfbe1b4891487cf 0xdac40488a51665 0x78c4308b07118e 0x26541a0843b0a9a))))) (q (q (q (q (w 0x191c13b852d125e 0x245439086f30e5e 0x12fc25e800b1932 0x14c08e89810c12) (w 0x8bc1b688988017 0xda4005801d128e 0x36044c8400b922a 0x15342a98995085f)) (q (w 0x4744c084bf097a 0x6400888088883 0x286c2a1463b8036 0x293c4c880091132) (w 0x260430487610e2a 0x14c2208361023a 0x10c24145438016 0x182422085431352))) (q (q (w 0x14c005811d1302 0x120c2a980428883 0x182422087871352 0x14c005811d1302) (w 0x11063048bfe8087 0x327438d8aa71a85 0x50c2a8841f1366 0x26446c089950876)) (q (w 0x12fc25e834d0882 0x14c327800b0c12 0x2264031802b0e6a 0x251c021801d045e) (w 0x1fc2021c11d1302 0x2fe431d41438d72 0x260400581431922 0x2e0218053023a)))) (q (q (q (w 0xae3c287910055 0x2eec36a809b0f75 0x1d047118705040a 0x8243c68b0906ae) (w 0x154c00e404391ea 0x50e104801c8137 0x72104c78f0039 0x155400e43578f22)) (q (w 0x11063ca801c883f 0x72103c2070039 0x1e2c00e42038406 0x136626c801c8a87) (w 0x722a9c5c30039 0x170400e45558b7e 0x17062e3801c8b7f 0x722e1c5e90039))) (q (q (w 0x137400e45c58b8a 0x137e26f801c89bb 0x722e3c5e70039 0x17ac00e44e389c6) (w 0x15662ac801c8bcf 0x722a6c54d0039 0x17b400e454f8a9e 0x151e2a3801c8bd3)) (q (w 0x722f2c5e50039 0x7f400e45bd8b7a 0x7ee0fd801c83fb 0x720fcc1f90039) (w 0x82c00e420d841a 0x17ae2fc801c8417 0x722f6c5ef0039 0x17d400e45ef8be6)))))))) (q (q (q (q (q (q (q (w 0x17c62f8801c8be7 0x174a00ec5f70039 0x17542e745d38baa 0x8462ea82108b9f) (w 0x157a272c5d509c9 0x17543cb455f8baa 0xae3c9802a8bab 0xf9a2fac66d17f5)) (q (w 0x13541c243e78136 0x17de2a88c3a870b 0x3b620f8c09503e1 0x12243f745f98136) (w 0x1b5e1eb8b428d73 0x1bb2176c72f05d9 0x1c5605183150cca 0x3b123aac3e70eb5))) (q (q (w 0x2ed431d47878f26 0x1e4c3c3875b0e72 0x26c11788988f0f 0x2dac29047898aae) (w 0x1e1c11789468f17 0x1e3c3c287548f1f 0x147a3aac9a91132 0x12fc25e852d09ce)) (q (w 0x251c3c481250f1f 0x1c6c3c547918f0e 0x26523c5c43b09ee 0x494530878b0f22) (w 0x1e1c4a387890eaa 0x10ec49047559352 0x22438687a30586 0x11e4239808f011a)))) (q (q (q (w 0x12ac008478b88f6 0x17243c8c46f08da 0x17dc29d816907fe 0x1e8c161843b0cce) (w 0x22450f87130db2 0x11e4239808f011a 0x2444c873508f6 0x26443c58787128e)) (q (w 0x18ea0b4c9a90eaa 0x1c6c23685c90832 0x1e8c161843b0a76 0xcfc19e880900ba) (w 0x234044878b02d2 0x11ec23c8473011e 0x264400488991352 0x1763c389470eaa))) (q (q (w 0x5a6308827103c5 0x226402e855104c9 0x251c3aa89910012 0x17dc5b4405d8f0e) (w 0x2ce443682c304a2 0x4443d1889906c2 0x23404485050012 0x11ec23c8473011e)) (q (w 0x2a3a0f1c787128e 0x231c0984251824a 0x147c096811b0456 0x10ec27b82511132) (w 0x1740f189910f12 0x1c4a115c787128e 0x184411783e71eb6 0x4942038899067a))))) (q (q (q (q (w 0x12fc25e812d0236 0x78c4c88787128e 0x946115899500ba 0x1e3a20cc3711131) (w 0x251c0f189910f12 0x8ac4ca82510f0e 0x191c48a405d80ba 0x78c304805c83c7)) (q (w 0x17400588f880bb 0x23e41b289148017 0x2e0058981023a 0x17625e84bb0c85) (w 0x63625f818d098d 0x1bba0f1c65b132a 0x12f4165422b89ba 0x196c0c64251897e))) (q (q (w 0x2654128800a831b 0x33ac20d80128597 0x195432d86571302 0x22413289910596) (w 0x11e4239808f011a 0x2c02988f908f6 0x23e411784188027 0x251a132c00b00a6)) (q (w 0x23e413282cb86de 0x112a132c00b00a6 0x994009854f0a8e 0x357a225c787128e) (w 0x26441ea8ceb0906 0x11cc047808d0112 0x1e1c4a3847b08f2 0x17b426e89810016)))) (q (q (q (w 0xf561328ca70896 0x2a8c28f8125041d 0x14f40df83d509ee 0x17b406384dd030a) (w 0x2c02988f90bde 0x329c22587870026 0xf9c74c43d584ca 0x196c249446d8bf2)) (q (w 0x35f4200846d1302 0x329c225800b09ee 0x99400983d50b7a 0xf542a989a90906) (w 0x9943c389470026 0x17bc06385ec8017 0x99621d85068027 0xf5630783611589))) (q (q (w 0x1472225c25b0da1 0x156c4d4446d8802 0x63400588670907 0x94632e8250831b) (w 0x156c4d487771229 0x6344ce825184a2 0x26c4ca8981087a 0x11b20c6c00b0a8e)) (q (w 0x12ec296845309ce 0x17b2236c4bf097a 0x13dc0f2449389b2 0x14f626e85ec83cb) (w 0x195c1e9c5fd07a5 0x1b66005855a8bf3 0xec23aac18d0a79 0x60c10780a3054a)))))) (q (q (q (q (q (w 0xcf4092812b037a 0x147c009857d002e 0x1cfc27c85ef163a 0x193c38b81e28307) (w 0x26a40c1863b1a0a 0x26040c684930db2 0x96c5e641838eaa 0x4740c188f8831b)) (q (w 0x17d20c1c7551302 0x26a42aa82251db6 0xdc44a388990ab6 0x2c0c1836506de) (w 0x47447c825b179a 0x15cc28e41e38cda 0x18ec5238bbe844b 0x106c3358aff044a))) (q (q (w 0x78c4c042258136 0x1b6a0f1c183044a 0x26a42e083d31602 0x78c4ce84dd0db2) (w 0x11b44c042258306 0x2602112c995044a 0x89404d853504a2 0x78c4ce800b132a)) (q (w 0x1b644d442258306 0x8960c182250aa6 0x10ec4398b6b08d1 0x94626e809b0b7a) (w 0xa0e37682830b15 0x194405185bf0c75 0x11bc20a82830cca 0x26c0c18f5908d2)))) (q (q (q (w 0x70c2f5428389ba 0x26c0c180610146 0x29841ad87128763 0x11c45b585750ae6) (w 0xe5433286450762 0xa0c26e809b0306 0xec45b584708507 0x1bb458083170b7e)) (q (w 0x137404d81830506 0x2c042e084828507 0x137414186510dda 0x195432e86571302) (w 0x78c4ce800b044a 0x29d44d442258306 0x2c4d28b010b82 0x120a141c31d11b6))) (q (q (w 0x260426e82830db6 0x89447c811d00a6 0x2c0f1899d0306 0x29141b08c6c8307) (w 0x150c4d441e389ee 0x60e0c182258db2 0xa0e19f833d1011 0x196c0f1843d10cd)) (q (w 0xa0c229841b1302 0x109c4c086d91352 0x12f425d84010836 0x13dc296899483c7) (w 0x22ec095852309ce 0x12f425d85db0b2a 0x2c4d28183097e 0x60a0f1c1e30507))))) (q (q (q (q (w 0x139c232435b99e6 0x265429689f3122a 0xd8425f84bd1336 0x260402986d10466) (w 0x78e0f188f9023a 0x26a21cace171175 0x12fc26081e31c7e 0xe520f1c00b134a)) (q (w 0x60c00589a50b2a 0x239c76e88f8872b 0x10c497891506ca 0x269425f8d911176) (w 0x60c11789470016 0x23e2021c6d91352 0x10c02983b18506 0x22641ca835a8087))) (q (q (w 0x4741d840438086 0x26521adc0431302 0x21f422f812b0f1e 0xf4430489211176) (w 0x176c4d489810b2a 0x12ec2fc8e3f08a6 0x60c25f84c1097a 0x78c4ce800b134a)) (q (w 0x27421cac35b0802 0x13e41fe8b6b0ca2 0xec620e870309f6 0xdbc28f8789128d) (w 0x26942ca88bb0256 0xec467981830016 0x195432e86571302 0x78c4ce8183072a)))) (q (q (q (w 0xfa44d4435b86b6 0x269425f84c11c7e 0xd6c47c80530016 0xe562a489e086b7) (w 0xd6c0f1899d0bf2 0x184448b86668763 0x1c341d888f900a6 0x28821d8c54906b6)) (q (w 0x121452043d38aae 0x366445d811902f6 0x20245b583d31132 0x12f4029861106d6) (w 0x1c3c00589a5097e 0x60c1d8899506b6 0xb2a1d8c043083a 0x20241e98899045e))) (q (q (w 0xec447c85f90c22 0x26740c18043083a 0x114a021c35b03c6 0x197447c82830802) (w 0x26740218981023a 0x10e25e84bb03c6 0x269402184d71321 0x78e11281838016)) (q (w 0x12f425f8043085d 0xff4452863a844b 0x154c29d84fd09fe 0x153436c89a90e36) (w 0x10ec36682710306 0x22411282c30c9a 0x11e4239808f011a 0x3372044c60f08f6))))))) (q (q (q (q (q (q (w 0x26a41e8886712f6 0x96c62886310db2 0x10c1b081e3013a 0x2244c0811d11f2) (w 0x23656485ec8113 0x2674021805d1321 0x1c843a6405d8112 0x25d4580868f10d2)) (q (w 0x78c00589a50db6 0x2c02e89810906 0x2c0c184dc8017 0x2c32189808017) (w 0x10c4c884bd0976 0x72005c089133a 0x106202ec4df041a 0x23e402189910012))) (q (q (w 0xfbc4a3800b00a6 0x222400488d28017 0x14e004840c8087 0x19b46954089823e) (w 0x4761b2890c811f 0x15ec38940898112 0x15cc4d5411f8af2 0x19b4356862e8307)) (q (w 0x1cdc39c8edb0e0e 0x6c008840683c7 0x2a0a112cc610032 0x1ab4750422f8e0e) (w 0xb0e015875e8507 0x17aa165c277134d 0xe64499435b89b2 0x8cc0f1873b13e6)))) (q (q (q (w 0x2c6a1d8ca27045e 0x2c4ad43d38016 0xfbe00587a687d3 0x1ef220cc00b1039) (w 0x2c048442f8016 0x117e00587be8123 0x1eaa232c00b0f85 0x2c411446d8016)) (q (w 0x11e6005882e88e7 0x1e6a23dc00b0f49 0x2c40f44838016 0x12ee0058818890b) (w 0x322225ec00b1475 0x2c0f944bf8016 0x13060058d3883e7 0x350226bc00b1a51))) (q (q (w 0x2c6c144df8016 0x14d60058d9c89ff 0x2e4a2adc00b1b55 0x2c63c45738016) (w 0x15e60058e488aeb 0x2ff22bdc00b1d1d 0x2c1d445bf8016 0x17e60058b188753)) (q (w 0x340a307c00b1d45 0x2c79f463b8016 0x19160058e948c87 0x27d236cc00b13b9) (w 0x2c250471b8016 0x1d560058da68943 0x6ca3c3c00b19bd 0x2c6cb41b38016))))) (q (q (q (q (w 0x1e2e00588248f13 0x27b23c7c00b1f89 0x2c7e047958016 0x1e6e0058a148f2f) (w 0x2b7a3d1c00b190d 0x2c65647a58016 0x1eae0058bc88f4f 0x2d3a160c00b0581)) (q (w 0x2c26447af8016 0x1eee0058d668993 0x3332124c00b0491 0x2c52e47bd8016) (w 0x1f0600588dc8f7f 0x33a23e1c00b1b29 0x2c5cc47c78016 0x3e600580f88fc7))) (q (q (w 0xc6a3f7c00b1239 0x2c024431b8016 0x1f6600587d88093 0x1b2324c00b0c91) (w 0x2c3e8406d8016 0x2e00582928fa3 0xec412d839911f9 0x78e513822f03c6)) (q (w 0x8cc12d89f311e1 0x78c39d8927045e 0x2b40f941e38506 0x7ce4f084ae815b) (w 0xb1c1ee85c11a39 0x1062117c543060e 0xa4e2078283901a 0x99632684f704c9)))) (q (q (q (w 0x20e0418c370351 0x24a1d8c64f0a01 0x182412840938ca2 0x13dc326843b0a0e) (w 0x12be27c89d484a3 0x1c52280cbcd1dc9 0x1374220820d03fa 0xb8617080a28a0f)) (q (w 0x1c560f1835719a9 0x15e3a2817d00ad 0x1b6209ec26f0279 0xf7c05982e91936) (w 0x12ea3fdc72307ba 0x1d34400c4a70cea 0x202639189650aca 0x7a406684c719c1))) (q (q (w 0x2efc44e8131130a 0x12dc0768c03007e 0x136403f838d0e0e 0x305c0528967158e) (w 0x24cc364842f1536 0xe841d183a51232 0x1dac41586b10736 0x212c42488bf0f9e)) (q (w 0x158c2c085890ace 0x129c33a88010d3e 0xac44b2880915ce 0xfe5de86150e46) (w 0x1bfc06e899f0dd1 0x2b1c09884d9071a 0x158c0528e5d12ce 0x12fc54d8c170682)))))) (q (q (q (q (q (w 0x2464499831d090a 0xe843de8a6b117e 0x1fec65787c30736 0x2b9c34786910d2e) (w 0xfc4d88111177a 0xfe36182b112ca 0xd4a165c6470595 0x185c19886fd01aa)) (q (w 0x18414647fb84d6 0x20663a08ac69013 0x25ac45f8d1716b5 0x14a406b481d8e82) (w 0x19dc40d86fd01af 0x3d2405781630cf2 0x164407886d90fb2 0xf941ce839f0b02))) (q (q (w 0x36644ff874f06a6 0x1ca41b6889d03da 0x259440e8933065a 0x2464158868f0466) (w 0x1c5c2a9877c8cf3 0x8ae338822a903b 0x207e35b86a512cd 0x11ba411c4e30039)) (q (w 0x1a6461a482589ba 0x20be33886e69057 0x326c33a82e90979 0xf7c1ee80b30ed2) (w 0x1d3c253872312ca 0x20ce391894b15ce 0x1ce43af86b31edd 0x210e4da875b136a)))) (q (q (q (w 0x39d414387a71369 0x1e9e196896506a2 0x3cf40b18bf50115 0x1b643fb80af1e92) (w 0x8e46ff826b1952 0xd441f280f101fe 0x17f43d381ed06a6 0x237c19689650cae)) (q (w 0x31344d185548f4f 0x278a42dc73f0762 0x237c52a89f30cf2 0x19b45db877c8cf3) (w 0x278c25384d70736 0x295411987290e9e 0x32a473a8caf13e6 0x26c4358832d12ca))) (q (q (w 0x26c433c855511be 0x26dc39f885b0f4e 0x20cc42144d78ac6 0x158c1eb84d70742) (w 0x7f410680a289af 0x1e9e16386ea841b 0x63a419c3651231 0x15342f6486181da)) (q (w 0x17e02f82da90d7 0x2bd244cc3d11315 0x17043be48a5863a 0xe7c6ac48bb879a) (w 0x8fc20486229187 0x235e3388ad0918f 0x2eba1d8c5550761 0x236e31886e70602))))) (q (q (q (q (w 0x237631784ab0dc9 0x28a473c39d0979 0x1cc437e48f5840e 0x20ec135847b01aa) (w 0x128c2b185a31072 0x1a3c35f861f12ce 0xcb44b28e5f0ebe 0x23f411e88df136a)) (q (w 0x123c70848f99066 0x24cc41988fd1406 0x25941248cb8891f 0xc7446f883311fa) (w 0x1b3c4a489b69203 0x12ac22d896702b6 0x1edc37384010996 0x237c26b86b10bea))) (q (q (w 0x261433689650492 0x20cc47e832d06a6 0x24044c2865b1972 0x23f44b28248920b) (w 0xea44db49159066 0x237c358822b0cf2 0x24044828cb9122a 0x19e641988fd12ca)) (q (w 0x178c4b382c511f1 0x8ac26584d503da 0xd4c26b881f0dde 0x237c18e89f3065a) (w 0x20cc47e893316ba 0xb164d88cb90ce2 0x1c84394875b1369 0x25943e480d50dfa)))) (q (q (q (w 0x20cc47e8933065a 0x135e14389b489ab 0x135c0248dfd05a5 0x2d7446f89650ec2) (w 0x20cc47e86791362 0x135c6cf89b689af 0x8e4162898509aa 0xd4c4f98b5d005a)) (q (w 0x19e44d886570bfa 0x23f4499832d12ca 0x1e9a162c48f1066 0x123e3678d050b82) (w 0xf2a26ac65b1add 0x210a26bc77b09c6 0x1f7446f46798e8e 0x1da4361803f0596))) (q (q (w 0x20cc47e83a11232 0xfe33c89b50e52 0xf3c42d881f089d 0x28b41b68707113a) (w 0x26dc48c864f07ae 0x1e8201fc679007e 0xb8c10d8787005a 0xf7c4f98a03195e)) (q (w 0xdee196837b07ba 0xfe49982c5007d 0xb161a183451089 0x12941a880f90fb1) (w 0x2f1c3a98acb0e4a 0x19e67a98e770e9e 0xb061608f5317ed 0xc6018802f06b1))))))))) (q (q (q (q (q (q (q (q (w 0x1e523eec4791e85 0x41c284881f846e 0x143428984eb09da 0x13ae1788a0a820f) (w 0x13b6325827710e1 0x1ea42c3859908e5 0x180401680f70a1a 0x1ec3138d0b0dee)) (q (w 0x1ee32e84050c3e 0x3de34d8693103d 0x142633884dd08e1 0x282a2c3c3e512ad) (w 0x2b740dc82f115c6 0x296c5e18b6d0c7a 0x166621985fd080a 0x135240fc6c309a9))) (q (q (w 0x1d3433bc6770cea 0x37b43ec48438e4a 0x216e34b86911a7e 0x15d40eb48f98ae6) (w 0x1d4c54680f50946 0x1c9439383530c3e 0x75e3a686f50de2 0x39a2480c3691249)) (q (w 0x24165a989090056 0x137410185590bd5 0x24763368baa922b 0x2112490cb531211) (w 0x66c0bc81d104aa 0x66e54d8e6f0402 0xa7425680cb0145 0xf4603803505be)))) (q (q (q (w 0x69c0bc8175108a 0x2eea0e8ca9b00fe 0x2dd4039807915ee 0x744732874502fa) (w 0x666164819b0332 0x211403c8255052d 0x122c24a82a31832 0x10a20ccca9b0332)) (q (w 0x1a645e5419b89b2 0x35fc3e841d1847a 0x2c8434883511bd6 0xa5e23d8c548403) (w 0x2b60af80ad02c1 0x29f2164c02b0d75 0x16b47a444ad8056 0x24ae05a85da8d77))) (q (q (w 0x29e05380ab0bc1 0x1772055cb0b06bd 0x19d4364492f8b46 0x24ae49585dc926f) (w 0x176a06fc0e101bd 0x19d43a64947888a 0x254e5b7889c929f 0x223c44389311f3d)) (q (w 0x256e1b989549263 0x3b1a4aec4dd0dc9 0x13742f5496d8882 0xeca4bbc09b12eb) (w 0x13742ae43b389c6 0x75a4bdc5f30bde 0xc241f741d790b6 0xc0c033485b8616))))) (q (q (q (q (w 0x1de43be83cb156e 0x8540f1811080cf 0x19e210ac0090a0a 0x13ec1fe43038b1a) (w 0x90411c81d68797 0x7ec05141d78ae6 0x8ec3ca41fb8416 0x26061ac8dc107fb)) (q (w 0x2646252849f08a5 0x265612e84270985 0x156a4cbc1bb1425 0x1d3434882010ff6) (w 0x26663a7865d0b22 0xdea4cec79913e5 0x1dca4cfc72f0742 0x140c1e94773847a))) (q (q (w 0x268e0a181aa9343 0x10cc50c86f70a61 0x26a62198d06934b 0x35da4d5c6f10c7d) (w 0x1b2a275cd0709d6 0xe8465e49af85e2 0xcbc3cc49b38e5e 0x2db430287989377)) (q (w 0xbc479e49c19432 0x26cc0c58a02938f 0xac553418b9292 0x1dac17687549367) (w 0xcb41d0872f0752 0x2776157827685db 0xb8c1bc86f506fd 0x1be4378837c86f3)))) (q (q (q (w 0x18c2ac882493c3 0x279e23c8dba904b 0x11ca4f6ca75120d 0xd5c3ad49f58fd6) (w 0x28561198f5c9403 0x209250dc4011e21 0xdac34648258ce2 0x287e2a381f286d7)) (q (w 0x1f620e2c1c50af9 0x28d2513c6910d2e 0x7c251dc1470a8e 0x152415741f189c2) (w 0x4dc6dd44e188e2 0x3eac29884c708f2 0x1a9c62f4a418866 0x14c437987aa8d4f))) (q (q (w 0x291e2a18c4c948b 0x2332527c5431039 0x183453648cd86ca 0x5a6304816894ab) (w 0x16b404d83570a79 0x196c31f4a5d8b4a 0x21bc10c86051002 0x26642c088e50f32)) (q (w 0x1d34347823311aa 0x5b40414a6d8e9e 0x86c41b881b09f6 0x23943cc8995042e) (w 0x3fc0768a6d0092 0x3ec45588d501e2 0x1a3c4f9832d06a6 0x20e46887290e9a)))))) (q (q (q (q (q (w 0x16442c08a7908e5 0x8e41a9874f0ffe 0x39d418d499586a2 0x3b44c14a6d91aa) (w 0x26c53688e506a6 0x29b646c88d1065a 0x3b4598899511c9 0x29b41a8823306a6)) (q (w 0x23a4394808311b2 0x2334468832d11aa 0xac6298f488107 0xe6c1ce87350db2) (w 0x23ac38c8ca907be 0x23540f683a907ca 0x20c46688d111a6 0x1df42aa86a6932b))) (q (q (w 0x23ac38c87850eae 0x1a9e0f1839b0742 0x27cc6ba868911d5 0x234419688d506a6) (w 0x234c47286a711ca 0x20c4ca88d1119a 0x14d43cf83788d4f 0x1ccc1ef83dd03d2)) (q (w 0x3c407f8b4b06f6 0xde6654832d06a6 0x1d5c3be855518e1 0x23ac38c87350f0a) (w 0x8e41bc839b0742 0x23544ca86a713e6 0x20c46688d111a6 0xdee2d089c08107)))) (q (q (q (w 0x20e041836d1111 0x20c46f836d0085 0x2db44e384d48107 0xcc40188acc8b43) (w 0xd446f58d9b065e 0x36642a181c08d4f 0x109c45586391326 0x1cce336825d1c6e)) (q (w 0x147c5428a390abd 0x222468b88ab0232 0x10c46f84fb0cda 0x234c474808306da) (w 0x38f45d683908f3f 0x1d041a0879f0a86 0x1c641e287330262 0x20c02188df11d6))) (q (q (w 0xdb444488d3119a 0x23460158d5e8f3f 0x9fc3158e331c25 0x4c427d8ebf0f3e) (w 0x22241e2873311a6 0x20c475871911a2 0x23341b6804311be 0x3afc27c85008c57)) (q (w 0x19b4315860d0496 0xdb402188df0106 0xcbc6e1462b91d6 0x148a399ccaf1e7a) (w 0x13dc38f8e831de6 0x34bc3b388e10b4a 0x16043dd880101da 0x1c8c46f86150682))))) (q (q (q (q (w 0x2ef446a87c11156 0x10c4d988e915ce 0x18ac041836d1112 0x2c9a3cfc8d3119a) (w 0x1c7c2a387130c1a 0x158c25d48d189ee 0x148c46c8ef30cee 0x20dc59381190136)) (q (w 0x185446a87130c1a 0x368433b8cb0906f 0x396c6a9823311b2 0x185449d88370e02) (w 0x129c347866d1c6e 0x1e7c46888e115ce 0x22ac4d988e9177a 0x235446988890f82))) (q (q (w 0x10c46f862b119a 0x1e7e041834106da 0x13e47408cab1db5 0x18ba41bc66d0e06) (w 0x20dc3cf870717c2 0x237c1a08ae70d1e 0x18ac4d988e90cda 0x2334041836d0086)) (q (w 0x1e7e17882688c57 0x1e7431e86410fca 0x18f43cf86409157 0x9a417782e48f3f) (w 0xbcc17483dc85cb 0x1a3c26e86e885d3 0xf9457387bd060e 0x1b0c17487870d96)))) (q (q (q (w 0x1e743f282e50c7e 0x17f435382410472 0x214c6fe84430cae 0xd8a172ccaf14d6) (w 0xc341cd80af1d92 0x234c3c383e507be 0xdb444480830682 0x150c36d48df8fee)) (q (w 0x19a426e88eb0db7 0x235418382e713fe 0x264e3a08a4691c3 0x330c1cd83a311d6) (w 0x9dc46f88e107ba 0x32bc53582e50c8e 0x234c46688d50ce2 0xdb402188890106))) (q (q (w 0x20a172c62b11ca 0xb9447488e19366 0x151c6be42e5919a 0x238647088cc932b) (w 0x2bc37e832f0115 0x17f426383e5009e 0x2e843648787097e 0x15942b387671d7a)) (q (w 0x2ef43de86970b3e 0x19740eb872315ce 0x214c41c87f71bfa 0x22e46a8caf14d6) (w 0x9da3dec2e90d95 0xf724e3c2671862 0x17f431f8dff05de 0xf44785843c9473))))))) (q (q (q (q (q (q (w 0x384c46f8a390eee 0x37f432e87bd138e 0x23546578a6b10a6 0x23ac3a083c50e32) (w 0x236447088e90116 0x10c31588e505ca 0x234c466836d1112 0x1c1c51640438106)) (q (w 0x8cc07684c28107 0x3b42045c9f31406 0x127c22d42e58686 0x50c4bb44a5894a) (w 0x110411544c38882 0x10e1b480428c57 0x1062444c5a50be1 0x10f2466c7250e4e))) (q (q (w 0x192c3bf887b0aa6 0x1e0a43dc54307a2 0xac15348d387a2 0x18341a3871291ab) (w 0x1ca44f5808a91b3 0x300444d835e8117 0x159c3a7489b8a46 0x1a5c23948df8dfa)) (q (w 0x2662470c50b0e96 0x197c3c148e58e52 0x23a605b878a8cbf 0x1c241f381e31f7d) (w 0x23ae004811087cf 0x103c017802702c9 0xbe0158758804f 0x12ba33dc67d0cf5)))) (q (q (q (w 0x151c28f44af8136 0x2dc3d1467d89ee 0x10e02188ce938f 0x1fec30b8ca10831) (w 0x1a4434b8351177a 0x2d82467c72315ce 0x12546384a47985e 0x1e4c283897694db)) (q (w 0x20be52b882e8a0f 0x7262bb81c90b9d 0x31c22bbc70b0eb5 0x2a0e3af875b0e72) (w 0x2a162448c710ebd 0x3e22545c4f70abd 0x2a3658885230e12 0xb0e66984b10585))) (q (q (w 0xb0c548c02b0eb5 0xb0e08e88f1151a 0x1cec3ae868f059d 0x197411e8b5d124e) (w 0xb0c07688d512a2 0xb0e021811d11e2 0x1974167868f1d41 0x24e2167c0ed047a)) (q (w 0x2d9c74e873b03c6 0xb3e1618043059e 0xa9c3af842b0eb5 0x2a3622187930857) (w 0x2a3254ec71f05c9 0x10aa167c2c3059e 0x110c3c98c6b0256 0x148c54585248857))))) (q (q (q (q (w 0xb0c167842a951b 0x2d7455389328587 0xb3e3c982a71362 0x252c167836f11f9) (w 0x23c2161c0430586 0x2952167c3650056 0x2dac291442b8496 0x2a8e38487370e72)) (q (w 0x66a064c0c909c9 0x7e447a419b89ba 0x1bd411d835091eb 0x1ebe3d7874d1526) (w 0x192c1e783150dcd 0xf3e434864f07a2 0x19742028cef020d 0x11e2083c69b0d26))) (q (q (w 0x1b2c50588510b56 0x31dc31e82f118e6 0x34407b48698bfa 0xaf40ca81970ae2) (w 0x21a42228623047e 0x1a6c34985fd0cba 0x6ec3b28a0a81ef 0x188c17882bb07c2)) (q (w 0xfcc1f88ac118ee 0x79c2f185dd01ee 0x197472786930bfa 0x259409584b481ef) (w 0x1a3c07b8cef116a 0x23cc119869912f2 0x17f41f88623047a 0xe8449440f78cba)))) (q (q (q (w 0x2a5443b83e116a6 0xaec47980f70bb2 0x25e43118453047a 0x19742fe83f307e2) (w 0x1fa207bc6990d1e 0xaf63cf8bd50f66 0xf9225ac2ef04d1 0x187c31185718576)) (q (w 0x2fba2ecc5fd0cba 0x2a961ee87b385e6 0x2ac60f781db08be 0x3e5255bc36d1e51) (w 0x223421b8f971dfa 0x15fc2864437956e 0x10dc2198ba28a1b 0x11e43ce84f30a1a))) (q (q (w 0x17640f381ed1562 0xaec349869b01ee 0x187c11e823f046e 0x3de2fe865d0c46) (w 0x168c1f08e4f0f11 0x214441d860f0d96 0xf8623c847b08e6 0x13c433d80d90a61)) (q (w 0x1a4c61a82371e7a 0x100c20283f107c2 0xbc45d180f70812 0x2db42fe84330c7a) (w 0x6e426344f38cba 0x13c4048850d8a62 0xbc43cf8f3d0fd2 0x24ba278c4330c7a)))))) (q (q (q (q (q (w 0x11cc2d3883b0c1e 0x86461a869308f6 0xfc4279830b09e2 0x3dc2048403080a) (w 0x10cc31e82f11746 0x13ce32e8b6d0bfa 0x8dc2bfc7e70f3d 0x13cc34c8c350016)) (q (w 0x17f432e84331746 0x1f72005c0f707e2 0x1a6453a8d4b14f2 0x12f2279c2b10c2a) (w 0xc2c36585a31e32 0x11ec1f088511076 0x6ec1ef43e188f2 0x1e7c22285e10b4f))) (q (q (w 0x373405c45d983b6 0x29c18581ef099e 0x20fc2ec85bb08be 0x11143cf40a78fca) (w 0x1f9c2dd85db0173 0x1b1423683ef108e 0x169c2ee45d99c9e 0x20b42d185d903b6)) (q (w 0x2c61a8237014e 0x100c27983e10d8a 0x17f407b83f1080a 0x10141f086930cba) (w 0x3dc1f8840309e6 0x76c0f7845e814f 0x6ec05c85e087c3 0x13ce2b285e08173)))) (q (q (q (w 0x1b2a2d3ce4f099e 0x31da2ecc853097e 0x159c22286fd0442 0x2e42ee85e10ad2) (w 0x2e632e85fd0b56 0x1bf463b82210f3d 0x17742f08567088a 0x2e450587650ec6)) (q (w 0x12042fe85d90fce 0xf7c05cc65d0b4e 0x159c4a345a781ee 0x88c10f86fd18ee) (w 0x87e2fe8299057e 0xe8410f823d086d 0x16a4396876b07b2 0xf8450584ff0fda))) (q (q (w 0x169c0ed81ef03da 0x102420280a70902 0x29e07b84030016 0x176a10fc5a91ae5) (w 0x9a2111c56f0ad2 0x159c2ed42998442 0x183c6eb42bf8ada 0x168c2f185db03b6)) (q (w 0x88c23c87250e56 0x330c21b41db905a 0x1a042338c350566 0x1bf415f84790d26) (w 0x11140ed863f0532 0x100c00580a70c7a 0x17f407b83f1080a 0x380c21b42238cba))))) (q (q (q (q (w 0x35406d80e90533 0x178a159c2bf09ea 0x36414c42bf89e6 0x1bf4110879d0662) (w 0x76c11187e90566 0x1024201840507e2 0x111c222863f0016 0x3dc2fe80a70c7a)) (q (w 0x8dc134400b8cba 0x76e34c8b2101b3 0x36634980d91869 0x76c2d1883b08f6) (w 0x1f941f085e3057e 0x18f431f84450016 0xfc42fe865d014e 0x2e07b8403080a))) (q (q (w 0x2c18485fd1549 0x3e44446400b8cba 0x76e222863c814f 0x2a110c36d1115) (w 0x1d942dd422396aa 0x18fc22285a70bc2 0x79c07b8c7716da 0xc2423688470016)) (q (w 0x17f432e82230616 0x100c06c84bc8533 0xc2c1f787e70532 0x3dc1f882230612) (w 0xafc05c81da81b3 0x11e205cc65d0bfa 0x1f9406980d50cf6 0xae41348f3d031e)))) (q (q (q (w 0x214463d40d5846e 0x35461a869308f2 0x17842228c770c7a 0x36479181bb036a) (w 0x100c1f885fd0172 0x79c32e80f70812 0x2e611183090016 0x2db431f86c50b75)) (q (w 0x1a4c61a823704d2 0x1f9c2368847097a 0x3562fe865d07de 0x2e00580b913ed) (w 0x11e205cc65d118d 0x243a06cc6930d36 0x151c44f40f79e6a 0x8f47cd41db913a))) (q (q (w 0x22a444584bf0447 0x1c7c511855306ca 0xdb444e889f03b6 0x88c053429981ee) (w 0xace07b8925097e 0x154c29d8709149d 0xacc48d854f0e2e 0x61414c888d0736)) (q (w 0x4cc6d1815e8533 0xace491871f146a 0x13dc2a3861514b2 0x312c4fe8a348813) (w 0xd5c15944378dfe 0x151c21b84f70812 0x88c47e42b3830a 0xacc48c896506ca)))))))) (q (q (q (q (q (q (w 0x2c22184bf14ea 0xaca111c5fd0172 0x2d4c4db890903a2 0xc2c00584430446) (w 0xace2a38a228447 0x113c2a187351039 0x88c38b85530566 0x2c22181850562)) (q (w 0x29cc4de42238736 0x10263a08735126a 0x13a4140836511fd 0x3b845ca82b1137a) (w 0x1df43bd85550d9e 0xa044de44378a86 0x102421b87190eb6 0xe6c00582b10a86))) (q (q (w 0x24d41ab8aa68813 0x26fc53a83a1137a 0xc2c14c82230812 0x110c05c83e507be) (w 0xf92111c00b0bfa 0x1662111c2231cda 0x23f214cc5050732 0xcbc2d044099066)) (q (w 0x241c11e83510662 0x331221bc5fd12f2 0xd5c3ab86eb09b2 0x30d4415868f086e) (w 0xc1c18584f1046e 0x2db400588f307ca 0x17f431e86c30172 0x10de111865d0866)))) (q (q (q (w 0xcbc1f8830b09e1 0x8f41a88a4907ca 0x88c05c8b6d0cba 0x8945b244678bfa) (w 0x15843ab87370e72 0x11ee36186eb09b2 0x1a3c23d83570ac1 0x2c1eb8c351056)) (q (w 0x88c2fe84330c7a 0xf941838467086e 0x32ec27844378cba 0xc2c21b82370576) (w 0x2e45b6865d07ca 0x12f205cc5fd0446 0x131c29984ef026e 0x14343c542238866))) (q (q (w 0x114c0c9869b09be 0x17f432e863d0c3e 0xbc411b800b0866 0x10cc32e85fd0c7a) (w 0x10cc32e8add16da 0x58a0c9cf991492 0x2d60288459016a 0x25444e58793140d)) (q (w 0x119e07d80e8886f 0x2a223dc1191089 0xbe424b40a99cea 0x123a155cbad0556) (w 0x16542ef42f98d4a 0x1b3c26b82f8891f 0xc86190804285f3 0x23f426bc0091115))))) (q (q (q (q (w 0x3cc2cb863a89bf 0x13a6606804281e7 0x13ce75e892b08bd 0xeae23988070755) (w 0x23da080c5910201 0x7227ac9030cba 0x26c26f41fb83f6 0x74c44444df8ab2)) (q (w 0x1e5c25c847289ff 0x3704321846d1a7e 0x3d5a25cc3dd0616 0x10cc4a6450d8b5e) (w 0x95e12b80428adb 0x15be44f80091359 0x10a2d3c61107fd 0x641fd45ab940a))) (q (q (w 0x10a2ddc01b0022 0xfac021424f849e 0x193421e858a87d7 0x213a2efc8710ca2) (w 0x7d2321c1290232 0xdb447641f58cda 0x23f400482208cf7 0x7ee26e81fa8d03)) (q (w 0x3cba358c6b10085 0x220452a46cb83c6 0x13dc27d83cb087a 0x1cb638f82b28e57) (w 0xbb23b1cca50085 0xd5c3af418b8316 0x280462e86b305db 0x224c0c58f288f17)))) (q (q (q (w 0x26c4ea47e9911a 0x2f347e787948fdb 0xcbc1ac82330476 0x147c6db80ed0662) (w 0x1f4c3cb482d8a3a 0x3eac1d280db0272 0x10cc5d084c70a66 0x76c21e89cf0fde)) (q (w 0x1fb444b882d0a8e 0x20dc33683651116 0x1d3c21285051126 0x29d44518dc10e46) (w 0x229c573869d0d1e 0x1fa444783410f16 0x210c44b40db911a 0x362a09cc7f5071e))) (q (q (w 0x1d9c0c2889f03b6 0x1fd40fa838f0272 0x224c45184bb1002 0x1a3c02187230a0a) (w 0x3ca209ccae7094e 0x2b9c212813911f2 0x1c8c3a7888d0b12 0x224c3c588a701b6)) (q (w 0x38b41d186688273 0x1d543b541db8e46 0x2e9c2f38862871f 0x39ac03f88950356) (w 0x3e841a08a9b00ae 0xe84446888f1262 0x4e4443838f0736 0x224c573868f03b6)))))) (q (q (q (q (q (w 0x36c0218723084a 0xf9206dc78b114e 0x1c8c32487c70c1e 0x19d471f413983b6) (w 0xf940f785d70f12 0x1daa1c7c59107ba 0x2b1a2c4c3d90bae 0xe340d58863018e)) (q (w 0x3e84735807f090e 0x24c454d83411d5a 0xe6c1d0888d111e 0x10c1c7858907be) (w 0x2b9c443868f0272 0x224c5c68daf0e9e 0x31e39180db084a 0xe3635186b30449))) (q (q (w 0x229c20689b31115 0x1b2c453438f818e 0x27dc06d40c7818e 0x16261c7888f0742) (w 0x13dc5c28fbf0355 0x31fc1ef889f03a6 0x31c2c488870256 0x223c1d0818b1116)) (q (w 0x224c21280db071e 0x36e1308042818f 0x10a130c60910f9 0x1acc577438f97da) (w 0x162639a83ce884b 0x3c0c2c486a30849 0x10f43bb442587a2 0xf3a212c443084a)))) (q (q (q (w 0x1094453872913d6 0x109638c8a4b111e 0x2742c4c6af11b9 0x20e04184248bcf) (w 0x2d8a212c7350eb5 0xb3444a460f8866 0x3e8455f896b09c6 0xf1478388191536)) (q (w 0x221c024888f0e82 0x224c2e5804303ae 0x109445380830cb6 0x1b0c307889e859b) (w 0x3ca2324c77b103a 0x1ca43a6868f059a 0x229c1e282cd911e 0x1d0416646cb884a))) (q (q (w 0x109445386cb0c92 0x222a166c7190106 0x14944a989311bf2 0x227c2ed85370b2a) (w 0x99c219844506c6 0x1b0c2d2863f16c6 0x1d041a08e3d0efa 0x100411989e3111e)) (q (w 0x2dcc30f8621113a 0x111638c865b0bfa 0xa24065896b0421 0xc8c03b83690516) (w 0x17241638aef09b6 0xd8c44f81491e96 0x18fc5b182670866 0x1df436186d50d9e))))) (q (q (q (w 0x17f43a083411c7a 0xb3438c80830cb6 0xd94472888a8197 0x10c0658211911e) (w 0x224c222868f0d32 0x842041c2cd0106 0xb344498083078a 0x20c21288a68107)) (q (w 0x11c42a682ae8107 0x2c11e86a68197 0x1c440a42118cae 0xe4c0bf896f0146) (w 0xb8c36c417f8e82 0xa2e2de85ee8513 0xa1c6af87810085 0x31c4f988a90f0a))) (q (w 0x2022143c3651116 0xa6c33880c30466 0x99c70981cd1602 0x195c2fe88970c7e) (w 0x1b0c3be8a4b0106 0x31c45483c50ef6 0x107 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,5704785945),(5,3800484196077745479725),(8,128657491853445),(9,1153043564894232672),(10,454892702778204165),(12,128657491853459),(13,128657491853475),(14,9445732883617782431840),(16,7231902881003271716997),(19,97926090784102505085403161),(20,140204577882170),(21,17249050677),(23,139105000063029),(24,4630945797),(25,70125077059533475927064717),(27,70125667490451823923609733),(28,12953501724),(31,1153038065322328129),(33,1409068),(34,3984965150914137309189),(35,139104798384301),(36,309515538740393999324317917212),(37,68725584338964),(39,328791912003870725),(41,99516003557441),(43,986391134677999764),(44,4612122914322634711060),(46,77379443782593027605930080),(47,72242025639121463295713420),(50,900803498022609028),(51,633902378359595177780024975504),(53,631420753558776215540413472915),(54,38386973738387539285483545),(55,69218862436267560658968708),(58,139104127500388),(61,3984951630217771237405),(65,5192915902910308131493508979105816),(68,864790644794761301),(69,8449568160240133169205),(70,77379222385622150657876064),(71,125906229502115),(72,222654191878160),(73,9445791439210440949862),(76,923333042776555660),(77,119311307448416),(78,15638241382),(80,139103590695093),(81,11678236816),(83,12214239256),(84,1026922973178863641),(85,950359039124078738),(86,237703832053142425012367704084),(88,29319845709387882234544132),(90,3837251568588969656337),(92,3800484182883068911648),(93,1031441424669900933),(95,4787228092525588892457806144503953),(96,53199119357137852752724021),(98,38386973738388089041428505),(99,83571407069208),(100,633897239908289924001361887329),(101,574467049787523849988632010848),(106,140213118601925196036069902126078364991504),(107,3505286743602889973783),(108,14499631789826468495405),(109,125906229436460),(111,1126004372997841043),(113,15302303844),(114,77379960277921240930713748),(116,55528894341140),(121,2535551294268739985039415469842436),(123,548888),(124,4612068860683155292205),(128,68725986926637),(131,32946955241179434201751581),(132,4612172453919945162781),(136,1026937271796375576),(137,15302074468),(142,12886384704),(143,1108009767845380251),(152,729663412841750553),(156,4686035998006391087149),(158,8449433042358728163491),(159,9076770979995400216723),(161,106113677893728),(162,519994362848713737483528077444),(165,819742003801809042),(166,117658147291287),(167,102266795630643),(168,963870386419859607),(174,139104999809197),(179,100066363891861),(180,118210990202982),(184,7084391995850875764800),(185,1482819),(187,1153047410500821165),(191,5172581491664867891192408353120418),(193,1108009768114151602),(194,13423403111),(195,486444290798067732),(197,4685770268035720323096),(198,129208187396277),(200,1062977070777671843),(201,31133566489232894897692717),(204,9371815286988483043454),(205,954878033189175392),(206,9224389968582357172326),(207,29140078239749),(208,9335119983066211385372),(214,549474892626935839),(215,34636696854536),(217,1765446791144415257),(224,77380661402803833541066908),(226,9224371956382669463703),(228,122609909063777),(232,563005483657895981),(235,37782769240624343101571101),(237,572025876582506543),(241,16980599013),(242,8412688193342863409352),(245,436889297707253777),(248,110511657197708),(249,9224344932586083491942),(250,135805525598381),(252,88521357631584),(253,77379443782593026330927200),(254,106113677910112),(256,2535558722513586118023980027125796),(257,88521223381088),(259,88521223315552),(260,141304358510688),(261,88520954880096),(262,106114550341728),(264,31133566534274938283925549),(265,76774833105157995984101502),(266,139105065934913),(271,69826371133531),(272,100617393963032),(273,17614360265098335764491118244803059728),(274,1053962173263904895),(276,563003284903239712),(277,1153051260469248096),(278,9224480046622017118371),(279,9408911431621575180353),(290,9408965497909331353757),(292,2435262984144590053401),(294,8707705475438841536675),(295,125905155678252),(296,968391031362732128),(299,15369281580),(304,1071980970558169190),(305,7969952811029311627421),(306,999917329072070758),(309,14647169694375189192722),(310,8560081979953923776648),(312,11208515686),(314,11745419366),(315,12282290278),(316,100616522457190),(317,562997787881611289),(318,819750800901554279),(320,77078318979195458072092697),(321,1463728159052103746),(322,855784546460942438),(323,9334876743596088188952),(324,220700573882892304),(325,9445719372819370082400),(327,1144045712696524903),(328,571991241496305699),(329,262470492258837264976979705860),(331,262472306053458114634186244126),(332,31435871794170939535073345),(333,77380661420849018376011920),(339,17181941989),(341,609136625364710829159387250790),(343,14362927207),(345,9076798001594171441248),(346,5839020054),(347,562982392571469850),(350,2109625644049242632909679321350148),(351,53332421509152),(352,562996687095111725),(353,9334827206750241366080),(354,1144014922679615614),(355,11879686302),(356,1139536612356890677),(357,130857253134438),(359,1157564205341532224),(361,2555893127110266504438387841605657),(366,1044931881714614281),(368,10604380207),(370,9224480048271284691107),(372,7449616431),(374,16980476000),(379,959369537115234437),(380,633902378359595184926246674528),(385,563003285440053301),(391,7859258846234472407188),(392,8670811984535327440924),(393,8449631219985866236036),(394,12953460894),(396,1153052362061488304),(397,309515538740362470278232768537),(399,8707732492637753811089),(400,12953460780),(409,9261224894537699205244),(411,68726255485005),(427,17249050720),(429,1153040265621274720),(432,15369789542),(435,125356607307800),(437,9224444023324234039398),(444,19949674379626579671400473),(445,2089335803480809228236259997138948),(449,102266795630628),(450,1153052361860161737),(452,959365136853868677),(454,1139541012483932287),(455,1153052360249057324),(458,8375790200495499812966),(460,116556756066369),(467,980486293957030763960207810592),(468,4685909880174327324725),(469,2150158270166174264548589119586334),(472,9445881521097921052768),(473,941358437811839072),(475,106115691372688),(476,122605680648274),(485,117112149655684),(487,1153061709118537830),(488,17114718310),(489,4648863265240255807504),(490,1062975420436652134),(496,1765464384605634593),(499,9335183021911424737376),(500,20771398479256600140808539458827862020),(501,139103590637612),(503,217706389553168),(508,108312768168068),(509,109412279795844),(510,2150158270166174214999096204476434),(511,124805442584708),(515,729663412842258497),(516,14227767348),(518,12147949592),(519,11953868503918762827780),(520,5071110013759900927613826598215804),(521,11953940565911115702276),(524,1783483732595408962),(527,119311307055200),(530,17181958397),(532,954875284611965060),(533,125908377215139),(534,1253443),(535,213858098855952),(538,179226167279687),(539,125352647884864),(540,179227241136199),(541,118210990497894),(542,14362935495),(543,9076870068534930620518),(544,17248559200),(549,1031441426146566246),(551,9408974501257744490521),(552,70729687574824625701625989),(559,215507366297616),(562,220455168622608),(563,454892702442692633),(566,224853215133712),(569,1837526928123854914),(572,1769972933713297474),(573,76774648588173814159933566),(574,8560320691627378286695),(577,1751958535203815490),(578,262472305979671137239836409884),(579,112710814679172),(582,1144045712696500327),(583,4612122919273658589213),(584,120407396073604),(585,1153043564894724192),(587,9076870068534930358374),(592,30527812154203187353722896),(594,490949539156008968),(596,663550369827195340507324743684),(598,139100771688501),(599,1031444725486919776),(601,116561655931021),(602,161632437461026),(604,2535538904893675975625619351519256),(605,32947139744651717296799788),(606,32039854976030799500132368),(607,1783495275789672464),(608,215421515808933400127878594564),(609,959377234501804128),(610,125906296545426),(611,463922444504809545),(612,309517049491853658787655467012),(616,1513254010118275088),(617,1513262256791060496),(618,495452590436966473),(619,810731501515186228),(620,14027432032),(622,14027399264),(623,8006792250477536354356),(624,574468561203061794159583101031),(625,14026940512),(626,941364485729419361),(628,1044961020786016300),(629,2555846084784310705146827488018448),(630,135255702298726),(632,17282053276055626999836204195064709124),(633,118479416344720868509450270),(634,1026930678283706420),(639,972891875164545057),(640,8560320698775345209508),(641,34636696854548),(643,76473118339252731033469024),(644,972888033585070176),(645,68726658211932),(646,436896998114189343),(648,47834259251231),(666,163424105150033683786210869252),(670,1153043564894691424),(672,572011034249224245),(673,17249067104),(675,119311441764448),(678,119311441666144),(679,119311441272928),(681,140202699579488),(682,140202699612256),(684,119310501748832),(685,14610384323408709820482),(687,977398780306587745),(688,16912916604),(694,7896071211305891586112),(695,963886878691082305),(696,490928096531488800),(697,4612140918277193105437),(698,32040260867454665727688722),(699,17181941939),(700,14610384323408374276162),(701,314474552637028735326242455568),(703,14647183225518056587298),(705,572010485097168925),(707,1144019866924482592),(708,9445804950009323208909),(709,1071984267951915110),(716,38085000704554443385512009),(720,2089338282685950343308395711447044),(723,124804368728166),(725,1044961022799421484),(728,572024229395660831),(731,1044931881579372553),(732,12913288357932669026334),(733,128657491853511),(734,122610245099616),(735,29015916919841163728584720),(736,140202699120736),(737,141302210764896),(738,122609976205408),(739,122609573568608),(741,563006585048571949),(742,140204578537635),(743,1004422578033639521),(744,100067035111527),(745,1144036915261194337),(746,1157564759123951713),(748,119687751796449950673780752),(751,1058473469204021350),(754,122610110439520),(755,9445804948359854268518),(756,141301808111712),(757,1153040265822601312),(758,1153043564894748768),(759,1153043564894355552),(760,999917878492004448),(761,1153043564357484640),(762,15369535661),(763,9076766468696171503718),(764,2361467000100271407120),(771,999917878961954963),(772,15638012006),(775,495452590638293065),(776,15235047526),(781,454910296507981849),(782,1787965339506941977),(789,1062960025931481184),(793,1062975419295572070),(797,3726688208735562776580),(801,8412674653403164614756),(802,3173047162755119988752),(803,16577388646),(805,1908838),(806,16577650790),(807,17114783846),(808,16040943718),(809,117111143162004),(815,77078245480484180512456806),(816,140203772993638),(817,139103590260838),(818,16040452198),(819,7969961829224621981798),(820,4686036000755170156606),(827,490951190168395849),(828,563000536660983861),(829,12080848948),(830,118211795386464),(831,8080516172533394997372),(832,954863738396614708),(833,9445800448059164459184),(836,17114833125),(851,3837377677078271795236),(853,8449626716386238865554),(856,15906676780),(860,8634121187518869840077),(861,572010484828872721),(862,8560320691627646886052),(868,1648378493627318318),(870,1031442525658071142),(872,1031441426146426982),(873,129757741342822),(875,7121222423156741546037),(876,220701673461628944),(877,9408776336827094974560),(880,29139474292761),(881,29139205824517),(906,16980418656),(909,309512213456488770397886849054),(910,1071984266945257574),(917,609135718190843377104813326438),(918,8191322759758202986592),(921,2435208933801296338948),(936,68726725247027),(945,139105000005676),(953,7969952765943562543149),(954,105565331554329),(955,140201021595750),(959,1153061708313116862),(963,1783461189653897241),(964,314468809833462620625153024016),(965,139098422247448),(967,314474552452529779288702296092),(968,579426064126848921316006887557),(970,32039854976030798694727684),(971,15053106174029839482925),(972,30225580658762185879732228),(973,21763063050494030152540164),(974,1769950939722170372),(975,10847153946333888954402),(976,1787965338231652356),(977,32039854998554296940249104),(978,314470018906856187842930130960),(979,9445804952206936744094),(980,1842008533760098308),(981,2535603289261916225449469965516844),(983,309517654397548374266055335954),(984,3252489),(985,468430992672546863),(986,3350793),(987,1153047412648313005),(989,3578965623612744343572),(990,1648386740300103745),(991,15053106150388259004461),(992,4685770268035317473305),(993,37782953708065080196964377),(994,172883715272957970601425180759861584084996),(996,207993875130472238561800372228),(997,3252501),(999,3252503),(1000,14610384314612012646466),(1002,9224480051020600803506),(1003,3006759),(1004,2211045117289995720523604704927762),(1005,3350811),(1006,38085258972476226149040174),(1007,140754468774089),(1009,250093812170479058623748546581),(1011,3252519),(1013,3350823),(1016,1062975419899781222),(1017,68725584339012),(1018,125908377215149),(1020,100067638255641),(1021,119990389093253819870388261),(1022,3350833),(1023,15089733919009159716885),(1024,33551713334925124348428332),(1026,2555893124389777437819011969785872),(1027,3350847),(1030,3252549),(1031,139103590326435),(1033,3252551),(1035,1058473471150235812),(1036,9408681751339114668176),(1037,549471593689333786),(1039,1076416942367760457),(1040,65965413987461547400737329301910863876),(1041,9445732883614561083488),(1042,110514207400032),(1043,2760999),(1045,563006585048506404),(1047,9445804952206466089004),(1048,56523665410635824920395908),(1049,14228562004),(1051,8707894644217726066866),(1057,563008784206323785),(1062,12147982364),(1063,1026909785281298532),(1066,729668911339962396),(1069,1783461189855322142),(1070,12214337564),(1071,810737003167514676),(1072,671053938610618380),(1074,864780198695960640),(1075,140203102093414),(1076,144297005627761394798832632867420725854224),(1077,9445732883068026953824),(1078,139103590449254),(1079,129757741351014),(1081,129207046316134),(1082,1062977070777794662),(1083,16980476091),(1084,100066430959748),(1085,1148527868893773920),(1086,8781695138458540515430),(1087,15369347174),(1088,9076829499850306502758),(1089,102815948365926),(1090,129205167038566),(1098,729666712316706840),(1100,1153061708178497638),(1101,586852495252247125450470867092),(1104,4501446958981254103063),(1106,1153051260939215021),(1109,257522661627091300587420139524),(1115,1134996176338190460),(1117,77380661420849018107584608),(1118,1053962173263609884),(1121,53330676506655),(1126,1783494180170465346),(1127,4686036000205414244402),(1128,619039238578922394002811756640),(1129,9408965512753543888998),(1130,16980418613),(1131,1153061706299678895),(1132,9224480048271284723875),(1133,633902075611568393511297671332),(1135,563017030208020530),(1136,123315045836205289259089986),(1137,1031423828994007142),(1138,37782658542149351498014773),(1139,2150158270166174269052188813934608),(1140,3542139695506781487134),(1141,1026937271796539457),(1146,95668317429856),(1149,102816485318804),(1152,17047232638),(1154,17047724158),(1160,1139532766214004890),(1162,1153032016062783584),(1163,1022435876964417687),(1166,8707894651364618895560),(1168,17046683700),(1173,53332622934033),(1176,64380908375745644525223960),(1179,1648378493828644910),(1181,9224403478281526370406),(1185,1153060605713186860),(1188,69823350923296),(1191,68727664926827),(1193,56523960527012504185045016),(1197,138548733771840),(1198,9445804952208547586144),(1199,53332622811168),(1200,959355791005073540),(1201,959369536980811908),(1203,1053962173800874068),(1205,75566571431390861570900125),(1206,106115624075360),(1207,986391133604241540),(1209,8449590678241492107427),(1210,1153040265352839264),(1211,1153038616085397600),(1213,77379443773591873450606688),(1215,7859155233203050152083),(1216,2535524052635555953054093777469458),(1217,1031443076219478164),(1221,1153052362329661542),(1224,490949539156009030),(1225,1148522371134308448),(1226,118211795779680),(1227,4612122902228006854685),(1228,37783433323428040418017333),(1229,125908511531209),(1230,247607957310054212030722883588),(1231,4685770268035720323097),(1232,38083487868848175239561232),(1233,869281049678544992),(1234,463918595274227734),(1235,1108016365586137190),(1236,3837386685926860963862),(1237,554003234286264358),(1239,1648386740300103719),(1241,16980074549),(1245,247607957088684275947154849796),(1248,2089303612808289086198388237680644),(1249,139103993077862),(1250,1139536614101950566),(1251,32039854998554296940249137),(1252,8560081978854344818790),(1255,125907370434662),(1256,1108016365787439206),(1258,1031443076219551945),(1259,1108014716520284262),(1260,70126147132839679772483746),(1261,1031441426414936227),(1262,117661100335271),(1263,1253428),(1264,54429986807834),(1265,8389492795),(1266,8560230599291517042833),(1267,311992929976338370547667189790),(1268,9224214298506317430931),(1269,15905824890),(1270,9297969730908307488813),(1271,626472017155182905445623824486),(1272,9445777926760882086064),(1273,3959857188),(1274,1328620170230988866),(1275,53330676531229),(1276,8707655931444088512657),(1277,10200973336),(1279,53330676531225),(1281,3959857172),(1284,1153027620231028896),(1286,135802438246554),(1287,55528894382125),(1288,11073396786),(1289,563003286043754525),(1290,887299843549888613),(1291,3984965149814424313933),(1292,463924643527991334),(1293,941360630995689542),(1294,13423026248),(1295,9224340427884796362848),(1296,118761551241363),(1298,9076798002144061595798),(1299,2535571101913720672362704218136594),(1300,35737349365785),(1301,17114095718),(1302,140202900643942),(1303,129757741858980),(1304,9335160511064274591922),(1305,436900846606229533),(1306,9076770979996407218326),(1307,140754603188460),(1308,4058752127208975245359),(1309,74356870965626973914816608),(1310,1148539965468721306),(1311,1153052362061512897),(1312,171519927288423037495257033114416967073817),(1313,69219378967641615043338372),(1314,20771297059783964846930563112238415894),(1315,71335072925423364058030130),(1316,56631627382820),(1317,9445881518896750977126),(1318,10268180532),(1320,436895897662758932),(1321,88860106493802453114667042),(1323,11878793260),(1325,463922444504834121),(1326,9335011878527105228887),(1327,68726255484973),(1328,120411020501140),(1329,1071984267951890534),(1330,9076653868811560558742),(1331,70125667436400930001584260),(1332,124258102992998),(1333,14647169694375189094418),(1334,139104127639596),(1335,549497985189953586),(1336,8389361723),(1337,68726255214637),(1338,69827377799213),(1339,110514207752337),(1341,8389492787),(1342,140754468429997),(1343,118761551708293),(1344,1044961021390299300),(1345,17181941804),(1346,140754468577324),(1347,99517413482644),(1348,68726725287965),(1349,8006846310722475065441),(1350,7859213803088084369505),(1351,118211795427476),(1352,16980590645),(1353,14647012061240868618244),(1354,17114833132),(1355,1144016568389640212),(1356,124809067012244),(1357,102815948365981),(1358,9224403479381037998243),(1359,138001259675772),(1360,4612122914324044087316),(1361,1139548708729856148),(1363,17181941947),(1364,292751569643012113),(1365,53199119402182096639008866),(1366,563007134804320292),(1367,46733204037657),(1369,4612122903329598840857),(1370,29139474128901),(1372,130300517294109),(1373,1126002723462176941),(1374,959369537115160723),(1376,60480119693379),(1377,959382182505455763),(1379,9224214310602019152016),(1381,8389361715),(1383,131403519107230),(1385,1157564206682996820),(1386,1062977069368344687),(1387,571991241496346666),(1388,5704687621),(1389,46733808017433),(1390,468414498119122961),(1392,8191327264458147430550),(1394,161631296610341),(1395,8523849836),(1396,77078097870493995576549554),(1397,25994340245071138465660932),(1398,486445941273698340),(1401,68726255165485),(1403,120409074065540),(1404,959372284820365376),(1405,8560248627436069265541),(1406,8449581680390569140357),(1407,129208187396292),(1408,1450142),(1409,1058471818124632210),(1410,120411020501188),(1414,1044961022799683717),(1416,120410819035284),(1417,1031443076219551949),(1418,75566940483364826897465493),(1422,972894631594729634),(1423,8389492835),(1424,563009334029361188),(1425,579425157358683728746286096530),(1426,4612172464368527310884),(1427,972894631594573981),(1429,621506654958883386429018726425),(1430,8707786537483153735837),(1431,752158319288533062),(1432,1031441426146427028),(1434,1153051262549885121),(1435,3579051173862111911956),(1438,56523849887083212051742844),(1440,1044961019779457172),(1444,486445941273698372),(1445,35738288889881),(1446,4686036000755170156603),(1448,50583374045204),(1449,17047134334),(1450,53330676416541),(1452,7933059316282608001171),(1453,116560514154520),(1454,55529297059885),(1455,9999654962),(1457,60480052568134),(1459,9999704117),(1460,108312969625746),(1461,1053962173867958469),(1462,463926292795432998),(1468,14610258206123582955552),(1469,382835107532316680),(1470,140204713132268),(1471,16912687228),(1472,3837359656632313913361),(1473,7010587004609114587238),(1474,118211795820692),(1475,29140413816857),(1476,15905824860),(1477,102816485245076),(1478,68727664812061),(1479,68725986779165),(1483,9224353924389826568355),(1485,109407715909714),(1486,1751936541212688388),(1487,1703885830811853469316907203207186),(1488,69827377741886),(1490,9445804950007443751057),(1492,842269898952695948),(1493,71335183677961896250147016),(1494,131403183644834),(1496,9445732870418139185210),(1497,68725651185684),(1498,17181941965),(1500,11678236689),(1501,9224241334399142150288),(1502,8523849820),(1503,125909249663177),(1504,563009332753702932),(1505,47834460635158),(1506,67626139820100),(1507,68725651447876),(1509,486444289992597540),(1510,129208187396260),(1511,15772459172),(1512,46732801359901),(1513,100615515013144),(1514,79792941346134117385961476),(1515,129757741613220),(1516,9076798002144061104275),(1517,563009333223923780),(1518,1126004372998037667),(1519,8560262142083443769353),(1520,1130529414847176891),(1524,486445391383273517),(1528,68725181423645),(1529,69827377856604),(1538,314468810017979606455774724112),(1540,8191327264458348740791),(1541,1126035709280870570),(1544,414377898519330841),(1545,1153061708850094270),(1546,1058450378587521197),(1547,1058450378587562157),(1549,7933059333877948137574),(1550,9224425999028509573298),(1551,130855172620390),(1552,68725986992187),(1553,139103590187110),(1555,563017030879158357),(1556,1076417492459208742),(1557,1058471818326024355),(1558,140754468798693),(1561,314468810091802614296880889902),(1562,59380540940324),(1564,1787965339506991108),(1566,9076856556085707235506),(1568,999919527893885082),(1569,15905841277),(1570,9224480048271284650086),(1572,71335072983979507545710612),(1573,138003206545556),(1575,1067421836868034580),(1579,1139515171880214682),(1581,1153060605310484524),(1584,1053962173263904832),(1585,1148538315932655773),(1586,46732801359897),(1587,125909316288644),(1588,1053962173263806516),(1589,140754468372532),(1591,1139541013557887076),(1597,1648386740300103743),(1598,1139541562978074800),(1600,128657491853494),(1602,572010484829003835),(1605,99517749026964),(1606,17046904958),(1607,571992890763616281),(1610,69825297129531),(1611,8187830322),(1613,69827175915551),(1614,74357018553099709329178777),(1615,7859258839087042568256),(1616,549493036850831410),(1617,99517749108884),(1620,35738087579673),(1621,9076856556085908562098),(1623,3556974611),(1628,14227767320),(1629,59380608049219),(1633,53330676416537),(1635,1139541008322428956),(1639,1139541012483932224),(1641,1139548708125802560),(1643,122604070322238),(1649,328780366661976081),(1650,9445881521098123100343),(1655,6174711875),(1659,549484237871685667),(1660,1157550457016320096),(1669,486447590608248900),(1670,959361839124422789),(1671,68725181472797),(1673,117111142907987),(1674,46733808017427),(1675,563003284097572889),(1676,131400163344478),(1679,69827377668125),(1680,563007134804508717),(1683,391858251786084374),(1686,3984965149814021595204),(1687,572024230268117079),(1688,1022435876964696212),(1693,1058448727910678691),(1694,1071986469256953937),(1695,8389353501),(1697,619044377214654560521313239220),(1698,1130529414847094932),(1699,8412688192243150454984),(1701,68726725288027),(1702,38387305919409498479984711),(1703,1135009369202589819),(1707,1062962225491771532),(1709,68726725288021),(1710,7859258841836089974932),(1712,118761551454356),(1717,17181941979),(1718,140754468421690),(1720,959382182840967301),(1723,4058752127208035762198),(1724,4058752127208505663558),(1726,118761685950660),(1731,887268507200036962),(1732,4612172464368527310916),(1733,9076770979996407218271),(1734,3837386685927331012616),(1735,116558433640501),(1736,563003286043729945),(1737,56221544649715656311455884),(1740,563003283292266521),(1741,486445941139087396),(1744,1787965339506868249),(1746,563009334029361220),(1751,8389402715),(1758,64684910884738306515877910),(1760,8389484589),(1762,866596112242180292797012377630),(1764,1153052360450842800),(1770,9076798001594171465926),(1772,112711553024157),(1779,91882088771732427979923472),(1781,468429891147571236),(1782,3557007379),(1783,69825498669118),(1785,12483502138),(1786,486444290798067748),(1788,563007134804385837),(1790,8389484645),(1791,468430992672432175),(1794,1126021967331369107),(1797,138002401026172),(1799,69827377766429),(1804,75565759788164616591442071),(1806,7084364974254185283648),(1810,120409074008211),(1813,9445777915215808602288),(1814,572024229798092847),(1815,119988322805685196995837956),(1816,1031438677367636101),(1819,1044961021926809733),(1820,563003285104205849),(1823,69827377872990),(1825,69827377766485),(1827,3837359656632179630088),(1829,842259451914379404),(1831,436899746289295377),(1832,9408825884121054503059),(1835,824257699868868660),(1837,1112518865903722660),(1838,1062946280693801093),(1842,1144042962843959422),(1843,3837377684774920298501),(1845,8043622684385975894163),(1847,76773689407023226968768638),(1848,9224435015574619676847),(1849,16980123821),(1850,32439150026777),(1852,563005484933226569),(1853,140204578537530),(1854,140754468831358),(1855,71335183677956398759051412),(1856,1062977070777917636),(1857,999919527893885085),(1859,986391133268639884),(1860,130306759041148),(1862,130307497607292),(1865,68726255525965),(1867,10256777032144664076296),(1869,139104127500470),(1871,563005485268770889),(1875,12027664489611946131464),(1877,9224358429639325401245),(1878,986392784549593245),(1883,12953501748),(1884,100067706183826),(1886,69827176415279),(1887,1148542163887808695),(1888,1053962173263970376),(1890,17181941995),(1901,1053968221517553861),(1907,120410818641989),(1908,3837341646082565283910),(1909,959382182841344148),(1912,7231862348606625382533),(1913,619044377030187124733630783666),(1916,1053967671761666148),(1919,12818325536),(1922,8707894651364685750405),(1923,1148522371134759059),(1924,1148548761561784510),(1928,941309501624598596),(1930,999919528095211677),(1934,572010483352559645),(1937,69825498456095),(1940,100615514914840),(1941,7379400247656378327068),(1943,16980590821),(1944,117656267792451),(1947,16980418747),(1948,3837386685926861209608),(1949,864790645331607616),(1952,47833453600787),(1956,53332622581777),(1957,968374536876777616),(1958,1139540462594072724),(1959,8449581680390435315910),(1960,3556933651),(1961,5704687635),(1962,125357748953229),(1970,468429891147571245),(1971,837769594772398143),(1979,125357748199527),(1983,8191327264457341788313),(1986,138546988474418),(1992,12215066676),(1993,842269349196890252),(1998,7859128216003466666008),(2001,1130529415048634555),(2005,51133398310982),(2013,9076816018191502762162),(2027,896319142197739652),(2029,3837283095438648614929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479771 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1404182a71145 0x22a4143888f0e6a 0x2242041cbd3018e 0x20c44640c3818e) (w 0x20a2166c6ff050f 0x3cac46042e388da 0x11166e285e08647 0x251229bc9730085)) (q (w 0xc4a2edc8b3122a 0x1f72189c70d1ae2 0x1d343a786750b3a 0x1902324c7291a7e) (w 0x10a33ac3f307ee 0xdb4486426384c6 0x5a457d8a668d97 0x17dc21d80630c12))) (q (q (w 0xb5402147558c9a 0x11f6337847c85ab 0x10a14ec29d0085 0x9405846d78dae) (w 0x40c550858d16f6 0xadc2b584848163 0x278c3a786950d3a 0x93402147818e52)) (q (w 0xd6469f83fc849b 0xcc4197869d0d2a 0xff607d835315ce 0x23323e3c32f1301) (w 0x10a3e9c69d1526 0xc74021425384a6 0x97e12f8042863b 0x10a123c2470085)))) (q (q (q (w 0x1ad4021425584aa 0x1ade35b80428d6b 0x10a352c6a50085 0xb5c02142df85be) (w 0x1afe35f804285af 0x10a03bc0770085 0x1fc021407d80fa 0xb6e16d804280ff)) (q (w 0xab216cc2d90085 0xa7c02142ad8562 0x1e603c8042853f 0x10a360c2b10d81) (w 0xa8402146a98d52 0xa8e15180428543 0x10a042c2b10109 0x1c402142d185a2))) (q (q (w 0x1ce039804280e3 0x10a3eecac70085 0x2aec02147e9950e 0x1fbe59680428fdb) (w 0x10a404cc170085 0xac45d642c7858e 0x20765d48042902b 0x10a060c0c10085)) (q (w 0x20c4021482993f2 0x20c67398042905b 0x10a18fc31f0085 0x2c0c021483f9412) (w 0x211e6c98042908b 0x3892431cdd90085 0x276c02148718562 0x228e5ee80429113))))) (q (q (q (q (w 0x10a463ce6f0085 0x30ac02148dd9556 0x2456744804291f3 0x10a01bc0370085) (w 0x264021492f9536 0x21fe43f80428133 0x10a35ec6bd0085 0x2d04021415d82ba)) (q (w 0x25ae4b58042928f 0x10a331c6630085 0x397402149739646 0x26b659e80429303) (w 0x10a3fac7f50085 0x205c02145f58bea 0x276e7c98042902f 0x10a010c0210085))) (q (q (w 0x328c02144118822 0xa06158828093f3 0x10a3dbc7b70085 0xac40e0467f8cfe) (w 0x27f668680428383 0x10a4c5c98b0085 0x22140214047808e 0x220e4418042910b)) (q (w 0x10a4e4c9c90085 0x3054021406f80de 0x18ce31980429403 0x10a0bbc1770085) (w 0x2fc021406b80d6 0x28165cb8042817f 0x10a047c08f0085 0x84c02142f785ee)))) (q (q (q (w 0x113e158844e8427 0x10a40cc8190085 0x8bc02148999132 0x281e53e8042845f) (w 0x10a256c4ad0085 0x39ac02142c98592 0x282e78280429413 0x10a02fc05f0085)) (q (w 0x1e9c02148a5914a 0x6660cc80428f4f 0xb0a47dc8fb0085 0xac415542c38562) (w 0xac617c80428557 0x10a0fac1f50085 0x12c428e404382fe 0x343c04488b282ff))) (q (q (w 0xbe602b8a088113 0xbd617d82f505a9 0x2e2a17dc25f0795 0x4c444a44b1962a) (w 0x293e00c80111447 0xbee3f482fb06bd 0x1c2417b8a050795 0x194c17d85228fd3)) (q (w 0x2966004888c94ab 0x1a3253cc90d1232 0x20b2150c6130542 0x1ac4c0839102ea) (w 0x293a035c3931052 0x1ccc31f46138036 0x214c3e487bd1472 0x34c61c84c903ae)))))) (q (q (q (q (q (w 0x1a5c1f88031065e 0x30d4524835906a2 0x195c6fe85fd0b96 0x31ec25a863e81a7) (w 0x37fc0598de683af 0x75c264c3dd07be 0x1e743fb88530fca 0x17f432b83311872)) (q (w 0x13223e4c2390482 0x26fa264c6570bfa 0x2612414c9bd0e46 0x72416c8970012) (w 0x7605185c100ce 0x19e45380091369 0x1ac43db80bf09c9 0x2fe18e82570d7a))) (q (q (w 0x246a51ccb690c5d 0x1a640844a4f86da 0x39fc01e8a428213 0xf635884e90c5e) (w 0xd244bf81811de5 0xe6c755418197c2 0x68e0bd81a29487 0x15e62bc8e931199)) (q (w 0x3ab43094a7d94d6 0x32bc53e4a879012 0xabc35787f094fb 0x12bc4cd8aff1cca) (w 0x1374335841b1e9e 0x8f403f47f18136 0x3b401a812f06b2 0x147429284b709f6)))) (q (q (q (w 0xd61a681531cca 0x1ba422083070b0d 0x273401a86510dca 0x26c26e84710fe2) (w 0x11c60768524806b 0x8f435b86a51cc9 0x26c01a847106b2 0x13b201ac7f1139a)) (q (w 0x2dac49284ed8c8e 0x13244ab4035806a 0x1fdc3f2862b03ae 0x1e74352831d10b2) (w 0x32bc0b287ff0f42 0x19cc11c8241047a 0x1342008b6b1492 0x195c2fe846f08d2))) (q (q (w 0x26c26e897d055e 0xd601a87f1139a 0xc7423789dd0519 0x594119823d009a) (w 0x24fa237c92506b2 0x255c18d83df1486 0x312c6b088cb0986 0x25f423780ed01f6)) (q (w 0x1fc44e6809b09ba 0x1a3c3b94035806a 0x274c0158e7d0d6a 0x1fc44e6809b006a) (w 0x1f9421a879e806b 0x8e4120879d1022 0x195c2fe8caf0d4e 0x19c401a852704a2))))) (q (q (q (q (w 0x25f422187f1139a 0x100423840358a0a 0x2bc22d816508df 0xf7c173830d016e) (w 0x1fdc11e865d07ca 0x11c64be8caf04d6 0x11be6f5846f06b1 0x11c4261c90112ad)) (q (w 0xd44c7865d08de 0x3a1c10983f888df 0xc6c49f892f1c96 0x25f4465890513a6) (w 0x274c3e1861e8427 0x2a41a984ad0df2 0x8cc11e821301f6 0x10047aa851b1bd6))) (q (q (w 0x263c32e861512fa 0x140c02886d88427 0x262238c2e702ca 0x23d4309829d00fe) (w 0x231c5008ead03f2 0x194c4e9831b127e 0x3b407d88cb120a 0xe6c4be815308e2)) (q (w 0x2a7c347802e8133 0x37e449f8d9b13a6 0xf7c04c8b5d047a 0x84c4c7865d07ca) (w 0x1d7204cc03508de 0x26426142138d1e 0x71c0bb80a28133 0x20fc4d181a500e6)))) (q (q (q (w 0x2d9c0a183210882 0xb5a0bbc199127e 0xebc41f820d053a 0xd6449f89250466) (w 0x5dc46580fb1406 0x273435884410642 0x1e416d41778132 0x23d44f4829d1446)) (q (w 0x71e49788c71a8a 0x8cc43787331381 0xb9c65786b113e6 0x71c49f42db87be) (w 0x232c33e89bf05b6 0x13c23880ed01f6 0x255c1f2830707be 0x25f40a986b102ee))) (q (q (w 0x2644e68035131e 0x26fc4d2893a82ef 0xd0441b867d1a8a 0x140c492873301da) (w 0x24ea0e3c97d036e 0x13e437888291432 0x184c3a6867d1a8a 0x1ab435786a113a6)) (q (w 0x249439980ed0d1e 0x13c1e98503038e 0xc2c184893f07be 0x25f40a983e50492) (w 0x2644e68035131e 0x27c201ac4c302ee 0x24261404f89b2 0xd601a89b70133))))))) (q (q (q (q (q (q (w 0x370454987d30ab5 0x2a4c1d341778f5e 0x279427241c79b82 0x1edc358842111b6) (w 0x71c3fa85f504ae 0xc1c4e680ff0cda 0x27fc53e87bb0baa 0x26dc4be83d707ca)) (q (w 0x24144e98caf0162 0x123437442db806a 0x2f3c18f82d709ca 0x95c358887f0842) (w 0xc7e33683250bea 0xc7c6e08a930fa1 0x1fd44be898f0452 0x16443ec8691139a))) (q (q (w 0x24fc4f18a7113e6 0x36bc4be81770332 0x32bc16d89570dc6 0x366405888cb136e) (w 0x248401a890513a6 0x4d4077815e806b 0x17cc2de855c81df 0x4640d141998bd6)) (q (w 0x115c0ac84ea8347 0x273c32d84331086 0x7a44c789bf087a 0x1d1454b42db83b2) (w 0xb6c33e88d101da 0x77c46584011db6 0xffa18fcb531212 0x18d4386860d1586)))) (q (q (q (w 0x24144e98bcf063e 0x26dc71b82c50fe2 0xd40ef88cb0132 0xb6a162c9250cda) (w 0x3b42a385230802 0x92c1ac83cb164e 0x38dc48482c50466 0x24144e98b530cda)) (q (w 0x249404c89b70fe2 0x26601a81df1196 0x255a127c24f0a6d 0x266492809906d2) (w 0x231c49789fd08f5 0x25f418d893f15e6 0x77c4658009136e 0x2d4c484890112ae))) (q (q (w 0x24144e9803503a6 0x130a04cc099139a 0xd601a809903da 0x13cc3ec8c110f89) (w 0x106461c85b108f2 0xbcc49585f88133 0x2646f785a9043e 0xda445740998b62)) (q (w 0xb6e1b68886858b 0x22bc16288b30012 0x6e60dc89e685e7 0xc7e443836d115d) (w 0x8aa237c7191175 0x1cc4537447b863a 0xac35a83ce891b 0x130e26c87a6879f))))) (q (q (q (q (w 0x2c605881d30181 0x18c0b485f714cd 0x13dc60d41698c12 0x4b40988f9c89d7) (w 0x220c092c1250236 0x1b243b344f391f6 0x1e24048856510ae 0x1c8c0ed8bbd074a)) (q (w 0x14de35a88768123 0x1c8c2aec5650ecd 0x232409c878f177a 0x267c458888313de) (w 0x23041b684f7110e 0x3c17988bf116a 0x29a43238a2b1196 0x22bc38e86c30c22))) (q (q (w 0x192c459884d115a 0x16cc3c788c88b0f 0x22d4697876714ba 0x23122d4c2f3117e) (w 0x1c8c50788c911aa 0x221a2d4c5a90dea 0x220c1b688b1133e 0x161c293843d0b52)) (q (w 0x22bc534871d0d86 0x22d43258a2b1196 0x1844459884d115a 0x62e4cf818a8b0f) (w 0x22b22d4c6b110dd 0x22ba164c84d0592 0x15741f445b18c8e 0x76c5738bbd0d92)))) (q (q (q (w 0xf144c9455d8e46 0x37f453e855d1196 0x90411c85371192 0x221c657826b10a6) (w 0xc6a2aec8b506da 0x1c1c1e788c914fa 0x22c44cf88cb145a 0x23141b688870aba)) (q (w 0x213445688b50b52 0xf3e45782331166 0xf2a2aec5371191 0x351434787131416) (w 0xcac37a80ed0e9a 0xb24464835106b2 0x161c17988bf06c2 0xf3c4f988b10b62))) (q (q (w 0x1362164c84d115a 0x1f461c84b70af2 0xf2c45e801f0846 0xbcc45f88b509f2) (w 0x1f637a874d0d1e 0x39404d87770ba9 0x197445c831d1dd6 0x147c29184011bd6)) (q (w 0x1d34442868f00fa 0xd6437a88af01da 0xbcc45f874706a2 0xf3c4f988b10b0e) (w 0xb24462884d115a 0xf3c4f988b10aba 0x29a203ec84d115a 0x13ec51c42c9887a)))))) (q (q (q (q (q (w 0x3514389809d10de 0x1d34462868f06c2 0x16c417988bf15e6 0x1bd419589f31162) (w 0xf3e1ac80ed06a2 0x31141e5842710d9 0xcac2d882f3117e 0xf3c464873b06a2)) (q (w 0x157645689f31162 0x1a8c3128ee71179 0xbcc45f868f0d66 0x15740158757118a) (w 0x3b41e788c90e76 0xd441ac88b10df2 0x22c21e7c8ad13e6 0x140446487bf10e2))) (q (q (w 0x1ea4119886f198e 0x2745868855019a 0x23141b082f3117e 0x8d445a823b047a) (w 0x22b403e8587079e 0x187425c407d909a 0xb6a1e7c30910b6 0xf6445783cf03b2)) (q (w 0x22cc46a88c9116a 0x150c38c81c087b3 0x70645888af1196 0x12e61cd839f074a) (w 0x12e442d861d063d 0x22cc45a83df07ca 0xfbe30e83ee8973 0xe740e0455d8b7e)))) (q (q (q (w 0x18740f48787097e 0xf641ee839b063e 0x70645988b50972 0x370409c82d3063d) (w 0x1f40e088d51192 0x3ba20e0c8b51166 0xc7e7d58485093a 0x22b20dcc1b90a61)) (q (w 0x70645781c106ca 0xf660e0866d128d 0x51c4608f2b1489 0x12b40c088c90266) (w 0xbcc45f8615116a 0x23020c0c8b90cb6 0x1e6410c8a191ca2 0x27cc0c5802d1196))) (q (q (w 0x3340c088b11406 0x1c3430683ff0ac6 0x18c476d84270bf6 0x17d445c818503ea) (w 0x1fd4358866d179e 0x22fc30a807d116a 0x70412b88b305e6 0x60645783d9115a)) (q (w 0x14c21ecc1d90db1 0x173438944b99e56 0x49419c806f1112 0x4ba06dc71901b6) (w 0x211427d851712e6 0x22c475f84fb00de 0x282c06d88ad1406 0x1be07682f3117e))))) (q (q (q (q (w 0x290206dc3c501bd 0x230445c84a71086 0x1bec2a3809b0e9a 0xd4c5d987bb0dea) (w 0x221c43b8a7f1192 0x22c406d88550246 0x183409288ad1406 0x1d8403787070e1a)) (q (w 0xbcc45f807d116a 0x60407681c11166 0x28d419187aa80df 0x61448b85630cb6) (w 0x1fd428d8edb1172 0x21dc46487230bea 0x494456818b1162 0x22d4380860b0c1a))) (q (q (w 0xbcc45f861500fa 0x232c0c081c11166 0xd641198a2e81b7 0x36e06d818101da) (w 0x1da45d085651001 0x49206fcae70e46 0x1bc06d88ad011e 0x70445982f3117e)) (q (w 0x70435888af0302 0x23e3c38aa880df 0x1fdc26484bf03b6 0x37f43e4833104d6) (w 0x22cc45a835906a6 0xb6c03e806f118a 0x12b446440db915e 0x3b450188b101b6)))) (q (q (q (w 0x62c54a88ca825f 0x22d435a84ad1162 0x60645688c91166 0x131c29285471181) (w 0xd3c52486a70802 0x1d3c2b285670dfa 0x195c17988bf0e4e 0x1bc462807d0bfa)) (q (w 0x8e40eb41c181b6 0x214406982db8992 0x11e45de87eb0ffa 0x22d434b848508e6) (w 0x1f42fe865705e6 0x1bc46288b31bfa 0x22b409781810382 0x132625184848647))) (q (q (w 0x704191861f0ea6 0x17f432b82f3116a 0x6046fe812f00fa 0x70603788c5115a) (w 0x110c2a584b91181 0xa4c37980cf0a4a 0x187c3a6826b0802 0x22fc45a8621008a)) (q (w 0x1f42fe865705e6 0x1bc4628dfd01b6 0xc8e3fd86a681b7 0xbcc06d87491332) (w 0x36bc2bc807d0cae 0x231453e88871d26 0xd4206dc8b500de 0x36c5de8acb05b6)))))))) (q (q (q (q (q (q (q (w 0x11cc23c87fd10a2 0x15e46d78e930fce 0x4bc0c08dfd0382 0x195c45988b5115a) (w 0x1bc462807d0bfa 0x4be27c87e881b7 0x68206dc84d01b5 0x23220c0ca370d46)) (q (w 0x23143478699152a 0x6020d0c0db00de 0x1d3446441818f0a 0x15a42b181a10302) (w 0x20e46e085a28303 0x128c2078293101a 0x188430f823f0383 0x22cc17988b50016))) (q (q (w 0x231403e85fd0cae 0x15fa16dc0db00de 0x110c46088391e56 0x128c0e089950b3e) (w 0x187c02282370802 0xbcc45f88b50c42 0x231403e85fd0cae 0x68416d80db00de)) (q (w 0x213445640458302 0x231403e8be90303 0x2df20d0c0db00de 0x232439a81a10d1e) (w 0x1bc462804514be 0x8440c0404581b6 0x36c17988b300fa 0x22c20c0c06f118a)))) (q (q (q (w 0xf7c1d08357154e 0x36c53a88c90302 0x1bc46280451196 0x84c5f441a19166) (w 0x22c439d884d115a 0x29d4464807d0742 0x231402288cb01b6 0x17ba0e0c8b300de)) (q (w 0x13542d288c10a8e 0x22e40e085fd0eda 0xd5c17988bf12ee 0x36c53a88c900fa) (w 0x1bc46280451196 0x84e0c081a103a6 0x16cc0f4840301a9 0x107c46088870326))) (q (q (w 0x16940d885ef0a8e 0x22fc4bb88b9116a 0x29d4464835705e6 0x22cc03788c501b6) (w 0x1b1c0c081a103a6 0x1f402288cb0426 0x1dac390875a80fb 0x6041ab81c100fa)) (q (w 0x232c06d8a751192 0x11603788c5008a 0x1be657819f02ed 0x219c50c89af09a9) (w 0x3563388ba480fb 0x1ca43a687fb0af1 0xcb446740db93e6 0x11616280448303))))) (q (q (q (q (w 0x195c27183d10dd9 0x195c1e841938caa 0x50e0a180448343 0x22a20d8c0fb0089) (w 0x1caa01acc8d006a 0xd84323893b161a 0x7064e7809d04ee 0xa320b4c64d02d1)) (q (w 0x92c13642138602 0x45427d8d5c84db 0x1d8a162c41b0d56 0x10417a42db83c6) (w 0x1e44fe852511ea 0x98c59383cb0252 0xf2c5934041925e 0x4840224263808a))) (q (q (w 0x1654179c5250243 0x80e101804485eb 0x29a225cc3691245 0x1e4228bc5fb0bfa) (w 0x193421d8169193a 0x1544031867110e6 0x42611e810882d3 0x1b6a1d8c3b10069)) (q (w 0x41c03d455189ba 0x106c257824e80f7 0x1bc4149861e820f 0x2ab43a6859d047e) (w 0x34fc6e0869914be 0x4ae0958044849f 0x125a2b4c25513b5 0x1c1438782750c96)))) (q (q (q (w 0x172c476457f8cca 0x16c633686348b0f 0xd4a2dfc34110f1 0x229a2e6c1030ea2) (w 0x25322fbc8930582 0xfc4a5456f8ade 0x189641689448bf3 0x31a2355c36511e1)) (q (w 0xd5c21246c986de 0x2bb411e86c8884b 0x1acc63786b50d1e 0xfec1ff8a688d93) (w 0x1acc008801b0032 0xbb436480119d36 0x17fc349862085db 0x1b6e192822a8d93))) (q (q (w 0x1a8c245860b1239 0x1c761ab8ec48dc7 0x1b8c76042ed85da 0x1b6c377898909b2) (w 0xd5c32d865700ea 0x1b8e19282ed0caa 0x3be4395c65d1d81 0x1b6c377871509b2)) (q (w 0xc94176865506ae 0x270c00886e31386 0x1cac63740118dc6 0x270c283875f0d66) (w 0xd5c00882ed0caa 0x1d436d89888023 0xa9c008865b0cae 0x2a0a008c2ed06ae)))))) (q (q (q (q (q (w 0x2ed4112407586ae 0xd400883570e3a 0x193421e4011884a 0xd6a176c9d114c6) (w 0x542046c4d9011a 0x5460df81670cfa 0x461ab8d6b0021 0x1120b3c4dd0dd9)) (q (w 0xa542ba43578f82 0x27841bf83350c3e 0x1694488816d06fa 0x1cbc2b182910ed6) (w 0x13c409a80b48523 0x10cc5b6865d0b42 0xa562de886a826b 0xcd627182070bd5))) (q (q (w 0x246448d827b1119 0xdf6033895484f7 0xd4c1bfc0ed0cf9 0x13c6328898a884b) (w 0x34ba283c3691225 0xd047dd45758e46 0x1b6e03f8d568b43 0x19a434e86950121)) (q (w 0x1b8e4008ae68123 0x181a38ac9eb10dd 0x47c0c180eb0a36 0x282a075c14709ee) (w 0x105436d411f8d52 0x11ae270846a8307 0x162a171c2e309a1 0x11217fc66505fe)))) (q (q (q (w 0x107c28f44d18356 0x358417d44e189f2 0x1c4417d46a98a3e 0x32606486e485f7) (w 0x3ec08182c30089 0x1b6e2ab87548587 0x1df22a9c5530069 0x17a42f2829d1816)) (q (w 0x3c1c51189fd11ea 0x10649780410e82 0x1ca41968c970635 0x185c65084848637) (w 0x37f43a7874d0d2e 0x185e11c83e88bcb 0x64c49688191225 0x68411785430aa2))) (q (q (w 0x128c30f865d0cae 0xd430b8753090a 0x179437887230e4e 0xc6c0048351002a) (w 0x37f45798caf0312 0x150c3e48898802b 0x1a3c6fe8af30ec2 0x12fa0c9c6f50e9a)) (q (w 0xd40ed8ba1011e 0x29ac1f485650326 0x2bcc6578241069e 0x1d34565832f1bfa) (w 0x4d4575408f8dea 0x195c05786a702c6 0x214c3c3893707ca 0x32bc0048a6b0a6a))))) (q (q (q (q (w 0xe940ed835901fe 0x4d63a68ba10ece 0x184c1588885029d 0x8bc37584d91cf6) (w 0x34c2a1864f07a2 0x158c2b28135006a 0x23c1ac80fb090a 0x2b2c3a6868f0d2e)) (q (w 0x1bd437c832f065a 0x37f4579800902a6 0xd4c00a81b0811f 0x155478a4015811e) (w 0xc7418888630c26 0xd439480451252 0x3e1464b80fb0466 0x2bcc3a3835306a2))) (q (q (w 0x23e00a81531b1e 0x2214309818312b1 0x37ac52480570cba 0x3b407d834f008a) (w 0x24a419583f102a6 0x1d143094057865a 0x114188896b10c6 0x2bc36c40d3863a)) (q (w 0x59428182e7026b 0x77c0c1cb4b07ca 0x15c1ac823301a6 0x1d3448789290d1e) (w 0x363c04786f5065a 0x560a98af3002a 0x132c5ef405794fa 0x169409985e102c6)))) (q (q (q (w 0x1824132843b0cce 0x362a047c54909ee 0x175423185e10e2e 0x1ba4373828d0996) (w 0x1b0c133868f0ce2 0x2b0433a861f0466 0x152404786571492 0x9a2047c3f707e2)) (q (w 0x2b0433a8c7b0fae 0x34e23f80070cae 0x34c469870b0509 0x4cc2d2890f0e32) (w 0x3cc4298852d006a 0xe6c1fa83f312d2 0x325c3a4880481a7 0x37ac30f834f1f0a))) (q (q (w 0x256432e847115ba 0xb9c57980d3011e 0x27fc0f683e5060e 0xfc41fb8965002a) (w 0x241eb805707e6 0x2b041e840158e8e 0x1abc30940578d86 0x15c78486e90d42)) (q (w 0x54c22984cb0cda 0xa0202bc3f107e6 0x196c43f83d10596 0x544b8874700ae) (w 0xf9418389ff0736 0x3b6c43a405783da 0x114c2d2865b1d06 0x19b437784cb0bc2))))))) (q (q (q (q (q (q (w 0x243c494871f187a 0x2b9c2a0832b0d1e 0x15c01a85d51f0a 0xf5c27b899b12b2) (w 0xfc41fa83f30e8e 0x25c4004896507ee 0x27fc5598045002a 0x15e0f683e5060e)) (q (w 0x216432d8add08d9 0x256421e807d10ce 0x11fc1fb83f107e6 0x1f7203ec03512d2) (w 0xf4c3a080a50616 0x1f420d808b1252 0x3cc42868035121e 0x25941fa805712d2))) (q (q (w 0x11400a89710012 0x7b41f282e71566 0xcb464b405793fe 0x1c34589407d8e52) (w 0x3d3c57f85bb0d72 0x26c20d84dd0cd6 0x209c269408b895e 0x19d422982e915ca)) (q (w 0x1c5432d8add1582 0xd4c1ac86f50466 0x256423a83f107e6 0x544b880570116) (w 0x23a2047c00912ca 0xf941ef845505ce 0x14c409b815502ae 0x2564047837f12d2)))) (q (q (q (w 0x25944b880570116 0xfcc1fa83f108ea 0x1b6202bc0150012 0x1004523408f87de) (w 0x86443789c11d4e 0x36843d08c390466 0x3c407f80571026 0xd0414240d38d62)) (q (w 0x1c340a280a28327 0x18c41ba827304de 0x1943368257051a 0xc2c35885f5084e) (w 0x15c0db808f014a 0xc1c07d804501da 0xd3404583e505ce 0x6861ef815307ae))) (q (q (w 0x1be43a682bb06a1 0x1d320d8c63f1356 0x1ed437984ef0f2e 0x196c4c380550a5e) (w 0x37042ec87330362 0x219c6de80410c3a 0x32a41d281bb006a 0x6840b180af011e)) (q (w 0xf941ef82e70736 0x3ec02280ff00ae 0x54c045837f087a 0x14bc76d8d128343) (w 0x304c3be85a50aaa 0xd448985430e32 0x24b46a2861d097e 0xdfc04580ed130e))))) (q (q (q (q (w 0x6c61cd815503d2 0x3afc3478341106d 0x26a42fd874d1236 0xba417787b31356) (w 0x7640f480570aba 0xd44d489350cb6 0x18742ae84bf05de 0x7640f481b10cb6)) (q (w 0x15c004878102aa 0xf720d8c0fb06fe 0x76402b81b1079e 0xd40488ae68363) (w 0x10f402b81b110ce 0x6840f4808b06fe 0x368425f86688123 0x16a44338233006a))) (q (q (w 0x8be240869e8363 0x212c3a684a70b3e 0x368437a8acb1072 0x15c00a800906a2) (w 0x8be23b822e84df 0x14bc4c3865b0949 0xac6253874f0de6 0xac4466859f0e9d)) (q (w 0x210441c822f0b72 0x196c22d42b19096 0x1274297898705d3 0x1c9c46685b90946) (w 0xac43a687530de6 0x24420878703b6 0xac60ec8057002a 0xbbe496896b1225)))) (q (q (q (w 0x1c94242849d01a6 0x1d4c4f187210e4e 0x3ec02280090e9a 0xc4604580570d62) (w 0x29c4069872105dd 0x114253849f0e9e 0xb82069c6b101f6 0x20ec4898465028a)) (q (w 0x68c2cf89a500e6 0x1c9476d874f1042 0x87402287d90ce6 0x85c21383cb0432) (w 0x1c9c46f41458f42 0x288c18880d3028a 0x17d410b821d084e 0x8cc1a782b10f42))) (q (q (w 0x55404881b104de 0x74c0f481d902b6 0x22c1bf843d0342 0x3b402b800902a6) (w 0x24607d80f101fe 0x1d3c3d0856719ed 0x12ec34f87271096 0x5162a1803481a7)) (q (w 0xf5c49985f90316 0xdc4063415b92ca 0x17e456989b48343 0x23f20d1c3d706ee) (w 0x17e44da802b0342 0x68c4ff83d706ee 0x13f42d041a18742 0x6c6151836a8347)))))) (q (q (q (q (q (w 0x9be1b889ff018d 0x1cec4198a9111f9 0x6864da81a11266 0xac648c836d018d) (w 0x37c5a581d90ab9 0xb86391874f07be 0xf9411781df0b3d 0x23c30e88351092)) (q (w 0xb841d284bf085e 0x1c8c3a6874f094e 0xd043f78a86845f 0xe6c12b835705c3) (w 0xf941ef83070616 0x1a3c48c822f03d2 0x1854391874d02b6 0x684158840902a6))) (q (q (w 0x37c3a7415b92ca 0x76c0d040df8e46 0xb8448c42ef92ca 0xfc3588257063a) (w 0x1754062839b008a 0xf5c0ad89ff171a 0x54c39187470ec2 0x25940d082b10812)) (q (w 0x54204415b85de 0x56c4d881110563 0xac44d841118342 0x1e14503803e82b7) (w 0x44401a815b136a 0x26cc499403f9972 0x23f444e8249089e 0xd44b2836506da)))) (q (q (q (w 0xfe48c803f0222 0x24620adc5430bf1 0xd840888035145a 0xf5c0ad41a1807e) (w 0x4f20adc111006a 0x4f612b8341053e 0x2c042aa804f12cd 0x150c609846f0efa)) (q (w 0x246438c83c50cda 0x44401a815b0e82 0x123c022415b807e 0xac63db8eab0996) (w 0xac4170c44f16b5 0x1df42d28689136a 0xd043a0871902b6 0xfc0888035078a))) (q (q (w 0x44417080348563 0x1c643b88ae885c3 0x44401a83c50682 0xd0409e804285df) (w 0x113c01a4043878a 0xb84021413d8222 0x1e1417787830daa 0x1d0438c89670562)) (q (w 0xfc0888035078a 0xa8c3c282e08087 0x1a84367868d1826 0x1d0438c803f0c16) (w 0xa8e0888035078a 0x345c12b806b0089 0x227434489b5027a 0x56c02186af06da))))) (q (q (q (q (w 0xd41e283410e82 0x10e151803f0222 0x227409e87851859 0x19b4021831d06da) (w 0x10e01f8111006a 0x1b6420080af1c8d 0x1ae32d866d09d2 0xd4c07f80f11339)) (q (w 0x18544b288fd065a 0x259a151c933007e 0x1cd41f5815d102e 0x3d242d28a3c82bb) (w 0x1b644b384e702da 0x2a0437e881b0ce6 0x5744da872905a6 0x86c03589850cde))) (q (q (w 0x230c1ef89f3073a 0xa8c19683e50c0a 0x44401a896511fa 0x56c0f689330342) (w 0x10c1b2803f04ae 0x4f201fc36d113a 0xdb444e803f0f0a 0xd41eb80430bf2)) (q (w 0x38bc42d403f8222 0x1ae2e882d88087 0xd201fc03f1231 0x88447641118f0a) (w 0x2f1c1f880090606 0x1a04476413d8b1a 0x4f609e803e82b7 0xb1c038825505bd)))) (q (q (q (w 0x285416f4095812a 0x229a03bc077096e 0x240aec92306da 0xfc10a875a8343) (w 0xfa0adc15b0056 0x4f40ad81a18342 0x4f609e81a082b7 0x7bc1f082eb0951)) (q (w 0x1ee442d83e507ba 0xd441978c390f3a 0x7be24586b88343 0x1e5210ac4d91c55) (w 0x114207ac10501ea 0x22da110c4111402 0xbe2151c1290232 0x15a405142b18692))) (q (q (w 0x1e40d489fd037a 0x19c15182b1116e 0xe1c1104067925e 0xac445b83330716) (w 0x1d720dec92f0546 0x1e2a110c73714da 0xb8601f800902b6 0x19fc08c81290921)) (q (w 0x1ad401742eb925e 0x37c1d286d885df 0x140c09a40df83b6 0x2d2c17380e902ca) (w 0x77c1f281df01f6 0x4d44b887c0826b 0xc2c18489a085f3 0x3ec1f28b4b0492))))))))) (q (q (q (q (q (q (q (q (w 0x25c417c831183be 0x444e54135826a 0xc6e39a82ee85f3 0x4d40ef80fb0305) (w 0x27f42b488f4826b 0xac4427818380f2 0xd3e49c892f0c86 0xd3c4b8899f0069)) (q (w 0x4d40228009007e 0x1a3c4c0884e869f 0x272c3218ae70562 0x24e418384ad125e) (w 0xd3c0f683a907ca 0x114004803f12e2 0xe421a7c035026a 0xac445b8333037a))) (q (q (w 0x24bc1a080ed135a 0x25e449e89230f76 0x6f60228009007e 0x6f4256802b18b5) (w 0x7b41ef89490736 0x5403a8333806a 0x22da03ac135069e 0x24bc15182b10306)) (q (w 0x541998075127a 0x114004803f069e 0x25e44cf4075826a 0x17a47a64183802a) (w 0x1fc5428b5f0356 0x88439c82250d7e 0x1d4196818305de 0xd41a780150666)))) (q (q (q (w 0x114004803f07ae 0x270443d4075826a 0x720c1c979131a 0x26c26e8c4b11ae) (w 0x58c2a1813b0306 0x1c641f280a5015e 0x9a449181b30a6a 0x1f343f2839b073a)) (q (w 0x27cc11c879d06f2 0x3b407f80f11952 0x544bc83d706a6 0x2401f80750636) (w 0xf1c020401d865a 0x22dc020c9fd11ea 0x24bc17582a31412 0xfc0a9801d127a))) (q (q (w 0xc6c09a80450012 0x6f200ec01500ea 0xf7c1cd831b002a 0x1cf432f418383da) (w 0x12643de861316c6 0x14ac29485a3091a 0x111415f81630b4a 0x1c6405b80af1e92)) (q (w 0x20e4420885316f2 0x8e413589230a6a 0x60c461832d13e6 0x32bc3b0800902a6) (w 0xf941ef82e70736 0x25e43dd80ff03da 0x1e0a0c1c31b002a 0x3d2405185a50daa))))) (q (q (q (q (w 0x248c29a8719014a 0xe6c46189f30472 0x7b41f283df05ce 0x544bc87bb01fe) (w 0x6ac33f893c8357 0x60c27c873f048a 0x25e400e87bb01da 0x114004803f002a)) (q (w 0x7603a831b026a 0x3aac7438389109d 0x60e39f892f1e0e 0xe0437e80d702c5) (w 0x86c10e80af1e92 0xcb44f98799011e 0x36bc09a87291186 0x7b41f289ff05ce))) (q (q (w 0x25c43dd80ff195e 0x1d418d801d1396 0x1a1435b8ef8811f 0x95403c82d505be) (w 0x24bc7838183109e 0x1eec076808f1272 0x27fc1f2839b060e 0x114004803f03da)) (q (w 0x1d400e8971026a 0xac4020884e811f 0xfc0a9892f0c86 0x1f6c41e40418012) (w 0xe042b5859f02de 0x3fc3cc84a70436 0x280c4f98a7113c6 0x24e4394832d1952)))) (q (q (q (w 0x272c0478caf0082 0x1d418d801d12e2 0x7609a80450012 0x1c7c0a485c50a7d) (w 0x25c4124801c8083 0xcd438c829a80eb 0x247c3a0808f88de 0x7a425f803519f2)) (q (w 0x4d4022861d07ca 0x1d449c8971003a 0x2411740d787ba 0xc2c00889cb12e2) (w 0x35e00e80d70612 0x33e43a0808f0501 0x444e580d7006a 0x11403a8939003a))) (q (q (w 0xc7c3a7408f826a 0x135421986f101af 0x292c48f41499eee 0x150c3de81490c9e) (w 0x262403a8939026a 0xfc2a389b90136 0x18744298dc10012 0x1d844b8808f003a)) (q (w 0x1d9c18585d8811f 0x1e1c2b283e507be 0x76c3918bbd0f1e 0x18746e0808f006a) (w 0x244b8801d026a 0x26cc4e5408f85f2 0x32bc3dd80ff038e 0x23c0f683e507be)))))) (q (q (q (q (q (w 0x744b880751272 0x19742268f6480eb 0x6ec3d680550bc2 0x4d40d08b9d035e) (w 0xf7c1f2830b047a 0x3a407f81ed195e 0x7403a8a0f065e 0x25e44d98928811f)) (q (w 0x1d400a8b5d011e 0x1304693408f803a 0x4d6185830910b6 0x2a7c2d2854319c9) (w 0x55425f852f006a 0xe6c09a83e503d2 0x1bec5ae893d1246 0x25e45078c39065e))) (q (q (w 0x3fc00a808f0022 0x4d600e807501d2 0xf741ef81d910b5 0x25e45078c39026a) (w 0x3fc00a808f0022 0x4d600e807501d2 0x292432e82511319 0x151c29284010c46)) (q (w 0x8f400a8135137a 0x23c0088009007e 0x283c37c80e901da 0x29ea00ac01d00ea) (w 0x3b462483530d1e 0x26c4ea89830e1a 0x76004803f002a 0x1d638685190c6d)))) (q (q (q (w 0x1f04047c5550069 0x2c9c1fc80451c0a 0x28bc380860d1de6 0x15c03a8a7f0a3a) (w 0x1a3c1ac82330656 0x3e8c1a986f50e9a 0x5400e8a03125a 0x9e203ac009007e)) (q (w 0x34ec34682671852 0x3b0432a83cb0552 0x29843188421084e 0x1d454c85250a3e) (w 0x2401f80151f46 0x8cc501892d0df2 0x1a3c00e891306b2 0x1d61a986f50e9a))) (q (q (w 0x3a638685150c6d 0x25bc4bf83b91881 0x1c043068ef307f2 0x35142918a2f084e) (w 0x280c49686fb0656 0x3a400e8547130e 0x1bd43a6868f00ea 0x541ac823306a6)) (q (w 0x2f5a00ec009007e 0xfc03a801d0a36 0x1bd43a6868f0012 0xd64119801506a6) (w 0x2401f80150122 0x1d63d0885a803b 0xaec00e847107bd 0xd4c37a874d06b2))))) (q (q (q (q (w 0x54004803f0122 0x3a40f483d881d3 0x1d3437c82bb1bfe 0xd6411987150cb6) (w 0x5404883530dea 0x3a600e8009007e 0x7643d9822f07a5 0x3a41f283dd03d2)) (q (w 0x1be411987150cb6 0xd4c50183590dea 0x5430a801d0122 0x7602b8009007e) (w 0xb4c31f8725129d 0xb9c30a80df0e66 0x8cc2d48cc313fe 0x1eec07f8177002a))) (q (q (w 0x746578daf00ae 0x1d3439282d28123 0x86431f88010eca 0x2dc7a487990bc6) (w 0x330c4ff86150122 0x5dc00a82330b52 0x36bc02b87bb01fe 0x24600e8caf03da)) (q (w 0x181430187a10ab5 0x8cc2d480910de2 0x1eec07f8177002a 0x746578daf00ae) (w 0x1be41738a528123 0x2de437a874d1002 0x5dc4ff8cc31b42 0x1f9400a86151b5e)))) (q (q (q (w 0x2441a8832f0f3a 0x15c0f687bb01fe 0x5dc43f8caf003a 0x36bc02b87bb01fe) (w 0x24600a801d195e 0xeb40b185750275 0x21c05788010f9a 0xcbc186874d0f3a)) (q (w 0x1fdc4018b790dea 0x18546d089f306a2 0x330c4ff82e7002a 0x15c3dd80ff02ee) (w 0x7465781ed1b5e 0x15f42e485d4810f 0x3aac0bd80bf0abe 0x1c3438783f914c2))) (q (q (w 0x106c2138edb0e0e 0x18e45e68631042e 0x195404382330f32 0x54c1eb86b10122) (w 0x2401f80150c2a 0xe6c6cc80450e8e 0x3fc0bb80ed13fe 0x32bc6d780570f76)) (q (w 0xac44b0401d803a 0x15e49782a313fa 0xc42043c8d50029 0x21c4bc80450f82) (w 0x944dd4091803a 0x32bc1ac835302ca 0x11407d81df0122 0x21c4bc80150c2a))))))) (q (q (q (q (q (q (w 0x81c0334091803a 0x2401f815300ae 0x16a407f837a80af 0x280c2128233137a) (w 0x15c49e832d13e6 0xfc30a808b131a 0x32bc04889790012 0x15e00a801d010e)) (q (w 0x2bc4c6840105d1 0x16a43fa85f5016e 0x27cc46182330db2 0xf7c1738009007e) (w 0xf9400a801d010e 0xe6c0de805703da 0x7402b81ed07be 0x15e0488189010e))) (q (q (w 0x148c292846b1515 0x2984631855e80cf 0x132c033841b1db6 0x6ec655804d0bc2) (w 0x70438c8341035e 0x19b4076892307a6 0x24f401483df0f76 0x92401a830b0612)) (q (w 0x54c0f680c507ca 0x25e4004803f002a 0x15c048801d010e 0x35dc17887328053) (w 0x67c32d89791352 0x54014808b131a 0x21c00e8009007e 0x1ecc29a406780ae)))) (q (q (q (w 0x10c11a86f907b6 0x55c09b835906a6 0x196c4bc806702b2 0x14402b819f195e) (w 0x54014808b131a 0x21c00e8009007e 0x2c9c54e89228087 0x115a033c4f70a8e)) (q (w 0x19c4de84330086 0x22c4c680910cb6 0x2401f80150052 0x248a014c087003a) (w 0xa4004803f0382 0xa600a801d010e 0xa470582491279 0x25e400a84010842))) (q (q (w 0xfc02b801d010e 0x8cc2d840298012 0x3b415183590c1a 0x74004803f002a) (w 0x10e0148091010e 0x194c27c8e8d106d 0x92449e80430a46 0x740438979002a)) (q (w 0xa4004803f00ae 0x7647a8044802b 0x2552014c3130589 0xfc4a540438022) (w 0x19e1cc803e80af 0x7d2043c8eb007d 0xcec09740918d62 0x3163358a80817f))))) (q (q (q (q (w 0x8206fc60b023d 0xc743db402180e2 0x3a6336818c80e3 0x18aa049c09d0125) (w 0xd1c50240ff864a 0x35619380d4823f 0x2762097c7430361 0x1c8c3b441358686)) (q (w 0x5262ac81fa8277 0xa4a0aac3610bcd 0x54036415787e2 0x3ae1a280ea80db) (w 0xd20acc65910d1 0x1524512416f8e6a 0x6363a080348307 0xd20cfc7190069))) (q (q (w 0x1cf401a41a18e2e 0x6c639f80348357 0xd20d9c64f0069 0x1e3401a41bd8ede) (w 0x7661e28034838f 0xd20fac3d10069 0x1b5401a41fb8d9e 0x86e1dd8034842f)) (q (w 0xd210ec3b50069 0x172401a42218cc2 0x8be1e68034844b 0xd211ac3bd0069) (w 0xf2401a4245877e 0x9a61e380348493 0xd2104c2090069 0x1dfc01a42798b82)))) (q (q (q (w 0xa4e3bd80348503 0xd214dc77d0069 0x1e0c01a42a38ef2 0xa3e3b0828e806b) (w 0x1752154c7610ba5 0x5e402242b18ec2 0x5ee0bd804482f3 0x1120bac1750089)) (q (w 0x1fc022417d82fa 0x45e08b804480ff 0x11208cc1190089 0x81402241ff83fe) (w 0x49e0938044840b 0x112094c1290089 0x1cc022407980f2 0x7de0fb804480e7))) (q (q (w 0x112103c2070089 0x69402241f983f2 0x6a60d48044834b 0x202022c1a70089) (w 0x62404240818312 0x6260c4820e810b 0x69e0a281f50dc9 0x83e04d81d11289)) (q (w 0xb1636184d51299 0x23c580868316d5 0x25dc33885ed0386 0x183c0fa42d389ba) (w 0x85c14942e98d86 0xbbe35287a685d7 0x29da17ccb011b91 0xc365808671042a)))))) (q (q (q (q (q (w 0xc3403082150195 0x19c426e80a31602 0x32e117890c80c3 0x28a10ac2070be5) (w 0x296c4a6422f83f2 0x28a186c5a50aa6 0x45c432431184f2 0x1fc16f4313824e)) (q (w 0x8c638382308637 0xd44085832f0f29 0xa7c432410b86b2 0xaa61e182a8864f) (w 0xd60c681d90069 0xa7c08f817d072d 0xcce0ec8292823f 0xcd608c812910c9))) (q (q (w 0x2a3a1a2c1290795 0x18244ae434f8242 0x17cc0fc82c686af 0x3840b8436b8dde) (w 0x60c57040e192c6 0x13dc2a381a10aa6 0x60e0fa8c1e82e3 0x8c614f8231023d)) (q (w 0x544418a3113d9 0xa7e00780170b4e 0x4453485ad1735 0x139c27b890711fe) (w 0x2401f829f14ea 0x169c32380150686 0x5e441800f002e 0x361a14fc6470b41)))) (q (q (q (w 0x3b422f852301b2 0xa14099815f03d6 0x27fc1cd83a50746 0x151c2a5888b03da) (w 0xdb42af434391e6 0x2c14f85fb0686 0x351c47683410022 0x23dc79b890309ea)) (q (w 0xa7e27c85630912 0x24621bcc6091749 0x192c59a437b86d2 0x35b45ae843686ff) (w 0x1d1c1eb8aa7054e 0x31aa153c8310f26 0xa9e3c982a706de 0x1c1c2dd8a691901))) (q (q (w 0x3b143af875b0d66 0x184411643819ad6 0x7160e681c4845b 0x73622e84611609) (w 0x6ac1c4c5bb087d 0xe660d987070362 0x31821d4c19f0545 0x5141d443b58c26)) (q (w 0xec40d983888753 0x28fa1c4c1450732 0xee633884dd0882 0x8d612282350145) (w 0xaca199c19f0665 0x131a159c5530342 0x68415141b98372 0x6ac76043bb8aa6))))) (q (q (q (q (w 0x86c0a543bd8362 0x153c14081cb076a 0x154c0d0853b0a8a 0xfa00cc0190b76) (w 0x52e063803f8012 0x13420e5c1790349 0x228c09243bf9eaa 0xf1e09586a8878b)) (q (w 0xb8a0f9c54903e5 0x27dc35d8309074a 0x194c1af43c996aa 0x322a12cc259083a) (w 0x1b742c543cd867a 0x2a8c77583810eba 0xf2c19f835f04fe 0x182412c83cd080e))) (q (q (w 0x59413882dc84b3 0x964076812506ba 0x7b430483e3060e 0xe341e4817c84b3) (w 0x16b42f0895f0eba 0x315c0f984f31236 0x9641cd8b2b1ece 0x7ce22183d703da)) (q (w 0xf5c0f983710185 0x7ce008808706ca 0x4ac0bc8eb906bd 0x36461a42598676) (w 0xd7c185823308be 0x1e6a138c33b11f6 0x5940c788a300d2 0x160c13880ed024a)))) (q (q (q (w 0x5b40f683e504b2 0x315c48780a70e76 0x9bc1cd83a31ece 0x247c221834d1e46) (w 0x15840f98011010e 0xf1447d406986ca 0x189c201878883e7 0x117c06c865d0d92)) (q (w 0xd7a06cc3a50746 0x36411982b910c2 0xf9418580110b06 0x315c0ef816d03e6) (w 0x243c053873b0676 0xd944898f67123e 0x1a42b08087069a 0x96462b40a78736))) (q (q (w 0x21c05383651ece 0x42053c39b0ac2 0x158405380d993ee 0x3d540b584d082db) (w 0x4ac291851f02d7 0x96427c838c84b3 0x148a12cc08707ae 0x1d743848c4b02d6)) (q (w 0xf5c4ff80c304b2 0x13420b5c0870256 0x312c1f382598bd2 0x226a137c75d0ebe) (w 0x962138c70b0e12 0x966291851f1eaa 0x1c44055c4fb0155 0x9bc138875b04b2)))))))) (q (q (q (q (q (q (w 0x5b4043816b0256 0x1a62b08069014e 0x23b4485890f0315 0x1d72053c06906da) (w 0x1cec0908a61071a 0x1aec1d184a082d7 0xf947988f2313ee 0x5ac52781e70a4e)) (q (w 0x12b20b5c3d70aae 0x5ac28286db0422 0x44c1b6808711da 0xe4a053c069014e) (w 0xe340be89110552 0xd0429b83c90eba 0x16b42f0895f11da 0x540f683d711fe))) (q (q (w 0x15c430f416b8e76 0x13ac32b85fd1492 0x3b4200815f0266 0x7b42a48b851afa) (w 0x62e24d815682db 0x110c0b5816d0a6d 0x5b64a488ee82d7 0x540f6890302d6)) (q (w 0x21c03480a7018e 0xac54140a78022 0x30c1b6838282d7 0xf5c0b5823d002a) (w 0x30a12cc02b154e 0x9641eb80150226 0xe6c0c988ec8227 0x9661df82f28327)))) (q (q (q (w 0xe84137c87711dd 0x9c61a780c713fe 0x17ec2d3834314fd 0xd04142819d028e) (w 0xe6c47788ed0e76 0x13dc00589f71e3a 0x23dc00881e70b06 0x14dc78e88ee84ff)) (q (w 0x9fe008827104fe 0x9fc47f8c8504dd 0xe84148426f8022 0x1ad41c6829f11de) (w 0x240c47b826f0d1e 0xf5c053811309ea 0xa22053c069010e 0x6b45078ad70166))) (q (q (w 0x1cbc1d0894907ba 0x540ae40b3865a 0x29e03480a7120e 0x2552089c36912a9) (w 0xebc49141ad8972 0x9fe14e839084df 0xa260fa81c70525 0xa4621f83bb0879)) (q (w 0xaa64a6801511fd 0x29fc32984df077d 0x27fc09481d30176 0x15c3888b4b07be) (w 0xb7600a83d70012 0x514179c1f50525 0x240c20085e51492 0xcac09480bb0ca6))))) (q (q (q (q (w 0x1ca4479870b0e0a 0xd0e02b890711de 0x240c0fa863b09a9 0x1c6c0a28a0b0526) (w 0x34fc51480ef0c92 0x23dc47f834303be 0x1c1438784df0a8e 0xe6c00f88f30e16)) (q (w 0xb741d08ca9073a 0x29fc4f184a70d1e 0x241c47787290e9e 0x2402b8711002a) (w 0x144723401f87ae 0x37f447b84f5097a 0x194c4818401083a 0x2e3c6d781290176))) (q (q (w 0x1ca43a784a7003e 0x23bc1ce8ca913c6 0x23cc1eb800900ae 0x7e00a890705ba) (w 0x5400f834111d9 0xd241a3885e803f 0xb7672b88ec81df 0xc7416a838b0351)) (q (w 0x6a603c812904aa 0x7e00a801f05b9 0xdd212ac43516c5 0xb561eb81530682) (w 0xf7c1d0811118d5 0x23bc00f801103da 0x369200fc01505aa 0x24b449c86990cba)))) (q (q (q (w 0xb54539891e85ab 0x100405d83391246 0x15c0928653083a 0xcf419f8a230012) (w 0x7c19d83d702a6 0x27ac16f42d58aee 0x2ec20e8f55063a 0x194c5b481531446)) (q (w 0xf5c0048057024a 0x7c16a833f067a 0x77c26842dd8e52 0x2d242bf434383a6) (w 0xcec16f88470d1e 0x10041aec31d067a 0x24b432e8f5516d2 0x2ec49c8653083a))) (q (q (w 0xcf419f8a23024a 0xf5c004805702a6 0xb741c0c01f0676 0xce42bb892305aa) (w 0x34841c042d5803e 0x1074496865d0802 0x49405d89390ca6 0xcf419f8a230676)) (q (w 0x2402b8153003e 0x44449e42dd87ae 0x2ec19d82dd00d2 0x4940a9833f1446) (w 0xcf41eb800900ae 0x44216ec2d5003e 0x49405d874700d2 0x7c19e833f1446)))))) (q (q (q (w 0xf5c004805702a6 0x1a3c16f406985aa 0xf94183892313c6 0x348449142d58686) (w 0x2da47aa840105aa 0x194c20e82dd00d2 0xcfc51181250176 0x2402b8153067a)) (q (w 0x247c00f833907ae 0xcfc51180bb0672 0x2402b812502a6 0x1a600f833d07ae) (w 0x1a448f865d1225 0x194c20e80bb0672 0xcf419f8a23024a 0x2402b8153003e))) (q (q (w 0x154c14d401f87ae 0x2ee0c681f280d3 0x540f9c561120d 0x9e47bf42d5914e) (w 0xe6414442dd8a9e 0xce60d981f5046a 0xd0e10d819f0525 0x11b434b8a1711c1)) (q (w 0xe062da85b3180a 0x23b21c1c21b11d9 0x13b4485438b86d2 0x194453a812f0166) (w 0x2432059cae70d1e 0x13b448f412f89da 0x2ce09780a70166 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(4,5704785945),(5,3800484196077745479725),(8,2072672),(9,1153043564894232672),(10,4362510361),(11,3793263736344916911698325793153049),(12,5192886188723731665802674693980256),(13,128657491853475),(14,95668316930076),(15,12013019161),(16,882786900556947500),(19,97926090784102505085403161),(20,125908377215129),(21,17249050677),(23,139105000063029),(24,4630945797),(25,70125077059533475927064717),(26,9076870063034755113086),(27,70125667490451823453577260),(28,12953501724),(30,70126147119328881762574380),(31,14227611673),(32,7969961829223414095968),(33,105561438552128),(34,87971266134044),(35,139104798384172),(36,309515538740393999324317917212),(37,68725584338964),(39,9445777926760680521824),(41,99516003557441),(43,14228652116),(44,4612122914322634711060),(46,77379443782593027605930080),(47,72242025639121463295442988),(48,77378816525725681314488416),(50,900803498022609028),(51,14228119617),(52,77380476935376840541847648),(53,584362711161498060632718368812),(54,4685909880173521772569),(55,37782510936667715266781209),(56,140752857989164),(57,79724055724060),(58,163427732038222533911252189188),(59,4787163711482079100490926881808428),(60,77524495597596),(61,30528771529025054149287965),(62,68723973513269),(63,112709404557340),(64,918813498284212253),(65,1139545957937119256),(66,918811848412078109),(67,125358553686081),(68,58035117733961952903299131),(69,125908377215072),(70,9445705855970623996000),(71,122610244370528),(72,16577765420),(73,1153050712592744550),(74,129752103952428),(76,6378283302549977160650065590097951841106433519715429986222084),(77,119311307448416),(78,15638241382),(80,139103590695093),(81,11678236816),(83,125352849408065),(84,1026922973178863641),(85,959382731254808724),(86,237703832053142425012367704084),(88,435792676339368005382110019609),(89,8670996640920169660469),(90,3837251568588969656337),(92,3800484182883068911648),(93,64382310499499657759563820),(95,959382731657486380),(96,53198639584143957704482860),(97,105563317854232),(98,125907840344228),(99,83571407069208),(100,77380034168492422027870305),(101,864796142486929472),(105,170159296342094830177415527180325974327300),(106,140753461911697),(107,170161456337597890231427293371572261765148),(108,139092583497757),(109,4612140935320495939637),(111,1058471820808724524),(112,7859177769345074888768),(113,15302303844),(114,77379960277921240930713748),(116,15772459189),(117,609134811717857617114618585235),(119,842272098378350644),(121,2535551294268739985039415469842436),(122,262470491963644313353643597845),(123,548888),(124,4612068860683155292205),(127,129755862540384),(128,68725986926637),(131,8449568162991462678572),(132,4612140928722553643037),(133,262470492295730749824789938194),(136,17249050750),(137,138550747037760),(139,99515802738716),(140,117107988783132),(142,12886384704),(143,9224214307852568068124),(144,117108257234972),(146,959366237305086017),(147,99515802624028),(148,117107988668444),(149,117110136283164),(152,729663412841750553),(154,8560320694926718722227),(156,4686035998006391087149),(157,69827377872958),(158,1135023666410299457),(159,9076770979995400216723),(161,106113677393948),(162,17248010336),(164,9445732875369163464800),(165,116558434132033),(166,117658147291287),(167,102266795630643),(168,7859132719053338239072),(170,1153052361860161638),(171,32039855012065095822385156),(172,17614360282432519330025268116074283024),(173,116560312934465),(174,16912449560),(179,9445804950007443751008),(180,968384433689403494),(181,16978976812),(182,6862999513176230756384),(183,16980598910),(184,968391027940376672),(185,1482819),(186,102815008776220),(187,309514329593181923465471606788),(188,102814740275228),(189,120406926319644),(190,120409073868828),(191,1067471873238515917),(192,4686036000205414293557),(193,108862792253542),(194,13423403111),(195,486444290798067732),(196,7084274890716094791709),(197,32039855012067844601454596),(198,16845856894),(200,1062977070777671843),(201,6899893013970516697140),(204,633891496625094947632911155296),(205,954878033189175392),(206,9224389968582357172326),(207,16577388670),(208,16577650814),(209,9076816018191838306487),(210,87971266199580),(211,8707908152262124159072),(212,7859155246945803796508),(213,16846250110),(214,16912449600),(215,34636696854536),(216,16846119038),(217,16576921702),(220,171519927288423036588562668403445086076994),(222,141304090452094),(224,1126025815219691622),(226,1126020317460029591),(227,17248559230),(228,122609909063777),(229,842261101181820956),(230,986405430409896135),(232,563005483657895981),(235,7424089861764685674801772756459554),(236,105015911309438),(237,572025876582506543),(241,16980599013),(242,8412688193342863409352),(245,436889297707253777),(247,1044961022799683789),(248,110511657197708),(249,16912449588),(250,16040050790),(251,106113677910044),(252,88521357131804),(253,16040943742),(254,106113677910112),(255,88520954880028),(256,2535558722513586118023980027125796),(257,88520954478620),(258,106113677795356),(259,88520417607708),(260,141300197212256),(261,88520954880096),(262,106114550341728),(263,4401810304482199536430631547740205),(264,31133566534274938283925549),(265,8818588599115484266632),(266,9445732879215507537948),(267,16040452222),(269,106115691372670),(270,106115691405438),(271,69826371133531),(272,131403384602726),(273,17614360265098335764491118244803059728),(274,122610245099646),(276,563003284903239712),(277,1153051260469248096),(278,9224480037823038382182),(279,783714855512965148),(280,56523849855561863553974300),(282,106115691053182),(290,106115691176062),(291,11074297900),(292,105015911112830),(294,8707705475438841454636),(295,309516445619275693928200118301),(296,968391031362732128),(297,12148056108),(298,12027772588649265938504),(299,15369281580),(300,564565947767606378626376957980),(303,99516876365868),(304,1071980970558169190),(305,972894628373102620),(306,999917329072070758),(308,105015911243902),(309,14647169694375189192722),(310,8560320671284668424328),(311,1135013221788770428),(312,42041622547743025108810824061637001244),(314,11745419366),(315,12282290278),(316,122606217838688),(317,7896161326734450335773),(318,819750800901554279),(319,9224227823600260210732),(320,1153052361390276734),(321,1463728159052103746),(322,855784546460942438),(323,139104730939416),(324,9224480028478732746854),(325,9445719372819370082400),(327,1076488965479981159),(328,42540367076656659825509152104693678176),(329,9445859000902036734078),(330,9445719372269144842336),(331,262472306053458114634186244126),(332,31435871794170939535073345),(333,9445859000900962992254),(334,102816082649132),(335,42041277741824074122851472618809622573),(336,9224444023324233981996),(337,9445859000902036996222),(339,2072769),(340,963875885453852697),(341,609136625364710828609026965549),(342,1053937981793255469),(343,14362927207),(344,1157563655585259617),(345,968391031161602144),(346,5839020054),(347,562982392571469850),(350,2109625644049242632909679321350148),(351,53332421509152),(352,562996687095111725),(353,76467251603519573124653077),(354,72241213793185400758018112),(355,11879563308),(356,1017931176953176166),(357,130857253134438),(358,139105066483736),(359,1157564205341532224),(360,130304007315500),(361,633896936938879684604249227360),(362,138548666662977),(363,1062946280492531756),(364,8707655929794820931628),(365,16980418604),(366,7932991751842769649760),(367,1062946280089681964),(368,1139527266038120513),(369,2988714853098133372944),(370,9224480048271284691107),(372,1076429586952806473),(373,9445859000898815385726),(374,1071984268086108262),(375,9445804951657180807212),(377,9445859000898814984294),(378,65289853454955023696666717),(379,959369537114906668),(380,1153052360450842782),(381,959382731254562860),(383,1044943978020331622),(385,563003285440053301),(390,552179290609664534924084453440),(391,7859258846234472407188),(392,1004398384079945824),(393,7084364964907463475228),(394,12953460894),(396,1153052362061488304),(397,8707786537482548772892),(398,1450028),(399,17614380552461513367910398302825758748),(400,12953460780),(401,8052418702966364753269857429504053),(403,58035339193981577246277676),(409,9445858996500567613566),(410,7859177755599165718556),(411,68726255485005),(412,8560208090637752320102),(417,9445858996500970266750),(418,959382729979502620),(423,118211795427356),(427,9445804952206466400352),(429,1153040265621274720),(430,448188399702898031474999066668),(432,15369789542),(435,125356607307800),(437,633896635297761127543819567132),(444,9445804932963335544934),(445,14228660308),(446,1135023667216056444),(447,1153051260939149414),(448,1416267481563032167379261100758977728183910416),(449,869299743523586100),(450,1153052361860161737),(452,589330189420595642534363709536),(453,12953485364),(455,1153052360249057324),(458,8375790200495499812966),(460,9261337509270549151846),(467,980486293957030763960207810592),(468,9224444015624162623584),(469,2150158270166174264548589119586334),(472,9445858986051112845408),(473,941358437811839072),(474,1053962173263904920),(475,106115691372688),(476,130855374168160),(477,9445858996502446194784),(478,1130515670078832712),(483,972894629647450140),(485,117112149655684),(486,12148039828),(489,4648863265240255807504),(490,1062975420436652134),(508,108312768168068),(509,109412279795844),(510,38388006756049619169550361),(511,124805442584708),(518,12147949592),(519,11953868503918762827780),(521,11953940565911115702276),(524,1783483732595408962),(527,119311307055200),(532,954875284611965060),(533,125908377215139),(534,1253443),(535,213858098855952),(540,179227241136199),(542,14362935495),(543,9076870068534930620518),(544,17248559200),(549,1031441426146566246),(559,215507366297616),(563,454892702442692633),(569,1837526928123854914),(572,1769972933713297474),(573,1153051260468592684),(574,1031441426146336871),(577,1751958535203815490),(578,262472305979671137239836409884),(579,112710814679172),(584,120407396073604),(585,1153043564894724192),(587,9076870068534930358374),(598,139100770705452),(600,619044376439751685192142848162),(601,116561655931021),(602,161632437461026),(604,16913014908),(605,32947139744651717296799788),(606,32039854976030799500132368),(609,77380034168477575533035564),(610,125906296545426),(611,463922444504809545),(612,262472305979671137239366647836),(616,87970863480860),(618,495452590436966473),(619,810731501515186228),(620,14027432032),(622,14027399264),(624,986405426651365472),(625,14026940512),(626,941364485729419361),(628,1044961020786016300),(630,15772082278),(632,1153051262750343212),(633,7859155248043235221548),(634,1026930678283706420),(639,972891875164545057),(640,8560320698775345209508),(641,34636696854548),(643,13423353928),(644,972888033585070176),(645,68726658211932),(646,436896998114189343),(648,47834259251231),(651,108863932899427),(670,1153043564894691424),(675,119311441764448),(678,119311441666144),(679,119311441272928),(681,122609975935072),(684,119310501748832),(687,977398780306587745),(688,16912916604),(694,7896071211305891586112),(695,963886881375977558),(697,4612140918277193105437),(698,572025879535558743),(700,1783494178694242370),(701,314474552637028735326242455568),(703,12013920358),(707,6715425559489593253933),(708,9445804950009323208909),(709,1071984267951915110),(716,38085000704554443385512009),(720,9076816018191502762167),(725,1044961022799421484),(731,1044931881579372553),(733,128657491853511),(734,122610245099616),(735,842271547481800836),(737,141302210764896),(739,122609573568608),(741,563006585048571949),(742,4612172457770383482905),(743,1004422578033639521),(744,100067035111527),(749,77378336694164096027197468),(751,1058473469204021350),(754,2535603288354963534250676630888476),(756,141301808111712),(757,1153040265822601312),(758,1153043564894748768),(759,1153043564894355552),(760,999917878492004448),(761,1153043564357484640),(762,15369535532),(763,9297843607025775648792),(771,999917878961954963),(772,15638012006),(777,1053962173263577153),(781,454910296507981849),(786,954873085051469896),(793,1062975419294990380),(802,3173047162755119988752),(803,16577388646),(804,38085775503815092872790045),(805,1908838),(806,16577650790),(809,117111143162004),(817,139103589679148),(818,16040452198),(827,490951190168395849),(828,563000536660983861),(829,12080848948),(830,118211795386464),(850,15906725932),(851,3837377677078271795236),(853,105565397712948),(856,15906676780),(858,16980484140),(859,15906480172),(861,572010484828872721),(862,8560320691627646812204),(863,139104127393836),(864,9298226494919463764013),(869,12886155328),(870,1031442525658071142),(872,1031441426146426982),(873,129757741342822),(875,7121163857117447626796),(876,220701673461628944),(880,29139474292761),(881,314474553005977142445675659308),(918,8191322759758202986592),(954,105565331554329),(960,309514027140366094222735286300),(964,314468809833462620625153024016),(965,139098422247448),(970,32039854976030798694727684),(977,32039854998554296940249104),(978,314470018906856187842930130960),(981,2535603289261916225449469965516844),(984,3252489),(995,2535524052635555953057393050550290),(997,3252501),(999,3252503),(1000,14610384314612012646466),(1001,309522188311985693356070158340),(1002,9224480051020600803506),(1007,140754468774089),(1009,250093812170479058623748546581),(1011,3252519),(1014,1126002723462176812),(1017,68725584339012),(1018,125908377215020),(1020,100067638255641),(1021,119990389093253819870388261),(1026,2555893124389777437819011969785872),(1027,3350847),(1028,1058450378587562028),(1030,3252549),(1031,139103590326435),(1033,3252551),(1034,131403116462125),(1035,1058473471150161964),(1038,842269898281418796),(1039,1076416942367760457),(1041,9445732883614561083488),(1042,110514207400032),(1045,563006585048506404),(1046,954873082366459969),(1047,9445804952206466089004),(1048,16980123692),(1055,1153027620230922284),(1059,56221544649710708374732844),(1070,12214337564),(1071,810737003167514676),(1074,864780198695960640),(1077,9445732883068026953824),(1079,129757741351014),(1084,100066430959748),(1086,8781695138458540515430),(1087,15368765484),(1088,9076829499850306502758),(1089,102815276777516),(1098,729666712316706840),(1104,4501446958981254103063),(1106,1153051260939214892),(1109,257522661627091300587420139524),(1126,1783494180170465346),(1130,16980418613),(1132,9224480048271284723875),(1134,53199008586589874149933100),(1137,1031423828994007142),(1138,37782658542149351498014773),(1139,2150158270166174269052188813934608),(1148,1058471818325942316),(1149,102816485113900),(1162,130306758639660),(1176,64380908375745644525223960),(1185,1153060605713186860),(1193,56523960527012504185045016),(1197,138548733771840),(1199,53332622811168),(1201,959369536980811908),(1203,1053962173800874068),(1206,106115624075360),(1207,986391133604241540),(1210,1153040265352839264),(1211,1153038616085397600),(1213,77379443773591873450606688),(1217,1031443076219478164),(1221,1153052362329079852),(1224,490949539156009030),(1227,4612122902228006854685),(1228,37783433323428040418017333),(1229,125908511531209),(1235,1108016365586137190),(1250,1139536614101950566),(1251,32039854998554296940249137),(1252,8560081973354974461996),(1255,125907370434662),(1256,1108016365787439206),(1259,1108014716520284262),(1261,842269348592713772),(1263,1253428),(1265,8389492795),(1270,9297969730908307488813),(1273,3959857188),(1274,1328620170230988866),(1275,53330676531229),(1276,99517748903980),(1277,10200973336),(1279,53330676531225),(1281,3959857172),(1285,8707894651364685422636),(1286,135802438246554),(1288,11073396786),(1289,563003286043754525),(1292,463924643527991334),(1293,941360630995689542),(1294,13423026248),(1295,9224340427884796362848),(1296,118761551241363),(1297,729666712316706881),(1299,2535571101913720672362704218136594),(1300,35737349365785),(1305,436900846606229533),(1306,9076770979996407218326),(1309,74356870965626973914816608),(1316,56631627382820),(1318,10268180532),(1319,14362550358),(1320,436895897662758932),(1322,959374484917354540),(1323,11878793260),(1324,100065759371329),(1327,68726255484973),(1328,120411020501140),(1330,9076653868811560558742),(1332,124258102992998),(1336,8389361723),(1337,68726255214637),(1338,69827377799213),(1340,116561118937240),(1343,118761551708293),(1345,17181941804),(1348,68726725287965),(1350,7859213803088084369505),(1352,16980590645),(1353,14647012061240868618244),(1356,124809067012244),(1363,17181941947),(1367,46733204037657),(1370,29139474128901),(1372,130300517294109),(1374,959369537115160723),(1381,8389361715),(1383,131403519107230),(1386,1062977069368344687),(1388,5704687621),(1389,46733808017433),(1395,8523849836),(1401,68726255165485),(1403,120409074065540),(1404,959372284820365376),(1406,8449581680390569140357),(1407,129208187396292),(1408,1450142),(1414,1044961022799683717),(1416,120410819035284),(1422,972894631594729634),(1423,8389492835),(1424,563009334029361188),(1426,4612172464368527310884),(1431,752158319288533062),(1432,1031441426146427028),(1435,3579051173862111911956),(1445,35738288889881),(1446,4686036000755170156603),(1448,50583374045204),(1450,53330676416541),(1452,7933059316282608001171),(1454,55529297059885),(1457,60480052568134),(1461,1053962173867958469),(1462,463926292795432998),(1471,16912687228),(1472,3837359656632313913361),(1473,7010587004609114587238),(1475,29140413816857),(1476,15905824860),(1477,102816485245076),(1478,68727664812061),(1479,68725986779165),(1487,1703885830811853469316907203207186),(1488,69827377741886),(1493,71335183677961896250147016),(1496,9445732870418139185210),(1497,68725651185684),(1500,11678236689),(1501,9224241334399142150288),(1502,8523849820),(1503,125909249663177),(1504,563009332753702932),(1505,47834460635158),(1506,67626139820100),(1509,486444289992597540),(1510,129208187396260),(1511,15772459172),(1512,46732801359901),(1514,79792941346134117385961476),(1516,9076798002144061104275),(1517,563009333223923780),(1524,486445391383273517),(1528,68725181423645),(1529,69827377856604),(1538,314468810017979606455774724112),(1540,8191327264458348740791),(1550,9224425999028509573298),(1551,130855172620390),(1552,68725986992187),(1553,139103590187110),(1555,563017030879158357),(1558,140754468798693),(1561,314468810091802614296880889902),(1562,59380540940324),(1564,1787965339506991108),(1568,999919527893885082),(1569,15905841277),(1573,138003206545556),(1575,1067421836868034580),(1584,1053962173263904832),(1586,46732801359897),(1587,125909316288644),(1588,1053962173263806516),(1589,140754468372532),(1598,1139541562978074800),(1600,128657491853494),(1607,571992890763616281),(1610,69825297129531),(1613,69827175915551),(1615,7859258839087042568256),(1620,35738087579673),(1621,9076856556085908562098),(1623,3556974611),(1629,59380608049219),(1633,53330676416537),(1639,1139541012483932224),(1641,1139548708125802560),(1643,122604070322238),(1649,328780366661976081),(1655,6174711875),(1669,486447590608248900),(1674,46733808017427),(1675,563003284097572889),(1676,131400163344478),(1679,69827377668125),(1680,563007134804508717),(1686,3984965149814021595204),(1688,1022435876964696212),(1694,1071986469256953937),(1695,8389353501),(1697,619044377214654560521313239220),(1701,68726725288027),(1702,38387305919409498479984711),(1703,1135009369202589819),(1707,1062962225491771532),(1709,68726725288021),(1712,118761551454356),(1717,17181941979),(1724,4058752127208505663558),(1726,118761685950660),(1732,4612172464368527310916),(1734,3837386685927331012616),(1736,563003286043729945),(1740,563003283292266521),(1741,486445941139087396),(1751,8389402715),(1760,8389484589),(1770,9076798001594171465926),(1781,468429891147571236),(1782,3557007379),(1785,12483502138),(1786,486444290798067748),(1788,563007134804385837),(1790,8389484645),(1791,468430992672432175),(1799,69827377766429),(1804,75565759788164616591442071),(1806,7084364974254185283648),(1814,572024229798092847),(1816,1031438677367636101),(1820,563003285104205849),(1823,69827377872990),(1825,69827377766485),(1831,436899746289295377),(1837,1112518865903722660),(1843,3837377684774920298501),(1848,9224435015574619676847),(1850,32439150026777),(1852,563005484933226569),(1856,1062977070777917636),(1862,130307497607292),(1865,68726255525965),(1867,10256777032144664076296),(1871,563005485268770889),(1883,12953501748),(1886,69827176415279),(1888,1053962173263970376),(1901,1053968221517553861),(1909,959382182841344148),(1912,7231862348606625382533),(1913,619044377030187124733630783666),(1919,12818325536),(1928,941309501624598596),(1937,69825498456095),(1940,100615514914840),(1943,16980590821),(1944,117656267792451),(1948,3837386685926861209608),(1949,864790645331607616),(1952,47833453600787),(1957,968374536876777616),(1960,3556933651),(1961,5704687635),(1962,125357748953229),(1971,837769594772398143),(1992,12215066676),(2001,1130529415048634555),(2005,51133398310982),(2027,896319142197739652),(2029,3837283095438648614929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2479771 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4a097c0730145 0x444541438d82ea 0x634134827e873b 0x634124838c84ff) (w 0x1a3c1268b1c8493 0x1d6a05fc0bf0e9a 0x12f21c6c16f0222 0xe7c34a869d0616)) (q (w 0x278c6d783e505ce 0x28a1d7c1ed13fe 0x138c19c43bf840a 0xf160fa86ed0632) (w 0xf265dd81750145 0x2b60568c9b02bd 0x60008005021d 0x722002c07f09a1))) (q (q (w 0x63414082930342 0xf3e19d827e8393 0xf461f685c70dd5 0xc6a1ecc369123d) (w 0xd1c08f431b8d7e 0x107c0908258823f 0xd1e1ec895084b3 0x38c481801506cd)) (q (w 0x2022071c347123e 0x36bc371434783b2 0xd9e39185750e9e 0x192c1e2c2090789) (w 0x9e40a443d9864a 0xf6e13c85f28293 0xce21eec49f0f45 0x71c30483790632)))) (q (q (q (w 0x5dc069875286f3 0x1c9408284cd06a2 0x1d3c5d985e30dea 0x79c2ca8daf1bda) (w 0x63413482ea81a7 0xf860d883b085d7 0x92413f812f09a1 0xf8e12480a2825f)) (q (w 0x5e442f43cf879e 0x47a1f3c18d023e 0x63419943e9831a 0x120c3f082428667) (w 0x342c01686010fc6 0x19740c386270c3e 0x5144ba402d880a 0x5144bb82588487))) (q (q (w 0x2f2c4a243eb8406 0xfd60938a2287df 0x101e268812907cd 0x25d2204c78b114d) (w 0x27c0a444118ab2 0x52635b83b4813f 0xed2212c4d90769 0xeea1c7c2ef071e)) (q (w 0x62221ac1ab03f6 0x6c40e285ef0026 0x151c2498435076a 0x4e2a9817109ee) (w 0xed45b586b7096d 0x23c05e838f03f6 0x25dc26e81c30312 0x7d45c483568313))))) (q (q (q (q (w 0x245404785ec838b 0x640a084c2886f 0x1c240d8853f122a 0x153c2a981a10776) (w 0x167419b4019886a 0x29845b585248283 0x6242f643378136 0x184a0c4c09b09ba)) (q (w 0x12f21ddc1b10356 0x1d341cf86911a7e 0xe7e394814107be 0x37f43ca80f51ea1) (w 0x15cc11c82411a7e 0xfa449340f58282 0x2f6a044c3130112 0x10143f9802d0b2e))) (q (q (w 0x34543f98deb144e 0x25042ed865d080a 0x85411785f2805b 0x1adc10b8c61011e) (w 0x137423d86ed0d4a 0x224430d89450ce2 0x295c02b88f1005a 0x85619d83ce805b)) (q (w 0xb6071811d0059 0xb2117c1f51315 0x15c5f8802d828a 0x224407e8512879f) (w 0x10ee2cd84050d96 0x2d442f6854d1299 0x224463080fd011e 0x11ec1b886a50d6e)))) (q (q (q (w 0x38c21d894509ba 0x23c402b802d0b36 0xf8a016c145079e 0x1e4329802113b6) (w 0x1e5406688650252 0x90420084030e4e 0x1d2c28582330472 0x47c4a08b251b12)) (q (w 0xf3e4f18927031a 0x81c432812909a1 0xe4c051817900e6 0x1fb40ec83410492) (w 0x27ca08fc18d023e 0x249c19687290bca 0x243408f832d9282 0xb4478850501c6))) (q (q (w 0x7d40b38944805b 0x51432a86570cba 0x23c407a802c823f 0x10c08e80e31282) (w 0xba413b8c1e805b 0x251421e865d0b32 0x9620b3c52701c6 0x27c17c42598406)) (q (w 0xf8e26e81f5013f 0x34b430f823f01e5 0x1a643f98df5030e 0xbe2079c4050cba) (w 0x7d44bb84dd03f2 0x7e413c897a830f 0x7d403086c08807 0xbe411581fb042e)))))) (q (q (q (q (q (w 0x59c26e84031602 0x2434365802d129a 0x3cc02b406180ae 0x251426e886a81e7) (w 0x38c030855301e6 0x25543658891005a 0x61a030c011028a 0x1a6411e83ef186a)) (q (w 0x18448686ab12aa 0x51400880e3005a 0x10c08486aa80c3 0x243401680e300ae) (w 0x234360406180c2 0x13b426e81a7062e 0x30d44a28655023e 0x8f410781d11b36))) (q (q (w 0x38c34c8061121a 0x2434355802d12aa 0x2332016c1450022 0x1d4c3a6826b0b2e) (w 0x1867a98cbb1b36 0x8bc48d85991225 0x186030868f08f6 0x236124827f0145)) (q (w 0x3ce1b8806111d9 0x10441de83b11d81 0x197411786a50d6e 0x3ce10180f30cae) (w 0x1d4c47b868f0455 0x18618e8e7900c2 0x195c0e28bf111ed 0x3cc2cd8e7900c2)))) (q (q (q (w 0xf8448a406186e2 0x197417482991316 0x10dc11540f3931a 0x42618e855909ba) (w 0xdb403089bd01e6 0x296402b406180ae 0x42c11c879481e7 0x165c7a98ad91bfa)) (q (w 0x224c44586790b0a 0x102407983650012 0x15c004806101e7 0x82c4114061828a) (w 0x153c10185ee8217 0x39e4489411f8aa6 0x15c29e811f0b36 0x5141b6854f0aa6))) (q (q (w 0x61416e411f80c2 0x42c10b81f50146 0x153c2a981090032 0xb4030811f028a) (w 0x2407180f301c6 0xb0200cc02d00ae 0x137404f406192b2 0x2fa46fa81f500c2)) (q (w 0x51434c88ed047a 0x19742028d2080c3 0xdb41b88060813f 0x5141f1406181c6) (w 0x15c0308b7e81e7 0x14c44540618032 0x15c00c80090bee 0x66008802d00c2))))) (q (q (q (q (w 0x27e2029c20709a1 0xc643ea40618256 0x6cc0fa864b13ae 0x26c16941098762) (w 0xfac07b80f48217 0x19ec5bf801901c6 0x1cc02940f786e2 0x223c4988341011a)) (q (w 0x7410b86ec80a7 0x19c426e831d028a 0x12444b809b0486 0x224c07a889300a6) (w 0x5fc36040499e52 0x125c04d83570e1a 0x9dc2768145112e 0x172c32a865d03ea))) (q (q (w 0x2234024819f1bf2 0x38c00c80f7114e 0x14e095851e8093 0x3dc44680491e51) (w 0x32ec2648d208093 0x1d343938a5f1b82 0x9e42f640f78d32 0x13740a281f505f2)) (q (w 0x1cc1038406823f 0x6340ec808d0726 0x59e47689e311de 0xc7c1998a7111dd) (w 0xacc47f843305d2 0x8bc47b84f5030a 0x1a3c348814508f6 0x18447988ed02ce)))) (q (q (q (w 0x5407180190a0a 0x59e0168049003e 0x195c27a809b023d 0x38c00c850501ee) (w 0x59c0168049002a 0x244c199892c82ff 0x3dc32b865d03ea 0x3de0a2869913c6)) (q (w 0x1c0c0858e710525 0x312c54c801d03f6 0x25dc19b80530a4a 0x3dc0a2812b0136) (w 0x1414071816702fe 0x135453440538032 0xa4c47787070c92 0x10f417485170666))) (q (q (w 0x23fc0cf88f311ee 0xb9c0a280130312 0x23b45a583e50736 0x3de0ef801502a6) (w 0x14405b8d8d045d 0x19744f1839f0d1e 0x243c48d89131216 0x77c1f28b4b05ce)) (q (w 0x42c77f80ba8217 0x4c0c4836503be 0x3de0a980f7028a 0x23fc1e986f30a21) (w 0x4c5a58a730e9a 0x28a4184830b028a 0x3dc34c801502a6 0x14bc05c89868217))))))) (q (q (q (q (q (q (w 0x1bcc0dd81b70212 0x2d2c3a683d30e42 0x278c18383090616 0x77c00f843d07ca) (w 0x93a084c1450d32 0x26c08f865702e6 0x42c28281090886 0xb407b81450026)) (q (w 0x1240a9801901c6 0x12400a81f300a6 0x17ba00cc011005a 0x151c2a9817102a2) (w 0x1260a183ec805b 0x2232029c2170771 0xe207bc3730436 0x2e1a084c0190436))) (q (q (w 0x3dc0848383029e 0x6410d821d06de 0x64104883e81ef 0x1a9435b8c808213) (w 0x85c14083d1011e 0xc941048109041a 0x3dc1b785870032 0xda4071801907b2)) (q (w 0xc8402440f78032 0x1a60d080688093 0x641b480f71245 0x7fc04640198022) (w 0x4260be839281ef 0x42e54486190ae5 0x16442ff8283004d 0x352c59286270c42)))) (q (q (q (w 0x142c0c58d88804f 0x4c208fcd4b0bc6 0x4ba0a8c1190252 0x76408440f781ee) (w 0x4be08b83f48213 0xbca041c19f0105 0x35ac66741678366 0x6ec17141718eb2)) (q (w 0x3642058a330bc6 0xc24185807b1a5a 0xc0a03dc1e716aa 0x5ce47889551282) (w 0x6a4070417d86e2 0x249a070c12101ee 0x5fe4aa894101b6 0x22440be805701c2))) (q (q (w 0x250407a417d91e2 0xdc44aa88f102fa 0x38741af417d9122 0xb7c03c8187879a) (w 0x1d4c044868f0313 0x2c447882530b1a 0x34f2044c05714ae 0x1620c5c5e30d1e)) (q (w 0x15c04481e101fa 0x25424340598032 0xe4c0468c6102f2 0x7641a383410212) (w 0x6341e7868f0eea 0x2264788d9907d2 0x1da0d3c7491331 0x23463086b709b6))))) (q (q (q (q (w 0x1dd41a383410212 0x6344a08089034e 0x355a03bc8f11b32 0x31845b580730d6e) (w 0xd1c1a08109011a 0x2264a28375031a 0x36640a98a5700ee 0x1974044407791e2)) (q (w 0x23c46cc817f00ee 0x1de0be815312aa 0x1e41ae840114a9 0x94c0958061030e) (w 0x133c22481588113 0x9408f41598452 0x5943478159004e 0x21940768883049a))) (q (q (w 0x249c17b8abd1716 0x2e3c6c88e390a16 0x2504044859503c2 0x961298a570a0a) (w 0x61c2bf8079108d 0x94c095806111f6 0x63419d84b0804f 0x27440138b8f124e)) (q (w 0x195432b81b303ea 0x295c03b8253004a 0x38c4aa817d00b2 0x358407b40258032) (w 0x6a44b140278242 0x1de6ad805680b3 0x2d542f18daf138d 0x2262c68cef03ce)))) (q (q (q (w 0x223c16f80730429 0x308474f808906e2 0x1a4434b8253063a 0x15c09e80770d1e) (w 0x3dc0d480ee8113 0xeb2077c12111de 0x16bc1f283df05ce 0x33c527852f0bae)) (q (w 0x11cc3e58807021a 0x352c4f18cbb0832 0x1bcc59082410b22 0x37f43a686f506a6) (w 0x187c20082f50a96 0x14143a980ef163e 0x33e544837113c6 0x225404680791de1))) (q (q (w 0x223406684010682 0x8cc12087950c3e 0x8e46fe8e93163e 0x24c46a58cbb1642) (w 0x2a244f1888f07d2 0x222c129895281df 0x2a24067888f01de 0x232067c50513c6)) (q (w 0xb7c03980790b7e 0x3346f980ef87d2 0x43618e87cb021a 0x8cc086842d0af1) (w 0x2b2c37883511cce 0x1a3c5388bb30e9e 0x47e039808c821b 0x19ec086842d034d)))))) (q (q (q (q (q (w 0x1b62086c0cf0a0a 0x393c17381598376 0x79c5aa89f71426 0xdc4086417d8b2a) (w 0x334077410d82fa 0x804447826b0466 0x5f434788e50af2 0x4344fd88930d2e)) (q (w 0x187a067c31d019e 0x1bc4392810d82ae 0x1d3412085910b02 0x277c0becb210ea6) (w 0x14140be89fb0a0a 0xb7c1a4811e82fb 0xd441198df301de 0x19ec18e8a711596))) (q (q (w 0x47e0be868f06e2 0x1d2421683230af1 0x14141b8867b023e 0x10b407a411f82fa) (w 0x47e067811f13be 0x33439480ef111d 0x36bc2bc87950ff6 0x1a9c11982410472)) (q (w 0x224c34b86910d1e 0x27ea077c50513f6 0x47c44980ef01ea 0x22418e80cf02fa) (w 0x9e2ab8026819f 0x278c6f9805901ed 0x9c48540598242 0x18644f9836d1226)))) (q (q (q (w 0xdc433d865d00b2 0xc740c58a88804f 0x9c0f3859503ea 0x3baa013c6570caa) (w 0xc3a02cc9e31262 0x186437489f31262 0x125c38680590d1e 0xc7444682770306)) (q (w 0x195c0fa81b30caa 0x42c32e8027112e 0x9c449840d1116 0x640718089019e) (w 0xa12013c15d004a 0x67c0ec80350a72 0x36bc65488e6806b 0xd447783df1bfa))) (q (q (w 0x19741148b81087a 0x23cc0f6801f0886 0x23da01ac431002a 0x1c340a880351dd6) (w 0x9dc24b89d10b16 0x15c00a864b03ea 0xd60cf8d170012 0x31a41f384230041)) (q (w 0x4240a883470726 0x6341f4808d03b2 0x592010c01f002a 0x214405781d70002) (w 0x1f9c7498479097a 0x15e46548dff0f96 0x330c1ef8dfd1b5e 0x17f432b802111de))))) (q (q (q (q (w 0x18447988ed006a 0x7c00a80e31a2e 0x2402b801903da 0x540f98025004e) (w 0x12f2000c025004e 0x4cc142402180a2 0x194c60e8522804b 0xe3400040279622)) (q (w 0x9a434582ac8003 0x5e43898393072e 0x1a6403b4059831a 0x6cc02c407792aa) (w 0x8cc79d8c3509f6 0x249c19d83cd06be 0x1dc095869913c6 0x38c4aa8af311e2))) (q (q (w 0x2dfa02cc0010032 0xdc403bc67b15e6 0x225a044c0e30002 0xd2067c88b03a2) (w 0x7b447688f70172 0x222a05cc0cf002a 0x223201ac03515e6 0x164408640cf8ff2)) (q (w 0x1d4c11f87270e4a 0x17f432b882b0e9a 0x2e422180cf006a 0xd634c813d0a0a) (w 0x20b205cc39504c1 0x2a3204fc057013e 0x27c32e8d210802 0x3de1b2891281df)))) (q (q (q (w 0x27e04f812b01de 0x1432077c36514f1 0x246c3a683d30de6 0xf94184830b06ca) (w 0x10340f689ff13c6 0x3482084c1f50172 0x1c9c392859102ae 0x20ac3a68753047e)) (q (w 0x141408486570d32 0xd404f844301de 0x16404482d50d32 0xe34000801901c6) (w 0x30d4347875e80b3 0x194c05585228113 0xe6c1088166813f 0x19ec088816f01b2))) (q (q (w 0x141407180590002 0x33a055c01902b6 0x2ac63580150106 0x5448340838222) (w 0x20c03b8035114e 0xd6000801901c6 0x1bbc32b868f00f5 0xe6c18384cb02ce)) (q (w 0x224c1ef83e50bc6 0x5bc0f380090b1e 0x34403a40098222 0x6540cb8cbb036a) (w 0x30d411b823f0572 0x1d632b81e707be 0x10bc07681b5031d 0x1acc351880b004e)))))))) (q (q (q (q (q (q (q (w 0x187c3ab840f0802 0xc2418580750b26 0xf941ef823f0572 0x79c2fe8657186a) (w 0xbfc0e685ce804f 0x73c05180b905f2 0x7d40b382a301aa 0x4440b786710366)) (q (w 0x1de347875680eb 0x2402b8075004e 0x110c0b7811106e2 0xdc401a40098ce2) (w 0x1ee544856080eb 0x2403d86990ac1 0x38c01a80590002 0x1a6454440098032))) (q (q (w 0x20b428280268107 0xe6c06c40278016 0x4440b7805902ce 0x2ac03b80268157) (w 0x164000816f0222 0x1d4004801901c6 0x263468b8896804f 0xafc0dd84bc80ef)) (q (w 0x1ba44fb84cb0bc2 0x2d5418383090616 0x1a6c34c869312f2 0x192c0fa807b0d1e) (w 0x1d401380770016 0x16400081e701c6 0x260048019006a 0x5c2005c33d07f1)))) (q (q (q (w 0x24013c16f0222 0x164000808312aa 0x600c800901c6 0x70c1df400986e6) (w 0x87417583ed0536 0x22201ac1c7031a 0x31aa02cc793047a 0x402c80758f26)) (q (w 0xa9440a405981c6 0x8141c881c90792 0xd41f68705141a 0xc940e3821d031a) (w 0x2d7449e846700ef 0x23ba03dc5cb114e 0x241c0418a7300ee 0x64071805900f6))) (q (q (w 0x41b780090002 0x1ee1b7800080b3 0xc62044c2a70001 0xde2055c399064a) (w 0x244a05cc1f5064a 0xd0c122831506f2 0x7d40e381b30512 0x195432e80ab01ab)) (q (w 0x12e2055c1f5038e 0x16400080ab1bf2 0x23ba02cc08901c6 0x1a64000807713c6) (w 0x164044890701c6 0x7dc1df40778032 0x22404189068157 0x1dc02c801901c6))))) (q (q (q (q (w 0x12e4000405980f6 0x280c49840778112 0x814046408381da 0x71c01a883f0e0a) (w 0xc8406d888f043a 0x38c004888b1126 0x6403b800100b2 0x222c44980f48013)) (q (w 0x2400080e306e6 0xda401c400980ee 0x6202cc001006b 0x1dc02c80091b32) (w 0x241c580008013 0x89414d400180f6 0x1b2a004c1a10362 0x661b98001014e))) (q (q (w 0x217202cc01112b5 0x2a9c493407786d2 0x38c4aa802b16ba 0x29c03b8001014e) (w 0x29d4071407b8002 0x23c203dc00100f6 0x22600080a70716 0x2b9c000407b80f6)) (q (w 0x1ec06dc699011b 0x36c071407b81c6 0x250403680c281b7 0x25e403688a68213) (w 0x1ec00c8109054e 0x200cc001014e 0x1ec00c806d9c1e 0x40718a750112)))) (q (q (q (w 0x405380588033 0x38c0008a750032 0x102423380e280b3 0x29d402c807b0032) (w 0x27b202cc0e30002 0x38c00c80590022 0x78459b40198002 0x29c08e405981fa)) (q (w 0x641b780190002 0x12ac0f2401981b6 0xbf4147407b9afa 0x229c02382868113) (w 0xdcc36540478032 0x640b5895481b7 0x11c02c80768217 0x404380db0216))) (q (q (w 0xc6c669875c808f 0x30c35a825300b2 0x295c000895511e2 0x6441840598032) (w 0x36e1b7890680ef 0x11c526805900ee 0x15a023c001010e 0x11e023805986f6)) (q (w 0x11e0238e430001 0x12e203bc68f0499 0x29c021810b8022 0x3d442e410d8002) (w 0xf5c1b480e3121e 0xda475b4111821a 0x1a9427841118222 0x1bac1778148823f)))))) (q (q (q (q (q (w 0x171c2de87670d86 0x1c7c020853b0b4a 0x64000854709ee 0x49609288648293) (w 0xcb20abc16d11e1 0x30c07180150152 0xd940ab415d8002 0x74c000850502ba)) (q (w 0x1e2405b8fda82cb 0xf7c0a08d3f07ca 0x59e00080e30cae 0x740b5c29d0609) (w 0x99c36186c502ce 0x23dc2198b6d09aa 0x17f400c88f111e6 0x5b60e9800101c6))) (q (q (w 0x7413386c302d5 0x251407a8b6d09aa 0xaa40b680151282 0x17f4061801906ca) (w 0x5b607181650002 0x13e4620838711b9 0x169427180bd071e 0x4ec3b580a30d86)) (q (w 0x5b41cd83c30782 0xc74391814902ca 0x195c0c285fd0032 0xbba05ec00101c6) (w 0x1d9c1da86c300f6 0x10429d85a50b7a 0x151c27b871f06b6 0xe02020c0010032)))) (q (q (q (w 0x7a47168c951bfa 0x23bc0ab88f111e6 0x17f400087230552 0x5741b280e30cae) (w 0x1ee00080c30a0a 0x88a0b3c1df02cd 0x132c22c80510702 0x2fcc34786970dd6)) (q (w 0x1b140b38051863e 0x38b421984d50d86 0xaa447888f311ee 0x195c00085fd0e46) (w 0x1b14028416f81c6 0x2db426a82f10d86 0x25044a280f50866 0xd94154816f002a))) (q (q (w 0x195c0c280bd0082 0x1c8c07185050bfa 0x40618019063a 0x181c0c98cd68083) (w 0xdc1fd8051828e 0x23c40ab8149002e 0x30c18e872301c6 0x641b2864b0002)) (q (w 0x151c0e9804104ee 0x2f61e0816a802f 0x57407a801d0cca 0x6407180151282) (w 0x1b620a4c0010186 0xe9451481bf1772 0x4ec00e83a30326 0x10f460f86c30cca))))) (q (q (q (q (w 0x524478801702ae 0x30c18e850503a6 0x10413b801906ca 0x5e08681110002) (w 0x151c1ad828b0769 0x17cc620842482d7 0x5be4788b4d11de 0xad40b7839302b9)) (q (w 0x16941b18133029a 0x1b0c09d87670736 0x307c383870d0e1e 0x5ac21e82a914d2) (w 0x13b43238277002e 0x1c8c282804106ca 0x408880c3021a 0xf7c4a08380802f))) (q (q (w 0x28c36386c5014a 0xf04154813b0ed6 0x5b41b2839b0786 0x17a42e18c0902ca) (w 0x30c0c2872303a6 0x38c32b80010bfa 0x23bc1d088f08083 0x82051c00102ba)) (q (w 0x77c0a081631a7e 0x1440e81508043 0x8440483b500fe 0x23c447988f7074a) (w 0x4061801901c6 0x141da40218736 0x3d4056880901da 0x28c01080151282)))) (q (q (q (w 0x3af4362839b06ca 0x16942de87671742 0x1c7c51a8c090266 0x1c8c28280190a8e) (w 0x38c00080c3030a 0x59c06b40058082 0x23dc21984d50d8a 0x17f439188f111e6)) (q (w 0x8607186570002 0x14cc27781370755 0x1062198ba1098e 0x106405a8c391141) (w 0x1a5c02085b30702 0x1b1c362831f17e6 0x3d426a8e670866 0x8400a8941128a))) (q (q (w 0x1ec1bb83650552 0x14142fe8657000a 0x4061872301c6 0xdc028885e800b) (w 0x23cc5a688ef1106 0x4391801911e2 0x72a020c54704ee 0x220c01b88650232)) (q (w 0x5244a0815d01ea 0x38c2a38041002a 0x4061831d0a0a 0x9dc00c83650c96) (w 0x28c70c8b828083 0x1c3c361813b0736 0x10f45348c1f0e0e 0x141b282770082))))))) (q (q (q (q (q (q (w 0x6418e8505002e 0x160008111021a 0x5e4868f671695 0x5a020c0cf1219) (w 0x6402083c7017e 0x151c00080c30e46 0xaa2020c019063a 0x1dc51140218042)) (q (w 0x5c17b8abd15ce 0x7c010825300c2 0x141400c890d002a 0x182010c0010186) (w 0x2434279801f002e 0x14020802106ea 0x30c0868019063a 0x2daa002c0010222))) (q (q (w 0x26c6ea84690b7a 0x7413980bc802f 0x1dac36185a50be2 0x439180190276) (w 0xfec12382308043 0x99c1b18037028e 0x202400b84310c82 0xd0400bc0210736)) (q (w 0x23c407a8181124e 0x400c831d1282 0x1c7c338809b09ba 0x38c12886570bfa) (w 0x55c27f8c948083 0x1b0c12a405191de 0x1a3c20c86e91026 0x2b9c69f8dfd0282)))) (q (q (q (w 0x14400b800101c6 0x10400a801f11e6 0x40618019063a 0x19c404d84dd0886) (w 0x195c2fe871f0a4e 0x5e1b280e304a2 0x8642d989f50969 0x1b0c09d863f0ece)) (q (w 0x1a3c34886970dd2 0x11a42008a490c3e 0x38c2fe8657055e 0x38a020c0010e46) (w 0x312c1c9405181ea 0xa1406e817900ef 0x8401b839b10ca 0x5741a0888300a2))) (q (q (w 0x1041b2827711e2 0xc742828941129a 0x19c404d84dd0032 0x4340888005002e) (w 0x4cc057816280a3 0x76c0c983a50db2 0x640ef8b4b1452 0x23cc0008b4d11de)) (q (w 0xe6c03b407b802a 0x1ec010815102f2 0x23bc44180370262 0x23cc0208277169a) (w 0x5400f836511fe 0xc74086801700a2 0x408880c30032 0x14338809b09ba))))) (q (q (q (q (w 0x2d2c05f8f66802f 0x1c8c00c80cf078e 0x26c00b890d0002 0x6418e80c3000a) (w 0x1608680010222 0x3d412c401786da 0xdc433d80e3121e 0x5e00b8005021a)) (q (w 0x29241198b2f0519 0x12010c5fd0cae 0x29842dd403793be 0xfe408a80370166) (w 0x105420e80211392 0x209428484310802 0x107c00b867100c6 0x38c18e8111000a))) (q (q (w 0xc7a002c0190002 0x288a00bcbbd1452 0x694268817900f2 0x1468f80568043) (w 0x404380430002 0x444834037800a 0x14608580368083 0x203bc6ff06c5)) (q (w 0xda028c0511a3e 0x3d447e403786de 0x26d44b280e3006e 0xde02880050022) (w 0xdbc002837114f1 0xf0403b405186ca 0xdd41a082730fda 0x604493815f0266)))) (q (q (q (w 0x80c00e80c30206 0x38c52b80c103a6 0x23c44a080370032 0x14400280870222) (w 0xd7a01bc001021a 0x162028c25f024e 0x11c002c037000a 0x46444a40378a0a)) (q (w 0xc8c20c40478252 0xdc0718691034e 0x16442c080010e46 0x99447b4077800a) (w 0x1f4494407b91fe 0x23ec7aa805e80fb 0x4ac17d809f01ca 0x15d471f85a500f6))) (q (q (w 0x47c18e898b0d86 0xd402b80050032 0x1a3c02fc001006e 0x1fe00a890c80f7) (w 0x10e45c087891219 0x15d410f84191026 0x644c586c30276 0x38c32e8001000a)) (q (w 0x1a4434b807f00f6 0x1ee347803501c6 0x21e00080a712a9 0x15d448981691235) (w 0xac400c898b0d86 0x19740438001000a 0x2ef204fc0e30d1e 0x3e4404f80a380ee)))))) (q (q (q (q (q (w 0x14158807b0186 0x1ee01a80870002 0xd4046c08d010d 0x62203dc07b013f) (w 0x23c452b812b04a6 0x1a3c01b80570032 0x18447640a5806a 0x6403f80a5003e)) (q (w 0x2b601a803700ae 0xd40568f910185 0x353471f40ad8002 0x251441786c316c6) (w 0x1a3c00080050032 0x2ce07186970d22 0x195c00080a30159 0xd404380e300f6))) (q (q (w 0x1c2c030407b813e 0xac35a88f10eba 0x1ec3a380a71286 0xd402b80190002) (w 0x4cc0f5407b806e 0x4ec10f87890326 0x23bc4c5805f0d86 0x1a4434782b10032)) (q (w 0xd40438b4d0d2e 0x29400080c701c6 0x17e03d8365000a 0x17c04fc3650cf5) (w 0x1aec74b405f80f6 0x3c8c2bd87cf015e 0x1a442c084191986 0x1400081ed0d2e)))) (q (q (q (w 0x229447b40a381c6 0x178c2658c3306ca 0x7b471680a30bba 0xac403d8019018e) (w 0x1a3c0008723000a 0x38c02f80a50d22 0x1ec04f8035010e 0x51c04a886480bf)) (q (w 0x4ec1cd82851e96 0x25340bf83411106 0x400c80e30aea 0x199401a8005010e) (w 0x4158898b0d86 0x25600c8035000a 0xb7c16b8079064d 0xcc407883550466))) (q (q (w 0x40718099019a 0x6401a868f000a 0x1e436580c280f3 0x5fc05980771cce) (w 0x439182b10302 0x1418e86970d22 0x25432b85fd0032 0x1a3c02f8035010e)) (q (w 0x30a03bc0e300f6 0x17c03b801506da 0x23401a807b0002 0xb3c4a1405f806a) (w 0x1ec02f8747014e 0x17e01a80190002 0x5400f806111e5 0xdc02b8019018e))))) (q (q (q (q (w 0x401a805f1282 0x1201bc05f085a 0x255202fc03700da 0xdbc03a805f01b6) (w 0x1aaa030c90d00bf 0x248a02fc06100be 0x18600280371b32 0xdc0308e0f114d)) (q (w 0x2a2030c0050002 0x18400c8037095a 0xb34548401980be 0x6602f80610032) (w 0x400c83690211 0x6602f8037000a 0x1b2c00c405f86e6 0x383c053401980be))) (q (q (w 0x640028001006e 0x2002c6150003 0x96c1c5401990fe 0x4573868f10de) (w 0x1bb42658e38806f 0x71c19c8329078a 0x7bc01c803703ea 0xde0008361013a)) (q (w 0xd842a38fa30339 0x7c1af405f8002 0x274586825b030e 0x2030c00106c2) (w 0x1d6476806d91c6 0x10fa03bc12b00c1 0x6cc1b0809d03ea 0x275c1c440798002)))) (q (q (q (w 0xd8404e81ef03ea 0x21ba03dc0010366 0x42ca825b1712 0xb40de82ec810f) (w 0x18408d83f9143e 0x96c03c8635087a 0x54c1b0809d161a 0x1dc04380010896)) (q (w 0xb601b88ed00ea 0x10f421083bb0339 0x96c03c86350da2 0xde0008361013a) (w 0x2a016c02d1245 0x96c01b8635067e 0x41b0809d161a 0x3adc1b880c31122))) (q (q (w 0x1682005c02d11da 0xda4005402d89f2 0x17c04582c8806f 0xd845a6813911de) (w 0x64478888b003e 0x7d4165405f8002 0xdb402f80618002 0xde0058907006e)) (q (w 0x202fc66f0001 0x105c00040758836 0x1e612d800080ef 0x2043c6ad0001) (w 0x1ac4000408d8cda 0x2662d58000812b 0x204ec60d0001 0x18c4000409f8c72))))))))) (q (q (q (q (q (q (q (q (w 0x29631780008147 0x2053c4270001 0x108400040a98c5a 0x2be3148000815b) (w 0x104a059c6af0001 0x97400040b5800a 0x2fe1258000817b 0x2063c6350001)) (q (w 0x2c3400040d78d42 0x376274800081b7 0x2071c0050975 0x30b400040e5977e) (w 0x286050800081e3 0x207ac8810001 0x396c00041099c62 0x43674080008217))) (q (q (w 0x2088c8f90001 0x266c00041199d1a 0x49e76d8000823f 0x2098cafd0001) (w 0x131400041378322 0x51e63e80008283 0x20a4cbcd0001 0x1fd4000414d9756)) (q (w 0x5762fa800082af 0x209ac1350001 0xe140004163902e 0x59e779800082cb) (w 0x1eaa038c0710001 0x21bc0004169800a 0x5b6366800082d7 0x20b7c6d30001)))) (q (q (q (w 0x273c000417986c2 0x5fe4d3800082fb 0x20c0cc230001 0x203c00041838fbe) (w 0x6266558000830f 0x20c5caff0001 0x2cc4000418f88fa 0x3a607480008323)) (q (w 0x2049c0930001 0xb2c00041938a02 0x65e7978000832b 0x20d2c5890001) (w 0xf5400041a783c6 0x6d621580008353 0x20dbc8d90001 0x235400041bd85ca))) (q (q (w 0x71616d80008387 0x20e4c9830001 0x55400041cb8d7a 0x736505800082ab) (w 0x2048c0910001 0x198c00041cf8c66 0x74e12b800083a3 0x20ebc26d0001)) (q (w 0x13c0004107820e 0xf601e8000809f 0x2014c0290001 0x2f3c00041c18382) (w 0x76e4e2800083b3 0x2045c08b0001 0x7bc00040df81be 0x316062800083c3))))) (q (q (q (q (w 0x34a0f1c00506cd 0x319c0004005800a 0x4b408d81248003 0x2c1b2803681a7) (w 0x2b9c347816a8017 0xe4370888c806f 0x248c00580370466 0x496508816a8237)) (q (w 0x30a08dc3730235 0x1fe005811b00fe 0x383c1a781e31235 0x46c03f890d0272) (w 0x89c51088788237 0x32040c585df014e 0x5e432581e10116 0x502096c4e1083e))) (q (q (w 0x46c01b812d022a 0x15f208dc92300fe 0x12442af817b044a 0x4b61e581b114c2) (w 0x64037cdaf00dd 0x10f20a0c00b111a 0x51403d8389086a 0x22c0bc81e103ea)) (q (w 0x1d1c08d81410c96 0x60403f407b921e 0x244c16183588283 0x1e411988ed019e) (w 0x60415380c28303 0x1fc0e8814103b6 0x4640d880d480ff 0x6a4453801512aa)))) (q (q (q (w 0x89421e40d58886 0x324151843f0232 0x7d432581550732 0x3540d98179038e) (w 0x2c00a895500fe 0x25541ec807b114e 0x1ec453800b002a 0x243c03f838d00fe)) (q (w 0x1fe1b480c280f7 0x2a32064c0eb024d 0x10f206ac0a70252 0x5e40d480a50192) (w 0x3d43438c430c8e 0x192c01b817d0382 0x44c3238277032a 0x1fc005807b002a))) (q (q (w 0x69c0e0403780f6 0xde03d803700ff 0x326347807902d5 0xdc4bc806d11e5) (w 0x541b4894081d7 0xdc449807b01d6 0x1ea01bc07b00fe 0x46a01bc03700c2)) (q (w 0x23cc005407b921e 0xda005c03706e2 0x1ee03d807f86da 0x274421e8fd70339) (w 0x10fc01b802901b6 0x6cc0fa864b02f2 0x2a434640db831a 0x148411281931a86)))))) (q (q (q (q (q (w 0xaac1a5811517b2 0x152c27b819d045a 0x10fc24b8399087a 0x5e40fa864b03c2) (w 0x36c01481b3006e 0x1ec01b800b069a 0x9d40bf400b8032 0x2e03f800a8053)) (q (w 0xdc400581c311d9 0x5aa005c07f006e 0x12cc16f403783a6 0x38fc6a7407b81ba) (w 0x1b0c2be85a50ece 0xfe443e8af701ce 0x5bc052814d017a 0x1224005864b02d6))) (q (q (w 0x19340bc84fd0e26 0x23b40a7812480ff 0x248a03fc07f0e8a 0x22344768f3100de) (w 0xb04037889c814b 0xdc03f80a48153 0x1a3c573892280ff 0x259a03fc37300fe)) (q (w 0x1a9448a8bf30b1a 0x2c01b868f0d6e 0x2a447e407f80fe 0x248c0058e4312ca) (w 0x2fca03fc37300fe 0x248c052c58d0192 0x1fe03f800b1232 0xb04613868f006d)))) (q (q (q (w 0x25544a088f10e46 0xde0058057027a 0xdc00580a500ad 0x2a60338954814b) (w 0x1fe005807f014a 0xac07840a5854e 0x56c48640c98c96 0x29600580a501b7)) (q (w 0x294050c1790141 0x2ac36b407f80fe 0x88401440a597e2 0x33bc16040298366) (w 0x248c47680a50b1a 0x2c03f80291232 0x1de03b809e8053 0xa61b782a70051))) (q (q (w 0x1a3c2c68bc5184d 0x1fe06380a30802 0x296014800b01b5 0x15c0bc807f06f9) (w 0x192c03c83710016 0x292014c0a50052 0x3fa014c0290142 0xa407f407f9886)) (q (w 0x25b4573826e8143 0xa40a180a10d1e 0x2464632888c8143 0xdcc05088ed029e) (w 0x19c48640a18016 0x28600580a1014b 0x2ae632889301f1 0x29e205cc0a10171))))) (q (q (q (q (w 0x28405c80f30016 0xecc1bf40a18052 0x2b9c347844112da 0x2e601489230286) (w 0x2ac4b287811265 0x248c0a7800b0032 0xdcc05c802911da 0x12cc16881ce8033)) (q (w 0x3041638175008a 0x6405240458016 0x135c47840198016 0x7d40a28290814b) (w 0xe62055c1b302f2 0x5e40fa8145034a 0x28400c80ab8156 0x1bba00cc0290c96))) (q (q (w 0x110426e8321012a 0x2c68f89188143 0x2c03381ad0032 0x1ee04a807a8173) (w 0x31e0058bf11231 0xf6405580f306f9 0xa4063864b0016 0x6605c88ed0032)) (q (w 0x13740b280930711 0x7d432581450156 0x1b400c409382f2 0x2c1b780a880db) (w 0x27e200cc01900da 0xc4a036c33f022e 0x6404940a9825e 0x6601480110052)))) (q (q (q (w 0xa600c8369006d 0x9201bc3690031 0xaa409d8bc30736 0x5f40b686c30862) (w 0x249c1a08277032a 0x15c06181031406 0x64005814b11e2 0x2b3c01989da804b)) (q (w 0x1140e981f9003a 0x9413b81950c96 0x40c1608a03124e 0x255447880c31282) (w 0x52c00c803700ae 0x2552012c0290016 0x9401b80571a3e 0x62012c00b0296))) (q (q (w 0x641b6802500c2 0x941b28018804b 0xb8447880c9004b 0xdb40058037004a) (w 0x2e00c83650032 0x64429180bd0795 0x1f5200cc1b500ea 0xf2c0e680df0d6e)) (q (w 0x194c386870909f2 0x9629187030a46 0x74c02f86b700ed 0xce38380e48053) (w 0x1c3c04e805107fd 0x4840e4403780da 0x17c05040458aae 0x14941a2851c80a3))))))) (q (q (q (q (q (q (w 0x18603a809b020e 0xda44468d9911d9 0xdbc036c4b9006a 0x17c01e407786e6) (w 0x1fa01ec55700ea 0x3464376407f80ee 0x17ac2d281fd062a 0x16ea049c4410bda)) (q (w 0x1c240d5853b0066 0x17411a800900d2 0x8242a685530342 0x1f1c1a9400980ee) (w 0x7c418840339bda 0x83405980850be6 0xd402980ff0212 0x1dc26e80510412))) (q (q (w 0x1fc0058009055e 0x1e4c0c140098972 0x19414640098012 0x29c16b80730ba2) (w 0x2540ae81d305be 0x14600583250012 0x14e0e9808d00f5 0x28a02ec0090642)) (q (w 0x98a034c09d048e 0x14402e407381aa 0x223c06882b680a3 0x36bc03e806f02ee) (w 0xa9c1b9806c80bb 0x223c037893c80db 0x1241db805080ef 0x1c4271808d06e6)))) (q (q (q (w 0x2fc0c940498882 0x126036804880a3 0x20203dc0090a0d 0xc0413e82d9001e) (w 0x13414683690ba2 0x100426584e308b6 0x1c40e986e7009e 0x254220808d02ba)) (q (w 0x3e32d800b0642 0x2c024806d00f6 0x24007898c809b 0xa5a007c00b0022) (w 0x1d9c3b485650376 0x129c34786e70d86 0x1c8c3a78ae71b82 0x225c4ac83fc80f7))) (q (q (w 0xfc4788809280fb 0x1f432d807b07e6 0x2c39184410012 0x347c48c806d0a8e) (w 0xda403680111246 0xe2c01a808d064a 0xc9403d4035809a 0xd44b489bd011a)) (q (w 0x13403684410022 0x774671403586e6 0x194109828e80f7 0x9ec00580a703b2) (w 0x74c1b486e709c6 0x24046815d00e2 0xc8404a806d0882 0xd42938049001e))))) (q (q (q (q (w 0x1be41a9400f80da 0x223448980fb09aa 0xb0424240498016 0x1d9c2d9890f0092) (w 0x1a3c34e86e70d86 0x23b45738bbd1b82 0x248c22080090e46 0x44046832506d2)) (q (w 0x3ec019404980da 0x3c024803480cb 0x24489400f86e6 0xcbc11d88aa806b) (w 0x10cc1a983590df2 0x243c48d8caf01f6 0x126005865b111a 0x2fc402482b31231))) (q (q (w 0x240c280350072 0x1b4007804d0716 0xcca004c3690016 0x248a007c6f9103e) (w 0x1b400480358022 0x2a004c37306d2 0xdbc00440399af2 0x23dc00a89448013)) (q (w 0x241ba40498012 0x241c00a8954809b 0xac0b8406d8012 0x2c2015c1a711e2) (w 0x70c036407d863a 0x139404b828e80ff 0x55c05681d90dce 0x1c40ae81d3063a)))) (q (q (q (w 0x206005808d012a 0x244a0806f11e1 0x54479813880df 0x30c158808100de) (w 0x2862042c0090e8e 0x28ec1548f390b6e 0x29c05183f90bf6 0x74c18e80690802)) (q (w 0x61404a815d0122 0x23404580490cb6 0x64a048c0090016 0x29fc2de8af90002) (w 0x1cb42a3867d1476 0x22c0c2871f09ee 0xc7a049c00b0012 0xaa42198fab00ca))) (q (q (w 0x2ef46e0869d0126 0x14144a088f115ce 0x12432d8091011a 0x196004800b0116) (w 0x16f4511800100a1 0x1cb42a38a3b14fe 0x22c0c2871f09ee 0x88a049c00b011a)) (q (w 0x10cc00b830b180a 0x1d3434e80930552 0x5471688f31b82 0x1414026809100ca) (w 0x22c024865b0e46 0x2400580c3010a 0x5c015806c802f 0x57a024c0090186)))))) (q (q (q (q (q (w 0x217c07680cd0c8a 0x59c04f80bd151a 0xc2418583a5053e 0x323c51480d911de) (w 0x1c7c27b8271037a 0x7b40d38527023e 0x30c00a81c5003e 0x1b0c0a340658012)) (q (w 0xf94183830b0f4a 0x17844af84cb1e46 0x71403282a90b5a 0x7b4043804d011a) (w 0x44024801511e6 0x24061801700da 0x1fc037807c802f 0xb5c14e801c8093))) (q (q (w 0x10c0e9831d0182 0x280c4938009012a 0x1240218d1f0582 0x52c05289410206) (w 0x24061801700ae 0x5c004811c802f 0x13603c835e8093 0x12468b801f0256)) (q (w 0x19600480c3002e 0x1944aa81a7032d 0x34c1af407d8012 0x1e42b0818700ff) (w 0x19403e8009003e 0x19600480170186 0x2b9c347813700fd 0x1e402480c3003e)))) (q (q (q (w 0x15840048017011a 0x1260328011002e 0xd7a01bc0370131 0x52c08e40658152) (w 0x5e00480170092 0x4b40bd808f0af9 0xcd4383870d0002 0x1a405180a7024e)) (q (w 0x74c0ae815702c6 0x2404a8017011a 0x100456d88f08093 0x15c046815d006e) (w 0xde00488910092 0x8ac1b58279058d 0x51404a805f09ba 0x249c55e88f08093))) (q (q (w 0x1f60048b8f1b32 0x51415982c50dcd 0x17ec1ce895500fa 0x28c0c2894510ca) (w 0x5c0ab80a700d2 0x23401b80951122 0x2c18e815d03a6 0x166c021407d8012)) (q (w 0x15c07e8a510a26 0x22440ae840100fa 0x1ba01bc009006e 0x2552037c009023a) (w 0x2244004806f004e 0x9e0048017006e 0x240868c9f013d 0x2c0400e83da80df))))) (q (q (q (q (w 0x132c377807d862e 0x514037840108a6 0xacc4a684330cb6 0x2c0458945030a) (w 0x2bc291406f8012 0x4d40de8713066a 0x35c1da81b109f2 0x67c046806f0166)) (q (w 0x9c4868009002e 0x3c493406f8012 0x2c07d8e7506a6 0x243403786ab0012) (w 0x6144a282b3129a 0x5c01381450116 0x3e00580091122 0x25ea037c14500f9))) (q (q (w 0x85c0478295003a 0x13c37680d7076a 0x51426e806f0dde 0x2ec2037c009002e) (w 0x1bc312830d155e 0x51402b889111e2 0x1f60058009002e 0x28c09b870f00c9)) (q (w 0x662032c00900f2 0x51410b86df003a 0xea4486407f802e 0x2cc1da81b100fe) (w 0x1bc312830d00ca 0x15c046807d01d2 0x2c00b8027001e 0x67c53240658012)))) (q (q (q (w 0x6fc5e8890d0656 0x2c0413c80cb0be6 0x137400b814500ae 0x1732037c00911e2) (w 0x23c403786ef0d1e 0x166c00b81451122 0x2426e805f00ae 0x2c04065829a80df)) (q (w 0x17c0a2822b0216 0x6c40478c4f0012 0x3a403c80c5076a 0x15c07e801700de) (w 0x117a037c0091122 0x75431e864105e2 0x4cc0b0815f088e 0x139c37b84790a8a))) (q (q (w 0x12c287869d0d2a 0x6842a9807b0a26 0x196c5a8856f1782 0x166c0378625030a) (w 0x9c021806501fa 0x5c01b800f00ae 0x2400588911282 0x49c0a8812c801f)) (q (w 0x55c0a48069014e 0x5c04681d302ba 0x4b2013c095001e 0x7640538127008e) (w 0x74c0ae815700d2 0x9c04a8017011a 0xde03688a6804f 0x10e004809106e9)))))))) (q (q (q (q (q (q (w 0x286c038404b804e 0x3eac242406582ba 0x278c5388677094e 0x9fa036c00b0866) (w 0x9400e80a712c6 0x1b444783e90042 0x222c44b889f0106 0x614159804b1126)) (q (w 0x71401b802700c2 0x2c282800f002e 0x140ab8896803b 0x3c68b88931116) (w 0x17c04f4021803a 0x9e00b838c804b 0xda012c0750049 0x860108037804e))) (q (q (w 0x10cc03240438086 0x225c009865b113e 0x8400b808b028a 0x240058043003a) (w 0x40d182a8803b 0x3540668223024e 0x1f2c0878055151a 0x8c07680190f62)) (q (w 0x140c0dd8591074e 0xf4c4028dc1035e 0xc2418588ef0312 0x23b41f283af033e) (w 0x7c0f689ff11e6 0x3c2828017002a 0x860058009003a 0x660da80470031)))) (q (q (q (w 0x3544b1812d02cd 0x6840c681b70a46 0x6dc02384f7002e 0x13dc00b81a1031a) (w 0x280c11d805c8047 0x10e3a3807713e6 0x33c0c9819f0059 0x157c039809d017e)) (q (w 0x23400c80430046 0x224c00e888b002e 0xf7200cc00f0042 0x178c54487250616) (w 0x145c68daf07ca 0x165468b88931116 0x3c00e801903ce 0x1a740dc4005806e))) (q (q (w 0x1d3c3a986f30e4e 0x196c47f8433063e 0x37040c288f70566 0x141400b88f30116) (w 0x66005801d000a 0x2ecc1a88f41173d 0x10cc6e0831f1596 0x225c159865b113e)) (q (w 0x54449808b030a 0x141400780170032 0x660058005003a 0x3c20480150081) (w 0x169401c4021800a 0xa4c14d84330d86 0xe6c32d88ff0776 0x2d2c47b8013009e))))) (q (q (q (q (w 0x67c046808b028a 0x5451488ed060e 0x640078005002e 0x16004800b0042) (w 0x2ecc3a981050fa5 0x2a4a00acded0e9e 0x16740198419020a 0x37b469f8dc1002a)) (q (w 0x6400288931116 0x122002c01d0042 0xc740294015802e 0x15c05285f7002a) (w 0x14170813d007e 0x10245f88009001e 0xfc170813d014a 0x24007800500ae))) (q (q (w 0x3c00f804d000b 0x1200ac0050256 0x7600a8019881a 0x740028d170ac1) (w 0x7e00b838d001e 0x27dc447839b0175 0x740078017171e 0x7c00281c5114e)) (q (w 0x1e455c80248043 0x12f2011c005003a 0xc2418584cd132e 0xf942f189f70e4a) (w 0x8c44b8b8d1b5e 0x7c44981e70b2a 0x76007801d0042 0x7c00e8027114d)))) (q (q (q (w 0x7e07b8004803b 0x1d3437884d51235 0xa0408586c30d1e 0xeec1da808f0536) (w 0xd9404680e9009e 0xf94183800500f2 0x4c00f8b4b0736 0x77c0458017028a)) (q (w 0x2c00e8015001e 0xd9401a400f8012 0x64007801d000a 0x3c0778004801f) (w 0x3e0a980058012 0x4e00486cb0009 0x383c1a78f310271 0x1d1c15880130102))) (q (q (w 0x5a200ac009000a 0x249c1a787290ada 0x63c4a2894101c2 0x58c0e58c610ac6) (w 0x2400581d3011a 0x15b44c84017800a 0x1c944b780e316b2 0x2e3c5c68753124e)) (q (w 0x1c3c2b180170b2a 0x29c0518c6110ca 0x74c0e5816300d2 0x2344a0809502ba) (w 0x2c0c789450cb6 0xa8200bc0050012 0xfe409381fb0356 0x4c409f8a610a42)))))) (q (q (w 0x2540d084f70a96 0x2c002803d030a 0x7652780048033 0x7e002803d1439) (w 0x17ec2658ad509a9 0x74c20080a308a6 0x254046831d02ba 0x7c00584330cb6)) (w 0x6600a8019003a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15234908292),(2,152),(4,193),(5,102),(7,25),(8,2072672),(9,64),(10,117106512207969),(11,7858880497679304491052),(12,959348092879773740),(13,128657491853475),(14,1753174),(20,13758963756),(21,139101107290176),(23,139105000063029),(24,4630945797),(34,117111478493212),(40,1044959372995371171),(44,1736788),(51,14228119617),(53,584362711161498060632718368812),(56,17181573164),(68,1076488965278654567),(70,233),(74,1941548),(81,129757943185572),(90,1459212463857246212),(94,1351813),(95,1351843),(128,68725986926637),(136,129204428759084),(144,117108257234972),(147,128657491927237),(152,972894631594500229),(159,9076770979995400216723),(162,17248010336),(172,3505165127722461397008),(173,116560312934465),(174,1605676),(185,9298023803240625905728),(194,13423403111),(201,1044959372995371172),(205,954878033189175392),(208,16577650814),(211,2072827),(225,2072629),(233,1351724),(235,1044931882318585992),(236,1925284),(327,1076488965479981159),(350,2109625644049242632909679321350148),(352,562996687095111725),(364,8707655929794820931628),(398,1450028),(485,117112149655684),(508,108312768168068),(527,119311307055200),(532,954875284611965060),(601,116561655931021),(624,986405426651365472),(829,12080848948),(869,12886155328),(984,3252489),(1000,14610384314612012646466),(1030,3252549),(1275,53330676531229),(1289,563003286043754525),(1294,13423026248),(1328,120411020501140),(1348,68726725287965),(1370,29139474128901),(1450,53330676416541),(1471,16912687228),(1478,68727664812061),(1514,79792941346134117385961476),(1688,1022435876964696212),(1760,8389484589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2479771 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x2dc17381591425 0x79c4fb83e50bc6 0x1441fc401f8b2a 0x4fc53085210002) (w 0x68427b854b0262 0x2c0028045030a 0x8e50e80048043 0x115c5ea823b1569)) (q (w 0xc405a4025801e 0x9640687b1004a 0x1c1f883f70579 0x10cc01287d10006) (w 0x8c32d8101003a 0x141433d808d0042 0x3c0058dc1008a 0xe00c8015000a))) (q (q (w 0x2a22003c67b0009 0x2d5437a83510576 0xc003800f971a 0x5a001c0130032) (w 0x3c3654017803e 0x48400a8017000e 0xe00480050006 0xc007c3710009)) (q (w 0x19ea001c00516fe 0x3c00180050386 0x64c0938d308007 0xc270841f03b2) (w 0x147a00ac08d000a 0x5405f80bd0796 0x560028003083e 0xd6434782330145)))) (q (q (q (w 0x3b41a986f50e9a 0x5408a81230002 0x145bf8005011a 0x3c0018011000e) (w 0x5ca001c0590003 0xc004800102b6 0xec035828c800f 0x1400581d300b6)) (q (w 0xa3c03181d6802b 0x1424484950852 0x22200bc0010016 0x12cc21482d90916) (w 0x6a005c0010016 0x5c00580290222 0x66c03886e9028a 0x574003801507f2))) (q (q (w 0x25404681d3063a 0xbc47840078002 0x1c0d3801102b6 0x1e0008009012a) (w 0x1c005c36d0009 0x243c1608002800f 0x1c001c8ed1246 0xaa002c00506da)) (q (w 0x14003c01102b6 0x19a002c0010012 0x66c03840118002 0x440a2800102ba) (w 0x4c0ad8005001a 0x1c00580030002 0x780010012 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h110 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,(R u1 Z6 1),(R u1 Z6 1)⟩,Z796,Z1712,(R u57 Z2497 57)⟩,⟨⟨(R Z295 u69 69),Z3930,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u92 (R u84 Z1001 84) 92),(R u37 Z1885 37),(R Z2722 u181 181)⟩,⟨⟨Z455,Z4027,Z455,Z455⟩,(R u71 Z1174 71),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨Z644,Z4103,Z644,Z644⟩,(R (R Z1472 u30 30) u157 157),Z2332,Z3262⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z825 1),Z1755,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z331 71),Z3953,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1056,(R u37 Z1909 37),(R u120 Z2780 120)⟩,⟨⟨Z479,(R Z4045 u27 27),Z479,Z479⟩,(R u120 Z1223 120),(R Z2167 u122 122),Z3105⟩,⟨⟨(R Z699 u94 94),Z4122,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1557,Z2353,Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,(R u65 Z71 65),(R u65 Z71 65)⟩,Z884,Z1817,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z365 71),Z3972,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1098 u30 30) u150 150),(R u37 (R u7 Z1974 7) 37),Z2804⟩,⟨⟨Z526,Z4065,Z526,Z526⟩,(R u121 Z1274 121),Z2220,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z739 71),Z4147,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1590,Z2412,Z3385⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3896,(R u84 Z186 84),(R u84 Z186 84)⟩,Z908,Z1849,Z2676⟩,⟨⟨(R u65 Z421 65),Z4009,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1129,(R u120 Z2056 120),(R u120 Z2902 120)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4083,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u92 Z1374 92),(R Z2275 u124 124),Z3211⟩,⟨Z771,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3613,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z800,Z1728,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z306 7),Z3941,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u92 (R u84 Z1011 84) 92),(R u101 Z1891 101),(R u101 Z2742 101)⟩,⟨⟨Z459,Z4033,Z459,Z459⟩,Z1184,Z2126,(R u121 Z2940 121)⟩,⟨⟨Z652,Z4108,Z652,Z652⟩,Z1489,Z2339,Z3294⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z843 65),Z1760,Z2573⟩,⟨⟨(R u7 Z337 7),Z3959,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1067,(R u37 Z1915 37),Z2786⟩,⟨⟨Z484,Z4051,Z484,Z484⟩,(R u120 Z1228 120),Z2183,(R u57 Z3112 57)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4130,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1569,Z2385,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3810,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z892 84),Z1825,Z2639⟩,⟨⟨(R u71 Z370 71),Z3978,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1105,(R u101 (R u71 Z2000 71) 101),(R Z2829 u56 56)⟩,⟨⟨Z538,Z4069,Z538,Z538⟩,(R u121 Z1280 121),Z2251,Z3166⟩,⟨⟨(R u71 Z746 71),Z4153,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1595,Z2420,Z3412⟩⟩,⟨⟨⟨Z264,(R Z3906 u27 27),Z264,Z264⟩,(R (R (R Z938 u3 3) u20 20) u27 27),Z1865,(R u84 Z2683 84)⟩,⟨⟨(R u65 Z431 65),Z4015,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1139 7),(R u57 Z2067 57),(R u120 Z2908 120)⟩,⟨⟨(R u92 Z580 92),Z4087,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u92 (R u84 Z1425 84) 92),(R u37 Z2284 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z775,(R u92 Z1639 92),Z2471,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,Z807,Z1735,(R u121 Z2529 121)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3945,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1028,(R u101 Z1898 101),Z2758⟩,⟨⟨Z467,(R Z4037 u27 27),Z467,Z467⟩,(R u84 Z1209 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R Z674 u142 142),Z4114,(R Z674 u142 142),(R Z674 u142 142)⟩,(R Z1495 u94 94),Z2343,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R u1 Z45 1),(R u1 Z45 1)⟩,Z859,Z1765,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3964,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,(R u101 Z1937 101),(R u120 Z2792 120)⟩,⟨⟨Z490,Z4055,Z490,Z490⟩,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z714 7),Z4134,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1581,Z2392,Z3353⟩⟩,⟨⟨⟨Z159,Z3820,Z159,Z159⟩,Z899,Z1837,Z2644⟩,⟨⟨(R u1 Z392 1),Z4001,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1118,(R Z2034 u56 56),(R u120 Z2837 120)⟩,⟨⟨Z544,Z4073,Z544,Z544⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2258,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z754,Z4161,Z754,Z754⟩,Z1603,Z2432,Z3427⟩⟩,⟨⟨⟨Z285,Z3914,Z285,Z285⟩,(R u84 Z947 84),Z1870,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z443,Z4019,Z443,Z443⟩,(R u7 Z1148 7),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨(R Z625 u5 5),Z4091,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u92 (R u84 Z1434 84) 92),(R u37 Z2291 37),Z3245⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),(R Z2483 u110 110),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z814 1),Z1751,Z2554⟩,⟨⟨(R u71 Z322 71),Z3949,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1049 u5 5),Z1905,Z2771⟩,⟨⟨Z473,(R Z4041 u27 27),Z473,Z473⟩,(R u120 Z1217 120),Z2152,(R u121 Z3038 121)⟩,⟨⟨Z679,Z4118,Z679,Z679⟩,Z1499,Z2347,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,(R u65 Z66 65),(R u65 Z66 65)⟩,Z873,(R Z1791 u3 3),(R Z2593 u122 122)⟩,⟨⟨(R Z360 u136 136),Z3968,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1088,Z1958,Z2796⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4059,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R u121 Z1265 121),Z2214,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z723 7),Z4141,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1585,Z2406,Z3375⟩⟩,⟨⟨⟨Z180,Z3825,Z180,Z180⟩,(R u84 Z904 84),(R (R Z1843 u44 44) u164 164),Z2650⟩,⟨⟨(R u1 Z401 1),Z4005,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1125,(R u120 Z2051 120),Z2850⟩,⟨⟨Z551,Z4079,Z551,Z551⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2267,(R (R Z3206 u94 94) u122 122)⟩,⟨Z764,Z1614,Z2450,Z3446⟩⟩,⟨⟨⟨Z290,Z3922,Z290,Z290⟩,Z958,(R u37 Z1879 37),(R u37 Z2710 37)⟩,⟨⟨Z450,Z4023,Z450,Z450⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z631,Z4099,Z631,Z631⟩,(R (R Z1468 u30 30) u157 157),(R u101 Z2320 101),Z3258⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),(R Z2487 u110 110),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R u1 Z7 1),(R u1 Z7 1)⟩,Z797,Z1724,(R u57 Z2499 57)⟩,⟨⟨(R Z296 u69 69),Z3936,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1002 84),(R u37 (R Z1888 u5 5) 37),(R u101 Z2729 101)⟩,⟨⟨Z456,Z4028,Z456,Z456⟩,(R u71 Z1175 71),Z2112,(R u121 Z2937 121)⟩,⟨⟨(R Z646 u69 69),Z4104,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1473 u157 157),Z2333,Z3263⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z828 1),Z1756,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3954,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1058,(R u37 Z1910 37),(R u120 Z2781 120)⟩,⟨⟨Z481,(R Z4048 u27 27),Z481,Z481⟩,(R u120 Z1224 120),(R (R Z2168 u110 110) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R Z700 u110 110),Z4123,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1562,Z2354,Z3323⟩⟩,⟨⟨⟨Z87,Z3754,Z87,Z87⟩,(R Z885 u20 20),Z1818,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z367 71),Z3973,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1100 u30 30) u150 150),(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨Z529,Z4066,Z529,Z529⟩,(R u121 Z1276 121),Z2221,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z740 71),Z4148,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1591,Z2414,Z3386⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3898,(R u84 Z187 84),(R u84 Z187 84)⟩,Z909,Z1851,(R u84 Z2677 84)⟩,⟨⟨(R u65 Z422 65),Z4010,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1132 7),(R u120 Z2057 120),(R u120 Z2903 120)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4084,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1393,Z2276,Z3226⟩,⟨Z772,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,Z802,Z1729,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z314 7),Z3942,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u92 (R u84 Z1016 84) 92),(R u101 Z1892 101),(R u101 Z2745 101)⟩,⟨⟨Z460,(R Z4034 u27 27),Z460,Z460⟩,Z1196,Z2135,(R u121 Z2941 121)⟩,⟨⟨Z653,Z4109,Z653,Z653⟩,Z1490,Z2340,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z849 65),Z1761,Z2577⟩,⟨⟨(R u7 Z338 7),Z3961,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1070 u69 69),(R u101 Z1932 101),Z2788⟩,⟨⟨Z485,Z4052,Z485,Z485⟩,Z1235,Z2188,(R u57 Z3116 57)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4131,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R Z1574 u27 27),Z2386,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3813,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z894 84),Z1828,Z2641⟩,⟨⟨Z386,Z3979,Z386,Z386⟩,Z1108,Z2011,(R Z2830 u56 56)⟩,⟨⟨Z540,Z4070,Z540,Z540⟩,Z1282,Z2253,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z748 71),Z4156,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1597,Z2424,Z3415⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3908,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z942 u3 3) u20 20) u27 27),Z1867,(R u120 Z2685 120)⟩,⟨⟨Z436,Z4016,Z436,Z436⟩,(R u7 Z1143 7),(R u57 Z2070 57),(R u120 Z2909 120)⟩,⟨⟨(R u92 Z591 92),Z4088,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 Z1426 92),(R u37 Z2285 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z776,(R u92 Z1651 92),Z2479,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,Z1737,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z319 71),Z3946,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1030,(R u101 Z1899 101),Z2760⟩,⟨⟨Z469,(R Z4038 u27 27),Z469,Z469⟩,Z1210,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4115,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R Z1496 u94 94),Z2344,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R u65 Z62 65),(R u65 Z62 65)⟩,Z864,Z1773,Z2590⟩,⟨⟨(R u7 Z342 7),Z3965,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1077,(R u101 Z1938 101),(R u120 Z2793 120)⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,(R u57 Z1253 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z716 7),Z4135,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1582,Z2394,Z3357⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3821,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z901 84),(R (R Z1839 u44 44) u164 164),Z2645⟩,⟨⟨(R u1 Z395 1),Z4002,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1121,(R Z2035 u56 56),(R u120 Z2839 120)⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2260,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z758,Z4167,Z758,Z758⟩,Z1604,Z2433,Z3430⟩⟩,⟨⟨⟨Z287,Z3916,Z287,Z287⟩,(R u84 Z948 84),(R u37 Z1873 37),Z2700⟩,⟨⟨Z444,Z4020,Z444,Z444⟩,(R u7 Z1149 7),(R u57 Z2083 57),(R u57 Z2924 57)⟩,⟨⟨Z626,Z4092,Z626,Z626⟩,(R u92 (R u84 Z1437 84) 92),(R u101 Z2313 101),Z3251⟩,⟨Z782,(R u37 (R u1 Z1672 1) 37),(R Z2484 u110 110),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z817 1),Z1752,Z2557⟩,⟨⟨(R u71 Z327 71),Z3950,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1050,(R u37 Z1906 37),Z2772⟩,⟨⟨Z476,(R Z4042 u27 27),Z476,Z476⟩,(R u84 Z1220 84),Z2158,(R u121 Z3039 121)⟩,⟨⟨Z680,Z4119,Z680,Z680⟩,Z1553,Z2348,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,Z881,Z1799,Z2594⟩,⟨⟨(R u71 Z361 71),Z3969,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1089,(R u37 (R u7 Z1962 7) 37),Z2797⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4060,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,(R u121 Z1268 121),Z2217,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z725 7),Z4142,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1586,Z2408,Z3380⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3854,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z905 84),(R (R Z1844 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨(R u1 Z402 1),Z4006,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1126 u94 94),(R u120 Z2053 120),Z2858⟩,⟨⟨Z557,Z4080,Z557,Z557⟩,(R u92 Z1317 92),(R Z2272 u124 124),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z768,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩⟩,⟨⟨⟨Z291,Z3924,Z291,Z291⟩,Z961,(R u37 Z1880 37),(R u37 Z2712 37)⟩,⟨⟨Z452,Z4024,Z452,Z452⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨Z632,Z4100,Z632,Z632⟩,(R (R Z1469 u30 30) u157 157),(R u101 Z2322 101),Z3259⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),Z2488,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R u1 Z15 1),(R u1 Z15 1)⟩,Z798,Z1726,(R u57 Z2503 57)⟩,⟨⟨(R Z298 u69 69),Z3938,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 (R u84 Z1004 84) 92),(R u101 Z1889 101),(R u101 Z2736 101)⟩,⟨⟨Z457,Z4029,Z457,Z457⟩,Z1177,Z2117,(R u121 Z2938 121)⟩,⟨⟨(R Z647 u69 69),Z4105,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1485,Z2335,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z833 u145 145),Z1757,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,Z1060,(R u37 Z1911 37),(R u120 Z2783 120)⟩,⟨⟨Z482,(R Z4049 u27 27),Z482,Z482⟩,(R u120 (R u84 Z1226 84) 120),(R (R Z2169 u110 110) u122 122),(R u57 Z3110 57)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4128,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1563,Z2382,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z887 u20 20),Z1819,Z2632⟩,⟨⟨(R u71 Z368 71),Z3974,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1101 u30 30) u150 150),(R u101 (R u71 Z1997 71) 101),Z2817⟩,⟨⟨Z531,Z4067,Z531,Z531⟩,(R u121 Z1277 121),Z2222,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z742 71),Z4151,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1592,Z2415,Z3388⟩⟩,⟨⟨⟨Z189,Z3902,Z189,Z189⟩,Z910,Z1855,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z424 65),Z4011,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),Z2059,(R u120 Z2906 120)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4085,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1422 84) 92),(R u37 Z2278 37),Z3231⟩,⟨Z773,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2468,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,Z804,Z1732,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z315 7),(R Z3943 u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1019 84),(R u101 Z1895 101),Z2748⟩,⟨⟨Z462,(R Z4035 u27 27),Z462,Z462⟩,(R (R Z1205 u20 20) u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨⟨Z665,Z4112,Z665,Z665⟩,Z1493,Z2341,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z851 65),Z1762,Z2586⟩,⟨⟨(R u7 Z339 7),Z3962,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1072 u69 69),(R u101 Z1934 101),(R u120 Z2790 120)⟩,⟨⟨Z486,Z4053,Z486,Z486⟩,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z707 7),Z4132,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1579 u27 27),Z2388,Z3351⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,Z895,Z1831,Z2642⟩,⟨⟨Z387,Z3999,Z387,Z387⟩,Z1109,Z2022,(R u120 Z2833 120)⟩,⟨⟨Z541,Z4071,Z541,Z541⟩,Z1288,Z2254,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z749 71),Z4157,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1598,Z2427,Z3424⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3910,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z944 84),Z1868,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z440,(R Z4017 u27 27),Z440,Z440⟩,(R u7 Z1145 7),(R u57 Z2074 57),(R u120 Z2910 120)⟩,⟨⟨Z599,Z4089,Z599,Z599⟩,(R u92 (R u84 Z1428 84) 92),(R u37 Z2287 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z777,(R Z1656 u94 94),Z2480,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R u65 Z26 65),(R u65 Z26 65)⟩,Z810,Z1749,Z2541⟩,⟨⟨(R u71 Z320 71),Z3947,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,(R u101 Z1901 101),Z2762⟩,⟨⟨Z470,(R Z4039 u27 27),Z470,Z470⟩,(R u84 Z1213 84),Z2145,(R u121 Z3036 121)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4116,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R Z1497 u94 94),Z2345,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R u65 Z63 65),(R u65 Z63 65)⟩,Z869,(R Z1787 u3 3),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z343 7),Z3966,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1080,(R u101 Z1941 101),(R u120 Z2794 120)⟩,⟨⟨Z497,Z4057,Z497,Z497⟩,(R u57 Z1254 57),Z2201,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z719 7),Z4138,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1583,Z2401,Z3359⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3823,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z902 84),(R (R Z1840 u44 44) u164 164),Z2647⟩,⟨⟨(R u1 Z396 1),Z4003,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1123 u94 94),(R u120 Z2049 120),(R u120 Z2841 120)⟩,⟨⟨Z547,Z4077,Z547,Z547⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2262,Z3186⟩,⟨Z759,Z1605,Z2435,Z3443⟩⟩,⟨⟨⟨Z288,Z3919,Z288,Z288⟩,(R u84 Z950 84),(R u37 Z1874 37),(R u37 Z2703 37)⟩,⟨⟨Z446,Z4021,Z446,Z446⟩,(R u71 Z1163 71),Z2086,(R u57 Z2925 57)⟩,⟨⟨Z628,Z4093,Z628,Z628⟩,(R (R u92 Z1443 92) u124 124),(R u101 Z2316 101),Z3252⟩,⟨Z785,(R u37 (R u1 Z1677 1) 37),(R Z2485 u110 110),Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z821 1),Z1753,Z2560⟩,⟨⟨(R u71 Z328 71),Z3951,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1051,(R u37 Z1907 37),Z2773⟩,⟨⟨Z477,(R Z4043 u27 27),Z477,Z477⟩,(R u120 (R u84 Z1221 84) 120),(R (R Z2164 u110 110) u122 122),(R u121 Z3040 121)⟩,⟨⟨Z683,Z4120,Z683,Z683⟩,Z1555,Z2349,Z3319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3749,(R u65 Z69 65),(R u65 Z69 65)⟩,Z882,Z1813,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z362 71),Z3970,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1095,(R u37 (R u7 Z1971 7) 37),Z2798⟩,⟨⟨Z520,Z4063,Z520,Z520⟩,(R u121 Z1270 121),Z2218,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z733 71),Z4145,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1588,Z2409,Z3382⟩⟩,⟨⟨⟨Z182,Z3866,Z182,Z182⟩,(R u84 Z906 84),Z1845,(R u60 Z2661 60)⟩,⟨⟨(R u65 Z415 65),Z4007,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1127 u94 94),(R u120 Z2054 120),(R u120 Z2887 120)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4081,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u92 Z1328 92),(R Z2273 u124 124),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z769,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨Z292,Z3926,Z292,Z292⟩,Z969,(R u37 Z1882 37),(R u37 Z2714 37)⟩,⟨⟨Z453,Z4025,Z453,Z453⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z635,Z4101,Z635,Z635⟩,(R (R Z1470 u30 30) u157 157),(R Z2325 u110 110),Z3260⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),(R u57 Z2490 57),Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3612,(R u1 Z17 1),(R u1 Z17 1)⟩,Z799,Z1727,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z304 7),Z3939,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 (R u84 Z1005 84) 92),(R u101 Z1890 101),(R u101 Z2740 101)⟩,⟨⟨Z458,Z4032,Z458,Z458⟩,Z1182,Z2124,(R u121 Z2939 121)⟩,⟨⟨(R Z651 u69 69),Z4106,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1487,Z2336,Z3293⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z840 65),Z1758,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z336 7),Z3958,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1064,(R u37 Z1913 37),Z2784⟩,⟨⟨Z483,Z4050,Z483,Z483⟩,(R u120 (R u84 Z1227 84) 120),Z2170,(R u57 Z3111 57)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4129,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1568,Z2383,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z891 84),Z1822,Z2637⟩,⟨⟨(R u71 Z369 71),Z3975,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1102 u30 30) u150 150),(R u101 (R u71 Z1999 71) 101),Z2824⟩,⟨⟨Z535,Z4068,Z535,Z535⟩,(R u121 Z1279 121),Z2250,Z3158⟩,⟨⟨(R u71 Z745 71),Z4152,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1594,Z2418,Z3390⟩⟩,⟨⟨⟨Z261,Z3904,Z261,Z261⟩,Z917,Z1858,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u65 Z430 65),Z4012,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1137 7),Z2064,(R u120 Z2907 120)⟩,⟨⟨Z573,Z4086,Z573,Z573⟩,(R u92 Z1423 92),(R u37 Z2281 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z774,(R u92 Z1638 92),Z2470,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,Z805,Z1734,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z316 7),Z3944,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,(R u101 Z1896 101),Z2753⟩,⟨⟨Z465,(R Z4036 u27 27),Z465,Z465⟩,(R Z1206 u56 56),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4113,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R Z1494 u94 94),Z2342,Z3300⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z856 65),Z1763,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z340 7),(R Z3963 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),(R u101 Z1935 101),(R u120 Z2791 120)⟩,⟨⟨Z487,Z4054,Z487,Z487⟩,(R u57 Z1244 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z713 7),Z4133,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1580,Z2389,Z3352⟩⟩,⟨⟨⟨Z156,Z3818,Z156,Z156⟩,Z897,Z1834,Z2643⟩,⟨⟨(R u1 Z389 1),(R Z4000 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1112,Z2029,(R u120 Z2834 120)⟩,⟨⟨Z543,Z4072,Z543,Z543⟩,Z1296,Z2256,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z751 71),Z4160,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1600,Z2430,Z3425⟩⟩,⟨⟨⟨Z284,Z3913,Z284,Z284⟩,(R u84 Z945 84),Z1869,(R u84 Z2689 84)⟩,⟨⟨Z441,Z4018,Z441,Z441⟩,(R u7 Z1146 7),(R u57 Z2076 57),(R u120 Z2911 120)⟩,⟨⟨(R Z621 u5 5),Z4090,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 (R u84 Z1431 84) 92),(R u37 Z2290 37),Z3239⟩,⟨Z778,Z1659,(R Z2482 u110 110),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,Z811,Z1750,Z2548⟩,⟨⟨(R u71 Z321 71),Z3948,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),Z2770⟩,⟨⟨Z472,(R Z4040 u27 27),Z472,Z472⟩,(R u120 (R u84 Z1215 84) 120),Z2147,(R u121 Z3037 121)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4117,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R Z1498 u94 94),Z2346,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3743,(R u65 Z65 65),(R u65 Z65 65)⟩,Z871,(R Z1788 u3 3),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z344 7),Z3967,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1083,(R Z1957 u110 110),(R u120 Z2795 120)⟩,⟨⟨Z500,Z4058,Z500,Z500⟩,(R Z1256 u27 27),Z2203,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z722 7),Z4139,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1584,Z2404,Z3372⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3824,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z903 84),(R (R Z1842 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u1 Z398 1),Z4004,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1124 u94 94),Z2050,Z2843⟩,⟨⟨Z548,Z4078,Z548,Z548⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2264,(R (R Z3205 u110 110) u122 122)⟩,⟨Z761,Z1606,Z2439,Z3445⟩⟩,⟨⟨⟨Z289,Z3920,Z289,Z289⟩,(R u84 Z952 84),(R u37 Z1875 37),(R u37 Z2706 37)⟩,⟨⟨Z447,Z4022,Z447,Z447⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨Z629,Z4094,Z629,Z629⟩,Z1447,(R u101 Z2317 101),Z3253⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),Z2486,Z3547⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,Z35,Z35⟩,(R u1 Z823 1),Z1754,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z330 71),Z3952,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,(R u37 Z1908 37),(R Z2776 u56 56)⟩,⟨⟨Z478,(R Z4044 u27 27),Z478,Z478⟩,Z1222,(R (R Z2166 u110 110) u122 122),(R u121 Z3041 121)⟩,⟨⟨Z689,Z4121,Z689,Z689⟩,Z1556,Z2351,Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,Z1814,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z364 71),Z3971,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1097 u30 30) u150 150),(R u37 (R u7 Z1973 7) 37),Z2799⟩,⟨⟨Z523,Z4064,Z523,Z523⟩,(R u121 Z1271 121),Z2219,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z736 71),Z4146,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1589,Z2411,Z3384⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3868,(R u84 Z183 84),(R u84 Z183 84)⟩,Z907,Z1846,(R u120 Z2674 120)⟩,⟨⟨(R u65 Z418 65),Z4008,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1128 u94 94),Z2055,(R u120 Z2888 120)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4082,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R Z1339 u94 94) u122 122),(R Z2274 u124 124),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z770,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨Z293,Z3928,Z293,Z293⟩,(R u92 (R u84 Z998 84) 92),(R u37 Z1883 37),(R u37 Z2716 37)⟩,⟨⟨Z454,Z4026,Z454,Z454⟩,(R u71 Z1172 71),(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨Z641,Z4102,Z641,Z641⟩,(R (R Z1471 u30 30) u157 157),Z2330,Z3261⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),(R u57 Z2493 57),Z3560⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
