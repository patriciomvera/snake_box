import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (lf 11068532859376786292748) (lf 1531274456545656852) (lf 132507192090855)) (node (node (lf 14027202705) (lf 17046683655) (lf 14027202705) (lf 14027202705)) (lf 1540244) (lf 16846135515) (lf 17114833147)) (node (node (lf 4228128799) (lf 13893107776) (lf 4228128799) (lf 4228128799)) (lf 1441187619047669792) (lf 123710025212121) (lf 141303419248833)) (node (node (lf 1417381) (lf 125359358771296) (lf 1417381) (lf 1417381)) (lf 1794253) (lf 128108608659657) (lf 3457321))) (node (node (node (lf 22541666230281) (lf 3359079) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 47834326425623) (lf 141303419363561)) (node (node (lf 47830433718291) (lf 138548666662936) (lf 47830433718291) (lf 47830433718291)) (lf 11585104751532957909018) (lf 68725987057749) (lf 141304224768189)) (node (node (lf 14966579351) (lf 15435874371) (lf 14966579351) (lf 14966579351)) (lf 811075) (lf 9445746397715736690848) (lf 3449251)) (node (node (lf 31339370061863) (lf 16913399932) (lf 31339370061863) (lf 31339370061863)) (lf 100344827939109294114897932) (lf 136904835670185) (lf 3359035))) (node (node (node (lf 3020038157) (lf 3252619) (lf 3020038157) (lf 3020038157)) (lf 16040583343) (lf 123709622509781) (lf 1007735)) (node (node (lf 10330320810210796666888) (lf 138549740404776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16980091053) (lf 1008927827197329612) (lf 14093884496544902398014)) (node (node (lf 53328528744465) (lf 14228774996) (lf 53328528744465) (lf 53328528744465)) (lf 15369674949) (lf 1603336999258325028) (lf 3326223)) (node (lf 792726454291169416) (lf 1827023) (lf 9224444023324234498218) (lf 3408201))) (node (node (node (lf 113261375897744) (lf 3506559) (lf 113261375897744) (lf 113261375897744)) (lf 132503030833321) (lf 136904298930377) (lf 8523800663)) (node (node (lf 3959676955) (lf 12482797626) (lf 3959676955) (lf 3959676955)) (lf 12953575599) (lf 140202833862875) (lf 141304359002305)) (node (node (lf 2885984291) (lf 17047347326) (lf 2885984291) (lf 2885984291)) (lf 1477224663142137864) (lf 13208400242012121219110) (lf 3277083)) (node (lf 10994736881380318601250) (lf 1728595) (lf 132507057823917) (lf 3260753)))) (node (node (node (node (lf 1613961) (lf 3375457) (lf 1613961) (lf 1613961)) (lf 130303739125925) (lf 121510330785941) (lf 132507192058031)) (node (node (lf 82814444134824463330082835) (lf 105563317338136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12752044182) (lf 14967070875) (lf 17114816747)) (node (node (lf 6375596059) (lf 125357211287616) (lf 6375596059) (lf 6375596059)) (lf 106115691421873) (lf 123710025179345) (lf 9482761497348356702400)) (node (node (lf 56627600613411) (lf 138553498501216) (lf 56627600613411) (lf 56627600613411)) (lf 1925339) (lf 132506789404841) (lf 3309867))) (node (node (node (lf 9740205143287027277830) (lf 3506535) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 4228243495) (lf 12618104422856248672278) (lf 141303419347177)) (node (node (lf 10671562903) (lf 105564391079976) (lf 10671562903) (lf 10671562903)) (lf 855787295844155546) (lf 8389402717) (lf 139104127525053)) (node (node (lf 2214846489) (lf 13422420040) (lf 2214846489) (lf 2214846489)) (lf 55531042054213) (lf 7181475939) (lf 3383707)) (node (node (lf 89462576903014139050622984) (lf 139654889193596) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14832738501) (lf 1925227) (lf 3375425))) (node (node (node (lf 11611021453) (lf 3375485) (lf 11611021453) (lf 11611021453)) (lf 35737416622121) (lf 123709622509769) (lf 1007715)) (node (node (lf 10330428900450345582600) (lf 109962706092076) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35738356244511) (lf 53332690034775) (lf 141304358887615)) (node (node (lf 123705863954585) (lf 15034081376) (lf 123705863954585) (lf 123705863954585)) (lf 127008023060679) (lf 128108474425541) (lf 3522835)) (node (lf 1044931881915957384) (lf 44535388905489) (lf 68726792478765) (lf 3539273))) (node (node (node (lf 5435957261) (lf 12482723847) (lf 5435957261) (lf 5435957261)) (lf 106114751733905) (lf 9150593986187843240136) (lf 17181909224)) (node (node (lf 12483543195) (lf 116560715481146) (lf 12483543195) (lf 12483543195)) (lf 140200686117023) (lf 140202699612375) (lf 141304358904033)) (node (node (lf 3422904355) (lf 126458065109076) (lf 3422904355) (lf 3422904355)) (lf 128106595147913) (lf 128108608643271) (lf 3440925)) (node (lf 128654538801323) (lf 6107619411) (lf 139104127590605) (lf 3424597)))) (node (node (node (node (lf 1613973) (lf 3490145) (lf 1613973) (lf 1613973)) (lf 130304812916909) (lf 121510330671253) (lf 140203773452463)) (node (node (lf 5704425491) (lf 13892780056) (lf 5704425491) (lf 5704425491)) (lf 12752044182) (lf 1810525) (lf 16846119099)) (node (node (lf 86441664369572614550798358) (lf 138551351017536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1153027620231151792) (lf 123709890961569) (lf 3219847)) (node (node (lf 11745435815) (lf 16644866148) (lf 11745435815) (lf 11745435815)) (lf 6241787981) (lf 132506789388489) (lf 3522861))) (node (node (node (lf 11342651529) (lf 3457387) (lf 11342651529) (lf 11342651529)) (lf 11879702695) (lf 119311441748119) (lf 132507057660081)) (node (node (lf 1253401) (lf 13892911144) (lf 1253401) (lf 1253401)) (lf 1126004372998013082) (lf 8389369933) (lf 1139548160517701820)) (node (node (lf 53330676293663) (lf 123158724870216) (lf 53330676293663) (lf 53330676293663)) (lf 11953940565911115702338) (lf 15504023779) (lf 3178765)) (node (lf 10920724719606218145800) (lf 8707854109071898083468) (lf 109412288176133265261609002) (lf 3506497))) (node (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (lf 35737416572945) (lf 119311441666201) (lf 811059)) (node (node (lf 119307280507017) (lf 123156845821996) (lf 119307280507017) (lf 119307280507017)) (lf 69823216705583) (lf 53332690001951) (lf 1153061709118554334)) (node (node (lf 123708011454617) (lf 15436734566) (lf 123708011454617) (lf 123708011454617)) (lf 1646665) (lf 1062977070778040484) (lf 3326231)) (node (lf 32438747504683) (lf 12396644407632502259728) (lf 68726792233005) (lf 3260747))) (node (node (node (lf 5436219409) (lf 14227767303) (lf 5436219409) (lf 5436219409)) (lf 7084346957107568115856) (lf 9150593986187843141784) (lf 2056315)) (node (node (lf 2214764557) (lf 126456320278586) (lf 2214764557) (lf 2214764557)) (lf 17114325167) (lf 9371950412022486253726) (lf 141304224751841)) (node (node (lf 55528088969251) (lf 139652204838996) (lf 55528088969251) (lf 55528088969251)) (lf 8560262138234951729288) (lf 131407143526567) (lf 3359011)) (node (lf 59926403964965) (lf 14698602707) (lf 9298240007368015970476) (lf 3359063)))) (node (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 990909030104334484) (lf 132507192107241)) (node (node (lf 14295441557) (lf 125354526933016) (lf 14295441557) (lf 14295441557)) (lf 171528109367320) (lf 68725718605909) (lf 208915598884956)) (node (node (lf 10671579287) (lf 14227767363) (lf 10671579287) (lf 10671579287)) (lf 1153027620096835744) (lf 9445746397716005191888) (lf 3293443)) (node (node (lf 1384489) (lf 16644882534) (lf 1384489) (lf 1384489)) (lf 7315497029) (lf 128108474212521) (lf 3211577))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 999917878962176150) (lf 8892402629997261095088)) (node (node (lf 31338296188951) (lf 125355600674856) (lf 31338296188951) (lf 31338296188951)) (lf 139100906021037) (lf 123709890928845) (lf 69826975096895)) (node (node (lf 4362346513) (lf 16644636744) (lf 4362346513) (lf 4362346513)) (lf 14295834821) (lf 1876069) (lf 3211535)) (node (lf 128104447402149) (lf 778319) (lf 15906726059) (lf 3227973))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 123709622493337) (lf 2056403)) (node (node (lf 972861642219094152) (lf 16644407340) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953575611) (lf 105784551419033653416149022) (lf 1148555359906676926)) (node (node (lf 1008911880453079192) (lf 2031823) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 44535120437257) (lf 1892455) (lf 3473689)) (node (lf 32438747488291) (lf 132506252353737) (lf 139104127639781) (lf 3490125))) (node (node (node (lf 11879456905) (lf 15435874311) (lf 11879456905) (lf 11879456905)) (lf 1378133375235407890) (lf 6107586587) (lf 8389615675)) (node (node (lf 1279072873855795220) (lf 139650460008506) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 35738356228145) (lf 12986944728738600452128) (lf 141304224555201)) (node (node (lf 11611218085) (lf 16107880534) (lf 11611218085) (lf 11611218085)) (lf 745551) (lf 1071984270166769830) (lf 3227943)) (node (lf 59926672416781) (lf 1531274456545771588) (lf 69826438324271) (lf 3490135))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3277151) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 11068532857727317475340) (lf 121510599237843) (lf 140203907735787)) (node (node (lf 7674638256168252833928) (lf 92369177608216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1343636) (lf 14832853147) (lf 16980599019)) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (lf 1441187619047604256) (lf 123710025212113) (lf 9482770506747171700960)) (node (node (lf 15369347237) (lf 126458870415456) (lf 15369347237) (lf 15369347237)) (lf 1925325) (lf 128108608659625) (lf 3506473))) (node (node (node (lf 40133852274697) (lf 3408231) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 52232641372183) (lf 132507192074449)) (node (node (lf 47830836387863) (lf 139648178307096) (lf 47830836387863) (lf 47830836387863)) (lf 11585104751532957843482) (lf 6510321749) (lf 139105067180221)) (node (node (lf 14966841503) (lf 1966147) (lf 14966841503) (lf 14966841503)) (lf 1613893) (lf 9445746396616225063072) (lf 3482023)) (node (node (lf 26940786663433) (lf 17047617662) (lf 26940786663433) (lf 26940786663433)) (lf 14027432133) (lf 9150666052579048063176) (lf 3391803))) (node (node (node (lf 5167521805) (lf 3449251) (lf 5167521805) (lf 5167521805)) (lf 1450033) (lf 119311441764553) (lf 974947)) (node (node (lf 10330428900450345598996) (lf 139649252048936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1135012671898730668) (lf 1135030266232520908) (lf 14093884496544365527102)) (node (node (lf 53330676293657) (lf 14362001487) (lf 53330676293657) (lf 53330676293657)) (lf 1630279) (lf 13134568224772871192612) (lf 3440913)) (node (lf 1044931881915957412) (lf 1958095) (lf 1941613) (lf 3424585))) (node (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 123709622395033) (lf 7986798679)) (node (node (lf 3959644179) (lf 109963645616186) (lf 3959644179) (lf 3959644179)) (lf 12953575583) (lf 140202833862871) (lf 141304358969585)) (node (node (lf 3422855203) (lf 117661971955796) (lf 3422855203) (lf 3422855203)) (lf 128106595147973) (lf 13208400238163494748198) (lf 3326235)) (node (lf 102816082665643) (lf 5839167571) (lf 139104396091597) (lf 3342673)))) (node (node (node (node (lf 1220749) (lf 3408225) (lf 1220749) (lf 1220749)) (lf 130304812884139) (lf 121510599237829) (lf 140203907735727)) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (lf 1556646) (lf 14698569883) (lf 17114816731)) (node (node (lf 4228112407) (lf 126456722931776) (lf 4228112407) (lf 4228112407)) (lf 141300197744817) (lf 123710025179297) (lf 3162371)) (node (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (lf 128657491869900) (lf 136904835915977) (lf 3326251))) (node (node (node (lf 9740205152083120300038) (lf 3539303) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7449468967) (lf 12618104419007622332438) (lf 132507057856721)) (node (node (lf 14429659287) (lf 11274838056) (lf 14429659287) (lf 14429659287)) (lf 1126004373065261226) (lf 68725718556749) (lf 1153060609606910172)) (node (node (lf 4362346527) (lf 13893173320) (lf 4362346527) (lf 4362346527)) (lf 55531042086981) (lf 6778806307) (lf 3178761)) (node (lf 10920724719606218145828) (lf 15906480325) (lf 7449976939) (lf 3408193))) (node (node (node (lf 13758505101) (lf 3391869) (lf 13758505101) (lf 13758505101)) (lf 35737416605737) (lf 136904298930391) (lf 1007699)) (node (node (lf 119307280507029) (lf 13892943916) (lf 119307280507029) (lf 119307280507029)) (lf 69823350956091) (lf 69825498701915) (lf 141304358756543)) (node (node (lf 123708011454623) (lf 15301640271) (lf 123708011454623) (lf 123708011454623)) (lf 117661570236615) (lf 130307497681093) (lf 3211543)) (node (lf 1044931881915941000) (lf 53331750363153) (lf 68726792429645) (lf 3162443))) (node (node (node (lf 3288473609) (lf 12885426183) (lf 3288473609) (lf 3288473609)) (lf 132504104607913) (lf 8265118743802991411352) (lf 17181909208)) (node (node (lf 14631026843) (lf 117660227125306) (lf 14631026843) (lf 14631026843)) (lf 12819325103) (lf 140202699579551) (lf 141304358904001)) (node (node (lf 87650737709102135901454371) (lf 16107864148) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8560262142083443769540) (lf 128108608643239) (lf 3522845)) (node (lf 128655344124075) (lf 5839151123) (lf 139104127590573) (lf 3473749)))) (node (node (node (node (lf 1613989) (lf 3514795) (lf 1613989) (lf 1613989)) (lf 130304812884133) (lf 990910679573217476) (lf 8855513644349823500462)) (node (node (lf 5704458261) (lf 116558433779736) (lf 5704458261) (lf 5704458261)) (lf 12752044182) (lf 53332555817045) (lf 2072701)) (node (node (lf 10805829783) (lf 139650862661696) (lf 10805829783) (lf 10805829783)) (lf 1153027620231151776) (lf 123709890896033) (lf 3227907)) (node (node (lf 15503532199) (lf 138553766936676) (lf 15503532199) (lf 15503532199)) (lf 7315529805) (lf 132506789388457) (lf 3506479))) (node (node (node (lf 13490135177) (lf 3506539) (lf 13490135177) (lf 13490135177)) (lf 12819243183) (lf 122610110881943) (lf 141303419314353)) (node (node (lf 13745439023113) (lf 116559507521576) (lf 13745439023113) (lf 13745439023113)) (lf 12953559227) (lf 123709890978005) (lf 1153060608667254972)) (node (node (lf 2214797329) (lf 125357748158536) (lf 2214797329) (lf 2214797329)) (lf 117111747322053) (lf 15772459235) (lf 3195149)) (node (lf 10920724719606218129416) (lf 1695823) (lf 16040960235) (lf 3522881))) (node (node (node (lf 9961593105864873607174) (lf 3506557) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 136903762043033) (lf 679987)) (node (node (lf 119307817394325) (lf 125355869110316) (lf 119307817394325) (lf 119307817394325)) (lf 69823216705567) (lf 69825498701855) (lf 1153061709118554302)) (node (node (lf 123708011454609) (lf 1966159) (lf 123708011454609) (lf 123708011454609)) (lf 44535120453701) (lf 1044961022799544484) (lf 3375385)) (node (lf 32438613270563) (lf 132505178579145) (lf 132507057873125) (lf 3293515))) (node (node (node (lf 82209907429036952849055752) (lf 14362001415) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855234388183685070992) (lf 9150593986187708924056) (lf 8523849851)) (node (node (lf 6241394709) (lf 16107651130) (lf 6241394709) (lf 6241394709)) (lf 17114325151) (lf 1843297) (lf 141304224751809)) (node (node (lf 55528357404707) (lf 123159664394326) (lf 55528357404707) (lf 55528357404707)) (lf 8560262142083443769480) (lf 1071984270166999238) (lf 3424547)) (node (lf 59926403964941) (lf 119861130461395) (lf 9298226494919463764140) (lf 3408215)))) (node (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (lf 8707709976289488437388) (lf 990910679573102740) (lf 141303419363565)) (node (node (lf 1745045) (lf 126454038577176) (lf 1745045) (lf 1745045)) (lf 171527639466008) (lf 6241869909) (lf 1711436586065690716)) (node (node (lf 12819095707) (lf 14362001475) (lf 12819095707) (lf 12819095707)) (lf 565315) (lf 8302034753247350751392) (lf 3326211)) (node (node (lf 26940786663461) (lf 138553901154406) (lf 26940786663461) (lf 26940786663461)) (lf 5167947789) (lf 136905372803273) (lf 3227961))) (node (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (lf 16040452267) (lf 972895731106496662) (lf 9445818464107209818288)) (node (node (lf 31338296188949) (lf 126455112319016) (lf 31338296188949) (lf 31338296188949)) (lf 12953559213) (lf 139103322218709) (lf 69826438225983)) (node (node (lf 6509830161) (lf 138551887888456) (lf 6509830161) (lf 6509830161)) (lf 15369576645) (lf 59930162274341) (lf 3244303)) (node (lf 97318121824393) (lf 909391) (lf 16040943843) (lf 3211591))) (node (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 136903762026697) (lf 1859795)) (node (node (lf 972865490711134344) (lf 138550008840236) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115691405487) (lf 105785658228184424664121374) (lf 141304359002361)) (node (node (lf 1008911880453079184) (lf 16912449615) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1477224663142154308) (lf 61029808136231) (lf 3490073)) (node (lf 58827831894059) (lf 123709085524113) (lf 139104127639725) (lf 3178833))) (node (node (node (lf 14026940553) (lf 1966087) (lf 14026940553) (lf 14026940553)) (lf 12684927125) (lf 104576584825608357357961242) (lf 8523833451)) (node (node (lf 1279072873855795212) (lf 12885450816) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 35738356228129) (lf 1585320401457348640) (lf 141303956250849)) (node (node (lf 1384613) (lf 16644751446) (lf 1384613) (lf 1384613)) (lf 876623) (lf 1071983720075411622) (lf 3375401)) (node (lf 59926403915789) (lf 1531274456545771540) (lf 69826438291503) (lf 3539287))))) (node (node (node (node (node (lf 1220745) (lf 3318163) (lf 1220745) (lf 1220745)) (lf 11068532859376786243596) (lf 119311307530437) (lf 132507192090799)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (lf 12617810068) (lf 14967070931) (lf 16980599003)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (lf 11806208975238511067168) (lf 141302345490653) (lf 9482770506747171569856)) (node (node (lf 1876133) (lf 16107962464) (lf 1876133) (lf 1876133)) (lf 1794255) (lf 136905372803303) (lf 3522857))) (node (node (node (lf 40134926016521) (lf 3424615) (lf 40134926016521) (lf 40134926016521)) (lf 4228243499) (lf 12618104422856248672326) (lf 132507192074417)) (node (node (lf 10256524826167014998022) (lf 94569274638376) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11585104749883086422042) (lf 68725987057741) (lf 141304224653501)) (node (node (lf 8191210140627843104918) (lf 2031683) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734412161093) (lf 1859683) (lf 3514795)) (node (node (lf 31338833174537) (lf 16913465468) (lf 31338833174537) (lf 31338833174537)) (lf 14832771277) (lf 8855486620552901755048) (lf 3277119))) (node (node (node (lf 5167751181) (lf 3187075) (lf 5167751181) (lf 5167751181)) (lf 26941189365801) (lf 136903762043093) (lf 974931)) (node (node (lf 10330428896601853558792) (lf 102266124582956) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1564735) (lf 1135028616763703500) (lf 14093884494345342271550)) (node (node (lf 53330676293649) (lf 14362992726) (lf 53330676293649) (lf 53330676293649)) (lf 56630687899719) (lf 1603340847750348836) (lf 3490065)) (node (lf 8560081976655523119240) (lf 1712209) (lf 68726792478821) (lf 3457353))) (node (node (node (lf 1140957193) (lf 10200743943) (lf 1140957193) (lf 1140957193)) (lf 132504104607917) (lf 136904298930329) (lf 141303956185305)) (node (node (lf 6107389979) (lf 12482895930) (lf 6107389979) (lf 6107389979)) (lf 17114341567) (lf 123710025162911) (lf 141304358969569)) (node (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (lf 119311039013063) (lf 13208400242012120989734) (lf 3375389)) (node (lf 129205167038635) (lf 6107603027) (lf 139104396091565) (lf 3375445)))) (node (node (node (node (lf 1351821) (lf 3440993) (lf 1351821) (lf 1351821)) (lf 103915728511141) (lf 121510599237781) (lf 140203773485287)) (node (node (lf 1677893651) (lf 109961363914776) (lf 1677893651) (lf 1677893651)) (lf 1556630) (lf 16846119067) (lf 17114816699)) (node (node (lf 6375596055) (lf 16107700288) (lf 6375596055) (lf 6375596055)) (lf 141300197728417) (lf 123710025113761) (lf 3187075)) (node (node (lf 56628003266595) (lf 126459138850916) (lf 56628003266595) (lf 56628003266595)) (lf 1679437) (lf 136904835915945) (lf 3391789))) (node (node (node (lf 10268844169) (lf 3359083) (lf 10268844169) (lf 10268844169)) (lf 7449600047) (lf 12618104422856248573974) (lf 132507057856689)) (node (node (lf 14429708439) (lf 109962437656616) (lf 14429708439) (lf 14429708439)) (lf 1126004373065261210) (lf 6241820749) (lf 1153060609606910140)) (node (node (lf 6509830175) (lf 116561655005256) (lf 6509830175) (lf 6509830175)) (lf 11953868503918762827842) (lf 7181492323) (lf 3227913)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 7315742763) (lf 3440961))) (node (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (lf 26941055115281) (lf 123709622509721) (lf 1007667)) (node (node (lf 88520954929289) (lf 116559775957036) (lf 88520954929289) (lf 88520954929289)) (lf 69823350956079) (lf 53332690034719) (lf 140204578824383)) (node (node (lf 106113677861009) (lf 15302516836) (lf 106113677861009) (lf 106113677861009)) (lf 126457663258823) (lf 130307766132901) (lf 3227927)) (node (lf 1400875) (lf 12396576851988690042896) (lf 68726792429613) (lf 3195211))) (node (node (node (lf 5435957257) (lf 13422362631) (lf 5435957257) (lf 5435957257)) (lf 132503030800529) (lf 9150593986187843240088) (lf 16712007896)) (node (node (lf 1812111373) (lf 123157785346106) (lf 1812111373) (lf 1812111373)) (lf 12819325087) (lf 8265145767599913156766) (lf 141304358772929)) (node (node (lf 1351717) (lf 16644735060) (lf 1351717) (lf 1351717)) (lf 7969930299079227113608) (lf 131407277777063) (lf 3440927)) (node (lf 1417261) (lf 14430150867) (lf 139104127393965) (lf 3490133)))) (node (node (node (node (lf 882795696851353736) (lf 3375461) (lf 882795696851353736) (lf 882795696851353736)) (lf 8707709976289488486564) (lf 990910679573217428) (lf 9372026984762365821102)) (node (node (lf 1253525) (lf 117657945423896) (lf 1253525) (lf 1253525)) (lf 35737953443865) (lf 68725987057755) (lf 1711436586065690716)) (node (node (lf 12819112095) (lf 13422362691) (lf 12819112095) (lf 12819112095)) (lf 9445602264933595480224) (lf 123709622460577) (lf 3252619)) (node (node (lf 15503581351) (lf 139653278580836) (lf 15503581351) (lf 15503581351)) (lf 5436448781) (lf 136904835899593) (lf 3309873))) (node (node (node (lf 13490266249) (lf 3211631) (lf 13490266249) (lf 13490266249)) (lf 16040468655) (lf 119311441649815) (lf 9445818464107210014928)) (node (node (lf 31337759301653) (lf 117659019165736) (lf 31337759301653) (lf 31337759301653)) (lf 12685107373) (lf 139103322218715) (lf 2089087)) (node (node (lf 4362346521) (lf 126457259802696) (lf 4362346521) (lf 4362346521)) (lf 125907840344261) (lf 15772475619) (lf 3244301)) (node (lf 97318121824421) (lf 663631) (lf 15906726115) (lf 3547567))) (node (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 106114751783085) (lf 123709622493385) (lf 13651140118577370775602)) (node (node (lf 720660063086346376) (lf 126455380754476) (lf 720660063086346376) (lf 720660063086346376)) (lf 11732417495893935505438) (lf 69825364451415) (lf 1153061709118423230)) (node (node (lf 864779649745617040) (lf 1966287) (lf 864779649745617040) (lf 864779649745617040)) (lf 40136939708425) (lf 1062975421309026468) (lf 3408153)) (node (lf 58826892337187) (lf 132506252353741) (lf 139104396091627) (lf 3342667))) (node (node (node (lf 10805715085) (lf 15033171975) (lf 10805715085) (lf 10805715085)) (lf 3959840803) (lf 1794139) (lf 8389615723)) (node (node (lf 6241296397) (lf 16644522042) (lf 6241296397) (lf 6241296397)) (lf 9371810785588751483038) (lf 53332690051153) (lf 141304224686305)) (node (node (lf 55528357437477) (lf 125358687682646) (lf 55528357437477) (lf 55528357437477)) (lf 8560262142083443753096) (lf 1071984270166999206) (lf 3522851)) (node (lf 26941055082509) (lf 1744981) (lf 1957999) (lf 3424599)))) (node (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (lf 3288719403) (lf 1761367) (lf 132507192107217)) (node (node (lf 1237015) (lf 16107372568) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 8389369947) (lf 208915598770268)) (node (node (lf 14966579355) (lf 15033172035) (lf 14966579355) (lf 14966579355)) (lf 581699) (lf 9445746397716005191840) (lf 3350935)) (node (node (lf 31338833174565) (lf 139653412798566) (lf 31338833174565) (lf 31338833174565)) (lf 7315628109) (lf 136905372803241) (lf 3277113))) (node (node (node (lf 110512261243017) (lf 3359091) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 999917878962077846) (lf 9445818464106941382832)) (node (node (lf 31337759285257) (lf 16107503656) (lf 31337759285257) (lf 31337759285257)) (lf 16980123837) (lf 139103322218701) (lf 14093884496544902529118)) (node (node (lf 6510092321) (lf 139651399532616) (lf 6510092321) (lf 6510092321)) (lf 125908377247941) (lf 1603340847750594628) (lf 3260687)) (node (lf 128104984289447) (lf 1712335) (lf 16846282987) (lf 3227975))) (node (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 119311307448473) (lf 16779067602)) (node (node (lf 972865490711117960) (lf 139649520484396) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115691405471) (lf 105785658223678075989245982) (lf 141304359002353)) (node (node (lf 1008911880453030032) (lf 16913129596) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 1477220814650114056) (lf 65427854647335) (lf 3522841)) (node (lf 58827831861283) (lf 132505178546321) (lf 139104396091621) (lf 3211601))) (node (node (node (lf 11879587985) (lf 2031623) (lf 11879587985) (lf 11879587985)) (lf 12617810068) (lf 14967087323) (lf 8523833403)) (node (node (lf 1279072873855746060) (lf 109964048269376) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 11806208975238511067168) (lf 1585320401457250336) (lf 141303956250817)) (node (node (lf 15369314469) (lf 138552827412566) (lf 15369314469) (lf 15369314469)) (lf 12175328519692063703106) (lf 132506789404901) (lf 3408169)) (node (lf 11068262641749675245580) (lf 1531270608053633044) (lf 13503516619794991923246) (lf 3359067))))) (node (node (node (node (node (lf 1351817) (lf 3342687) (lf 1351817) (lf 1351817)) (lf 97318390292645) (lf 121510330785989) (lf 140203907735783)) (node (node (lf 1812127763) (lf 102264782405656) (lf 1812127763) (lf 1812127763)) (lf 12819161239) (lf 16846151899) (lf 16980598971)) (node (node (lf 4228112411) (lf 123158187999296) (lf 4228112411) (lf 4228112411)) (lf 1441187618644951072) (lf 123710025212065) (lf 9482770506746634698944)) (node (node (lf 1368103) (lf 16644833376) (lf 1368103) (lf 1368103)) (lf 1925327) (lf 132506789404873) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3457383) (lf 40134926082057) (lf 40134926082057)) (lf 7449468971) (lf 12617996332616565440534) (lf 141303419363505)) (node (node (lf 10256777031044682629126) (lf 102265856147496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105016045559963) (lf 6510321741) (lf 141304224522429)) (node (node (lf 1318945) (lf 17046683715) (lf 1318945) (lf 1318945)) (lf 55530505183301) (lf 6913040483) (lf 3547567)) (node (node (lf 31339370061861) (lf 17047683198) (lf 31339370061861) (lf 31339370061861)) (lf 15906513101) (lf 9150634525732254580904) (lf 3350935))) (node (node (node (lf 1207006484530069517) (lf 3219847) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 35737416622125) (lf 119311441764505) (lf 974899)) (node (node (lf 10330428900450345598984) (lf 105564659515436) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35738356244527) (lf 1826911) (lf 115457101795695841518534718)) (node (node (lf 106113677910169) (lf 15033172047) (lf 106113677910169) (lf 106113677910169)) (lf 98530627489893313900199942) (lf 130307766132963) (lf 3490067)) (node (lf 1044928033423917192) (lf 53331750395977) (lf 59930565189677) (lf 3490121))) (node (node (node (lf 2214731789) (lf 11274616839) (lf 2214731789) (lf 2214731789)) (lf 132503030833297) (lf 136903761928345) (lf 140754200363224)) (node (node (lf 10404369013426501148690) (lf 13893058618) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117039) (lf 140202833862815) (lf 141304358969537)) (node (node (lf 3422871587) (lf 125358553464916) (lf 3422871587) (lf 3422871587)) (lf 128107668906183) (lf 108203214782563297027211302) (lf 3391773)) (node (lf 102266259734699) (lf 5704933395) (lf 132507057627309) (lf 3391829)))) (node (node (node (node (lf 1351829) (lf 3473761) (lf 1351829) (lf 1351829)) (lf 130304007577765) (lf 119311307415701) (lf 140203773485231)) (node (node (lf 46730922074131) (lf 10201194520) (lf 46730922074131) (lf 46730922074131)) (lf 1360022) (lf 9224371956933029675162) (lf 16846250171)) (node (node (lf 6375858207) (lf 16644571200) (lf 6375858207) (lf 6375858207)) (lf 869299194305052832) (lf 141302345490593) (lf 3195139)) (node (node (lf 10846892702916925472774) (lf 16107995236) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5436448837) (lf 136905372803301) (lf 3457325))) (node (node (node (lf 11342585993) (lf 3391851) (lf 11342585993) (lf 11342585993)) (lf 91277957943850287122169894) (lf 122610110882003) (lf 141303419347121)) (node (node (lf 117658348617879) (lf 11274936360) (lf 117658348617879) (lf 117658348617879)) (lf 1126003273486385306) (lf 8389369941) (lf 1153060609606779068)) (node (node (lf 35736342749209) (lf 117661166649416) (lf 35736342749209) (lf 35736342749209)) (lf 11953940561512800755778) (lf 6913024035) (lf 3326217)) (node (lf 10920724715757726105608) (lf 14832738445) (lf 7449960491) (lf 3473729))) (node (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (lf 35737416605713) (lf 136903762043081) (lf 811091)) (node (node (lf 119307817394327) (lf 117659287601196) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956063) (lf 69825498701911) (lf 140203773386943)) (node (node (lf 123705863905425) (lf 15435874383) (lf 123705863905425) (lf 123705863905425)) (lf 126458200178887) (lf 1062977070778040516) (lf 3277079)) (node (lf 25841543503907) (lf 12396644407632502292496) (lf 59930162339885) (lf 3244363))) (node (node (node (lf 5436088337) (lf 1695751) (lf 5436088337) (lf 5436088337)) (lf 132504104607889) (lf 9150562459341049888920) (lf 140754200363224)) (node (node (lf 6241345557) (lf 125356808634426) (lf 6241345557) (lf 6241345557)) (lf 17114325179) (lf 9371954918371161129118) (lf 141304224751857)) (node (node (lf 24741763391523) (lf 138552693194836) (lf 24741763391523) (lf 24741763391523)) (lf 8560226109437932765320) (lf 131407143526599) (lf 3522847)) (node (lf 26941055131661) (lf 14698586323) (lf 8855504637150434525356) (lf 3539285)))) (node (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (lf 8707655931444491223180) (lf 972894631594852500) (lf 9372022478413690945710)) (node (node (lf 14295441557) (lf 123155503644696) (lf 14295441557) (lf 14295441557)) (lf 171528109367336) (lf 6510321755) (lf 208915598884972)) (node (node (lf 14966595743) (lf 1695811) (lf 14966595743) (lf 14966595743)) (lf 1153027620231053472) (lf 141302345375905) (lf 3285391)) (node (node (lf 126455515512999) (lf 16108011622) (lf 126455515512999) (lf 126455515512999)) (lf 6241755205) (lf 136904835899561) (lf 3195187))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 999917878962176198) (lf 9445818464107210014896)) (node (node (lf 18143619768329) (lf 123156577386536) (lf 18143619768329) (lf 18143619768329)) (lf 16980091067) (lf 139103053766869) (lf 69827243663423)) (node (node (lf 6509830169) (lf 16107765832) (lf 6509830169) (lf 6509830169)) (lf 125908377215173) (lf 128658297356515) (lf 3162383)) (node (lf 92919941079177) (lf 647239) (lf 16846266603) (lf 3178821))) (node (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 136904298930389) (lf 2056419)) (node (node (lf 972865490711134356) (lf 16107536428) (lf 972865490711134356) (lf 972865490711134356)) (lf 11732696719070832476190) (lf 69825364418591) (lf 1153061708313116862)) (node (node (lf 1008894837821472912) (lf 2031695) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 44535120453641) (lf 1062977070777794724) (lf 3424537)) (node (lf 58827831877675) (lf 132505178579089) (lf 132507057873069) (lf 3457357))) (node (node (node (lf 10805715081) (lf 15301640199) (lf 10805715081) (lf 10805715081)) (lf 3959840787) (lf 6376104027) (lf 8389615707)) (node (node (lf 1279039888104259596) (lf 138550948364346) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 1581121) (lf 1585320401457348688) (lf 141304224686273)) (node (node (lf 10773348923201055662114) (lf 126458199326806) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 647245) (lf 1044962122311188646) (lf 3178789)) (node (lf 59926672416805) (lf 46734814781461) (lf 69826438324327) (lf 3473751)))) (node (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 52232641470487) (lf 132507192107185)) (node (node (lf 17044108140563) (lf 16644243480) (lf 17044108140563) (lf 17044108140563)) (lf 11585104751532957909034) (lf 53332555767885) (lf 141304224768221)) (node (node (lf 12819095703) (lf 15301640259) (lf 12819095703) (lf 12819095703)) (lf 680003) (lf 9445746397716005126304) (lf 3416479)) (node (node (lf 22542605918217) (lf 2031856) (lf 22542605918217) (lf 22542605918217)) (lf 7315496973) (lf 132506789159081) (lf 3309881))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 999917328870719638) (lf 9445818463007429755056)) (node (node (lf 84626873552489231146975240) (lf 16644374568) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 139101174472877) (lf 139103053717709) (lf 14093884496544902529086)) (node (node (lf 35736342700049) (lf 14227767375) (lf 35736342700049) (lf 35736342700049)) (lf 15369609413) (lf 1603340847750594596) (lf 3293455)) (node (lf 128104447402121) (lf 1695943) (lf 16040943787) (lf 3375433))) (node (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 106114751766697) (lf 136903762026649) (lf 8523800679)) (node (node (lf 1269787) (lf 105565599039546) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 123710025195735) (lf 141304359002337)) (node (node (lf 2617548835) (lf 17046683727) (lf 2617548835) (lf 2617548835)) (lf 1477224663142154248) (lf 13208400242012121219142) (lf 3195163)) (node (lf 10994736874783114616866) (lf 132506252353681) (lf 132507057823949) (lf 3244369))) (node (node (node (lf 14027071633) (lf 16912449543) (lf 14027071633) (lf 14027071633)) (lf 1540260) (lf 14832853203) (lf 8255135803)) (node (node (lf 2214846487) (lf 12885549120) (lf 2214846487) (lf 2214846487)) (lf 1441187619047669808) (lf 1585320401323032608) (lf 141303956119745)) (node (node (lf 15369314469) (lf 139652339056726) (lf 15369314469) (lf 15369314469)) (lf 1695949) (lf 136904835916005) (lf 3424553)) (node (lf 11068532859376786292772) (lf 12544200348022960848916) (lf 13503584176538449985582) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b3e19b854e959b1b8451e4acb8b9a1e3a564c7cd06f92b1e15a82ac8e3f1c7c3f383fc958b24242ee890c95871b7c560c4e30da90b7632c843885b70b6c16e4abf899e1b0255ec2ef05192aee2d08aa69573166c3334ab7858a0c0a55ac68315671a141c54ab187b2118c2914aaf94362122556c2e705d20182555c2d905192aa60c88060954f119c3374aa58a62153a2f5c1830bd615423b3c84d0ecd2a8e2ee855095431464291811702a92a7e0bc8a9d84c2072a54dc2f305192a660c981c6952f0b0413f4a958d021aaa549c6070da52a4634682b0951f19cc2e68696951b19e434c4a8b8c961a62544c51702b51e3e102878f0d2d2a1e41d8850950b149c2a04a8385ca1b4a16ec2dd00c12a0640d883b0fd529e60c88a7894ff204c4294a7d846629ee08a806094f30b841444a77877a0efc1b9476b8e4e1daa3c7c85110761e3a53ac2bd135d29ce12c8060902f213440b4a7185be0ab2537c2bd04fd29b62f286ac94d71c844064a698d5a1acc34189ce94cf0f8c1fe475f908e1d7a3c6c84d0f19299627f8a3194621f9a4f9c9f3102d298e531825f04c22432531c8c704d6235a3c3c8470f0d2986233845d12d9297e4a080609033210c40c4a5d92ca25c4372896c94b7119c228897a94b309ac31e4a058bb2281252bc57f0ccd295642b830294a702bc1464a5194362022527c11d01d5293604c8280949711143354a4980a60df439c8a47908e1f32522c28b051e290e08f80ae94830c8c20b4a3f8b1e199a51ec6810d5928ee2bf8668947327b41834a3789f61ec4408c813102128d622f866c946713ec425c84b146321344054a2f87da10ea516c09b050528060c1827e90af280442b482590862092515c341083128a604c8a27857a0a02512c0ab0875288e251813d09f5288604c8a1f830a0a0a50ec18504fd286e42c8856943309fc50bc00f050128561628a13813a0a32508c4cf09f5283e1258a0d826a0c1a505c193051615dc2bc853504821852504c85d140f210c3fa4a058bd20e2a501c3ef0cb9280642c87a893ff0fb421b49fd909a1d524fdc5c30d2d20f632a8699107a216442449f982fa27c604a8282904312bc34c4741829e0182395c83d0ca91ca6029802b0e6e2114395471d80a61c743a04711895213ea288c5e1030615420f9c08b050106860f9893b0da2181c49a892b0c06182c2fa86d5058a0b9417782f311fa238c030867912721c4428889310d32212442587290e3e20843d586690342245609e83008343245444681a1027a0c0a0d0c58f0b3a24cc456852703421584331866b13a3114c4974915828627441804511927623f44718679122a24b4031892910da0f7c4fc888d13a214444f38519024e01f4225892f012627c43f387e90e3e1c843aa87ab0ed2213c06182fd01fa1a6c05181f9073e170c023863f0e62167438688ad0e6e0924029451191fa0f7c4fc888d1276238c33c8915125a04d44fd88fd026a274428847258e4a1fb24fdc9f9111a024c01f807501fa14843b589f10e4e1fba4fcc14f08ca1482288c0930a221c7c3f3866b13e3112c1fd83e3125d14461ef88fd0eaa1eac17e82430cd61444064801f010508660f58218922b24ac4f88931122a12cc25c838a93ef050c4f749f593da0c024f9c84d0f5527c64f489d9111a22b40a1829513df0c0434c89ed8f5627ae426884a8e2327ac4f6888d095e24b438889d1852a2764456491588ae2742388c0630cf20c043d487ab0f621ca438f87251042212c4088929122a21b433489d90cd6163c4568457088a24cc498892f0a4e125425286630d2e15842e2818b06fa1f2c3e6870d0e221f6c39c83cd00a6134427e49ed892227a449684a11262053c4f349eb8922049c4f3893102861284446892d13d3117c33549db82fa276a4f3c3df0a3d279609a830093c702644f0c181050507ce36886d503e61aac30c86691271277e074848e83e724ac30181f30bba178c1c5847f0c0e180c29b865c93bb20544d8c859104107ce35682bd1256180c4e382c50c0e182c179806103e624cc4958061030a26c414149db8b2609b40e5807b0c7d26c60088095001600142ab81590c46189404141f39256271c49882bd11fa0adc47182c11192273c4968491126a14e40f98093111a24e433584530a6e26c432e41f383e622b449c89d98b3a19a20f9c13d03e624e239ac8430f5907ce12581750a4e018c2fa86690cd6188c312873513b207cc2b086450cc60fec49787e708a61c7c446877d052a06aa0f9c82110461ca438f87650fca20543d180fd07f614fc0f9864b053d27661258929122a21b40c3818b03120a3c4eb87670ed21c7c39087ab0fd20bf41fd829507c62234055892e93af03e407180e113ab000c029870f108e1ce239ac5270c8e194c1fd87e50fce1fa4394871f0e4220843d587690ac20bf407e8187052a00fc147888d01a2033c041471581fa03e402380e30e6a1c4e00187150e25274e41d881a93a30f7c28c47b38e4e1eca4e7c4b7097e0e2a4e6c2f300c1272e3d589c9909a1f9a4e3c4b5097a0e2a4e2c08b0509270e001837d0e2621043e749c1857a1ab24dfc389098926f633c869693770f7c136863c937305e413f49b78b12064c0e449b591c623bc47489b386520fe24d8c47f071612fc1f949af82f609fa4d6c497099213ea4d5c3370825) (ReplayFast.packedGroup 6 0x307e055843c983b1a3c0f282aa9837180c3694c19874a0eb431d4c178bc2155a60ac859039a1e8414f4c1389ae13545244c1197f60fe2607c4f706a61092606c3c1077a1482605c6730d3130261bf838509891cf641b873c980f120424182ac980b23b447c84cf11d5300e2f3863a9803161c303863c97ff180c2eb863a85bb138c22482dd0da92ff61a4843697f7193c1fb854097f30f8c1fd4bf787860efc2bc4aa9851a0a2c0548aa897eb06441454bf388fe11f421b4bf1813a10a25f7c3a9074a0daa5f6c2e305c20182539c26914e516f636b86d5078616f414581930c25273617889cc97d702ac06d4a7f87860ef431e47ed8fda29fc34e4be98d32192c1fc4be78c8a0fea5f2c34317c70f8c2154be18b9a263a5efc00701a92f76298857297b716442a74bd98c0e1b425ebc5310a66185a5eac5bf03d12f4e136803b03912f461f484c908492f3e4278694979b19cc360470b908a1c2c00147b990821ee25e5c6c905152f2604e842a8e5b21043964bc785de1b4a5e2c35b084a1fc43df4a6b89f61fd653587f4978710ec21e83f109dd2f064d88848977f106420d83ed08e12ef633c8bbb89521a623eac7d506f92ee615a8284976f19b4335859b0e0d2ed6089828c9767031c5918306976311845d7c6f10cd52eb60cb829297570f2c1af4a7b851e0a3411e8a7a975300145d3c00705052e965cb8ad10d312e8e0ba8ade974302741444b9f901a13fa5cec64d0ca21a6c3bf853e97370f8c19483fd150214f25ccc52d0a5e270a5cbc4a107f52e562cd84610cdd2e4e32583fa9723061c1474b5986522d625c7c65307f52e2e34d8b8395a20fea59fc6ff156b112c3354a878dfa2762534c3450ac50956131825500c1206e09b84fe8f031a543bfca8710351d7615d827e8eb729fc3ad475790861d5a393c7270eb90e8e34083a313161a844b889a70e73115c33543a38d02269c1d188c317061c8e2ce89a287571ce402943a38d02258434186a112e2273c55a865907460eac20c86810d42026c4b843a38d022cfc45183a30d4225c44b08ab514d22e2c199833d127a265401382bd0582244c46e824b052a1c860ba81b30efe1e0439087230f5a1d6417e8b8d942a031a5c5c68112c21a844b88a69134e2cfc4518683139e196432b84130832116c045893d171a2e2c4ca4b8d804e0af4160891311ba092c14a8b3502ea27f40d94b8b84f6155259fc68112c21a0c3508971139e196404c841508be269a59ec099145305ec14143a38d02258434186a112e2273c55a81270746228c59e898b027a28a448943a38d020e8c09a891287471a044b086a112e204dc4c583a3057a29a21d1c68112c22ad435089710d06273c09383a308821a1435183a70626147c09184f0874719641d14b3d8cb211641d1c5230746104a350cb3f04fe1a0459e86a112792e262c58666970f060446e4b8588c219aa59fc681167a24f450b86a18d422e0c59f89a697071a0433489a697031c8c3c04b7f858a061c1454b7d879a014c3ed88450e6d2dee0c9828a93730b044dc4b798de619a25bbc1850aa92dd639a81b296e7210c3bf4b6d82fa09fa59ecb6d0d422cf25b6c68116da269a5b8c57d0aa12cf63408b3d143a26525b7c09316692db63408b3d132a19a45b5c58f13452da637789d896cf1bc44c54b6583662d5e18287358e6a1dfa59ec681134e2cf45ab866896c705b413f4b6181160a0a5afc49108012d760bd89f0967b1a0459e89a696b705b414147cf8f9e0df259ec681167a2d5e37789a293fb1e0441d87588fcf27f43f34b3d8cd60ca43408b5710361c8c3f58b3d0126228c2328453131625fc25183e307f12cf62008b3d0946262a5abc68116ae05b454b88dd02ea230c4ec89a296b3149c29e4b578d020ca42a0852716ab26745a9c58513452d4615e8a18969f003c13f4b4d8b422d2e233866c96930ca42a24b478286030a5a2c4530cd92d0e2518b389683150432783fc967f166c4d14b3d88c2112c49e897f16770ca45334b398652100259bc4530cd52cd609b8b3096670f8c4bf4b31804e0322597c4650cd52cb6055828c965703340e047d18b3e18fa38bc37d0e2e1f42594c8130eb5271e32b8533138e1aaa593c28f0516027416280c3164b0bf4591c7350ead2c8634d86490a7d1d060a48740963f02ac1474b1d8d661ab434189c69637198433984cf09422c663608b17955e1a6258ac53f0c921a5a589c15d0d5a0ea455a4b118b1e2c3e37e8668961b050c51c869695ff12dc57f47f190b21fc2585c48301d52c260a68269062d2c1e159827e960b014c16b873d106e1e92581c11700fa0182580c33d08252bfe1f78418959b0af456645818a620cdc2c0855295fb0cec1b74af78c062bda57dc36b15f300241b94af78baa18d257ac6010a6a15ca579c0a900c12bc612d806095df174c299854e95db025c20b4a938d022a4a575c33308252ba615e86ae95cf09bc12e806095cb17545704ae387ba0182570c5e307151f2e03e823500c11c3638687cb06f92b7e293853e95bb211c3874ab38ce61a5a074c11b01d1057635986af0baa178c559415982b201540ae4adb87c610a256cc35d00da0d6a362c18703262664293865f0ac11b0e36286410d852b5e33e829e8c8f191c32686c095ab1a64569c9ed06052b4642787e990861fa2544c1131511)) (q (ReplayFast.packedGroup 6 0x210c466896b0b36163c4968967004e05d43d78b5112051ebe42188cd052a092c0d98b810f5e2832421c9410582210a646c6ef12d5322e0138c4e9913038c1524c8786320c4c1718254990b162c29388f0990710d41474ba1830e2e82640c019002e031263fc0a10e253186630843a907f0b341678718841f20fc1074c7583360c1a55bc3cd0e1a1f6a423c093094631d45b7420f956e211c107866b0cd2286415e890d118e163c2c280931212242c293817518ee166c48288fd068a009c63ec32918f70d742a08c79902e1f0263bc44b089e241c47e84a316722c9e19487eb13a61502423cab7052a19ac3348c7714320b0463c846118f6163c2c28b270496234c46488cf11aa0ca4013813501260d144234c7b91ae092c593c135164d31e614a846b026a166c4c288d712f2092c1f18c5f060d31de3358669052a112c2278a19058204d4593824b11a2235c464858f16de024c25188d318eb1d544e48b38964f0a5418387ad0eae2dcc6278027126e163c5934c738f0a1c9c6274c718cfa0b2c55f4c6f82ea14fa627c1b3036205b40c38283051e022c04e80c4964f0a54627813501262c9a635c5b30c2520fe55b86f30de21b6c37788f3121a268c4c282950cfa0b2c6358979157e218c3d98c39107d31ae48689a3059631ac49b898502860a54628898f14320b0418088d70f5a092c0ba809318db2dcc593c1ab030e2c9a635c98502860a54634c3010f5a1d5c5b74c67902213ea62fcc5f0f5531963f8875298c7027462ac28d18aa0a3a630c0ad09de10da62fc9c918bb024c25183fa86770cec2ab4c5b8cfa2afa62cc97502ea233a2a8c5310afe154262bc1871489315611e819698a7024c5a34c518b2a113c3364c4f82da24cc0ba8a97119131362b98577047e18520d2c1a506b9312e35e8a090849311611a8612956f221c6218ab71889311e5a88888988b22541f186690cd6311c44b8461111a22742c2858f1136226433183450652149c6228541102a20743f88797084a0d6c26383c50a3d311e334866b09e611ac2cd889c956f19a4335844b089e225c446889d0b0a163c44d88990652149c6228541102a207c40e8a1b0f661e5c4088ab711120af4359862d06312ade44788651116311c45186a10d5e1aac1608619110a1b4c125813d156d311e33e82cb0cbe1b0435f85fb0bee311c624c3cb078e2a42623c32906c20094548849f027a13fa622c16d02ea2a5c4424c438dde2272620c559032d30fe0c28550957f198455f4c3d889e30ee2c5866c9873060454b4c378a4e158a617c3291681271615f89c4959317943594a918996134c524414180420504064474783a614bc3a3424d849a01041024a7187ce0fea107c2c10d6629c418c820f152d29c64808842938b239c4214859889e199a426c053107217f2423c0c90eb21dd41ae4845868610f2421c6af0d661a0c34285ed071521062c28668907f20dc46b483b82da271241bc24b05fd20ce37986f1120d20c659180c8905f1bbc416c5850ccd09ce02a82728e7701041e5873a904f05d40d94813895204f407c48058cb210523ffc3df0dd218fa3fec71d100d1fe630685350b811f86299865c8fb30bbc54847d78d1a0aaa3e9c02f01051e9e3468a708eef14ac395470b8cb2105a0bbc70b0e261ddc3e785cb02ed0d3e1df834e86970efc1a5434d877e0d321a3c3b7063a0d1a38dc7a70e351e2e3d3878a8ec71e9c3b147518f4e1d42397c7a70e5d0df6402837c80a720140294003900a000a3e3c8370fc11e6e420879a8ef321043bc474d90821d323dec8410f7909e642382788f6b211c564470f908e1c3a399c8470e651cde422873682d71ed40b541118f6a0442044c7b501111e163da87848f231ed43c8474590861d123e1c8430f85195642686548edf21343b7476d909a1db23d1c84d0f451d2640987488e7f204c39f473b90261cea3e2c8130ff11e5e40987c68ee320ec3b843a190760e823c9c83b104d1dd641d87c48ee721643b9447b90b211ea3a3c8590e8d195641f86548b6320cc2d84773905a16c23b8c8310b611dbe41785b088f71ff423d476d8ffe11ea1d0c7d707411d263ec83a086fb1f4c1be42798f2e09e2117c793045d05ae3ba816a8e8f1dc40b547458ee605aa088c76f02211d0e3b6811081131d24044473f8e8e0222039c74300e51cee3a2807280a71cfc02947378e6e014a38cc73b00a5000e38c80028e371c6c00147cd87761f325ccc32117311ca600b872897a7167c5e94af78dba2bda544c07f1511063e00d818e814b006405245ff877617fa1e6c3b507990cbe18d832e8bfb0eec2fe44dd8772137226cc3b909b1136e1dc84da86630c6c198432d86360cb2015c017005500a600b8028868f00741a343cf876a0f3a1e8c3b507a1029e00c80a697af0f0c5eb4bd585de30ba5cac6fb17291f2e1e187ca96070f0458146138786184a277c3c109dd18561e1861489e30f0427844ed878213b230bc3c30c2d08ee11d8bd4986b0b94375831698672e4c34c4c31869215ca39ec73d00a52b760018add0e9530be34686d8985b1364523c37d148e2002387c70f000530ae194835c8f4321643d04a7d80fa29f2614c4e307b2112428c472b90b21caa12bc26704ae01823e6c37d0bfa1f344238834984f02b41464c25890211f436a4c2389c61b62610cb830d31) (ReplayFast.packedGroup 6 0x35a609883009acf16843364b83812612bc5c18cf29acb11144ff4d63847a08fc36947bb8c8a0f8c1f385630e1e1eec1a34d6186522ce45408544846f08dc0f44af184da2bc2107c20f1341357e0bc8d5d856a09fa6abc121015d354e07c80fd020e011c39983aa841f354c37d85850b3a166c2c7899b118224ec4c985270652024c1078ab5122225f469687e714cd083e55a820f12fa15045408a669aa7354c6ab89a10b3a230414a89111ab71bf43354d579aae23042ce89a09aaf26246ab8993108e24ec2cd89a09ab32e442b14d578b1e26826a9c9891aa626826aac28d051e0b840cb4d538cca128c04989d90b0a166c2c788c1133624ec4c9852716720ca442387eb052a274c488820f0a8135461ec83749a9f104c6a6c0110829352e38583a910092bce5f6828b051a06545794d0b8b8e342a601c3e907d6270a4eac0a301422752133c26707ae300a6a4c3371a8e154a60dc68f0dd20bbc60d4d478cb6105a51cca390d39183e30786d29a8b1d5c4064d438bea157a6a0c6fd1a6934fe69985cd13a6214434b4d3d8cc2133c35e4d3b818e032404e8d3981160a3c141818702da06a269bc401066a0c945244bfb89421a6442788190fd221241948b391a6234ac1fc85cb0b8a194c32283e70faa2fec38d4d15812612bc68a8cf29a6b099415d83189a6717346374c178306305a698c3291a5f14f432783f89a5b0a540498135166134ae1f284991a53344434c4d0985763422693c5951a4b11843364d23919e2cfc4684d218942345434a4d1f8eea1faa094c0e1025203e268ec6e70cd1346e3e1884e93ef12844fb4d1994721a6268bc00906d5345642787e90801344e0458a669a23213c3f483f899df251c6774d0f84962c32686c5310a21342e2948c6e9a130c4c18c8263155903fe07f810d09f526f64f589bc8cab09d429586549a0f08ac11181aa9a0b03fc0624d038bee157a680c64f0ac533fe30186890da133f63e7852b0e2533ee1258cf982860c1a67bc249059a0bfa3c3c7870755334e669829e99eb17e435f4cf38cf22082678c881124e2922677c875123a2922676c251027e0c1a675c9eb104133a61da83b909ed339e18f831b07f132ee2958cba990332046508a4899cb252c48f88771491338e1f8865c99c30b9436b4cdf8fe210aa61dc31918760c4a66dccdb018d337613a872a82bf06cc0af81b099b72e840d84cd9830e335e172828a99ab0b941464cd384ee1c4a668c95d0715333e26386c0999b1a143574ccb82860c02664c9410715331e342868311220e2a662c5dd0d552b866608ae0998702745c84133804204cc0644cbf8bca17b465f4cc18bba17a465fc95507152b864c7894d15c132f61ec851e997705c429f4cb9804204fc0644cb78302235a65ac18111a132ce16588368927124c27d4cb18032005c0634caf87220e3c2004cad8c8a31723bbc7d50e1a1c6c3db82750eee0cba655c3b5077213f2654c2750e25329e13a870e872f0fec1cb83fc994b0e3c27f4ca387ca039424d8c9d08f5328618f831b07f9327e12482c705fd32761f2847707f52b761f183e715ba029a081c73707561edc38783e707f60ff41cb832e8203040408186c099370eec1dc86bc993309d45fdc1710a562fec395419b813e23040cd88be802b03f4200803f0646005264bc8b1071507de0c0827c833722cc44188a7012622f437786690cd6066c2cd858f0b0a22b445c88bb0652149c09a8c690fd607dc4e982cb0a7a1a842e186aa98d30ff420083e3116a112c25188b683ef1fbc3f587b313a60c0c29e854103ee22940b68a9683372d44454409f813e25bc45088f7134a268464b8911052a326449d802718d219a4335858f0b0a264c4cd83290a4e326c4c4844b12fa198c1a2835d0f7e1f243e089b118e6205c2b1819b0a81326e14a884698d30a5464c893b0dc61bec4d489890596050c6344c998b362e54334866d13121b8c2278143135225f41658c7110ae0c0264bc0930dfa19a4588866b0b3616144c9893b1336083c19480270a4e150440e87970e4a0d74200834512fa112c251898898770b8c5734bdb81260ff25b7c08b143d1ebe15d8751830209fa351c46118750f4e162828c841f05b40ba827f0576236a04fc20f013d0cd61f2849307f5027e47a895912ae21f444f896d124a1d444cf815d057a0b0448788d9052a092c09a8093060e1ea43d587ad14361d9c3c6875716e62cc449c809f0cae19c4341868507461a8c1c582cb07a60cd44c88175035606cc0c380210f5e266432f818b03121b044eb84c70946147c4c347af8b0e325a19ac33517b5027e049895912ae21f449286ab0b8617742ea85e313220e2c0ba8475040a07fc126804503a607440eb87d50e361c7404f80c282bb25640ae47518ea22d44487475191ea227c4b68295133e1bd436e8987134e0b2c64c88d904961ebc3d487ab0f5a1ec450d87670eae20446388143052a024c2518b6f168e050407c80fd09fe03840718045079a029c3a887e29933050c4ac82c10bca1ac434186850716024c25189e50f561ec43b389c9102203f420084ff007e0c8c1e283b0992f15d42bb85f506921afc64ac66112f5324e00f80c8992307341004c8f8faa028c38e47af852a20dc18382cb0286269c36f8986841f083c3d74a0d85962792421c4c708511ebe4498c8d0cd2))) (q (q (ReplayFast.packedGroup 6 0x23e433986fd11be209444386fb11da050c475886911ca370c332844511d212844fb8699059e212442a885313621ecc3938811060e13fc27d824300e21ae435d883f0e9a375c4538dd5003e0d5c4db81c911e2061c2b24dd59baa03226ebc02716623756063808f014d370e6e988e3016623dc47986e311f219cc37e88df104a221c37d88ed028623ac473886911c223943368dc30b3a163c478834d114e23bc32f8bc3004e2fec04e88e9018e0fb44ff87530eae31842638a1b0f5a203423a86bd179a13f467b8ced0bee0b3c1e38a489ba723cc475844f0b3619b261fcc3f101537462278d669b9f212c34e4dcd889619b26e5c77f16b120964128dc98df623ca412c0b311ee209422f88e908a6119c4718dc50dc623ca6e3c0850149371647583e311da128447c8c050ce6198434c8849109e214c3f887e91022303c1fc482591ce19b441280ab1b8623cc371859b069a2f0a365c0ab087a1b2c14648258cda20944788dc38b0a23ca412c82511e537063fa8424904b23ac331866d11da02c405988f711c22394371859b0b1e23e460288e311de0d1429388250ac612a41a286730cc61a6442487f1198610b2412c673104620a441289eb0f8a21745598bd1085a109455f85c50b961f3c08583eb0e9a029204bc3ed0156025a282c5051a9d36fe141816d0a7e36f63bf869c936b27a4334858f1369368e58886fd11de27a46d14db98316061c1a2866309e610746de88df11ea02cc14588f7058a0b9447c8c051b722f326dec027068a198c43488e111ca0a540a180c70ea61d543ac87f1136227ac3ba8bd1085610b41af864b0c9e134427a83c7079623d42af8a49016616ac34a88f69b77133c2688b049b7328242164db782da28b26dac6e70cd5210e1f188430da91d76462816d0eb936ce66a8c048c531abc31486b09b6335f421640b381661bbc4794bc3887a2f0c0918c269b5f0d3c227834c9b5b0d2c21a8453110e0a544538dab83260a3a6c7cd8f0aa136a61f68d4e9b4f064c5224da5886a15da518ca3107f1368e19488e89b430f8c2124d9f86b6157c4d887be9b3b203c1ad4d9b828a0c1a6cac3ed0825025e04b8d71882e002406c49cf896e1052390c33915d902ce05988ed1ae2221c39088e916a2237c4798d950cd227642c788a70b3623bc42388e28e432d4446f88f31ae2221c6ca80b3139e0b0439088c49b2b0a544ec88a68e4323b40a1866b13b219a422d88a70b1e238c013824b0e4223ba6c8c64f0a85361e4d8855e90b3166c42c42358c7e18d411a8bd69af3332c3d487f1143610a43258abe9ae323cc6b888e3154f166c5534d7191e635c442088f09ae335c44f488e89ae323cc6b88d8911dd35c619485270a7202cc1a888f30cd219ac4ec8453114e23ac331834507c62de421284c7180a1a0436885f50c32157c35589b109221f946ca4b798a4e2de2689c3450abd33362c68668990b16843344b8988b62e2261fc9c907f52e1622d866a939f239c6c385d50bc6273c666838a84fb025413e4b798fe61fdc40b87750f2615041ae819f0ac52d262af8829104a1f1442e84250c9634f258ec6830d5927161f183fb084a0afe4e487f281671bc433486f1170a2d2415f88c516f223bc55a88eb1b2623a45d7846111c6271405988f10b1a229c0ba8c85103a2ba439284911b2927163788b850b860af458e42bf91ce271415f84bd096a36443564b79970a1bc415e8d709693239c342868307161bc425e8c3f0d6635c447785c3170a27144628d9311d22de455a866b11d611844718329016623c42c688a702ea2d2440e82810e4a344a61fc2bd170b35e45c28a188167149c1f180b3065212445edc53d15032a041fc4b858de2364c47488df170a23c42c5857f0b1a19ac47188ef114e11941948887058223140ba8bda970b30fc3548d9311d21bc455a88eb0b862e1447180b311de177447940b3868a198c1f1852706522e6c29e8815103a1fc43cb842b084a0d6c1ae84c7078a02cc28c8465110d364e3788738990b2d2429f8c8511c536462ed838a987f1bc461f873911d130fe61f88df1b2635e437888ef11ce2ad447583e30cd61194230888711c60ca46cd86ab0d0a1a84341838b071a36445b083fc9b230ca43788ab511d60f8c43488e111ca1fbc3938d9d1b2223c26cec7eb13a61dd43f289b10fe2198429383450a7a10942af8ad90b5617ec6094d9b91c61bc455a88eb092236543f787271a5a229c2ce88f29b3304d41fd8d978fce030a6c9c6f1187e237c334816d11de1bc4335846508c2221c471832917b72ad447583e31b262f6a6cac3e307ea26d26c9c7ef0fd61c9c4e98d9111e2149c2a08329170a238a6c8c58b0b1a19ac47188a708ca34b44434b1d91ce2c7261fc6f111ce271c479858f187d363e009854e9b1b11fc32e4d8b8dde36262c786689b0f1ab43598683139d31962148c65018536161f6865c939f239c4e74d838d021972207c557081e19b26c0c0110aad35fe3778668962717743568b130cae153a6bec7c5105135ee36d86d29af31bc43344d7191ce35e434286831ae20e2c25e86b29af31abc35684b51ae135de01381b313fa031a6bac2810d4e19aa6b9c6db0cd5203e3ba880e9a87350c3684d7191ce28126b7c73503612dd65ba83069ad723b42228d6a9adb0e8c6624d6b980a13ea551c5931545) (ReplayFast.packedGroup 6 0x320a728cdd11ca2168444a8e5b12f22e543778db31bc625cc4be897f12c6050c33984a11ce225d40be828301161a64545884f0f561d543f4830308020b14191828d0aae027431780c1003e072a738cdd112f21bbc4be8b9512e612846d9897f0ce6396c0a1894306a206647388283011628cc54584d30f561d54405830309fe0b14166828d013a030403687289ce305e40b6867306a2378c6e889731cb6258c46788731286050c25085cd151e28cc3c7885510a6134c3d98811060613fc1668069072a2df2728c17b1ca139be73686ef1b6626a2736c9a10db6268a735c4fb1012202c3f889c915b602d45fc4c8d991a25ba734c8db0db62372732ce651ccf1bf437989a09ccb243437789109cc7393c48986e31219398637d86ff1219397e4cb86fd1215397615f8ada9cb7241437e89789cb3240c379896e9caf1fc456d4e5585b20c42729c6db0cd12fc6173860b0da520f62638bf087ef1a5442788190a860fdc41e4c3f987e13ea728c2430b4200d40e54e4f8dce1bf44d14e4d8116377a725c9070dfa2612724c9030dfa25aa723c4a31be139161e183c10da1390e3ad80c09c8312a471fc137146534860458d209a2f0ef41df8d169c7b0c7c18d83fe9c7700ec0e54e39856e0af447a82cb121d38de0a18295166138d608c80ae83b71f3c0ed87189c67138434586d49bab035c00280da936f128434c4627895e2fe230ac1c300f2071a2b7cccd032616342b78615136e189c0e44d8f8ce6320e2548a328d9319cc5dd46158a6a0a2c36486149533064c6418dd4936f064c2c68bf71baa0a3c145811f048200bc03044358b1a19b4666819317ee0a3c145811f153210d46ea86c90482282c0308af1005e26da54cc193051e16343368a4501a205ec54c4c4d8a6215fc62685730b66363a718c58d0cd92d261a28661099e2d24324864f189538be1f68e2d888212ec6a74a0592b22812572c95915c938ae343869119a1338e3458ce29c532e4c34a4e278dd60b941884e258cea171434b4e2387fa193c29e4497892e132c27d4cfd8a5233f2710c26904b22fb4030829181520a426b5c49d1ad507160c381c49c3f02a406d421f8446087c2b04a938dba2a4a70ec57d154934362be8d0c9803180429a8c3095c7300470b8ae29c370b941898311176a1f2a70cc4e30dd21b4270bc6070da2048c3694e159a021092709c63b0dae0f7c27380609c230f1431e4e0f8c961a6a706c0050505382e222866c9c13090c0e44e078cea172434b4e058dca2ad2701c58d0b420d32401c71710061372477c8c50b9a23ba545c9eb139212845458b969c03215c6654dff8b1611aa6fec7b30ff537ee0a18df9894213ea6f9c143157e031c39388629be31b0452884fa9b93023c3874dc5811602fa6e0c6e30cd136e63f88be298f314f463c835a90d319dc5e888690d3136ce37189d89b471b945974d9b8b2e19b26b5c6770d31347e41189c907f126d62bf866c91cb09446cd48e38df628fa470c3291789229e37389e890d327ac3f948259b8213da3aec4d109922922097c7930fd502ce41286690cd623cc4ec859b1b12161445388e311de23c409788df0166221c4f4845308ca368c47488eb07c60d143318b7917c6109404e8db2816704bc46f88250cd223cc2c288f11b1223bc2cd88e313b2229c3358027016623b459f845711d623a41a2832901260d7468f8dc8816704bc46f882511e6362447786690b0a23c4293859b11c62764453866b016623dc43488eb088a23a4194809309422ce43f589d31a661d742a0486989e602c429388e3083a0d1433189b508d6158c41188171a6637c2097c82511e6362447786690b0a23c4293859b11c62764453866b016623dc43488e511c223a44f48a4b08ae221c47588ed004e0a541a28663028612a46b586b5136a158c41588290f6604bc4088ced060209246dd84fa936b061c6dc809d051d238605988f7104a23cc6c488ef0cd2161447885270b36238c4ec88a70cd621a447088e5065237cc443845308ca23ac47683e3068a198c25089b516f22fec6e287e5084a19c44d88d43898e350a6f9c82511e6362447786690b36238c194858511e2149c3358df30fde207c6e48df78a8237d60458b5a9be7209447989d9114e19a42cd88e30e4e34b26f8c8c5057637be04d82809bdb060c4f84deb88b62ae2097c7b30f0a04ba312c2e515ce189436b8a9b82422a6a6f4c5970cd1372605988f714ce100447584a1089623b2114c6d508660a32097c1b119da0c1c17f8229025e2c126acc9b11ab12c9e2938b26904b20946e44de78afe14c46c74de5859a0b3c5244825816623dc254882511e5378e2d08c049bc30ce420d4ddf87c62e962508ba49b5b166c602c45b0cd920962798dad083a209444380b311ee1bf437188df11f230140a18673146728cc34c4ddd94362f326edc3011646031a6b5c0b311ee23e43398d6b1097212c34c4dd9800a003c0e34dd7826e1c426eac58d0af1374e364824105e937266e488ec9b87026c5144dad904a221c05988f711d623cc37e86fb0dc6237c47688f9028619cc6e988e31b860a54453859d0cda111447484a10d32215442788530e4e1fa440884ff09f6131c05e8dad1bae10fc1f08dd507f5375e04e80c11bab05ec5b04dad9b5a36ba05ec359017a10026e1cdd311c602cc47b88f30dc6)) (q (ReplayFast.packedGroup 6 0x3ace4ac838a9c571a3c71548f5816623d2758c4631aa13abe15e8b1293fb031c4fe81a89b3312bc6cc4ead89220fe2536c6ef14d904be29383e3068a0ca42b1812f07f93aae1a283e30a4e0ca42a08815103a1fc43cb872508560d741fe809d003e022c06c4ea9902a1502520c08b14813a9e2ed86ac9d4b268c2c789949d47167437d866e9d431c9c0614e9f92da0fb44bd4e9d92b2166458b826984d238ea74dc2d905150d9e21f836708713a662ec86ac9d2f02740604d2183d6085a58bcbed184e018256ac19105d60a2a532c02f0395184609b84a314ca15460498b42852f00244ec86fb0b3a02ec2a8866c801327643778a870b3a382c0048941052d00264ec86ef150e00244ae82978b3a0a5a004c9d90dde2a1c2ce81bd0012258414bc17b1d2a09fc1308af1184e0bb4161400980120b1433989d90df6167405d828b184e064c3088ad5162e252414b4b17894216740bd8e95050618bc57880110d32155c4278df712992b562ce892b052f2bc474a40098ce600244ec86fb150e167405d829712623a6447e4297895e276437d82971c9600242ce8673026a2b5214bc67309422c5c2ce8e970bea2a641dd80090ce62a1c308865f0bee1b0426586730b3a066474c88fb052e1e640bd8e950f6a0a0c53183250ba2348274cc4a102862b5674a824315a91846004859d0176254469283e10c223a5274bc0090ce61afc3228d249d2b05ec1418e93800a072a54cca990cd929a61e5814509fd1fd63fa842c8f37149c5344009837a228c4ec86ef114219cc37d8897150e22242ce80bb03320a6c33687990f363a4c004885b13d62eea749c89110ca223c162883f051a0a2c031819100c202b42a8cdc308d500262ce866d0dde228433986fb112e2234445888f157e2254222889309421a6442787e902f60a0c0458b3908022e5c19a8899064a191400487b50d7e17dc44d40098b3a05f42a885310c5e154c00481ca9d230c9c4e14e8f899e2afc3258424816b0d14194852701693a3670681c6816b02d42b14d59851e047c14540b5904620a44e487c514ce02d45f14611869a2bc40568c27024610fa2dec6730d7906f66d986110b7a268466681bd0cd516f63088de9017616f47468db3130a24dc66689970a4e35642e68e8312d6026c6dcc4a91b7d356646b81791abe0a0c059809b177a12a44b58df7109d16f63088de91d1a02ec6d986690cd6333455a893708ae265c4bc896b0a4e198c1a283291b720a0c04585bd14ce0bcc3f280af1ab136e60b681b90a820a3c40a809d1b713a366d9898e978f1a345e34e8b85e602ba744c3e3095e024c5c541bd817606f422584451d12142e34086d50da209043098383071216cc2854e898cd611142258681199a37a42ddc4e9085e197429b83830b6a142e26086aa837b28a45e586811c8a333433586690b7a0bcc057828f037e06f44e6809b001611ac28586d10c260e242dd8e8787e61972285c50b0a12020a2decbcb051a355c2de4e858f8a2072697c69b109e1fa440c8d2e9d0712846de8b588c231b8c308889c9b9f12a409e8dce9cdf0a1c21f4be9939227ac5f446118c2202ec371893702f61ad473785970dc6263c2c689970dca2614141809b12d612846fb884f0d321a7433c8be10166357c46b4e7d826e12a46e7cdcf09fd2f2e0c882f10515184633686e50dc61ad405d8e6f1cc62614308898f02fa0a0c045809b08d625ac545880b1bf6131c0be828304fe19b437186e70db6001400884350396155c73e82110585184637189370dca261435a8e6f0cda2f2c4b58445069625e430889970a4e198c1a28a45030e158c41189eb1d06357c17788d7051a173404e8e810d2d3a0e5de80b297971b8c49b86e5130a1ad47318e6f07ea11ac741899703262f2c54c4e8389421b8c2ac8df7109e20346fd84c71cfa2a340594df78a4e0ca43f488191bee2ce2740c6630c92192c2b18d7d085518460c985790aee18442b74e7d8d1a0bbc5ea828b051a064421886130b76197273dc65b08313406680842a95fb00d457e4e7986460f1400f836e9ba7064c2ba828b051e047c6e94e6b8cbe0b342fd86be987f04f42518c3e9cbb0f8c69240b98cc2133c05c4e5180220a0a3f6c093095e1fb41fd4d25812639d258dc4611acd2ade15b80b318e20b2c52a47d98d0e0adc15640bb8b4219a472887d91cc6399473086611c96133c55b86fd111202e46f18e4881730f8c73c80bb017239745cb4ab78fb239847258e631cca19cc728817b1bc639344b547d99ca2374458d8e6f156e22744d186e51bc626144b583e309421f640be8179131e349446b47d99c9a190433c8e7d0166131c1778bd51abe0a3471a823b0fb12ade58d8e6f1ca20d445ca8db31146257c493898b0286378c4b883e3094239ac72682830cea19dc0458a8b172e202c3f784ff0ed603f41ca8069156d39ae25083e302fa05e44ca88dd1a4b173434e884f0fd2317258dcb1b1a4a227437788a09a4b16843368b1b0b4234947398e5108b632340a184cf0cc2128c7354e7393121bbc4c24b1b9ca22c6c739889d172a225a58dc673099e39ec2508b1b1cff0bec5194e7d828639e273dce7b1ce705ec7394e7b8b4230144494e4d9c9a0a0a73cc4a11cd539ce33985a10cda0a0c6f18461011639cc4b28e7787c639d62578c209ce719cc0a18e71899e) (q (ReplayFast.packedGroup 6 0x2544145828d030e02ac6f1894480b30bdc02c8eed12b908364a2832907c6133c1a2805f96f2109202ec09d0859016675a89591162103c108894d0412255448b886f07660ef41e1805d125601642c28bf70c7218d40c382430df625245fd8941146a22440138d6f19f101764ac8eb512aa166c5ca8c0514ee2d2c6e089491282113c4488961094225140a184cf14650166108894d116225442938eb512b2103c4aa891710de0efc1d983c100b21bec3718d3f12922584465865f1d562fec44889411aca1d444a282b5099e239c1658ddc80b3256420783bd04120f0c4aa863b041a258402c805f05ee09c412188b11d562244013805d13df0ad43a8405d92c20bdc02f805d11ce0bd4165828b05fe061c6b7420d80b2017c17b82711d6a1a4c1e083c30dae0b143a8820d18122524254813d13dd103e17b8211129a25644aa891710de0ecc207859d0b3622c4495829511223bb44ae8eb51dd625843718da313d22c2a776c9590412255402f8059077a0f0c377863b187209c2775c95512b2103c2ce88b1052a2244108894d0b0a2544293859b12563ad469f88cb1d573ad44a8865f12b222c4108894d12aa245c43783bf07660f0475586fb12922fec4a08d650ea2251415a88e705963aea755ceb512b208444a6891710de0ecc4f48b2f161725045fd8948881f25644aa83c3077a082431a86e312c21bec4a486ef12ba2c2c458840f052d2c2e14a8891081f2c2c336421180b208244aa83bd078625642c7863900be18d437e840f04e21b8c02e818304fe0ad4108440f92aa25641e183bd0412163c31a86fd12021bec4a486ef12ba18e41218eab02fa27e44488cf905061eac045840f15162502755c95512b227e414b420b8326082a670c03101b932fe04a8280981b0adc1404bb983062ee25eec09b13c129fe1e083c3070d18be15e86b28c5327ac6054209841225621c3c6eb19c10e160a88c0c841318bc2e18955070a0e1c104894d15c21784668858f1196066402f8059161e2404138824b14fe1bec371894912c219b4314829511222c2e51a8453128201bc4a24629956621543d9837f827a0c1a108c2f517ba017c58542098c5e0664104895500be01741c3837f0a7208442f98cbf0b0a39143148a19057a0bd4585c197051518a634382b70c522c2c1574cbf8a720e1c1bf8d7f0be508463178955070a32fc1088750968b0ce41b542138f022d62108c3851d56170c1de83c3042608445a289610dc618f42c2859b12a224ac60489490576240425482830d3a3a0c045885512821c9c4f48e371121302602e8059077a0f0415d8b2f02aa0a0c28f8521081a30225a2c91710de0efc1de83c1078619cc5a289490df618f42c2859b12a224ac293865f056a0aec473890105962acc4248855109e286c3d988191cd62f3435f8b590a7a17dc4a083271aca115c4a28c0d1826049c774c25106052d16559884910aa213c50d87b310323ba453f86fd12020ad4473813d059631c41808945052a2d144484ee9877e0f042c2859b12a224ac5ac8941056a0aec6b288e7120231c44a2462f8b8625541c288b10c5e32fc755826112b2167453f86e312c22acc424885514361ecc7744de38cbe01bc4a08de30f3624aa774c2610b3a29fc37e89010dc6258437d89491abe239c1658c71122a25145a282969d6b0e141c383c106fe0f0c33c86731d6a2f544b04ee7800a0702317c8b10c5e256274ac24f149118be4aa862f16d22572317c38706fe1a4c31785f297bb0efc1e18bdc8c5f16746f4862f1d29391634086dd1c893b9615b89ae841716245fb420980be0e1c0f4820b041209fa771c46108960d2a770c2ff13da2a3a28dc4650a353b7e1ba836d0b160d3a76ec673157d3b6e229846706953b6636d86811daf1ab41d686ae9dab236437288dc9757269c4c386e9133d29c60128baa811f023c53847d785be1f5a769c3e107f50e9e31e83a70c6d38f61a6843e977f10645df85911c793b46301863a9d9f1284200478f8b9a05d43c742358b1e08d42a74ecd8d8208b435e4ecb80a620e2764c5cd1d8f0ca46974ec5939227ac7144ec38baa1ab2760c085014d3afe39e874f014d37766658ddd0f513af63398e2515661a642e5849514913aee254813d1d73133c6f84eb78dfe1ce2668c5df0ba6334241dc7ef103e0ff441d85409d57179c2eb8cd083cb07942eb86010b813a462328ea29c7b196c2a74d47959e0cdc22e8d469b330e8c25b86aa9af300dc06a4633863e18ca69bc0931b312df63308d78816b198c05a4add863e2b7254cc58d153101be25086730d32212450d8d3d0fe20f8c33084cf109e1fa41fc88531022303c55f822d15b6042c1dd801909f613dc037838f16f91dde18d87768207328408147bb9c7a34da319c64f0f75189631986249c271ba47094d79899e35e2747c6631d55392e18d8e9098930ee46244dbb8cc23a3a651c3b91b751d761dc875c93ab00644ea4c138772304a33fc67f1945312e3308c4a95230ee45484d098cb6353a678c6e71a11300e18f8c0295bb006456e473b92be33c209dc13b0e7534ae1798bb49a2f19dc6954ced852a33b265cc29519711d1e13a874694ef345c53b4afd8b322bf25f8c6eb17e12dc62988b709c3b39847254c018b0e3002660c5dd1c3932fe2ed8cbe8bb3176466047f98d121fe275ac8e70715) (ReplayFast.packedGroup 6 0x128c27d88090fe2286c56d8c71013a23d414682c5012a3b746c7cc0d13492b4e5188987121e04f44d388bf15a625b42238099050225ec2678de71b1e26926f3ce3905820adc46c88f5049629546384ad3930e243c09e89a7117e0fd4251846901560a3c1468195058a0254140828317be0bd415b82b5134a2364339869904962b4a6aec185132128c6229845f1e4a3c445188913120a241c481806f122128c62c286691e22117c76d846708a628c44c58973126225944c483e30ce612bc34c884f0fd20fe41918329130214c4552861b0ae528c6788845f1db6119c2298a311102249c4af88c312fe24f44b889a907c6128c6f3899506522fec1fc86490cf21fac05989d30a8234cc0b68d5d11b928c676d8f1108be114c6f38a3112c625bc798c4cf1e5b04f46c74a3188ce114c51888731286246c45a8f2d125d28c626783e300de24ec4c9813d09460ca451884fa9bcf161433485310ae6186c6f34ebb8ce63aea792c90d130a268c233893708be3c944b54f2f987225ba792cedb189a114c04a8c5b1e4a21cc4a1891b116a3cb64be8f2b92ea19cc5fd4c5b85020adc05982cb1e5602744bc84cf18b6282456d4f2b85020adc141828f051a065417a8bdf822a2f7a794c77f0a893c9e037893a9e4b01bc4d0457783263b6c2c685769e4722d403788b29a0f1f3467b87351a0d3b3676687cd0d793c861658f1f922a215c6384f1d8302236278dc66d0cd616143834f198286190425089f70d7228ca5cfc7e9078a2e7a78bc00700260dba78ac9710cc2258a789c93d0cc224ba788c5851afd3c3e48282951169325664a89a695db0d045764f0d81163082573c19315cd3c2e0a6814700c13c2631283169e0f268c782c66112f13c0e4d4865f13353c064c5866112e53bfe4d4866112f93bf646c85e70bae3aca77dc5df0ba63aca77cc6e30dca26126bdc2b90d5926de32089b683bb1a046bd41d98736076c38981d903ba292277bc339082d020631a80810c6d3bd625c8eb29de701844e38c26974b022c5d24ef180ae056a777c8950cc6226a016c02d01b926ce05480608af300e4030450f8c8a26ca0dfc4650af202ac6e8866d0cd60d3421e850f163e06fc06d457983262c7a2bbc5770af20a2c120856e9ddb0d045524eeb9146198444a4ee1922619844824eb59a22302a5f7cbef0cbe19844bb4eaf9146197c44d4eab9c663aca4ddc9bb138d31f6370868118f939164bd86631331388636e86ae9c3712fc1c54e1988820d046ca4e1386462a92704c4bf0bd22a526f1c6af1dae12dc7594da58c0e38626d1c727013a031a678c6dd198913ae4e386d50da613ac670c60b00c108a61728228990f358c0cb4c7d9c362a0a61dc2c50da92eee1918bba97df2fbc4ce4c098dfe1b9c4c54c01813a2fde0c382c505112fbe331897e96cf2fbc5b389a897df1b6c372898897db198c4b14bc3920a198c4854bbb8922106a5c0c40b0a9e14cc1c54b3f932e2c5e3318978962722ec33188b4961b198c4b94b0b92ea198c4c64af3919e198c46a4a738c822eea465c3ed1195016602c8a7295e301647574ae780b23882571c059162d2b4602c8ae2955b01645e1462580b21892554c0591c2529fe02c8c8694fb01646784a7b80b22c4a53bc05915e528be02c8af0944f016461d438b80b20e2a12ac05904a9282e02c8bec939b016453e49c780b227324b0c0591559257602c8aa884af016412b495980b229ea4aac05915cd254602c89c68e8301643a042db80b20b6a4a6c0591415018602c806092930164603838a928b12dc25f8eb29283274c29e492b83262a642c68ad50ade21ba0e4c07b0102072248bcc010b0e0d244ff8bef08fa3aca0f2c5350d1e0792480c58b1809239e1a18a2e9197110c4d548b18d061a147594891970206ba437cda5051d1d464d28989089625f22aec6fb0cd50e4627d839109f9156e3a680a6881f269446c899f0d0e179435843c38e4e1ecc147828b013a0b140638305003e38221e0c9990b3a265a1dfc6f115690ef619283f887670264670438582fa28b2108c345084908362678ada84170f8c2678c3e84130fe4568869480b325644aa805912021bf41058949041222442328384841325544ac83c3077a082402c89010dfa18d42cd892b0b0a25441058949167e25141a2859d116208444a6863b04ca232c0ba8527004e3adc63e8940841725544ac83c3077a082402c89010dfa18d42ce88b10422253431d8265119605d42c289510a4e166c4958243077e0f041068891004e082c4a28d6512820ca42a08815103e207450d87850f2e06b41ae81870aba156c53f8e9b12c20a2c47382c50cfa1afa105c95500b224041de82090786256437e863b04ca232c31a858512a216744588211129a082c1d9895c8417149c10543b3883a08344aa895907860ef4104805912021bf431a859b09e619ac23582bd0d661034513420d92b225541e183bd0412016448086fd0c6a16144a883b312ba39144b0865f0b3624ac2ce88b1042225344f4866b1282114c106405f87c6017a1d9c211129a25644aa83c3077a082402c89010dfa18d42c289510a4e18ec13288cb0b3a22c4105ceb51a7d0166108894d12b208244aa83bd0786103c02c859d0c7218d412182610dde1bec37188cb12ba25244b085cd1dc22a3c33982c510922c344d888910416))))) (q (q (q (ReplayFast.packedGroup 6 0x16027b5c5e31e95273e1f789ce9ed3382c7b48a4a9a9b35346ca4f698b3a1c1a7b3c84f1b2320643f48d9107f13d9612181cb0b3e267a098c4d302613d8e27f82230f2905160a2830500e213fa7adc3bb07721b0a7a5c5d50715217e430885f0f8a1e4c70a4f2d8e460a0a70ac3451c293cae424869882370aac08d82ae9de304f425489f49753128c09e8df10c962ea2769c7e507f1046e08d80ea9cff02540fb4e738b162d2a58cc6731cfe19cc58c4a7b8dde29ea422c8450ac51e56038825380a61e541294e1f80260dc270dc06d09fd36e625b8e1a99bf03bc1fc4a7b8b1e29ea5d4c67d187e02cc0458c0c93eb27d46054a2b8cb228aa5b5c7b3106d2d4e0b685408a9b153435649418fd619244a04a8591a60ca44644a8186522a124f9c09d19bd1c8e009841686d303641b4898b13e6026414189a714422fdc4ca89a91e3606044ce88dd0a4e17346dc40d986d227cc70f80d90e4619b206ccba913e60da470f80d916a619b206cc36912e2230c04a83691316128c70f89f30cd619b44ce828301b203747a6816d013a2a244bf83e316d624f42ca8edf132a0c8c2938a8096d70d145f18f43132a2dac3364e1f86d2269a6fac0ab1e9a10e40458ed286d32d741b44c5b945e09b405489591c3d2a762ce8a9c94ab2b6c216834512590dce2cf837286d327cc7a58369116e29544c486730cda3c6c5db8f63130624c41a6858f155a26044b985271a7e234462d89e312c9316e7478df51ced29561b48f4b13e61a4c739866a8d6f30e446843699e9627cc336866b06d23c6c383858f0b360d345568c5b01320a0c0c086b7118e22a4732890b121219cc64646b79c9a133c79684cf1182266c4c9893b11b62d241a2813d04961adc6fe82c514aa1b026fec28d051602740c38db08d6f192c35b84251bfa0c0a726c97d0ce625f445a897712ea233c646c5271a7d316e3358c5b1cca240c485890911fa24143398e4d02da3a3a62dcc5b099e3cb44b7899b132624ec2518a231bee203262dc97d125e258c45a894310e6246c79543699e9627cc335869317ee0da47324bf7813235d47ad43699e9627cc33586ef0d263ce4059867d05962fdc646866d01562ab414683691de2036a5fbcf4b13e63ce405982cb0cfa19ac37786931eca3d7c5fb8963012a316a7b2c2cb0cfa0d345568c8d92f22fde2678abf10c220445118c8c80bb1fc402e8bf69b631e6c1a28db086e70f741b94f638e0e19aa667c67d199d2ab60558aac9ec3042c2144f5f812a3d327aec01308353d6e20d8f5180260a0a7a5cf4b130d3d3e15a82809e6733dc79283011e660c1a7a5c90f1ea23d2c45f809911ea27cc7a6897b18e2216c4f582811e9e2ef44d24f4b9ea202644f98f4d12f630347a54f598a4e34ca7abc3370b220daa7a8c0951ea13d5615b827e9ea327cc7a88f4d12da3d4e4d2806f12f53d464f988bf1e9a0a044bd8f4f827a379a7a6c0ab1e93036406b807712b1124e26584929e8f0fac042842a9de3045477882f497ef286c5fb4f459c72269279bc17d16c127ce5ae89f297ef1fc44d884250c96193c3608bf70ac52dfe35f8e6b146317dc54849f3946227cc4c5899d16fe117c4b884a308be25c4229897f07c6119c04a893d050605b4723818513292dfe4d389f3946227cc45489071216243c229846708be241447e8903099e24341f18345084a3d0c4848d8900de3992535c08b1ced27ce53589f3131219cc5bf8a3108a625cc233893108be25942578983068a1a6442487f11e6d3cd604a8a1e93e729ac45b8b7f197e0b04468824b1e7223d43498a3108a625cc233893108be259479a849b095a27c44c1834502da27cc43087c51e6f318c5f149f3859619f443a891d128e39ac36086bf130a39cc26b85f71b1229244c081390a4e0ca418189f30a813cd65bf869314d6114c4b9845f12ca0f8c518898308ce24c479a808b01960a3c0c3812f130226147398d889e6b24c4141816d1c8e06144c04e478a4e0ca4540ca810a812dfe4c38a6b946229ac45d88bf08a6119c22f88b5115a22cc26783e3068a1094503885d18e223d479c8f3694d728c47a2845308be29ac7a08cbf099e2dfc796896e96ff0b04466813d04962ada535c4671c8e2dfc267806f133624ec1a2813d094629ac6dd4b7f9c8e119c229897d10e6246c4bb892f0ce61284605884910a626c450d88111cd604f438884ff189214b42fb8f3516fe1582723cf3911ea19f41658f47099e04f47234f479e7223d4165867d08ce114c439891b12ee24bc09e84a31be232fc16088cf04960c0c3d487b11436204473586bf09fe17dc6244f459e8a3d247a38f4b899e3cb44d24f479e8a3d1a7a4cf4712da026409e8de705013d1e4bd844712d93d167a38f4500de26927a2ca311e893d1e518813d1e8a379c65f4f4592f602ac62a4f4386522de26bdc6871af53d064bd845f12c53cfe12588d09e7b133c641c13d190508364be820d12dd3cee0c082c297bf2f7c1414f39856e32fa79bcf2311813cd635f86c30ce6133c4be4f3384a220fa792c12b02721c626b4c2cf1ad136ee2678da09983286c3f8831d1b76246a608c719107e09241824b7192fa31c447b4b398652205c4e48c11167104c609884fa95a733042ee801316e128c65188193051e032c5144a319462261c48789a7027a2b4c52d8a61099e) (ReplayFast.packedGroup 6 0xbdc288c29511820a5c38381d5841e19a20a2c6b505ee0fd4000800906d20514288806f112a1adc7bf84a10ce61a644298811111a2c6442a87b31092286c447888b10ca2fec44c81d50d7e17d409e830309fe090c125889d078a22142c785e10c710756445867310ca223c5fd889909421a64429881114d221543c882f905960bec166883f11ea13fc6248a01110a17240ff81d50e2602441f38c2094030ad45004511828a128433986b505ee0fd4000800906d20a540a180b916320ee426987bb0d32212442a884f10a6286c3d987270fd2204435f8303011e13fc1118071038e02f42888bb780323afa3ddc2f7052a02e40a184a10ce61ad4162828d0d32027442a884f10a61c9c3f4881109fe071c05e8511812603020e3c1c701760a5c49b41c7916a1adc4564145894219cc35a82f707ea00041b48145058a0b2c47a8511038e2b540378699112a215409e8c270f6601840bd8307005e090c44e859d039514460a284a10ce6050c31484ff0f7601c428847bb9bf6133c250814319560b3c339869910aa213c39387e91962023c41f874d014e314a35bc44f176d18a625086291015144634c89ed19f1051625086730d6a0bdc1fa800106d2144443281c7111e01bc34c88951092215442788531ba2286c3d987e91022223435f814505fe35a42fa82231532226c2fb817b16c21eea288c67313ed0e3e339863d0c7e17d42e186b70d7d082e0c185e10a2218e410a81e317ad071e000800906d2228444184a1038e0b2c0598c0b10aa1ecc09e8307049627bc44241c786d200240e3400180120da4000820b058a0b2c17d889f052a255c492887d134a23d445f8673094202e45198c0b12f61aec424884f184e0a2c56a89b10fd201840c38193011e018c4cc883f0e2614bc2b0420b8e0a082c7bb8143052a255c492887d134a22fc33984a11be2302c269899f109221544298a1b0f66204435f830309fe17d41218247049e0f141c78bcf0c79082e7bb8143052a255c43e89a50ce612846f884d31816212442a885314361ecc40886bf1ec60c0a000c3690012000410582c505960b3c166889f028621f44d284a11816255c4928f5311ea21544298c270f66204456a8061060e018c0178243133e05ec1c781cb179f164c4c84aaf8ece1d5235bcaaf0d2900061b480090d6e227c45f814310fa0b341678093134a1b24545884f12ae24943d5875510161fa479988e51a5a2d1c3dc874d00020e3e38e87e3094219cc24984ff071e29241e685c513eb0ca47b38694871f172c1c78bce8d6f0da4004820b838e050c25189f51349071e77888a080130da41058009038e05647bd86b7052a3dd445b46b78d6e3dd65b489848d6f22dc04981350d6e092c7b2c2fd0f5a1d5c598893114320adc349819b0d4e19a4593c59b1309071e4c3800984160da40a18a1905820adc0ac8f65016619f41658093094637c41dc84cf1c360a540048f8b1eea02ec21a887b124624dc4cb817b0506001459381c70396061c1218f9106052c9e2cb8b27131d3e2e04982b70d26066c78788bd0d4e3c4442c8d89117622b445c8b27964e2d0a004c8cf114a002446b4e1b8946024c1658e1a9ecb286415b82c10416050c1b4809309463e2c14a8e3911ea236445f867d1be2131c267897b133e28a413d8d811322001443e892512ae3e340c3819313323e441818f6508e624e41a6843707c2391a7c8c67d0f521eac50d87470ece39ac4eb8f8f808203f27c6cd59145e07027c5ce391f11284e3938a1301853e2625180931c37050c48a8e1b1b231ec440881431f0e36420a0c143028209445924e1b8f5a1ec43ab88111c3603227c3c4d3026237c44058f5b93922e4a6c8c4ff09261ea43d587ad143627243ab8cb11eb603242008caf063636427c2c9af117d36461ac8cf48a870c8418d8543123d0e3e1c783931b2133d61e687dd0fb61ed439b867b19e93e0e12588269eeb128c0498143052e0c043d587ad0f6227243ab88111ee92d3e04982950eaa1d5c3b389c90f5a03f42008307060233dc676839b0496354a105c3690416227c7bf8369113e082c6ba808b1ef6225c3498b4f05820adc0ac8885013e04f45d4824b0d521a9c26783030cd622543d587b1089e2724408888d168622642518235880213fc19183c5046a22725a7c3690416227c5a78d759aea3dfe4418f1f852e22726bacc0d016619f47bd889710ca222c349828105820564442809f027a128c1258d7506062adc3d487b1112a2ea450d8811089e13fc4468a69078e22745bf8f11113536062ee85931b01082e1b4889d1eee082c5b488828417225c251813d1ef621944458f1f0116082c16082b71efe22140598f1117521ea43d5867d1136286c3b386bf1cd603f42fb804500822a42105c4a30dde29ec44c820b112a21644468b391f031eac48a4f1f8dde3dec44b886511161a4c14082b71efe0564059809f0f521ec409e867d1e3e1aa450d88111be2225435f84ff10b217d41e2888d0c6a29a41e3858516fe226a7bfc2c105fe3df612588849ef70b2c0598f79856e2d3c6064f7786d2227a6e9c5311ba53dd620084ff019201b46578359079a00ac39787e29d2b381c74a4f73826a040e25789f48003040c00080a7099e299c1c8832e9ee31e4c3ac4f6f8d5e3b5c60384c09edb0cac200473b84a2092439d4581830a)) (q (ReplayFast.packedGroup 6 0xfdc47a800f1b1d0fde146846505162cbc055866d0df606e404a8185000e037428b8741032a11e217cc8871142003c606414180520b2c4f88140846b0d145f18d7d0ac905064438f55114100a60148141197d07860bd88be828300a4339814105f20b3c16682c500020fdc13d81e1046a05b445f829b10fa255c0be879d13221cf40208aca846b119459782350df622f20f0c27b0ce60be416782cd05960b1400084cb095e1a6442a884f0f221e1440c89570516061c0c289910f1e173402081e089970a3414580ab104211943368b2f0df6061c0cc816d10aa1e140d6801f01ba145c3a08195030a11e62d280131dbd0fde4f88028846b257401b814f01b907860ba8d0b197606b40ff81e1002e1e1a014c67302820b142578699109e206411a816d00520514441817d1132173456f8b7b113500a611a814105f20bec162828b030e3dfc0b68673095e1a6442787e910aa1e143c8876b111e222c43282cf059a0b2c0c288990f1e173402081ff107e0eac396875f00520244389852b02d20fda014c0f903ea0ffc1948029035908d63398141095e1a6442787e910aa1dac5b0888f10ca0bec16782cd059603f407c804107561d7c0fa83fa841b00140088d5083eb11e41f380e682830b2c50c80b9059623d400082b511b22cbc37d88d68173221c15a8884801305ec0c088a48003000405c8989001222dc7ba898681731ad417b800114320da444b8009116e02e47b982c5059623b415b8989026a19cc25780930d32284c42a40b9930e0a5c4c240098002261c00082f70d6a0da444b83f5052a02e4004814111a2092c0cc81f51312056409a80931ec907d635a82f700020da444b829501723dca0a0c2c1028100265b186b505ee0fd40008369112e0a5405c800902833dcc4c44131889e166c1ba40b985ee1ad41b48001112e0a5416588ed14320adc15a898911a204d4339824b095e3462000c1f50262000405c8141046a050c0b689a5041a249443e8957117e19f44dc828311b2022c2518f871be2132c4cf8d81132205cc28883030f521eac3d88a1b0ece272440880fd0aa213fc022806919e91446123824f0756275c38787690fd2023a11ac1f5028204c435a82f706d205147c441f585ee1ad41b4889f028302e40fa80b3028208d417b86b506d2386c4508883071f2da444e4235828207d409880b9000205b417b86b506d208d41c781590a22219c14b887a8a2309fc5d480b3050619f4251861101760a5c21a89371246265c00886290a22263a314cde90b2e1a942ab461185ee0fd45d484cf094602cc33e88ab03363c3c45e86a71e2221646c488bb115a22e4288cdf70c2221741e583c716fd0e3e17b86b50a2108d60a082f70d6a0da47bf414183ea08d41c78131017200040b682f70d6a0da41fa82830116332c0a08d910922056404f438f85ee1ad41b480b9114207d4000816d07ea09fc54b888502b205d404f88990d4e362444e423583ea04c405c800102da0bdc35a836907ea0a540d388a11aea09fc0458a97110a05640ba813d0946027c44c83030d4e1aa43d587b11392204411a41f5826202e4000816d05ee1ad41b48f551142083c7c480bd0e0e19a2098c0b900021ad417b8369026207d2106c9a51eaa23d20fac2cb11ea05b47aa89a4828b0a5444f413185960b1435a80b302da0bdc141827f01160adc15a88a111b604d4146820f094602743348707017a2d1c3aa87570ece1eb407e81f5060d02f64508295052e230205cc00102da02e41068673028902e635a869305ee04c43828001041a128458c84d3017225ec14a88bf12ae21f449281430ce605b4141808b18162a2c42787ab0eaa202c42d87e909fe0f1465780bd0606090c038899f071e2dfc111c589078102f614a82c5059a0a2c1468c270322027403080c100c602f4394420d82620bdc35a8f76826319cc000816d041a04c40a2c9f70286128433982cd059e18a41418cab1bf613fc04584cf151630843d5875507ce33e45a38071176d04c62508693000205b435a82f706d22194445806f18162254424884f10a61adc50d87e910222234534828301160cd409880b3059605145e6420d894219cc349800102da0bdc35a8369041a050c14a80b916320ee426987bb0506022c6058a8b1842213c3d587551016216c1f387e9060613fc35f822300e22edc0e380bd018108362508693000205b417b86b506d22194445806f1816225442986b7102222345348b19099604c40598b61028b12846058849143619cc16586bf0996214c4088a69109e1fa43d08b970802194c1928ad716fe089c2d787cc826312846058853102204c442787e910aa1dac3d9888f10ca05b414e828304fe022c15a8b97110a0f9c09e881301ce03f43b081f50e7a0b3418140018d6a0bdc1fa8009028a0da40008bd71142314c35a82f707ea00240a2836900022f5c4508f890946051435a82f707ea00244fe88c100020da45eb88a102860b1456a828d013a05640498b470ea61d543ab87f10ece1eb4406820d01fa0c1c27f8c27007e090c1e287d300c1314e70d80b296731eb43ab8b731a7527f635a82f707ea0024000814506d222845eb8f89058a0a3404e809309462d1c6a282cb11ee0b141458187051a02740a186b505ee13ec267897d0d6e24ec01380c713fa1d541258b3911b628044c94bd79142) (ReplayFast.packedGroup 6 0x2ad423089f3052e33346f480b1132e24dc4bc87a3131d27ce00082f700e60a5458e8baf08c21bc455a80931e1e22b445e83e31e22362445d88b9068a02d459d81870fca27cc1474b1d80e602c40008b1d052e02ec49b80730162000458e8297175205f46cd82830896022c4d089790ce639da5d4c6b5000201cc58e80b1052e18a44cb89a1131e284c19488d71abe34540594b1d852a2c7426588bc963b0bdc14a80b1117622f437d8b951b122ad445688b91e1e1e8e62b80b48ebf05f43af41f18652149c3d1881703e20a7a58ccae51d662b2e25e86aa834f06543a081a69563057425e84b51d662b9458e4aa38ce606fa535c53d1c4619443278cdf05411d7e37a875e83e32d640f8854094272a3c2e68dca93fb00dc06e495d93622e4461b471f89ae13541f187b518261d2c56c8dc70e3e1f023cec66d0cd61bec2d2451188ca26d2039c0290a2201cc3ce80f3000225744fe8939012a0a0c00080330026284c758899e9427161c4cf49fd88ca1a8c5d7893a92bb26644cd89518de22cba3cec0290a2201cc079879d0002025417b869305060a044a8893912b2065414582eb1e752566231874101ae0374054857892a3000426586a3126d1e760008999126a2e544cb40f396ba3cd43ce800112a222fc4c889a5008630e446c817504960ca44ab887d124a25ec1f180f30a82342c2a286510c92173c04a8c0d11ea25643f287ef0f42286c3d98ad70d7e1b044228227182525661948541185e0fe4048849b19f925462328baf165e1bec4d040f3903e20743d9872506060ff407983f88f3b00043ce8959008619cc4a8897a92b319cc1a8800108ca26d41a6895912ee307c3c3c4c70f0e2f324acc67312a329ac50f479d8ce600043ce8991065223b44a6c04312f523b61f181be907f2a3c2e681751e511e7600084651ebe000459786fb0ce625e41f1829b931e0ca40dfc4af1a51069e00380dc80e714440148001037e069c039829a834b04e40d2429b934a2d7449c8f3505351d3e0c28f54853730e446c88bf0496118c2ac89910a4e05d44cf83d9079218147af834f0535181637a86710cfa23d415b815d0d5a12d457243c98dea146429084bd096a1d047598ae50c0a18ec118823305150a6e1ec86f508c61ad426386c110c6216c3d98785102e0c0c0938ab10a8212d419184f106da02a4091801f0512061c0d640738a222d7403941a5849e0c0a052c9910652149c4ab892507c60d1404a828302da15047238815095a126c4d88d030f6901ce0d381bf0a2200a44d28f350349010e2268f5e804b0d141f187f11436017421586bf1cd6135426b80a50bee1d2c3a7874d0f6a1cf4792804307920c940128ad90f8601ca0d2cc3911b222fc2ac8351069a00044c88527065205d42a08815103a26c450d8797034a3a3c4bd8f39183e333c47a41a5889a25ec1a281a50f35069e0df85110002069c14d87499272267c231803d0b3e05ec62d81ca8537069c28889f9034e066433981bf0a2200a4000899105361e7c4108957124a15641a8834d0ce621244278a1b10322f3435f8b59098e17dc2e5879906fa13544bd41a7805214440df81a70f3a19cc45f882107a3267c49c85911bda2364339855910922154427885314361ecc3f486bf1cd617dc42284af179a131c000899f12720f64231895710fa19cc279824b0606040438e87e307a237d443e892512f60d3c609836b0ba2011419187488f3b19cc410855906a20d340148511037e19cc000884910aa213c50d87b30fd22f3435f8e6b098e17dc492887d117e1e644bd83bd895e21141de41a7932219cc41f88210a4e19cc000884910aa213c4d88a1b0f6620645e686bf1cd6131c2fb88bf1272118c3ce897b10fa24940d388450b96304a422c1391dd1069e43e8925098e149c29e853f065606740d3856306060d0c09c8c1f182625ea41fc673000220842ac8351069a212442789b1143620645e684c7117e264429383290a8206743cd897b0f33113460f478799d6216a0dfc511005200042328b2f0cda2ebc37d8787033206fc6b38d9b1c060a6c3cc89a100022cbc37d897907c6254c491898f126e20fc19487e51092345c1fc8e2509561ed23c3c0010a22119459786fb175e268401485110f0e000459786fb0ab219cc4c78d27126e0d342578f2b107f19cc59786fb08ca1fc450d8bcd098e307c4bc8345107e2f8c0a7809d12b120fe1a28be3013a29ac06b47bb87c608423c3c00108ca2cbc37d8baf13420004232866d0ab22cbc37d85390b4a0d442938673117a12bc34c88491362286c5e684c70f0e25e43cecb1f0156061c42247878ce6000459786fb0a4e34fc46b84af0d32212450d86bf0bee2f344a9887b07c613542578699109e1fa442483f918420cac045809105021ddc15a80b28a23144444f475f8bba2544551424197a60a2c6ac8a2f00c2090431e472d806a2a7a382c1931c62112c52245119e3e1442314c58d1c623b8c4a6461189321a62288c88308f311e445085110a2f226c788889c8a2300044418559113a318c1fb4479800211e444d889d09971bec42043bd87c60ef4609447980020504147809d113a0fde37d8b95156a3624446889511320d1417ccf4317c5050633981870282212441041419362227437d8b95156a362444688950f362262014c02905960b14000814105f2))) (q (q (ReplayFast.packedGroup 6 0x1c744038a4909b20cac1f183fe95e3091c74a49178886245a434c6f715e1047e08f8bde892b12544344cd18cc638522c1c5831ba531b63308eba846b198c11a485f8cc6217a52ac66314a90c861908cfc98d3198c6d84ab18dea2ac2314c4cb0c51316e3308dba812f114c04b412f8cc604ba3ddc6630f751c8622e872086e700ec1b9479b8cc61e6a625c6811c411576225855c974305346bc4b538bba3342592cc3911b1284e0568060939704e418349b99c7232fa4aec1350126030a0a0cba1018d046e25585cb0d2902ce05981410002046c37d8de8823702cc0a0800102361bc63788de8823702cc0a085970002373408d45ef8b2e05f4746411b92f20f8c08d89a10b7319cc6924141816600040a086f10b7227644c745b98002050437880b30b7227642f74779826a024c6cb8b3a8bdf000437880b3199a265a2dcc001028202cc2dc86f113b116e600086f1156a16e22f6c5b50a6d16e600080b3163624dc4bc847987c60ca429383f70572022c40a8b5305050fde1f18b3b05721f921b0c59d07ed05060a080b30b3a316a15cc3450fe22f244ae418f8ef2063a0a0c073023626844dc898f0166000435a8d5f11ae05043148996828302cc0008a13163624da08dc0b316ba2272059c001028202cc5af8361117902ce0008141175e0d840008141016611e45ca88ad117201cc22588b5065204d40498c690fde1c9c061809d1e220a3c45d8187025d02ce000814106c211e40398baf0de2046c05982cb117211844568329012627944e58c6882371a1c15c82b70d5a1abc76b84b5023511e61b0800102821bc4597888285731a1c15c8d7b0bda176c35784b5192d0d860a083611762000208dc5ef0b72046a1b0c47900020504039836116be2c9449b4b5f8de23622592c6f116be312c5924c598d061a141c54c4b8d0e1ab435784b50bb12d7e15b8b2598e602ca1b0c47900020504378807318960d8410680b3059624cc5928a189683178c1c54b258582232409a8093049605d417e8c6d0f590d86000814100e62c9209fc2cb0cfa0ca40138073000213cc1258175104e1dec3be878316e6272440b87970f5a30bc2a2836105fa32646e485cf027e1f741e74b258de2083405982cb1682286416088d3026a34b41258b249683316419486f1012634b45a087550bca27245af86b298b30b045a0c3290de2024c69687551392205c59d8b41156a3162625c93708f2050462580008bdb12f42f686b298e734b4591cb231419312e4c786f1156a25e404987e79a5a1f9c59d447988f205044a88000841b1a1c15b86ad0d5e3b5c2ea84b507150506000820d0282312c63988a08ea313cc3a8855c98e71bec0ea4c4b800209e410648ed92860f8c1db83bb0772312a0a0c20d000205045ca8001115a1f2633986fb0cd2163c55a88b9116a0ca447642798df62cba0b3c7c910c60d742118bcc82c71ecc3c28ced19ee0eac13c816302ce06ba0a0c14118e632de0398f72991714443d64c73858a19cc039828d013a1b1609a80930d8a208262dc00107ef1bec3344141841a0004265820d00021bec597889b07ee02740a0828e989f1194471420d841a2682288c75716e6313a106c20d117a14440008b4f92a621ec3518937107f04d4257875b969e34b2288c8bd113a00042ac85110d46263c49b8329107e235c3ad80b3059603ca5e9c09501b906c601381b093e7002413f475b856a32fa106c20d11791b163ad80c2841b265c10680730002268433986c5137302cc1658f728e5b1d5c5b98c8b126d1b164f788d7049612b46938937004e31cc42a8820895b32344c7424193da2082106c20d0506061445e820d13420a0c4cb8673131e149c69f8cb6841b025444e4073800201cc14a89f3117e1cb425689390d8a1bd42cf83d9006b00d40c98240806b22fc5e9801107b2167c01a820d06de11241a746c593e6267a256c07313e60a5445f872d0d26000417b899f0dea18143af8ab113223d1415b88f5026a2f4c35a84ad03262f5a256c0931372236435a899917ae0ca40c38c5b0a4e255c43e8925095a1f943f787eb13621dac4e986c516b215042fb85cf03f603f407b849b199f038c4e144ad8652061c62d895710fa249420083fd095a126c32983e703e21c6c41187d50bee1b1262dc52702e61d1c7544bd7851635640bd8f5505ea08cc773472d80e627cc14a88bf00022694339899f0e5a2f5c49c8c5382fa0a0c0458593104212bc42787e917f225ec224820c97af05f4141808b04fe164c17b83511bb2064c1a68135104212bc73b8d2510aa213c4bd83e10ed61fa407c840101be0c8c2ab8553182e177c2e98657046e0b0c75982b109be39ba396c9f300e6267c14a88bf0e5a16240c98ba99ab228bc0e1c1e103851cb64f98991175227cc4cc872d17ad307e2cf8a2f181a06440e14c0d8b3e28bc71d806097af01cc4f9829517a70784141472d93e601cc4cf8295117e24e42cf872d13e6236403989f3134a19cc5478849143639ac42788190fd221543b5872701162f4c35f86c10bee32742e685270ce6255c43e89250a7e14f40b9832b0faa1c6c1f38d2497a7022c14a8957058a0b3c17d828d013a03042578f8f0e512ea64f98999134a01cc4f98991052a22fc1948a13163a23623d1c0b10f4625ea58ecd5f1a2a23d24f9c0730162000458e86f1175e) (ReplayFast.packedGroup 6 0xbfe059896a85d706fc35a82eb05eb1bec2658ab517dd0bae0df80b3125a25bc4b38025016622cc14a8673004e132c4b48c8d119a0a6e0c081f1804a04d413f8283056a022c47a8b23019106fe4b580b3134224dc32086450535069e2598ef4834b1bd4662418f84a2272a09cc243049618fc2f288d881e7104c2a4865c81e3063c3e740d98df620b205cc5330ba62b3a03dc2c103ed019e2f18cc680870b045364025804a019c03d804312da2cf445f404380f6019c01282f7008602e422f8b3d17ee230205cc6b5116625bc2bb895112d2197c06c4043804a01ec03382f70d2602e459e8043117902e635a82f7116615dc4b4865f06d23a444b5407b80ce0094449889f110601ec1c788a080f7220c03d866d0b3a227203dc457088a03c444b4067804a1ad417b806700f602e44b689a501320a0c0798f5f192a0da425d8f5c81e71ad42238459192a0da205cc07b004a1ad417b80b912a20da4079845f17ed03ce66f8f1481730094033807b05ee010c4d0407b804a019c449889f1142364c44b889d0dde292c44a813d01360a041608f7d156d019e01286b505ee1a4c05c80f300f6010c4b68067037e0da2033c09905061ad44f184591ebe25ec64a818511b2092c0b6899912ae21f43398991034e1734547878f0516212442a82c514361ecc3c886bf179a0c0c0ff82270b5e135c033884c80871ad413c83690cc2010c09c8f1a80f703cc34980250d6a0bdc03d83690e0e19840d2896d037f32542238f5e834b19ac09cc4531e8101ee07980b9004a267c4b5846501323d3414182810ce61a4c35a82f7132e1a8c39181810696196c1f781a705860a2c6ac857b058a0bac03084f10bea1d0406e807b0a36124434c884914363c1c35f40f381720094449889f113622742658585112e382c078cf31112902e633980250d6a0bdc32f80b906d203c413c80f312d9040e29385410efe1a62079c0990506278c46c8c8d1ab903c605c8095143e02e404a80f113c2235a078c673095902e60128893113e222c432865f0ce622746d6888d014a225c09e84a901360a04078858f1132149c6df8c8d0d32172c05c884910aa0b2c50d87b3179a21145bf40f18cbe382c44a8345099e13ec02e8808814b1bec39c402982f6307a00ec01d0036158a012c6b505ee0094320865f0052227c64a899901563d7c22684511b560a3c1468987127222fc04a8195143e264405289a51e720bd2052c957124a21f45fd4029804a198435a80a500523c4402140a5804a198432286410d6a00a40218585099619b433480a50aee2d2c76d8453116a3c4c4b9891b10e6250c4be8bfb094226dc4ba884f0a621fa42b983f90c36384a052c6450c82228444b8bdf094226dc610884f01161fa42878a1f1131010e7578bef08a619ac33686fb0b360d345564029913a337c4bc40258166227c000802901e223d40798103164a010c05989990cfa227c4cf800112f600943a4875f014a1b0450487ba814b02cc4c88329068a0f8c33e8957124a21f444f84d7014a1ea43d587a10fe2286c4e4881714d62f8c73583f9073a171c38f40a58166255c43e807305fe069412380a50755009633e80b3113e267c0008073117e20dc3d48a1b0d82131c012893907b2118c1e4402580e602cc45f88370f561ea4125897b0cfa227c4ab892510fa3cd44c8802504ee07c2079c0b3133e00042ac80f31272161c231809500660a0c0098d50820702cc44f8001129a02cc4d280f111ea19f401480b31332227c492887d000201cc0818821037e04e44248855109e22fc50d87b30fd2206435f86c11cd617dc1de8c1307a22644293832b04fb172c29e40f18166267c00080f1134a0adc55840f18166227c000802904fa0bac078855901e624e404a895881e300a4059889f04fa0bac176806100021d04297897b1332018c3398957124a21f42798073020612bc41081bf01e204ac4248855109e22fc46c8a1b0f661fa450086bf0d8239ac4c885f7077a136449c808b12b114be33980010156113406d8039069a1e1c3cc427d8ce602cc0008073165a25ec13e80f1904206fc42a8b6b117d00a601482cb11ea1ae433082c50d6a03c46818f3919f903c635c8661058a1ad46488eaf1a3233f2014c029058a0b2c47a80b3113e09f4596897b13722694339882110aa1ecc2978b7b1e6a22fc4c8824b0f1e0c1c0788e768a5f02cc44f89b9134a19cc41088550f6621243f882c5165a25ec4ab887d00020b3c4cc81bf117e3ccc297874d193906fe1f18749037e0ca44fc89908a5f19cc41088550f6602cc4ab887d0a5e3cca13ec8d9056a3c7413e4c9d87c639d46e384288a5f19cc05986bb104221244d883e3124a21f473a80910e2614bc0c4856080530b2c47a8c9d00521ae433082c51a5233f61468cfd0c8235145968c8312e535163208c83112d34a601482c50d6a340e6818d19165a32542658f069a332274265889e9a073abc5968bee99fb25f405588a097af04140438bb69453197c4cc819317ae28a267bc449069933d614a8c728aef15dc71842f5823e0bd2675c4531e99337e2298f5e8c5318a43838ccc993b3ce4648cf7b113d2f7e7578eeb113e30f444642af856e1a1c09c804117be022c142816d049a07f42e181cd0d620abc24880df01f52f7e34380fd01ee124406f86b1055e170c64844d9993a)) (q (ReplayFast.packedGroup 6 0x22b445b88bb099e0d1404e87f51bad0bee14a8135060e2ecc3d5802713d61b2449841bf8206115c00d8d9b037e040c22b801b11c622f447a8103004a135c14a824b19661cb43d641bf8206006c012845711c606fc50088bd05f6061c147828b013a0b1449b88d7004e04d441b824b16ca1eb40b687571b8a0a0a17dc02505f6009c49b42fb9402235c09a824b1ade0c1a0dfc2951179040e0df801b004a02c435a82f705f6165c1e889651bd205f40a18707052e141447a82cb06021eb43ab8b6d0506022c1618103019114160be89650286165c141808b01620a5c336846b0a0a0b141768301145e1eb40e58757192514166138a2f1d250f46059865f0b2e02c435a82f71bd219b4383846b052e3c641e842fb837e006c01282fb11ea0b2c282892d12ca22cc0a182950a1f0c043d6875716de38da282c0b30c8a19cc7b98295143e2e9445b42fb85f6141449689651166009c0a18295140223341258b39106d141605986450b710bee16282fb125a25944598027051a050c14a8a01013a23341258bb285f719cc05986b905f602cc78c8875128e24c441f88b685f70a5417d88b7094228ca0dfc01b037e009217fc0b3117a197c5a78996837f02c435a81bf0b2e37a438286fb1b9a2fbc17f41bf837e22cc45687c9117906fe0df88e312d6254c49b887b107d06fe22580d90df6362206ccf0505fd02960c38c68803706fc00d80d901490f4e01387570f8638dc520835c81b3107435a82f70a921d444d040a580360294460897d0d6a3bfc49d899301b2262401280b113420a5c267843513360d146fe805d058a1ea448a40d9814a06fc2878024814b006c0df80a5131224ec06c897c8787092c5ba40d9804a050c013829501b20b145be809d1b6e07c206cc0250286009c14a828d051602746db818707a6031a052c01b037e066422b879d01b2268200dc01b037e0f0c35a82f7014a15221e1c975037e0f0c45c85051e622602282c4571d46263a1e1c933004a009c14a89750cc202944c08143099e3774162828d013a031c3ab880d0e210296052898e86ab13f4407835e8207007c54f401b803606fc01283c306aa22b408184351269040e49786730ab2040c79e893087871ad417b85050a9202c41e18dc3117514162ac834d1aca111435a84d907da14145254355803606fc01283550a1e15bc21a88b71e6222d22b7c9771e62260a287c0b102060f0e38280d911790d562ac8103004a143c09a85270cbe19cc05883551e621b2464188b51092215414b859d13620f0c77881870d7615821aac025016225cc45b8345052e16742b788d102f20d5454f456f8a4e197c547884910aa26c402e87b30abe1aec4f2450f930a3cc44bc410388ae370c3ce401b8206006c49a81bf0d6a0bdc2b7850f0a9115be497850f1e6224c2287c0d9126d006e01281bf0036009c14a86b5026a0bdc52585490ade05d4287456f85ee15245258b750496143a2a4c4450a5f136478d834c8a1f1bec26bcbdd11ad006e0df86730036248c48d80a51e7a247200dc025026a009c14a86731b6e2dd400d824904a20ee4027837706f20dec4a98c83014a33ba00dc135004e0a540f8809d0792031c00d83d391221d6206cc45701b107c6146828f058a061c1808735035d040e2ac834d0ce632340128295037e1ad4081816d03e224dc464827f014a0ad426c893111ea3c8449741f1837e15641a681990d6a07c4222879d09b10f2609a82950ce6376c5d980c704a21d544f583c90d2d07c601281bf0206135c1e98025004e05b432f8559052a19cc09a81f10a1e1b2443a891d0a5d07c60128295033207c4726452f868a05c414a81350a1e1a5c7128d6b0a76172c3e78c0316f21c4c28dc0a10855143e424885513621ecc63a879a820715641a686730d6a135c26c810312623cf449744d9888a104e1f6829b9aca318423e8d4c82070f4c339829b06362474254810287a70eec4a18b49128d0a6e09a85270cbe0a5414d801d1ee232c214dc2950536104c4b9809d07a63bc226bc5590332115c3ce4413804e0a5409a8b75018e376c1288755102e27ac56f83c99c4a0ef66b585cb1bc90bae23b83e908490a6e1a280270a4e0a5409a8b750492094414d849d09620bac3a9877b018e06bc0c489d485d7197c4d88a1b0abe17dc6098de517990a6e09a8027052a302c424885513621ecc393879b1e66031c0c48c7e837f06fc175802501621ad417b829b0cbe0ef4235841312d20f2431444138cbe104c4cd83c91341104e0588413131e260414b8f188827198432f8645033202c435a82f707a2128478c8eb50652071a1e8c98513060f262ce8193153221bc304856e853706fc175802501660bfc496896f12ce25940a1859d004a02c414b80b3053623340bc8a9d06ab007c0f8429b81661734547884910aa213c4d887b30e4e0f0c40c8301030e064c1628969051a149c61b809d0a7a0d5406341bf85d606fc1e48641004a0f444b7896711660a6c4b243d1804a02c41e88993118224ec05e884713110f46012864507a222e445688b70652128475a43d1852a0f4478c898087a30a541e88f1912610f46322832915450f2601282eb016625bc4b388b312ca19cc14dc3c9053623321e4c2950b9a343a14dc025125a22cc14a802705350bae175836105d60bfc32f8f0508960ef63368e310781) (q (ReplayFast.packedGroup 6 0x261c0a18cf90f5a1d5c5b98cda8353006c02981fd11b206a4167c3ed1c32069c34787e083fb026c5dc41a98496006c49c802512f6009c14a89a512ae21f4492813517660c1c05087ab0f5a1e344f5875716e603240b2cab31816381c6b585d101ea1f5438d816f035205940fe41c3803624e4012896d134a22fc4ab887d107d03c624c83e51841014e0e1801b00a6261c4d280f111ea0b2c778829b8036096a078c0f10385096e0b381628387006c01289a51322014c4c388bf12720a540e18ef1083a009445f895710fa249416682cf058a009c14a814304b61eac3d689eb0eae2dcc75e825119b5096e16682cf004e0a540a188e518223af43a688550e4e38dc76080c68387006c4d28053130e3cc44bd40538036264402988f50536070c4b682f702f20b0c50c417982f228b20e1c01b134a24e401283291a29059e4cf81990d6a01cc32f8c951332064c2c4816704b6070a14dc01b117e006c02988f5059626444d28025052a24e419e896d026a0c043d589eb1816124414d83ed077b11046a7429b92ae21f401286b512f632540138295059619cc1808ddb0f521eac50d89eb179a38946058477083e195414d433d8036014c47a8025052a31cc49c405380a603c600d89910036269408180f102c62b54012899f02ce0bae4cc865f196d059e0cc8dab0326162450981e10c2903c60cc801b134a19cc49c8957124a009405886b512f632546af88d90b9a2a3c424884f1362286c40c8bcd0d7e13540788da7133103c62938e6b0f362b7c2fb853d02e60c9c0784103803626941628b7b13320a3404e810302c7370c4b641038cbe19cc01280730d89014e00d88bf134a009414a810300a6107449c82eb12da3a7c220813506021eac4f58c0b0922353a081c2c500a6107400d8939004a22fc0138991052a26940b3899905d625b474f844102c6267c17d88d903ca040a17dc17507850bae4ab887d107e00920b3c01b134a1074339893912ae21f40128c8d11b20ad460e883f12da3a7c2208103834e353a029c01b117e006c49c89a51322040c0298025052a04d4180885712f61ad464a8bcd09aa19cc35f8025004e0a5449283011bb61eac3d9842313d6059c17d8e25156614ec68340539322255c43e8925004a014c3d4884919da38941de8ab280a7058c012897b0d6a325401387f100a60baa0b1c1350049014e50d8025052a19cc49280530f561eb44f587571c4a2acc06385cb084635ac7664053804a0a744ab887d124a33b41e482cd059e014c41c8a1b052a19cc05089d50846108429586bd0e5617f40b188551c490bae012897b0d6a3254279895710fa249409a82cd059e0b1401382950ce60bec17587ad0eae2dcc3e18cdb067a0d7a175c673004e0bec67682ea85f70c9c2e5835d1a361a5a175c2cd059e01741af87c113d6389460582eb1bc9040e00d8939132200944bd802709e626944ab887d068a040c17d87530f521efc1ae835f064e04d414a80c7060a028c124833d84a2017217dc01b12f624e44d2899109e6040c35a8c9514362f3426a8527068a26c42af85f70f3606244ab887d004a04d414dc027052a0c046ed87b30142392c0b3410392f60d1443e80250d6a32540138957059e0b3408187a90f7e0d741af832719da0172081c3450a4e1fc44d8879b0abe062435d85f7084a0fa41f58e4b06ba1f0440b853d0b96300a02ec7370fb60f3a00dc0250036040c17d898900ba0a6c47a833d0d6a0bdc6f48f690b0625bc78180b2867b0b2c0588b7110c61ecc4d0829719950a6e19e85970cda24ac14d433d8d6a3bfc059838512dd017608182fb00360094460805d067a23d4165893b052a26240a1850e867b23044c4893b0d6a0bdc14d857f0a620cf44b7844507da199c32e87070d222d4c776433d828621fc4ad84a30eb50a6e35a8f03016625bc222829a80bb009414a810305f6262400d805d11ea2dc41658e0080bb1ad477f80b312de26241a5805d133614c42bf82f70a0a313419e8aa509ae2d4a19ec33d080a38ac32e405d92fa133c35a8eff1276009c0a18345052a280402e88db0ea61dec1258d3a85f7040c00d81bf12de115c47189a0837f1ad405989a10aba3bfa081c01b02060e140df41f18bbe153a0dfc1bf0206006c01282fb07a223d435a82f70a5e07c21e8c6b505ee14bc1e8429b87da0d3414d43d18d6a0bdc1a583d10a0b15fc2988a570ae61c1c30d8eec89af1a4450143d1826a0f4431442fb837e040c00d8025088a0bec47a81f1859607c445b8c6d116907c6165834b03e215fc29885730bea135a0f8c29505961ad45f785050286332c6ee87ad099e1d5c4978e37004e022c6ed8283013a05b40f845059262009c14a82cb026a318c6ed42fb888a0d2c282857f0a6215cc2fa82fb09af19cc35a81350ade0c043d487ab143627ac35f8a731e010bee22282c509ae1c1445a8a01051a233c04e82fa8e0b19cc2678d3d14a2375a282c505088a04d4314c56f06021ea43d587ad0f6227ac3ab8b73102232c43828629116d1c1633986b517de286c35f8bcd0952330476e869d09fe25dc49785ab1cd63122314c931004e280479f8d3a8adf0bdc14a8f0f18da22da282c44507a304d416283d109ae3cc436488b5125e21540138da30519135e45b828d1402027446882fb84960bea1e8c6b517de0bdc14a8f0f051a) (ReplayFast.packedGroup 6 0x389434b8d6b0b961f5438687cf0f161edc3518b1b117a009450687ab102e1ea450d87a1131e21ec491867d0596006c1a88997037f39ac293832d0a8205c40ef8cd28277021417b810383da0b0a042c2b500362e5446b801b172a26843398b1b0d4622f4256899680e7006c01280b1052a02ec45e4023803611845d7801b08c200946b38b9512d60bfc0df401b9432009404289390046261c00d8073083a255c43e8925056e38e416088f511b2040c0e1813f122a1ea43d08a1b04021eb43ab87b10cfa050c013824b166204ec5d9808d03e5080633e80e109a6191c15041f3976e029c0e8874b194e0a7a0e1c295027d040e042801b056e23d40118939004a0bdc4b68001020633d445f413f9b8622fa011c01b010a008c09f41038d6a28a207ac0270205008e042801b00e6107407a80230386021400d82b711ea24e40128c7303e5070e04281af804a0a5412d88be8047021400d82c111b20adc47a8e3900e606bc717802513ca1eb43ab87ab13921ea43d08085132204d433e8073083a24e44ab896d0652024c4ae80c907fa008c329829f054207445eb41af803601cc20e8085004a0a5445f816701eb25b474f8e2c81df0b2c0e1407380e606bc47a808512f603bc790898681df021400d80ef01ea07ce45f875f133d03d60d788f505960214012813500e60c043d68757003603bc49c80271a5a03244b6808b0976267c51581a480e703bc35a8085192a009414a807301ea22fa0f2c24b1f0906be00d874f01df03bc6e181af11ea0b2c0428991127200944bd86b5192a25b4039809316761fbc3d989e4835f006c77280ef804a02140f98987117e0a544bd80ef1e4223d2077c085117e07cc4c3801b004a050c4bd8de712721ad464a80ef133e02c42388991004e0a5434981af0206236420785e5128a07942678939117e009c4cc85a7068a2d241aa85f5078a18e460e82ed04ad06be00d8687010a22fc012814312f6379c49c84cf133e009c14a80b1058a1f6471a82930136061c14289cf02da2b940d786b10f06124463341f380361ad40428c9501de24e401288bf132212ec0f988f50596080437a8027052a057c46c813502050806042899e83e7006c04282b7027f2ac44cf40ef810a22fc4c8893910fa249400d802512da00044cf86f51562083416088f5027e2362042c0851b86021400d8b6912d602cc32f8435132d02160778085003607cc0d48201116507ce0778085003607cc100c6b5077e111420989b5069907ce042801b1b16009400d89371ef223d467a896a810b021400d80ef077e1ad40d488b303e61bbc52541f387da11147058a4b09b20ef42d241a9816622f432f8f111175021600d83050dde03bc52582cf060a021400d8025040206a447a8201004e0a5467a896712ca050c17d89150f5a1d5c0f98e3685f70b0417d88cc840324b4059865f1e2224d20d4c687056e29b410081a901650806013829512ce25944668143020506a60138687056e29b432f838502863c440d48200870b3c444c14305804a03bc042801b059e0c1447a8385073a24da1dec5690cba1a7c6a7439d888a04d41f68295004e261448a8ddb0f5a027447383d2870b0a5449b8c7312d50c1615b8305088a0fb47aa809b0e450c1649b898f130a25ac0a1829501660ca43218645050220ec045872716610b3e07783bf003503be00d802501de0c1447a8d8b117a362c1678b5f1b260362182c2b714f637bc06c40ef810a006c0128f7901de23d20e1ce0118e103be07781c3115a24bc14a8d931e4224c20e1c0ef0cfa070c18286ef070a22bc43388ab116a22dc3308143099e31c46f8886310c212443d987c51022057c27e8391114a0f2c18182471e2222ec1a28b4917a210b42fb8c8e870b009c09a82950402092c1c288d11e42233a1c2c6ef0cd60b040af840d05010c1645e81c3059f0a5414dc9851e4225e2100c29519160c120e1cd9301dd06a612588d482cb25d408188ce82bf0b0456440ef8162057c077846b02c905a678080b312c9059633e86b501b220bc5f780b31166258c4b28969052a009c2678c711be6330c42f415f8d6a3c4c059892c8207092c5ab882681df1ad406c82f5016622cc01388b3052a259c09a82fb18722332042cf7b0035014e4ec896a8037006c4d2805302060214012817d050603bc7b9809b12d9040e081808481eb0e144b640ef8536021600d88bf010a23d40e180ef0596009414a89e50f5627ac1f6801b134a3bc4605898709220ef2077c01b134a021447a8939117e1ad44bd8c95004a0b2c01382950ce6255c43e8925026a27946ed87a90f561eb405087a1143627ac3ab8bcd0d7e032426a86731566302c1ce85ab01de1f5415182a102d21c6a042c01b117e06a40e18025052a014c00d893901ea0b3c4c38085199623643d68bb90eae022c71b4085804a04d414a801b134a20dc3d68b730eae1eac4f5878d049624e4013895710fa24946ed80c9010a059207ac01b12720094013829500a603d446c8bb9026a022c418830081eb006c49c802512f61ad464a8027052a2694339895710fa249412588370f521eac3d68a1b0f1a27ac3ab8b73179a1afc26a815f04960a5409a8bb30192028438d833d0d3a12c407a87d50b5e080219ec5d10b921f520d4c01b117e070c02982c5003624e40128027052a07f446c824b0352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x401088d9013601ea010c0d90046261c0128135017200041fa801b0042027c07789af117e092c18387b1102200d42488a11035100d605980350d6103be0118987017200041fa801b004a0adc47a80ef03533a7c0cdc09b1ded00860128135017200040118957124a006c1a886b5088625ec64a84cf013e3c8447a82b7135e22fc1258175060e1ea43d587b114361d9c3c68811055e13f424b839109f60f3424887dd00421ed42e1867b03fe16bc35e416783ae17dc3b840d98046267a059c0b315c902f601d88be81670fbc6a74041803602e400084550976026c6f040358cb22bac45840218d0e0adc35840018036008c4cf80010b2202e42ee80be80030084011896d133e006c0128135012600d44c38001094619140cd8b9f07f500d6012801b004602e44b6899f017a008406c8ab1056e23d416088d902ce0f640cd86050dea024c09a899112ae02c435a82f7006a25ec0598999035e124425e84b50d523acc2d481a905fa1ea43d587ad14361d9c4e487570d8e03f4094867f0bf601040228c80835f1bd428c85231542137c02b807d15ca18ec35586830c2d059e1ec86f5026a131c0b385190f561aa417e81a98486092c31f859f117d066e35a865f192a02cc4cc416793921d9c279809312ae24942638519092212f425a8bf9025203e407e8eb301ca01142d48c2c806b008c4cf801b07b202f405c860515620adc16088f511b2059c45f859f0069059e0128093026a0f8c011895710fa249400d835104960bf43d487ab0f5a272432a875707fa0e5c33f895d197202844ea8777064207442e385f90edd0086011899112da036405e8023133e02e400d8025026a024c18087a90f561eb44e487570192030c0108987195a0002010c09d1392286c049895710fa24941a886b508921814558897b192a1afc15b83e317f2299c05088f5072e126c3bb86550bf217dc4ea8999004236ac45f40d98172008c4b6899f004a38e455889870002191435c8093187d02e6014801b02ce0cdc01189a50172261c1fa8025033606a445f829501b2332c3d48a1b1dba3a7c0d1c09b082d03660128023003600a40b3819b035222fc14a89a50172261c16588f503fa23641258cf90f5627ac4cf85910952036434e419b804602e44c380290036110c4bd84cf02ce2694012814309521c4440589eb0d3a170c4cf8591017d059e01189910046059c4d280b9130e066c778802311b200a401282950345066e011816711b2066c01441a7922e266209dc4550cb614cc0d389aa8173008c09d801b005211544cf83d90b223d5c0d780b9034d06be4658581069d06a62cc817d0136352209dc0231322059c46c80290276068e0bc88be8277008c4d2813b0052059c46c819b034623d400d845507ea19cc0128a0d0f521eac3d08a1b13d606a46058d6b1c4a12c40d7892512ae1f3c43e87cd044e0a8c14f80e3195106be01189a5004a28343d589eb181612c449289571c4a35ac1be87890f9e1ee440b87a914361e8401483f50ce621f400d8351037d06a635a86bf0d86197c3308c95098e266474f8bfc834700a4011816702d223620cdc2cb11ea05a604d8f4e82cf008c4d28a8f10aa1ecc09d8029004a283c09f413b804600940e18028813f008c0d7402980462694012896d0052261c00080bd1e3100a601189a5005225b404f8025017a3dca06cc5c3017f061419d40bd8046009414a8167117d027e011899f0ce6006c01286b5059623d41ec809f18a622fa04fc591052a04d441088550f660c1c121824b11b20ad41054029804625b44d28029130e027c01180bd117e059c77840bd804a0a54778409f804600044c386730d72320a014c02312da269404f802900361124011896d133e0f6401280b305d500a600d8449083a008c4b6899f07b2264416282cd0166266405e88bf184e00a205ec5270cbe008c339895710fa006c1a88025052a04d44108093095e212442a89b10f661c9c3b58ced060e3ccc07c87bd17ae0d1c05f81a30ac502ce1a4858715f5027e01189a5004625ec1f185b90049021622d8595066e0dc400380051a9101ce5228073032d008e0118a1880e7291402d823d14a5008e00d8085089e359c04f8073056e23d433e82cb05ee008c01280b102b2006c042844f0d2619b4335859b0b161a9c0cd8d9506c6359426388bd052a332c3d489971436197c360409f8046006c042844f164e19b2042c01b010a16840398d671afe116c06c4085813e006c042845b00e6008c15b866d11ea166c14d409f810a006c01282951b5a22f2042c073010a008c05e8025052a02c4039869305ee0adc7bd88f502b2332c077809f0f56258c24889c90166024c5f340bd8d6a05a2042c1a9116501ce00d80730b42021460280bc810b006c03985a1180a006c01280b100e602ec6e88084817b008c00d86b505ee25bc05e80b3089e3c6c7814073827601cc5c2801a8277006c35a802305ee1c1c2cd8c0500e704ec335801b089e01cc06c413b8046006c35a82f70e0e166c33686b500460bdc383801b089e01ce0398085017b1ad44b78eff016502160118025010a25947988962810b1ad40598f191e0101ce011801b06a2009405886b505ee0a540e380bd116601bc45b402380362ec4011801b1a4e009400d8b9507ea01cc04288f50cfa04ec4d0892312a6263c50687ab13d6) (ReplayFast.packedGroup 6 0x83c6e042a395860afc4c3422d858a000405882a30d4208b44bd82cf8db60a346ab86d484171b7436986d5041619ac33485010c321aaa116c2a3045a0b1416382ce85af1b542638a22859f00043508ac305ee02c415f898712ae249443e899f02861b7454984eb0daa1b4c4cc806300ae13a43018ae50d5a2a54160849111b2024c02588bf175a02744ae87530eaa1d9c4eb816f82de06243a342bf8db607d2155c6dd0c461b4a151c01712fa269400b82c513420a2c37189d9059d08b61628017045a0a8c4d088f3056e0aac36d899e855f128c07c42ab85561b4c76b86af0b7e2522151c017045a0b1415788f505461b8c0fa42a3802e08b416282a3002e2692157c22d12fa23ac151c6dd056e312c76b86ad180e3d2a116c6810d1a23da110c3b9055d071e59d82bf0f7501b64a1806c813f249443e89571d660e345244019945e167431f40178002005c04f8671003223e416382c9134e000411688f8836f2e5417a84cb0df6362449e899d156a0a8c4ca40d984ae18ea00cc1c7036e027c33882c500320a3404e80d904410b3e14686690cd610cc36b823f0ada065a110c8b7117a12843718dc11b121a642c2859b1172213c45d8df7115900660e381b7002e23d4163809f0ce2255c4c388bf0286128414a869910aa1ecc0d28018838f06dc1628017038e088414686e5013a19ac23080d9046d0b2e02d80ae846f22f445a88ad0996362458988bb08f222e2110c23711e90836121824b0c76179c46c41c7836e027c1628e0509c613cc000899f117e2eac14a86d70c0e071c0dcc4e30cb20b7471e41b7813e0b1433880b116f60a2c146809d05960884106834f030e0fd44cc846d12f6261c6ef84a101161a641418849037206dc0be8e1f136226443cd893884430a3404e8bcb0d121a2c509819905ee02c40258db30441012e6138eb3133e28bc1eb804b005e056404142cb858a027c000801705ee0b2a166c4e7015d07ae2798e05175607aa165cb7b059636cc3728b1b1c0a265c4bc8b3f1bd224dc23c898e859713cc47a8693175607ac11bc23712f507ae4cf868b0d123acc5e581eb051a06642718c2714261b5c51781e11432012c08582c30c32085a157c3b71b42250a14dc6e90daa1b4c2738ce0813f005c47a82c70592027c14d42a388f225fa14dc001134e23d433c822d845a262c0a184a10d3228cc42788530fd2204414d898b0942257c440869305ee107435b893d14d21c7440384dd066a345c0458329143e2652116c001134e23d4116829b92fe08de1f18b82845b000455a86fb1345027e00b88f505920b1c162828d013a027c06cc29501b1071e04e80d8813f071c146809d11ea027c33c822d046e22d445b825b8126377a11bc0b1041908b6146809d03ea1b8c110c0b1117a08360de80d884170a2c14686d50da619a43358d63024215b423584ed0b360e2430941f5851a1b540efc4330cd5027e058809f0dca1b542738a52838f23d4000887d12ae04d40498cf3095e215442788530ed61fa440880fd01f22fe407281c7130e02cc27f84dd00d21ff20e3c4f303f9070e4cc83f502160a344bd846d069e391404e83e308560fe41a2832306d624e20d2c29519f5042e779817b14c902f6121824b017a020a00bc2c5002e0ee44ab810b128e050c04980b2821700044af868d07720edc04f894307c6024c2578e750c822712083c489149d005e09a801680f7027455e406d923621cc524402b8956077a00bc29d058a000405881a500f60a5404984af020e2a2c05987551016043c27f828d013a030400b806d160a08b4112802b124a22ac0de8926805712bc0498a8b101613fc3aa80c100da1fcc059810b07c6377c26487ed0c820cf45f1872f06ae00aa085c0930002042c2e885c90386019c40141c390aa213c3b587e910262e5c19a8ca103ea1d8c19e410b895e024c34e87ed109e2144325831f0c9e0f943f4877109ba32bc52341078002069403d8295038612bc04982c502160f8c5fc8d250fda1f943f786410cea19dc2e887f10ed603e4083828d013a083456d410b83da0b1408541bf8f8e1d82085c1bf157a0a2c085813b0562046407584890daa3be45d5413b8b7e08da085c1c7041501ee257809302760a74000822101b2042c03d420d89b62f8c400831d0f69082e4c38c2312f507f65d58ac112f5077e2e8869c838f3be436941c38d1a06fe461898b13460d844d341af92f636cc45a41a5800202c40d2829513de06a646e88d9037a22920d2c2c5034a1eac00c8221060d06962578093000227245458bf9095e1d9c4f580f91042037c3388ac711ba23444678ed5158100662578093003204ee18387ab01df27244f58c328033036400c84af012603bc42a884f0e4e1dac3f480c901fa1004035839b1aa503be06c8019095e024c410869d17261fbc393876b019203f4035839f1aa50366362864b1a6d01ee257809305ae1e9403d875519620324035873c81672a2c4058df8813f1b94560407b93d6019c4e486990d3a2fa4673867507321c5a033c6770c21010664d867312b500d613a81d315ad009601881ca80471a1425a81a48043019c359401b849622fa000ca19004a02c400d8023017200040108035066e03642ee85910aae2b3c13d8533128a2efa01ac3370976115409d89ab07de28145bb40218046264402080230172)) (q (ReplayFast.packedGroup 6 0x86423983650c7d02b61218063094624944ab887d012604d41c683a5075e020c00f80c90eaa2ca43b389c9055e03f40948b9301ca038c1608b99013f236412381f903de16c4524401b8486000401f80770d42267c27582f701620fd42748ae509821ab41c18c190d9e0b04025801b11b101ee3578a9515ca0fc4274848f0daa0a9c0744077930e024c00580171f0101264e3829a807f024c000899f007e1a8402484e117b2008a024c0010d4201244bd8385012604d40058ae516320cd4355860307be124431d824300d70bf417a87aa804701241a7899912f60fd405884b5004613847198a950176264436882f3138e170c2f286190c3a01dc46c851908de0dbc1918a671e2e1fac60f89d3174622fa024c38500f6138c5618cff05e62c6425a8396807f267c492895710fa024c09a800b134a12bc01f897b07c62fe469b87e50fde028c3d087b30e4e1dac17e80c901fa01ac02486710d1a2e2c47a81f9073e1c5402382750e620a7c10e87368093002c09a89a5095e024c4cf803f12f62fe43f787b305fa090c1f180490c0e1b4c17789c711ea0f7c33c863b0b862e2a024c135134a12bc049899f007e25ec5fc87ef0ed603f439380c900161ecc17e806b05560f8c69b80a10fca24944ab887d1c8a2664024807b11ea19e40728b8b03f20e7c38a8b9919b901ee60d82ef1d5501264cc899f007e391409a89a5095e024c4bd8bf90fde1dac07e87270192002c3d982fd00d60aac1f18d3701421f94492895710fa0e3402488f50cf203945c58b9903f21cac13a87148093267c01f89a512f60f8c03d8d36807f01242718cff0d163acc1ea868d11ea10744d284af124a255c43e8093026a002c01f8607016a1b5c45f89c7041a018c056403f89c633fc3458eb30d1a23d420e89a5095e24944ab887d012604d400582f7013e271c366806304ce0b0c01f80ad85fa1eac0ed89c9171d00fe04f86cd05e2138c67f868b1d660f5434686710cb212bc121803f18320e6419d8938813f1a3447a868b0ce2138c67f841d095e24944ab887d012604d400581b90dae0274056860b1a6e2574030865307ca1d4c3aa806303b61e843b389eb05fa0a7c094869b043a16b404f404989d60f7c56082ef05e236942718cff134a085c75983f10092194c69b809d06fa10fa024c9a511ea19e4031841d095e24944ab887d026a002c0ed82fd0092170c34d884910aa1e84032821d053d012612189a505ee00fc161804906cd076e33c84af012604d43d581db0ece27ac07e839f0d3500fe2578093026a090c0f2863f007e086407e809d065a1da21cbc3f109c6277a10bcac105de23d42758063083a2694257892512ae21f4049813500160e3410b865304ea0fec3f787b30ed6019417e82470e29085e1c689a515820bbc47a84eb00c60bc42718cff083a24944ab887d026a002c17b8217075a0ebc0ed82fd0486079416183678302348210cc43f06ce0d320edc679095e024c00587a90f561eb43d087670eae0a7c094895d13920fec04783e50ab6076a0f2c2430432079446c4217934a2b0417788f50cf213ac1ef82f109c633fc20e84af0126002c17b833b13ce24e44e6807507320ec41cb8323058610040c087e5182a085a1ccc5c30bbe3b1c4c8439792ae024c09a800b0762086419188d908021fbc3d98065048e0bf21c8c5d50ff10e162f18aca86fb33dc21c40b587aa181c2c483a70dae18d44e680b486e3170c2e68bcf0ffd0906120830086c7127c7b643618bb22b842ea898e85ff0bbc34686d5107a0bfa1a3c5851b810cee3748c28866b3acc4e3868905350c7e146828f05e2065a18ec59b1b8107d634682ef03e90b762658072857f0bbc145420b847e0a2a05dccbd08de147205ac3ad0a3d00ae015806715e1005e4d28a8b130d002e105841d0002005c00589a9058a0fd405882bf05ba0a54461843501760a2c4ce893d030e02d44ca86f108d6366a16ec2dd063e000415f820b002e002c4d482c514321aa418e84a313160a34335809d08c224f43bc89951ada268a16bc2d713510cb63ab895c863f000400b800b13521a843558491063b024c10582c5051a02744ae875505eb27245fc420b84160b760058001002e26a415f82d78dde39b215fc00b0002269a155c135012603e2105c00b000202c410582a3852a230c4d382971345082e000800b002e26a435082c512fe269c3358669051a10c4145865d0ad6082c2a385ec8417002c000897f002e26a435083f5058a082c17a88f9134e19ac227893d0cd20b1c4c5814312be1aac248809300ca1fbc5a18ea480cb024c39380650191082e005800112fe2ad44d34065812604d4393876b12ba03e407e806517ad002e00080b1002e082c14a822d0d420b1400582bf059d002e146809d00021a8417b80b1117e2dec4cc82a309e60564005866305560b3636e899e85570b5c36a8809098e395a005c8bf17960004350897b184e3bcc0bd82830016267c517810b05561f4a151c2a3130e1b7c16686d4845b26940de88c0841708b410582dc860b394c6b985a108d50bfe643829285f7121432e42f5856e3dba175c1430126257455782ae84170004350841d058a02c4146809d04160b3c4cf420b80021a841f1841d07ea02c436e8a9304161b5472284c705d50bb632e848507e50bae09a809318c90b7600b89a51342) (ReplayFast.packedGroup 6 0xfd405880491cda19ac6ff8668809301ac00b804b004600041fa80b1069e01c435082cf060a0bcc02440718946002c09a809300360fd4058820f060219b43d587ad0f6211ac4e48757102210040648e7909fd01ae011898500cb008c025801707ea02c401dc6e3007619aa025c017000201941a38093026a002c00d8e6d0046005c0328347086a30f44c2800b026a024c00d8669041e012c49b4065812604d4005806b00ca0c7c04e8b470eae1eb41804065801604d4049802300ca006c00b80011cda0fd433586691bd2083c35085bb0a1501ae03280231309019601180170dc621644ec8093026a002c3358669063e163c04e84330862257467f87550eae272440b87ad05fa0194545820f0a6e360a032c093126222dc4c0824b065230bc468840102da12bc54b89888097024c09a800b117a2cd44238757131e1eb4298857f05fa17ac12588d6807f28dc180403b863a11aa015c0930c4d008e00b86e50cd619a4702846100463334265857f12f2024c49b898f0fce22f2011c001002e1b94334866b08c238140588023005600ec10786a1059e0bcc01f8049815e0c7a01fc6f1012624dc4cb898f0ef2330c097403b812604d4005801a8057008c00b8e0512f1008e00b86e50cd611847028669000202c44ec802307c60c7c04e8d37041e1a8474582ce8047005c2c78093026a002c0d7892f12ea34b401383290eaa05944e48401092212bc0af820e803712bc18082411eb61eaa00bc01b00760b344c384a300460a5445f895710fa024c09a800b05ee02c41168709002e02cc3d587f30eaa202c263830309fe0f14038803f11ea0bbc5ea8b7b0c4200aa01fc09319e619e45c1884910aa194c3d0876b053e03f4094821d03de094a015c243130e024c09a80b309460a5445f8bcb124a255c43e800101620a340e1810b013a1fa44bd80c1109e134400f802b153e06a201dc01b000213cc5d54023812604d400583010f56267c36e86e9002d006e00d8295117e008c0c98b7b1ab2271c4cf86070b1228bc0e4863c8047006c011829500020bdc01f86a1133e22fc4cc809307ea02c401d85c30bba175457289910a4e01244e3804b08da25ec1a78373173624e2025c53719c5012636a85ed05f500ee45f8999130e0fd405886ab00920bcc4e38a2f00761b442fa89db1322149c0328939009615444bd8e450fca0d146c3406587ba1f42025c8bf08e60d3421e81e1050e00bc7c640499796309414686d50da604843018061009613b201fc99f0036008c4c384a301620a5411681350126005c40584ff078a002c3d583030486266445f8bcb000200fc31f85c30fda0f8c085897a807f22fc058859f0b2624e44c883291d062c742e681a88047267c00d8295117e008c3038b7b0b1226ea011c01b052a22fc0498001133200fc350804900460f7c1368ae51da22c6201fc01b124a255c43e8295117e024c09a800b00020bdc058822d095e01942e1803f05de271c47a80630cf21a6c5c5884910aa213c32983e507ce1e843b587e9053e03f409481d9080100fe146809d007e0f8c3318bf917161f9433887f1108500fe279803f12f50196058801b052a08b4257892512ae21f445f80930016000417b806b00ca0bcc17789c7145e23d403183df0ffe19e431d859f0b2617d449c89910a4e0ca42008d2f0fde1fac39283710b9617143b589d3055604a42a080e301ca29240bb8161031a08ba032c28b00ca09b40da8261009209fc34682c280d702c414a822d117e000417b824300ca0bbc4e388f50ffe34542cf859312720ca44c8406589e62f2c719828b051a2aa40c3809d0bea180c75983d50c7e167c2c98939132208d43d1803f83fa1a340f5403b8d9e11f460c84c08037000401f80770d42261c251892512ae21f404981350016267c00d8a930c0e385c17882ef138e1b4447a8063098e00ec121825705fa23643d487ab0f5a1e843b389c90eae0abc0948b9312ba021c5fc81f28077181c2518ad112722b4c4c88551108e1fa445f880d0b12384427c401b807e261c2518093026a002c00d897b00d6006c1a7897b007e0fd4058846d1332267c03b89870946024c01d80650b8617942ee8ae511b22644612824b17f2271c45f87eb06e6274c5ac893880cb267c4cc801b12f600ec000803f00ee1a844c382f701620564356806519fe1b5436882ef138e17d447a80ad1d660b0423f88d90cba092c45f89db0a6d019623e8a9b09d900ee01f8077130e128c4ab8093026a000454a8d6d0b8617944c888d917f2092c123824f0fde1fac39389d312ba03245ac80a30e51006e4cf8001007e01dc3508987094624944ab887d012604d4005841d09d6018c00d82fd0f521eac3d687a10ece27243ab82af01fa2e4c200895d01be0414043839b014e1d2c399804703e623d417787d88037000401f80770d42267c03d84eb083a26644c384a312ae0bdc0588159012604d4121801b0da217d404f85e50bba187430c88d9132204e41238527117e01943f7882b080231742a883230c8a24e401d80bd06de0d0c00681c50acd027e000803f00ee1a8436a82ef11ea1b442fa8cff048601ec27580631332261c251892512ae21f417b80b102b2024c09a83f50d5a02b4759847507e202d404e895d05d6338c3aa8b2901c214943b389c901fa2e4c200839b0582027a05ac439087e))) (q (q (ReplayFast.packedGroup 6 0x7de46b82bb03ed086675b898483f307e44f489a108be22f410c89b5012e26844c782f71c3a229c4d1845f1cb63c1c2678edd10b6218440b87c51022087404e84290c9e34cc4f188d6843b1c44093809901ad086617b8e1d1cc224dc45389a3132e086472d84cf1dba217c42d818713d63a6c5de88f284330d3422f8aac841b2cf4106421787d60fa46018e4b04f90836543896a83fb1e6c4ee8ade83f70b9418b41f98de627a20fac5f51b0d07c6344860e83df0f845e4828e839f02ac55e400f839e003a0cbc4af0d2a214c0498725080105c604e83e1087504161a28c7a801f24344ec81f10cd607bc485890d020a163c48481971496112c48388fd12060ca403388890a4e003c141816d02e1065e47e890d020a163c48481ef121622a44828bc3068a315404e819708ae0be4481419783de23f4082890b120a31545e1890d0b1e242448381f51bfa0a2c0cb84c7099e08fc36b891283eb019c52141f389a203842168a070e8507c6486859b020907be420890c82e3150440e87250aa101262c78049147d04160e78668807f3dc43cd400f921a073c4ec800f120e073c55a8067121a003c16e8906801f0044007808b09e605c448881ef0136240c0338539039e243413f803f13b219ac78882c1121604142938c7683df24344848ac50b1e155a0b8c1710136240a0b8c08b039e24340b88669118e12842ce858f0b36242408288fd0b9a35820b8c4a107ea13cc008800f0116073c486886b11fe23ec0338889026e07bc484866b0cd2276413f803f0b0a166c45482b5121623f446f8df70a4e0ca433c876918ee34bc15781710b9617140728cce83df163c60b41cf9cc2243437180671112399470e8e63002e240c09b84a90ce61bbc6d68a33099e152448241b98efe3d620dbc09b143d042670e806f1cc5019e03382791219019e08489030132019c35a8e6313d1042608481b9021206dc627890c836f04240db8453039e19b20f5cf0d050506de4838109036e073e2c7890c836f24140378e630cd104260848e73121606dc0e7831d1219073e489865f06d106de5ca890c8213242404a81091cc22cba084c8fd120e019c35a8109122206dc4858347121906de0db890508a6398c33541b789420f8c5ad8e468213019c6b98453120a0f8c47e8907050605b42518e47036e242a033c36919d63b82025c6750b8a1a5200bc137095e024c47f88fb01de1fcc3aa880b09fe1c4400b87ef0fd21dac42782af01fa33cc36480670d32042403483950c82192c33a87d50f6a1d8c3ee880101ce137404380c1009610aa00bc093095e100409b8b930d3221543b580fd01de202c27f80690e220abc084884f18ba00ac0478017121d04c63dc87de802f0c8c482813710161c4426384af09fe0f143aa8093002e0274060801f06b223f4098890c802f2414191864f0ca60f8427f88ff087210fc2278daf11fa0ca41ac890d121203042c785311a1a154c463816d051e005c56e8187039e1d120f2c3dd0c79076e267842c83b30b4c15081090d8107262e689f4838b39ec2aa41c38b2a2d2a0dcc90d1cca36220dbcf11121906d600089710016228a0d4c45f1ae50636168829f044e1afa0bcc6870d5d05de09b84a902cb173433c869b10aa1dac3c8824d13ae05860e8824503fd057e1c083890be504fe41986ac8273000446c86f3118d042e2e68b14820b24244638175115103fe12588bc81d31a6434e867911dd02f608980ae817705f42c981ca816b0bbc16c89a900022442056c3bb1d9617fa032c00b00ca02b405a80bb11660b0436d86811db21ab435785db096e325a05ac0bb01d222d446080bd11ea19e443388af016a02b403281ed007622dc09a84a9177a28cc42a885309a21ecc4088ccb19f213fc163879481d302ec45e80b5015a111406fc6e30cd502f603281ed056a27ca05dc0b502f2019205ac00b116602b400580b39b6625aa056c8bf00ca002c0bc896c814f3a9c6f1406580f6019437180ad1179019603d80a7015a019446086810162027c78888bc813f321c5224065815a22f403d80ad0cd20d1c45d858f1172149c45285cd026a027c03d803b116e12a40328dbf0d3a0a340458855013a3a82056cdc3013d029e03d8a4b013f002c03d809f0dc625aa04fc00b00f622cc005805280f7002c09f896c80ef0d040f840499c121ad42ee80491b322e02038cec31bc501ae4b2844512e5019616282ef060223d44de87aa80970d5c1e640498d0233c201dc6e50e71008e2638cfe802f03fc5db400b800202c400b82a3002e00044d180170002269c01d8017000225fc1f180231316050c0058c5f060100fe334866b0b3611aa01dc001002e269c01d88c30002005c011898b0286002c17b80490dde0c044d486b70f5a1ec425089f7127a1d5c5b98811007e13fc33a8677004e34ec06383c7021a1cea024c001002e008c4c588591b1224f442389948077000400b89a70046262c0a1800b16d20c044d487ab01262a2a011c017000206da00dc5cd1d05005e058801700360a540de8023117a0fd4371803b063a08da011c017003602c40de8295012604d400088bd037a381445b84a30dc621641a38d8903ea22b445d88b911ea149c5a183291bee1fac427876913a603f42a0853d02da07ec13f81a905822ef4116401b801604d404980230096019400d80170002) (ReplayFast.packedGroup 6 0xfc4c3404985a61972021c3290a8a207440c8725109e383c1ff403f807e225c4f881851302010c02485cd1969012601f889708622cdc4b9898500762a9c4988345161a149c0b6853f102a1fc44ec83cf13d202745f18964807f01ac4c0803f12ca002c024890680d700fc4b2800b120e01ac2098043084219cc50c823b00851086209806b007e259400589070086262c6048207143208ee15d88d1095e0572103c6710cf223d4159827f05be1f5c18886d3040e08ea209c03f12ca002c4c28e1d007503262578ec8807f00fc035c8b70842241c5438984807f0fd421e806b0852116c4988345082626042228b0d0162010c34980271bde10fc4838001052a262c09a840505de0b0c0c08283011629140648187007d10fe6f78043057623442e6817518ae07f221ec4351316000470e866a886b3be43354429885219a4218c9850dc63874000898a88530a9c4c2410b82161df2210c0b1000206f44c544138092241c000898b130a3be46c4404996222612021c413120e2624000898716ce108444b800b12ca262c02180491309108679a8043930e104c483800116ce26241d1898b130226145b48043116e23440ba8421112e2cdc0d48aa71ca60e544b9896512622c341a283e31c8e3d0c6d08491098e108e12386190da110864c38413120e00045b38989074626145b4898b0162002c4b2809f872a292c04f440f81ea28546bb41bd833206f20a3c40f028e255220fc2fb0da1104e5a8898886030c3c353831682570b240958300882311f41c5440f944e0c441708f0a881b282c18b440b86160a4402c41978652065a202c28d051602740c380c70ea60ff63f889b11a0101f61898231022601f403043f1933e034c44e43e588a61b2c335435785a60d5c2a9410189a6040427d4179856e05e21ebc60b05ce1b5a1e9c64d0ca62e2a1e8c559188900ee420803a879f156462a43c99ce600ea039c55900e50f162ac8c6a813f156404f431f8ab20c7a1c8c39100750d1e1a3803a87872bd401d43c18aee00ea1dfc5590bd90ef66d5803a875f156458543a595ce00ea1cfc5591c890e765bd803a8737156477743998ab22bca1cbc55917dd0e56788803a871b15646d74385986200ea1c0cb8900750df6666803a86e726d401d437194ee00ea1b7c5591aa906560ca803a86930d2401d43698c1200ea1b3c60d00750d96300803a8327064c01d43598ab216921abc57f00750d3e2c6803a869b15642d3433b8b1600ea19ac58700750cb62ac8612860f15ec01d43058aea00ea17fc57300750bee303803a85f315c401d42f58ad600ea175c5590a6d0b7629a803a85a714c401d42d18ab20d3a167c5590c2d0b362ac85a2858f15641a642ab8afa00ea153c58500750a8e51d803a853725041fc429785661e9a13ec40b0822037213cc4a11519033e78580cf14f109d62288bea84c70c64189826305b509b62298a2481e319dc078426186260c6413782da84a7075c0ff424f87da111c20a42478dba2a52122c4a3103508de0bd8b06845f0acc50b8b06844f0c6418982e300b105de0ba817682cb0af465f403b80762662032c9ed01d100ee50c8065130605944b48eb7007608ba0b2c0651306089c0b2866a844f1bec4cb416580ca260c232889b0016242c15982bd057623c44cd88d50cf212bc0b2406580ca25a411b82b3057a0aec478899b11aa19e4113420185a60802113c4a302cb265c5888b0f131a166c764893480cb019415e890b0002267434086db0352292c1138199013d01960b28199167a226c4cb8a87052e0194485422f933a00044854165933622ec117890b05660aec47888d502ca226c22f8a3513d20264510830d0dfa037401985a482cb04dc25486791216253c4908879132e397c6d68b11149624d44c689770b9a05d410e869b0c9e14ac2948849109e059440c808d0a8a392c26480e508f508be45d899b0002267409e824511360a544cb86e31bd608bc49a824b004e235415a88f1177a21543d98727171a2792122c001133a27a43718996846f242c000899d129e248443c800b113608dc4cd84a1048a26345ae88bb132e1b8c18e8b37126a25dc1948bfb07c62fa432086790fe60bfc478424580163cd444d4237921600044ce8e53046e163c4cb42379216002c44d8001133a35cc229897707c6128c23389350582235472982b70db60fd44c6832907f21fac4e983c1117605d42a0852509460b0c1fc86811b061fac1f9847f13a61aac2e18544845f04f43358001133a117c22d889b044e24d414a80270a221eb4183422d8dce1b52032c00100ca2672113c8bb113606f60de8064821727ac40b81750215083640b89eb164107e62238f4c83ef003c487415d83f23d62038c15d00e21a0c4a240d3841a07dc37e822701a636244b340d38dfa22cc1168971108225a411b866b165e114c4b2896301a625bc76e885b102e08bc0678d5481a71bf415e831901a60a0211bc265119a22cc11689710a4e08dc15e896f048319cc69f423784de097452f81470dfa289a116c22d1b8108be37e83191a820af44668f5912dd08b66da86fd05ca0a340678f08844f1bf44f4421d9a6607e62e6878083ef25ac0fc890103f207dc1f6872083ef25e40fc88bd01320a0404c81f70432265c45389a3057a268476e84a910b6205c4f58f590d3a263c2e185951a8d)) (q (ReplayFast.packedGroup 6 0x38c04680f888a33cd421fc93d132a268c25586ef1352173421f84a912e21a7451a8b3d109e0a9c46188191eb110fe4d1832909561bbc25189a90b9a1a74741884f054e1fa433683f908a62cca1bdc7b906f500a6014896d14ba148a218c18b0eb9085e38983788083010410b4177808205da19ec041067910a602089c280bb010402e442180822eda190c04106410ffe0208e4a87b7010460143c580822fea1dec04114910eee02087b48773010438e43b780821cf21d5c04107550ed6020873686f701043e7437980821c621bbc04117310dae02089d6869f0f5427c433f88aa10c2127c185049d09ce02d8272849f316432b85e9067e15520a3c147144d0886245848d0cb902e6442800b118d02de15e86e1159a0c44189826b04b22c0c1e286d6808301044ab406d95c6282c5fa405187b6054c01f404f869211241b5404d889a3d7a020c0b7127e0ffc4ad83bd009a02e42508ce91012286c020895f0dc6254a026c3bd077624a405b893f07fe256c1db83b5069e22bc02684a119d2202440687f10f8608841af8b37004e223a026c3bb12520ef41a788af06f60de41bb8051009e01341dc8519077a0eec494837b06f20ddc028804f009a19ac127844b00d90ee61dd892906f60de41bb8051009e01341dc851f00d90ef61dd892906f60de41bb8051009e01341de80b90cd6112c4a18663077214621dec64107fe256c05b893f0942212c67443bb816e24fc1ff895b077a0eec210846f1696223a210c3bb077a02dc49f8641169619b4447844f001623b423843bd8cd20eee2cd8952877302dc49f83bd0cc614521a7c0b7127e0df46f4846c849f02dc49f83ff12b610a444784510cd502de1dc83b70aba14c42ac8929049e250c4ab83ff0ace223c21f866908f210b44ad83bb076a0d7c01380b7115e32ac1a78421101110fe2b3888f0ab224a412789430aba255c21f88af0852156a2b3c5310ab224a412789430aba255c1dc83b7076a117c04c856707c22f145dd88248acf026422f8f2c849f255c22283ed0ab224a429883b7076a159c04c824f082e12441918d9d19d1159e4ab8445111e159c457843f0cd9159e2ae85591252009c2ac892912ae0ffc4ad83b7076a0d7c1dd8a4a8abb255c1bd837906ee0144027804d12a6157432f895f0dc6198c525806c8abb254c4ab855b12ae0dec1bc837700a2013c026855d1c1601b22aec9570cc20d1c4af455b854e254a2acc9571b5a254a2a7c33b0cd91526221819a8a6314c405cc3ff12ae126477c88ff0172257a29dc3ef0966353a29bc4b3071514d61ea84b909f9068e19181a28a6314744ab407f89fe01fc27e452f89aa33fa295c4bd0a19147e225866a886312f435943ff92a6255c28f83ff0dde216449483b7076a362459b8a4b1296223c49f85270652002c2188c7911fe197c2e182bd07461ab21ffc95312ae0ffc2c7886911fe0004729895e87ff255c377851f1286198c4a5852707fe20a43e2852b127e14bc2cd859d125222bc21489e9111d14be6bf89568a570ee41db8da08a47119433544218cc60ee41db84208a430f6431f43bd87720edc1da83bc8a3f255c1ca89528a3b115c33545198546339228ac03b12a5144e513814b02a6255450583108a1f1bcc151450d896a0e2a285c4fd09f2045c0a9836980c225541b4863c880b118c0a884f887ef198c20242b98cc60ae20f9c66307ed04b609681f2831b19f40c641d98cfa076207ac29501e9142636d82a28423198c10841db8cc2076a283c115176906f605881bc87af1bac1eb45058cbe269a279c4f30e0d140e279870288d313cc234447389e611ca0abc4f302ad056e279815a898713cc26144c189e61302235c4f308d50566279815889df13cc27744ed89e613b201fc521007d140628f803e89ff147401f44fd8a3200fa27cc523007d053e0a7803e82a7054c01f4149829200fa0a5c14b007d137e26f803e896b12d401f44b3896600fa0a8c151007d1106220803e889b113401f4449889200fa231c463007d13ae284803e89cf144c01f44e58a2a00fa1efc3df007d138e286803e87b70f6c01f43d987b200fa270c507007d1376281803e89b7139401f44d989ce00fa26bc4e1007d1356271803e87ab0f5401f44b9897200fa25ec4bd007d132e374803e8977140401f44ad8e0200fa255c6fb007d116622c803e894b12ec01f446588ca00fa24fc6f5007d126e36f803e89331bfc01f44778dda00fa225c44b007d115e22b803e88ab1be401f443d88aa00fa1ddc43d007e0ee41dd87bf0f86286c40685bd08ee32aa230c461007d0ef61f188e0869f1a4c1a7846f127d0d3e1a783b9076e382c4a18479085a02741de4479887a00fc3f88a0710122174655804108ef050c238c95f0dce23fa237c43d007e1a4c00584a111fe33a4373880912be286c020445187720edc1da845308ca1142236c431129511464a1803f09420f8c412443f8b3a254a21ec9570dca1bfc4af800111fd10c61dd83b7076a149c1948d9e88530ee41db83b5004e0d7c3df84218fe226c4212864f07fd104e46c88d7119a23243718dea87ff0edc1dd855e87a70f1c25284fe83f71b9c0fd43cf9e1606445958a7882e7097c15d831082d7149c2e68679095e08ec7648b8b0d360f4c41188550c66074c0b9816a847727ac4e484af1c5101ae0a689fc807f) (q (ReplayFast.packedGroup 6 0x9e40978ddf1906214c04884c910223294214412f9a2209e206dc14f01b5035e232843481a3054422c80dc819f0d145f18e85150100de0bd8036819701bc4c9406b94b6274449c4037806e01ac06580d0807b24dc4b5812f131d00de067806b007a00dc0dd840c8197033c0c8803d0195033e01e806b044e071402c83090521032e054828716120182035c259079d00f60658191007a0254785806b1366035a065c40b068100f6065803d019e102c0e040cf8196119c01e80cf032203440548c0d133d034604a80d48197032c505830b006e070414380951741032e18080cf074a2cb413e818703220a3404e80a901a2032c02c81cb061e199449c846903b6269437b86a502fe0b320edc059039619941cf897b068a0ff44248e810a0620a43e281db0a33269c28ac6eb133d140e02c81cb0cca25ec3cd89910b2627ec0bf430188ca0a26256899e84fb102c14480d1038105fe22c817f04fa155428383010cae14cc281832d0db1141e23e84ec81df12bc07743a583260e940bd8341806207020e2c1c1079e00dc206417f82fe0d040e24149829e052403044f9938e1b52272c43d09c70f6427c43b388b20eca26dc3d90c69096612c8f0a891b075c0e883bc876b12b40a88316820f1154113810702960164188437f84d60dfc256831086ff12b408343158dfa00ea15fcf0b01b90ab6175865c85530954461824b052a009c1bf8bb30f5a02743ab8b731a7238da131c8c304ab05ec5ae88a304aa002c516897084ab095448941fb895a07ea12ac9a3134e393c4ec42538b9a1a7211cc4ad1a6908ce251869c821b0434115805c842b129435541fd92d6008e0118d8912d907d62c78dc083e3097462041ef8566289c72a850712a9078e26b841e8047008c4b6419d8296136c01f418f846607c2014c4bd0d55008e4b580d3120600044b8818f063a24b44b3803b0a4e2cdc4b18029119a36cc4598175004625bc2e68d3f03fa19e40c382bf11d1008e4b580d3120600044b8818f063a24b401d8b3717da258c01488cd1b6622cc125896710e20e8c79c88e90046358c620402380760d14293866b08ca0c740ba828f0516027416289c7025a018c01187fb0fee1e443c9879b0abe062c05685c704a5008e147809d03de360c52a802305d5063e01488cd12d6034c481800112e236cc459824b12ce05d40c7819d125a22cc4498295000225c418f8135013a35da0cec96b0b3619a20c7c03b12d504fe2d084610cdd0456230866a820f282c0a9822680a7038c072842880830c44189814b00b100a64b6896b01a6240c08388e900a6170c0008971043625bc6d988b310e219a4335859b054e163c49689670b8a149c08a802911260c7c14a8135004e027406387530eaa1d5c4d888170f5a332c225896305721e6c0c48040805325bc33c80d3120600044b88b370052258c5f68c83068a2ef4263884903ea123208ac66b12de0b14146828b013a061c08a8893166e00a44b1879b17822ef208ac295026a009c06387530eaa26c44f5879b12c62ef422540b38296054c12a89610621014e4b681e300a61ebc481800112e2086c335896f016622cc14a8893166e00a45308963125a12a434e896b1092213c6c4803b136220644b3879b033a2b7a059c00112e202cc4b640f7822a0c62029c05312e2000448182bb01ee095409f8a7e81ef014c4b8800112060aec0f18311042a0c62029c96d00a6240c15d8a7d05ca34ac12a831080a7041c47481e312da086c4b7867903da21c448c866912d6014c2cd82a70b1e22cc49689670a4e1a5c42a884f0f661dac40c812b031e327c65d8adf0a7a0ed41d5816d064e1cc4141870f008e022c071881301ee00a409a889284370b0451e42158302045610d821500ea045411c41e39e5e25ac08388e90cf214544b680d30cd2240c30c800112e212342638c8309ad041e08381e3120508a622484fc83c70b6415a82630622141c12a410783c6041c34682ef0da9041e1148971020e000448141e3800225c2083c107056a0a5c16c82ad0d22078c277811704c5078e08382b505b20aa40f1831507af052c0a98060862b0ad41314229978e1b3c15a868d020e0ab20fdc3df09ca1032069c0d312e21bf401d8b0f0b3a163c45989670a4e08bc474867d14320aec15e88cd1a7e25ba09fc9cd1769034e37e86690dfa0c5409f8f0b01a60b14784413f8b3604fc0fd846b1b6907ee37e813f054e1674459858f12ce07ec46683d7045236d21ebc6710d0225bc254815c862b04fc37e805b07ae2fc4345866b09da10cc66a41fb85760994713413f8dd607ec345868919920f542718519027e233413283150c76054c36683168a331bac33444e383f61a2c3758515119a04fc33441fb97e207ec172822c83f713644aa806102a607ea09fc6eb09c625bc340813f0c32178c2ea86d109ae3322271c58f12ce166c496859d11660a9c3758f59102a26c428f896319b21e6a09fc6eb05ee1a0409f8a95097a12d4664860319fe1b4c26e83090c750c5613284ad12c2138c15d83148a2b179c2eb8cc889c70994256814b00c2182c1eb84d709c62ffc31d85e71991123636b89c70da233fc133868b199108e611c80608917167c2904479974e03721a4c67902b9013e1ec833508920d2457c804e86d312b40a9814b06d111c61f784b3135511be292865c88db) (ReplayFast.packedGroup 6 0x37e17b8883113a227c00080df114611143718895007611a420e85cb078e373a234c4a9027a11a220ec527095204f420e8663068a122462b85628913131c432888b1056208c3d989eb00961a643ae8671113e0924371847198760c0a196c565065a157a235c5e1005d11a664184fb0c9620243f8821081bf222444e800101be228a221c3dd00720dd21bdc3d906f510fe25f8246886324e44bd803304e9104e069896a8817268c000800e880b2654000890887ef0f6420243cf8ce604dc738436586ca3aca1ddc6730b9a1a6a0d3c443034e34221d2cbdd005d0e660058898872f24b4250893a872b019c444437f89a23d821bdc149007d0d062258666867b198c1a287f11362350c3dd433182423352166c6d7059a1b4a196c52d08610996132802e86371b8c55c430f895204f451c41c98ce612840ba81c886170c6c1bd833086030d14108842d07d2028c1de40ad888227fa00ec527003a30dc2af822b152217fc0568835099a0eea0cfc603033e33fa15fc67d054200d402942978d063a6212dc4a91035096604c8039057d0476244811d09d908de1f68441082908b6265852e844710f423841f385a6154c2aa82ab0be1067e369812309d904e6256831302720c4203ec07d0621044e08980608273052c4aa411987da1c8a067c4ad091502e62208d948013066400440b78cba129424d821501360efc2a5841880f7118c067406588b6153a017c02f023202c403283f511ae04e446c807b016e166c235866a80f7067c45288d711b204640588065017200ec09c807b11b6128442c8b111192234c0138df7109e04dc04985510d921fbc46e87271d2e0c7a0cfc8d911ae167405b406591ae236403289d91149019646681390232067c46788d911ae01ec46d81f3118e00040a1829511ba104c01d8027068a0fdc6c482c505de12a4032891483e7235c46c81f31bd623220f9c19f11ae236401d839902720464467807b11b60d140f788c5095204dc33c81f3051a0a2c04e818707fa3caa0f9c139058a0b9475c88dc833f292c46c40b78cd2236203dc8d900f60e5446b407b823204e40cf88c916a2231c03d88a5004e1a4c05b8001016202e4466829511b223740a18a4b119e0d141fb82f103c33104522419f8d2604645a880b10172233405b8b8511b1064e15e85510fd6274c5b18a8082d7093c15e854d14dd059e24c866a8273059c46c8d230271059e46b88d90272059c58888d282cf235c46c81390932046418a81670b3623243358457119a024c0f9416791b204e424c866882732364463800111ba3be408c80b1017214744664119805e059c46c8139023223344428b5d114a19a40b582a711ad05ae59b88cf07c619ac23388c907320d140b588dd0d42235c6c488d3150a149c7a187bb098e1b442fa8d9f0abe13d468f4191857a31f20b5c8c9119e0d141cc88d718b636247a188d282cf2364291888482c70b9411686d70d12082c19641398232233446d888516ba229446c88d70272119422984670942233c46483e31b12234c54283f90fca1fac4d887750cd20a9c1a2879b1c8e067c61541398cd6236208cc88511b227a4017c02f11ad02de46c88db027239a2017c02f11b101ee46c8001037a2372017c6e30dfa237400088c6802b22fc0bd8163117e09640c8801500f6064c0e2889f016e23d4017837f133d00be53789a5005e25ec036805500c6269c3398a2d12da141443e89250576236404984af19e6212442a884f10a21e8450d876b103204a408c89911d3a24e46928d1501e2194c3278325031a0ee41de833d02cd04662e6899f16b2307c49c402f934e29bc4d28673145a39744b6401580f6269c45f8163038a00544bd84cf14ea26943398a75134a390444f401582c6005411189a4802b01ec4d380b711ea22fc0b181930a0a09640c381c5113e07840368a2d12da128460588531022213c3f48849143626c43d0867d00c621f4492802f002a022c6108dd7048a194c3278caf031a28c42b040b7917e08dc0b1407b917e09640c3816300f6064c0e2889f02320784017851505ca02dc4d28a2d12da21f40b9831111b20acc47a8093133e05ac05d89908233058c0c988bf05ca02dc4d2807b04b206441438cd5038a227c0308ef3023225ec0f08297145a23d44b6867904b5005642787e910aa1dac049813700290a1e23b828685af0b9454186d7059b1a2c2764291895a0a1e1eb831684b3078412c427d8b9a3a2212cc8bf00f638340e041db826e390c3644163917e071444f890f0016058a03dc1c5113e076c03d890e844f046424741db83b622fa111c1e114dd076e135899e83972d444d24193917e267c1118193175100c60188bd2838b2d7445f40db88b212947ae40cf850e08f4030857901b503364618f35132a03344b881c5127a072c3348b3712fe27c40b681db013a268c1538397019d076e146828f047a31045aa41cb9e6a265449e8927110210fc16b88dd1cfe0ad447a8679078a12ac4d141c583962cb40e28b1e8397072c146828f038b08f40e241cb88ce19ac17b8095006627c400981db01b9033679a809913d2117c14181cb019a00cc06e40cd9e6a27a404c81f90506117c7a481cb05ee033422f801303b72a2476f41cb887e2e1a0e2cc410791047e054828d012a047a0ddc5f5046905fe07280e1077904be25183e3027a))))) (q (q (q (ReplayFast.packedGroup 6 0xca419e8ed2814700ec07b405d81460c9c02e4041821a09fa01ec399121100be0028ef9020e00bc0dd4005800a07a40f6800e800b041c14081e90a3e0014291803c800b041c004804103060c641eb8005047a070201ec10703d206f4039803d148907b628e866b08ca06d20f4c4ab0932102a0f3c10d0505073e0da8902832326840f389a3039e227400581911219073e4cf81e71cda268435089a303d20b040e741e9805622f41fa899f166e25e41f1866b08ce24dc2518f35131e05d419483f90fd6274c2a085450a4a170c54a8d8d1d0d079e4d0899f0d6a2d4420540b383da07ca017c0b3005d036606c802e83b307b413941cf9cfe00ba0afc1ed02bd03a60f680e8814f029c017413b83da04ea0e3ca6d005d06f653f802e837729f401741b984ae00ba0d4c1ed0be5060e12f802e830307b4138417383da07a20b1c1ed03cd04fe2eb802e825f179c017411b856a00ba086c181005d041e15d802e81ef267c4b589a101c603dc4d1840b020e267c11788f5143e01bc4bc8c51126e128460588531022213c3f4884914361e84339802b117a022c7678c2106460f84329864507ce07640c68a1d04f60d5c163810904da2272084c02704b6076c1e58420820f267c000898f0212041c20e41098cda19a40868937089e04244bc410d8ce600ac45e892310f60f12083c98f0ce6128401588bd03922f8449b869503720cea07bc96b1342038c4cf80f71a3a36d4373820709420b9466b8cd5030e027403e82bb005e041c4c782a30b2a058c49b8331086625e40dd82d6820f00ac45e815d1d920cec49b40f792d62684071890d0016227479a80f681ff0a7433c82c31cee060c5b040f7921a04f44cf89a101ee002c44e802b117a248c43d898f01fe00bc15a88f50cf20f1449b84670792041c2e28f5f005622f45de884f1032212433c892310f625e458b8ddf193204ba083c4a1177a213c40c802b117a248c43d8679078a24dc1e4852710aa1dac6df8cbb0a7a022c1958ddf0e2a25e403189c7165903fe4c7890d027a002c44e89a1005622f443d81ed01fe2f840ba82c304660a740e7885510a625e43d987911022288c181824d03fe089465140f7801632fc44e40e3933e038c77c896b0056035c335889d0896002c4868a1919aa0aec14380ae81c7267c4b5840b0932147c4bc83e30cd6119444e804b170623d2025c2d91d362aac159807c807b06541eb402b933e0076015890d081606f444e801d167a25aa00ec02b081624340de889d078200ac205890d037a22745a682c707ca00ac20580e31df225e41f18b17007a12844918937003a263c0258f3707f5012e01e802b081625e458b8937068a0f8c3f287e90fe2213c215809d104219e455e88f4803b0d141f184a106520fe43f287eb0fd21fc44d8877513a6213c3dd8ad906b62d6402583930039038e01e802b121a102c0de889d12460df455d8b371bd219ac49b8979162e263c23283e3068a0ca429384a107f21f943f587e90fe226c419e8775109e1eec3388ad90096046c00e403d8056243420581bd113a00044d08e6d0d0206a41be8abb166e37a44b5893712f2263c1f1805f0652149c2e1833d152a1f94756402b8476038c058802b007a37a44c7403d81c602c4015837d01260fd443d85390a4e041c4d084af01ee147c09f8979162e24dc1f18bf9007a071c1a283290fca1fac5cd87f113621dd42e5842b0abe2b64086835a81ef041c4d0853901c602c4015837d05ee0d0449b85510fd6274c5408b5902da170c5f0802f14c605cc15d80f68683038c058802b1909041e07180b100560df40838193190a24da083c2bd020d038e6e18412811309dc071808d07d602243fd842a847700dc44e402b933e22740058e65121a1264727802b0fd2213c364402b913a024c005890d09323994250802b18ba10044bc86450c9e0c8c6e889371686263c2cb817d0bde155c1ab81870b8608ec73e882306a6158a143c05b05d209cc143423982a208e4017431f87b2164431f41e19e160c5a06fc3b90fc5006644f8c430a2e311c44e80df113e008400088a3074619a4335859b111a077417881e1063e10cc368861900310776335866903ba1b5414686190866048428386aa81bf0e3c44f405f8a4e0e6a010c89d093e017c45180011112037c010421b87b20cd41b4402195d20af401040df80be228c0008889093e12f42958cc70baa270202fc49f00be037c29585d50c062bdc31b808109ba063c03082f30dad037e24f8681198a226406f85e30baa0e2c26b841f0a4e170c02f821b09fa227c230834108ae223444a889307372d6419e88148437178c2ea838b09ae1a0424f861d0da1037e24f8a9480bf127c02f80df0baa2a5206fc49f0d02017c211849f00be135c1c585e31529017e24f84a50a56224c116889501be223444f858f0b3a0a9c67f889911060e6c1a284c70652017a06fc59b113d00663118603138e018c177888705e60b14432888b0b1e006444c888301be086c017824702ea12446dc88931502205472387a10ca6192c1f3829f054207440e980e1042d037e44c888305de221c17988651116228433c866b01be224c18f80af078a112a06fc2e51112271c03180df0a39086e2f2821a84cf099c017448b87da15221c2c335070912260c1802e883b1ebc017416982d200ba160c2c1005d) (ReplayFast.packedGroup 6 0x3c58886fd13b222e2051c3c70796071c404409f8076003c37e809f0a3a034a04fc09f007a006c339803b001e1bf42c780a30a3e39744ba40a3808200f400d867301920012035c2db02a6098200dc0410076003c37e80230036228c588899500d614742098329013e167415388c30a4e009c002851f02ea04144bf409f80762c3c007406b803600ec0078b11132a00f437e8315150e149c461800503de23d425486790439010601d800f013e00ec0078041162224ca020c03d0076003c37e8023111a006c49e804100d612a409b8673079e1a644978855109e214c525876b0fd22044209809306c6023c6fc824509260abc07e84d300d20f340df80e680d712a409b886d177a0f3c4248855109e214c49787a114361dac3f488111496104c62e809306c609143298645025203f403483cd031a037a020c03b001e1bf428f804080bf00ec18a800e808324bc00d803d127a19cc011888d0076003c37e804108ae104c02f8d891265017e01e827d0009010601d8d5b001d00f601d800f0dfa19ac01d800f0082115c209802300d600f2020c04100be028c6c5803b001e104c011806b1131028e01d800f0082028a02fc03b001e010402f80a39622264a02fc0410076003c37e805f01460d84052c68515d1028e317800e80bf010401d800f097e12dc1b0838b0d061bf44e04041808200ec00786fd00be276446040418046010401e409f8b362c3a020c0410076003c37e86690b362d4449d406b961e2d44107405f80762d4400740418076003c18a86fd0082292c33480d30326083a020c03b001e0c540cc804100462d444be84cf06de02740528a44808300ec007801b16a226a201dc01b0002098c01d801b0002008c4518041034a0012020c01b095607b201dc01b05ee00ec2028001004606d46d6893d11461eb45b9804111860a540138f830009010600d800104a900ee002801b004600044518d89095606d46d6893d0286000415440238036008c2c7803b001e000433481c308a2001201dcb110047008c25585228047006c011800f000209540664023862a008c01d86fd003600dc0a389e9166e230c79182bd118100ee011801b001e0004131402f8566051a011c1990036008c37e80cd001d008e0cc801b0cd627a4066846708a607f40078023127a01ac0a382bd1e4d008e0cc801b019a003c002802312fe25d40e48147057a027a011c1990036033400780050306051c15e80cb1329006e37180a3001e008c18e802f007636cc33581f508a60d1c020801b075e24cc43b891f117225d41a2805f0d0203a43b287bf14e23ce40ee88f5058a0bc409e84a3068a04340c3818903160a3c1b5809d012204b410b410d87ea043462086d1051e17d404e823481d30f8c3f889b1084a2f8c263809d0da217d45c8856480bf19ac2298975068a0f8c002824b123e21dc1d789930942125402f8849109e1fc44d887c30fd210945388bf907f213447a3832506ee0cb42b1822b0312085a02fc4a10cd6114c4ba800501d21a643468649027a11a419e84c70f5211c200dc6e3005e008c335845300820d1c0fa800500760fd418e805f0036046c1cb893b1eb217346de411b80821a040d0810d85d60bb200dc00502ea046c00d84a31c8e0f841758d828037001400d897c80bf1b8c01783470cd6114c0028db300760c7401180a3035e22b408d816d00be1a04346810304fd017e086805f092212842e182471181027e59b897c807700bc37189e90dc607f2017c6e3007607f437180a3001e027c01d819f068e008c18e81bb000a362400d802e80771b8c4ec803b149601ca0e3c7f10601027e051800f0dc6006400581fd0dc62764340809e83831ad46cc843f071506f623f82ac833f2284005896e8047067c01141bb911a002c49640238146003c37180050a4606f40dd8d89007619ac28e802f0896008c2e6800b16b2225440a83e3057106ee0e086e30a46028c00781bb1141070637185230146003c3408021001607f422b82150a763daa0dec6e30a46028c007888d0377002c28e81fc833f118418d40a39b821894051418382ea046e540881d0f2e20543f88329068a3a3c1f187bb08ca0d6c27a8e468147060c1728db30dc60a340518cd7062a1b8c08d860b1881060e17286e303c20ed402d860b166e0b32020c3890081046e0ef83868147335405e8c350c4a19a2020c689033d00ae01588bc8007000c3cf401787ce02441fd4005883a01041d2801703fa000400580ff113a001416083a3038d00161d2801703fa002c07f889d000a128c0da88a1002e2764441888b10ca0e940fe80051b120c7401d8899111a0f1432586791c8e23d40b680a2807b00644504017874a001407f811b036a00f420e8017039d00f607f83a50079046e1d286db0dc603da020c3a5000a0e544818017802e010207fc09503cd033600080cc807b310c44e803d0dc606d2051c11b04fd00f600786fd01ed00be01e8966802f0b0400b8910800b001477c851d000a3be4335802f01460e540028ef903fa0104049811b11ea0b044888679089639dc48240a3800a3be40fe85230082046c47a82c1005e002c07f88a10ce212bc21a844b08c2225444683e30146060c44c848903d5060e1f1832907f20ae43f240ff9df207f400588a1095e19ac2258461112a2234051810d01fe2262086c3e30a4e)) (q (ReplayFast.packedGroup 6 0x264423580350122000c14c40d38152081c171847d09763d7c11b40a98236054403c83ad076a034c31880a9024a12ec6ea4125807e049422c84830989032e2e18079003609dc1c4847d090211fc259827f023622fc4b68295121e059413c810704e2057c32e82d30a8e09ec1458c271882255411f80cb062d09fe00d889e84f7282c170830907be08ec31e4279840e08ca13bc3ad00f20e2c26285b5027e16dc2e985a90036170c2488079134a249443e8991117e06840ba8295121e01ac47a867902ba1a6c32e8d851092215442784030812101c3d0879110320a0c0038a45049a09cc0ca834b12720f0c5ce8545064e18b404180e884e70f6419a837484e3006c136c9a512f606843398e88844f077c0ee838a8243048411342638b9e129c0228327074102ae1fa897b1d3e111c0558d7083cb0cd40f24261921a01e4488425f87da11040c5843884b30cd426d4257868a0d7212ac18d045d030e0e7818d018508f621d81210479091e0138d051661087616e821d046a0c1c0c5834a848b04fc06c4241887a13ac31d863f069a07b211ec6b509dd08ee35a82ce846f1ad427840c38db2030a11ac6d1018508ce36a80c2845f1b4c061422d8dae030a115c4d9018508a623b80c284473be4061421d86ce030a10bc2e90185085617380c284270bc4061421185e6030a107c4e90185083616f80c2840f0b9406141f58c16030a0f9c603018507b617d80c283d71b3c06141e98dd6030a0f3c6dd0185078e37080c283c31b6c06141df8d16030a0eec6890185073e34680c2838f1a0406140db8cc6036a044c0a1011103f625180fc838b198c68941c388c60dea067c26b019d00b6284802c80e3006c03840a5896a02920e0c01b1df906fe00d8efa8377229c016401d803600720dac8051a9614da0d7c939003624da0d3c87d003621ea0d2c4d70185068644f801b1139067e492801b124501f6145807d0519029622a80a48327046c1fb40fd812604dc07e417382e60ac2033c06712d9063e002896c831b0bbc06141398996030a03bc223087a0cdc2c88aef071601dc32d813883171354061418986f20ef438981d704ee32220c1c4a10cf23b2449c410b921e009c0858f82829f0fbc22c84b30829044e061899f1756044c77e4055933e01540618bab07be036431f834d05f500e62318039029e03720bfc7e914c2118c1f18b970116079c233817f143e26420bfc8190b9a119c63781c482cf112426f803e82cb12b428940c9895a03220b1c1a71b09051e10281ff008a123204fc45d013d01ae159806a827312e4580412d89720e2a094c2b30625046e00d84ad01ce2eaa089c68b03c502de26f822880f301e405b8685093e12d4574410d83a604260eb8428820b0a2c1468195022502de05b807980f2030c00d80e6816f127c05b85d50d062702080c5290b8e14fa074c29f054207440bf40b796820af419f838a80f3127c34080b715d203a42f180790a1903a656680b781d202dc25e824681d3178c05bc0b700f21a0424f838b09ae12d403f84f8816f01e405b84d7168202dc25d8246816f1a0424f80b707be13e205bc681093e1b5405b801b121d02de4e3849f00f202dc0058021029e14ac28040b780f2127c05b81c103f902de340849f083e01e42f1838b0d0207f41f780b680f31a0424f86030da21a042ea8603045a127c00d84d901d22bdc31d818f145e018403c8101097604141c885c105a214cc1a6836d00223d42082c4d9093e180c2ea80e90c76063c06c8bc702c504062ea824681d3175426e824681cf000448740df88ae059a04fc09f06e1036e1a283fc81af026406d828281a725541da40cd917e006c015409781ae00b606180010036243401683f502ca03da016c0c3005a025c00d80b100020e5452682bd1341025e01680c3000239640fe402d805a117c033c01b12d500b6061800100ce00b424c89e903f900b601689e9005a07f201bc22f11e900b606180011c92006c06186730952025c015802d00ca0574002402d803614e434984f3006e28d41ac80990059025e04b8693003613cc25480c3016203341f8898f06e6006c06981c3126d034e00d887b124600ac267800101a608441f08aec81a72d242fb85fb068a198426786730fe61fdc3f88a070eea202442e8a7109ee04041e383bd076e0fa43b687a501ca0b52066c0011cb5032e273863c819310f410d84e28187269c00d89a28147126428f406b895a01ac09c409f80ae0962047c09b046d020e162829080bf0f5406c4041871a19b2016c66b05020dc4186802c807b05d42e6820c8077020c505402381420234061401b8046010400d803d00be220c01d800f062a2c4444c85270482001202fc03b150e003a020c03d013e12a401e808f000a173402f801b013e19cc34a884f10a620644088f59026e00ec00786fd0082034c525801b013e28444ec88b48083017c01e808f0036027c3398041094200142e68212811f00ec00783150082027c00d803d0076003c37e865f1622032405189751496104c0f780cb11ea134c2508279109e1fa404788531022212450d87a10ce6024c69281090ca60632065c09f007a00ec00786fd1622028c4ba8a4b0826128400d86731c7d028e02080c9004e00ec0078b11123e21dc00d865f007a027c2678b490bf617dc1a281371bae028c1aa40c98076) (q (ReplayFast.packedGroup 6 0x24e41b88095007101561068128809b006c07b403f8452147200fc00501fe227a001c04d1b86000a004c211184d000e0668003009a025c28e81171349000e0fb804d00fe000c09d8144800707dc026813f00fe068409a809700aa05d4125805d0036002400185271eb20b440858815103e24e44d887b30f0a10f41ec82fd03660b1400f836d0666089c11785f5007d000e026807f012e017402a81a10d2607b4105810301360874142843d04b2000c7ae405d8a3a267a02ac09703ee01fc0d08135034e013409f8005133e00244bd80550a4e017c2fa81f300ea24e406b81c50492094441588290e4e1e5c02e4075887a0f6403a811280bb009c1a28257018e01741af405f81b2017a06bc005012e267c004897b034204d406b82c50422084c17e80610f520f7c4d880d90bea07cc0f581c5127210f4089c5350a6e13f206cc213042201841ef8125034a036206bc005012e267c00481a1026a017c2fa81f3007e20ac393878501ae24e421e80750a6a08cc0ef838a80eb0694096807481af009c0a081b0807f0e7c4bd899f012e07142b08939030e10f41ec8293015e02f4115803e80bf08bc11681df03ba08ac0e0805f071501560268097000a267c08981ed04b2026c06b8211042606e402a806081af0134002822f045a077411c81b4812f088c5d5407f80fe013406b8096822f01e44cf4097831e269203fc693009a025c04c80ff1756053c04c811f0502040c0758120809b07dc033800b0342019c09f8097023e267c5d5804d012e01e44d284af01fe25ec03f893908c60f6408b81a5025e07cc0fa81ed1d6605242bc82d1069e0ea41b6412f80f203fc1058103197d01fe1f1807e8243073c105818d02660ac208bc1c303ea085203fc5cd06520a6c764407589ca0f6408b8155034a01d409281f307160ce409783b08013062c12f83ed088214d4004838b03be12cc09084ff00fe0552004c1dd03e60022092c24504ce0e2a06cc125045a077c0ee821101b108e611581a50372070412040d981b204bc1c5421f83ee03fc0028144843b006c09f810b1271008601088a0842b084c116420b839e09520f1c1e9066a07941d381228357081c5fa83d683530f6419a82590006142a0cdc1dd07a20e720c7c22313d1059e106822e82cb069413c4153857a078c03ec20700f904fe4c8801b131d04ee22b82230cd504ce09d828a8047008c2144123842a089c056411b878e098a062c1ed045d02b60f681e9045d02a61038229062d0246005806680f7084c117407786522f6a024c18b015900260c5823480070eb400d811b00923acc2db85b30012095403c801b134a01240e08077121e00240df8991075a3acc2da85b30b6e046c00185c3092223d433c869b10aa1ecc04880cb02ba092c19a8235045e0c1411582c505fa01ec09a81a08123170c24880790036269402481bf1322070403b890f0cf21a6c42a878500120eb475985b70236000c00a815d02ea092c0d58187043901de00d8049037e26440e0806b012223d2004c01b0011012600d80490013039c01a80088093120423e8049024900d60128077015200d2048c0790036269433c8091092202ce0ae80148153174c25683ad009202a40048411045902a602484ad075a170c03c83d9004a16440fe863d04ba0f5c262847d02ce070c138822c80ef12b41ec804900ee164431e830902c901de0128035875a01e40c78286804b01240488025087a0f64256863d12aa06741688b44804b10f41ec84ad0c5a00d401f8317024602a4259802507da08da01ac0770966012411f8091075a12442708153006a04fc1c54035941612b403c801b045a03344d2867302ba2642012c009087a066a004c0b3001212cc01a4009816600240668091092201e4062400984720eb4135827700f20e240af80090b260092059c091095a124403c801b016607f425980c50029034600d89a4818b006c4d2801b0ce606fc4c8815d038102ce048865f0006170c2488079003602cc06889a5034224e445f8673004e024c7628b8b0d363a2441187550c9e0f9c42780c5048e04cc210821f0a210346135817d1c1a02ea059c5c3092201e400d89a5132224e43398ec681230eb403c8091137e02cc15583ad00f206a414340b3895a024402483ad00f2034431e82650166063e0af84c48167012425680d10c7a09941d680790ba6061472880b281a312b431884e707be1032048c0910b6a16dc32e8d850812101c2018283000e003413980d1069629141e181950c5a18ac1eb803b80760a42048c3ad0a6d012603c801b031e0eb42d98eb30c3611fc24081a90c3e186402480910152059411d827b0415024625981fd012209fa0c7c5b3075a006c1438eb301fe09fc259818e850f041c0b2427f80360684005890e801305f40d4800884ef01e413b4215842e08540304277967a131211fc59f07b212b452c413983320052092c1390469000e00180d38332032e00d8014815312b41038317052213840fa822c806b0eb403c823901221312001c0cb00f2006c08d800301fe00d4048c0791e6a057a01ac0ff01ce0eb475984c50b6e16cc526822f031a040a001c0cb02a20bdc08d801b10fa249403c89a50162170c24880a9058a081c50582d905c219cc1ef88f501a6070c01f893908b211344b6897b07c61a6c5c58849109e1e843f488191a62) (ReplayFast.packedGroup 6 0x69c0cf8003000207dc00b80cb006e006609f8003151e21543c885cd02ea093442788190ed6212450d87a1095204dc65d820108da1c3c0b083aa802f000c000801f03ed0016001800103ee00144cf81bb01ee019c3498190800b000c00081f7027e006c00280390b9a19cc25486991092213c42987f11032204400a81751a7e05741b885450c86193c0a6801712da026404f81af0156133c6074017800604fc0e4806f08610016001800116a207da001c005083a04fc01981750032001400181a7003a068401786930b9a005c4cf80f71c9e0e0452581af12f212a409b803d1cfa1a743f9880b078e213c4d688190a8a342c65d8c6f07fe0d4c1ed86430a35005e09f802f0b9a00740d081a7033e00cc0ba8019000a000c0f481ed004623d433c84a9026e1a6c5ce884910aa213c3d0876b0f222064236824d197631bc0bb864f002e1c4c0e8837901c20a8407d810f008a11ec190402f800a007e5a88038803b069c0cf8005003a00e400f899f037603da00fc13f0b9a00cc0ba8019000a000c00d81e903da00bc25488f5007a2e7433c87f30d36212442a884f10a21e843c88819049a342c65d8c6f0a8a190c3278323008e25b404c801f1272046c0748053058a0a94056822d03a21c2c263844708f625ec1bf8188808f173425486790d36213c40c8c6f0c8614940ba85451976342c42a8791049a21243d0803d0fe62e740f6801b03060cac029833500ba0a9417f897b03a20d0c3ae8da0806703340028019040e0e72011c1cf02cd007e0f681e903c611744aa826f042e048c6a580c48033001400c801f1c9e267a00fc01d003200ac0cc801f01ed006600e8005000604fc00d81e9134a032c00c81ef11e9007e4cf86690cd6116c1ac401d82a6001200cc4a90691005e10180ed054900160028199002d002e033800b0031005e00e8014800b033400b8033038e000c09f81f70016050c0338059008e267c011801f07da197400283bf0d5500160e383ed00b2267c002894503e608bc16280f50a9206ba00fc1c70006007c0e38945009a07cc108822e8047071c0fb81430016019c02c8005133e01c415b88f502ea092c0d3819f052a031416280f505fa06bc3d587ad00be058c3c687570b863dac4bd820503fe11d402281d703a6008a023c13f038e0164002817504960a5400181430cd6116c20781ae800b0b0400280a6802f00cc0e380030342016400b809913d2267c08f81f905060134028801f8d563dac2ea8054802f068400f803300b2069c0cf81f7000604f4125869300ce064408f8017165a2c7c10980611882071c0f68f5f046a10bc107865d1ed60bd404040178036000c251813f02ea071c4bd83e3008e05e435588f50b863dac23a804b0a4e2e8c5ed8815103e2074195816f0f221c940ff80170211012e23a801b12f60f8c00184a3027e05d40f680c5046a01ec16284c7090a018404a846f00c60a0c003807503ca0cd41ee89cd1e2e03541a1809d084e1fec3c8804b028d01d609f80771271011e00181c7008d01360e389450a0e07cc11a4047809a07b402380c480bf07b419a807b0102060431b405d83da0e1202cc1e103ce267a02ac2eb140501460e381ed045e08d4108801315fe13b2026c04d071206f2026c3f3098219741c182ea808f08d4108850680670334019803981a22682019c033000604fc0fb82950072002c0338003052a050c09f81a7033e05a447a8bbd10aa1ecc676812b193e01341d58733177a21543b584a90b8a172c1de80e5008e03ea026c14309522ef442a876b08da0a543d98c9f034e33b40958379109e20640cf8cbb0e2500ce066804d114200cc04c8003003e2694526845f023e0a0c08181cf016a004c0038417083603741f784c302b603ac1c1805702e501360d0803301320a0c0b681f70502047c001813f003e040c2e6824b039e063414584a904a621544278791103207fc5d181cd00ba0ac417c822101d500ce0668055027e07dc00f824b0066049c03380030942094c42a884f0f6620641818f59058a04140ac8063027e000c2508253109e20647ac8059024e092c42a87b3060605d42e6879103fe08940e682c50a860814429881110921e84596805d11ea011433c804d19760b2443e897b135a0622019c0cd00aa01440fb821f00ce068409f80030942094c2e6884f10322e8c02c8175049621543c881ff039a21243f8805d11ea01340c180f7066a025401980d504ea037404e897b02fe14943218be505fd01760e7818d01860ac4596811c80b307b407b4051819a07dc001813f00a2015602689a480a3007c01cc24b0b9a0c3a001c03900060af401c8003040e071c114831300a208b427086ae8073000c1148039040e06ac054826b00b208ac116819b04f10146189831102961f2a025c0e1022100fe25c834e8073000c114813f007200fc45f89a500aa0144058804b11ea19e46468003040e0a341458229032a026c1eb8283062e017405781d9045607b4116405d88820462028c03f0072000c44f81510087116404c8478807f00e401f80028073000c114813f009a22fc4d2896d095e00e4049805502ea17340218939040e012c14588f50cf209f40ae897b032a062c224805115c501560018229020e01f201cc4af000608a409f801f113e05d42e6815100aa23d433c869b02ba213c40c85450652)))) (q (q (ReplayFast.packedGroup 5 0x17618f800080b305ac000400380060c2a02ac2970001014e1278000805b00b400040519e6a0002027c50f00010136169800080970aac000404781760002022c0850001010e05f8000807f03cc000403d95fa000201dcde9000100de2a9800080671644000403180060cba017c5e9000100ae0be8000804b166400040238b2a000200fc1b7000100760c28000800b08a40ef8164800714e4000c00500061074000401989320a22000c00103ed004e5f9800d847a10da003c499022900160038019000a038c001800103ee08644cf400780060064339813f0b9a001c248869b0efe00ca003c005004600ac00f801d035e006c012896d1b86033401780b101360a0c522819507ae061c00680070026009c09f8175083610641f08031103e1e140d6824303f600ea018c019003e067c0d3801d035e0014011801b004a25b46e180cd005e25ec25681ef11ea04fc2e680030ce605d40188d331a1632ec328805300661274190808d01421cfc4298a8e806704fc00e81af000a008c00d802512da00ac6e180cd003234cc3288d0b003e067c0d3802f016229140ca8187095a07bc47a85cd000619cc0ba8031004e1a6c01e88490efa1e840d682bf0486020a018c4b1064e3ca434d402f800a006c012896d1b86033409f81750032000c33985cd08820fb404784910d36213c40c81a30a8900ae00c801b004a25b400e81af034e001401184ad003e000c339813f0a4e197c06980cd004e3d640ae8815103a124424e81ef13621e5c47a816f011e25ec1a28257038a02242fb83fe804b00740d7801f00060064339813f0b9a065a00ec005004612b400d802512da10f400e821b019206a401f84b306c9007600c80050046006c012896d003a033421e83d9095a000c339813f02ba124427284fd029600ac29d8236805710f46d44025800a007c058801b00060064339813f0b9a1a4c257826d0166013a00fc0050046006c44f8151003e010c4b6401f800a007c00d8019019a04fc0ba80030ce6173425783bb02ba213c40c854506460ca449c8463066a110c1b8401f800a054400d801f076625b200fc005004a06bc00d801902a2000c339813f0b9a0ca4257802b003e25ea015c44d006100960c98035019d008e00d80e70005007e1f18208803b0014256807900060f640678025087a057c27284fd0672052c05c8236803300140018001003e098200bc06d02f609a2002c003027e00040fb819f034e00140d0801d133e00ac0ba8137002e1a4c2e686730952006407b86c902ba23d442a884f10a6019415982810ed6206440881af0116009c0808cbb0a8a03e40ed8497010e0ffa00ec0050342) (ReplayFast.packedGroup 4 0x15c620400d80a2006400680130cd2016401c4013801a399c00c400d80160064012801b004612a400282c7001a19cc32f81a112f204dc0094025800a06ba011c69301ed00660e5800b113e04dc00289390cbe19cc254801912f6004e50880131011006600584a90ce6001449c889f002a009c163801f12da11cc0498c2102e2076a00bc02b04d63834023401380160d1426787f11362286c668842d18022afa006cd6507da1114705800d0026121c01f400780520af40528055071500165a88017000e0144005801f002e006411480f7004a0b440118229040e0014145805f001607c402e4019803e25b400b80f7003200cc012826d0b86010a012c03307b211240ce89550c7e00d405b805e8047005c1ec803c802f002c00b80230036010402280f6802f01444d28139002e25ec44f83cf040e0a2c4cf800b03d2310402b805b0462055c18b4017934a0d442458017113e002c4b68025040e00241458c4100ae08c40ab8519062d009604984a90d9203bc42a884f10161dac3f4825b01fa10046578069005d005e01280168023002c4d78072801f393c334400b803e0044018802d006e002c00740378022013c018c0110036007c07b4011933e012c00e804d0506004401b402f879a04c4018402980a600bc0144001943e000202fc1bf0001)) (q (ReplayFast.packedGroup 3 0x260008229040e062c004822d12aa07d414840038002000c00d80df01c5000e4cf800100d623d40018015113e249443e841d003a0a0c045801f12da002c3398d251a2a33cc078864f07ce0c94424810d02de10a42fb85c90ee5000e00289388003014400680010036393c00780591342002c012800d0002393c254803b019a003c02c801b040e0a3404e828b030e107444e80f7026e009c1fa8a4b12f2036c3df88091092095c1e989ad0d3a1724001400180160034103828d013a0a2c0c38005002a227c49c8137004e004c4bd80db0ea6030404580008027002c006899f03d200540cc8207051600244aa831702ae) (q (ReplayFast.packedGroup 2 0xc0008021003e001400381fd00120af40084009800e000c0ea89a4800f000c000845509322692002c0030002028c00289a50002001a002c00101460a22001c0510002000c00480e30006370c0058001000a0b1c0248009040e0a3420e80af017a076405440098016081c14580171882002410382cb0519) (ReplayFast.packedGroup 0 0x144000801f01220682000c1f700a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  intro h14 h30 h44 h52 h56 h58 h60 h64 h66 h90 h91 h92 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1100 u30 30),(R (R Z2143 u44 44) u58 58),Z2833⟩,⟨⟨(R u71 Z370 71),Z3937,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z713 7),Z4069,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1629 u30 30) u64 64),Z2462,Z3310⟩,⟨⟨(R u90 (R u66 Z907 66) 90),Z4147,(R u90 (R u66 Z907 66) 90),(R u90 (R u66 Z907 66) 90)⟩,(R u101 Z1891 101),Z2676,Z3512⟩⟩,⟨⟨⟨Z158,Z3784,Z158,Z158⟩,(R u7 Z1137 7),Z2185,Z2890⟩,⟨⟨Z497,Z3958,Z497,Z497⟩,(R Z1470 u30 30),Z2341,Z3188⟩,⟨⟨(R u71 Z749 71),Z4093,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2486,Z3333⟩,⟨⟨Z975,(R Z4163 u56 56),Z975,Z975⟩,Z1931,Z2693,Z3589⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3854,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u71 Z1175 71),Z2250,(R u57 Z2919 57)⟩,⟨⟨(R Z568 u44 44),Z3997,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u90 Z1544 90),(R Z2377 u78 78),(R Z3234 u64 64)⟩,⟨⟨Z776,Z4115,Z776,Z776⟩,(R u66 Z1758 66),(R (R Z2565 u52 52) u58 58),Z3390⟩,⟨(R Z1017 u92 92),(R u101 (R u71 Z1999 71) 101),Z2748,Z3653⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3885,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1221,Z2266,(R u57 Z3011 57)⟩,⟨⟨(R u14 Z602 14),Z4051,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u91 Z1584 91),Z2411,Z3294⟩,⟨⟨(R u1 Z817 1),Z4131,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1844 u44 44) u52 52),(R Z2616 u52 52),Z3446⟩,⟨(R Z1049 u5 5),Z2064,Z2792,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3758,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1109,Z2150,Z2839⟩,⟨⟨Z410,Z3945,Z410,Z410⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z720 7),Z4073,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1634,Z2466,Z3316⟩,⟨⟨Z921,Z4151,Z921,Z921⟩,(R u101 Z1901 101),Z2680,Z3524⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3791,(R Z163 u2 2),(R Z163 u2 2)⟩,(R u7 Z1146 7),(R Z2193 u44 44),Z2896⟩,⟨⟨(R u91 Z525 91),Z3984,(R u91 Z525 91),(R u91 Z525 91)⟩,(R Z1494 u89 89),(R u14 Z2345 14),Z3204⟩,⟨⟨(R u14 Z759 14),Z4103,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1726,(R u57 Z2493 57),Z3341⟩,⟨⟨Z991,Z4167,Z991,Z991⟩,(R u101 Z1936 101),Z2700,Z3614⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3873,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1187,Z2254,(R u57 Z2923 57)⟩,⟨⟨(R Z572 u44 44),Z4005,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1556,Z2383,Z3246⟩,⟨⟨Z791,Z4119,Z791,Z791⟩,Z1799,Z2570,Z3410⟩,⟨(R Z1021 u92 92),Z2024,Z2762,Z3660⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3907,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1225,Z2270,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z4056,(R (R (R Z646 u69 69) u73 73) u78 78),(R (R (R Z646 u69 69) u73 73) u78 78)⟩,Z1589,Z2420,Z3298⟩,⟨⟨(R u1 Z828 1),Z4135,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1854,Z2623,Z3454⟩,⟨(R (R Z1072 u69 69) u81 81),(R u57 Z2076 57),Z2796,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3762,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1117,Z2161,Z2850⟩,⟨⟨(R u14 Z447 14),Z3950,(R u14 Z447 14),(R u14 Z447 14)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2329,(R u121 Z3150 121)⟩,⟨⟨Z728,Z4077,Z728,Z728⟩,(R Z1654 u92 92),Z2474,Z3320⟩,⟨⟨(R u91 Z948 91),(R Z4155 u60 60),(R u91 Z948 91),(R u91 Z948 91)⟩,(R u37 Z1907 37),Z2685,Z3534⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3806,(R u66 Z181 66),(R u66 Z181 66)⟩,(R u71 Z1161 71),Z2200,Z2901⟩,⟨⟨Z546,Z3989,Z546,Z546⟩,(R Z1499 u89 89),(R u14 Z2349 14),(R Z3209 u122 122)⟩,⟨⟨Z768,Z4107,Z768,Z768⟩,(R Z1737 u2 2),(R u121 Z2516 121),Z3372⟩,⟨(R Z995 u52 52),Z1957,Z2722,Z3618⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3877,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1199,Z2258,(R u57 Z2927 57)⟩,⟨⟨Z581,Z4010,Z581,Z581⟩,Z1568,Z2389,(R Z3258 u123 123)⟩,⟨⟨Z803,Z4123,Z803,Z803⟩,Z1818,(R Z2589 u122 122),Z3430⟩,⟨Z1025,(R Z2036 u56 56),Z2773,Z3666⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3921,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1229,Z2274,Z3105⟩,⟨⟨(R u14 Z663 14),Z4060,(R u14 Z663 14),(R u14 Z663 14)⟩,(R u91 Z1597 91),Z2434,Z3302⟩,⟨⟨Z868,Z4139,Z868,Z868⟩,Z1868,Z2633,Z3477⟩,⟨Z1083,(R u121 Z2102 121),Z2803,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,(R Z2168 u122 122),Z2886⟩,⟨⟨(R u90 Z482 90),Z3954,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R (R Z1417 u26 26) u27 27) u60 60),Z2335,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4085,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1658 u92 92),Z2482,Z3325⟩,⟨⟨Z970,(R Z4159 u60 60),Z970,Z970⟩,(R u37 Z1911 37),Z2689,Z3582⟩⟩,⟨⟨⟨Z185,Z3824,Z185,Z185⟩,(R u71 Z1169 71),(R Z2219 u123 123),Z2908⟩,⟨⟨Z552,Z3993,Z552,Z552⟩,Z1535,Z2366,Z3230⟩,⟨⟨(R u14 Z772 14),(R Z4111 u60 60),(R u14 Z772 14),(R u14 Z772 14)⟩,(R u66 Z1753 66),Z2541,Z3384⟩,⟨Z1000,(R u37 (R u7 Z1973 7) 37),(R u101 Z2736 101),Z3635⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1213,Z2262,(R u121 Z2940 121)⟩,⟨⟨(R Z596 u92 92),(R Z4014 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u91 Z1580 91),Z2404,(R Z3263 u123 123)⟩,⟨⟨(R Z807 u78 78),(R Z4127 u60 60),(R Z807 u78 78),(R Z807 u78 78)⟩,Z1831,Z2594,Z3436⟩,⟨Z1034,Z2054,Z2784,Z3677⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3929,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1256 u26 26) u27 27),(R u37 Z2294 37),(R u57 Z3112 57)⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4064,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,Z1611,(R Z2457 u44 44),Z3306⟩,⟨⟨(R u90 Z901 90),(R Z4143 u56 56),(R u90 Z901 90),(R u90 Z901 90)⟩,(R u37 Z1879 37),(R Z2645 u123 123),Z3501⟩,⟨Z1092,(R (R Z2138 u44 44) u58 58),Z2821,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3754,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z1101 u30 30),Z2144,Z2834⟩,⟨⟨Z386,Z3940,Z386,Z386⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u101 Z2311 101),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z714 7),Z4070,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1630 u30 30) u64 64),Z2463,Z3311⟩,⟨⟨(R u90 Z908 90),Z4148,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u101 Z1892 101),Z2677,Z3514⟩⟩,⟨⟨⟨Z159,Z3786,Z159,Z159⟩,(R u7 Z1139 7),Z2188,Z2891⟩,⟨⟨Z500,Z3959,Z500,Z500⟩,(R Z1471 u30 30),(R u14 Z2342 14),Z3193⟩,⟨⟨(R u71 Z751 71),(R Z4095 u56 56),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1712,Z2487,Z3335⟩,⟨⟨Z976,(R Z4164 u56 56),Z976,Z976⟩,(R u101 Z1932 101),Z2694,Z3591⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3861,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1182,Z2251,(R u57 Z2920 57)⟩,⟨⟨(R Z569 u44 44),Z3998,(R Z569 u44 44),(R Z569 u44 44)⟩,(R Z1550 u78 78),(R Z2379 u78 78),(R Z3235 u64 64)⟩,⟨⟨Z777,Z4116,Z777,Z777⟩,Z1765,(R Z2566 u58 58),Z3394⟩,⟨(R Z1018 u92 92),(R u101 (R u71 Z2000 71) 101),Z2753,Z3654⟩⟩,⟨⟨⟨Z334,Z3886,Z334,Z334⟩,Z1222,Z2267,(R u57 Z3013 57)⟩,⟨⟨(R u14 Z605 14),Z4053,(R u14 Z605 14),(R u14 Z605 14)⟩,(R u91 Z1585 91),Z2414,Z3295⟩,⟨⟨(R u1 Z819 1),Z4132,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1847,(R Z2618 u52 52),Z3449⟩,⟨Z1051,(R u57 Z2067 57),Z2793,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3759,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1111,Z2154,Z2841⟩,⟨⟨Z440,Z3946,Z440,Z440⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z722 7),Z4074,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1641,Z2468,Z3317⟩,⟨⟨Z924,Z4152,Z924,Z924⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2681,Z3525⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3792,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u7 Z1148 7),(R Z2194 u44 44),Z2897⟩,⟨⟨(R u91 Z529 91),Z3985,(R u91 Z529 91),(R u91 Z529 91)⟩,(R Z1495 u89 89),Z2346,(R Z3205 u122 122)⟩,⟨⟨(R u14 Z761 14),Z4104,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1729,(R u57 Z2497 57),Z3351⟩,⟨(R Z992 u52 52),(R u101 Z1937 101),(R u37 Z2703 37),Z3615⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3874,(R u66 Z286 66),(R u66 Z286 66)⟩,Z1193,Z2255,(R u57 Z2924 57)⟩,⟨⟨Z576,Z4007,Z576,Z576⟩,Z1557,Z2385,Z3247⟩,⟨⟨Z794,Z4120,Z794,Z794⟩,(R (R Z1813 u67 67) u97 97),Z2573,Z3424⟩,⟨(R Z1022 u92 92),Z2029,Z2770,Z3661⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3909,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1226,Z2271,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z4057,(R (R (R Z647 u69 69) u73 73) u78 78),(R (R (R Z647 u69 69) u73 73) u78 78)⟩,(R u91 Z1590 91),Z2427,Z3299⟩,⟨⟨Z833,(R Z4136 u56 56),Z833,Z833⟩,Z1865,Z2624,Z3458⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2080 57),Z2797,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3763,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1120,(R Z2164 u122 122),Z2855⟩,⟨⟨(R u14 Z453 14),Z3951,(R u14 Z453 14),(R u14 Z453 14)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2330,Z3158⟩,⟨⟨(R u71 Z736 71),Z4078,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1655 u92 92),Z2476,Z3321⟩,⟨⟨(R u91 Z952 91),Z4156,(R u91 Z952 91),(R u91 Z952 91)⟩,(R u37 Z1908 37),Z2686,Z3542⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3808,(R u66 Z182 66),(R u66 Z182 66)⟩,(R u71 Z1163 71),Z2203,Z2903⟩,⟨⟨Z548,Z3990,Z548,Z548⟩,(R u90 Z1527 90),Z2356,(R Z3210 u122 122)⟩,⟨⟨(R u14 Z769 14),Z4108,(R u14 Z769 14),(R u14 Z769 14)⟩,Z1749,(R u121 Z2519 121),Z3373⟩,⟨(R Z996 u52 52),Z1958,(R u101 Z2729 101),Z3619⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3878,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1205 u56 56),Z2259,(R u57 Z2928 57)⟩,⟨⟨Z585,Z4011,Z585,Z585⟩,Z1569,Z2392,(R Z3259 u123 123)⟩,⟨⟨Z804,(R Z4124 u56 56),Z804,Z804⟩,Z1819,(R Z2591 u122 122),Z3432⟩,⟨Z1028,Z2049,Z2780,Z3668⟩⟩,⟨⟨⟨Z360,Z3923,Z360,Z360⟩,Z1231,Z2275,(R u57 Z3106 57)⟩,⟨⟨(R u14 Z665 14),(R Z4061 u56 56),(R u14 Z665 14),(R u14 Z665 14)⟩,(R u91 Z1598 91),Z2435,Z3303⟩,⟨⟨Z871,Z4140,Z871,Z871⟩,Z1869,(R Z2641 u123 123),Z3481⟩,⟨Z1086,(R (R Z2112 u73 73) u97 97),Z2804,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1128,(R Z2169 u122 122),Z2887⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z3955,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,(R (R (R Z1418 u26 26) u27 27) u60 60),(R u14 Z2336 14),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z745 71),Z4087,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2483,Z3327⟩,⟨⟨Z971,Z4160,Z971,Z971⟩,(R u37 Z1912 37),Z2690,Z3583⟩⟩,⟨⟨⟨Z186,Z3830,Z186,Z186⟩,(R u71 Z1171 71),(R Z2220 u123 123),Z2909⟩,⟨⟨Z558,Z3994,Z558,Z558⟩,(R u90 Z1537 90),Z2367,Z3231⟩,⟨⟨(R u14 Z773 14),Z4112,(R u14 Z773 14),(R u14 Z773 14)⟩,(R u66 Z1754 66),Z2560,Z3385⟩,⟨Z1002,(R u37 (R u7 Z1974 7) 37),(R u101 Z2738 101),Z3644⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1215,Z2263,(R u121 Z2942 121)⟩,⟨⟨(R Z597 u92 92),Z4015,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1581,Z2406,Z3291⟩,⟨⟨(R Z808 u78 78),Z4128,(R Z808 u78 78),(R Z808 u78 78)⟩,(R (R Z1839 u44 44) u52 52),Z2613,Z3437⟩,⟨Z1038,Z2055,Z2788,Z3689⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z3931 u56 56),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1331 90),Z2299,(R u57 Z3116 57)⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4065,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,Z1612,(R (R Z2458 u44 44) u64 64),Z3307⟩,⟨⟨(R u90 (R u66 Z904 66) 90),(R Z4144 u60 60),(R u90 (R u66 Z904 66) 90),(R u90 (R u66 Z904 66) 90)⟩,(R u37 Z1880 37),(R Z2646 u123 123),Z3508⟩,⟨Z1095,(R (R Z2140 u44 44) u58 58),Z2824,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3756,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R Z1102 u30 30),Z2145,Z2836⟩,⟨⟨(R u1 Z389 1),Z3941,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z716 7),Z4071,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1631 u64 64),Z2464,Z3313⟩,⟨⟨(R u90 (R u66 Z910 66) 90),(R Z4149 u56 56),(R u90 (R u66 Z910 66) 90),(R u90 (R u66 Z910 66) 90)⟩,(R u101 Z1895 101),Z2678,Z3515⟩⟩,⟨⟨⟨Z160,Z3787,Z160,Z160⟩,(R u7 Z1143 7),(R Z2191 u44 44),Z2892⟩,⟨⟨(R Z514 u27 27),Z3980,(R Z514 u27 27),(R Z514 u27 27)⟩,(R Z1472 u30 30),Z2343,Z3199⟩,⟨⟨Z754,(R Z4097 u60 60),Z754,Z754⟩,Z1723,Z2488,Z3337⟩,⟨⟨Z978,(R Z4165 u60 60),Z978,Z978⟩,(R u101 Z1933 101),Z2696,Z3610⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3866,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1183,Z2252,(R u57 Z2921 57)⟩,⟨⟨(R Z570 u44 44),Z4001,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1553,(R Z2380 u78 78),(R Z3236 u64 64)⟩,⟨⟨Z778,Z4117,Z778,Z778⟩,Z1773,(R (R Z2567 u52 52) u58 58),Z3397⟩,⟨Z1019,Z2011,Z2758,Z3656⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3895,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1223,Z2268,Z3095⟩,⟨⟨(R u14 Z609 14),Z4054,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u91 Z1586 91),Z2415,Z3296⟩,⟨⟨(R u1 Z823 1),Z4133,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1849,(R Z2619 u52 52),Z3451⟩,⟨Z1058,(R u57 Z2070 57),Z2794,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3760,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1113,Z2156,Z2843⟩,⟨⟨(R u14 Z441 14),Z3948,(R u14 Z441 14),(R u14 Z441 14)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z723 7),(R Z4075 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1648,Z2470,Z3318⟩,⟨⟨Z930,Z4153,Z930,Z930⟩,Z1905,Z2682,Z3528⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3801,(R u66 Z178 66),(R u66 Z178 66)⟩,(R u7 Z1149 7),(R Z2195 u44 44),Z2898⟩,⟨⟨(R u91 Z538 91),Z3987,(R u91 Z538 91),(R u91 Z538 91)⟩,(R Z1496 u89 89),(R u14 Z2347 14),(R Z3206 u122 122)⟩,⟨⟨(R u14 Z762 14),Z4105,(R u14 Z762 14),(R u14 Z762 14)⟩,(R Z1734 u2 2),(R u57 Z2499 57),Z3353⟩,⟨(R Z993 u52 52),(R u101 Z1939 101),(R u37 Z2710 37),Z3616⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3875,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1194,Z2256,(R u57 Z2925 57)⟩,⟨⟨Z577,Z4008,Z577,Z577⟩,Z1562,Z2386,Z3252⟩,⟨⟨Z801,Z4121,Z801,Z801⟩,(R (R Z1814 u67 67) u97 97),Z2580,Z3425⟩,⟨Z1023,(R Z2034 u56 56),Z2771,Z3663⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3915,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1227,Z2272,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u14 Z657 14),Z4058,(R u14 Z657 14),(R u14 Z657 14)⟩,(R u91 Z1591 91),Z2430,Z3300⟩,⟨⟨Z864,(R Z4137 u60 60),Z864,Z864⟩,Z1866,Z2627,Z3463⟩,⟨Z1076,(R u121 Z2093 121),Z2799,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3775,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1124,(R Z2166 u122 122),Z2856⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z3952,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,Z1411,Z2332,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4079,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1656,Z2479,Z3322⟩,⟨⟨(R u91 Z961 91),Z4157,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u37 Z1909 37),Z2687,Z3550⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3820,(R u66 Z183 66),(R u66 Z183 66)⟩,(R u71 Z1165 71),Z2205,Z2906⟩,⟨⟨Z549,Z3991,Z549,Z549⟩,(R u90 Z1531 90),Z2358,Z3211⟩,⟨⟨(R u14 Z770 14),Z4109,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1750,(R u121 Z2525 121),Z3375⟩,⟨Z997,(R u37 (R u7 Z1962 7) 37),(R u101 Z2732 101),Z3620⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1210,Z2260,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z593 u92 92),Z4012,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1574 u27 27),Z2394,(R Z3260 u123 123)⟩,⟨⟨(R Z805 u78 78),(R Z4125 u56 56),(R Z805 u78 78),(R Z805 u78 78)⟩,Z1822,(R Z2592 u122 122),Z3433⟩,⟨Z1030,Z2051,Z2781,Z3670⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3925,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1253 57),Z2276,(R u57 Z3110 57)⟩,⟨⟨(R u14 Z670 14),(R Z4062 u60 60),(R u14 Z670 14),(R u14 Z670 14)⟩,Z1603,Z2437,Z3304⟩,⟨⟨Z877,Z4141,Z877,Z877⟩,Z1870,(R Z2642 u123 123),Z3486⟩,⟨Z1088,Z2117,Z2806,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1132 7),Z2170,Z2888⟩,⟨⟨Z493,(R Z3956 u56 56),Z493,Z493⟩,Z1447,(R u14 Z2339 14),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4089,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2484,Z3328⟩,⟨⟨Z972,Z4161,Z972,Z972⟩,(R u37 Z1913 37),Z2691,Z3585⟩⟩,⟨⟨⟨Z187,Z3833,Z187,Z187⟩,(R u71 Z1172 71),(R Z2221 u123 123),Z2910⟩,⟨⟨Z560,(R Z3995 u56 56),Z560,Z560⟩,(R u90 Z1539 90),Z2369,(R Z3232 u64 64)⟩,⟨⟨(R u14 Z774 14),Z4113,(R u14 Z774 14),(R u14 Z774 14)⟩,Z1755,(R (R Z2562 u52 52) u58 58),Z3386⟩,⟨Z1003,(R u101 (R u71 Z1988 71) 101),(R u101 Z2740 101),Z3645⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1217,Z2264,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R Z598 u92 92),Z4016,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1582,Z2408,Z3292⟩,⟨⟨(R Z810 u78 78),Z4129,(R Z810 u78 78),(R Z810 u78 78)⟩,(R (R Z1842 u44 44) u52 52),Z2614,Z3439⟩,⟨Z1041,Z2056,Z2790,Z3690⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z3933 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4067,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,(R Z1627 u30 30),(R (R Z2460 u44 44) u64 64),Z3308⟩,⟨⟨(R u90 Z905 90),Z4145,(R u90 Z905 90),(R u90 Z905 90)⟩,(R u37 (R Z1888 u5 5) 37),Z2674,Z3509⟩,⟨(R Z1097 u30 30),(R (R Z2141 u44 44) u58 58),(R Z2829 u56 56),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3757,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1103,Z2148,Z2837⟩,⟨⟨(R u1 Z398 1),Z3944,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1384 91),(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z719 7),Z4072,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1632 u30 30) u64 64),Z2465,Z3314⟩,⟨⟨Z917,(R Z4150 u60 60),Z917,Z917⟩,(R u101 Z1896 101),Z2679,Z3519⟩⟩,⟨⟨⟨Z161,Z3789,Z161,Z161⟩,(R u7 Z1145 7),(R Z2192 u44 44),Z2894⟩,⟨⟨(R Z519 u27 27),Z3983,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1476,(R u14 Z2344 14),Z3200⟩,⟨⟨Z758,Z4101,Z758,Z758⟩,Z1724,(R u57 Z2490 57),Z3339⟩,⟨⟨Z981,(R Z4166 u60 60),Z981,Z981⟩,(R u101 Z1934 101),Z2697,Z3613⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3868,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1184,Z2253,(R u57 Z2922 57)⟩,⟨⟨(R Z571 u44 44),Z4002,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1555,Z2382,Z3237⟩,⟨⟨Z790,Z4118,Z790,Z790⟩,Z1787,Z2568,Z3408⟩,⟨(R Z1020 u92 92),Z2022,Z2760,Z3658⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3899,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1224,Z2269,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z625 u5 5),Z4055,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1588,Z2418,Z3297⟩,⟨⟨(R u1 Z825 1),Z4134,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1852,Z2620,Z3452⟩,⟨(R (R Z1070 u69 69) u81 81),(R u57 Z2074 57),Z2795,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3761,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1115,Z2158,Z2847⟩,⟨⟨Z444,Z3949,Z444,Z444⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2325,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z725 7),(R Z4076 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1653 u92 92),Z2471,Z3319⟩,⟨⟨(R Z938 u27 27),(R Z4154 u56 56),(R Z938 u27 27),(R Z938 u27 27)⟩,(R u37 Z1906 37),Z2684,Z3531⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3803,(R u66 Z179 66),(R u66 Z179 66)⟩,Z1151,Z2197,Z2900⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z3988,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R Z1498 u89 89),(R u14 Z2348 14),(R Z3207 u122 122)⟩,⟨⟨Z764,Z4106,Z764,Z764⟩,(R Z1735 u2 2),(R u57 Z2503 57),Z3359⟩,⟨(R Z994 u52 52),(R u101 Z1940 101),(R u37 Z2716 37),Z3617⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1196,Z2257,(R u57 Z2926 57)⟩,⟨⟨Z579,Z4009,Z579,Z579⟩,Z1563,Z2388,Z3257⟩,⟨⟨Z802,Z4122,Z802,Z802⟩,(R (R Z1817 u67 67) u97 97),(R Z2588 u122 122),Z3427⟩,⟨Z1024,(R Z2035 u56 56),Z2772,Z3665⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3918,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1228,Z2273,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u14 Z659 14),Z4059,(R u14 Z659 14),(R u14 Z659 14)⟩,(R u91 Z1592 91),Z2432,Z3301⟩,⟨⟨Z865,Z4138,Z865,Z865⟩,Z1867,Z2632,Z3467⟩,⟨Z1079,(R u121 Z2096 121),Z2802,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1125,(R Z2167 u122 122),Z2858⟩,⟨⟨(R u66 Z481 66),Z3953,(R u66 Z481 66),(R u66 Z481 66)⟩,(R (R (R Z1416 u26 26) u27 27) u60 60),(R u14 Z2333 14),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4082,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1657 u92 92),Z2481,Z3324⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R Z4158 u56 56),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R u37 Z1910 37),Z2688,Z3555⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,(R u71 Z1167 71),(R Z2217 u123 123),Z2907⟩,⟨⟨Z551,Z3992,Z551,Z551⟩,(R u90 Z1533 90),Z2361,Z3226⟩,⟨⟨(R u14 Z771 14),(R Z4110 u56 56),(R u14 Z771 14),(R u14 Z771 14)⟩,Z1752,(R (R Z2537 u81 81) u97 97),Z3382⟩,⟨Z999,(R u37 (R u7 Z1971 7) 37),(R u101 Z2734 101),Z3632⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1212,Z2261,(R u121 Z2939 121)⟩,⟨⟨(R Z595 u92 92),(R Z4013 u56 56),(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1579 u27 27),Z2401,(R Z3262 u123 123)⟩,⟨⟨(R Z806 u78 78),(R Z4126 u60 60),(R Z806 u78 78),(R Z806 u78 78)⟩,Z1825,(R Z2593 u122 122),Z3434⟩,⟨Z1032,Z2053,Z2783,Z3675⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3927,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1254 57),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4063,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,Z1606,(R (R Z2456 u44 44) u64 64),Z3305⟩,⟨⟨(R Z887 u2 2),Z4142,(R Z887 u2 2),(R Z887 u2 2)⟩,(R u37 Z1873 37),(R Z2644 u123 123),Z3488⟩,⟨Z1089,Z2126,Z2817,Z3721⟩⟩⟩,⟨⟨⟨⟨Z141,Z3783,Z141,Z141⟩,(R u7 Z1135 7),Z2183,Z2889⟩,⟨⟨Z494,(R Z3957 u60 60),Z494,Z494⟩,(R Z1469 u30 30),Z2340,Z3187⟩,⟨⟨(R u71 Z748 71),Z4091,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2485,Z3331⟩,⟨⟨Z973,(R (R Z4162 u56 56) u60 60),Z973,Z973⟩,(R u37 Z1915 37),Z2692,Z3586⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,(R u71 Z1174 71),(R Z2222 u123 123),Z2911⟩,⟨⟨Z567,(R Z3996 u60 60),Z567,Z567⟩,Z1541,Z2372,(R Z3233 u64 64)⟩,⟨⟨Z775,Z4114,Z775,Z775⟩,(R u66 Z1757 66),(R (R Z2563 u52 52) u58 58),Z3388⟩,⟨Z1006,(R u101 (R u71 Z1997 71) 101),(R u101 Z2742 101),Z3652⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1219,Z2265,(R u57 Z3010 57)⟩,⟨⟨Z599,Z4050,Z599,Z599⟩,Z1583,Z2409,Z3293⟩,⟨⟨(R u1 Z814 1),Z4130,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1843 u44 44) u52 52),(R Z2615 u52 52),Z3443⟩,⟨(R Z1046 u5 5),Z2057,Z2791,Z3691⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3935,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u101 Z2307 101),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z710 7),Z4068,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1628 u30 30) u64 64),(R (R Z2461 u44 44) u64 64),Z3309⟩,⟨⟨(R u66 Z906 66),Z4146,(R u66 Z906 66),(R u66 Z906 66)⟩,(R u101 Z1889 101),Z2675,Z3510⟩,⟨(R Z1098 u30 30),(R Z2142 u58 58),(R Z2830 u56 56),Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
