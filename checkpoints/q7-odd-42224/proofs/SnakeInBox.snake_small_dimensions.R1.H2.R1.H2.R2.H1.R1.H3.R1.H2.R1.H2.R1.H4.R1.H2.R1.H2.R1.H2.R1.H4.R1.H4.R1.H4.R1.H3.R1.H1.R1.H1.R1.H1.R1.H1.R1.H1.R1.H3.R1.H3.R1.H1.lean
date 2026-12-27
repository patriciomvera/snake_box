import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (lf 35736342700049) (lf 9371810785588751483038) (lf 141302345474209)) (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 1368103) (lf 128107668906181) (lf 16040960235)) (node (node (lf 6641530511650192507012) (lf 109961363914776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8707709976289488486564) (lf 121510599237829) (lf 811091)) (node (lf 102815008776339) (lf 30239992635415) (lf 105181121531399715726983244) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3473729) (lf 4630814725) (lf 4630814725)) (lf 123705863938193) (lf 141300197728417) (lf 59930162520101)) (node (node (lf 14026940553) (lf 3506533) (lf 14026940553) (lf 14026940553)) (lf 15637815463) (lf 15705260236) (lf 7315497005)) (node (node (lf 10256777031044749778962) (lf 109962706092076) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040468655) (lf 12617996332616565440534) (lf 8523833403)) (node (lf 10478164982626875817996) (lf 1414197357163397146) (lf 139103053717709) (lf 3178773))) (node (node (node (lf 40133852274697) (lf 3539273) (lf 40133852274697) (lf 40133852274697)) (lf 87650737709102135901454371) (lf 55531042021381) (lf 1062977070777794724)) (node (node (lf 46730922074131) (lf 3441009) (lf 46730922074131) (lf 46730922074131)) (lf 10994520702001000833058) (lf 15906480269) (lf 7449960551)) (node (node (lf 1261025489527685140) (lf 105565599039546) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11215908654132681342992) (lf 1008925627905540248) (lf 2089087)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 12913153249393756520478) (lf 3391773))) (node (node (node (lf 9887652997286160605188) (lf 3490133) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12148056227) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 86321931657363) (lf 3416479) (lf 86321931657363) (lf 86321931657363)) (lf 1417261) (lf 5839167571) (lf 7449976913)) (node (node (lf 972865490711117960) (lf 1736788) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959840803) (lf 53332555817045) (lf 3187075)) (node (lf 14966579351) (lf 9298010295745849426076) (lf 53332690051153) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (lf 87045020344130017658339344) (lf 175926222913568) (lf 8302034753247350751392)) (node (node (lf 2214731785) (lf 3440993) (lf 2214731785) (lf 2214731785)) (lf 1324087980348203042) (lf 128107668906121) (lf 1941613)) (node (node (lf 7822230220957683957892) (lf 126454038577176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8707709976289488437388) (lf 120960776315076) (lf 2089191)) (node (lf 837756402579759250) (lf 170427993604118) (lf 123709890978005) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (lf 123708011454617) (lf 1153027620231151776) (lf 13134568226422340206660)) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (lf 96768164659336) (lf 6241755205) (lf 68726792233005)) (node (node (lf 100615985504407) (lf 1409068) (lf 100615985504407) (lf 100615985504407)) (lf 12819226791) (lf 119311441764553) (lf 1711436586065690716)) (node (lf 88521223397517) (lf 105015911211163) (lf 9298167940976811344076) (lf 3277079))) (node (node (node (lf 10268778629) (lf 3260747) (lf 10268778629) (lf 10268778629)) (lf 93469629776035) (lf 125907840344261) (lf 1892455)) (node (node (lf 15944596496389) (lf 3539313) (lf 15944596496389) (lf 15944596496389)) (lf 102816082665643) (lf 6510223437) (lf 7449927727)) (node (node (lf 84122774184073) (lf 123158187999296) (lf 84122774184073) (lf 84122774184073)) (lf 12953460909) (lf 6241869907) (lf 210015244632158)) (node (lf 6375612447) (lf 106115557138605) (lf 140202833862875) (lf 3522845))) (node (node (node (lf 95117487743109) (lf 3424599) (lf 95117487743109) (lf 95117487743109)) (lf 125906229436579) (lf 179227241136199) (lf 7047274569)) (node (node (lf 117108525670547) (lf 3539325) (lf 117108525670547) (lf 117108525670547)) (lf 11068262641749675245580) (lf 5839151123) (lf 7449747505)) (node (node (lf 50031738724379) (lf 125359358771296) (lf 50031738724379) (lf 50031738724379)) (lf 169328347856916) (lf 51133398294557) (lf 3252619)) (node (lf 18144022470681) (lf 106115691405471) (lf 12986944728738600452128) (lf 3391789)))) (node (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (lf 123705863954589) (lf 175926222913568) (lf 9445746396616225063072)) (node (node (lf 5436088337) (lf 3539297) (lf 5436088337) (lf 5436088337)) (lf 15503515811) (lf 8560262138234951729288) (lf 68726792478821)) (node (node (lf 47830433718291) (lf 102265050841116) (lf 47830433718291) (lf 47830433718291)) (lf 7449485359) (lf 990910679573102740) (lf 1892535)) (node (lf 1286173) (lf 12819292311) (lf 121510733455517) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3260743) (lf 11074183301) (lf 11074183301)) (lf 8265006124671624741008) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 82814444134824463330082835) (lf 3359083) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 127555161342088) (lf 100344827939109294114897932) (lf 139104127590605)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (lf 1450033) (lf 119311441666201) (lf 208915598770268)) (node (lf 121508719763613) (lf 103366643761306) (lf 1826911) (lf 3424537))) (node (node (node (lf 13490069641) (lf 3244369) (lf 13490069641) (lf 13490069641)) (lf 55528894275619) (lf 125907571875973) (lf 61029808365639)) (node (node (lf 46730922074117) (lf 3506547) (lf 46730922074117) (lf 46730922074117)) (lf 102816082649251) (lf 5436416017) (lf 13503584176538450182190)) (node (node (lf 119307280507017) (lf 116561655005256) (lf 119307280507017) (lf 119307280507017)) (lf 864788446912544912) (lf 6376087579) (lf 1153061708313116862)) (node (lf 10551960966121102983190) (lf 139101174472877) (lf 140202833862815) (lf 3178785))) (node (node (node (lf 918820095555379332) (lf 3359067) (lf 918820095555379332) (lf 918820095555379332)) (lf 12148056197) (lf 1646665) (lf 15638257865)) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (lf 11068532857727317475340) (lf 51132995624981) (lf 1657385143260479536)) (node (node (lf 10404369013426501156891) (lf 138553766936676) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103915996881045) (lf 53332555767837) (lf 3318163)) (node (lf 53328528793625) (lf 140200686117047) (lf 123710025212065) (lf 3457327)))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (lf 88521223381137) (lf 141300197744829) (lf 7181492323)) (node (node (lf 10805715085) (lf 3375461) (lf 10805715085) (lf 10805715085)) (lf 11879637157) (lf 181426532859980) (lf 7315693645)) (node (node (lf 30238650327059) (lf 98967589650476) (lf 30238650327059) (lf 30238650327059)) (lf 11142328842871013457958) (lf 1540282755446358086) (lf 8389615707)) (node (lf 51129505521685) (lf 67623924883483) (lf 123709890928797) (lf 3440913))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (lf 6644080675) (lf 55531042054213) (lf 128108474179749)) (node (node (lf 84672462880915) (lf 3211631) (lf 84672462880915) (lf 84672462880915)) (lf 32438747504683) (lf 15906480325) (lf 1135037413930598604)) (node (node (lf 963870386419851410) (lf 138550545711156) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737416605713) (lf 123709622395033) (lf 140754468831420)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 53332690001951) (lf 3195163))) (node (node (node (lf 24740152582149) (lf 3375445) (lf 24740152582149) (lf 24740152582149)) (lf 55528894275589) (lf 1026937276964864197) (lf 13208364209916567371846)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (lf 1053937981860438178) (lf 123709085524113) (lf 139654017663206)) (node (node (lf 7969714099905612644488) (lf 1638472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 14967087323) (lf 141304224555201)) (node (lf 14966595743) (lf 139100905971869) (lf 1144037465621479582) (lf 3211559))) (node (node (node (lf 385055) (lf 3162463) (lf 385055) (lf 385055)) (lf 125906229502117) (lf 12101424440460528091144) (lf 7449976939)) (node (node (lf 99516339626117) (lf 85772107743256) (lf 99516339626117) (lf 99516339626117)) (lf 130304812916909) (lf 1531274456545771540) (lf 1657384043480219696)) (node (node (lf 120407194837147) (lf 2080894) (lf 120407194837147) (lf 120407194837147)) (lf 12148048020) (lf 68725718556749) (lf 3449251)) (node (lf 53328528777241) (lf 105015911309471) (lf 141302345490593) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (lf 53328528744465) (lf 9371810785588483047582) (lf 141302345441441)) (node (node (lf 11678236816) (lf 3342687) (lf 11678236816) (lf 11678236816)) (lf 30239724199971) (lf 119310502109321) (lf 15906726059)) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8707655931444491223180) (lf 121510599237781) (lf 811059)) (node (lf 120407194820755) (lf 170427993702438) (lf 105180088500219139439820828) (lf 3383707))) (node (node (node (lf 78582687194285503361908741) (lf 3506497) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123708011454621) (lf 141300197630113) (lf 55531981545509)) (node (node (lf 11879587985) (lf 3539301) (lf 11879587985) (lf 11879587985)) (lf 15637733513) (lf 1679437) (lf 68726792429645)) (node (node (lf 87421443301523) (lf 116559775957036) (lf 87421443301523) (lf 87421443301523)) (lf 11745452199) (lf 122610110881943) (lf 8255266875)) (node (lf 10478164980977407000588) (lf 11585104749883086422042) (lf 121510330736797) (lf 3195157))) (node (node (node (lf 1188963496839159812) (lf 3162443) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11208532131) (lf 11953868503918762827780) (lf 127558718357668)) (node (node (lf 29139004465171) (lf 3457393) (lf 29139004465171) (lf 29139004465171)) (lf 10994736874783114616866) (lf 1712209) (lf 8523735147)) (node (node (lf 1261021641035644936) (lf 1523770) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11879702701) (lf 1008925627771322520) (lf 1720444884832075870)) (node (lf 1302559) (lf 103916399599773) (lf 12913288357932669026334) (lf 3440925))) (node (node (node (lf 9887797112474236461060) (lf 3539285) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15369281699) (lf 56630687899719) (lf 1908841)) (node (node (lf 99516071190675) (lf 3441021) (lf 99516071190675) (lf 99516071190675)) (lf 26941055131685) (lf 6107603027) (lf 7449976881)) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 68725987057755) (lf 3195139)) (node (lf 14966841503) (lf 9298023808193998979228) (lf 53332690051105) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (lf 87046200935750735069642768) (lf 21475369008) (lf 9445746397716005191840)) (node (node (lf 3288473609) (lf 3473761) (lf 3288473609) (lf 3288473609)) (lf 1324114368627269666) (lf 8560262142083443769540) (lf 7315742821)) (node (node (lf 7822230220957885309060) (lf 1245208) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1433647) (lf 120960776315028) (lf 2089175)) (node (lf 981871590655615122) (lf 1396146124410372118) (lf 139103322218715) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (lf 123708011454609) (lf 9445602264933595480224) (lf 13134568226422340206628)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (lf 127555161342116) (lf 5167947789) (lf 139104127639781)) (node (node (lf 118208171548823) (lf 105565196386356) (lf 118208171548823) (lf 118208171548823)) (lf 16040452263) (lf 119311441764505) (lf 208915598884972)) (node (lf 103914654638235) (lf 104466222637226) (lf 8265136760400524181660) (lf 3293463))) (node (node (node (lf 110511187370117) (lf 3293515) (lf 110511187370117) (lf 110511187370117)) (lf 1351717) (lf 112713432342661) (lf 57731273482311)) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (lf 102815948431523) (lf 53331750395921) (lf 8523735087)) (node (node (lf 119307280507029) (lf 125357211287616) (lf 119307280507029) (lf 119307280507029)) (lf 11879686289) (lf 6241869851) (lf 1720444884832075870)) (node (lf 2080595991) (lf 106115557138589) (lf 123710025195679) (lf 3359007))) (node (node (node (lf 95118293082253) (lf 3473751) (lf 95118293082253) (lf 95118293082253)) (lf 12148121765) (lf 14362935495) (lf 7047258185)) (node (node (lf 117110136283283) (lf 3359103) (lf 117110136283283) (lf 117110136283283)) (lf 11068532859376786292772) (lf 12470404365078758055954) (lf 7315529777)) (node (node (lf 32437673615379) (lf 1835104) (lf 32437673615379) (lf 32437673615379)) (lf 1387137825643986964) (lf 68725718605853) (lf 3260675)) (node (lf 35736342749213) (lf 140200686117051) (lf 1585320401457250336) (lf 3440941)))) (node (node (node (node (lf 872488965) (lf 3440955) (lf 872488965) (lf 872488965)) (lf 106113677910169) (lf 175926222913568) (lf 6913040483)) (node (node (lf 5436219409) (lf 3228003) (lf 5436219409) (lf 5436219409)) (lf 12282355879) (lf 8560262142083443769480) (lf 59930565189677)) (node (node (lf 30238650343447) (lf 105563585773596) (lf 30238650343447) (lf 30238650343447)) (lf 3154468903) (lf 1761367) (lf 1761463)) (node (lf 18143888236565) (lf 12282290327) (lf 139103053766813) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3293511) (lf 13221666949) (lf 13221666949)) (lf 1335331) (lf 46734412161093) (lf 13134568226422339960868)) (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (lf 127555161325704) (lf 14027432133) (lf 139104127590573)) (node (node (lf 819742003801809042) (lf 123157382692916) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737416622125) (lf 123709622493385) (lf 141304224653533)) (node (lf 121506572181645) (lf 104466155389082) (lf 53332690034775) (lf 3490073))) (node (node (node (lf 13490135177) (lf 3342673) (lf 13490135177) (lf 13490135177)) (lf 29140078338053) (lf 125908377247941) (lf 61029808365607)) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (lf 129204361715875) (lf 6510223377) (lf 131407411994799)) (node (node (lf 88520954912905) (lf 123158724870216) (lf 88520954912905) (lf 88520954912905)) (lf 3691421747) (lf 6107586587) (lf 141304359002337)) (node (lf 10805829787) (lf 139101174472861) (lf 140202699612375) (lf 3391779))) (node (node (node (lf 918828891648401540) (lf 3178845) (lf 918828891648401540) (lf 918828891648401540)) (lf 15369412773) (lf 40136939708425) (lf 15638241481)) (node (node (lf 99516071190661) (lf 3473791) (lf 99516071190661) (lf 99516071190661)) (lf 11068532859376786243596) (lf 46734814781461) (lf 13577299093589848621104)) (node (node (lf 10404369013426501148690) (lf 1884262) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103366241058964) (lf 68725987057741) (lf 3326211)) (node (lf 53330676293663) (lf 140200686117039) (lf 141302345490649) (lf 3522863)))) (node (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (lf 106113677893785) (lf 141300197744817) (lf 6913024035)) (node (node (lf 11879456909) (lf 3391845) (lf 11879456909) (lf 11879456909)) (lf 11208532105) (lf 1794253) (lf 7315693613)) (node (node (lf 47832446984211) (lf 100067101294636) (lf 47832446984211) (lf 47832446984211)) (lf 11879702699) (lf 1540282755446358038) (lf 8389615675)) (node (lf 10477894764999764770828) (lf 1414162721943142426) (lf 139103322218701) (lf 3457297))) (node (node (node (lf 13745036271621) (lf 3424585) (lf 13745036271621) (lf 13745036271621)) (lf 2886000675) (lf 46734143692805) (lf 130307497435301)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 32438613270563) (lf 13758931085) (lf 1067481769849749676)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 4362477613) (lf 1008925627905638600) (lf 140754468700348)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 69825498701855) (lf 3244315))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (lf 10773132750418740527108) (lf 954875284611965060) (lf 13208364209916567371814)) (node (node (lf 46732801122309) (lf 3219847) (lf 46732801122309) (lf 46732801122309)) (lf 1053944579064430763) (lf 123159329734856) (lf 131407344877742)) (node (node (lf 972865490711134356) (lf 138551887888456) (lf 972865490711134356) (lf 972865490711134356)) (lf 3959873587) (lf 14832853147) (lf 141304291885280)) (node (lf 10671579287) (lf 139100905906333) (lf 1144037465621446814) (lf 3227943))) (node (node (node (lf 148437157003280) (lf 3211615) (lf 148437157003280) (lf 148437157003280)) (lf 125905692565637) (lf 12101532526851584983048) (lf 7315742763)) (node (node (lf 117108525670533) (lf 94568200896536) (lf 117108525670533) (lf 117108525670533)) (lf 130304007577741) (lf 1531270608053633044) (lf 1007715)) (node (lf 102814874558611) (lf 103366241058964) (lf 51132995575837) (lf 3482023)) (node (lf 35736342732817) (lf 140200551866543) (lf 141302345474265) (lf 3424565))))) (node (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (lf 53330676293657) (lf 9371806279240076607646) (lf 141302345375905)) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (lf 56628540137507) (lf 128106595131529) (lf 16040943787)) (node (node (lf 7822230220957885309074) (lf 123155503644696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8707709976289488486540) (lf 119311307415701) (lf 679987)) (node (lf 120409073901723) (lf 170427993702422) (lf 105181121531399715726983196) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (lf 106113677861009) (lf 869299194305052832) (lf 57731139018789)) (node (node (lf 14027202705) (lf 3359079) (lf 14027202705) (lf 14027202705)) (lf 11879620745) (lf 5436448837) (lf 68726792429613)) (node (node (lf 100615582834835) (lf 123156845821996) (lf 100615582834835) (lf 100615582834835)) (lf 12819226795) (lf 999917878962077846) (lf 8255135803)) (node (lf 10478164982626875768844) (lf 11585104749883086422042) (lf 139103053717661) (lf 3211543))) (node (node (node (lf 1188989885118226436) (lf 3195211) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 11476967587) (lf 11953940561512800755716) (lf 129757741613220)) (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (lf 10994736881380318601250) (lf 53331750395977) (lf 7449960495)) (node (node (lf 1261025489527685128) (lf 109964048269376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106114751783085) (lf 1794139) (lf 210015244730478)) (node (lf 2214846491) (lf 139100906021037) (lf 12913288357382577635358) (lf 3473693))) (node (node (node (lf 9887797121270329483268) (lf 3359063) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 99517413499043) (lf 179226167279687) (lf 7047274597)) (node (node (lf 117108257235091) (lf 3473789) (lf 117108257235091) (lf 117108257235091)) (lf 59926672416811) (lf 5704933395) (lf 7449944145)) (node (node (lf 32437673631771) (lf 1753174) (lf 32437673631771) (lf 32437673631771)) (lf 1387137825643986964) (lf 53332555816989) (lf 3219847)) (node (lf 8191210140627843104918) (lf 106115691405495) (lf 1585320401457348688) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (lf 88521357631641) (lf 21475368992) (lf 9445746397716005126304)) (node (node (lf 5435957257) (lf 3490145) (lf 5435957257) (lf 5435957257)) (lf 11745419427) (lf 7969930299079227113608) (lf 8389501035)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 3288719403) (lf 118761551593620) (lf 2089143)) (node (lf 981886983952629915) (lf 105015642742935) (lf 123709890977949) (lf 3326221))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (lf 8264866511433774596240) (lf 1153027620231053472) (lf 107598382910851810972958756)) (node (node (lf 1812111379) (lf 3506535) (lf 1812111379) (lf 1812111379)) (lf 1044931881714614408) (lf 7315628109) (lf 130307900350637)) (node (node (lf 118209782161559) (lf 109963242962996) (lf 118209782161559) (lf 118209782161559)) (lf 16040583343) (lf 123709622509769) (lf 208915598884956)) (node (lf 121506840682651) (lf 104466222637210) (lf 9298167940976811278492) (lf 3375385))) (node (node (node (lf 13490004101) (lf 3342667) (lf 13490004101) (lf 13490004101)) (lf 29140078338083) (lf 125908377215173) (lf 57731273482279)) (node (node (lf 46731190542357) (lf 3391859) (lf 46731190542357) (lf 46731190542357)) (lf 129204227498147) (lf 6510223433) (lf 69826438324327)) (node (node (lf 88520954929289) (lf 126456722931776) (lf 88520954929289) (lf 88520954929289)) (lf 106114751766673) (lf 6376087635) (lf 17249067199)) (node (lf 6375596059) (lf 139101174472885) (lf 140202833862871) (lf 3440927))) (node (node (node (lf 95118293049477) (lf 3490135) (lf 95118293049477) (lf 95118293049477)) (lf 11611185285) (lf 15436677319) (lf 128108608659657)) (node (node (lf 86321931657349) (lf 3383707) (lf 86321931657349) (lf 86321931657349)) (lf 90673421184014633310388236) (lf 1744981) (lf 7047094321)) (node (node (lf 50031738707987) (lf 138553498501216) (lf 50031738707987) (lf 50031738707987)) (lf 1387137825643986964) (lf 53332555767885) (lf 3285391)) (node (lf 53328528793629) (lf 106115691372719) (lf 1585320401323032608) (lf 3457325)))) (node (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (lf 123705863954585) (lf 106115691421873) (lf 7181475939)) (node (node (lf 82209907429036952849055752) (lf 3309923) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15503581351) (lf 876621) (lf 68726792478765)) (node (node (lf 47830836387863) (lf 123155772080156) (lf 47830836387863) (lf 47830836387863)) (lf 7449468971) (lf 52232641470487) (lf 8523849851)) (node (lf 51129505521691) (lf 104465886920854) (lf 123709890928845) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (lf 2617548835) (lf 55530505183301) (lf 130307766132933)) (node (node (lf 10403094675) (lf 3441003) (lf 10403094675) (lf 10403094675)) (lf 1400875) (lf 14832771277) (lf 130307497500845)) (node (node (lf 963857191877664914) (lf 125356405981236) (lf 963857191877664914) (lf 963857191877664914)) (lf 3288719405) (lf 123709622493337) (lf 139104127525053)) (node (lf 121508719730837) (lf 106115557187765) (lf 69825498701915) (lf 3522841))) (node (node (node (lf 900803498022609028) (lf 3277139) (lf 900803498022609028) (lf 900803498022609028)) (lf 55528894341157) (lf 117111747289221) (lf 56631493189671)) (node (node (lf 29139004465157) (lf 3252619) (lf 29139004465157) (lf 29139004465157)) (lf 129205167055019) (lf 12396644407632368042000) (lf 140203773485231)) (node (node (lf 119307280490633) (lf 125357748158536) (lf 119307280490633) (lf 119307280490633)) (lf 3959857203) (lf 8255135771) (lf 141304359002305)) (node (lf 10805829783) (lf 103915996946589) (lf 122610245099679) (lf 3178789))) (node (node (node (lf 253969) (lf 3195229) (lf 253969) (lf 253969)) (lf 15369281669) (lf 44535120453641) (lf 128108541542600)) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (lf 130304007577771) (lf 51132995510293) (lf 1657385143260282928)) (node (node (lf 87421711769747) (lf 138553901154406) (lf 87421711769747) (lf 87421711769747)) (lf 12617949348) (lf 53332555702301) (lf 3350935)) (node (lf 18143888220177) (lf 140200686117023) (lf 123710025179297) (lf 3178801)))) (node (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (lf 123705863938201) (lf 141300197744801) (lf 13060772241828668530722)) (node (node (lf 10805715081) (lf 3424613) (lf 10805715081) (lf 10805715081)) (lf 15637733541) (lf 1925325) (lf 8389501005)) (node (node (lf 47832447049751) (lf 102266124582956) (lf 47832447049751) (lf 47832447049751)) (lf 11879702695) (lf 1540278906820018198) (lf 8523833451)) (node (lf 85837127537679366701088780) (lf 1414197357163462698) (lf 123709890863261) (lf 3358995))) (node (node (node (lf 40133315338245) (lf 3457353) (lf 40133315338245) (lf 40133315338245)) (lf 6644097059) (lf 55530236715013) (lf 129757943210180)) (node (node (lf 15944596496403) (lf 3375473) (lf 15944596496403) (lf 15944596496403)) (lf 58826892337187) (lf 15906611405) (lf 1135037413930401964)) (node (node (lf 18143619768341) (lf 1490998) (lf 18143619768341) (lf 18143619768341)) (lf 3288702993) (lf 1008925627905638552) (lf 139104060407996)) (node (lf 8117414157133615939724) (lf 103916399665325) (lf 69825364451415) (lf 3277083))) (node (node (node (lf 24740957888517) (lf 3424597) (lf 24740957888517) (lf 24740957888517)) (lf 10773348923200854310916) (lf 1026932878649892996) (lf 13208337187768711561254)) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1053944578930204834) (lf 114912656949392) (lf 139654017663150)) (node (node (lf 972861642219094152) (lf 123159530176596) (lf 972861642219094152) (lf 972861642219094152)) (lf 3691405347) (lf 122060556427418) (lf 141304291655872)) (node (lf 12819095707) (lf 7084401006900703232156) (lf 1144036915530088606) (lf 3260711))) (node (node (node (lf 1302673) (lf 3244383) (lf 1302673) (lf 1302673)) (lf 125906229436549) (lf 12101532530700077023240) (lf 7449960491)) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (lf 130303739076749) (lf 12544200348022960848916) (lf 1007699)) (node (lf 120407060603027) (lf 103366241058964) (lf 68725718556701) (lf 3514795)) (node (lf 53328528777233) (lf 140200551866527) (lf 123709890961569) (lf 3473717))))) (node (node (node (node (node (lf 141839281831940) (lf 3424567) (lf 141839281831940) (lf 141839281831940)) (lf 53330676293649) (lf 1581121) (lf 9445746397716005191888)) (node (node (lf 1140957193) (lf 3408225) (lf 1140957193) (lf 1140957193)) (lf 56628540203047) (lf 128107668971721) (lf 130857723322538)) (node (node (lf 7822230218758660702340) (lf 125354526933016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8707709974640019669132) (lf 121510330671253) (lf 1666398938913718322)) (node (lf 120409073868947) (lf 1396146124410372118) (lf 105181121531399715726917660) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (lf 123705863905425) (lf 1153027620231151792) (lf 59930162274341)) (node (node (lf 7674638256168252833928) (lf 3408231) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15637815433) (lf 6241787981) (lf 59930162339885)) (node (node (lf 118207768879251) (lf 125355869110316) (lf 118207768879251) (lf 118207768879251)) (lf 16040452267) (lf 123709622509781) (lf 2072701)) (node (lf 88521223397525) (lf 105016045559979) (lf 139103053652125) (lf 3227927))) (node (node (node (lf 9731907717) (lf 3244363) (lf 9731907717) (lf 9731907717)) (lf 11476983971) (lf 11953940565911115702276) (lf 1062977070777794724)) (node (node (lf 46732801122323) (lf 3506545) (lf 46732801122323) (lf 46732801122323)) (lf 96218878664867) (lf 5436448841) (lf 8523735143)) (node (node (lf 1261025489527668744) (lf 116561118134336) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953460911) (lf 6376104027) (lf 210015244730462)) (node (lf 2214846487) (lf 139100906021021) (lf 123710025195735) (lf 3490077))) (node (node (node (lf 86321394720901) (lf 3408215) (lf 86321394720901) (lf 86321394720901)) (lf 125905692565667) (lf 179227241021511) (lf 57731273498697)) (node (node (lf 99516339626131) (lf 3506557) (lf 99516339626131) (lf 99516339626131)) (lf 24741897609229) (lf 6107619411) (lf 7449944113)) (node (node (lf 32437539397651) (lf 138552827412566) (lf 32437539397651) (lf 32437539397651)) (lf 169328347856932) (lf 68725718605909) (lf 3227907)) (node (lf 1318945) (lf 106115691405487) (lf 1585320401457348640) (lf 3375405)))) (node (node (node (node (lf 10872832132) (lf 3359035) (lf 10872832132) (lf 10872832132)) (lf 106113677910173) (lf 175926222913568) (lf 9445746397715736690848)) (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (lf 12282290339) (lf 8560226109437932765320) (lf 7315742765)) (node (node (lf 30238247673875) (lf 94568469331996) (lf 30238247673875) (lf 30238247673875)) (lf 3288719399) (lf 120960574849172) (lf 1892567)) (node (lf 981886983952621714) (lf 12819292327) (lf 139103053766869) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3227975) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624773776) (lf 1153027620096835744) (lf 13134550210374361710628)) (node (node (lf 1812127763) (lf 3539303) (lf 1812127763) (lf 1812127763)) (lf 127554490237064) (lf 7315496973) (lf 139104127639725)) (node (node (lf 100615985488019) (lf 116560312827956) (lf 100615985488019) (lf 100615985488019)) (lf 8781505959783715651750) (lf 123709622509721) (lf 1711436586065690716)) (node (lf 121506572230805) (lf 855787295844155546) (lf 9298154428528259072156) (lf 3408153))) (node (node (node (lf 10268844169) (lf 3440973) (lf 10268844169) (lf 10268844169)) (lf 55528357404707) (lf 117111478853765) (lf 61029942616103)) (node (node (lf 29138736029701) (lf 3424627) (lf 29138736029701) (lf 29138736029701)) (lf 129205167038635) (lf 53331750363153) (lf 69826438291503)) (node (node (lf 119307817394327) (lf 1572928) (lf 119307817394327) (lf 119307817394327)) (lf 12953460881) (lf 8255168603) (lf 17114587327)) (node (lf 6375596055) (lf 106115557073053) (lf 123710025162911) (lf 3522847))) (node (node (node (lf 112711552966797) (lf 3539287) (lf 112711552966797) (lf 112711552966797)) (lf 15369347237) (lf 15436792007) (lf 15638257893)) (node (node (lf 99516339658901) (lf 3408255) (lf 99516339658901) (lf 99516339658901)) (lf 11068532859376786292748) (lf 51132995625029) (lf 1657385143260479568)) (node (node (lf 10404368998033204142098) (lf 1867876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 169328347742228) (lf 68725987057749) (lf 3293443)) (node (lf 35736342749209) (lf 106115691372703) (lf 123710025212113) (lf 3522861)))) (node (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (lf 123708011454623) (lf 106115691421857) (lf 6778806307)) (node (node (lf 9731940489) (lf 3342691) (lf 9731940489) (lf 9731940489)) (lf 1035927981531652258) (lf 876635) (lf 8389501029)) (node (node (lf 47832447000599) (lf 1277980) (lf 47832447000599) (lf 47832447000599)) (lf 7449468967) (lf 52232641372183) (lf 8389615723)) (node (lf 51129237069845) (lf 1531963) (lf 139103322218709) (lf 3326223))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2885984291) (lf 42336097181701) (lf 130307766132901)) (node (node (lf 10403111059) (lf 3539307) (lf 10403111059) (lf 10403111059)) (lf 25841543503907) (lf 14832738501) (lf 139104127393965)) (node (node (lf 963870386419859607) (lf 1474612) (lf 963870386419859607) (lf 963870386419859607)) (lf 4362477615) (lf 119311307448473) (lf 140754468831452)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 69825498701911) (lf 3162395))) (node (node (node (lf 1155085) (lf 3342675) (lf 1155085) (lf 1155085)) (lf 55528357404677) (lf 125908377182341) (lf 61029808136231)) (node (node (lf 46731190509573) (lf 3449251) (lf 46731190509573) (lf 46731190509573)) (lf 129205167022243) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 720660063086346376) (lf 126457259802696) (lf 720660063086346376) (lf 720660063086346376)) (lf 3557187619) (lf 104576584825608357357961242) (lf 141304358772929)) (node (lf 12819112095) (lf 139100905971885) (lf 1008928926708973726) (lf 3309861))) (node (node (node (lf 385041) (lf 3277149) (lf 385041) (lf 385041)) (lf 99517413499013) (lf 12101532530700077023300) (lf 1925227)) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (lf 130303739125901) (lf 1531274456545771588) (lf 1657385142991847472)) (node (node (lf 102815008792731) (lf 2064508) (lf 102815008792731) (lf 102815008792731)) (lf 12617949332) (lf 68725987057693) (lf 3416479)) (node (lf 35736342732825) (lf 105015911309487) (lf 123710025113761) (lf 3375413)))) (node (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (lf 106113677893777) (lf 106115557105825) (lf 1876069)) (node (node (lf 11879456905) (lf 3457381) (lf 11879456905) (lf 11879456905)) (lf 11879637129) (lf 1925339) (lf 8389500973)) (node (node (lf 10256632915856673923090) (lf 105564659515436) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12819243183) (lf 1540282755446259734) (lf 8523833435)) (node (lf 10478164982626875818004) (lf 1414197357163462682) (lf 139103322218653) (lf 3391763))) (node (node (node (lf 40133852209157) (lf 3490121) (lf 40133852209157) (lf 40133852209157)) (lf 6644129827) (lf 55531042086981) (lf 129757943210148)) (node (node (lf 29138736029715) (lf 3408241) (lf 29138736029715) (lf 29138736029715)) (lf 58827831877675) (lf 14832738445) (lf 1957999)) (node (node (lf 10330320810210796666888) (lf 138550679928886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362477585) (lf 977398781112287384) (lf 1153060608667254972)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 69825364418591) (lf 3326235))) (node (node (node (lf 42334217805837) (lf 3473749) (lf 42334217805837) (lf 42334217805837)) (lf 11611185315) (lf 1026937276964839556) (lf 13208364209916567142438)) (node (node (lf 83418980732527781374738436) (lf 3391869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1053944579064422562) (lf 123159329734800) (lf 139654017630382)) (node (node (lf 972865490711134344) (lf 125358553464916) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691405331) (lf 1810525) (lf 3162371)) (node (lf 12819095703) (lf 9298023808194401632412) (lf 1843297) (lf 3309863))) (node (node (node (lf 1433745) (lf 3277151) (lf 1433745) (lf 1433745)) (lf 8412526040113556504708) (lf 12101532530700077006856) (lf 109412288176133265261609002)) (node (node (lf 117110136283269) (lf 105563317338136) (lf 117110136283269) (lf 117110136283269)) (lf 6936768500368374268044) (lf 1531274456545656852) (lf 1007667)) (node (lf 120409073885339) (lf 1499191) (lf 68725718491165) (lf 3522821)) (node (lf 53330676293661) (lf 7084410014100092207262) (lf 141302345474257) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186433e88430812206c3c188a50cb224144398580920b198c157487390e624d4137891890e7295413589269087299c3b0c57d0ae225a228ac93714ba258224bc07700061f8c24b8a4c87330434140807500ee00ec52483810002296c09089050116022401e8085002e005400c80130072000c1cc8409103a1ddc3e087e90ff2069417983650a9619ec52684990eca210c42487d90ec21db414588730f7a05cc1cb862d0a2923f6130898e8a2b192434482e10a2a29cc4808903120e23f4226867304e6191a28ac6890abe101c28981910afa15c4485851512b2193653186731269145615785810a2a181629c896a8b0328cc496451585620abc0af815d06a20204117851514aa0f7449c846f0926181439f451592fa24d21ccc10d050201d403b803b14920e040008a5b02422414046808b011200f40428017002a004c01c800314a60d9452587f70ff21fec42188451092212c3c187770ef21d843b2876d0ee2232c44388bf0f861fac43987d90f7a1f940d282f30516125c0b983990c9a184c352870709c214542f585808c9b0a04086864d121629ce17081910d3e16042ef8959150229cc339896e950314dc4b04a738562057c5398351010208ba539c34714db084c0414a57889a18f2326c4e10e0e194c32686f694a70434140807500ee00ec52483810002296c09089050a2602340458089007a005c00a8019002600e40018a730a9629343b287d9051619245408a530c5b184c34d866505e629f43164a5394da0bcc3f48777117e295c529892d126a24bc237844d0ce614dc2484a5394a6198c37c4a8180ee000c086828100ea00ec52483810002296c09089050072004c00c8015002e00f4044808b14e6152c52687650fb20a2c2be857109c225a43098a7f0cf61264424876d0f7a05cc1cc870711961e0c42c84fa94ff0bcc3188a7d8fd629ee46b889c92d3295c4b4892d125629ac499496992d225144ad895514f30f3453bc27306e925a652a895392d2254c53ac53902bd29ce0d287c30f8a1de43bd885d0fda0bcc530869b14db1a2434f8a5714da24b449a892f14e31134537c6730c7929b652f894512a2256c4aa83cd01ee09cc1be4953929608a44b449058116022401e803b010a005c00a8013007200445368777103a102448283650ff61de43e187eb12a529b63e087e912a7069425682f2920b128c35082f30fda1dec3e281a50abe15d42bd857f14de187c4a9890d11fe241447e875914d30f3439d495392a629b4534495392ba254c4a8845d0a6a03dc288495d94ba25744a38a6b8a7229aa537ca6f14af2404483867314ad29be5348a5f14db24bc49589330a6e29ae114815e94d325144a9895112b6137429a82290eb21842533c1a50f8629963bc885d09fd296e03b80030f4a1ea43b2876d0fc61f741458497149a022c0448017002a004c52d81a50f8a1dec3f686a105e5298e52a896e8c9f193c3a24a6189c213f2529ca5f14a6255252fca5d14aa257a52ec0f70a6e057252dc08d0116005c00984ad05e61fa43bb88bf0df2193c37a4a598a62259252bc90714a623f252ac67314a709cc1574a518a6e142c28480f7089a24d2527c6530e89125e24b81690589293642287b900ea00040b982bf0931292e1b287fb0ef21f0c3f581a505e612b42a5867b093129260018001023e0a243d488bb0fb9291e3a18a4594362212521c3851483050451fc80311da1eb251ec07b09321e4451dc8db108928e62cc850a946f169439d4a358b2e142a519c27312a928c64e78412938b27142054a2f90462236447888c945b179c515c8df145323844434a27903a104a512c9cd117d288e50d88bc944303ac1bb4a0b941623aa454c8d7115120363c0880c943f15c40ff85e6943b226450dc8ed11d528661ba837701d6265a50bc8a911ae23c2099c1db016e04ca50ac5b70bcd284e2d2873c942323c4403c8d7100d283e4788a0d91ae21a2505c8ed103528263c08800940f1fe447087ae940b1c1c39688cb140723b446e4a0193b21ffa4ffc0e50a1527f607b80f313ef190c4fb863e93f715f439649f984960aca4fbc4b908b527d6113808293e7232c38349f189c215f427c49ef80f601143c788d90f0927b607e837a93d701ac1844797906a1dd603d87750f2d27a62bb85e693cf0a0415449e584aa0d9a4f1c247052d27861ce872b05ca102a4efc4e10e0d27761aa872f06d2276e4d188e293b31df443049d786aa0da24e8c20513a127564e7840c93a7238440e49d1881a1cb44e7c81d139b238446f49cb84e60de24e4c899138f23b445249c58706270e40d89c191da200a4dfc8d7103d26f60d2819f00ba059c0b289bb800e01ec3b188db0f211da600387678ed21d9a4dcc62b136f1ff44dac8c5113d26ce1aa836693630d4c1b349af86a60da2412c781104926b6470885a87ff01f403f83fe9357001c24c876711aa211a4d4c5970e6d269e1e68738934b207c1a9836713471de43fd49a1800e1dd43b9499f8e361caa4cec8030709266e47087f88feb1e3c46c87f4933309ac1ba421184420844041499784c209c40074995848a003a4c9c65b13231c0c1c1498f81c6003a4c6c2870d92196a4c5c11d0b72146c3828384931313242ba85ec930f15942d985e6930b113428449839252260619d840a92ff0dd41bb897d81c603cc4bdc261001d) (ReplayFast.packedGroup 6 0x6400987ec9493298c4b049fd94d61fb44b5497587d2020a4aec039023e02340458017003224244ae496d913e231442f49098cc619c43398973126e25bc309862f0fd6226c4bb87770d2e24224aec349150e0aca4adc29312b9253633187eb129a256a4afc28f072916061b18580863f0c7c0eb808292bb0fb41ca49578ec225ba4aaca6d02bd254e1a38293056125461b6877b0ff91fb62b881a50f861de43fd885d06da1c1427e47c98f021f2220fc8c50fd9047e086808d0116022401e8085002e005400c80130072107c4a28921023e24b43f5895b0b02198c4a6c69f0df20bcc3f488be8b0324b43f5895b152216041b286a512a229fc07b861302ae255c109829501051fae1e6897e8b0325542c089fd06f1107e20f89288f8b0d1c041441f821a02340458089010a005c00a8019002600e4008841f023e24da326c8bf092f238444d411f80ee022c044803b00ea005c00a801300020dbc3fb87fb0f061de440187c30fd6069417982e90a9612b433d8499092e21243b2876d0f4a1ef408f890502e518b615982b1048609fa20fc41f0c9a1f1433186710c5a25fa483c2b5076118b6483862d129925261308374920f0f3448347c582c6107c3e2864c924f226c3bb8909917e1be2483c9070d4a0bcc53e8632920f18b44ba490586b60e0a1b2c6a50afa0d9417947c595060abc1bc80e3001e0a443b0c62d12e5107e339827314ba0d8c31f868906ea0bcc3f587ed0ef21dec42e87c5034a107c3b0895d079a15dc4b1441f94aa19cc13982b3063a29342be8351079a107c53a896c92030f341ba464d94ba254c326895e91f71ddc3d5c8870bd91dc63b887aa8927124c24884b308bd1936526857114510e663bc88888703138427d4365834a1fb446287c480ef0e6403a8077007629241c08281021a02340458089007a021400b80150032004c01c801106ca193400a80170112022c03a8077007629241c08927050200f400c803911f6256448086630ce225cc3098a8892030abc543892891f700f44ac80390502005400b8089011601d403b803b14920e0449389048c9b004401c80130032005400b8085007600f4044808b011a0434140807500ee29241c0839906ca2a14326890111f623fc1a48a67120e0dac3fe877b113e2424158491f8afa1cba484c6630ce218bc30989088c9b00e40098019002a005c042803b007a0224046810d050201d403b8a490022022c1c0839906ca2a14326836b0ff61ff43ff87790ef61df43e1889f10c2256448f86630ce218bc4a3c61312e5247e15782b110e6247c12f8343001e020c4a48a5f128d252652d853909fe15c44a44a5b82be08544a48a518ae20692439c3491251193601c80130032005400b8085007600f4044808d021a0a0403a807714920044045838107320d94542836b0ffe1df44308a5b002200e4042803d021a21cc00a80190c9a2942549c7a5124b236c3dc464d8ce62494157436586ca193420482e9125720743f4c8e10fd10d961b282e912561fea326c64d121524d607580b892631c0427d464d8c9a24c449b4933879a0dda498c933126224d2546c0e306ed24d61588261129e0d1c546800e92670abc498c6630d3618cc53e82ec9257235c3f5464d8c9a24b449a892b0ce60ac41a380830426057c29c85370a6224cc497893114c315c45308a298bda252e514885a8c9b256452a894b0c9a2a4615782b1132e0d1c546c0e30106084c0ab49d393a6226a545c26b06f12a26548862e8ec324ac52e8946873301dc1cc8761151201d401d8a4907020a0400b8015003200e40018a8d06d62a14545808b01122a4644d8a278eee289a547c34904d60aa2546c0771512005c00c80030ffa1dec44f8a8b8c5e18c433d82c30fc61d943ec866505152a2600186130c2a0a2c1618a4b0fb12a164948a85150f09ac49b4a8585520d244a74a83932e29ce07180b8908713ec2b8884292731acc39c4761802a005c044808b00ea01dc01d8a4907021d844938399050200f401c8939120223ec48388ff0692299e1378673055924e600a80170112022c03a8077007629241c08761124e0e64140810d007a00e4008893910e5249e20483651247266c40e487394b621cc493826f04c6298c4914a5f8a6e297a493c92712be097c531c537001e297e072815c92731d841cc807500ee00ec52483810502022c044803d002e005401c836b0ff21ffc3bb877d103a2184204893914b725144aa89210692294e13782a8927304340428015003200e449c8a510ce62496137891f05620d1c041821302be14e427f8571124929464a98a4d8ae213fa49cc03910e724e44394a4b91b61f8a519c5cb0ab921ce4a58a33124d1d861cc803b050204340458089007a005400980390ec221cc48088fb1206241c2268673114b09bc321487390e622942af895914be2944497487390e625142c08a33124121ce52f887312562464519c34905511d861cc82810116022401e8015002600e43b088a50afa2414496895b0b0224844b4c3d706e924164398904927319cc15749058c9a0aba452c1a50fbb10244e987c08ec31f74140810d011200f401d80150032004c01c876114c2210e42e87790f8606923eec39900ea01dc01d8281021a022c044803d002a006400980390006000409087a50f521d943b687e30fba20c4161828b08ca)) (q (ReplayFast.packedGroup 6 0x1c1427c4b0f8e5e2c364a684f8961729ec3144b098e562c1e51286f8960b045c1c24b0388c619723fac34d068a020a1a0c3410fea01ea580c89f0c5129d60fc85ec913f29d444f47b18f62235c4448af490071a5c39547b591ae1ec23c0c7810f691e463c8807a8f07200c3c18aff9036103257ec46315f7184c32c499d8f06045c4ce4a4383ee03345214adb8d6e2b6a18dc31b05b526661eb899895f3207c4c04af7945e17b257ac4cd0bd9211e423849895e707dc2064a2994522b92578c4e109ed277e30986289197184c27084fb13be216447688ca95df178c0a04aed887219ac3194ad9816e2b62575c0d915cd24c6498862e95d310e41c04ae78ae22b9621c84fe95c70cec2094ae1840a103256fc0d309f505360a682a895bb114c322484990ee1db624c876d10912b6e037830885bf0c8c12382de95b3076c0c74ad7911e1eca56ac4510c852b4e0a089bf88121dee4df87b08ef31fec3fe87790ef6238c44f872f0df618aa568c3c5059e0c1a557c66f155d27d610a89f4959f0cec34f8aca95231c6c548872a959b19bc1554acb8e362b263958ac7939e102a562c62b0df61caa4e2c35313892b0e2c7850e9583034c1b7486591da219255fc3e507592af605a855b03152aee112834f08592ae61da83748f43028c04140df800e037c3af88d90f412ade2298508956b11343368642956709d422b86429563079c2064a039406203a557c2630c7d23ae47588ed0fed2ab607a850c9557028c190808295531b1c2db8748954f236c3b14aa5867e2a8e26986f895431c543954a9f86aa0db44ed872a953b235c4714a978d021b74196832707552a16045808908212a0e270851a94c311ec046847694a3034c1b4870509f52926309865a93fb1c841ce49758dfe1d1a4abc9b706cd255638d8a310e592536471885d91ae21723bbc3490eed251637f872c925b1f1c1b980828f8f0b243e34921868e1094484c329056123fe36386ee807705ec05c4001807600044854845908a126247cc35b073d216e1de83ac8f8f0fdc1d5477d8efa1f1a3e1c35506d91eae1fd83fd01051dde12f82a88b031e0c407839e8a730b2c1d8451581e21694285437382ee0fe41d6436587ce25d20cec5b70e8d066e0e9803d875a0ec400ac1d714c1004e1a1808280030004086808d0116022401e8085002e005400c8013007200443bb87ab021a245c0cd819d128a0dcc490894d0b01067648b83630a2a253c1b989090fd624a44bb857d06ca06744b787c304e61de4159885d068e14e44aa419b8336245a29cc53909fe15c44b54777802200e400c8015002e00f43bb819114a204345414777807a1ddc4ac47dd85260fdc1ca4777821a022c044803d010a005c00a8019002600e400887771506043449b87dd09da14dc0af894f1492084c0418347051a090c15486710ce6097c4ab89288fbb04344b089fd129d1dde48b80010116022400a801303371f740cd40778a6e03c40ac400180762a5c044810d02c62a1403b88f9011624b4481800110b61ddc40e8a990796103c47f4a9995322a6e07383769533265c1ba492d943203f44964a978072006400a803d011202340868077150a245c3d5c0ef02ae057410e8959150225ac4bf884307b2216c4bb87770ade1eaa54ac5a507a61cea3b2c5510a9617a2000c077007601d400a801900020e0409087a50eca1ee40b785530a9613f2542c077021a00f401d8017002a006401c801114a22a12548c7471513286c46e42438562090c1594a878ade17b2542c90b1507256448b894f126e086c0af815715020384421800f10c21df43ff836b06a60d5449e894307ca257a53fca0109f529ce165830094d703c448b4a518116022400b801514a1298e500836c94c30c940414a5d84c60aba528c7f9126d289e359863e92d309944b447c191c21f024e9c92306dd047e344855f0e6d01de03b803b121501de08f80770116022400b80150ff30dbc51387f8906322ec418497d81c60de2496ca6b06f123f638a889d8d4a1caa17cc9d30c6501de046808b011200f40428017002a00640098039002201dc17c8958913715f43b0c71b0e590be6331810d0ce219cc4b9896f126e145430987610c5e24a444d889d113e1ddc3bc877b110e1f0c42f884302be0be41a18083042a25ac2b885ec90870e0452c42f984d60aa40af815d01c6003c1468083042a29444b5407780ee04340468089007a005c00a8019007200444218959126e145413582af05660be447e853914b229844b548fd92de29740ae849301c61184007829112e6184c332865d139218ba17cc37505f218fa421c10d02c6210c54189369087004401c801300320054042803d011204340b1811f1086101c157831d06a1210e15882b30486210c4968a73001d210e15982b10486298c47e8a7f0c5a25f429c8a5912d61384421497d856625f40ae4a7f856609cc49b48fd950224bc47e815c823f00ec08f890a94fb0f241ba4a75918a2392535c99706e202e208fc11f129d299e226864294b7097c1a1828d0559047e01e811f12b1263e14782a892a30d4c1b547ed92a2227a1b9c349151e09ac1e487ed06e6091c4c74a4d8c2625761b589b70c5d1fb617f8301098201c208fc039021a29ac08f8349010a00444ae896b0fda2a04524815f04be084c154828d01051fb60448017002a) (ReplayFast.packedGroup 6 0x18cc21f8844982723cc427865898231fcc4784c0f81a62fc2606c6890e6d302e34c8846979b07e42b884cd179930260058106980f16c4602c6c70e85300e05a810698031a2c30a862a97ff138c2b084f897fb1124336863c97f7288c3784bf98d561cf25fbc3d90e750b9617289fc97eb10bc21483ef0fe92fc65f889d697e7248c2054bf1924610325f7c82f116e11941b58659109e1ff25f6c8a30c5d2fae34086da97d302cc09a4915840a07dc48a4be7911a179a5f2c8650f592f8e32686f0979b2f3437b4be1819a15c427c4bdf8e4206725eec72117952f6e1e981c097b31d0c507851897af0c8436d4bd58ac215b44264bd38e42102c5e8ca0b17952f3e26784c517892f36463888d0bd92f2e363874497931dbc417846695df045c27087f70ffe219456b89d917622bbc27c4bc783ba078c2ae4bc58b6a16ec51e4bc389ca043c0584bc189ca13e207cc0f901ce003a5dfc69b15d92ef60868abc9777132451e4bb98cfa2ede00387e505852a4e0b78a9302412ed643f85c0974b15443b34b9d857226ea51fc143147e2af25cdc43b09fd2a7e40588570a391e5e3cb846894670cec37c477b8ef6051a496c1db016e04e2476c3c300d60bfa470c3370d1a28f246dc28117360e1a46cc7751105235e0868b9c91ab0b2c12f828f0491234e1f283b711a30d2421248cf953a1282466c17b075923161a9887906d2230e4cd88049177061c2e3855c88db1494387846c916f0d5c1ac8768916b22cc5d283050976143a459c4bd0972143a458c7d5075922ae244850c912f06142c48a32912b18544f948938b6a16dc426876d0f3a268430b89f2911f0d940418177075d2206398872b0ad615fc38b884690f30d4c1c2487586a60e0a3eac187001d09765ae87690faa211c351825c90e30f0c49648198e362a7a3f0c8190fc11efe40c87be8f1b20643c6449991021262003c881000d20ce44088328ed722ec3b547cb91aa1f2a3edc8d50fb51e9e46a87a6905f2354417484591b621123b1c8db0ec521b646d88748f47236c3d1478b91b61e2a03dc8d900f51ede46c87b6904f236443c4319904e0c620e8c82703a1008e41380228fdf209c3f747f391ae1fca41dc8d710751fc647087f08f9b23843e6424191c209023c7c8e10f1d2046470881090af223c436483f911e20fa3cdc8c50f351dfe462877e90ab2314461484f918a22aa41ec8c510791f4e47687d28aaf23b42ab479391da1e4a058c8ed01611c1e46887069097234c38347f3919e1c1a3f8c8cd0e0d19fe45a867e8fa722c433f47cf916e19fa3e6c8b30cfd187644a861c8f97224c30e479f912e18722abc8710aad13ae42b84ea8f3b215427544b1909e12c224cc84b09310c663f983188f371fc418c42418fa609020e8c7cf03a11e663e681d08f271f2c0e840b18f3a02c23c7c79f016102563cc80948eff1e6c04a407b8f1e01ea3b7c79300f5008e3bf8022800f1dbc003476b8ed6001a592c4331649210e4218a808c8319bc3204ad18d5e2b4255ec35b070929560298a5493c70c8c4f141af835e2af2524c6c714912ece58e872c9763138408b851a975f1ea43cac79500f52a9e0908007154e1e925b7c57d16dd2eb633786429477126451d887a8ec71d8c0034bab91d6275a40bc81111c223ba407c827102d1d6e2ef875a863f23b440740a381460c7a009c34b00252ea6381862a8ebf001c12e875f11b21f525d3c62b0e060daa4f9c8ed13e51dce003861d0ee6206444b47e385960eaa091c12301711ee606d876782de001c3b387ba800b236c3dc87e302de00141614b1196220da25d2c4bd097e0c125d1c3c3153b0b3c1d547fb953a1fea5d0c04f02ad2e7e2df85bd14791f463e8807a973b02ec0ac420980f608243e8c78f11b21f425b7c0d916dd2e6e086815a8f2b22ec3ca4b998b6e2d8254eca9d0ec12e5e2ad83ac972b01ac0db4b9384da0aca5c8c1e7085516be0c885ae971f01440534b8d8e2a1cb2400c827100226ba320c26f0c812e2e21880bb09f92e2627084f896db1c545b64b87806204225c2c05302c11f16214842f03be1f121f6c3ef07da020a5c1c34f0f892e06096815e96ff02ec1b44b7d809e029a5bdc69f0e612de63968b778dfa13da5bac4e10a392dce1988b71899a1be25b7c36916db1fec54e872c96d709d431f4b6984be0b2c17f4b67859609225b2c17b03752d8e27385b30a312d8638a874696bf01ac10c81c096bb23643af8006905723544154b5b861e1bc247dc117028521a602982b08f0f23543c34399873221a246fc8fb11bd2d661a4842682a70274012815300a92d5e4e388dc96ab03642708b5386d22d4650084f8969f1c6c5a6c5770e592136426849896970ef41bd49bf937e05125a4c6890e792d1e0698b41828e1ece5a087b2968b0d4c5a1c0d306d12d0644787ff06d12cfe1a98386967b032c1b44b3b8a52142a59cc58f0ab92cde2cc85330a212cd6267847c96670e5414d8378966315bc270871b10c321845904b2f8052121402a4b2d8dfe1c0c3978b2b913e18aa594c4e1087213ec4b68628964f014c2484b258cd210ec591865d0cb20a1436089aa9647186430d89aa964315bc27c4b1f86b610244e18b04963b1bf427c4b1b8226043c4dd49df8872277a58cc3d506e92c5e2708b1589f22186430888f11ce1cb2589c36b1623))) (q (q (ReplayFast.packedGroup 6 0x189e3138c3d09c613ea6cac5650b6a179a3cec8470f3a1c744f94d93899a1792626c615189936460928a5e9a8f15ac6a34d8f8aca16d42f24d8d83f633926c5c12902bd36260b081d502b9361e188830f0cb5361621c84fa9b07014c1594d8184a2096445b876301860da26bfc2510ed135f610f820f0105022e045808d0df135ee00c84468113023404485ea91bf237c3984d7984d629f26bbca091a5935d638b86950e5535ce10284129ae3009c02a4d6f8d2e2a826b6c56f16a135ae44f8aa09ad30d4c38a8117160a23144028807019627344788aa10e5a2d843a28547095a19e42c14d6780fe01526b2cb611ac7282c57048e1867e1a744704d6190ca147a698c3691a621cb221dc43b09f5323608b84631ac214743828701070e323432e4d6190de21ac406884f070e1c0c32e4d5f870e3576382851c9ab71d1c52285e69ab31d1450883889aaf045c2318b7497f72fec3a24d558ace28f26a9c0fd147135465e586c717f5353e07885109a9b286c63c4d378e322d8c69b872c9a971cc43808b009a93158c6a3c7190e5935162b98d438d3a1cc26a0c72d0e5612b42b188469a7f1c544028807139a23c439685e316c134f637c88c9104a102a69dc9ad09ed34263638d089a73078409c4d37939a219a1ccc3990bc934d62dc85b3147934ce427885e9a6302ec2af850a9a5f0dbc1b380cf116d34b63c8876f0ec622dc05f836897532ea41b34cf3843e083c1f68cf2960f2c1c3984b5181a62d4447488e3141221745884b5181a625143968b430dfa2d42695c24b06dd34a627385bd0d8e118c5ec4d2780823412515ca2b0bc9348e3468d229a4b0cdc4708a3d1a471c5c3954d21889a191a68fc6cb0d8628f2430c4e10ade218268ec4e101a62c82516ca2d0e5928ae515872c9a37009401882ae9a3300a401a82ae9a2f133433488fe93d307e44f44d1591ba344e50d8bca9a2320744e6873098c7318c23f4d0f907e11fa65dccbb110d343634b866b1611342e2af85089a132f2c50b865e9a0f1a5c57e8b5796ae2a82682c66908c611f2681c729145617921ccc3990a312bee33286c715f529263328a4895fb1b1c57e4d01913e1cc267fc9d5154133f607b837899f7123467cc4310c5133de2b7873099eb212c4f98a0910b223741b684fd0c4e1cba679c7f5084d33c6321863f0d62116a520ca4110f132fe65f8ae099df2f2c37d865899db1ba45dd871d0e893316405880710ae23c46624ceb945e17aa4a5c94b0bcd33a60b080b30271339e26685ea99cb0cfc2094ce38822326437a4ce18ada10cc6178cdf929613da66ac71d19a93376365874899b7138428c4c0b8d16302a66cc10d02bd335e3638bcb0e921c745e24cd58e3e28f2669c0ef06ed1496086852499a31c0432c4ccf81ea1434014815c999b163c28547438e3e1d0a665c44f15592eee2698bba93f327e43174cc9822e2c14382851a998f2b8440d88651436331628d86fd0339330e06587b30281270e4e18878998307fc06c8413197f248c1b44cbd8d361bc265dc9ad09f132e632c88ad1152215c478851914531bf463c410b899a03340fc8571145104160828009021532de1a7842e996b15c4659c4e109f21464658c9ad10cd32be42b87fe995b034c462496d8c5225b427b4be58a362f940a04cab83f20502654c4b70c8d329e42b88ac84f7099c13d800e994b04342d8846c994714dc2864ca18fe6238a64fc1f3081932761a980d31642326e5008368993321544104b0d819a15f4586889a992f0cec34f840f139e1caa3bdc0cf0ff2104c00b877a848f0c8c1234c6984b20daa5d8cb0518d22ec264ac0d91189091e12382d8992709ac1de83749923266c4d68a50991f1664078850a991b213c4044c8b8a12142c019845c99131bfc3a24c8789ce13a44d54c8585ae0922088c115022226ea641c35d06be1d8a640c7050a3128c6518873092230f2c4884c7f94461bba512caa1144a1bc263ec7b5111131ee4da88e50e5531e62db874298ef1cac51286ee98eb1cac4ed836698e713fc5ff843314792996066857d14ca226a638c3cb06ed31be314870109ed31b61cf80af0cf70e741cf867b02de31ae3df884c98b3138c2b38c590e5931a642b880a948f291c2f2490f921e2a6c0074c678ade3196532872898c720f442f4c5f913628ac62f4a8789a6080c5434c6182ca07a40cf4c5f899a07e45434c5d86b62f7c5088b0498b7217453d86330c52092c380837d017613ea4e8c56f13a1155e0b4855694cb29944714c5991c6217427b4c5789ca13ea62ac1c7039e179a629c40d038a0e7a628c6150c51313e1ad81130709313642386170ed127ae4f5842490931b0c3a245839092160a625c1cb073d31262bc869d0e51311e04886f8988b1b0432c49eb93d60fb2621c2010edd310633e82c2987f20a441385c4982b300460a8699108930f634c868b0c4e21344d084e5018213ea61dc5b10e8d30e645b8846986f07f42f64c3583fe1032611cc2309f2161e43b8586986715842f34c31894e129427f4c2f899215b42f2487789f212a427d45878eda21dc2c34c2d8ec61f62615cc230b8130a60f7840c984f1acc39e4c2583de073c0a04c2389c6151c27c4c2181a6275a2abc4e30ac216d42ab4c1f8e42073c3a34c1d83921d1a60dc721183316ec3a34c178e421b2c3a24c159802) (ReplayFast.packedGroup 6 0x118c28c4ed5846a26ea769c06d037d3b4634e857f0e613b3e34f872a9c7f38fc1d640b7816e0e52766c21b08493a3e747836e9d971bf46024ec981e60df2763c4390d2e3b1627b8ec3929a1ca2669c3d919a53b061e083768c73143c2858639006a120422e4ebf84d6367275ec26d00560c2275dc2850ec53ae6135837c98e303f46384eb781560e1a75ac84506660ce43c84eb383ee2c7a758c3c106e93abe1af810f070d26de4db89b29d5b164c73749278cd613344934eab86762f8a754c35312af388c12a895697c71a6c711866517c53a9e576866b14f6230426686ee9d4b102c4e788fc9d0b3a146e54ea3924626ba562c7fd134626d44718ac497e72fcc1b74ea191de1d125b4c8e30e0629ec315453987860b2c29c8b6902ee0ec274fc0c70ec53a76069890a8a730f0c29c87e296cf0a445b34b6980262da274dc96f0d2e25da74cc2671d2e0c1a56ec2670d6a2b7274bc6ad1d2d368e1a98b048a730b2c29c83c300de01ac25083650f560ec40ee88710806368c19682fd0d0d3a5e35a84a09d2b1a5c31947f9819607dc3fc4e938e7212f439d4e91837606fc04c8072928b266c4e6894506d13a3e06a88b6940f281c1b74e8d87b6309a29cc3c302fe14e2313c0d318d2189c1b54e8b81a613e2744c0c117813a1e1f383ae9d0b1b1c5f14e8385ae0ec26ecc9a31bb13a060bf81bc86530ca41544e7f87ce0b541d54e7d82c61602706c6a51c1939ee4d689cd1b3d2c4e4d68b129cf30b2417f4e7782fe0eb273ac68307552c5e35185730e611f462be8b1684171f441054c238e8a1b0c6114b6784be2d9a739c80d11452d562b88b549ce31a0c1d94e6f82fe15725e1c0c1178539b62b787150e5a237450d819c9a4b0cfc6924c638cd6318a679c3cf19e533c60058cf09a531c7c694488f8772223a57ec66515f9316638c8c588aaf1c942ab4bc386be2f0a4efc66713bd37e63398df89bdb19cc6f6419b80fa066a647c535191d311627184e5134220d44268465188939ae5828e69901a212a733c5590bb939363fb87ff138e20fc5928e4c9ccb184c270846308721974699cd3309f5398e23184e10c26199c21c862f11322284432883f13b2147423d84fb021a00e405d815c9cc30acc18e82969cbf03cc13883789cbb0d4c3fb83689cb7362409c4e59859e0ec272bc9b51c453956226850c8f671ecc7284e538d5e1ce2728c1171955393e2318e4d899a19a423b4e4b8f0621d2724c1dd035d391e67c85089c8b276c3984e4380fa013c09c815e8dd7220c2e146e98dd61ba2259c4b309b9390630986670c5538fe1f383b1048a0b626ebc5b7176122c60c3800d0012127c4588dd707613346334846319a127ae1e789ea99a321944e38cd10a3938f638889729b770d3c6dd4e3b91ee38e640789fc9c6f1acc1844e3581f6003a719c0d31b0938c619886f898ff31fc3a44b4996921bc205bc713016d38be6ff82ab04be003a716c4570c8938ae355873892e31a7c4b84e27915223c45ee462784a2189a4a9c95305260d1c7138027055538a634d8e230c9a23fa713c07f00aa254a04fc09f00aa0aba712c3c70e79388e12a869b1b952d661e88b58808f0d3c02382b29be3213c6f84e218cd21b1c65c4e1f8066190a70eca8917b9386e15f87d2899f133c10385ec9c33133c2f54e17878605ec0df4e158cce184c5814e139b363502708c435087a26aa707c03308b535c66b882aa9c1b10e4704424186b6184c14282bb049e197412088a68e0f147442b87068cff1b0415f867e9c1713842be80cd161d318e21c84cd18c62b923f6c69b04aa1fb46e54e098e5e238c42e8a7b18dd381e12a836c96f326b44e68b789a03143428584310abe34043144e058a1a142c25b845c91bf133446f40e781ce0de246fc1f90aee237a701c2ab013e0d42700c69718f630626ffc2ab004e0ac26fec0b30a1d37ee38d8b0e9bf30134228848e9bef01ac0de4df5849a1da26f9c69f154136d62618039091d02de05b8db49be30a046de4def8d9e1d126f6c04d1bd709d41594cbb83fe15c465d4de98d8e199434b8a249bcf0efc1bb4de5819a15f458a4de38abe1cea22fc4b908bd378635f86609b8b37144774d6b8d2e35ac60c4ddf877234766be8424996316dc68e8cb1150537762858ddb81d6003a6ecc8e311f9375e19282d89bab0f942134dd389c203342be8dd18d4a2c3a6e7c7150b6e371a6e6c68305b1306634b8dca8c6330643c844f38e52238c53d863109e628126e5c6130cca18aa65dccbb0bcd370e34b87151b8535366a688589b9315c46ad4dc39b861ca26e3c57703f228b26e2c9cd11f9370e36388dd138e36f2514c5b70d8e36f445688a910ae23c4514851a9b830d6c1c54dbf8d2e2d5e3638b571b7b184c332865a9b77014415946e997761ba43e94db9840e0e7411b830d137536de386871312f216dc4b24db583b604d26d9c0cf007e051a6d8c5271469027e155809f055d240e06c80cb120536be2db8dad83fe1c542bb8a2c969b1c545a64cc78b6e331a6d5ccdf0bc92fee38a86970cd62fec36186cb0e56343446e84c709a2286c5cf87469973118c2db8cb90df636a63808bd89b4f149c2cb8c8a9b4b1aac35884a08f43074c3d04da3864a0ca41244da1816a15726cfcb1d0e5136761ea89ec9b371c5c348872a9b3313ec6cbc7010c51)) (q (ReplayFast.packedGroup 6 0x572191c96b129e0c8c262871112ee25cc38989650b6e1f746d689168fbb25dc3ee810d1cda258407885b70e2a3c8c5c68a2d11ba079c43281610a3e014c23189588fbb39b44b08b990fba23bc4a18f23139a1d8252fcd1516990c8e4a78711098a1c4c1918f89126e25cc4b28db71e9a38844ac805314be049409483930d8e332c0078f8f1d5624a252fc05314be333c0af800f12be3c9446a89291f171b1c7554f8986461c4c23784c512e625bc4b28db71e9a38844ac80531e63113433984909ddf098c15443238e26131428a8eef1e6224dc4b9896512c2184c2708fad00a60f1c19183910eba0f1c39d87391cea3c72798c71312e625644b289611b6e118c7c5843909c23d641e388591f0213da777c71308de131479880531f5225bc339849114ba3bba798c7131f110dce5b5845b0c790c8e1b9815f06463cc27d9c75d0e713ec649483c51e5e1abc7844faf81ea003a7d6c9430e420d546088bde9f57256471089649f530494070815c9f1725644b08f8b12853e264b28f8912e526e637f86fb13713e9e167868692330f1448c4fa5878e16946a786350e793e8e15a82489f430f6c7c24cb999723df27bbc1771eed3e7e2bb89449f3b3b9c4c38a3c9f3716941ed873c9f33113c01b4f4d9e9a245a7cbc5b518653e563f988129f27248c20644c5898a25e27c8c4e90156147232ec2350cb93e3e12f8013055134ce27084391a662bf27c6cb11110d32d606c8cb49e4b075c79284009f172f7c23188f510ae3d9a262c4c512d53d76206840b011e0ccc105420d9f0608327acca1b1eb1210e00e80de898b253c4218f5d10861c442628a8114b216dc65c8917143e221450d8bdf12863e2c6404cb999a632067368976898b25cc4ac871312ca14ec2db846301ee0ddc1bc8273132e25bc05c866702c632e436686cf1f1a245c26289770782250c5ef872111ee23d4407885719020e7a262c57709893e3607b837904e625bc135892919a625dc6e2cdc517313e2e1e0897e9087210c4a74f5990ca14647a8c6fd0e8d3c4e02480ed1eb1083610680829087210c7c547dd81e23e0c3ee8f511e260fe40414f8b92c214ac4b2871112e62a047c4ce2112b13e1e3e488909e273e0c4af8f13041a055c024800e9d97219450d8ecb0a353e163ae8a369f07013c10c81569087210c4bb8e6d1efb1c4c4b24f5982ae083479848438e223df4421810d12e629642db8a83141a23c455448439efa014c2768711126e25cc52c8db709c23d3448b8f8302ae02ec07080ed001e3e144a1872106aa2f7c7ac88f711de282440789ad0fe20db41cf884317fe21dc057802116453e161e388d512521d74363833b0e761ce45f185931b4a25ba7c1c053043208347898083071e028c3ee82b1128619cc390835517be25bc47786130fe13e062af8f629e273c4c1ca4f7f8d8e1d227bec4ed0e2614ea7bdc7451bde1b345e24ea18c321b343f88ea090c303645aa86ff10c1131638a85b7171a28b469b88e703e6081c4468a3d098a1792588c99b135a2c427bccb5f01053dde10681b686470fdc1ca832307552e560bd8b9501053dd62c981ba9dbb15c476e4f7383260e7a7b8c88d15e93dbe1ed8a369c3307f470c4f6d83d607ec3b74f6b878a309a7b4c8330fbd3d9e2db8cda9ecb1adc39e4e8f9d1e0d9a7b1c75d0e753d866dc840a9ebf07cc2f34f5d824a052c4cb83789eb7038c079800e9eb316dc5ef8a0f15053d5e38a87d09247248c4d94f55986a3d4e5058bde9e9b24dc4b084e11e993d46092803a98db070401b85a708b1312e6258c6c9e9f0de41388e0494c311ec53080429e9b036465d4f4b87a224e2556c45715593d261dc89429e8f01240298e0496572cac3954f45809205827a1c4b70b513d0601c80bb02ad29b61128a6c9e7f14340148e049e7b3c7448b444b8896128279dc83908ed36ae21c8daa9e7309d4131800e944f09bc5134f378a56145279ac4490c852c0634b8b009e67056c0b0812b009e020a798c21901053cbe1e287389e5b08640ab8f2b81da03840074d4f8b4a353a794c56f12c214ac7914f278c8a1ad435684a10b12142252ec28f14b9209e41387889e4b01fc1174db983e636e2580c66b16013c8e2af857714d6142a6f0c28108c23782790c0bb0a2138d60748e349e3f1abc2504f1d8b26169c2504f1b8d6e128278cc6ab0c893c5e344869f0c7e3c561378928895312a423b4f138526020a118c1bb037e075404c82309e23114c2504f0f8abe1d82786c75515293c2e2c885a3094111562d184549e131cec749858f09412b1656283669e0f02cc0804f05889e1442761c56f1d8533ce3b1887b0b892fd66798bf49e070cec6b94f0187b624e2675c20519d610324dcc9b906cd3bfe19b840a88ab03ec22a85109dfb1a8c2c14e2f9c5e24a2719ca011c653bee1e38a3680671424019850a9df3163c2d084a09def26d43144ec39d862c8277ac0a1014a0ac25b6cb6d06cd3bce29489849de31cec2cd858b1ca61282777c451001d3bb64b98eeb8e1e2592774c961122e16944bb4ee78bce129c2f54cc58b6e3312326c9df0c9a1bba772c3bb0e713b8e1e2873c9dc3081c6724c3789a630da76fc0cb135d3b7627080d909f13b261388ec8995b02fc06789a08faf045c656425b800e1f5c12d4a258d8e289276dc05505513b660a482a89daf) (ReplayFast.packedGroup 6 0x2214572855f0ada158423c84cf12852b9627c84f70bce02ec21c81e712b2014c0ac4a9386d625bc27085b71fb206ac4e08a1b10ea1d1c3a48bdf0e3a1c7c18b89431776112c23c89590abe36aa493c5b71fc227044328a1b1bc221d47b387490cae25cc337867112de249c4ac4a858e420d4c4e0831f143621e41cf8c1b0e8e02bc2a88a9294ff1fdc40d89af193e031c7f040759fb2116448b8007035604ec5d7892906d63e0403a44cf8e4231347ca84ce88f30dac22585391b5a003c024826d01da01b47ed8036861b036c2208a7f145d01d64b789290a26116448b83531b7201d43fb881b106e21644428bc10fba11e4402830d1022112c267894288f321e423c88748fbb16ec7af44cf8e4210347b089b2861b201c478880510222f041a9896f1b7224a422c891712b210e457284cf09ee02ec37e84e30e8e1d142d8846d024e2a140f387dd001e08cc29c8763128618c41ce830d08151f76024826d0fb92a1620885ed062233b203ac35312de36e4494851308b2245c4e08a1b10f221d403a8891110e22244128a09135a20ec5e084790b7607cc60d8cdf128610e4225895888f304ec09087a50f521e9c3b18831050608d4142876f136611a41038a8512861044225809312b210e423c4075938221d443c8a1b06a625bc6dc813b199e01d26dcc0db088228bc50084fe999f0d4c56d40758a2601d41428c578e1e25ca5d7c5131f022dde1a98adb16ee206c64f8fe096ef0d4c56d89c1143621e443a8baf103a208c588888d01b62dda5d7c40b193e0ce41998baf02412dde03a82851dd92b6e0638f88954f081c20880930bd928be06d8c68800f2584003894e92733d6c1bb4007800e24e429d8a59126e16dc6698917186a28bc50f4939800e14c44ac893719a6245c0ff85711ee230d23d1c99706f9037606e84f90dfa3ee43a287a9062e1e5206ec0ab02421e943d487a30f2a037418b801f1ded001e4b08007129d01e60638c5680eb26843b587630f52048403c807518aa18c438e8bd48e7f1d7479745e38eba24e2003cccf1fb20d4c1b181ab000e14ec52c84591f82046c48b836b12de112c4a1872117be083447b8259104a203c2058db90819112e1ed80530a7236b4007826d00da2b4478e8ed302fe03b42258036841b26cc4758bde800f3f6466783630276144c298820d08b2245c1b5896f04a2096439f800710ea20144e0899b103626bc64f80c7154d001e4ac896f087204ec00389af0fee1ffc4d18a1b13b2207c57284fb081a178c7a8400786a6031c00389a10ed61f7c3d4812100f216ec64f81f30516337c40f861309e22f5438e87f28e7f25bc12c825112b210e443c88051382201c4d6881b11e2231464f840b081a031c10387690ede0c443a48b770e8911660ff8f4c86d71d74780420d8a62144c7ec8ccf035604ec39f820d06d63f8c43a436b92b225bc21c813b13621ffc4d189d9103e327c205840d061e081c7ee420d86a6325443c8917100a0f6c4cd836b136602ec4a185391b5a003c024826d00da1f7401b814f041a11641a18ada8e7f1acc7f28fe310ea26c43ff89a313b2207c61a8c9f0816103448b830f040e0f6c3b7873f0f4e157c5e081209fcb21e47f1c805133626c239fc75d0e7d333e66789609fbf093412980de999f3f64494894f199e14ec52c85b71f82047408d8fe11382219450d8de110ea3d9c3a486711fbd3f863fb881b135e26c420580db049a0ce419989ba9bc316dc4e088651436378443a8f670e923f7e32b89729fbb1e543d481211f72031c27d4ccf8a2604ec4c0833b1036207441189c51382286c4cd888d10f226bc4d880db018e0934003876b0fbe1ea4090807900ea16ec1458c2f19ad2dde2f18b7697c70f1c6674bbf8d8e2f8a493c2550d360cec4938bbe9fb73d9422c4fd9835624f27ebc0e3024e0574029846c9cf30d0c73c4fd586763f4e2078f719ee2208a7e8c8b7049a0d9a7e7c6610e1e11aa7e6c5b71b2532966528746908708d408d88429f9712ec0394fb587563ed41d84fc9862e2eea7e3c9c114360e146528b609f8b07fc2bb8f229f870f044a1445188a2191a32dc6c70cb53f0666288789bc327044328a1b1bc13efe61a8a0b17b93ef668f8cd50e893eee3a487470e3e347a7dcc4e109ca04825e0c0c717813ede1a989c113e621d41438cd499bf356c2f386fd19bd3ed60ee818a9bc321d47b38de10e9136b61e380e102f623341d882cf059236b40db81bb00de164c2504fad941e1d227d4c17b1cb212826f3c0ef1bcd3e262728b528a4b11842924f75861e0c44644838294e709945394f4d92c224dc7a1c0d91d473a8c2064491892600d4248427d84d209f40074ed381da3b4a046c08d0bd900ee070803a9e4b03644d74f2393aa2e3277bcb770e893aae017845c9cbf0f1c7b1403b824e00ea6d6c1d70805333e0bf8f749977217c37d8ef699731acc7974c6d8d7e0a0433047dd80da31b2262c06d038206dc01b855b1e850c8e70280350a1906ae4bc894f064613143ee81ab045f014c02480f706f209cc70241ab8fba013c19184c51972038c09280b902b60ddc0e981ab045d32e63898cb912d51f7619184c50fba32ec4bdc0f706f2397c4bd4cbb898a0c8c389896b0fba32e64b285b7132e258465c891706f2138405d8cba8cb7271c50d865b0df630123eec0e3024a)))) (q (q (q (ReplayFast.packedGroup 6 0x8043c842ed9036270418f8c4b157909a6134863e80c71d0420384ed12f624dc4e88ba712ee1f74031824b06fa27445d389770fba0bb448b894901f130c61ad894285db0bb45d3402f805e116a5d7c0f9122d27464e88ba695ef24a457b8916974f101c3a08ba6963309ac58c40638e82101c2768062861f0c3c1888d58941f283c4ba4b77992624a257bc53901f1018e0008063121625dc4e8c71513a12a162d38b7680c7018c4b5490f91b217022c3c5871639018e5d78063174e1f761ec891705db15c40668205186a0234411888d040a0bb2255c3771292324c2558374811b207c41187b5111a02340a3478d867e134c57b8410895700c448742ed8bda3e5c40d881d143626b458e8c3115090ade4cc892880c7018c48b8571174e033410282b7186a206c40e882314361f044d6888d034a13fc58e8f970956016c54242b7925226645d74063975e2e9c3ae8c8112520cec0c882050822018c2af8bf680c70814411888d15263e5c40e89ad0fd2206c50d833b0fba17b42698fbd150a1bf438e8e890e7213e4426868901a21e344d08063056e0bb2640c73b1ca63c7261cc27312dd2ebe4bd8936974f00044854b778d621cf24bdc97b129d2a163a28a850e8d2dae2be8f2296af13944f94b239ef625d2590c69705022d5a589c99b128a0da42b38c3895f33084572c9a315f12b6e35782cf06012ac62c98e80954f10fc27f4a938ada13242f645e19a3e3ef47dd83370bc2338a542c5bb1a3d29fe2d38f64949f125c5d3498793362c4a4bdc96112f600044b5890b1ada25da4bdc001121625ac4b0897b0abe15c44b58205181e250c72f891692f70004485896b12c2034c588881d15c1210e1ac8ada90031c7c2da87468bb319e43a245ad993e3ad420544eb803a21e405584ea8aaf327c08e85b91ac2206a28ac0c7193601e2000c00112f113ae205840d10ea023c1878ed489971a9467f44798e2a0d4c5b78ea109961fdc40d88dd136226bc23c8aa1171a007406385670af2097459182351096133e406887489970d4c4e08a1b13e6293c43a4479881a3d740e38c1d142221e2172c40b081a3bfc04781eb007508be36389c7143633ba0ecc25f05220ab203bc72117ba2f4c47b833f066e2094504880f081a0da4629807683571bf443b8cd481bb1aac5b54001800225aa03bc0d9041500f66ec89e4800300044a7401f934213aa000c0010356037400f803d127a01dc4bb41b188c606b6337897280ef3f144b2897f122e2e646f383d511ee23bc4a18929104a203c4e6835b08160b94550403d81ee14ac286850b045e12dc1bb81b10b5a156423c401f81ba00040d5803d003e24da01ec9370002144c0d580dd03b204ec49e835312ee3f1448b80f1041a27045428fc710f2250c029810d0a1601dc10c81b1035a00f2106c71506a61fdc46e8d3083b324dc295801f89da04ec49e835312ee25947e2801e837303dc22c40dd8372000407b8ec101ba0764106891712ca3d544a141d981ee142c2c7822f03b211e67eb897a83b307642ec445986f209cc7a7422f81ee08bc0b040dd81ba0004295896508b224dc7aa8fc312fd116648b8001037208361ec8f84837324dc06ec0dd1fb20d4c000820d12ca16dc7e0811d021a06e40ff8c351c96206c4118a1b111a06743a489870bd61c747e441b98e4e13b448b8ee901e2353c7d08f63078e250c3908bdf11ee2094407840d073e079c0b18159037201240278fca841b04ec2898515122e07fc7258c351036270443c8823111a20744cd89b1135e08d400e80bb01861d8c28587a50abe1f7409040dd827600042768fd90a56259429b895908b2245c7e0811b01ba0f1c1ed894312522f7c1068253049a23dc06f880088b33f0408e85b708f1037600084ed0e4e3ba47b1403b8f221dbc6c08e8e800300044b0401f973223dc504880d135e0d9c1c1884310f1000601d80010356007c4a74075821a370200fc07512ee24f47e28e6d003d01d609d8c8106c624f406e8459098a0f0c267401f827615bc5c688e7111a1f74471885d0e2a237450d874511d220944e0840b154e0c4403a87910e0a320c590801f09ed13160ff8f42807700040d5894f127a29fc2ab893d0276144c4bb89170ade00ec4938353099e2e345b684cb11d2092c02480ed098a2094558403b8276037401d4a7f83fe3d0c519c97f126d249e49b826b06fa03be07789168077245c49b80ef06fa24dc1398513027625dc494899712de15bc01d86a511fa3a944a18cff11ba238c19c835b03e634fc50d885d00e9155e640896481bb25dc73680dc899f25dc38a856f0e5a250c54288dc81bb25dc2b780dc899700ec29c800e88f307fc61a8e4b1036208c50d888d033a1d2470c871d062e3e721b5c66b0d36133451940078cd618a2000c961129e3f64003813b12fe0f641e083d7122e250c49481ff0e420d6c7aa8c35103620844e0831f1436155c55e839f13fa306c0b382b905760afc09087a50f5221143b1879500be132c00083390efd001e49b80071fb204ec1b583db08b3116448b436b86d615c44948917078e250c3908a7f14360674542436b86a62b6c06e8fc1023a249c49440dd96ee24a2003c007126d01d61c180dd0709001e7ec800703560d4c22c891700ea25942db84e11f82046c08e810d124e24a41b5896f061a2a4c3fb881b10b2) (ReplayFast.packedGroup 6 0x246c19f833706b61c841058f2f16bd1e9e0d58077058225ec3a08407127a242c48b821d0b3e0f1c49387a71252260440e899b06a60f1c4d8836904aa02ec4b78be3116d1e9e1e387a69097071c60e87df8dfe0e123d3cdad0a721dc67958e808dcf0d6c3908abd182e08ec60f87df0ee20e7c0578120892b270418f8a1b1eda1f6c5ee823b86b61c846aa89048357125403b893d12860d6c39081ab103620744e0831f14361f044828abd073a0e7c60b8bdd0e8a08ec057867d02d20a2c3ec87db14961d8c4228f6d058601742bd80d7034906ae16089830816103417081ab126e0f5c49344958dce20744cd8077127a3c9416089370782249a177ca1b138207340e5897507090b1624a86a100be0b1417746e792322604205840d035707ac19b833f01b201dc4bd85df058224f44948353192a26bc7b687910eea1fdc3ff87fd14121e9c3ed88831382286c4ec89b51f7221d442586e703561d12425ca1b08f225cc1458f4d046a08f44b78c150e3e212a4fdc43f0d3233b248cc2c108160cec48c892688f3270436384791795249e519890a80ef242c03b89fb124e206c40e831f1436266c7a88d979d42250c390835513ae26cc3a3839d073e036c11b8d969ea30b0448b8cd3126d3d363378a26924f249c4fd807712f6177c780c40b067e0cdc6ac4b5f96be24726acc40d1ab2250a493c0771216102c19d892696bf1c847804927924e24a24fdc90b00ee0b044bd891719a608742cf83c7126e2d7c4948ed3130202ec40e8be3092e1c444b98e2313f52d263638b489ab3082c6ac872106aa1d1c797c81718a5365e0e68ba480ef365c03b881b1436250c791cbdd1c7901de1608d9708160cec4bd85df128624a44cc8077126d3c063a38d59881a102c0478d58988b138462240238192008a74fc0db1d3d1e36103878c8cff1a3c33f4d698fae35a22c3c7150b0d008e21e80229a6f158c69b4d078cd2341a742c6651d090236101808c8c9b19a43264b9587862e5233fc7230cfd3bde13a8e1e9c53199471447d387861f4a640c3db190114561ac85149a630f0c6984a7f87b629fa558c3c715612b6e1e28ada999714dc6654a73877a29ca452c66f11492e861128ba09dab0f344a44eb987923ae2755c4bb1d552d7e29c88711e562d7a6cbc2c11216365c4bd4919878224626cbc7411daa25fc49b80d91da624a43e3871112e61b7c6cb896f184e1acc2cd858b1f4e128276ac3c1078a24dc49480d91da7260440d881d1436266c1b486ff16853a860638d3f86b20da2672c55f184d281600d806493f725bc45bcda50e7913c60fb80cd02810b06160897688f31d2411786ff0e3e0e1428b85c08583281423c80d3058234fc49e42c1940a11e41608e3c88f3281438a897b0bbe27ec49e835316de31245508b8d1d3611e445b897288f325ec2ef847909e239824fdc90b158e24a4502897b0bbe3a244fd894300ef01dc71e49fb971a157c38a89fb122e23541e18ce51e560fdc1fc8f789d131c5446e8a1b16872f2c71e4a518cde18fa45bc66f1e2d0d5e47488e3104a282442e8b4315820d5c0108a5086af0d5c45b4ce58e2a27ec5c689170abe08741e18ba31cee3a242504bed87862fb258cc20119c928165028b6b158e24dc4948b19122d2fb629c8e770756233416482cf001e0844250806d17d912ae48b83bf095528164bd85df140a3a8275ac8dd11d2286c41287450dce102a563c33b158e37ca750c90b1892249c6f98928924f245c4938936940b1c542be89fb1e46237447481fb03d6270450d882517961d1420586cb067625cc49b890b12521dbc3d387db1c7a24f47508943157a24141ad8fb9051608f45024ea184d60ef45b38f5b06f9161e38e871f0dfa161a744c06f1e560702740c1c11ccb01b40074adf881a1d140f782011a3d25364a68ade9cc31c545e588eb135d28465088bdc9cbf23bc4d683809bcf26bc5008ae895a707dc0668ad285831c541608bcb1bc323ac6104dd99b02312269fc9af1346207c4718d3e8583034c38a86c7179623dc4778825139a251420582c1081914964e0822f0a4a0e123eec1ef0fb9030621c8aed08fe18a46cc803f0c2e030412d4dab90b21c0c4ce48b7916e34b46218ce49b2f03646c0886311ee2f2c37f86fd0e3a1c7c1b489a3103e102c206833f066e07ac51e843f0af613f26c0c82514120b92144c7db0511285e5e58a1715f935863b789c10fb62c141c4835d051528465088abc9ab307241054c4383de310a6aac39d1a9f08ec1454c498e2a23744748a1b104a1d145b0840b081a1b2c0e4833f04151f4e0bd8d3103750b066248567066e07bc470833f0f22292c19d8d25108a237447486190fa628241608357168534fe38a8c4908163bfc206872d1a460cfc0f78d549a6316342ce8fa8962727346918b1296d707dc5b549cf939e27ea03bc35500ed2fb62ce81c08047017412b803f00462fb268cc025055105d60978175017131ee3358c7a99df1a5c21c872b11c6217453d8d9899db365c27e4ce39cc2346266fc12b02bd33560278160997b0cec65e42778cd225ca132c27704ca003a63dc4390d2e31ec74a4ccf84e63ac24b4c57b087e13da49cc3d712d224e2493c3d5124d329e2b3872c9937199c7324c939eae245a641c69f14492e9e2318b75194e197a4e8c24b06e925ee031896a8fbb)) (q (ReplayFast.packedGroup 6 0x7ee2c3893705d224f40fd8741080e242c00085df08f2161c49b82e9127a24644b7867b1252242c4388741080e00040fd85970a6a27fc45b856b001e08f45b3866512e524662c3893705d224f41a9890b10e21d04203800103f6165c48c89291e9a1acc7b589731f36250c5ee89170e4223dc4128a09101e10347b9836e9233161c49b82e90cf624f245bc95912de161c49b82e9127a07ec3a08407121600042ef866b047a11e64a189b31f261fdc4d18a1b103e305c24a88b6847b07ec2c3893705d224f44388741080e242c00085970bbe26c43fb87fd1346270450d89b5103e21d42058eff1302103448c833f125207ac7b68775078a1f6c441873d08f21a24145823d0c550ba648588710e82101c00081fb0b2e14d44ff82e90ad6014c007890f12de19cc52e490f9216014c4388587126e1d0420380010b2e14d44ff856b001e0a3c4878f8f1239243e10a8d8a85d3242c4388587126e1d04203800103f6165c29a89ff121e0fe4388800f12e60a3c1318249056a0ba44a183550fcf38ec5ee42e983f61d04203890b0002243c43885970a6a27fc1fc800f04c6256438989650e2225cc2318669051e092411788bd0fce1b1c15a823311aa0b4449489f51c060cec17582e916923e9437b86a10d1e0e9c48b84c312be0174508c609021a321c2d88fad0a41243e4b7871312ca256448789430e42282e50b8e3c921f242c4388741080e00040fd8597121e25bc0fd8587126e242c4388741080e000429a859713fe03d400788d5123b24a433ccf8b1c7915ae07a8f0487f3115c48e41fb90e21d04203890b03f6245c647800083f725dc38a8587126e0fe449e835313622db43fb89a30ad615fc4e08a1b103e238c43a887916c21d142068aa1062e073c33c81fa87f321c450589770e2a161c49b890b0e82101c00085350e2225cc519872d0abe27fc51a83f9128626cc50887f687f3101c000853507f20fdc4fa8083009e057c0b0838d017603d45f9800f06623bba51ac407000214d44ff890f017603d45f9800f06620a3c1318ed912bd28ce46e88e9143620945048def081a3a3c7b64a118e2a344a505c9770e2a161c49b896f132624f41a989b116da1fdc4d1856b0afe270450d881f11c621d443c8b610e8a10346cd8317039e07ee0fd8a3c932725dc74d8e891541247607a8510921f14d428548ed8d8e19a432c4035806a003a438c00512c11e1e3638715138e22a445e88f10de21bdc602868d0d3a13445cf467b934a26022c3c0050e82101c485896101ee000429a8587146a25da2c3c90b000a258407b89cb0e82101c000853501ee3d1c0b081e70e2a325c1a5ca8b125109de07f8dda844312b433d40778fa60992002c277044201dc4a18c21181e1c8457c83550fee07dc0f7831f143627f41cf8c170e8a1d1c2a887dd0d86001213bc277126d08862c38277058201dc09d874109da101c4bd8937122e034c110892913022074769899b068726bc49e42218b3e0f1c29c82210806003c036878706960d0c041821102ee06f2201c17b119a0ec419282cf0422100c0de87d303c601bc6d084a08f0f0f1c136806d15b60bfc18482c90d6e084455884a08443167c1e388710f0e0884035834b037a07040bd83a9020e00c44764787878e39dc46688710a722fb454e834b001e3c6c75e458780ee033413b89370b0e206c40e8a1b13360da44d786ff0e3f2d0c49e458795e601da28bc55f171109de060870f04ed011643e8787008909de1608277091f1e9c48b427792e601dc13b894317ba282c57942778a2e0304289893d05820f0403b80cd03ee25cc36382c1091e0cfc19b833b1252161c47b88ef11e61e0440689ad109e13c40a38113021e1e443ba883504ee27bc232801915f613fc672896e84ef25cc13b803f1d76264a2c3c6c712f6177c03b8bcb0e921bfc38f8a430226243a247c077019a07dc363897b0bbe2b4c20881131036207450d89ad17961d2437e871d0e3e30ac43b8a3a8183145c49e897b0bbe01dc1b182c112ca045c2478649123a245c2cf858712860d6c55e8bb1100a202440589c1100e16f42df89ad092e20f442b881b11e22dd458c8983182e0b847a68fbd179225bc34c84c70cd603022c3c91707b21c9c3a0873d0d122a5c2c3837b04d6265c130817b119a0ec41928dcc8b0f245c4b2811709c202ec07c8291142219c433084610a3a219c50689ad11e2161c6118746942325944ac846b0cc2198c337896f165236ac574491d80ee045c27081f7019a2b4c2788be5067e0cdc3d685bf1ac1123e28b893d00ee259408b897308de123c5088942891f0b0428b893d12f601dc08b89730d8e246c3d684f1122e167c1ec88990e7a1a24247837b049609cc6e5896e891f0b0428b893d12f601dc08b89730d8e246c3d684f1122e167c1ec873d0d1222f442c85df01762bdc2c3814306762f2c6a880390dea397c3318277098610c424789589237270450d8c891609145e16087a7122e145c7be47a787b22a6228bc07705822664494833b03ee2b4c208881b138e286c71e86c717ba1d244a185171d622bec61c41ab8ae207fc7e94077858206ac3d380771036207418f8a1b1336242c48b8cd31b2e24da03bc7a7035601dc4bd85df116e0b0248cca1b1382102c206833f1096082a45bc917130222dc7808926916f0f6c205840d123a) (ReplayFast.packedGroup 6 0x285c03b800107ae0f64494891706763acc71e893c8d2b01dc1e080c18182176650c89608b7f03f448781bb02f6265a2c3c4cd19d512b634183b08583286c61d846c84bb358c5ef423b867609543fc4077800225dc38a84ad127a01dc23c823b126e0d4c3738005122e2584160896b040a2b846b285b5197e235467f8e4b103602fc06782351436176412e42c186a6149c51c8fc70176397211dc9770e2a01dc16089610476206c50d8bcb18ad11e6563897684770004570840d12d607dc48b85271aa501de256893d000225dc03b895912ca11ac08b8cc71ad224dc13982c112c22b1c49481b1103610340fb8d9d122d06c623c81b108f208ec2318972895b1c4c4b289590e2225cc231800112ee1c542c3840d081607bc5e588ef11ea273442b8aa1171a12b411e8d248b0f1c545e84455895a160a200c539078607043e98e64861f1aa434a884c85db159c2718b1480ef25dc000896f00ee25ac1028993127a132c7e2897b040224dc255894305da16d46b24201840a1c541a9840d11aa33fc6b28cbf103609643518691017e224a09ec9a50a72168c0378455130501de4b7897712b200042ef8077128600144b08201126e0c3c49e835b08022c144b28527099e04f2200c715100a27044038811139a206c478839f1b362a845c68af316c2154477e430f8e260c3a100c221081a30a420582010d2e161c19b8aa104b209446bb88e8861f25dc4b789590002259418785bf126d0c3e4b78077000a25844bb80010276101c48c896512b21d04187833117f50c3e135837901fe03ac007828f0552092402a82c700fa10045f4895e85db0d6c38a8cff081a1a8c176413d9aa6206c579891680ef177c4bb896f0e2a00044c9893d00ee24dc6b4835312ca00144b085271f8e1fdc40d89b1135e1034205825904a204f40f78201061e34b203bc00112ee2b1c47e896100ee247674d8cfe91fb000448e89768cdf23f412a8ea511d20ccc3378825185116fe2c3825904a216fa4d2c3c3174639dc250435986b215aa4c1c00f01d2385a48ecb6b0955100e6988402921f0efc4f640779252079c0fb891715ee01dc6ce422191ae088232cc6190cb1235e0fb80cb17e108861aa87151036207418f8a1b133627341cf8b6113ae2a843b081cd0aa202fc1104479822e2704432847891ab269457047e781962312373c1f701963a8a337c8fd067223a43b78a091a5d0d66128825904aa07dc065840d103a266c4e683691542366c6a3835904b916fe38a86970cde2a8446e88e9143628243a287470d9616fc696466f867e134468645878d2e19ac5508b69158915ae0fb80cb13a61032267ca1b13821c846528abc892b3aac28844799aba2c12225c0331bb90e9e2cc8a39006603a400742e5822e331a11ec54709ce146211dc1171382246c636838883f73aac22e84b90605064e0728fae800307ec125890b0b0e24dc3a08407000221c429a81930476165c4ff856b001e014c106896f04aa243c494893d047a250c17289730ce2076452d833113ea102c40d881d1382266c55e88d7135d0b962c389370e82242c4388193047607ec2038001049608344b7890f04aa24a411e89430bbe2f745e988f7067e0cdc4128d811ab108f620380010a6a165c2b589ff001e2d9c2258ee312e6245c34486130cca36044518e468477064c0fd824b1216161c49b8741080e000443885df12ee083411e896e841b19cc53341939216161c49b8741080e0004438853505ca08342cb8479074e250c3f3872106aa24f411d8f4d0d6625cc7cd8bdd122e23dc4128a09101e10341cf8193135d08ee2c38871126e0b94106890b0e82101c00085350b2e11e41d387e7127a250c11981fb1252260c129833b10362f4c4e0831f14361b9c55e8c1704750e9e172890b10e2161c49b8741080e000429a820d0b2e11e44ac81fb04963dac494825306760e9c49e89c50502321412482d10dba12544b9866f1f9d1256205881b138221e4410885514361b1c334822f17961d2437b86550dfa073c26384d11f6d0e9e2cb8f6b125214d423c823312b21c4c147896504921c44168897313ea1b1c3348463045e22f45a486f70de20e9c26184c70d1e28444af420d90e20b940fd824b0e82101c485800112ee133c4a1820d0abe16245c688dd14362f7446a420d899e250c2c3893712ee21c4172890b0e82101c00085350bbe11e43f3893d123a25cc337820d1e2e286c5508cff182e1254624491d8b0e24dc4bb84cf121621c43a08407000214d417284790fce24f473080bb0a151f9e2c3893712860d540fd824b051e092415a87e71c79133e4bb871510e20b940fd824b0e82101c4858001099e157c2c48b8d11ba286c5e588d592e619bc31f8e971231133e17289770e2a161c49b81fb0496242c3a08407000221c429a847911aa24f4563892916ce0b2c4b9824917960a0426788f691ab242c4388741080e000429a82e508f225dc46a8919958e24a223cc3f913fe003a172c1fb1216161c49b8741080e0004438853512de095412c8251125211e42cb88b71f36245c7718943123224f46c088f717ba305c17289c1063e2af4373823b8476046c61642e58fee206c172491992861c844ac87131416259245bc6b7191511e62c3893712de242c3a084070002177c4bb823d9d3608f455042e98e2224f211ecdd911d1))) (q (q (ReplayFast.packedGroup 6 0x99c49b80cb17e2250c031887100021d04203875d04763ec2133c871143225ac03180010782250c12e8f7c844325ac0318221000207dc7be80630782103c7a989428403018403188710a66165c00081f7032225bc09d8201126e032c11d8bf11252250c1e28ee30f8e3bc435786b70942333444b80330202020c6d080b509b217e41d882f705ea2e3a100c0630402088619d82b68403018c4388475128600040fb84111036286c79141b1822e2592031c061000225dc438806312d606c42268201127a0b945708965103a3bcc4e6855f0e621a245374201840221c403081b112ee0004031896b040a1c547be85b7044228b2100c97703620004031896b040a21c438a80610a5225942db8daf145a245c2af844d0ce6299c1318e350a1d06c6000806312d621c4276897712de06c449b8201127a36dc6b241b192ee0004031896b040a21c42658fc512523afc48b406380c606c449b406380c221c4031844d0a66000423c89291e4e099c125856b074e245a0d8c06300c206c443842218abe26120d8c44d0ce609cc321406392ee00044b782e9126e018c0d8893c842314e41e18e35166e113c201800e80c700044b7897705d224dc337892900c221c42998359122e04f44a180010442102c206866f066e1f745258062827b166409e853907ee38d4108840085d325dc03088710a6600046a9891703ee2472160cd53122d09a6134827d08a2003a0b6c11702d906c61a987150d2e200c67f88dd11d23ad40f789c1104a282456284eb135d05b62db8892818335cc49582ea80ef1b1c65e406386aa1c5434b880311ba3ad418f8a1b158a27f43a2825118810186000895900c624dc0d889430e420d54030896b040a2b8440d881d103e208c18f8a1b13361ed4446839f13fa306c3a287471b660b0433e83150b6a2f3c2f68077046e26ca03bc7670ed215d4423406180ee21c40b68597018224a4613807710e205b40308db10176165c293850900c624dc0d8894306aa1c840008eab11ae0da45f889170fee079c73e81bc818321c40308527018206c63a08407000204ec03b806100c605b443881b105d224a47b18ef90d5e1cfa174c001027601dc030806302da21c40d88741080e0ba47b1858f1b4a3eca174c063126e000409d807700c205b443881b112d625bc12a88d505d106c62cb85271b621cf428480330972369c6d285c711763ab4080416d8002018c49b895900ee101c0b689430e420d540d8896b040a2b8440d881f063e286c3da839f13fa306c3a287471b6619f418a85b5058211b44948bb707b608dc2b5891688db0b8415d83dd03221d9a160c0bf015e05020d8c16d12861c84030887100ee0004031813b0b2e149c6d88033036224a41ed891702022bcc05982c1103506c643880610a4e05b4060c943067626045e980c1103505b64ac800100ee0f1c48b81f700c624dc06581b112d62b8440f87b5028e0104411888d1b2a206c50d83c512521d04203816d1faa26243ae85bb0abe30342f042e98e2624f20d8c00100ee0f1c48b81f7078a24a4030887100c604ec2cb85271b6200cc08080b308da0cec2d884130e1e206c4b98a1b1efd018e0318a190361018e031896b00ee01841e083d91286245c3878fbf12e506c6031897b12c1018e03b8061000204ec031800512c2165c293850903622fe478887130b8e2ce4099c13308d906c6030807700c600144b085270b2e14246d384b90e79018e03b83d9122e0f044a1806100022bcc40d800512c2149c3898062818325cc3888063899e24f2030c077000225940308063128609744b580c1000a06c44b089290b2e309a060c0c1126e018c4a1807712ca256400081b112520f6c48b80cb03ee0d54390856b15e6206c40f831f14361ed41ce87451b66051c0a08315046e010408841b180c6250c030846b12ca2564000898106762f4c40d897303620ba2060c0c1000201dc1ec891703ee018c4a1872100c211ac4b28959081a206c50d81b10e3d018e00089650e8201dc39384070be625ac03182050b6e1e2c7b1855f1dd2179c4488825186917ce03b80610d2a24dc3c5800512c2165c7b5873b0e7a24a46d286e31302245c40d881d1cde286c4cd85b10be625d45bf8ccc8f171a5403b83c5078e245c371c9370002032c0fb892900c211ac4b28959081a206c0d88ed3127916165e5897288eb0f0450c406192ca01844b585b7000225640b6c58712d502c63888e2112e501864b787d3126e00044b2895900ee1c9c2ef88b712861c841aa88fd00c2206c40e831f1436266c1ce8c170e8a275c4d986c3017e033c1288bb680c323f446b891906aa1c8458c8c2908160cdc3c887750f1621b4371825904a234b4088876300c21fdc3ff89a3017e13a4058816d10ca286c56b814313e6147456f85850c42188c23a84b08dc719ac39089b30fee1ff450d89b50e8a1d1c60086e30b7a213421a8632923313847198c2091fb09544918980916f25bc3e989370002259403b800512c2165c47e873b0e7a246449e83530dce2c1448b89c11036260449488b70a72180c71a8400923325644b7807712ca1f4c49b800512c223f42cb873d0e7619e449488b70d5e1adc2f984a1167205fc48b8d81115e2bf471e48fd80ee00041e283c7125208ec48b4893998a2c145078cc88fa721c434a894314322564390896f12ca) (ReplayFast.packedGroup 6 0x25946d188051382266c408881b06b600144b08753135213c446289b1019e02fc12682550ed225bc6d285c90aba0cec0b1840907360ae46214339846a1d7a199c9a3103e3c0a118c71b1d9d01662c28205125224f44bb8059126e0d4c118833906661e0c1c2840d022620744cd85be846308146b9881d133627344d889af1aea093412980bf0ed226846a08719061e26ac2b98a3080b300144b082050bbe04ec11889430e36103440e89cd00b222744b7405986b60814206881b13822c144b2871b063e0e7415c82bb057e001440e89cd1042258434f833b0e62157c2b98563189e0e147798bbb108e28f408789590ed2010402c877e846303f420383bf121e265c139817b017225bc11886a5081a157c68845bf936209342f94585927a25dc494858512860d6c27883850e3620144e08811139a206c4f04585800a24f44b584f1125225842cc858503ce16fc2f189368be726c41298d2c8bc7270c4c045bf877e16fa2c2c585128600144b0893d12d60d6c2788599081a149440d8937138203f458289650a4e142a2f0c33b197a25c43784585800a24f4278892912ee258419d869f082620743f4856b0a4a24da2b5c3bf121e092c4cb82eb02f6241a292c9c3081913c608b82e888f709646bf4475887e34d2110c56d0ac213d41104357837e02640dd401b822e2902002c005003625e2162c83708f5023634b866b16521bec6774045819a27c200dc47506ae1c3406681f7000a24f4206881d103e208c3e089ad0f6a2234162875312d613c40a38a1f0ae2394404683a7039e069457a84ff0aa2171400d804488eb1c3423a44af834a12bc397447586ae0b1438580cd127a11d44b28117148613c41ad87af128626b41e0844b9bc62e22162c1f7127a25dc2be840d0a4a206c40e86ff0e2e1c6438d89c10f8227341c2844b058a044c0878c6b02e514964e7840c86af1c341ab83630e1611d2275c25515d9132e2b68aa689770d4c1aa893a88eb12ec4b24357926e245c3d3897708ea24dc2658b51081a102c2b3857903de0cdc1ab8d248997034c40e89450af2266c5608c9100422c4a25dc9370fae24f223cc1cf0b8511d62278977122e0efc4a1871b07aa24a419d869f159111b64ea872a889f2a6448b438986260e22225c1f7019a067a201cce70082100a208c4d30bd9100e46c85c487ef1a1419386da874f15c40cf43619d2e24a2172c57905c90d6651d85c285d31c2c4b242e58d521cc2162c5791a850b0638c8ca684433134317421186c20aec4fe4201851a0922017c4bb005d0686030807781b6018e129836e80c33f443b4400190e2018403b896f00c60d64438806100ee25bc7798965000204f6100896a800304f449e816d000101de031887100ee165c3a0840704423be40d089290d5e3eca0d0c87100c2000409e893d00c601dc2cb896b02da259429484ed0b4a24543938ee90abe088461a881b103a270450d87c1092e3bac4b982c1034a068405d81630a1a10c410880cb126d0846309837b0496265c05c810d042218ba160c87109da04f449e800100c6165c4b5816d0e4e3ba461a881b1382286c775897300b6017402f82790dfe2c8a13cc383070a0a1c1428b1a80ef01dc203874100c608847b14211870a0e2437f864e80ef088409e893d0002018c43880610e82101c299873d00ee24dc1a986e7122e099c49486af0d6e08442508943199a1c8405d8369118a1fdc08b8a1b1dd61612133c2550cf501de031822110e2018439e8533027a24f4000807712521abc35b84a11aa6112c48b81f7081a206c50d826712ca3bac2e389731796199437f852484cf270408b891b157a1b1c4a1825d96ce25ca03bc87100c214cc19d840b1042215403b89731dd6097416040778cca01da12ec00103ee04f449e833b081620743f4881b1436270408b8b1f12362c141c486c30d961b1c1ae8975051616f43ec8a4b058a2112110c221126e04f449e800105d21b9c48b4221827a24f4000887100c60f044a1872106b6088477c85970e6a25ac570881b063e286c4fe8745056a1afc3434221827a24f403183c112860d6c000887100c208844b582e515c2259440d85290a16112c4e0831f06e224144fe82811f45088603088710a6604f449e80630782250c1ad83d9122e0004579881b13820c7c4828b0513fa0a044b282b51b62112c1b88248827b21c403180610e82101c09e8267044224a42f1813d10e2018c030844d044224a413c89370002099c4b583db078a245c4a1825d0ad625941258ef305eb3c6477c42798d6609e4322422180c2018c438813d04420bd41acc58f1b4a29c2110c06100c621c409e82211de61cd45384221844224dc000806100c621c409e826712d625942db825d12860f1c48b867301960814226833b1e061fe440f882304961ed44468ab5028e17ac2378db4844321c41108a1885eb101c030806310e204f413387411ec50886030806310e204f413383d90442245a133c597040314cc4c2413d80c61d042038201122e04f417a89290eba320209ec0630e4e21c427682011dd2245c4b780610a66099c49b82e90e7a0bd4494813d14fe1abc4a184a10e420d5466680bb13ae1fdc18f8a1b073e1d1c0b185b116710bd64b782670cf224da174c063078e0f6c4a188fd1251099e03188710402245c1ec8a18840325bc00081f70402)) (q (ReplayFast.packedGroup 6 0x1ab41834a4f88622992346c9cd135a15f46cf426184c20de2221c4a508861a3426a4a4b85220b92521c67315a91d761ad875c9473089466a4a3592b62e8453683ed1666055a492c4630cd21a7c38a8aa10d8e289446e8c77066a0cf44e38f59098e2492519c44d041a098c13a800f01ca14323bcc77906d9287e07b8376800f26d400348d98f5a05123d0c3bb11b20f9455f8429068e1e8250bc6ab14e11e6e108879a94231b2c507cb5b10e9282e0a3814303ea2c6a501c905157a0a2c0878c2c93eb0d941d647a787761e9a4f8c3ed08590e961aa80db01b2031c5db8ba5074927b620d8b8313c704a41ca49e18252020a4eac29501051e0e07b88ba8d9f1c84367878293a7010459a42d1869a1e9c10987f484030b4410049cf869e2df24e4c00d059614e47da49c594da2df41b288d093870d94041819b084926fe148866092270f1c48949b7819632aa4d4c3c10e7525c62b7866b08721a5c6a589708c9319245eb43f78c920fda4b9ca5112e50b96172897289e3192427849a58c922faa4cccf4d12e5264e5d6897283b307644b948a5914a25ca4c7cbfd12e51906320897293172abc4b94983956a25ca4bdcacd12e50a5614a897285230a444b946d78dae25ca369c6d312e51c2638489728ce319c44b9466d8cda25ca4bac64913c51b6e32486da852f192414b46618cc225ca36cc6490db11b7e32486de88df192423746758c9219d24b8c4390ade3b1c4a3ccbb09ed25162338f69051524ee0678c689257198c218845d0c5219c44a349258cb22e7a47ec3bb0f4e10a41a78364825b014c09688fd12b629b2491c72101551d1639087448a0f14042838160923b0f941d5491b899a363c7e685b70aea17ac70c81ed121d2466131898e829f29b40a7895a922b0f44613491382fe3a42487cd1f0e91241e1dd873a91fb14c45c0434d885e10a41a6836485db1c6417648d98776375246bc3b907ca3b3246ac0491bd522ee295850a916f092c5b6489f86aa0e8a44ec7190ac61ca23a3c7210e8d225e0b38bc283d3044c0f48140912715f470641af9d823ac41f481af095a38fa438c57114e921b6217842907de2e0a373c85d0dcd21461cf8a030e55115e5fc84570ff32b0c25047df81e22f6a003c697000d1f7613089ec8fa702fc69f42e580a619c415742c19aea0b94160884688a319cc22847c790b227046d147b586aa1c844f947b38aee2dea3d3c42f084e08941b247839b521e0a3cdc721073e27f40b28167173900a6702850d001200a23cccb9911de27345a6478b9c2a2724720478398261d2a3a2c587003a27f41cf87450cfa08dc0568bb68157161c00e8abd120a27f43a280ab046a2ee222cc0eb08b11dfe08b87e68e072b144dc870316551dee39087448ebb1c6c4f9473f8082080c0a2471f81963942388c5b902ca147c50687988e1f03445cd46e791122852371cb45195e355a362c0b507591aa61df8912805300a421b469596f23cea346c82b10a11a164d689cd176519e61cf81cd0e8d082e19f8337041519be2d28e248cb31b0432c41eb9a8e102c20681eb1a49195e1aa89e4882707fc209464f80b2242a2fcc0cd1ca117ce16b83aa8b0f0e7418a87448ad7282452745538936127c35d44f18052338a21bce5b02b9100e0ea81348803227c31941cf839e21e21c4c03f086e11fa1bdc4c709a23ef2102c0b30a1907de356863e8193195c377405983ee03243a9896b040a016449b870b0e1a259449e81170a490d761378f1880b301644cc80c885eb1adc78f40c98e1a03220fbc70d00b2032449e800512c207bc7b7891707ae1b9c49b41ef9ca63c22064c93d00b225dc3858965019224dc373893d06a6045c00289611b46231429288051016270405d80bf03ce07bc102881110ae206c4b582f51dfe24943ee40c992ee24f44b28117000a25841358d9d122e07dc206881d103e27343da8807160a0ccc1af835d0d3a1a346a389ab0192050217ac9170b3210044a1871b073e05bc2a985510a350af61b787fd136a306202cc70d00b10a0e3b0823b93b6275a060c0cb06a61eca02cc56b00b21d040028961125224f448b833b09e225ac781881f0f6a030449b80cb0ff208ec728824b12de259414182bd12b10a0e781881f0f6a3944411888d104207dc57a89890aca0a0a060c4f112d63c0c4108855103e1ed440e87e9103621944e0833b03ee24f43858965022e394458f898b137e02ec064894307820dec125827312de1a6c1b580c105e6016c1c489ee857b3bcc22682f48507339c19d814702823094201803f021e171443e887b0ed2211414182bd0d8a1e6a278c33b03ee00144b0893d0ea613c42cb873b0b0e24f44a1870b1d6625922c3c3c10b0e24da2f1c4bd0d7916fe08b858786a6330a2b5c0590ad516164d1881f15c515ae494891712ee1a7c0fb893d09e20cce206881b103a27044e687df0e550ba612a89b71c45016638680588363211c38c8d4080b30164494858512d624f41748937066615ac0d8896e8ad709544d843338b0a0ccc4b541b1832200143938ee90e82178c33d810f022609340d8833b040a00144b085131de625647ea85870ef6151c67942e98b0a25ac102800512c206443938ee9127a0f6439e86891e060cec40e87e90ad6250c58f82e88b0b00144b081910e4e3ba449e87531df62fdc3858943126e) (q (ReplayFast.packedGroup 6 0x13ec43b861b0c32008458a42c781760a0421682a10cb625bc4b082a39936256214fc14f029a00dc027829f13e1056e029860502bd01a60a78293006e01a20a7c037029a21b45e88b83082a278a034c129071a2aec0414047829a00dc034842d008e0fb2034c14d170604a401b886d082a0e5414f81571b16257c38685131c7a25e40c986c700d214ea0a6cbb30299037606e842c80d3014c0a78a81085a2e0c0948e6d12be055c4bb8f5b1e5623f449b891712863b743908d4c808f38f438689791c4225640298037069e279c55d4037806e011c149828f00d21c4c4b2815b0eae1d547ad8bdb1e5625dc49b8861122d056e4bc8037008e0a3c14980690e26259405d815b0eb22f6c7958c9312ed056e01b8047051e0a4c0348a6d0e26259471e85b70eb6240449b8bdb1e56245c7108edd12b221640298cd91d95052e7368bda81bb362c5c1406994da28e44f0815a808f27b4154804f07da0e540948083024a38f4389870d0092014c4ac896512f2003c12482c7008e25dc7108758808f24a40298959124a38f201bc2a300a600dc4f682a8806f0a8c5408a5909c238f43028053029e0a04149828f01ba043409281290296003c5c180831bda011c042896f090228a401b897900ce01a43aa8917125225dc2b887b311ba238c43289c710ba146c6de84f70d821b2423a40dd851e0a042708e3d0e1a055c4bc8f5b1e5624dc48b8edd10b2271c32887b51286234c1f28e6d12ee0eec21283ab0d8a29241508247001e03744b749e7871e0aa2151c713054638f43868fab12f10a8e0a78e3d0a5e1d5c29a875912b225944bc896112ee118c38a86690d8e08bc42c89e717c60a04149828f174e043415180bb146a055c49b804901b2003c5af891685472584270895915d213e44b7857d122e3cac0ab8f13054627da5f1c9ed072a054415449e79c7a0fb420d8d09009e279a32dce1f13ed175e2db865a8ab315642eb4bdb83262582342c57d0d092cc6540894312ca2cc44bb4bd78fda24a25e9c937128625dc74d881897a30aa40a6804f13e12e9628884b301420582160c227042a020a0d0c9cd03420b021eec2e107b92e5611384d90c1d233629a8ba509ba181a3d5c3c301c223343d583fb07fa08645ca4bcf8502043459f4bbb8a6a165c4ff4b858c0a2e125dac185075d2e6e274811b0a35250614a82aa8bcf2e6c10485e692230ed453b46a992220ed43544911922225025d9c34714d92eb60d68ab3137e003a5d2c5371309290e13a8a4297372e6c2f34651943621942db87010a321bec3288c789747014c29b8160973b0afc15c8a3c973702442f24b7b8eb22dea5c7c76d17692e0605d8e06830327d40c0808296ff10fc4d54b7b96322c4a5bcc6a50e612dae18e82968dc3130c3708cfa96d3093c4d54b67935a125c63740e381c6049451a4b5f824a03847c1817501052d6e23188dd11c6219441d885d16ea34145c4810d1e81068675081a09693165c39b4b438a32147c27381151a3d2cde1f7812f0729173e10b85cf0c1d2cd604282789667182c25a860e965b166c39b4a2391fe288c5ee4b2b89a21bca591c36b1932103a58fc4270852066c5c14b1987da08ac4364b1582ce05a44d54b13884e10a410b8b8295f30784305401586120c0404c80148d73126c24f86b883a7074c1d74af3842e2bb6115808293bb1c6c4ee4ae380a20ab2570c0f71e9d2a762c48984817b059c05e819e95370f2c54d4831906221fa3fcc44d153a1fe256fc09705512b56415884695a70b343578300959b22ec4ff84369377118c266883f10ae341428e851f007e13a42dc89ba95970d541b4899d933a1fda564ce9d12c12b1e06c84cd0ae23e34438410183220402562c56f16f52b0636483350ded2ad610b80828a5b14b4029822902be10b40958b8292fb09cc4be4ab18452056a557c291055d19b63368a56939f165c39d496b8c0a08a4308471183da1c42428c71b10a1161e39085868cf31c8433c49138936244a3efc21b0fbd13ae34d84ea8bbf08944e7453b8bbe14ea2a1c5df0a8514f62ef853c845b177c11645ab8bbe16aa2d4c5df0b5115062ef854089bf177c26f44db8bbe136a2ebc5df0bad176e2ef85da8c1f183c4b546098c1225aa306c60d12d5182e305896a8c0f181c4b546118c2225aa113c22712d508ae115896a842b08544b54217842e25aa2e3c5c712d516362c6896a8b17162c4b546018c0225aa2c4c58912d517f62fe896a845308a44b545f58bea25aa293c52712d5180e301896a8a5f14bc4b5452d8a5a25aa2ffc5ff12d517de2fb896a89b313644b545f18be225aa2f7c5ef12d5173e2e7896a8ba317444b545cb8b9625aa2e4c5c912d517362e6896a8b2b16544b5459d8b3a25aa2cdc59b12d5135e26b896a8b3316644b5421d843a25aa2cfc59f12d517ee2fd896a8a6b14d44b545978b2e25aa3a9c75312d51d5e3ab896a8447088c4b547598eb225aa299c53312d5223e040807d111d2a9e25e8ca8953b1aac52b498f8d62263a54cc26f12e52a5e3d689b6946714dc5194a8b970610b2168c3b705a12976006800b02011de65968778829b29b4149814d12b5001e42f86fb000d296e1a483c9084d11b6137830081570d5438d876105062db446e89c1063e286c05541c58e362b2c428846d038a082a528c36906ce030c23d46ad859e) (ReplayFast.packedGroup 6 0x3ce207cc3f101cf2f744bc40698e1a24dc12a8d6b12f100960968e3d0e1a25e4012824b04e625bc073896114320f3403440e7825a00944cb871312ca09cc4b7826b12521c344bc814b1216138454d8917019a039c1bb80b5157e250c3908dd312ee2dec6db81f91b91039e1da83cd128625dc2be87211ba101166b58977079a2dea012c12d017238f40a582a901ce0de41c68961120225dc3868979121603e45d7802502061c4c59b80b312ca256c1ca84e1008a020c42c837500a202740508865143610644ac853f1dae2e642d8860e81cf04b4480870d029600340058713049229f41bc8ab906ea0f2c08180e705b6020409a895a81cf1c4c4b282330016003405c812d05520aac4bc8e3d093e1a0c073895f07de0fb420b84190bba014405089590cea388432285050c1d039e494871312ee02e415482ab1c7a052c1bf813500fa070c59780550c8a12244b783910a120cf419a855f0ede0a246e140b98296242c14f813112b20cc471e814b06922e0c1a7892901ce076c14782990542240449b81e112de290c007812f0c7e08343588da50d5601cc0c180b9020a3c741e9820f037907865df812883b7052c71e813112b2039c5c183ef069224a41a78331166e0e540f081db0e1a25e41c98937177e25bc3398f39055e18fc0268da50d56003c2ae82490e6a27d418d4393932e2402073c12912ee2e0c1f783490662242c38a8393072a0a64150839b12de1c4c0738964873737a44bb40e787de257c49489770d3e18fc1068a430c86258400784310892138470586bd122e1a0c44780e7128624dc4a6823087270d245c1833107260e4609789771bd225bc79c8673055e013431f800f0c86092422486830d7904c61988e3d029611c4096834917060d3c49483ef0cd20e4449b83a1166e0e54086813103c207544b2870d12f21b1c7108cd11132388c4b78f3907361d6423a84b309ba1ac432244758c1a183c2cb853e87430d24494834f17060cc41408299054219a4238871312ca118c1d0870d12f238843638b7b0eb2085c32f88a7092e388c4b7847509661374358864688eb18fc39a8da50b9618321d0c66912ee1a7c5128128872338f4096866917060d2449483310296242c389896507420a3c14c8391120225844bb869f15720de44a18baf0e36382a1d0ce3d166e1c344cb897912020e6e641897687230a3c14c838d84ee0de2163c15112150a7e0a8894e848b1ffc3fe89d9136a36620a8c00100b225e20a7cedd01b2298a0a6c68f1479052e010812d929e0004094c70d12f1049626c867481c705a40b28a3c81bb0e6c37f83a08163013c113815e808f26cc3a289d6806301245c9402786aa1fb2010c02712b200c410d802101e22e8a010c0310042011c4cb89371e7225bc71e8613004e2564096896512c213840588f2b04be24a4711889901ba0fc41f289790f6a250a06ece3d0042011c4cb89371e7225bc018896101623cac12f8929004e2564711889910ca04b44b284e112be038c0868db70a3502c6018821b1c7a00840238f3912de184c4cb8937004e2564029824b024a2e140948b8311ae250c1aa83911d9a02c41e983cf12ee24a42b7871b0d4a13ca058c031004e2564029812502522e0c46b821b02c22e140968ecd07a62cc2018c021008e265c49b8f3912de38f4309802712b204b44b280530496245c018894301ba25845c384e101b204943e187f70ffe1ed44ec89791dba0fc405840dd8042011c4cb893706aa3ce44b78e3d09da037405d8bdb04be2f5a06ec02712b200840238f3912de265c49b8e3d174608a4665800f0e1a097c4bc8db712521c847118a1d180900c6023802712b2008406e8035001e052c0188ca28297008402380dd001e09b449483e5122e3ce44b78997126e009c4ac812d12ca014c71e8961170e04940718edd1cae217a092c95b14da055a071c053016308a430280b081bb0f9401080471e7225bc1258e3d048a0eac38683bb12f201a66b58976808f009c4ac812d12ca014c010824b001a038c6c88125126e2584386895b12f229b40ad8157029602ec07080b512ee245c76e886314121f0c4a183e507760eb2013c71308e2008471e8047024a04a45c1802702a23ce4034800f0cea090a034c047024a008479c896f12ca04a45c18471049638f413689290cea1a6c6ff82810f15009e01380dd00d208a20a4c9650e1a38844bc4027808e04942388021049638f4013814912ca003c131896f1c0a398c4b040dd80420584018804702522e0c09284711c7a003c121800f04c619d2058c02102c200c4092824b1c7a03743ac875712ee25e40078d6b04c625ba023c95b14da011c0af802112b629b40238157017638f44b2870d12f201a429a896101620e541408299193610b44b7875904de25dc492892881632594034853512c21384010895b14da011c0ab870d12f202ec1258e3d07da0f9404289431a6625bc139826f04c624dc4948f2d06aa245c1b687f70ffe0c7c4ec843b0f3501a6386897901622592023c0210536013c1f68394804300847be403794b22562010c29f029a01a40af80470a6a258414f8037029a21b471e870d029e01a40ab815f008e056c29a82c7082a0acc33183e507da02ec147828109c225e44ac8f5b1e5a250c3638463126e245c390865f06aa22bc4538a09101e26b43f8836d073e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ac14d829d04e624a44b786a50f16256408a8c711b8e245a08ac53d092102e62378965050229e448083cd12de0a6c14e827114320ddc4b0853d0176124c15140898ce60aca034c70d00c725e40a58e3d017204b4012806912c224dc14782930502242c0988977025e0f445bd8063084a079c6be891701961c4c4b28e210b6e256409a896f0cca292451485d7115204543d6888511e2051c6ca8ee70112243a09ac6b314e104be1408293051e01a4098897712f22584485812f00c604d41e98d1c826b24dc4858917019604d448b81f907760eb448e8163048e39d439e87130abe25940cf8f87142904d64948937122e242c065806912c2250c390802712de1c4c6db8965180a388447b8959141234ac106412f85260e3c097413192f22584393871502620f946df896f026a0edc494869f0e56237450d8149180a2564339844d0e26259423785b715e614cc21689850bfe122a0a4c9251ef904d621284270eb62bca098c9371216250c1aa8131122e032c11d89791b7e25bc38a89610e5608c45a68d231da2351c344892904de04d44ac86731a4104d6422887b12f21c543638669029220dc09a88af1152203c47885870cf2301451e85c109a2349a098c9791b7e25bc38a89611afa04c44ac814911ba1cac1188689125209bc4f541498cd225e436389c7026b197c2318f7c826338d449b83550ce637b4226800f02ea143c041855f116e36ea034c9370526242c03489770e1a25e40988af3026a052448b83cf125204147a441498e2a37942708f7c826b109458c83e512860d5408281e1125104c64bb8d6d126d01a6485893701a613b41478293050201a44a183e50f420eec6ef812f0eaa10944e1891d122e25e40f380990ae204c416c8135020625bc52488ad1b6e2f9a09ac24b04de261c4b788a7149104c61f283bb093a127c73a85ab0e7901a63868069121504be3ac80f9156a10b205bc26f15be040a034c12f126d009671e80b9025a009449b806912c2052c56480b712160fc41f28943025f25e46f08bdc82070f4471b40b7926e242c1ca810d0e261c344b2897909c202dc08189430e4204bc4bb8cb103b60f3c5868916825f1c4c4b283d1026a079c09740b78e262594270890b0e1a25e41ca810d016e24dc4948149026a04c40f3855f025e3a2c1e983bb10b2218c48b89430f6a28243e4861b0c321f0c0d2819f04a6017c58a41498e262594270890b0e1a25e41ca810d126e25dc65887150292076e212822303ab379448b41498e1a25e44bb8715126e242c3898965125213844928de512b2245c34f83b91286009c40c896f049619cc15541318e2625943868395021a24dc485813503ce0754201812f0776108439b8943001a24a4013896f1b4a1aac2ae82dd0db2176c1978aec825f1c4c4b28b7b1b6e2f92034c025025a02e471e814b121601a44bb8063025e0e54086890b0e26259409a81d50806020c5f480090262254c02a82a902921d642cb8b491bfa12e431c414983aa08b40a483d30c6e284a09ac70d12f224dc21684250eb20f4c6db89171d962a5a098c395016604c415582a9090a22aa098c39501662cdc00680090e262594086890b02620ac401c813504fe295c35887f8826b1c344bc83d1084a2dec0f38db71d962362098c67304fe0f442128b7b045a169453f8638825f242c0318395021a25dc49b807d01f204c402882a9056219cc05b87130e1a36dc4b2813512f200240068ecb04fe1eb409789b7122d04c64bb813112b10526389854117d204d40048e04826303e4389814881f308ac3ac842c80c724dc1f2894307e225e439083ed12ee03e447b88ef1412203c24b806312520d541cf8163025e2cf448b412f87a2169410f8df680c70f944a1835507e225e439083ed010a25dc2768e23073e25bc0b18063122e3ba41e9821f037a0d5c04b89191c69018e1aa80cb00c61e6a092c4630d8e1d2c47a88f310ae213c144851880d3009449b812d080e02e471e814b121601a4494812f07da0fc41f2808512f2250c38a8355040a076c11581e1024a183430885b10a4e14cc4b2895908c604c408a822f0556198c36783410d8e1e1c5ec82898e0223b2117c26f1a0e25ba092cef50142294c09241e187e225e438a83e512861c9c20c80f911ee23bc40789cd073a1cac15a868908da3a6a0edc9290e4e07842bb81da840b157c1f289430ec2237450d80f883c3250c4bc876111ba286c6db8b6083b7245c1e7875b17e904be49b80691252040c4a1871b06aa0e5448587130e1a25944bc812f079e245c0658dcf03c2076c144850d086208bc10242898bf617f4216422f886208bc242844d055625bc1258d6a845f00e4117895883b70e540f089371216245c06589650206250c1aa81db0a6625642878431040a00e4117c66908c608bc162420585520ac4125826f0cc629344b741e194ba02cc007826d1a31076e0198f070a1504c638d84630a3e28344788c04825f109c21281e703aa100c5f4812f0b6e28b42af850b1bfa15042408483056104be30186010a15040e1db80b7075901a639382e100d225bc389896502060f943868395016e25e449289590ce6295c106844d1ce23ce42f18dfc8207250c08183f112f2041670e82308207250c034896f0e260e5438d89650462237450d870d12f21b1c63c892512b20834299844d040a) (ReplayFast.packedGroup 6 0x1dc63b8892884cb099449447a19dc624a23cdc99912511e2e56d89288f0f24e44944777944e24a229cc53912511d1675c89288e873af4494470d8fc624a237fcadd12511b6674c89288da30b8445846cf90b624a235ecb591251091e170824684f709ec49446bb919e24a235bc8d112511ad63fa89288d6722d449446af91a624a2354cad112511a8e3bb89288d232a3c494462d85c218b2035c06b12510bde17b892885f70bec4944345868a24a2167c2cf12510b3616689288cff0b8435e42fd85fa24a2337c6af125101b6036892885970b2c49443db87b624a2039c2e100e50d46170835085b30b8416c4307860e24a2181c30312510c16182892880df01bc49446618d6a24a232fc6b712510c06180892886130c2449443df85c20f7a1f0c2e107c1196e3598928878b0f1449443bd877a24a2136c26d1251097e12f892884d709ac49443cf879e24a21e1c3c312510f561ea892887930f2449443e385c20f8a328cb3506c91916297860a83c71c6c2be84ff10c6217450488e303c61f0a31dc365084918e606387b88c6f183c30cc60b096a13720f1c1e30c42247a0f1c85d11c6216412882590e360d5448f89f30d221a8c0f146039c4e2922169c28d05a609222fec08104263cca2fdc6ef108a28f445c808b1a0a1b422f5c52b0bc50b2616489288bc727fc019800e88eb15c42db8474853b0a743d345dd84a209645db45d785520aac0298674862f0c5c43a42ff85fe24a22e5c71d109102ce0af80b302c116d607b850c87af0f5c494454d922a24a22a4c33d05e5151e1ad89f2853f0cf414f45418e462c5229fc2731e6914f661389288a37270418f887506260372188c6f906221bba137c67304de360a248c4e109222a0a28cc3e9176911f623e8d7b08ed14163548376876f138408b8a9f160900ae1db82651696099453983090056003a27bc58b0b361282279c9a311c61fdc18f89c106a61c543b0899f157a15cc62544b38d3e31d2249c46b0cc1124669d886689131a7c72289b089071fec4d944818e3e032c503447592963b72236c6131822301222bc35516a9111e12182968847186433f44218b6e286c3a4441986b627f2208c1f9019a21c463e8140880715bc39443ef88721c5434b8ec70e521c0458043ed88c620fc4e98c8d022e0a1414389ba87cb1a5c5b843d1876e24a2003c4e1087213dc0038ec687433bfc117881a873715dc0ff8a30872b1a2434d873907270f4449443918c2610e421f8c44871f268c471899e828b2b542234091808211f40488144871b219427389f30a9e3b5a1afc769023a1dba16ec2dd0bd90d5e2a685490bc90c6e2da874285bb151c2f542db83e6081c3c842c58ac213da151c4f703c7139427189aa831f149c26741358e420e7c1088b148223138c2b484f6820f167c74640f1867a2a8a04dc263041900d601581068013258401a800880c70d5415f8723073900d61e9894e8013253c00485a5126e00d41514009929e0b1403180091425025e14a82a880131694459800917f2115c74882dd1e2218ec489817d001e025c79b87df00e601fc16d809b125a2e8204dc135071e092204bc5a51166002422b8e9117f20b74788817d001e244c31d863501e20704039809b012e1a2478682ad052213343348943144625e2078c5a508e22a5445982dd08ae18ec31a821f0846015415940098aa6169435d850f08e21694755845d038206fc004820f1afa39fc0c7406381d203ec007894f1e1a0b142d289290222018c5098a37128625bc0788bf91b4a19a40bf8e771c7e106c148897a81e316944b7897912862a145fc866f099a12843448e6f1cee16c40f18c7f0bb61b1c62b406381f603c41b18f0d12f2242c18d84cd14261a24031893d02da288c776431b8cc611c44b786690522098c04f4111846603c47868111128619ac32b87fd136a1fdc50d831f1382095434d831b1c8210f41aa836312f2242c2c38063140624f2088c255046603c405d866f0d12133433583570fee1ffc3fe886515ae26d442a831b1c821be43778435087a315c19e833512f2242c088896486af09544a88349804a24f218dc2550c650b762d2850e858b04c44a742a381fa143a14fc4d10df10a765d988fc85370f9c1d64299970621a20f8c29510d107460f881d0852718141148160851f15dc53a4289876a2c7a13fc1fd03da0d02138c5270a1508ee2998a9c845f271c4e0898d050e2642116c2070821074608982ef0b760742102c0f7174502260298088806b03f43ee837d153600d20f0c7db0edd076e5d2861083ab248c4d941758e2e1c64423414986be3ada049c6f101261bba047c08f188d050e1af8b56814b08a43028713085210bc1f883ef07da02945ca8e670c21024e0498340826b16941e987df01e23b3404d845700e504c63ac89ce82231b0c5cf8b4308e604440a1412f8a4e1422096cab9128504564318a09168902e629a8ab080b7017402d806986b61e6a022c6cd057e38e43e740259c7a04b4034870d12f202e4012824b04e601144b74025825a00943868069051e052c4858f7d12f224044bb8715071a258427081150796075208ac979120225dc38a838d12c229dc1be8e9b1c162eba05cc70d12f201a4012828f025a38f40a5871312ca16dc05c89770e2a04541c68e6d12c1045605c89771216259423782810496)) (q (ReplayFast.packedGroup 6 0x6de0db8916837b06f448b41bf837e245a0ddc1bb122d0f561ea891687b70f6c48b459f8b3e245a2cec59d122d16362c68916841f083c48b406b80d6245a0d9c1b3122d01b6036891680cf019c48b40ed81da245a07dc0fb122d069e0d38916836b06d448b421f843e245a10cc219122d086e10d89168b4b169448b43c7878e245a1dcc3b9122d0f661ec891687a70f4c48b43cb8796245a070c0e1122d03a6074891680df01bc48b45a38b46245a2d3c5a7122d05fe0bf891682f305e448b417782ee245a0d4c1a9122d05f60be891682f705ec48b47418e821d6a202c7410809176e3a085da8dbf1d0436f46dd8e821b723a8c75112f117462e889788eab1d5c4bc46d58daa25e21fdc3fb12f10ff61fe897887eb0fd44bc43f387e625e22e9c5d312f11b5e36b897887d70fac4bc474d8e9a25e21f8c3f112f11d3e3a789788e471d544bc47098e1225e2385c70b12f11b96332885a8dc31c0462246938dca1b82022c723008906be1dd81ae8c73036431c45dd84aa1772343c8730fd914fe30f892a816f21cc05b41a58ae2069220dc7230d250f9633583e4858b138c162432988360ca21bac26b06e90b3624f82cc811309cc04440a38c0a2e5200ac0a300290d361e8834c88a3162c4cc427584ea1142206c3131a9d0ce6339853e84171aac34341c786a6054438d83391036082c2068c53038e204c403838486731c6c1a989c1063e0ce41c280af11f1152e4d889a311c61fdc18f89c106a61c6c24188f9133e0e142a5869d18950ce61c18acf067108e64ae8f24846b08d411c8b02862b0c545dc47fb9dfe22d2257c57f095d115622a87608b9317244bc45a18b421fea3a9c75312f126ce06a80c31355039e3aa80e693331d64534499194da14ac0c98f32808f286c18f8355008d069606681f903492616289847100a600dc6c1895f9706084c66f491380ee3a846fa836687530ea448944a79a8a348c6a48c9f094d0f0e1e1891692bb268c0f543bf877e245a25ac4b509b52386650872a8b9b17344bc445588aa267a105c71b10362374206840b0e5a267c105856311c11e1e4718df28013032c0698009122d0ef61a1893686eb0f2443982fe869714d44a54265869603dc4b0878712ee09941ea891707920ef44a1871b120225e405d870b0fa22592132ca8d04ca0dd24a9cf5b06f107060e089168297250c38d8a8109c21fcc0a5893c8fe70d6c3f946938d26386a13ec27d12a5256e55c83b5151a09f21c7c38f13ad254e124800e879f245c1e781ba910339fc0c047ab9e16245a3b8c3b31285197663889168c9f0bcc175805f1739164e2c989168b23164448b42df8d2221cc16f82fe8b8f36945a441d586a607544eb41338b8e04cc2ae460793ae133c3fb45398b2a2ada26bc60709ae1282138c61b0cb9099e05d80cb0b3209c210ec3b508510166393861f1202253c4bc8e9b00b214e44a18267043914e61a9899f038a12666c088e8843b253c48089790c9e1c9c30f8e9b06a6126447487310abe087448b81eb1102268c528421d878608743b8449986a628246c08369122e02ec1e18539043a1eac3b8800f0b1a167403684a11eee0b3c48942c3873a0e7c16181690931253606780609297162428546458b8e1912497c0cd019624ba49cc2bb057e26aa494c291049124964df8c5708d5248e160852f1e652476114842e81c70e741cf82b901c5246621989aa8343266c0d04915868e1092291c16102ae148c69c4913802609b417f490f84da1f3a480c001129d03f607e891691fb14a472a430f8e36204c471839d073e1cbc15c816902ca0c3a3f2c43906da25743ff870113b2361224cc4990fc91b9e029886903b20a54373800e9097073c4258ce691db087448b46e985c616ec37448d99dba216450d8aa891af013c0598e4291a724b41d848d190e60e4c21741eb903e238c76881ea919f0f3c48b48b9838e21e245bc1e91162282c04589ee8407080c0458146916b327c3b746e794da02ca147c28f0dce221a2ccc599122d22ce68185ed039208223bcc57d01b21de2083c107122d088e111891691630c5c50746d994220d0437c45b58eb22d22166c2cd0db1160e22685370b6912a61e68130894f3b8451e423d847a160c25384a884df21cc13748ad81e63d12357c2290d5d22563918894915716cc61948a5856a0c02278c00b09e1223e38a84b2807b0d4c01e47b18f62051a3b8c5391e562d943b8411581a615f408a84fe861f1dd418742b19ae20ac2436c0d3159505d67098b1702e9218608e838483c710e40f146e781963e7a223c4470561078e06c81e28c5f139406284f887231b9c5c442a388820e42110cc010c6624c431786990442185c15140d188820344498485b939a125c309869719f21c6c685872e897b12e425e850890933d2c494426f84de24a2015c02b1251154e6bc8928806300c449440b7816e24a2170c2e10aa5002617080088207040c4944107820e24a23d5c7ab12511fee7b289288ff32b4c4944015802a24a2356c6ad12510b4616889288feb27244944013802624a23f6c9c512511f8e52d89288fbf2a6449447dd914a24a2320c641125107660ec892884bb097449441af85c206ba1a6c34d125107be0f789288f9f39e449442f585ea24a21aec35d125107de0fb89288f73396449441fb83f624a23d3ccb91251) (ReplayFast.packedGroup 6 0x1a943aa822308560f2c204c93704aa195c3fe89b51b961c22144c96506921d544a18289126e0d4c4ce89e4832f173400383cf01e625941a485d117061d543f183830efe24da079c00707d6250c0cb896f0d4a1c6c1f98085079e17445c1875508120d24079835b100a266c40889cd0cae0e743978937057e14642bf80e2881317344b24197800e0fcc11583eb12860f3c2e685b112de25941a480f306b620145d88961032e24dc1fdc3c91431065e34b8196879f174400387550e9e2a2c114890a83c70df446b853512c2078c4ac41978e36266c40889cd13ae0e7c39780bb02c6065c2af83ce87b3165426b43838446233c2154371857e038a10ec3c90eaa08a4288411189b225aa079c3eb18622c1206bc11701931c2c4b2408d87d6087202cc5d10c1500a6132890a800f0d244a782c706fe001c02c85970a6a023407b8783086e00a2046c059000e253c046896f019224da046c753169228744e7866f0cbe0b1c25085c913522ce202cc05901030b1c4a74059800e25bc29a8025144e016449b80f712fe142c28689171e8e272428383df058218041fd40078e1625bc384866501ae001c4a78961000a242c012893d011a259426a8927126e0f044a1835b06761d4c4b780f301461c24088840903ce0df45c2815b01020dc408681df06a20e143a885d710121afc6f841118c260d6c270869b103620744e0889513e6125c1c183850e4a372c31482850236095c5bf40f3929e258400280071216035c0298605004a24f404684d5124e24dc1e0894306b60cec3a985d106fa079c2f885f708121cdc40d89c107060e14140810d02ba03cc1b8845f091a0b9206bc007129e25840028025127a02344b284d5124e24dc1e0894306b61c9c1ec833b12de1a6c4ac866b0222035c2044111800e25843358959011a009449e896509aa1c9c1ec896f0d3604440ccc6130e11044621c84e112da066459440d78872138440d881d138226b424b838515d204444b486290236035c62644d592de03267548708811b001c4a7896112de1c2c002890b004a02341328937127a25940648708845f0d4c30989f31382231444a89050e4a046c14289aa81933c943fb835309c2184c4f98665045e270443089a3103e363406487750a9e1baa064cf250fee0d4c270861313e6199411789c110c203646f389a3103e1ff442a89b50ffe27643be88651b1a1dd403d876f10a61e24064868b0d3228f42b485550346281427e40c98cca184c270862b0c5211ec21f811b09aa14840648b3e811b1d4c5094007929e258451a896114521c2c0128977129e25bc02c893712ca24f4046857d000e256430280530bc21a4e33287088bc325bc5bc88e510aa238c53d833b0d4a2c1c2f087090c2611bc349437d80a61814674815a811b13844b786a511da03bc5c289590cd610e44a3808d18b2157c2bc837d12860d6c38d885118f62384056825718990df61df837d037605ec4cb4a29929e25bc5148961146b00144854a29804a289a4f8c3c313e20eac0414a2784ca24dc02cc97700b224f21fdc5f107f61b543a84a2594d62e8a2b5c86f0ad6219a4d4c5970a6a2eec4d449cf878a273a4e4c5951391251e27086a50872251c706448d88de123250ec75307b6273a1ecc93712ee1d4c2cf83d90e75284e2cf83db0e750c164f883ab060a0702508cbb707391d962e881388a97088c3aa83eb077210a21d1c3a30eca1d9a288c42f08520fd435a41c78b3214d45358510838b054438d83550a9607140e3869d01b6275c46282830fee159c18f8c4a9353182c10a81888eb7197c3ad498782fe24ac0de836512330bdc1d7405f8af6017c2198877098e2174258470f81a622f445f8a1b135a261c18d8bc109fe1c3c12689188c8b162c1148644835f26a40d78ee48b27086c0e08157036e164c56c4a0f8b4601bc0e049f593ea05dc0414a0b843e020a260c4c100e10d162138429068a2bca503c22b196d16ae1a783f285c30b842d54a03925a06da4fec59f0e7527c61fe89f087570fec1d549f1878605dc1d6430580d6020a153c3f3085900b61828301005a01c2152c7550452013c1f9842d17060d1c15382a50ba21d444d2863e93df26ac58a8725073d19ae4b7866b12b127b603680ed03810eae16483aa93d7002c68d8b6b11a907c60f88a6c892b16642938223092a07024f3c3b9084914464f38510886f14cc07b8053177610da4f3ceab0381278e1488c8493c3268c53d8ba88f8f13843e38e8a86b304741ac49d3935e0d224e4c5890941146611183cb085d0fce1fa83f30105060e1e58ae10b5d048e250818302450b6624f808105b2146222bc96112ca250c22b8936938b127c0bf86d113ea0ec410f82d9181206ea4e1c25501b2298c57349bb926e0f344934999843610ba4bcc58b120e2402495c06b0379245e29a8a6b0b32142a47cca6b1175144653585990a210b2e1e182cb0fea05fc1d8450584621ecc07e8504916f27044328d5e897b12f464548b59d961eb23dcc17b0f71012e02580ed02c1216e58d8878814f014426c806b014d1fb646e88e91412011a3adc06f06111d5e727843307c50f5607783d506ed17ee06588b687c70c442fd419183220f8a1eec19107b90f7e0c883de8b5706442d543e183220f82084c191021101c60c88070831706440c5418d832206320c4c1910311))) (q (q (ReplayFast.packedGroup 6 0x1f6c309828a82ab037c077837681bf00ec49b834912de095433d894e815b1d44385855880770d244a78007015a25bc06f815507ae0f144a1835b03fe24dc7a18c351c96258440d881d10420b1c4e0831f133621544eb89b101760354061825108f61d8c3ec81591df222ec4b28861070600ec19b83170a360c4c37a839d0992150201dc28b00761994552415983fe30d440e899b1362392c33b8159050e1c220accc35103a266c4eb80d5018609443b187d908f6208442a881b063e177414580dd0cca05a40b28c0b154a00ea0aac94f058e253c00380df03fe02b44b78265126e0d4c3848665074213144b081ef1b02210444888a31192055439e855f1df219dc1178159128630d440d881d1c960c7c4cd828513620da412c80c3176e0ac20acc73d1df2163c3fa819304ca24dc29b8053059e07fc61a8525103a04344cd81591362092c3c5801503a6004a117caf512b105564b786650c26001c0ff868905ea1ccc314822f08622b0c2848a8102aa256433a8b73048508be2a2800712de064c2f58ccd158625945408431131219ac4ac8c51099a339c2dc83e281bf253c0a88709121602b41ed837f01be16942d0873d14d613b417a8ccd15862a0422e867504da13c206fc3d512de02b44a7800712c224dc1d98f3d07b6037c4a180c906560a1433283a106a613841e7830d0ada08bc1ec8763112a0b6c57f422f89c23a84063822f0fed037e16580de87670f6c33783b30e790f661a984e1079e0c344d08bd48767001c1ea896f126e19941d083b312860cac142855f01920f3e1a98db910861e343b487630ede0b6c08e852487670f6c16583b30f72003a1d9c06d04da1aa2195ce4b120a081c40289c11336206c19589b081bf037c076c0ed01c2003a1c3c6c11c210e0e34586990c42302c64387250fe10cfe3cb882f18160c42199cc550b722a0a182c43f16cd02b64a78151015a25da0bac43910c6228c1628c0b08f61f9406d8220829301b400741198e62382447186fb161502b64b7869312de001c4a78029126e02b434b857709321cc2056c90b129e25bc0038383023200a449b86970e06094412c84ed015a29ac4b7894f000e1a5c381824b0596256402981490abe1cc447488251dc20c14054800f00da3e620a4c3c314d6037a08cc96f005224dc34b870304a209642768119015b02b44a14119800e0b2c1a484cd08e225bc34b870304a2092c69e8331066e0cfc08c88dd11d227044128a090ff626bc3ed847b029202a4140828b001e19d402482ac82330cdc34b889d1a8a05d46cd88451a4a11ec16d811906650e0e34b8029126e258467b88e510aa2a944748a09104a1c0c195cea1060b11ec3fd42e186120c04035806d12ea3b6a158c0dd13122c520cbce930e720b8439d40df81720c12056c3550e36267c46e88e914120da406f80ad0b0102e610c89f0800f25bc00380b9032e0f341c983bb0562250a0cbc755140e0fcc0cb42e9854613fa0cbc7550852065c3a885f10e750ac649b82e90e1108164a18965126e24f44368960831b24ac60181c08307259449b893d0f8e258205cc0b912ed04fe439838281e708ac29a88d68173001c3aa896f01e604fc3a880b9031a065c385896503061f8c1da86a512861c6c6e98961040a14cc158821715e61b5419583d909410cae2c4894b1b4206242ae42b18eaa1d4435f842d0c16183c198855f09861cbc472870910aa1994379420592de001c3aa87e30d4a0d244b2811702761d44102821715e608ac55586d7065619d415842058eaa1d440cb83b512861c6c216834f040a1274324870886e30a4413b420592b21d4435f84dd0c1a157c39788dd19a21c220c1c183126d0666066857d087231920cbc429084e085c555418d827e25bc00383490eaa088c2a5842d0852250c43983cb06b624dc4ab87088307054c1a440b9827e25bc00380f3004a0d243aa890b045210a42168a8b10e61a940c68965032e02e404689430332258429a80f7040a2ccc305894b0305066638d84e10afa1cbc46e81990eb902e635282290eaa10a43a8893707c20d4c12a870907ee388c33283b311461de44968a0912c22e0405c4197845225bc1dc83cb128624dc0cb895906e2258429a85990c150dc612a871b18f5065e5c28605036a182a0c6c229157614bc2e7852d0c3104fe4b7800706921d541f583f507e6250c5c1808506b604fc3858965140e065c0c683c903c62c12187c39d073e0ae4206816503c10a2630784590142265c15441e38e3620144038811061e0e742bf8370832f233c28c89371b46230c32b418d926e054e06b87e6827f001c1f589430e360fcc11583f5170625bc07980250eaa242c48e80a312b21c2c4b288d70a6a25842708439027e078c2be89371d8a1a941e4413f92de256400383eb12861c6c1fa8b830eaa233c28c8937026f095463d40f3825203cc1e7813b0ba2173409b8007170617244b787550692259408b81970d4a0a241cb871b06b610dc6e9818d12c2054c2998409126a10b44cb81e70be21c2437288050f5e0e1c14082a9055600e42428f21027d054e4b78007079e03cc2e685d11706065c144871b12ca10dc6e989610b920e5c0c68349027604dc3aa895908be24d421689970bea1c243338c8d05020aa40a98f3e88bf24dc1f08b910b7d10de4b780070b9a17445c183cf0512) (ReplayFast.packedGroup 6 0x15bc74d8e7b110e2a1c12d81f9152601944a183eb0d9e1b1435b802b03361ae40c540658ade39ec44389e90e362d3c53282ed1c1623a422087c918c206942e2882700c9096e2b780bb06c612ac5d7894304661c6c3948c671d86238c22084e109ca29ec4b2825b1832315a04ec03b005200de49b8037013200ec002800712de027406581f90aee1a5c39888e90f92067c0b189dd12860fac1e883ac81f703ec007409d8076001446780370132001c4b7809d128602fe1f586b7043e27c204ec697119e101c38d8355133e237447488e511ce270418f8a0910aa223413f86b703ce083c10f86b5010600941a4830b06aa0ef462780bf019e0d9c12582511a5a134c04e86630cca250213fc8cf07e20fcc428806b043e058c0db80bb077902760498315074500de04e893712160b7401d8005006e250c08cc3eb07a21adc1d58a6c806f001401d8007013215dc4b786970e62239c44688e510aa1c9c2038961023200dc4ac82b1099a0c4413f85ec806f25841a4835510e615dc34b873111c629ec46e89c100a62a0401b830d10e6306412582a9050221d201bc053069215dc34b873111ba27045d1815f0326043401b86a2861b19c40f84119800a00ec439896f0cca19ac112811905bf097c0c942dd9216036404c80070aee1c9c01d800505ba250c1f583d11d361adc39881e714da23a416487c9075e058c1d342dd8132001c4b7803b000a1a5c67b88e314f6217446e89c701b220641288259049625c41aa871b0aee21cc4ac8d830cc627ec11286130dc233d20cbc06b0bbd027601d8005119e093c485821b0e9a1ada04cc19705ba25da00ac26b10e60f243f1842f07d60fcc00a8099013a0dd434182de85bb00ec15b42258ce2360a0f7c141021e2c6c3b4820309a60b746054197832e25dc01d80050e460e4c0f7419792ee089401d8005032e25bc3848961069224dc4818723061e096435e83531e4a1fdc4e0830d12150c3e39189510ffa26d41ca8dca844b00ec002872311a21af411283f2861b2cd41f942f9919e21cc4cc42bd989a18aa0cbc0050076065c12740d18cca184c4a887ff0ffa2bbc4ec89b509962ffc60080d117de211a127c8cf10e60af20cbc72312ed025e29583231e8e17f40b08b83012e29b208cc671174629b41a381f081bf0d6c187838a817b083c50540ad80a619c45408ba31b122e0c0f8403b8e12065c06f80ad000a001c4b786130d36199408c890b12ee1ecc46e88e3017a271c42e8a7b1286306431483b5049e00ec2ec41a7884622a432c40bd83f2199434d861312ee0d243d985770e360d6c46e88e911ca38044e387c910aa093c12b898d017a03c43b1885102ca1e4208cc3cb12ee0d2450c89610ade04644a183eb075a05dc0bd8b830f46069c21241198cca1a6c30982310e360d6c08c88dd1c0227cc4e3824f05450b1e1ad8278857b109c217821f07e5065e00280df079a1c8c00382bd1432065a15eced504db2ebc4994241926e26c41a440df81be25ba0a5c93706922b244a840ad92de001c00280ad0482052c332869b0c26101c1a48959099a25dc4b88961143e03dc28283b51a02237447188e511ce250c29589c70eba29ec42a888d12ca385431486ef06ae13a4142838682970904002814b0189090649b800712de388c53d88e304da1ecc4bb80050e4624dc136896f1c4629ec46088a1107e2264010829d128612ec013842301760364061834912de199434d80ad000e25642668e3112c202b433a895912de19943098007057614ac4b284631c9e0e341208e1085773d1c19182b284db25bc7118a7b1182238c34d80ad000a001c10d826d12b225dc1f2899f0662250c1f589e6856325641f2897684db031400241d7821a00da0a5c005000e1c8c1e68ed51d92065c510800e825b008411288d6815b25bc332869b000e00140a580210276184c49e80ad126e26ec4bb87b311ba238c4e38a7b1b9618a4125824f19fa2584151875d025902b6010893d0296014c12a8e2306a6228c53d8a0911c60db43d980bb01b225dc4b08a810e462e8c51c8acd1b1229b41f98ef90daa02b20a5c0c5043625dc0a5893703a70f2c4bf414b8d3609547118a7b057a238c05d8cf717462582062c21b0e460f4c21485ab13310016002894e80770a8c5f04005818a0014003803b12de1a6c19d839b12ed031616380050076001c0ff896f067603145918958818b00ec19d800712de1a6c0a5800503fe03144b080f7194610c41bc824b0e12103c33282f8818b0cec4b7869b03fe15c41a4897f0782250c1ad840f1036207441188650fd226b444680c51dda13841998af1115630dc549862f112a11045b4864e818b0cec0ff840f1042215440e84970f82206c4e3831f06b615c434d86131b9619944c68629049e095c65e80f1087e1b044de80c513dd05660ef81d702ad055648484468297001401d800712de24dc12a81ff069216144d840df86923aa449b4005800a123c06f40fd9e7a1cea01bc281071500161a4894f058e037c00280fd007625bc34d894f000e287c1df894312ee267c38d88e5192e21540f3836b17462562002c94f12c20014485896f12c2037c4a7803b06761a6c00380ef02aa0efc4a1835b12ee267c2b789710e362374471895512b2270418f81e7040e07cc029839d02c2055c15c82bb006e04343b7814b0716)) (q (ReplayFast.packedGroup 6 0x44a783d3000e242c10d8a6b03823aac287402392de001c4ac89610046001438a866b1126008c4b7800712b225840028715026e24dc0008111129d008e4bb896f000e25644b084390cd60014000894f0d360d240118759004e0d8c13683cd0562281c589836518b6250c409872106b6016c1ce82bf0056038c0fa833d0082134404a402b8af6131c2584027800a00044a7875906922584003895912de24dc12a84eb06a62264451831f1412052c114829d12861c841b6839f017603640b183d30b3e06ea011c961000e25640028001129e25bc011836304da042c158402392c2001c4ac84cd000a0d24011897712de10e43358001129e1a6c49b820304aa13ac1a9890b1d4e228453d89c304361b2c361883f13b2223446083d308ee11fc16280f10df200e41988425004e14ec28984690f2e20b42dd8c2f1089009e01280b302be077c62b813880470014000894f12ee25bc34d800712b225844ef8a7b1182345c3ac8899138e292445089d9063e184c36384390cd60d24142802706c609b41e682b100462c4c06681af1b0a13fc4a187050dfa15ec20d8b15073d009e4b7800512c21a6c003895913be22644e38a4906920a14000894f14f6230468b87591146282450d831f0c261b1c49b825506a6052c14e89430e42009c3da839f0286036406d874b09c607343b34007800e13b402280050e2a25bc015880311d21fbc46e8a1b063e27042388001129e1a6c1a4824105ca03d450c830f076a242c4a1835b073e305c02d821118ae059c4b2811701be370419e828b05e61f6412b876285cb001438a896f1006238c53d869b0d8e184c3328e011bd231dc3148257067a110a120c349008a001438a896f100609046e28eec81eb011401ec03d0691001e015804512c2001438a896f0002253c1a480f5000e24dc172830f1216374c776430f8ce208a43028053115a02cc0078997155d0b96002871512de3454401400786a6001a07ac34912c20114002871512de200c73682411dd901164bb80050002253c02280f502cb0f3450c40f5808a00941a4897700560014000894f12de24dc1a980f50eb2165c4ab81650efe3bb20b2c533121608a462b815b15f20df207ac02b126e25bc12a834902ca03d42408eec81eb0d2449b81650ce200141a9896f04aa13b40128001129e242c29b805318ae02b44b280bb01ca03d40c9836d0c5a0a443fb8b8305ca286c109899517be057c4a1892d03be0eec1d7416586a6255c4b74045800a0d244bb802b08e200044a78961061e0d8c1e682b1019a0c4c3ac8b13035e250c0228c5712ca138408b816510b2112a0b2c9c1063e21946e084190422147415c8944826b1384002896f160a2ec41db8e6b100a16f42338615135a20b443b8844808b00ac1a4835b000a1c84066896f0d36184c022816512ca13843f988cb1026110421f813482cb25bc34d84710a26059444c89d11b9505964b78613000a1b1c1ad8721063e271c50d819b073e2bec3a584e302ca119441885c086270334002857103f20e444b28c570ae200141a4896f0d360c4c4a18eb104963a146e58335067a22644508a1b13b2132c66b431392de199430980050d361c841ad80451446180c6ad84d309920a1c5e2430f92c20d244bb802b12de24dc12a835301b20db43fb87fd138226d4711830f000a0d24189831592161f5c77643138002253c3ac8229053a056c5de8942861f25bc49b802b06920d4c12a896101b20db43fe89b51c46053c776430d864e1b72015c0050002253c088802a8617321436e41118796113a015c00500561c544b7880311d22824088403d800a25bc01e893684830014472885511c629ec46e8a1b138e1c544b7869b0d8e184c3328c19180a263437886ef06361ba2088c93704aa0902015c0050002253c015811112ee0c161e9813082230014000894f12ee00ac3ac859f07a6088c4b7826d069224dc12a81111216052c3fb87fd138226d47118c571b462592088c94f02221f140ad402b800a00044a7826d005624dc0028001129e25bc1a48353057a255c13f42bd9216086c512402b800a00044a7802b04db0f2c4a4826d12ed0ac64dd8976805700ac158820392c204ec49b8ac9000a25bc12a869b0692052c3fb87ff0ffa270450d8ad713b226d442a8bff0c56080c4588c150df618c2158c02b12de1994002834904ff05b4776402b921624dc0028001129e0ac4182867118ae25bc12a821b00a625841a4896506a609fc1b680050b6e25bc12a869b0176031c06d8157021a2a0c4338a0d092e00ac478880105790c164b7893704aa001434d8e291b962efc26984c911320cd450d8cd685bb20b441a88450eea1c742dd8c04856325bc3328c57121625bc3328663126e09540028001129e1a6c010821b00a625dc4b0834912ca0f4c1a985b704fe0db405d8157021a24b454181bb036e21bc432855f00ae1fbc44285e50dda0bca13fc5b70002253c10d87f710ca3d9c5418461021a10840ab86bf137e03b212dc57f086a100439741e1824e003a0cdc7210a8d01961ad841900ca1dea0b8c939083102763b689ab0f7a05c45e14099885e109c10f836480cb19f409a403b9d5e043c145873f03c100de36687cc805715b43538304800f1a9406c891f13b6381a002c09d000a00ec01b83c901321c9c003896f143221cc3a289610176) (q (ReplayFast.packedGroup 6 0x1ad44bb8393011e162c2cd819705ea00b20cbc0050002253c3ac800707260c941a2408f800a00044a7800712ee0e4c3ac873a811722c442d808b011e051a0c7c4dd0c1905d6439822482cf25bc12880050b9626aa049c007000a25bc30986c7131a024a0b2c9c1031e2c144b2410b800e142425e8eab060d03d608d835e8057001401581651202014c003800512de08a45c2810b032603d459086a282cb00144808007000a25bc485834907f624dc0858697027216641118149128605863f6899e82930f4407d413992de001476f89db1add00e60bd800e805700ac4808004805700ac3358535000e00144b78229007206e409b8e9b069225644bb893706a61c546b788dd11c60c7c50d8a7b0272250c20c8c1710a2172c0b381690bba2f4c12d862b01aa313209cc005000e08a409b89770e2a00841e886b707ce0d945e580f304ba264209bc75911a100ae0028001000e00ac4a7810b92ee0e4c098402b800e253c1fd802a81f70b2c01e81bb038205ec0a4403d81d203ea015c937000e00144b78d6f11ba23a44e38a09007a0f441a4890b12b226bc76f80bb0b32088c0e08a0f092a06ec035896502fe05dc1b2808315fa00ac250403d926e270450d831f000a001c4a181d5069100e600388cf11da071a001c005007a000c4b08349121605b44b2803918ad01e658888ee807b00f403c40d181a623dc4778a09135a125c3138d9880f30d24001890b04fe001201ec9610006242c0128349000a00044a7896f0cca1b1c01e8439099a042c326826d126e034c1a983bd0a2a28240ba403d800a25dc36380070002253c001890b06922584439896f007a01e415b893680f315c406681f90cca0d4c0688db904a201e201ec0050d8e242c003897707260d244b7826d126e034c1a9816d01a22594125825904a21d6c01e894301321e2c79e84a102fe15743d085d5130e087c20e812f8106025616483ae80f315c403c8be109fe2ffc61e82a3115e271c3c0880d117a17ea03cc6650c262164431885f10ba271c3c08855111226340f7403d800a1b1c4b786650c261c843bd803d11de23cc2b687f1109e1b8201ec0050d8e25bc33286130e421dec47788f3135a1fc442782e880070014001800112c200e44a780070e4e00143a08c5705f21e644b2403992de001438a86971a2a100a001c96112de00f421c809508e2001c1328937000a25dc33584cd000615c4575885f10ba20f442a888908ee30dc7e68d8f0bda179423481c9067d000e266800508e200044a7866b000e0e4c4b7843910e6086c21280791286000c39089650a76067409788f50072343a03cc21b04ba0d941f380ed00d61a1c25a81c08007001c266800508e219ac4b7843904ca24dc4a18137007211fc41b8839063e286c4d6849718361d1c40085cb182e01e409c800304a2088209cc079000a1c84003896f074a132c4988259135504de10d839301ea03b40ab8593024e0522097c21b02c203b407ac2910d4502564b0896f007a10e43338613000a00044a7800710e611c4132893712ee19d4266809501b215c45758c6310be00e44da89f8812b0e4c010887304360be421281550072013c23f8365106e250c50d80e6807b25640038265126e258401e80050002253c43980530ce200c44348c5703b207c41a4828112ca003c1a985b7012a043408e815701c211d476e8cb503fa21645e48a1b19b90256662838a807b25640028001129e0084003887304ca24dc4b78053007a29641a4897709c216dc46c8353072611b410d8721084a250c0aa8365090e065a01ec0050002253c04a8571000e099449b80d910e625bc46c8965007a092c2eb82811492229c45489ad11e22c745e5403d80a60014000894f012a001c363803d04ca24dc04b868912ee0e4c06f894301ea17f451c815d01060d9409382c9075e1cf42ad818a81eb0b44439874302121b1420e80b281bf1f0c475877a812f25bc30980050d8e372c742889914f6271c50d88c115f6361c18d88ff08ca132426982dc812b253c0108007000a233c10d82f90d6e2564029816102be077c076825f06520b2c202403d800e25bc331866510e600c43738958804f0eec7418e490be5008e2cf83d30e75001e00280270e2a25bc011800712b219ac000894f0d360d2401e8a1902220ed4550894311ba238c1ad831f143629ec428839d0422172c33c858702ce05a41bd8e111a1a0b8c74a403d807a009a015c347052a0b54369832e804f008c4bb800712b219ac0028001129e25bc34d834902ca24dc013825506a6165c182802b1216032c1b3856b0ffe1ff456b89b50c6618ac2188701025e259408b88fb08e61472015c5970002253c3ac8353045214d414e86110c16250c2d8802b06da02ec5d2402b8fee286c3a34027800e256426680050692008c335896f0d3624dc12a83531c5200ac4858027012a18cc3158c01086a10f430b8097008a16dc06f8565189a26cc2b58b9a81bf00144b782550d363f344f08888812f02ec1b687f70ffe315c50d888d1236259204ac34906a600144ac88991146228450d8a09111a0db405d891b008b0014000894f012e259201dc19d148a3f32015c96f099a0014714835304aa1a6c1b389e113721fdc3ff87fd1112230447889c115ae26d40788311109618cc3158631087a185c01d8762804f008c4bb85a5000a) (ReplayFast.packedGroup 6 0x71e6fc800283833bdc00141b999e2000a0d7ca79000506665fc8002832b00143e5418d800a18720c1c0050f3d05d653b800282cf2acc001416194aa000a0a3c6ab000505063218002827318d4001410b84c6000a080c0050889034e3308002815b1ac4001409f88a6000a04ec63d0005025e31f80028117191c001404784e6000a022c449000500ce2268002805b19cc001402b926e001e003800301ee06b4559897d04c2003a003c003035a2acc139898306f20dc404f40058c3e000e012802b000624f40228005120200ac0038873015a0e4c019890b005a256433a8e2112ca14ac15d819301ca097c71787f912ea3be4085402d8066242c0028901008a001c0568393013a1b1c439896f008e2a04029808b12861dec30188f711de0a0440784970bae1a8c20c824b03260ad46e58a390d661a24016408b813a2a04003800512020e4c02285a1011604b41b2870d0326333435d408b800e001448083930b420a742388873008e144c0458899012e3be42c78733059e1fd4016807f1321025e6658007000a24041c985a100a60274540887312de17ac3d0850904861a2429f408b92de199400286c7005624040038873138e286c57d8a4906361194140882f0bae302c1258096806725bc0228005015a1994363802b011624dc02381f90196034c4b28101128600cc4ac81390f5a1fdc44288bd136e36cc4a88d951312345c08782510d1626aa080c047126e032c002877b11d60ef2069c0050056011c049c5b70e3e045c45a403388e200ac02381f912de001c00289010cca1b1c43980010a2600cc3fb87fd138e286c42a8afb063611944178c0b012616ec08982ef0f2500ce2948047126e032c09d896f000e001448083930cca0d4c309893b12a2092c3c58ef90f422cec28480330d12040421886c50c5239cc32840ad808e25dc0158005169a237450d87151796011649e8005011624dc023804512861c841a9802b01a6242c62b89650b6e2f7c47b88f5101e22341cf80ad12b200ec0ca8ce6815b0014480809d000e02b416f817481a700140158045031a250a022c0051202001c1e8808b126e034c023809d005625dc439825d0b4205044858193015a011426d8513028e2b0c17a84a1059e234c5d0802c828f0014480800707a23aac22e890f0d0d0506002827f005504e601580051202001c2668047019607e44398001138204e457a87b11122222c0208a0903a221544a886d904961a243c58ef90f4104e650d89c10056011c065835312de001c2af85750aca1e8434481390f5e266c49d895102ce043c43c4139938200ac2668047019607e4002835312de000404e80070282051c0f48db3021e010462686d91192282409c895081a70014023802b0e4e2d3446e88e91436282476f890b01a6250c5ef8eec81a70014480800700561d04168408b800a240400383fa808f00144808025127a034c023808b000e05840cc81830d12001401583fb126e3174776800506aa00ac4b78bdd144623dc2698a09101a24ec13c4199800a00ac4b78665127a063662e8eec8307011c003808b0b4a233c39e41618b4a233c4a1873b0f420b2c17a803d130e05fc20e8919037d011e01280468273094423d876b0f3904de467836507d20632023c977008e24f204cc197141e16442504047811625bc34b800707f624dc01580050132250c055899f0ac6237427980468133001c439802b000a1d044678098826b0e7c40b8bde81a7034c485808b0b4a001c467821b14d607044f6873d05ea0bdc17e82fb15860af40fd40d39216001c01580050e820be2068c2cb01da065a04ec4ed0117000c015c02b01162582047c229119e1adc01282cb07ce0d94076892300d6280c5d0408b800e022c1328937000a00044a7808f0d5e24f41a983d104520d3409b86b712ee0d9438a8b6f00d60b2c2ef80ed0bfe065a047c943000e022c1328937000a00044a78229026e25dc74d816081170d2409c87270056001c0028001129e023c0cc81af1d360dfc48587150116060c3948d1518ad022e003808f000a00ac000894f033206bc49b83531216034c09c87271d361c544b7809d0f5a1fdc42c8899117a052c517808b0c4a0e044b2866518ad022e128835301a6366404584ef0c4639a204ec00502721c5450d8bcb013a11c4003808f000a00044a78199035e24dc1a9890b01a604e438a8c57026a259204ec007000a00ac000894f011e06640d7893706a6242c069839702721c9c74d871512de2564335843901a20fbc12285670af2052c517809d10b222646cc409d92de0944002809d0c2a050c0b3409d935602741778bc2835f088c4678af7032e16742c684a10f721e8a0ccc1390e4e3a6c4858943033224dc069838e83330014000894f011e04420cbc1c1037601b40bd817f0fea003a0c6c06b12560ea40c64139800e0014000894f011e233c4bb875913f9023e1a48197011e001c09c8b77126d04e609c890a832f023c0cb8007000a00044a7897705ea1d644bc4197800a00044a789770eb23b92047c94312de023c2be8197126e036434b89dc832f15f4002872112de00044a78007005209ac1e4834910e6065c397819911ba25644e0831f120a106414082b50d220dd4180804d00a213020cbc69712dd023e0028001129e001c047813712ed023e00380050002253c10b8af30456))))) (q (q (q (ReplayFast.packedGroup 6 0x12a0cac93d126e00044b0890b032a1a7c39589db1689065617b82ee825f06b4000849b093e04bc0ce8195006224020cec93d126e000418a8960832b19fc12a412f92ee24f449b83530e2a24040008961003e0654137890b16de1634097894310da3bb20cac49f093624dc000896112ee240449e801f0d3e19fc550825911d228245a2890b0452012c302805302ce0a4a097c93d126e0d4c000896107a22dbc09782ee831b011c4944177815a2cb20b6c00104f218140298b8502cf02cc08440238eb2008a09fc75905f500c60d6800110e60c4c018822482170f9c48a40fd877206ec0bb892d17062e8431d40a78eaa21cc09f80a707e5012e111860500a602cc025800f0216292a04ec3c700770b1407e401f8e1205b448081af003e250c390800112c2059c4ac809d0ae200ec776409d920206b400f89430e4224f40ca816712b224dc1a9800102da25841e9809d0392151462b896509c216dc5ef8ce111ee23bc40787f1026b106410882bf0269007e0b3819502da24040c6801e813b027439e418d877600040d6829d031a1cf40e486d1059e08940dc827505b22e0a0c6c7330139007e0b38959032a000449b816d120225844858ac7035a007c79e81470139007e1dd80010e7a007c0e44167832a24f449b835300022584238816712863bb439084e117be23dc47788f5101e1fc442b841904223d9c15f8467106606320b3c195127a24dc1a9890102da00044b08c5712ca16dc0ce890b16aa014c14e8c5712ca09e41dd826b0ce200044b0821b1242059c2af873304c607a4076843102ae043424841678776066425080e902ce0b3c6dd419d92ca00044b0893d126e0d4c6eb419585fa05b204ec001013a12dc12a41858786065c0c2855b036e01ac4f8416d82da1c220c2c26d0b5105e6218814082db05b44bb408b839e22e46734045808a022a0b3c073010605e40de4163808e09a209ac195108d001e000831310e6001c1794131835a0952095cbc7042604ac2ea818503c904be0bf8987025b087c1078365025d048e1dc801f938a05fc14d4007805e0c22000ce3d0e12000400f80070246165c29a824502622eec48087590666191423581c482471c2449e8123003e24040e4809f026224dc1a98959033a06b404e81fd18ae19dc4b2812d0b6e250c3908bdf007623dc47a8575101e223470c80e2824724f462b81ad02ce04c4235849f003e24dc1a9800102460a4408589bf061a0922091c965093e126c0c9800f0246176c59c8163030e250c390813483af169447c41c5835a127c00782bb0522042c0e2416582ca0cca0e2c6dd06420aaa096c1ad02ce0eec00082630e7a02742c78501001e07f40968880833b0bf400f417b8b4a0f6c16f401f803e1c220b2c5c90b12182a00fce3d003d04c61398000813f16941e9873c80030094000870880d31c8c17d4001803e0bf449e80011202242c0bd859702ca16d40988305095225640e483bb126e002404f894312ca045c6d1801b147e20140fa803f102201a20bdc90b04fe24f20b2c2c9047609ac099c1470941027e293813280573bfc253401f920225dc00f893d02da08a429a802b06a6059434f888f1542092c46e88e9035a09cc13489c1141205044d7809f017619fc46d868118ae124a0b2c53506a60594125825f16da157c2f14165835a21cc0b282ab06960a440c9416d8e2a06b40e28aa111ba286c62b819d12c905960a081f703f9015640681d6803f25dc02a802b003e092c49e871506a612ca00fc055005624f4485801f1dbe268c3c3401f8056015449e835304c22564485871509da1a7c2598aa1049a094c46e88e911ce06b40b38269141222340a087d3013e19fc33b8681065224944f9800f003e05944a1817b077212b200fc4cd02da0d5c00f417d877205fc0de40e987721b4202ac977062600ac49e890b00aa3b7c4d188e315421a24177405584c2015400581ad10e607dc074405584c206b40b38055001d03a60d6892503b2359c36e405581d20b540d681f703fa21cc0b388cf0b2205f40dd820f043e015404182950559000e4f58002854b0a9400141c59e2e000a002c0050389041e0838002866f14e400143338b8e000a197c95b0005082e105800284fb09f4001432b9222000a194c0050ee50c9e47e80028647160c00142cd859a000a18bc35d00050c4e78a8002861f285c001426f84de000a13dc27b00050c1e32d800285fb1e6c00142fb9092000a17bc36100050bd6002847c85e7190400142ef8fbe000a174c33900050b963d38002827b04f400142e38a9a000a16fc53d00050b7672a800285ab1f7400140b7816e000a167cf390005026e04d80028207040c00140898112000a164c66d000505160028144858b38ac001423b8476000a15dcbad00050ade002875e841b083400142b1919a000a151c97d00050a2e356800284f3290c001427591aa000a139ca33000509b6553800284d7263c00141ad835a000a134c9730005098e4c5800284c3260c001425d92f6000a12dc9930005096613a800284af272c00141f783ee000a12ac373000509461348002848b0fe40014241999e000a115cf31000508964fb800284433c640014217955a000a101c777000507f6788800283f73bcc00141f194e2000a0f7c6ff000507a6537800283ab38b400141d194ce000a0e4cda50005) (ReplayFast.packedGroup 6 0xcc022875902ee016c1e68451058a128202dc025000224dc01980450eb2015c1dd894306aa008c09f805d12c2242c497893d077a1dfc3fb87fd134625944e0831f1436225c20f84230e16241462786c70e420a1c142874b00b60e7c0b485c110fa21ec43f8769108a1e5412986a10a910176019875902ee08ec09985b4808b01140d78032808b00cc0228087121624dc385805c810f1c8c026c3d3007501160128045126e24f44b08ac9009a00042b8835316222d4c47786fd17950136000803307a600ec4b0893d126e242c0288087039201344a18b4511d6039a043c02d126e2b244b0873d0abe07a404b8431049613fc500814a80b319441d64051805a080c019404580660c3c022800112ca242c49b834901260382022c30f1df207ea019c977000201640228051045200cc1918087043a1d54046870b12c211bc2be869f1286259438d84e10e5e238c42e8605170a2e2c052408780a200cc0438264806701440198021000201641148605008a000e0168002814b00b4593400380a62e14001816680a30164022803300a202943aa896112160334060896509c215f4195801512861a7c6fd40c18e1602960288553010f00041958105128501460198045121625842be896116a224da019c087000202942378059018204f402c85950eaa14cc11d8033005a08ac24580510bde0fcc3a884a10d0207c2060c0590e2a04f42af872d11d2282429982dd01760192052c70b010e07ec2af832701762e344748a0900cb00941de405992ee0164022806512ca0294191896109c215dc19789430e360c8c4b0802d008e0a8c128868902f23b12052c93704e609bc4b08edd10ba0292032c97700b20194022805904e6258449b80d9005a09bc4c2834904960d4c1b689a3014b238c3d940658a62014c4af808880b30114052890d03f201644b38065008e0de404380bb12c615c45c4886310ba1e0444485f9127e285409440a580ca0164022802d008e0cac043890b12c225944a1871b1c161a2404b4065808a0164485893700bb0d24060896480b325dc38980a500b2144c02284710656242c49e896112861c6c06681f90aee226c5328a2d05da1a1446e88e9110e23bc18f87c90aa621c40d28c61094a01740328c3f0201029602c8087808e083202cc025000201142bb847100b224dc481890b127a25840fc8c9d077a0d4c08a8b11168e1bf427284e30ffe268c520880500321df44718113034a12bc0cf8101010e20a43db82c702e5026e5a688e914120d0a02cc70b064e02ec0228937169a23a450489d2806b1b1401a404581360114111897701d21c2c05287550e1618141118025170a0df40da8058814b1d54052837d07ea10a207ec0ed03660b32074c26f000218141118025025e00b4029815b0a2602cc496837d059e04140ef82af128625d41dc83ae808b044402240a797ba0002022c09b12ee242c02289370692009434f80e912c22d144d188e31542152c3858204808b24dc0748ac90002088c01280a7008a1b1c4a18bab0ef503a601985330b32142204dc09b03a6026c4bb893701d2009449e812d0ade086c0168053158a237447489c1141203f2097c053005a259452c812e81fb122407e89ae825f02cc1678984825b04ec15e896081fb02ec1258157179e0aba074c26f0135034e01682988137044404d80af92ee24dc6b6890a809b03a4167800102fe03a424f802d077202bc16c800f170601341568297048e3a1a057c17f093e00b41dc820113ea0d3c5718247076100d60bf83b902fa00d40dd4095877204b2022c3b9005a21cc1898045059607dc250817f015e0f9c04a40af800200b414b8ae3055a0604026800e8137026c4b04045862600b40698044813719744bb80af126e026c1a4803d01a2157c106824b0911038604d803d0f560346019850e815f00b418981d08003009400040578e721cec2c581c8807305bc44f403188f22dd2000c0010e11007e1e180d0800f17242c6860a8003007c0008901000e1d640bb80390062072409840318072256400f8901000e04fc0118031126e00044b080d9127a0d4c0ce87590a8a162c32289070e6e25944a1868909c2017c02b87f710b20db427d824b0862096a02bc31f026a066a025c4e101b23c9446287f70ffe046c18f89d9087605c201cc01f1202001c018819d004608a40b640318eb211440e489a6800f001c48081ad008e058c0a084b902ea0f2433f8683031a00c44a9890a8063001c480832b128606b40238141022200044b08a4f12ed001e49b89770e2a240449e800112c204bc025800712860674018889b13b606e2018c3530e2a00c434f82311522214446e88e90aa207344e0831f1436282420c82110b9618e41b682530ece02bc0a18dc103061f842064007835a24f449b83530e2a00044b08901003e065411480070d3e1cac47488e314121fbc42e81b9077203f4085855f0b3a128433b80e1124625942708b8911c22f0406d83290466093411f82f105d6015c19881b704ea00e2070c0e101da0b3c4f141b9835a24f41a9800112c2007c06c87d106da2594125852f037217f40e08224837306b45c182b304ba013c4ea40fd803e240411481ad0772042c07e80e101da0b3c148830b124903f611483b90216248c07e400787a20bdc003404b825e25dc38a890112ee007c0ca822902da)) (q (ReplayFast.packedGroup 6 0x250a01dc0010e2a3b7c3fb89a31382286c4718c05039e00ea019c00100062564334859900660522021c53514d616640ed40418a6a059201fc00b0a9500f63ac8645066500ee6a38d231da22e3a019c0010d8e1c5434f80331542130c46e86091436301a01cc6891149009e08e87108017000401c800b0e46013449b803712860d5403480270276000c4ac86690e16115c4b284ed08c6069c01d8885112222244328a0910762d8c4e983671c9e02ec06a824b0862051456182210946128201dc00106920d5426686690032202c46387ff01162b044e9836701aa030c12687690ede03c408f8c36803300043348463034e133441f88571a0a393c5b18019028a15d44c48c3703da010c3c2807b066a0ae43648ac1050e0c644644039804e000c4ac8937001625dc01c803d00761eca01ec03912ee000c4ac811912862d3c01dc8dd11c6239447389c71076217442a888d000215dc09d84cd0cd217b42f28c3703da032476e84631a0a393c2d9865900320514021869d0f0a0c4403d4039800225dc01d869f000625642668669080e0d2401c894304621c6c46e88e700662c24432888d0d921b0419e8001027622cc79485630ae6259451e8d3508c6047428f403b804a008201cc21b07d60ee448a80930849009e0018959126e002c203890b004e01a4043800903f200dc4a18001126e0d241a9890b00ca2d043fb8041007e270416340378e460eec1f58ee50e762e5c0e44027804a25dc49b800312b2242c266828f000224f40018959121619a40058027007225dc49b890b11ce1ffc6a28d2300ca1f4c4a681b0804f000449e800312b2242c334800b004e250c01b803987da032201bc9770e3624dc49e83531216202c40a88e70ffe313c6a28d231a9201943e98367109a32b43df82370071009e467800b017d008600088730626086c46786b707e6013c03582a912ea0bfa005c00b007624dc01380210002000c4ac803d008a26b4408899b0f821334363893d06a6014406c857106da18bc27f84f9163a2ffc129824d08661c0452381710ed226ac2dd87bb0d1e00dc0b982e7034501160008669117e23bc0224051800204ec0018959099a19a4363840700a2157c02988f511e6223442a85ed1b261bdc56085bb067a0822029c001000601442d384db1e7a086c1e989591c422594053894302161b7c10582d701da27d41a78b7d00ce07845d0405180020f4c00189590d8e1cf434481c91a2e22f450d80a7128605fc2ae85b10e9100f601084ed007a00041718393060e21cc1898103060212fc4ba80b7055201240384027804a00040018959001624dc485803b09da2b240138ac70cd21b1c028855f1e7a19dc387807900890146000893d0076000c4ac800b126e242c2768ac9004e2b1c1e985431c42259439e86890392345c45e84cf0246250a013c0010006256426686690d8e13b420382e30abe00f40fc841110e22f343d888850082270450d83490226009a01ec2e300063cf44398313062e00bc081403b8002000c4bb89590e2a1b1c33484cd0e8200cc01d80010e2a297c17c403b815e002a013cf750681002e012800b007a24dc00080030d8e25644b0893d0cd23884266805106a625940eb802712861c840538a2311ee23cc350868f101e2154071833d0ded009e02980e503260b3c01d80271df100ee1dd852b0e7a066401d8509069e013c09c824280a70eec29588bb0bfa28e477c8e7f01050146000830702f60e4c2d088730626040c0ea830100e225d405b404580021b1c2668d170dee2b04350833d19ad00f60058003007a24dc485895912c224f40fc8045000219a426686c706a607e406589af14822d043fb87ff0ffa044c0208a1b111a215418d898911fe2b040a640458002000c4ac8e2112ca0b8c43983130abe3be457a878b062e22144a18501099d00f6000800b0006101c1e9890b126e25644b0893d0cd213340bd809f06a6002434481c911fe22f446489c114362824053836f1286094c0bf805880172584000800b12ee1c5452f403b8a5617ac284820103fa04ac041400b8002002c3a082f900760ee44a1810512ed00ee17c821b14d626642148b83069e05640ee8049037606dc2d18072801b118c17a400b926e003400087410d8e000c4bb8959127a1c5426686690066233c00540338d3e31da005c00106a6000c4ac8669099a1c543638033128602ac0538c77001615cc47b880d101e312c43c4033862621cc01982cb085600f41b2809900d60a2a019c313017a02540d487ce801b25dc48580cb0135002e4008a891a91000e01980450fd601140108001008a002c114860500ba00cc00180228017011401987eb008a008400089370076016c4b080330e4624f41a98045005a014c062870b12ca053c1258d831b760abc5c1834707e60a5c109800d0016025c08489a50a461d4201dc00100a224dc363893d00b625841a98045027600cc203802d00a602344b285b709c223641e9803b0436248422383311706070c052894301ce1c8447b88ef11ea23cc5ec87f1101a203c44688550c9619546e08419185e1bc415c8c4b0ac2179a052c001008a014c016803307a6086c490844701270d3c4fa408d80020114029802d0d8e016c4b085130a622614097824b059e086c5368213024e03641a380d302ba037c0aa8975016a1dc202dc273008b) (ReplayFast.packedGroup 6 0x250c1a58015000624040068535122e0cdc10b81910942003c74185f307fa062a00cc003002a000449b8353129e25dc480800d0a6a245c16e81eb12b2268c45480190e1619a41b3823512c90066001893706a6253c4bb81eb0052268c06a80c3056e0d9a00bc75302ee005400685970ea60ccc02085c9044e0ac2006c015004200540008003129e005c0ff801d067613b41398959082619a4266881f1042208c41d8855111a1bdc5b8822f0d821a842b2884710560034013401786920054000801709da3ba453580d112b225dc0eb896508c6007449b8019000626044a7401980360d4c40d881d10ca266c00c8366803b000c00b8977129e05ec49b834900020d4c0ff8c351c962074142899b06ce26bc00e80c3056d005e00b803580420052019c0bb14d60d24014c95d135d005e0018015129e24dc276834904e62564013800108c619a41d084cd06a634dc2ab802911ba23a44718865138e2094504883b1dc20da44d88d050f223e4400b82710ec500a600084cd0cd2348c6a28d25108e102c415881f10760bd2006c001099a0032013c0031202032200cc019135d008e014801b82a2002a00ccf911fbd005600180808017000c4a740099202000e01280010012000c00d800b04ca005411481d312b224f4197801912860d6c38d86690d3e1c2c4b28463034e008c4b0857d09c21cbc76288dd16b610cc18f84d101c5008e004800b004303dc12b4015927a00540194019801600243f58976802b0004004800b04ca04ec00d800303a62564197857712861c6c01a896508c6009c266869f0f6619a451588e311ca239c0d385b31076215444687570031002e49e80330006242c005801b00461d5400480470656005401089430d3e1c6c01a8965022e382c4b08379006e0fcc20a84170e9e021401d828105120aa428180a10c1900ee1ad81e3071500de004804706f209dc07f80eb00361d5401b87510b9217445c1842d15e617d41698337094100de0008009008e0fdc13e828d15e6269421682a1012d00d600d870a8047008c019c009035e25da011c00b00120cac4a180031216256462f88df12c21a7c1fd40218eaa2c4c50383f2803700240d789770002002c38a800900060cac4a18959127a0d6c053866911ee23bc479880f139a215420c889b1da225841fd869f057e0a7c071400b82220026012801b001224dc0018959001624f401080230066258406c803512ca00e44bb8037128600042318669034e00c627080d906a63c945a987f70ad215ec4328a3b006100e600084e108c61a7c2be868d00be2c3c65988670e2e1c641ac8b74806b002438540338002000c11487550e1614d415280f302be02cc3b28636804700843aa806912ee008c4b080d90afa1c2c4b28b8910ba238c168889b1285008e38582290eaa03cc43982a68043000449e835304521d540018959004625dc33480210d3e00cc4b0870b12ca118c27082a50a96250c38d81a7006a2c3c2b385790eda21fc018886f10ce21ac504880d135a1fc442788550f8613ec1258b2502361e3c0b5838b05020a1c32982a9147a0cc459540318062336a01ac00109c2118c09d80bb01b6031c0ab810d16ea1c1c433886b0c36273441e8b5d0e5e1e1427a8a60806708a400180428037009449b890b003624f400481528037000449b893d1216002400189590036258437180c880370004005802312ee24dc004803f128624f400189590cd2242c276870b01ae259423180330d3e069c462800108c61c6c067801b0f5a20dc46e872f047a21bc4068091058d00ce3aa824e803700044e08865116e313c28e851f050a139c2e18cad1105002601280010016000c4ac8009045224f449b801b006a00cc4bb875902ee1b1c14e89430e4200e44b080d9007600f426e86370b621d2c47780450c2226b428b8964808b1d6414e81770452191425085cf151610141968325041500f61a7803d01f100ee00087210a5e259409285bd007500f603f807d080900ee27080d906a62d4c2bd804a80731d640bb8229000614d401e859701e61374308403380021c540194035803624f409f89770e2a0d4c01c89610afa03643e88b8d12ca23742978a1b006a029c4a1403980020c4c439813f12ee1c543638535006a250c3bd88f711de203440789cd0832348c5508f0f1da20ad434482450bc60c0c11981ef058601c41438075016100d6000831310e608a41e886b706ca2f2c02780b111ee0154154401b8002008c4bb8715003600ce68a8df28037000401189770e2a24f446788730626023c4a18bcb11ee23bc40789cd083200e45504009804a242c49b800312b2002c203893d003625dc09f80230eb2002402b83bb1286000439086690d8e0d4c4e9877f118a1fdc3ff89a30226043c18f8a1b107e108c1cf82110e9605a42e08b8f10fa131c1c48768803724f44858937001600cc0f382230196006c01d40338002000c4ac800b0d8e24dc49e8353121600cc4b28463022e334469487f711ba3b7c6f988cf006a0edc4b0403589da166407d89431a461152019c001001624f448589370006144c01d8033159201144a183b9009a21cc1898035026e0b842c682f6809b37cc4748a09077900d61dc800b006a16742c686ba808b2eac0534035919e0c4c4398197006a0bdc184806f0d7500ce289803b0006099c29380330c0e))) (q (q (ReplayFast.packedGroup 5 0x3c01889650032250c4c0881b103a208c4e0831f13362234482838500e601dc024804b01ea018c4d0806504590066005803112ca24f449b800f005a0d4c19d8095000a027400c855f0e6607a404b8431049602ac50089b08033002c49b893d06a6003c19d8095000a0f1c018807b0e7a0724056817f003a02ec57289ae802b002c49b893d06a6003c4c0881b103a208c4e0831f13362234482838500e601dc024804b13421d8c03187a505b6019400d81cf039617a41cf80dd09921c9449c401380120f1c39e81c902fe0062007c009000a24dc49e8353001e01ac064400f80120c4c18383db05be3cf42d38317002a07dc016802f00820c24021801300c21c2c0424005801624f449b89770056027c0028943001e026440e8980801f028c16583c3003e16342ce84a10f7209ec010800e805724f40058977005600f449b809f008a00ec4ac8029099a00c40378965006634dc02d808e8057002c45788a7104a2734015403d801624dc1a98099015e20744748ee1193e3bfc504809b0edd00ee004802d12ee0c4c01d8943059602c405980b48077011449b87610506120c46e803b138221d401e8049056d00c6004870a802f00c400b40398072005a00ac0fd0029007e00f8014801b003470740b5801a0612059c0b9002902c60768014815f2b1400b40ab95e2005a054c8d70029001600280168007000c1ef40a781de0052052c00d0b5d028e47680148143000c1ee409f8472005a04dc913002d02660d08016812b330400b40019c9e0002049c2c100290226044801481230e84000408f8d2a005a03bc077002d00be006802e811b028c00a408b85460052043cf25002d0216006853a8107085400a40818c0a005203dc46f000101e636d800080eb196400040739d42005a038c1ab002d01be421801680db3d6c00a406b96aa005a034ce9f002d019e00b8e4d000101965ea801680c3362400a405f98e6005a02ec00307fd016e00b8b25000101660b0801480ab15b400b40538ae2005a028c561002d013e2728016809b138400b404b850e0002024c285000101162b780168087012400a4041801a116a01fc00306a100f606380168077036c00b403789fe005a01ac4fd002d00ce2318000805319a4000401b80360482013c0d9002d00861e1806d0516128200ec015037606fc10c84df038e01ca00cc5d30ab9005e4b0800d801a00d400c400d8006240400680168033000c00a894f126e25dc01980250006000400a894f12ee24dc0068535127a006419d869f04e6256433483a1003a02a44ff89170abe07ac0148a31134603540308f6c803b000c00a800d129e25dc49e8019159e) (ReplayFast.packedGroup 4 0x1c02981ff00e2103c4ac881d008e00b44d6814104ae10c405d8036800f00040538256800b008c000c02500120014000875300ae05dc00780110142028c2cf87370392051c2e480070c1a020426e807f00ba01e43a8401180120324004801112b200a449b893d000a00043a9809d010e1fdc4e3803300ea005a008c009126e24f400280010ea6027404387ff13b2009c02b80110abe1cd40f48431006a01340644011801202043a9873703921724305855d04f2024c0c387d5059e0802007c009000a00043a98177126e24f41a98107060e0b9401380870e6e250c3fb87ff0abe13dc4e0831f13b219dc482804900960c5c1018431005a00d402086fd009e00445084001801624f449b800f003225640098943002a2604019881b103a207c43289c7133620ec5b1807300b60002009c00b127a24dc00c895900520244266800f06760d4c0098965009a00cc2ab801b00de3f4c1cc82070b661dbc033809a8037002c00c8959002625940198937127a0d4c007833b012a00141e380290abe014402a873d0d122dc445e88c9138e209403a85ac8027002c49e893700322564014809106a6003c19d8095000a144c009855f1e7a01bc7e9867703e6081c16d87950ede1ea404d801b0fee1ffc4e089d9167e017c02480688033002c49b893d06a6)) (q (ReplayFast.packedGroup 2 0x3412b401180020014004800b0ea6022c01680590112094418e803f03921724046400f800200140058009000e24f4120825712ee02ec007895900720322007c001000a002400580470116095c036820101260904003802d011202041748251007e19fc05484d9093e173405286088017002c00280010676) (q (ReplayFast.packedGroup 1 0x22c0ba800f00061d4c0bb8011001a072439a85c90aba062403e8083031d00360028001001600240ba8007001e000c008875302ee011c39b84f70442) (ReplayFast.packedGroup 0 0x2500020014004800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h31 h44 h56 h58 h59 h60 h64 h84 h92 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,Z775,Z1603,Z2477⟩,⟨⟨(R u71 Z330 71),Z3756,(R u71 Z330 71),(R u71 Z330 71)⟩,Z917,Z1858,(R u101 Z2729 101)⟩,⟨⟨Z487,Z3948,Z487,Z487⟩,Z1124,Z2154,(R u57 Z2926 57)⟩,⟨Z637,Z1355,Z2350,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R u1 Z45 1),(R u1 Z45 1)⟩,Z799,Z1648,Z2548⟩,⟨⟨(R u71 Z367 71),Z3782,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1003 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2769 56)⟩,⟨⟨(R Z515 u3 3),Z4005,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1165 71),(R Z2196 u59 59),(R u57 Z3118 57)⟩,⟨(R Z676 u30 30),(R (R Z1471 u30 30) u31 31),Z2372,Z3412⟩⟩,⟨⟨⟨Z159,Z3660,Z159,Z159⟩,Z833,Z1732,(R Z2590 u113 113)⟩,⟨⟨Z444,Z3828,Z444,Z444⟩,(R Z1044 u5 5),(R u101 Z1941 101),(R u56 Z2807 56)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4050,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1203 u20 20),(R Z2274 u124 124),Z3211⟩,⟨Z704,Z1533,(R Z2404 u39 39),Z3452⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3713,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u84 Z892 84),Z1765,(R Z2643 u113 113)⟩,⟨⟨Z467,Z3875,Z467,Z467⟩,Z1076,(R u57 Z2067 57),(R u56 Z2862 56)⟩,⟨⟨(R Z598 u92 92),(R (R Z4137 u60 60) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1253 57),Z2330,Z3318⟩,⟨(R u71 Z749 71),Z1551,Z2437,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,Z779,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2483⟩,⟨⟨(R u7 Z339 7),Z3760,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z938 u3 3) u20 20),Z1864,Z2753⟩,⟨⟨Z491,Z3955,Z491,Z491⟩,Z1128,(R (R Z2164 u105 105) u122 122),(R u123 (R u121 Z3036 121) 123)⟩,⟨(R Z646 u69 69),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2356,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,Z803,(R Z1655 u92 92),(R Z2562 u58 58)⟩,⟨⟨Z387,Z3787,Z387,Z387⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1910 37),Z2773⟩,⟨⟨Z525,(R (R Z4014 u60 60) u124 124),Z525,Z525⟩,(R u71 Z1172 71),Z2251,(R (R Z3179 u58 58) u64 64)⟩,⟨Z680,Z1487,Z2376,Z3427⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3666,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z859 u89 89) u113 113),Z1750,Z2594⟩,⟨⟨Z451,Z3832,Z451,Z451⟩,Z1051,(R u56 Z2025 56),(R u56 Z2813 56)⟩,⟨⟨Z574,Z4072,Z574,Z574⟩,(R u84 Z1219 84),(R u37 Z2281 37),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨(R u7 Z714 7),Z1537,Z2411,Z3458⟩⟩,⟨⟨⟨Z285,Z3719,Z285,Z285⟩,Z899,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u56 Z2653 56)⟩,⟨⟨Z473,Z3879,Z473,Z473⟩,(R Z1097 u30 30),(R u57 Z2080 57),(R u56 Z2869 56)⟩,⟨⟨Z609,Z4147,Z609,Z609⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2336,Z3322⟩,⟨Z759,Z1582,(R Z2459 u64 64),Z3528⟩⟩⟩,⟨⟨⟨⟨Z35,Z3591,Z35,Z35⟩,Z788,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2487⟩,⟨⟨(R u7 Z343 7),Z3764,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z947 84),Z1868,Z2758⟩,⟨⟨Z497,Z3964,Z497,Z497⟩,(R u7 Z1139 7),(R Z2169 u122 122),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z652,(R u123 Z1386 123),Z2362,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R u65 Z69 65),(R u65 Z69 65)⟩,Z809,Z1712,(R Z2566 u58 58)⟩,⟨⟨Z410,Z3801,Z410,Z410⟩,(R (R u84 Z1021 84) u92 92),Z1931,Z2796⟩,⟨⟨Z538,Z4026,Z538,Z538⟩,Z1182,Z2258,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z694,(R (R Z1498 u89 89) u125 125),Z2382,Z3434⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3691,(R u84 Z186 84),(R u84 Z186 84)⟩,Z873,Z1754,Z2606⟩,⟨⟨Z455,Z3840,Z455,Z455⟩,Z1060,(R u56 Z2030 56),(R Z2832 u39 39)⟩,⟨⟨Z581,Z4105,Z581,Z581⟩,(R Z1232 u120 120),(R u37 Z2291 37),(R Z3261 u125 125)⟩,⟨(R Z728 u31 31),Z1541,Z2418,Z3469⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3733,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z904 84),Z1818,(R u84 Z2683 84)⟩,⟨⟨Z479,Z3883,Z479,Z479⟩,(R Z1101 u30 30),Z2124,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z623 u5 5),Z4156,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1331,Z2342,Z3326⟩,⟨Z765,Z1586,Z2465,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,Z795,Z1636,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z362 71),Z3775,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z997 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2765 56)⟩,⟨⟨Z505,Z3999,Z505,Z505⟩,(R Z1151 u31 31),(R (R Z2191 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨Z665,Z1467,Z2368,Z3394⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,(R u1 Z821 1),Z1726,Z2583⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3820,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1025,(R u101 Z1937 101),(R Z2800 u120 120)⟩,⟨⟨(R Z545 u67 67),Z4032,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1196,Z2267,(R (R Z3206 u122 122) u125 125)⟩,⟨Z700,Z1529,Z2389,Z3443⟩⟩,⟨⟨⟨Z259,Z3707,Z259,Z259⟩,Z884,(R Z1759 u97 97),(R Z2615 u59 59)⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,(R Z1072 u69 69),Z2055,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z594,(R (R Z4111 u60 60) u124 124),Z594,Z594⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3306⟩,⟨(R u71 Z740 71),Z1545,(R Z2432 u103 103),Z3500⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3750,(R u7 Z314 7),(R u7 Z314 7)⟩,Z908,(R Z1840 u44 44),(R u37 Z2703 37)⟩,⟨⟨Z483,Z3939,Z483,Z483⟩,Z1117,(R (R Z2140 u44 44) u58 58),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z629,(R (R Z4166 u60 60) u124 124),Z629,Z629⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2346,Z3333⟩,⟨Z771,Z1591,Z2471,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,Z776,Z1604,Z2480⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3757,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z928,Z1859,(R u101 Z2736 101)⟩,⟨⟨Z488,Z3951,Z488,Z488⟩,Z1125,Z2156,(R u57 Z2927 57)⟩,⟨Z638,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2351,Z3341⟩⟩,⟨⟨⟨Z61,Z3618,Z61,Z61⟩,Z800,Z1652,Z2551⟩,⟨⟨(R u71 Z368 71),Z3783,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1006 84),Z1905,Z2770⟩,⟨⟨Z520,Z4008,Z520,Z520⟩,(R u71 Z1167 71),Z2203,(R u57 Z3123 57)⟩,⟨(R Z677 u30 30),(R Z1472 u30 30),Z2373,Z3413⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3661,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u65 Z840 65),(R Z1734 u33 33),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z446,Z3829,Z446,Z446⟩,(R Z1046 u5 5),Z2011,(R u56 Z2808 56)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4062 u60 60) u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u84 Z1209 84),(R Z2275 u124 124),(R (R Z3232 u59 59) u64 64)⟩,⟨Z705,Z1534,(R Z2406 u39 39),Z3454⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3715,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z894 84),Z1773,Z2647⟩,⟨⟨Z469,Z3876,Z469,Z469⟩,Z1077,(R u57 Z2070 57),(R u56 Z2863 56)⟩,⟨⟨Z599,Z4138,Z599,Z599⟩,Z1288,Z2332,Z3319⟩,⟨(R u71 Z751 71),Z1552,Z2439,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,Z780,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2484⟩,⟨⟨(R u7 Z340 7),Z3761,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z940 u3 3) u20 20),Z1865,(R u56 Z2754 56)⟩,⟨⟨Z492,(R (R Z3957 u60 60) u124 124),Z492,Z492⟩,Z1129,(R (R Z2166 u105 105) u122 122),(R u123 (R u121 Z3037 121) 123)⟩,⟨(R Z647 u69 69),(R (R Z1367 u31 31) u59 59),Z2358,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,Z804,Z1656,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z389 1),Z3789,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1912 37),Z2784⟩,⟨⟨Z526,Z4019,Z526,Z526⟩,(R u71 Z1174 71),Z2253,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z681,(R (R Z1495 u89 89) u125 125),Z2377,Z3428⟩⟩,⟨⟨⟨Z182,Z3668,Z182,Z182⟩,Z864,Z1751,Z2597⟩,⟨⟨Z452,Z3833,Z452,Z452⟩,Z1054,Z2026,(R u56 Z2815 56)⟩,⟨⟨Z576,Z4073,Z576,Z576⟩,(R u84 Z1220 84),(R u37 Z2285 37),(R (R Z3237 u31 31) u59 59)⟩,⟨(R u7 Z716 7),Z1538,Z2412,Z3460⟩⟩,⟨⟨⟨Z287,Z3721,Z287,Z287⟩,(R u84 Z901 84),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u56 Z2659 56)⟩,⟨⟨Z476,Z3880,Z476,Z476⟩,(R Z1098 u30 30),(R Z2086 u33 33),(R u56 Z2875 56)⟩,⟨⟨Z611,(R (R Z4150 u60 60) u124 124),Z611,Z611⟩,(R (R Z1312 u28 28) u58 58),Z2339,Z3323⟩,⟨Z761,Z1583,(R (R Z2460 u44 44) u64 64),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3593,(R u1 Z36 1),(R u1 Z36 1)⟩,Z790,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z344 7),Z3769,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z948 84),Z1869,Z2760⟩,⟨⟨Z499,Z3965,Z499,Z499⟩,(R u7 Z1141 7),Z2170,(R u123 (R u121 Z3041 121) 123)⟩,⟨Z653,(R u123 Z1387 123),Z2365,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R u65 Z70 65),(R u65 Z70 65)⟩,Z811,Z1723,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z415 65),Z3803,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1932 101),Z2797⟩,⟨⟨(R Z540 u67 67),Z4027,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1184,Z2260,Z3198⟩,⟨Z696,(R (R Z1499 u89 89) u125 125),Z2383,Z3437⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3696,(R u84 Z187 84),(R u84 Z187 84)⟩,Z881,Z1755,Z2607⟩,⟨⟨Z456,Z3841,Z456,Z456⟩,Z1062,(R u56 Z2031 56),Z2845⟩,⟨⟨Z583,Z4107,Z583,Z583⟩,(R u57 Z1239 57),(R u37 Z2294 37),Z3293⟩,⟨(R u71 Z733 71),Z1542,Z2420,Z3479⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3742,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z905 84),Z1822,(R u84 Z2689 84)⟩,⟨⟨Z480,Z3884,Z480,Z480⟩,(R Z1102 u30 30),Z2126,(R u56 Z2882 56)⟩,⟨⟨(R Z625 u5 5),(R (R Z4159 u60 60) u124 124),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1335 u89 89) u92 92),Z2343,Z3327⟩,⟨Z768,Z1588,Z2467,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,Z796,Z1641,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z363 71),Z3776,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z999 84),(R u101 Z1891 101),(R u56 Z2766 56)⟩,⟨⟨Z509,Z4000,Z509,Z509⟩,(R u71 Z1158 71),(R (R Z2193 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨(R Z673 u30 30),(R (R Z1468 u30 30) u31 31),Z2369,Z3395⟩⟩,⟨⟨⟨Z152,Z3654,Z152,Z152⟩,(R u1 Z823 1),Z1727,Z2586⟩,⟨⟨Z440,Z3823,Z440,Z440⟩,Z1028,(R u101 Z1938 101),(R Z2802 u120 120)⟩,⟨⟨Z546,Z4034,Z546,Z546⟩,(R u56 Z1197 56),(R Z2270 u124 124),(R (R Z3207 u122 122) u125 125)⟩,⟨Z701,Z1530,Z2392,Z3445⟩⟩,⟨⟨⟨Z261,Z3708,Z261,Z261⟩,(R Z885 u20 20),(R Z1760 u97 97),(R Z2616 u59 59)⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,(R Z1073 u69 69),(R (R Z2058 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R Z595 u92 92),Z4112,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1248 57),(R u101 Z2311 101),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u71 Z742 71),Z1546,(R Z2433 u103 103),Z3501⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3752,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z909,(R Z1842 u44 44),(R u37 Z2710 37)⟩,⟨⟨Z484,Z3941,Z484,Z484⟩,Z1118,(R (R Z2141 u44 44) u58 58),(R u57 Z2923 57)⟩,⟨Z631,(R (R Z1339 u89 89) u122 122),Z2347,Z3335⟩,⟨Z772,Z1594,Z2473,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,Z777,Z1605,Z2481⟩,⟨⟨Z334,Z3758,Z334,Z334⟩,Z932,Z1860,(R u101 Z2742 101)⟩,⟨⟨Z489,Z3953,Z489,Z489⟩,Z1126,Z2158,(R u57 Z2928 57)⟩,⟨Z641,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2352,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,Z801,(R Z1653 u92 92),Z2557⟩,⟨⟨(R u71 Z370 71),Z3784,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1008 84),(R u37 Z1906 37),Z2771⟩,⟨⟨Z522,Z4010,Z522,Z522⟩,(R u71 Z1169 71),(R Z2218 u105 105),(R u57 Z3124 57)⟩,⟨(R Z678 u30 30),(R Z1473 u31 31),Z2374,Z3424⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3663,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u65 Z843 65),(R Z1735 u33 33),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z447,Z3830,Z447,Z447⟩,(R Z1049 u5 5),Z2022,(R u56 Z2810 56)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4067,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1210,Z2276,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨(R u7 Z707 7),Z1535,(R Z2408 u39 39),Z3455⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3716,(R Z270 u5 5),(R Z270 u5 5)⟩,Z895,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u56 Z2648 56)⟩,⟨⟨Z470,Z3877,Z470,Z470⟩,Z1080,(R u57 Z2074 57),(R u56 Z2865 56)⟩,⟨⟨Z602,(R (R Z4144 u60 60) u124 124),Z602,Z602⟩,(R (R Z1309 u28 28) u30 30),Z2333,Z3320⟩,⟨Z754,Z1580,(R (R Z2456 u44 44) u64 64),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,Z785,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2485⟩,⟨⟨(R u7 Z341 7),Z3762,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z944 84),Z1866,(R u56 Z2755 56)⟩,⟨⟨Z493,Z3958,Z493,Z493⟩,(R u7 Z1132 7),(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R Z649 u69 69),Z1384,Z2359,Z3380⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,Z806,(R Z1657 u92 92),Z2564⟩,⟨⟨(R u1 Z392 1),Z3791,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1019 84),(R u37 Z1913 37),Z2786⟩,⟨⟨Z529,Z4022,Z529,Z529⟩,(R u71 Z1175 71),Z2254,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z682,(R (R Z1496 u89 89) u125 125),Z2379,Z3432⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3670,(R u84 Z183 84),(R u84 Z183 84)⟩,Z869,Z1752,Z2598⟩,⟨⟨Z453,Z3835,Z453,Z453⟩,Z1056,(R u56 Z2028 56),Z2817⟩,⟨⟨Z577,Z4074,Z577,Z577⟩,Z1222,(R u37 Z2287 37),(R u123 Z3244 123)⟩,⟨(R u7 Z720 7),Z1539,Z2414,Z3463⟩⟩,⟨⟨⟨Z290,Z3722,Z290,Z290⟩,(R u84 Z902 84),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2676⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,Z1099,Z2117,(R u56 Z2878 56)⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,(R (R Z1313 u30 30) u58 58),Z2340,Z3324⟩,⟨Z762,Z1584,(R (R Z2461 u44 44) u64 64),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,Z791,Z1634,(R u57 Z2493 57)⟩,⟨⟨Z360,Z3773,Z360,Z360⟩,(R u84 Z950 84),(R u37 Z1876 37),Z2762⟩,⟨⟨Z500,Z3973,Z500,Z500⟩,(R u7 Z1145 7),Z2183,(R u57 Z3106 57)⟩,⟨Z656,(R (R Z1388 u89 89) u92 92),Z2366,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z814 1),Z1724,Z2579⟩,⟨⟨(R u65 Z418 65),Z3805,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1023,(R u101 Z1933 101),Z2798⟩,⟨⟨(R Z541 u67 67),Z4028,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u56 Z1186 56),Z2262,Z3204⟩,⟨Z697,Z1527,Z2385,Z3439⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3703,(R Z189 u67 67),(R Z189 u67 67)⟩,Z882,Z1756,Z2610⟩,⟨⟨Z457,Z3854,Z457,Z457⟩,Z1064,(R Z2033 u39 39),Z2847⟩,⟨⟨Z587,Z4108,Z587,Z587⟩,(R u57 Z1242 57),(R u37 Z2296 37),Z3294⟩,⟨(R u71 Z736 71),Z1543,Z2421,Z3488⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3743,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z906 84),Z1825,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z481,Z3885,Z481,Z481⟩,Z1106,Z2135,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z626,Z4160,Z626,Z626⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2344,Z3328⟩,⟨Z769,Z1589,Z2468,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,Z797,Z1642,(R Z2511 u33 33)⟩,⟨⟨(R u71 Z365 71),Z3778,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1000 84),(R u101 Z1892 101),(R u56 Z2767 56)⟩,⟨⟨Z512,Z4001,Z512,Z512⟩,(R u71 Z1161 71),(R (R Z2194 u44 44) u59 59),(R u57 Z3116 57)⟩,⟨Z674,(R (R Z1469 u30 30) u31 31),Z2370,Z3401⟩⟩,⟨⟨⟨Z154,Z3656,Z154,Z154⟩,(R u1 Z827 1),Z1728,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z441,Z3826,Z441,Z441⟩,Z1030,(R u101 Z1939 101),(R Z2803 u120 120)⟩,⟨⟨Z547,(R (R Z4047 u60 60) u124 124),Z547,Z547⟩,(R u56 Z1198 56),(R Z2272 u124 124),(R (R Z3209 u122 122) u125 125)⟩,⟨Z702,Z1531,Z2394,Z3446⟩⟩,⟨⟨⟨Z264,Z3710,Z264,Z264⟩,(R Z887 u20 20),(R Z1761 u97 97),(R Z2618 u59 59)⟩,⟨⟨Z461,Z3873,Z461,Z461⟩,(R Z1074 u69 69),(R (R Z2060 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R Z596 u92 92),Z4133,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1250 57),(R (R Z2325 u105 105) u125 125),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u71 Z745 71),Z1547,(R Z2434 u103 103),Z3503⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3753,(R u71 Z320 71),(R u71 Z320 71)⟩,Z910,(R Z1843 u44 44),(R u37 Z2716 37)⟩,⟨⟨Z485,Z3942,Z485,Z485⟩,Z1121,(R Z2142 u58 58),(R u57 Z2924 57)⟩,⟨Z632,(R (R Z1340 u92 92) u122 122),Z2348,Z3337⟩,⟨Z773,Z1595,Z2474,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3575,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z778,Z1606,Z2482⟩,⟨⟨(R u7 Z335 7),Z3759,(R u7 Z335 7),(R u7 Z335 7)⟩,Z935,Z1861,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z490,Z3954,Z490,Z490⟩,Z1127,Z2161,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z644,(R (R Z1365 u28 28) u59 59),Z2353,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,Z802,(R Z1654 u92 92),Z2560⟩,⟨⟨Z386,Z3786,Z386,Z386⟩,(R u84 Z1015 84),(R u37 Z1907 37),Z2772⟩,⟨⟨Z523,Z4011,Z523,Z523⟩,(R u71 Z1171 71),Z2250,Z3158⟩,⟨Z679,Z1475,Z2375,Z3425⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3665,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u65 Z849 65),(R Z1737 u33 33),(R Z2593 u122 122)⟩,⟨⟨Z450,Z3831,Z450,Z450⟩,Z1050,(R u56 Z2023 56),(R u56 Z2811 56)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4070,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u84 Z1213 84),(R u37 Z2278 37),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨(R u7 Z710 7),Z1536,Z2409,Z3456⟩⟩,⟨⟨⟨Z284,Z3718,Z284,Z284⟩,Z897,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2650⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,Z1082,(R u57 Z2076 57),(R u56 Z2866 56)⟩,⟨⟨Z605,Z4145,Z605,Z605⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2335,Z3321⟩,⟨Z758,Z1581,(R (R Z2458 u44 44) u64 64),Z3527⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3589,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z787,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2486⟩,⟨⟨(R u7 Z342 7),Z3763,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z945 84),Z1867,(R u56 Z2757 56)⟩,⟨⟨Z496,Z3961,Z496,Z496⟩,(R u7 Z1135 7),(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3039 121) 123)⟩,⟨(R Z651 u69 69),(R u123 Z1385 123),Z2361,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R u65 Z68 65),(R u65 Z68 65)⟩,Z808,(R Z1658 u92 92),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z398 1),Z3792,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1915 37),Z2788⟩,⟨⟨Z531,Z4025,Z531,Z531⟩,Z1177,Z2256,(R (R Z3183 u30 30) u58 58)⟩,⟨Z685,(R Z1497 u125 125),Z2380,Z3433⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3674,(R u84 Z184 84),(R u84 Z184 84)⟩,Z871,Z1753,Z2601⟩,⟨⟨Z454,Z3837,Z454,Z454⟩,Z1058,Z2029,Z2824⟩,⟨⟨Z579,(R (R Z4076 u60 60) u124 124),Z579,Z579⟩,(R u84 Z1225 84),(R u37 Z2290 37),(R u123 Z3256 123)⟩,⟨(R u7 Z723 7),Z1540,Z2415,Z3467⟩⟩,⟨⟨⟨Z293,Z3724,Z293,Z293⟩,(R u84 Z903 84),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u84 Z2677 84)⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,(R Z1100 u30 30),Z2122,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z621 u5 5),(R (R Z4155 u60 60) u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2341,Z3325⟩,⟨Z764,Z1585,Z2463,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,Z794,Z1635,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z361 71),Z3774,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z969 u67 67),(R u37 Z1885 37),(R u56 Z2764 56)⟩,⟨⟨Z503,(R (R Z3977 u60 60) u124 124),Z503,Z503⟩,(R u7 Z1148 7),Z2188,(R u57 Z3110 57)⟩,⟨Z659,Z1447,Z2367,Z3390⟩⟩,⟨⟨⟨Z87,Z3652,Z87,Z87⟩,(R u1 Z817 1),Z1725,Z2580⟩,⟨⟨(R u65 Z424 65),Z3809,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1024,(R u101 Z1936 101),Z2799⟩,⟨⟨(R Z544 u67 67),(R (R Z4031 u60 60) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,(R u56 Z1191 56),Z2264,(R (R Z3205 u122 122) u125 125)⟩,⟨Z699,Z1528,Z2388,Z3441⟩⟩,⟨⟨⟨Z247,Z3706,Z247,Z247⟩,Z883,Z1758,Z2613⟩,⟨⟨Z458,Z3861,Z458,Z458⟩,Z1067,Z2048,Z2850⟩,⟨⟨(R Z593 u92 92),Z4109,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1244 57),Z2299,Z3300⟩,⟨(R u71 Z739 71),Z1544,(R Z2430 u103 103),Z3495⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3746,(R u7 Z305 7),(R u7 Z305 7)⟩,Z907,(R Z1839 u44 44),Z2700⟩,⟨⟨Z482,Z3886,Z482,Z482⟩,Z1112,(R (R Z2138 u44 44) u58 58),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z628,(R (R Z4165 u60 60) u124 124),Z628,Z628⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2345,Z3331⟩,⟨Z770,Z1590,Z2470,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,Z798,Z1646,Z2541⟩,⟨⟨(R u71 Z366 71),Z3780,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1002 84),(R u101 Z1901 101),(R u56 Z2768 56)⟩,⟨⟨(R Z514 u3 3),Z4002,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1163 71),(R (R Z2195 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨(R Z675 u30 30),(R (R Z1470 u30 30) u31 31),Z2371,Z3403⟩⟩,⟨⟨⟨Z156,Z3658,Z156,Z156⟩,(R u1 Z830 1),Z1729,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z443,Z3827,Z443,Z443⟩,Z1032,(R u101 Z1940 101),Z2806⟩,⟨⟨(R Z567 u28 28),Z4048,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u56 Z1202 56),(R Z2273 u124 124),(R Z3210 u122 122)⟩,⟨Z703,Z1532,Z2401,Z3449⟩⟩,⟨⟨⟨Z267,Z3712,Z267,Z267⟩,(R u84 Z891 84),(R Z1763 u97 97),(R Z2619 u59 59)⟩,⟨⟨Z462,Z3874,Z462,Z462⟩,(R Z1075 u69 69),(R (R Z2061 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R Z597 u92 92),Z4134,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1251 57),Z2329,Z3317⟩,⟨(R u71 Z748 71),Z1550,Z2435,Z3505⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3754,(R u71 Z321 71),(R u71 Z321 71)⟩,Z915,(R Z1844 u44 44),Z2722⟩,⟨⟨Z486,Z3945,Z486,Z486⟩,Z1123,(R (R Z2143 u44 44) u58 58),(R u57 Z2925 57)⟩,⟨Z635,Z1341,Z2349,Z3338⟩,⟨Z774,Z1600,Z2475,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
