import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2487118 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 11611185315) (lf 15705260236) (lf 110016382146554406048989228)) (node (node (lf 82209907429036952849055752) (lf 1245208) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11068532859376786292748) (lf 1540282755446259734) (lf 8892402629997261095088)) (node (lf 10256777031044749778962) (lf 3557187621) (lf 8265136760400524181660) (lf 1157564759124345024)) (node (lf 4228128799) (lf 1581121) (lf 130307497435301) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (lf 56628540137507) (lf 14832738445) (lf 139104127393965)) (node (node (lf 5570256915) (lf 1867876) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 1008925627905540248) (lf 1761463)) (node (lf 119307280507029) (lf 12819292311) (lf 140202833862871) (lf 3522821)) (node (lf 8191210140627843104918) (lf 55531042086981) (lf 13208337187768711561254) (lf 3522875))) (node (node (node (lf 10268844169) (lf 3408241) (lf 10268844169) (lf 10268844169)) (lf 11879620745) (lf 132505178546321) (lf 140203907735783)) (node (lf 29138736029701) (lf 62125695688749) (lf 68725987057755) (lf 208915598770268)) (node (lf 32437673615379) (lf 104466155389082) (lf 123709890961617) (lf 3211543)) (node (lf 106113677910169) (lf 56630687899719) (lf 15638257865) (lf 3490121))) (node (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 1531274456545771540) (lf 13577312605488510992432)) (node (lf 117108257235077) (lf 16174686381) (lf 123709890978005) (lf 17249067199)) (node (lf 1286173) (lf 140200686117051) (lf 6778806307) (lf 3391779)) (node (lf 6644129827) (lf 128107668906181) (lf 62129722712165) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 7315529805) (lf 139104127639781)) (node (node (lf 10805715081) (lf 1409068) (lf 10805715081) (lf 10805715081)) (lf 130304007577741) (lf 119311441764553) (lf 1007715)) (node (lf 100615985504407) (lf 1482916) (lf 53332690034775) (lf 3195139)) (node (lf 4228112407) (lf 141300197744801) (lf 127558718357668) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3506535) (lf 13221798021) (lf 13221798021)) (lf 11745419427) (lf 62128917192781) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 2080894) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 6241869851) (lf 8389615707)) (node (lf 88520954912905) (lf 3691421721) (lf 1008928926708973726) (lf 3211529)) (node (lf 18143888220177) (lf 117111747322053) (lf 131407143297191) (lf 3522881))) (node (node (node (lf 900803498022609028) (lf 3506545) (lf 900803498022609028) (lf 900803498022609028)) (lf 127555161342116) (lf 1080978823225868432) (lf 140203773485231)) (node (lf 46732801187861) (lf 62125695672337) (lf 68725718605853) (lf 17181941980)) (node (lf 102815008792731) (lf 69823350956079) (lf 141302345474209) (lf 3522841)) (node (lf 106113677893785) (lf 14362935495) (lf 16175145161) (lf 3260747))) (node (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (lf 102816082649251) (lf 121510599237829) (lf 13577312604388730732592)) (node (lf 117110136348821) (lf 16174817457) (lf 121510733455517) (lf 1153061708313116862)) (node (lf 51129237069845) (lf 140200686117039) (lf 1876069) (lf 3326245)) (node (lf 11476983971) (lf 128107668906121) (lf 59930565189677) (lf 3539285)))) (node (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (lf 12148056197) (lf 100344827939109294114897932) (lf 132507057823949)) (node (node (lf 14027071633) (lf 1490998) (lf 14027071633) (lf 14027071633)) (lf 8707655931444491223180) (lf 119311441666201) (lf 811059)) (node (lf 963857191877664914) (lf 12148048020) (lf 69825498701855) (lf 3285391)) (node (lf 10805829787) (lf 1153027620231053472) (lf 61029942616163) (lf 3359031))) (node (node (node (lf 40133852209157) (lf 3441003) (lf 40133852209157) (lf 40133852209157)) (lf 15503581351) (lf 62127843385361) (lf 69826572574823)) (node (lf 29138736029715) (lf 11745452199) (lf 6107586587) (lf 8523833403)) (node (lf 972861642219094152) (lf 11585104751532957909034) (lf 53332689952801) (lf 3211535)) (node (lf 53330676293661) (lf 117111478853765) (lf 57731273498697) (lf 3227975))) (node (node (node (lf 24740957888517) (lf 3424627) (lf 24740957888517) (lf 24740957888517)) (lf 127555161325704) (lf 5704933395) (lf 1144045712696983726)) (node (lf 117108257235091) (lf 11216124826914795126800) (lf 68725987057741) (lf 69827243663455)) (node (lf 120409073885339) (lf 69823216705591) (lf 9445746397716005191888) (lf 3326235)) (node (lf 106113677861009) (lf 44535120453701) (lf 7315742763) (lf 3457357))) (node (node (node (lf 1433745) (lf 3408255) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 120960776315028) (lf 141303419347177)) (node (lf 7822230220957683957892) (lf 3691421747) (lf 123709890928797) (lf 141304358904033)) (node (lf 88521223397525) (lf 140200551866543) (lf 13134568226422340206660) (lf 3309863)) (node (lf 55528357404707) (lf 8560262138234951729288) (lf 62129722662957) (lf 3473751)))) (node (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 14832738501) (lf 132507057627309)) (node (node (lf 1543675923) (lf 1638472) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 123709622395033) (lf 2089175)) (node (lf 2214797333) (lf 3691307031) (lf 12913288357932669026334) (lf 3416479)) (node (lf 12819095707) (lf 55530505183301) (lf 61029808365607) (lf 3359035))) (node (node (node (lf 9731907717) (lf 3244399) (lf 9731907717) (lf 9731907717)) (lf 11208532105) (lf 12396716473473078755344) (lf 69826438291503)) (node (lf 46732801122323) (lf 16040452263) (lf 14967070875) (lf 1711436586065690716)) (node (lf 17044376608787) (lf 12752216234) (lf 12986944728738600452128) (lf 3440913)) (node (lf 87046200935750735069642768) (lf 954875284611965060) (lf 128108608659657) (lf 3375433))) (node (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (lf 58826892337187) (lf 1744981) (lf 62129856716849)) (node (lf 86321931657349) (lf 16174686383) (lf 51132995575837) (lf 1720444884832075838)) (node (lf 120409073868947) (lf 69823216672799) (lf 9445746397715736690848) (lf 3522847)) (node (lf 8264866511433774596240) (lf 12101532526851584983048) (lf 16040960235) (lf 3195219))) (node (node (node (lf 3288473613) (lf 3539327) (lf 3288473613) (lf 3288473613)) (lf 26941055131685) (lf 1761367) (lf 141303419347121)) (node (lf 47832447000599) (lf 3959873587) (lf 139103053717709) (lf 141304224686273)) (node (lf 990879889489084564) (lf 7084410014100092207262) (lf 13134568226422339960868) (lf 3375405)) (node (lf 55528357404677) (lf 181426532859980) (lf 68726792429645) (lf 3277149))))) (node (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 12148056227) (lf 1679437) (lf 132507057873125)) (node (node (lf 9731940489) (lf 1277980) (lf 9731940489) (lf 9731940489)) (lf 11068532857727317475340) (lf 122610110881943) (lf 9445818464107209818288)) (node (lf 87421443301523) (lf 3557187605) (lf 9298167940976811278492) (lf 1157564758318907584)) (node (lf 6375612447) (lf 4362592305) (lf 129757943210180) (lf 3309873))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 1712209) (lf 9298240007368016167116)) (node (node (lf 82814444134824463330082835) (lf 1884262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 1794139) (lf 139653413519542)) (node (lf 88520954929289) (lf 12282290327) (lf 123710025162911) (lf 3547567)) (node (lf 1318945) (lf 55531042021381) (lf 13208364209916567142438) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3441009) (lf 110511187435657) (lf 110511187435657)) (lf 15637717129) (lf 132506252353681) (lf 132507192058031)) (node (lf 46730922074117) (lf 62126769446959) (lf 53332555816989) (lf 141304224653533)) (node (lf 10404368998033204142098) (lf 1564735) (lf 141302345474265) (lf 3227927)) (node (lf 123705863954585) (lf 179226167279687) (lf 132506789388489) (lf 3162443))) (node (node (node (lf 918820095555379332) (lf 3416479) (lf 918820095555379332) (lf 918820095555379332)) (lf 102815948431523) (lf 1531270608053633044) (lf 111225344864161882050265136)) (node (lf 117110136316053) (lf 106114751766673) (lf 139103322218715) (lf 17114718399)) (node (lf 18143888236565) (lf 106115691372719) (lf 7181492323) (lf 3457315)) (node (lf 87650737709102135901454371) (lf 119310502109321) (lf 68727060930667) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 12148121765) (lf 6241755205) (lf 130307900350637)) (node (node (lf 11879456905) (lf 100067638165556) (lf 11879456905) (lf 11879456905)) (lf 130303739076749) (lf 119311441764505) (lf 1007699)) (node (lf 118208171548823) (lf 1482900) (lf 69825498701915) (lf 3227907)) (node (lf 6375596055) (lf 106115624206496) (lf 129757741613220) (lf 3473717))) (node (node (node (lf 7231862348606289805445) (lf 3539303) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282290339) (lf 53331750395921) (lf 1957999)) (node (lf 84672462880915) (lf 11879702695) (lf 6376087635) (lf 8389615675)) (node (lf 119307817394313) (lf 4362526745) (lf 1144037465621446814) (lf 3227913)) (node (lf 53328528777241) (lf 125907840344261) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (lf 1044931881714614408) (lf 1080987069898653840) (lf 1080995317913796782)) (node (lf 46732801122309) (lf 62126769446929) (lf 53332555767885) (lf 16980476124)) (node (lf 120407194837147) (lf 69823350956063) (lf 123709622460577) (lf 3195163)) (node (lf 123705863938201) (lf 15436677319) (lf 1080992019110461640) (lf 3293515))) (node (node (node (lf 385055) (lf 3539325) (lf 385055) (lf 385055)) (lf 129204361715875) (lf 121510599237781) (lf 132507192107241)) (node (lf 117110136283269) (lf 16174686353) (lf 139103053766813) (lf 141304359002353)) (node (lf 10478164982626875818004) (lf 140200686117023) (lf 57731139264581) (lf 3211559)) (node (lf 93469629776035) (lf 8560262142083443769540) (lf 68726792478765) (lf 3359063)))) (node (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (lf 15369412773) (lf 14027432133) (lf 132507057823917)) (node (node (lf 14027202705) (lf 1523770) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907596) (lf 123709622493385) (lf 679987)) (node (lf 963870386419851410) (lf 1499191) (lf 69825364451415) (lf 3293443)) (node (lf 10805829783) (lf 140750441808032) (lf 57731273482311) (lf 3424567))) (node (node (node (lf 40133852274697) (lf 3539307) (lf 40133852274697) (lf 40133852274697)) (lf 15503646887) (lf 62128917192721) (lf 62129856897071)) (node (lf 46730922074131) (lf 12819226795) (lf 104576584825608357357961242) (lf 8255266875)) (node (lf 972865490711134344) (lf 11585104751532957909018) (lf 1585320401457348688) (lf 3244303)) (node (lf 53328528744465) (lf 125907571875973) (lf 62129454243913) (lf 3260743))) (node (node (node (lf 42334217805837) (lf 3506547) (lf 42334217805837) (lf 42334217805837)) (lf 1400875) (lf 6107619411) (lf 1974385)) (node (lf 99516339626131) (lf 11879702701) (lf 53332555702301) (lf 69827243663423)) (node (lf 102815008776339) (lf 69823216705583) (lf 8302034753247350751392) (lf 3391773)) (node (lf 123705863905425) (lf 57729259987013) (lf 7449960547) (lf 3178833))) (node (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 1053944579064430763) (lf 118761551593620) (lf 132507057856721)) (node (lf 7822230220957885309060) (lf 3959857203) (lf 139103322218701) (lf 141304358904001)) (node (lf 121506572230805) (lf 140200551866527) (lf 13134568226422340206628) (lf 3326247)) (node (lf 55528894275619) (lf 8560262142083443769480) (lf 68727060930637) (lf 3490135)))) (node (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (lf 8412526040113556504708) (lf 15906480325) (lf 139104127590605)) (node (node (lf 1812111379) (lf 1736788) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 1008925627905638600) (lf 2089143)) (node (lf 10330320810210796666888) (lf 11437260579116744491030) (lf 12913288357382577635358) (lf 3449251)) (node (lf 12819095703) (lf 55531042054213) (lf 56631493189671) (lf 3391803))) (node (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (lf 15637733541) (lf 132506252353741) (lf 13503521126143666995246)) (node (lf 15944596496389) (lf 16040583343) (lf 122060556427418) (lf 208915598884972)) (node (lf 32437673631771) (lf 12752216218) (lf 1585320401457250336) (lf 3490065)) (node (lf 87046201075363972919787536) (lf 1026932878649892996) (lf 15638257893) (lf 3408201))) (node (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (lf 58827831877675) (lf 46734814781461) (lf 62129722499121)) (node (lf 99516339658901) (lf 132504104607919) (lf 68725718556701) (lf 1720444884831944766)) (node (lf 837756402579759250) (lf 106115691405495) (lf 9445746396616225063072) (lf 3178785)) (node (lf 8265006124671624773776) (lf 12101532530700077023240) (lf 15906726059) (lf 3227987))) (node (node (node (lf 5435957257) (lf 94568200896536) (lf 5435957257) (lf 5435957257)) (lf 24741897609229) (lf 1540282755446358086) (lf 132507057660081)) (node (lf 47832446984211) (lf 3691405331) (lf 121510330736797) (lf 141304224555201)) (node (lf 990879889489084556) (lf 9371810785588751483038) (lf 130307766132933) (lf 3522861)) (node (lf 55528894275589) (lf 1794253) (lf 68726792429613) (lf 3162463))))) (node (node (node (node (node (lf 141839281831940) (lf 3408225) (lf 141839281831940) (lf 141839281831940)) (lf 15369281699) (lf 5436448837) (lf 139104396091627)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (lf 11068532859376786243596) (lf 999917878962077846) (lf 9445818464106941382832)) (node (lf 100615582834835) (lf 3557072917) (lf 9298154428528259072156) (lf 3162371)) (node (lf 2080595991) (lf 1441187619047604256) (lf 129757943210148) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (lf 1324087980348203042) (lf 53331750395977) (lf 8855504637150434525356)) (node (node (lf 10134659219) (lf 1966192) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 6376104027) (lf 8523849851)) (node (lf 119307817394327) (lf 104465886920854) (lf 140202833862815) (lf 3383707)) (node (lf 18144022470681) (lf 11953868503918762827780) (lf 13208364209366475784230) (lf 3375425))) (node (node (node (lf 13490069641) (lf 3457393) (lf 13490069641) (lf 13490069641)) (lf 15637815433) (lf 1080987069898653896) (lf 140203907735727)) (node (lf 46732801155093) (lf 35737416605713) (lf 68725718605909) (lf 140754468831452)) (node (lf 10404369013426501148690) (lf 69823350956091) (lf 123709890961569) (lf 3277079)) (node (lf 123708011454623) (lf 179227241021511) (lf 16175145189) (lf 3195211))) (node (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204227498147) (lf 12544200348022960848916) (lf 13577312605488510795824)) (node (lf 99516339626117) (lf 132504104607917) (lf 123709890977949) (lf 17114587327)) (node (lf 51129505521691) (lf 106115691372703) (lf 6913024035) (lf 3178789)) (node (lf 11208532131) (lf 128106595131529) (lf 62129722712109) (lf 3473749)))) (node (node (node (node (lf 10872832132) (lf 3514795) (lf 10872832132) (lf 10872832132)) (lf 11611185285) (lf 7315497029) (lf 139104127639725)) (node (node (lf 14026940553) (lf 1474612) (lf 14026940553) (lf 14026940553)) (lf 792728653582860428) (lf 123709622509769) (lf 1007667)) (node (lf 118209782161559) (lf 12148048020) (lf 69825498701911) (lf 3252619)) (node (lf 6375858207) (lf 140750441922736) (lf 1062977070777794724) (lf 3506485))) (node (node (node (lf 1122313) (lf 3359083) (lf 1122313) (lf 1122313)) (lf 15503515811) (lf 62128917192777) (lf 62129856929895)) (node (lf 1220629) (lf 12819243183) (lf 8255168603) (lf 8523833451)) (node (lf 720660063086346376) (lf 4362510361) (lf 1144036915530088606) (lf 3178765)) (node (lf 35736342732817) (lf 112713432342661) (lf 1908841) (lf 3227973))) (node (node (node (lf 24740152582149) (lf 3359091) (lf 24740152582149) (lf 24740152582149)) (lf 127554490237064) (lf 5839167571) (lf 1144046262788374702)) (node (lf 86321931657363) (lf 11215908654132681342992) (lf 68725987057749) (lf 140754468831452)) (node (lf 102814874558611) (lf 34638576148527) (lf 141302345441441) (lf 3244315)) (node (lf 106113677893777) (lf 15436792007) (lf 1925227) (lf 3342667))) (node (node (node (lf 148437157003280) (lf 3359103) (lf 148437157003280) (lf 148437157003280)) (lf 129205167055019) (lf 121510330671253) (lf 132507192107217)) (node (lf 7822122132367603810436) (lf 132504104607889) (lf 123709890928845) (lf 141304359002337)) (node (lf 10478164980977407000588) (lf 105015911309487) (lf 59930162520101) (lf 3227943)) (node (lf 1351717) (lf 7969930299079227113608) (lf 68727060930661) (lf 3408215)))) (node (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (lf 15369281669) (lf 14832771277) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 131954281152576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062944631225090188) (lf 123709622493337) (lf 1666398938913718322)) (node (lf 1253401) (lf 4228309031) (lf 69825364418591) (lf 3326211)) (node (lf 12819112095) (lf 1613893) (lf 61029942616135) (lf 3506487))) (node (node (node (lf 1188963496839159812) (lf 3309933) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1035927981531652258) (lf 12396644407632368042000) (lf 69826572574767)) (node (lf 29139004465171) (lf 16040452267) (lf 14967087323) (lf 8255135803)) (node (lf 972865490711117960) (lf 94905178124557991190806554) (lf 12986944728738600452128) (lf 3260687)) (node (lf 53330676293649) (lf 125908377247941) (lf 62129454227529) (lf 3293511))) (node (node (node (lf 9887797112474236461060) (lf 3539315) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438747504683) (lf 5839151123) (lf 62129856946257)) (node (lf 117108525670547) (lf 106114751783085) (lf 68725987057693) (lf 69826438225983)) (node (lf 120407194820755) (lf 69823216705567) (lf 9445746397716005191840) (lf 3522845)) (node (lf 123708011454617) (lf 57729796874309) (lf 7449960491) (lf 3211601))) (node (node (node (lf 11678236816) (lf 3473791) (lf 11678236816) (lf 11678236816)) (lf 1053944579064422562) (lf 120960574849172) (lf 132507057856689)) (node (lf 1237015) (lf 3557187619) (lf 123709890863261) (lf 141304358772929)) (node (lf 720662262378037388) (lf 140200551833775) (lf 13134550210374361710628) (lf 3195179)) (node (lf 29140078338053) (lf 8560262142083443753096) (lf 68727060930605) (lf 3539287)))) (node (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 13758931085) (lf 139104127590573)) (node (node (lf 1812127763) (lf 1753174) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 1008925627905638552) (lf 1892567)) (node (lf 88520954929301) (lf 105015642742935) (lf 123710025195735) (lf 3482023)) (node (lf 14966579351) (lf 46734143692805) (lf 13208364209916567371846) (lf 3440955))) (node (node (node (lf 110511187370117) (lf 3309935) (lf 110511187370117) (lf 110511187370117)) (lf 15637815463) (lf 132506252353737) (lf 132507192090855)) (node (lf 29139004497941) (lf 8781505959783715651750) (lf 1810525) (lf 208915598884956)) (node (lf 32437539397651) (lf 104466155389082) (lf 1585320401323032608) (lf 3391763)) (node (lf 88521357631641) (lf 1026937276964839556) (lf 132506789404873) (lf 3424585))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 10994736874783114616866) (lf 51132995510293) (lf 62129454063665)) (node (lf 117108525703317) (lf 12953460909) (lf 68725718491165) (lf 1720444884026638398)) (node (lf 981871590655615122) (lf 106115691405487) (lf 6913040483) (lf 3211553)) (node (lf 1335331) (lf 12101532530700077006856) (lf 130857723322538) (lf 3277139))) (node (node (node (lf 5436088337) (lf 102264782405656) (lf 5436088337) (lf 5436088337)) (lf 59926403915789) (lf 1540282755446358038) (lf 9445818464107210014928)) (node (lf 47832447049751) (lf 3959840803) (lf 139103053717661) (lf 141303419248833)) (node (lf 990879889489035404) (lf 9371810785588483047582) (lf 130307766132901) (lf 3522863)) (node (lf 10773132750418740527108) (lf 1925325) (lf 59930162339885) (lf 3211615))))) (node (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (lf 99517413499043) (lf 6241787981) (lf 132507057873069)) (node (node (lf 14026940557) (lf 131952938975276) (lf 14026940557) (lf 14026940557)) (lf 130303739125901) (lf 123709622509781) (lf 9445818463007429755056)) (node (lf 118207768879251) (lf 1387137825643986964) (lf 1826911) (lf 3187075)) (node (lf 6375596059) (lf 141300197744817) (lf 1062977070777794724) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (lf 1324114368627269666) (lf 62127843418185) (lf 9298240007368015970476)) (node (node (lf 10403094675) (lf 2064508) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122169894) (lf 6241869907) (lf 8389615723)) (node (lf 119307280507017) (lf 4362526773) (lf 122610245099679) (lf 3178761)) (node (lf 53328528793629) (lf 11953940565911115702276) (lf 16040911015) (lf 3408193))) (node (node (node (lf 13490135177) (lf 3482023) (lf 13490135177) (lf 13490135177)) (lf 96768164659336) (lf 1008921229187940496) (lf 131407411994799)) (node (lf 29139004465157) (lf 62126769446957) (lf 51133398294557) (lf 17181941996)) (node (lf 87421711769747) (lf 69823350956087) (lf 123709890896033) (lf 3326231)) (node (lf 88521223381137) (lf 179227241136199) (lf 15638241481) (lf 3244363))) (node (node (node (lf 918828892453707908) (lf 3473789) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167038635) (lf 1531274456545656852) (lf 13577312605488242360368)) (node (lf 117108525670533) (lf 12953460881) (lf 139103053766869) (lf 140203773386943)) (node (lf 15944730714125) (lf 140200686117047) (lf 13060772241828668530722) (lf 3309861)) (node (lf 11476967587) (lf 128107668971721) (lf 68726792478821) (lf 3490133)))) (node (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (lf 15369347237) (lf 7315628109) (lf 139104396091621)) (node (node (lf 11879587985) (lf 102266795671606) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907620) (lf 123709622509721) (lf 811091)) (node (lf 100615985488019) (lf 12148048020) (lf 53332690001951) (lf 3260675)) (node (lf 86441664369572614550798358) (lf 140750441922720) (lf 1892455) (lf 3522869))) (node (node (node (lf 13745036271621) (lf 3391851) (lf 13745036271621) (lf 13745036271621)) (lf 12282355879) (lf 53331750363153) (lf 69826572574827)) (node (lf 15944596496403) (lf 16040468655) (lf 6376087579) (lf 8523833435)) (node (lf 972865490711134356) (lf 1531963) (lf 1843297) (lf 3162383)) (node (lf 53328528777233) (lf 125908377215173) (lf 62129454243941) (lf 3211591))) (node (node (node (lf 24740957921293) (lf 3391859) (lf 24740957921293) (lf 24740957921293)) (lf 127555161342088) (lf 6107603027) (lf 1144046262788341934)) (node (lf 99516071190675) (lf 11216124835161333678124) (lf 53332555767837) (lf 2089087)) (node (lf 120407060603027) (lf 34638576148511) (lf 141302345375905) (lf 3293467)) (node (lf 123708011454621) (lf 1646665) (lf 7449976939) (lf 3440973))) (node (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 120960776315076) (lf 132507192107185)) (node (lf 7822230220957885309074) (lf 8855301943827497320592) (lf 139103322218709) (lf 141304359002305)) (node (lf 10478164982626875768844) (lf 105015911309471) (lf 59930162274341) (lf 3260711)) (node (lf 29140078338083) (lf 8560226109437932765320) (lf 62129722662989) (lf 3424599)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413499013) (lf 15906513101) (lf 139104396091565)) (node (node (lf 1204243) (lf 1572928) (lf 1204243) (lf 1204243)) (lf 1062946280693858444) (lf 119311307448473) (lf 2089191)) (node (lf 2214797335) (lf 4228309015) (lf 12913153249393756520478) (lf 3350935)) (node (lf 10671579287) (lf 46734412161093) (lf 61029808365639) (lf 3522871))) (node (node (node (lf 1188989885655097348) (lf 3211631) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 11879637157) (lf 12396716465226405969936) (lf 69826438324327)) (node (lf 46731190509587) (lf 12819226791) (lf 14832853147) (lf 2072701)) (node (lf 1269787) (lf 105015911211163) (lf 1585320401457348640) (lf 3326223)) (node (lf 87045020344130017658339344) (lf 125908377182341) (lf 132506789404901) (lf 3342663))) (node (node (node (lf 9887797121270329483268) (lf 3252619) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438613270563) (lf 12470404365078758055954) (lf 62129856913489)) (node (lf 117110136283283) (lf 12953460911) (lf 68725718556749) (lf 1720444884832075870)) (node (lf 120409073901723) (lf 69823216672815) (lf 9445746397716005126304) (lf 3440927)) (node (lf 123708011454609) (lf 12101532530700077023300) (lf 109412288176133265261609002) (lf 3244369))) (node (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 990910679573102740) (lf 141303419347153)) (node (lf 47830836387863) (lf 3557187603) (lf 139103322218653) (lf 141304224686305)) (node (lf 8117288054694580748428) (lf 140200551833759) (lf 13134568224772871192612) (lf 3309867)) (node (lf 55528894341157) (lf 876621) (lf 62129722466349) (lf 3359067)))) (node (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (lf 30239724199971) (lf 15906611405) (lf 130307497500845)) (node (node (lf 3422740499) (lf 1835104) (lf 3422740499) (lf 3422740499)) (lf 7449485359) (lf 977398781112287384) (lf 1892535)) (node (lf 84122774184073) (lf 12819292327) (lf 140202833862875) (lf 3514795)) (node (lf 14966841503) (lf 55530236715013) (lf 13208364209916567371814) (lf 3506491))) (node (node (node (lf 13490004101) (lf 3375473) (lf 13490004101) (lf 13490004101)) (lf 15637733513) (lf 123709085524113) (lf 140203907735787)) (node (lf 46731190542357) (lf 1450033) (lf 53332555817045) (lf 1711436586065690716)) (node (lf 50031738724379) (lf 12550750362) (lf 123710025212121) (lf 3424531)) (node (lf 106113677910173) (lf 1630279) (lf 16175145191) (lf 3457353))) (node (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318601250) (lf 1531274456545771588) (lf 13577312605488510992464)) (node (lf 99516071190661) (lf 11879686289) (lf 105181121531399715726917660) (lf 14093884496544365527102)) (node (lf 981886983952621714) (lf 106115691405471) (lf 7181475939) (lf 3277089)) (node (lf 2886000675) (lf 114912455614601) (lf 1941613) (lf 3375445))) (node (node (node (lf 5436219409) (lf 116558433779736) (lf 5436219409) (lf 5436219409)) (lf 11068532859376786292772) (lf 1540278906820018198) (lf 9445818464107210014896)) (node (lf 10256632915856673923090) (lf 1482805) (lf 139103053652125) (lf 1157564759124345056)) (node (lf 1302559) (lf 9371806279240076607646) (lf 128108474179749) (lf 3178801)) (node (lf 10773348923200854310916) (lf 1925339) (lf 68726792233005) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p2487118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d21bbc2e712910dd61ba837700e92986086813294bf010404a49538c0616123f3c7e712a61b0252ec44d08fd296e216866894b3170c2c14a5785d20e4252ac44d13f50c0e349830308c5294e10a858494a30804131828c949f098c0f54a4d85d6292e022824e94930c741274a4788a6142423d4a458d4a1b6a382c85b0e0a00123d6c8570f59290e023824e8e57215c3954a418c2a1b1251fc2dd071904a604480190252012251ec82110bd28ee3558a3989aa1af23e6c7cd07f128de2ef86ca946b139c25d4a33864a08e41864a1f943e28aa518c81b0ae528be2d9839d145a16842ce82210c5a231a516c5630aca231a515c4cd08c128a6345846091b30e6c46c4a27872a28962ef858a94471134510c461143f1f9c40688690d79287635f89c108c1286e40c857094331aec48886688eff0f042d042d585c60b5403a42cd859a1dfc0364a17903615c24afc1ab0a79206e4af881a8e9317b435d47238e461d22398c73100d928561e08a138aba1672508c475072a0f62507c107015509ce1548272941b105c20a86cc9417084c1844a098b6e16123e3c7c707f1225644a89fe940f113422f48d98aba15c2426c55d089a118c46c87df10de2132502c39b0b6a15e20afc0a902bd280e0648a00926b24d42ba45358a0e14d249ec39b1279280626789ff8736119a4fec20f0b0927ee062846293f30ba434341238246091a3e4c3b50b151c461fc87110f9109d615881e904e9057e0cb815e93ef0ecc2c449e38b76278a477c1c311dd26563558351132a1aea4fac5bb04911f0e2b986890d750156214843307f201543e1885b0e5927ce27384748fd721bc3f549f186b60cea4f7c0a7096e05724f6c1d105ce0e424f5c08f00e927a61da846e93cf0ebc2dc858893cb08541db858891f723ec3cc49e3840a1612436c86d10de1e124f0c2d900e9277e070847293bb00f41d883f093b7172434349d985da0b6c03a49d7811e0abc03a47078e0e1f0c1fc49d58c62143436e49d3886619a24e8c6a50d75273e179830711ae1aea4e6c44d08f9272e1ec807b07ad272610e82331146271e2ae859e938b1ac419849c38d1a1b6a4e0c8650fc721643f149bf85ba26aa4dec68d0d7926ee4d987e184c21f824dcc2d7071626de15b824e936b0ebc2c149b38e8e01d24d8c6310cbd26be0a680aa8f8b1f141fc47e186da0ce238cc7190fc2118a4d6c2f3060d0dce1b8837300e926ae10082468e4b1c943cc83329353098c19f49a781ba13f4238474782920dbc19d47178e8e0fe438b87cc92b30d744ac49a58a1a1b6a4d1c19106760cfc4c1c195130526861698074933f08bc1b68324933b0bc4183499b932e2666069830a932f22fc18449958db6264e484885e93230da41b58074931f093c0f28250931b133429e498b84c60a3a4c4c2d9049d261e06e8882930b12640e5813291f323e41834983856601d24c0c205049925fe30e85848ea7218c3a9497d8c1e16124bdc5df097a1b124bcc2e10c2e1a1a4bbc2e104a125d620d84190d8925ce119824c92e324e407f496f845625b619388908f6720ec3d9496b819e0c324b4c6a50bf61aea4b3c00d01a211ca4b2c4db12c71aac35e4961927a249a4afc84710cd25761c981950719256e2ba871d8e3a206a4acc35f00e9255e40d88470fc92546117895092ab08ac1924953901a21a2156c2ad032a01d24a8c3630649253e0e08074929b0b5c117824e8e3b0c1c38e878a8eab1c8c3aa494b875e16224a4c2d700e9251e420881790c6205a4a2c251049e079410d494384060c224a0c6170d8d24fe1f983f108260ef249ec44d08c524ee26d86be92731d043a5c85d0e9524de06b80aa926b1a3c2314913819e0c2a44ac53d110f244c3f04885910a0b741708894910b2214174888692670b7410582469263187436347a78f0e1e9a497c49701a204c23bac85d0ee924b621e83f29257125c44d481990b22062494c5c70b051c6e38d87e308cd249e248889c924b0ba4342476f844a1d1441d876e92471b5c490c9091005247e071830a923b0d4436d491b80da0fe4398885d0f89246627e86c8922f13bc238480b901a202a48ac53710c32184489c863100924464688840921f242441f490d81ae0c2a412c85910491e5e391879692172054484c86f10d9241e184830b01ae22fa482c82510b221ca481c50d0a6d240627e86ca8f2721643c948ff90e61fbe42c87ee8f1f1c8c3c748fd8d2a1af442688fb90de217a47cc71f0f1923de068847091e31624478858491eb136c35e48f383da0942478c41b077123be0e9807491db213434a48eb85d207041c848e980ba0a5a473c7b70e6f01b438b873691cb135429b48e3843a091a470c05d0129237e0f4823491bb0ba412448db85d6010412748d9889a1a5246bc78910c91c7e38f87e691ab0a5c14981e704e9234e3d388d190c62182467c2130619208643788208f2321bc3c848cd800a01b4384885d0e611c36002870b8e1a1c2a465c84710351ea639187a89193218c3f048c7800a0fe438588570f8d1e2638d8788918b001438b871491871aac35d478790c61e1a3bfc72f10b61dfa460c20b061122fe1018211001922f60f3800c9177088c319859e917310a4269853c916f0ebc23748b5912222ac19588b3910222c618488af8616033c06f88ad84060032455c3271119) (ReplayFast.packedGroup 6 0x1e4e3ca87930fba21cc5954887910e14da5a3c135014a044a5a2c42d0a752d0e26583970ff2221c22f4b3b8d5a2cea5a0c6350db92b2e226847a8bc317845654b3f81ea04ca59ec631153a1b7435688e696771abc48d40db81b60c2a59cc68f0b392cde0708473003a04c259ac4e708e12cce35786d696630ec44ef48638866218a479c8f30ae92cbe3478576965b1a1c33e82af0ca12cae23e868b13492ca630785830b0a25d401483b8964f23242304b258a1a14ca57bc59d105220943ee887308f622563458b0681e710b405f81ab099e2252077c0ef000e03ca4a4cb2515ee0d8c0df894907192c960e68b2385ce0e4a590c4cf163f1134230847b163b23243f6495792ae117a58dc60f0d8d2c663ee882892fb17144be4b17892e11ca58ac7cf10c9234e16385f5070a234c35d42b1856207a413849e185d62782589c4f101ba11c2588c46f08e22c3e01383ba961b114c22a88c6961709bc0f5491193a224443304b099196219c35d4b078a1a1b5a582c6bb1222197a38dc0bf09b61c6c4b24b0385ca0e4a580c5710d1e117a57fc333013a1d4619883330ba2050c3a887cc95fb113c2628af195e21af2491c9230a652bee2668af98e361ae24c6c7bf0fc906ce21981b31319069609d81a502d52bde1b1838e95eb1f8c40c85790ae207b43478311015a118a579c34f069a1c4a38dc71b10c92bc643287e308bd23a617188e895df11442314837906e18ea576c7c70ac21c32567c7c515ba2b3c48d4ae595ca0e2a41ac3510db1180630083f910692bae31786d895d306141994ae78c5a1672572c8e906c52b8e211855295c3183c3624adf8c36100256ec35906ae1cc256dc1af0a79137e25284610816137a56cc4bf0a6d1fe621484cb0a65102e230840b08c5137e38887f909bd2b5e252851695ab187436544a5889e12942304ad38302060c36d4abd8d62144455e4ad18d620d4c567c6350db12b363e78872959717bc3e34ac9868a2a8a563ca9d06860e2a562c507158718c436b4ac18bc2157c2b94abf889e12fc2304abd86aa1b6a52cc3ab14b116e61d585b90b052aee30486ca95730e4c1c7836505a92ade1a4834b0e252ad621b87070fa52ace1ec85751563205c3dd4aaf903e15d2556c6b1068a2692325c5d90c952aae05281109553251c3304aa7817e133c2304aa58d622692551c6b115392a8636b88ff08f52a7e1cd8574953b18c436c4a7f8e261ec41e24a4d8aba1682507c02102f9273e0cc819f097524e630b86cc91cf142c288891a919b1144230486f80420032072c0e501a60032431c42912352176002877704b9216e0f68308820302740a189390201216648486d890af12bc385485584aa2332429c8e7078d21460cb80a90225213e16185e31235211e1318201045607aa422c0d1020a2034096899f1077010403a483386b620c616e838a905f29fc2004337866e0e1c149482d890a1a741e540438086110404a482781a2283a409c813150a0a4c20e84749027107c20d84748fe71fcc19d43e987d211ca408c0390129203e285850d0f9a1c4439f88c50ac223b2406c10302a602aa400c95900ea052419e47fb896e0cfa3fbc135025a122c08947f382b200323b2c7050e1a1d943e385f903fd1e8e35589ce8ee71e8c3b947698f461da23a8c7a30ea10fe640083f8800b2004002474f90021d3a3dac8010f691c3e41d870e8eb3215c3ac445790ae115a3b6c8570ed91d0e42b87428f63215c3d8473d90ba1cf23e2c85d0f891c2642e870880db216c03647ab90b61fea153c7ab054d063e3d5818e802f1eac00b477b8f561dea3e7c8590f9d028e42c80a28f7b21643de47cb90c61f2a3b0c8630ec11ce643187388e5f218c397479b90c61e6a390c80d0e411f7640687f28f8320343e0473b908e1cea0f1c84703c51f6e42388448fb3211c41347bf908e1efa3bec86f0ef912ce43784b28d2b214c34a47d190aa1a523e7c8510d291f2e42786948baf20c42eb477d905a175a3b1c8330bad1d8641785d68acf20442b34759901e159a3abc8130acd12ce3fb84b288af1f6c22b473f8fba115a39ec7d908ad10463e784108e771f4420843f98f960fe2153c77d054d078e3b181e28e731d840f1418f8eb2063a399c757031d028e39f80a28e5f1cf405140818e720202390c73b010101b6397806c8e271ccc03640178e42005a002c71300091c3e3878004945f0e5c517496192c224aa4f7c5c91499161e2dd858693bb125c4ee48df8562237a0b9c17313dd2a6e1b386f30721271e31889c6953328a435e47358e6a01b2384c70900092a5e01c8246952b1e6c43188709527258c09b886b15230ccc3d0c7ab0f411e664378798855b023c15649a185be2682547c6910ae523b643788ec8e2b00142b387150f46204a546c26306712a2e08180aa9513032c385c143000a1c2c3a64a87807604ca542c41f08420a4a541c6450d052a0608280aa94ff099c19c4a7d882a107c3414a7b808204b253cc5c50d0d29de28a851312351d6e10e824e87a314cc1e8847a836f01b40db872f10b61d6a53ac6130b0d1cd641d873491c30b940e688e094e714345224a71896e0cea470c44111c129be10682508a0b05842824a6d8c0e1a0a535c6a50d79161e107858694d311342304a67804a03c2532c0470269298e1c78393033625221b1c36506c6)) (q (ReplayFast.packedGroup 6 0x26d45fc83ef04720c945de833a88970b9c02283ef01220e2a08cc88d186203dc450852f0ca604543588c4b189e227454b85c70d3e228c1e68631158621e443888770f1e2324468880b18a6081410a800d14aa046402283f107de127421189230a7612f40d5847501aa220a08cc215040a00340f6832d112e1a7c1e685c705e614bc08a83631252314422583ef07d608e424e8325180a12f429b8119060d29561ca83af14aa226a629c5c7113a252c2c4889b072a2952628c5df0c3627444534a97913a2a5c44c4c4f8d4230c2626c2e71789312e5e18c30989321e4623c7a11389311630e829681cf039c0064c43857e19a207bc0f7152e2d46350889c952f30bc431c69f11451a561068a9681ef0cb444b889917861a7c45186a1113a03dc08a869f114618c42d78c431006205461988890d42227416e855d0ca61b3c431832501ea2ef44f88b511126226c35882f3089a1a544e64b518a5e0e341c586ff0346064c29b8aab097a1b2c23a85df16a1218e34f88a30c6216bc08a8c43102a30cc44486a1113a0b74401855d06860d8c1ad89d5008a224c43982470d620bcc0f687cf17aa2f6422685df114e226c36584bd09fa14dc0d5888281ef045431885af188620fc401821d13922254412811701ee21cc29b853b0dae307436e84bd0d5a1abc4538863053a28de51b86609887208448489c90dae1b7435883431126310619289f1187f1a845de4c3d980e0924100800c98770edc2c54c398c121b1a61bc82510e62a8a61ac94d045e0b5c61a801b0491251e2f88c33128e26c261ac07100922532045c08b00920932619c1f70be22f5201cc2e700720942618c88d06522242617c5b30c622bda616c0270b1130a605f8a009327264c5514a4d8b6229325bbc4bd18522dda615c25b0ef92dde5bb848098531a9408b8914984f1fac23d4a9f8b62157454f442f885e14ea3bfc5b10aba1dfa612c21101d60c32611c21d179530861cc839f118d307e28689a50d1611ea60ec6a50dad306e1cd8c148e730be42ae822104ae07c42d087391045306623f86958fba1a522ebc62d04b6175a4ffc44d09b602fc50e498d873610b44c689fe982f1f7440e471d8be207dc38e8bd4982b1afc43287e310322c02609c1f7060d303e2da839b0fc620646078bac98231aac5844c0f860a28125abc47308e20e5425e8b570ae13036239847108320eea605c0d306192f6e5ed88d8981317b45848bd8980f092400d824e980b029423a4be997d228825e0c5f513a12ef60548bc08dab0bcc06284cd177914e636a85389807077c1124c01869218e436c4bff8c3a09c25fec03f17f708541284bf9882e112a5fbc4cd060a1b044e08a2a964f06c42678b2697e718c42d78bf297eb0d445524bf38bda24423f3c0bf09b61f9c2304bf1817e136c5104bef897a1b225f6c41b07792f365e68870971717b45c58bd897d71a341834be98d262ef65de830696c314345b08b1d13992f9e43888d10d712f961a88aa297c7035c0064be1856609c25efc35b07192f7622680bf09b617ec50e4bcf8d4a14345e74bdb899a2d5a5ecc5ed17a92f5e56e87310a221b6a22dc6b910ca20642bb845b11f92f562ae85af0ae52c9e593853697a7133c5c24bd18bb219425e7c4d5035624525e6c8d112d122562868631178e20a441287dd10e6225423e4bcb85f20d4418d4bc98bda28f63188a3d178f15742d7859e978b0114128465990c619643be4bc38d361a84454850d11392f060cb8110977f09a40f548598d4a18c44e8891110be0e0c42c4a8f951e0c1a00ec01d07792ef63c687890e3e219454c408b8492022c1264bbb83622ee635284d5122928e63528a38976f209443988290fba11ec34586d695ef0f042868af70d121a3c5504adf8c122b7a4f5c19113d52ed630a860508012ece15982b703d52ec651486b8975f1a9c2f386ba975b118c5d5c68f0ae12ea6261850b0a6d20b6086882c974f10b42994aed8abe2bb25bfc105125d28c65188968899313245bf4ba58986142c2994ba3821204ca5d0c135032604c25cfc29f0536167a5cec39b08c52e6e023825092f31bdc4bc4b9983e61c325cbc0b50e112e562db8582972713fc30a86ca972307340df807493fb184c4fe4b8f808a0fba5c6c5ed13a12e2e40d89d097131ff428c4b87873a118a5c2c6db124214da5c1c99315392ac62b88ab107ad2dde5bb86bc942f1b043478a16970313045bfc6a90d792df6464845e96f70d0c0d1838a96b318c45ac4b79833a044a5bbc8d10fd92dd6287850912352dce3ec87e496e318ac5834b4b839a06fc1b18b4a96df17d43604b6d88a6144c31883c115412dae1a4834b12352da601983da96cf178c5b3484f8586213c48d8b678d4e1aea5b2c3af0b192d8e31a862f1235287e22684cd143d2d8622680c51455245648a86bc80330064012824c96bf10b42d989b091cb06ac472498d931a0f725aec7c107b92c9e593880496b717b42da8a1896b32a7448285a2947b28f44e84099813203fa1edc5b307820f6a430c6b910c214ca3a1c74301fd284e2d786311425271e2d789c6942b18c450a4b5790361b025aac0e306192d4e1f68b51872a15c25a7c4cd0d812d3658c84808adf1f44476878f0fbe217c18384650ade1afa5a5c2d507192d262c485850c360ee2595c41907791e5654e86890b39) (q (ReplayFast.packedGroup 6 0xfe438387830ee21c9c16889610b42063c11280ad03de0c1a4b0c5ad0b621a0430788a0831f0c4c2d08225000200d450841398362143461783c109021fd43f588031752337429b840702720d2c4b041398f1e1ea436d89c30dba0e14356863907f2246c3e38783031e04e41688169060e07bc0fa870c92c30d2448d8b3b0c6e2c1a217c50d062604540b0886f11261ac41a28aad05e621e443b87a10fba0ccc2408a47013a06144b88142836b18dc48d81b5085d06f61a189af038e255465281bd025a23fe01d800c90df03740e3899f1365071e02081c70259005600a88a704db0f445a84043825a06f4658401588b21a7c6708047002a03d408281090242049445189270a1a24644e688830fd61fbc4018873155a224c0218075045e0db419c8269055209b4006824718d2283a021c50d00ee010c45289d515861fe447f4043808e17244f08043131e21bc12848ff8d5a1abc5b5401599c2011c22c869f111a228c4938bc3089a24644418ce3025a02b406680d9001a25541a18ce511261ac41798aad11fe21e4438878f0f4223243e583070666258455f840b013a00545164ce592aa08ac4cf884706de222403a89ef114a1c0c31882c70d921b1c55484eb15be2282671c047038e06f46528075063e0ab44cf824f1126171c35882f3155a2284438855d0f953296652832499c31164350849a92af15741cd89570ae9213e427849a8e871d0c55b4cdf8d961b24307870283fb133c0fe4cdd835e10ba66dc7b50ee133662868aca99af0bdc07f4a098832282266ac6c90d96185c3814a0995ce183c1dc80291411334e45f830c9993033c06f800c91ff143455288ff13992bfe3528a229233223444d844d1991213e27e89190e061d1c365852b109e2ed24d7c105135d2ba65748afe99a30c341088c0c999f00b40964ccd87b2272c01a4ccb8076091a664c0c9164d331e1eb89cb0871277e1db89de998b00ec0238c0c99870384660c03b026932fe231802d015a04b24a7c1d1129d186644486190c0e100265ec6110c06100265dc5bf114532e66348882996f0e6c5584cb5842a0814006497f841e25fa30fc61f0c161002659c12f026a042c41d4cb1838e01d24d5c1c7025a1a5606c80cd00190b7e34a82df13560032657c0930cfd32b6266889b091632a24c0c4ed08011eae11589808e5b1eac3964cab80e2076a654c4bd09aa261c23840e781aa039a653c60d0801162e304858a994b08bc03a4ca38b1232861da8400993f12f44b14c9d8d9231b4273840087630ec423b4a2b899a28aa5a5cb4b1571326e07a8c99843a0d0c19245d18ba2180264bc39508ed32561a186dc992730f44444c9188de009c2384c8f89ce13e42004b0f88de11c44ba8b0e98f3232c2b84a2b98f228aa646c08d0126093a1f6c02707d92ef61d9800c880f14dc203853a8f2714343c94adb87822ef23b3c43315b507f622680c908c10016002876703f9322e3188910991318c416385f51221321e1e0847a990b17cc26e86c0990717d435d47f38fe60cea61fcc3f064932060e4838a98ff1a2c5614c7d889a14345934c7b873617b422f8c7993821ae263bc0f5090115fe23a84710afe00a41f083ba98eb083400f829698e7082c1884b7b8a1a26945bd853698e3171410988dc98d313fc275840097670b1c554c5f1186616bc5544a51940a16d440c8843085a197a4d4cc6917a91f0e3c58789119621943e1437d84c60df44d48149067d293e062888086fb0df454649bb845a293a4d4c9a114a11f2645088a50bda229a104c2090c3e1f221bec2631352018402e840112b20dcc19f819913760df45d982bb05161772637c5ed0af131b6363841f0d9131ae454889f0de222924d4c151135102ce05988cc98d318c455444178d0a105c33f4c6784de0cfa632c4cd08cd318e15b824698c30ba41c542a58db60a9436b4c5f86ba09b419c4725826e1c9260dc5fb1835317646488d11761316e2fd81f70d5626b446b86be98b309841464c578bb60ce262ac6050d8d2ff62fc84d10d81288e26d8a22949f0804527484f82a212ea1e8c4cd0d4a1af442f8909160e1fac226850d08f621943f1845f10d2202c1e889a5054a27340c485370a6601f438987b1078a101403687d30c6210da165c2cb109d26362da898c97b716c45ed49fd8b6e27f25a4c00916912db63578b6c942b16bc50a4afd8d522bf234ac2df0d2923662d888d8972b171c5fe4a598c2229624d1c06f13452c4e24a8b1295cf183c5ca49398df224e2406c0d1101923162278451118a1edc3e683c315cd314e25a852c98a3157422683c1073616845b9cb7308c5313e1e0844d0aba16c41cd8575102a20743f587c10e3e11fc1ec846301ea00b405681309897037c108830c97ff0c142ba4bf99742044a5f0c82114992ef621685b307ad2ce60cc8172952f01bc02081130265196e1cf81fb0ae9196632d86588827104c2244a558aba16c42b947f386ba0cfc0f3827088970564005800707fe1fcc5f0833e823316cc1e081178fd6208459c847e81ef30c43508c31111a0464449832d112e0d6c07b88a10a5e194c44e8a970a1a1a7c45183cd0c62112c3f6880510e22b0c60e868b114e11f407a8117067225444aa8537097a2aec5ff86ca8897171c44e835b022a23246298a5508962ef4494849d17f20faa5dec5c706b6) (ReplayFast.packedGroup 6 0x83410a8c1f09320fc42e488a3114230244524c1f9146226444488a112d217ec40d8a5497cf00945dfc00d03cf079c19c4aff85de22045c9822f047223bc57f8bbe85df22041a2889306862e4c1778bbd0e0308ac11788ef0e02003401d8bbf864604b25dec893064a1a7c082810913422eec01d8041001a2efc03a4bbb848e09344f085ad1146222464488a493430c9408481051126211c4d08ccb00191c06082812d008202ac0a9c15300e90bbe44986b70d9e0e0457f832506760424090811d023e0ce40b98247055226844f082ef0e02024c2ad4aff815a08ac34a86a1113a22be57f888290fb0d141a18309115e21f4185833b004a0ce405388bc96330f0452e8b190b4521ee458887a8047008c1dc40e581ca220a542c889150a220a5c9c6cf07022e4a5d9c6a50d0a1a1c31585df17ce1b62542c37d01c921ee460887a93870e6c4e186b891ab2a142108a7d056a23525c9cb93113d2ea6460888897272e4c5d48883017e0cac4488c7d16a12ea64cd8b2711192e4e0d88880964f2c9c44b4b738c561a025b5c45111d928f62f6821d147928265708a0915cd2d361d08466966f132c214853c965f13fc4564b2783620cb444042c38e620b0c5b1866096431abc28586da8f2b18c441089090f29092e100822d049525b63048a52911725b44454af781c62bbe186821319a1222e455888a95b322c44464aad82622aa607a8bca9387219440c87e3165e117a0d8c1b1112e269e44888b11155262e54e88a492c302e45774327864e225a466c631155122b631086ca85a70b4c62c486f8a1a2e9a3adc3390eb60cfa427c4e7194116360658a2c87670ecc2c641bd8c6206f23c1c0b911991d6e0cc815c8e0f081c4c543f1927e00a41f8470380460eea217c7e50d1231e20edcc0d005211ca0d8c015115101ae38381b10e05005644b806b002a10bc0ed8707808e00ec071830d042630320edc06b12261a840ed889e885f01ac00a81b1085e1c0e071830d189622b2217c01500d61a8444f81b103b7227428688bf1136036c441830d089a02b459341bd904224242cf8689158506c60678105026101ae035889e827331fc23e406b912e01ac00a869f114e228c350889d0a1a04e45dd88828273229c09c80f507a2226c06e850d0d4a32a4535891510be068c3f581350902011c1e0889882730f4444d81b110de21c44498ca911a2258a035c8970d3e005435083cd0e061d6c44688a3113a220c5e1842f00d622640238139020a042419181bd114a18c4598800d080e2ecc44441bd808e1e0a09cc047125e2cdc099800d12aa06f40ca884703b6222438388a5013f18c45d9406b8626045404f813900d6224a3c1c5c913c22774427475b8e061a841e68015111a228c450889d178610bc4ef875b1132011c3a3475b91060c4c08a8c2f013e04e4452889301ea25f4102800d01a2211440681310082076a3a3c3af0b8e0fc2381c6a1002a269c3ad89c3111a228c44e889b0aba11343c180470e8e258419083231422283c3814a118d921b1c62b8c68941f17244f0824e93871a8400a888d1146226444e889b178616c41e0839b189e11340c781f70fbe222422f84bd19a91d6e35083cd002a1d6c0238771136722842e383f10f562ef23adc015134e1a8445188a111322274617875b114a337c36185c5172626be52989718772160a4b0c7470266267c65847078b921c1a48cc0e10019213e4c7800c8f07224c35882f3159a2ab2035c0f500d51dc608280cd02611d6e66f86c709d62b7a0c7c7eb18ee063a3a2c77f07822d323a1c36d00e91c1e22083f28313062423e442f9232220a207c50b15b1005600a88a8880f08044d0824686f708ac1008847048e0b4c1bd42d1889a0e6c5b98a148537032459041bd832a32ac1bd4015802a227a0dac7090ed608920c7c909031d00564588015112d063e3f5882108f61a2c34786db19321682021c03b01b2010a00ac69f002a2234451889b1256122c44c889d078214340c780f509021fb43f587ef11a2200c4398aad112604e4441884f114e1a944e88a6b148a3074600840f09820d2c0da41398782143424087ef10e604e20c7c89b09162274286869f114624ac44c83c1031e229c3528bbb110606c443c887110ee1e8446887dd13a229ac2408a4708f6103c349886f11260d1457441b181ba14345568a45037a224a0c7c89b0916227434f88a3125622641e08313022a10bc441809f00d6224a04fc1b10a1a0f043588345155a0bcc5c2887910ee21d426984c30f521e843ee880b0fb20e14199848108f6337409d809d0d1e0a6a035c1b10a1a0f041898115133e027c43c887710ea1ea43c787c10fba202c3ec8481148e11ec66e85370a76101c349868f08aa12f4211806b070a0d2c3a1406b985e22941e08313022a0afc14d806b02fe01d402082d10c5618dc0c742d187822bdc2d285ad0eb50a6e07f87410e8a1f1439a86370536169204fc99f185e229428683c10626045409c82d106860d2c1a48955064a087404f87450e6a01dc66e807510062034410800d149a228410a897c813f0f0404c80ff013e115423d87f50fe21e3c3ec8307149a07b44be88a085a306c461788a50a1a0f0418986db13861b7460f86890d5a1abc31586390fea1fc43f587a90f1e1efc3ec8803070a337429b853b080e0afc25e8423031f)))) (q (q (ReplayFast.packedGroup 6 0x16c44ab439d8bca175a119c233073900c61cf80308bc716bc4d445d78d66175a2e8c215185916362d789468a9f125c598451583a229ea26fc41d0e050fc62dd858487db22245428c7287b327044fd43bd953a241450a430383be089a177c6a5066217444e842cb97260b2c1778302873b08bc11b837a870725d41de437b8d0a1a1c30286508607000c1958891114a218c196888d1182222450588a10b5e178a177c6f7142100c602881f90062005c55742cb85960bba180c5c913c20bd41178248828f043c0a380aa85eb17244f08bc500e90bbe001832d06162232165c003114e1a941958891065a2234350889d089a2fc444180d3132d0b162da82c4858717b41cd86bb10ca1f8c40c8bac842f23bc09a812f0082040c03a41ff97561192001c003134e22020dcc3cd125903fe08581328133010409a40038d3e22cc44082ef1726000c44688a3113212640238099114e1a8444e83cd089a24b445281b901fe1ac4449809f1112211c3f083ec81ff1264023892d114a2a7443888750fb203fa0dcc047093222844d985c7020a0fcc099854f0a8e1b2207fc8170932011c49688a50c62223436783810aba16bc61989c90f96222417989a111260c841b7837b133e0fb204cc0470932228c3528069130a220c35088f5079a217c4968909131501a602384991146043408283cd136624b438088a4800722cc440831305de2e4c29786cf08b20f3c44688a30372229c16580990d42227422683c100d21a3434486ad0d5e1ac418188930f0a1e943dc87df102a20fc10b88a106022294318859d10522edc3ee85070a2a297407a8003133e0f5c22f88ef12e101a61e0844d08b222cc44683cf06260bbc0348b928133229c22c88b3111a0f3c440831305de2e4c297848f113a11341e082f50d1a1a2435686af0d620c0c44987850f4a1ee43ef8815107e085c4508301114a18c42ce8829176e1f7428a8a5d01ea267c4778003197e0f62001c395073a0e5c3e287cd0e821da404c80ff060e137c00181ed03fe06b416142f591662e4c440848f113a0f042268459111a0f3c18982ef00d30bd44508301114a18c454e8b6d0f2a2a8443a87850f721f7c41f85150fb216742d1806907ae118c4b084270b1901a62b285630d220e541ce83970f8a28b43b580b9044a0c1c03481ed0587289416143018dee171459442f585ea1f7c40a821685eb15741e0844d0626208448488ed0602293460082f50edd0c0e34488210da2063a165c8a3079e16b42d885b31142229437b860f0596294c1dc83fd08762cb2165c5c50c1e160a10bc55d07362ffc49e41b988b222cc451888d079e0f2c4408b930d4a0c0c350889d0372229410b88a10b8a0e0c165885f11ea274444185df039616141f88205001a0414066812e8707228c22c88b3111a2e4c44083cf07960c0c350889d037222943528217114217141e087170f72217c47a89d11106177c2c2858307e208141ca800d07b200b43b842178736085a181c8b3111a1a9422c88a3079e0f2c4408b93091e227418181b9114a171438c82cb10be23d44e886bd1106177c25e81cb0b0a160c1f88205001a0ee4066841d02f90b2e1e0844d0d4a220418982ef17261fac484887d14ba1b6428985150c6e16441c182ca8e33228c181845917262204247889d037222942e283c10d4a0f3c1e587170f72217c47a89d11106177c0e585850b060fc41028395001a0f6408280cd199d1c5e1e0844d0d4a220418982ef17261fac484818f14ba300436c85130a2a18dc1c1871709ae2bc238bc5150a2611343e28a770e82272c04c87190f750e0e22c83cf07960e541cb85890f8a0fc41028382859723b416582f7137a03fc26b871687071d04006809701fd06e61e0844d0d4a0bbc5c9852f03710c0e4598b931102123c44e83c1111a1a9429788a10aba1c042d8839b141e2bf42f385f90f8a1d043ea83010f72331a180c44d06261fac0c788ed14ba145466b42cb90be219447687e3060506e631885b310b22db41c18795154217cc3ae87a5107e217c28a88f505960e14333807d0371085e627830506022132103c217040e0032162c39b0bda2c2463741ad835a0b12508c6c90d8e138c5da46d18da21672162c2c5070924b62e4892c941f1aec432881911b22282380c5af0e01036e06d888290fb113464347018bda21622f1c2c70be2216c4d443838d4a16cc54e885910e217cc2f188d10f8a131435e42ef868e2244177834510fa224c1c1834b06920d0c5c988810d42227438083250d3e03d40828109079a223445388a31422226424c80471366268444488cd141e22924d0c325020a224c42389a1041a0032508c44d078229743f687f111921f643ed8ae3114a1bdc50888830192118449e84bd15c22282571c3c10c6216cc5b686670cc2167420484310ac6246a4b8c4bd15c51c061a1834511260e0c5c988a712e21c02513c105001925c65c9822b045e1a8411983cd07da2264451821d113a11640568aff1142289c11d802517ce083c053834105620ff42ed8970944f2bfc4508a2712fa229257fc5b118a1289e1e0844d0c620b442d985a31142208c41088c9107e118c513866087db23bc24c8047174604d40998075014a10fc1f6800c85df0d1c448834511260d0c5c9845911021a841778aff064a1a7c08283cd177e0fc60f686a50036) (q (ReplayFast.packedGroup 6 0x6f210bc015114e0af4449825f097a29ac42f89091592085a12fc2bd002a000c11288810d9e0e040d8849505be222c00a888d11260bcc1a2806903da08ac0f5825304be218a15ec8a70d4a00541128765057a12f4535885f12122a7410b42bd802a222c44080030d9e0e040d88495044a23dc453869f057a0cba16fc1b911ee0032112c0691102005444686cf070206c40018495114207dc444822509de1b2c3108b10844b005445088a70e02085e45188ab0d3e2242034c0151116220400186cf070206c403484ef092a23dc1128217008e003416f82ef114a027c45085c70f550bbe2e489e1131d027e44080470006005444686cf070206c4277849511ee085c006822b05be101c04f42df83862e8a112c8810006005444686cf070206c403484ef092a23dc44c86a1113a0b7c0dc869f001a228c1158205078225f40f588a504a616cc0de822511260bcc12fcc491591089603486cf070222040d882df000613bc24a88f703720034102897d114a2264350889d0d3e228c1e085b3045607ac0de8795107e211c44482c70d2106f6318822b03ba220418980030d9e0e040d884ef092a0d0c1a2834b06921da44aa889301ba042408f811d108e09a44418247111201d415f809300ee154c55b87310a0e1db43ba82250b4606f4412877910e6097c59d86d685bf01a400188810d9e0e0417782df11490bbe0d88169892a05a216fc06905be2284350889d11320bbc44986b1077a218a177c88100061b3c1c081b100d213bc3b488a100d20054446888100061b3c1c081b1092a13bc47b80e1001a211c04fc889013e218a16fc8a11102000c00a888d0d9e0e040d884ef092a23dc1a2889302d21a7c3b488a51146038404f800d108e222210bc0e10761077e37b8ae083730edc3b8416989de1bdc5874069802a222c4408169008e229c3528015111a1b3c1c081b1000612540dc83af0b8e0fd421f81df11260bcc03486bd097a22da0efc32f06de1d0a0dcc8a702d206e44504069910205a402388a7002a223436783810362000c24a886b0f1e0c1c05681310d3e01a20dcc8810d9e0e040d881b90d3e229438088a282d3000c3678381110205a444181ad962606c20b4c0151116077c4408003002a2234367838103621254350869f114622742b48741114e1a940d682170d7a12f447b82bd11260bcc0b48785060e02b423842bd9102229c36783810362000c24a836f06da23bc03a8041026604d418e80e105be00341028bba842f22043528015111a1b3c1c081b10006125442f886b0f3224243d4878f153a22942e282bd11260bcc19989ad026e02b40b18385057e085c6038249040a2a040064217845e08ac18e88ef042e2a1c00642bd86de0db44f088ef00ea01045248132835b077c4408003002a2234367838103621a8434f88a3113a15a43a088a7065e224c15e8963097a05a43c289ad015a1da20b4c96309ba132417986a50f3224241998331148a1b6454e8c0102d217541778a77135a1e9c0d642bd802a223417988810d4a1b3c1c081b10006125442f886b0f3224243d4878f0db22a7431588a50b8a0ccc19889ad02c6094c0568385057e0af4117822b0e3323bc10b88ff02690af619282bd049e042441d432f892a0cbc38c41df802a222c4408003002a2234367838103621254350889d062622843a08899114e1dac0ef89d112d21f24444886305c216c42df889306de0db442388ef00ea2114020844314be003400f813483bf005444686a1113a0c4c45087411132229c35281df1102000c3678381036212541b7836d11de01d4020832102651dae18988a10e82226445386a5002a223444086cf070206c400184950ed625a435e8889097a218c2ae85b10d4222742df889313421dbc423822f102a23bc2ba8845072a00343b8c0e108ed1dae440831311421d0444c88a70d4a005444686cf070206c4001849510be242452285070ed61dbc0efc89310c616c40ef476f9102000c367838103621254453874112122914283876b1042228444c832f0d3e228c60f877f043a26823b5c82d11391d063b287408ed31254238476591020d1c448834511260d0c45386cf070206c400184950e331d9438c8765177a0c9410a8a268ecb08ac1028bbc8ebb18c42d9859c8e830d0c1a28893068e2244440869f114e1b3c1c081b10006125460f884713421c6611788ef108a330c0064717805200320dcc499008e1a8434f81b88007000c44d45bf8d4a077c53584bd13a217e45d7896905e6157426487c70eda16fc40a865b0e2e07cc3b28b0d027a2a443e84717902a1e144d68575015a325a2dfc79910422424198877f1802300a0efc2f30aba217c432879910422424476881906621dfc60084550cb6077c0da401585961b3c1c088811136038c0d88495002a245c453401591020b2c44d801511220d1c07188cf0d9e0e040d8849501c611c425e86a51142331409a86bd034615242a3885f10d624243d486d9070a18ac15f8717114a2ecc34185ad0b7e228c2ef855d16ad1c5e35288d300d731cc444401585961b3c1c08881113601ac24a801487ef2ed436240eb81d62f8a10cc0df04320c32196c32d11190a0625e8a6884bf0fdc2fb805304be0a020ffc3a10bde07fa381cad911011b462dd897e8d2318c451b4233889a231205dc23b046500c605d80308baf) (ReplayFast.packedGroup 6 0x227a37ac6f5113d073e0e7889e8df71bec44f44938926227a400c07300de2002375c6eb0dee2c9a4d4c609136916e630d85b8934f1be44bc4967892e259a4d0c377072118061748a428bab1754300483b8ce22b92091c94f045e048c4a8446587361194347883a933f083c147499b84421c2a4c5c2f30d5605f40ba84bd1525261615c8234930317245cd476991a2232426d8bb0886b080c1168cbb11b91016101830c874b10141d28769086925fe116883492fb171c4fb477585f21dd204cc1d1013125e617487d491a7254428a894f06c628cc096418f878216cc2fa86a513a218c4645885f160a0b041648821031e109c4694967875e085c102821512cd25de0e089d88c0b32ec37c82e90c0a18f433f47d185fa1f4242bc95906750aa61ad833913e2211c5ef82a913d50cd617980cb019202e442e8857066925d61c3837702120c924b9c10900e925c618c85a292df08c403a432d8782297460b88d885ab0b8c3ea81c105a909a6134832c8eb70b9c52f437d8016098c1be875a92af253c52f89591061252e4ac807513460e2a4a3c22d0b5525062888ad30a6d24b62e48441171d22ae32283690dd1228e3468693143910be26685b5073617b450b842e8b1f163c455488f8b1e223a1f8c3f1114520d641a88a28c97163c325437b8b1e0dea368c6d11145092e12588a2923b282445149199376228a48bc9fd1145241657388a28b7316e445145878b0e228a481c9e3114523fe4f388a291f727d445142318462228a2d4c5a9114508b611688a28c87190c451463d8c7a228a323c64711451a5e34b88a28d3b1a7445145bb8b76228a2e0c5c1114516f62de88a291bf163c46f42358b1e08d22d5c5ab1145190632088a28b4f169c451464f8b1e193a1e6c58f079919462c786508b97163c2e543cb8b1e0f2a2dbc5b711451a8e2c786a2885f0e6c2668c7b085e117a47ac2e914f10ec626283b0844f0f1466d8226865f16b41ca83bb0ae2170419748ef8df22502469c16914ed23163ea838f05ce2562460c6ab190522ae15d8650821b011c08688ab12a2253a459c46908da04d229dc42d174a21bc28684d30a7633740d38b63053a199a092c94f024a25422eac5d50f8d22ae2488a6085c70e4c1c782e312b10b1e35482c685db0e3c1c982ed12b1223e22080710b921a145e88518911700ec5fd461184561842442c48b08e1216637586c48fe71ac448e42ef89b6306a0b9c30b06120d7c0b982ef0fe52156267895e908f0e4c1c7836506ed1dbe3f1876e908b0ccc47d86ba907717b42da8570906b011c2e0824c8767171c1d9482d85e61ac447647e189aa2dba3eac393071a07444ac47d18d620ccc4e2813b027a21523e6c1d107251eae5e68a728f5329cc43888d114711e9e0fb895b060e0e641cf8785161a309a06bc0d715dd0ea61d484008f4b222c44b477f9862220209cc7eb121204e23bcc6b110691dd635588ec8e67143c09d84810fde1cca3b8c1ed03ee2214128476f900e240a3b6c0a706751dae58a86be8ed31eb43eb47659192234454c474388821a1236dc50d09010d561aa8333030e1b6a3a0c5fb138505a6316816886a709bc19c42a386a60cc415186d88e3317b460487c317d518961fd83ff0c491c061fd83ff0c510a7636b86dd053a2cea35ecbf902611a7e0c981108d23206c2bc4679814a11ca305c60b0b09162e107858a8c43012c0b7461f8c42329a0d6cca10359184610282488bff315464e45eb8bf607dc52a45d583f62e622dfc3a116e90d2626584bf08ba0d2228cc44113b510e60fb8a04883b132c5a6440785e20bcc4474379832a0de20c5c18b0a310ef64cd8882876f25d430d85828763113c2304385899e05aa1b7c61f11110db6001822506971a6c454434995da15d217ec2fd04ae2712196c22903d5008e20e802285972dcc36b400380060cb448382ca868f170c4da434594e62d42197c55d114501e603c816e8657218c44842cb8596226a18ec90711350bbe2ed833e85bf17fc2f587cc858f13142278a20844b0cac44841df83ee00520d8c06d0fa610e20d6c6110b0505a62b1859c80d301a4238409f89be11da034cc9101aa003200ac5fb1461000e3678381002a223444081b1000601a404f88a5035a077c450816903ee10f444485c912f1077e27781de835b027c452806903da000c0d68225057b0ebc2e18588844b06b400a888d013e229403481ed110222840fb8889008e17244bb41ad813e229403481ed11021b3c1c081b1000612540d685c512a60af416f8585044a092433c867b13c2070c2ad4225802a25bc44641ad802a222c1128893068a228444c88a71102005444686cf070206c4001849506261a840d68863113a220c2d885be857b13844c04225802a220444686cf070206c4001806903da22840fb8889013e229417082251115097e26f83bb08360a42112c495108e06f438c822f198a091a0dec0d11231027e03481ed002a000c0de8225042e228404f888a844b06f403481ed1102005400188a7008e085c4508701114622ac2e089731121085e2e3894a837b08944408003002a1b3c1c081b1042e13bc56a8889058e06f444584ef11321a8444e869f114616cc1e08795107e1a420dec2251102000c36783810362125410b84ef05be226403481ed068e2244350822b113a07ac43183c10b66))) (q (ReplayFast.packedGroup 6 0x4d409c810906ee2a6c431802b004a02b409c810906ee041407a81ed0626227445f800d11520f0444681dd040208144c7850d0db6222445085ad0fda1fc42ae8745102e1f642b9865b0b3a173c31c87a705ee06d20adc1390642010a0a3c00d040a172a021c02b026a00940848377020a07b44318043149a1bec37a88a5114e22a40068b8b040a228209cc951129e04e4099802b12a2253c09c812d015a218c44e869b1152051c24a889b02b60c9410e823715fe29341c888a1114a1bec10788a7031e22220adc89d028e125444d844d005625444a78139025a1a6c45480ad03da218c1a1836306b601dc4498a49114a0b444508213041e0814446888913560bcc44183070f0a1e343cc871f170e1f420a3c02b12a2253c09c812d0d3622a444e83cf10c6126c617846b037a037406888a5040208144aa888911420d0c1b2835b0f5614ac0ad88a7146a1be41fb4139805608e402083630649048e493889882432bfc44c4117808e1264099402b8056211c53a81228087045c1c8402b8d3622a40158043045608bc02d86a1113a02b409086fb15261a5445788a6824300ac021822b045e016c4a786a1113a218c286812106121be44468a930d2a22944418c2f03fa22643ef8047167e04e2090c8a70056010c115822f00b61a8444e83d11525045e5d1837680b7253c04c8973025d010e4ba824700820d8c091838a80731bf4452402b8086011c0158975048d00ae021892b124e11344318499008e049410e822f0456045c07a81050212048400682f506ee01d45ca8039114a01dc45083e1112a00ac454805900b61bbc4418889114e133c3f0885f10ca1fac41087e308fa2f1c22f862d0c6616fa08bc22b043a1134431869b025a22a46648695111a220c0fe87df1042165c416889310660d6c1e888a70df222941c583390eda271c11e82b1001a25b4450404380860d8c1c38a9880872abc1918aaf045608bc10e86a100860494431869b1152226424d889d078206f4617812d0a2a229401d823f00ea1be400688a7028e02ac4418155147226a442f8be11141010e0928863091e1bd437e84950df6226444e88a9114a226c45383c10d4a16cc31881170fbe238c557821d045e08ac58c80f5008602b4469812d111a00ec064800d028e220a021c89b089a226449e84611142136c4418695025a010c11f88f0955f25d41928127048d238e431834306c60e1c5ac804111c52a66020831f048d14a625a8528952706f444d476589b61d92209c88d1126229c3e487a2881b11dc209808d02691026206840907ad2a460e981c300e92a160e9843f0ab12a062ab8555087a127a53dc493087a156a53cc49509de23da532c49914c929de0ab833c88ab115407d847c8da70b6c65d8231049114de03e81b70a6d174e48485d3078a2c1c3d786ad0f89174e36988ed0b2e174c1e287b10f8d29d616b894e94c316ec4f289470019261637c89da92fb08544be407d80fa14da2cbc9090fd61434347847b0d12165c583467f85d2180437c867f008e263c4c24a53808e125c09a4a4f8df22b8203ec07d0a65293637e81d5072128c637d8a3094930ba452486fd0719292637e8a10948b02b46094a378b5628ce34e83c882a7054c42b4a3194222812155c2ab046928b637e8b028cab108c32a8b52944f172421e83f4931308c44c441c79192205c58040cf819e04144694147820a03340e3814700e91e5627786c4822f18c441081170f2a326c2d14a2592b20ce250bc365021e0c92291c1c50a461562447c2eb111d243e4d8890f1545198e2188662942b0e341c789a306ed28461b181d7108d283e3cc87d0941304f409f88c6940b0e341c781c506ed27f614b828f010a260a311c3fb07fe188a4fdc1c503ae01d24ddc5c9137527de4f08684907320e431d49a992a6328a45bc4e1116d02be09e80af02d51ece3d987fe8f5b0ebc4d489f30801020e04182468c1b1eb43e3426584ca183414749f5910a23dc35e49eb949e226a4f1c9e31101279e37d86cc93c70bfc07b49db85d20e324e5c4cd16dd272631982c10ccd270e0e2807492d7084c4b549c1845a09324c8c44313211b3627986cc937b13bc2a8843d0c1e2c3a4ddc43d0d0d26ce27786c8915712640ea855a8e67069c39942c38b6a0b0a422c6ab10890a8e35882a286ab1ac41aa41ad87f606b221cc5f1087118062e486008eb707443ad489f8de622aa37fc5c514e91bae37c86ea8a5f14bc37f449b8a5e126a24ec52f0939076629781d88a0714bc28145018a5e1402250c52f0941111e2978446888b14bc22245298a5e14a2295c52f0a5515662ac889e8aa7154c44f45578aae227a2aac555113d15462a8889e8ab7156c44f41d383a6227a0ebc1d7113d070e0e1889e838b071444f451d8a3a227a272c4e5113d138e271889e8a93152444f44e189c2227a2a2c545113d07560ea889e890f121c44f454d8a9a227a247c48f113d1236246889e8933126444f45478a8e227a2a0c541113d152e2a5889e8887110c44f443f887e227a21ec43d113d148e291889e8a4b149444f451f8a3e227a290c521113d10ee21d889e89db13b444f44f589ea227a279c4f3113d1bc6378889e89e313c444f41cb8396227a27bc4f7113d14fe29f889e8dfb1bf444f45438a86227a24ac495113d13be277889e8def1bdc44f46ed8dda) (q (ReplayFast.packedGroup 6 0xc8e0eb86fb07210c4e375831285eb229c4468a3105ea0c8637585fe862717143078c8d0d0d0bde05e82f30aba07dc2d883070062283c3c242f586ce09ce454819781ee22920c7c3c10c621b7c43b88750fba1f64139847a81ab043c446811d007e218c093818f1112065c1a1836306ce0d6c44982f305ea03540df8a1084e71a3c3ae41bf86ce22a4352835b11260d0c35b86fd114a06fc43c88710f42234419886bb04a6177c4cf87c881ab222435b827309aa220c5a581cd00ba14bc0be80d501ce30f4100883a85eb0d6c1b38889068612f413984bd06ce22a4352835b11260d8c1a184ed09c210044b1885f121206fc36c88a50c561bf42218a6c84e7224c454896310be24241a24197832e224c35583250d421a6c44e827311510b462a18545072109ce1c6838b0346064c34f8aab04e6143448a84bd08e2301425083e107c6093a139c54d0a9211c20cbcc3f0675063e0c7835b1881063e0cb88a10d422274449818f06860d8c1b388a9047a22942e289ef046e18442508a730f5221c444188d1193e01a211bc6fd046d08f64c988c0846f171422186850d0e17642c7418f864a224c0cb88a10d422234440818f0b8a0924603824f03da32d411b804901120e2a11bc9b514b20ebc2ef8603180a1e8c20080bd03cf13a4441418f864a1aac44e88a51182217c484869b115218c4583818f1132085c24983af0cf232d20dfc34306ce2a8c454419796a222340cb81bf064a03d41a585fb0aba14340ef89d110be1fac48484810b2a30720dfc34306ce1eac45441978d3622340fb88a91716292445241478dea1bf44548b8b1149043e18e811d061222fc350889d0426228410588890d3622a409388811332220c18580a5014e0c944f8834311261ac45ee88a714622f0c0d58bd2815728c4453403f823a051c44c82bf10c6049c17482dd06ee0b9c452888903ce00fc1158237047a0c244468197114225f4006810f0b0a085c30d8adf0c1201940aa80ab01de31a40df817a832f23341a5403f824e218c0a3889903ce0ddc1b282dd11120ba445282e7057e285c19281970d3622a44cb888d119a22842e38cb5049a161401f8609001a07ac42b827283cf0d2c453837706ca0b7417482bf11021a940f38325046e08f417a88a10d420b4444e42f5914e2fcc45242d186ca255444488a5114e17d42c2821712fa162444d800d072a0eac22689ff0c4e220c2ed88011816224c44683d91181079e17482dd06ee0afc191810f114e22945f988a1196a171c126803f0b0a00342c481eb0756176c313414790c6047417482dd11120afc45286a1113a051c34d88a9185e28c20a3c8a50b66229c2fa8c8b069503061b2836306ee292a058c8a1111a224c17988a90ca6229c0a389d10826158442f80c101621e64484870d05460d5438941b58f1a1e2c38f88cb1759056e07b88a8828f228432988a70f9230442b9413983fa032447c4127801e047608e8896824b147c2718556823f0644055411d80060d2a086c40b094a04263e28b88805324b401482f4820b04fc09d891a81bb01040e98132819f00ec537405b80422042021c6a517d100ae179871c8037075424a8134801f003c44c80430392006c06e8a528037010c015801b117e223465a88a110c615740078899021a227444d844d00b61a540f282010c0222244528c33102a033c1b3835b115220b444940cf90c600ac00d88bf111a32d445080431136016c34a82011112003c44c81e50c02229461988150fd6043444e844d12aa041407a8bc308f9016e021800f1132011c08f810906ee0c8464040438056006c45f888d196a2284431855d001e2264086889d008e07b444180cf1126016c44d8a67089a032408f89ad0f0a1e34416871f115207f41b3804280b700ac00d88bf111a0bcc65a88a1001e2264431845900b602b454981e504021804444871d1149016e0078899092e00ac00d8cb5114222fc446886314a6016c0ea822f0c0222942a7800d0d3608044548bc311121ac4619890b1585033e00d800f113200ac0678717001a04740128b16823b00ac00d835b110622fc0078899008e299c08f811d0695047e4a8894f025904760078899021a227444d844d0056006c45f888d01ea041428681fd163a11f2082c0470087075424c8042819f0d6c0f3802a8037003c44c810d113a011c01581ed019e2dfc082888d113625444a78117025a02b406680a7110607f43f4878f135a27c4449400f8d420f3c01581ed10c60c4c09c80f5020a04241bb801b024a049c44e88bf0782223465a88a10aba16c408e889b092a003c00681dd0402263c44485cb153622a428686db0e8a1fb43f888170f7e1f642b985eb0cb610242ce85e9114e18e458686f91292269c0da888311260bdc05a813d0e5d003e1a5802b041a2224007801b10c607b409c80f5113a041465a88a1023a226c24a88bf111a0f04092810906ee30bc36d88a50fea1fb43d088170bd6229c37c8949134e0e44441889306860d8c17980770fa104761e08a5d182e2a7a00dc01b028e253c4a68139023a07240ea81050056218c44e88bf110622341e083cf0d362f0c454829b185e226c45285c503b5006e09c8105079e00ac0f688630036047c44e800d040a22846068c4f1135051e0158135004a04e40848377020a0f3c431815b05a200340a3898e85a3) (ReplayFast.packedGroup 6 0x222223dc6131111117e34e889c853f19a414f865e86cb10f41b2420f8b8e083c5cd41bb8e6a1d7c0dd43d9889a0f644e6445386be29da20bc90515c2213c48e440986a21b7a187c3430719007e103830f040e1c1c14b801f00190fde21e88aa87eb1a942fd86be87d3138c1f2c4f308010f8e65e89b50b0632841f0c63d146d0f665be87ec879b221c0fe43af8aba2b3456143ab841e22221d3c685082e02362238c8d00e202341cec98f04690dee2b1839c8313143c0c44367887a1bc42a84365952215621b1c50d12121fac58382f50dba1a3434585d308f50d6e17c835113890d1e26686b8868b17b452d42e585ca2222192c70915b90c7e2ae839b074208ca11ec35104790c4e30683a686031fac22988ed095a321a17dc70d01fa1c4a17bc4ab094e14ca17ac50b16650b0e25f845e857b117c154c451089e231a139c6b106660bf4504426d995e111a11dc78f102e2a3a11bc2c913a508be01f822b85fe1dfa10dc231048d085e01f8890842329d446241bf86ee290a0cbc2311485056e24c81d50269051e26a895e824f06bc0d382cc8243124c45b405b808e016a08fc04112b10476206855a80ff198403f865e82230bec5b5410f8dfa0e3c087838c8127075424c86a1071e0e4c1b3836506c6024c5428c530ab5043e0e289d881df1bf44dd407f80fe0b32062c6fb136502f6379889f13f6155a05dc48708dd01f628586af081e0a9403e8941036d02c6028804f05f21f42055c0ab066612a4258876a81571e743cc87cf10be129c35f40698c6e096c6238762807f218c08e80b1045e00fc03489fb017607b410988a10156051c42340bb861200fa034c03f0162218c09386a1079a227410e8a0b0612228411c823b0422241c185889b093a02b449f812080b7171c128403f8d36049c431803f023a02c405d889b111a08ac1178881115202f402d85c5018a226418f80d501de043c350889d078201a2087c6eb15c20dec27c844681df035444c85c511521a8444e83c100d21bac1c8809106f501a645386a511022274250850d179e220c5bb8068818b171405d889b075e03141b18045088224b4073c3f509120f32062c0bb11360ebc2e2822f0d420f3415e83470472183c3a383ef114e124c33b80c50721035637e89fb072103164408b910189016e44688a11152226c115822f14920c8445380d500b60316062888280b72e441c5836506c60c04022844100b6238410d40d58aba226c44c8325111203144418b9101ce0e2c1a1836306b601744c58892818b06ac5e18bb8817b049c431803f023a02c410e822f045602ec05e80d5114d030607b8880817b1adc05e835b07160e3429789fa817b2294454889b111a220444982f3179222840608883017a031442f886b0f1e26b40f6821701de2262062c8a9114a2f2445086a511361aec4608a3916ce321426485df1112083c06288990b8e2d92062c7c50ffa22a445286a50c6216cc07787b9018a20ac41287a110e60a8c1aa8ac31236145c2188b68818322a44528bc911421a9444d8b9101822264077885f0d7623042ef8889041e2b92077c8a50b6622a43188821018b168c1e08b508183039c1d7847501ee13c205dc88d045e220405d88a70182229434d88a904e627ec1c58a1106860d6c44982f3047a06fc44440c18d3622a405d88a704da292205dc459111a08bc440810f0dd6252407780bb1112031406083670221031634d80c50dd60aa444980bb1112056c4a4888308b208bc088837b0722024403a8193032e22843078585023e32d20cbc2f303ee04e45a8415b85e616b42e485c5113222842ae839b02b5044645486eb0552224c4a4888306860d8c03b888f11320bdc45085c515c2183c1bd8415135d02ee51f861715721a6c1b189fd012202ea087c69b01ab2204117831f114a22a407b80c18df60c8c4e183908107083c0418c448163218c01f811d021e223406a889b024e27ac0cb8881016203044528367115203dc51840c186b6224c179836306261bac4f788a1113215742d8839b02b622244ad8ab90c2e07b44fe40b1911a0d6c44982f306ce0d8c1a188a7016222640608237114215742d8839b12b607b412482f5097a044211bc5c5046e09240f686d48183229c45486b1114a08f455182c3111221c445088d10eca083c35d88830bbe23a2058c35b06c601dc1b380c113de01142d685c7114a091c3e481ed01610c962d881de832f065c350889d089a220434d88a9064a03d444688a716c21a941c581cf17e2220a0cbc8810d3622a4446838d14621bac0cb42f5913216b445085cb0aba0e6c0ad88891272229c08884cd1491056e0fb895a82231aac44c85ad1142172c2ae8c5b0736194c2b78c1512b6113c22885e70bf2175206ac10f023a00fc43181271102035445382f502b60c9444086a10756064c34f80751556001c1a28c350092091c08886fb09de1e54602841b0afd04460c981d9022215f448043ab8d3622a444683910dd6065c37d4345864a02941a28249048e0f941f44345864a029450b800b000e22041a283ab043626d430d87ac87571a6c45488ef032e28c21a2c5c704360e2c51881d909fa2cbc2bf415b91020bd4453888d06460d144f788a50d36056a1a2c8a7064601bc1928899068a044635084a1155604440038c0c868b0c8c18988a50d421a6c44e8c2f1151))))) (q (q (q (ReplayFast.packedGroup 6 0x1b522bfc2dd0d410cbe2b4832e81070b74041416f899e05ba1f2c6b307c90d162da834486cb12641b242c3889e0b0a1c3c38718c50fbe10583ee8a3b0bac36d405b8426016a077c2e901dd0ece65d8988855b0ab4357430389c6147210ac21507650a861508302844b089444b456b8c1217722a5c07b114913e627c86d08a43031c05a88c68a3f1bbc5f288a88a3b1bec3644519929e122c0de8cb282df02fc0d5816e835b0ff40d644f388f20f3c0238123173613ae1bb81c101fd127e46f829089070b8465d80ce830b10542224101830a0402238c6f1115110ee58a86ba87f31484454412585d21bf409243f38546146419943ef85ba0a32136c26d0cf90b6e24a82da840f244c103830882fb05f444143e985f21f3a1bcc4cf099a220c1bc88a687cb17a461543798df2315437c8c690d910dd662f815281cf039c1f743738682224a1b6c4eb110509d630382dd04ea0a321b3cadf0f290cb627689e884bb0cc4199825d027e0fe216dc4e108e1095e32986fd070631aa0e9c51d0afd06d60da878d0f161c7c465856b0aed072e11885aa80f701ec37b84e30d9106c612b825b118d0416519894680f7041403d8383115104ae548848f196504960ea8392820b1bdc62a8bb513ce100205ec881007e30c2047c33106660954082407b811e01ec28f8bb480f7049403d86f7017a26440954125811e138c5da408f8906072c03d81b103aa120c37b812507ca1bdc03d808f036202f429289d900ea1a0c37389ec836301ec2f786f703a6023c4fd82db017a06c429289d901dd0b6e0e986f700f6023c4fd812509060f920e9c483039710ec42c84e3080106c605e855b0a42127a047c2db150501ee03d808f09e62162047c483080201ec271885880f701ec37b8bb50a3e138c4de83670aa2226c44c8423036101ee241807b0a3e023c30a8400811f01ec29f885880f701ec211843d0a82023c24a8899113606c637b8ae10d2e1b141f985df078222842ae85b1196d04ae374866d0d89023e34c807b0dee15042a589b3150101ee24186f700f61ba4322808f00ea04ac2a28191148212ec200412b8dee120c095408f8dee120c095807b0dee1ba4322869b0d2e151404780890d8a19ac127407b912e01ec37b848306da22040e9812b8aae04941f2407b8dee01ec4d9889a80f7120c1f486f70d2e225c1b68881093222641ba837315c2155c1568379039604ac371868305320adc44183f30d0a177c2d6824703da22841e0844d0ca615741cd832d0bae2acc55884d900f6224407e81b089071bdc62a43f38d3222721f5c2d707150b4e09a812d09062de2106c20d05a50e0e001889681d303a4441401d87d60fcc1c1801c85bf1aac3ce886506620ccc35f8255027e04ec16f47318d2e22a22b5c68f0ad6118a152c2a510711c76266874087f30fe43bb46ff808e290c12582310dfe003232cc1cb110509e613c85110cb11c66286863103fa0f340d787df0fc6069c4848807160e27543fc835716751c5e02080a5152d1c1e428833e831b0b741c9407f831a01fa380c5df0bea0eac2c246ff929e0292278c4f111051bb62d787188dbb218429e8183036d073e0e788828db717243a142ed8df61e52087c6fd05da043a2f7c6ed0f29083e16e820e81bf037c66043f78dfa0fda2bac253051d11ce07089df0a9e11cc0ed84df052d087e2ca86c683c7087c0f1451982861d2c398446d85e2224216fc73705bd0bb64ac81d705d90e7615b839085530e6c154424f873a093a154c0c9055100a60378519125a00a45f6402788da009c59540b788a202dc23043498ede29a218fc3a3063d0af65608579126a15d42f783490ac20af220dc41b083e11ba312c9311111083e1078888803f007c44440cf819e2222041c083111109de13b86248db3311444446d591aa2222368c8ad1111099613288888d5f27f444442d585aa22221bec37d11111a864ab88888b0f161c444424b8496222234fc919111105ce13b817285c70b8c444469584ee1c02169c2d31111187e30f88888b17162c444460b8c162222346c6ff1111097e12f8888840f081c44446798da2222233bc917111118e663a88888c532a34444420984122222225c2770895189e51f8888856309dc158461d905e222230bc8311111184e49c8888866f0cdc444461190262222306c9bf1111181e49988888ba709dc4a2405d80ba2222143c28711110a26144888880cf09dc033426784ce22222e7c2770c4d0a2e14588888b7f09dc314405f80be2222131c26311110b7616e888880cb09dc032427184ee09c214ac29511110a46148888885270a4c444406180c22222147c28f11110a5e14b88888b2f181c44445958c2e22222c7c61d1111083610688888403080444442e185c22222105c20b1111006e662801a8aff123c2aa42a98d56136c23387e90fc61e3c43282a9135915f657987330e2515b64ac838a8a9b02e4544450f8ab2155420a844885530aa42b6893a85531f8c43287df03e607ec35582f3127623b42f385f9055109ae61b89c6845308a413581ea8a1701cc0e08cb289d3122c264426184c22222264c8f7192200321e6c4cf0a1a0f32108c2110fa912c60f981fb10b912b61238249008e172a146c28d111112a63568aea814b04cc0528134894f07541d6ca2d11110e0e1d68382894b0be4476448995aa) (ReplayFast.packedGroup 6 0x1a5c14983b285bf17ec17c86ab017e136c16f86bf0fc6217c3cc833104b62d34047439d846214941bb86970cae0e32154c2a911310dc621f88aa86cb011c24c8b47022d0b6621e82d913750ce64c38a5284771fd411d87ec85c3149408942d9804e1542168c1cf0d2e0d841c7412f89e212544c3812e80a7136402983970816109c3f1841083a7138c0ea81d282e71b240b986c682bf07240be812d02ea0db40af42cb93b21f3206ac2e901a90ae62f781c9071e0e4c1b589d8856f19542ab406189f601840be42ab90ae052403a429383ae2c8a13bc2e70765091613b8500848721440ba419f86e2067a120c3b307210086149828f0042018a11fc69703aa01041d9839105d20ddc16b82450482149434c864b0b0908a621185310595089621284168433231c50486b50665080e45288a10b6a22620e1c05f01b205f20cfc2610671067600480190556222a0cbc197129d027e04f817c825f106c26f817c825308b4585410986a2023a076c5250d31012607e8108804f009c335866f00f6107c2ec8049033a092415c803f0802138427281290c8208d40058009025e16fc46788f100b603b2097c207044a27ec1d641298bb219ac337807b033a092415c86510b4d012601f804881af0aec328824f00820eca013c03f004e01261ef877e804f095c03d841f004e067402481291302035c25385bf0b8a2d5444588f081af107c01380d707061a6425a8400825301ec20f8027033a012417082d90cea16fc10c858916aa0ee420084b506c9035e097807b083e009c0ce804901ae0b8416c867513c219ec2df819f04320d942ac849511e1035e03d841f004e0124094804900f6107c013819d1302094401d840109c223c406b419d842616fc105412f8092009c20f807b038604a62e280d78b7e081a024c027025e00fc20f807b044a1bf4174804913f6151c34285c5025216fc15b86268093072c17486fd00f60e441d685bf0b8a084c6388049056e002411a4027825e00fc20f807b07fe165c0ce839d0efe089437e82e901aa019c28280270a8a1504168848708d61a1418682430d3602541d940d5839e0e4a013c03f073a089417486fd0efe180c013819d0bb6165c20f84f101ae019c0068203009207ac1148673047e03544fd80950ab2067c03a43df824a1e921d9c36b06d201d21cec125046109c64538899114222341fa881b0bd508c601f88b5112d009e2e481cb044a08c401341cb8b9210f437e8924804f12640238a65004e289a0cec1cb0ce619c400383ff007e107c03d8271044a00ec1ce819d0a7e125424783830a0a1a6406c812d0336044a0cec225000e1564543819d02260e0c1fc439d844a00ec00386590a8a141407086bd07061772138c1cb0cea19c41ff803f083e01ec1c981cf03aa1414612877e83970024097803f03961bf41748685180e151c1ce823483970ffc01f841f00f6089401d81cb0a8a150429f8543092a0e0c34286990a0a278406c819b02590896112888083970e0c23881c301be1e920e1c1c3039508c60e185490397151c4fb412f84ae1cc4118867b0a8e0e4c1c14103825e040c08380750792072a118ccbb0d0a0ba41c140498d0a094422180488253172463885bf00d604a43034155914e227444086a513fd007600e8730812310040aa8a8a80530ffc039827108a5007637c86c7003a024437c82e907260e340ca85bd04621a141ef83b3005108c632185a913de01d2014c4410cf6257403a401d803a1be41db8091163608c424e802900e9127617486f9130a06541c9401d8df21b1c1db8091163616f403d85ab0cda0074300869d093902461db8090882f17f4269805307321cea1dbc6f90bfd0cae1a8879912120a8c1ad82fd0ef2096c384883684db01ec20b860f0b6e0edc31e826c843f0ba430a40918c0a226410f83fb0df2247403d88a106560ba40da86a1088e02441c941b585e20ba403d889b07361be42ca86a3036a18544f541b58b2a07dc2ef81b513391a8e0fb80c911f2280210fc6f9111a00fc10f86c90d8e0ba4185839302520e340ca83b302e60dfa30ac1c90725181630284010df2185450686a1997627e223bc9871109106e4c384f108ed01fe318885f10ce208448487db11762b0c03f8a9c867f098c1be8151067d076620d8b10807b00f406c813482c305840ec450182c21402281c1610a0503b60b080ec81e30584078406782c2019a031c16100c505760b0815c82eb05d4441417b82f6220a0bbc177110505e60bc888289ef13dc44144f589ea220a272c4e51105017602e888280bf017c441405980b2220a06cc0d9110505c60b88882839b073444141c98392220a27ec4fd11050336066888281a7034c441406180c2220a27dc4fb110513fe27f888282a30544441414b8296220a0a4c1491105053e0a78882829b0534441452f8d9e14ba1bfc6cf06fd1a6e36786a28a571b3c295464f8d9e193a328c6cf0ca11936367864c8a5b1b3c29646998dd222a2292c52511511a5e37a88a88c931924454437186e222a21b5c36b11510da61b488a886c30d84454467d8dc222a232bc6e51151191632288a88c7f18fc45446418c8222a232ac6e7115117be37988a88bd31bbc45445dd8d3222a2119c68f04650bae32b865480530bac01440ab8d5202aa034c6b300d11536064854c896307dc25843fd87fa)) (q (ReplayFast.packedGroup 6 0x160748231008a01e404486b7073a228448382dd00d6021444d80ad0bde133445287c918ba20140d9800503562cdc02b889306c20cec3b68617003e268c311815c80af133462e880511ca1aac51d871b058e27fc43583a30eaa06940b7851b0e5a015a002c4cd015a0bfc1f680e51126077435586b915f628ac43283a3089a114440c889d000a2f6434e40e9808a21ec03c40db81b621fc074806a80f3101c0e6888d110207fc118821b008a08c403c8893024f0d8430b819f129d01e61188045073a022426a88a10bda1b04434880b10ce1f6c35b8381113609d403c889909ca10b414f81270a7901e644d82f305ba13542f686c110ca20644358755008e24ac03c81a304fa003c16e8bd903da091c46f828d060a188203cc047042e1aac16e84d50bda1b04432881910d61d5442f88210f220e045298133015a06f407a82010c1a091410e855d0b42167c18d88bb077e0bac1a78a19059a06bc03c427d8b82065a13ac231008a0b7432988a10b5e080c1228191046708040de421b843622920ffc881019202241ce84d50d6e011411881ff11260d8416a85ef0f92185c36081a3129e21ac1308755067a04dc1c241ff81120e7445080450462086c45285ed169e219440c87e310be208406487a303e607ec0f6842f05e61aac26a82dd11322e6c2d681ff048a1574119856e843717bc165420b80ba1d6a0e6c0450462073444081c90cfa185a044c0451752086a042c20b05ba189c1c9836107660ab4042808907de176c13a42458b822e6a10dc8a7017a011411885e9031a189c0e883b284330b7430a41db95da15ca0e6c2dd0399064e24581db198a142c09a83770436253a057c0470b8202bc09a41918b82294c4a782d7032d05c604d84b2828f011c2e0892b14a602be5d08377032d01160228730800f001c07087f6808b09141b682b904620e7445080450aba22942f885af015e220445387e110be219441087e310322f642b881f108820c7208dc37b104a05a2057c8a7042e241c44d84cd015e224c1b0833b029205341bb8cd302e20e2a057c5af0be2157446086ab05f20eb442f8c0911da20840f8831e808b08c42f7804511260d8450a404586da22841ce82310aba0ae44408245114e085c2f782e9039a0b7c44d84d5035617ec35586bf10d61d54057885f0eea21a4405886510321c8c4338045113216c40188a55044a15c40f883950e1e09f408d862b14fa051c1ff8502828f228445384d50bf61aac35f885f035621ac3aa80af0b6215740188867044a219440c8a5503e2046c3158869101616fc3418423028d046e410879905f215741f2859f062a0862022c39d046217bc17481cd0356085c01f85c906961914127802d008a0ecc03a8391032606442ee8937113a22fc07c830d015a046a16fc4d5035617ec35586bf10d61d540578869101621943f1885f017e0f7c1d88c6502de10740d288990746013c1a581b105be18ac3be834d12350d2e17485ef0b92147434283b3084614d434c427d88de11d425080ad08f205ac09f873e839b0e341c981cd07650916118836d0bd20e741de827d120e091213ec23106da17a41de8943057222041a5839d11420edc174889b07260e341d98369011208d420f89ef0b5a09f444c443f81ca0c2a20bc34b0efd101e1a58c3086db0ae405e43018d8e1b241b68bb4857322841ce8231082e0c0420382b9114a2264453842f087d0ae62f782b912f2226445384d5112617ec35586bf10ca206452a88d903da2d5444d4407860208c42f482cb090e09da165c2cb071a25dc1c7434583ee133c35186930bad0c06446839d114212d4619881910ca0d143f088a7046217a444684b5068a22846198819108620743e08815001e0844449840700560dec05680c9016a085c45085af0be2105c1ce8899085a310c44d8653082e172c44c88a10b5e15741ce84e3091622741e08adb06021ce461044e3998a076c1284345914230cc40c884310ca17c420b8231073a07242718899114e0d1446182bf11260d841c544e591320d1445344e384ee08c225ac8a1111a105c118839d1132229410b82e90bde185425a88a70bf617ac26a881510321fac43286bf0d161aac449836111d627b403a86450d3217742838c87113912d6450888d073a0bc411882e90bde1854351832111350b2e1b582cb0765127607a841a890f08c41ce85e91286312c122890d001911c600781d10e2d105e4508471114a0e741188115082e1c0a235c85b17a9105e007889108d6011c0fb8c3305e2207c40c878f10ca0c1c3f080ad0192229c44d892b0bd2294c04c89f51742253c1d98c8f0c92105a238c231008e003c17485c9083e08c42f789da88d709dc00780470392114c45288a715b217c40fb8c3310321bb443280ad169e294c44d4277839217a41c782770c29114e17485ef0b92107c1c8427d8aba30a41cd87e90fca1d544658a9f0ae209f40b74441863e2a9a21fc91f113510960cd81950259107e4db824e83131a2c0c4441b843a0c6a193c88d064e085a20bc6990bba14a21fcc5dd1139036606c80cd00190fd642987b10bc20a7a0e3c3a1038d0ee602f800c875b1b0460a88650d12286a122cc6d0d8e091436441d783ae125438b439d84621a5c1ce83ad07721a62075c22d01d50f7e05f84db07362be21dcc38f071a07144eb43ad8462) (q (ReplayFast.packedGroup 6 0x54450874907a202bc22f40198032241c00c88a7000a000c44b80c5111a085c1948217111a013c2e0800505e222840fb8459007e000c44b8881092e011c34e8147113a02b406880e1037a0c1c2e9822d0f0a0ddc41a8909038222f45fa8133112621440cd833c809f001400a88a10b1a2334619843308520b0440a88211212271c18a8b3c8033001410b88a7004a0f3c00188971136006417f8703017e02d437d8a05068605cc449804f0d3a227422680f900d21f7c5f78a6880d31e443cc87eb17960d6c17e847f04aa089a027c025042e0be400286b1017e228400a85f10aba01a4027889d089a0fa4426879d07460e84139404f914200542f883cf08f2013c40a846a809f22842ae80050c620be4358879910422424027833314261b7c227813b07861ecc28b40b5817e001426781ab0692227434e84cf000a005410b88a10be202d4449830b061207b445f85e317aa1db416082c9102a20741a189090e3e107459e40b5914200542d7855d000a17c4358835105f201a4487826b170a10cc214822311cd006644d803f042e229c01280050006225c00a88a1111a07dc17880c9060e1e143c58791119630cc2e080b50df61dfc0ea8499008e08445328117014a224c07880f51846006205ac01511422234012821705e207dc44d80c9060e1e2c4658c330272117a059c2b50c9900961de802481572c2c3264025800a000c44b8025039e005405586a511421d24435878f111a085c05e82f1148a2992057c00510ce1f6c432881910be242441080150d4a22842f886310aba16bc5ec8ac31176198432f82f504f102ae0028003112e229c01286fb09ee073c1de803f0efe225c1b88a63022d00961de8025000a000c44b801501ee01ce44081c9067100961de8005002a03dc0124051802a03dc0024025910222341e780050006225c03980ab0b821a7445081f7002a003c0e480471136085c44e82f100a20c1c002850d114207dc00a85f1015a02e4065812d01ea21444e681790fda1fac3f784bd102e0094401887300fa076a055c8a1111a07dc00280150be216343188bd5119a10cc214881505821fac410890914260bd459e809b0786143458381890539026e3d787b70f8a1cdc3568511158501ce00a88a10b5e1a7444088a1002a16bc2d6888d03ee00141e78003112e17c400781c9008e226c10b889d05e214340288307015a04b407a8851139a05e40ba87f50fd612f4025877b100614cc32e828480a31434001889703921e143c687eb101633644e687f9077e03d41b1812d0c56251c06c4015802a229200bc4dd07321a4435f4015802a0c7400b88990136001402886a5114217ec1ef80aa802f01ec00b80731135005e00b843d00f61bf404d8115000a014435288a10bf61adc05584db02aa1afc246852310be2764484821705b2072c283810f0c56102444940ab802e01ec37e80d4813701ec440801702490226083800c810b0fdc01380ee80f70e0c0024073802e1bf403d8005087a072c077802709261a542ec8a7b0aa20ea40e280bb0a59014600b854b114d013e35884a4809b06c41ad4017914a005410b831d000a2284042801712d221a440588650fc621ac3aa885f1212219c26a8073110206ac35285fb017e1f9c1ef816f10aa103c0598941114610743478051009e10dc55a87d70fa61c3403681f104b2078a017c89305f20caa00bc015000a000c44b80850d4a22842fd80731102241c44d8379068e217c435886510d21e6448487e31032202c4a080b3002e10d421f4017920e226c10b88a10bf6157446c8899002e00bc45f80d3061500be2e4831111ba313407281e91449005e00286a5114217ec44982f906a2211405582fd07e61c2c0fc83a3018600bc0268016810b01cc0028015114e000c44b86f9060200fc1748393071a05cc0ca837f00e2058203cc3d108bd01ce4588014808b18dc3b04025899617f40e34015807e1dfc039888d008a0094002821705e2000c44b88a5024a0014001889711421a94035889b0bf607dc51c84d510be21ac432886710d224243c788191016304c05680c7016a064444c822500f2005421d857707aa21844a082f70a7a14340d181af113a115c389848b053232ca03cc909000a22842af856115da203c38682a505e901ce0228025000a085c01f88a50006225c05e81251142157444680050d4a0bc4035889b05d217ec35b81f71472135400a885f10d6219443482710b5a1e44410878f1032202c49580470c02093c60985770ba6087403980ad072a2774003813101ce0efc0d180f50846169429c831a80d717ec064893b11ae304a012c8a7000a000c44b8057114e2284452807b111a01140028003112e00741a28899019207dc10b803f05e2267409c8785113a1e443bf85c905d21be400282110246011c30084f31126174c10e80251559015e45283b7113501160028003112e01140e788a504ae0ba41c94045911a011445380050d4a085c1788003112e2294174803f114207dc4b4877f10be21ac43281c90f3224243c788191826015c44d8339113217ac65d806b112631841af89590082001c2e9406b86a20d6c1aa877905460ccc590825b0c76026c0a1874f1079015e05680050d4a22842fd84cd0e3a116c1e888990aba048c0574045800a000c44b88a505d200fc37c86150efd007e0f384b902f1) (ReplayFast.packedGroup 6 0x22640238015040e223410b82f1099a225c16e80051142229430085c9130207941e88a6b019e1dc4006812310d602943c7801b0391000644d88a1009e0e6c02883cf002a081c44680050006225c10b88a7003a2294101842d0002133c50187e50fc61efc3ed880707ae1d9c4378ba50a7a14cc1e3818307e900062168005079e000c44b801d04060054450839b05ba07241c583430162224c00086b1113a126c4d280af10ee00b45ae40b183921a7c4ac835d01b201742bf818502f9000600a82dd03920e2c1a1842d000a0f3c00e820311420e6c103888d112602c401683dd0f721eec3cc89091192205c55e87f3164212a45688961016a00040f982bc816b258400286b1002a228419a841d126a07ec46340b18392026c06c812d02be041c1dc40af839204d406c809b845a1832028c89b1142013c1cd85b10aba00140018897002a0b741e78207111a085c4538051114a172c216809b0192133c501898d0fca00b446588f28137003c16e81c904320e2c20f802d00820f744ac87b91126242428f4051802a0014001889705ba081c44688a1036a184c37c89a707fa0864313818d03a2260c010404f91320054103888d113601440028003112e0b7402780470b82033c521869d0496065c10b821d113a0034178850d07160d0c03480f501fa04b406683cd03fa0a6c0d787df14fe24245a040698f260c6a028c899000a000c44b800f002a0b740278207111a22840238051124e085c226850d0e320bc41d781c90d620e2c449841f12b20f9c1054051800a000c44b8069099e0054103888d01920b7402786531142085c38c889d00a207b40fd81f3095a08744e3882310522094464880b10e628a405b8767064a2a72028c047000a000c44b8069002a013c3188051040e223403585df042e229c04088930136142c04c813100ea25640838261067a1b2c25b815c81370b5416e863901e21db41c480a4810326b4436877880d722842ae80050c622f542f1881510322084484884314262e7c17a89b1078610a4219809a80d3225c0078015000a072410c86171132011c09a8133033603641008387067e0dfa028c015009e22842d685af05ba033c37f8898809f22944538899007e0b942e486f9003a011c20f838c8057319c59c8352804b0f44091401b81920c1a00cc4f70d9100560128907009e00ac10b803f002a001445080250032194c1018003112e17c4446877f03ee0bc424a87c3182602b400d404f8056085c00a8025003222643298203009e241c446404f802a10b400286a5114217c40fb81df05e227443e18b5b0d1e157c2b0885f10ca304c16082c9121220645eb857907320e7c47387c50e1213040b8402b804a229c00c8015000a228410b803f120e223401581f70efe13bc00188970df60bc432981d5092a08442ad85551126141c0278307015a1032027c78512121fca015c019113200542168005042e00943298203114217c444681f705e2163402888810056013c2bc857315820e641cf86890d1e158403480330a1a01ac2618aed0a4208ec22a406b800a143400a803110de200c3f5831708f901a605683070f0a1e343c5869d1212202c3ed853b1139013e10b82f1000a22643298203102a207c40e881912121e3c4058843060e02b429d8033800a000c44b8193113900c64d2892110dd00ae01288a709fa00140018897003222040e4898702fa137c23a40259142005400c88991136009400286a50ca6080c17780251142005400c889911360014352802b077a2232015c1f70589009645388a10032226444d839b002a194c10180050006225c2f88217004a1bec01582ff077a1c0c1498a0512b20d0c57a88930f3a1ac417c80b10662096c018810903520b240198431010100c626c8427082100ae0028003112e1bec01f82171136006444c8015114222340fb843905e2205440f87990f1e1dfc0ea821111261ac41a88307066602b4064813709ee05e2012c89b0032226400a88a1004a0bfc1de80f30e05009644d8019113200542168005042e0094450839b0ca6080c00188970be2223402881f708720bc44408a51103a206435181c90c6a18bc3e0871f1016210c1eb83dd058608dc334802d057e0e2c015849b08f20f1c42987af0a221fe43e2402b807e0294099819b0d3a044a012c0050006225c45388a1002a17c400c88991136236440c884316be1bec40a8821138e207438f87990aba18c41cd86530406085c110802505fe0ef43818031140a02fc1a18173173a119c44986930d1613641f28a090665009600a88a1000a226c2f880191132236440a8821138e085c110803f0006225c40c884316be1bec48487990aba18c444682f10efe084444986b100560d4441683330222032406586df089e061c3854019804a116400c83cf00d2013c00286a5002a22843a48865103217c4318855d0b5e30245f98b050ae207e416483a480d3085c0128019000a1a9400a88a10e9202bc027c9070032085c01f802508b20014352801511421d24435878f0006225c446877f05e229140a34025804a006444d80050d4a22840018897042e013c034888d00d602d44408bdd08bd02d62e081d50932011c06f80a5001a22fc4e0406b800a1a9400a88a10e92217c484855d18122fcc54e811103e207e4164832480d30bc4035404f842e226c00c80050d4a)))) (q (q (ReplayFast.packedGroup 6 0x23ec00040f9842a000207bc60b000103ce346800081df26bc00040eb83720002074cca10001039e478800081cb082400040e392520002070cc3b0001037e56f800081b7174400040d596920002069cabb0001031600187588187000c2b340b180061d5a054ca0b000102864f28000813f1824000409b8b120002045c57b000101fe102800080d7170c00040698c360002030c3b50001015e2c0800080a3160c000404f8b0a000201bc47b000100ce2e28000805b183c00040218b8e000200dc88d002b005400080e30b7627944b584050019005600a8000802f00042db8952802b16ec4f2821311fe0c34075808a800b19dc00040038ad2000601f801b000222440198907111a00141c1807f0036005416e800300ae0c840308881002e22642e58c2f113a122c27181bd01a20804649826511be323c04d401780c22204002838300660054001807f00ae18c4483888d06420b74450802d1256011c00b889306a21de4135887910e208743d08817095a18341ad81ed037a094c5ea80990c22177c010401780fe24ac00a80050706241c4468321006613e400b847112b218a40de8b350c39005e00a8005070613e410883cf00fe015c16e802d08f2005c40a8037191e139c361826706fa00840388518806f153c00a8005070613e4023807f12560b7445084e90d9611bc4c785df065d005e45085af000a18c400d8383002a0b7441089091426271c17a83c3043a1ec425685e103da01aa001c907111a0bc445080330aba0014016807f0036229c3528a3910be219443487991212206440583291102000c44c85b10cb600dc449835105460d6c3bc87f3066618dc09e84b1002e203a01bc02d0036229c26a80050d4a0e0c00a82dd0faa14bc04f848b000a0e0c00a82dd0faa00dc0de820104c6013c04d87fb0c3100de0028383002a0b742718c0d0ce211ca001c907111a00b445388a10036001451c886b0f1e0ca4440885f12121e6443482f109aa1a94019855d11fa000c03f8015079e01a4449835105460d6c5528779153a0ccc5908637027a1cf439f80510e521e045eb8711018e058c0b38037059e10ac3904069808e00141c1801505ba006c3ea852f0b921804067841f131e237c006833d015224ba019c891000a241c446802d0066224c1a886b100d20bc41c1807f0036229c02b806111021a7444e850d17ea21e443b87a110160ccc0508899006205945a240a1800a0e0c03f8015028e08cc0584033800a0e0c00a8907111a01a4016807f0036229c16e869f003a13e40308881037a051c019844508f202844f9861f0802099c3838515004102860028383002a137c1dd820d0afd01a6002802d00361a9426a8a3910be21a4484880b06522204034889317ea117a034c0050706005416e801b0d3e01a404fcb7b113901a603f8005070606f40a38192809f098c100828e805b00141c1803f1122013c0168061920e0ca4446404f9102003c034888100c200b44c381c9002a006c002887b114e224444686a505e201cc44c82190c2e14bc1a1804f1126028425e8179013e04dc245889d017f0ccc54a8bf4814322842d882f100360014352855d12c623f442f88650f221e64484881906662af45fa8b210cb60404050899b0635013e4c381c9009e25640f3805d0c320cdc0ba406190c60184034c881005a13f400a81c9130e05f40e186cb0c3e0a1c145828913e601cc12f40619122220400a807f01b62234453801b000200144c38073043214bc0198015130e072403084830776185c1a182f10036001435288a10a1a29cc43c887110ee1e8446887dd08aa02fc10e806901ea03f428a89591126230c5c08bfd0ea102fe65d83e10802079c23a407f88b200b6000801b805a226c03f801b042d02be01f83bd0efd01fe0028003112e00540ea80af00fe229a057c015040e223445080050006225c10b80af019202fc44980c3114a021415440c3800a0d4417888a10bda2e34422885f10d61e64484878f06b60a8c2548050817f0054103888d015e136c06480050006225c16e821705e21a940ea88a105c6185c01c83430e92217c435886512121e3c3f18819153a0c1c23281ed048a2262057c015040e223400286b70006225c0ea88a10432185c092803906861f2405d88931186217c4328909154602bc6078898815f011c24c80ae8177075430b803f067e0d744ac80d90256017412185148037005400d80b586522202058c2dd0489005e2fc80168137005423781d909be0a5202fc0fb05f501464d6813d0961013e19f805e805b013c028802d000a0e0c0238015000a22840ea8a65016206f404d8a3d0c1902c606288a680bf05f40bc805f00f70534006405180f6013c329802d0406125400a8005114207540288af700fe1f2410b8899114e223417886a5171a217c432879912122064058889306a20d6c5688845095204f409f84b10826005c2b980c715d902c6002801503aa01fc45386a5001e185c1a1835d12b22a740eb869f0a3101fe37d818c809f0014027838280a31964097404f914a00b400a84a6805b00fc44089071861000600a800100372ea44464001845e00140008003113601e400a8207111a085c17884cd000a1a94450855d005a006c1cd8bdb14d623f457e85e70bf2219422888190baa2a7a016c8a10aba001435280150bda16bc03f83468037) (q (ReplayFast.packedGroup 6 0x8dc38686330e25015e44e892701fd015600186ab1396219c3ed88650fc621ac3bd885f0fd617d4266844d140e287c1f48bf70026158c2c98591050a291c02a866480a3000c127837706d60b9c0a48153067a057446f824c804b011c01083cf07a2009444e804b814a057427940338006011c01082e908a62e6c1e8815d124e0292018c11500e6226a014c183015d007601081be802b00a4364400583162972001c8630e6200741c180030df60c0c06f86c6800702a444688a70d4a0e0c44880051136026c02b80310006224c3bf801512ca235c048401586a20bc435280510bea23044ca884510be21ac25781870f221e64484878f06b60bf4254854d060e07d4385809d02222f2c05887730541000e32981231122223417886a5000a226c1c1801d0efe075400a85f50d7621ac432878f0ef61f8c0488033007a12f427a84010b9a027c095889d089a29a421d87830196000c0ee81ef03c20a0c13f804b057e05d409d807a813f033406c815d02510246091889105e2001444d801d0192288c183889d03da123c048850b01b6039a048c12306ee0944080804112dd00ce00e838303aa048c01e8033019a03640ae822d01560412019c1d5007a04ac019401582ca0052018c383003a1dfc0ea80910061015e04d8653024600141fd83ff00ae1dfc04f80510705027e2e780ee80af0e0c02b83ff07f6026c329888d000a0e0c448801d0b9e03e4194888103aa00c424c8047010e056a04dc3831122223400e88a5024a02d2034c0690d990246002813d0932011c5328087814a03c200cc6fb003101e637d816680af060c3bf40518246001416e8185019e039a01ec35d07d500ce0bc814910a20ddc28a856c8063073c24c8047014a00f4006807f12fd00a60a18cb8803b1cc40548383024600a444986b111220d4403c803311322234178800500ae0074452889b00a2037c251869d113a11342868bf5168621e443887a10f960d6c17e825b006100a6019807900ae0e0c014808680a301443654029800a048c10880910d96037c225815d01ce035409d802906ed02463618050810f223402b8383003a278c452403380f2224444682f1000a226c1e780331126117c3588351089a2fd443c887110ee1e843e587dd06b60bf466c825b078a1ed40614033879e01e44468057070600744528891000a226c3bf869d113a143401983cd03fa0a6c0d381af0fbe29fc4848357168100ce02382110d3a227409e812f0b82001444d81c9137200cc25e86c3021e038c06c8395025a03d41ec403381a61004225803302ba313203cc16f00ad01460028051083203ba02bc731114e001403c889a8067019403a814b02f500c606287c6802b00140c282dd002a058a017c9cf0382042c2938157034100560118296800b218c398802f000a005401884ef092a03ac02b888d010e29e41c186fb0326074c1e480f680631cc44488091000a0e0c06f803300ae223404388a505e2226404d812300a203a434e85cd113a027c28688930d620d445fa803110f221dc26987a110163374047409191221a7409180a100ae0f241ff8005111a021c178802f012208b403f8947016607aa048c89d07fe0fec0de800d012214ac51a813702b2224c3588351017d040e27e847681ef048c1ff800d027e08b403f864d055e092204fc123014200bc08786cb00a2139c234800d01d211c41ba409b82de001204bc4fd02c1021e37581a2800b1cc4431800480af04d4017403389fa1b2a017c8630339007e2f481668037027c200401780662292002c383114e06740028891114a006c24a81d5024606944e8885f1212005c00f862b0ef2224c017807f02ba06f440682db0132065403a8647080100be09181130136176403085ce803f04d409180a1020a00340de80990205005e0c2812305ba005c12482db045a06f200dc005114a2244352819d024604d40d2889913a2217c43489091016006c26a886f08bd006e34e801b16e2227200dc123014204d4082800d0d3a22745fa89a511260d0c0a6833a802f026c07b80e8800b1a940ce801b0ca632ec0cb889105e2049400b81ed000a04d4174815d012e034400f8a3910be21ac43489090f1e202c18380c7005e015c28184b707fe1a7422f83c90f522c1c1a1862b06820ac42d5405789aa1a944428475035a227200fccbb0392007c0f3817302be06ac028401f8d3a227428681c902ba03441748135000a32ec0508891032e11d402b801f02be100411c863d025a1a044288447010e05da00fc1c901a2007c0a7889302ee0d443f9806510f2145446d81b18f2e12720d6c0570a1a2c941148bb8835708e4459401785d232ec0508197002e092412886d3045a0104006807501a202420cec22b0035007e0a8801f097500060ce8000835308fc00041a58e0200020d1c26d0001067e5278000832f06b40004195865a00020c9c367000106462b58000831b23d4000400380061c520c4c58b000106161d580008307083c0004173997a00020b8c58f000105be33c800082cf1894000416586de00020b1c58700010586244800082bf0f8c0004083810600020aeccb50001055636c800080b7016c000414780060c4a0a1cc39000104860908000827f2984000413d92fa000209dc88b000104d64b38000825f16e400041238b760002089c3f10001043e48180008203) (ReplayFast.packedGroup 6 0x2b6c5238011028e134c45c8767034e00d4393872b00da2bcc16082550c66272411182a71095008e006800f00022264446800b114e008c01580250fc100ae01188a70002226409388931476009642f886510ce21a441087bd0fc61f6c405800309aa045421685b30a7a14cc3b381a707f207f41e083db15b614240b48011028e00d42f98727053e01b2011c003114e00942fa8001113210b42d98381042e008c44988c10d56217c434800914321fac40586330c5a0b2400181150dba32b426084d1113a246c5ba83c101fa1202012c03f0025008e0e4836107d600941c540218bd20d8436386c914e2037a00ec1f51359006e01a87270e5601b407e857c8027000c16e81850392185c1d9804100ba091c46f828c801f0034007800d0016229400185ef0002005c1748013074e19144a74013800617bc000801705d20e441d3863f01ad003620b800b8016003444680130042003c00180011132007400d88c90f361e1c3a9842d0c62224417880230192133c18380b708ce11845148abf03ea07bc1cb868f1246013438688c70a221d342f28045028a09ec0b6401b800616cc402884110e2006a011c003022a000444c842d0b6618c41c08023097a00ac43b887510161f6c29e8ba70cce272428882c9036d00ae00180010ca6008c27f84451972072444c8c2f113a00a4449803d0c9e064413780d905560b9c52f805901121452011c0030392000444c8c2f113a18c436585df01be2d7c41f89090052224c0a8802f09760ddc2838c95071500760078459003a000c0b0817105ba06140aa828f0842237c04182470076018a010c0c1002500760b0800119720b740c2818900460552009c00d002602f200dc0030c620bd42168b5f0cce27242fb85e505922cf448d88e703022d12009c00f003500360018001114e2264352800d0ca618c42d9842d0a5e002400980030d4a0b7410c830f170628e2009c0c1001b002c453888d001a00fc00184cd14d621ac3c780011132229411788650fc61e0c434880b10be242441087990d4a224400b82e90026032402182c7144231940f681f503de1a3c1cb8249118e087431b85a507a6167a009c2f1022a25041c0807d0026224c1a882fd0666153438581f5060d004e00181c9007a0e2c08f824e801b002c05e800f08b2000c00088a5002e0ba40c280f3006e0924011849e801700fc005877f111a000c000801b0c62226444d88910b6630bc216801305e22274081800d11260d443588029121e21e443a85f70bca1e843ed81090592199a006c01d01a206f40ae800d0056323a006c48b0d96034c006846f05ce0104045898e803b122c442850b0132323c62f80748037000c00088a5002e1be4016819f05d21a1c20a808c8027000c0b8809709f20b740c2815501c20a3c03188df0105002e44d80030002004c00586530c6214bc45388990d4a28e421685b310be002448482dd061e2a72006c48b09d211bc13480e9005e01d2005c0030efe005c45282e90276004c44680010796229c44886a514721354178885f10d21e443cc890910162dec44e848b0016224c1a8835b0fe60ccc1298507026e121441380f502ba003420d81ea8017000c452801705d2002c09d80010036065c033808d0a061d6c4ac8a7080372294174801709d201fc4c782690082252a009c77f0026194c29782190392261c30a838f06ee0b9c2128199007605e40ba84fb00c9004e3bf888d114a005c23688a70d4a000c174813b0392261c6308343083e01044ac88930016004c25e84fb12c6019442f872502e9004e0be847500c20192005c003006e061414788df049100262fa8b04800300c44588031001e000c018800903aa126400d801300020062004c031116200c40078003111a007402580331136194c00985e911220bc40188021008e09dc2ee889d027207b45cd8c4d049a0ddc16b83b3046a07040058009009e03c432582d30d3100760018051111a012c31888910066226c1788031022a004c1c08021008e007444e850d089a1c6400a81c91372093c15f837702fe0154449851f0d620d4443c887110ee21d455087cb0f2e1e8440587db0b26166c5e5835b0ff2198412a8ae9097e14da02ac0030062011c01081c91372093c012c2e7055500760018031008e00840258631112200cc44d8479092213cc01281ed02ba07244a781c1020e032416b801d0262020420f88df014e0dca028c1830061012e01888a5000601ac009802d0cfd006e00986fb00d2048400d82ec802702a40188013006704d40184013801e000c01981d50932004c000c021008e299400080868067229c018801300662274458888d042e04d4010818305e2226c09c81fd03da1f8c5cd886505d21f844524033914e00c40198013006204d444d888d01920084279821703da0bc4183878910ca28e42ee40338922011c275805a806302a405e4013802602bc0e788a70062177434b809306ca0dac1c740318306000c24c81cf042e00fc0128021008e021408b8479014a2294428836502ba08f40cd824d1126237c19e402997ca000a009c0af116202bc453888d005200fc0094025808e008444e89270095004e00181c90062224401080470066229401289b9049e0afc1bb817f00a2224c02b800313962194355844d07d2159450f87e3099a281c00988670fb617d43c180550cc2))) (q (ReplayFast.packedGroup 5 0xc6c58c83430c5603b44d04005800a2b2a008c003089a0f0408a80ad019602e409680f514ba30643f687f10aca23443df87050d7e1c9c22e8ccc801f0754000801a801300fc00180070702000444c80bd03aa2244446800f003a008c00488a70df601a431886530422224c35883510022226c0648025002a112428785070dbe21c4013855b11920a0444e40278df6084403481d503a6100429189a106fe0aec1598190802b0b9c00a8322804b000c06483510d6216cc31882f1091e22741e0844d031e046c28980250f0a1f7c00589ad081607bc13988c714121e7407d80a2804b2084006401580e201bc1bf40118df601a40ea8001092a005427781d70892156a004c003111a16cc31881150d4a2f042fa800910be21944888431084e24243f182c1153a1b5c1ac81bb0e6a1ffc008889b0192288c56b401180061a945e0885f12122a7456e83590c621b5c435875510ca0bc424a8011097a13b427084010b9a2b3c25584af0f9e05ac2b280c7172d008e007889100f2229c35282f1004a226c26d80c9144629ac44e885f091e2424011802911250096001818505ba01e445386a50c621254011889306a21de443c88710f2e1e84468835b16ce274464f8c8504a6177c07584c905220774072825d00c6088c55480dc8047000c0c282dd03aa185c1a18959153a010406e88790362091a00ec007017a0494452400f8006075400088990032229c352801d0c6216cc0078bc10bea217c4888909057e2b1a007c0030032229c00e86a51122075416e81850c2e02ec1a18893153a21e443887a111a20d6c00789d0803b00e410f88a4803712544c384f10239005e0ea8697002e229452b82e90d2e0ecc221818d0d0a009c15b40158df6074c0c94011800618c435285f500122744211885f0aa62424562400f8bbe15d2006c003078216cc4b881188017031c00e40078006085c011800b0bd20054446800f0042224c179801f001a000444c85b3005e11e41e0800708b207f424d87e50fc61c7c23887db100e0ecc0158030800f000c0108893003e000444c85b30782046c10b803f0bd2005408a842d1136001c401880710121fac3de87db148e0f6c56d89c90022051c2fb82370035001e001801f0b660f0408d85e9022a10b43298001004a21244e4802b00620d0c1b583b306ee01040e88007006600b42998b75080611140338094806703f43994031800616cc21688491392046c018862b0d32141c2998b450986134c0d3891a8063000c424879f1052046c2ce85a30cbe1a2418a85f7011d00be00583f8805b130c269891a805708dc4bd8766804b000c2d983c1023610b43e087dd07b6) (q (ReplayFast.packedGroup 3 0x141c34c810d0b420ecc3f4856500ee1e3c005805e8033000c22683c10bea136c3b48053143a2c7c3f686a70d52012452e401580121772009c0030002005c32981d50d2e177424a81a903ae04cc05282e10a1d00460078697003e229c008889b0192136c2ee889d14d21f8c43282d512ca224a008c5dd03aa1a5c0eb82dd0481003e001889105e2075434b80011132006445380170ca616cc00985f5001e226c2ee889d078211340d482d111261aac08d8011143a131426b87110ffe00143fa87ed0fe21e3c3cb88c90f961f643ed89ad08c607b451780fb0e5e050400a821d04461664123891b057e198a00ac0030d2e) (ReplayFast.packedGroup 2 0x548327015200fc00180bd001222340008899000e2244178800f002e16cc00880131136032400a889d0782113400c88a70042224c08d800d0f0a1f7c183800b14d2102c0f784c70e22282446387ff01f6001439787ec801b000c1e085b30236113406486970fd620840068a5d10fa18ac31980fd0632))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487118 : (runProg 6 (evenMask 217) (s2487118,get4 s2487118 0) p2487118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h84 h92 h94 h122 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2487118 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z891 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2776⟩,⟨⟨Z360,(R (R Z3957 u60 60) u124 124),Z360,Z360⟩,(R Z1100 u30 30),(R (R Z2195 u44 44) u59 59),Z2908⟩,⟨(R Z515 u3 3),(R u28 Z1290 28),Z2377,(R Z3312 u124 124)⟩,⟨(R u7 Z713 7),Z1606,Z2586,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,(R u101 Z1940 101),Z2799⟩,⟨⟨(R u1 Z405 1),(R (R Z4155 u60 60) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1141 7),(R Z2274 u124 124),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z576,(R u123 Z1386 123),Z2414,Z3338⟩,⟨Z754,Z1729,(R Z2618 u59 59),Z3596⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3827,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1008 84),Z2056,Z2837⟩,⟨Z454,Z1186,Z2332,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z611,(R (R Z1499 u89 89) u125 125),Z2472,Z3424⟩,⟨Z790,Z1773,(R u84 Z2683 84),Z3658⟩⟩,⟨⟨⟨Z293,Z3874,Z293,Z293⟩,Z1051,(R (R Z2140 u44 44) u58 58),(R Z2881 u64 64)⟩,⟨Z481,(R u84 Z1221 84),Z2356,(R u123 Z3244 123)⟩,⟨Z652,Z1583,(R u57 Z2497 57),Z3479⟩,⟨(R u1 Z830 1),Z1858,Z2754,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,(R u37 Z1908 37),Z2784⟩,⟨⟨(R u71 Z365 71),(R (R Z4014 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1118,Z2251,(R u57 Z2923 57)⟩,⟨Z525,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2383,Z3319⟩,⟨(R u7 Z722 7),Z1642,(R (R Z2591 u113 113) u122 122),Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3791,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z944 84),Z2025,Z2804⟩,⟨⟨(R u65 Z424 65),(R (R Z4166 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R u37 Z2285 37),(R u57 Z3111 57)⟩,⟨Z583,(R u28 Z1397 28),(R Z2430 u103 103),Z3352⟩,⟨Z769,Z1749,Z2639,Z3619⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3831,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R u84 Z1018 84) u92 92),(R Z2060 u103 103),Z2847⟩,⟨Z459,Z1198,Z2339,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z628,Z1562,Z2477,Z3439⟩,⟨Z796,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u84 Z2692 84),Z3666⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3878,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1060,Z2154,(R Z2885 u64 64)⟩,⟨Z485,(R u84 Z1226 84),Z2362,(R Z3261 u125 125)⟩,⟨Z659,Z1588,Z2541,Z3496⟩,⟨(R u65 Z849 65),Z1864,Z2760,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z904 84),Z1931,Z2791⟩,⟨⟨(R u71 Z369 71),(R (R Z4047 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1125,Z2258,(R u57 Z2927 57)⟩,⟨(R Z541 u67 67),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2392,Z3324⟩,⟨(R u71 Z733 71),(R Z1657 u92 92),Z2595,Z3572⟩⟩,⟨⟨⟨Z156,Z3805,Z156,Z156⟩,(R u84 Z950 84),Z2030,Z2811⟩,⟨Z443,(R u71 Z1167 71),(R u37 Z2294 37),(R u57 Z3118 57)⟩,⟨(R Z596 u92 92),(R Z1469 u30 30),Z2444,Z3384⟩,⟨Z774,Z1753,Z2650,Z3645⟩⟩,⟨⟨⟨Z264,Z3837,Z264,Z264⟩,(R (R u84 Z1022 84) u92 92),(R u57 Z2074 57),(R Z2858 u103 103)⟩,⟨Z470,(R Z1205 u20 20),Z2343,Z3225⟩,⟨Z635,Z1566,Z2482,Z3449⟩,⟨Z801,Z1819,(R u37 Z2710 37),Z3675⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3882,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R (R Z2166 u105 105) u122 122),Z2896⟩,⟨Z491,(R u57 Z1239 57),Z2368,Z3298⟩,⟨Z679,Z1594,(R Z2562 u58 58),Z3505⟩,⟨Z871,Z1868,Z2766,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,(R u101 Z1936 101),Z2795⟩,⟨⟨(R u1 Z389 1),(R (R Z4111 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,Z2267,(R u123 (R u121 Z3037 121) 123)⟩,⟨(R u28 Z558 28),(R u28 Z1349 28),(R Z2406 u39 39),Z3331⟩,⟨(R u71 Z745 71),Z1724,Z2607,Z3589⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3821,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z999 84),(R Z2035 u39 39),Z2824⟩,⟨Z450,(R u71 Z1174 71),(R u101 Z2317 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z600,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2459 u64 64),Z3394⟩,⟨Z780,(R Z1760 u97 97),Z2676,Z3652⟩⟩,⟨⟨⟨Z284,Z3861,Z284,Z284⟩,Z1030,Z2117,Z2869⟩,⟨Z477,(R u84 Z1215 84),Z2347,(R (R Z3233 u59 59) u64 64)⟩,⟨Z644,Z1572,Z2486,Z3467⟩,⟨Z806,(R Z1842 u44 44),(R u101 Z2729 101),Z3699⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3886,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1077,Z2170,Z2900⟩,⟨Z503,(R u57 Z1248 57),Z2372,Z3305⟩,⟨(R Z701 u94 94),Z1600,(R Z2567 u58 58),Z3527⟩,⟨Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2770,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z892 84),Z1905,Z2780⟩,⟨⟨(R u71 Z361 71),(R (R Z3977 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1101 u30 30),Z2203,Z2909⟩,⟨Z520,(R u28 Z1291 28),Z2379,(R Z3315 u124 124)⟩,⟨(R u7 Z714 7),(R u28 Z1611 28),(R (R Z2588 u113 113) u122 122),Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,Z935,Z2011,Z2800⟩,⟨⟨Z410,(R (R Z4159 u60 60) u124 124),Z410,Z410⟩,(R u7 Z1145 7),Z2276,(R (R u123 Z3050 123) u124 124)⟩,⟨Z577,(R u123 Z1387 123),Z2415,Z3339⟩,⟨Z758,Z1732,(R Z2619 u59 59),Z3613⟩⟩,⟨⟨⟨Z185,Z3828,Z185,Z185⟩,(R u84 Z1012 84),Z2057,Z2839⟩,⟨Z455,Z1191,Z2333,Z3198⟩,⟨(R Z621 u5 5),Z1553,Z2473,Z3425⟩,⟨Z791,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2685,Z3661⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3875,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1054,(R (R Z2141 u44 44) u58 58),Z2882⟩,⟨Z482,Z1222,Z2358,(R u123 Z3255 123)⟩,⟨Z653,Z1584,(R u57 Z2499 57),Z3483⟩,⟨Z833,Z1859,Z2755,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z901 84),(R u37 Z1910 37),Z2786⟩,⟨⟨(R u71 Z366 71),Z4017,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1121,Z2253,(R u57 Z2924 57)⟩,⟨Z526,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2385,Z3321⟩,⟨(R u7 Z723 7),(R (R Z1653 u92 92) u94 94),(R (R Z2592 u113 113) u122 122),Z3568⟩⟩,⟨⟨⟨Z87,Z3792,Z87,Z87⟩,(R u84 Z945 84),Z2026,Z2806⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1161 71),(R u37 Z2287 37),(R u57 Z3112 57)⟩,⟨Z590,(R u28 Z1400 28),(R Z2433 u103 103),Z3353⟩,⟨Z771,Z1750,(R Z2643 u113 113),Z3620⟩⟩,⟨⟨⟨Z247,Z3832,Z247,Z247⟩,(R u84 Z1019 84),(R Z2061 u103 103),(R Z2855 u103 103)⟩,⟨Z460,Z1202,Z2340,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z629,Z1563,Z2479,Z3443⟩,⟨Z797,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2694 u124 124),Z3668⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3879,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1062,Z2156,Z2886⟩,⟨Z486,(R u84 Z1227 84),Z2365,Z3292⟩,⟨(R Z675 u30 30),Z1589,Z2544,Z3500⟩,⟨(R (R Z859 u89 89) u113 113),Z1865,Z2762,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z905 84),(R u101 Z1932 101),Z2792⟩,⟨⟨(R u71 Z370 71),(R (R Z4062 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1126 u94 94),Z2260,(R u57 Z2928 57)⟩,⟨(R Z545 u67 67),Z1341,Z2394,Z3325⟩,⟨(R u71 Z736 71),(R (R Z1658 u92 92) u94 94),Z2597,Z3575⟩⟩,⟨⟨⟨Z159,Z3809,Z159,Z159⟩,(R u84 Z952 84),Z2031,Z2813⟩,⟨Z444,(R u71 Z1169 71),Z2299,(R u57 Z3123 57)⟩,⟨(R Z597 u92 92),(R Z1470 u30 30),(R (R Z2456 u44 44) u64 64),Z3385⟩,⟨Z776,Z1754,Z2653,Z3647⟩⟩,⟨⟨⟨Z267,Z3840,Z267,Z267⟩,Z1023,(R u57 Z2076 57),Z2859⟩,⟨Z472,(R u84 Z1209 84),Z2344,Z3226⟩,⟨Z637,Z1568,Z2483,Z3452⟩,⟨Z802,Z1821,(R u37 Z2712 37),Z3689⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1073 u69 69),(R (R Z2167 u105 105) u122 122),Z2897⟩,⟨Z492,(R u57 Z1242 57),Z2369,Z3299⟩,⟨Z685,Z1595,(R Z2563 u58 58),Z3506⟩,⟨Z873,Z1869,Z2767,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,Z915,(R u101 Z1937 101),Z2796⟩,⟨⟨(R u1 Z392 1),(R (R Z4137 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1135 7),(R Z2270 u124 124),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R Z568 u44 44),(R Z1367 u59 59),(R Z2408 u39 39),Z3333⟩,⟨(R u71 Z748 71),Z1726,Z2610,Z3591⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3823,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1000 84),Z2051,(R Z2829 u39 39)⟩,⟨Z451,(R u71 Z1175 71),(R (R Z2325 u105 105) u125 125),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z602,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2460 u44 44) u64 64),Z3397⟩,⟨Z783,(R Z1761 u97 97),(R u84 Z2677 84),Z3653⟩⟩,⟨⟨⟨Z285,Z3866,Z285,Z285⟩,Z1032,Z2126,Z2875⟩,⟨Z478,Z1217,Z2348,(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z646 u69 69),Z1580,Z2487,Z3469⟩,⟨Z808,(R Z1843 u44 44),(R u101 Z2736 101),Z3701⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3941,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1082,(R (R Z2191 u44 44) u59 59),Z2901⟩,⟨Z509,(R u57 Z1251 57),Z2373,Z3306⟩,⟨(R Z702 u94 94),Z1603,Z2579,Z3534⟩,⟨Z884,(R u101 Z1891 101),Z2771,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3759,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z894 84),(R u37 Z1906 37),Z2781⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1102 u30 30),(R Z2218 u105 105),Z2910⟩,⟨Z522,(R u28 Z1302 28),Z2380,Z3317⟩,⟨(R u7 Z716 7),(R (R Z1630 u30 30) u64 64),(R (R Z2589 u113 113) u122 122),Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z938 u3 3) u20 20),Z2022,Z2802⟩,⟨⟨(R u65 Z415 65),(R (R Z4162 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1149 7),(R u37 Z2278 37),(R u57 Z3106 57)⟩,⟨Z579,(R (R Z1388 u89 89) u92 92),Z2418,Z3341⟩,⟨Z759,(R Z1734 u33 33),(R Z2620 u59 59),Z3614⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3829,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1015 84),(R Z2058 u103 103),Z2841⟩,⟨Z456,Z1196,Z2335,(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z625 u5 5),Z1557,Z2474,Z3427⟩,⟨Z794,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u84 Z2686 84),Z3663⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3876,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1056,(R Z2142 u58 58),(R Z2883 u64 64)⟩,⟨Z483,Z1223,Z2359,(R u123 Z3256 123)⟩,⟨Z656,Z1585,(R u57 Z2503 57),Z3488⟩,⟨(R u65 Z840 65),Z1860,Z2757,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3763,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u84 Z902 84),(R u37 Z1911 37),Z2788⟩,⟨⟨(R u71 Z367 71),(R (R Z4031 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1123 u94 94),Z2254,(R u57 Z2925 57)⟩,⟨Z529,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2388,Z3322⟩,⟨(R u7 Z725 7),(R (R Z1654 u92 92) u94 94),(R Z2593 u122 122),Z3569⟩⟩,⟨⟨⟨Z141,Z3801,Z141,Z141⟩,(R u84 Z947 84),Z2028,Z2807⟩,⟨Z440,(R u71 Z1163 71),(R u37 Z2290 37),(R u57 Z3116 57)⟩,⟨(R Z593 u92 92),(R u28 Z1406 28),(R Z2434 u103 103),Z3372⟩,⟨Z772,Z1751,Z2647,Z3635⟩⟩,⟨⟨⟨Z259,Z3833,Z259,Z259⟩,(R (R u84 Z1020 84) u92 92),(R u57 Z2067 57),(R Z2856 u103 103)⟩,⟨Z467,(R Z1203 u20 20),Z2341,(R (R Z3210 u94 94) u122 122)⟩,⟨Z631,Z1564,Z2480,Z3445⟩,⟨Z798,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2700,Z3670⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3880,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1064,Z2161,Z2888⟩,⟨Z488,Z1228,Z2366,Z3293⟩,⟨(R Z677 u30 30),Z1590,Z2548,Z3501⟩,⟨Z864,Z1866,Z2764,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z906 84),(R u101 Z1933 101),Z2793⟩,⟨⟨Z386,Z4075,Z386,Z386⟩,(R Z1127 u94 94),Z2262,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z546,(R u28 Z1346 28),Z2401,Z3327⟩,⟨(R u71 Z739 71),Z1712,Z2600,Z3578⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3816,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R Z969 u67 67),(R Z2033 u39 39),Z2815⟩,⟨Z446,(R u71 Z1171 71),(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨(R Z598 u92 92),Z1473,(R Z2457 u44 44),Z3386⟩,⟨Z778,Z1755,Z2659,Z3649⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3841,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1025,(R u57 Z2080 57),Z2862⟩,⟨Z473,Z1210,Z2345,Z3231⟩,⟨Z638,Z1569,Z2484,Z3458⟩,⟨Z803,Z1830,(R u37 Z2716 37),Z3690⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3884,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1075 u69 69),(R (R Z2168 u105 105) u122 122),Z2898⟩,⟨Z493,(R u57 Z1244 57),Z2370,Z3300⟩,⟨(R Z699 u94 94),Z1597,(R Z2565 u58 58),Z3519⟩,⟨Z881,Z1870,Z2768,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u101 Z1938 101),Z2797⟩,⟨⟨(R u1 Z398 1),(R (R Z4144 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),(R Z2272 u124 124),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z573,Z1384,Z2409,Z3335⟩,⟨(R u71 Z749 71),Z1727,(R Z2615 u59 59),Z3593⟩⟩,⟨⟨⟨Z182,Z3824,Z182,Z182⟩,(R u84 Z1003 84),Z2054,Z2833⟩,⟨Z452,Z1177,Z2329,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z605,(R (R Z1497 u94 94) u125 125),(R (R Z2461 u44 44) u64 64),Z3403⟩,⟨Z785,(R Z1763 u97 97),Z2679,Z3654⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,(R Z1046 u5 5),Z2135,Z2878⟩,⟨Z479,(R u84 Z1219 84),Z2349,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z647 u69 69),Z1581,(R u57 Z2490 57),Z3470⟩,⟨Z811,(R Z1844 u44 44),(R (R Z2748 u113 113) u125 125),Z3703⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3944,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1095,(R (R Z2193 u44 44) u59 59),Z2906⟩,⟨Z512,(R u57 Z1253 57),Z2374,Z3310⟩,⟨(R Z704 u94 94),Z1604,Z2580,Z3543⟩,⟨(R Z885 u20 20),(R u101 Z1892 101),Z2772,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,Z895,(R u37 Z1907 37),Z2783⟩,⟨⟨(R u71 Z364 71),Z4013,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1112,Z2250,Z2911⟩,⟨Z523,(R (R Z1313 u30 30) u58 58),Z2382,Z3318⟩,⟨(R u7 Z720 7),Z1641,(R Z2590 u113 113),Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z940 u3 3) u20 20),Z2023,Z2803⟩,⟨⟨(R u65 Z418 65),(R (R Z4165 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1151,(R u37 Z2281 37),(R u57 Z3110 57)⟩,⟨Z581,(R u28 Z1395 28),Z2421,Z3351⟩,⟨Z762,(R Z1737 u33 33),(R u123 Z2638 123),Z3615⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3830,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R u84 Z1017 84) u92 92),(R Z2059 u103 103),Z2845⟩,⟨Z457,Z1197,Z2336,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z626,Z1560,Z2476,Z3430⟩,⟨Z795,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u84 Z2689 84),Z3665⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3877,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1058,(R (R Z2143 u44 44) u58 58),(R Z2884 u64 64)⟩,⟨Z484,(R u84 Z1225 84),Z2361,Z3257⟩,⟨Z657,Z1586,(R Z2511 u33 33),Z3495⟩,⟨(R u65 Z843 65),Z1861,Z2758,Z3713⟩⟩⟩,⟨⟨⟨⟨Z35,Z3769,Z35,Z35⟩,(R u84 Z903 84),(R u37 Z1913 37),Z2790⟩,⟨⟨(R u71 Z368 71),Z4034,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1124 u94 94),Z2256,(R u57 Z2926 57)⟩,⟨Z531,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2389,Z3323⟩,⟨Z728,(R (R Z1655 u92 92) u94 94),Z2594,Z3570⟩⟩,⟨⟨⟨Z152,Z3803,Z152,Z152⟩,(R u84 Z948 84),Z2029,Z2808⟩,⟨Z441,(R u71 Z1165 71),(R u37 Z2291 37),(R u57 Z3117 57)⟩,⟨(R Z595 u92 92),Z1447,Z2435,Z3382⟩,⟨Z773,Z1752,Z2648,Z3644⟩⟩,⟨⟨⟨Z261,Z3835,Z261,Z261⟩,(R (R u84 Z1021 84) u92 92),(R u57 Z2070 57),(R Z2857 u103 103)⟩,⟨Z469,(R Z1204 u20 20),Z2342,Z3211⟩,⟨Z632,Z1565,Z2481,Z3447⟩,⟨Z800,Z1818,(R u37 Z2703 37),Z3674⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1067,(R (R Z2164 u105 105) u122 122),Z2889⟩,⟨Z489,Z1232,Z2367,Z3294⟩,⟨(R Z678 u30 30),Z1591,Z2560,Z3503⟩,⟨Z869,Z1867,Z2765,Z3719⟩⟩⟩,⟨⟨⟨⟨Z61,Z3776,Z61,Z61⟩,Z907,(R u101 Z1934 101),Z2794⟩,⟨⟨Z387,(R (R Z4076 u60 60) u124 124),Z387,Z387⟩,(R Z1128 u94 94),Z2264,(R u123 (R u121 Z3036 121) 123)⟩,⟨(R u28 Z552 28),(R u28 Z1347 28),(R Z2404 u39 39),Z3328⟩,⟨(R u71 Z742 71),Z1723,Z2606,Z3579⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3820,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,(R u84 Z997 84),(R Z2034 u39 39),Z2817⟩,⟨Z447,(R u71 Z1172 71),(R u101 Z2311 101),Z3158⟩,⟨Z599,Z1487,(R (R Z2458 u44 44) u64 64),Z3390⟩,⟨Z779,Z1758,Z2674,Z3651⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3854,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1028,(R Z2086 u33 33),Z2865⟩,⟨Z476,(R u84 Z1213 84),Z2346,(R (R Z3232 u59 59) u64 64)⟩,⟨Z641,Z1571,Z2485,Z3463⟩,⟨Z804,(R Z1839 u44 44),Z2722,Z3691⟩⟩,⟨⟨⟨Z334,Z3885,Z334,Z334⟩,Z1076,(R Z2169 u122 122),Z2899⟩,⟨Z500,(R u57 Z1245 57),Z2371,Z3304⟩,⟨Z700,Z1598,(R Z2566 u58 58),Z3524⟩,⟨Z882,(R u37 Z1876 37),Z2769,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,Z928,(R u101 Z1939 101),Z2798⟩,⟨⟨(R u1 Z401 1),(R (R Z4150 u60 60) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1139 7),(R Z2273 u124 124),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z574,(R u123 Z1385 123),Z2411,Z3337⟩,⟨(R u71 Z751 71),Z1728,(R Z2616 u59 59),Z3595⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3826,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1006 84),Z2055,Z2834⟩,⟨Z453,Z1182,Z2330,(R (R Z3183 u30 30) u58 58)⟩,⟨Z609,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2462,Z3405⟩,⟨Z787,Z1765,(R u84 Z2680 84),Z3656⟩⟩,⟨⟨⟨Z290,Z3873,Z290,Z290⟩,(R Z1049 u5 5),(R (R Z2138 u44 44) u58 58),(R Z2880 u64 64)⟩,⟨Z480,(R u84 Z1220 84),Z2353,(R Z3237 u59 59)⟩,⟨(R Z651 u69 69),Z1582,(R u57 Z2493 57),Z3472⟩,⟨(R u1 Z823 1),Z1851,Z2753,Z3707⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3951,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1098 u30 30),(R (R Z2194 u44 44) u59 59),Z2907⟩,⟨(R Z514 u3 3),Z1288,Z2375,(R Z3311 u124 124)⟩,⟨Z705,Z1605,Z2583,Z3545⟩,⟨(R Z887 u20 20),(R u101 Z1901 101),Z2773,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487118 ok2487118)
