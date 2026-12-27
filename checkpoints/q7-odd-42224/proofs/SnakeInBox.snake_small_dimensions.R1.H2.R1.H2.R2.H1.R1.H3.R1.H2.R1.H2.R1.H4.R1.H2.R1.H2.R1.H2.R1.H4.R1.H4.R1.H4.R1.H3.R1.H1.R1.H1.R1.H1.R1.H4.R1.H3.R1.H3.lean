import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s505260 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8412634141899923931268) (lf 141304224751857) (lf 9518817198302440767492)) (node (lf 86321931657363) (lf 999917878962176198) (lf 3441021) (lf 86321931657363)) (node (lf 1351717) (lf 15772442787) (lf 138550008840236) (lf 1351717)) (node (lf 20669825044) (lf 132507192090799) (lf 16913129596) (lf 20669825044))) (node (node (lf 13221601413) (lf 1794253) (lf 3326217) (lf 13221601413)) (node (lf 1261025489527685140) (lf 14967087323) (lf 15436144742) (lf 1261025489527685140)) (node (lf 102816082665643) (lf 1044962122311188646) (lf 139650191573046) (lf 102816082665643)) (node (lf 102816283967642) (lf 9445818464106941382832) (lf 138553766936676) (lf 102816283967642))) (node (node (lf 13490069641) (lf 1695943) (lf 3457353) (lf 13490069641)) (node (lf 720662262378037388) (lf 123709890863261) (lf 131951596797976) (lf 720662262378037388)) (node (lf 1062944631225090188) (lf 16712016103) (lf 13893107776) (lf 1062944631225090188)) (node (lf 140200686117051) (lf 2039929) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 10805715081) (lf 14698569875) (lf 3408241) (lf 10805715081)) (node (lf 1318945) (lf 140202699612375) (lf 131951865233436) (lf 1318945)) (node (lf 12953460909) (lf 130307900350637) (lf 16107724912) (lf 12953460909)) (node (lf 17248559265) (lf 141304358887615) (lf 17248559265) (lf 17248559265)))) (node (node (node (lf 1597573) (lf 127008023060679) (lf 141303419248833) (lf 1597573)) (node (lf 117108525670533) (lf 999917328870719638) (lf 10470088732) (lf 117108525670533)) (node (lf 15369281699) (lf 1603338648727093284) (lf 13087719478) (lf 15369281699)) (node (lf 1499289) (lf 140203773452463) (lf 138552693194836) (lf 1499289))) (node (node (lf 73735) (lf 1053962173398220994) (lf 3424537) (lf 73735)) (node (lf 102814874558611) (lf 999920078253867162) (lf 16912539772) (lf 102814874558611)) (node (lf 129205167022243) (lf 66527500755017) (lf 13893058618) (lf 129205167022243)) (node (lf 483357) (lf 1728691) (lf 139653412798566) (lf 483357))) (node (node (lf 95118293082253) (lf 62128917192777) (lf 3473749) (lf 95118293082253)) (node (lf 990879889489035404) (lf 139103053717661) (lf 94568469331996) (lf 990879889489035404)) (node (lf 16040452267) (lf 16712081641) (lf 125357211287616) (lf 16040452267)) (node (lf 105015911309487) (lf 140754200363224) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 14027202705) (lf 186922681532436) (lf 3252619) (lf 14027202705)) (node (lf 53330676293657) (lf 1843297) (lf 100067101294636) (lf 53330676293657)) (node (lf 132504104607917) (lf 139104396091597) (lf 17047249022) (lf 132504104607917)) (node (lf 1630403) (lf 140754603065534) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1597603) (lf 12101532530700077006856) (lf 3195139) (lf 1597603)) (node (lf 30238650343447) (lf 119311441764505) (lf 12886007872) (lf 30238650343447)) (node (lf 1026915284114751620) (lf 1044961022799544484) (lf 116560447045686) (lf 1026915284114751620)) (node (lf 2039961) (lf 62129722695761) (lf 138552827412566) (lf 2039961))) (node (node (lf 1237127) (lf 15906513101) (lf 3506485) (lf 1237127)) (node (lf 88521223397525) (lf 53332555767837) (lf 100065759117336) (lf 88521223397525)) (node (lf 97318390292645) (lf 66528037642313) (lf 125356808634426) (lf 97318390292645)) (node (lf 1024065) (lf 991319) (lf 138555109113976) (lf 1024065))) (node (node (lf 9961593105864873607174) (lf 132506252353737) (lf 3211615) (lf 9961593105864873607174)) (node (lf 12819112095) (lf 9298167940976811344028) (lf 13087506460) (lf 12819112095)) (node (lf 1450033) (lf 16040943787) (lf 138551351017536) (lf 1450033)) (node (lf 140200551866527) (lf 140754468831452) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 12013707411) (lf 990909030104334484) (lf 3449251) (lf 12013707411)) (node (lf 123708011454623) (lf 1585320401323032608) (lf 13892943916) (lf 123708011454623)) (node (lf 132504104607889) (lf 139104127590573) (lf 138551887888456) (lf 132504104607889)) (node (lf 55531042054213) (lf 141304359002361) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 4630814725) (lf 8560262142083443769480) (lf 3449251) (lf 4630814725)) (node (lf 6715326495144419672198) (lf 136903762043081) (lf 14228185172) (lf 6715326495144419672198)) (node (lf 1368229) (lf 131407143526567) (lf 126456051843126) (lf 1368229)) (node (lf 855786745484361882) (lf 141303419363565) (lf 138553498501216) (lf 855786745484361882))) (node (node (lf 9739988966106397196292) (lf 14832738445) (lf 3522881) (lf 9739988966106397196292)) (node (lf 121506572230805) (lf 121510733455517) (lf 109961363914776) (lf 121506572230805)) (node (lf 130303739076749) (lf 15638257893) (lf 138550948364346) (lf 130303739076749)) (node (lf 1564735) (lf 1040439) (lf 1564735) (lf 1564735))) (node (node (lf 927837191354318982) (lf 8855446076609906966672) (lf 3490145) (lf 927837191354318982)) (node (lf 12819095703) (lf 105785658223678075989245982) (lf 117658213859356) (lf 12819095703)) (node (lf 106114751783085) (lf 68727060930605) (lf 14362894422) (lf 106114751783085)) (node (lf 9371806279240076607646) (lf 140754468831452) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 46731190542357) (lf 122610110881943) (lf 3187075) (lf 46731190542357)) (node (lf 123705863938193) (lf 9445746397715736690848) (lf 125355869110316) (lf 123705863938193)) (node (lf 12550824099) (lf 8855504637150434525356) (lf 16107823216) (lf 12550824099)) (node (lf 117111747289221) (lf 141304358969585) (lf 117111747289221) (lf 117111747289221))))) (node (node (node (node (lf 1106053) (lf 8412670172895966150788) (lf 141304224751841) (lf 1106053)) (node (lf 117108525670547) (lf 999917878962176150) (lf 3506557) (lf 117108525670547)) (node (lf 6778298403) (lf 8634112179769926238370) (lf 139649520484396) (lf 6778298403)) (node (lf 12819292311) (lf 140203907735783) (lf 17047347326) (lf 12819292311))) (node (node (lf 11074183301) (lf 1925325) (lf 3162383) (lf 11074183301)) (node (lf 1261025489527668744) (lf 14832853203) (lf 16107233392) (lf 1261025489527668744)) (node (lf 102815948431523) (lf 1071984270166769830) (lf 105565599039546) (lf 102815948431523)) (node (lf 855786745484361882) (lf 9445818463007429755056) (lf 139653278580836) (lf 855786745484361882))) (node (node (lf 13490135177) (lf 1827023) (lf 3490121) (lf 13490135177)) (node (lf 990879889489084564) (lf 139103322218653) (lf 136349643374616) (lf 990879889489084564)) (node (lf 1062946280693858444) (lf 15638257865) (lf 116561118134336) (lf 1062946280693858444)) (node (lf 140200686117047) (lf 25233924200) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 11879456905) (lf 1744981) (lf 3457393) (lf 11879456905)) (node (lf 35736342749209) (lf 140202699612319) (lf 136349911810076) (lf 35736342749209)) (node (lf 11879686289) (lf 139104127639725) (lf 16644595832) (lf 11879686289)) (node (lf 1153027620231053472) (lf 141304358756543) (lf 1153027620231053472) (lf 1153027620231053472)))) (node (node (node (lf 1204359) (lf 8486466157489704943750) (lf 9482770506746634698944) (lf 1204359)) (node (lf 954846693886673028) (lf 123709622509781) (lf 11543830572) (lf 954846693886673028)) (node (lf 11611185285) (lf 13134568226422339960868) (lf 109963377180726) (lf 11611185285)) (node (lf 2039991) (lf 9372026984762365821102) (lf 139652204838996) (lf 2039991))) (node (node (lf 188423) (lf 6241755205) (lf 3490073) (lf 188423)) (node (lf 120409073885339) (lf 1810525) (lf 17046757502) (lf 120409073885339)) (node (lf 1053937981860438178) (lf 66528037642341) (lf 116560715481146) (lf 1053937981860438178)) (node (lf 1024059) (lf 15168323762) (lf 136355548954736) (lf 1024059))) (node (node (lf 95118293049477) (lf 53331750363153) (lf 3490133) (lf 95118293049477)) (node (lf 2214846487) (lf 139103053652125) (lf 100066027552796) (lf 2214846487)) (node (lf 12819226791) (lf 16175145161) (lf 126456722931776) (lf 12819226791)) (node (lf 105015911309471) (lf 2072701) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 7674638256168252833928) (lf 990910679573217476) (lf 3375481) (lf 7674638256168252833928)) (node (lf 53330676293649) (lf 12986944728738600452128) (lf 102266124582956) (lf 53330676293649)) (node (lf 12953460881) (lf 139104396091565) (lf 125357748158536) (lf 12953460881)) (node (lf 1728707) (lf 140754602934462) (lf 1728707) (lf 1728707)))) (node (node (node (lf 873787397950718084) (lf 8560262142083443769540) (lf 3326211) (lf 873787397950718084)) (node (lf 87421443301523) (lf 123709622509769) (lf 1597575) (lf 87421443301523)) (node (lf 15503515811) (lf 1062977070777794724) (lf 117659958689846) (lf 15503515811)) (node (lf 136352328237208) (lf 13577312605488510992464) (lf 139652339056726) (lf 136352328237208))) (node (node (lf 1368199) (lf 14832738501) (lf 3522869) (lf 1368199)) (node (lf 88521223397517) (lf 105181121517887267174711324) (lf 102264782405656) (lf 88521223397517)) (node (lf 97318390292621) (lf 132506789404901) (lf 126456320278586) (lf 97318390292621)) (node (lf 368669) (lf 991287) (lf 139654620758136) (lf 368669))) (node (node (lf 1187975) (lf 123709085524113) (lf 3244383) (lf 1187975)) (node (lf 10671579287) (lf 9298154428528259072156) (lf 109961632350236) (lf 10671579287)) (node (lf 62126769446959) (lf 1071986469458690218) (lf 139650862661696) (lf 62126769446959)) (node (lf 140200551833775) (lf 17181941996) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 10403111059) (lf 990910679573102740) (lf 3473785) (lf 10403111059)) (node (lf 88521223381137) (lf 123709890961569) (lf 116559775957036) (lf 88521223381137)) (node (lf 12550856883) (lf 130307497500845) (lf 139651399532616) (lf 12550856883)) (node (lf 117111747322053) (lf 141304359002353) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 10000343173) (lf 8560262142083443753096) (lf 3514795) (lf 10000343173)) (node (lf 7895918115861830975622) (lf 119311441666201) (lf 14362402902) (lf 7895918115861830975622)) (node (lf 1450151) (lf 131407143297191) (lf 131953610063926) (lf 1450151)) (node (lf 104466155454634) (lf 141303419363505) (lf 139653010145376) (lf 104466155454634))) (node (node (lf 9740205138888510980100) (lf 647239) (lf 3227975) (lf 9740205138888510980100)) (node (lf 121506572230797) (lf 139103053766813) (lf 116558433779736) (lf 121506572230797)) (node (lf 792728653582860428) (lf 136905372803303) (lf 139650460008506) (lf 792728653582860428)) (node (lf 69823350956079) (lf 843863) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1187857) (lf 14430150867) (lf 3514795) (lf 1187857)) (node (lf 14966579351) (lf 123710025195735) (lf 123155772080156) (lf 14966579351)) (node (lf 12953460911) (lf 139104396091627) (lf 15033983072) (lf 12953460911)) (node (lf 1581121) (lf 2089087) (lf 1581121) (lf 1581121))) (node (node (lf 1677893637) (lf 119311441649815) (lf 3219847) (lf 1677893637)) (node (lf 123708011454621) (lf 15504023779) (lf 126455380754476) (lf 123708011454621)) (node (lf 12550824083) (lf 1957999) (lf 16643981391) (lf 12550824083)) (node (lf 125907840311429) (lf 141304358969569) (lf 125907840311429) (lf 125907840311429))))) (node (node (node (node (lf 1204357) (lf 1630279) (lf 141304224686273) (lf 1204357)) (node (lf 86321931657349) (lf 972895731106496662) (lf 3383707) (lf 86321931657349)) (node (lf 6778363941) (lf 1603340847951945796) (lf 102266795671606) (lf 6778363941)) (node (lf 855784546461073558) (lf 140203907735727) (lf 131955623329876) (lf 855784546461073558))) (node (node (lf 13221666949) (lf 1794255) (lf 3211535) (lf 13221666949)) (node (lf 1269787) (lf 14832853147) (lf 16644104312) (lf 1269787)) (node (lf 129205167038635) (lf 1908841) (lf 13087752250) (lf 129205167038635)) (node (lf 532539) (lf 1859795) (lf 136354877866086) (lf 532539))) (node (node (lf 86321394720901) (lf 1958095) (lf 3391829) (lf 86321394720901)) (node (lf 990879889489084556) (lf 139103053717709) (lf 138548666662936) (lf 990879889489084556)) (node (lf 12819243183) (lf 16175145189) (lf 117660629778496) (lf 12819243183)) (node (lf 140200686117039) (lf 17249018089) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 14026940553) (lf 186923151433796) (lf 3482023) (lf 14026940553)) (node (lf 53328528777241) (lf 140202699579551) (lf 138548935098396) (lf 53328528777241)) (node (lf 16174686381) (lf 139104396091621) (lf 16912449603) (lf 16174686381)) (node (lf 581699) (lf 140203773386943) (lf 581699) (lf 581699)))) (node (node (node (lf 1335431) (lf 1646665) (lf 9482770504547611443392) (lf 1335431)) (node (lf 1237015) (lf 119311441764553) (lf 12214919222) (lf 1237015)) (node (lf 15369347237) (lf 1062977070778040516) (lf 12214460470) (lf 15369347237)) (node (lf 1581209) (lf 9372022478413690945710) (lf 126458199326806) (lf 1581209))) (node (node (lf 581639) (lf 14027432133) (lf 3522841) (lf 581639)) (node (lf 837756402579759250) (lf 53332555817045) (lf 85772107743256) (lf 837756402579759250)) (node (lf 1053944579064422562) (lf 62129454227529) (lf 117660227125306) (lf 1053944579064422562)) (node (lf 532525) (lf 1040505) (lf 138554572243056) (lf 532525))) (node (node (lf 112711552966797) (lf 114912724066449) (lf 3539285) (lf 112711552966797)) (node (lf 6375596055) (lf 9298167940976811344076) (lf 102265050841116) (lf 6375596055)) (node (lf 16040452263) (lf 16040960235) (lf 131954281152576) (lf 16040452263)) (node (lf 140200551866551) (lf 208915598770268) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10134659219) (lf 990910679573217428) (lf 3408249) (lf 10134659219)) (node (lf 106113677910173) (lf 1585320401457348640) (lf 105564659515436) (lf 106113677910173)) (node (lf 16174817457) (lf 132507057627309) (lf 131954818023496) (lf 16174817457)) (node (lf 1859779) (lf 1153061708313116862) (lf 1859779) (lf 1859779)))) (node (node (node (lf 2483101701) (lf 8560226109437932765320) (lf 3350935) (lf 2483101701)) (node (lf 118209782145171) (lf 136904298930391) (lf 13422878792) (lf 118209782145171)) (node (lf 15503646887) (lf 131407277777095) (lf 123157516910646) (lf 15503646887)) (node (lf 1414164371814563866) (lf 13577312605488242360368) (lf 126458870415456) (lf 1414164371814563866))) (node (node (lf 1630343) (lf 15906480325) (lf 3359035) (lf 1630343)) (node (lf 121506840682651) (lf 123709890977949) (lf 105563317338136) (lf 121506840682651)) (node (lf 95119232770189) (lf 136904835916005) (lf 131953878499386) (lf 95119232770189)) (node (lf 1024045) (lf 1040487) (lf 139654889193596) (lf 1024045))) (node (node (lf 1302673) (lf 132505178546321) (lf 3408225) (lf 1302673)) (node (lf 12819095707) (lf 9298167940976408625308) (lf 13892812828) (lf 12819095707)) (node (lf 62126769446929) (lf 1941613) (lf 13423370312) (lf 62126769446929)) (node (lf 140200551833759) (lf 17181941980) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 7748434236364146507923) (lf 1761367) (lf 3506553) (lf 7748434236364146507923)) (node (lf 123705863938201) (lf 8302034753247350751392) (lf 117659287601196) (lf 123705863938201)) (node (lf 12282388643) (lf 139104127393965) (lf 14228774996) (lf 12282388643)) (node (lf 112713432342661) (lf 141304359002337) (lf 112713432342661) (lf 112713432342661)))) (node (node (node (lf 11074084997) (lf 1695949) (lf 3547567) (lf 11074084997)) (node (lf 7896026202252887867526) (lf 9150593986187843141784) (lf 15033491552) (lf 7896026202252887867526)) (node (lf 1044931881714614408) (lf 1071984270166999238) (lf 136351656640566) (lf 1044931881714614408)) (node (lf 104466155454618) (lf 9445818464107210014896) (lf 131956697071716) (lf 104466155454618))) (node (node (lf 9731907717) (lf 778319) (lf 3342663) (lf 9731907717)) (node (lf 121506840682637) (lf 139103322218709) (lf 125354526933016) (lf 121506840682637)) (node (lf 1062946280693907620) (lf 16175145191) (lf 13087801408) (lf 1062946280693907620)) (node (lf 106115691405487) (lf 843831) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 2214731785) (lf 14698602707) (lf 3391845) (lf 2214731785)) (node (lf 14966841503) (lf 140202833862871) (lf 125354795368476) (lf 14966841503)) (node (lf 16174686383) (lf 132507057873069) (lf 15302418532) (lf 16174686383)) (node (lf 1441187619047604256) (lf 8523604031) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 5704458261) (lf 118211661586583) (lf 3391869) (lf 5704458261)) (node (lf 123708011454609) (lf 15772475619) (lf 131952938975276) (lf 123708011454609)) (node (lf 837769598262853778) (lf 132507192090855) (lf 16644694136) (lf 837769598262853778)) (node (lf 125908377182341) (lf 141304358904001) (lf 125908377182341) (lf 125908377182341))))) (node (node (node (node (lf 1335429) (lf 98531217821735768159698950) (lf 141303956250817) (lf 1335429)) (node (lf 117108525703317) (lf 999917878962077846) (lf 10201653272) (lf 117108525703317)) (node (lf 11611185315) (lf 1603340847951945764) (lf 105565330604086) (lf 11611185315)) (node (lf 1581239) (lf 140203773485287) (lf 136353669906516) (lf 1581239))) (node (node (lf 7231862348606289805445) (lf 1794243) (lf 3408153) (lf 7231862348606289805445)) (node (lf 102815008792731) (lf 14967070875) (lf 16912449543) (lf 102815008792731)) (node (lf 129205167055019) (lf 66528037642343) (lf 109963645616186) (lf 129205167055019)) (node (lf 483373) (lf 1859763) (lf 138553901154406) (lf 483373))) (node (node (lf 95117487743109) (lf 1712209) (lf 3424597) (lf 95117487743109)) (node (lf 990878240020267148) (lf 121510330736797) (lf 139648178307096) (lf 990878240020267148)) (node (lf 12819226795) (lf 136905372803273) (lf 123158187999296) (lf 12819226795)) (node (lf 140200686117023) (lf 17249018073) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 11879587985) (lf 186923151433748) (lf 3506545) (lf 11879587985)) (node (lf 53330676293661) (lf 9371954918371161129118) (lf 139648446742556) (lf 53330676293661)) (node (lf 106114751766673) (lf 132507057823917) (lf 16913031292) (lf 106114751766673)) (node (lf 1614019) (lf 140754603065566) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1597587) (lf 12101532530700077023300) (lf 9482761497348356702400) (lf 1597587)) (node (lf 30238247673875) (lf 136903762043093) (lf 12483354682) (lf 30238247673875)) (node (lf 15369281669) (lf 1062977070778040484) (lf 13893025846) (lf 15369281669)) (node (lf 2040001) (lf 1974385) (lf 136353804124246) (lf 2040001))) (node (node (lf 1122439) (lf 14832771277) (lf 3391797) (lf 1122439)) (node (lf 981886983952621714) (lf 68725987057749) (lf 94568200896536) (lf 981886983952621714)) (node (lf 3288703013) (lf 66527500738633) (lf 123157785346106) (lf 3288703013)) (node (lf 532509) (lf 991335) (lf 139654083887216) (lf 532509))) (node (node (lf 253969) (lf 123709085556881) (lf 3195229) (lf 253969)) (node (lf 10805829783) (lf 8265136760400524181660) (lf 105563585773596) (lf 10805829783)) (node (lf 16040583343) (lf 15906726059) (lf 136352327729216) (lf 16040583343)) (node (lf 140200551866543) (lf 141304224653533) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 10403094675) (lf 972894631594852500) (lf 3424633) (lf 10403094675)) (node (lf 123705863954589) (lf 1585320401457250336) (lf 13087637548) (lf 123705863954589)) (node (lf 16174686353) (lf 139104127590605) (lf 136352864600136) (lf 16174686353)) (node (lf 1613893) (lf 140203706269886) (lf 1613893) (lf 1613893)))) (node (node (node (lf 4630585349) (lf 8560262138234951729288) (lf 3416479) (lf 4630585349)) (node (lf 118209782210711) (lf 123709622509721) (lf 1695879) (lf 118209782210711)) (node (lf 127005875298467) (lf 131407143526599) (lf 125356540198966) (lf 127005875298467)) (node (lf 105015911211163) (lf 13577312604388730732592) (lf 136354475212896) (lf 105015911211163))) (node (node (lf 1122313) (lf 15906611405) (lf 3350935) (lf 1122313)) (node (lf 86322065875085) (lf 139103053766869) (lf 13087473688) (lf 86322065875085)) (node (lf 130303739125901) (lf 128108608659657) (lf 136351925076026) (lf 130303739125901)) (node (lf 1024029) (lf 1040471) (lf 1024029) (lf 1024029))) (node (node (lf 1433745) (lf 8265082710607389065360) (lf 3440993) (lf 1433745)) (node (lf 14966579355) (lf 1826911) (lf 116558702215196) (lf 14966579355)) (node (lf 11879702701) (lf 68727060930661) (lf 14228676692) (lf 11879702701)) (node (lf 9371810785588483047582) (lf 16980476124) (lf 9371810785588483047582) (lf 9371810785588483047582))) (node (node (lf 1220629) (lf 122610110881991) (lf 3539321) (lf 1220629)) (node (lf 106113677893777) (lf 9445746397716005191840) (lf 123156845821996) (lf 106113677893777)) (node (lf 12282388627) (lf 9298240007368016167116) (lf 15436734566) (lf 12282388627)) (node (lf 125908377215173) (lf 141304359002305) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 13221568645) (lf 1679555) (lf 3178761) (lf 13221568645)) (node (lf 1253401) (lf 6376104027) (lf 15301927012) (lf 1253401)) (node (lf 1400875) (lf 1071984270166999206) (lf 138550679928886) (lf 1400875)) (node (lf 104466155389082) (lf 9445818464107209818288) (lf 136354743648356) (lf 104466155389082))) (node (node (lf 13490004101) (lf 1712335) (lf 3408201) (lf 13490004101)) (node (lf 121506572181645) (lf 123709890928797) (lf 126454038577176) (lf 121506572181645)) (node (lf 1062946280693907596) (lf 136904835915977) (lf 109964048269376) (lf 1062946280693907596)) (node (lf 106115691405471) (lf 712759) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 5435957257) (lf 14430134419) (lf 3457381) (lf 5435957257)) (node (lf 8191210140627843104918) (lf 140202833862815) (lf 126454307012636) (lf 8191210140627843104918)) (node (lf 132504104607919) (lf 139104127639781) (lf 15436636262) (lf 132504104607919)) (node (lf 12953575585) (lf 141304358887647) (lf 12953575585) (lf 12953575585))) (node (node (lf 5704425477) (lf 122609976533143) (lf 3416479) (lf 5704425477)) (node (lf 8338730055520019054755) (lf 15504007331) (lf 136350985551916) (lf 8338730055520019054755)) (node (lf 303125) (lf 140203907735787) (lf 16912449615) (lf 303125)) (node (lf 7822338331541218279556) (lf 141304358772929) (lf 7822338331541218279556) (lf 7822338331541218279556))))))
set_option maxRecDepth 524288 in
private def p505260 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ec05482cd002608cc117801d0262018c013401d803a050a023c1ab0a45007600e8052805f06d41018159005e098c02386170766142c246850f036e06ac26585050272143c28482c1091a04941f6816d02760d541ae83610202146c2db851707861174185416d858204941f6813e82b30ecc1d785190a2a00bc28581d50c2e06d41558159012201f40c684b082b31114225847f08b611b424183c3079a0c9419883550a3605b41fe8383073901560d58504805f185c01783b300aa06dc07d84ca8273059c0ac80fb00b206f4053819f024a04cc16080c1001e002404540bf87fe149202ac3b3013a0754246850f04a500be0da8617005e011c10183cb04c6087c11082ab0766075428d848d0a2a12c403e826703561114225850508fe116c0e0845508da120c21883c3079a060419285b707220d5408083130bee058411980e102860b3405f8138808f063430b402f8436011c1018055005e0f2c13180df03b2080c020805484070ecc2744055808e0f2c13180df04420154101821b875a0ecc1d785210a320ff42f0420b82860d541e6420383b20ecc246405582d203dc02a41d98bf207561d6861c82d717fc09f4139854a03c4060804b0bd103c6152819c81bf087411282cc813b0ec41d9851280ab095423e404782d6011c15a405380d608e402482d2808f0f2c131840905a205a4128834b07460e841ae804700a600bc1288409074201540ea834d054a0a8417c80f1029e05240db81ab033e0dfa02ac2f3036e06ac0f181bd06fd014e1e58263081209440b482d106960e8c1d0836706ba011c02980050006001c004810b069a047415182a5054205340c6838d01e2016418c82f907560a4c0be809d037a037a029c25106960e8c11b826300a60a4c07e8055042903f60f3820280ab0e840f48035069a082c1518317075617a40db81ab06fd014e0ea82030435011e11b805300ae015407e8041071a01ac0248139008e0b4c0f1811d044e0a8c0ec83190bd20eaa15ac16b075a140a0b5c409056a05ac0db84c8856b0ecc15a45258382078a1bfc5250582133215ac40904a205a431982d10a120b040b8c1b7099505ae12884f1091613bc15a82c106fe18d40b8816a8c6b13c4277863485a305a41a582d08c6b0d2c1a6463386fe0d741cf42538526094a318c5f900b205640f146178766141a1f6c04b017617a40d0434d87420e8c11b834d04510b561d6861684a70ffc16e82f904a60b5216fc3b30a3107560f381e9042505ae0af85f905be0fb20adc16b02b5074e0e981d500b10b562fc83ea85a3091411f83a0843f087c11382cc84430b5411082d08c5f0e0c1f3462d821e0c3a315c107024604ea314c12301fd189e02480f30191189617f83aa80a30144133446f85920a76138827304b60a72216c42d0b69106612483c3083211ba311c07d0145117e22f830488e3010c10b4091855e099a000c091011e0002216c1b10aa510a62388428882f0cac20b8180883b1074216462186ea184a30fc24905e118761d98520861707c4196830a8c3703a4050461983e209a230bc3af0b5118560808180885f01f41344417885e105c23683c28c2701340a1442b8786028423a845b085505060928140866f0bec10483370641184611b834f045107de17d81f7066e0c420fec10f03fa0c4218dc31b02390ca612e828082bb057402c4327864e0ca4270432787860c9419583270662137426f84d305f60ec41d984d90996082408a832086530f0c19484d3064a0eb41d783b10766139c26f84d909960e0c307c209022a0c8a194c3c3064a0cbc19484dd09be0bec1d683b309ce132c1c182a7822a0c7a0afc17102be016206bc0d7054e0b9a306c3c3065e0eb42d1460b8902111e23884468c0b181402c80a703960672302c1210c0917fe09085fe8c130fdc1e9460784120a22302c1c90335180e28281a709d1073e0e781d100b1180616e83ea8bff029c02c45fd82460682043c087037f0b2412d826c837b06f40df45fb82ae01622e3c4db09ca139c26483f50b8d13ae0d681a509d517e60e281c700b117de15782f08beb0aac17845f380a209a22f8c3f1079117be0d884c48bdb06c427245eb835a06c428045e982f605e400945e7836216c2186c2fb061917961b8830e8bc70d9418743d186aa0aac1e845cf846a173a2f0c38307d1177e10482848bbb079c0f48216837f06fc02c445f88be119422445c3828a034402c4461888a11fc230445d8b8611720adc15b00b1176e23f845c8bb30dac1e945d78432085c116820288330bc420c845686cf0d9c0b4825108120e8a219c433088905b60b6816102ca15320b6c4ed02da13f22eac37107a5174e20a846c8aaf155c00945d1832206342a7448f8a4a123c00945cf84660f622e3c3d307aa0d8c2e345cd85920f5223cc2bd04d9116622d8458886711fc22a442381a601cc04c42c185820ad4114441f883a10ca20dc25b0501014620d84308077014401d842308f2107a2e5c049028511f6024806a884b05a40f140f181e203f402c441b8836112a208c47f08f900060008051082211ec21245c988ca117a21cc41d0871171e15b82c5045117161b283d2882b11fc22244138002105420945c388fe11b22e0c47f085d16fe0cb813e81df03e407780588b7b03ec0f145bb83e209922dcc1f704d516de28b832b0a35) (ReplayFast.packedGroup 6 0x7aa0e2c389038a0fa2199c3f30bc10c36199830c86070b2c1b483d680bf03dc02f42a786fa0bf418f40cd828614dc19283af07620ecc1d685330a5a141429d80cd0a6a0e0c15382fb0a620cbc3078526854f0c9415340cd822a03320b2c1650c2503360a1853706620cac066405f81da016202ec05f00ba0bba014c2490051050e18181430a7110c612d828f04d9050e0c78142869f0404188434b860a0d2c10741438362148a096c10b0096050c09d834f0259099e1338454884707c429843038316141418183f1077214ea06dc2850502036c036809880f30ac403c843305d9108612482ee87fb0dc4086814c837706ec0a981dc8607063c29181af09d613341e983630a520f541ba830284cf1054133430385760c0a1a2c403072101ee17d832080330d142f1401780f6005405184270b8210540c08019085d005600a801707f91066099825100eb05e403a42e383a20b8c1f7415d82de0572204c1af0aa10ff62f9818087db187c2d643a384d609b401280de83cf05d40bb81e687230a541e4438d80fa099a1c5c09504be177a0b3c1670b95033629883370a4d032e06580cd05d9045e17f8117063d0dfe2c080110012003c12842598aea0962009c36b06ea15e40088009001e004a0f5c1eb03da0eaa1b3c37107ad038e07180cd0141022e037808a86c30d7c1eb4259801209621a6c08d03090cee2a0833a84430024110430f861e0a121a5c5db087d0cd628780110012003c11d430f812e03cc140407980f20ac4133414d85f60cd418740d7863a0c840a680d686070024181433f86d60f62179c00905e5086e004821a86770044007800904710c6619f830b85320f2210dc00f0022086a181c011001e123a110c011001e088212cc01104b10be616b83ea855b0ab40b842f38022003c11e413d866a0bec188830f046a04f2173c40106760f2216cc38706390b4e024813a85a30e1c17e835281e305ec078800e826705ec09942cd82f605e410142c182e607340cd42b5807a01aa151c1bd00b2029c0cf429382f20682138c575024604940048259801e08a212bc3a902f2079c13842558a8204940048541024604940078238833313540cc40138946004a129c49d04a909462548252847f121c128423d894a08fa11dc48d047908e62488238845312642ab42278936089a112c4a1044908862448220843f127c10f421d8956087210dc48b0435081e24a820683d3125c11441e5806a07a2016c23b03ca00b2114c49304510046008822880130024114400f801e08a2009c561002509562ad801284a7159c0094251896e004a11fc563002508f62848012847314f400942278ab2004a112c55f002508862688012843f1574009421d8ad2004a10dc4ef0025081e2aa80128407089c00941e983d2004a0f5c1eb0025079e0f3801283db07b40094201886e10820ffc4690875076623d844e8397116c22141c988ca118a015c465088100060158000833313442e341978662106201dc5dd0bad00a6014803a82830d8c0a04171847a0b6201cc029007100b6016820682d707341f7413d83ce07fa09bc23f04ad04d611f8258813700c404d409980620262079c24305cd037e0f3820081af09141c540b183da0c0a040c24301ad00be01884228047008c0c3802f0101024e104831c810b08242384081876605c2017c02f030e008a017c02f0766143a017c02f0109018e17d830e805f02040318023003a098c01781e307fe0752040c06300460074040808587660152040c263005e0ecc131850909621454049807d010100be01781bc810304040134063831a008a028c4850869009e15780508047037c01380230c2e12442a0804700ce01860b9860480a7019c2e1402781be011c29e80270a8200742488023010a031405381630bf5009e0238023028a185c2488541039605b2011c047036e133c0118617092215040b98027055e151c07c8604804f185c02984b5036e133c031813102e6008c24885410a7a02e4080813d026e04ec091819d015602a40588229002608d401380610c09018e03180468047014c30b84910a8214f400e8263036e133c040804702e604c40498023009a04d411480ab0331024e09e81370125020602986170922150400e8263008e07240e58059005f012401780238192031401180a90115014e02380530c2e037c0b984910a8203cc302405381be12442a0853d003a014c031c617039a018a029c053026e0202049c0930192031409d80ab01520d3c0458229003608c4035413d827a050c091804b002617a4099c0a903390216099804b032d02060648081010a004c2f480758246066a029c07500a605ac0258135032d05ae0b580c480a70124313813f010202140294137809604dc0cbc5e90335024e06285ff027501d60a18049028604f4309804b0242048c09285e900b2004c11480a70102024c130807482db058c02c402f818a065c09d401d836a00bc00e818709d9007601781870039056611b8239027d04e601880330309007600e80df836e133a00ec02f030e00742a0853d058200bc06f81ab0a4604c60b980f1824a066a06fc02f075a154c0e68046803b00bc0c3801c8177040405cc07d00a301440c0401d808e0f2c131802f09220074031c3ad0aa5014e0918012803b05cc06f821f039a066c0ce860501e2048c30880b50172)) (q (ReplayFast.packedGroup 6 0x32e22280a383e2117a014c38d088e115c226841d087201f407481bb0c36077400b80a305e2032c0aa802880e30ee41da80710316146428d82e7031e036e089851e80e30ee4038818b031e141c06d82bf01bf06bc26540db83160ee41da85190682063c28383c900e20e3c13183db08160f2c0d7822080e30ed41dc83b70482096c04f843104d6036c0c5851906820f240c7850700e2100c22d407187720ed428c818f0a0e08342188025071e096c1d683db081606940a1807107560bec06f8179846a0f5a038c07102f208ea06dc25b03161464285820901b509060c58512846316c4131844b0a3a163c2d2856f051a08c415e824104d508be0db81b5099e13b415c82c7045e0cea12bc28d0b71091612e840884830904012838b047a05d43124243835a0d9c27f4233835e137a118c5a50b1e147422585870ade177c10481490062106c18782a1075609ac136802503cd0776074838d089a111c21c845703b908be17e837c8443147c28882c90995077617683dd03b907862c384e3059216c20e1c1df037a070c2c341df8b12139416382b906fd070e0de844109e617642c241bd85920adc1628220833f16c427f85ab06d60f5a0cdc07f00620254030823d0216172a0a4c2ff074a082414685df08360c3c01882a1049504d6236841508ee107c03e842f030207bc1a740fd836206bc2d885cd09c5034e1a0833d081901fe069857d02920ed41dc857700fe143a069c0fd0b0204d406983ad0a52160c1fb819a829303f40a48580833706942a04169882610f207ec19b0b0603f42be81b10a82090c12283b302d2143a0cdc0fd075a15f207ec1b101f905b608d813a80ff04541a0807e82d3070c1f74135848609141d683b3026a160a0afc1f106ae099430583cc81a70eb40698582826b05ac28740fd831e150201dc0fd042600ec032813482b3100c02a414f89d20efc27a4149848a090c2c183f107cd05160d684e8827f09241c941138362141a03ac1130465001e0038074824704fc09d835502020c1a07fc2bf05e9001e0068007028a03fc06a816c8187030c0ee40ff82460a4a061c0e90bdd001e091800d000e030c0bc81070c560b4c026801106020a4c07f80d500b104de006800701860b241eb837506c60042094c3f1024f0f4c11b83d481db0adc1628334818702ac16685fc81670314024863080af0d841eb836f0669015616183d4803b015c0ef80550c060154282801d05e606ac28f4055891a143c02b805f01da057c05984e9003a07841ea8054817b022421840b5874208c41ce40b38242067c05580b3017a04fa02bc01d03b6015c0b482f30a3e11940938425080e147424680230a2204a4026804b026e030c12b80b4826f012c04180b70476048c0cf412981920224041862b0475049e232805702d20074246850f037a012406285bf015602f61b6835d066902d605581290669015e274845d00ab06d428f401d803a0d6c0ed84690a21007602a801d06b611c4246850f035606d428284e902d210941ae8125089e06f200ec35b03b6123428784070a3a0074288847100ae06ac0da850509d205a41ae8125027e0124151405786b6076c203851d003a1444238838100ae123428781ab036a141427481bd024e066c1ae83a706a501561ad81db091a143c02f80f7016a02f4203851d003a144402a8470817b0d6c246850f00be02d407b80bd00ab01540de8127033d02f61ad848d0a1e017c076815f01f6145405a80e10556076c2388511003a147405e8355026e1154178824706920e840a78149033e015209bc411079902f61ad81db08e2144400e851d01f61234287805f01da057c05a80bd01ee0564117839f073a0d1c09b422f829e052409f819f0c050566246850f00be03b40af835b045e0e7c0a4815908650d6e1ad851e825304cc0cd812904750d6e202835a88e30b1c15c833488d300740c7851c88cb117402a851e88c70aec1ea445d880a0f541adc3d306060aec1ad833488b706c428f444f809204fa17bc2dd052e0bda119c17905fe041c31441a384da08cc0d1437d824a0d741be8352881302ac154433f86aa0dac18381050a05090612d8408806700cc01a832280ff09041228322802b01fc00a424b874a092a096c0070259042619c810882cb0db40b2425782f6095a186c3650619004e1b1801285e7101419f42d985fa0b6210dc4f104350a1e2be82f28287050c29b40938b060024049409b86c60f4a049c5830022003c10e402f85020a1c1d283a904be0264017809301ae036404d444b8b0e096c2c7444580fa18621acc1a909c501ee19c807a849709ac136802500da07b20a6c3570a2e0d541ac814d021a13a2075c24b01d60bc21a8c0a9018d09de0e683e884df09dc1f34233858e0ae400441a384de09b411980de81370d440d1407380e6026a133c5ef096904d6118813481cf039c158826688870aac1ea40fd846a03f2220c5890802161221dc50107e2140a21bc1b509d910d61048216886706d4274426784ce0bb2069c24504860f9a04dc0d3013510261458478874705d40f24369836e1022087c5ed099d042617d810f02120794190422189aa08821afc25b05160af41d142618afa0d7c1b782f2829715f41b4835b05e5051e1a18209064503fe0a3814b01fd05f6008817c80df098403782a882fb003c00481e902fa) (ReplayFast.packedGroup 6 0x133c1a082bb07920cec1c3826f05b1005e1f883d5025206b40d784e909920ef415d84fb04360d041c382d904de0f22002c14f035a014a000c021031e062c1e0802f0002050c0d281ab0aa100060c7818b004200bc06d83bd00da0d0401d80c7013e01341c883c906160a3c00081b10a8e14fc2a1807d01220abc22380b90902040400281650a9a057c1e6854906aa018a002c07f0682063c0c58017000a000c025808301320cea00bc07f000e08e409e800b02f604cc05481a1039e049412a81630b960b84317837680030ef413a84a70aca15442cc85710b1203a403e8017014e0004085816501e216b42d08249065a07c4222844d0892107c20e802b0302007c1078103011e05a4016400180fe03a400b807d0afe12a42b28007013e106412881b9039e05ec12f805b07560bec2d08445089a10e420f841d0302007c0808103000205942d681530185029e03f84a9000e027c05382510096042c041837f01330b8412e83eb07ce07440e7809902c600f418d8288814f03a40bd80a904be06841d5812505f60dfc2d082e1055211141f382ab088e0e0c22b83ec80db044c2d3404d80fe00841fd83f9078a0f1c0c7818b005e031c003803b06d20304111804d014e06c42a6854700da08e408580d701e214fc2a480bb0a860b1c05e40bb855e057a036c07f02f604cc12f83ab07c60a0c14082fb00da08242a480d906a1029e03f804d095215442d6859901d202ec08580d70ae2092407885a1065a032c309815102ae058c02c81cf014e0b941f7819d06f60ea41ca828308ce033c22c85f50189032e1aa8237021e032c2c440f186e603c206bc03f03ea10d205dc07f095201341118007083209441f181cf04be0a0c0b1806d06a20aac11b81df0176184a060c07f018e001c01d8369013e035c0d8854d023208e4025810b01060cec17080ab04ba0aa4141828105560ae404c82090a860b8c067853f062e03040af80250622152208cc07f02f604cc054825f07c606841d582830502049412a82fb00da0824154854901b3068c29f82ab02be150a06bc07f095215442cc80d7070e0bf4092831f023604641698083039e012c20c40d786fe0b8412e82830812023415581df003e109c20a838c81070e1c17e812502da0c7a01dc1790362014a017c07f07e204a41ea83d30baa0dac1b1802f057600ec0be402f80e200bc04181af01a3141c1de854a8107132c1de84de805f0fc41e9835507aa04a41a08319068a0f2414782cf05c20f9c1bd8083035e15242a6853f005e150a041c4dd09c2134c26d84d7065a09242228461072501c60cf81af00a7141c1df8544807701fc1e9836306aa0f5415585d5000e05642e682bb04b200240078013066a07a40f281ed043e094c1de83bf044a089c1c6834106320c74224820706f60724196813e8043063c0148553085a06b40d7850309ce00841ea812707a60aec1b18092804301fc014818f0aa606bc273842d078206940a1818b0a420ef42d481ad0a0601d41df859309560f1c200802101ae0874025810b0106162c038803b018a014c068813b0242075a06bc17b0152097c0d0812103ae037406c8282804300a42d784e702b2166c29083bd0b52140c1fe85a3068201d41df8593013e04cc10e804b0216020c0a0858b00e200ec1eb819d06aa00841d3857301ae0cb412481f1040a0d2a057c0c101920a94057419f89960efc26c41798a3e0efc2c841558bd610dc2a8410f811207e413940f183f60c4a063c369021d01c603e802909ce0aac03882bb071a024c2268141083e1852041c07f09ce001c25582c907ae00ec1b18375018e024c04180890405020603f813101e200240f5407182520b2c273403b87960f541eb83f108760d8c1ba84e70156024a00fc07d0c35006e085811d003e006c1394029875a00ec01485b1077214740c381b10a9d00a601d83ad077214740c3854f00e20eb401d83b90a3a061c2a783b70b1e00a40d681af09fe138c16183d706c60dd414382db048900a601d83ad077214741da85a5022a061c2a781ad035e13fc27180290b560cf4153836b06060f5c15d8286805300ec1d6859701020ee428e81870a9e15ec1ed838f005210342214081875a00ec1dc851d030e153c2c383b70896163c04083db076a0f2c11885a500e20a2c15e826b041a05cc1d582fb02f20d7a040c3ad077200ec28e81550102050a0aac3ad00760ee428e81870a9e0ed41db83cb0b0e112c2d2817307560bf40aa81ad035e070c0cf4155875a00ec1dc851d030e153c1ed838f081a03f20a6c26b004a09b2040c187034a153a01dc3b9031600ec0a6851e80770ee40c5803b076e144c147851100fa0a5428a83b5010214620a6c3b9031600ec0c783c70a0e053428d81ad07a60dac274414d8772062c01d83b70a260a3c288818f0a0e0a5428a83c70a1a110c0144071834a050a01dc3b707720ed40c585190a260d0401d818f0a0e0d1422d403b877201c40c5851100fa0ed428c85150076147c040c2af0122111c0d881b70902141c26583cd003a053428d403b877201c40c585110a2a0ed428c8341076e144c28683ad07b6027c173818f0a36141c01481a505560ac40a184cb07ae0d54010850b035a13a41fe8517005f0cb40654021841200bc0408155007600fc10b80250042031a0aac2fb06c2035a089c1b10a95))) (q (q (ReplayFast.packedGroup 6 0x16c425281b7035606d4271814309fe070403a813302c208f4044810b009604ec092812100be032c0644035830e0272019c58f077e004e0c3851c80230064000805b075e0ec41d98011006a152c2a2850704b60454009853f00de152403b833d070600cc08b8323063e06ac291822f01ce09ec12540778a8e0cbc1e1847303920ecc28383cb0a9a103c1ab824903560e4c291837b04ed01be17d80bb008d00d60d880108027045412d828d071608241a1803105020c8416c82e1074e0bfc0f580d70011004602d83b307620ebc00c80110a961514283855104b6045401a80130a9a0cf41c182a70066018e08b80628027004402d80190aa200042a383af0a960ecc28383b10a8a096c01a8549022a027c009853f04920cc41e1846b08da11cc02885db039201dc1eb8355072e0c141c9830702a207bc1bd8101025e0a74276837506c60cec17082a900de0fbc0b580a501aa02b40dc8523016e065408f813a80ef0aac164819701ca133a01ac33905f607f401a83aa8027096c14682090686051c14082d905c20f7c093833a8023016c00c809f00260042031c3f301720f9c0b782e107420e7405a806506d60024088811c80270ecc1d781af035a069401b825b01a6004c08a833d07060a9c19180a100c614e4073827f02d5018e1f983d4806f0ec41d7803680af02f42ce832f0ad9004606c825b00b60ecc1d78019005206bc0d681a501a6004c0088599033213dc29782c9039a05cc1eb819d02620dd405580f08027169c26f84fb0a660b2403181cd01760d9c09880b08023006402d80d9002203a41d981af035a0694069825b0762098c0008029013e015c08a80dd00ee05fc04085ad09c213f429a82c9037e039c1eb82790812004a040c0bd078611d422c8081081e14e42b881cd0105020605e83c308ea116423685db01020c240f7846f053a134c1558196810313e42b584dd0a6201d421082c908de07340b982d707ae08d409c84090101034e12d82630a3e1414265822109d20f5c1ba836301a60cd206ec0e9022a037405e83c3085611dc23a808d083a072c22c80e70a4e09240cb842105ae038c14f81710512114410281d9056608ac10740e7839a05cc0c240dd8b3a14d42b6832f039a05cc1a6842a817b0cc4195856a80af06940d7826306720bec05e81fd075600d4246850504420b3402b4035822a043c03d401181d206940d681af04b60a3401a82090686004416c807704da028613181bd03bd00d60d281ad035e096c1d983af0b4e146426f84fb0a6600d40e68063026202c405d401184b60a3401883b304120d0c2ef828105b2023416b82e10856028406684270852170422b818105de040412381f7042616dc0f981cd02e6086c008808081b3016c1d883af0032027c01bc09d0b1a04540d280370a59016e000854f036200042a782630032016c2d283bb0b1e112c06c405b8002153c131801900b6096c06cc5b1035e06b40d284e303c213fc0a183d706ea0d8c14380d385c21022039c0c10b61016e000854f0032027c2c783bf0a3a045401fc1a5028600de0e68173033a01cc0c24019800200a42d981d5030e00a400085b30032168c069858b006e15cc30685d3088900de01480010b660b542a9859b01d200642d180d30b1606c42da80370b5e0cf403e83b10b26075408a84ab04120c841d283a705fe00fc02d8607030a0b5c06e80e701e6118c273405b812e016c00f403f805200042d982d50aa6166c07480190b46034c2c581b10b6a00dc2d7833d03aa04541d8859304120c8417f83a7074a051c03e84ab07360e6400f8607030a0b5c06e80e701e6139c15d83d6803f01f40468095003e07ac213803f0b82185408e403780fa00a400085b305aa075408a84ab035a0cac28183c308ee11b40d781a5083e107420a84e70a7606043118445009a040401b857302c60d0c08e40d38052154c0d880290b6a00a42cd80010b6600642d1855301d20ec42c982d503aa03642b9860d065e11b423a85db08b2034c1ea83d305560cfc30f85ae81a700a400085b305aa0ec42c981d501b215cc1978115081a034c19f82a707ae0b1415b8092803300a400085b30aa60ec42c982d503aa0454255833905f60cdc2b981130b1606c42da813507860cc42d78365061a006431681e70212097c1d54113805200042d982d505f6075408a833900f60ec42c9825b03fa0eac087c1770745003e004800f0022089a081c07d036e02442e9832681e3003c004801104a503be1fb85cc81b3096c0a4828d04120eac1c5830f02ea0adc0a6821c819f0fdc1ea86090baa098427f82bb0366138a061c029000216cc1fb85cd0c12030c2718363036613fa065c2b9058e0a1a061c3d5024e0adc14340c1835e06b40d2824309c613fc0a182cb05760dc4143812505820b4428e83bd0b4902f60d881a501b614e405dc173075500d612d8257059208ca018c031006a0a1205cc05907d60fa41728385005d02ce2cd82c309cd029e1aa85ca8133058c026408f8b4e0ef428f408385f2108203fc07f02b5018e03f813680c301fc059400780fe001a02fc07f00bd016e03f815c801301fc004400f80fe003a008c07f0021016603f81d280a701fc2fc404d80fe0182017c07f00b1008603f80ee8003062c0c78021000200ae0aa800507e204a41ea80170a0e13b41de81b30a96) (ReplayFast.packedGroup 6 0x361e883048017000413340078006001c2d983b90a39001e0008191098e0ee425840038002062c0c484c28003001c001800b00020ecc01a83ff030e003428f81ab036a06dc28284e9099607040b085bc801b0ffc0c386010382141402a81a90995002e0008007030e0752000c007000600a400085b3006600342d8800b036e03ec271400d8b660ffc30081c1028601541ac400b835606d40a184ff02c202fa003c003000e002c06881b1011e00441d782de801700a4000800700160204001800d075e152c03681a507ea14cc0e6860080170b542d940078002001c00580db0766179c2a7400b80520004003800b00060fd400883b30a0e06bc02a84ca802300a4000800b07ea153c0d7805509c5002e0ea85b2800f000c0008029013e001c216800d006e002c0e681730272031c0aa8011004a0b741f783870712008400981ab0362008c04c8522802705540638551034a14e40b98419009a0674025803d02c602ac035824f06fd0046145825b00620b74145841b04b604541418095012e00440c183ee80230afc1c48315005e00840b180ff003601940f28107023900362a781b10019001e00180010052027c1e5800707ea003401b8601039a015402b81af034a1332006c05b0a9d001e17484ab0aa606bc0d681a509ce02cc281853b00ea013407c81630092031405580a9043a042c15a8141049e024a001c013075e0ecc00180830006004c1d9806f0026000c1d980110032061c288807d000e147c0818027055e02440da80770202111c274804b0902058410540078022004c1d980190006061c288848d07ee071400381b9038e0704029807f0a0a180c0d485d50996145c00e805f009216dc1e1846b08da014420a85db071a048c155811f00c202940ca400787ee07141d9848d013a0fac16b82e500fe00bc0f180f701c201e4265400380260ecc1d780190006165428a8547035e06c40d681a509b6166427b852f039a05cc0998075033a04c409c800904a5000e00983b3075e0064001854b0a3201b40d781ad034a137c27d8533000e07340b98131026604e40ce822500130134055810b02c61884004400380260ecc00c801f01b604540018041039a002e00580470aa1002e0d881a50a71000e0058003001a12a40d8823880830044012807d00260ecc06d80c7003201042a88027055e02440d581b50202111c29184ed090201341e68163014d010603e80e9036206942f58539009a10640738163021600f4046811d064a10aa012c5430362162200fc001013e064c0128019039a007c0058003001a08e40d2848e803f004400c8025039a019c08a809f002600dc00f8045067a0e0c1f985c5054e018a00fc01900b20454009834304120cdc0a3804105b20c841c183e107ca0e941d382ff024e0f4c144837902c6007a033c543034a14aa012c001013e00940c9403f85760b2c19a402580320ccc04f8013006e004408a803f008a0d0c1048321074e04e408a834304120c841d38185012e025417f8019028e0e2416c8337002600940f6802f007a007c0b1812b058213ac02bc5230352133a022c09f0032004c01b80450a9a14fc19883c308da1054222854906720bec09a404580fa0454009801901d206940228057078610ac236808d082a039c21784230a4d011608a801300320ce417d807b026a0f0c06680e704fa02ea012c115002600641a183370412051c16c832107120e9c17f8185012a025c0f6802f007a011400f816300ce01a4095821505820094057401f80fa047400f81010a9a105c2a44037876200dc2a2403f8a8606bc0d681a509ae13cc2958173058201d4099819d027208a4055804d021609c40b1803e8027000400985a5077a147404481870a9d022600080130b4a0ef428e80190362016e2d884a5035e06b40d284e309fe050c0e681730262001c0268133033a058c11e80ab02160a1c01fc3750b95004e01f8001003200442c3807d0b2e004c2d881b7055e02440d581b509c61134223814309fe107c24081c100ea04cc0b08181047a040402d401380020064008858700fa165c01f81870a3a0efc2c780130b3e129404f80890ade11140f8844d0892111c20f85c908ae0604080810509fe058404581c100a6050c0d484e302ce0d541b58305065a16aa045c3f7038a129419983eb03c616ac16b80e100be092427182b105d502261fb81c5094a0d0c10482d901120fac0e381c100a601fc0a181a9034e138c27f805f00e604b4024806101160322044c4a505ca0b840178287008209342e78214807f000400c854f007e027c0c9407385760b2c143403f800206c42d8809f022a12940d781ad034a00fc27184ff028607340b9813100ea0134073819d02c6066c0558375050d004e000807d0026153c06785b1036e0abc04884e3088e06ac0da8481028613fc0e0807502660584086823d00b7012c1054013800206c403940118026016c1d780110766020e0c385188027000402d80110b4a0ef4009408181020ebc1d8858c8103163c1dd85a480df061c28a405b80b60ecc008801900de06dc0c384cb091a06ac0da80770a0a13a404481610216012c09d8125024211c402f80c880ef06ac0da850509d2070403a8133047501be02d83b300220064037851f07ee03bc26581b307aa0f4c274836301d901be0c3801080b7004400c80010186)) (q (ReplayFast.packedGroup 4 0xef42d2854f000e00342d58383003206c42d8814b07a5003600280010986000c28e83bf0b1e004414b8597053615bc1488587002e153c1de800707b60924009859f065a07c40d880150b6210542ed800d0b75004600280070002130c001851d077e163c00b80110b2e153c0d881af0b62138c16180f505ed006617083e68023005c00280030a3a0efc2c783bd0b4a153c00381b1035e06b40d280fd0b62138c27f81430b0e03042cf801106d600642d5401180220f6200ac001087e11541078211005a005421e81ff0402114c01c804f01d60ab402e4017800a000c28e83bf0b1e0ef42d28017000d00661aa837506c60a1c170825d05020814104856f065a09240f8834a802f153c0d881af035a06942d884e309fe050c00b83d7002300440394017879e0dd41b18017050d004e002854f0026179a00bc2e10489004e00280070182153a007c10d0bc900160018001000a064425883bd097d001600080050ba212d2002c3410006001c00081b1000a003c00c80170025006e20a85db04d205fc184401780020fc42f8801707a60f540c8828f06aa0dac15584bd097212ec26085bb065a028a007c34100020a642f88012800b00ec00283f10136003a00cc00100560ff4009c1910989004609282d0801f01c41f8812907aa00fc15d83bf001d) (q (ReplayFast.packedGroup 3 0x62425f400580060ecc00080070962063400183b3000e001406d4007830e0624005800580060ecc0038001096200140c68506800b001c00183b3000a027400084b10012142c006800f0a2d0036001832f078611b400083b30962003404e400f85f60ce40078144801b003428881f100350036148808701bd002614d820900860d0c04282d9043208b419a82e10651001e0c48001000e061c25a40078002001400381cd034a12ca003c001035e06b40d284ad095e12cc0b98075026204cc09c819d001208fa002c003075a0004263818903a9000e00280030002130c0ed85d0800b063c001c005000614741df858f002e) (ReplayFast.packedGroup 0 0x3000a0ebc1d985190002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok505260 : (runProg 5 (evenMask 217) (s505260,get4 s505260 0) p505260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h84 h92 h122 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s505260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1761,Z3301,(R (R u1 Z18 1) u5 5)⟩,⟨Z467,(R Z2217 u123 123),Z3876,Z467⟩,⟨Z864,(R u121 Z2532 121),Z4015,Z864⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2836,Z4129,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 Z1891 101),Z3359,(R u65 Z68 65)⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z2304 101),Z3930,(R (R Z569 u28 28) u44 44)⟩,⟨Z1051,(R Z2644 u123 123),Z4049,Z1051⟩,⟨(R (R Z1498 u94 94) u125 125),Z2910,Z4156,(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u84 Z186 84),(R u101 (R u71 Z1997 71) 101),Z3656,(R u84 Z186 84)⟩,⟨(R Z699 u94 94),Z2370,Z3956,(R Z699 u94 94)⟩,⟨(R Z1127 u94 94),(R u84 Z2682 84),Z4069,(R Z1127 u94 94)⟩,⟨Z1583,Z3052,Z1583,Z1583⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z2109 121),Z3827,(R u71 Z365 71)⟩,⟨Z758,Z2420,Z3976,Z758⟩,⟨(R u84 Z1219 84),Z2786,Z4096,(R u84 Z1219 84)⟩,⟨(R u92 Z1651 92),Z3246,(R u92 Z1651 92),(R u92 Z1651 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1799,Z3310,(R u65 Z23 65)⟩,⟨Z484,(R Z2222 u123 123),Z3898,Z484⟩,⟨(R u84 Z894 84),(R (R Z2565 u49 49) u58 58),Z4037,(R u84 Z894 84)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z2850,Z4138,(R u92 (R u84 Z1428 84) 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u101 (R Z1904 u69 69) 101),Z3434,(R u7 (R u1 Z89 1) 7)⟩,⟨Z631,(R Z2325 u125 125),Z3936,Z631⟩,⟨Z1067,Z2655,Z4055,Z1067⟩,⟨(R u30 (R u26 Z1506 26) 30),(R u121 Z2944 121),Z4161,(R u30 (R u26 Z1506 26) 30)⟩⟩,⟨⟨Z287,Z2028,Z3712,Z287⟩,⟨(R Z704 u94 94),Z2374,Z3961,(R Z704 u94 94)⟩,⟨(R u71 Z1171 71),(R u84 Z2691 84),Z4073,(R u71 Z1171 71)⟩,⟨Z1590,(R (R Z3099 u122 122) u123 123),Z1590,Z1590⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3854,(R u71 Z370 71)⟩,⟨Z777,Z2435,Z4000,Z777⟩,⟨Z1223,Z2793,Z4102,Z1223⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z3259 u123 123) u125 125),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1844 u44 44),Z3319,(R u65 Z33 65)⟩,⟨Z499,Z2253,Z3910,Z499⟩,⟨(R Z915 u90 90),(R Z2591 u122 122),Z4041,(R Z915 u90 90)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z2871,Z4145,(R u92 (R u84 Z1440 84) 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 Z1934 101),Z3569,(R u71 (R u65 Z125 65) 71)⟩,⟨Z679,Z2342,Z3943,Z679⟩,⟨Z1103,Z2664,Z4059,Z1103⟩,⟨(R u30 (R u26 Z1513 26) 30),(R u59 (R u57 Z3002 57) 59),Z4165,(R u30 (R u26 Z1513 26) 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2054,Z3752,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z739 71),Z2378,Z3967,(R u71 Z739 71)⟩,⟨Z1182,(R u101 Z2742 101),Z4077,Z1182⟩,⟨Z1595,(R (R Z3205 u122 122) u125 125),Z1595,Z1595⟩⟩,⟨⟨(R u65 Z421 65),(R Z2168 u122 122),Z3861,(R u65 Z421 65)⟩,⟨Z794,(R (R Z2461 u44 44) u64 64),Z4007,Z794⟩,⟨Z1228,Z2797,Z4112,Z1228⟩,⟨Z1726,Z3291,Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1869,Z3333,(R u1 Z45 1)⟩,⟨Z540,Z2257,Z3922,Z540⟩,⟨(R u92 (R u84 Z998 84) 92),Z2633,Z4045,(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1494 u94 94),Z2887,Z4151,(R Z1494 u94 94)⟩⟩,⟨⟨(R Z162 u20 20),(R u101 Z1940 101),Z3619,(R Z162 u20 20)⟩,⟨Z685,Z2362,Z3948,Z685⟩,⟨Z1121,(R u84 Z2677 84),Z4063,Z1121⟩,⟨Z1553,(R u59 (R u57 Z3012 57) 59),Z1553,Z1553⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2061,Z3762,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z748 71),Z2408,Z3972,(R u71 Z748 71)⟩,⟨Z1210,Z2768,Z4088,Z1210⟩,⟨Z1605,(R (R Z3210 u94 94) u122 122),Z1605,Z1605⟩⟩,⟨⟨Z453,Z2203,Z3866,Z453⟩,⟨Z799,Z2486,Z4011,Z799⟩,⟨(R u121 Z1279 121),Z2802,Z4125,(R u121 Z1279 121)⟩,⟨Z1756,Z3295,Z1756,Z1756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1763,Z3302,(R u65 Z19 65)⟩,⟨Z473,(R Z2219 u123 123),Z3878,Z473⟩,⟨(R u26 Z873 26),Z2537,Z4016,(R u26 Z873 26)⟩,⟨(R u92 Z1373 92),Z2837,Z4131,(R u92 Z1373 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u101 Z1892 101),Z3382,(R u65 Z69 65)⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z2307 101),Z3932,(R (R Z572 u28 28) u44 44)⟩,⟨Z1054,(R Z2645 u123 123),Z4050,Z1054⟩,⟨(R Z1499 u125 125),Z2911,Z4157,(R Z1499 u125 125)⟩⟩,⟨⟨(R u84 Z187 84),(R u101 (R u71 Z1999 71) 101),Z3658,(R u84 Z187 84)⟩,⟨(R Z701 u94 94),Z2371,Z3957,(R Z701 u94 94)⟩,⟨(R Z1128 u94 94),(R u84 Z2683 84),Z4070,(R Z1128 u94 94)⟩,⟨Z1586,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z1586,Z1586⟩⟩,⟨⟨(R u71 Z366 71),Z2117,Z3829,(R u71 Z366 71)⟩,⟨Z764,Z2424,Z3977,Z764⟩,⟨(R u84 Z1220 84),Z2788,Z4098,(R u84 Z1220 84)⟩,⟨(R Z1656 u94 94),Z3247,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1817,Z3314,(R u65 Z25 65)⟩,⟨(R Z490 u90 90),Z2250,Z3902,(R Z490 u90 90)⟩,⟨(R u84 Z902 84),(R Z2567 u58 58),Z4038,(R u84 Z902 84)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z2856,Z4139,(R u92 (R u84 Z1429 84) 92)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z1910 37),Z3437,(R u7 (R u1 Z99 1) 7)⟩,⟨Z635,Z2329,Z3938,Z635⟩,⟨(R Z1072 u69 69),Z2658,Z4056,(R Z1072 u69 69)⟩,⟨(R u30 (R u26 Z1507 26) 30),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4162,(R u30 (R u26 Z1507 26) 30)⟩⟩,⟨⟨Z290,Z2029,Z3713,Z290⟩,⟨(R u7 Z710 7),Z2375,Z3963,(R u7 Z710 7)⟩,⟨(R u71 Z1172 71),(R u84 Z2692 84),Z4074,(R u71 Z1172 71)⟩,⟨Z1591,Z3158,Z1591,Z1591⟩⟩,⟨⟨Z386,(R Z2164 u122 122),Z3858,Z386⟩,⟨Z778,(R Z2457 u44 44),Z4001,Z778⟩,⟨(R u84 Z1225 84),Z2794,Z4108,(R u84 Z1225 84)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z3260 u123 123) u125 125),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1865,Z3327,(R (R u65 Z34 65) u69 69)⟩,⟨Z520,Z2254,Z3914,Z520⟩,⟨(R u84 Z947 84),(R Z2593 u122 122),Z4042,(R u84 Z947 84)⟩,⟨(R u92 (R Z1443 u90 90) 92),(R Z2880 u64 64),Z4146,(R u92 (R Z1443 u90 90) 92)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 Z1936 101),Z3570,(R u71 (R u65 Z126 65) 71)⟩,⟨Z680,Z2354,Z3944,Z680⟩,⟨Z1105,Z2674,Z4060,Z1105⟩,⟨(R u30 (R u26 Z1517 26) 30),(R u59 (R u57 Z3003 57) 59),Z4166,(R u30 (R u26 Z1517 26) 30)⟩⟩,⟨⟨(R u71 Z319 71),Z2055,Z3753,(R u71 Z319 71)⟩,⟨(R u71 Z742 71),Z2380,Z3968,(R u71 Z742 71)⟩,⟨Z1191,(R Z2748 u125 125),Z4078,Z1191⟩,⟨Z1597,(R (R (R Z3206 u94 94) u122 122) u125 125),Z1597,Z1597⟩⟩,⟨⟨(R u65 Z424 65),(R Z2169 u122 122),Z3862,(R u65 Z424 65)⟩,⟨Z795,Z2474,Z4008,Z795⟩,⟨(R u121 Z1274 121),Z2798,Z4113,(R u121 Z1274 121)⟩,⟨Z1749,Z3292,Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1870,Z3337,(R u65 Z63 65)⟩,⟨Z541,Z2258,Z3924,Z541⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2639,Z4046,(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z1495 u94 94) u125 125),Z2894,Z4152,(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R Z164 u20 20),(R u37 (R u7 Z1971 7) 37),Z3645,(R Z164 u20 20)⟩,⟨Z687,Z2365,Z3951,Z687⟩,⟨(R Z1123 u94 94),Z2678,Z4064,(R Z1123 u94 94)⟩,⟨Z1562,(R u59 (R u57 Z3013 57) 59),Z1562,Z1562⟩⟩,⟨⟨Z334,(R u121 Z2093 121),Z3763,Z334⟩,⟨(R u71 Z749 71),Z2409,Z3973,(R u71 Z749 71)⟩,⟨(R u84 Z1213 84),Z2781,Z4090,(R u84 Z1213 84)⟩,⟨Z1606,Z3211,Z1606,Z1606⟩⟩,⟨⟨(R u26 Z454 26),Z2205,Z3868,(R u26 Z454 26)⟩,⟨Z800,(R u121 Z2516 121),Z4012,Z800⟩,⟨(R u121 Z1280 121),Z2806,Z4126,(R u121 Z1280 121)⟩,⟨Z1757,Z3296,Z1757,Z1757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1765,Z3305,(R u65 Z21 65)⟩,⟨Z477,(R Z2220 u123 123),Z3881,Z477⟩,⟨(R u26 Z882 26),(R (R Z2562 u49 49) u58 58),Z4034,(R u26 Z882 26)⟩,⟨(R Z1393 u123 123),Z2841,Z4136,(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1895 101),Z3384,(R u65 Z70 65)⟩,⟨Z599,(R u101 Z2311 101),Z3934,Z599⟩,⟨Z1058,Z2647,Z4052,Z1058⟩,⟨(R u30 (R u26 Z1501 26) 30),(R u121 Z2942 121),Z4159,(R u30 (R u26 Z1501 26) 30)⟩⟩,⟨⟨Z284,(R u101 (R u71 Z2000 71) 101),Z3708,Z284⟩,⟨(R Z702 u94 94),Z2372,Z3958,(R Z702 u94 94)⟩,⟨(R u71 Z1163 71),(R u84 Z2686 84),Z4071,(R u71 Z1163 71)⟩,⟨Z1588,(R u92 Z3096 92),Z1588,Z1588⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3830,(R u71 Z367 71)⟩,⟨Z771,Z2427,Z3978,Z771⟩,⟨(R u84 Z1221 84),Z2790,Z4099,(R u84 Z1221 84)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3257,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1818,Z3315,(R u65 Z26 65)⟩,⟨Z493,Z2251,Z3906,Z493⟩,⟨(R u84 Z903 84),(R Z2588 u122 122),Z4039,(R u84 Z903 84)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z2858,Z4142,(R u92 (R u84 Z1437 84) 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 Z1932 101),Z3439,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z646 u69 69),Z2330,Z3939,(R Z646 u69 69)⟩,⟨(R Z1075 u69 69),Z2659,Z4057,(R Z1075 u69 69)⟩,⟨(R u30 (R u26 Z1511 26) 30),(R u59 (R u57 Z3000 57) 59),Z4163,(R u30 (R u26 Z1511 26) 30)⟩⟩,⟨⟨Z293,Z2050,Z3715,Z293⟩,⟨(R u7 Z723 7),Z2376,Z3964,(R u7 Z723 7)⟩,⟨(R u71 Z1174 71),(R u101 Z2729 101),Z4075,(R u71 Z1174 71)⟩,⟨Z1592,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1592,Z1592⟩⟩,⟨⟨(R u65 Z415 65),(R Z2166 u122 122),Z3859,(R u65 Z415 65)⟩,⟨Z787,(R (R Z2458 u44 44) u64 64),Z4002,Z787⟩,⟨(R u84 Z1226 84),Z2795,Z4110,(R u84 Z1226 84)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z3261 u125 125),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1867,Z3328,(R u1 Z38 1)⟩,⟨Z535,Z2255,Z3916,Z535⟩,⟨(R u84 Z952 84),Z2626,Z4043,(R u84 Z952 84)⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z2884 u64 64),Z4148,(R (R Z1473 u25 25) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 Z1937 101),Z3589,(R u71 (R u65 Z127 65) 71)⟩,⟨Z682,Z2359,Z3945,Z682⟩,⟨Z1108,Z2675,Z4061,Z1108⟩,⟨(R u30 (R u26 Z1518 26) 30),(R u59 (R u57 Z3010 57) 59),Z4167,(R u30 (R u26 Z1518 26) 30)⟩⟩,⟨⟨(R u71 Z320 71),Z2056,Z3759,(R u71 Z320 71)⟩,⟨(R u71 Z745 71),Z2381,Z3970,(R u71 Z745 71)⟩,⟨Z1202,Z2753,Z4080,Z1202⟩,⟨Z1598,(R (R (R Z3207 u94 94) u122 122) u125 125),Z1598,Z1598⟩⟩,⟨⟨Z436,Z2170,Z3863,Z436⟩,⟨Z797,Z2483,Z4009,Z797⟩,⟨(R u121 Z1276 121),Z2799,Z4115,(R u121 Z1276 121)⟩,⟨Z1751,Z3293,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1889 101),Z3339,(R u65 Z64 65)⟩,⟨Z543,Z2274,Z3926,Z543⟩,⟨(R u84 Z1019 84),(R Z2641 u123 123),Z4047,(R u84 Z1019 84)⟩,⟨(R (R Z1496 u94 94) u125 125),Z2907,Z4154,(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u84 Z179 84),(R u37 (R u7 Z1973 7) 37),Z3651,(R u84 Z179 84)⟩,⟨Z693,Z2367,Z3954,Z693⟩,⟨(R Z1124 u94 94),(R u84 Z2680 84),Z4066,(R Z1124 u94 94)⟩,⟨Z1581,(R u59 (R u57 Z3014 57) 59),Z1581,Z1581⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z2102 121),Z3776,(R u7 Z339 7)⟩,⟨(R u71 Z751 71),Z2414,Z3974,(R u71 Z751 71)⟩,⟨(R u84 Z1215 84),Z2783,Z4092,(R u84 Z1215 84)⟩,⟨(R (R Z1631 u28 28) u64 64),(R u59 Z3230 59),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),Z2211,Z3874,(R u26 Z456 26)⟩,⟨Z804,(R u121 Z2525 121),Z4013,Z804⟩,⟨(R Z1282 u90 90),Z2833,Z4127,(R Z1282 u90 90)⟩,⟨Z1758,Z3299,Z1758,Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1791,Z3308,(R u65 Z22 65)⟩,⟨Z479,(R Z2221 u123 123),Z3896,Z479⟩,⟨(R u84 Z891 84),(R (R Z2563 u49 49) u58 58),Z4035,(R u84 Z891 84)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z2843,Z4137,(R u92 (R u84 Z1425 84) 92)⟩⟩,⟨⟨Z87,(R u101 Z1898 101),Z3433,Z87⟩,⟨Z628,(R u101 Z2317 101),Z3935,Z628⟩,⟨Z1064,Z2652,Z4053,Z1064⟩,⟨(R u30 (R u26 Z1505 26) 30),(R u121 Z2943 121),Z4160,(R u30 (R u26 Z1505 26) 30)⟩⟩,⟨⟨Z285,Z2011,Z3710,Z285⟩,⟨(R Z703 u94 94),Z2373,Z3959,(R Z703 u94 94)⟩,⟨(R u71 Z1169 71),Z2690,Z4072,(R u71 Z1169 71)⟩,⟨Z1589,(R u92 Z3097 92),Z1589,Z1589⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3831,(R u71 Z368 71)⟩,⟨Z774,Z2432,Z3979,Z774⟩,⟨Z1222,Z2792,Z4100,Z1222⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z3258 u123 123) u125 125),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1839 u44 44),Z3316,(R u65 Z32 65)⟩,⟨Z496,Z2252,Z3908,Z496⟩,⟨(R u84 Z906 84),(R Z2589 u122 122),Z4040,(R u84 Z906 84)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z2859,Z4144,(R u92 (R u84 Z1438 84) 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 Z1933 101),Z3564,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z651 u69 69),Z2341,Z3941,(R Z651 u69 69)⟩,⟨(R u30 Z1087 30),Z2661,Z4058,(R u30 Z1087 30)⟩,⟨(R u30 (R u26 Z1512 26) 30),(R u59 (R u57 Z3001 57) 59),Z4164,(R u30 (R u26 Z1512 26) 30)⟩⟩,⟨⟨(R u7 Z304 7),Z2052,Z3743,(R u7 Z304 7)⟩,⟨(R u71 Z736 71),Z2377,Z3965,(R u71 Z736 71)⟩,⟨(R u71 Z1175 71),(R u101 Z2736 101),Z4076,(R u71 Z1175 71)⟩,⟨Z1594,Z3198,Z1594,Z1594⟩⟩,⟨⟨(R u65 Z418 65),(R Z2167 u122 122),Z3860,(R u65 Z418 65)⟩,⟨Z788,(R (R Z2460 u44 44) u64 64),Z4004,Z788⟩,⟨(R u84 Z1227 84),Z2796,Z4111,(R u84 Z1227 84)⟩,⟨Z1712,(R (R Z3263 u123 123) u125 125),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1868,Z3331,(R u1 Z39 1)⟩,⟨Z538,Z2256,Z3920,Z538⟩,⟨Z958,Z2632,Z4044,Z958⟩,⟨Z1487,(R Z2885 u64 64),Z4150,Z1487⟩⟩,⟨⟨Z141,(R u101 Z1939 101),Z3613,Z141⟩,⟨Z683,Z2361,Z3947,Z683⟩,⟨Z1112,Z2676,Z4062,Z1112⟩,⟨(R u30 (R u26 Z1519 26) 30),(R u59 (R u57 Z3011 57) 59),(R u30 (R u26 Z1519 26) 30),(R u30 (R u26 Z1519 26) 30)⟩⟩,⟨⟨(R u71 Z321 71),Z2059,Z3760,(R u71 Z321 71)⟩,⟨(R u71 Z746 71),Z2382,Z3971,(R u71 Z746 71)⟩,⟨(R u84 Z1209 84),Z2764,Z4086,(R u84 Z1209 84)⟩,⟨Z1604,(R (R (R Z3209 u94 94) u122 122) u125 125),Z1604,Z1604⟩⟩,⟨⟨Z440,Z2201,Z3864,Z440⟩,⟨Z798,Z2484,Z4010,Z798⟩,⟨(R u121 Z1277 121),Z2800,Z4123,(R u121 Z1277 121)⟩,⟨Z1752,Z3294,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1890 101),Z3351,(R u65 Z65 65)⟩,⟨Z546,(R u37 Z2278 37),Z3928,Z546⟩,⟨Z1023,(R Z2642 u123 123),Z4048,Z1023⟩,⟨(R (R Z1497 u94 94) u125 125),Z2909,Z4155,(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u84 Z183 84),(R u101 (R u71 Z1988 71) 101),Z3653,(R u84 Z183 84)⟩,⟨Z696,Z2368,Z3955,Z696⟩,⟨(R Z1126 u94 94),Z2681,Z4067,(R Z1126 u94 94)⟩,⟨Z1582,(R u59 (R u57 Z3015 57) 59),Z1582,Z1582⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z2106 121),Z3780,(R u7 Z341 7)⟩,⟨Z754,Z2418,Z3975,Z754⟩,⟨Z1217,Z2784,Z4094,Z1217⟩,⟨(R u92 Z1638 92),Z3245,(R u92 Z1638 92),(R u92 Z1638 92)⟩⟩,⟨⟨(R u26 Z460 26),Z2214,Z3875,(R u26 Z460 26)⟩,⟨Z859,(R u121 Z2529 121),Z4014,Z859⟩,⟨(R u30 (R u26 Z1305 26) 30),Z2834,Z4128,(R u30 (R u26 Z1305 26) 30)⟩,⟨Z1760,Z3300,Z1760,Z1760⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p505260 ok505260)
