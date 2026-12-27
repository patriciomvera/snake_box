import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2486715 : Store4 := (node (node (node (node (node (lf 155653) (lf 16040452267) (lf 68725718491165) (lf 3309873)) (node (lf 30238247673875) (lf 549471593488007194) (lf 15772475619) (lf 30238247673875)) (node (lf 10671579287) (lf 14295867589) (lf 1957999) (lf 10671579287)) (node (lf 56628003282983) (lf 48933972369477) (lf 17114816731) (lf 56628003282983))) (node (node (lf 11342651529) (lf 11879702701) (lf 139103053652125) (lf 3227987)) (node (lf 118209782210711) (lf 138550948757660) (lf 57731273252903) (lf 118209782210711)) (node (lf 35736342732817) (lf 972891882010476680) (lf 130857723101360) (lf 35736342732817)) (node (lf 1384489) (lf 999917878962176150) (lf 8523604031) (lf 1384489))) (node (node (lf 11678236816) (lf 417811) (lf 140202699612375) (lf 3252619)) (node (lf 32437673631771) (lf 69823216672815) (lf 197919140249640) (lf 32437673631771)) (node (lf 106113677893777) (lf 14027432133) (lf 2056419) (lf 106113677893777)) (node (lf 32438613270563) (lf 15101272277) (lf 3187075) (lf 32438613270563))) (node (node (lf 5570224147) (lf 531454995955236886) (lf 1013431976714764496) (lf 1572928)) (node (lf 10537361549) (lf 140200551833759) (lf 68726792233005) (lf 10537361549)) (node (lf 1400995) (lf 1843409) (lf 7986667575) (lf 1400995)) (node (lf 1450157) (lf 14967070875) (lf 3211535) (lf 1450157)))) (node (node (node (lf 872488965) (lf 8781505959783715651750) (lf 123709890977949) (lf 3227973)) (node (lf 47832447000599) (lf 12953542813) (lf 1876069) (lf 47832447000599)) (node (lf 14966579351) (lf 125358554316997) (lf 17114718443) (lf 14966579351)) (node (lf 10847144912193109418018) (lf 50583441154116) (lf 2072701) (lf 10847144912193109418018))) (node (node (lf 42334217805837) (lf 97318390276241) (lf 1826911) (lf 3211615)) (node (lf 1253401) (lf 35738356244527) (lf 4058752127208773959718) (lf 1253401)) (node (lf 53330676293657) (lf 118761216049288) (lf 974947) (lf 53330676293657)) (node (lf 57727649128457) (lf 1777753) (lf 140203773386943) (lf 57727649128457))) (node (node (lf 2214731785) (lf 12550856883) (lf 1144037465621479638) (lf 1245208)) (node (lf 10404369013426501148690) (lf 106115691405471) (lf 7181459499) (lf 10404369013426501148690)) (node (lf 123705863905425) (lf 15906480325) (lf 1859763) (lf 123705863905425)) (node (lf 58827831861283) (lf 1008925627905638552) (lf 3285391) (lf 58827831861283))) (node (node (lf 1466515) (lf 855785096552431766) (lf 1013431976446263456) (lf 139652339056726)) (node (lf 14832345229) (lf 4362592289) (lf 15906726061) (lf 14832345229)) (node (lf 15235113123) (lf 1728595) (lf 8389615707) (lf 15235113123)) (node (lf 4228259887) (lf 53332555816989) (lf 3326223) (lf 4228259887)))) (node (node (node (lf 22541129293829) (lf 35737416622121) (lf 139103322218709) (lf 3227975)) (node (lf 10256777044239291965458) (lf 12953428125) (lf 57181383442500) (lf 10256777044239291965458)) (node (lf 18144022470681) (lf 15503909063) (lf 140203773485287) (lf 18144022470681)) (node (lf 127005875314855) (lf 1761367) (lf 16980599005) (lf 127005875314855))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 12913153249393756520478) (lf 3228003)) (node (lf 48380659310600) (lf 69823350956087) (lf 131407143297191) (lf 48380659310600)) (node (lf 106113677910173) (lf 1925339) (lf 1007699) (lf 106113677910173)) (node (lf 57177826205704) (lf 53332287332377) (lf 140203706269886) (lf 57177826205704))) (node (node (lf 11879456905) (lf 12550824083) (lf 1144036915530088606) (lf 117659287601196)) (node (lf 837756402579759250) (lf 140200686117047) (lf 9224444023324234498218) (lf 837756402579759250)) (node (lf 8265006124671624773784) (lf 15906480269) (lf 16980549845) (lf 8265006124671624773784)) (node (lf 1053944578930204834) (lf 6241869851) (lf 3211529) (lf 1053944578930204834))) (node (node (lf 14295441555) (lf 101717107875993) (lf 7181475939) (lf 2064508)) (node (lf 4228112411) (lf 12953526449) (lf 15906676941) (lf 4228112411)) (node (lf 15369347241) (lf 12470404365078758055954) (lf 8523833403) (lf 15369347241)) (node (lf 7449468967) (lf 53332555767885) (lf 3162395) (lf 7449468967)))) (node (node (node (lf 1188972292932182020) (lf 35737416572945) (lf 139103322218653) (lf 3244363)) (node (lf 118208171548823) (lf 105565599924380) (lf 15906676933) (lf 118208171548823)) (node (lf 53330676293663) (lf 14564335815) (lf 16040960209) (lf 53330676293663)) (node (lf 127005875364007) (lf 4353827965996922093590) (lf 1139548161054703836) (lf 127005875364007))) (node (node (lf 148437157003280) (lf 7084346957107568115856) (lf 123710025195679) (lf 3309933)) (node (lf 12416458905) (lf 34638576148511) (lf 130857387475110) (lf 12416458905)) (node (lf 123708011454623) (lf 7315497029) (lf 2056437) (lf 123708011454623)) (node (lf 11879653513) (lf 119311441764505) (lf 8523620417) (lf 11879653513))) (node (node (lf 14027202705) (lf 65425170161687) (lf 6510321753) (lf 126456051843126)) (node (lf 18143888236557) (lf 140200551866551) (lf 68726792478765) (lf 18143888236557)) (node (lf 6644097059) (lf 1712333) (lf 8523800663) (lf 6644097059)) (node (lf 26391299309580) (lf 16846135515) (lf 3195149) (lf 26391299309580))) (node (node (lf 14228357266) (lf 105565532782744) (lf 13060772241828668530722) (lf 14228357266)) (node (lf 10805829787) (lf 55531042086981) (lf 15906480301) (lf 10805829787)) (node (lf 1368103) (lf 14698602707) (lf 16980599019) (lf 1368103)) (node (lf 11879702695) (lf 53332555702301) (lf 3178785) (lf 11879702695))))) (node (node (node (node (lf 141839281831940) (lf 12819226791) (lf 105181121531399715726917660) (lf 3277119)) (node (lf 47830433718291) (lf 12819325083) (lf 15504007331) (lf 47830433718291)) (node (lf 12819095707) (lf 15369609413) (lf 1648378493627318318) (lf 12819095707)) (node (lf 56628540153895) (lf 50583441154130) (lf 17114816699) (lf 56628540153895))) (node (node (lf 92369178460297) (lf 106114751783081) (lf 8265136760400524181660) (lf 3277139)) (node (lf 819742003801809042) (lf 138551351410844) (lf 56631493189671) (lf 819742003801809042)) (node (lf 53330676293661) (lf 114362498449544) (lf 15973613744) (lf 53330676293661)) (node (lf 26940786663433) (lf 972895731106496662) (lf 4686022498755334094910) (lf 26940786663433))) (node (node (lf 1187857) (lf 3959873587) (lf 122610245099679) (lf 3187075)) (node (lf 32437539397651) (lf 96114251522628260181950494) (lf 1925227) (lf 32437539397651)) (node (lf 123705863938193) (lf 14832771277) (lf 2056403) (lf 123705863938193)) (node (lf 58827831877675) (lf 123709622493337) (lf 3195139) (lf 58827831877675))) (node (node (lf 369322658980085779) (lf 855785096552530086) (lf 8302034753247350751392) (lf 1736788)) (node (lf 1319069) (lf 7084410014100092207262) (lf 13429788191944845393964) (lf 1319069)) (node (lf 1466531) (lf 15101206673) (lf 2056315) (lf 1466531)) (node (lf 1941677) (lf 9224371956933029675162) (lf 3244303) (lf 1941677)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 139103053766869) (lf 3260741)) (node (lf 47832446984211) (lf 16980123835) (lf 57731139264581) (lf 47832446984211)) (node (lf 14966841503) (lf 1630279) (lf 17114718439) (lf 14966841503)) (node (lf 100616656707747) (lf 14564368581) (lf 8389615709) (lf 100616656707747))) (node (node (lf 9887797112474236461060) (lf 11879686313) (lf 69825498701915) (lf 3277151)) (node (lf 17593863946248) (lf 69823350956091) (lf 4353900032388126785574) (lf 17593863946248)) (node (lf 53330676293649) (lf 181426532859980) (lf 974931) (lf 53330676293649)) (node (lf 26391030841352) (lf 53332287348821) (lf 140204511707358) (lf 26391030841352))) (node (node (lf 3288473609) (lf 12282388643) (lf 1008928926708973726) (lf 1277980)) (node (lf 120407194837147) (lf 140200686117051) (lf 4501501009324950700074) (lf 120407194837147)) (node (lf 123708011454617) (lf 13758931085) (lf 1728691) (lf 123708011454617)) (node (lf 10994736874783114616866) (lf 1794139) (lf 3326211) (lf 10994736874783114616866))) (node (node (lf 10403111059) (lf 855784546461073558) (lf 1013430876934635680) (lf 1835104)) (node (lf 1302559) (lf 35738289045536) (lf 139104127639781) (lf 1302559)) (node (lf 11611218083) (lf 5839167571) (lf 8389615675) (lf 11611218083)) (node (lf 7449485359) (lf 68725718605909) (lf 3211543) (lf 7449485359)))) (node (node (node (lf 22541666164741) (lf 35737416605737) (lf 123709890928797) (lf 3342663)) (node (lf 100615582834835) (lf 16980123821) (lf 59380406698052) (lf 100615582834835)) (node (lf 35736342749213) (lf 15436792007) (lf 140203773485231) (lf 35736342749213)) (node (lf 100617059360931) (lf 52232641470487) (lf 139104664527069) (lf 100617059360931))) (node (node (lf 112711552868493) (lf 12953460905) (lf 12913288357932669026334) (lf 3178857)) (node (lf 10805780631) (lf 69823350956079) (lf 130857387704518) (lf 10805780631)) (node (lf 123705863954589) (lf 15705260236) (lf 811091) (lf 123705863954589)) (node (lf 101716705222823) (lf 1549291054346977304) (lf 1148555359906676926) (lf 101716705222823))) (node (node (lf 14026940553) (lf 837769598262853778) (lf 1843297) (lf 1409068)) (node (lf 981871590655615122) (lf 140200686117039) (lf 1941613) (lf 981871590655615122)) (node (lf 8265006124671490523280) (lf 8707854109071898083468) (lf 16443547861) (lf 8265006124671490523280)) (node (lf 1417261) (lf 4501428942933745877018) (lf 3227913) (lf 1417261))) (node (node (lf 14295474323) (lf 106115288604825) (lf 6778806307) (lf 2080894)) (node (lf 4228112407) (lf 12953460897) (lf 15906676909) (lf 4228112407)) (node (lf 11544101026) (lf 14430150867) (lf 8255266875) (lf 11544101026)) (node (lf 7449600047) (lf 68725987057749) (lf 3195163) (lf 7449600047)))) (node (node (node (lf 92919001391241) (lf 11215841098488869093392) (lf 139103053717709) (lf 3260747)) (node (lf 118209782161559) (lf 138551351525548) (lf 1099008066820260036) (lf 118209782161559)) (node (lf 18143888220177) (lf 14564335813) (lf 16040960177) (lf 18143888220177)) (node (lf 819750800968704162) (lf 4353854988144777674774) (lf 2089087) (lf 819750800968704162))) (node (node (lf 1302673) (lf 450611) (lf 140202833862871) (lf 3211631)) (node (lf 101715631349897) (lf 69823216705591) (lf 1071983720075411622) (lf 101715631349897)) (node (lf 88521223381137) (lf 5167947789) (lf 2007267) (lf 88521223381137)) (node (lf 828759099802173576) (lf 15101272279) (lf 8389402689) (lf 828759099802173576))) (node (node (lf 7674638256168252833928) (lf 65424633159703) (lf 6510321697) (lf 1490998)) (node (lf 50579682598938) (lf 140200551866543) (lf 68726792429645) (lf 50579682598938)) (node (lf 6644129827) (lf 15101206733) (lf 8523800631) (lf 6644129827)) (node (lf 59376849494058) (lf 14832853147) (lf 3244301) (lf 59376849494058))) (node (node (lf 14228357272) (lf 67624193450027) (lf 15504023779) (lf 14228357272)) (node (lf 10805829783) (lf 55531042021381) (lf 139104127590605) (lf 10805829783)) (node (lf 30239321546787) (lf 14430134419) (lf 16980599003) (lf 30239321546787)) (node (lf 12819243183) (lf 68725987057693) (lf 3227943) (lf 12819243183))))) (node (node (node (node (lf 1335443) (lf 16040452263) (lf 123709890978005) (lf 3350935)) (node (lf 30238650343447) (lf 9224227823600260169882) (lf 15772442787) (lf 30238650343447)) (node (lf 14966579355) (lf 15369674949) (lf 1648386740300103726) (lf 14966579355)) (node (lf 56628540137507) (lf 48384216547396) (lf 16846250171) (lf 56628540137507))) (node (node (lf 24740957921293) (lf 11879702697) (lf 9298167940976811278492) (lf 3342681)) (node (lf 963857191877664914) (lf 1564735) (lf 4353927054535982596166) (lf 963857191877664914)) (node (lf 35736342700049) (lf 118760544960648) (lf 15839396016) (lf 35736342700049)) (node (lf 57727649128487) (lf 999917878962077846) (lf 140204578824415) (lf 57727649128487))) (node (node (lf 1140957193) (lf 3691405331) (lf 140202699612319) (lf 3219847)) (node (lf 50031738724379) (lf 106115691405495) (lf 7315742763) (lf 50031738724379)) (node (lf 123708011454621) (lf 15906513101) (lf 2056371) (lf 123708011454621)) (node (lf 32438747488291) (lf 14564368537) (lf 3227907) (lf 32438747488291))) (node (node (lf 1237139) (lf 855785096552530070) (lf 1013431976714764448) (lf 126458199326806)) (node (lf 14832378013) (lf 1581121) (lf 15906726117) (lf 14832378013)) (node (lf 11476983971) (lf 1712273) (lf 8523849851) (lf 11476983971)) (node (lf 1433647) (lf 1810525) (lf 3260687) (lf 1433647)))) (node (node (node (lf 4630618117) (lf 26941189365801) (lf 139103053766813) (lf 3162439)) (node (lf 47832447049751) (lf 16980074669) (lf 59930430971973) (lf 47832447049751)) (node (lf 8191210140627843104918) (lf 21878194247) (lf 16040911023) (lf 8191210140627843104918)) (node (lf 127004935774371) (lf 14832804037) (lf 68727664902236) (lf 127004935774371))) (node (node (lf 9887797121270329483268) (lf 12953460909) (lf 69825498701911) (lf 3318163)) (node (lf 48380659310614) (lf 35738356211759) (lf 4353927053985891008550) (lf 48380659310614)) (node (lf 87046200935750735069642768) (lf 1794253) (lf 974899) (lf 87046200935750735069642768)) (node (lf 57177826205734) (lf 48934106603545) (lf 140204511707326) (lf 57177826205734))) (node (node (lf 11879456909) (lf 12282388627) (lf 1144037465621479582) (lf 1376296)) (node (lf 120409073885339) (lf 106115691372719) (lf 16040960235) (lf 120409073885339)) (node (lf 123708011454609) (lf 15906611405) (lf 1126034062429536434) (lf 123708011454609)) (node (lf 837765199746654370) (lf 6376104027) (lf 3350935) (lf 837765199746654370))) (node (node (lf 12013723795) (lf 106115288719529) (lf 1859683) (lf 1867876)) (node (lf 2214846491) (lf 12953575609) (lf 139104127639725) (lf 2214846491)) (node (lf 15369314467) (lf 6107603027) (lf 8523833451) (lf 15369314467)) (node (lf 3154468903) (lf 51133398294557) (lf 3277079) (lf 3154468903)))) (node (node (node (lf 22541666230281) (lf 26941055115281) (lf 139103322218701) (lf 3162443)) (node (lf 118207768879251) (lf 16980123805) (lf 59380608049220) (lf 118207768879251)) (node (lf 35736342749209) (lf 14027382981) (lf 140203773452463) (lf 35736342749209)) (node (lf 127005338427555) (lf 4353854988144777773126) (lf 16980549869) (lf 127005338427555))) (node (node (lf 94568470151309) (lf 11879653521) (lf 123710025195735) (lf 3211625)) (node (lf 10268893321) (lf 69823350956063) (lf 130857387704486) (lf 10268893321)) (node (lf 106113677910169) (lf 1679437) (lf 679987) (lf 106113677910169)) (node (lf 101716168335497) (lf 123709622509781) (lf 8523849825) (lf 101716168335497))) (node (node (lf 11879587985) (lf 1499191) (lf 53332690051105) (lf 102266795671606)) (node (lf 981886983818403986) (lf 140200686117023) (lf 68726792478821) (lf 981886983818403986)) (node (lf 1335331) (lf 1712209) (lf 138554908639444) (lf 1335331)) (node (lf 59926672416811) (lf 14967087323) (lf 3326217) (lf 59926672416811))) (node (node (lf 14295474329) (lf 105565532897432) (lf 7181492323) (lf 14295474329)) (node (lf 6375596055) (lf 869299194036617376) (lf 16980484301) (lf 6375596055)) (node (lf 15302230178) (lf 14698586323) (lf 8255135803) (lf 15302230178)) (node (lf 4058562945784431853606) (lf 53332555767837) (lf 3277083) (lf 4058562945784431853606)))) (node (node (node (lf 10268844169) (lf 11215908654132681342992) (lf 121510330736797) (lf 3293515)) (node (lf 100615985488019) (lf 138551351525532) (lf 1892455) (lf 100615985488019)) (node (lf 35736342732825) (lf 14564237449) (lf 15973843152) (lf 35736342732825)) (node (lf 1035923583082487970) (lf 122609976533143) (lf 8523833407) (lf 1035923583082487970))) (node (node (lf 1433745) (lf 483379) (lf 123710025162911) (lf 3285391)) (node (lf 7969822190145161576584) (lf 69823216705583) (lf 57731273498665) (lf 7969822190145161576584)) (node (lf 106113677893785) (lf 6241755149) (lf 2007251) (lf 106113677893785)) (node (lf 1400875) (lf 123709622509721) (lf 211114689265760) (lf 1400875))) (node (node (lf 1204243) (lf 531458844581576742) (lf 3579091739248066953248) (lf 1523770)) (node (lf 50579682598924) (lf 140200551866527) (lf 68726792429613) (lf 50579682598924)) (node (lf 441380254091886627) (lf 123709085556881) (lf 7986798679) (lf 441380254091886627)) (node (lf 59376849494028) (lf 14967070931) (lf 3293453) (lf 59376849494028))) (node (node (lf 1237015) (lf 549473243359494186) (lf 15772459235) (lf 1237015)) (node (lf 12819112095) (lf 1459212463857246212) (lf 139104127393965) (lf 12819112095)) (node (lf 56627600613411) (lf 14698569875) (lf 16980598971) (lf 56627600613411)) (node (lf 16040468655) (lf 68725718556749) (lf 3309867) (lf 16040468655))))) (node (node (node (node (lf 1327250) (lf 16040583343) (lf 139103322218715) (lf 3178821)) (node (lf 47830836387863) (lf 12953542829) (lf 1053968771944571042) (lf 47830836387863)) (node (lf 12819095703) (lf 125908377247941) (lf 16040943847) (lf 12819095703)) (node (lf 56628540203047) (lf 50583239802948) (lf 16846119099) (lf 56628540203047))) (node (node (lf 24740957888517) (lf 12953460911) (lf 9298154428528259072156) (lf 3277149)) (node (lf 963870386419851410) (lf 35738356244535) (lf 4353927054535982596134) (lf 963870386419851410)) (node (lf 53328528744465) (lf 118761216065672) (lf 1007735) (lf 53328528744465)) (node (lf 57727112241161) (lf 999917328870719638) (lf 140204578824383) (lf 57727112241161))) (node (node (lf 3288473613) (lf 3959840803) (lf 140202699579551) (lf 3211649)) (node (lf 10404368998033204142098) (lf 106115691405487) (lf 7449960491) (lf 10404368998033204142098)) (node (lf 106113677861009) (lf 14832738501) (lf 1859795) (lf 106113677861009)) (node (lf 58827831894059) (lf 15101272217) (lf 3252619) (lf 58827831894059))) (node (node (lf 1269907) (lf 828762948696850582) (lf 1013431976714698912) (lf 1753174)) (node (lf 1810589) (lf 4362592305) (lf 16980484331) (lf 1810589)) (node (lf 12013854883) (lf 15101206673) (lf 8389615723) (lf 12013854883)) (node (lf 3288719403) (lf 53332555817045) (lf 3293455) (lf 3288719403)))) (node (node (node (lf 1122313) (lf 35737416622125) (lf 123709890928845) (lf 3211591)) (node (lf 10256777031044749778962) (lf 16980074653) (lf 59380608049250) (lf 10256777031044749778962)) (node (lf 1318945) (lf 21878325319) (lf 17114718383) (lf 1318945)) (node (lf 100617059377319) (lf 9003002018649834406084) (lf 16980599021) (lf 100617059377319))) (node (node (lf 95118293082253) (lf 11879686289) (lf 69825498701855) (lf 3195235)) (node (lf 48380189523976) (lf 35738356211743) (lf 131407143526599) (lf 48380189523976)) (node (lf 87046201075363972919820304) (lf 1925325) (lf 1007715) (lf 87046201075363972919820304)) (node (lf 57177356419080) (lf 53332287348761) (lf 140204511576254) (lf 57177356419080))) (node (node (lf 10805715081) (lf 12550824099) (lf 1144037465621446814) (lf 138549740404776)) (node (lf 120407194820755) (lf 106115691372703) (lf 16040943787) (lf 120407194820755)) (node (lf 7084274890716363292816) (lf 14832738445) (lf 16980549861) (lf 7084274890716363292816)) (node (lf 1053937981860438178) (lf 6241869907) (lf 3178761) (lf 1053937981860438178))) (node (node (lf 10537345171) (lf 106115288719513) (lf 6913040483) (lf 1884262)) (node (lf 2080595991) (lf 12953575601) (lf 16980484325) (lf 2080595991)) (node (lf 15369347235) (lf 5704933395) (lf 8523833435) (lf 15369347235)) (node (lf 4228243495) (lf 68725718605853) (lf 3326231) (lf 4228243495)))) (node (node (node (lf 1188963496839159812) (lf 35737416605713) (lf 123709890863261) (lf 3195211)) (node (lf 100615985504407) (lf 16979959965) (lf 130307497681093) (lf 100615985504407)) (node (lf 53328528793625) (lf 13356277897) (lf 1144045712696983726) (lf 53328528793625)) (node (lf 127005875298467) (lf 4353854988144777773078) (lf 16980484317) (lf 127005875298467))) (node (node (lf 112161730035853) (lf 12953460881) (lf 140202833862875) (lf 3228009)) (node (lf 10805780617) (lf 34638576148527) (lf 127008761233574) (lf 10805780617)) (node (lf 123705863954585) (lf 6241755205) (lf 549504032302579762) (lf 123705863954585)) (node (lf 12416589993) (lf 14564384981) (lf 8523849793) (lf 12416589993))) (node (node (lf 14027071633) (lf 34638307581975) (lf 6510338081) (lf 117659958689846)) (node (lf 1286173) (lf 105015911309487) (lf 59930565189677) (lf 1286173)) (node (lf 2886000675) (lf 15101206733) (lf 8523800679) (lf 2886000675)) (node (lf 59926672416781) (lf 14832853203) (lf 3178765) (lf 59926672416781))) (node (node (lf 10470228114) (lf 101717040758936) (lf 6913024035) (lf 10470228114)) (node (lf 6375858207) (lf 1613893) (lf 16980484269) (lf 6375858207)) (node (lf 15302230184) (lf 14295916691) (lf 17114833147) (lf 15302230184)) (node (lf 11879702699) (lf 68725987057741) (lf 3326235) (lf 11879702699)))) (node (node (node (lf 11342585993) (lf 97318524526761) (lf 139103053717661) (lf 3342667)) (node (lf 118209782145171) (lf 1135012671697289372) (lf 57731273482311) (lf 118209782145171)) (node (lf 53328528777241) (lf 118761216065732) (lf 15973843120) (lf 53328528777241)) (node (lf 1035927981531652258) (lf 999917878962176198) (lf 8523735103) (lf 1035927981531652258))) (node (node (lf 1433759) (lf 417827) (lf 140202833862815) (lf 3309935)) (node (lf 1269787) (lf 69823216705567) (lf 197919140266084) (lf 1269787)) (node (lf 123705863938201) (lf 7315496973) (lf 2007219) (lf 123705863938201)) (node (lf 32438747504683) (lf 14564384921) (lf 211114689036352) (lf 32438747504683))) (node (node (lf 1812127763) (lf 531458844581576726) (lf 123710025212065) (lf 117660629778496)) (node (lf 10805813403) (lf 140200551833775) (lf 59930162339885) (lf 10805813403)) (node (lf 1368227) (lf 14027432081) (lf 7986798647) (lf 1368227)) (node (lf 11879686315) (lf 16846151899) (lf 3162383) (lf 11879686315))) (node (node (lf 17044108140563) (lf 549473243359494170) (lf 15369789603) (lf 17044108140563)) (node (lf 14966595743) (lf 1459221259950268420) (lf 9298226494919463764140) (lf 14966595743)) (node (lf 30239724216359) (lf 1744981) (lf 17114816747) (lf 30239724216359)) (node (lf 11745452199) (lf 68725718556701) (lf 3178801) (lf 11745452199))))))
set_option maxRecDepth 524288 in
private def p2486715 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e37e81dd03b600a401380628fbf07740ed802b038617042eb407f82f201f41354063847a07040df81c30c32187c2e285cd06de030c03f80628bb718242ed46118c220c3425247dd85660ad42e547db88de12f424747d980ca02923ebc3b10ea91f5625987d3840a1f460af819a88ab02241b583b10c4611541c147cf8a9e19b23e6c10302160f8a3e5c2950c9510be215842f0d49049e00a8127016111de0e0847702b91f2600981ae8ec30dbc04080628dfb085401281dc8d9f0e841bc83328ceb06fc2e3464589a6123a321c55b04b919061b385248c7b144424084d08b0f161c1f146378aa611f42a6425184920b64367424f84a2093c0034631803a0d9402d42418aa619d211fc23f04821712317c23b04bd18b611d825c8c4715843e446058af61d82001c605000517de30285f68bdf18142f745d58c0a1752195c62d065500e631680388bbb18b42ee460b8c7a182a23cc64108f10dc632083708c43190431b45fb8c8217ea308c6410c21179e32285e68c3b191437e45c38c8a170a2ecc6450bb1177e32185de8be3190c2f8460d8c86183223cc63108f1179e317847886e318841b845e38c460dc2195c61d065500e62f380388bbf177c01c45cb8bc600e2001c5cb00051b8613886e08f930eb42f5469984e61a623b0c3750ec11c1612187048b670b642d9477984021de23e3c46f094d1f1616882f48f870c4425945eb86d602241cb45e58bca00e20a9c00302a617aa2d9c5830b65170e2e180028f8310a42d946c580aa1b123dfc54109691ef604f82648f7710ec3dcc3610f6f0eec2304617845e0884020402f803a00ba281c32b0a06185c322863a8f6b028413247b38a8a16ba3d8c3d907aa16ba3d7c50f0a411eb628485ac8f570d0c1a685208f5308dc1b385208f4f059c2a645f98072177c32185f88f4b14442d647a38b82181a2f2c63d0bc91c6e285871b0ed900be1b2802e8f4313e4290479f8a16148a213c0d7084d1e7628484e90a411e6e21d83bb059216ba3ccc09507411e5e17b83868dc3099413180970dc11e0e3c1834f006d1e562918525069a1334199479386d60e0a3c8c3d707aa0e7a3c7c02101791e361a38343063d1e2e16782cd0081088e11882228f1308cc17a478785be0b840204785813602f23c1c01b00b519f6197867c8f03145425a477f8a560e0a3bec3bb08d11dee23d876c8ef3133c0e74777846a1dd600f81ba8ee714ec3b8c50b0969182632086088edf00840dd45d38c82174a3b6c50b09651dae27a85988d8f09b436340b7809e02dc011461f8c3e0caa3b4c36b0eb91d9e1d880b08ecb08ec1304763847a0a9c3ac476188160f8a361c26704ca080c361475f88ea11dc340475d87e60e0a3adc0850102171a3acc0890ac2097a2f0c5e100711d5e0c882628c331864195475587ea0e0a3a9c5430ea3026c1d1445588aa02b23a7c17903591d361d8812901591d2e248853307091d262bb86728e8f026c13247458466149230dc18b04c5172619585c90c351d0e0bf82b704b91d062a1853906020edc1c7473f8a9e150423e86850b311cf62c6852f091d1a7609b869c8e7711ec35a4739897a1cde0c181ac8c07051c118827305e90b0e01c82c30bca18f4301473581fe01540204733860e0e3a398c43b0b551cbe21a84608e5b153c27785988e571424394c4e70a391c9e283848109651c9621a8379073d1c8e04b80408e430dd41c74225844a010238fc4e50e3b11f424d471b8a8216b238cc3650a451b562bb86d48e2f0c041c74715846e089c020471386ca0102388c36308d11c3e02a81fd0081185629883828b83170430a832a8e1b026c36641538c8a170a068c10301a105460a8803b02a51c2e1b583968e1315c413e47078a1e089429147058ab60aec12f4703840606ea380c30509351bfe18883a68dfb185c19546fb8aee16ba37cc2db05ba010237bc43b0b5d0b262a183a0858f0b1c16446f58b7619c2379c2d904c91bc61ab846a8ddf15e4376c57b06651bae20c813f0dd30d841e3846a8dcf0b4c16a80408dcb057c0dd46e3858a0992370c18f00811b7e03a864a8dbb11ec24d46db88c211ac07f814e8db30d241a385988daf15dc2cc46d389de1b4a36ac50b0b591b4e2bb854f0b311b4615382ea8d9f160c14246cd86220e8a365c18b0496099a364c2d10b590b2616480408d8f063c16682688d8b07ec361c0fd0081088e11180408d8306ec0af81748d7f0fec06e46bd88fe1aaa35dc36b07091ae621d83a08d6f0ffc2c646b5862212da359c5eb0be719142f946b1878a198a357c2730cc11ab61b0846a8d5701c400346a9877e199a353c2330a451216242854c81a7041406946a580720cac2f086450c2d1a8e080806b01451a861b983a08d3f0dcc1cf469d8292010234dc23b0d211a66119813505e91a5e01c80190bbe190c2e745e98c26173601c85cd0bd100be017805a8d2b04e40a680408d23157c348469384161492348c18304b91a3e20b829c8d1b0d9c233468b84260baa344c0dd01b6009c06180c10b8f000c01c85c30c8a17822e2c0030b8e1712343c2d105b20a62342c407082a0cca341c03b007a0b8a340c0030656171432086188cff10442cc467d8662109a2ffc367046a148a10dc0390436177c32185fe8cf7050c09980408cf316a42904677832206ea33ac305071d) (ReplayFast.packedGroup 6 0x4a42ae85610cde23fc32d4901825215dc47fc6d5054a23f616f871304160baa47dc47b0e02218c1ba840b048123e635a867291ef1e1c2d785ad088e23d6287804091e7134c36b48f18aee16aa477c2130361199600680c50f46215a32cc6590abe23ba32cc6590ac21992477c55d0cad23b620988eb86e62352161c0f3058523a62da867091cb16dc33848cb8b6a19aa35ac55b0cb6155c33788cb0c9a156433386b503220eec407831111ca12da35ac55b0cb6155c33788cb0c9a1564333866b0b72198411986b491cf0a3432948e58906001a471c5b90cc1238620588df88360cca468c3111081232e2ac88cb0cce0edc46885591196199c2ab866f11bb2144188869f0f1a0f5419948d19196155c33785590cce156c32d837f111a0edc428880f06221a7c46e853b11a212da46ec38f0602207c003833309060f7e1ef854c91b714a41c782f70921221e443800691ab0edc12040cd88120de406648cb919614ac330866311aa19c446d866b0fae1f2a46dc5590cce155c33781a10152234a46cc77f11af0fd43e548d58ab2199c2ab866f034202a4295880b11a619aa359c05f018e1acc04848d386220eec42883610e4a23341998327068e1bc4027802291a3065c00348cb8b6e232c33848cf81c601da465c8cb0ab2199c2ab866f0b7219ac0d080a906221c944308361064e22b429248cd86c20c7a465c5590cce16e4464c3bb0cd5231e33786670e7619b2462c6630c96107c33848578a52215a461c2f70645000e001861291830a2432e48bf851e197245ec5d3002d22ee239815c91730a2c32e48b7851a197245ac09304cd22ce00b88b18ba6172a321c2430c8522be1e08460915b014401148ab8aae11bc0d880150c221f72454c23b0eb1190e15d8642868b148c1a2851e914f0fcc45148a5807218fa3d6c57f0f59228e26e87998ad616322f6c37b0f3117962f285ed0121066e25c84b30a82120c364885b033517e61378264825b17e409648a1854a0a9c2d785830cb9227e1fa836b0b0f0eac1c140cd819a161a44ec7490aa2226e20585988d6b09b435a43d38aea0f4a386c3bf0e191ece17087b28ec30ec43b4442b8aea10aa23bc24708ed091612287608fcb11ec3f2489989e21f9244bc4ef10a518f62bf863c82cb05940ce489587fe0e0a449c3d508a1224603280bc911f02241d78832911b198c1b986669117099404f800691130a2c338488780e6192a43cc16b000d1ad60c886b50a92064443c47b58f161ed4020488580ca001a441c483031a12d22fac20f0be9132e0e184ca9103099c083826290e31494438852290ff160c16c85ac90fb10241f1406b80d6094243dc18f05be098a30dc24b0c3521be267828480d701ac437487984c606ec00f878a90ef0d24184487586ca1492439c23d0a6d0276126878b013a0102438c4cd0a2d027604e82648beb17942fa86a5018e15cc13f486f820202920e3c619038e172a436c4370b0216ba435c309063d21a61ff879290cf05b40034865847a15ac13f486389d613ec199486189ea139c19947f78b021fda033c37d00ce0f8a356c3c10d592016238880490bf025c134485d8aee213436a871505a61c4a42dc51505a616b242cc271012e02f242bc491091e0ce417e467f8aa219fa42ac021064d214e23d81418a9e126a098c1410261214628384810f85213e2838481096904c60988040902b11ec39d88150f851c4e3cf884d0e251c062a98700909b142c2d5810b0b59212e06583e2909308ac28f4629875a2122219c6290865212604480ae89570984255807d06160e8a423c43b073e0e942a1837b0146041c2d7471b87aa1e5229ac50b0e361db425c84830406066a1ccc5350731211608e80b08f6703ec07f87b29087078c29247b38f660992420c3a3073e04242ebc065014500ae2ef85d70055029e03280a6907f0dac1ca483d8902153241dc81f04cd20e61f28792906f149428e81fd0a2d20d611d82b10d2120ce08f80ac90631d24396482f82521d9a416c203040a16b2415c35906a5209e0ff8826905302c40058384904b156c412482782ca073a112c23504492096158862e8dc7092437145d981b60374078802d0bb217822f4c4a7094a06042f4830c90470d841944821802602c2391c26f0f16098c13281990e451fae26b87ea903f092c40ec24d000d171e04380830b8d206e287843b0d2a11a23d0c22f06be1e822c2c58505b21eb240cc4dd091d205e25b84b3102b08140cd481384fa09fc2628811818e17dc30f480f813e0dec36646bb875a1aea3c9c3ad0f252036060811101b5202e1d8875c90130ae415b85ca8857031421541f183e207ac0d6474384861d0a3f9c243010a1fca403c5090afe16aa402c61908e617123fcc43b0ff1200e24181970969200617d874a8c03090c348421d8c0208723ffc32b0c711ff616882648c4f189c17f47fb88e6123a3fcc3bb08c91fde1bc854c8feb14c42b98575066e187a3f9c2b904bd1fc610a81b08fdf0d6c233411b802a046c05847ed86c2119a092c015024a02c2201c3370805189e00981b0866f0e0c19b838488071724313840287a70db406283ed07a60f361b683cd070510ae1b683e708560f4a0a9c36b06de054c048412f8bf204ba3f5c471091d1fa603e80ac8fcf0db41f383828fcb0c0c24d47e38ab2199a3f0c5010b59)) (q (ReplayFast.packedGroup 6 0x198c33583b10a4e14b43bf83f507ce1d342ed82a505b2197413f80ef0d65176e335868f0cc623e412c866f0abe196c2ae80330762176c2dd867111ee08d41b285af11f6149212cc68f0cc619ac1d8866511f219ac34786630762176c01981a10a56198409488290d92196c417874d010a0964175820b00961c4c0f286968e83103421083328d9316ec33883b10bb62354019468f8d1e15743d488f90cde237446f80330abe196c13686c90a8a15fc2c0887b0f6a0ccc42e87408d9300cc2af865b076e08cc47b86c9003e0d9429285090652078c18084fe91bf00cc3d4868f0cde157c32d88f904da0b4430d855d11be151444548df80661ea4347866f0abe196c13688f905a2157411988f70f8a1b242d780570a4a142422084f1066501ce039800691bb19bc2af865b05a215742bb85510d9216bc22088610a12237c36b455d8cce1574337468f91da1ea447c80a911ba1a3a487c4410665237646e803291f7110443048ed8f5223e401986670ac2196c46ec19105a22366136881f04c5235636a884d05be089438948d185b2092413548ad888e0e823d4c6610cd616ec33888f90aee1ea4337855d0cce157c32d88f7006608d42948637076e007c1b2866d103714943fcc32909a61f7e17b84928f5323e433885770066142c36a884d0b56089428f88610882199c2b0865b05be1c4a347c373076e2342092c37b0a9900ce3268125006622b447c868f07ca149c3ef82d10dce196c2af866f0b1a134c28587a88fbf0f9443687df0cce10ec37b85b10afe0ccc20783430cc61dfc1d4881a8d1f049401988f90d1e0b44169865b0d2a15843fc86668d1f00cc47c812510da1f7c333843b0dee15fc19983bb0d1d1f7e2b0865b0aba19bc436850b0fbe16c42bf843f11a70ccc38a8344919f207c2a646f1881e0f0437848ad8066049447c80a90ce215dc45686670dee0b4432d855f077619bc423c311108d22b62ae866f0aee15843ef865a8f67153c20a87b290af0f943cc4307860e0cca3efc50b0d911f5e2a9841b0f6713ec36b47b1860a225a019c1250a5619ac3d880328bb714ac2bb85da8f63202c3eb875d8f9619c2332c52b11b2176e3ae8670806719ac01987b2883b11fc2a640338cc60dcc35a8673024a14a41db87df0ce21ec4336819b0cde12f401985390b0615fc2c088db0cba0ccc1f2841d066a192c3ed811f09aa1afc06d8665092100ce35a86730abe196c16886630fbe1ec433684bd0ce214a436488f70b5e142402183650fb6110419984d309b613741808653006612441a9841d0c96047c35f800d005a176c42b419b8622142c0cd47b186e60edc2a988d511ba19bc2af865b05a21ec442e88f70a8215fc44c833290bb08dc1b287948fbf0dcc1db86b50ce615dc31b85510cda2174337855f097a196c46d86c90836102c3dbc50906651ece09286b50ce6199c2b0865b05a21574337850b0d9216c42a2857f0b02112c1998109068a0bc4132474f8a161cc2379c2490de51a3e1ab84608a6b0d8448641f988760dcc1da84110742119403288ce824b14d447c80a90e9e04941d481f9075a199c21d836111a61184234866f0abe196c3d985830afe160434783328f671bdc16c80e505391236292870f0a3907e6092874f0ce214d447c80a904f207e43d9866c83f3198c1d480a9060a0d84194831f03f20c4c1b9843b11da0e84032807683f322b43cf41258cc21d3c338864d0a6a23e4054852b0a5207e433687b70efe0e1419b812507ca0ffc1f582fb06c2243c1b0864d097a1234337850b11a61e7c333820b0ac2196c47d843f0c2e194c3ef887f0cb923ee3f686c50b611ede3a7867103f214d433688f9015209e43d9c6630a520f041b082391032123c32984d3121a19bc2af855d0cb6199c21d846908c21ecc20784050c2e1e74199423986c20f0432685290a4e12f4337890d09a6163424983e505ee1ab405b832883f31d3c338853511f223ec3bf83e507fe192c1b087b706c211ec285890d0f3e12d427884e509e607e419982390cf610dc34648fb8cc214d433183c1060a208c00788450c96104c05b86ac8e9f14d447c85770e9e19b447d866312220ea41d68667087616ac1b085090d0a1182488c64d0e9e14d447c85770cda23ec331852b0a520e0c1f283611216243e24784d3121a1ede337855d0cce10ec3db490d8a161472485c577097a19bc28585ab0a3a10dc43048fb8a521544208867f09a6124c17b83c10e4221823a7c53511f215dc3a7866311f60ea41d6866708761bdc2d5820706c213bc234852503c2015411c48fb8e9e198c2bb890a8e9f15dc293852d0cfe218c43684370c0a0a9405f828304fe197229ac8fb11f202a413c852b0c9a19843358663025216ec338890d0cda1d343eb807d0c9614d414b86530426243c175866f054a12f43a78268921f04a410982eb054a1b5229ac65b0abe15843378667062214d2486c5bb0ce215dc1d8890b8efe0f9439649098b0609242a648fb91f619ac483c671120b16ec33048fb91f6193247fc4f506b2147247dc8f911fe0dcc1db85510aee198433586370cda23ec337855f097a1f6c32d88db09a623dc20d841f081600ec1b283330a1224062d685210c2e1a1a47dc311120214d231bc373076e235447d841b081619bc199855f0c6e240e40f865a91ff15dc330866b0cce) (ReplayFast.packedGroup 6 0x16bc416819d088e180c02040538066192401680530ce6059c0a3813500b21b9c28a885b00ba160446941678336059c0298673005a142c12986e705de0bb61b2879e84a70bd438a84470b61066e0b3802d00a614a43394167805a00cc324826f0cb6158433382e50d5e014c0cd867280bb15fc3d2405380ba19c401986490ab2199c02983bd1195014e01680330c92156c32d826f0ab2199c04d85d904b202f43c5805100a6207c1338197000e0dec3a884b10a45017601986490a56196c2b086a9005a00cc32485dd0aee216c02c852b0cb61584176805d06fe199c2ef86e702ce025414a807882cf00cc324801d0179017633385770cc622342a883b900ba144424085ad0b5615341658637012a0e74129816707cd18de1dc86cc85db00b417685df8daa1772295c02d0bba00cc324826f0a55177601986490ce6156433383bf005a00cc324855b0cb609bc2ac86670136176412c80bd003a1e2a2ecc1470b9f1e2c12c452d846e1492294c6670ac2196c16880330a521922295c2d10a5309640498527903e001c0cb826284b309bc04cc81f04c901660a38135008100b6019802d0c92196c2b08667077e00b432d85610cce157c33780330c92096402c866b0876142c39882390b62150c2c1857f07421a0c199809906b6010423081fb0f55016602c89068953194c27c84e906650d7627884e5066508e62c084410b550166016865b0ac2199c2af866f04b215dc11c853b0a1621342d5844110c212d428e851f105a0164020423984b215dc016865b0ac2199c2af866f0a1616ac22088610dae0c44428878d066503c63a0864a80bb15dc1b988e1071e0c4436c890f0d3d00be36f8662805b09640198649005a00bc04d80f10472017219dc5bb0cd508e60c580330c9200bc1d483b9077a198c33580330c9214ac25d813b8eaa192a02ec18f00661924017809b04e204ec00d80bd00ba07260a4866a80bb00cc324802f031e017409dc09b0d6601042a588ac80bb00cc3248271005e026c379865d00661924138809b004202f409d864b0086043c0c5852b0a4e14b400381b900ba01c4152866304fe09f41fa80c501820e1c06e833b001a071c2e281c503921a92017c0330c9209c42ae8239012e00bc00d8339844a19da11cc55d037b0644078c271107500be0c886b3008215243c0402d8cc200cc3248259047206f4016866b01360ef421d83a10a8600ba016c6f5006619243268577005a19ac21d83bd005f1bdc16f87870d3a1c42016c5770b1219bc01986490136166c1ae866d097a1a543ed82f709a60ce447b80430c6e0bec1df8365003a0c84185802f0c96048c1fa80db005a194c10988ef035a0bac00b818101e222c2016c0dd0086134c29485270a5a074c117802d0a42177428086390952138c0bc8181098a23442ec827d0cb900be01986490086207c0178653042623bc0d6801702f206042e7826b0bbe0a9408c82ea805f08bc09d802e8c6f0e4401986490cc622341dc8551113a236c038841b103e001c242833286bb15dc31b86630aee166c41888f707ca00cc324852b077e0d9400e8797065106f601986490472026c3308259037a19c42dd866b08760ef41d0854306f21bdc2d582df0f0e144434e833306ba11a20dec5770a4e14b428586d511ee16ac15282d908821974430827d037a18f4199835f0a391b8628e80590a3d08e633080330c920964293855d0dc219b439286710b7619ac11c86630a6a134c2c683e507fe1ba409f864a8c8b103c19942398a5208e432285348e4b1934370866d0aba14a4392866b06c2242c322890c8e4b15dc333855d0066192429584530a161b5442685ab054a0b7c22587250cc60eac389820b05d6116c1c147258b36227427b80750d0d1b862ae80330c9211ec392866b0a1612d40cc83c706c21a74486846909e2139437047258dea15743bd84ef112e0c5448646e1886e0cca35ac197096d1ace3c386e08d2b14a4248468f803a010212cc2590ce6156c32d42598ce619840fc825911c912ee037800684b300cc32486730ab2199c1de809b0aae19bc366853d077a0c444288725119a1d4c36c8332846316e433541f98cd6238c33941b9903e222a019c1b904b200cc35a867309761574337843b0abe196c168826d0b5e151443d87b50d2a08c43e241b984b21ad425d86730aba10ec0198527037219b40fc867107760d8423083e50b1a134c26e85250ccb08ac32941f9837219b425d866f0abe196c33082590d6a19cc2ae843b015214ac293852d0aee07e437b8663054a0b6416f87870cba010c13f827d07760d8c2348461021e19ec1f28415080e0bac32583870666079c40680c505f2130c35241b98976096435a86730aba10ec01986650ce21a3c35981b90cc51b264368332837314ac29383bb06c211841f283870b1a0bdc269882303721492359c55d076a0dcc120840f080a1eda347c4bb0cde157c32d82590d6a19cc2ae843b006616c42ff87868ccb12ec12c86b50ce61574054852b03f21ecc2a786630cca13ac23e86d707ca0e1c17b849a8ccb0ccc2038830897712ec12c865b0ac2199c35a86730152176e1dd8846897723e4019819104b200cc25d850b0f7d12ee2858361109a17fc383804087cf144424084ba84b31a3c335866307620964332866084b30964337855f0cb615741c888f90d1e))) (q (q (ReplayFast.packedGroup 6 0x23d21e8c0a90fb1038e11280e28557082c10982ab00b5034e1f080d2856319ac43481e48463133c41341e58dee199a0f0c6f70cad066e12381c10e11038e00f805a8057097412f8187030a1d6a00bc02b11ca005c2088230802f08c4071865b11ca00ac2a880170782078441280890b32199c1b081e481c7239401580e304620c142a88411078216dc120837510c6126a071c23111ca1624015837f03362314325802b01c61ab20cdc23101ae19b4472802b0aa20b9420883c103c219fc269886109ee0dd41c782f7103e0a64249846d03350aae00f864c83c30f0420885510a861c5c377402b91ca005c01584ef03c2196c158823106c20aac292864b0416047417541e1805623940f0864b04620aae277854f0e7e106444c86ef0e5907861188017023a035c01588e509de153c17283610e7e149428e88990416078440f82990afa1cb41f2840705d6036c19982a5017e21ba015c8e5002e00ac32d82b104620d84155864b083222a433383bb08d61184087843505d6218434942ab8cb6156c118836111ca0ac400b80a905ca035c08e827504760bac029820b04ba05e42ee836101520b9434586930c9a21843bb84070db5079643085970e5d014e1d483bb0a2e0224333402b8cc6239400b8053055600b4118845306c20794325841908d61184087842905d6082c34988610a4610d428086670b460eb401541e5802e198c472823106c20aac029866d023a0bac1e8866703ca19bc1f680ab00fa0d84349886109ea139c21a86ce87db11bc00787f90d250f4600b83ad07d90aae00b88e50cc6014c15282ab0cba0b942cd823106c20924147864b0b42167c173811d0cda02a42dc83ad0cce07941e8866f00fa0284237861b015619340078225103516e6331802d01520b944228517001e01f41e886670d7620fc17b832186160c821e8c1e504ca09ac13c818f0366100a029c6630cda239400b859b075216e433583bb0cce014c1b5862507060e1419b83e505f60fb4325802b052e194c322810f0fda10a41cb8083051e197411e871104fe0f444024645816202b417580870c890fb61b58017070a0bec1c1833711ca0474422851707da0bac0418087100a1c4432e88e70c8b012c345820f0d2d189633185b90cd60eec333836b0b36014c1b083a9002e0ba42d080b1001e20fc1c2830b118516de1e0854708fa01d412041e58622203c0f2459d871e0c0618083328a4f0b9414e43b383ce086a1ccc3a70d460f8a16bc4e109b2187a15ac4f109350ace2ff804083fb0b9415140b9811202e20c9c4f90a4902e61cc87588167035c03b4075880a191200bc6490b360b940fc801711ca104403880750042001c3568137017202ca03ac0170b360b940fc88e50822193403a865b05620d84356810f0c060baa059c2250dc901d64728649002e166c17281f9082201c400383610d5a01d434e80b90166064c13482d70d8a081c14c84f70a41079609280068227149c33740178b6e19c400b8663005a166c172864903f213bc39f854f08a60f1c1b0849b0a4a147417b81fd03c2140434e86530dd211a41f284190852192c1c383890a620dac2d183b305d20ad4159862501ba00942e640178b360b9432481f9022619bc00b864d11ca0f1c1b086eb0a3a148c4308225080e04dc37440b5816a19ba00bc1130cde198c016859b05ca19240fc85b70ce20f1c1b086030dd61474269886109ee101c32986e908c20774087813f0d3a10d4175864b03ca199c2ce86fd004e0dac3ee82b1002d1bae283850d0d3a1a1423546038416084c2eec525024313dc32941138cda166c172864903f212742378113024200841b0882305ee124c2698837065e0c22090c2e5078e07e2089c64d022620d432d41138c92166c17281f90cc619341e384bd08de12742db86710bba1f6c24882f705f21c9437586490136192c338811303a60a3432e82ab0ae208f413f827d018a131430141138c960b943298299042609240d881ad02f2060413582a505d6048445e81128e4b166c17281f90cc60d84333831306d60c8400781b10426194c45b87118ae217ea35ac40906651abe077805f0bc918f606b807a82d305a4243462f8d1e0c82316c02d0bb1174e2af85d283130eac0c4461b897a22aa308c02d0c2100ae2b2802a8bf700b443940b584e202d2004c0450011174e25e863c831315640c4456f805a1d921f3c01f07cd15b6016862e847f00b431641598142010200bc5fb0ba608fc00b853702b206aa28bc11d015900ae2b6856f0a6200aa201c5230a4a139c28b41b98c3606e219cc8610666099e20a8598816b064440f8267110202d419c409f86f6027c1d0402b88061852004c009005507be0f784a68d3f0be41c4469585f60e12341c2fb0711023e1b5836f011d19de1b783828c7b060c3e346378306190a301c7ff09c5000e001830e8bbf1f5425b45dd85f612422ecc56b10e515761d586628a5708940dd4529804209c40b68327000e207c04980bd00ae1b0a04cc271013602621f3c365064d0ee623784bd10310e76182831e84a712f4248419b8afa15442a6416583fe0592089c1130242172a0c4c42d107d05660ac818882cf074c0b941358af220f2092c4830d69014e3f1867280670934092402d806600b432480530aba19bc2ab855f0ce6196c168826f0136099413485450496) (ReplayFast.packedGroup 6 0x1a4a1ddc2e50002035c02981e1002e1d241a880cf023a06cc27a83430d260baa19cc2e50002035c02981e1002e1d241a880cf023a06cc1bf8441088e21842118343069e0ce42d48521044a185c326868b0ca50ce600b81e10e9216b4287804105ca035c054815104f604740d982eb0416099e02d800f0161033e36b886104720de4220850f07c616bc14180d1019e0b8a081c0410f0e14542d640a18f0e0fb2029c0530002035c05083bb0002035c02980170e92099c43083390206142401d836712010eee203886d0dae13dc34340a1800219c41ff80a10f26199a14fc58505b21b22050c0530876201c1dd85430b020ccc1ad829f075211a423083a1069a0284246429f80a610ec40385810666160c00080d705ca125c3c385a70f420a7a24bc79b084301f428b441981ba0cfc2c643bb80a6000437b82d901ae149a1a8c1b304d1028e37b843b11e2081c05182670876201c37b8333080e0de414183e284cf13d413341e587760e82029c1b3002e014c3a482690876201c19c84070f75014e000867100a603a6434866680a7014c32680e90cb6197412180a90bb606cc348866e81d3014c326865b0366160c3a7869b0cdd014e338865b03660b94029865d09c6199c21d83610c261eec383811510da1e6c2d8879501f61c3a051c2e301fa184a029c65b00020dfc054858300a60ea41d6866703ca0d8430987bb08760b7437c86c5009e1e54292832907ae0e8407480a300da1fda074c49710ed014e029866706d62252029c89508760da428b807d00a60e82071c7ed086e10fc020822506ce17fc07185090c820d4419940018c9606cc00080170e9216dc20c827b084203a414b85f5117d03a61f2866b0e8223dc09480e501d2201c05882eb0852003c105845d06aa016a210c41900020a3c14b865d084217d613d823d0366194c3358667025220bc3a687e706d60bac0258083010e0cdc2fa44218832000436b85b7052e005c3a481b30ca619ac43088f7025208e41bc844105d614641f180e181be038415544198c9600042db84190dae139c21083330cae1e1c21b81430d190fc61f8869e8b6f005c00087490366192c21085b7081a0a3c2cb826905ca0ccc28488070b5a111c17181fb0a3d16de00b874903660b9413480cb851e1b5c21084e7066608e41bc844107c6143c2d780cb05c5162e11d823d0ca909a62db8666846306fc0fa40b98ac202e208ac0fd05c5000600086708063007c19140018676033400081b3005a09a41b583ad06c21e7c105879305d60f942c5810f0062119c32e842910e60e54236830b0ed900060d9802d0cde08c41b583ad0f261aec19b83eb0b1600c432e823d10e609fc23784750c3e17042fb860705fe00044148115018d184e1b0843b0ef900c62c182d90061040e19987870afe0fb2066c33b0c9606cc172865b0b6e15b4333807d08760eec3cd83a10f72150c20b80cd020516de454865a819b10ec2c180cd0f6e1cc2271c56109c5167e16c826289c70224174c24304bd0b9e278851c820710ec08142ad8416167c1098521066613a4329428d86b613e430d42698b7619ac118c64b0cce10ec13482df04621e1a134c5b70ded08c633d868d099e1024199857f04d1040e3988509040e0b8c33d810304620ccc1bc887c84f70ec433542698b5614241998231882e1fba0f0c33b0ce106ce0d9822e83b31b6427d885283670ba415685eb075a00b41b58269002e19643a481e1054a0b9432d82e70b5e16b4214839700fa020c0d9865d055202c4414838307ca20fc19b823d005a0a9436a88310cde19b423785370ae615d413d86810d4a0cac02286391176076425084e3091d06ce1c880a90de6234413c818f03660a34118825107c20414020844b10c21902156c0170cb21d24152861305d20ab2309c3b10d3a199a156c667002e19643a482a505ca0ab432d835f91ee16bc22085ad0a120ccc1af8861015202b403e881f0c890ab635182a5002e19643a4802d055a0abc05687e704ae22842d68441088e1404284850b0a1e0ccc3378041066a010c35285cd08ea184a351c2a5002e19643a4869d8dee19aa322c26504d609e40d985248c27184c322465983c219c2210c4f508421b5a32bc86d066613d420a86d68c4b0db41c145a182fa11da158c3f501b507860f0822f802e19ca0f0c1e10675064e1af822f032507860f082a505ca02a401682e9056215142b185830cba16841b583ad0f2621cc4148337015a0fac03e808304ca09ac13c875f0323064433745a18562160c32e84530b42199a158c1e1054a114c15880308b6f15fc2c086670c9616dc199426981ee1892018c5ad0a12142c28785af087e1bdc43682e501520ccc1e8864b07da19ec1ad803101c609e41328269049606720f0c1e1054e196a0f0c1e10675191618684ac8c4b03cc1cb45eb875a0b0e04480ac83c30a9432e8583058607841d681e485870ab432d41e1854a19742c186f70b5a142c32c85af0852005c2f581e107da0dac1cb8043058517ae15286f70b5a142c32c85af085217ac0f2461b887e16942dcc6170a4116de21d857d86b6105c2be45a18cd616042bf833306b60a9c32d82a5087616c4287879b00fa0564267864b0a2e0ea4234846100aa1e522cfc20b0426148427c86528afb16c4233850f0cf5133e33d84170d190fb62d785ad087e)) (q (ReplayFast.packedGroup 6 0x20c00141e7823e02c20f2c5070a3d07861a58308838f207c3ab409586f602541d141b58ae209fc38480c1018619d20d9c2870cb905a62b5853680a301440adc03d06ca21c20a4c42d07350476029864881eb098c3bb878681c70cb419884fe819f0a9c30040cd81ea15b2055c14900b207e2051c00f01550286452850480eb09343de40538c9a014c05180530c9a033433880010cc60b94054822b02b604742dd866b0142151429c85430b0215fc199807509f20d6c07185210b4e06ca050c671036a16ec335800100a603340ad811d019e035c0e980a102d2010c16c865d0ad608f413e827f05d603041d941b58152000402980cd0ce2056c08e80cf01ae198c17282a50b7619ac43681690a8a14e42a1857f00ea0ccc07184f906b606ce3f4864482d30b9414e82490b5e0b9405480a1087e0a7c1b384f907a219120adc0530c9a033400086630c960cec115815b0b0215fc19984f9051a0d6c29085a70af9056e209822b02b602840a183670d1a1e742d484370f420cca0adc86d0b5a028428481930665038e1d48716819b193402980e301470004331855109ee08ac36b88e10a12147a029c0a300a60334000866305ca15442bb859b0d0e0a642d785ad0daa142447086d7106221841ba83e1121205a412840e1860e0ad2067c0cf067503461a18794819f038433140a38c9a0334029864b0cb6000433182e50146033c4478666819f15442bb80cf081623844308509100e147c22382248147000433185510cb615dc172866b01a219fc20880a310c2199c1ba843707c6056c32e82830b621464457415b8ac20a9c17440e188761eec4038074819b014c0fe40cb830a1712029c0cb00021934331865302b6154420f88f30002198c0d9866d00a619ac094841f0aa215dc2cc886106ea033411281b5054a0b7c3c381c701c20baa0e3c5770cda1c4c00f83650cde0c4c23787df064503862bb841f0aa216644308239088214640708604836b21842bb85ad0b5e1b542878519088219bc189804108de124c17b803080a7000433185770cfe15dc050886109ce00f421b805283670004331841f0da5056e32686710366056c2c0857f066616ec335835b0e0e19ec233843f0b4a0aca0d9c0010cc6104c19d415b819619c42dd82e5053619ac000866301420a7c0a186f08197038c00086630aa2035c2c488c50cb615dc172828f019619743b1866681c71bd4000864d0cb619ac06880e30cba0a9c2b640e38cb60b940548275000219ac068856d047600b42c180010cd60344152826102f2038a0a8c46f0fbd038e3bb83ec81a3198c03e80890cce22341da86b8819b1114425407f86f211041d04001845e06cc00080d1019a09a429c853f06fe02a4338807f0cd60f240a8865d05b21b5418980e282a301fc33580d10cce0334338889f0c960a5c2fa40e385ca02a42d785ad0a1e14243a6807d04ca09ac13c81b507ce0c9c0208359088a0cca03fc0cd0ce201fc28588f1086e218429a407f88a6034433383ad06d603340d9800104d2041c0168539002e0c4c337846f01c6193425e874b05f201fc16c865d0bf615cc2ba861d0c8e16f203fc5390b5e16b4214850100fd038e0508367003e230c35d407f8a7e01fa066c0cd067501fe1cb807f094d03362c4802d01a2000429c853f03660dfc13486670aaa02841b583ad0912010c01e836702a20b6432e856b047a17641c183e507d60ffc1fe864b019a09f41c28143085210dc2d480e3072e20fc3268087055a07840ad84c908f2071a0f0c4750c32182424f862682a302841b3803b05ca02a443685ad0a120ccc1e884f10c89041e3e7867081a3000406881070a7206cc335812902a223dc0f082eb04160bb20f0c0010a7206cc0688671020e09ec335815111ee010c2a7866d025214f4172866f08de0d94058874d06be0bac03e82d9041607841a8865d09a6164c4308603047a124c1f182fb017e006413f85d50fe9078622088610cf1054609481b305ca02a432d8275105e003c11f82eb02f2068c10581bb0c99041e21d88070ce21a143dd40d18676000429c843b0e621bdc28780d100fa041c0d980cd023a0ffc2b680410cb6010c16c865d0ad608f413f827d01ba2034175858d018a079c262833f0d49034629e81e4819b000440385390c96033405080538cf6133c35a868c80030ce400b800100a607843a4811d0366034447e86d481a30344333800100a619ac1fa879281a3000408e81b305d6005c00080d700a607843a4833901a223dc17280a902a20d3c2d5826709ee13d428c8653006e0aaa133c339002e000402981e10e92201c10580d701a223dc17280a902a209ec133833306f210841a8c3a1074e0c64292426784160474133434f8416005c000805303c21d2419c88f705ca035c054815104f604741bf84410846099e1a1834f04cd034636b883109ce21841bc844107c616bc14180d1000a093424387f68673000402981e106a2005c3a480d706fe0b9406783390a1608e443084230686243219cc001023a06cc175800100a607841a8866f0672201c1dd833306f2005c3a485ab0a1e16bc32d866b07ea04740d982e50416123432e82e3020e0e9c1d083190a4a13dc329820f042e090c2af825d030a1a22246c00100a607841a880170e920b9406b80cf0b2e014c0f080170e920ce42d786f906ca) (q (ReplayFast.packedGroup 6 0xd94112849880af01c41df807104e2026c36580070bda08a440f86c300ae02643628175002e19cc2d48522845301c404d82710f1d06f600d81c90179026604c807082eb01bc33040718cbe09c403880050496062c34388810a5501c60de807101eb074c0ba407181ea06f432f8651000e0934359822900e20d241a0852480e301c41844191844a1b0207ac65f04e2207c35980f5006209440c841bd8cbe06f40b682510a5200c440e86b28a53197c0de82510a52207c18d86b3046a126624c85248cbf01bc32f80170cd11a1e00d800704961aca0fec2cf10bd01be037800702be13da037c1fd0cce09c403880930cc61b1c02c867f00de227c325468588d6039c3c1467f80420f1c05e444b87aa112a33dc6ab0cc50dde0e4813700810a8e1bb8006840f074c15141158b5616bc3c386f9040e0452241c1c90905085e10b820f0b95063614f818d0a2919e61b084668ceb0f0430d432d865a0d5c233810b08a119be1b0866b8a4e119a32cc3610a39081637282048caf070c0df86a48cab052c17a464586c204fc1e3846a8c830d84194463983f2026c05586c28363154420885988207040c02085450332098a008c011036106f60de809310cd189e2d683630f0d18962848807087e16e230dc36108d50a660e982988287050c020461589360d0428e43b3886e13121d1c3b30745184e2038603882a0cca21ec139087a11a2300c23502b517fe1198794868711941a184688bf7030c06286808bef0ba43c845f5919211822f5c139029a01022cfc5d50e5916761b0832689070d8c234425780fa095c24183a0832b06541d2c3c701360c4417483a50332167a231c2670aa60c142ce437b803a1e2c3a34195878e0d841b382e9063e0c441bd832706060654199868f0f2204dc23145df86c2149a2edc36111920ba4293831f08d61e341844527829a04e4293459d91321c7c199824186ea1014120439f86e60ba42ce839e8afb030c06d4245855a091215bc3730af904be3d182fc809300b411e87f308aa1d642f58629056e012409745d986ae11aa2eac5410a9e22643774173800a05ca089c5f90126044a231c43908c50f7e1ee83de8b7b04e402045b786c6053423445a78e6a118218fc2e911920c7a2d2c361063d167e1df843d00821a3c1b183268b3b0d841e0843505d20d9c180831e8b270f541ee838e8b0b0d8c373457d85d20e7a2bac46500ae11822acc43b100d15561b084608a870d84292453588c211ac07f814d0a4f010438a82b50a45133e1e3814b08d500ae2af802a81c30cb407041498ab2052225bc3bf099d07f613781fc85cf0d641734453878212da055c03d01550f2622983c8884b114c212442388a6108a226c4530899112e229844a889f114c227444988a61122234c4690cd5118e231866a88cf119c335446588ca19aa230c4610cd511ae235866a829b05343354133826619aa09bc1370cd504e609c866a886b10d43354409881219aa203c4070cd51016202866a8297052c33543bd877a19aa1e3c3c70cd50d8e1b1866a86c30d84335445f88be19aa21ec43d0cd510fe21f866a887310e43354437886e19aa21dc43b0cd5103e207866a882f105c3354415882a19aa1abc3570cd5104e209866a827f04fc3354143828619aa1e1c3c30cd51046208866a828b051433543c1878219aa28bc2ad0e510cfe2a7833e896f150c2bc857b096d1456174828c89ef08cc27b451186b20f420f4c46f097a07a4248421f8452087c0204205840a067a286c24d1169142e133870082d3090c0b443a38e2a0e8a283c2490b3d071e0c8826d0eee1e2c0e344ff83e6141227dc34706860ca227cc16d0d5513de139876e89cb09ec2d644e384ce1532267c2e90129131613d85aa860f0edc183433f89f60cfa25cc37305d2210225bc55111c2167225ac6bd0e0112ce2bc8269055a1342258c5510b3106d60cd81b4895f0a7c125854c893b15442bd889a85c716b42d5851f0dc2042c37c81fb0f0e0b8a0f4c2fb03d1125e152807d0ad9123634d82bb117107a60c1823b005a098434d80f30e7206bc0f4804b1165121e1b9854c873f0edc1cf403186ca00c2241c4290b45120628782d30b6111ee1ff84758c2a16320adc49d02b5014624e805083cb079433741c7838e19ba222c7710cdd040e081866e83b3076433744218e4e19ba201c49d0805107e441866e87db177c3374135826a19ba1f3c7b10cdd017602e866e87c31b7433743d1921a19ba092c1250cdd06f60de866e82cb12740b243bb8dfe19ba1dac70d0cdd0ece42d866e874f127441b43a38e2619ba1cdc7c30cdd0e5e429866e86f72054337436790a219ba1afc84f0cdd0d6e426866e86a3205c337434f8e4619ba1a5c80f0cdd0cfe3f2866e8677200c33743398f3e19ba189c7730cdd0c4639d866e860f1b343374195832a19ba0ccc1990cdd0bb6258866e831b06343374197832e19ba174c3110cdd0ad6286866e8567144433742ad8a0e19ba155c4af0cdd0a7e241866e833b12740ce419f893a067a14ec4b90cdd0a6e25a866e851b12dc3374281896619ba13dc50b0cdd09a6240866e84cf11ec3374251893a0c4a122c4e50a3908e61f5862483fb008404d81f90d8e01620fcc3bf0f0907de11e828083bf1d0c2e585c501860912088c085022202b20e7c1df03ee073a001c397072a) (ReplayFast.packedGroup 6 0x732118c4fd0ca505de0e9817683a3074c0e841f183a60a820f1c1e30ca507be00a87f0830307c4106818103de08c2183c373060d03de1e08464819b03dc06643ed85d20fb223cc4b7031a001a0b5c16b0ca5115e10a80a0811f0db404785ef0c3d087620384370aa900e601c821c870314cc1c084908897154404e44398466150a219c61308630d8439543a389e218521cfc43b0b610d6e2798652867b0d9400e832885270d8431342918aa2106c36b422d86c20f1c293817f86220f54234417b876e12e2074c39f0bb502e605c81a7030605e40d08673002e19840bd817f0ca608b40748649052619c42da836102960f1c188871b08d103a612a80a904ee005c330859d01d2043c14883139152199a148c5150372198c3b385da81d3005c330822d05ea0a4c14882a50ce2192c2da80e91152198c1cf866681d30dfc2ed80e886230d8426741bd8aca13742c6417f82f602e433980170cc206940c18179037a19c40bf86670a2a0ba41b3853b0a820a7428081b90bb60c441f287410c9622e42ad82bb0ae201c42d1845701b90c4600b86610b320a5414584d30c96197415d831283730a7c2a38885060d05fe0c180b90ce605ec33681bd0ce208ec00b86610ab606940bf83110cc612040dc864b0516197415d857104fa168c13f8071038603140ee84df0a050c4605c8673002e19840bd8183037a19c40d38311067a227c3e5433d86c2052c1e385170c2611aa188c6290c9106f633680170cc2159426e85b506c2149c2c683e50cea11ac23386630bb60f1c21486670c4619220bdc311037a060c05c8673002e19841ad817b0cba0a1c32e86730aca005c330833d04820e8c331440d8a4e149423384390e290e8e35b835f8512192a19ec3cb0912136427086190c4212fa0bdc0b90ce60d6c18881bd030606940bd817f067a005c330865309e608b42a1433d8e0a0aec1218565079612242ad870904fe070c077835f09c2077419e858c86bf186428185c908f2168c3158711072610c21adc0b90ce616d4188431380e20772188c1bd0662060c0bc86710b3e2384203840d062214a20dec1830626154c0de867110c610ca0dec35b017206f2189c0b90ce60d6c2da8671030612241ad80b902f2231c3398391002e0c4c330435b817219cc0d2818302f605e41ad866304ce122400b86610ab60d741af833306ae149411686531132231c25f810706d618d42b2823b0a6e179c26c84c903b50d7e1b0824486b7060c1e0846280ef01a403b4297852e194a0b7c16f0ca50c4e14a85288173060c0bc844504f60d7c18985410a8e0a7418582e90cce126432485ad0b560d6c15283a30002198c05c843707820c04225833281730ebc05c4499830605e4222829f093219ea1d1c3a30cc112660c1817904f60a741748667088a0a7c2a0835f0b5a16ac24c8651113e12ec325465186c20f1c21b852306661b141a6846a893311142a084988957157c255417182e2194a0cfc6e5033d189e1bb84688c4b090c15d8708836706cc3294601845a194a2f6c7870b5d13a6284862709d116f620d876a8b4b1f243ad4287850e194a2cec2bb036513a627486248327064c329456f8a1e148c0fdc1fb0b5914ae44f86628a53192c286c663113e199a18fc361063d138e148865283ff1de40e681ff053504ae14986528233046409585e083df07cc0f7449986b609ec28f871505c5015e02b865a833715c413f819b0bf5050e0998142871b0e342cc4481852a198223bc01b0cb50b0634b82c10055112e207838e88670c141f0442d882210762ef867488070f042d2424187820902157c2af04bd0bf617e800b0161062e2ea818a87c7016434781f881f703ec02043cd849610721b8c4810bd6119a1a0c41b0b3109c62c184e4843f065c14f8514837310a4216841103230f042aa418b8a9e138a098c1830add03e6044856e816b042c225409d88161c82030c06101120dc2038c027004a090c0da406b80d61bca00dc64d003606440388131013a00ec3ec826d01f102763268191016a062c0c7826d013904c613682d1037103e640f87fc80e3193400d805700e2064405a813101f219220adc329076e094207cc663031e05e413682710ce2154414a82930516192c329865d08ee0d040ad8403043e0bd40208359023e03fc07c86ef0c0a2184199859909860f9406e80db0457009c1154271831e09b41a081bd043d04c61bf818f04da09c43e2813100f509c633982710ce2063c2da826d0bd60bd41a0c6010f1509c61bf829500f5087e10f85bd05e908ae01485fa816b19340c880b511b1087e0a682f4837b16d43394071803619240de8070839304041f141bd8466193204ec09d000d064600d864900e301c433040b584da0b3c3c582230ee9024e115884280af193400d864900ae01c600b80530ce5015e0e386608037193405a801b0c9a01bc33080170ce6015c1c8827104a201c40108191007606f2038c06f0cc2005c339881f0d6600ec038401b8c9a07240378661002e19cc02b8007049a1acc00d84bb0c9619ec44f80928393001443c4137886e101c23340938126072409b82710082063c0b5850d000d06f640f86b28127024c13883c710b2010410f818f0375024e1e38271037a024c43c430983921a12114c337079a1874219417580420f1c2ce4099818a030435240718062))))) (q (q (q (ReplayFast.packedGroup 6 0x14632483b11065013602684bd0cda154c182871f0336014433888e10b3d0146182815b0ce606840288023096a06441ae415b82b60c8a0cdc04d097a19b43398553060a1c7c1ac833306c223a40cac40b0b3d01361178661009a066c1b081948337101420e4195809a0f0411786610ce6177c21684630cea1e54338866d07ca06f4300415f903e0d3a09ac15f02cd0136339804d11d101de0b1807300ed0136117866107ce04d405c865b103e013209ac3e7045e1984145865d0ce604d43218902826b08bc330828b0cba19cc321865b009b04ac14a804d0aa204d40968666826b06e4243404d8af215ec2c785910dde0c041ac882b009a1492096c2950c960a2c32e812b0aa216f4096854706ea218419982ad09660cec0e9412d8cda15441bf8135095e153419988e108da0f2c2cc84d30dfa124c17b838f0cf60ea4324811f016220cc0d48087025906462da82408287058c0b3412d83ba076c0148656823b0d842ef82e911920654193846b004617dc42e4103843e12dc00340ed8fd61a0206cc553081e1cca05dc27d04fe072c062850280bb13cc3398191009e01742ac83bd08760ccc1ab846908c20ddc1a6850f0a421b141cf405d809e0644279867300ba0ccc1ab80d90cb603b413d811d0a220d341a483c706721764194833d0d8a02ec081411d887e0b842d840ed84a2064402e833306ae013c2798673078e03b428783770526176421f83470c5d03b623784f30ce6036432d801b0322017419983570cce01ec338887f0cba1f6c31684d309ba0dac29086630442103c0a140d9809e1984279867301b2094407682a5054e19742c181750c9a1f842e940ed81b20944027869b02ea193206cc19100ba0ccc1ab804f09e619cc13d80d9047e05e42228541098a139432883d081b313cc3398661054a0a9c138865c80bb13cc339805d0cb603643268807087e089419c84f3009e017432d80d90c9a09440ba40d98ce61eb4152823f0d3605e4134844480bb13cc339857f0a12013c054807b0ce2198400d887f03fe1eb432e84dd04260a943c3856b047a2194021827d03ba0bac0df80ed01b204b2027c19100f619c433084f30ce6192408e80010cc6013c1f2840f06661564284857f0cce017432d887f03fe228c32e405d84761d6404482a502620172027c66109e619cc08e81910cc21924000866309e619cc1b083c10cea118421d80ff009e068433086490002198c27986730082008c2b783290afe0c020c8c4f30ce6198421b819b0c92000433184050321066e1b084f30ce6045421b858101520f1c241829308c217b438384050cb619340f4866282e70ff426d858c822b16041d940df856a147a04ec1d1041101ee06f809d022a01ea0a8c4350be9037e14a80de822b0454203831101bd027606f81150af606c42698551080e167c33683c10cea02740a885de829f07040e1868081f7098c132819901f5050e1ab85a70bb1037e06f84f30ce5045606f8673022a13ca09bc2bf0b450456430843910c2045406f864d0286053c1b0842d0bbe04dc2ed85250cc60ccc3338715082a0c4407e8467065a0bc432484290212188c132865a829f153c2ea81d9026e0cca0a1c0df0b1212f4083866d06c2150c2cf83a70e2a0f94208871f0cc60bdc1c4838707520dac21e8666822b0a5408a864a81330afc04c4115822a139c0a184390c99050e06b84e70af206c40d0812b02e601e209bc3610a2d046e31b865a822b21841998415062210542cf866d0516197411e812b052a192c19a80df0ce619243f581150cc604dc40083d30336187415d82bd057e196c2f0811b003504de20a859f0cda037c33983a907021764388846f0bbd045622981b0813309f413f81bf013103f629f85450b31037e07e80df086e218206fc43301be0dc42c286fa81fb0d8406f80fd0a5a037c2f581370862010421f860306e103f611387ae81bf15dc06f81430362045420a83570bb2053c1bb80fc83f70004330414f8a1e07ec290411588620ccc06f8577086e101c23285750229050e06f821d10c1037e06f843710c215dc0d883c701fb192433080010cc5037e1b085770b5e19842ad843101be0a4433140df81be00f421884f502420ccc09b81430532198c141860481bf10c42bb859d0cc610440d883c308ce13d407e814f01be1814199459d8cc2156e00083c70c9115560b081cc8a4f1c5432a449b8ad609f413f858d037e0314060849a86730d8419c4515876619ca026c04d00690e16299848b070903d600280f48a0f06840bb4503865617f21bdc37b0c7104fe09f864a89fb230432544f3802e1982278c46b112611a2271c4e30c9513b60108480851f0a3c32544138826192a14bc3ff0e79034e14b864a80eb0514325406b8a0e0594035828506e601d41e680d3033a143c2d9424f919210f20efc24f0509054e0ef815289d30ffc1c444cf8e0a197224dc5cd05ad0abe1ad86bd0935023604682ae88f7137423d42918b362274148833280ab12642ee404f809e01541938251067106ee1f98474833f067c0dd44c990ea21dc01841f7847a00b429b84c903ed07fe274865283a7074c0ff40938126194a184c1d3061112ee2dc865282e7074c0b944b99092194a071c1d301c5126630b86528903074c36042218442194a01bc1d3006d0a862768652806b074c01a41cd83a6) (ReplayFast.packedGroup 6 0x7c0dc819303fe134c277819f0cda11bc00f836504ea124c17b803106520efc12842b383ee09a2148c10905210abe2148270840f082413440d781ae081a14cc0d705310aa606b84228543035c212407981ae01e201bc0d7006d00d606b803481ab035c06a41338266192a14ac4170c950a4e204864a81cb039432540e781ce192a09ec13d0c950a462cd844c8513166c22442838b36113a13dc59b08a109e62d5867284e316bc33942698b5a19ca132c5b10ce5096e21f867284b30acc33942578a2619ca129c2db0ce5091e16e867284830b54339423585a619ca118c2df0ce508be170867284571104339421f888e19ca10ec2cb0ce5084616886728413143c33942038a1219ca0ffc27b0ce507f62d4867283ef0b6433941f58b0219ca0f8c57f0ce507ae2c1867283d30edc35041e184b6095a024c23509910006000804883b300040f441d38ae607da0e8c1eb08ad01de1fa80768337090c0cd41038ae6040a046c5610119073e1e38292839709bc1f141c18aa216f20dcc2350e3106c61e38482832708d443a416184de07f2094c4e70965014e0b081ce809f000433180170ce6013c2bb81290362014c3eb84eb04820cca029c04f002e19cc0c9850700a504a609480170ce6014c0278193042615dc000866305d60a940dc81c10aa2167c38f88e083830a9400b8673009e014c2bb80010cc6139433687db09a61eb414841b985ee0c14272866d08de094a027c04f0ce106a62008418834f084415482ea809f16ec000866301520b9402780d90cd906963e08672832b10dc33941938002198c2bb817f82fe102c09084b082ff15440bf833304620d020bfc2e50542005c0bf867283030d5422e417f8a120b8a0b3c66307e61e6209dc533052a04ea0b1c0db02c6037204cc23d005a154403d8649023e16840b3859f0cda12f423787eb0fb6137c0f7818109a61a2436b859907d219cc2b180990d49059e1f288e101b60374261822a82c7009c2fd414388de124c17b840280ff035c0f84077823e0372039c3c706c2052c0bf406b82c60dfc33d8076809b154c0d083050e3e06940a1826708fe0134199835902b6059c0c98022809b050c23f82670a9211b40d28649060a03642a9804d0342065433881a7000e01cc325811f07f601fc33383af111e079c32d8833001e01ac0ad865d06aa18b41c9845c80ff0edc032807e834f050c23f81a102cd050e2a983050e3e01340d080e10e020ccc0a1835a834b154c182871f009a068435e80e1055e0ccc0a1c58106ea050c2a640e18aa60cbc070419b854e0972065c0cb0b9503662a9824107820c1438f833301c2151c06c4191887619ca0c4c02104e608cc24041538a8a098a035c58305b20a1c13c806a826f227c354412788e6070412387fb02ba06940ed41158ce6045425440ab83c20c8a028c2b504060a72026c12701561924028866d097a0134331822f0cc219cc09b865b0172190c32e81530b6a22220a9c07b06220a1c33883e5037904de33981530cce192c44f836100f60c4411686710f2a04dc300415384de0dec2a583b4826f09bc2c481f1058a1b8c04b85b50a4d049e0558649045e198433982950ce216d40738644824b02e432140ab8152014433684bd009a198c1178661015601ec2ed86710cce0dac1d681250cba18b424581d0824b0a1c23d835e815708bc33086730b6a19c414580510cda19cc0268663076200b432e8571047a0e1429b836b0156199a083c5710206041c352842f026d041e10681bf057a07d2081c4d7099502ae026866307620144336802d045e198433983910b6a19c40558255051619742b8823d024e0e1429b82950c960fd4419811f0d0602c406d880d02a6069c35781c5117502ae11786610ce6196c05c864311710146055865b017208bc330805104ce12240268673034212fc319860d061e040c0838667118e1f4c1cd41078cc606241b083c7048a0c4411687950666082c27d800f0355040e02880ab0cb6192408180f90ccd040e13381a107d902ae0268663045e198402884890ce6049429f8107097e18cc306830f0156192408181910ccd040e1d6876906c2040c21488390cd5040e1d6802d107d02ae3398103069e00ec1b280ab0b6a066a092c1b900a208bc33086730352049400341a984ce22640e981cb07ae0f740ec84ef035107661f08315081a167c47441d386660ab419d80068397072c0ec854503a5076613388ce8397099c0ec88ce83730144117866104ce19cc12681cb0372099c44c835d06660f8418a824483b3175447441d384ce22641b0824506660f7c1ec866a83a3198c35d864883970934028822f0cc219cc133889908420ccc0dcc37d07be15342ea83d9035319c42da866e81f302e407c419b878e13c20a2c8c9086a11a208dc3650a590146026822f0cc219cc0288589028a16d4339836102960f1c188846907aa0d743ca83a70e2a19f408581090512197412c811a828b0134331822f0cc219cc2ab86490336199c1b583ad0b6a06a432e862d112a0e0c24f864b07ca0e540a284290cf106a6434835e833719cc0c8c5650b6a23241b0843d0e2a1494269835d0b1a10d41f2846080a3198c339867100f6167c09583e505160a5432e864b047a227c294811b04aa207c0c8864900a20ec408f8127101a208433b81b5057a17920c8c26f06f5)) (q (ReplayFast.packedGroup 6 0xfbc20084710c3a191a024c0cd0ce2198c326805d01f202ac1b088690cce06444648461009211a207cc05d0cda137423d8297075212f409d40ab80ba19240a5860101f2196c13780aa81f30174336831106c200fc03284bb0a02174c0ff40cd819a104c02e80750ce9033606681c900ba19b432686710cc6196c07c8649002a199c3c983b907ca04cc38a810681f30174108807504de02ac40f85f9012e1c52066c1c900ba19b432686710cc60054333836b039a03e406641cd89ba1f6c32483c7027707fc09d40cd875a188c3f580cd04510726271805c802b064403a88c90b6e11a4232806306ae0a4c00a8270814f029c33f415986c205642a141338266096c33c41c783fe12e20dac4c70a09068e2a88670824b0c2c317406983e2080c034403f807e0492039c25700e506661e3861a831f1984027864883030a3c32e417b83d60aca02ec05d0cd9054e0f58253040d04e638c834501f901e61e18078814b0844136806f027217ac0c786c704c6054c1268037032202920acc06508c10526137865482770d8432c80650a6904b616482708253088424c812584b6073a086c4130ce90426102851e812b0254235410783fe148c1a2836301f904060a5846881ff084413440fd80c6008c05e40fb832209c207ac20309a1037e11b82f4817b07fc13440b385ea15140a380fa8157084417a409d80ca10e204ac06508d214841ea827b03f901e632a807f058e0d8c1844073846209a2024c5eb046a0122034c19104f10196032835d0cda019c02e406580ca019c279406587b20f5403d867109a6019432d827103ee215c32e406580f619c4202866307ae0f641ea84d307ca01943338271054a15b403e83a1075211d2032c3d500d201941324069880a198c1b5839105260f5403d86710a32082444a83a908d20ddc01a4065880a198c1ea807b0ce2134c033806510ae197412981ce80cf01ec33884d307ca0d84033835d01b20f541ec83db00e6198c32487990f26197433388c9028a16dc21e85eb058e1c54291820103bd019e03d867109a60f9403380e30f3206ca033c66d00f619c41b0834d09a60f942548333099a1cf402d864d0a4612f438a80e90bbe199c03486490f26198c1e0806708d101a61b0834d066613341f2807b0ce212a42918715044e073c033c1bd04b5012622f80490bd501960fd864880c7090411a804080b70d8435340578046145419940498412099201bc21104e100d633383ad0c91008e0fa801583e20cca002c0050e9207fc13482410e2a08d438c8040800b1f2c002802311fe005403d8861066615e41b385990aa2143200ac0230f9604ac1458331002a1c5438c8523008200d40248063006d012603d850d05d200de14e817904e900d60cc833b059a027200ac57b000a1f2c03d80150212040401a860506f2143200ac01506ea0de415b4015807e15ec01180050b3e1f2c095828b0f9a00dc15b85510b32134c02b80490616016c03d865d0cce1934324823d075e079c009801480c70c5418c844a80b70f1402c844b062e0c5405e82f10a45015e34c80568093008c14e81790af6001401b82b70aa21664269859f051601ec33686670c9a09d4140846d0a9204b4247403788860eea01ac1090391008e00280230a320d64156859f0f9604ac01a80f500f100d62a886ed0b31008e15680050f9601ec01a84f50b1e146c0248063006e019402d83b7071602cc191833300ce008c01d828280b701243e582ad006a13d42c78595006e0ccc155837500b5005608f80b10cda1974333864d002a06d40a48127057a171a032c33306ea02cc033806500d20c1c141803b0f9a03fc01182f5064e09dc176826a806f018c02480350a3613d426982b5055a00142cf87cb02560a2c1e28059006e0ccc225863105ee057c336865d0c9a196c092849480c7012401a85950b1e13d43e5806300ae0f1442a4057838e05ec0d087cb00f6199c02b888f0c91018e156833305da0aac1ba84f700b7153403480b280931f2c03d810d00b600d428d858f09ea0ad415680050b3e04ac03d886b0092018c13984ec80c7037c199405b806a146c2c784f509a60ad41568501000a167c3e5807b06660f2c04a804301fa21ac1d4805b0f9604ac145807b0cda198c32e864d0c9204ec0168063023e1d9c0d183f1020d016e01d80590d1e02ac02d40fd80f604343e54095821a21ac04a80df80820f241bc844302b20e6201ac2b5055a00142cf87cb02560a2c03d811b01fa149417880df006a0ccc2bd8599021a21ac1488179012a0f243da8274812b0efc286403582561f2c00282ad02361d1406f852505e20ad407e859f051601ec086850d0f6a00d441582f7012a0c9c1d4866d0cc61974326865b024a1d2a04ac31d0046025403c410d85d2143206fc5510b3215ec1808333006a0d4a002c597000a035611380de800b06042cb811b02560a2c0208005039a04a4470400580f6060420582470512106c2cb87cb0516001419980d5055a079419d82ef05e6043403e865b0516133a0c0c3e50f9601ec15b82e9057e0efc1d486490cc6047c1c180b106d2003c056838900fa0bdc1dd83230852060215fc7910f1a0aa215bc6670f9614ac03d415982b20eea14fc29f0f4d0a4629d828c84eb1974321865a848f0c1c14882b6806306440f4401f848e0894129804103ee) (ReplayFast.packedGroup 6 0xff427e800905761c1431288650386017c07788108073005433880198b6a002200ac009002e1f2c330400d83ea08ac1384009807202040468015023e19b40278009003206cc00a808d0cda1afc1fd80db0012013c2b5879903521354060805908de124400680a08033006c00c40a1805a08f406285fb0c3a05f40ae81c50c7606d425340198c9a196c44781b3023e1afc1fd80db005a15ac2be8799018a06a426984d5038e18742e4846f0ba205a42f183b10ece1a0c02280188073028406586490012013c30080df03fe00e410880b301fd037e04080c1009e0024300808d002a0fec33681a10e7a00e426980df01fe14840fa81f106b20cca065c6490142013c13780398cb6002402781b30182013c004802d05ca1d0c01c818300b10306004804f0cda12f402c40ab82d61aaa050c04f01421924004804f0c02193400d802100b2078c0cf80a58412147a050c0430c91023633880090256013a040c00909c6013a02cc1ff0c0204e2014c6110c31002600480590ce200541fd866d09ba00a402781ff02721c5412080bd0ac6163202cc029000a013a004c04f0cda005401480cb00b219c4004865d03d6087405e400989ba19242b5858d03fe0fdc22d84590272082c38a81dd03b603ac0df80090161016602784fd019619c43368015114e00ba021c2730c9900ae1218809005500a63368029014a00a402c804f002a19b40658749097a00b4237864903de1fac24784df0086196c07f8501094e05f445c8649023e02640b188d70cc5010e34d85d3026207cc07980a0805319343368059009e00540218081004f11bc338864909ba0fec08f80dd011a124c2c6802700520dfc055408188de192423b867109ba124c046837f018213f401681690f320f3c1fb845b015a0b0c17e80810c16178a060c35f0cba15ac22c858c811b198c1d881ba8087016402780150cda1d24324847700861f2c4478667018202340f4849704e1010e11d86490e9200b423786630762115433383f10fce0304046827904e21404152821d00c6097412f865d0086061c04281030d4903063a48235040d022e11382f480b319b4027808b00b2030206fc2090095016632680f90cb6012c104815301fe1d2403f404b84de084402c80df0096010207cc5d30d361f6c26b81310e7203cc0e840c18cda013c04580c081971f2c02740c18c9a1f2c052c3b90ce1022e0c4804e80a308cc02882f4809f013c330405d843e09c2028c703033d013e027864901f219b400a80a500a2035c02e86630532022c0ff841f0d55022e23785510e9200841e2801f04a20c9417b849309a60e3202ec05d113e11e4333405d834211dc1fa802d0246227c33382b101ba009c012801f0cba1b440cd80c10186083c065401f8e92007c0a9808d04e10146330804f0c9219b407c805d014a005436f8661034211dc083856d00fa08fc01687490cc601440c381850116199c354810b0412080c078808d07421b3c29e876a811b08ac10f886103260102045c56d047615741b5808d01161a542e285c3042e0464175410b88de1d2413482790852042c112851f09a62184247822b0942199c2ae883e80a3198c01681ff017a11e413c81b90cce10a408580410aba20fc1858050820f0a9c0c040f9814a005402e866101a604840e386650e92068423b88e70cba011c33185510b322384101851e808f157c09183f503360ac406e86d1030e0304023821a819b0de411583ba814b1934052804f0cc102d60ff80bd016a09e2052c17700ba029433186610e9205fa052c66100ba0054336802d014a048c158889f0c9204dc06680f90a7a199c090809b076a1d441d0846f097a0c2c10f84a50932140428f40f982460dfc3a4866711ce048404d865d0b32030407c846f097a124417b810706b20aa41ea83d70741041e083826904e21404104821f024a1292083c2a5045e0bac25d82190a0217a207cc1ff06ce17dc47f8332819b033429d865b0cce076407bc1ff073503361bf87490cb6199c0ec812105d20afc2cc40a581a60176483801580f60052024c65d0cce196c00086628063199c3c98662802b19c4018805d014a012400a80f70cce21a433183c1019903de02e8049014a2324066c23302b1005602481a100ba029423b803100ea0054333835f0cba0004331841301ed005600a805c806300c4024805d0c9209cc0a58788806301240d0866d00ba11dc152821d019a0c4c0d08477002a1974121856b00fe00b42b680310cc6097413e86b702e6055c0f684d50175033602e8063014a06c432440a7821a198a052c19100ba01240528667034211dc12d81950852188c33183c1014e0104104805a814f05341b185ff08d5029612d804900ba03e402e80490322096c05280630c92053413980a6814b084405280cc81f303340a58648819b088c17a82730c9102ae2b48567025d025e1b080948097025c0b0819d049617e201cc23f035a06bc15c8038809303340248671009603e4055865b0cda137432687db03fe05ec03f40ab8cda017417280310c9a1374016823b04c202e405540f9809619c40248649078619b426e864d00ba1f6c09d404b8092017402584d30c020f041b085210412080c2f5846b081e1014199404b8c9a017433687db022a18040ff83610a4100c603e80890062199a01cc04b007102ae39e848f0b7e))) (q (q (ReplayFast.packedGroup 6 0x60c443815509c61cdc10682150b4a04c2002c05b0665000e001807b000a13cc00180e30169001600280038ce2000c004801109e6015a008c0030ce20024008814b01960f1c0af803b010100264828011010216d410840038ce2005c00886490006198c01888690cce0024464834b032e001a018c017031e01d40018649005a198c1b0835f0cba00c433380350f2608e41f28467085220fc385830f010e020c30785f3018e0dac19b81d30c3900c61b080c1028a0c7c01e8332802f063c2da80ba8023005c0088056802b065414984648023005c03d8671002a01b4018865d0c9a014c32d82bb04761594001866309e6005c04a83ff0c861e6405c862504fe030c062806b093613840ea8011029d0256279801706c20c4406082950665014e32d82bb0c9222a43218179001100c603684f3006203bc06a801701660d842a1811b039e030438a82c7020a0ccc044853f0a72014c142406d80da19742798017045a196c15d84f3002e192445481030ccd01b62798017045a00c627980170006198c324835f07fe040c018401589e608cc00b865b0006198c1b08543002a019407786490cd6054421486230ccd015e0ff83610146030402b406b86c218040f18524802f005c05e80e3009e000c05980b7012a01b4286839b00d60964199406d812a000c33183f5002e02f406f80ab10c2143406680e1031a01b400340df8006198c1d583b10cce11e4324406b85d20de403540958cb6039c00b80bd01c6025406f40e7802e02f4071865b0f96063c23c80df8cce000c33183ab01bd02ae05582f7071103861bc80e8802f005c05e40df805a02cc0ff80e1050205e4185823f107e0a940d240bd8cb602cc47481ff01c205e411f82a5017a14e406f802281c302cc0ff829a816b02cc04680f7016902ee0ff8139014608dc07e406b81660a3414f806a800703fc001409581660fb2040c26f103e044a001c0e101ce000c05981ff053602ec09a406b81660d4201dc03b06c608dc04a400380d6000c0c78211021607d405e406b81fe039a001c0ff0005005e00284f28007063c07380b3005201ac00b82a30a9a000c01140178102005a085c0b301de024a073c0e70ce1041e040888681cf16d406c40e183c6039a001c0e10005036606c80028207047400140ff87ce000a026c04d000503e635e800281df0d7400140ed90ce000a075c3cd000503a60c5800281cf142c00140e38baa000a06fc3a30005032e1d280028183091400140bb89f2000a05bc33f000502ce133800281570e5c00140a78282000a051c2e7000502861ce8002813b23ac00140098012231a04cc16f0005025e38e800281271c04001408d8b3e000a044c899000502060b6800280f3002417f407180121302030c47f0005016e23e800280b313bc001404f8a9e000a01ec303000500e618280028053154c001402782e2000a00bc00304ce03840ff80fd053600f43e840098912000e00484f30006005c02c4019828e1b0a00bc019002e00e433140178006002400b8661050e000c00480170cc2138c00180270cba002400b8661029600a432d860102920b3416783c70396025a014c02900f619c2014c66d07fe1e6426a84db009d009e00480170cc2000c2718009002e198400182870cda1974013805b07fe1e6432484d309aa136c4348009002e198433680030cce1804074836108de12f429087110a020db4014405b8012005c330800300b304ac33840278cda009c1ff879909aa136c23b804f847a00242b880030576190c31281ed009d00e6004803909e5013e0ab80ba8073000c01c866d0c020d8402784050f29013e1b0802d0782068420e867508de12f43ed849109a60bdc2908501016e0c8425240398c9a00242798039000602aa01cc0030cca11dc3248361078210e40ac80650952107433a8435021e199c128808901460c9a013c07b0c9e000c1b08092802b02741884003801200542b2866d09ba000c00b8661004e013c00c858d0d6e0f9420e8662804f002400a85650cda000c00b86610072198c01385b5037a0f9420e40278cda000c00a80090aca11dc11d80390cc6193426e8589005a005c330846f00b2009c32483c100b610e429b8501099a0194071836902860c0433a830b04a2190408784ad03c2028a02cc66d0012159401c866304661624139801900f100e626e86b6802b005433880030012005c3308663000a068c145865d0072026402c865b0cc61ac433684bd001211bc388836909220bdc40f838f0d5623842c8848480b318dc00440398ce2002400b8661002a0a2c32e823d0ae219b4002846f00f6000c23b82bb0072192408f856d0e221894038827f0386037406283f900c2186201cc009002e19840c4864c802b19c40018009002e198403d8005002a22e433684bd08de002424882f905f61684388842b06de03b200ac66d00f6000c00480170cc200141fa864d08ee08ec0c486490762044403b868303ce00941604003800600e400480170cc2198c00c80750219000e01c801500b2000a02fc0e70621000e00480170cc2006403a85650cda13742c683e509fa002400b86610cda00b4093831101d2192433380350cf21aec1b5842905f6000a02cc0150072013e1dc866c8073002400b875d0cc1005600480170cc200e403a80a7002a19c423b8009002e198433681bd07d6) (ReplayFast.packedGroup 5 0x150a00ec663003303640098671011a0164470805b0125004e0008904801700040c7400989e60006000807b0032002c00080090f96004c2864019800200743e580090032143200ec0030cb6002c000801d091a193200ec0030002016413980210466042427b40198002038c02c801c8023038c02780328017002431e87cb0001002601c800101c601640e080a7093a0012000c00900160364001800900020044128400180120f1c000831106c21e3408083d5084d00461b088c9087a1c54292806702a203ba005c0010c7a0364004c67100060024128800b0002199c29585b501f20f1401c80290126028419e80ef0a32018c2c98264801319c400580110c9a0024009865a8013000c1c885b502621a6c03e82a5001a00c4077811b00110046000800b0042009c2da8010802709bc009809b103e006200ec11b00c601740044011800609cc037823300fe054c0cf400b8ce2002c00080110c92198c3b086668023000c1fd80390c92199c08f83af0b6a0b0c32d82110162003c0ad835506b2117401182ae801719c400585b504220034077811b0012087c01b80110045002e001800107f60074324865b0cc6047c40583b109d21d9c298836f06da02b4005808500ee06a406d8079008a181c30485f10056032200ec00300020fec1b983b7003a00b4324865b0c9a047c11d8183009a12ac39b852f0d7e075c2c6402d80060edc1b9865b0c9a08ec0c181e3009a12ac2368092803b027400082330b6a0074006822b0482175c0f4401d81a20a8200bc0030cb6060c0d540018002017c00086710c92005c016807501b20d84331835f0cba08f42b5802f07ca01943c9801d0a8500be001846b08ce0ea446484290472199c41f870b06d6020c29b83370ebe127c25187c8803b199c1278714802f006c326807501b20d8421c806701de119c21a835f00910006000813d0ce2138c00e85b5002d0076017865b003a13f4001869b026203cc03e82a507e616d4054856b0b1a134c26c84e10236002404785870063199c354821f0259007609e80030c9a00840218050802f000c108826f00de022c025401384de026c0fc801d0b9d002638a80a500810006001800906be000412a84e30ce2192432e801b07e60ec41c186770f320db41b584d909c20b5c2d086810bde004c41080af022e0242000c00306be00241bf84e30ce2192432e865b07e60ec4016858b0ad6059c00085b5101619dc26c84e10a660db42e0832b0c3a1fcc319863f0c1e204c18684ff094a12b405c80708023150429c80888013198c0048671110e018401485b50112024c077802306ea03aa004c003020e192432d864d009a)) (q (ReplayFast.packedGroup 4 0x4c0718001011a0164078805b00e6155407a40058026003400c8033001200040178099000e027c008821f045600141ac8054801b034c00940038012015c00980e30002006c0d081f70492000c091803b006602fc3338285005600dc1354003851e004a000c0570012005c32d823b011a01ec00180010c9a00a410980430cba00c40d5828f054a003c019802f09f6199c006805080030024001801700f60074019804b0002199a00ec009009e016404680f101ca080c04b80210e52147c076831b036e0112001c057002e01ec32d80d311ce197415380350005005e02b80090026196c11d801d0c9a007c1098043002e1974007803103d60d8402082a5064e03ec01e401f8012008a00ec0090026009a00ac009009a23240c88069002a0d0c1994013802619c2000c001003d000e00e80470005002e01f800a80330064286405d8332002a02bc0010cc1014e00080d680a30064154404d827e002a025c001053101262d08002808b22440054043819e000a020c3c7001500f6128800280770ac400e40398d1e002a01bc165000500d634d80028067227c00e40318d22000a017c6a9001500b61fa801c8057026c00540218042002a014c1830005009e005803f004e08940328542804f002c0018361078e05d4230819104a1008e00581e30252) (q (ReplayFast.packedGroup 1 0x241b0804100ba002c19380650072082428e40038012008c000c0570002006c001865d000a01240038123005a03740d380250d11001e00480050006) (ReplayFast.packedGroup 0 0x50006000403d8052800b00040268015007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486715 : (runProg 6 (evenMask 217) (s2486715,get4 s2486715 0) p2486715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h58 h60 h64 h74 h82 h94 h100 h116 h120 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486715 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z1171 71),Z2349,Z3550⟩,⟨Z496,(R (R Z1472 u30 30) u157 157),(R u121 Z2525 121),Z496⟩,⟨(R u71 Z742 71),(R u100 Z1749 100),Z2806,(R u71 Z742 71)⟩,⟨Z924,Z2119,(R u121 Z3143 121),Z924⟩⟩,⟨⟨(R u100 Z187 100),(R u120 Z1212 120),Z2375,Z3701⟩,⟨Z538,(R u94 (R Z1551 u90 90) 94),Z2604,Z538⟩,⟨Z772,(R u100 Z1866 100),(R (R u120 Z2909 120) u128 128),Z772⟩,⟨Z970,(R Z2219 u123 123),(R u64 Z3221 64),Z970⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 (R u26 Z1245 26) 57),Z2420,Z3854⟩,⟨Z602,Z1571,(R (R (R Z2673 u36 36) u56 56) u60 60),Z602⟩,⟨Z798,(R u101 Z1932 101),(R u121 Z2939 121),Z798⟩,⟨Z1028,(R u100 Z2260 100),Z3318,Z1028⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z1365 u28 28) u155 155),(R Z2482 u128 128),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u94 Z686 94),Z1598,Z2773,(R u94 Z686 94)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u120 (R u100 Z2054 100) 120),(R u57 Z3015 57),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u101 Z2317 101),Z3384,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1177,Z2359,Z3635⟩,⟨Z503,(R u94 Z1529 94),Z2541,Z503⟩,⟨(R u71 Z749 71),(R (R Z1763 u66 66) u97 97),(R u120 Z2834 120),(R u71 Z749 71)⟩,⟨(R Z943 u3 3),(R (R (R Z2143 u10 10) u58 58) u170 170),Z3158,(R Z943 u3 3)⟩⟩,⟨⟨Z267,Z1220,Z2382,Z3752⟩,⟨Z546,Z1555,(R Z2617 u179 179),Z546⟩,⟨Z777,(R (R u100 Z1870 100) u116 116),(R u57 Z2920 57),Z777⟩,⟨Z989,Z2223,Z3257,Z989⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1274 121),(R Z2429 u103 103),(R (R Z3957 u60 60) u124 124)⟩,⟨(R Z625 u5 5),Z1582,(R u37 Z2719 37),(R Z625 u5 5)⟩,⟨Z802,(R u101 Z1937 101),(R u121 Z2943 121),Z802⟩,⟨Z1041,(R Z2272 u124 124),Z3324,Z1041⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z1392 u123 123),(R Z2486 u128 128),Z4146⟩,⟨(R u94 Z698 94),(R u64 Z1616 64),(R u120 Z2783 120),(R u94 Z698 94)⟩,⟨(R u65 Z856 65),Z2064,(R u57 Z3111 57),(R u65 Z856 65)⟩,⟨(R u7 Z1137 7),Z2333,Z3390,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨Z153,Z1187,Z2367,Z3645⟩,⟨(R Z519 u3 3),(R u94 Z1540 94),(R (R (R Z2565 u18 18) u58 58) u178 178),(R Z519 u3 3)⟩,⟨Z759,(R u100 Z1799 100),Z2843,Z759⟩,⟨Z952,Z2170,(R u94 Z3194 94),Z952⟩⟩,⟨⟨Z288,Z1225,(R Z2404 u39 39),Z3769⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1560,Z2639,(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z787,(R u101 Z1901 101),(R u57 Z2924 57),Z787⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2236,(R (R Z3262 u123 123) u128 128),(R (R (R Z996 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1280 121),(R Z2434 u103 103),Z4009⟩,⟨(R Z646 u69 69),Z1586,Z2748,(R Z646 u69 69)⟩,⟨Z807,(R u101 Z1941 101),(R u121 Z2978 121),Z807⟩,⟨(R Z1074 u69 69),(R u37 Z2285 37),Z3352,(R Z1074 u69 69)⟩⟩,⟨⟨(R u74 Z470 74),Z1428,(R u57 Z2493 57),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u7 Z719 7),(R u94 Z1643 94),(R u120 Z2791 120),(R u7 Z719 7)⟩,⟨(R u82 Z903 82),(R Z2086 u33 33),(R u57 Z3118 57),(R u82 Z903 82)⟩,⟨(R u7 Z1148 7),Z2340,Z3441,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z1199,Z2371,Z3665⟩,⟨Z526,(R u94 (R Z1547 u90 90) 94),(R u82 Z2586 82),Z526⟩,⟨Z768,(R u100 Z1849 100),(R u120 Z2888 120),Z768⟩,⟨Z961,(R Z2194 u171 171),(R Z3205 u128 128),Z961⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1229,Z2412,Z3816⟩,⟨(R u74 Z584 74),Z1565,(R (R Z2645 u116 116) u123 123),(R u74 Z584 74)⟩,⟨Z794,(R u37 Z1911 37),(R u121 Z2931 121),Z794⟩,⟨(R u82 Z1008 82),Z2253,(R u64 Z3274 64),(R u82 Z1008 82)⟩⟩,⟨⟨(R u71 Z370 71),Z1360,(R u64 Z2447 64),Z4045⟩,⟨Z654,Z1592,Z2762,Z654⟩,⟨(R u1 Z827 1),(R u120 (R u100 Z2049 100) 120),(R u57 Z3011 57),(R u1 Z827 1)⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R u101 Z2310 101),Z3373,(R (R (R Z1097 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R Z1446 u90 90) u124 124),(R Z2511 u33 33),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨(R u71 Z733 71),Z1729,(R u120 Z2795 120),(R u71 Z733 71)⟩,⟨Z917,(R u121 Z2102 121),(R u121 Z3136 121),Z917⟩,⟨(R u71 Z1161 71),Z2344,Z3469,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1172 71),Z2353,Z3610⟩,⟨Z497,(R u94 Z1476 94),(R u121 Z2529 121),Z497⟩,⟨(R u71 Z745 71),(R u100 Z1750 100),(R (R Z2829 u39 39) u56 56),(R u71 Z745 71)⟩,⟨Z926,(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 Z3144 121),Z926⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1213,Z2377,Z3703⟩,⟨(R Z540 u67 67),(R u94 (R Z1552 u90 90) 94),Z2610,(R Z540 u67 67)⟩,⟨Z774,(R (R u100 Z1867 100) u116 116),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z774⟩,⟨Z976,(R Z2220 u123 123),(R Z3237 u191 191),Z976⟩⟩,⟨⟨Z334,(R u57 Z1248 57),Z2421,Z3866⟩,⟨Z605,Z1579,Z2700,Z605⟩,⟨Z799,(R u101 Z1933 101),(R u121 Z2940 121),Z799⟩,⟨Z1032,Z2262,Z3319,Z1032⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R Z1389 u123 123),Z2483,(R (R Z4137 u60 60) u124 124)⟩,⟨(R u94 (R u74 Z690 74) 94),Z1600,(R Z2777 u56 56),(R u94 (R u74 Z690 74) 94)⟩,⟨(R u82 (R u65 Z845 65) 82),(R u100 Z2055 100),Z3105,(R u82 (R u65 Z845 65) 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2325,Z3385,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,Z2361,Z3637⟩,⟨Z509,(R u94 Z1530 94),Z2544,Z509⟩,⟨(R u71 Z751 71),Z1765,(R u120 Z2837 120),(R u71 Z751 71)⟩,⟨Z945,(R u74 Z2158 74),(R u64 Z3161 64),Z945⟩⟩,⟨⟨(R Z269 u5 5),(R u120 Z1221 120),Z2385,Z3754⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1557,(R Z2618 u179 179),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,⟨Z778,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2921 57),Z778⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2224,(R (R Z3258 u123 123) u128 128),(R (R (R Z991 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1276 121),(R Z2430 u103 103),(R (R Z3977 u60 60) u124 124)⟩,⟨Z629,Z1583,(R Z2722 u181 181),Z629⟩,⟨Z803,(R u101 Z1938 101),(R u121 Z2944 121),Z803⟩,⟨(R Z1046 u5 5),Z2276,Z3327,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z424 65),(R Z1393 u123 123),(R Z2487 u128 128),(R (R Z4150 u60 60) u124 124)⟩,⟨Z705,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2784,Z705⟩,⟨(R u82 Z891 82),(R u57 Z2067 57),(R u57 Z3112 57),(R u82 Z891 82)⟩,⟨(R u7 Z1139 7),Z2335,Z3424,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨Z155,Z1193,Z2368,Z3651⟩,⟨Z522,(R u94 Z1541 94),(R (R (R Z2566 u18 18) u58 58) u178 178),Z522⟩,⟨Z761,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2847,Z761⟩,⟨Z954,Z2183,Z3201,Z954⟩⟩,⟨⟨Z289,(R u120 Z1226 120),(R Z2406 u39 39),Z3793⟩,⟨(R u74 Z573 74),Z1562,(R (R Z2641 u116 116) u123 123),(R u74 Z573 74)⟩,⟨Z788,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2926 57),Z788⟩,⟨Z1001,(R (R Z2248 u36 36) u60 60),(R Z3263 u123 123),Z1001⟩⟩,⟨⟨(R u71 Z367 71),(R Z1282 u90 90),Z2435,(R (R Z4014 u60 60) u124 124)⟩,⟨(R Z647 u69 69),Z1588,Z2753,(R Z647 u69 69)⟩,⟨Z810,Z1957,(R u121 Z2980 121),Z810⟩,⟨Z1076,(R Z2299 u173 173),Z3353,Z1076⟩⟩,⟨⟨(R u74 Z473 74),Z1437,(R u57 Z2497 57),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u7 Z722 7),(R u94 Z1646 94),(R u120 Z2792 120),(R u7 Z722 7)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u121 Z2093 121),(R u57 Z3123 57),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R u7 Z1149 7),Z2341,Z3443,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨Z184,(R Z1205 u56 56),Z2372,Z3666⟩,⟨Z529,(R u94 (R Z1548 u90 90) 94),(R Z2588 u116 116),Z529⟩,⟨Z769,(R u100 Z1855 100),(R u120 Z2889 120),Z769⟩,⟨(R Z964 u67 67),(R Z2195 u171 171),Z3211,(R Z964 u67 67)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 (R u26 Z1239 26) 57),Z2414,Z3820⟩,⟨Z589,Z1566,(R Z2646 u123 123),Z589⟩,⟨Z795,(R u37 Z1912 37),(R u121 Z2932 121),Z795⟩,⟨(R Z1021 u116 116),(R u100 Z2254 100),(R u64 Z3280 64),(R Z1021 u116 116)⟩⟩,⟨⟨Z386,Z1361,(R u64 Z2451 64),(R (R Z4047 u60 60) u124 124)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1594,Z2770,(R (R (R Z675 u10 10) u30 30) u142 142)⟩,⟨(R u1 Z830 1),(R u120 Z2051 120),(R u57 Z3012 57),(R u1 Z830 1)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R u101 Z2311 101),Z3375,(R (R (R Z1098 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1462,(R u121 Z2516 121),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,⟨(R u71 Z736 71),Z1732,Z2796,(R u71 Z736 71)⟩,⟨Z919,(R u121 Z2106 121),(R u121 Z3137 121),Z919⟩,⟨(R u71 Z1163 71),Z2345,Z3501,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1174 71),Z2356,Z3613⟩,⟨Z499,Z1499,(R u121 Z2532 121),Z499⟩,⟨(R u71 Z746 71),(R u100 Z1752 100),(R (R Z2830 u39 39) u56 56),(R u71 Z746 71)⟩,⟨Z932,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z3149 121),Z932⟩⟩,⟨⟨Z261,(R u120 Z1215 120),Z2379,Z3732⟩,⟨(R Z541 u67 67),Z1553,(R Z2615 u179 179),(R Z541 u67 67)⟩,⟨Z775,(R (R u100 Z1868 100) u116 116),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z775⟩,⟨Z977,(R Z2221 u123 123),Z3251,Z977⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1251 57),Z2424,Z3868⟩,⟨Z609,Z1580,(R u37 Z2710 37),Z609⟩,⟨Z800,(R u101 Z1934 101),(R u121 Z2941 121),Z800⟩,⟨Z1034,(R u100 Z2264 100),Z3321,Z1034⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z1390 u123 123),(R Z2484 u128 128),Z4142⟩,⟨(R u94 Z694 94),Z1606,(R u120 Z2780 120),(R u94 Z694 94)⟩,⟨(R u65 Z849 65),(R u120 (R u100 Z2056 100) 120),(R u57 Z3106 57),(R u65 Z849 65)⟩,⟨Z1129,Z2329,Z3386,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1183,Z2365,Z3642⟩,⟨Z512,(R u94 Z1535 94),Z2553,Z512⟩,⟨Z754,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u120 Z2839 120),Z754⟩,⟨Z947,(R u74 Z2161 74),(R (R (R Z3183 u30 30) u58 58) u190 190),Z947⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1223 120),Z2388,Z3756⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1558,(R Z2620 u179 179),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z780,(R u101 Z1891 101),(R u57 Z2922 57),Z780⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2227,(R (R Z3259 u123 123) u128 128),(R (R (R Z992 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z363 71),(R u121 Z1277 121),(R Z2432 u103 103),(R (R Z3996 u60 60) u124 124)⟩,⟨Z635,Z1584,(R u101 Z2729 101),Z635⟩,⟨Z804,(R u101 Z1939 101),(R (R u121 Z2945 121) u123 123),Z804⟩,⟨(R Z1070 u69 69),(R u37 Z2278 37),Z3328,(R Z1070 u69 69)⟩⟩,⟨⟨(R u65 Z427 65),Z1425,Z2488,(R (R Z4155 u60 60) u124 124)⟩,⟨(R u7 Z707 7),(R u94 Z1633 94),Z2788,(R u7 Z707 7)⟩,⟨(R u82 Z894 82),(R u57 Z2070 57),(R u57 Z3116 57),(R u82 Z894 82)⟩,⟨(R u7 Z1141 7),Z2336,Z3427,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨Z158,Z1194,Z2369,Z3661⟩,⟨Z523,(R u94 Z1542 94),(R (R (R Z2567 u18 18) u58 58) u178 178),Z523⟩,⟨Z764,(R u100 Z1845 100),Z2850,Z764⟩,⟨Z956,(R Z2191 u171 171),(R u94 Z3202 94),Z956⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u120 Z1227 120),Z2409,Z3794⟩,⟨(R u74 Z574 74),Z1563,(R (R Z2642 u116 116) u123 123),(R u74 Z574 74)⟩,⟨Z790,Z1905,(R u57 Z2928 57),Z790⟩,⟨Z1004,Z2250,(R u64 Z3267 64),Z1004⟩⟩,⟨⟨(R u71 Z368 71),Z1341,Z2439,Z4034⟩,⟨(R Z650 u69 69),Z1589,Z2758,(R Z650 u69 69)⟩,⟨Z811,Z2011,(R (R Z2998 u90 90) u124 124),Z811⟩,⟨Z1080,(R u101 Z2304 101),Z3359,Z1080⟩⟩,⟨⟨(R u74 Z479 74),(R (R Z1443 u90 90) u124 124),(R u57 Z2499 57),(R u74 Z479 74)⟩,⟨(R u7 Z723 7),(R Z1657 u128 128),(R u120 Z2793 120),(R u7 Z723 7)⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u121 Z2096 121),(R u57 Z3124 57),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨(R Z1151 u151 151),Z2342,Z3446,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z1206 u56 56),Z2373,Z3668⟩,⟨Z531,(R u94 (R Z1549 u90 90) 94),Z2594,Z531⟩,⟨Z770,(R u100 Z1859 100),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z770⟩,⟨(R Z966 u67 67),Z2214,(R u64 Z3215 64),(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 (R u26 Z1242 26) 57),Z2415,Z3823⟩,⟨Z597,Z1568,Z2651,Z597⟩,⟨Z796,(R u37 Z1914 37),(R u121 Z2933 121),Z796⟩,⟨Z1023,Z2256,(R u64 (R (R Z3285 u56 56) u60 60) 64),Z1023⟩⟩,⟨⟨Z387,(R (R Z1363 u28 28) u155 155),(R Z2457 u176 176),(R (R Z4062 u60 60) u124 124)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1595,Z2771,(R (R (R Z678 u10 10) u30 30) u142 142)⟩,⟨(R (R Z833 u18 18) u145 145),Z2052,(R u57 Z3013 57),(R (R Z833 u18 18) u145 145)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R u101 Z2313 101),Z3378,(R (R (R Z1102 u18 18) u30 30) u150 150)⟩⟩,⟨⟨Z493,(R (R Z1469 u30 30) u157 157),(R u121 Z2519 121),Z493⟩,⟨(R u71 Z739 71),(R (R Z1734 u33 33) u36 36),Z2799,(R u71 Z739 71)⟩,⟨Z921,(R u121 Z2109 121),(R u121 Z3138 121),Z921⟩,⟨(R u71 Z1165 71),Z2346,Z3524,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u71 Z1175 71),Z2358,Z3632⟩,⟨Z500,(R u94 Z1528 94),(R Z2537 u97 97),Z500⟩,⟨(R u71 Z748 71),Z1755,(R u120 Z2833 120),(R u71 Z748 71)⟩,⟨Z935,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z3150 121),Z935⟩⟩,⟨⟨Z264,(R u120 Z1217 120),Z2380,Z3746⟩,⟨(R Z545 u67 67),Z1554,(R Z2616 u179 179),(R Z545 u67 67)⟩,⟨Z776,(R (R u100 Z1869 100) u116 116),(R u57 Z2919 57),Z776⟩,⟨Z980,(R Z2222 u123 123),Z3252,Z980⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z1253 57),Z2427,Z3888⟩,⟨(R Z621 u5 5),Z1581,(R u37 Z2716 37),(R Z621 u5 5)⟩,⟨Z801,(R u101 Z1936 101),(R u121 Z2942 121),Z801⟩,⟨Z1038,(R u100 Z2267 100),Z3322,Z1038⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z1391 u123 123),(R Z2485 u128 128),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u94 (R u74 Z697 74) 94),(R u64 Z1615 64),(R u120 Z2781 120),(R u94 (R u74 Z697 74) 94)⟩,⟨(R u65 Z851 65),(R u120 Z2057 120),(R u57 Z3110 57),(R u65 Z851 65)⟩,⟨(R u7 Z1132 7),Z2330,Z3388,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨Z141,Z1184,Z2366,Z3644⟩,⟨(R Z515 u3 3),(R u94 Z1536 94),(R (R (R Z2563 u18 18) u58 58) u178 178),(R Z515 u3 3)⟩,⟨Z758,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u120 Z2841 120),Z758⟩,⟨Z948,Z2164,(R u94 Z3193 94),Z948⟩⟩,⟨⟨Z287,(R u120 Z1224 120),Z2392,Z3767⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1559,Z2632,(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨Z782,(R u101 Z1892 101),(R u57 Z2923 57),Z782⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2230,(R (R Z3260 u123 123) u128 128),(R (R (R Z994 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1279 121),(R Z2433 u103 103),Z3997⟩,⟨Z638,Z1585,(R u101 Z2742 101),Z638⟩,⟨Z805,(R u101 Z1940 101),(R u121 Z2977 121),Z805⟩,⟨(R Z1072 u69 69),(R u37 Z2281 37),Z3351,(R Z1072 u69 69)⟩⟩,⟨⟨(R u74 Z467 74),Z1426,(R u57 Z2490 57),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u7 Z716 7),(R u94 Z1634 94),(R u120 Z2790 120),(R u7 Z716 7)⟩,⟨(R u82 Z897 82),(R u57 Z2074 57),(R u57 Z3117 57),(R u82 Z897 82)⟩,⟨(R u7 Z1146 7),Z2339,Z3430,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z1196,Z2370,Z3663⟩,⟨Z525,(R u94 Z1546 94),Z2573,Z525⟩,⟨Z765,(R u100 Z1848 100),(R Z2858 u103 103),Z765⟩,⟨Z958,(R Z2193 u171 171),(R u94 Z3204 94),Z958⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u120 Z1228 120),Z2411,Z3795⟩,⟨(R u74 Z583 74),Z1564,(R (R Z2644 u116 116) u123 123),(R u74 Z583 74)⟩,⟨Z791,(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z791⟩,⟨(R u82 Z1007 82),(R u100 Z2251 100),(R u64 Z3268 64),(R u82 Z1007 82)⟩⟩,⟨⟨(R u71 Z369 71),Z1358,(R u64 Z2445 64),Z4042⟩,⟨Z652,Z1590,Z2760,Z652⟩,⟨(R u1 Z823 1),(R u100 Z2048 100),(R u57 Z3010 57),(R u1 Z823 1)⟩,⟨Z1092,(R u101 Z2307 101),Z3372,Z1092⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R Z1444 u90 90) u124 124),(R u57 Z2503 57),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨(R u7 Z725 7),Z1712,(R u120 Z2794 120),(R u7 Z725 7)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u121 Z2100 121),(R u121 Z3132 121),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R u71 Z1158 71),Z2343,Z3449,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z1209,Z2374,Z3670⟩,⟨Z535,(R u94 Z1550 94),Z2597,Z535⟩,⟨Z771,(R (R u100 Z1865 100) u116 116),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z771⟩,⟨(R Z969 u67 67),(R Z2217 u123 123),(R u64 Z3220 64),(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 (R u26 Z1244 26) 57),Z2418,Z3824⟩,⟨Z599,Z1569,(R (R (R Z2668 u36 36) u56 56) u60 60),Z599⟩,⟨Z797,(R u37 Z1915 37),(R u121 Z2934 121),Z797⟩,⟨Z1025,(R u100 Z2258 100),(R u64 (R (R Z3289 u56 56) u60 60) 64),Z1025⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1364 u28 28) u155 155),Z2465,Z4071⟩,⟨(R u94 Z681 94),Z1597,Z2772,(R u94 Z681 94)⟩,⟨(R u82 (R u65 Z840 65) 82),(R u120 Z2053 120),(R u57 Z3014 57),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u82 Z1103 82),(R u101 Z2316 101),Z3382,(R u82 Z1103 82)⟩⟩,⟨⟨Z494,(R (R Z1470 u30 30) u157 157),(R u121 Z2523 121),Z494⟩,⟨(R u71 Z740 71),(R (R Z1735 u33 33) u36 36),Z2804,(R u71 Z740 71)⟩,⟨Z922,Z2117,(R u121 Z3142 121),Z922⟩,⟨(R u71 Z1167 71),Z2348,Z3545,(R u71 Z1167 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486715 ok2486715)
