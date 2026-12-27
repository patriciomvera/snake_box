import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (lf 1053937981860438178) (lf 6107603027) (lf 9445818464106941382832)) (node (node (lf 927837191354318982) (lf 102265050841116) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388627) (lf 14967070931) (lf 141304358969585)) (node (node (lf 7896026205551422750854) (lf 12885549120) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 140200686117051) (lf 1876069) (lf 3359011)) (node (node (lf 87046201075363972919820304) (lf 16644751446) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12101532530700077023300) (lf 62129722712109) (lf 3342673))) (node (node (node (lf 4630585349) (lf 10470088732) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 1531274456545771540) (lf 17114800375)) (node (node (lf 1204243) (lf 105564659515436) (lf 1204243) (lf 1204243)) (lf 1499289) (lf 105181121517887267174711324) (lf 9482770506747171569856)) (node (node (lf 120409073885339) (lf 14362894422) (lf 120409073885339) (lf 120409073885339)) (lf 12953460897) (lf 1044961022799544484) (lf 3391797)) (node (node (lf 87650737709102135901454371) (lf 139653412798566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1679555) (lf 139104396091597) (lf 3277149))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (lf 62125695688749) (lf 1540282755446259734) (lf 8523849851)) (node (node (lf 46731190542357) (lf 105565330604086) (lf 46731190542357) (lf 46731190542357)) (lf 532539) (lf 122610245099679) (lf 3514795)) (node (node (lf 4228128799) (lf 125357748158536) (lf 4228128799) (lf 4228128799)) (lf 55530236715013) (lf 57731273498697) (lf 3326269)) (node (lf 11611185285) (lf 15906480325) (lf 69826572574767) (lf 3424613))) (node (node (node (lf 95118293082253) (lf 10201096216) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 136903762043081) (lf 69826438225983)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 35738356211759) (lf 141302345490641) (lf 3473683)) (node (node (lf 12819095703) (lf 16912449615) (lf 12819095703) (lf 12819095703)) (lf 7822338331541218279556) (lf 15638241481) (lf 3293511)) (node (lf 1450151) (lf 53331750363153) (lf 1974385) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 102157552558725185994768402) (lf 1007667)) (node (node (lf 3288473609) (lf 10469629980) (lf 3288473609) (lf 3288473609)) (lf 303125) (lf 68725987057755) (lf 141304358772929)) (node (node (lf 1261021641035644936) (lf 123158187999296) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 140200551866543) (lf 55531981545509) (lf 3227943)) (node (node (lf 88521223381137) (lf 126458870415456) (lf 88521223381137) (lf 88521223381137)) (lf 12101532530700077006856) (lf 62129722662957) (lf 3391829))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 119311307530437) (lf 17114783975)) (node (node (lf 10403094675) (lf 11543371820) (lf 10403094675) (lf 10403094675)) (lf 2039961) (lf 69825498701911) (lf 3162371)) (node (node (lf 981871590655615122) (lf 16107044931) (lf 981871590655615122) (lf 981871590655615122)) (lf 565315) (lf 13208364209916567371846) (lf 3522869)) (node (node (lf 11476983971) (lf 16913465468) (lf 11476983971) (lf 11476983971)) (lf 1794243) (lf 139104127590573) (lf 3277151))) (node (node (node (lf 13745036271621) (lf 16107233392) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446929) (lf 9076798002144061571270) (lf 8523833435)) (node (node (lf 5704425477) (lf 12214460470) (lf 5704425477) (lf 5704425477)) (lf 532525) (lf 9371954918371161129118) (lf 3211529)) (node (node (lf 6375596059) (lf 139651399532616) (lf 6375596059) (lf 6375596059)) (lf 97926090784102505085681668) (lf 132506789404901) (lf 3375425)) (node (lf 1026915284114751620) (lf 1695823) (lf 132507192090855) (lf 3359079))) (node (node (node (lf 918820095555379332) (lf 13892780056) (lf 918820095555379332) (lf 918820095555379332)) (lf 16174686353) (lf 123709622493337) (lf 1720444884026638398)) (node (node (lf 30238650343447) (lf 116560715481146) (lf 30238650343447) (lf 30238650343447)) (lf 69823350956063) (lf 1859683) (lf 3408153)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 16712016073) (lf 3424585)) (node (lf 1044931881714614408) (lf 123709085556937) (lf 62129856913457) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 792728653582860428) (lf 14698602707) (lf 1666398938913718322)) (node (node (lf 5436219409) (lf 125354795368476) (lf 5436219409) (lf 5436219409)) (lf 1396149973036711974) (lf 68725987057749) (lf 141304224686305)) (node (node (lf 7969714099905612644488) (lf 16644571200) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9371810785588483047582) (lf 59930162274341) (lf 3244331)) (node (node (lf 123705863938193) (lf 139653010145376) (lf 123705863938193) (lf 123705863938193)) (lf 8560262142083443769540) (lf 68726792429645) (lf 3539285))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 13221666949) (lf 13221666949)) (lf 11745452199) (lf 972894631594852500) (lf 16577781943)) (node (node (lf 12013723795) (lf 123156845821996) (lf 12013723795) (lf 12013723795)) (lf 8254906427) (lf 69825364418591) (lf 3252619)) (node (node (lf 88521223397517) (lf 16912449603) (lf 88521223397517) (lf 88521223397517)) (lf 1614019) (lf 9076870068535266394310) (lf 3473719)) (node (lf 1351717) (lf 1679437) (lf 8855504637150434525356) (lf 3408225))) (node (node (node (lf 9731907717) (lf 16912539772) (lf 9731907717) (lf 9731907717)) (lf 106114751783085) (lf 9076798002144061472918) (lf 1711436586065690716)) (node (node (lf 86321931657349) (lf 123157516910646) (lf 86321931657349) (lf 86321931657349)) (lf 8389140525) (lf 53332690051105) (lf 3162383)) (node (node (lf 86441664369572614550798358) (lf 15033172047) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 112713432342661) (lf 136905372803303) (lf 3506497)) (node (lf 10847144907794593103878) (lf 909391) (lf 132507192058031) (lf 3506535))) (node (node (node (lf 647185) (lf 125354526933016) (lf 647185) (lf 647185)) (lf 417827) (lf 136904298930377) (lf 1153061708850118846)) (node (node (lf 47832447049751) (lf 126456320278586) (lf 47832447049751) (lf 47832447049751)) (lf 69823216705567) (lf 7181492323) (lf 3522841)) (node (node (lf 53330676293663) (lf 131955623329876) (lf 53330676293663) (lf 53330676293663)) (lf 98531217821735768159698950) (lf 15906726115) (lf 3195211)) (node (lf 10994520702001000833058) (lf 123709085524113) (lf 13577312605488510992464) (lf 3391859)))) (node (node (node (node (lf 873787397950718084) (lf 3539327) (lf 873787397950718084) (lf 873787397950718084)) (lf 1062946280693858444) (lf 1744981) (lf 1859795)) (node (node (lf 14026940553) (lf 138548935098396) (lf 14026940553) (lf 14026940553)) (lf 9076653868811560468630) (lf 68725987057693) (lf 141303956250817)) (node (node (lf 102815008792731) (lf 1695811) (lf 102815008792731) (lf 102815008792731)) (lf 1441187619047604256) (lf 13134568224772871192612) (lf 3211569)) (node (node (lf 2617548835) (lf 138553766936676) (lf 2617548835) (lf 2617548835)) (lf 8560262142083443769480) (lf 130307900350637) (lf 3473751))) (node (node (node (lf 188423) (lf 1695879) (lf 188423) (lf 188423)) (lf 16040452263) (lf 47834326425623) (lf 16712130777)) (node (node (lf 46730922074131) (lf 16644407340) (lf 46730922074131) (lf 46730922074131)) (lf 104466155454634) (lf 140202833862875) (lf 3326211)) (node (node (lf 87971467575436) (lf 13893173320) (lf 87971467575436) (lf 87971467575436)) (lf 1613893) (lf 9076870068535266164902) (lf 3522875)) (node (lf 6778298373) (lf 7315628109) (lf 62129856929895) (lf 3514795))) (node (node (node (lf 13490135177) (lf 94568200896536) (lf 13490135177) (lf 13490135177)) (lf 12953460909) (lf 136903762043093) (lf 2072812)) (node (node (lf 702645114753925252) (lf 16644489270) (lf 702645114753925252) (lf 702645114753925252)) (lf 11658900736126495326236) (lf 1585320401457348640) (lf 3293455)) (node (node (lf 14966595743) (lf 16107044943) (lf 14966595743) (lf 14966595743)) (lf 125908377247941) (lf 136905372803301) (lf 3195205)) (node (lf 15503581351) (lf 1958095) (lf 8855513644349823500462) (lf 3391851))) (node (node (node (lf 1302663) (lf 138548666662936) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 9150593986187708924056) (lf 141304359002361)) (node (node (lf 118209782145171) (lf 139650460008506) (lf 118209782145171) (lf 118209782145171)) (lf 96114251527134608856825886) (lf 15772475619) (lf 3326235)) (node (node (lf 35736342700049) (lf 123159664394326) (lf 35736342700049) (lf 35736342700049)) (lf 8486466157489704943750) (lf 1071986469458690218) (lf 3391821)) (node (lf 129205167038635) (lf 8265082710607389065360) (lf 13577312604388730732592) (lf 3449251))))) (node (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (lf 1417261) (lf 5704933395) (lf 9445818463007429755056)) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 14967070875) (lf 141304358969569)) (node (node (lf 1253401) (lf 13893107776) (lf 1253401) (lf 1253401)) (lf 105015911309487) (lf 57731139264581) (lf 3178789)) (node (node (lf 88521357631641) (lf 138552827412566) (lf 88521357631641) (lf 88521357631641)) (lf 12101424440460528091144) (lf 68726792478821) (lf 3227987))) (node (node (node (lf 1409392645) (lf 11543085063) (lf 1409392645) (lf 1409392645)) (lf 4228243499) (lf 1531270608053633044) (lf 16712130791)) (node (node (lf 5570224147) (lf 11543273516) (lf 5570224147) (lf 5570224147)) (lf 2039991) (lf 1826911) (lf 9482770506746634698944)) (node (node (lf 102815008776339) (lf 15033172035) (lf 102815008776339) (lf 102815008776339)) (lf 17248559265) (lf 1062975421309026468) (lf 3424565)) (node (node (lf 11476967587) (lf 16644964464) (lf 11476967587) (lf 11476967587)) (lf 1794253) (lf 139104396091565) (lf 3342685))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 122610110882003) (lf 8389615723)) (node (node (lf 1677893637) (lf 12214362166) (lf 1677893637) (lf 1677893637)) (lf 483373) (lf 140202699612319) (lf 3547567)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (lf 55531042086981) (lf 62129454243913) (lf 3277119)) (node (lf 15369347237) (lf 13758931085) (lf 69826438324327) (lf 3457381))) (node (node (node (lf 112711552868493) (lf 13087473688) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 119311441666201) (lf 1720444884832075870)) (node (node (lf 17044108140563) (lf 13087752250) (lf 17044108140563) (lf 17044108140563)) (lf 35738356211743) (lf 141302345490593) (lf 3211543)) (node (node (lf 14966579351) (lf 16913129596) (lf 14966579351) (lf 14966579351)) (lf 8412634141899923931268) (lf 136905372803273) (lf 3342663)) (node (lf 1368201) (lf 62128917192721) (lf 62129856946257) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 97318390292621) (lf 14430150867) (lf 811091)) (node (node (lf 5435957257) (lf 116558702215196) (lf 5435957257) (lf 5435957257)) (lf 169328146415636) (lf 53332555816989) (lf 141304224751857)) (node (node (lf 1261025489527685128) (lf 125357211287616) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200551866527) (lf 59930430971973) (lf 3309863)) (node (node (lf 106113677893785) (lf 131956428636256) (lf 106113677893785) (lf 106113677893785)) (lf 128107668906183) (lf 68727060930637) (lf 3424597))) (node (node (node (lf 10000375941) (lf 12482723847) (lf 10000375941) (lf 10000375941)) (lf 91277957943850287122169894) (lf 117112149942421) (lf 17114783959)) (node (node (lf 12013707411) (lf 13892943916) (lf 12013707411) (lf 12013707411)) (lf 136352328237208) (lf 53332690001951) (lf 3187075)) (node (node (lf 981886983952621714) (lf 16107724912) (lf 981886983952621714) (lf 981886983952621714)) (lf 581699) (lf 13208364209916567371814) (lf 3359031)) (node (node (lf 15235080355) (lf 17047683198) (lf 15235080355) (lf 15235080355)) (lf 1925315) (lf 130307497500845) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 2031623) (lf 40133852209157) (lf 40133852209157)) (lf 11215908654132681342992) (lf 8191327264458147414166) (lf 8523833403)) (node (node (lf 86321931657363) (lf 13893025846) (lf 86321931657363) (lf 86321931657363)) (lf 532509) (lf 9371954918370892693662) (lf 3326217)) (node (node (lf 4228112407) (lf 14227767375) (lf 4228112407) (lf 4228112407)) (lf 97926681079912863791333380) (lf 136904835916005) (lf 3408193)) (node (lf 1368103) (lf 663631) (lf 140203907735787) (lf 3408231))) (node (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 136903762026697) (lf 141304358887647)) (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 34638576148511) (lf 6913040483) (lf 3424537)) (node (node (lf 18144022470681) (lf 123159530176596) (lf 18144022470681) (lf 18144022470681)) (lf 56630687899719) (lf 7449976939) (lf 3457353)) (node (lf 1400875) (lf 132506252353741) (lf 62129856716849) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 1062946280693907620) (lf 14430134419) (lf 2023651)) (node (node (lf 9731940489) (lf 126454307012636) (lf 9731940489) (lf 9731940489)) (lf 1396149973036711958) (lf 53332555767837) (lf 141304224686273)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 1581121) (lf 13134568226422340206660) (lf 3309867)) (node (node (lf 123708011454621) (lf 126459138850916) (lf 123708011454621) (lf 123708011454621)) (lf 7969930299079227113608) (lf 139104396091627) (lf 3359063))) (node (node (node (lf 13221798021) (lf 1597575) (lf 13221798021) (lf 13221798021)) (lf 12819226795) (lf 117112082825364) (lf 141303956299993)) (node (node (lf 7748434236364146507923) (lf 125355869110316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 94905178124557991190806554) (lf 105784551419033653416149022) (lf 3260675)) (node (node (lf 88521223348365) (lf 16913031292) (lf 88521223348365) (lf 88521223348365)) (lf 1630403) (lf 9076870068535266394278) (lf 3506487)) (node (lf 3020202019) (lf 5436448837) (lf 9298240007368015970476) (lf 3440993))) (node (node (node (lf 110511187370117) (lf 17046683655) (lf 110511187370117) (lf 110511187370117)) (lf 132503030849709) (lf 9076798001593970114710) (lf 17181941996)) (node (node (lf 117108525703317) (lf 125356540198966) (lf 117108525703317) (lf 117108525703317)) (lf 368669) (lf 53332689952801) (lf 3211535)) (node (node (lf 10805829787) (lf 15034081376) (lf 10805829787) (lf 10805829787)) (lf 125908377215173) (lf 136904835915977) (lf 3522881)) (node (lf 11745419427) (lf 1712335) (lf 140203907735727) (lf 3539303))) (node (node (node (lf 9961593105864873607174) (lf 126454038577176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 417811) (lf 136903761928345) (lf 1153061708849987774)) (node (node (lf 84023517546408279781031942) (lf 131953878499386) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 69823216672815) (lf 15504023779) (lf 3195163)) (node (node (lf 18143888220177) (lf 16644735060) (lf 18143888220177) (lf 18143888220177)) (lf 127008023060679) (lf 15906726059) (lf 3244363)) (node (lf 10994736874783114616866) (lf 132505178546321) (lf 13577312605488510992432) (lf 3506547)))) (node (node (node (node (lf 1089541) (lf 10200743943) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 51132995625029) (lf 1859763)) (node (node (lf 11879587985) (lf 139648446742556) (lf 11879587985) (lf 11879587985)) (lf 1581239) (lf 68725718556749) (lf 141303956119745)) (node (node (lf 120407194837147) (lf 14227767363) (lf 120407194837147) (lf 120407194837147)) (lf 12953575585) (lf 13134568226422339960868) (lf 3244337)) (node (node (lf 2885984291) (lf 139653278580836) (lf 2885984291) (lf 2885984291)) (lf 8560262142083443753096) (lf 139104127639725) (lf 3490135))) (node (node (node (lf 319495) (lf 14227767303) (lf 319495) (lf 319495)) (lf 16040583343) (lf 1540282755446358086) (lf 17249018089)) (node (node (lf 46731190509587) (lf 138550008840236) (lf 46731190509587) (lf 46731190509587)) (lf 104466155454618) (lf 140202833862871) (lf 3350935)) (node (node (lf 86321998758028) (lf 116561655005256) (lf 86321998758028) (lf 86321998758028)) (lf 46734412161093) (lf 9076870067985174806694) (lf 3244349)) (node (lf 10773348923200854310916) (lf 100344827939109294114897932) (lf 69826572574827) (lf 3539297))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686289) (lf 119311441764505) (lf 17181941996)) (node (node (lf 954848893111279762) (lf 138550679928886) (lf 954848893111279762) (lf 954848893111279762)) (lf 1564735) (lf 1585320401457250336) (lf 3326223)) (node (node (lf 10671579287) (lf 16107823216) (lf 10671579287) (lf 10671579287)) (lf 117111747289221) (lf 16175145189) (lf 3227973)) (node (lf 15503646887) (lf 1712209) (lf 9372026984762365821102) (lf 3441003))) (node (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 3959840787) (lf 1794139) (lf 141304359002353)) (node (node (lf 6715326495144419672198) (lf 12885450816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115691405495) (lf 15504007331) (lf 3359007)) (node (node (lf 53328528744465) (lf 125358687682646) (lf 53328528744465) (lf 53328528744465)) (lf 1646665) (lf 1941613) (lf 3457357)) (node (lf 102816082649251) (lf 8855446076609906966672) (lf 9445818464107210014928) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703019) (lf 6107619411) (lf 1007715)) (node (node (lf 3288473613) (lf 10469531676) (lf 3288473613) (lf 3288473613)) (lf 12550824083) (lf 122060489244826) (lf 141304358969537)) (node (node (lf 18143619768329) (lf 116561118134336) (lf 18143619768329) (lf 18143619768329)) (lf 105015911309471) (lf 59930162520133) (lf 3162407)) (node (node (lf 106113677910173) (lf 139652339056726) (lf 106113677910173) (lf 106113677910173)) (lf 12101532526851584983048) (lf 68727060930661) (lf 3277139))) (node (node (node (lf 4630814725) (lf 11543830572) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 12544200348022960848916) (lf 16712130775)) (node (node (lf 82814444134824463330082835) (lf 13087637548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1581209) (lf 53332690034775) (lf 9482770504547611443392)) (node (node (lf 120409073901723) (lf 15033983072) (lf 120409073901723) (lf 120409073901723)) (lf 141300197630113) (lf 1062977070777794724) (lf 3473717)) (node (node (lf 12013838499) (lf 138554572243056) (lf 12013838499) (lf 12013838499)) (lf 1925325) (lf 132507057627309) (lf 3211615))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 62126769446957) (lf 119311441748167) (lf 8389615707)) (node (node (lf 46730922074117) (lf 13087719478) (lf 46730922074117) (lf 46730922074117)) (lf 483357) (lf 140202699579551) (lf 3383707)) (node (node (lf 2080595991) (lf 16644636744) (lf 2080595991) (lf 2080595991)) (lf 55530505150469) (lf 62129454227529) (lf 3326271)) (node (lf 15369281669) (lf 15906480269) (lf 61030076833839) (lf 3506533))) (node (node (node (lf 95118293049477) (lf 109961363914776) (lf 95118293049477) (lf 95118293049477)) (lf 12953460881) (lf 123709622493385) (lf 1720444884832075838)) (node (node (lf 30238247673875) (lf 109963645616186) (lf 30238247673875) (lf 30238247673875)) (lf 69823350956087) (lf 141302345375905) (lf 3227927)) (node (node (lf 14966841503) (lf 17046683727) (lf 14966841503) (lf 14966841503)) (lf 8412670170696942895236) (lf 16712081641) (lf 3375433)) (node (lf 1351817) (lf 101553310987325458780586000) (lf 62129856946225) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 130303739125925) (lf 14698586323) (lf 811059)) (node (node (lf 3288604689) (lf 117658213859356) (lf 3288604689) (lf 3288604689)) (lf 1499191) (lf 68725718605909) (lf 141304224751841)) (node (node (lf 1261025489527668744) (lf 126456722931776) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 140200551833775) (lf 59930430971941) (lf 3326247)) (node (node (lf 123705863938201) (lf 16644833376) (lf 123705863938201) (lf 123705863938201)) (lf 119310502125705) (lf 68727060930605) (lf 3473749))) (node (node (node (lf 13221601413) (lf 12483354682) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 118761551708356) (lf 17114783927)) (node (node (lf 14161191059) (lf 116559775957036) (lf 14161191059) (lf 14161191059)) (lf 1531963) (lf 69825498701855) (lf 3195139)) (node (node (lf 1286173) (lf 2031683) (lf 1286173) (lf 1286173)) (lf 680003) (lf 13208337187768711561254) (lf 3408183)) (node (node (lf 15235113123) (lf 139654889193596) (lf 15235113123) (lf 15235113123)) (lf 1925339) (lf 139104127393965) (lf 3342687))) (node (node (node (lf 40133852274697) (lf 2031751) (lf 40133852274697) (lf 40133852274697)) (lf 11216124826914795126800) (lf 9076798002144061571222) (lf 2072701)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (lf 1024065) (lf 1843297) (lf 3260685)) (node (node (lf 6375596055) (lf 14228774996) (lf 6375596055) (lf 6375596055)) (lf 117111747322053) (lf 128108608659657) (lf 3440961)) (node (lf 56628540137507) (lf 647239) (lf 132507192090799) (lf 3424615))) (node (node (node (lf 253969) (lf 117657945423896) (lf 253969) (lf 253969)) (lf 450611) (lf 119311307448473) (lf 141304358756543)) (node (node (lf 47832447000599) (lf 123157785346106) (lf 47832447000599) (lf 47832447000599)) (lf 69823216705591) (lf 7181475939) (lf 3473689)) (node (node (lf 35736342749209) (lf 125358553464916) (lf 35736342749209) (lf 35736342749209)) (lf 98530627489893313900199942) (lf 109412288176133265261609002) (lf 3490121)) (node (lf 58826892337187) (lf 132505178579089) (lf 62129722499121) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (lf 1062946280693907596) (lf 14698569875) (lf 2023635)) (node (node (lf 10805715085) (lf 131951865233436) (lf 10805715085) (lf 10805715085)) (lf 1396146124410372118) (lf 68725987057741) (lf 141304224555201)) (node (node (lf 10404368998033204142098) (lf 139650862661696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592305) (lf 13134568226422340206628) (lf 3457327)) (node (node (lf 8265006124671624741008) (lf 131956697071716) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8560226109437932765320) (lf 132507057873069) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 13422362631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452267) (lf 118761551593620) (lf 17249018103)) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (lf 105015911211163) (lf 105785658223678075989245982) (lf 3285391)) (node (node (lf 720662262378037388) (lf 17046683715) (lf 720662262378037388) (lf 720662262378037388)) (lf 1728707) (lf 8781695141208057757862) (lf 3522871)) (node (lf 6778298403) (lf 6241787981) (lf 9298226494919463764140) (lf 3473761))) (node (node (node (lf 13490004101) (lf 17046757502) (lf 13490004101) (lf 13490004101)) (lf 12953460911) (lf 123709622509781) (lf 17181941996)) (node (node (lf 117108257235077) (lf 126456051843126) (lf 117108257235077) (lf 117108257235077)) (lf 1024045) (lf 53332555735073) (lf 3244303)) (node (node (lf 10805829783) (lf 15302516836) (lf 10805829783) (lf 10805829783)) (lf 117111478853765) (lf 16712016103) (lf 3547567)) (node (lf 15503515811) (lf 1695943) (lf 131407411994799) (lf 3228009))) (node (node (node (lf 1302673) (lf 131951596797976) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 8265118743802991411352) (lf 1153061708313116862)) (node (node (lf 87421443301523) (lf 16644522042) (lf 87421443301523) (lf 87421443301523)) (lf 69823216672799) (lf 15772459235) (lf 3244315)) (node (node (lf 53328528777241) (lf 138552693194836) (lf 53328528777241) (lf 53328528777241)) (lf 7896134315035445444742) (lf 16040943787) (lf 3260747)) (node (lf 102816082665643) (lf 132506252353681) (lf 13577312605488510795824) (lf 3539315)))) (node (node (node (node (lf 1409359877) (lf 10201653272) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 51132995510293) (lf 1728691)) (node (node (lf 14027071633) (lf 100067101294636) (lf 14027071633) (lf 14027071633)) (lf 12953510041) (lf 68725718556701) (lf 141303419248833)) (node (node (lf 102814874558611) (lf 14228676692) (lf 102814874558611) (lf 102814874558611)) (lf 17248559295) (lf 1062977070778040516) (lf 3309873)) (node (node (lf 2886000675) (lf 16644882534) (lf 2886000675) (lf 2886000675)) (lf 876621) (lf 139104396091621) (lf 3539287))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (lf 8781505959783715651750) (lf 1540282755446358038) (lf 17249018073)) (node (node (lf 5704425491) (lf 139649520484396) (lf 5704425491) (lf 5704425491)) (lf 104466155389082) (lf 140202833862815) (lf 3416479)) (node (node (lf 87971467526284) (lf 117661166649416) (lf 87971467526284) (lf 87971467526284)) (lf 55530505183301) (lf 1908841) (lf 3277117)) (node (lf 11611185315) (lf 14027432133) (lf 69826572574823) (lf 3375461))) (node (node (node (lf 9887652997286160605188) (lf 102264782405656) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 16174686381) (lf 123709622509769) (lf 2089087)) (node (node (lf 954846693886673028) (lf 139650191573046) (lf 954846693886673028) (lf 954846693886673028)) (lf 35738356244535) (lf 1585320401323032608) (lf 3358995)) (node (node (lf 12819095707) (lf 2031695) (lf 12819095707) (lf 12819095707)) (lf 125907840311429) (lf 136904835899593) (lf 3211591)) (node (lf 8486322024707295297670) (lf 62128917192781) (lf 9372026984762097385646) (lf 3457387))) (node (node (node (lf 1695903) (lf 94568469331996) (lf 1695903) (lf 1695903)) (lf 12550856883) (lf 6376104027) (lf 141304359002337)) (node (node (lf 7895918115861830975622) (lf 13087801408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115691405487) (lf 15772442787) (lf 3522847)) (node (node (lf 53330676293657) (lf 126458199326806) (lf 53330676293657) (lf 53330676293657)) (lf 40136939708425) (lf 62129722712165) (lf 3490125)) (node (lf 129205167055019) (lf 1728595) (lf 9445818464107210014896) (lf 3219847))))) (node (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (lf 3020251173) (lf 5839151123) (lf 1007699)) (node (node (lf 2214731785) (lf 13087506460) (lf 2214731785) (lf 2214731785)) (lf 417829) (lf 53332555817045) (lf 141304358904001)) (node (node (lf 1261025489527685140) (lf 117660629778496) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 140200551866551) (lf 59930162520101) (lf 3211559)) (node (node (lf 123705863954589) (lf 125359358771296) (lf 123705863954589) (lf 123705863954589)) (lf 12101532530700077023240) (lf 62129722662989) (lf 3375445))) (node (node (node (lf 10000343173) (lf 12214255623) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 1531274456545656852) (lf 16712130743)) (node (node (lf 10134659219) (lf 109962706092076) (lf 10134659219) (lf 10134659219)) (lf 2040001) (lf 69825498701915) (lf 9482761497348356702400)) (node (node (lf 120409073868947) (lf 15301640259) (lf 120409073868947) (lf 120409073868947)) (lf 1153027620231053472) (lf 1892455) (lf 3506485)) (node (node (lf 15235063971) (lf 139654083887216) (lf 15235063971) (lf 15235063971)) (lf 1794255) (lf 139104127590605) (lf 3244383))) (node (node (node (lf 1122313) (lf 16107044871) (lf 1122313) (lf 1122313)) (lf 62125695672337) (lf 122610110881991) (lf 8523833451)) (node (node (lf 5704458261) (lf 109963377180726) (lf 5704458261) (lf 5704458261)) (lf 1024059) (lf 8265145767599913156766) (lf 3178761)) (node (node (lf 4228112411) (lf 138551887888456) (lf 4228112411) (lf 4228112411)) (lf 55531042021381) (lf 1621353597059760200) (lf 3350935)) (node (lf 125905692565637) (lf 1062963875027648652) (lf 69826438324271) (lf 3539301))) (node (node (node (lf 112711552966797) (lf 10201194520) (lf 112711552966797) (lf 112711552966797)) (lf 16174817457) (lf 136904298930389) (lf 1720444884831944766)) (node (node (lf 47830433718291) (lf 12482895930) (lf 47830433718291) (lf 47830433718291)) (lf 69823350956079) (lf 1153045214162190496) (lf 3375385)) (node (node (lf 8191210140627843104918) (lf 17047347326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8412670172895966150788) (lf 16175145161) (lf 3408201)) (node (lf 1450121) (lf 101553901283135817486237712) (lf 62129856913489) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 130303739125901) (lf 14295916691) (lf 679987)) (node (node (lf 5436088337) (lf 123155772080156) (lf 5436088337) (lf 5436088337)) (lf 34638307581975) (lf 53332555767885) (lf 141304224751809)) (node (node (lf 14563942553) (lf 131954281152576) (lf 14563942553) (lf 14563942553)) (lf 7084410014100092207262) (lf 57731139018789) (lf 3195179)) (node (node (lf 106113677893777) (lf 138553498501216) (lf 106113677893777) (lf 106113677893777)) (lf 119311039013061) (lf 62129722466349) (lf 3490133))) (node (node (node (lf 11074183301) (lf 12885426183) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 118761551708308) (lf 16577781975)) (node (node (lf 10403111059) (lf 117659287601196) (lf 10403111059) (lf 10403111059)) (lf 4228341803) (lf 69825364451415) (lf 3227907)) (node (node (lf 88521223397525) (lf 2031811) (lf 88521223397525) (lf 88521223397525)) (lf 811075) (lf 131407143526567) (lf 3424567)) (node (lf 8338730055520019054755) (lf 1053962173398220994) (lf 9298240007368016167116) (lf 3375457))) (node (node (node (lf 9740205138888510980100) (lf 16912449543) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702701) (lf 9076770979996205891734) (lf 8389615709)) (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (lf 4362444829) (lf 53332690051153) (lf 3293453)) (node (node (lf 6375858207) (lf 14362992726) (lf 6375858207) (lf 6375858207)) (lf 125907840344261) (lf 15638257893) (lf 3473729)) (node (lf 56628540203047) (lf 778319) (lf 140203907735783) (lf 3457383))) (node (node (node (lf 385041) (lf 123155503644696) (lf 385041) (lf 385041)) (lf 483379) (lf 136903762026649) (lf 1153061708850118878)) (node (node (lf 47832446984211) (lf 125356808634426) (lf 47832446984211) (lf 47832446984211)) (lf 69823216705583) (lf 6778806307) (lf 3490073)) (node (node (lf 53328528793625) (lf 126458065109076) (lf 53328528793625) (lf 53328528793625)) (lf 98531217785703672605851654) (lf 16040960235) (lf 3162443)) (node (lf 58827831894059) (lf 132506252353737) (lf 62129454063665) (lf 3359091)))) (node (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (lf 1062944631225090188) (lf 8043744303020015894674) (lf 2023603)) (node (node (lf 10805715081) (lf 16644276252) (lf 10805715081) (lf 10805715081)) (lf 1396149973036613654) (lf 53332555702301) (lf 141303956250849)) (node (node (lf 10404369013426501156891) (lf 13422362691) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4362592289) (lf 13134550210374361710628) (lf 3178801)) (node (node (lf 1335331) (lf 16644866148) (lf 1335331) (lf 1335331)) (lf 8560262138234951729288) (lf 139104127639781) (lf 3424599))) (node (node (node (lf 73735) (lf 1695751) (lf 73735) (lf 73735)) (lf 12819226791) (lf 1761367) (lf 16712130793)) (node (node (lf 1677893651) (lf 131952938975276) (lf 1677893651) (lf 1677893651)) (lf 102816351084699) (lf 123710025195735) (lf 3293443)) (node (node (lf 87971467575444) (lf 17047249022) (lf 87971467575444) (lf 87971467575444)) (lf 1859779) (lf 9076843046387410583718) (lf 3359035)) (node (lf 6778363941) (lf 6241755205) (lf 1957999) (lf 3490145))) (node (node (node (lf 13490069641) (lf 85772107743256) (lf 13490069641) (lf 13490069641)) (lf 16174686383) (lf 119311441764553) (lf 2097405)) (node (node (lf 117108525670533) (lf 131953610063926) (lf 117108525670533) (lf 117108525670533)) (lf 1024029) (lf 1585320401457348688) (lf 3260687)) (node (node (lf 12819112095) (lf 15436734566) (lf 12819112095) (lf 12819112095)) (lf 125907571875973) (lf 15638257865) (lf 3178821)) (node (lf 12282355879) (lf 1827023) (lf 140203773485231) (lf 3359083))) (node (node (node (lf 1433745) (lf 16644243480) (lf 1433745) (lf 1433745)) (lf 3691405347) (lf 9150593986187843141784) (lf 1148553160883421374)) (node (node (lf 118207768879251) (lf 138550948364346) (lf 118207768879251) (lf 118207768879251)) (lf 96111964126363120197550110) (lf 15369789603) (lf 3277083)) (node (node (lf 53328528777233) (lf 139652204838996) (lf 53328528777233) (lf 53328528777233)) (lf 8486430125394151096454) (lf 15772442795) (lf 3342667)) (node (lf 102815948431523) (lf 8855446076609906966728) (lf 13577312605488242360368) (lf 3252619)))) (node (node (node (node (lf 2483101701) (lf 10469212167) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 1531274456545771588) (lf 135255098540210)) (node (node (lf 7674638256168252833928) (lf 102266124582956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711688375) (lf 105181121531399715726917660) (lf 9482770506747171700960)) (node (node (lf 120407060603027) (lf 14362001475) (lf 120407060603027) (lf 120407060603027)) (lf 141300197744801) (lf 1062977070778040484) (lf 3375413)) (node (node (lf 6644097059) (lf 138553901154406) (lf 6644097059) (lf 6644097059)) (lf 12175328519692063703106) (lf 132507057823917) (lf 3178845))) (node (node (node (lf 1122439) (lf 14362001415) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 1540278906820018198) (lf 1153058410315186392)) (node (node (lf 1946361877) (lf 102266795671606) (lf 1946361877) (lf 1946361877)) (lf 102816283967642) (lf 140202699612375) (lf 3449251)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (lf 55531042054213) (lf 62129454243941) (lf 3309885)) (node (lf 15369281699) (lf 15906513101) (lf 62129856897071) (lf 3391845))) (node (node (node (lf 95117487743109) (lf 105563317338136) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 136904298930391) (lf 69827243663455)) (node (node (lf 954848893111279748) (lf 105565599039546) (lf 954848893111279748) (lf 954848893111279748)) (lf 69823350956091) (lf 141302345490649) (lf 3391763)) (node (node (lf 14966579355) (lf 2031823) (lf 14966579355) (lf 14966579355)) (lf 125908377182341) (lf 16712016101) (lf 3227975)) (node (lf 1368229) (lf 62128917192777) (lf 9372022478413690945710) (lf 3285391))) (node (node (node (lf 1695919) (lf 100066027552796) (lf 1695919) (lf 1695919)) (lf 12282388643) (lf 6241869907) (lf 141304359002305)) (node (node (lf 7896026205551489900678) (lf 109964048269376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115691405471) (lf 8634112179769926238370) (lf 3178785)) (node (node (lf 53330676293649) (lf 131955757547606) (lf 53330676293649) (lf 53330676293649)) (lf 44535120437257) (lf 68727060930667) (lf 3178833)) (node (lf 129205167022243) (lf 5839167571) (lf 8892402629997261095088) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b443fd86fe8897112c30a8450963f18bc1b98450963b0be43a1c74300e51b5e3ef86d6963723b447c84a911d52c66030813486cf0cc41b34b1786e6112210bc0650382085a58ac57b0a492c4e0e18a5696230ffc21049f58b6e27d251bc265146d2c3e27a851e961b0f641e9860096170ffc21f4b0989e614c2583c0e108992c1607084a308992c0e0e2851e960306f40fb821095ff07dc0d74afd823a04da57dc061031204f2354c7fb0d5200123adc7f70eb52be610e829095ef08742f94af58552217a579c0ed02112bc6239856900b20e6a4f2c54306d60e0421d87930ec91e5e26c86bf8d7e1e5a329c5a10ca51dde19f899a873f1ddc1cf4721818e124408689e50e412bbe2bd865895db09b414a4aeb859222f2574c40b08ae10ba573c46508692b961f08386871b11341c6845295a72b4c4d64ae388e615a402c839695c312442104adf8c0e1082561c0e901ca27323c4c33f15851c86390878915bb0a2c307842095b711842264ad981da0a4a56bc55f0a412b5612f825101012b4e16689149373092c4dc80728f871f0c2894a4b82ea13723e1ca4b0f851bae37587f915a31ecc5634acf8ff21baa378c5550c7d1b0e36186f08da71b4c0394acd86d626fe27585288d8b1b1407689be9597154c31f4ac98d1a2642563c3df09b91dce3b9839e9407280c55b4ac593ca1e22561c4eb0a252b062688106957f0cfc2a2851a957b05f40834a25944a145a55dc5690c7d2ae619f8a2a956f0cfc2134ab58386147a559c55d0c7d1dd606384228d6b0e7c35a87749563019c10c46ef8f721bba557c3570a412ab60fc82168a9b13cc31783730a9a14da54ac6230aa62a523c9c80f0f251d0e36b87df0e852aae2068432955313cc1a9854d0a412a9e0e2835f0a412a962e484f90a612a8e25b841108912a86206842c84af095c040476f89f6075429b405380a60d541cb46ab8d561dbc1cf4a9f8b7a12a433440ef85260a4407781cf039a273254ec7fd0d592a6e12483e30bf12a6615d84830ced2a5e2b785db047608d415c4a9586e6293c30c85369527022404383189523057c24184c8870b0e140458380951f18243334a8d900a1e2e3fc878a95170bb41494a878d2228c2538ca6301020c1608c83050575298e0fa8a86809316f42f8401d809200745318a7095130dcc2294a6380920074041801b14c51dc63b8839e950f0c0c15c4a6390d2207443182cb10ae0b3416082c910f2217442c8a630cb2166c2d683af02420afc35e820f02712a1633c865695070c241858080950312ec315867294ff07dc15f4a7981a6299e205842e947b0bf451e4a618952199a52ec1530d7b0aec15f815714b9007650d8a7f0112021c041801f003a006c15482a111b209b4497884d12be0a2c39082c105921af447a88b90e960c6416d82e513562984040811914ce29e415d4a6183ea0c2415e82b9023a298253fca1b05960aa444b411188da034c0884a7d8ac618fa53dc619085d29e6142801894ef0b24160889e94eb124426e4a73943629c642f82a710ed29be4f1842294db188433c863e94d70b3443c4a69859a2262533c2db05ba23d414182ba94cb0b2416688ba94c70a14530c2830031297e16689a894bb08cc0404a5b859222e252cc5a90a3d295e279852094ab167428f465b8782196a529c5cf0ce1294651c839707320d3c1fd4a4f86e618bc2274a478c4618941bc4a2d948e28b2167c2cf11712936309851e94971fa44034a4986a61482523c399072e0d341fd4a4584da0a2a521c01914830cc41998396947f084410983c500d128f617f8080947708b40ab808094730f4c1ea8398946f09540404a358fc61efe40187be94671efc35e87e30bf128c62d18654945f10342174a2d87320e5c1de83668d7f1afc3d94a2b87fe108a514c62b0899289e0e181e88de71ff43794a258c16108a501c4dd14061e22511ca2304b209744874a239142099c45b4a218b521952387c7fd0e1d287e30c8520923b247400c4a1d87de0e6250dc2a9054a244250cc40f01651f063fc87c091c7238c4168018942f1afc3c58426942b099c3004a138c46152c31f4a118cc6283e40687ae941b0bb43334a0b820e1cae395880f0dcd2826039839f0da61ff43b84a078c3210a42904a058ab218fa3dbc7b90f6d20064008a0390061ec2500c40b089d27fe4ea87e293fb20343f047cd8ff21f3239ac6c30e692036407880c93f71f343fc881293f313cc2a7853293ef056c05780fa93eb128c33149f3881611324f8c8130e5f1fe439749ef902627b63fc879693d7103430f49e98af61952394c6c30e51279e205844893cb200c37449e38d821c9a4f0c2cd128d1fbe3f7861093bf0ffc24e842093bb01cc02786d10ff61b1a4edc06104311b6e3b186bb80e61aec36d49d9835207723c7c5590f1d275e19c84228f1f167c28f46c18d821e3a4eac8031001274e20a861e8f93203c3e449d18e92273e407872a939b001403986ad0ffa1b4a358c0050d5f1ac435749cb8fd21f0a3a9c6c30ea527262ce8654938f200c3c449c5800a0e7c35787f70ee51c8e35f872293870fd413486008d73001435d86b89383048415f49bf8e560a4a4dec8030e4126ee039824d13731b443fd8716936f06440c3808087570eac00c49b581da10fa4d9c1cf0b7e14aa4d8c3dd092e13724d7c3530859) (q (ReplayFast.packedGroup 6 0xb7c5be4bad970a17da5d5c00b01b92ea62de8662974f02a406e4ba589b617ac3344ba38afa13b428a4ba18802121c2104b9f8b7615f42f94b9d85e2199a5cdc9fd0be52e66023810c972f165c32c47f7801a1fda5b3c90316cd2e56310862711b92e4e01c803702112e463af886306da0a2c294877d0e492e3e25680f2971b0b9c17486b68ecf1efc3b34b8b9196005c00680150fa92e263c986e6970f28d42f94b858f6e1faa5c1c0c1092610825c0c64b14c12dfe279854b0a3d2df63258b7096f729844674b798a6214dc11c85da96ef198c4f7843a96eb121c247839e96e716ec3ac4b718b7a19925a5c6b70ebe0dba560c0ed07fe1c7c39387930dde1b045a18ac108412ace2308ab283e700345a5411580e61b5c38986f703e604541594b6f894e12b450446d98806039436c4747801a1d1a5b6c40308412dae347867912292da623088fe96cf005c00a800d0f9d2d9624784dc96c727c43324b5d8b122afa335c44b089e19ac5ae4b6188c218fa5afc76b0dd92d7630c853096b703940834b5987ba28225abc0050e2607ca5aac62315951d1e00a80170e8d2d4e1b9853116a318642244b4f95b20a4414989d911d5107620e84dc969b15ec2fc439386e60e4a3fbc0170fed2d2e00b80150fad2ce6347868d121129763998785087d29461e686db06e1291e2a584f31483148428f83c106c128b6311868b1433154431f49d981c2072c54a410182b602bc080493780c20842499c987036a24be491895110862732495c6bb0f5924961af80330b5e0862490c285164e005248ec285167123f64de872c918b112c226862f06ed229627a861e910f0a1414183a890c709c413986b090930f0421947f98ff20aea41cc27d060e0ae212fc051013d0946128825f1071210630b82ba907b0a1450c40f5850a103c07a8123016520e651e80811067046415e47fd8ffa209614182be90431874219480f84da0a4a401c26d05211ff61d487f90ff70a1415f45358a6a184c29c47f9824e0ea23fbc0150fd11fd630e82830e070cc421941bb8d521ac438187730b2206ea3f9c90303f2003448181f703f200543e747f194a228b203cc07914b9006642480188fbb21143ee47db90a21f6a3ecc81d0fb11f5e42687d68fab20a43ea47cf90621f3a3f4c83d12391ee642087b88f5720843d5479b90aa1e6a3a3c8250e8d0ebe41c83ae8667011419947e787aa291a3efc04313b10de61ea837886eb0f541ba437787aa0dda1b8c3cd06e10dbe1e6836e86db0f341b6437186560dc21b7c32b06dd0db6195836c875f20cc1d74017802e0eba006c00d075d005600a83ae803324ac00c47dd924a00623edc93300311f6643180188faf24bc00c47d5918a00623e7c8fd00311ee649080188f57221c00c479b926e00623a3c8a500310ea61d4801886670ccc00c4335866a00621d0c3a100310cc61988018866f0cdc00c47458e8e1d123a0c7470e811c363a3870c8df31d1c37c46cb8e8e1b2a039c7ab00e500163d580048d9f1eac36747618f561d82359c7df0d651b363ef86cc88131fdc20447718fee1f52384c7f70e111b963fb86e48ebf1fdc3af47598ffa1dc2356c7fd0d591d563fe87588da31fec36847058ff61c120a8c75502a11da63fc87688ef3200c3bc46fd90061bf236fc8030dbd1b5640186d48dc31ee437047858f721e6a3b6c7b90ed91c063f4870087771fa41dd422b8fd208aa3c1c7e90fcd1df63f487ce8ed71fa43b54715901e1c520d0c80f03411b7640786dc8db3203c36c46118fe618423bdc7f50c211de63f886108adb1f6c2b647158fae15b2380c7dd0ad91bf63ec856c88131e0c20446fb8f0a10221ddc77b07751b863be83ba8dbf1de41dd422b8e2a08aa0d0c7010341054637e81508dbb1bec0a840a58dc2029236cc6dd01491b5636f80a480e71b6403946d18da201ca35bc6d500e5001635b80048d671acc0024a2d948228b2561c03915852a5e1ec8a9694bb01f452e49dd806e27725a4c40d09092a562308a9480a711b40294aad8b362ab2531c27d14c52a2e13a8a8a83a300ec0e84409865a10221f3c3cb07cd0d2e194834a896b0f3c25a44b3879e12ca1a4c3290691013e01b804e86e300f41b8436f807a0dba1b6c03d06d90f961e583e481e700e40794a478666291a1b0c33106c1016e01f805a87f30f4c1fc43fb87a60fea1fbc3d307ed03f602080fc8203010408040fb808203ea07fc04101fd276611889d88bb30f642ec41dd80860772264c3d70991105e19a841686c70cc41b1436586620d922edc3d90bb517761ec85dc89ff0cdc27f44c787ae131a265c3d709950de6199837886eb0ccc1ba45df87b2177a1bbc33306ed2a461eb8a9093ef01044fb4b478b7a13ac2954b458c5e0dcc2984b4387fe03b421e46d78dae01ca54ec005153a1b8a3a1c3dd0be10bde3a182f694af153c52b4b4189e6147a59fc1d904791ab63568004967b02444dc4b3b894619da39cc7550e711cde407873694e309f45384a3b813628ea59cc11d05751fbe40787ee84a7098c1298080966f072c14a4b3583ee0ae237ac25b01011abe08a80050d5e1bd2599c44d0c3214ca598c1b114892cbe15a8210965b128c2244b2b8082010c42a862d05312ca613e8b2783f20ae2592c2c711bd2c8e2cf85249643185c15c46ff896212bc504445180e6) (ReplayFast.packedGroup 6 0x31dc47286350c7a1a2c47988e7113e23bc29f88f1169e0dcc3968733139e1cbc64189bd0dde1edc3a4881311d20c6463480c704922e94618810d095a277244fc6570cf223e415388df054622fc1728c4311da0aa442e817d11ca18ec34588f3105623844738c4b11e2238c12282490486227c2d481c30a4a0ce41a988e9018e31ec3c88819084e123c63248e38cae1a2c479867911f216f415388df054622fc1728c4311da0aa442e817d0c6a18f431d882b11c2239c4e8831901c203a43a4874f139e20343c1880316e219a40e786470c92128c5ac844d0bea1864209857b0a3e2c0c0df88e298970a9c46f8c6b189531de63c88e50cae18f433c88f90d1623cc15388df188623b441588e111ce0aa4151885d117e05f4172826d190e23a40638c770e921d2c3a689cf0f9220344de8acf1006203c640828b021a03840cc801f0896128c6164c7785ca05f418c8c69049231da643c6570cf223e415388df054622fc17282a90c6a18f434588f30816320c1b4837311e216f464388150efa14a427589af11dd321e1b988f10b7a32043e98735190b19a4582880e9907102c2278c3502c603ec053842e99030da41b988f10b7a31fe5b886050a5131de41588e111ce31ec3dd87ed10322e9425184ad094e31f426e8c7f0b7a16ec4788b6f06e6123c63b4c7f8cca17c432383b916dd31f62f58b590c8e199263dc26d11c2239c39486c30e6a200c4078b4f11e2073456180c30516007c0864c798cae19e447c88eb18862c6c15388df055223b442e82a3117e09b417280ed15b2314e399872f0f0a204c6294c77986a23a263ac37908c20dda605cb7f18161472639c3df09b531c63d787bb101a1d4c33485e9063131ae2d48c6a98df0c6461b85f4883b05f41ef8249009a0c643a68751159e1da43db810d083a0e0a5ffc2e70b82090c5ff866898c7191c6314c6d87fe10ea61fc3810a521f243b2433b91ce2384415833b07be12b425488f1187e1d3c3da84dd091e31a45288b6f07021da43f285f70be209142bd857d113e23bc635c1c316fd31a61738243063130fe3b58783070217dc1218a5086770f7c25684a90b7a17042dd8a5116de123c19d84dd187e0e025d8c57d17612eb61f1817f04922eb426d4c67881610b2632c5bd16e219a43238b6e98c719245044c6189522dbc528833d0701317e070844a98bb182c2944c5b8ad20dda62cc6490cc52d661f18b5898af03b456c860f087931562b18b6098a710f43038a6098a30da42204c0b80660d824e8c31913a2203a565c62308d62b2a501c5290fa21f343c288130876181c60540df87be03040ba84931405036e06d800901bd2d863128b608e7f1cfc16c4c4f852a1cac0844c4d8d821cca625c2c9113d312621e8b89020d311e238863e988b05d40834c438d1a195a5cdcb9b181531065c285f88de3188c3784c3f8ed61ed261ec2a910b930ee2798536918b038425188c4987318742174a558ab6295261bc7830e9d30d6312845913cd08e611b82390ce108c6356875d06d906a611881a89867030c610810d0dd226f44e3828b004a1dd2618c1b90515308600f8021184130be48e87db166b0a0c59a4c2d82fa039435686c9185a0c643a68751159e1edc08684db01160f7c0274c2d843a09245614c2b95b230045a141a98352080212bc26904ad30a634b863f0aa2158c1bb4c278596244a612c26d05ca0a4a611c62508be12ec224844b08262a04151816101f53086537828a983f0db43af8772983b1bbc3db8107160a136236dc6db06d9306e3be8730983310b460bc42f182b00c41b14c138c121992073c0eb01ce273213bc27704f21ab23aac3490eaa1b223cbc797168530463318c0f93fa17c2606c5d70ce1302e25486629813109c5d0833b1411301e312845f0c7d30162118ac5958a0422601c3ff06d603b452e829498031e143994bff93fa17da508ca1109ad2ff61ff84910ca220143c58bfb818e108207cc0f90826293a50bc491142e19425c0c76b0f1929d61f1817b14e927c61768275170227c456c4a17942e20125fcc403084509ee13d84030ef12fde276851285d709d407482ea97eb182c29645cb8b9619ba5f9c77309de1ac2159c27505652fc6176866485670bb41594bef8b7619925f6c58b0ca1023e04785f88eff0f2c1e784d687cb1dfc1f24beb87960f442f84be997262f045044be78822187a544c62f15112f960d6821097c716e42944be189ee0cda5efc067078d0bae175829297672e8c5d985870eb12f762c3857d0a220e7c35c84030172108a5edc79f093d2f664b18017001a00543ed4bd78946199a3fbc94d0fed2f565b385a1121d00662d185ad12b6005c006801500312f3e2d18bce8b3b22dc2ce88b297a70bd417986d282ef05dc26e4b738bf22dcc1f186d297772eec2108bc797922f1a5e8c48709b10ece1da83b3084d2f3e2d48994979b0cd419b861e8e7f001439f4bcb87960f3c26d4bc988420edc2114bc78d6a1e8424f4bc58d5a1c1a5e1c4010fdd2f06196832908452efe45e899b177b16a432c416d82da05340834bbb880211f42104a9d895203ca228c3ff08062a7407941438282050c333418188a206025dcc3d1079e198a5dbc32d065e1fba5cec64b095a2e725b9c5f90be60f745b94bb58c960bbc2e0866497672e8c28d83430eb12ec62c38772975f))) (q (ReplayFast.packedGroup 6 0x2fd40d881a305161c7c4e7880f05b62c8447c82dd1a6b0a9c48a4bf58c4234bc52a80cf0f360a9c48a82c106762bac31386210c2e184c0fb82bf035e0ae408c81d3062129563108615129211ac21745b39a6629542f0855f1a5e188431289850c4626845ca86170c26034c067887b0f3609b407681bf1492147c29089490c6a0a9c1e0836b0a8624545fa81cb035e16cc2d482cd135916ce2b986570b6529562af8d2f0c42184c4d38d33019e1e6c0df851f14aa167c66fccdf135934ce31c8d318c2a10ba697c6211a5e226a645c0ed18892fd614a8c8b0e6210fc3be8bf49a5f188416582d71a5b26b4695cb6b0cad227e44f842c9a530d040dc85169283259c00b80150f3517b64a08a0312f517ae2f685ea9a4f25cc20589809a4b13ac2a085149a47017c019820d078d12060b284810991348617e82bf0346080268fc4a9185533560938285002600241d687f919aa0afa68ec54306d631763c987c918ba10fa68dc2d71351346614087d69a2f076c3188800994f16a410c4c6181ae1f5a61dc0c7194d303e60786688db716f429f8d0f1a261ef43e083e30f921f944758c3b0db5307e25484a7183d30ee2c482410be520062a78c3a8ed315141ef86410b0a19444008805100e202425687690f061edc2f884dd0b7617040bd8c609a2b1f344098b7c93af13a430589d70a4132c60da8cb09a2716246878a350091302e279853116f20e942b78c0a86eb01141ba4d118f8a1edc6394d0f836e16246664a038a8616f45014d0d8e022052685c4fb03aa14ca684c40f0865341e08e813a8d7f1afc2204d0587c20e22681c33d06822712680c4a914c2181c21d43f580b601dc4e183f50bbe15bc3014cff887e1e1430848ef867e0f7c4778ab699f70d7c67d4cfd8386228267dcaa701ae186421949c1840227020adc33907b6011c1ca40af815e056a4fac373168a27d42244b9b8a7e16f45cd4cf98af617d267bca6b10bd33d61df83fa99e728d428a4cf1931e1a2c4c54cef81162772676c9a50cf2269a1b3c3c106cd25c64ba868b12e133ae4838245115d33a6673824516d6244a673c8bb0cf222f2672c905048a22b2671c90d048a22d2670c2d51141337e16a88bc99bb337434c868f13493376487868b1225332666489150d02243a66dc6970d36243a66cc373072d335e482868f12e93356119820099a716146664cd197a61b4c667c4ad0ccd3336275853f0a29332e2d4852499931a1434c89a68a5713ac29f852a998f0cb419484248bd72d642f5871482b7056c07e438b8a660e2c29d4cc581a611b421a4cc38186012c0864cc18ee607bc35b4cbf84fe0cca613c2d7184d29a65348882997b13cc0e281bf066614da3e8c7cd10261f443c2843b16ef181c3314a0386d612a450186050c162dda50ac693142932ee4af85970b4e07ca29cc62f0aae0dcc29c4cb987fa181c5eb8484846f08cc11b81ae97cf18ac5f34cb7882a02a42424cb595be1942659c4230c16144a658c51117ba10042114caf85b6203a656c48b094e1362655c7730df6191c3f74ca987be135a5f9c4ed17e5329e19f8422994b18a45294ca3836a1ac22d0c5a10cb1327e0c78c9e956309745584ca18d26195a64fc18501012ad6279859f15693276044808b0bf123d619d88f49937173c314866f02ca19c264cc08b010e136a08dc11b09092d3e361810886770cec5a788f698b7102c22c842e9847117c3418c23192e155462d4c978c421a0c31f4c9580ee016a5a7c2a7169d324e0b180fa989b03b41368a0b189a0a52648c339008e0e5a647c0e106d2113a646c0ed06d6322c21f860f0c160a5460d852c99171e743cc87350efa0a54306852c8cd70dcc3354c8989221362643c6c31031320e307843e941f199c50784d89903102c22c862518f72c0c2174c7981da0dac5854c778d2e301a625c8110f7e144a623c109187b02e406286ac96c714dc29881cb0b6e2d8c4014c2d8c421a0431f4b8181a610d23b3c5130ece0e025a7c2cd11bd28663118a1893ff190432889ff00912d1e05a842e94fb11ac53e4b1b83e21c52566c405095e16f41b58b7694cf17042dd8a0894170ffc0638ae0937f0f7c2a1804891e7155429c48ef97020e22476c54306d60e1a400c6511002135a475c53f0b7a26fa473c53f168d23962de8acc91c3158c623489f8672144a415c5a70cb10cee61e82a3117e09b432b867911f20a9c46f82e518861a2c479889f11ca23b41ef86350c7a20ac47088e702fa23ac53b8a6711d20cec41680e1089e112c1fe84a31866136c3d787bb139e1ca4401828b033230b2416ca0b101d0cee32b867911f20a9c46f82a3117e0b9444f837b0d1623cc62188ed105a0da41bb852718d623bc19f854506752c0e227844902c6029c07d433b82fa0f7c20e838106761da43d984da94cf0a9c46f8c430cae19e41518a770206227c34588f311ca0dec31a863d105a102c6418377085a10bc0188c6b06c623c62d6865891d7310c15388df0cae19e434588f3113e239431e80b5018e299c47448e591da0f7c47c88eb16360aa4151885d117e05f407682e509b6203c471c7350f75227e32b867911f21a2c47982a711be310c4768c7705520a8c42e88bf02fa0b9444f88eb163603b463884db0bde274244fc2a3117e09b432b867911f20a9c46f82e5188623b4154885d02fa) (q (ReplayFast.packedGroup 6 0x339445387890f821f9445883df009128ce29f85f30fc61efc5c388ad0f12229a4a1c8b519c625bc4c48943036e2afc2a283df1465264e1228b868c77197418982a3055218ec31e8d7b08160de41c885ed1af2264c1228ceb1162280c45349938a7e16f42f987e1139e16f45c3889d10b222bc1728d568bdb264c2f689869af70a0c005801301ba105c09e813b00f2065454889f7012e112c1cd83769a9f1bd4141800b0026005c09082bf1a9e06b44f58d7a95d735dc4b386f515d535ee15480dc92cf05841ec83d712ce19e43374d79859222d2575cd77150a2baa5c3c589170d35de6bb82a7122535de4b186f5059222ea5c3cd0f0a7e2e1a6b9c3dd18c914ce2f084fb15fe188c0ea85550a660a9c6b988bb0592244a6b9ca85050635ca6bac3a30242353a6b9ca970cb135c6238845f06e92d1655f85450f821f941ef85f08aa7154c5a24d6f8296041a6b6c9c70f7e32ca6b5c8110cc935a606384910ca2202c40287290f162b726b3c9cf01c230926b2c3ff13692cb63e4880d11d62ea41b48b2c9ac72c14333439388c20e4a6b0c6a90d8d357e063887687cb1aac1f24d5b859a230257fc1d515fd1bd637a8b3494ff265c4d18585135110ae215813c8deb004453f822d1ab6057437a4d5d859a263a580cb010631356e0fb88249ab323046abc26d15b12c060be8a6a94ff07dc008800b14fe0a0c0de8b01126e019c00b84fd104a08dc0ae80809aab242448788ff122a280c4864b7b96f623426a9c35501ae10c26a8c9150d0624226a7c137027602540354d4d85da0a4253fc121110e29fa658c46b135d178e0638c3119620a2a05cc0b916d90fe632484a70cc6178c26b43bd85fa0af21c7c5590a4a2934301863f077a0e3c1fc4d4b8c020efc2fe4d49824204e26a3c491084d351613383269a87019410c4d4185fa07f415c49d5938e275465a4d3f938e2b7269ec2a711b134ee0fa82109a6f048415d4d338ae60ae2697c5930ca934b616688da9a07266c17288d299ab0b6c3394aff850613ec0de8afe8e57042c3958296997b159465e4c7b881631ea663c09703d132f6312863e995f1cd43e34c7d8b4a16545ec4c75824204ea2e4c1f90b2a17242bc4c4f8aca18fa616c1210909147630c851c9817058431f43cb879631f25ddcbc117752f3e3118c0a924b0d6c49243e1809a0f825cac32b179d114619684508fcf1f9c5ca46d981721b62614c00f19a9010e02180450a6930861ea83d90a6917ae1e585ea9813331c60449f58c5e27d25ddc3cf177524960168924983f0ca468148ef8a8a23ba533c3d114cd2d661e58b5881cf00e40734be38192308237fc3cf0dfd2dbe1e78b6e8fe328e43f84bcf879e307a2a4c549156919ae314866a959b19245664451807211425dfc54f1979239629f88e4956316945584b95808a30a236cc2790db11fd614287f48f1315043c448e18d2e2382479c62311e52b5e2a88c2c94a300f4528407980ea01e200cc59b003116765e7859c9567189455949498d2628c23a3c8ab0e8d07ce4af81f281eb033407a4941808a31d23f3c0450fcd0de6022837886ef01141bb47f9827a04dc032811d0f3518ce4b3800d12810ac616682c9177e26b20b6c40108061ae43b1839f06da2f8a0b0c6211a6a2e5431982b10c4205844bb8625130a03b41ff86231342259413680c705161c7c39389cf0f261bbc14a8b4318f2041c084816d039e021c61089dc8eef2b64362c7350ef50ac6319862102c225dc31289850c4626845ca82b112ca32bc2b4855f0eee2522158c6330c4205844bb80c7172a09b40d88625130a03b442a87e70c4626844b28613195e0ce40128521133606dc19f88bd12920ac462780471a590ac631089490c4626843098521133613ac319816112ee031c5ca826d0c4a261407683ff10aa1f9c0e78d2d008e015408486e70fde1b14319862102c225dc0638625130a21544b28b950c2e0b6c56b8b110562193c19d89ad057219642cd81f70b5a1fe44a04d2d8c720e5a56bc0c701da1e1c3c887930d862d0c0838ad7021132be063826d01da0ffc6028775003e1e1c3c889cf0f261b0c56c8295168631e408381cf15af053c04389dc8c6f1a2c51846338c420aa443d41618c7205821f0c3e102f60e1c5af810a82c3058430a8633006210b2319cb950c4218944c28161055221ec076863315ae266c00d86231342259442989350c2a10c419c8355005225241b58541191a072c0e781cd0c6e18d415381e9122a32bc3de87c5139e1e4c3b6880f087e0e141718407139932be310862313422b5c4cd854109d6145c28981b70af622f412e89a70b0a19544d646338c4218540b08033005e10c431981c1195d2b5e0b081c502c20d7c3098ad69643184c2ae8a488b6707e415f41619a5e188430a8d371a7616cc590842f0c660584657ccaf1179058631286270c42185430b81bd0f36047448e80b302c203fa657c62105aa34e2590c5b3036234ec5ca86210c4a26146978d3710f603b405a80cf0f3609b414581a30e3e2c8452ac9cf195d16ce69d86211a5e16cc52a8d3710f6188c4d0899b0a8218944c28b950c2e184c69980cf0f3632340e581af03ee22f416a82c91a5934ee31088f9058234d269cc657135934de30a846f17eb034c2174a558c4234bc3128985172a295405a80d3019e21ec3cd826d01da) (ReplayFast.packedGroup 6 0x10c2140c54f09e62a9c140861e9a430c1c13e82988503076c14088009a330204262844c99fb12ac6394cbf826e04ec0aa809503290a061408cbe99d7003400a80170f71339600a800d002e1f7226bc3e709ad0d661af8359075e005400b833099c719fc32b4ce192ae26a266cc67d0cad331e5de88a097ab0d5421a459384fe3462022c90f0b262f52020c041008a113a65ec1e30731327e35687a50969324e6a8869b0d0a2642564cc93159226b2649c6790d06263a2c6c57b0b1a33f45bf4c879926112228ec3530a3a32c251bc65912c610b42d683629207102c481407d80fa28da37ac07d0de9314e03e8c9e84af01f412b400d80fa003200ac07d0029248603e892095ab01f456a425180fa094200bc07d002d28ee03e8a3a950701f4541425380fa094a35ec07d0d7929c603e8a70947b01f451e408180fa02024dbc07d136d30de1638912929f253c4cf4c3580aa0d4466c4c218b3618ca60ac067042200bc09e4b8594ca33844894b4f81ae0d6c21a435d838e0d742924a69984e29a259ec2c311e92c3603e8b29124200345e64af18a320ce421a4aeb818e2af2571c1c103d200a40138434951b0b344884a358bc21a9411b4967820e2c146394963885a00c4217465b885a10bc32d8c1492bf272c289495b859a260a4abc2c711e9255616088f492a700c4016813a929f0b34486494d9ab6236a49cc2cb10fd2466166899e9207115c4d748cb896e21a62088c2c906f278c14546558ab231da31ac2c9177a22e22eec2cb111917264d4898f08be260a2cec697197915462ce88bb0b3e2692122c245133e22ec4d289990aa22c8a1ecc4f90b910f5e345889487ab2ef44b643b589b20ed426d43d3935222e44d185a30cb109162ce8658846f0b3432b89a880fb257c03e8953046e310c4b1407d80fa0aa4434407d848a255c4ad88cb00fa03b4153890312ce09144ab895b11960b941ea83d911e6072c03e8a8d079312a4629424580fa0a9c4818967048a0f541e98a03127215a41e4886902fa0f5c4a6846b07320a8c02388cb01da0b940858c87153d0f5e1228967054e240c03e8a0312720f2443483d70546232a1ebc4a905ca2d0c4f78a9e879315a4239863480fb0aa403e439d8f1228d42f8407d854619542bd886907aa0f5c4a78c35129a18944b38245054e240c48c88370792232c172807d08c224e422f895302fa0f7c2ee85bd0a8617c46078c6f0fc21fac2568249048620343db86bb18ca13741ce8b7480fb0f541eb807c8cab253c31283d507ae1954151863d00f91cae13e82b88c7718ec18c45dd848a0f7c43483d507ae253c61a894d054e240c0be862512ce0f644ab85dd12b623cc2aa89551196072c298833f0a8a0b9430c845301c20a5c39587310e66273c026876b0f6e1d241c08c7318d212b45284655846e19544b14a8d9196259c29989029473161c5b74967846e259c4b1417787c605da519c0b701861ae211bc23712bd285617a8b3c846f0b3411b49ff87be150c24889fe92b7076c2aa8c209287019409d48ab9a420aea412c60717511fc6207833480fb01f422446db867e161420f8699951a19420d0cb8518e503ee27781a080fb0f5403e83d701f518ee61b85f68bbb152c2ee45fb8d720b462c3839e81f7112c20980fa848b256c4af83d907a6091416889030d3215942fd42d192be256c2b2895f12b60f641e982450bf61a2c4b185ff04ba0b42215c1c11a850e9e0e0802b043109d613a8d4c848b256c1d3842b003231f44af825d0aca091231ac05914710b4616888aa8bbb0f541ec8623161114ce13682e5052110ae455842b05aa258a215c95b085615944af442b87a60f6450a82c91205105e13c80e5052909165868699059a240a0d5c5f30bd617c203fc5331aee01fc0d58237854e240a0d5c2a703562a1448a41ab85460a9c48685bd1886242447d8901105e1bd445081ab1182105c21b82371a9e0ec432c85a7121614fc6878b871a261ef4123824107be203436d82f518c908de48685bd0cba23ec480882f0506178427e81ff104a0ae408c82db048a0c442bc821b046e15ec2cb81b11216333429f8b870f7a344c123880d1ae5105e15388c10cba243437a81ab18860a0c2f0800b00260de44838d550ad210ac6a783ad09fa07fc412861f0572046420b831108d601dc11b81e50fe110ae2b485bd114219642d383c1077e242c1c88ae3072a343c5c3846b10be011c3e38ce5018e03b45a743f78d1e195a03fcd770a662bac0d5807e86cf059461641ab8c6a195a03fc659188606ac03f807d0cba0c4c1518311166a0b244554245847617720d5c2830bc20c4c0d58d4f03fe0ae4412811909fa187c1d686f50cba002c009857b0b2e0fdc20b836708560a8c188807719ea250c122856915e211846bd442b8cba0c4c005842a87ef0c4c0d58d4f0b2e07fc412811905060ae427e861f075a1bd432e800b0cae0fdc215c06b00ee10a6151831087ef102c1bc857b0bc210a467a83f700ae02742b4846b08560e5a214c40b06f21bd4189800b0c760d8c21584290ad20e641548057032906ae37a82830746195c34686590af6169c1e283c1077e18ec30f81ab034e06b415c82bf023228cc31e842c94670c4c51980110016004c2b48af101ba04f40ca8a3b198d28ce1228943859222ca122c313128614fc2de8a33048a)))) (q (q (ReplayFast.packedGroup 6 0x219c4e6848f1a7e08fc1248243042207ac6fd8811102e271c3df87b71c2a04fc256819518e6136c04b809d10ca17bc2b48cb3067218f41cd4e1598c6282453384ed0df937ee1218249047e05a440d886110ce319443985551bc604fc2568195174a025c3d781e9139e0a8c0e5853310b534fe23d81691036218443383190e921d2c3a78793101a271c3c18cb908460ce419f850f10ca2a6c5cf85f90be61d641ed8a670b7a1d7409f887306de06545a58097072621b24e6cd3f18d20c641248dfb1022205c4e387b713a605c44e64dfb88f632e4210878b0f6613740b883ca9a7f1d243a5880d138e32e42104a6f8d420b2c42b82c910b22db4160833b14de05a43fdc6f50cb216b42cd8d87024204e4032820f0ff61f62537cb6d0d420b2442c82c1067618dc43a881b10c2219c151885b04da34fc522871f0e4e1c8c4e7880d0d821edc3a68291174231a418c8249174a29bc2568d61891e378a69fc2c910b20b2c42b80b502af19642d6859b1b0e04846e2813b00c2083c0ca8157057933be4de8d3e96db380c52f4af9803e031c21384dd06fe33ba38bc0c7174205f45fd81710c0e37ea368ca930219170e32389cf101a0a4433285c303a1171e32382e50b8e199440c87530e6a2be418c424d85ca1c7c3938723139e2034377874d0522043418c821d15261b4463187170cca299c1264a9d8dce2b3c406874d0f662db2071c1b9018e05f408680e30e92203465c8a9c81c705f4063810d157a06e40da831918d2385440b87b718e6277402780e31ac138560dc8cb9174a2a743d74e138d5a1b240274dfb9bf61992138c6070c8e2eea036c06d04e138461e88199043a2b0a5c7c07903291e8670784a10f421ad432386670cca12b42e386d68dc7007c139c199158509c6307827104e61dd401086ad0d521b8c3ab834b06fe0df426d8b4b171d2a7661d8775009e142436487ef0c8e1d62036c60f04e209cc61d8775068e1ab436486e3009e01b454e8c9894df05c43bf8a6e842f166c0fc82169c1f192425386669c1b0cb4194891b0eea21826e3c3b71b8d382e01c883b15d6206a5f0c55d0a4a147c1ab8be0962b0ce40d88b148edf15543b74c7f8b7a1f244068c7e9c1306f40ea81e88d430aa448882a91c121a8411b4e098552380a703c59b19d5381646a88d7119e280c4634c17982e319a701c2c91b3e22e2700c2d7122512062278481089537560908dd49bff30b45b34dfd89ea165c28f4bf983320742537c31917f21372064c0c9068e29bc1e84171895a05c26fdc31909ba08841e54df981920d1c1e889e3084d2fe610e83ca82ff05fc18c809109b90f460648c30817b02f45fc43cf87a20f3c33448ad859222b26fbc2c9122137d63528656970f16f45c34df3849e34ea6f8c2850c3d32a62548ca89ac7273c4068d63101d229645282850f9d231646286669bdb1bd43e74bf58dea1874206840f066a0ae45a781f900192ede4988641176d04a615c8129057d2e065c0865907822fd42068ded0b360eba6f7c3c10b6137b65fa86590dea372c20683350b5a166c0064deb89f637a6141861e9bcf0b4c4414b338e5a204440788030cca03840e585b7166537961e4880e9bc7299c63186649bc319a4333864914cd276661289d90a652db65d2831893a702f45b6412982ba04a24cac28513a522ce4ca86371165377e6eb8bbd116d372e0658285023a247415f81f51b9604da6eecdd9116d376e142811d0b6600526ecc68b0cad375e34589c898bf0da462f43cb812201cc1e5871d04992c1e30b826b0c3a2c1c1494b1f963e293c240ca910c3a12026eac0d11285374e04584dc9ba300e401d82969b9f00b41b14dcd8a6214d427481cb0a2632bc4014dcb82ae0c426e4c6371161371e1dc851a9b8b048409b495f8f1a18144af4dad811a36b26e1c5b7039614d26e0c065027922fe17282df117d365e2098d969b7f07043cd4dbd843602026ddc2cb11292096412843c9b730b343ed49938b7a264a6dbc3530ac20e5a1f9c56707e536d616588969b67103460c4db18d82205a1f9c3f3073136be0a5843c8903120415d4da1823236826d6c09109b52f462538bd093f727ec33445ed8bda26526d5c2c9116136a6165888e9b0b0b4c450488b8596222a381c3350e05060e0c18d849b4f0b244574bd787fa181c5eb84529b4b13c42e18d6b8ef235aa6d1c637112936860c181349633003c08e8b19010131b6279890a8ec31d843854b4b895231b21e6c3cd1695340640687930656340448f4d9f8cae19642d186a49b37034c6cd417182e21362568c78b15a12f3e2a58bce9b3b032c06887da9b37032c06887e89b3310346164d97823a02ca6cac2c110b9361e00680171b0d2c361d78b0c9b2712fc33b4d9190ee363e1898a1a838f0d7c0e385229b1b22e42d2859503e5362e25f866e9b1307140df87d694b3070c52c4a798b5616640f9445b88b629e26bfc5851afd361e00a87d89b0b06240404d8381a2032c3eb4d8185b616dc25186749aff15143e14d7d854221da6bdc5550ad20dda6bcc40b146d2d4622e855706e62d4429b4c61819e31826bbc59b03e5354652f89109103354416582c111012c966b98b25122535ce16682c111ed356e4828d55859a25d2474c905058223a26a8c8df058a220a6a7c29b1221353608182aa9a8716b40f944319606) (q (ReplayFast.packedGroup 6 0xb6c5b6813302fa0b0419d80c70d42000c40c8811102e205436189c70f6e1e0c705810d1c1a006407980e305920072079c17d018e2064361810d102e1edc40889c702e233ba00cc2e505820cec16582c9062a0062071c49307ae195a001c00105ca0b6c5b682c106760b2c1648003003a368c43e401d803a01be6ec88d6803b09f403682bb116e048434585a11a5e1d1a001c001062a0b2416582e905ca2db4099817d05820cec06386a1003a1e5437487b10fc6382c55e810d179601bc5c686e50006006600c807080070cac0018b4b01e5006616d891d02fa01bc5e58bd105ce0ba417280190dea01b43ea801b177a038c681406f87c601bc64c40e38d76038c5b98b9f05a1038e2a289dc803b000416482cb05ca2db400e8071854621fa037c66119f2196200ec00105ca0b6c5b682c106760074413806d104500765b6813305820cec00082db123a1a844e38e0d05ca031c00e80710106006437a88f100da1f5400d806500de06c45568b8b02420aec09c861d032a0564616406f938e2e844de8cef0516123c13586090c1a218c32c82b90ee615ec0f585bb0df90076160833b05b6247406389c717420b9c17482e500321bd400e806d0faa006c5de8d03036a23244e382e705d22e34369870f17ba07c43588e15091e02e2036c8f10dea189c13e8b2905760484586401d938e2e844de8cef0516123c13586090c1a196453382b9177215ec0f586fd14110066151889c80032db4099817d018e0b2c1648001103e2224442887d0c6e225400c881910221d4c39486c30e6a31a418c8abd021a09240368287003e0a8c0cd887e803305f443e8637112a2214444881f00321d2c3d8831917a20924386401982fa21f431b8895110a222440f80c7137a271c5d082a310fe09b441680e5148a0064037824907c60c643a4874d0ea2273c56787b70522043426e8199003a123c35886ad0ee61c1c2e14019818e05f441680e901ca09b4115400185922db4099817d018e0f2c31b8001125225646ef88b3003220643a987290d861cd418c8abd021a2a4c15188d704da0a447088a44803305f4063841d00321d2c37486d080331074037817d05820cec16483cb1bbe22cc31b89591252211c06389c700322e8414381b503720a8c46b882d01ca1ac435c86ad0e0e05fc3a485c301c505fe037817d152604343738acf0b861ecc5ba817e883b05f41e5863712b2211c16480c7083a1d2c39686e906322af415188d704da03a4148821d137510760be82c106760b241e58ddf116618dc4ac8929108e031c4e3801917420a1c0da81b90546235c41680e515861ac435c85c701c71dcc5ba80898686109a00cc9bd05161824547865914c2128c00c886912fd00065b6813302fa0b0419d83cb11e2031c3508a6f083a000440c8811102e20543a987290d861cd44e387b718d20c6455e810d1c1a2f2c044806d050e007c071819b84e60a42071c17d018e043400f8bcb17422af420e819b091e2ef432c88d30b3606d45c580e7024222d4467406d818e291403640018266031c0be8a6f083a2db4160833b079623c435083cf000209241f183190e961d343a78751137a271c56787830f6e38345d0810d09ba013400e848f0cb215ec63785f90b7a16ec3b9877110c6151c14581b50a1e02f43584001879e031c0be841d0002038a20ec039105a209a000c17d018e0cac000832911862f04136882d01d21e1c3c8878d139e1d4c39486c30ed60a446348319148a04340e589dd047e06c402381e907be14f41c040e3879e05f445183cf059205f406389bd138e273414380e3105a0394074822b84561d243a68751139e2b3c3db8291021a066400f86ad0d722b0c36485c7009e2dd4563422b818e2e841e7817d18d2358457c40e3818e2e841e7817d083a1d343a78751159e1edc55e810d0336123c5de865911a615ec2cd88a7171612b4071419b803e031c22881710336066412185c1045510760638ba1079e05f46348af9091e2ef432c8de311a6166c256841d1715038e09080e295f305f463483cf018e1c5c21084270f76181c01286c30cca199c08685bb095a30244ee4a6f85462db245ac0e3082222a62518c2c82e305f45e5817115f1228e3a587b117a21c36537848f07ba137220ec121153a038a1e5c2c91bba0b2445488a302fa031c151889d04da347c41688af0c4a0f2c4de841d051620643a986c30e6a1b8e6348319021a0a4404486e2879705f43a586e90da20f2a20ec0c702fa20b4070826d1a3e22bc07488a91046228c4de89c705162e8420e848f0cb215ec453806f04920f8c18c8c6f0e9216f42dd89cf16ea0a443868bf8914f299c6f18b651bc1107645488230842181c5eb8b710cca0da445a85c10b760dcc453841d18112d9612184cf18dd29be63483191bc612b45d243cb9152208c451874b0f622044634831917a22e942568de307962d92036c17d018e26f44e38cef051627342478819102e1b0c3c287b7157a01b4086445182e2114421049cd97420a2c56e8609151e123c33287fb895a299a099cb6d0d420b2c16482c110ae216419d86f511e204cc16d82e5123a216c3ec827d165204fe69b800c82672db435082cb10ae0b2442c82c1067623c45de88710c6e21d453782890cae19640ab87fb0af6166c099812f1b0e11ec0b481b9036a06c442c881b10c2) (ReplayFast.packedGroup 6 0xce401289070c4a05fc40b88150f6e081c441817509ba30741ef8b68840f0ab43268909105e23ec09686590af6081c48581b5036e1cfa103c783036220bc47d89010abe14845de84f3114224341048207036616f42fa87010d720f741cf417f9622241c31284210c0e109c5b8866505460cec0bf890d0b6e23043d788ff139e0cfc148890b039627e2173c001122103ce00086a110be242448289110c9a031c173890f19ba375c2b282a3121623041368d1f148a241c393872516c21b044e588ff067e30ec30580f285cf2444173871f0e4e1c9439489cf101a1bbc36087b713960a8c460826d0d42217c40780e901c2242406389110676124c441848f1742193447d89011a3e0a4448381cb0796237c32c807f071a15ec10183d712162e5c2d38b670242104465c84850eea128c1ea86670eae191c35543d796ba333447f8a9512190f5641788fb12162e5c2d38b67024230a420884850f9e128c00d8de1069605ec63943cb905e23ec3258b7d0cce19940cd890d09a216dc29c810d009a23fa1c6c8a11106193447d8901055a196416c88f1177a166c39e890b16ce1ad4090864709da32e43bd433b974220bc47d890108422c4430389070cce199431284ad0b8216ec0bf8b5911fe13740bd8c0885cf1a8442f8911018e093652282458546230210dcb970b4e27045b3419b8cca1fec333417f88422c441fe8607120e199c5b8846109462c5c48640038f6e1b042108b1109b20ff448384a315b5000600080031ab502de64c810a800700046ae8b6d00020b34001802985ca066a001c00114d22db405b824d02fa0b0419d8b850dea0b2416689a512c2213c49880c70d42159412e800303620a1c55882a3129a20b417380e5076a2c0401489bb0436171c110821d10061cb4399872f138e1bbc3db8813021a1c5c3328047003e2dd430381e90d721dd40ee81b50672149c1224029818e05f416689a50aca09740d883b5105a038468f898301ca25844278931152604343738acf139e1ecc1488dad0396066425181e9005206e435686b90e0e05fa014c625134a26642a88b230a3e00a41b0861907190ed63a4874d139e2b3c148810d05d3072c02381e880070b344b0884f1262066c0638a450e3e203400142e781d220b2168c4030fdd09363508cf6816f00045928b6d000202dc172822b859a066e15188da816f00046ae8a690d422db40008cf7018e178435182cd02fa24c44b082c9170a0a8c4a6826d105a02dc40c87530e521b0c39a86e3148902de166826d1a3e260c063817d105a03a40728961109e24c40018a450362066c4cc8c31036a1ab435886b90eba1c1c05b899f04561d243a589cf138e0a444ec81d1128e171c5ba8ab684571c1c0be8c6902fe1b4a05bc53f16e202dc323864906da1dcc5ba8c7f07ba1ebc26e419b8c4a258442789310bc22acc2af863f128e02dc4cf8b7f179e291c2cc85ab088e1114616800c816f0f7c2de854316e218ec30386470c92090c1248a09091e2b445e44003818e05f441680e904da1c9c39186c10f6e1d345d08717091e0932000cb6d0c9a000400189710cad000e000888b00022db400180b705b60b9416f88cd00da0cea05bc00111d200044b586a110d629bc46680b712d205c60768de4816f1a845b68001000629bc4788625016e24ec23083d50cb2166c3fb81210822121425184c102e22c0c1b4837312de16f44fd88ea82e304846e2813b00c2065205bcb6d00021a84435800314de23344b581710492090c21b817d1296246c41d8bbd12da02dc416819b036a06e4561419b905a0394522822b0e3e1c9c40686ef1986066a05bc5450492090c0be8289018602dc115819b1022205c3df87b7174631cc5638dc716dd066e2a283df0336199c3328cd1094e12b42dd85e50d5a1d6452884ef067a1d9a0cdc54507be18140cd85e50cbe344428a419b8c8e18143348a39033508ae2a283df0b7a13ac577819b99e617c20b8c62512d605f418c89d10e921d3c07089cf0f9220343c18171127615a44ec846112de12042de83690cd223ac251896d089a186452c417187be2ef44b686590a8a2d3200cc7510f6e1d2440683b50f421362001c8ad000300045b680030032262a079c9e90a3100661648dc8800700045b6800305b60b9416f88d106760b2c164888f00da22c2001c6a1000221bc5b682cb05920b04458833b00061d2c3968811111e23c442282a311a2309407280e9003209b40638843124625446348319049203cc23d81211972378c5de8bc9186624cc099c7910e522912079c6f5108a33946ed80f303820eaa079c6f5108a33946ed8aad00ca0eaa071c59b03f2084a001c9bd16da000416488b10596223c160833b11e21a8443780c7108a248c4a88a6f11a209b4522800310321d4c361873515b23094148897901ca03a40cc80e302d205e432c8bbd0b36261c67281b91a921044616892f00c213046de40e398d20c640868249003e2b0a001c0c7111e23c44228003105a00660b486590b3633940908d4900ca083c3fe4003818e26f452289c7111e23c442189230c9a038407680e512f2000c32c8bbd0b36261c67281b508f6048465c8bc9093e06e435c87a28007271c37a84210006181c03286670fba128c1428ddb196e365a001c9c719de10840d883fd0c0e2ab433388a919c9000600082e705ca))) (q (ReplayFast.packedGroup 6 0x260a1b3cd0700ce376a1b0c9b702710d7669b8bd886772df447a42f78d222722173c56714390a1e05482ba8167047465f8d070166019c20a8dda844719741898419000100b60168360833727bc547417f96162e2408440a1978e2b7a001c32f0652146449340018d42000442f890111f620bc4848831120a031c001891314d22e1459282d502fe06c414380a105b6066c487891105ce242c0da81b914462ac4002857b042608643f980650242221c15d40058922190450b865113aa14241a187ff100a1ba43d887ef0f1600940028401080605ec35686b90da60e7c11482230e290b9e37a85590b3e147c30d84f50576247409087cf06ba2d9a0cdc0010d42217c4848905000605fc05082db122606c45928b8514d2190406385e10d4624440cd890b0b0a2ff450b8907067e086e47f81bb8ad22d820cdc9051062242442f855f0546066c2bd858d0a3e293430c861b0c7e0aec48e8941152227dc5f0845308e9066e2af84910c822ff450b89d5120e0ce43f18ab3162623fc4df890c8143244c14381b114d22c945c286f505aa031c41788fb1202066c487891114462ac4103890b036a06e410d857b0b06084c10c87f300ca11ec3e780a10375086e2488641105e23ec4808bfd142e19444ea89070a120d0c19f87ff100a1ba43d888110c4a23fc3f7878b004a1994333846107fa1004201817b02de128c22486b90d5a0dcc1cf86d30b8a2432103cab10aca20c42cf851f0426276c103861903ea1fcc1b38080833706c42488641018e24440cd857b0b0a242c2af858d0a4a243419c8b711b62109a0cdc4910c8219444ea88050f6220443c5833a82ff1a84484885f122612445348b25170a0b541638641018e20bc47d89011ad233bc488857b0e5a1ec4408817f121e288c0cd82db000a081c48585830b22093410d8132849b031c2488cef0f6205ec6e987208267282417b81331741081e2b281c30a3e2ac430d84f51a6e2d9a0cdc5650af6190441788fb0cca199c2db856b094617fc1ed84dd02f6066c485859116de089c1c6419b8aca070c28f8ab10c3213d46ff417f8d42217c06389091226124467788110f6224443208d69105e23ec480857f0b1629d41fc819b0eb20a8c5e9894c82971aec5b7878109ad001625681411911000e0008003022a0b9a001c003000a1a84000820706fe242442f8905018e20bc47d8901055a05fc44181750926093448581b5037206dc0a589bd050e0eca0a5c9010dd21ec4083810d09ba052c1f183df043627721d9c0c7138e2e8421084270172178c303860b06861ac438887730b761bf411181f0849b0b4c663421b85e609120bfc2ad05b6193442f8905018e20bc47d8901025a24740bf807f12161f3c0da81b9036e1964450859b0b5a01b40328b67118211ec0908d4904da0bd417982bb02d218746168159032a020c3698ac30de61ab4083811708061b5437442078bc237d2079c5ad16cd000e3268001000603cc4884003800224143508909000624442498883000a0b6c103890b06fe193442f80c71212247403f86590f9e15ec12687251396333455f890d11fe155402a82a311822b04483846106e62c7c1cb89f7006232fa001c001000a1a84484890510be24440638cef0f621ba410d888302ea041c26e84d901c20f7c25488ff120e1894151800311821c9c522421b92220b6c10d837f91be0bb4122421b90be2444103890b018e33bc3e5864d123a01fc3e7821b0f221ca4126421b884e2c4455b8339120e23fc2b4805508c20e5c1b4837311d62432103c17f11be0b0c663417f8c9a247403f87cf038a086c32c40058c9a000400280f305cd045632680f399ba195a045c0e5101d009621384dd021a022c1d9837f07ce013c3658780800b0b9c00089090d4203cc482885f050e009408a88df0c960b0c4508bbd121606d40dc817f1022271c32581b5037205fc40887bf10321cd440a8487091e20bc47d890117ba081c35c800517e62dd438587790b761c0420d81ef0a2614fc0e8838d90060912103c27b0a1202f20bfc0c7105e23ec48086650546199c2dd88c109a22dd441680e50d71045648480250926220c243848f050e06c4326882f11f62404156865900fe086c48581b5037206dc16c873b0e7a1ac435a84030c8e13b42dd8d6a804b0a1c48486a110be20bc47d8901040e237c32582c3058a00943c3878b139e1cdc40687b3173a2ed433282a30cce16ec46084a716b22a2c14880e509ba06640bd8114804b228432581b1018e20bc47d89011742108421380b9162205fc1fe860b067200944838811102e20543128783071a242c0da8ab717ba0d0c28786b90d6223fc1cf871b08c216ec37e8b9f183a07bc0bd824a871b157c66542078d42217c48480c7105e23ec48082070f0e1e443c5880d0d861ecc1c6888302ea32b408684dd1362007c1f183df0336013c32386ab0d8d0e3636082ad050e24240d8864d105e23ec48086a110be04b403f86590af6086c48581b5037206dc45082d911e2166c39d873d0e822d9c35886cd071a11ec201839f0c8e13b4308438d8f161ecc3c683dd068613741dd817b00b9086e2af8597177a169c5b3812118521f3c10d861b12a6148210dc5970b4e2d9c0908bbd057e086c11982ba8413157c6fe42078d42217c4848287018e2e84210842701722c441fe86070c16) (q (ReplayFast.packedGroup 6 0x167609d8a3b165d165e37a8577885e10b44b180cf066103be23380ee8ad70c4c0148d5a87d70fac2d28bde852f03b44e7856b1b860a5a2b3c5ad0b3636cc0f9402392aa15dc21c8567004621dc32e83130d4211a416482cb11722e0444b4577804635f206ac0d517a9159e0118a5e8873008c1a2c22312e5055e34689c881e310345c540238552008a077c6971431008e16688790b3a0c4c014886b02ae0b3443c8871004621cc3118555145a18fc43a868d05820b24165885d10b2215c03f8596804700a443582a310b60b9443388611036310c437857710da008c6ec8874804712a4275826d05ca16f429f8a9f1032204440a87290e6a1efc3be880f11d626cc0788439175a159c3bc80ef0c92318c0dc8c3100462d642c38dc7068a1b7a2bbc2a310b6102c3128c8106d235ec31f868b10ea16f447587d30f9a1cd44098c8487cb2c143344157859a21e46ec88751b2a00a4435846710de116423582cb10ae0dd41f28873093e15dc1898157059221622cec2c9177a21622cbc57702ad162e34b8a048aef033c06b87d887cb1164235886d140621921d9c03d007614b2111c22312a90bde31881db0531088e16583e505ee040c32e84190626088c014889714b6213437a83b30afe1f5c032857704b6093c04089b7023204e22bfc84d050a047448e82bf046607e44db831102722bf40b28067196e07ca2bbc84d038201940718211043207d42d689b71a9207ca1d9c84d14e20ecc0c8806104b604e409e811d056a03740178936876709f469b891d109a29c437a83b31652096c3eb8d43074d15c62bb81ad09fd15ae4e7880d18262b622aec00d002e2f3217bc9550596157401482230cba0c4c43b8897031a296c6e586f50293360c17b4145901a273c0a48145151e0a4a1f3c54f07cd1576150802910ed05b61ff816c882b157420a420784ba081a2b3c6471b49052e3bf814a81df374407740a18c820282103c1c3040d0e762a1839c8aa30cbc5f942818c620a022a3c6f50ff114be29f8d128a3b155c61a43cd807a0f32182c27d06090fce02b83f289af157428e44b18a9e2c4a24fc6230edd12063158d9288a318ac6c5444b8c5a3482223c5a318f911166b887e6884b0f0c6e743e789e629621f2c02914bd0f2e2a78b4082f305e4124831887772dc42758c4a87671bd442682b9123a07d43eb89b71b81028632386490c0e028217bc13d04e301943eb4029877600a4138855f07660bdc48c43b3956a2992138c22318860bdc014855f0446197418983b3059a26944cf862309e60a8c46d8a6514d22c940e18b1316fe0ce41e0859916f22f646b888cb05ca031c11184cd13060dd413883e507950bde014822307ce0bdc293822300520f9c32a8379055229ac1158425059a251c23882e711c229940f286130f1d109613682e5059a260c20ecad9180231e21f3c223188610741f380290abe088c18989e1059a29945348b250386232c20ac851082a16ac2cc8bd887cf0ecc20e80290abe088c118852706f2031c266895b13c211c41518d2d05ca0b341f3827116e110761d982a30462040c293837b06ee00a42af822308320c4c69682e5083a189422f8c071546299453481c307ae18642278449160627dc2718136883b031c08180290abe10642de854312b60ffc1b58acd18fe1b9c3c387e117260b243ba8e0d17920ce416689611176070c29289d70af614a42f987cd0fa2092412188130962378a20ac52517c20d3c6ed43e790321b0c07683e5192204221f2c811138e28aa1ebc51f148216ac2cc800c8053088c62180288777310c11140c98ae213fa014c0c9044600a415484cd059a21e41bf83ff018e0a8c46d82e504da09c456c8c2b0eee0b2c39684ed077509c613682e504e230aa1c6cc8f11d500a60148231859a2692014c02901930b344cc402984460ecc166884f126225840148231133e188c2aa82a311b609b41c686050c0e191c32480c9128e11c45aa83d707ca30ac334898310321cd44ec43e58446133432e84a304e2260c1b98b5316a214bc0ef81e116f215bc2ba821314c90f5e2db865f1856260c1b98b530a72138465e40c984da031c19f8545187603243c387910f1a273c39489cb05260a2c28980e5036a17ea1c6c26d0aaa188c111838d128e11c41e588190e6a2b644ec8982879709b40638223099a199433385b70b76128c5a9898307fe2b64165872d0777271c5dd438d84da188c06389611262213c1bd833f0a8a0eec33286670b6e128c1c683cb07aa1cb45998ad913050f564de89c70bc50f2e31184cd1ae2172429883ff09d21dda1c6c6231b9a35c41ba8d6d166508c601480c712c224c442782230b7a14fc15188db04da0e341e58c2b0cd2206440a83bb0e521cd43be828b18620a4c47581b501ca08c21e5c6490c8e181c13684eb0a7e16f429380c712c224c411184cd094609c42e4898307960dec1ea871f0f0e1ef43f0828b07ae0b2c2c385110d562f6c21243d78a2617cc2f8834304920f921eac9cf18fe317c14943cb928e0ddc61d844b1ace1e1a138c26d018e2b64165872d138e09c21c6c26d09d614fc4b08931109e2dc440c8811102a0eec39a87790efa251c1498ad907fa23ac23880e113060da41c643bb867e031c40c88110e52271c3df8c3b1966183c2f143b3855229aa1c6c625089d0dfe26685c90b3a) (ReplayFast.packedGroup 6 0x11c579402d827604dc03086bc805329942ad859f0386097410c8b2300470f0c016401d85220a4c0e781cd1585006600c860f0cba0c4c70180190046010400e865d06260b2c44b82c9117200a44aa40238c1e006432e83131c06010400c82cb112e007423282c91172008c4aa404180320d1201fc353109a158467d803f037e31846848702807f0d4c5038a49086613dc6304029909a1bd46308ae706aa15fc1984023909a17fc37a830318c226dc1384019803a00642f28903003a0064011810308c2179415185c719020dcc1b48625079e1934205804100520b0416582c911ea029c01f806f1121029e6dd8597116d00fe32686250816010401f889300df01fc2bb403f85ca23ac2de87d30f9a1cd440983e5184900a600e80190c4a11842f282a30b8e0f3c326840b0082235c16088f5059621fc03f857710fd006600e80190c46029c01f83cf18861934565846b004601bc17280f102e200a44bf40f18c9a33c46d482c911620b040f188f480df007400c8623014e00fc1e7864d08d60a8c41488d712720b2444e82c111ea01fc32c88f10aee166c078403f8046029c115819b1aba0b342e14019803a15a41bc80a708d600fc621801906a6375c6db839100ae33d426b4019807e376400c82e503ca008c0b8897f007e193400e80a708d600a62ee82c9115e01bc014807f12a901be20688f11c0e1962014cd530aee003c3dc4019807e0a8c03781e50546233c254802311a623544618827119220a40be801d014e00fc326846b005215a42de853f13262eb444e81e712722a7c1658019102a0c64160877d047e23d4473807f039623c42bb8ae3081a14ca0f3c2a311aa264c44e8829003a029c23582db117e2cd416583d310fd079600e80a7007e310c326846b0546008c4bc898911a203b4172880f0e5e204c0f2861503ce33c432b41e7908a0b245d78da91162165c47a41e5803a310c46882e50c9a11ac2b4863f19e236a45be82c911ea22c40f1c65900fe23c42cd85a7145e339201fc2a3004600fc6ae8d2d03370b941668171130500fe00e80a708d60de401f8db706a615a40f28a1f196100fe053801d08d60de42b4865d033608c41f7869711c20b9c1f983910c26185c30a803f00aa078c0f381e5069a180c300856f0bbe16d411a81af0aee28fa0cdc2a3014e24640cd82a31a5a00742358023059a260c0768c250e5e204c2ce833a83370b9469640a7854600a401188cd12d20b94076856b1886029c254819a8a67227437a8ddb0fa913f61b98a4f160627dc65f44df881e1f6a1e9cbf50aed03f618280fc879f1a2c53e43c9964207946db42978a7e0eea00ec01d0c1e18d400e82970cba183c32683c905920f4a1e4c31314690a5e4aa801d0c1e088c4b986590cae0b2445c85670b3616b426f81f3169204846da419b87922b640cd8c56803b183c01181030bca0074312840b054632041bb8d7b052e13cc1f38aa714ee0b7e6f584fc852f183c2f2801d08b201c62058c670cb2258c1e08362803b179400e860f004601c430889551bae0a8c14b855f06ea0b7c27983e7154e17240b88daa85bf0a5c16f82c902e22ef44584297977a369a038c5e5003a183c011861112aa37641ba85ed05460a5c038897f131605c446b42978caa231a038c2a3093e155431185330c9205f41ef84a918e62a743d787bb0f6231c43c9880d052e34043a987bf17fe0f3c5bd866911a605e418c86050c0e330c03846498cba0b2c44782c90b4e22c432c88f10b362de46728619185a37140ac84ca8a67197415185550c46247c41f897b12f2233c0be86590af614cc2b78a970c362de2299c3df0a8a155431188f30a62072c27485330e5a1cc439989cf0f7e1e0c3db87490a2617c454d8c7318d20cf42dd8b6e8bdb17b415182df0caa19244bf81711315195649e8171127d192632480ed02e226244078c1b11c919262a2897912fa0f7c16485bd059622bc44688f10cb215ec2cd8c0f19d6128c6cc46119886183a2f2c6490c1d0b7e70288d0814f00a44b540718bca145421e81b501cd0076307802302060b7c17288f5003a157c03886250c22102c0538c8106ee13cc6f58aa709fb187c142833280e300a403882a3188623446ec83750abe38142798aa70b91029e20584590c4a09f430f84f3014d00761728103003a18943088459054631ec1bb8a2d09fa24e2308c02900e30a8c466401d85ca007415188c6803b0b9416d8103062a0c5c16482cb188601c4308801d0cb2234c46788d107be15ec2a284a91882136a324c65d0626310c00044fd881601046bc85770cb213f4633463b8d1a196a27ecde909fa37ba308c62700da09f415d8659057202bc69981a9053109c637a813d15fa09c22ffc60d0dea019c5a785fe8c1f171c52f460d84fa2ca469b81f28bff1f5c0678d06814f189c205804104fa0ddc62d8a01014e319c4b1861f09ee0cc2278c4f10a511726311849f0b921f522fdc1c30f1d17262078df08b4303b44e787930b41171e011856b059a171c6b9898f0546236c17282cb02e2260c22c840b1132214418985971709171e166856b0b872554233859d86260b2c44c8851170a170c37a8577081e1f6c06b81c100ca167409e45c581ae04f21c3c5a50c0500de01e8037070d170e5fa85968b4f033c06b87dc8b4720344e7864b118a2a2a2d0cc8315b1))))) (q (q (q (ReplayFast.packedGroup 6 0x104c5144179886e251c036801901f6263c0be80c705962264427893112c229946b98103105a03a407281e500360704032826b160205e411f8263042210ac0f585ab04a62662135c7490e961d444e789bd138e1edc4018a45174231cc0cc8c9e84c705f4063806d105a03a4427893112c2006411f82430492084435d8ac303d607e43d6827117b2291423d8199096a200c4718c7283cb01b400c816101f6263c0be80c7105a0384136843714ca35cc16588990dea213c428893112c2040c61787db15060a1408e84130106018412d82bf0c3e07ac0f2899903c215541298b010e960ed44de8b3084a705f4063806d105a0394074826d048609c435b8a4507a2328a0f2c413038613cc10c83770b56114c25f8dda81f7031c428810318460a8c4c188db01f60ffc0768947101e1cb439989c70dde1e143ba810906fa2c2a0f0c2850085066e2af8a2680871bd408e84130b660a4a014cd7314ca0b2c16689a910a22264014827d060e2ca4617823106b900a6036831311b6010c4c7817d018e1a0400c8161059622645328d7300da106412e8565181620b407080ed130606ec014819b0b9e0f642288d4b17b1066e12e86f510a20ddc0cd861d050a114c3ed84bf088e10aa0cdc6f503c22a0c13181e5075a066a0f2c25d0dea111c6ed842b1799010e46d826d01f6010c1bf8947083a267a028c051038200d20f0c6730572110c0fc829283a723f440141a18182277a0cdc4ff17cd05560db8abe8113123c04440438d0611142b285cf0086329447989c303b22a0c07ecc9b061d03ee2388569192d01b61658155062e0c5407d83ff00320b3407e89ad126a259442982db1136310c4c880c705920b0445e88f90c6e01b44d388dd177a03b41368ac113362bac624828b0dd21bb44e383d50f062fec3ba84cf0a1e17e20aac0fd003226aa07dc15501fa00644c282cd135a259442982db0626040c0cd80c703422b2434682cb05920b04158889b117a23e459a859b0b5a2474036879b0c66237400d806508f621a40908d4905c20b8c13684c1057a06540f580830d6e1b4c379811703a606d4522871f0e4e03ec377828f15d5074e00c893512ca214c3588ac30db21b9c57541a181fa006418982cd135a066c4c282c111f20b2c164889b117a367c2cd85ad119618ca0cdc0fd00320b3432c89ac82ab006407e82cd1a7103f607e8a8502a903f60cd815505b60b2c16084370626040c44b88f5123a353407e844b03ae08ac13e862d00320aec0f081a1112e0b3c59485d90cee19c454c815f03c9068641c844b03ae09f431683051a6e06840e986770ce2079633e84c683c309f415d88390c5a19ec33986710906057c0e98a87098d066e0cd898083430ae40fc82bb023224742258b2b03be078404089db0b5a15720cdc15505820b2c44b88f504ee0b2445c82c111ea0b2c44b82db123a1bd43eb806511e200340e08aac82ab006452f8161059a24c44b0884f018e0b6c18981e50c3609ac30e8315062e29a45928b8504fa236c0aa83ff01da041c62486e90dda128c4de89c70f0619cc33b8a4516222b243408ced0b6e06c426785f505ce30b42f18947082a26620aac2cd14be00640b081e506262c9453482db170a30bc13e88db1306094c4d2819b05c60b8400d83170c3a09ac4b0884f018e055414587270dde1b043db8107021a2e8407081a1128e27742308c99094628a20d0cc73009a0b920aac313164a2e1453482cd05b630bc03281c11be6106452f801902c2079413e88db1306094c4d2819b05c60b8400d82c105960c5c18a861d0c36214406381a10dce1ba456789c70f662e84173894708c201542b482f7010602042628119089a055409c42f7803624c44b0884f0da61aec35b86f30f5a045c25a86d909b61ac41ed81b507360d5c4cc42e7959e1ecc376878308320dec1ef8c7305ce128c29e8545185a0f5c4cc41a1930605844b08851020e043407081a1128e277423080831a3106864c1893112c2213c1bd83df009a1aec56187ad036a26642af83d70a3e11ec240857b096a16dc0d085f484a70c4c5348b8510a21a0466a84bf098a111c129842a83cb297c15182cd10a20c4c5348b2505b60aec08c8b85057207d40408083185e34dc0fc8bd90462044c18b8a5f12c2213c00c88db05c20b8c36981e511b6031c08380ed05ed079600d88db1262213c06386e70dd21b644de86ad148a06c40da81e513321f7c028830285ef020c617801b11b624c44b080c7020e0434561804705ee1eec3948a45036206d40f289990fbe0c0e12d855f03d10bde023819b130626944b0884f01061aec3d68c2f04da058418182f703ca12d414589e317410c0e0cd89a512c2020c617801b03f207d42ec8677094631cc4ee41e5836206d40f2899885ef136c63983db128e0d441c942318576046415c81f5010234dc223825307da08c2138c17d0e4e1edc36086ef0e3e031c00c827085cf17dc26d85b716750b9649584b4852713fc30f42358aea08d42ec419b9306263c0cd89a884ef12fc43442718dae1ea45d0810d178212d426d8c7313ba008421186070c1617aa12fc3bf04bd098e1f68263070d08c669189da845709f417b41e7828235ba0f2c5ab16fd06be61e8277035e1de20f1ca791171074e2ba81a8835f067c14a419b8d062a02078c1d3035d029e113866480df) (q (ReplayFast.packedGroup 6 0x3f603680fd02af090c00040b38166220a07ec90f047e15941bd88310b9e03f41ba845102ae131412b85fd1a962d9c2ca80ee82af243c2e78623047e19ba07ec90f0b9e08fc03682a90c4615941bd8831154a2b5c07e82691a962d9c228824308e901b6154837b000a055c0368365047e243c06e80db015a02ac0548657164a03bc1f58ddb03ca34dc61682bf02ca07d4214406d854601b2121c005047e195c5928a6901de033c6f640ef847e195c5c2406d82ae242c48780ef121a15042338445019a217c1bd8005047e23046408907191a159403681cb0c7e185431d824304ba2e12121c3f503d1055e4878243120a119c06681570b16184c3c78b848487106415480db040f08fc4878657170a081c5924005921e00144848115005600bc4188b85164a29a41218ab11be61654006812106c1001611f80050035086e11f801b8cae244a002c64d000a241406b8a68800b00143268b84800b106432680310056009c01780b5121e0924151825301b6159426684190002188442f88c11216080c248823f144607a40e58005189a2adc10d89068003000448a40058396080c51188c104da193400d800b121e20bc48088fb0f0e1e444e7872910060a2c16d8b25036a10ac6f9857b03ba0014529891484a7034453442498ab22c8a11fccc919b6243c3408001047e336c48786810d421a2c5928a690dea02640d387cf00ca31d4124800d06b616941e38821027a0fb45c7424999b6243c34086a1047e1a2c5928a690dea02643e78595048505f637a8099034e05f43e742438406288c21541af8922190425483ff02e203b43cb8b4305ea0bcc0bd879d0f2a1b4c39a89c715c203140d7423f921e1a2c5c2423993e2230211bc7c30ca108ae2798aa9135e2a9c0df87f0841b12a422041ff8b7213c20f5cc5303ea0ef20e4c27d060e0aea0dec6710cde114416d83070946241c62b88c0834f1bd404c80d70f9d068e0ff82b8833700644bb802910f503360cd80cd0456069c01788a10392004c0d181a501b22e1416188df0cb20afc0908044819b00bc06680d30f9e220c0de8d84834f069c0df81eb114200bc10641eb8386069e01781eb0362242c50d885f034e23fc05a882f1202065c0de88a112220a8c460826d148a1c7c3938725139e1bbc4e58d0f121a127c5658373120e03b46ab8295044a07443858237020e079c0bd8072846f2ce45c241a79222069c115c02f038606fc450820d8f9e033c6f341a792160dec01780b503620aa415188c1148a1c944e581a701b2004c0f5c19b0391069e01780cf0f9e06f40d381a51142343c486849f0c460dd4205861e83af280c483419b805e06f43e780a90156033c5348881057e083432c4195815202ac2d9417987460eb42d841678cc619a410f8c62829b12a421b87bb0f3a23fc1ba8ca9140631cc486816f02f6053407f843c829b188c40c87c7105e23ec303860b08fe198c2db8a67076e0ee40a6851312161554584414d8a7a1514636853081ff03b412240fb81ae02ce06787ce8133033c0594079829a203a028c0fb150a0c4c592831300a229a203bc25d0aca070c2fd859f0a9213dc301838f013201dc0ee819a80a303fc07d81eb0626040c37a817908ce059c0598db9000e07040328df318ea014400681f90422096c5418833010101460e080651be6001c1ad8051104204f403c808082fb0704032842b156231d42ca800c81670a14059417983d61bd407d80ff0cba05840b382cd10a21bd40be800903822d3c217861d081a2fd40bc855c82fb137c2174179950607e40bc403580ca00d449281f90421059e06b80cf1b71046e2cc8b0e81ff00a46aa40fb83d600a41898103109a25cc11b8a5f0cfa03ec0b380b5017e225c32c8217081a046c5178aab08ee0d5407f862d0b26187c0be806104b6025408f87d7037a2f920bec195010204dc05781d681ff00a44b9884d020603fc4aa86f5024220f41d44167846e297c33e898d03d603ec4c0867b0206059c46c8955060e18b413e8a6316520aec05786590456085c2ec8a9882cf05f4014897302ce0b6c16e88f5166a213432c82170596225c69b8c610242250c3fa40fb92aa36d4478827701f5085e2d68d7681fb173c3148ca50a6a2a0c11c80fc83d729945428a5a80db19740b08681189d00a600c802900da26aa0e9c1b9194501b6014801900da0a8c46e406d805200641898ad3059222f45de899b1886264431b89a702fa031c49a885300da09b4416816701ca03a40e983190e961d343a889bd138e2b3c3db8a4507a22e8408681b504d61ac435487a70d8e12d464c804e83a700a400c831315a6310c4c880c702fa01b441680e902ce09b416488bd05822ef44cd8637134e24d44b288530492090c12980730e2607c40da819d03a60a2a08dc4c30235075e31681d7061a0a620cfc19f033214520f2c4b9185905e612d8936812b04ec04a8136805300a45428029058223d416488b90596225c063806d19b223c44c680fb02fa09dc4c0816711b20c1c306416781da20b207dc6f5109a07cc6ed8217075500a601482cd135229946b982cb11321bd406389a510a201b408180fb131e05f415188db105a0384076898302f215a40dd84610cd607940e0806500aa37cc0ee81e9047e096c580808115061d24262811902ce273c58386bc83cb1bd461787db0cda) (ReplayFast.packedGroup 6 0x1c5214335800e0cd2128c00704a10e8600383a08897001c51d4447800e2a0a222c0070d79110e0038a3c8103001c040407d800e01f2214c2b1062a148220ec1d505c1050e256814309b1105622b844887eb02fc62243ab800e10643d58d9b0e05036e003800f0fb20c4c1d083a90756197435080db04461fa206dc46901b508de643844e802312442a2833f0b0a0044303860b046d0f2e2938570846b149c11a410b8a4e042a121c3cb04850fce27e824287df1bc412143ed9a16090a1f5cb550485032629380c887cf345c12143e587ce090a1ecca5704850f56704824287a7127c12143cf8b1a090a140c28104850f1e25882428787147412143b98aa6090a1daca8904850ebe57f8242873727d412143998a72090a1c5c38b04850e4e4008242871f2efc1214387948e090a1c1c54904850dfe5b1824286f32b2c121437791e6090a07cc0f904850dce59f824286cb2aa41214361952a090a1afc54d04850d76527824286a3284c12141d983b2090a0eac1d504850d161b982428677174412143198baa090a18bc4fb0485076e0ed8242862b152c121430f8c52090a186c62f04850c1631182428607153c12142f78aaa090a174c55704850b9e318824285cb149c3ef41dd8a4e0772171c53b04850b8629a824285bf14dc12142dd8a62090a167c4f904850ac627982428527149c1bc426b8a4e0dda008c33f09221b6c4af841e801f0064028879a800f001c42a801904d620c2003c84d0022001c007826b0f9e0144154881c84ef0964193427386de1d840e840b782f602da138c0c3186109ae153884c84d30bec395424384862674153894e8487267432b868f0cf2090a131c6b71412074c5d1425d94ce059c2f9412f825e07aa12bc64509121942129c64b141905ae074816b020d09262498a4a8487268400c890c847f01942e2422b83d604e210dc68f0d1a2a143504209972e0d7c555800c840f034c09e41e18b0a151428941c9869a33120dec54503670014488401f81da031c13687870f22273c3c987290d86355c14a8b0b0516042408381e7044a007c04389dd00e60dac3858bf881ef104c07b844e82fb048409d802d00ca221a0abc1cb1005041607988a081b70ebc00b800d002a0cc419a842c819b1e4c4068824815b157c0668a6d054602b4621810a819b033430c8cb0819b0d4c52480cd086902b615188c114da20c41548a1310be2ce411584f30c4623fc00283df122a17844188aa702ae0da41ba840b015a187c16f88df05da03bc373876501b61cbc4078b07094631cc0828c6706720e0a0abc4f30c4620045bc81df0411042e47f86a1122a2424002890d06ee280c6408906815b1894146865d099a1a846408377000a178422c86f10d4635ec42f88ff0816240447d87af0f76203439486c3015a220c0ba80bf020e330c086804d02160bcc5618a45036a06cc4858c6b1141042e070844d094620344e7826d0cd20a442e08273051503be17685a281b7001422c840b0c4a1ecc40980ad110605d405f8966815b193400288310aee01fc68588df0b6e01de3258bf080db16ac2cc8b66800b08fc00240438d1a19e40004005921e286c2b282a310be0014460863900ee23fc03688e108d6241c4848905018e2b040778657148a097448981b100860ba462640778cae01dc485820714d101de32b8077120e286c4878565000a0a8c460885f164a02b4266846701b62412056c91306f611d40568a6881fb01340bd810a815b0b54056890e80ef195c50d890f0aca001422f82a301fa242c03b8b8481fb286c4878565000a117c4848459120a244c248885f018e000415188c10c72140455b87870f221e344e787930e52272c1638a4505aa237c0778a690362288c55880fd0dea24340f087890f9e15ec21540db984e036a08ac0bf191503ce2cd80f280db243c2b184610552001611f800500da18fc30a8621085e000207ec5cf07b206f45b340db84da0cfc063882f12020ffc55c80ed180a1e1c3c8804d139e1b0c6ab8295020e079c112818080db133403688ff10be08fc002890f105e240463b8a190c7e241c48686150c4e2304076826d085e24140638c7918061e740e786c30e6a04240838d570cae309c0268141030101b611f8005121e01b46988a7c80db0a8c487806d1182241442f80c707de111463b83990722241c023833901da0ffc602406d847e243c0368a7d18aa302c31389071182006c42f8909121e0b5c4f882d51106237c056c8a1144605f2036c001047e02b2021c0c701da2b14505400595ea04540ab810300da010c47f8005047e243c41883ef01fa090c06e80db015602a427381910d7903f611f80fc822b243c02188ff047e158c03680ad8cba302a036c04311fe0014235847308e21184482885f120e037400080ad015201b4251821b0f0e1e4c5a188c1022a244c16381c911bd086e48289091416086a0f2c2c311bd01b60008621120a242411f890f0b9601b450589130ca612145b3406d8c4208fc3c389cf00da03f646f82c7003501b633982db060e3562021c2a300da010c485823f121e01dc077404385462304280837b000a03f4486837703ca092448382a91902037406d80ab0c4208fc32b8b25008603ba124c541047e0dac129824915e9094e05a87871572090c482424981da1e4c2d08c5d1b0211020f2c06d02ad))) (q (ReplayFast.packedGroup 6 0xf2424243bf85aa26a2170c7270e4a1b044e58cb285430a8443b8d4f003201444d5428784fe268a12dc40f0669032e065891d088e0c2418581891631094613f8d448337066c32b4125824a0af2115c0ab050d082e0e284f883d7072c1478c5105c1021e158851e805f041c0438108800f193416382d719be23e4003889a804f0a1426281230101001e37a8007074a0eb40fc8ddb0f3601940e08250800f082c0f58007004e18cc090822b00c2019423484c4804f1bd40338139023a04643cd802f182a009c10c81f5077e027c04041eb8dea151c0f58131023a36fc12d456b8922031c6b48609106e2b7a24fc479188e127a000c0010cad11062b08a48887706ec22444058876110420280eb14cd159e0f384fe8acb0644040408381060072264c04913fa2df21d1c3a3075a16ba250c4a109921e7a2b1c05703d11576482801912ee356c33c86571ab5025609080948ab3120c1f444cb82de132a2abcb971056005220ac30d081610522aac3490eb61222027c755009d154e0d581a70c7d15460c08905015a101e31e865680970dac1ef876d0f0a23b421f84410096101c25586b108f5060620c81738086195a043c087030103e607c817284c703e413141af81f206ba00fc0f9003d153e07c8bb082cf03e40b3454d81f2271200ec0f90039028607c80a0826703e4099454b81f2318a2a4c0f90aa105b607c816c8a7703e42f1453981f226e229bc0f9198114d607c8caa8a6703e460f453181f22dd2293c0f919a1147607c8c6489ff03e458e40e781f2039a272c0f917b9060607c818089c703e45e944e181f22822266c0f91765132e07c8be8899303e435544c381f21ad225ec0f90eb10e7e07c839e897703e435d44b781f21b5a24fc0f90da501ce07c8072891303e43b9447b81f21ada23cc0f9158511de07c89dc88e3357c4b940438d1e010a06dcb67002a005c00680da81b304b406c41ff81f21e9c3d2875f0eb20db40ff44638816305a20ac3450829075618b81d502c909765f5825c807f11ac01f43cf879e0012103c18b040d05562c4815481ef118c07b40d588da0352000c6930001119e26686a288bf133434f445d899a11e222ac4cd08ed0fee26686a487e7133435343f1899a0fea1f4c4cd0991061e0c384c2879312dc26143bb88aa130a1c9c45d09850de627284c286a30fc4261431189c6130a178c4e109850bbe25e84c2855f12ec261429787d2130a0c6c18d098506460c884c284ff1a7426142438d36130a11cc689098506ee22f84c28357119c26141938326130a0d3c68d0985066e34a84c2800319ec348800082cb0c341a282de829b070c121410b88e2130a07cc95d0552257415388671202006402889648133319c149400b8cb223c461040018d4200040cd80191356002c16682c905820b2c5698ce711ea226c32c88f10dea02642cd86330f36035c0be40f38dea127c258400b8cae000400c8ad280031a84261891110be245400080050bc2002c35180f312160a8c2af88c104da03e40858ab308d60a4c1e4863e81f30a8c4608005060a0d441bc8459120e0dd4076814d07261cd459b40f38016244c48880050b0a245432085e10d46130c350800111f620bc42f890105aa0a8c46080f306f20fbc47f84590ed20f7c0de890709121254254817101da053460882f50d8603f453340f39182130c48a8005105e240408585bd0a7e06ec48384a902e22e6c60882f3142902a60eb88fe8017193448880050bc2130c000891500160b0c16988f51106195c32c863d00fe03ec2588a7b18b610d430e83fd0c2a103c4838339152e1f3c254835511fe0dd41ef89e505ee0b72005c4c3122a2444002800111f620bc350885f1142002c05488f50c9603cc23d8bbd081a195c32c890b0c7a15ec21684b1146e0ce406480f90c3e09fc460823905da241c14b83f281f3192c27483170b7a14fc1dd8513055e0bc417787bd0f821f940d540c98c4e189406440f3820a1962064c239120d02a60d3865902fa03ca005c8a10002244435088810cb216a42d680f3081a195c31e8963145e10b423480d900160d8c65b80a9057e0aec0fa81650622132c31380f90192187a009c1e7199d002e009800b01b10946128821084b7061423a84651a75093e12d824f010113f618683451605130e2618909054e263204ac095088a04da261c2cd098513ee2db82e289f31584557439b85d20e6a279c4f7066d1276158861e84170944232820b023208aa0d0c49d0d320682278c305062e27ac09440f7868a03da273c45706b9137e17985c115ee200a0b9c10d021205cc56144cf862e133a26bc275151607440728bc4899f0b9c13f861e898f1f2c47544c588860aea261c98d131e130c00c83f71211130e4c78a851321130615382a9121e21d400c8051134d07ee0268ae481e30a0c0fd80f08253004c0fb86f5025104be097890e897312a4266817101da0bcc17a8441087a02dc1e683fd06f611dc216429985ce0a6225ac40b061a187a097c3f71345029e0538802800f001c097422b800e08aa0bec00702f907ae00381ea8307001c0c140ef800e03ba118c007046100b6003802c8963001c2bb449f800e2fd2240c00717c111fe003870288eb001c6294473800e2f32234c007110d11960038ad488a3001c3fa4331800e0cc219bc007066d0ea600383a8889b) (q (ReplayFast.packedGroup 6 0xffc27c400f802e003a05dc40301761082057c347015d03161a380c51449003e00a800d001e1f62116c233045a0162204c3ff0eed06862c281a086cf103c3e74095812a0d9a101c3c10859070e0e184088007080c001447d994e1022065c0cb0811071e0e3840886cf0d9c204447594621022232c4f1081104a609484088017002c204424f849e10220a6c14d08110f1e1e3840888b72c9c20443d587aa10221d7c3af081109de13b8408847f08fc2044195832a10220bec17d081101b60368408846308c42044035806a1022228cdf30811085e10b84088237046c204402d805a1022226c5b3081110ae215840887af0f5c2044149829210221f2c3e508111106478840881c7038c20444339baa1022218c20317090e0e1c18408883f1bd420443a7874e1022207cb3508110f166918408871f080c61441a9840606a21c5c7f308110d764908408869b119420443419292102219ecafb08110186030840880bf017c204420f841e10220fcc1f908110cce2cd8408864b1664204406580ca10220fbc1f70811096612c84088403080c1004215842a1022033c0670811018e0318408862f16ac20442fb8b5a1022109c2130811086610c840885871654204429d8b5210220e0c1c108110a6626089a281070b6c041844284d3288420442279a2a239a108c2a9135507d60fa840881ef089c114880280f3053c03c405984221022029c30d01ee0d1402c82e903aa014c22642618c8e2fba003c64d000e2b4a079c0f30811024e049837084bb273c40682750cca072c27d42218816103c12d8375071e1102104c59f0811081e30b8613060a12d44c042058bf208842f8412585fe04920fdc3ff01da297456c41c9977a10220e1c3210429069600b800d002a0cca0d1c6b105a105fe07680c702fd065e31281610032241a0c3c0c709520ffc0b880ed168609b400f8ac105ea31243cc89ed0516108c5e4853b174205ec3c188130a1e09720bcc2d502d3070c20441418956050426d415f895636ba097c49517d904ae31281bb0c7d0446591840882030ce43128459081610c207dc4910ca1039e19f86410b0a1b6c328860b1afd037635f8c7280970dac3b681fb191a03b40e681cf00950356130840881a70c2415c40af89d60cfc1a1816c81271d7c2a7404980921372035c4a718b1012623e84da808b121c20f403f88021532004c1870ac9000e0228003081201244888945007e21dc00488770336338c4d58093130201ac1a9836510562e5c09581f318c210340d284cf11b227c447a81211155024e22b8ae908160d742678c6080d710244cb81b710ee066c67180011356260404988f500d619641d2834d01a6035415c82bb152e06a407380af016a0a6446c80dd1489039e1a684351092186430a838a81bb1c7c39387930dde1edc25c40d58506318441040d385b60bec0b888d880d7338c4d5819b0cb216c42b9826911b201ac16d817080d70ae40d1806b0c3a31841aa8432812727c40f2406b8572068c6308450807f01244888003128a011422d80d3040e062c0e480d5053a01ac049813702020442004c659128a066c6718001134626ac425892d05362364004899706a632ec01f8aa0809301140018409054e195c54289150aa2242c47f846b000a23ec417864d0436069c42f82a3118200241ae890713e205c446f82db00fe247407d8bd50f9d00262de8b871a1e13ac297853f048e090410287bd0f8e1f041ee87c9101a05443f288eb02ce152c2f584a5001100ae01580dc808b195c482868f12e500262de836d0ec61d7c00480490be602441ee84bb05ea1472004c5810b1e2e5462c84888007000c4b982a71209000e022858b000619641bd86570d1e039c0048209172e04ac1ac8d75167a1022095c209172e2aac2198557002e0cd2073c3c1078a212421a82070aed00261bd86570d2605e434785b1001210cc21a840b054a1152004c56f0ae60dec32b868f19c610941b1813d0276081c004818508ea0c7c192815f0256350413486170c3a30e44fb845508a609ac1b94003808a0fdc06780d70fae01142c5840900060b0c32c865711ea0a0c4cb8cbb063a34da001cce3167a06dc280819701a602d40008659050604bc2bd83df0a8a146c38f87270e4a1e4c37789cb0f06000c0b48d250bf217c419e8341062e12d41238241109626ac43b80e71301146e0db8a4503cb0a8446c40458812011448880fb0c9a001403f81e4808b162c2cb80450b2610ba0b4c1b70a35011619c837b0c9a1024205840d0cb2195c2c689070af60114485842507be06f40db851b027a1f143e081690f6e1f9463985f9095233a44884597886a164e32b863d122116364158b9716cd162e0cd8657034e24422bfcba10a9915de205845483470a0c0d1457185fa0aea2accaef011d05460b782f502a10d7620584fd145e0c341ae415181d20514256815082bf057c2ac437d8e1211ea168c6430c8a1222047c5f306fa17c2046c08d011d09e613c82d08967198c33282f509650d76205845706b910162f985f1043e0df6048853881cf16ec37f840506fa039c08441d585d20752220c4f708810d761a2835d0ae2279a2bac4910e3e1e1c3ff8a451a8e2c5465a457182c60fa22a3c01f141513e600f8c3a881322e415382a91142216400c805111790fae08583ea8147028c07684088793) (ReplayFast.packedGroup 6 0x1bc48382330c321044036851e8467046c119834f07922d9a119c525079201b2037c26d018e10dc1ff801f05261dd458889d70672193c3f783970dce01ba106c145055205e4043855f054609ac47f81a708622c94613891310be20bc460820d09d2184c30c8233120e06ec0958b03046e112408e827d862204da119c26d018e0ffc00f80ed06d62c443278cfe834f069c32b41458aa2244c0bc855f05aa309c592811b028a0464090824f00da2d9c0d7c06704310516154855112262c94161890705aa001416588ff07be021c135885f035e124406381790abe05142de864114220a8c10684a31182186430d84530aea0aec0708a54828b1544592823304fa051415d42338aa22c9415489130586241c61382d5010e0b2c135885f035e031c0bc855f118215d44e7820d0c32186c15f82bb04660b6c0be8081101e093c03080e10432114c0b6806c841b10642908a4107ae008c018820c8597154448982a902f2021c2af800105aa309c59282c3120e2d84151823f05920b2c30d82850506082c3e742cb857e0aec11982e502fa0204127856285930474090806d09010b0e42f882f0a8e09120d7c8fb105e05840cb8627035e23020bcc1690aa210c2043c55105860ac40bc820b060a157c000808708520f04164834508c20d7c0ea83b903b21f3c2b7841316ce08c40b6844885930ce4154885f018e20bc4838a2b003e0912161c43102d105e62a8891302f2157c2a88419010e10a41c3802300620834117806c841b244c16b8b25024204ea0e3c161041a10ea0a4c369068a359448341358546230407681c6825b052411140f9817e03e2034c12d00d1014609a8050827304e4028413b8276014209bc13700a106460c88050830b0614028406180c20142032c06500a1035e06b8050831f063c02840cf819e0142033c06700a1048609080508233046402841318262014208fc11f00a1047608e8050856b197422f423f8cba119a11cc65d07d108c632e85da800f19cc00342238ce2001a10dc675000d06861778006831b08e400341898bae001a0c1c309000d05f6185800682db12fc00341538602001a0a4c5d3000d05161838006827f1a1c00341298cfe001a07ac685000d036e187800681a718ac00340d188ae27ca065c60b02d900be5c9802e801310c400440c98c82068204ec28308c9002e0058160809f0ca42aa404588020112010c021009d026e0648160812f0bd40a24095850604a203ac4f5031900ee0008d8c806b088c66b402d84462412014c92d000224a2007c00f0032001a007c035005a0b2c02882c10592196419982fb001e2a1401488f5083e05f406780d7075100a6111802910ed00d601682cb00a20b04164803500ea018447a803b03f20ccc127821480770b2c028803503120b24030802d058223d46a4831300760b2416082cb00a200b401a88f50196062420f8a85029100d616088f5005a0b2410d82cb00a2034401682c9062600d409081190102034c01dc0070882036a01ac2cb00a20344164841f02060aec15f8445088e07d40038081087203d411f83aa805b0b2c02882cd05920c4c592841f006a3674068803b005a107c08e81190fb6020403281f5030500ee20f8d9d067900d616482cb00a20c4c592841f059a129409f80950fb6019411f813b02a608c404b809d0136060c20f813f012a1f6c0328c7503f20adc15a8bd900760f1401a4231883e129409f80950fb6019409d823f02a60b9c0404095850a025209fc0d7019e1f6a01dc23108b604fa01cc03900762bb441342af856a060a02fc075049e017c0e0821884bb0df40e840d383ea034a111c9730626157210dc3330cb10836157800680a711b4029413d827a01420e3caed180208320c6c325038d062e30a86190c960972087c3ed083a0c341ba40d1850a0a0c06882a90fad034650d82c900ca03440878135056e36840c1c24f03820162087c18307ce062c218818b0cae043c10d8910821f043c164843308820032087c18303fa186c08785790312062c30b8223000e111c606818d0cf237dc199418d830607f40c48223000e111c0c68617021e303430d857903160aa416143e780ca0b9e0e0845085870fcc21882c2845f0b5448942238552062c140410f830606340c585cd0ade08bc2eb800705520fec32b810f0446244c16a842a8447088c6aa428180322442087c61d0506043c258422d834e0faa108c60b0a06108a0a7cd290a9903ce0a7808e80132c940048a6880ff000414c400b803223fc5018196800f26ac0058007080e26b2005c281042225dc00389ad135600044d382c905820b2c47c8051001601fc20684b08013107c07984b104b6035c032823f086a0024019822c806b035c01a421185ce084443d42e780520a0669a89aa81f305ac07b80f9193a11da110c17b193a0432001c2c90005087620f805080070b4c001805083b70f9c18181db05620b9c1408aa70441064e0c9805081ef03dc2f9821d043e200a093c4df0a7217e2091c2710039018e14282b9057607d4093812301020d74127806304310dce20584e686770cec0fa837280a3225c15482a710ae220c028801911351086375810c800317841538005084200640008ad288430aa425385e1054e00142108a6a894f0a9c2f080050d020b2423a44a590f200a44ba44218bc20a9c02880048807)))) (q (q (ReplayFast.packedGroup 6 0x6ac47f83df00e20a8c2f888c10fc2273c576406d802200b423588ff037a242c005822f00d901ce15188c100e62bb4112880e80e7007403882f7060a0014008802d035611ac47f83df08b20dd43988783040a06f448582b100da0b742db82410be901b600e8011005a1164235837507a60bdc1588aa70f9e0c140058913029a01b4163899511bd01c60058913000a16141e7890a808703ac0b784ab01b900761518011005a06ac22c8907000a11ac47f8a0306d6150c1ef800b122611bc42f88fb105e23040768c8d00960f840e78733101e007416384fe803b203c03c86bf0281002e008802d000a34ac03881a7001611ac22c80a8801700740058071002200b469581a70546286c0028d7b0ad223fc63d81d6803b002c0388011005a02b4695890b0546230450d800500e6241c205804311be00741358c7a808716f403b8819102a1cd43be838d151500760058073120e01c4008802d015a34ac0d382a31436010c00e861b07960ae415f815d13ee0344241823880870044016840b001602b44858071034e010c0db865918b6258c08280cf08d204843e789eb035a0afa039c071002200b40568d2b034e242c15188c11436217c02181b7000a14fc2de882f095205c407682f505e603343f08558801701c4008802d015a34ac0d3890b0546230450d885f008606dc00286130c2e065c005809b02e215a446f82db003a210415c844102420e2a038c011005a0c1417b8553054623041368011005a286c42f8d2b0aa2242c41780bd0dce1c7c3d787bd04e201c448380ed095205c405b82f505e601cc32c86570e1615ec31e80c9079a11dc09a810903a202d4277819915e1032600880bd0dce0a8c4608a1b10be01c448386590af634ac002817105e60bd43d784a901da02dc3f08551121620bc0de83df0bf2000c29c4071854600440168a1b0aa234ac22c808700e102f617b82a3118200440168a1b10be34ac05e80a1013e241a050c80d0f26028205ec80d0f260bdc15188c1002200b450d885f1a56154432c86570c7a02f448380a181da12a4050843d0b6e2dda05ec40b0406118a050c793139e03b4254817103d62bb204fc46b081613f462d408788160dcc20a84fd02c628bc11c406f88d62aea021c657054623045b58011005a286c42f80050086241c25480ed019a1ef45778ccc808709b4146840b00862d1c145404389d614fc38f87250f92272c475851706d2040200ec011005a11ac50d885f003a18fc0218b6b1c01010e008802d08d6286c42f801d00de241c021824480df0044016846b08162ba44b1861f01560362021c005005f12a407680cd0dce045200ec011005a001430a8161032e189c21784a9118202d40768c8b019a1b9a00dc479101e079c0174011800a01bc4858419002216140214011803623fc417824500de242c50d885f0806241c002833f037a031c00881bb032e09b447d82e1148a0f440da801d0f7a1f143b686c1187602f41fe86070d721ab43b1808702560fbc6bd8b2d038d021e0dd8c931ac62cb4271837107090076037890b048a286c42f80c7003623fc0de833f05c229140da826d07a220bc2018907000a00440dd819711f632cc3c487870f221e341f789cf0d861dac3c18c93028a007407b838508f2203c023c2f5005d004620c801b11fe01bc48580050022010e0b98912803b0da419f87890a260bdc1b884e90eba0b7c35681cb082d006e12282a904da0014037890b0302244c2c2801b0922010c47d882f10be031c2a382c713aa37e4483872d0f961ba43d88a75003a011c148880f039603841b04047818e12442c289d50f6229d43f186e90e5a15ac0da826d1bf20b1c0f384ff043e08a407b82250bea143c20b83dd0346285a00ec53f09d600744d985668087006c2b4806f1216106400288fb105e011c489804305522d8442f8907030e0912023c01b000a01bc48588fb105e193424885850c82194415487ff10162014403880910be2034394878b0f061edc0638add02862e8453a8a17011210c42878a67080a199200dc10b0ad201bc48582a90546217c46080c704da021c050801b008e04641278121023a032404a87cf00ca0b9c040819106a2027a064c055012a1f3a00dc005028a18fc60581970192006a0a2c41900863802050c005036e0a2c39289cb1a1e08b411740878216237c04384eb045a30da043c8df04da106404380431649021e31f8c0b032e192c1768408808f042c15188c104da0aa442f80c70ad201bc48588fb105e021c48383ff003e1dd45fd8339028a13ac1498397008e2bcc37389cf0f261fbc56c8b430c9e028416d84a3122605845b58006828b021c48383ff0552217c417810b0546230400f8775067209b40638569060a08b41f583af1226324c320814502920e5c1c88055052e0de417887cf026e12140ca8b66829303b41b4814903f61e7417982f50d8600ba0a2c26d0c32187415d82db06fe0da40fd408782160a8c460826d055215a4037890b083200143128b610086324c4898087075e051430e841308220cd422683c316cd05161a284fd04fa1122043c5850c8214fc27585bd010e2cb43de87e10ffe144c2f8865106720f6c20d83910ef20da426340878c3a0ff415d877905b620445b8406f905e157c04381790552217c0a281a71226309c5928431041a0b2408582a31182) (q (ReplayFast.packedGroup 6 0x45c36c40bd9942268a000c0bd05aa000205ec059003206cc055cca10531021e4b989811a4e115c27e400781a605b40034075821a041c02680ed01ca12dc37d405981fe0b5c02c406f82620af202fc0d70fad0166079807501fe193405585e1017a042c47a821d00be06140c783230642020403781f50c2e0a1415e8087026206240e180590b5e07041d0405f81e6087403a8259054e046415d806f05720474090806103f21f5c0f9825f00bd046603a80f304b2087414287d700ca070402c82b70271042e16380fe815703cc03a80ff053203544ab8153027e02ac13b8617031e01ba024c10701ca11e4358822107c601242a7410987fa0022082c29f054104061a0829881ff01d407a86570151031629f84eb148a1c9c3928ac10d82272c0448ba1174603145c8848881eb03d409489a8800326a400089a480f3061403c40fd8926030405d857e81e701d407982a7077d02ae09f815301560c9c003815900f103ce03a80eb8252195a070c1e508e2291206ec477093d034622a8c18816701943eb4085815e109a039c18d010a01cc05940cd80222e9c09e40159096260446c801512e5032612c80b281530a9c4d44085831a02a40038617010902f60a98956816b0a9c6c840b383260c9a03ac00f003901be03a806f010102b63268b248157060c09640a98326054c12840a582de12b450740a3932e003c153890a813b0bec0d7409b8242004409c84430133083c15e408782a6088a042c21b0572001c11a80da80f7131408c808080f3063c040407582fa01d2037c18300dd01d608c82ba80e7068403e40718532265c2a2894480df07d415c406d8826082c19a405d818e0ffc07681fb161605fc3ce8be30e521cd41a58a45052a1d5c112870517f1014e142811d0575005e22b8053010d00561ff801f17f5003600681a5002e005419b82e280af115c043404f97320e52021c3ad00f6080409240338832000a016c3ad02420e3c26282bf031e08045d58136803b0014488400b87ee002a008c0610271002625180e107690016004801d002200b421a800b0012001400e8011005a10b46138b250862027406b825a8013002400e8011005a00cc018835b145e2d9a019c0330016309c592843100e601c2019c00b003a00440168c3901561f3c1418b2480130014182800b002200b41d68033164a10c40044033874a001400e800b002200b46138b25086202740fc803306aa01b2019c3631832109406b80330c3a04f402c844b057100160058011005a309c5928431000a033c06b821d0f9d00160058431164a0014485801d002200b46988a2f00120d6421a400980ea025412d88a4800b002c489801d002200b400280010a7e13ac2c280430ad200246058c93009e20143e08513067201741d8805680bb001400589130b0a13ac29f804f100a1f042898339003a010c008802d0546230413682a910be202c39482710ffe0dec47d83490eb60b443f783fd0859013e00480430ad2004400e8c0b19260a8c46080050016244c154885f06f61614275853f000223ec41782c704ae01e43038643014616fc03789cf0f261f2402e809b0a5a07340428cd30a2606e40274085873e28cc37c826d0f8e272c39482d704e2153407280a5101e051c08b405d800a23ec00080110016244c00e80430ad20aa442f82a3118200246058c930b0a0b1c12b8079014616fc136853f05aa13ac1d8849507ba309c04c83390a261f1c3e287c10e521b843f282710bf2021402e824b0d9e1c7204cc009008615a4008802d003a302c649800100ad01be005891300f2190c008802d000a010c2b48585001200746058c9304ae0a8c460826d0a7e0aa442f837b09d600043de806f0a260ec419c80578132015a051c64304da0dec2c284eb0a7e028c3f0874300dd028e1bd858509d614fc4e787930f9226cc294836901360ec41ee85f10fc61efc289833900af0e5c1c8805707e1026e321860705a20e7c3af874506da355c0af82f880f30024008802d000a002c48980430ad2161416388df003a302c649825705462304136853f05520b5442f837b09d623ec0978651093201e42dc80210fc21f8c3f787bf07fa227a03cc26d000a002c4898585003a004401688fb091201bc4e787ef07fa028c4b1842f101e033c16d836680df1c7c3de8271009e144a010c5850ca204bc12b82c70a7e0b5427585f107c6135403786e70f7a334c289828900420432037c53f0be613ac4e787c901ee14ac12581cd0e321c3c58d84bc8013002c489804305aa0b1c00488de809716f43ff88070f9220343c189b3175203cc5b8400980160044016801d00020024613823f00de185c30a807312c602cc217404384d623fc002853f002200b415188c10552217c6408907191a073c076836b003a002c4898011005a001447d882f00120b1c50183e10086012c27f8733101d01ce0fb809502420afa038c01d002200b4036c7cf04b6033c217401d802200b422c846f120e217c07f801d000a004401681ab08d623fc1ef800b122611bc42f8459120e0dd4417807300da01c448585850546230416a82c700f21cc439987830dde1edc2fc80fd0a7205bc67e407985ee0f7c5768d5703960ddc2db85f10fc21fb43f580a10d861edc07e814109fd01c6008802d08b211ac1ba801d062a0c1415882df03960b742db806d000a) (ReplayFast.packedGroup 6 0x32405288f508860bfc0308011055e0332052c2c70119027616b808d80b20124020801d054e0164024804100ea007200dc0f700363274046810c8123028c0da805903a61ab42a6854f0b7609845cf85f10122138a047c00100b2028c27585bd1366023a049c243050d022600c801c80bf0874012805e80eb066c4d4405f827a10d409b8065023a0cc2024c00f009203cc00e4049803a000416b82c7032623d4153803f843a009409b813d023a02ca012c0cf00bd002602c8041003a0a9c004401387be028c2a2826d0b0a0164320800109d616f44df804b18221f843f687e30ca2095c25687c90fde1b0c3df84d11366334c1448074801301640048641025a028c4b981e50922004c2c280fb0ffe202440687b7028625cc43b858501f620243db8a75092220143c580b9100e1e0c3e087ff139e212c496847104da02245d0804901ee098a009c12d10ee07944b9884b125a00240518471004a0cfc0094025801225cc24880a3025a21dc0f2826d1bf20164425892d058e190416b8471142e351c2c185910f0e1e44394815101c206d42838bc301a5004e24880a304da37e402c8641002606d4288850901f627543ff880b100a1cb437487b1102209e40a8878b004a074c356817b08f6138c053401380b2124432080a30ad633bc2c185050e5a204400982f3014d004e24880a304da37e402c86410686004c0da851101f61ffc3f78279007d004e2488641049a33bc37487b11022004c0a540498092285c6a3850d106d0126287850b0ad5002602c8041003a0a9c004403d809a05ec049400980b2010400e800104b204b4051892d109625cc0f289a910ee00f4650829900120cfc2a280df018e09b40248487091e014c05288f5013a06c406082d90b7602ea060c0a300022d1416c857d01771d0429840a587be2e7403b825314ce13440268093821a2d7c1c44053818e20644088729138e1efc29d8cb2809301640518187018e0f7c2a2833f00022adc47787870f221e343c5804d139e20340a8876b0f061ecc093838107f2024a004c94505d20164020801d19420a644b9812d10ee0794425892d0146031c136818713020d140048493021603046fc8049036a029404480530b7603f2052c1750f221e2c36187b307ea04340bb80e51c25014e02c880d00d6028c0da826d092637e406380011706022405d8adf09ca182c07e81d30cca1c5438882f303e101262498175018e291467787270dd21ec436083f509b204245c1400983ca04b443b897300b2010400e8ca10532212c051892d030e26041748009009223d2004c1e5025a21dc4b9884b00b2028c496818713020d14186826d018e192c176800906fe1b9c38f87870fc213a40708089174214ec0da805307a20294129826109a22d6c2a640a58c96206440887350e7209ec17584d70d5e15340f782b280a7028c0da80c7011201643258df9014a274c21381d30a1e153411085bb04c214dc686404983aa3284000825900b202740e081df0fae0494029403d92e604b443b89a903ca212c496805900820004051812f053216f402483df01be0e742be80c7018a14c43a082d900b20bb401e40c5814601642de83df073a15f42c3833f0a7e13ac21388ef0f0e1e4402687c9101a05444d9806b09c1012602c89a9025e0a64020801d025a21dc0248972815f0204042c1f50579012602c85bd014614fc0f2884b125a000412c80c704da03140d881b9036a021447a809d02ea124c0248b83084e2e8427280af0fa61f2436187350fc203e2024c53f09d61e1c3c8878d0f161f2436187830f6626cc024408580b216f4051853f09d6192c03b80851022205424787790efa032a04ec09d01c607cc32c86570646026a042c0590b7a028c29f84eb0c9601dc4088815138e1de43be8084825f0164020801d0d26000423a412d80b201160208a1a807b028c275833f0a8201642de83df187e0cac01e839d0afa161c325822700ee073440889c70f7e09ec022814e82570a9c4a2412585d205941cc82cf047608c208cc275176a097206bc2e907260d140ea839b072e104c02a83348003016400c801d054e0002027c25503b207f418c823c80030b5406b8059003200744b9804f128a000405181b702aa1f1c39482a501c103fe07f8058822f0ffc02c80a315b230ac0fd87770e5a12bc1b784ed138e1d745e484bc82170d1400480c182ea124c06086e70f0e1ebc086842702b60922027c2d5009d03ce0cd80a8809f016400c801d054e016400c801d1352066c02c8019003a0a9c02780d78832000c4d440879302021c574404f81ae016402780f301ff006406e40f392e6040c238884b125a000402c80a3036e16240f280e10e3e1c9c39289cf101a1bbc36089cb0f062e8428a822101ee13343028526809f035c02c8019009e0376153801c809f028c000853f0a7a016408181b706f600642c4892d109625cc23881e501c2061c38f87270e4a1c8c4c089cf101a1bbc36087b713961e0c1a280890422002428c8339068e03cc06e80ff0bea0f6c269804e81e703cc08585e707c6198c334864705e60bd4099410b974217d426d85c10b7605ec26540ff8b6e19840ab839881bb12b412082470bd22dbc06e854b03da15b2079c2470bde17a426d816f02cd035e02c801914e5002640689cf05da094c545818b0011034e261854d0dee))) (q (q (ReplayFast.packedGroup 6 0x26a2009c05700b20184020805b0fad002e048800b00260164030804104b201dc027806d06620b5c02d406d80c2043c1ea8c950461016e067807700c2013c026825900b2010408f8137030a063c02d808103b207a2009c01300ed0006279800080bb01b400040098012017204bc1db000102460b48000811f0a74000408d87ca0002045c1e30001021e0a68000810709a4000407f8392000203bc3c7000101ce6c4800080e311f4000406f893a0002035c20b00010186181800080b30ac4000405786ca0002029c3d90001013e08d8000809b0d64000404b99760002022c111000101065538000807b1484000403b837e000201cc1c5000100de1ab8000806b0c5c000402f8a460002014c5250001009627b80008037082400040198ab6000200bc34f0001004e1a9800080231584000400d82a601ca005c38300010026280800180b20224006800100b2041404440018022002400980ff00b2022405a80a3000201640448025017a14fc008884b001605d405f80291302005c47a8019128a006c373871f0f5e1f841fa8cc3148a32b44d889bf01ca06d42be854c80530164008802f001500661bd8011001605d40518059011202f429f85bd1096006421b80290e3e1c943e4880d0f0623ac035836d0ebe153c04784ad05ea03a404b86dc8053115c205800b0206028c02c8089017a14fc13684eb04e21964574842d12c615ec06c83390456144c6578082804b346c00540018002004e07f88d8800303fc02c8089016a0164000801313521104008800b020605d405f8025130212a408a80ed0dce312405083fd05d20342012c00b017e00440ba810300b2022400989a9017a328442580a3086e015c095807107be006c373871f0f5e1f84083810d02d6330c52289b1195a039402681b514ce15342be85f08037004402c8089000202f41ef800b017e05d44258019139e006c56384210f761ed402681510f062bbc093401b901a273c00883df001602fc0ba805904da028c24b848b0cb215ec00d86e90dda2b3c4de87830f6609c452285f118e60244330808a8037273c00883df001602fc0ba805904da028c00c80410002041c086816b198603940268549024e1fb4394801b1489005e162800a80270b5c005c0590112002c006c92d00520aa41fb829f118609b4051886100b2010448d832f06520cb41958931176e19042c287bd0ef2144c0f087950a7e245c4da809f123d002e14d801300160fdc46c400b816a004c01a8001001600e400b803b0af6009400682a71095009602c82ed04de00440518b7d099220641f187290e6a048a006c001002600d4005805905da02d401c801113e2005c01d833305f615ec13780a30c9a040c1898041040e009409583df001a1c7c3b287af0f7a1f841388205006e206439a8044806f016400883df0be216ec2fc8205008200045ce8e0f006e14e42508c9d076e3412006c01107be0164176864b0002028c4e78737101a0bac13a8a8b176a094c03b8e0f04c2072c07284a30b6e00345a48113056606745ab81190a66030c01e4025854e021a00bc0590022028c29f854502560a9c46c89f1002e2602005c31311ea195c0058659043a085c012809b02420c7c04c813a808b09d40cf84d68077196400940398002040201bc0110002137410285f902f614e401b88348043018410c40138536004a00dc1b503a61acc29a4013815234f400080b500360c4c022801300fe0a644ab821d004a02540c2818f00920204221803b03ea048415e4013814613ac29f80130072306c1d9401380b216f4051853f0b0a13ac008864100820004009804b0ca200843f087ed0fc61f2440686c30f7e239c5b88ba919a60a3c2688289020d0116000801b009e01fc14c895701aa0ebc01280450129013e00d82a712ae00042f083af004a014c0c2818f00920c6c04083a3009e07d40f982bd00ce0474173847e80a7000404a4049830a063c1a68443010207d40378214806b19340208973006a195a022c185031e0204221833a8083106400dc00900230044024897300b2010406e4011802201640248044802301640248041003a0a9c0f2808d0c9a012400080590082007404e8011014a09fc53f8093051a212c43b86410146014c00d80150ca21ffc40680a709d614fc02540a7800201640248041003a08740c980a70129006e000809d00b20124020801d0326029404a8053002209b443b80c7011a193413f8a7f01260a344968641014602cc373871f0f0e1ef43f080e107a2006c2878a2b0eea26041fe83930a7e13f200dc1b504da031c659801b0836142436240b38002027402c8049008200740c980a5012a023424d848d00a60dec008826d012624b432080a30f92203405984eb0b7a1fbc29f83ff03fe12ca059c80d0f26273c029837b0002027402c80a5043a09b443b80c7011a0a3449686410146029c4c083ff01da045c21f87ef15da0bcc2778272814f0e4c1a2830d1606186430e841301ae00c4239405380b20124020801d013a0044052826d10ee031c156808d0c9a09fc53f8093109624b432080a3128a01c419f805301ce0b84246849b01c20f4405387870f7a32ca053c0a3036a016405384ed17ee09e43e087e50121029e2a680d3012e1b62052c9570119025609e813700ca047409080950fad004602c80490082007404e81930002) (ReplayFast.packedGroup 5 0xc07589a905ae0efc670800302a60004004c04101150006207825901220864031806500020cc401740039b1e0a8400288d90012001c4a28003002a106403f82d308ba280c4c0826b0cb215ec02589bf08221f8407788f5005a185c00940158156002600289a9000e2514001800913fe15ec16a85e1056a0b5c16388f50023012413b825901220084221400993520b540018419000e0a6413380088007000c00889728013024414c80190011004668d89a905aa255c01f809100f200f40988450800f0a9c003400b85a6016a003c29b003e0b4c0028011002e023c00382590122002c00a8070803f005c01186590096007c59e402380fe005a001c00300fd005e153801713510056109801500d1005e16b8016803708ac00d4017854e26a416a82a1002e255a00fc38f003e00ec01c83a8803f0014090838f075a004400f8043075201f402a81e903ba06a41de401f82420eb4008802501e20a0c03d82650ac606a415f401b8242015c0158136802f004412c8091000e087402781f30242005c17e8084802f001400881dd0ac607a401380550fad00561728562800f02440088035002d00160038005054e001e1508006801700dc0e08028800f001c005819b0099002e6a889a905ae002c003800d12ad002e00382810336002c4d482d50116021a005c9a905020efc4ab82d70082021a004c01b0065001e003800901d60132004c009167a0142004c281054a0024028800705020b4c005865900960e3c016812100e611a40298031004604ea004c051167a0a0402280b5130212a4005897307fe0ba41bd88d904da212c00a801f0142347c076848f0eea1b9c3d782f305ea02dc1e68008808b0164035830d03aa017402287d680a30234003c9a9151a26a403082d505ae002c4b98491054a036c005805910ee005416388f502a6021c1d7808b000e048403b8995057a1f5c107803106460142030c9a905aa26a4320800b12e61244043857b0ca22014152878b08e201846a34017802e00a2030c33900ed0116142806e8083048404d803d831e061422180ae805b00b409085708067011401182188027113c05882368017004c15480330832000c0054033811a002e00580330861002e020800b11ee0b0401989128017002c01e4041801600cc056803d81b601640308041012201dc1d7803d132a0cc2019c2a50027004c15380048027025c01980131352013407a865680b704a40414033801600cc046401980320a62002c00f00090136007891080270aac02682d505ae0b1c47a821d0025002e04482a50015013616a8090807b00f4027804c801726a416a800a80af048409c400b8016)) (q (ReplayFast.packedGroup 2 0x42002c001000a0b5c0c94005800a001c4a280010126150c2de88d904da21dc189800d13020dac64680ed039e347437382d705aa004c4b98471008e07ea009c03f12ad003600082d7001a0b1c47a82d5063a024412c821d012a006c04583a704321f5c033835c801b0b5c1dd895705aa017a001c00d0003) (ReplayFast.packedGroup 1 0x7801d054e00140008003001626a2001c2d700030004002819b00063382002c2a50542000403a800505ae0b1c16a88f50012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h84 h92 h110 h122 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1072 u69 69),(R u57 Z2070 57),Z2910⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3964,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1277 121),(R u101 Z2313 101),Z3295⟩,⟨⟨Z545,Z4068,Z545,Z545⟩,Z1583,Z2541,Z3477⟩,⟨⟨Z782,(R Z4144 u60 60),Z782,Z782⟩,(R Z1839 u44 44),Z2757,Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1139 7),(R (R Z2140 u44 44) u58 58),(R u121 Z3026 121)⟩,⟨⟨Z387,Z4002,Z387,Z387⟩,(R u92 (R u84 Z1428 84) 92),Z2354,Z3313⟩,⟨⟨Z635,Z4088,Z635,Z635⟩,(R u92 Z1649 92),(R Z2591 u122 122),Z3564⟩,⟨⟨Z833,Z4161,Z833,Z833⟩,(R u101 Z1890 101),Z2793,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1186,(R (R Z2195 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨Z453,Z4035,Z453,Z453⟩,(R u30 (R u26 Z1501 26) 30),Z2421,Z3337⟩,⟨⟨(R u7 Z713 7),Z4108,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1728,Z2650,Z3604⟩,⟨(R u84 Z902 84),(R u101 Z1937 101),Z2815,Z3778⟩⟩,⟨⟨⟨Z287,Z3946,Z287,Z287⟩,Z1223,Z2257,Z3231⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,Z1558,Z2469,Z3407⟩,⟨⟨(R u71 Z748 71),Z4128,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1760,(R u84 Z2689 84),Z3649⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2029,Z2859,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u30 Z1087 30),Z2086,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z340 7),Z3969,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 (R u26 Z1305 26) 30),Z2332,Z3300⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4072,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1594,Z2551,Z3501⟩,⟨⟨Z795,Z4148,Z795,Z795⟩,(R Z1844 u44 44),Z2766,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3906,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1149 7),Z2145,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z418 65),Z4006,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 (R u84 Z1440 84) 92),Z2388,Z3317⟩,⟨⟨(R Z647 u69 69),Z4095,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3570⟩,⟨⟨(R u65 Z849 65),(R Z4165 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1898 101),Z2797,Z3754⟩⟩,⟨⟨⟨Z152,Z3932,Z152,Z152⟩,Z1202,Z2217,(R u57 Z3117 57)⟩,⟨⟨(R u26 Z460 26),Z4039,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u30 (R u26 Z1511 26) 30),Z2432,Z3352⟩,⟨⟨(R u7 Z720 7),Z4113,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1734,Z2674,Z3614⟩,⟨(R Z915 u90 90),Z1958,Z2833,Z3784⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3950,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1227 84),Z2262,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,Z1563,Z2488,Z3433⟩,⟨⟨Z758,Z4132,Z758,Z758⟩,Z1765,(R u84 Z2693 84),Z3654⟩,⟨(R u84 Z1019 84),Z2048,Z2866,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1123 u94 94),(R u121 Z2102 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z344 7),Z3974,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1363 u28 28) u59 59),Z2341,Z3304⟩,⟨⟨Z594,(R Z4076 u60 60),Z594,Z594⟩,Z1604,Z2560,Z3521⟩,⟨⟨Z799,Z4152,Z799,Z799⟩,Z1865,Z2770,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1167 71),(R Z2167 u122 122),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z427 65),Z4010,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u30 Z1451 30),Z2401,Z3322⟩,⟨⟨Z680,Z4099,Z680,Z680⟩,(R u101 (R u65 Z1692 65) 101),Z2641,Z3577⟩,⟨Z864,Z1905,Z2802,Z3759⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3936,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1210,Z2221,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R u30 Z1515 30),Z2439,Z3382⟩,⟨⟨Z728,Z4118,Z728,Z728⟩,Z1751,Z2678,Z3618⟩,⟨(R Z940 u20 20),(R u37 (R u7 Z1974 7) 37),Z2839,Z3791⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3954,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2266,(R Z3259 u125 125)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1569,(R u57 Z2499 57),Z3439⟩,⟨⟨Z768,Z4136,Z768,Z768⟩,Z1791,(R u101 Z2732 101),Z3663⟩,⟨(R Z1044 u5 5),Z2055,(R Z2880 u64 64),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3886,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1128 u94 94),Z2117,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z367 71),Z3978,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1393,Z2345,Z3308⟩,⟨⟨Z628,Z4082,Z628,Z628⟩,(R (R Z1631 u28 28) u64 64),(R Z2566 u58 58),Z3546⟩,⟨⟨(R u1 Z814 1),Z4156,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1869,Z2786,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),Z2185,(R u92 Z3088 92)⟩,⟨⟨Z444,(R Z4014 u60 60),Z444,Z444⟩,(R (R Z1495 u94 94) u125 125),Z2411,Z3327⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4104,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1712,Z2645,Z3596⟩,⟨(R u26 Z884 26),(R u37 Z1913 37),Z2807,Z3763⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3941,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1219 84),Z2252,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨(R Z487 u90 90),(R Z4047 u60 60),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u30 Z1524 30),(R (R Z2458 u44 44) u64 64),Z3388⟩,⟨⟨(R u71 Z740 71),Z4124,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1755,Z2684,Z3633⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z2000 71) 101),Z2855,Z3803⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3958,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1251 57),Z2275,Z3291⟩,⟨⟨Z535,Z4064,Z535,Z535⟩,Z1577,(R u121 Z2525 121),Z3449⟩,⟨⟨Z775,Z4140,Z775,Z775⟩,Z1817,(R Z2748 u125 125),Z3672⟩,⟨Z1058,Z2059,(R Z2885 u64 64),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1076,(R u57 Z2074 57),Z2911⟩,⟨⟨Z334,Z3965,Z334,Z334⟩,(R u121 Z1279 121),(R u101 Z2317 101),Z3296⟩,⟨⟨Z546,Z4069,Z546,Z546⟩,Z1590,Z2544,Z3488⟩,⟨⟨Z785,Z4145,Z785,Z785⟩,(R Z1840 u44 44),Z2758,Z3701⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3901,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1143 7),(R (R Z2141 u44 44) u58 58),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z402 1),Z4003,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u92 (R u84 Z1429 84) 92),Z2382,Z3314⟩,⟨⟨Z637,Z4089,Z637,Z637⟩,(R u92 Z1651 92),(R Z2592 u122 122),Z3566⟩,⟨⟨(R u65 Z843 65),(R Z4162 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 Z1891 101),Z2794,Z3749⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1191,Z2197,(R u57 Z3110 57)⟩,⟨⟨(R u26 Z454 26),Z4036,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u30 (R u26 Z1505 26) 30),Z2424,Z3339⟩,⟨⟨(R u7 Z714 7),Z4109,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1729,Z2653,Z3610⟩,⟨(R u84 Z903 84),(R u101 Z1938 101),Z2817,Z3780⟩⟩,⟨⟨⟨Z289,Z3947,Z289,Z289⟩,Z1224,Z2258,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z494,Z4052,Z494,Z494⟩,Z1559,Z2471,Z3424⟩,⟨⟨(R u71 Z749 71),Z4129,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1761,Z2690,Z3651⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2031,Z2862,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z341 7),Z3971,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2333,Z3301⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4073,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1595,Z2553,Z3505⟩,⟨⟨Z796,Z4149,Z796,Z796⟩,Z1852,Z2767,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3907,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1151,Z2152,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z421 65),Z4007,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R Z1443 u90 90) 92),Z2389,Z3318⟩,⟨⟨(R Z651 u69 69),Z4096,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3572⟩,⟨⟨(R u65 Z853 65),(R Z4166 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 Z1899 101),Z2798,Z3756⟩⟩,⟨⟨⟨Z156,(R Z3933 u60 60),Z156,Z156⟩,(R Z1203 u20 20),Z2218,(R u57 Z3118 57)⟩,⟨⟨Z467,Z4040,Z467,Z467⟩,(R u30 (R u26 Z1512 26) 30),Z2433,Z3359⟩,⟨⟨(R u7 Z722 7),Z4114,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1735,Z2675,Z3615⟩,⟨Z917,(R u37 (R u7 Z1962 7) 37),Z2834,Z3786⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,Z2263,Z3245⟩,⟨⟨Z500,Z4057,Z500,Z500⟩,Z1565,(R u57 Z2490 57),Z3434⟩,⟨⟨Z759,Z4133,Z759,Z759⟩,Z1773,(R u37 Z2703 37),Z3656⟩,⟨Z1023,Z2051,Z2869,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1124 u94 94),(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z361 71),Z3975,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1364 u28 28) u59 59),Z2342,Z3305⟩,⟨⟨Z599,Z4077,Z599,Z599⟩,Z1606,(R Z2562 u58 58),Z3524⟩,⟨⟨Z800,Z4153,Z800,Z800⟩,Z1866,Z2781,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1169 71),(R (R Z2168 u110 110) u122 122),Z3084⟩,⟨⟨Z436,Z4011,Z436,Z436⟩,Z1473,Z2404,Z3323⟩,⟨⟨Z689,Z4100,Z689,Z689⟩,(R u101 (R u65 Z1698 65) 101),Z2642,Z3578⟩,⟨(R u26 Z869 26),(R u37 Z1906 37),Z2803,Z3760⟩⟩,⟨⟨⟨Z182,Z3937,Z182,Z182⟩,Z1212,Z2222,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,(R u30 (R u26 Z1517 26) 30),Z2444,Z3384⟩,⟨⟨(R u71 Z733 71),Z4119,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1752,Z2681,Z3619⟩,⟨(R u84 Z944 84),(R u101 (R u71 Z1988 71) 101),Z2841,Z3792⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3955,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 (R u26 Z1245 26) 57),Z2269,(R Z3260 u125 125)⟩,⟨⟨Z519,Z4061,Z519,Z519⟩,Z1571,(R u121 Z2516 121),Z3443⟩,⟨⟨Z769,(R Z4137 u60 60),Z769,Z769⟩,Z1799,(R u101 Z2736 101),Z3665⟩,⟨(R Z1046 u5 5),Z2056,(R Z2881 u64 64),Z3840⟩⟩⟩,⟨⟨⟨⟨Z35,Z3895,Z35,Z35⟩,Z1129,Z2122,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z368 71),Z3979,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 (R u84 Z1425 84) 92),Z2346,Z3309⟩,⟨⟨Z629,Z4085,Z629,Z629⟩,(R u92 Z1638 92),(R Z2567 u58 58),Z3547⟩,⟨⟨(R u1 Z817 1),Z4157,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1870,Z2788,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),(R (R Z2191 u44 44) u59 59),(R u92 Z3096 92)⟩,⟨⟨Z447,Z4015,Z447,Z447⟩,(R (R Z1496 u94 94) u125 125),Z2414,Z3328⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4105,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1723,Z2646,Z3601⟩,⟨(R Z887 u20 20),Z1931,Z2808,Z3764⟩⟩,⟨⟨⟨Z189,Z3943,Z189,Z189⟩,(R u84 Z1220 84),Z2253,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨⟨(R Z489 u90 90),Z4048,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1553,(R (R Z2460 u44 44) u64 64),Z3390⟩,⟨⟨(R u71 Z742 71),Z4125,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1756,(R u84 Z2686 84),Z3635⟩,⟨(R u84 Z952 84),Z2011,Z2856,Z3805⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3959,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1254 57),Z2276,Z3292⟩,⟨⟨Z540,Z4065,Z540,Z540⟩,Z1580,(R u121 Z2529 121),Z3460⟩,⟨⟨Z776,Z4141,Z776,Z776⟩,Z1818,Z2753,Z3675⟩,⟨Z1060,Z2061,Z2906,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3876,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u30 Z1078 30),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z337 7),Z3966,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1280 121),(R (R Z2325 u110 110) u125 125),Z3297⟩,⟨⟨Z551,Z4070,Z551,Z551⟩,Z1591,Z2547,Z3498⟩,⟨⟨Z787,Z4146,Z787,Z787⟩,(R Z1842 u44 44),Z2764,Z3703⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1146 7),(R Z2142 u58 58),(R u121 Z3028 121)⟩,⟨⟨Z410,Z4004,Z410,Z410⟩,(R u92 (R u84 Z1437 84) 92),Z2383,Z3315⟩,⟨⟨Z641,Z4090,Z641,Z641⟩,Z1652,(R Z2593 u122 122),Z3568⟩,⟨⟨(R u65 Z845 65),Z4163,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 Z1892 101),Z2795,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1197,Z2198,(R u57 Z3111 57)⟩,⟨⟨Z455,Z4037,Z455,Z455⟩,(R u30 (R u26 Z1506 26) 30),Z2427,Z3341⟩,⟨⟨(R u7 Z716 7),(R Z4111 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1731,Z2659,Z3612⟩,⟨(R u84 Z906 84),(R u101 Z1941 101),Z2819,Z3782⟩⟩,⟨⟨⟨Z290,Z3948,Z290,Z290⟩,(R u84 Z1225 84),Z2260,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z496,Z4053,Z496,Z496⟩,Z1560,Z2481,Z3425⟩,⟨⟨(R u71 Z751 71),Z4130,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1762,(R u84 Z2691 84),Z3652⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2033,Z2863,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1109,(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z342 7),Z3972,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1341,Z2335,Z3302⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4074,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1597,Z2554,Z3506⟩,⟨⟨Z797,(R Z4150 u60 60),Z797,Z797⟩,Z1853,Z2768,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1163 71),(R (R Z2164 u110 110) u122 122),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z422 65),Z4008,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1447,Z2392,Z3319⟩,⟨⟨Z652,(R Z4097 u60 60),Z652,Z652⟩,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3574⟩,⟨⟨(R u65 Z856 65),Z4167,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 Z1901 101),Z2799,Z3757⟩⟩,⟨⟨⟨Z159,(R Z3934 u60 60),Z159,Z159⟩,(R Z1205 u20 20),Z2219,Z3158⟩,⟨⟨Z470,Z4041,Z470,Z470⟩,(R u30 (R u26 Z1513 26) 30),Z2435,Z3376⟩,⟨⟨(R u7 Z723 7),Z4115,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1749,Z2676,Z3616⟩,⟨Z932,(R u37 (R u7 Z1971 7) 37),Z2836,Z3787⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3952,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2264,Z3247⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,Z1566,(R u57 Z2493 57),Z3436⟩,⟨⟨Z764,Z4134,Z764,Z764⟩,Z1787,Z2722,Z3658⟩,⟨Z1030,Z2053,Z2875,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1126 u94 94),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z362 71),Z3976,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1365 u28 28) u59 59),Z2343,Z3306⟩,⟨⟨(R Z621 u5 5),Z4078,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1608 30),(R Z2563 u58 58),Z3540⟩,⟨⟨Z809,Z4154,Z809,Z809⟩,Z1867,Z2783,Z3718⟩⟩,⟨⟨⟨Z87,Z3915,Z87,Z87⟩,(R u71 Z1171 71),(R (R Z2169 u110 110) u122 122),(R u92 Z3085 92)⟩,⟨⟨Z440,Z4012,Z440,Z440⟩,Z1487,Z2408,Z3324⟩,⟨⟨(R Z699 u94 94),Z4101,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u101 (R u65 Z1703 65) 101),Z2643,Z3579⟩,⟨(R u26 Z873 26),(R u37 Z1907 37),Z2804,Z3761⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3938,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1213 84),Z2250,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z481,Z4045,Z481,Z481⟩,(R u30 (R u26 Z1518 26) 30),Z2450,Z3385⟩,⟨⟨(R u71 Z736 71),Z4121,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1753,(R u84 Z2682 84),Z3620⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1997 71) 101),Z2845,Z3795⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3956,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1248 57),Z2271,(R Z3261 u125 125)⟩,⟨⟨Z520,(R Z4062 u60 60),Z520,Z520⟩,Z1572,(R u121 Z2519 121),Z3445⟩,⟨⟨Z771,Z4138,Z771,Z771⟩,Z1813,(R u101 Z2742 101),Z3666⟩,⟨Z1051,Z2057,(R Z2883 u64 64),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3896,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1135 7),Z2135,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z369 71),Z4000,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1426 92),Z2348,Z3310⟩,⟨⟨Z631,Z4086,Z631,Z631⟩,(R u92 Z1639 92),(R Z2588 u122 122),Z3550⟩,⟨⟨(R u1 Z823 1),(R Z4159 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1876 37),Z2790,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1177,(R (R Z2193 u44 44) u59 59),(R u92 Z3097 92)⟩,⟨⟨(R u26 Z450 26),Z4016,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R Z1497 u94 94) u125 125),Z2418,Z3331⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4106,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1724,Z2647,Z3602⟩,⟨(R u84 Z891 84),(R u101 Z1932 101),Z2811,Z3775⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3944,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u84 Z1221 84),Z2254,Z3211⟩,⟨⟨(R Z490 u90 90),Z4049,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1554,(R (R Z2461 u44 44) u64 64),Z3401⟩,⟨⟨(R u71 Z745 71),(R Z4126 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1757,Z2687,Z3644⟩,⟨Z969,Z2025,Z2857,Z3806⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3961,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3293⟩,⟨⟨Z541,Z4066,Z541,Z541⟩,Z1581,(R u121 Z2532 121),Z3467⟩,⟨⟨Z777,Z4142,Z777,Z777⟩,Z1822,Z2754,Z3677⟩,⟨Z1064,Z2064,Z2907,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u30 Z1081 30),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z339 7),Z3967,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 (R u26 Z1293 26) 30),Z2330,Z3299⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4071,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1592,Z2548,Z3500⟩,⟨⟨Z788,Z4147,Z788,Z788⟩,(R Z1843 u44 44),Z2765,Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1148 7),(R (R Z2143 u44 44) u58 58),(R u121 Z3029 121)⟩,⟨⟨(R u65 Z415 65),Z4005,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 (R u84 Z1438 84) 92),Z2385,Z3316⟩,⟨⟨Z644,Z4091,Z644,Z644⟩,(R Z1656 u94 94),Z2594,Z3569⟩,⟨⟨(R u65 Z847 65),Z4164,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 Z1895 101),Z2796,Z3753⟩⟩,⟨⟨⟨Z141,Z3931,Z141,Z141⟩,Z1198,Z2201,(R u57 Z3116 57)⟩,⟨⟨(R u26 Z456 26),Z4038,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u30 (R u26 Z1507 26) 30),Z2430,Z3351⟩,⟨⟨(R u7 Z719 7),Z4112,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1732,(R (R Z2671 u20 20) u60 60),Z3613⟩,⟨Z909,(R Z1957 u110 110),Z2821,Z3783⟩⟩,⟨⟨⟨Z293,Z3949,Z293,Z293⟩,(R u84 Z1226 84),Z2261,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z497,Z4054,Z497,Z497⟩,Z1562,(R Z2487 u110 110),Z3432⟩,⟨⟨Z754,Z4131,Z754,Z754⟩,Z1763,(R u84 Z2692 84),Z3653⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2034,Z2865,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1112,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z343 7),Z3973,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1358,Z2340,Z3303⟩,⟨⟨(R u92 Z591 92),Z4075,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1600,Z2557,Z3519⟩,⟨⟨Z798,Z4151,Z798,Z798⟩,Z1855,Z2769,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1165 71),(R (R Z2166 u110 110) u122 122),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z424 65),Z4009,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u30 Z1449 30),Z2394,Z3321⟩,⟨⟨Z679,(R Z4098 u60 60),Z679,Z679⟩,(R u37 (R u1 Z1678 1) 37),Z2633,Z3575⟩,⟨Z859,(R u101 (R Z1904 u69 69) 101),Z2800,Z3758⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3935,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1209 84),Z2220,(R u30 Z3168 30)⟩,⟨⟨Z473,Z4042,Z473,Z473⟩,(R u30 Z1514 30),Z2437,Z3378⟩,⟨⟨(R u7 Z725 7),Z4117,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1750,(R u84 Z2677 84),Z3617⟩,⟨Z935,(R u37 (R u7 Z1973 7) 37),Z2837,Z3789⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3953,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 (R u26 Z1242 26) 57),Z2265,(R Z3258 u125 125)⟩,⟨⟨Z509,Z4059,Z509,Z509⟩,Z1568,(R u57 Z2497 57),Z3437⟩,⟨⟨Z765,Z4135,Z765,Z765⟩,Z1788,(R u101 Z2729 101),Z3661⟩,⟨Z1038,Z2054,Z2878,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1127 u94 94),Z2112,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z365 71),(R Z3977 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1366 u28 28) u59 59),Z2344,Z3307⟩,⟨⟨(R Z623 u5 5),Z4079,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1609 30),(R Z2565 u58 58),Z3545⟩,⟨⟨Z811,(R Z4155 u60 60),Z811,Z811⟩,Z1868,Z2784,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3918,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),Z2170,(R u92 Z3087 92)⟩,⟨⟨(R u26 Z443 26),Z4013,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1490,Z2409,Z3325⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4102,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u101 (R u65 Z1704 65) 101),Z2644,Z3589⟩,⟨(R u26 Z882 26),(R u37 Z1910 37),Z2806,Z3762⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3939,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1215 84),Z2251,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨Z484,Z4046,Z484,Z484⟩,(R u30 (R u26 Z1519 26) 30),(R (R Z2456 u44 44) u64 64),Z3386⟩,⟨⟨(R u71 Z739 71),Z4123,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1754,(R u84 Z2683 84),Z3632⟩,⟨(R u84 Z948 84),(R u101 (R u71 Z1999 71) 101),Z2847,Z3801⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3957 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1250 57),Z2274,(R Z3263 u125 125)⟩,⟨⟨Z523,Z4063,Z523,Z523⟩,Z1574,(R u121 Z2523 121),Z3446⟩,⟨⟨Z773,Z4139,Z773,Z773⟩,Z1814,(R u101 Z2745 101),Z3670⟩,⟨Z1054,Z2058,(R Z2884 u64 64),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3897,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1137 7),(R (R Z2138 u44 44) u58 58),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z386,Z4001,Z386,Z386⟩,(R u92 Z1427 92),Z2353,Z3311⟩,⟨⟨Z632,Z4087,Z632,Z632⟩,Z1642,(R Z2589 u122 122),Z3563⟩,⟨⟨(R u1 Z827 1),Z4160,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u37 (R Z1888 u5 5) 37),Z2792,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,(R (R Z2194 u44 44) u59 59),(R Z3099 u122 122)⟩,⟨⟨(R u26 Z452 26),Z4034,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R Z1498 u94 94) u125 125),Z2420,Z3333⟩,⟨⟨Z705,Z4107,Z705,Z705⟩,Z1726,Z2648,Z3603⟩,⟨(R u84 Z894 84),(R u101 Z1934 101),Z2813,Z3776⟩⟩,⟨⟨⟨Z285,Z3945,Z285,Z285⟩,Z1222,Z2255,Z3225⟩,⟨⟨(R Z492 u90 90),Z4050,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1557,Z2467,Z3403⟩,⟨⟨(R u71 Z746 71),(R Z4127 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1758,(R u84 Z2688 84),Z3645⟩,⟨(R u92 (R u84 Z998 84) 92),Z2028,Z2858,Z3823⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3963,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1276 121),(R u37 Z2281 37),Z3294⟩,⟨⟨Z544,Z4067,Z544,Z544⟩,Z1582,Z2537,Z3469⟩,⟨⟨Z778,Z4143,Z778,Z778⟩,Z1831,Z2755,Z3689⟩,⟨Z1067,(R u57 Z2067 57),Z2908,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
