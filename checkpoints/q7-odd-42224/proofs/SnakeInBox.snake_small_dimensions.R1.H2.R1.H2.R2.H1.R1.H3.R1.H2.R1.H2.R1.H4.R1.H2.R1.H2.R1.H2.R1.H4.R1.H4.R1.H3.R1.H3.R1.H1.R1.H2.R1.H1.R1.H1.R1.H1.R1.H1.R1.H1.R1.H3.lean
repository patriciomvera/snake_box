import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2480239 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1867876) (lf 155653) (lf 155653)) (lf 15369281669) (lf 5436448837) (lf 8523735087)) (node (lf 5436088337) (lf 3288719399) (lf 9076798001593970114710) (lf 17114833147)) (node (lf 963870386419851410) (lf 100617327796375) (lf 140202699612319) (lf 3260687)) (node (lf 35736342732817) (lf 141300197695665) (lf 8781695141208057757862) (lf 3219847))) (node (node (node (lf 13221601413) (lf 126457259802696) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 6510223437) (lf 60480119504944)) (node (lf 1237139) (lf 16040583343) (lf 8255168603) (lf 139105000063196)) (node (lf 1270031589472165906) (lf 106115288703129) (lf 141302345441489) (lf 3211559)) (node (lf 123708011454623) (lf 11953868503918762827780) (lf 7047258153) (lf 100066027552796))) (node (node (node (lf 92919001325701) (lf 138553498501216) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277372936) (lf 5839151123) (lf 2023603)) (node (lf 12147957893) (lf 106114751733905) (lf 123709890928845) (lf 9445881521099734106302)) (node (lf 990879889489084556) (lf 35738356211743) (lf 15369789603) (lf 3350935)) (node (lf 6644097059) (lf 127008023060679) (lf 7449976939) (lf 116559507521576))) (node (node (lf 918820095555379332) (lf 8560118009301034107016) (lf 121510599237829) (lf 7986798679)) (node (lf 47830836387863) (lf 4026966066) (lf 69825498701915) (lf 3227907)) (node (lf 12819095707) (lf 1144019871287591070) (lf 1062977070778040516) (lf 3342673)) (node (lf 10773348921001831055364) (lf 119311039013061) (lf 68726792429645) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 14832771277) (lf 140203773485287)) (node (lf 10805715085) (lf 4228243495) (lf 123709622509769) (lf 17114816731)) (node (lf 1677901832) (lf 9076653869361651925158) (lf 53332689952801) (lf 3227927)) (node (lf 53328528744465) (lf 1153027620231119008) (lf 1908841) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (lf 100617059360931) (lf 6510223377) (lf 974931)) (node (lf 10403111059) (lf 4362477615) (lf 14832853203) (lf 69827243663423)) (node (lf 120407194837147) (lf 864792845495894168) (lf 9445746397716005126304) (lf 3309867)) (node (lf 106113677893777) (lf 125907840344261) (lf 860233) (lf 116558702215196))) (node (node (node (lf 110512261177481) (lf 139653278580836) (lf 110512261177481) (lf 110512261177481)) (lf 92919941079177) (lf 14295916691) (lf 1859795)) (node (lf 14295474309) (lf 3557187619) (lf 123709890863261) (lf 9408965512754617893054)) (node (lf 6375612447) (lf 69823216672815) (lf 1876069) (lf 3342661)) (node (lf 11476983971) (lf 1646665) (lf 15906726115) (lf 126455112319016))) (node (node (lf 148437157003280) (lf 15772016811) (lf 1761367) (lf 17114783959)) (node (lf 10256632915856673923090) (lf 12416622757) (lf 69825364451415) (lf 3293443)) (node (lf 14966841503) (lf 35738356260897) (lf 1062975421309026468) (lf 3244383)) (node (lf 125905424130211) (lf 8560262142083443769540) (lf 16980484331) (lf 116560447045686)))) (node (node (node (node (lf 1089541) (lf 125357211287616) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 13758931085) (lf 139654017663150)) (node (lf 11879456905) (lf 11879702695) (lf 123709622493337) (lf 68727664902204)) (node (lf 12416393367) (lf 9076653868811560468630) (lf 53332622835744) (lf 3277083)) (node (lf 87046200935750735069642768) (lf 1613893) (lf 57731273498665) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 139652204838996) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487970) (lf 123709085524113) (lf 1007667)) (node (lf 12147957907) (lf 4362477585) (lf 16846119067) (lf 572024230805094462)) (node (lf 1286173) (lf 68723839311901) (lf 6913040483) (lf 3195197)) (node (lf 123705863905425) (lf 125908377182341) (lf 128108608659657) (lf 126454307012636))) (node (node (lf 900812294115631236) (lf 128105521160359) (lf 1744981) (lf 2023543)) (node (lf 954862087519273106) (lf 12282405043) (lf 139103053652125) (lf 141304224555201)) (node (lf 4228112407) (lf 11732696719070564040734) (lf 486445941139456036) (lf 3162443)) (node (lf 1351717) (lf 44535120437257) (lf 9224444023324234498218) (lf 1474612))) (node (node (lf 11678236816) (lf 15906250893) (lf 531476438915366934) (lf 16577650871)) (node (lf 118207768879251) (lf 30239992635415) (lf 12913288357382577635358) (lf 3211529)) (node (lf 35736342749213) (lf 35738289143840) (lf 61029808136231) (lf 3228003)) (node (lf 12148088997) (lf 8560262142083443769480) (lf 16980484301) (lf 126456051843126)))) (node (node (node (node (lf 1122437) (lf 116561655005256) (lf 1122437) (lf 1122437)) (lf 10847144907794660253730) (lf 8707854109071898083468) (lf 7449747505)) (node (lf 7674638256168252833928) (lf 12819226795) (lf 1008925627905638552) (lf 141304224653533)) (node (lf 119307280507017) (lf 106115288719529) (lf 141302345490593) (lf 3326241)) (node (lf 106113677910173) (lf 46734143692805) (lf 7047274569) (lf 125354526933016))) (node (node (node (lf 9740061028098951421956) (lf 138552827412566) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 26940786663433) (lf 5839167571) (lf 549504032302579762)) (node (lf 14295670931) (lf 106114751783081) (lf 123709890977949) (lf 141304358887615)) (node (lf 14832345243) (lf 1423205656265465884) (lf 6913024035) (lf 3211583)) (node (lf 8265006124671624773776) (lf 56630687899719) (lf 128108541542600) (lf 100066832859176))) (node (node (lf 10537279629) (lf 8560118009301034123428) (lf 696388) (lf 974903)) (node (lf 17044108140563) (lf 12282388627) (lf 9298154428528259072156) (lf 141304157438144)) (node (lf 10805829783) (lf 140200686117039) (lf 130307766132963) (lf 3293515)) (node (lf 29139809902597) (lf 468418346611163144) (lf 68726792478821) (lf 117659824472116))) (node (node (lf 2214731785) (lf 129754184630412) (lf 8191327264458147414166) (lf 8389615707)) (node (lf 118209782145171) (lf 531458844581576726) (lf 140202833862871) (lf 3244301)) (node (lf 53330676293663) (lf 106115691389089) (lf 4353927054535982366758) (lf 3342701)) (node (lf 125906229469349) (lf 1925325) (lf 8523735147) (lf 1638472))))) (node (node (node (node (node (lf 286725) (lf 1884262) (lf 286725) (lf 286725)) (lf 125906229436549) (lf 7315529805) (lf 69826438324327)) (node (lf 5436219409) (lf 4228259887) (lf 123709622509781) (lf 16980599019)) (node (lf 1253401) (lf 105015642742935) (lf 140202699579551) (lf 3293455)) (node (lf 53328528777233) (lf 141300197695649) (lf 9076843046387410583718) (lf 3244411))) (node (node (node (lf 1351813) (lf 138551887888456) (lf 1351813) (lf 1351813)) (lf 100617059377319) (lf 6510223433) (lf 59380607877168)) (node (lf 1269907) (lf 1450033) (lf 6376087579) (lf 140754468831452)) (node (lf 1270064574955225115) (lf 101716973658265) (lf 9445746397716005191888) (lf 3227943)) (node (lf 88521223381137) (lf 11953940561512800755716) (lf 7047258185) (lf 1277980))) (node (node (node (lf 110512261111941) (lf 139653010145376) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277356552) (lf 12470404365078758055954) (lf 2056419)) (node (lf 14295441541) (lf 864788446912512144) (lf 139103322218709) (lf 9445881521099733975230)) (node (lf 1302559) (lf 69823350956087) (lf 15772475619) (lf 3178821)) (node (lf 3615787041520735256611) (lf 14362935495) (lf 7449960547) (lf 117659019165736))) (node (node (lf 253969) (lf 163830319898658) (lf 14564368581) (lf 7986798647)) (node (lf 47832447000599) (lf 3557179428) (lf 69825498701911) (lf 3252619)) (node (lf 14966579355) (lf 1144019320927797406) (lf 1062977070778040484) (lf 3277139)) (node (lf 10773348927598900822020) (lf 128107668971721) (lf 13429788191944845590604) (lf 1490998)))) (node (node (node (node (lf 1335429) (lf 116561118134336) (lf 1335429) (lf 1335429)) (lf 56627600613411) (lf 15906513101) (lf 140203773485231)) (node (lf 11879456909) (lf 7449468967) (lf 123709622509721) (lf 2072701)) (node (lf 17593863946248) (lf 9076653869361651925142) (lf 6510329936) (lf 3277079)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 7047274597) (lf 98966247473176))) (node (node (node (lf 22541666164741) (lf 125358553464916) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298467) (lf 12396644407632368042000) (lf 974899)) (node (lf 12013723795) (lf 35737416572945) (lf 14832853147) (lf 69827243532351)) (node (lf 120407060603027) (lf 864792845361676440) (lf 9445746397715736690848) (lf 3178801)) (node (lf 123705863938193) (lf 125908377215173) (lf 860201) (lf 117658213859356))) (node (node (node (lf 110512261243017) (lf 138553901154406) (lf 110512261243017) (lf 110512261243017)) (lf 101716705222823) (lf 14698602707) (lf 1859763)) (node (lf 14295670941) (lf 3557187603) (lf 139103322218653) (lf 141304359002337)) (node (lf 2080595991) (lf 69823216672799) (lf 55531981545509) (lf 3211591)) (node (lf 15235080355) (lf 44535120453701) (lf 15906726059) (lf 138549740404776))) (node (node (lf 1302673) (lf 15771984035) (lf 47834326425623) (lf 17114783927)) (node (lf 10256777031044749778962) (lf 101167217918116) (lf 69825364451359) (lf 3326211)) (node (lf 8191210140627843104918) (lf 35738356162593) (lf 1062977070777794724) (lf 3277151)) (node (lf 12148056227) (lf 7969930299079227113608) (lf 139104127590605) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 126456722931776) (lf 2483101701) (lf 2483101701)) (lf 56628540137507) (lf 15906611405) (lf 139654017630382)) (node (lf 14026940553) (lf 12819243183) (lf 119311307448473) (lf 8389607484)) (node (lf 14563877015) (lf 106115288719541) (lf 6510215200) (lf 3178785)) (node (lf 87046201075363972919820312) (lf 46734412161093) (lf 860263) (lf 109961363914776))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 1035927981531652258) (lf 123159329734856) (lf 811091)) (node (lf 14295441555) (lf 11215908654132681310224) (lf 9224371956933029675162) (lf 572024230804963390)) (node (lf 17594132414476) (lf 68723570810909) (lf 7181475939) (lf 3244349)) (node (lf 123708011454617) (lf 954875284611965060) (lf 128108608659625) (lf 138548935098396))) (node (node (lf 1155085) (lf 97318121808009) (lf 5704925252) (lf 1040503)) (node (lf 954862087250788484) (lf 12148170915) (lf 9298167940976811344076) (lf 141304291885280)) (node (lf 6375596055) (lf 106115691372719) (lf 468429893160960036) (lf 3195211)) (node (lf 29139809902627) (lf 468418346611163204) (lf 1941613) (lf 105565196386356))) (node (node (lf 1187857) (lf 96768433094796) (lf 531472590289027094) (lf 2056315)) (node (lf 100615985504407) (lf 34638307581975) (lf 123710025195735) (lf 3227913)) (node (lf 53328528793629) (lf 35738289045536) (lf 4353927054535982596166) (lf 3309923)) (node (lf 11342749829) (lf 876635) (lf 1135037413930598604) (lf 138550679928886)))) (node (node (node (node (lf 13221568645) (lf 117661166649416) (lf 13221568645) (lf 13221568645)) (lf 10847144912193109418018) (lf 1712209) (lf 7315529777)) (node (lf 1204243) (lf 16040452267) (lf 1008925627905540248) (lf 1153060609606910172)) (node (lf 14563877001) (lf 106115288719513) (lf 123709890961617) (lf 3178789)) (node (lf 123705863954589) (lf 55530236715013) (lf 7047274537) (lf 138548666662936))) (node (node (node (lf 9740205143287027277828) (lf 139652339056726) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 26940786647049) (lf 6107603027) (lf 2056439)) (node (lf 10537345157) (lf 12953460905) (lf 139103053766869) (lf 141304358756543)) (node (lf 10805813389) (lf 1423205656064065564) (lf 13060772241828668530722) (lf 3244351)) (node (lf 1335331) (lf 179226167279687) (lf 128108541542568) (lf 1376296))) (node (node (lf 10537246853) (lf 8560081976655523119240) (lf 121510330785989) (lf 8523800679)) (node (lf 30238247673875) (lf 1482805) (lf 9298167940976408625308) (lf 3162371)) (node (lf 12819112095) (lf 140200686117023) (lf 128108474425541) (lf 3342667)) (node (lf 55528894308389) (lf 468418346611146760) (lf 8389501029) (lf 125356405981236))) (node (node (lf 3288473609) (lf 129753781928076) (lf 9076798002144061571222) (lf 8523833451)) (node (lf 118209782210711) (lf 531454995955236886) (lf 123710025162911) (lf 3162383)) (node (lf 18143888220177) (lf 141300197744825) (lf 131407143297191) (lf 3285391)) (node (lf 125905424130181) (lf 1925339) (lf 7449960495) (lf 1736788))))) (node (node (node (node (node (lf 286739) (lf 2064508) (lf 286739) (lf 286739)) (lf 1368103) (lf 7315497029) (lf 69826438324271)) (node (lf 2951695242168969035784) (lf 7449485359) (lf 119311441764553) (lf 16980599003)) (node (lf 17593863946248) (lf 135802505322663) (lf 1144037465621479582) (lf 3326223)) (node (lf 53330676293661) (lf 869299194036617376) (lf 9076870068535266164902) (lf 3277179))) (node (node (node (lf 1613957) (lf 139651399532616) (lf 1613957) (lf 1613957)) (lf 127005338443943) (lf 53331750363153) (lf 1007735)) (node (lf 1466515) (lf 35737416622121) (lf 549490837693284378) (lf 2089087)) (node (lf 1270064574955216914) (lf 106115288604825) (lf 8302034753247350751392) (lf 3309863)) (node (lf 106113677893785) (lf 11953940565911115702276) (lf 7047258153) (lf 105563585773596))) (node (node (node (lf 92919001391241) (lf 126459138850916) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824421) (lf 14430150867) (lf 2056403)) (node (lf 14295670937) (lf 1466419) (lf 123709890928797) (lf 9445881521099197104318)) (node (lf 2214846487) (lf 69823350956079) (lf 15504007331) (lf 3195205)) (node (lf 11208532131) (lf 15436677319) (lf 4501501009324950700074) (lf 123156577386536))) (node (node (lf 385041) (lf 163834346455083) (lf 14832804037) (lf 7986667575)) (node (lf 47832446984211) (lf 32988906012708) (lf 53332690001951) (lf 3260675)) (node (lf 12819095703) (lf 1581121) (lf 8707908163813707907236) (lf 3162463)) (node (lf 11342749859) (lf 119311039013001) (lf 139104127639781) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 14832738501) (lf 140203773452463)) (node (lf 14026940557) (lf 7449600047) (lf 119311441666201) (lf 68727732019261)) (node (lf 2147688456) (lf 9076626847213796245654) (lf 6510329888) (lf 3326231)) (node (lf 53330676293649) (lf 9445602264933327044768) (lf 7047274597) (lf 100065759117336))) (node (node (node (lf 40133852209157) (lf 126458065109076) (lf 40133852209157) (lf 40133852209157)) (lf 127005875364007) (lf 123709085556937) (lf 1007715)) (node (lf 12013756563) (lf 4362477609) (lf 14967070875) (lf 69826438225983)) (node (lf 86871888846994) (lf 35738221977629) (lf 9445746396616225063072) (lf 3326257)) (node (lf 123708011454621) (lf 125907571875973) (lf 7047028777) (lf 123155772080156))) (node (node (node (lf 756688309946753156) (lf 139653412798566) (lf 756688309946753156) (lf 756688309946753156)) (lf 97318121824393) (lf 14430134419) (lf 1728691)) (node (lf 14295670917) (lf 3691405347) (lf 139103053717709) (lf 141304359002305)) (node (lf 4228112411) (lf 11732417495893667069982) (lf 59930162274341) (lf 3227975)) (node (lf 15235113123) (lf 40136939708425) (lf 16040943787) (lf 139649252048936))) (node (node (lf 1433745) (lf 128654538793122) (lf 52232641372183) (lf 16577781975)) (node (lf 10256777044239291965458) (lf 1499191) (lf 69825364418591) (lf 3350935)) (node (lf 1318945) (lf 35738221944865) (lf 1892455) (lf 3318163)) (node (lf 15369281699) (lf 8560226109437932765320) (lf 16980484325) (lf 123157516910646)))) (node (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 14832738445) (lf 7449976913)) (node (lf 11879587985) (lf 16040468655) (lf 123709622395033) (lf 8389492796)) (node (lf 88520954929289) (lf 101717107974313) (lf 123710025212113) (lf 3211553)) (node (lf 87046201075363972919820304) (lf 55530505183301) (lf 7047274569) (lf 116558433779736))) (node (node (node (lf 40134926016521) (lf 125358687682646) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 114912656949392) (lf 811059)) (node (lf 12147990675) (lf 11879702697) (lf 123709890978005) (lf 572024230268092478)) (node (lf 32987496554522) (lf 1423172670715232284) (lf 6778806307) (lf 3277117)) (node (lf 123708011454609) (lf 1026932878649892996) (lf 128108608430249) (lf 139648446742556))) (node (node (lf 1207006482650996740) (lf 101716168319113) (lf 696402) (lf 974951)) (node (lf 954862087519273092) (lf 12148170899) (lf 8265136760400524181660) (lf 141304291885248)) (node (lf 6375858207) (lf 106115691372703) (lf 486444291670442020) (lf 3244363)) (node (lf 55528088969251) (lf 360328107062231048) (lf 7315742821) (lf 109963242962996))) (node (node (lf 1140957193) (lf 129754184630436) (lf 531476438915268630) (lf 8523849851)) (node (lf 118208171548823) (lf 279253416822489110) (lf 140202833862875) (lf 3260681)) (node (lf 35736342749209) (lf 35738154827808) (lf 4353927054535982596134) (lf 3195245)) (node (lf 15369314469) (lf 181426532859980) (lf 1957999) (lf 139650191573046)))) (node (node (node (node (lf 1155205) (lf 123158724870216) (lf 1155205) (lf 1155205)) (lf 96218610196643) (lf 53331750395977) (lf 60480388137040)) (node (lf 5570224147) (lf 12819226791) (lf 1008925627771322520) (lf 140754468946156)) (node (lf 14564139161) (lf 101717107875993) (lf 141302345474265) (lf 3195173)) (node (lf 106113677910169) (lf 55531042086981) (lf 57731273269289) (lf 92369446043676))) (node (node (node (lf 9740205152083120300036) (lf 125359358771296) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 468400752277372964) (lf 5704933395) (lf 2023651)) (node (lf 12147990681) (lf 11879653521) (lf 121510733455517) (lf 140204578693311)) (node (lf 121506840682637) (lf 1564735) (lf 15504023779) (lf 3277119)) (node (lf 2617548835) (lf 179227241021511) (lf 128108541313192) (lf 105564391079976))) (node (node (lf 13758472325) (lf 8560118005452542083208) (lf 14832804051) (lf 8523800663)) (node (lf 47830433718291) (lf 33538661834789) (lf 1826911) (lf 3187075)) (node (lf 14966595743) (lf 140200551833775) (lf 130307497681093) (lf 3178833)) (node (lf 55528088969221) (lf 110514274869385) (lf 7315693645) (lf 126455917625396))) (node (node (lf 5435957257) (lf 129754184581260) (lf 9076770979996205891734) (lf 8523833435)) (node (lf 819742003801809042) (lf 531458844581478422) (lf 140202833862815) (lf 3211535)) (node (lf 35736342732825) (lf 141300197744817) (lf 9076870068535266394310) (lf 3252619)) (node (lf 12148056197) (lf 15705260236) (lf 8523735143) (lf 1753174))))) (node (node (node (node (node (lf 141839281831940) (lf 2080894) (lf 141839281831940) (lf 141839281831940)) (lf 25841275035683) (lf 14027432133) (lf 69826438291503)) (node (lf 9731940489) (lf 4228243499) (lf 119311441764505) (lf 17114816747)) (node (lf 2147688470) (lf 7010591510958326464662) (lf 1843297) (lf 3211543)) (node (lf 35736342700049) (lf 1153027620231119024) (lf 9076870067985174806694) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 5436416017) (lf 974947)) (node (lf 1728659) (lf 3288719401) (lf 14967087323) (lf 69827243663455)) (node (lf 87421711769747) (lf 833265998702641304) (lf 9445746397716005191840) (lf 3195179)) (node (lf 123705863938201) (lf 117111747322053) (lf 57731139051561) (lf 109961632350236))) (node (node (node (lf 110511187435657) (lf 138553766936676) (lf 110511187435657) (lf 110511187435657)) (lf 101716168335525) (lf 14698586323) (lf 2056371)) (node (lf 12147990661) (lf 3691421747) (lf 139103322218701) (lf 9445881518900173848766)) (node (lf 4228128799) (lf 69823350956063) (lf 15772442787) (lf 3227973)) (node (lf 11476967587) (lf 15436792007) (lf 16040960235) (lf 125355600674856))) (node (node (lf 385055) (lf 11745452195) (lf 990910679573217476) (lf 17114783975)) (node (lf 47832447049751) (lf 4026966052) (lf 69825498701855) (lf 3285391)) (node (lf 14966579351) (lf 35738356260913) (lf 1044961022799544484) (lf 3211615)) (node (lf 99517145063587) (lf 128107132035209) (lf 15906726117) (lf 109963377180726)))) (node (node (node (node (lf 10872832132) (lf 123158187999296) (lf 10872832132) (lf 10872832132)) (lf 56628003282983) (lf 15906480325) (lf 131407344877742)) (node (lf 10805715081) (lf 11879702699) (lf 123709622493385) (lf 8389607532)) (node (lf 10805780631) (lf 9076653869361651826838) (lf 53332622835744) (lf 3244315)) (node (lf 87045020344130017658339344) (lf 1153027619828400288) (lf 57731273498697) (lf 1245208))) (node (node (node (lf 40134925950981) (lf 138552693194836) (lf 40134925950981) (lf 40134925950981)) (lf 819750800968704162) (lf 123709085556881) (lf 1007699)) (node (lf 10537345171) (lf 3288670225) (lf 14698569883) (lf 572024230805094494)) (node (lf 119857371898002) (lf 68723839311925) (lf 1859683) (lf 3178813)) (node (lf 106113677861009) (lf 125908377247941) (lf 7047028777) (lf 125354795368476))) (node (node (node (lf 900803498022609028) (lf 139654889193596) (lf 900803498022609028) (lf 900803498022609028)) (lf 128104984289447) (lf 14698569875) (lf 1126035161941164210)) (node (lf 954848893111255172) (lf 3691405331) (lf 139103053717661) (lf 141304358772929)) (node (lf 6375596059) (lf 11732696719620923834398) (lf 486445941139456068) (lf 3342663)) (node (lf 8338730055520019054755) (lf 44535120453641) (lf 15772442795) (lf 100067638165556))) (node (node (lf 1433759) (lf 15906250923) (lf 531476438915366982) (lf 16577781943)) (node (lf 100615582834835) (lf 34638307680279) (lf 12913153249393756520478) (lf 3178761)) (node (lf 18144022470681) (lf 35738289143856) (lf 61029808365639) (lf 3342687)) (node (lf 125906229436579) (lf 8560262138234951729288) (lf 15906676941) (lf 125356540198966)))) (node (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (lf 10846928735012546469922) (lf 15906480269) (lf 7449976881)) (node (lf 14027071633) (lf 11745452199) (lf 1008925627905638600) (lf 141304224768237)) (node (lf 119307817394327) (lf 101717107974297) (lf 141302345490653) (lf 3244321)) (node (lf 88521357631641) (lf 55531042054213) (lf 7047274537) (lf 117657945423896))) (node (node (node (lf 40134926082057) (lf 126458199326806) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 1728595) (lf 679987)) (node (lf 14295474323) (lf 12953460911) (lf 139103322218715) (lf 572022031244836926)) (node (lf 32987496554508) (lf 1423205656265465908) (lf 7181492323) (lf 3326269)) (node (lf 8264866511433774596240) (lf 1630279) (lf 128108474212521) (lf 98967321215016))) (node (node (lf 1207006483456303108) (lf 6789194545579406164104) (lf 5704925252) (lf 974935)) (node (lf 1237015) (lf 12282388643) (lf 9298167940976811344028) (lf 141304291655872)) (node (lf 3468267126628559306774) (lf 140200686117047) (lf 486445941139210276) (lf 3260747)) (node (lf 55528894275619) (lf 468414498119122952) (lf 8389501035) (lf 116560312827956))) (node (node (lf 3288473613) (lf 1062946280492531852) (lf 9076798002144061571270) (lf 8389615723)) (node (lf 118209782161559) (lf 531458844581576742) (lf 123710025195679) (lf 3326217)) (node (lf 53328528793625) (lf 106115691389105) (lf 4353900032388126785574) (lf 3309933)) (node (lf 99517145063557) (lf 1794253) (lf 7449960551) (lf 1572928)))) (node (node (node (node (lf 11074117765) (lf 125357748158536) (lf 11074117765) (lf 11074117765)) (lf 100616656707747) (lf 5436448841) (lf 60480388137008)) (node (lf 369322658980085779) (lf 16040452263) (lf 1794139) (lf 140754468946140)) (node (lf 7969822190145161576584) (lf 106115288703145) (lf 141302345474257) (lf 3309861)) (node (lf 123705863954585) (lf 55531042021381) (lf 860261) (lf 98966515908636))) (node (node (node (lf 92918464454789) (lf 126458870415456) (lf 92918464454789) (lf 92918464454789)) (lf 468396903785332744) (lf 6107619411) (lf 2023635)) (node (lf 14295474329) (lf 12953460881) (lf 139103053766813) (lf 9445881521099734106334)) (node (lf 14832345229) (lf 35738356211759) (lf 15772459235) (lf 3309887)) (node (lf 6644080675) (lf 179227241136199) (lf 1925227) (lf 109962437656616))) (node (node (lf 13758603405) (lf 8560118009301034123400) (lf 14295916741) (lf 8523800631)) (node (lf 30238650343447) (lf 32988906012708) (lf 53332690034775) (lf 3195139)) (node (lf 10671579287) (lf 140200551833759) (lf 130307766132933) (lf 3211601)) (node (lf 55528894275589) (lf 114912455614601) (lf 8389501005) (lf 138550545711156))) (node (node (lf 3288604689) (lf 1433647) (lf 9076798002144061472918) (lf 13946306041455445885018)) (node (lf 963857191877664914) (lf 105015642841255) (lf 140202699612375) (lf 3244303)) (node (lf 53328528777241) (lf 141300197744801) (lf 9076870068535266394278) (lf 3187075)) (node (lf 15369412773) (lf 1679437) (lf 7449927727) (lf 1835104))))))
set_option maxRecDepth 524288 in
private def p2480239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x226e44d87be91f30b0447c4a4586ba0d7c0384a4381ee047a520c92d0d851b1e363863b0d8928fe3178452947b10e423944db92ae0b7a26bc4db07ee135a4c5c043131528ee31582e0947319d43494a3781ae11ea51ac0d709ba11ea519c3970b522702518c04904bd28be4ab82e0945b10fc26f846e945719d43594a298efe1b6c00347478efa1d1a513c0e30211289606d81088de71df43794a238cce1514327490586322412510c47d08fe112c2824a1f93ee0b8250ec32f102d1d6e3ad83f49437076c2d08242943308141884a178ba61a8250ac2c705f5284e25d84b2942310941ec48ff861a0c2c14e88fe941f0cf41884a0d83a2095a505c63b0611282605d80af001d281e21c8862940b012c1f74a038a6e14e443849f5805227d24fdc97313f5280606f80db10f527fe0ed887493fb108c1ed49fb88b21a3c1c885d30ad127e617189f78c6e11524fac2050481233e10f88ce93e7038c33282f893e30afc4f7c2b700e11cae159872b00d127b60bf851293d7038c08346fd8dfa01a24f4c3b913cf14c42b949e583b60b8a4f1c6450a5a101c233416382c604ba4f0c05f04f5277e034875d0efe1bea4eec2270611276e0c2837493b3003413649d7863e21aa4eac43908a9274e0fc831f05d527462088568939f07fc17549cd8846144a4e5c0f9061927260e882ea8feb19643fa47558eaa0fd24e3c5310a9d271607b847c938700a4121415f8316041a054c0a902bd27062a989bf8c66115a4dec39708b126ee07b830a93730cf418449b782fe26ca4dac39108b126ce01b810c93631a04403484d8caa21324d7c1d105c526b62d985629357045412b49a98be21a8a1d3c9330d0619141d34757875e15a2373c3f50dce1d5a4d3c05f04f9269614b81c904d9057e0af812e934700dc08449a18c8614fc439869a933f0eb42b3499d81ae041a4cdc62107a617d41db8586881f25fc0fd801b84ba158c2b3840f00360eca44ec19f1139266608f8019127d265e2d6842307b1265607b830c932714f433683c10b62160a446c6631119264620985cb07f9263e03483510e7b1c043bd873c931b176c348498b83f609724c4c15d130f02540384985840207b40074983875e119a4c0c53d075616c42b3497f83f60ec42b3497d81e601c24bdc44708cd0e9e43b83a692f30d5c36043a7874e119a4bbc095052a01c24bac68f12e718bc22a46dd8dba1d441fa49718bfa138c35a496f8a6215424b6c7810dbd25ae15884290c4525a61e385b50785259e33a869092cb0f0448986490b05218632f83430bfa165c430496380f601e41b94961887211c24afc3d700fa0f4a4aec2e112b718dc22b46b78a62196c2ba46b58d6e189435a49598c5618c4359493d857624f24abc6310d252556281807092a70eac2b049518bfa18724a7c6430d412536338830a918b1b34462494b878212024a4c4cb0f0d1d4e3a983f4928f13f436149458cd60c2a4a1c6cb128313e433486c2927f0b5c456493d83ca095a49dc70d12730fd4376c6ed0eb524de43a87e2926b138c35949338d061a141fe49318946143a497c7ad0f661ed4488c6cb122124b61ac835b00e124ae10f830c9253088c0384927865e1e6a492c1e904b9248e334847c92430cb4173491f83fe24762f685629237195432b87c907821f0a48cc1eb05d5245e113825c922b1a0434d4913878219b423e457b8af61b22488c6811199243e1d58566843b079415a821d04b5243610f82d70619242e1ab866b0d812426298858d0aa5241e16882ea920b088c47ec8fd06a6240e320830e9203087c16b830685270a4c47fc15b00e123f61a9830691f70ae4111825e91f30ae403848f783d2003a47ac1e705d523ce16982ea91e31a74351868310ed23be2a088dc91db10e422b48eb8cd211ea474c3c10b05239e15d81f1063e095a472c43708ad238e2f6869c91c307d42db825a8e4f1e0439348df86460c943e948dd8166003a46dc4950366047a46cc32106461ef246bc5b7064607e412e48d58bfe17dc469c06907ea1bf4468c7810ea5233e184830d02ca03fa466c69d11971a7c464c5e910ed231e267869e918b1a0434e48c3888a11f2460c1850a1922fe29e85b30afd22f616a88bb85a6003a45cc15f015203f245bc2ad116b17f430f48b389c61432458c17d06e922be26e86ae915b0b6400748ab888a11ea454c4cf0d41229e1088574914b132425c83fc9147111423b48a18ba61a4244fc40f076522760d880709137166c410419d833a01c244cc0290215225e034803d0df61dfc37748958cc615d431a82fa91271d3c382c0690dda1c120d7c19d035e01c2448c1c90465223e0d081b500e1223610882f69117074416f48898722115a443c66310c122160ed82de838f09f413c81c704d9220e26083fc9103062c1b8487f830a0dc243ec31f070d21ee00380690dbe1e0437e46e3800e1b8637186e090f30b1c1704877897613341fe4875858e0b8a439c4b7098e0ff2438c00707ea1b843be875490df130c34d486d864a0e3a395c6fb0efe1caa435c1f105d521a6343868907f9219e0d5819b00e121960d6838a83ef079c0fb800e90c70e5c2294861842215d431a82f690bf1994071847290bb08542ff857490b7039c272834110b311c431b82f890af1084289485589be1432429c3ab08cd21462cf85931089) (q (ReplayFast.packedGroup 6 0x81449e4abb853209d455cc1d1126d2ade2e98ab0956b29943f14ab38096046c21a852495632a2c4034363828209e40b080a306c604bc14c83f707f609cc4c285f2955f0c941c7868b155b141c3694279828209e40b0829906c52aae036806b00b20504057812f07f6071c554c5d312e90a4e04a8292954f15040e74aa58c6a1542551c0f906151b6e00381e10db61dfc38d457b8af60c42550c551153f18d41714a9d84d6073a54cc5ef0bce0ff2370c0070dc21c3a09cc13915252a5e33880fb0615292632386c293230ccc51748658c8e0c2209ec48b08f504e609c813d10ca1fda4a3c0f708f1219643282bb056e0afc4c88a97070213240988071149219ac4348946952f06b443282bb056e0afc4c8813107121b3c524499186aa01c2432c1ad132221941c286cf063204c4524c8070f76292445249918972291c02c89f903a209f44c88272951719d4347413d8fee04f415d893894fb02ec49f49ef86ae0c3a09ec7f70d1604e44f78a7d070a0e1c09e81a903321b4c03889390cd6088c1848647127e07cc13e827313220a6c25386c894fb0c6449cc9390f751c662ef85d70e3127be53e8a46831f0c9c1c741398fc604e43fc865914c21fdc0c78a93114a13242df89ef05460aec15b82bf0f7601c42d48a41100e1b3c434892d09fa1b0c36386690cce17d43fe8a8b0c420f444764a8f8bbe1c6253dc26900e11d4621c843d01d51c664fc845503b2074c376c43d087621c226bc4ed09d2234a269c4dd0a1512ae1fa86ed0e31063e546868b08a2135c3fb813905b61fe43ff8a7b05760adc15f87bb00e2108c0a181990a16063c53f8327071227543a886a50da5063e53d82a302721fe43fb85a90ffe108c31185d30a161374345845109ae0afc15b807103320aec3f18a551002040c0c784d901ea05ac255812709a626141fc840d13c209b4537c5410ad10f9e1f380688ea327e422a81d903a610f421d800709e21bac3a0876e89b327543fe43df8a160f2c237418f82721fe43dd87ff0fc6295440082c70fee1a2c22884d702620cf453e892d14de0be417b880709b2054c102867509c21ac4533868f0bea170438983b7139a177c4cb83f5006a1d441ef818e8e2714f433685868a3b17d42c3441580d2063c1f3c6fb07bf1dfc38941398fee04e41ef84150c5619641f38a51035a1e8220ac41514c214743ce893993f211540ec81d30c5e10f421d80070d1e1bac2eb85df1271147653089f908aa11640e8862f07221a3c2e985db15321eba20ac7e305b6105415d832705760afc0d6851d07121b3c54787bb100e29262df8a418cea27e422a84590d1e005c0e9843d0876177c438451d858e0cf454b8489148110560d682db082a0c9c1c783850d9e147454b806d00d60d8a20ac1ad09721144345841514922a5c43286cf1537201c33a89f908b21a3c0e883910ba6176c4008a998b6e15aa54bc33d125a0b1c17c80d70f1e201c4f9867508aa1ff4358843712262a562fe880294930b1c244851d07160cf4520c78f0d8b27cc3fe44158862012420a43df8d16114452483df07cf29a452087f487bf2a4c4f782bb057e0adc151813107be1f8c24a868b08a2292445287bb0b5601c41f388070d9e1a1c27e852b0d8a106c2fa862087cf16ac24a89d50ffa03d427d8479076e0f04548880287bf1254345845114920cf41be837700e224b43f1816902ca14ac46d83df07ce0b1c4528a6f100e0bdc2a186750d6208142fa8580952729843d14a91842217f42bc447f872223b223cc4790c7e11fa547c8a5100e29de1998a3894eb1c8438ec7810e3929ae33683c108fd27be5308a770f4504e63fb813913de2966314845493df1a2c22884d714fa29640cc89ef0d16114426b8a59027a29d252cc3c914d60aec3f187bb13f2115422c801703a610f452a8a5912e929e636e874294d72a3c16d8385064e29e42db8a6a951f29f453fc33d0f1e1f8c3ff892d058e0bdc17c880713f2116433a86b1002e06f434786150c02144c0c48a0082731a2c22887f7149229fc53e8a7b056e04e4546c6590fc504e6345845109ae01c43ff89d50ffa03d409c845502d618bc4ba84dd0a06142c40386150d5d2a2e3dd82c714de200c10882fb04820544544c2a7055e2a1e1a7873d8e7a01a2380c77b0e012a1617984729507264c4014a8188da15da53fca7d15020aec4968a7e950329f43458451149224b4369838f064a29fe3fa833d14de1f8c26c82c705ee295453382051326200253ec2bf14f71a2c2288a7709ad29e63f1887508aa11640e8862f07221a3c2e9854d0ad6200253bc13f14eb27e422a81d10c5e09f4539c5d30d1d29c60e888748feb194c3fa4a6f8fc61eec4018a6d858e2232535c7e314aa2002534c6570cb21faa533c7ff100e138c3fe4a65858e0bda531c3330f45136619e8a2b100d105604c841500b21362452c8a50f4529861998a1e92df076c4b74a5f86660b7a520c489148129764968071056e0e2a52dc3c108ed296600384050dd60e8c3a0874894af0e442b54a5590ea116422a854d14a718bc3474a5186660b822b2c1f50a7a1592527c0f708f52936185830901e624a2525c223061129260d281b309ad12a625484a708ed2136329884c915f17d44574a4786aa0d4c0384a418d9e19a427c852b081210c44348a409137226c2d785990f91) (ReplayFast.packedGroup 6 0x2c562fe865b0d5d2c4e28886190d692c462ea85330aa12c3e21d8454961b17e42ea861e96170ea42d8856081170814116822b047a09b40e8827504f6022c1614b0980de2c1e03582c2960b1a0c2f286a096070e3c1c4835513e12c0610280d706212bfe01b8a1a95fb0edc2fa857c95f70d141a386e895f314c42c8855095ef02a40a04af58bd617941fe4af3831605f43d64af18406267a14ac2950c1d2bbe1cb855295db17d430f4aeb884a107456f4ae98bf21d4a573c3b707a524d632e89349557196c55547878f0e02d40074ae58dd21d341de45a78b4e0e5c4e04ae38836188a570cadd02fe0dec083850d026a1c4406d84e102492b7e27084e711a52b76018818902192b6e01b85ad04852b6608681070062280204fc43d01b6027a56bc43d08a92b562f88ad38bd20ff2568c42111a52b3e26e83b708f12b36324847695970ab41b94997806e265a564c69f0d462b1e3418685158b17c41fe4ac3841a08245004ac18732116255ec893077d2ad62e98550913f159c44f85629553199c304857c9537061409a4a93907a16943e24a8f8552284e2eb88d28f0b1c143b746bb8a5a1aec2924783857a0ad4038478185760c941c2477f88f211ec33683c48efb14fc327477b85920b2c3714775807e02623b9c4e109c61d6c37384430dd61dc629a86388edb1e740ed87ae8ecb0b1c17c45818b0218f42c241e194521b8c38d87550bc207823a0c68514251bae3a086ea8e6f1d0439b472d8e821cb2386c7410e191bde3a086f687eb1db41fa40698eda01a2003c76d000d1b963bd86e48deb1dec37a46ff8efa1bfa391c77d0e451c263be87088e9b1df43a647538f021d4a1f2c78107c91d8e3c087748e8b1e043a247318f021cc237dc77f0df51d663bf87648cff1e1433f47038f0619fa29dc7730a751bfe3b8853a88871d8c22143f58eb20fd2034c70300d11bee37d80688dd31bfc03440078dd2001a372c6e5000d1bae375800695130ab45444a4d863a293242dc66510b5278e26089e292cb19b44b2485d8cc621722b2c5b30ac9284e2238a1291f70c6447d48d78096235a48cc2d31231224614b8890824f049c5494a7f886201c252bc5fd148314c42ba4a05900616643fc496d8c4a1a4a4aac9730d251c6636784f90a4d1c0633683c10af913de1e08a0486f71c040344363800e25b43834127824e1fdc16d84510272255427b837b07161b3c1b186df8ca6201a1b1c1270fee0b6c228813912aa13dc1c2831906f60e2c36782ed100e19d43dd85ab06c61c6436f48d185960b240ec86e28dbf1ac430f82a70dbd1cf621e86388dbf1abc30f8155055e1b4e39e834c89ef0d4c1aa8a4700b2050405180d3025e002c01183fb14fd0dee09387f712721a2c18c838f070a0d5c36942798c7a15a2093c7e304f225543fb82db024e0c9c1c783850d9e0cf440387bb0cb22a3a1b1c5f91481049e13c89550fee04e41b18659058e1fdc1c586cf100e2aa411a89550272114434582db0f1e21d40e8837b00be016402d86df0692049c2fe880307ba2a2c2ed880108b216cc52b43dd8ba62a2a093c6750cb208d428384510d5e13740938ab10bbe09a62eb821d88aa275421d812b89de0fd44688766824f16242d485930b3e1fe4401880102560ff454c8275024e09a41358071001e02840b5412b8a7a1e3c09580d3014e028425984f70c7601c42b3822504b60f742c1412b825604a40078071043a088401489930212238607187fc8dbf19d416382f705f21ac40de80db051617f410c872108b21e0400b83e58dbe001a1bdc235028209f413980a30ba6172c069800b003209b413f806f052e04bc12d83f70b1217cc55885b315290d8e22882db06c624b41ad835900b20504051812f01a60fec00581f314fd0d8e19e868b15360dec1b1805f00b20b1c32c82f7100e081451584dd0a4e14a421a83e511c22ad254dc33d0d160d8c02c805b0cb20b1c17b820510ea074454d8ab7809e095a558c61f0c3a248e041872a84f325543fb84510d160b6c3f1827907160e1419389f908aa11640e884370c5e10e41c8868f0ffa174c2a6827d1002016c2b585b30b6e034c369849d078a0284491427982721fdc4aa827908a20b6c496835b06b201640a080a313f204bc06981d107f6002c53fc26d04e509e632c8ab10ba609e402c8a7e94ab00fc12b49558fee04e4345895506360e1419e835706a60d545238059028202bc05d812f07ee0fec25884af038e003c49f85f30a8229544268807100619d4555c5fd0d612956337864e92ab1fdc555838b070a0c944aa86cf0fc62adc52a4abb842208fa52ac7bb14aa21d40e881db04fa269c13a880100b6049c0578111001e099c135807109ee0ff2093c127157a01c227bc4f702d52aa61a582f902a628aa52ac05914e209f24aac7f715560e1409c8aa915822aec3f18a55100202bc05d811d022211544ea800f130a10dc3fe827511d6099c4aa4ac18d161fdc55586d30715049e094812707fa003c4c28abf84d609d255ec26904ce0ff4095800e957701ac02c8141015e0474088812f095e12b447584d8955f13743644aab82721fdc5578aab125a1fd419e88070f762a3e33a8a8b0d6217045474ab5900e2ace40085db15152abe555892d064a2abc3ff8ab70d160d8c02d805f0fea0cf455d807102d202bc5598ab5001e))) (q (q (ReplayFast.packedGroup 6 0x1aba5dfc29f045d26fe4df854e977b05f44d94a5d81f2113448948b1855a22c2496c6cf125a29743614bb588522e8e0c4851296f3188c30f88d58852108446a4a5d89fa297236ac5ab0da9113e22782d50c9d1b565bc87fb0daa2ea25c1c9550ff51b563fd897316f21a4c3fd86d516f22e8c4b983650f1e1fec5da8b830fc52eee40089930ff12e0e5c58bbb0f462d8422a868f0c6610ec2ed85d70eaa20043a381ff16fe2e0c29e816f100621744694bbb97160b6c09883350e6a1a3c2eb8b0f0dcd2ee61c4838f057e24b25dbc14502a61432386c70d0edd2ed61898b029767078c11f4bb18a66153a5d7c9a3028a26ca5d6c6330aed1c6e514871a97571d5429a86e28dab2de43fd86d5175324e43e84b85865e28ba36ac78f0ff62de45c286d496371d4c19b8b1b11a52e8606f8106970b25d42eb85db0bbe20040ff8b8516fe11543ff852f0c9614f431486cf05d6200c40383130bfa15d410887e296f71b3c3ff49a7855e0cda36acba10ff62de45d185db1002174c3fb878f0d161b54156837502fa07fc3d180b5169a0b4c2a082eb16f60ca421b866b0c9e21a434489a6974f0a941a2836e97472e843fd8b7917462e962ed880097471fdc19887a3173707fc5cd8b4c97432de44ba87fa973f0bac16a82d316952e761cf81dd13812e6e2a08b7e973310ec22946058c0a1ac25cbc2ab172b061c1ba4b9382ee037c0854b91806e0f5a5c7c5f90d6125161ab8944971b2d343d64b87806e0f625c2cadd170a05dc5c34b8b8bbe1a3a5c4c31305a2273a5c3c459161e234c36e82a716721d0c59b4b85961e29e45c14b37966e0e8a5c1c9b3021a116401583a297031d742154b518a6a2d425bfc5d3136a15a25bec53d0b62158a5bdc8890ad12de604587ba96ef0d5c4a04b75867a0dc25b9c44b0c9d252e336894a8117022c4024ac385ee2b0c17c471b8e36078a5b8c1870dd12c06580810a96df00ac0ee824296db090c0de824096d705fc0834b69843609025b3c1d104852c06580824096332c4458c8b658bba1d4a5b1c0d9020d269e2f789a6960f17742ea854d0eb61bac4f0c43d08ad269e02f89a713c205041478b07025d277e4ef842a81171fec0458ac896c300c40bd810c96bf17ac1fe4ae18cae25824e4c18b06e90ffe32c87ce869b26c434f433786960d2437e408b8f1e022c3fb86cd100e194c2d586d10ffe2b7419b87d1069a2b8415383ff0d42174c2f688010e7f076c550434d8f1e1fdc3e88add067a2d544e482a3054e0e1403483270e7e0bb41a64ae98ef61d524e4c5ab1392180459c82890c3e1fe411e85d303a2076c35088010c861a0c342856907520ff24e4cb5515ba01a439f834d10ea074c0ec8b22866f1fdc36887ff0d9a201c3298b0f15ba16ac19b8ae1054e0ffc35089c90dfa139c0bb8b129393174c5af85ed0fc62004168831313922c62570c653161e2b742d58ae90bf2180457084e702ee1acc2888b35139a041c086862d0c5e18543ad875501b200ac22b86eb0e8e0e8c5a8c1d50aa12ba6358861f0ce6285a570cae90ba61a841ffc6730d061a1435886b307fa17e41ff8ade866f1fdc16d86d10ffe1b344038b0f15ba16ac19e8b5516a20a8c15383850dfa0c4c39887e3066e2b843d18b5f0d421a0c34283fd05d2269a5afc2a70ba617b44008b1903aa077411d8b5d940204225a8c7f70d9a201c5a88289069208f43f181d116b30b4418982ea96a31fdc16d86d10ffe1b344038ae90dfa01a42e987310e7e1a8419b834d0d061a1457087a316a22d325aac17715ef0544083408b8f1e0d945aa808b06562bda5a1c1d316452bde35283650dae141c5a185d3168a194c350867315ee2b2c35886b302ea2d6257bcb430ba61a8431d8647055a2d141b2833d06860d141a387e306162bdc06b8b5782fa041a5a1c2ad0b562d145ab8acb02ea2d0a045c78f01162d5219dc7310675022e5a286530d4a0d942d582ad0dae141c0458acb02ea2d0c2e986a10ce62d6e35986b116b318045994b438ca6188c30f8b430bf2180437e8b330ea619f4359408b855a16ac5a28365067a0d0c1a283470fc61c14168876116ae174c350863b0d061a141fe83ff15ee05f408389b301ae10ac188862101162a5257bc5d30d421a1434183fd0ce618ec2d586530f462ccc35785fd1006022c02f8af706212d5e1a282ad0c46187c5a185fd16ad2d160188b4496af0d1c1a182ad15f61c143918761085600dc56d8241037a086a5aac8070d961ffc3c785ab055a062c56589b10d42174c4b5861f051a041c5878151131e1c14071876f09e214325a9c1830a252d4648c838116a12ba63118ae908521bf25a8c1eb134e0ff25a7c23d002609025a6c0b51697031c0074b4987ca1b8c37e85fb0ea92d1e01b823e968b061c0864b43880211625a0ca170c452cfe015810c967b0a9c31086230516153411e4b3b880a116259cc2a7006e108c120828b0c412cde015801704852cd6210850a96672c3c1bd876b13aa13ba598c01707ca1c82597cb0f09dd2cb619e8aaa96572124594c5ed0d412c9e0ba8153020d2c9621c843d06c70d8c0764b238dfa2c8656b83e4963f051c0a486b2832b0f9c0ca4b1d80620abc214808495d3188c30f842115d12c6e30086b096332c442ab839d0ea5253e4a785688a3b081428e4b178bba1d52069c00b01a5) (ReplayFast.packedGroup 6 0x1de0c08077026d32be30b854e995b1954196837102e2060463d8ca9850a0a042ba4a0f83b61eec0ef81d1100632a41518a0e9957089c18e830f0612095c07782d70082003a507c32d05c20b14163877b0fc6089c3378cab0f1e05f4083837101ae283a655c2c70fc619bc11382c5065a31e418e833d061a095c1b880f3008a05c40c0807104fe1ba2654c32d03b61eec1ba817d0f1e0dbc19e82e118f30b1416387e3044e19bc18e830898ef0cb45ecc39712b92eee31a8884977318d419682e0969b077c63c4b1d8c6a0b82524c2df0c6a154a519c1d70dc5274e0c289cc8d1b16ac34682270f750b7625f82dc92cb0d0c3f1426f8b561eec1378593100509be13788050b3e20040fa853d0b1224720f3cb9f03ce2d32346c5a90b3e2eea137c26f0b3e20042c988030d1a16ac3dd87f703ea26043fd82bb0a7a16245be8ca90ace179c1c88965044a0884136827314661f4445e89d294671fdc531812700b20664038496583ea26043fd899311da1ff2137c59f1002164c401853d0b561eec346858906622fd43d181ff1952158c5e288bd062a0c8c3f1878f169a2594110826f039d25960f88b4d0442096c0148109021a035c071818b0ffa1ffc244896492f3049c3e849778a7a264c5df87008d1b16a43fc417b8b3e2002099c8c90ff601d643a81d7058e2fb42cf8a3315ae28a437286ef0eba1c4422a845908760e742a6807502fe05ec0b7842b1692187203ac10d020e00f406f8075024a04ca0aec07b00fa188a029c80511921fec335835700a61b0c1c589f10a061362029c66b12f20d5c361868d06321eec029815d100a0c4c3e8896f919224b64fc87fa85bb13441fe415d82ba1a3418987d112de298a029c66b12f21a3418987d105ba014c402468d86ae19ac1c48387149225da16ec1db11c62002029c2dd03a219ac4bc85f506ae1b0c531805317720e2c18c82a3057e27c43dd892d0a0616ac0e981d903b61ffc3fe88011272195c3fd861f1822174c34685d70bbe1fe45ec83ab0c7214bc2b4405383a205b40d281ad033231dc4bb81a90f1e1ffc18c80710f7609fc305829b03a6076413a827300a6105c0838b1d07fa2f5427f87fc92df0d5c4f8838b070e06a418c80710f76183414d88030b2624e43fd896f100202dc09d898504e532a62c485a90ace0eb43fc4ca7802a0e92652c07d00f21442651c129096532861dc846e993f0b1c16f45818b02200a64ec06d009d326e0eb82de99330ee423a4c978312042a64ac20d041221ea649c16701f932460e885669913198c07183b91911323e27c847708f2191422680fd02ca1b0a646c18b0a19322e5e886fc99130bec31b8472990f035c3bf4c858686197c5324c81858e32041b74c838cf21a4a640c2f7046e0b7a63fc4e509be234a63ec0d7061931ee3748c798ef60b82552caa505bd25be2ed896e949305640ae8a4898ef06a40cc8be9948e2fa263acc4d0a9d31ce1cb87f898e316840ed823c98df07441734c6d89d219742fe86ae98d70d141a388d298a7165c6294c698bae31a2547c2a9151e234c634c6770d21319e224800e98cb18042fc88d291a30b9c46882e098c716fc4384c618032008c12e4c5f884616544a84c5d8192003a62dc17f0a190a8635c82a106c13166102857898af00d42138c5098ab1654629c5ff0c4131462ca83b907b103a638480e8989f162c32d85fd13cd295e2c58a5693d319742fe89e8989b18b43474c4b83fa003a524ca490615312616b866f04560c42623c315173d2fa64f88386946716a41cb8a3303ae115c319843b17d13116211851098870e5c4004c4188fa11dc0b380a101f930fe1968370987b2b7c3574c3b8a12188261ccaab0c5a15ca61bc61915a219ec3584c3586e61ad449a81790c0217e433e8c3395a2142a618c0c1001d288623c847d144219340b48a96985f0ee42bc4027804e1582611c67b184530b63e881db100130ae21c846e8d6f097c1308205044e07d440186b7100130a61a282a906e52c5e2ea8b16984f11142334c258bfa2aac35a867b15bd308e33e88d298431dec171433b86761bf260fc0d708f130763198572983719f43574ad188522b4260cc0e313e618dc2384af983b62be260bc6370c522b0a013c0270765143e0c2850e982b0ee42b94c138dd61d22608c4230b5a1882607c68509761a7a606c4e30a1530263178bc081ab15440e881db05d61f42068c4bf09a23022004c0d100120352605c2c1071d302634183fc980f030c46e4c05817223c6066800e919323c44648ac898070b4c18a88ce98030d0c5554bff8a7a160a5fec34117f705e41b84bf985f60bdc372815117ef1c2c0754bf5865e1f425f9c29d053e1b025f8c3e517df1d2c1dd4bed83be0b8a5f5c65f058e0d0c17c4be9960e153a5f3c3bb17cb1d343aa4be38aea15cc1078be2946b041c51a850c97c7224c1dd4be182b203f25e9c467004a0ed253fc31b01ee2f4c46d452d8a4e14b427e8a7e97bf12d427a852697bb18c4358497d8636291c184830b045a25f25edc2d1062e0c325ecc43f088221c25ebc67101ee230a5eac0e101ba21ea5e9c31b0366011c523838c97a30b3416783e4979f0e843a286f0979b038c17e4bcb842209025e4c675178f0d0c32f86b2978b0cbc19887d117871e8c5cf81eb16992f0632e84e30d5d2bf632e846f15fa)) (q (ReplayFast.packedGroup 6 0xb644e5453383f623da221c2ad06dd0c1e4818306882f0ee432e84e30ae618b435741338cda16d41e0858481ab1a243348b72814b105c4e8407583de23ca02ec6770bb21a42029c54d17322c1a003c991100a25bc3ff80d5046a001c3fb805d0f1e05fc08380530fc61964163813310ea036c0718bed0d9a075c37286e3100e01d442b830f0eaa14cc052430f89c21432052c755088619ec31c405380ba1e3c4b787ff02fe0294137810d0052041c06b80d5000e1fdc15d89910632014c4038653061e1fe435b88030a621b840e88257040a15dc1e785128dc3035400387f7014a0aec02e878f12de1ffc0bf810701ae043401483190d6e200c18787f91322014c4038909079a313a35bc2270cde095c18681d1058a0b8a187c0070fee26440528053100e194c06a831900ba1e3c4b787ff02fe09bc086802905760f2442b86b70b6a200c298830f0bfa07442ba820504ad014e40286cd0d02014a187c90905c6005431b82c90596115453f405d81aa001c3fb80a5057626444b787ff064a0174187804b111623ec35b85b5100614c437046b784be1adc1138a948dc30c9437082bb0bfa15d41028257127a07cc00782d901de0c1c186833d0ce225c43fe48fb900a201c4d886cd00a5222e2c4858d04be1a661138802861f001c3fb896f00ba264440287f9141e1fe43ff88c90d9a108c3ff830f0a1613745338671088a293a02ec0d5000e1fdc19282bb132220144b787ff0fc61964163888b0ff62324366830f00ba1fe44e6842302da142c1c284dd14ce0cf42228c8705f101763f1888b0ff6001c3fb8991100a232402e869901aa0c9415d804b14e209d412b82610b6a2242445c2c70cb2035400387f7064a040c15d845913aa21d41cb839f03a2075c3fc8455009610f412b820517f101764c8880512de001c3fb88c90d9a0c3c445805d08cd222e322844709472b54350430f8ffe121c2498a670ff204d6211850a80bb0e444c88805000e1fdc464859f01aa0c9415d8549153e074406180b300ba003c35085d30be2153c1da804b0a62095c08dc2211005017632286850d061a5c1fe827504fa017420884670166046c00781c904ad04962998baa814b28ec4b787ff014a1e3c0bf82e105ce041c09a850d05920b2c0ef8bb709460492052c0d5000e1fdc43c87e313de200c113866f033a02940228a4718f2222c65540a5800e1fdc06a88790fc627bc40182270cde06744b787ff064a287c3fd80a50ff2095c0e88423139a0b7c285816d18f2318c1ab8a66833b0c9416082b9148e01c4079830e814b089c19285b50096124c47d825f0582067405249ef800e1fdc06a896f0ffe0c9443c87e3143e1fec2cf8991100a14c44f782bb11921b3440385fd0aea081412b893d03e62372461c0f70ce2121c46149ef8ada00a402587f9078a108c628850b0ffa137407b848708f11b8632886550cae194c40187fd100e089c07b89ee824b1b840924c6381ee047c24684870ff2283e4de87fa9203176c34a40a585820ae4523807101e6283c4808041049a003c052830692df25bc574c991100925be00387f70da225bc0eb81df11921fec56484c7096e115422c83fd087a10ec1ce8c6291b711543fd40d581aa1e3c3dd81db0b4a236c3ff817f05c626dc59f86350c6e0b2416585510aa611545dd48db8f76076c00387f705ce0ccc40286d112dd03563dd81db01aa136c40240d591b61fe42d387fb03b6169400387f711921b4436687ff100e108c5888c3d10ea0b8c3f182c50c6a0c6c06a85530bba0e6c5744c3d89c2142a4bec66f12f9169e0ed85a6953f119c1c88a9f0aa5236e0ed84db100a27e43fd88db11912eee2028a7e91b716940ed89f9154216940ed88db0ffe136c40280070fee17741e48b110d9a201c32982e30c6218d416482cb0aa629fc00a8243055e0a9c30b8c3c9773076c1734a7f94521d0c1d048db800e1fdc46d86d10d9e201440385db13870ccc4b348db800e1fdc0ed85a51772136c40284c30ff6275443a87fd0fc629fc07b831b0546270c46d44db8666136a5dcc1db0b4a2b2440283330bb62eec2a84007800e24863fd8055865a287a003c007065a24840e881db0f76015440185b517721e3c025891710f21f8a48bc31d122d2ee619682e11242076c3dd805510060cb40be837106ea0a8c19e80070b6a074416282c70fc6089c337831104b601de06b889880ab24840ed87bb03be075c0e8800707922ee419686550b1a31dc3ff8cad00aa1e3c0be82e106ea0b2c65483e50de201dc01e8c7b020b05440824cad865a32b41b740558096123c02a87e3063a32d412b82b50f0622745074cb5843e301a659c18119630ac41ba4c778b1a24840ed87bb03be07440038bb9065a06141b8837518ee1e3c0258185065a0dd415183710506195465880550fc60c7412b82050aea17f430c898f02aa1442658c185195f020c2894c77850606141968b55021a01ec63d4bd780f6263a507c31d01e6047a09bc2830a26143404181550dd1001e49087f90b462ee40ed81d7141e15b41e28c770ff6001c19689db0ffe19541ba836f02e205f40c0878f092201543f18bd70ffa0ee42b98577051a085c39186e880ab0cb443c40078caa168c5dc8ca903be075c0ed832d05c20b1c165877b000e0f9437c8725042e15d4657839500ee1bf402a8171026d) (ReplayFast.packedGroup 6 0x20123fac6250b6214f445089528f5b1eec3fa87ad101e195440988fb107d203e3d687f50f9a1a0432a8813123620fa3d6c7f50f9a1eb44ce883d101e20740ed8ceb15b526763e687f50f5a2aa447dc8fb1a6e207a3d6c6590cae1a04328853d133a203c40e87ed106600dc222864f05ae0b640078d3301921eb24cec7f70d02246e0c588b11652133c4e687a68feb19443fa87bd0f8a195c48d818b0f861114242899d08f91fd63fa86551656204c41f8d5d83161214222865114692cae3e687f5090a111432883c11226228c06b84ff109a2aa40af8d3710792aa669b8810909b0f042228d390b62133455483fc8feb195432b88370fea210e69b88348feb15242d8853d1a62254a3e6c10305b60cac329862b102e1f343fa85071086287417048438ca626c431588b11a6e0b846ae8b2a8feb194c40b88430fea213447d8824909b194c32b883b109a12144188d37109216c4648c53d19211fd632988171086062c32b883b0fea19446b28825006e042c06b8a21076e265a6b2c653102e210c0c58657107621343fa8651078226745104d639a6e21226b0c7cb1ac2208a296c8670a59358642385a7105d357e4d888c6905320a426587a89abb210c26587b49ab71c1c0764d598a7a07d42b34d57850631ea6aac2051aa70cf41834d51905e353e34088e29a9b076c3b68d49108d352e4d988209a931a044634c93992611da6a3c5d30ac535161568374876b133c3508d3b08ce17c41da4d43898a35062228d3899df33bc3f94ad3897e2b4a69fc1db0bb6154269ec7b91a6e1fba50eca1d109d013e2d9804e9a770094233404f8a7a14cc207804e87070e0c1bf830a9a7312144294d3783b618ac1714d358b421542699c17d021922c619688b09a6317b441a4c918c5218ac22b82e30722324265fc3b9197d34be1588b949a5b0ac41b94d2b80fa1882694c18d19612d4e2148b529a4f1cdc19c4d25840a035c1834d238576049a690c68f0c2a144a68fc319060d34762ef86949a37325417d4d198306144268bc16d1a2b08d436a4d138c5e2c52688cb510435343e66787549a1b138c46041c38a6a070a117c1c9045d342e0bf810c9a13035c23a4d0781de0c32682c62d0ae926ee33889ba90ff0cb443f4d038106234a680c6f30dd1326e3bd8c9b0dc52b36566858699ff08441614c8f8cd2323a67ec67111451f2616780db05f50bf6265869e85eb1f3445a87c885870bf431582f4839f09cc0e78291058533ee09c880a99f30cbc51c4cf78cde08ac6248111061133d61cb882299e718d431382f6945328a4377477787ea1ddc2f14cf187ca1d7c2154b81872e1b745c04cef865e1f92676c32f12cd1d5e0f685ef0ead33ae15687c48b17162c2d085971089162e3e3858b0f9133a634e84130d3d284601a8a1099cf17b434286a0952f2fb454b82e299cb0abc1538ade99c7185430085130a16062456f4ce18cfa138435786150a15337e0d686d4869b132c1a64cdd8b46336e1cb89be99b31acc14686ae99af1d6c39b833482c3058409741e183b6078266ac37b0e1603b2668ccd103b60cbc31882de99a7178434a4cd1865e1a4a667c1d903a61b8a666c31b0615332e27c848b0a4d0f9e1f381908d77131424786ba989707ac6254cc992b22232663c2c70cc6084417d4bf397e60c42662c59f0c412c6e32f8b1a992f00c464b4cc38066284261ac4e318692a3e1588a8e915f19b44574c79865a276a59ec5a1167931b632e8c7890b3199442c4c198cca30625e6c66517992ce62d68b3884bb0c6412e4c038cfa31b24c5c00d1805022e11a808a881f262c2074c53854e314a4f4c58b13d125de2d88976813f0b3c04f4a9b86622a6a55fc5e7157d23a615e88e88603190418040438b6e010a5d6c66b1759271633889c4961714f458545858ce21612656c67119592aa62a18aa8957f07b455f4b2b865e2cac4274c8b8b2e0ab411e4aef806200ac645458f8a62163c57740938c7a227a026c093009933062f4869c96d7038c5b54cbf884616541e94cbd88460f4a080c06b008a040408f439b8736077c2a945c58c36171265dc5e90d4530762ca83b9183a11ca5b9c2270cde2ffa481c2c1120529562f6827c91d307cc52a425d8b6a19bc11383c111d2160c16082b904b923a611385b516e623a25f3c4e309c22f9a4c5c5b713152dce325863d044e16d45b94cb9816e003a65bc3b10ad2253c29f887697ff16cc5ff4a9783ae014a180c64d0602120212ec64b0123291c54b8070809f0244027825c882f16542fe84168467002c00c8c61004a09842b382910a7a08ca65ac545044215fa467c00d119d32b622680f9090132ae212818d0a25321e212851098f3138c49a862f08dd05961868165061131de01283b298c719d43574bf985b203fa5d6c22306ba0c22467c2d7119d2eae0f9826097332eb42394b738612097c0248a468543089c2bf8309061a05941504a958bfa176c2c5861e915f0f0438088af08ed29fe2fe8bc0949f196c1a286070d61010e02181fb04c1283e33a8aaa91eb0b4c47a49ef8bb6259a4e8c07d112d272e1e083ee92df02e4007493d8cb6295a484c5310b1615d2481c04904c1171656886190b8923ee0c589b291ef00b408648f389ea1a24361488b85ae08ac186405180a2047a370c019023d1ade16b800e81230964048825c8b0b)))) (q (q (ReplayFast.packedGroup 6 0x189e34288a0809b249c3c8403f8ca2013401f87190caa196436f86cf0fea189c3f884f906ae0c6436186c70c8e1a1c41f47f58cb2194402687190dbe00fc08188290d9e13e43fa87e290531b3c328882914d120fe5d6860e9053089c1ab83190fea0c1c18484fd17f11fd6113835706322194361476d8b0e25a42bf4719947603f401f8653100e1b2c1a686d58fee1aee19687a2807f195401f88028c531a0407ec80f0fed00fe32c87e301fa00fc3fd86290dbe291402682270b6a012435d403f8cb21f8c44280fd0ff618a4328804d044e16d41e085830c960c4407d80f90a8a1b7c099860d001e01c401f86bb857a1aea314c6290daa115c62187f88dab01342d98c908d77013431589af04b510b606b8ace81fb10b407e45e58bca15a2313c6550cae20da216c659110a10b436f87e3009a089c1ab8319060e035c07d88f9070a05b4083442f8d0e1df2216c7f70ffe22146ae818b06bb27343fc42fd8b52167c40f40fd8caa200a06ac44d0c9d01363dd835d06ca194402680d501fa0bf4367842d0caa196409c842f06ae29a43f887e909f212d444186870c121afa217c36502721b3c32888f31086250434386ba885b0d7417e80fd085a0d5c32c8d3c885b040c1ae804d01fa0bf432a842d0d9e210c27c86c71a6e189c422442d8d9e1944479884309f22504363868707fa191427c86cf09061db4216860d111d0bf63298d6301fb0354026835d06ca1b7c367865901fa1a1c34482fd0d7a0d5c1ad835914d20ff4038888f0eda10bc3f481390a510bf636f80fd0d121a1c06a804d06ba0d9417e81390d77220c3fd42fd86ba013436f86cf110a13e436380fd0d121a1c32a810305fa200c313c60d0d750bf624188a1184d03f632c835d009a1b7c36780d506ca040c32882fd0272189c4a0835701f9189e32b88290982209a17ec35d009a1b7c081862708a20bf41ac86bb911e1b5217ec0d506ba013436f862705fa114432b86cf0206250466f87aa8c4f196408186510c4e0d5c53480fd8fd2111407e46278d9e2504442442d88ee148c21683c481fb120c27c88eb0d9e25041ab835b06b203f444780ab0e322f7c3be888285fb18ac52840d5809a0d7432880d505fa1b3c32a86570cb2189c3f9884b10720d5c27c894111e61b1c32286870c1a0ff4447876d0d7635823b6c48313c5189e32c86cf0d02210c27c891112820d5c1ad83590fde1fa42d3888f00e21f9c21884890a550bf61ae804d01aa194c6b140d58c4e213436786590cae1db436786590caa194417e87f5105213e44a086bf06ae0d6c3f8853d0c120ff425b844b01aa12cc056812c90531b3c32b86550ca229a441b8357121623cc41f47f5898e23ea3b6c7f316ee20e2313c653109e1b444d888e2809b29643fd86df009a1a0432a862b1052189c3fa886f14c626443b682de90df1b7c026884d8d022012313c62710951fd636f804d0d0e1a2445088290d0221343fa87fe909b195c42088390f66342c0148037104616c424289ca905321bc414884c910b195c3fe48298b5620a4400484d90de1b7c0268681109921be36f804d0d0e1a2432183fd019202dc3ab800e809b01343fd483f8c120ff2313c9910f610136313804d107e16ac4c888290f5d20fe0268627107e20f45498828907f19544018627009a1b7c2d58829107e21bc40f483f8cb216ac41487ef0cae20d4222848514ba032400782d714450136313804d0ffe19544c887b10feb298c3fa883e809b1ffc32a88030206013441fc86f0ff1013632b804d0ff9189e36f883f0c4e213669b88468c4f18ac31389e51079189e1ae8885109a16ac3138d37136e207a313c35d0d9a189c6a687af0aa2174c462484d8caa213469b8844909b19444218445090a0f0448988a30b56035c27f835d110a210c22286cd0cb2041c0bf88c71a9a1ebc2668a9e9087195c421483f8dbe0d7445888050cb2195c32a835d0ca220fc42688da907f1b3448a883f10661fb41ab890b0d86182427f83fc91b7236c1ae4915899a23ee2f5891491b71b3432c86550d3e133425d88db0f6205fc6a548db918e26dc3fc48c787fa1e84304890a909b195c32a88c7107e20cc2228d3909762132463c6570caa194446388370f621114242817f1469231e31589af130122c632c86570caa194444287f3109620e429e84450c9e0b6416b8c5c910b1b34463486f8cae195459c899715ba26cc0bb8abc9053189c69f47cd899e2ca23d6c5410c9d0ebe1d785ef0ad50d763dd835d0fed1aee2448a5a86bb29641ae452d865e25b21aec62b11b622c415687ad0f9a0d7429686bb0d961fe456d876d1a921fea35dc84715fe208a296c8b10a0e194c29686810d963544463892e8a5b18ac40782e086bb16ac45882ad0cae19543d687cd0206194447d88850d021b2c43784f912821afc19e85f515960d74310816d105a1ec420d86ba86bb1b2c3408941091213e428383c11146323c1ae87a9105214b2437c6cb0d02189c413883510de353455a48858c56211c407888491f723ec48d882d106e350c3d8491b8d961a0448d84f9091225041e08a6b13260c0c647491b904e231c3d548fb905e20e46a187b291b70cbc17047ad8f5a207631488da8f5b1eec3d687ff103a1fda026c3ab0b6212141e083ef07d20324026481d83162072450c3af07f920766a2880f865e) (q (ReplayFast.packedGroup 6 0x44c49380f716ed205e40288170ff904463fb8111062e1f445ffc7bb0ff602fc36a899d0f452fee3d18bdf9a1a1ff25d6c0830a2126760c2899c82231fdc088831708a2044c5bbca23017602bc00787d105ae06ec3dd859b13aa1ff43388b77067a0d1c1a28311040a17f464582ad0c4207642148b2296ef25cc35984dd08f62ce621b845496572ca44004aff8a6216342bb4ad386e62b3e15687ba95531eec2c8880094cf2a642b441138226201a40bc4e3102d0d863ec87d515521f5a036c15b00da0d8235bc22304ad07de0fb82ea8227044c3ff411987ca1c8410b41138232044c18e862991ea0af20d1c46f0c5e18cc3598d550aed04663fb86b70232068c06b80f70c52299a549cacf152611d2567c8c10f55299e53388030ff232643fe41a38d6e068c314c4930ff5068e35b811302322b3c31484e3063a068c41b87d910361eac2cc8185065a0dc419e83450d5a0c1c10285750a6e2bac2894629959e044c3148a66959f247435b81a3017e125a0d1c4870ff5065e0cb81a2928311444598a628d6f250435b492992520c1a48ec8c10f451ade08986b7123a1f4255ac7dd00aa1ec235bc451092e03dc314c31d015e02ec35b86710c512aa61dc895e8227044c4ccc317124f02c40608919001d205e4938a388227044c4cc87d3102e2054534c0fd1471296e04084149333044c4cc8a5b0fc103a60748afa94b71f7c5fa8a38924f276c515490b9216249a50ecca50485276e1b4850c9333044c4cc8a1d145e213a4ccc11319f220120e5cc230c71044e3fb811303961ffa4c9c32d12da264c5d38998907f01e41f341cb900e072c52d883f14b6072c08c8a23092629a427189db13cb23043cf49db89c62aa41a387a3065a276c15589e49553138c6368a938a1a0614546c7b107721e9a534c7d90f560614196899d92da276c1b889931339298e3ec87ab00aa209a52dc0bf039629663fe88fb93aa1fea14ec2ad1869072e08c8671090e12341e2811d0396191c32682d70902288c14e8307046201bc28284bf12290a760b48505097e1f443fd8b291109072e338811d061a0464185829d0462072c24683c506c205a424086450c9e112c56a88fa949b17b45374a238fa2283648e87fa937306141b887b58daa1f4235ec1ef0406003a2d1c3310d25046608c8113062e222c15ec0b1186104663fb87ff0d7a0af43e8831d044e19bc36a8a2313720f0c5ff8a4d0f6a20ec4128849030a168c1ba837110ae311469482a905460cf463f88c7162204645064a51800e200215ec7d10d7a0af44038a4d863a288c3fe89cb1477138c113866f126a1abc19e85f50612192c3b649b9863a089c337804b0b6a245c12f81d105460b7c1b782c51371288e18e82270cde03dc18688c9858a0b8215ec6bd12220af43fd88e90dae232215ec31d044e19bc2288497009616d448b825f03e60ad415e893f02ca01c2488c31d044e03dc2c2891093cb25b44c989cb19b21ba24f1c183190d272e31882e08d7b1fdc35e87fe933326641ba8371133b0aac57d499982e206043744993999e0b9a4b6c2cb05c125a61a38bfa92bf138c61546bd8d7a124c3fd8941891a1362497c4e3126a31b4476850b0cf619f41de840117c924ae1988a38924f28e43e546bd8d7a1f443dd86bb0f4624960c28d44923b01543d142a58dd22bec1528372922b1b5c34f46bd922a1af2442c7bb110a1fe248dc50509012456228849701ee047405789118176003c445c66f1115242e3db832f0f9523f629e864f08962bd447dc6d70d3923ce0bc850c913b2274474cbf501fa1f7a44eca39100922162d3880090e720d468687ae907f1f0c686879c905302ec00746df8a8a20a2328c0b3018624fc314c92b001d00fe32a88030cb200fc3f1403987ae257c01c44798c4a1fba01fc03f0dbe194444280f70c5211e418e82270b0a0c3416b800f106723a4522481d80e223a400747ed8186003a207c64b044e103c49f447988f21eea314c03f110a11e407b88c70f75189629e85b310dd11e6546803f0cae11e436f835706361ff432880f7199a23cc40e80f7090e26622bdc0250acd14b655e83d288f3221423c803f090e207223cc7f70cb200fc3f6862901fa189423c86930fe511e632886df0a5a13e407b88eb08f21934322857b067a110a296c6570a5a20e23f6c629007e1b7c32886810d961fb427c86bf0c12183444e887319951fb631487ed0cae20fc4198834907f1b7c3658d4e8fdb1b7c36586810ca2221427c86bf0c121b2c19688a5159118a631487ec9067076c41f47ed9a6e200235ec0bf0ff518a652c803f0dbe196432b86510c5220343f286bd101518a631487fb007e196432886df0d7a1fb405f87a10f9b0ab463c46bd888a030c29e80f708f624fc32786bd18922372314c657104e195c36f86290f9a25b441c47cd855a195c41986df0d02276c3e646298c520cbc19688390f9b1f343d5403f807e1e3a479c31b035e08b447e40d585b2035246dc4b707f91c6618e82270e3224fc18648c7863a089c18348c5818624fa458c2270339223e1d88883840215a2437c1f51239219619f82a906dd068e0d1807090972b4c3ce48438bda15a241fc62b05bd12ae2558190905308ac2c147f5948a29320dcc21f124901b603681b88e330c741138c60881f16cc20746cf80821b84149802304ad) (ReplayFast.packedGroup 6 0x1e761408c368ae31e7444287fd0686138c409885b031a15c2442c4690f3a040c442489d831a32bc1b9462991be18a43e94885990a2fac43a81bd15ae2edc22c80eb002e2c84383483783ca003a410c3230c51068e1a1859b1042068a068c0d10ffd20b6271813481a303443fb481f830a205e19883709027138c1a18bc70c6219ec33e82f710b61ad4288828b15a103463dd804301a21f8c1a1882d0f5702fc3d141118bfa04422d3cc6518461ac22b8c6b50d66180459a8c228a6708442cd8579112a14761db8c1e81a303443fb43df84222902068c04301a206141ef87b906860dcc460830f0a26139c61b83f185020a141f7cbdd05ed0f7e068879d068620b2068c0d10f450d8604d800e853b25cc35941f78c8207da0eec1dd0ae1034605e80d083ef0b143268a3705f100ee5a7803a81a31e741a1804303ee03443e087c309c614cc1ef892e81a307dc3ce829d01a2205a14ec34311f903463ce81f707de03443d583610686169c14e883487df0d0c02181030792231444e83ef106d07de0fb890b03ee1e741f887df11d228e21f8c343110907de3dd879d08d20d0c0fb810307de0fc4401866d0782204c06b8a6b1226137432489590d6a147417b48138cda0b0c17c82050c62256435884dd0bea2b321f8c7fb0f3a03441f887ab8faa27fc40f479d80861f8a0fbc7ff0fee010c409848703ee2f7c3d0879d11f61eaa409c8130ffd245e155818106e524562d8853d123d204e40987f6887b27e422a843d199d204e0fb8812905b0614565481390260474493481390260d0c4dc481380861fa43d080550f9e230427187eb091a1f9c4de87ef023a01d605880c100ea003a0fbc7ff0fee07dc2438043102620b43dc87c30f96138c5e4482d8fc620b447dc343053920b624387fc9027010c0fb84870fc6133c3fe84e3122a19cc5e341f78ffe1eec0fb87f68f4f143452d850a83ef010c4b280bd0086040c0fb87e50fa6202c536881307921234406895f077a1e9c3a5481394ca08341028a6d10261d944058131092e20242d785a7102220b440a86750d1e28ac3588bb70b8217d457587130a260edc5088414905b202c40485a701a220420fbc1f7105a123447d88fd853a209a47dc48d118b0f242b6892f0ff920b63fd80430fc620b444287d50fbe19d451586b11956138427388ad8cea2e2c632488581fa3202416c82d0faa0344442482d81a20fc64428361937a1f6a0fbc04303ee0f242468361113a0fc4416489d87e224ba1b0c361106d07de44d80430fc6125c234810303ee200a43fc39d11d921ce2c1857d038a2efa415c08107cd2086108859b199233fc6798a8083470d0c108888d199233fc44382cd059e054c30380eb0e0e1c2c0d183e48f6301fc5d647a789c624d433d867d166a1d4a2b8c39f0aa514ce27187b90f820d0c5e3863105ee257c2b886b487e3138c4ac888d13aa1fa21b0c10306c212343f587c307df166c1a181f686c31f9c3df8343113607de108888d19fe221c16789590c0e139c07587070e162f440d1c37b05562d3a021c043100d04462ba862d1629010e088831d008602c416881f680871ffc3fb80431139044e0f9800e8087010c3fb40e98b6614cc48b40438226044402180e9044e19bc18e87fd09c628ec317847101ae231c486830d0d9e22b2074c2270cde0c7407b8585118e2434367800e80db20ac3ed80550f5d010e07483f10222044c02184e300da23043d8406d89c60c742c681a3077234343d3806d01ae06e6689847080db012c18e811f02da1432021c06d008503a61f880430ce20f1c0888113037203a40258873075616dc1f740e98ce203a446287d881d319c4176810306c220dc41087b109c6278c0c2832d152625b44b480e906e10d8618e806d09c634343d38a8d0b32068a0dcc3f1008619c41e38111063a044c531887306c2012c2db83ef03720eb400780ef023e05b44a08d0d0f510fc602180bf11f601b633887fc808721fc5fd8111063a21fc07b811307e2012c08f806d040a010c4868c0714420edc57f88fc80db01b4183487f822202bc61880bf063a02bc3fe84e30ff62b8406b8bfe908b001c3d143f182220c7408983c514420c743fe84e310061fe45028a2280870444089884510fe010c1e3887300960c742db81b907e20fbc1d6800f127e03bc08f809711fd010e18e811301ee243402187af180e1f6c02a882a80870c7402580f7023e01b418e804b01ee047c18583070c9a24fc111847b1312010a43fc111063a044c1e28a210ffa21fc462c4e313c921fe18e8361118a138c54980d706160cf4636887f15190d8647e8a0d06c12116088884516ee2002618c31d01ee2ffe486882896ef0c7402580af0b6e06e4414484582220c7408983c51442034441a8845103e138c55ac59914470ee40d140d18bda1b5c47180d10d45068e68481a293eb27d408f4a2181ee2882088c1110ffd26760a8847082231fdc3dd8999113a04443e88a59017e264c3d148fd956a20b2088c11111fa02fc06180b3127e003c4ce89b993721e8a4cec33d19ee200a47ec0f70ce204440898a23017602bc49f800f1006312419e87d10ff6288c4b986b309ba29ac47e43df88720f7c47648fd910a23f434186d705ba2b22088c7ff0fee044406280bf0f461ed43dd899d0fa104460888a5916ee249c5ff87d696ef))) (q (q (ReplayFast.packedGroup 6 0xb8c318863505962c7c0ee8206839f14f443741c9808a095a054c3430fc6256c19e805301521e3c18e81c90b26167c40187af100107263c787a30086069c2658347068a07241b38a7d063a0cf44ee89bb10061ff42fe86210d56281420d8b150ff2137424a852483931e3c3d180bd0fa223243c7831d046a0cf44ee89bb1006082c3fe40a992b6014c021878f0f46132c0d38a7d017a1f443dd85ab055a0cf40358b291002286c054807d168102a605e87d1055a31c41a2834315f61c8c50b8a5680d70d94321863b0d061a141fe805f028202a405780bb062204bc007806b038a07240e74a5795f23442527c347068a0cea4adc3430fc6256c51b468d8d1a200a510c5ab0481256e1968cb3065a2bec1708a2112b5290630f8621080610aa51bc78f13321f42511c18106e928861738a3705c127be4b986b3164e2d6a4efc17d187d272e17082e70c6e29ac00b8456916f041c084836905c20b9c0098a6a916b2f4417c48ad8436010c283817d16ae30a407180df053b0dec3b58b2f0539216e10d80430a0e216c0ba8ba090b725cc5ad48478bfa272c358405380a620123e3caab0d6a2314318867d05f211b427746ab8bfa0cf431686ab0aea34940dc420b8b2617f41a283430415014e67c80528f5f103c4ee420b88720b84173863505920b2c2ba82171662115a029c6750416014c51586b1171617e4300821b0f332c9c2ddcb0f11a5086e0c38d2c80a7014c49589650fa2079e3d1831503cd082e105892b0f1e16ec33a821b0d6116ee1b282f511d1086e52086908417014c1a1892b0416086c1b288e90b171e3c17ac0bd0f45086e33a898d0fa21e8c400831503f22e7a105c78d10b61f3a029c0531009081e41f8191040e1b8c38b405399f2014a0d1c82b0c41014e40287bb034619d402980430a0e2acc1058acb0d62061c0ba8b0f1159082e2d58549055a0d0c1a2834714720da459f820b0482090c5b681e314ea086a105c67517160ab4018803713be0a943108747166e114c21d88ac83471eec33a80530086141c1568ab30b56168c0d186b106e6180458f883f1516090c0e888030a7a2dfa0d1c34314721f440d187e280a7010c28380530a92082c17a87cb0b2e0ab42fe86210c3e100c1f4867b0cfa1dda1f4c5fd0b2e0ab430f862108062aac58a8a4f068e277c1f4836902190fa65cb8b3285eb1eec2fe86750a92010c2838597055a2aac1a28347171618844ef8a2316da28e41b48b3f15ae1c6a105c05304161f2c3cd87df10c20bd43f9420b80a619d410583e918021ee21f4c8610fc5082e10587b70f120bd61688317139d082e2fe86750086141c2cb82ad1556293c2d18621068e20ac1ba87d103472f1418b878e80a7068c17a856d0b16010c28387cb108e0ab42fe8b9d14ae2c34310861f041e082c20180530cfa1d543a98b070dc627fc5b18a2280a7100c555834700a6288a17ac56d0b1628e440086750ada1a942ed83e90f5e0bd21f4c5db116d068e1f481a314421f2a0d1c56d0b16068c33a85fd13de16ec1b386b08b77176c45a41a38f8e068c3f743e98ada162c2dd80430f321f2c423879b0fbe0ab42fe82d1062e295c310820508360fa441c88898ce226521f4cc4f076e10e44f48823092a22241f447998f3219d43d78a9510011ebe1b38aaa8f3319d454087990d2224ac2ed80bd0f5d1e664c68798950326343ed49a18bda2684437451d918a147417c49ff82ea27fa535c77b18f6298c65848df86de0dc415882a911bd236e4d489330d3e236c34e49a9898e26a246dc5e911b50f9e0a483e694c705d45b84a5b96da2da2520c61706dd28ee01b8240946f005c3bd4a238b2e0ab46458243041e277e018803713bd288643087f290b719d405e885a9423107c26b4a0d8cea1ac2502c3b90bfa165460186210c3e15cc20184270a6e234a4eec66f13b927fe0c386fc93cf005c22c413f827e12fc16e8ad504d609ea010c0210765010e3528365008527962ec868e9373178434745a7862a23d45c6404380861ffa1eac3d507b616641df4043808626e42d349e385a20c5443545a78086062c18785130842169a4edc683158926e61a38343031614342898ad709c610a457d870901da041a2d3c3730562169a4c4c2890ae90a8629e840f05411d8637b876092d31ccc19c495f88422d224a0c02904b524be356861c92170e7422c45a798520dcc2d384e7162523f6587887091e714fc2b148ef89a222762f886a09027004c0188b4281b300f406c8a2882bf057c3ff479d80f6004c63d404380861e3a0afc7fb02be287a37ac67b0ea5057e02188f302be0d0c64286f503161e3a37ac8130f39057e0218813113a1e3c3fd818b021a057c56b89f913aa144c009807d08b203b41e8870b0dea00f244ec04311de204c3c789650ff6062c56b889d13f2333c15248ef85da23ba47dc67d09c21aca477c04310261e3c47787fa91e719f427089db0d6523be4fc815f08aa07640e98b248187030c47740438086201a46fc171110923162fe8c3884430794110825a8087010c3ff45e58a7e1792021c0430fed03463f180fd10f1010e068804311be1f8c05f88c50f45237e06280bf0f6923160c2834306e122163748b4d05cd216e2d187a081a31fec06887f68ae316344f340d18ae2208406845718ae21f423cec3730f3a144a409c4e711e5) (ReplayFast.packedGroup 6 0x1ff427c88eb09121fe424cc033005a2802085c043100e1264335868b067a0d9408587ff191a137435344d982aa1432085c499067a0d440858065051a0a2414185950a0e146426c46019a2a1eea28cc2d10a2e320c6348d1d0c421d4c3af842b017a28ec3dd45178b261a321a8c14715ed042e24c866b05a20cf402182ed0206263c1a88073030e1cec38482b1095609bc08587fd0c02145c36485f50c4201f408645178cd6114426e85190a2e13f45708d1500e2035c3dd82230621180633586c309ba13f4570807101ae2fca085c46909f21b242fa862100fa042c56b80ec89331804345833d06ca1f8c3ff818b0a26323426e84990cd21a9e36c86c28933106c228810309321ff421c80e311da217c085839107960edc01483eb0ff1180630087e30ffa0cfc1a080e309560da40834601867a19a427c86c90bea17863f1833f068212ac1b38595866209bc3d1861f0a3b176c5cd8800895734746418c69151e2e5446944118cae30aa132c26503850fa619883e8804310440104027804e158a23cc0430ff50fbe3ee83c10fb10fa619687de81f3200c07c87ba87cf0b4418b89ba854b05f440b429d8c9215140d140678c8a1a0c342806683cf127c45041dd8a6e15ca0e5c5950b2e1efa0e0c2051279069e05c8c4a834734ec4b741919a7632e20b0c5e118d5057e1548a62827b16dc061890e813b0aac51140679142119a021c043013a014c03386a508a20d9419e8347068a25943e8803f02be04f445b850706ce0da413780d7021a25cc0b08803034e1eec312819110020b145f681a2834f0d1c1a2809d0fa204f41b48067021a2d144098b3f18420a920d1ca970c46336c4e841918cde089c18841618bfa2c54310807d166504f64e58066813b027409e804303ce259204ec09d0f7504f63298067013a1eec4f18965115a1f8a021c0670ca6086c021850713dd03e618a89dc817b0c5405e82eb11ea03e4099c023001d02f618a894c81531da4379803c813b014c033810308a20ab404e8653008625941b9816d0152132c68a40a980ce0ab4329837302fa216c3d0409d8ca6019c029810308a2010c04e8acb02da05f468a84cb0f450276021850705a2019c15682db00a61a2c0818451067a0d1c1a280a90ada19bc2d580bd006e00c457286fb0eba29043568c2b013a1e8c265808b02da293c1ba40bd85da2c0452d872314c502760338345068e0bb45ab8b6108aa027466a40a9900616ac1568067068a0d1c02185070bfa187c31083e908062d14611406b8af6227a029c65300a5019e32980530382069c02980a90086141c0b087a30f1e070403584cb017a04f4594813300ca019c1548c290c02064440086b10c3e1c5458683e68267010c054878f00d6014c283816103ba02f416386ab03961e8c0e084cb027a2ca464282051006200414e82b10346054c07386b30d6a1ff431685f50c2e04cc639854e853b010c054878f00d6014c2838161017a070409e87a309960dcc50b829c839717f445886b508da13743fe848b0a3904f664282050d56035c3398aab0d661ac426e85f5027a200a05ec1610f461e3c05e87d0827b190c322863b027a1db20e0c1dd0f75068e034870506f61c943b7870b03461d4410c8005038203ac43f81ca87cf19f45b2429d828a20ac31141dd82c2010c28380a900a611441b282ad00d621842d5814f06de0dcc0b68145105620fc31182430ba6074414e82f50542132c3e881dd100620045be894f0ff20e441ed42a18daa1e7a14ec9491a2905160a28b1f0c620be20b0c29d054205843e842a18f1e20843dd429d80d6010c28380a9055a053c48b837302e2275414e406b80d61f8a0a7c601041a0fba0a5c14f0296256417c4161865a01ac054805302c221e43dc87f111be11e20e7c39d0bba26fa0d1c5fd0f8d01ae3c7806b063a014c021850701520d9425583e70daa069c0d182b1055223a440189110ffa1a9c2768b32834f16242c9859f1006073c40041a381520dcc25583e700a6010c1b286d509961e3c035831d0542141c0d3880312221ff435384ed09d2068c03286010322188430f86b10e2a100c37a41a38346211a353c2270cde1ad42fa876d15c2192c63e41a382921a9c0d14847908e1ac21f3c0a9054212ac1b782a90086141c1f3895905c1211e58f85f51056188c2e986a1044e19bc18e86430c8e26543b644ab943601aa0d3c5fd1556188430f86b50cf619f42018081029212aa0b0c0a9108d01ae150878f008602a40298365146e281436a87bb034e132c2d581dd10022c143ab8b2907fa191c035805f028202bc0b042a18f1e2854054831d00a6256c021836514360b8431880071556200440185b30542268250dc9e30fa128563c7895b01522816567836e92b726643d743e786e20dbc03f83e691d325cc55548df865a237a299c6630a650a8633782a08e3319bc38c43df8cc60f7a3fac66b0fe913de2da84f68f5f0d943d748c983da293228ec65b0a3923162fc8ce2854316cc15041118cb60442458c65b11891c662d987188b23198460e423383f608ca1efc59107bd212e33788b08827104c42544f7891a13da3dac03f14291ebe09887b48ecb16cc6ac4757897e339a36fc5410ead1aae01f8764852f00fc532422f86ca23a2105c66f0dbd081e14b822e83bb0ab41b980430a0e076c6388a1b12c6)) (q (ReplayFast.packedGroup 6 0x37c0bb81068ebf0cb43af45cf8b9e1e3a40fc0a302c50dbe1b783749027012c07b8743120a06ba3f8c07907b11f7621482af0c451e8637487a111a51f1e0fa8842822f06bc08b89048f8b25743d9c01705cd1e96025832504c11e860458b108f3b31942ba861e8e8712345214729854e304203dc2e70316041c086837106ea054403d80131aad1bee19887288dbb176c4ba46058cf21a3a0a7c349029d05be06f816f020d01ae175864b00d50f4632c810d020e116458789730a1a27b41e8807d01be005420083a30e861d6437d86dd09e20d243024799923230123c2c38f07120d5447c476d8b12243c44d445f888e117c3b6451d8a3a207a0e4c31d05ae087c0e487f48eaf0ccc43c46a78eae1a9a3b7ca9914dd1db63248a6686df0dbc11e8243028e0a2441f475f82fa277c1ba8347068a0b9c3ce810c82bf2bec1b8815f06dd042e4b6810a8ca314f44d644ad863a19c407b865082c712b40b1475d854e0abc1bd40f1889a03c423e40518dc2014239dc2fb05ee0544075472990ca347439483410b891ca66348c831a3a234c5478a22821f043c0508be08cbb0eac6378568837319740dc47258bfe083c2bc470d806a1bbe15782408db3167451d46b3926613443d24657855e0a9c46945e18cee27920d1c66d088a193c16981a287db0fb420d862083bb17dc0ee45c599060dbc1b88171151d169e563869e8b2b11c423780e715c915d635786b50506308a28ec18b066227241418c830d2a1a4c62d8513080619dc0aa8d0285431a1409741a7834e2d620b0c6750662027464181610d21098e35e898084a3054c355422f8cae0ee42cc8576844f0b441898308820b051c082421b888e0ff20e7c5e711e5061e16c8aa281b307d42f2408b83be28ca019c043100e089c1b2808b00661ebc1504033811608bc06c8af300661ffc56583730d1a098a06cc6cb11b5022e11782270116062c3ff86cb099626a465d86a30ba60db40b6826f07fa13d457185288117022c021822f0bc2036209fc501194503663e887ff0066089c13783730552215c086821b020e2b2c02189b10b4e0b743508b290ba6200466e8aa10aea004c0eb80d8811704fc0988043045e1a2c22881030bc214740b68187031609442d5808b09a212fc1fe85950b7e20f42e2845508b2073c21d8b811679171656b822706da2dbc0c3817513fe171443d451d8a3a04fa346c9e30f75173e3e887e30ffa0cec4f9413f808608bc2f0813f03161ffa09fc13f00660dcc131c2630fc5169e2df87990a1904fe021813f045d098e15882a900662b2c021810701be038c1314575961e1bec37e82630dde2c6450380130079132626487fe8a3b278c3dd8033159508be113822f100a0cc43d1422f900a089c117851d12e90f061e088028a2f176c57644d9989a1542255c62d1a69089e11380f8869b0a041b7424791ca193a113c22702fa091a19dc2c70fc5089e113803311021ffa113c043044e1b2c1a687a2865707541f242518b4e1f12123c03306e1089e019880506e20dbc0ba8d1d19062a3a019c03301f3010c40340bd8b2615d2019c9d500660da450f80bc80671ff4021868d136202f401f82db067a0d94081866909b20cec1b3803306a2041c06b87e304de03e42148423131e1fe414682890c3e174c113864b058a0b5c16c82e3152e003c0e88801075a15a2113c30b06220cac1238251044e092c13a8803134a24242e7886f100100ce26c80bd06760d9c19e80430d1a26c4334833f068221d40868b0f1026004c13780f9006610a444b433b8956010c19d44d9867a010c34689b112861ffa255c879017900ce62280330d650cee1ba828306a22f5c08640bd93aa02f209fc5e10ffd03e631085110bea2aba05ec7d1067a12ac34680bd027e010c36c82ed06d21ffc3d188c101f2041a09fc0bd00860cf4255868d0db20da43ff87a30fc60cfc1a08b0f11821c5435940f996aa2c3c56b80ed0e1a13c205ec043067a12ac34686d913620da41b380f905da0b443fe87ff017a145c3dd871509b2263c14682890c3e08f42e981d1027e1a8207cc13100860cf407c84ab0d1a1b641b487e30ffe0cfc1a0833b0e2b10a428946d99362250c3fe46b38f0a13c2255c9d509551a9e47783fc8537173414d860e8d1b03e440245e18d960d322e2c1d5161e2c622cac1ff027f02d409f8b4a8a331ecc264884089571f4407c884d067a20143fe89430ffe062c6a287bb0956278c3f144ab8ffe062c6a28043067e0d0469489c904c701a4394837b0ed61ba4379810d161e12ac2788263188a000c01e44ab86f61dac587810d09e214446228897002a115c31786330b8903e65c280f90fa1042e641887081f3010c40384ab05da1a2c1b280f90db2042c3438673067a010c43487ff031627343fc868f0a1a2ed42e985db09ba055440086c7131e2c2c13f860e895703e408586730ffe17840c58d2081f3042c323833d0086146417686870ce618ec228810301f2168c3d188a509560d9c1b48bc5062a1eec5808d150062219c13f8af7131d12ae08586730b461e8c2288103131a2004255828306ea05b468a81ff188e1eea07cc5930b5603e2255c10b10d219cc255814706ea168c3488d4505461e8c2e987bb00be07c413e4519821619143f1833f068212ac1b483310f46031c05a800f0376041c08680d701c6) (ReplayFast.packedGroup 6 0x19f433d82f7051630ca3d8c4e30f610aae1558bca851f041c147810893ff076443a495f93622332121c5a10cb22e74121823d03aa1f243778b0f160e188c4af861e8487090c2d0823b16222c3c485882b0cad090e2d086ef173a090c12081d5054e2d72377c0310ddd090e121823f054e0abc1048b5c9007193416a8802921f16dc487416582ca1e0a048c671148e292c04849ef863e23c605c88f511e12796261869a8e33022c5318cb10dd103a638c80ef01d1277e2cc8c14835706ac0384075864201d24eec527081214aa4e8c4dd118213e2253c671096e129c22584a9090203dc24e498d89c626324e5c61f051a263a14cc1ff10c1056e13e82750112056c14c49c993920a9246bc2110b36038c44a41f9834206d4038401b8a7a07e42d988d700350a6614c807084b7012412d49c9866201740b049ad896e26a626383fc90a7111c25a8852810f021c12b45238cda111429143a194f20e8201ecbcf00790a7613585e904e9068e14e81a292d31d141d0492d898212d41fe402d8772108c628847308ea00b422084e510f515f62fa857c851f01e40ca40a5851e1f4401180a503a224b242dc77b12d107160e282308c4f22dc34c8585078517ae2d487be8963291c666428f83fe02920f7c42307a60f6c01a8abc814b07bc3418643126617ac05285690ac60e441d4840d0d461b442c4863b0c8609f413d82a3057626942de87f90846216a0f7c1ef0fed025634186d504fa09ec584828f04da003404a41ef8046019e23c89b080471a1434186431142008c57a85688047008c0f784b100ce189a0f7c1ef12dd189e0e887d105ce26b436a44b18d061a1445086430f8d019e31386830d0a22844d484b11392019a313c68310ee189c3d189ad816e2612033c6830d0a22844d484b1135a1e3c4d8868310ee019c243882d0ff927264d689b70f7526b6341868509861b441fe85eb0d4512c63fc84b10d061a145af44b18b62114425849ab8ba6317a4d4c6430bda1582258c9b10d0a1a0c33989a909620ff24d4c6a30da21fec6a08a7f0ff912c626687fa85e318d41788576895f12bc258864e825f12c409749a180661e3a4a9c4f10ed21d9c3a6875307760772244c48908ed23962d8853d12a5148e1e088e4812f149c04b85229337194c357499589861a7a2e2c3310b89135e32f84d687a305fc1e8498d8cb62ad24adc65b052116563328594907b0d946914145828e0512409c59d1079053e32f814e8297197c0a547ff864a256a392c66119411c362cb87248b5b16b438640f1891a03c23c2c31b1025141e18c8784874f123c1d344978a0e125a24ec507093906de28381b689ab141c26a449b8a0e126a36bc5070dad10ce28384328a0b141c282452b8a561ffa292c5250ffd14a629487fe8a4f149c3ff45238a461ffa0d8c1b10ffd06d60da87fe8337066c3ff419f833e1ffa0d0c1a10ffd13ce27987fe897312e43ff44b7896e1ffa25ac4b50ffd06ce0d987fe8907120c3ff448b89161ffa244c4890ffd125624a87fe8a3f147c3ff451b8a361ffa290c5210ffd10c621887fe8a2b14543ff44fb89f61ffa27ec4fd0ffd13d627a87fe89f313e43ff44c189821ffa263c4c70ffd131626287fe835706ac3ff44cb89961ffa248c4910ffd130e26187fe8d971b2c3ff41ad835a1ffa368c6d10ffd123e24787fe930f19b41e085828ca307d432849818b5e2e1a20ec03d02090a8620e8512812b0a840388095028125f666c86d280f70cb403d44d78d621abc1a484d692ef29cc2b444ab8bb612ac347495d865e25b464f8c831a3a31a4687495b835e088c4d5890490fb0aec43e494d8cda0f04620494b85b2341a4a4c5b7133d22462da88909287191c666413d827a07a40fd88dc9237150400749178a7a193a131c0b904c503c61e080f0922b0aa419f837290a312144284913835e047a313c5ed129e189c59449118a8a19bc16b864e86fb0c941be88f910c703cc18342918bfa164c1dc8c5910c505661c4829102b2261a479c4450cda193a475c93f01ee0c6c370458182361602474c4e7163e1432472c48508ed0786349869505be2fb433c81d703c1236e33889c501ee122c48d4863877216642fe859101ae354c4584803992611f22b6c5db14a6218a14ac56d05291db62b6876c853715b414d46518ca2200a0d1c1a31005098e1318802853b0a7440148c7996a200a45fc9dd100522de5b988028c4b189440142218442200a074c0e9100521ce4398802915f2454401488b9116200a425c84b100522b645f8802881f103c40148a5918e200a3b2c7651005082e105880289ef13dc40147198e32200a027c04f1005097612e88029137252c4014891915e200a380c701100522064bb880290ff2bf4401486992fa200a433ca5d100521865be88028e271c4c40145658aca200a42fc9811005216e4cd880290a3244c401422d845a200a112c225100508ae11588028c1b183440146098c12200a2a2c5451005199e33388028cdb19b440145b38b66200a2dac5b5100519be33788028b6316c440148478ada2242118c56d0461183e2b6860e8b0f161c401457f8afe200a2c1c583100515f62be8802908315b442846138ada184a2a1c543100514f629e8802878f15b41e345b98ada16e21e2c56d078916f62b685bc907f0e2c1c482bb064d20f601b8aba9057))))) (q (q (q (ReplayFast.packedGroup 6 0x209c2ca87e88dab1f3c2ca87d88d9f22e424046bb884e188a35bc1630281193654b8cdc885b164c2fe8659155618c445882f9085a1ad20cbc659032d141e0bb834b0a0d18f60bf89cc85df2f3417782fa8b732cfc56c4183830605cc395430187ca0c022c2c48f10a515f62c98b78868305e41a083728af72b5c1f289e710e9157642e8215067e33ca132c2c70f6a0a5c0a886fd0dd21c9c1f2808b04c9156e0c68714807700ec5104559830a258c086450781be052c2738156895f0cb446f8cb310ca0d0444241138996044a256c5cd0b0d129e30486c888f71874142872a883b062c4b58a01020d102e45c877e87db174c2af855d0afa18721f3c4dd0e4908de33b86790ea9039e38382af046e1bf439d80e705f50df632c859b114d0c36167873c86070b34180c33715850bfe35786b1069613ba162c5af168d0ae6052891682b305641c342b582da0432099c6990b6a04ca12fc40508060f6a129c61f0c3a0a0c491424f85ae1eb20e0c8bf03820c22124c3331a3a0ccc641824591a231a43aa41fb8906309a0bac59f12da2a94697871903be075c0ba83e506e21bc420e41f385be292455282c905961ecc5dd41b18b6a1bd20cec541121d065e2cb8a90830f12ec4bd41698872138c43f408783ea021c52a413386320d5452388f91461045625784b282271b2c34f406d863a1ff407b8671026606740b4848d090e044c1e2869911122f6c23c82c505c21f843fe80f70ce205a42468113078a1a6418e890d0b0a003c419806c822704543fe80b1015e05a4243819d02261fec0c3879e822b04543fe4187833a1ff402180f70ce2061c24089d1100d061e3fe844d022b19c418e80f7121a003c05d811500da0cf40ce813306e206143d1416980da05a43fe816d033a04cc5ba416980da1ff407b831d023e1b840258045127e2224111869902d201c208ac06d0ffa19c407b831d0916045449f888904461a640c388ff00e2093c0b4c169078a251a0c3c0450362047a08ac7fd091601b433880f7063a1b8436781b105fe23fa036c7fd0ce203dc18e89bb0c9a01b4245893f08f61b8427d81b1125101b63fe80f7114a0c741838205137619c40c383e7033a243403685310caa16342bb83b7060213744608115001e02ec3cf411580da1ff407b88a50b1a14c432a831d060e08144dd864d0aee0edc4e2848d0ff204540998bd8822b1ff418e80f7033a0f9c2568671030e243400787d7017604543d4406d83e61ff407b84ad063a0c1c11189bb0c960f9c0ce804b0e86065c49f894900d907ce0ce87fd01ee229418e8307137619c40c3890d078a0c0426e88291239067600f87f682670c7433880f7121a0af4099801f0fa60c7433880f7121a007c50486d4826708d4346831d0ce203dc48687d114121aea08bc94b001d04563fe84ad1241044e04d8235016602bc08986bb0a921fec17382e105921f1436d4113815e21144004091856a1ada020c0411755007e048801f04a60c7412481150339007e048831d048a007c07b86710b0a2434099401f803e024418680ef06f9007e122831d092e23e412f81130122007c24a840a803f091418e83ed003e03bc183833d05b225140f9845102261ff44b88a1c803f045c122831d092e23e412f81130122003c18181fb003e0f8c2dc401f803e1dd2122c24506ae0cf404881f505710c1632a83048573081440381130caa210415c42458122088c0d782451429125e1aa8862861b0c7418641f383e61fea205c1f50b7107ce0f980b3001e0fb60f2809086fb20dc0f9c1f301210c3648289128493024418e8249008a291c18343058b260ae62fe8d051555024e31e8092849f012c24a811e8123024428382b90ffd093632a8b98833b011418140918122067411181af063a093c08f8045049a0c0e5238384849f067411181af063a03cc18188f90709067618e837d04ae0114523830c814f1374656409182260c74048848b16f6125424887fd13aa20644ad8830812715ec0494091833a0c7412780a705820df4048821f180e125a053c113049e0f1408b819d063a0e14523835506ae0114556825704c2087c18285b9014a0fb400780a70c9e15642ad894f0166125c25388da87db009400e87750866102c204894e849f044c3c283c70926012c0ce886905460b041be87f5040a093c425883b104e164c2fe89b507d9212e0898593109521a624987850096044c08b831d070a1e9412b83570b1216dc10288691097212c50ec9d5106121a641d893d1069212e2718110833b0c740ce82bb04ae1ffc17f8384833b1904425824d0339212e0228a47063a0c363ff838482270c7434c884b0226095c0208045127e21a2089c1e50d320c7450d866f061a03bc0894a1b85ae0b640994a15863a0e120c8cc670321281e202840307a5019e2288066940b06c4218852a8deb151408d89868d53349c3ad45c3814a2ca20d2c1a50f45104620883bd17821bd43a544118d5210422b7c3210f1d104631c856f0b862f941de43cb882223b41e5850a85730ae40d7495991b21e4418f8788929307ec4a448598a7a158a2cac65912b221641a4834b09c61ec4271882d15ca16545168c090bf230ca3d8c50b01021432238c4e30f622872177c63705de11c22b7c62d0ade2f024acc85909c606e42c982f302212166271865910b224d435a895901ce) (q (ReplayFast.packedGroup 6 0x19dc2eb868e848b320c68e8244882b2af44cb841484730aa461d8914841f1a2c34f869d096e17a428c41058b1a19542fe893d0ae61af41078cc512a20abc11c85d50bba309408288d2894b23ec270897c8947054c278445d81ba041a215c79b006620ba201c59d18290fae3c98033103109ae2a3826b0ba10f560ff8842879f0b4445e80c10f190f363f287e900661e321e3cb110aae154c2ee85350c7d0df60bf88b286d7111c22e84a286c31a0c660430b8da20c2a03ac0750d3a1a8c34189ac85570c5447842518a8e2a7211dc52b0a4e102421a41e785160a3414b419782aa0942090c1ed0edd047e2fe8010822319ec5c74069887624ec3a8401180220004034848b0cb20df4299862d09ba13e4357880681cf13e4403407d8142047a03ac69f096e2b52034c00100ea0f7c2cd821100fa09041568121054e0abc11f80690022040c32c837d112a18d429c815101ca039c3748ccf07ca005c47681110fa60314405407d8002004408182110b36196403e857903ce18841e7803b0ec2290203ec02907be01d41e3800100220ab4090807d0222205440888090bda029424a869d0d421fc428f880b08fe0faa088c011000206cc03a83df055a04841518069067a08442cd838b070a1b445bd8321109e1f7c0cb8cc708da0442090c839106a203469880a50da21a7203ec2110b3619646174075802208442cd865906fa15e4319807d00ea08ec1dc8120847701a4108859b0cb222540a881e70af20044081800105560a9c382874f04760a8c0d9833d077611b443a811107160e145bd83210fc10aae0f3861f0c42177c1e7842b0ec200ea0f3c2af1a5504861e783cd0c42115c11d882710ea03143ec40758ffa19642cd82110af209041538069112a054415786e9054608fc0e8807d06fa14e4316852f067a0f7c0008011185e03942368ccf0dc61abc00b88ed055601d409081e710490aae3ed884903cf0c84331407583ce01d43eb41e787561614533407d8b360844008810300d219642bc889502a2079c1be85390c5a00044068c2f01ca11b4357807d1512090203eca890c3e18845a785df00fa33c20f3c33f055a1884120807d079e340401d41e3953215a444781ed11b904863ec8c2f0fa9037e334880680d3166c44340018422166c32c889506fa15e444381510a72037c19f800101ca11b4034836b0a1901a65a782410dc6329437440018b36221c06f837d0a7218d4108889502a219642bc83df0022040c000833f02a208442cd806902421c143a7851307760f3c43c8367048101a61b482e080030cfc108800106d6063411e8b4f0e3a078a000c21102420dec03487050e161c7c3a785130e760eec00083cf17650486155807d0a25037e2d3837d0c6a166c4438211112a054432c80110206037c0e881ed040208f43ae870b02420d8439d412182a2165454440df83ce169c1be85390a5e166c4438211112a054432c857907be004408181210b2a0394544823d169e037c38d41218b3608d40908283055e1c143a783bb0792108c2de8d470c39037e1be85370c5a166c4438211112a054432c857907be004408180df01ca048414182af04761c141ea874f0ef20eec211861d04be178a1eacb8b15121af432b4121982218841dd84290e9e1bdc01d40df83b20df429b85390c6618b431a859b110e084444a81510cb215e41ef80110206333c1f2870f0e0e037c39d8b8b066611b4501812109490856190892683cf21e40f340df8cb2037c14180e683cf1fdc2d3801100ea1f4206fcc110482187c310807d080600ec2f187630de100463c788d70b361e3c10886ef0b4e08d4396837d112a0f2401b86d9102614bc29b80df0b7a0a9c0e886e9042a1d34008801707aa107c44f8567039e079c469472d8b36084437786590f920df42bc88950a721cb41dd80df054e224a396c6d9169e2fc22d3c3df10010ace29885fd0cbe313c42e86bd07761d3c3a6872d162e187430f84290565131e1578414881f0a244c741338266103a148c03f05210c2e18586a30b4e0c2e26389ad126633020acc1590615080e10185b1133d1ffe1ce8a3f13711fd626187f1113a174c2f483fd0a9e0e440c347f189861a82142c623050a18722b8c6550ae11e963358a45062118be2db81f50f4915ce2cb85fd084610a421086bd0f66044435a86af041e18b4317867b184615cc3a9861717dd1ece2cb85fd084610a421084e309ce2f8c29b8adf17ce1c323d4c3d9194e0f4a3cfc4e706962edc0a5814502ad1e1625c85188eeb1e5c01988268e7b0294471451987fa131c28c440f881e22fa331c1b316f60e32313c4e5028e144230bc4e51339020604087f088df0ee432c862d0c5e2a14117441189c62f0435e86b50c6218bc208846e8aeb17742ea85ab0ca6108c01b83db0a9a2b6c30b8ce5055e311435a81470ae901e6211875311a61d2c1df83d900f2144a027c6270d32013a10ac2110cc6229c44a8539140100b61dc8cc30cc232240718213042a00b2393c0330f1511d64e6881a887f0ee43928475087e038446946f58906228a376c7c30f12230c3e046bd89c2306a0c6c179031a1bf231fc6ed08a512b61468988889302942658b288357066c0d541e985a2192431f84450892111c35e85630ad222841d583b1001e0f0c2de822b095a2a9a0cec1e903391b862ca87968db7) (ReplayFast.packedGroup 6 0x1834403429386ae201a133c6cd100d0996333880684971a2440342398d0e201a114c66b100d089e24288aa832b10540ca421f8cbe1e7a01dc5ab0075080e32d857283cb196c3d941cd8cbe0bfa077c66501dd07161a483f0837f0794125404f812a013a043c2bb010d06f633089de817b195405e41ab8cc2100a01ec5a913f9005600a803c82f31904401401b8646006a0bac62b05e105963b68aa882970d2c0a5415f8026110a0adc1f10ba105660f6822882670c64099413f8a7a080a08bc4951409044e149815a81f30c6c24b40ef81c60bba05fc9a90d3502ee0098c9e812b01b445b84690785018e0d587a28047008c5c288048047018c01987fb0206008c032407b89ea201a031c80100ba018c03d880480c7200402e880514a2200402e8095100e00cc3fd8103002601941d382fd0ff2018c16f863505920b2c697839b0dc6057a04ac7a300661fec1b28805099e1b5c564407b80661fec081868100cb1e3c032807b012a02ec03d85d30026167c4b68aa503b60dc41ba82a90e32055405f8c4502e902fe36588ca8177062c0be876f0f4501963c7807b0ba6004c40380bb0b3e2a94031c01312da022c0af806500c61c6205dc78f00f602562f6880080f722a43d1807b0a321d7c403405f899a2272009c01306ca203c19687a305b602fc07584cf15921b5c13380bb1002167c07786850d2e0ff402f80950a42118c20c409580be19142678a9f08ce02dc0e8840704fa02543c1819b0d6e1492077c013100e0b6c40780bf01d60cb43d1836504ce20042cf80bb099e2b2436b803f11de0ff422380b70192003c07c8a9f076a1fd40ed852f0c5a14c43dd8911112203ba07cc483091e1ff43fc89e9122203be4b285ce80270cb43d1880f017e0cbc42680ef0bd217c41fe84bf01d61dbc3c7826f0bda20040c58447027e174c05b80c9020e043439f8aa1001e035c00987bb03a2075c3c1841d0fc60b5c10f866b0f4a193c02c81cd04e503be45480eb93421fea05fc32d0f4603ac40380bf08f103ae407832d0f460b6c197884d022602fc00140bb8d0617a445487fb0006132c02186a300cf1b2c403405586260b440ac82268007019c02a87fb0fa2000c3f1803f0a1a05e456b850b0f6200cc16380bb0f8a03ac14b833f031a1ba43a2870901161cec1e588ed08020e8a075c179017606f42bd818d067e0d3205dc03306d2115414b86ab0ea206f42bd870680cf015449b87d080ab1fec3e889f900d21fec3e8806701d602ec3e8800300d203ac3fd80550f460b7459a87bb0b7e074c0ec863f03a20e442f28c2d0f7503ae3fd80330f1e275403640bb9656076c3dd406983c22012001c1e1100a1fec3e880550f4600cc07c80030f1e019c0348b2b017612fc40082dd15ea238c30586090b9a1ae407582d905ae003c4c2805b04f503ae335842f086e114c1c885e501b226140e280ef062102ee25f880105ba2bd41358a0880d31fec4fb87fb0fa2019c07c8003006619ac3c780550f4601a421085090b3e00fc56b855b09ba2fb407580bb05520dcc19e828d05121b2430f89090ba6182416e86a081d71fec01980030f1e13940aa806d15a502ee01f87a107e603aa034c59f15ae156c02a87a30a2605e40348cc50c4617042ee80bb0b7619ac14585ff18e21eec18e81650d32045a075c6fd11a60f9421d84a10ee101a6154836d0dd21f1464d40038ff61f4407c81e100061f8c3fd81970ab615ec37e886504de079c11c40038592000c0de82e2800706fc3f186a5059200143fd806709ba00fc02a87a30066065c14b87b506d20d9c19f88570006199c2c9853909be15dc2fb846d00d203ac31c870909421c0a001c297067a00fc36485f509be129c28f80050006167c0eb8cc5162210a413244df8a7202f20dfc7e30ff60b2416f81bd0f6a065c0df81d7000a019c02a87a3006634a4432837b17ee1a9401f843909be18e433f85bf0a3f1a9c40041e197ea2e0a0e4cd1d18d2320c5fe851e82cb19ac18e81e505ae087c0b281c880bb0174197895680bb0cbc02e896d03c11dbe35286cb1abd1d8e3238a0a8ba30aec1394207840e17423b0c4bf0f451cb602f87a28de31bc43d1471f8cea2f0225ec4bd0f4500660fe8019003a1c7647382bb134a09ca205c4f3081612ca260c4c1130508b6116857e8e370eb4441442b885620522c0c8c70b0219b41e1470f88f21fda37bc1b310d91ab63de80330f810fae1f588088cef1dd440640018f3e000433b86ad14d91bc609887848cef1e9c66c86070c5a12b435a46698fa633ec40a4663807e197c3e743ff807e0ffa32bc7e500861fa22c2c3ab0b0a04820a2c5950f85040601f8197028a311203ec04500fa0402317c9f104f9105e3df84170f85178e4118417107106460c887a28b4f26c403a459d90560b1c1718bed0c9a2a5c0eb85350aae280444b81088aaf06240ae810c898b074c43a40f18cda03c2224c4c50f45099e39e86d7089108a61148267154d032e06587a286530ca43cc41ad835a1e8a2a9c0070f760c7c3e8454786ca0c9446c87b68a6f3194208453583ce187c1408283052d0fb61c88ae707d914ce36889e485a70cf4507429d85a61eb2125c29d049609421b5c64506d5147e69488d28a331b2c4f2441d8316245420e44f9888a21421c0c2bb0c5d03c60d880f1001d01461c0805089e3))) (q (q (ReplayFast.packedGroup 6 0xb8c333409790021f2c10782e30fbe076c0d982ed05fe147c4178097071617044f8831d065a17d400882fd0de2045e08e8526812f06cc17f82ef0992025c4f880590de2132c08b8823072e163c17e86608997039c28a88390132011c67a88ec82c7083c0b1878f05c70bfc0d983210bfd058e332820f02c60bfc171856f0b810b8e17f82ef13e215bc2654163841e0bb428f88010c1e1eea04bc1ad05fe0bbc26482e313e20e3c24b80af023a058c04b460f8b4a06b417f85db0c1e0e2c20ac2a313e2187c18e84148c1f06b41b282ef13e225e43fd410f8906043a2fdc57713e20c740798943097d043e0738227021e149a0fcc1f90715147e10781ad01960bfc3d58327107e17ec1c7436f8472183a155c31b0ba1083e33f863f041d067e4d8806713ca17c42f4819e841f19fc3fb820f0a3e008c344836f0fbe0aac3f9436f8fee20041b787f70a3e008c335867e8d1320143fb851f0cfe1bec343c0230cd7032c3e8451f8f1e19ac3e8851f0cfd067e1fe807b033e1d0233fc0750cfd1a0607587f68cff20043fb87fb00661e3c402805d86de0bd402e87d0833f130c24880b3033d19e60668229131625ba335c821041d09de4d282768ccf001c3ef46659002184e00387d0841f1fdc107861300ce20041b788048c27184c2d388048c2720043fb820f06df0cc4480420f86de1ef4107878900461edc06586ac86870d0c3e8436f9002083c3fb89a10ff618fc309836f0cc918fe4d8863e8ccb1fec06587de86df169400981db00460dba309c801041e1fdc4d087fb0196184a308c6110d29198637888ed047213d441c463f80ce2652107c63f100a26c4033820e86df0ab41b7440784ca08e420346418f561fea31fc7bb05ea18ae40087f70c2733443e8461198ea1a3c2f0839d0cf2335a306c5f509e9068618c80ff057615da07fc29305fe0c6400f8229034207e4111890506121d8c16c84bf01ce03fa305c22905fe06b41498319071a23e418e833f065a18263238239052a22fa2ffc38f071217ee17789f08b930aec18c838480eb26c40338074833f149c0cf812c880b11140b380c90d0a244400743a595ba1c143a489a30b1a26cc5ea83a5032a101462f44eb8b92171c38044a185761282212c07b097d0d2e13389b1033500662f4801885870624212851281b7234c43880db192d055e0188aef1a35052e1a58b1f0296055c161811109d60824438428f851e2c7c08345d1960606640d48be88b9f06a403845c1870e0e2415b81f88b7706d4605419b8d3a1a7c67485e903350dee3258af1117908fe1bd8c970062036c372820903aa08fa2dac51d1009110e22182728a1300cc3fd85090a31163601b803c8aef0a4c17f838c80ab08a414980548ae717ec394444d889a2524007452196d60f420d1c1a30a4115661cd86a08a4314843e845238d3e1a8c60789da8a43008c3c784790a3f200400387aa8a33008c3e8440188020e82282c01310f10d0e0098bb88347068c1a145018fc616543fe41a3834611e428083730ff1140623c80c50f1e05f461487f90d1a12643f14373818a13fc3c74343819611e20d1c50113c620142808343034611e43298365100214c42c688f106461e3c0c5896506e632a428285038736140a282c8f106461e3c2ac818b0ca623ec3f185070222215c4694343834611e44f18343074f03143c7434392ca062c2da8373054623c460282e9021a046c4a041a388f2032c28283a70986123c0628c050f1e23d40be83150fde068c28c87ef068611e4247842c834711e40d1851993d620d2282c6530b3e0e9c261848f13c61fc4062836b0ba61e3c23383910a9e14bc31a862d0a6222443fe87e312ca27ca280c8050a0a11e41d387f10ba6130c24788010a020d94602836b08ce0ca41c889111552271a282c5010f1e062c459850108f214143fe4509819a22f2282c485088a1e3c0c58365065219c451a450386d22b22280c0c508f113fe5de80ca8933301408681070376126227ec46518ed13e601987fa89eb039c06f834c89bf039c06f86f489ab2a2c40244d186621fda267c7cb00221fca265c1ad071d132617782e300e112fe1148293067d12e6125823907f9129e135800e883b121420e416789f2059c29144a1864a06941c741c78e5a071a113c4450906037c07382270efd125e02c814088fb0324633446d816e118e064800e88a732fc40644438b9609f221dc015021910be31e839a883b11144a6435f88fa059e0b3835e88330db40cd44158bea0cb2203c54305fa0d342c380e70785100e50086ab06a20a3a024c0490862016404c425b80e21e0c12d41b7816a003a0cdc76107f9025e2938097033601c2098c131036d0fc609884d4819f04c4067406182620182096c131025900260988008828305043d1419b83361e8a1e5c4c90f450ed625c87a2833306643d1405980b21e8a02dc05b0f45032606487a2818f031c3d1413b82761e8a0d4c1a90f450e6e26787a2815f02bc3d140b7816e1e8a05ac0b50f450db626887a2825304a43d143698d4a1b5a1b3c6a515590d7e352850486b71a9430943598d4a18421abc6c9100d0d3635f8806867f1b0c403432f8d82201a196c6c7100d0c7627e880685ff2dec40342fd8c12201a178c501100d0bbe1ad880685c70d6440342df86be201a16ec4ff100d0b2e2818806852f) (ReplayFast.packedGroup 6 0x1fea00ec27d04ea022400e813100c2033c03783f913b102a607f801500ba023440081bf06ca02a2047c08f0f7506fe00a8077036b2f0c0c5c31f0f7503fe02e807710021e3c36e80c50ff502a60bf89cd0dba07e2048c8d30dfa25a45d840778fa201dc4c8805c80ef02a4400805d002a02340c580ff036a0a4c3dd85c9037e05b40cc81a903a201c449480770121062e02e880101fe00540c58801011a01740548015036b0d940da41bf8bb6167c55041b5807e176c2cf87e3067614d45f68aa103ae06d40cb81770a1906d65da811d940204720c5c3190f75056e0da82bf037e27c2086c211111a0bec0a88a890af903fe0ed84aa8153199405486410f1d02a640086dd00bb0bac02e8804811f07c415d831f10fa0e3c26481130112023c0ad85cb0e39017600a808d1002099c4d8869d06c21a7c67480a902f601741a5887702fe174c3fd83f113aa127c62d8107167e128c0a987690ed61c243ae855715ae11540768227182d01760bd8015011a2004184834b04ce26c434f869d19d20172054c015011a20040bd82bd031605fc13389b10d3a174c62d8b53139a03fc0bf89d5137e2c3c083810d073e02a4251418b9362099c146818a857b0d944ac8919057a1e3a02ec5d30ff60fc424f89bf15ae0e7c1ce836b03a201743c7436b824a15421a6c1070e2a2802190c2650a860bf42bf4309802a099c4af430783b627e2175c665100a0d2c00a42e98332173a160c7c1003e1fa2146c31f036a0b0447c81bf899206641c441b5870e0e3c0d484c8823b2a1c45a86fc81a72b5c47e400d801a034a02ec0b106420bac06088ba807705fc4ea8c5b020e203426e80d71672226a019c78d00461f3a00ac7f700ba26c401d8235011a200417481b5030a167c183861313c607c43c683cd00be00cc28482eb180a0dac0df83fd023a083c43b828d021a215c35083c90ba6155c00a854e860f040c3098323079e21aa174c7f7011a06d40c2805d136200ec11a88010b3e245417480eb08a2017c183830907fa12ec22386a10ba625ac3c78509023a215c24c843b0a9d0c260f8878f0a120bac0df8c04860f12bc3e842e9895e0ba406287d085d32084001428d811a0f1414680df05ba1b3c3a0420f84ca151432741b58fee06d402e87f713620ba43d580cb041d0ba63fb808d0b16000a146c49b17a50a2e2cf859c84ab2edc272896080bb20143fb808d00ba00cc3fd80230a3a19aa02ec8050fee200402e878e846f09f413a805900b6211c55b41f98bb618142cf8c7509b2178400b83a1031e10840c4817708f6188a01dc03b0f75062e34e84130d3d03fe46687fa807700ec04681031002169407f89b10fee00cc0c58acb055a0dd43fd805f03f20d443d7832905da08a411b86a10ba625ac4e54237867a26c425d8c5b16a60ff426e898f06ae0a3414482fd0a6202f20fcc1f9007700ec3fd83a701fe00ec3fd87f7046e023415681850f5e0dd211bc9b10f56083e032878a80771fdc04688010b4a0ab4107818511822b5c4e98acb0ab62e740aa8237047a00ec0ea8a28846f3254207422796a2187c1f2828d0df9083e2c584510fee000c04640ff900a03fc3fb820f0a3a0232107c0ff03f31fdc0dac0330d0e1fea0c7c6050a2617842008c7481ff1eec402878f0c56031407f418d93221f4a08ec52f0a62099432740ff900202343dd87f70ff6201415685a10ada176c3ff85e10d1e18142ad861f046e1d4c379803b0516234c0c6850d02aa2b2a04bc30917f20c1a046c20f011a0bfc2d3408d841e0bfc046809705260c6407f857711f20c741968609097d025e08e8097041e023417f80a38b76132204bc20f011a028c3f9831f012e063c52887de812f028c107808d063e1f7c528820f06ee0de4264833d0146023418f87df058e0c943cd88010cb20bfc4f9883901ce089c218882305f2193404b40a381460476046820f05fe20040c7811d0b81063e17f812f85760cba051c0a3041e132404682ff100216ec08ec2350aa5028e10782ff011a0a4c17784c9023a063c06f85bb036a23e4400859f0bb607e4113841b0a36187424b85f5014604bc1a6422780b214a404c83cb04aa09f413985cb0be507e6295841b0d1e1874339860c831f23e437b833d1002176c3c7868f0c621b143f1407d836a124403e411d841e132417f808d0b76083c0468801046a154c107808d00f613240da82ef11f2016407785150796026412a839681df207c24b407d864a01f2046c08d1009025e06b8227105d02363dd88010b4a083c17f85db011a0a4c02a80970c260cba04bc2ff082902364008097041e02343f185db0b4a0bfc5a880ef065a17d430f83df05460a5c0fc40ef85fe137418e80e713e21ff41c580ef02da08342dc408d812e040c10782ff05de13244f881b5031e1f8c10782ef13e2132419e880105fe047436e87fb011a120c24787fd0ff2038c4d1408d836a0e3c29585270812023425a82e9072f110c1fe411d89ba039c60c87fc812f025c1078397023a2012118c0f301f208c416b8ccc872f0bfc3dc878902c708a4149831b036617ea08ec097041e0bfc400811d0f1a0a4c02a878b02c62644197c1ad0715058e2d282ff054627c418e85170659047610782ff023a170418d87e2823b0a4c3f14097841e20040b1878f023a025a171c26504720bf4197411d8f1e)) (q (ReplayFast.packedGroup 6 0xd4425286e6805300540b0809d0032194c400839b02f60d9401485310bfa15c401d84e312e206e45e0846b0c2e12b43398a17156100ee00a8653013a17f435e817b100214c405e85710ffa19c401d85d318be254430f83bb084210a414080888077200400a86a10f76191c3398319165a0702014c01907362b240b08111020619bc01484690f760aec18c8699044e0dfc04b4029803205840b385e90be2174c01d8015013a05ec3fe808d0ff2108c30e8623024617e415181d10f760ff418c8699093e095c014810682cf0e6c35087bb0c8e1a0c34282bb063222fc1fe8353038d058603b8167100205842d2866b03b6048a0b3c019073604440b085d30d421a1400a8801013a1f8c2ba81050b2a1fe40b387fc82c301dc335819b002a194c4008111013a167c1b2812302c2075c0ef818902ee1f8c29a818d01fd066e00a86531002044404e801907361a2c1b280070ba617742ea8ce10d422314373833b0ce6266c39a8bed0ee60ce44b64161900204442cf81230fc620040ef81d7013a167c29a834c82472a844004097870a066404b411386ce0aaa088c0770f561e3a083c09d084620041ec803d077e0e545f240d386ce128203bc0070ff5007638481230dc500661468804800f0054228870f00320bb400380150ca6200404e859f08a211e4587801d02fe115422c8b5312e6215c31b839f11d2319435886d305120a0c1438b0d0c3e034c2a681c2803b01dc00c801d00771a343e8401d813a20042cf8015000e0a3422884790686242c2ab8aa1137e075c0ef854b003a200400a8653013a242c587800702ee058200ec801013a0054329859f00ee336c3fc87bb161e006422884790f3a31942718ab10c3e1ff4654825c803301dc0038015100202742cf828d08a211e400c88150cae0da42ca801d137a2024159803a803b2b24359819a803301dc0038103002a194c04e8451161e041c088811302fe2d4c4b9885711d23194358833d036a1ee43e782bb063e07c44358385117a006400e41b5802a194c400859f161e3194358807708a211e458d83490e562c32089c077036a1f44088c0771002001c04e828b0fc5041e04e88010b3e00545878077000e194c14683670fe61f2c14585070fbe044c43e85d3067a155c088890b12e62c6a03bc01508a211e43fb807705da0b9c00a8801013a167c0038b9d161e06dc56b817f13aa316c183810709ce356a0dbc7d116b207ac0fe81b680ef0054400809d0b3e001c5ce8b0f00ee2b5c0bf89d518b60c1c083885712e6139c383821901d901de3f1809d1002167c00a8b0f000e2e74283814f047e090c3888077041202744008c950dc62c5c3ee4007800e1e3a041c203181a1e5a003c2e5000e0054228847906aa0b94041831b1002249c309430786562c62172c78f05ca001c00a845108f20c1c31487bc860f001c17285470fc60c1c493834a860f26f440042e585ca0c1c3c742e590020054329809d0b3e020c5ce8b5315ae114432b8b0f05c90c1e10a809d002a194c400859f01062c3c5ce800716a62b5c3e782e58b2a0b9410f814f10f5001e400800701050b9e183880081070b9c041801508a211e4189878f06ab26643e9431385ce020c1aa878b16b20c4c48c81fd0f0d0d561aa82e7802a114423c87f70f1e020c173801f0f75020e041835f0b161e2a1afc08306ab0bd43e8434b802a02742ca88010b3e114423c82b30f6e1f6407887d485cb167c09181d516321c1a091c209059a1cea041c2e50fc620040ef80150ca6167c587890b051a114423c88790106048c4f0854b06190b9640080150b3e2c3c485828d08a211e458889c10eaa1d6c1cf877b0e6e0ce417242e79002167c0ed8b9d002a20042cf8b0f16220a342288479078e0e743ad8d2705cd0d0e4008a970c6e115c1cf854d10b60b9a04ec28d013a0c261858804822707c415d831f10fa044c1c74219802a2d8440085a50ca608640b78b1b0baa2d4215eca610fa1022e0d9801f06361f2c3688b02810720040eb801501160f944388b170bf20444586861d01060cda10cc015100221c41f28111134e2c320c6c015100214c42fe885d156105861a88b63022221c204ec0150e1e0274065880104320d0c1aa409d8612086415e835f002a20041a580c5031a259c66985d9174e02746418801002a234c0b08171102d0d7e10c8309002a1e3c40089c906ab0af43fb434b866203140c64309857a0c22180c5cd07f90bae15786ba857b0a3415e42198f760bac18080c50fa2200418485db002a0b6c6768218861300540d187f686030bac40087ab018a0af42ed801512ce0bee19987d085d7005440082eb03461e3c2ed802312ce0cc433542eb851a1fdc17d89ef05d50bee5288449100a1b4456442bd857a2012175c7df057b1b442618522851b2acc00a4227863219bc2e48699119e0d4c1aa80b7103908663e989910f5507e63fb8965054906fe3c7818f80461fda098c4a906be11da091c0150cf61aa207fc6fd0dd20f9439182190f9103c627b802501e102a632f83371455027e38084eb130e0a7c1ac408d890a219c20240898e961d3c3a987050cf6139c58a40778246027a037c653058e13144ff830080bb02dc00740159002023402e80ff0152169400a817f167e176c36e89cd031d0056054880100ba005403b836505b616942ed86110196) (ReplayFast.packedGroup 6 0x3fe3c687b90b1a1f9a064c39d073e0d541c8859506ee0e6c064821f0f121e4c211814f16a614b2064c46108b60e6c0bf84750cda28d205dc39f014a119435040978f6e1e2c2c687d480f716bc5c840338d1601ec0e880c90032005416d81f5064e02ec01987b90fca092404b40bb85b60c9c16380ff0176063c3c840ff85fe297c0ad407b8192005400c810505b600cc3f280ff00f609243dc41058032005406481bf05b61d5c07f407b85fe0994194834b009e092c2238105096a01ec19f84b305de02b409640ff85fe0acc13283290892056c087832707860d2c0ea80b70b06046c00740c98fc6032400c87f7002621940e440c9803229c400c801505660d9443c83330f1e032405b80ff105600fc00781bb0f761fe401b89ff005e2b7408e40ff856609941c4836104de1fe421183ac802b006400a80ff020f1fcc282881481ff005401dc03b0031027600c81bf002b201400a801914ee1eaa04dccbd0ff1013e0e181cf047d0056402801503da080400c81f503a2013c01ec7f9001e1f8c3dd878f15b6026c157806e802b0064027867506ca00fc1948451013a29dc08381bb02ba16240eb85d303820a2c25e87e30a6a1e3c00a81fb11c20a3a00ac8750a6a0d9401f803d0a0e155c3fc8017002a03fa0ebc1bb06ca05ec1c887e30f761fe43c7814f13fe163401b83db084e100a0aec019009e027453b810703760d9419483530386174c1c881a30fc614d401e87f90f761e3c17589ff080500f629a85950ff2108c01e810107a6057455e41a38b5617aa083c1070cea0ca41d541078346017204ec329069607541c482bb039e174c04e800f138602da04ec34b0b02088464e8358809f0f741aa402b801e29dc05b401980321f441de802b013a013c3e5882306e62052015c0c50055013e18a804e80570f1c3c782d10cde0ca40ff80cb020e00ac08283cd038e08e40f481d6879b08fc1fe81a702f50f1e06584d1147100ae04e802a877b00640f987d0800f246c003437b86f6001a1d2c44d000d005600a83a48777005429043b18982001a1d7c71b000d025604a8006875b0fb400343ab92ee001a1d4c585000d0e9e1ea800682b3056400342018402001a06cc0d9000d07d60fa8006826704cc00343818702001a061c0c3000d0e8e48f8006874322bc003439f8bda001a0ffc1ff000d0e763128006872f1cf40034395802a1ea21c7c565000d0e263288006870f223c003437f875e001a0f1c1e3000d0de600a877683db07b400343778b86001a1b5c9cf000d0d863b28006809f013c003413f827e001a043c087000d093e1278006833b0674003435f94aa001a15cc2b9000d0d56472800683d307a400340a5814a001a049c093000d0d4e42c800685330a6400340e981d2001a00dc01b000d0d464a48006827b04f4003434d8e26001a1a5c5b3000d0d0e4568006865722dc00343298a7a001a035c06b000d0c4e22f8006860f218400342e7802a0f42172c5b1000d0ace42f8006854f2204003429d9506001a090c121000d0a363e3800685172a6400342878cba001a13cca6f000d073e0e78006804f009c00342638bca001a12ec8c9000d090e4378006847f228400342339a82001a113cabf000d086636f8006841f32dc003420d93f6001a0fec233000d07e64c2800683e72e2400341eb802a1bfa0efc0150a75076e13c800683af1df400341d592fe001a0e3c5e7000d070e2b380068383157c00341b7875a001a0dac0150745069e2f7800683470ec4003419b8ac2001a0c6c563000d05ee2b4800682df15ac00341678a82001a0b0c53f000d055e1d48006824b0eac00341238b6e001a08ac25106b2161a088c2ff04961092084c00702660c6402740198fa20e9c00c8804820b092c03d84b5088e045200cc0190fa2041408381030651041e00381ff04ca14f42d9897f075e073c1fe824b088e113c14e800e820b00643e881f9019500ae28e817f139a202200cc0190fa2032c015800703fe033422f8c05117a1b7c25c820e805704143f185ab0172194c0a78b6102de1ba43a6802b000e098c0b78b6103fe033422f81070ff900ae07189a302120ef40158157088211ca083c00708d2120c55e84c1001e041c25a84fd0241041e0fd839117221fe2082c00702fe27340ff885f0ff102761318006812f0bfc0ad409197462af2017c20d054e288200cc0890fa100562a48007800e005400c892b0345001e003802f0ff501de18d80f70166222c3f6402f80ee0314017408d94ee201203bc0770fee02344008019034e184a046c0070ff61fdc3c78015013a20040468105013a0054400801902fe0c3c2d28091006e20b42ba8423012e041a048c09d002a194c400801902fe0c3c59f800701221f9c42b841d0fd6138c208845d0a2217e409288710c2a0e840ea85548123027400a8801003205fc1878b3f0b4a001c283814f10ae036c2ea87dd0121036e46980db04121bba04bc5f90c390236017808993de1eea017c665003100a601783d68033001c00c87fb013a00542818028807728e400987f6805300ec00a8019151600a201dc019174a00a600a81a31029006600387fb0222027400a8801005204140b08111005200543298801013a00641cd817b05da1a2c1b28007036e076c58881230ba617742ba86a10ff207cc339808d06721ff439a8471126a)))) (q (q (ReplayFast.packedGroup 6 0x70c0c683910ba6026a04ec00d05ca099419481ff0532070c1c8837b0516092c123409b947e1a3a04bc05d069601de18f89d712320b540fe800e80bb002c064805d100901c60ab816e80bb01743e8806f9272003202ec00b001a017403787d100a602aa037c265052e01c202ec7d100ba01e42e98975100901761a583290e020a5c402805394c20ba441e400b80a60174005405380160194029403b813a00ea032c39f07420294350832900de0e9a029c00b073e014a02dc1290281014e329800b00a6016c04b87cf161e01943f584e3166a20b412a87b10a6d0196032809f00ed025e1ce805306ca0ca42ca80970daa00ac2d5814f043e02b440d847503de026c0ca8391006a0abc5b3817a815b0c1c04fc1d113f1025e03287d114e201de05286a1065205ec037c40d09f9016e005839d00a61a2c02d878d161e01bc4ea87ea80df1ee456e85ab08d200ec3f38423132e16345d78abd07260a142b9837880b7002c1ce805300b61b54015810f13fe053c262850715ba2c8a02dc00b002a0e74029866d0076127402d82c7135e0ca44da817a80b7068c052878b0faa01dc02d87b7012e2c3c28383b7029e0e641c986a10952036c1b685bf07f9014e00a87d7073e00543f485950db60d94052805300ca20642d4842302020e743e0814f0d42273428584e100de026e211832916a62af41e98391022a21d2037c68b083206542df80350fba097c1bc4053802a1fa42ca86db06ca1e54283839d0f8200ec0a78819136e27340c481948017002c00a87fb00a61fda034c01500d2205453487d28017002c402406581e200ea005c00b0083003401ec329004307fc106400d802a1fea005c00b051614040068065004211a43e881a3100a00543fd8b0f0081008600a834b03ea0aec192838f007a096401083f904ed0036005828b002a003403c87d10ff62b5c3c787e30f762b74037400d802a002c19482e50e02026c00682a6813707d415d838f04ea055c1804079802a07d415d809b071d01961c4803a8017027c0058500807b0e0401e400b8016127c1fd83f700ca00f423487d103462014020c67517162a2c2eb87e30f761fe4080814f00f100f600a834b05760c941c780410765002e04f803d002a0d9400586d5014220bc055c9d51071028609c87fa807b00f404fc5d309a9027619482e5013d016e3c587d5132e1eda01ec3f70712016c005c38907ee00ec3e8800b040200f2005c015065205ec1fd83f700420ecc13e827b00160adc136409b804209f2032c32905ca1c0414e829f00c901de3c587d5136e1eda032c32905ca0d64380405b821e00ac36a8065002a01dc68a803d0332080402d862e80ef29dc4db882280cb2ae4183403d865200541c483b302f607440f6803c807719b419482e5078221cc183402b828a1ee200ac01500ca0054082802b007601dc0cf832901760e7408287d10f761f343fb4077802a0e7c05287f10076005402ec369072d00ee00a803b06ee0ca405d80c90cc60e7c09680a50a660d541ce802b03461eec3f187f910ee16540a78423026a04042df87fd16a630f426e88d3090e23cc55e8a07125e07da01dc32901761f4200cc09b100900564028015003200ec02e802a80e308941a1404f880e0b941904015900a006400a80d10056013c02ec09b0f55013e132802b06520c941a581d503ea0aec027826104b2111c1258045044a046c32784c900e206bc00780ad01560bc40b5403b805604f404a4015802a2012019c0fd0d25005601d8805002a174c015801913861eaa00ac015005601dc1aa83c306520e1c49f80b3023900ae01980650f1e006401187f7003200ac01982930212017408882ff05c60a2c11f8121003219bc1948355070e05ec0e8809d0f96208c00782c505b2028450c409d847e04841c387bb001e092405b405d8066042401587bb00ba069c0e3809d02ba208c1fe89b7088e092c0c7415d805626440ae821b0066063e33783291222193c16c8462813b19bc19482b303da080463381c7034e02740aec24b07f9027650d864e80bb04243dd832906aa0174411858d072205ec4db809c80bb0ca41c3866f132224fc0ae864f0472092c11f812100b905762238c67043208ac0f6825107f900ae0198065005504b60528558822b07440bd4065814a019410c82d7045607b4128821b12210196194839f070e19bc633800f05b20ae2015c78f100a0064011806500661fdc1ee81090056026e12487ba80570ca40158387127e042405b800f03da1fe43dd817b022a0e441db807a80570acc1d4802a80cb1e3c00c80230fee20141ee801900ca026c3fe882d0ff104760fc81158cde0ca400781590456045204dc03300322644032809b013b02dc0fc409b8212068c1948387127e26440bd8391016e003c0ac822b04a20d641a683b7013502460fc817a805708040154065900a0acc10081ed005500ce04e80330c7e024408e80a5019201943c8411d81220ca405d878a81230e7c1aa809100460324404842f06ed0326133839681230e7c1aa839d065202ec3e787d50f6e00be2118037132e2e4c0178a27012102ee05d83a6806700cc402409d81920272087c6e10f1903261cf80a50fe203240ff81d10f1e0e7c1aa839d0fa221d43dc87e7136e04161cd837681930e7c05287f106520e7c0bd8391031a16241aa839d0192) (q (ReplayFast.packedGroup 6 0x84402403d85fe0a4c19782b713e20c7425f836f0659008600580210fa200f400dc1ad06ca006a02bc005162a2aac0aa821c8043002c3e881ad007a01a401e80210f8100f6092848f08920ea423e8466804300140d685930caa0d9401e86750bfa283c35781550042174c129402183ea048c0b781250ff5002e00582150041011e18d867101ee1d0c246804711d612c2010c005001619041b2838100c600843ef87cb0fe6133c2cd8a6d198e079c0a8811f069e2a2439c80570af5018e002800b0702069418d82ab06ce08a4149803f870a0adc11889f0804319041c08ba88017002c01f88050042016e05a816700b501760f98053824601da01fc03f0016201402683c90fa22b5c3dd89f912ea116459d81d903a6304c0da404d82460aec0fa831904b2240c1118a4705d2172201fc00b007e012e3e887e30f1e012600a87ba807f2014002865507921f4441e80530fc61e3c0b6827f13aa21e4286826f12ea2c3c59d84f1176a065c56f895280730544543400b80161fea018c1f50246069c0384015800a19542cd89ff098a08440088a6d198e1f240f38a010dc600c40c481370481002e065800b002a11b40028167024a07b4090817b02ca111c2e987bb005208a4125824e805300141018950802b001432a800b024a1f4423687e303da048413c82c7093e174c3dd811f021900360b083fc801706742364005800a002c3378329073e003422a8459086e0e4402e82b88017001400589990016001400a80eb03e61fda005c005001600a401f87f7100a00e400982450f7500fe3ef87d3002a078201cc095009603a201ac9910fa100be04687d08017005401487fb08560194530801500521fec032842b000a002c1f5802f009200d40268244806b13e44d986691a2d00be00a87fb00ca10ac1f585a9046a0cac1db802f009a34746348c830f8a1d543798039072200d434a402f802a13e43fb400b802a00a43fd80650856002c00282e500d600bc031803f009201bc009824480df005402486691a2901263568788807f0054172806b007e1fec33783290d320cac02483b70cee28f406b81f500de0c4416f825a80df0d4449f402f805e00a6014880480d719bc1948297045900a600287d1021201ba005c01501d6002c014881514ee1f4a014c00b000a00a4402810905da00543fd8a770f161f543db8ac10b5e00dc4d18baf13aa2b5c1b180ed16da1d743854029801600144028a770cea194c00a87d71516174c4ea80288017005407587f7001606b43e88805002a0034034c83d0081017616c8090808303ac035401b81423452005c06900160034402801501d6006c3e881390ff21eec3c78037056a3452005c653002a0014034813305ca19bc19487fb100a19d434781690ba6002c49c82e506521f641f78701041617d400780a70d5d00a617283290fb20fbc380820b0bea1abc26e8cad001e002e0db820102dd0016005800500820e7403380a5073e00a434d84b7017d01260d880488083002c002801506161c3a002c8050082001202dc0c7001d00163e88005100a1d5c00a8a610fd100d62e9838e80372a2c2e98078800b006c3e88005020e00d43de85050f7100d601a8cef048900d64ae87f6800b001400d803480530ca417e8239038e00a2027c1ad05fe00ec2934035801606b417f815b064e00d408b803b835a0bfc18e80ef13e21324197403586520ed41e5828b09720ff417e8029840e013a002c0150e1e1f8c00d800b07fe00ec002800d100a0b1c0d68365002a19d409c812703460a8c15f89f102861fe43dd8d15029e040c02887fd087218e4014803500ae026c0f540578412074c11e4051891613ec07a8051047500d637c87170dd2064c01a8427055e0bac04285df00ad001601d801b07fe002c3e787df0faa1edc02d8103002a1f5c1b285af0cea001421c809d066a1ccc39a873100ba00a404b86e50c7203940f582f90bae0bac19b409d8cea2e2c6348c830ea60fd43ad802900ba1bac0ef830c80bb0b3410485ad066e0bda014c39911d900162d78675013a0cd4399872f0e9a1d641df8029003a001418681eb07e6017204ec5af0cea2e2c0a7869118d2320c3aa87530eb61d343b383bf039a00a430a83d9006a0cdc054870502a60be4167814a812f0b3416786e480530e64014405b80361f7c01d87d500161f3c3db878b002a1f5c01b836507fe289c01b8a2500b60cd439987310e9a0efc03d89810732109c18186e280b719d45c5869118d2320c3aa86e70e9a1dac1df81cd0c2a260201dc0150e1e006c00580970fa22014172803b06ca06b400a87fb024e27c409c87fd013e02740d381c704e2016c1fe409f815e07e204ec47f02dd026e2eb85f90c3d025e005801b0fa220140d68365002a0034035c1390c01006e00d87d10fee14143f140658e4e1f4a02ec5f903990126132832901ce0f041d28488807b0bfc15d812f0092132200dc00b035a1f44006883d1009002e00580650079002e00d800b00ba01ac3f987e50f720cc4492406b801601743fb86fb1009017600587f7002a00f417a80ea803700f4005834b03e201741a581f1002a0c8c00d80b10236003c09f806a80bb00543fd8329013610aa01ec00b005f005400187f68017002c064809700ba002c00a802f0fd200f43f9402f813a003401e82150f96208c017879a8137) (ReplayFast.packedGroup 6 0x4010802d0fa200641148293006300140d2831b007d00b6010801500021f4400f80050846002411483c50f761e3c402899712720ee43fd87fd088a268c06b84d30901008600a8001003e108c18c829305760e140b68512802b000406480010fa20054010801f000a108c1b287bb18a61f8c01880048043007c01580050caa108c2c98805066634746348c830d262d4c289862d02e6234c6548c54802b1f44000836500420054211802d000a1e343c48c53006308446638a6d0b5a00e2016c02100921f8a00ac0090f261f9c00a87be80432ba400f878f000a108c15d81f5046a164c00483650042132403981a900b209f42e981a70c460a1409a84330e5602640bb8153113100863f1800508460aec0fa8593005a1ff406f80210ba6069c0e3861d026a0ff42fa84dd04960d5a010c00501be09f401082748057001415d81f5064a06943c084c9008a016412b884704e5008602c872d053612e41ab82dd059629ec1fe400180021f441b2801f000a164c2fe8423026a188428984e700fe0084395843d0dd10086002828105060c12005c9ed0f1d00063fd80010042002a014c0050e4a18cc0d54021800a00241e288c306361fe44c687fc8017002c002801f18be174c09680178c7a1e3a005c7fb0002008400587d10002001400481cb0b7a00ac411879b0f9600a44db85d3002e11b2015c0050cb617f400486750e3e318c5c5802b082e206c6088ce50bae317a015c0050cb617f463184dd06ce002453b8a0f067a19d45c583c5088a19c424080d701f627c41c5816d05d209fc4e680050cb617f463184e70d7a072c3c987bf0052325c5094021800a002418d83c5118600840898a771046263441c4021800a1f544c687d8803f00243fc401782ce07b40c6400b8002007c18c8367001602342e8400b80121f543c5842313da1742000c7fb000a00040058017004200242de837710ee2ae40e740218ff60c9400280a5073e041402f82bb03ea0d7c107827500c2211c04340178fae1b540108005088a121c00483c5073e0ddc0fa813108ca076a005c0050002002c01080090b7a018c004839f06ee21dc0b081cf033607441c8887501fd002e0058009002e1f9c31e878c802f00142c985fd046a196c00483650ff2108c4e68621038a060a005c235000a17f4000800906ca164c005810510321fa424e87950db6108c080842d0c420d244e681890e55002e08287d6800300bc00b800b0fa2001432d80090396040c1b287e300021eea00bc04b00171f4404680d30fa202341b38805000a07d415d865b0bfa164c11a8365141e318c19e84e7107e0ba413f8ab10ba604ec13e400980160c2c00482150012005c0158a5900160e5c1cf804701ee19c41c1864b075e24fa00bc009001600c406480050bfa164c32a810306ca0e04031802100762d4c4fc845912e6115400b8aab11d218cc25686d31646084c05e403b800a17f42c987bb0406314c289850b0c420524263403180160034004402b81860494005839f04ba0ebc46e400d824a124c0c3803a8013002c185800b0192002401581f30f1e00343fd805313aa01a417387b8805700240058007817602e40668006801b07cc065805300c6002c02d89b5074d002600580c9000a0034004865b06ca00ac17687fd09c6164c58a862d0cf619f40dc897102a212b43698ad11a3100ae004805700ba275436d400d8012015c0068005001601340158c0d04061eea015c7d900ca209a006c00906ca00c4015400988d2017402b800900160e7c1bb876106da00341d7806b000a0e7c0528419001e0b5c0ac835b04d501ae33880a501a9017602b800900ba00c4031800b00cb0e7c1bb876106da27e422c81d1072200340bd4063800a1f0408f87e880bb1e2c3eb87cf00420b9c018c1230016090c1bb80310ec2003202bc00b00ae0174031810500ca00140418069800a05fc62d81e50a2501963c4837d0f85018e09280a5088a08cc33884bb099a00341fe864f1436098a02ec05706ca0174015c0050bfa00ac087811f0fd6138c10186b50a22314c31381890da5017602b800b0466049401088771572098a010c0210009015e0058123014a0ddc02f82430976003202ac5351561002e00588048077030c0f140218f6e047c3e7400b8076008402b87fb000a002c17f81ff00ba01543dd87e313aa004410687fd0bea190c27a40578076002c027c0050cea283c58a81550ff62e2c1348a8a8077002c010803587523012005c805006a085401a800b00760bec0278a1f0ff5013e4aa87d68077030c17d81250d2a174c0bd81d109b61f4201ac04f006a1e3c00581f3007500d602780350f1e07cc005817f0a26316c3fe885509ca02243f1800511aa0042027c021100900d6402802103e600d4005878f00771fec1dd87e2806b0084005878f0172121422280cd024a05fc51a80df151607fc2e98279001d008601a800b80420bd440280050016008401d859b092a06b41b287ab009e0c6c3fd87d1024e0a8c4f880f901e627d2027c7e30016008401d849506ca015c32087d10272013a02bc11f000900ee1c087ba8043002c010880503e6018c065805b016a07fc02b803b07960ed43f18005002217d41fe81c704720ebc2534057800a047c33a87e917162a2c2eb805680c701743dd403b85fe06b401d804f0a520f8c1f081c28043))) (q (q (ReplayFast.packedGroup 6 0x215c28287b90dda31141dc81dd18fd0096004839f01860a1a00dc0010046002409e818506b9002e00f88048003002400280010f7a04f41e2801f102a029400d842306ee233443b83690a16036426e839108c2002c2294023803e0414402402185ea002200fc009000a19542c987ab002a06141988371139a0dd434a82b10552186c2ef85d71536143c498814d147231fc4a9401b800200243de813d1011005e08180088017037c4514009802a03ac3c78017000e201400d8017006a005400487f909fe1eea004c005002a002c00d8009002e00d415283c509be19e43fc800506621ff43f1846f0d25006e3c78017000e002c2da80148033001431684ad131d002e0658016801300243c7801502fa005c00584f9000e2012005c0050cea283c1988375068a0d1c34882b10bae177c64188d28013000434080cb0f1e041400585190cea002200bc78f0a32005600087f6801700043ef802310290026000868b00661f4a000c00103e600843f18005002e00242c9800b046a004410885bd0bea005417f801f00521e3c00282ff0bea084401b88130db2074430c83db0ffa0e4427a86430385005600280170016002411a85bd0002007c3c781ff084616344f6839100b6070a005c00b05fe023c000400b803e108c000818b0016005200bc021000a00640008009002e1f9c3c687f3014a006c11a85bd073e1a7401586d08037000400c87f30f72275c32588bd004a0a3200bc0190612001408f8595004e0004004801b002e1e242de802b8c7a016c1d14017800a0e7c00081ff00120c7c15d8017046d006e0028001003200241e287cb13de178c00d89d6804f00140008009078a1efc40d89d713de006e24e81788033000410a8005004e165c11a80190cea196c0008009078a047c2de87e70f1a2c5426e801b0fd607fc0e7804f09060c4c37a837f125a18ec20583fc804f00643dd8001063e24640008c05009d0066010801f004e00643f180050cb619d447480110f1e0014301860702fe0b0c150830f11a5009e00f8019046a0014000800903fe016c2de89ab0319006600082150031008610a8000803319d4000818b002a07fc1b5864b05aa00640678025075500663cc8000802b2f0c000c001002a008400c82ff02c500660028001004206cc00a82ff00120f1400c802b0b7a00bc01684df01ce037c245847713ba1924322844b07fa009c2e384f4805f005400c80c90fe500b617f80090192001441184cf0f9620e42fa8211005100ae000801500420bfc19280a3064a06cc17f82bb0719006600280010042005400487d1005616f4002802b00320cf401687ba803300ac01780190f7100be3ab80050b2606cc17f8365065e1eac15189f1063a0cb42fa862108360284294402b800a0c9411a81b305fe00241e2802b107a0aec199838d099221e416084df00f900a600285990caa0ee4126817505ee08bc19e863307ce0cb2010c001061200844c88029002a000401e8004804300140108015000200a40888009051606843db85bd000a1e2c00487d50b26195417f83c5057a1f5c26f87d907720774386898100f6109c20f8391087e066c26e8643097d0086002878b00121f540148001002a182c01087b680531f444c88005000206b43e88009002a0bfc1e2815b064e20fc41e833b067a1e3c3f187fb13e6137c3fe40218b7a001414982ff065e0a8c4f88adb063a074419681cf052900560008309000a00540108235001216f4002811f0fa2283c19e8019849208d400487ab0fc600c405781f90125005600a80188037001401b85fd077231440148c5703ba1c34508401980020c2200ac0050012008400a8675162a13b432a8a0f023e0d943fc83b918ae1c343694015800a008433a8001162a1f4400a84dd003600643fe402d94da1f8a010c001004200e40d9830b005a201400285930bfa19540048675005e1efc1dc8aab0b2215e417987b906360a42016c0050f6e00b43ef4039800a0024010865500020d9418585fd0b2600e43e587bf0f1228341dc8c030b2206f40ee857901c6038429c8289042e2ac439085df0ea500e6002800900421954000830b0b2617f401c878f10460ee42c888b10af2035c071833d040a347c3f94039800a00840048001007217f401d833310f200fc002800906320a443fc403f800a1f9c58e81bc807700140048675162a13b427485fd0caa164c506833d06ca06b42e4803b0f1a1f9c1dc8591037a15e406e853905120464369808111ed00ee00281ad0bfa20f433a859300120d9402a85d70bbe135c3aa87470ff20ee42138394807300142fe80090faa1edc3c5859101c61f3c18c895a804300043e880210ffa0c2c4028039002b0ccc00286750bfa19545068b15190631a468e801480730014185848b036600e404587cb0fe61e0419e842c80731eac0d9800906ca00bc3e08127057e01444f8402f800a00b6169878080431ff40108001061600ba010c00500020c2c2fe87d1035a00843e586751336137400c80410f8100660d680090906111422480190762149415f8434804300140d6830b0bfa00241b282bb00320084417897313362aac587833d02aa13bc2e487670fe61cc419c887880430aec0d68365024e1fea00cc005078a120c2228449076234ec0c8822707fa13cc37a8cfd0c76102a00ac1550255000600080c9002a) (ReplayFast.packedGroup 3 0x1a012c5f70009008e32a8004803f0c8c004401b84220012009c5930009003618b800880171f444028007002a004c3e28d1d18d2042c16482e0800f1fec000c009018a00240028655002a1eac000859b055a1f4400982e110f20dd431a81710302057c2568993131d00063dd8009000a04f40008007002a1f4400987f905c218d43d5819f067617f40de806c800f201400487ab002a0fa451787d080030004003800a8003006c000801f002a008c4e987cd001a1f52011c7cd0fbd0036006800880371eac0044001800a002c000802308a21f44009801b004a0f143df8017000a06142c980130caa0dd415883710506)) (q (ReplayFast.packedGroup 2 0x945a78c7f00061ba2007c0090016005440280270026008c19885a3196634743dd85c50df635140a38018801b00344834009800200a400f89190012003a005c0210003002c00a8001004e01d2001c017003900060008002800f2b5c003400981820022002c011000900ae2ae8004805302c400440278086) (ReplayFast.packedGroup 1 0x40ff800b0012003c1cb8015004e019c2ad8007001a061442b88c10026008c3dd87e3055a001400d802b0682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480239 : (runProg 6 (evenMask 217) (s2480239,get4 s2480239 0) p2480239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h3 h22 h28 h29 h44 h46 h58 h60 h64 h74 h93 h94 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u86 := (R (R (R Z4001 u22 22) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u56 := (R (R (R Z4061 u29 29) u93 93) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480239 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4059 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u86 Z909 86),(R u37 Z1906 37),(R u56 Z2815 56)⟩,⟨(R u7 Z343 7),(R u7 Z1135 7),Z2222,(R u121 Z3132 121)⟩,⟨(R Z545 u67 67),Z1381,Z2424,Z3386⟩,⟨Z772,Z1650,Z2643,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4109,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,(R u56 Z2025 56),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u71 Z1175 71),(R u37 Z2290 37),(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R Z620 u5 5) u29 29),Z1432,Z2478,Z3500⟩,⟨Z794,(R Z1734 u33 33),(R u56 Z2660 56),Z3963⟩⟩,⟨⟨⟨Z181,Z4151,Z181,Z181⟩,(R (R Z995 u28 28) u148 148),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨(R u74 Z480 74),Z1225,Z2366,Z3259⟩,⟨(R Z702 u94 94),Z1559,(R u121 Z2523 121),Z3613⟩,⟨(R u1 Z827 1),Z1799,(R u37 Z2703 37),Z3990⟩⟩,⟨⟨(R Z295 u69 69),Z1022,Z2154,(R u57 Z3013 57)⟩,⟨Z500,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2385,Z3321⟩,⟨(R u71 Z745 71),(R Z1603 u93 93),(R Z2588 u122 122),Z3696⟩,⟨(R Z887 u22 22),Z1855,Z2770,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,(R u101 Z1933 101),Z2843⟩,⟨(R u71 Z362 71),(R u7 Z1146 7),Z2254,(R u121 Z3143 121)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1389,Z2444,Z3425⟩,⟨Z776,(R Z1655 u94 94),Z2647,Z3940⟩⟩,⟨⟨⟨Z141,Z4133,Z141,Z141⟩,Z954,(R u56 Z2031 56),(R u57 Z2921 57)⟩,⟨(R u65 Z424 65),(R u56 Z1191 56),(R u101 Z2307 101),Z3226⟩,⟨Z629,(R Z1445 u124 124),Z2485,Z3524⟩,⟨Z798,Z1750,(R u60 (R u56 Z2664 56) 60),Z3971⟩⟩,⟨⟨⟨Z186,Z4157,Z186,Z186⟩,Z999,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨(R u74 Z484 74),(R u57 Z1244 57),Z2370,Z3263⟩,⟨(R u7 Z714 7),Z1571,Z2541,Z3641⟩,⟨(R u65 Z849 65),Z1818,(R u101 Z2732 101),Z3994⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u86 Z1053 86),Z2170,(R u121 Z3037 121)⟩,⟨(R Z514 u3 3),(R u74 Z1328 74),Z2394,Z3325⟩,⟨(R u71 Z751 71),Z1609,(R Z2592 u122 122),Z3753⟩,⟨Z894,Z1865,(R u86 Z2788 86),Z4041⟩⟩⟩,⟨⟨⟨⟨Z35,Z4073,Z35,Z35⟩,Z926,(R u101 Z1938 101),(R (R Z2856 u103 103) u120 120)⟩,⟨(R u71 Z366 71),(R u71 Z1161 71),Z2262,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u74 Z575 74),Z1393,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3446⟩,⟨Z780,Z1712,Z2651,Z3945⟩⟩,⟨⟨⟨Z158,Z4139,Z158,Z158⟩,(R Z966 u67 67),Z2055,(R u57 Z2925 57)⟩,⟨(R u74 Z469 74),(R u56 Z1202 56),(R u101 Z2322 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z652,Z1516,(R u57 Z2490 57),Z3599⟩,⟨Z802,Z1758,Z2676,Z3975⟩⟩,⟨⟨(R Z190 u67 67),Z1005,Z2117,Z2999⟩,⟨(R u74 Z489 74),(R u121 Z1265 121),Z2375,Z3306⟩,⟨(R u7 Z722 7),(R Z1579 u29 29),(R (R Z2563 u58 58) u178 178),Z3661⟩,⟨Z864,Z1831,Z2748,(R (R Z4018 u29 29) u93 93)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u86 Z1118 86),(R (R Z2193 u44 44) u171 171),(R u121 Z3041 121)⟩,⟨Z523,Z1355,(R Z2408 u39 39),Z3352⟩,⟨Z761,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,Z3769⟩,⟨(R u86 Z901 86),Z1869,(R u86 Z2799 86),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4105,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z940 u3 3),Z1957,(R u56 Z2869 56)⟩,⟨Z386,(R u71 Z1169 71),(R Z2272 u124 124),Z3198⟩,⟨Z581,Z1425,Z2471,Z3475⟩,⟨Z787,Z1727,(R u60 Z2655 60),Z3954⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4145,(R Z162 u3 3),(R Z162 u3 3)⟩,Z976,(R u57 Z2067 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u74 Z476 74),Z1213,Z2359,Z3246⟩,⟨(R u74 Z685 74),(R (R Z1524 u22 22) u29 29),(R u57 Z2503 57),Z3608⟩,⟨Z808,Z1773,(R (R Z2694 u120 120) u124 124),Z3982⟩⟩,⟨⟨(R u86 Z287 86),Z1018,(R (R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z494,(R u121 Z1277 121),Z2380,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u71 Z736 71),Z1588,Z2568,Z3668⟩,⟨Z878,(R (R Z1843 u44 44) u164 164),Z2758,Z4026⟩⟩,⟨⟨(R u7 Z339 7),(R (R u86 Z1126 86) u94 94),Z2218,(R u57 Z3111 57)⟩,⟨Z535,(R (R Z1364 u28 28) u155 155),Z2414,Z3375⟩,⟨Z768,Z1638,(R Z2619 u179 179),Z3817⟩,⟨Z905,(R u101 Z1892 101),(R u56 Z2808 56),(R (R Z4053 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4060 u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,Z910,(R u37 Z1908 37),Z2817⟩,⟨(R u7 Z344 7),(R u7 Z1137 7),Z2250,(R u121 Z3136 121)⟩,⟨Z546,Z1384,Z2427,Z3388⟩,⟨Z773,Z1651,Z2644,Z3869⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4112,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z948,(R u56 Z2028 56),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1182,(R u37 Z2291 37),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R Z623 u5 5) u29 29),Z1434,Z2482,Z3501⟩,⟨Z795,(R Z1735 u33 33),(R u60 Z2661 60),(R (R Z3964 u29 29) u93 93)⟩⟩,⟨⟨⟨Z183,Z4152,Z183,Z183⟩,(R (R Z996 u28 28) u148 148),(R Z2086 u33 33),(R u121 Z2939 121)⟩,⟨(R u74 Z481 74),(R Z1233 u120 120),Z2367,Z3260⟩,⟨Z705,Z1560,(R u121 Z2525 121),Z3632⟩,⟨(R Z833 u145 145),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u37 Z2712 37),Z3991⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1044 u5 5) u22 22) u29 29),(R u74 Z2158 74),(R u57 Z3014 57)⟩,⟨Z503,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2388,Z3322⟩,⟨(R u71 Z746 71),(R Z1605 u93 93),(R Z2589 u122 122),Z3703⟩,⟨(R Z889 u22 22),Z1861,(R Z2778 u22 22),(R (R Z4034 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4070,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,(R u101 Z1934 101),Z2847⟩,⟨(R u71 Z363 71),(R u7 Z1148 7),Z2256,Z3158⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1390,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3427⟩,⟨Z777,(R Z1656 u94 94),(R u56 Z2648 56),Z3942⟩⟩,⟨⟨⟨Z155,Z4134,Z155,Z155⟩,Z958,(R Z2033 u39 39),(R u57 Z2922 57)⟩,⟨(R u65 Z427 65),Z1199,(R u101 Z2311 101),Z3227⟩,⟨Z632,(R Z1446 u124 124),Z2486,Z3545⟩,⟨Z799,Z1752,(R u60 (R u56 Z2665 56) 60),Z3972⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,Z1001,(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨(R u74 Z485 74),(R u57 Z1245 57),Z2371,Z3293⟩,⟨(R u7 Z716 7),Z1572,Z2551,Z3644⟩,⟨(R u65 Z853 65),Z1819,(R u101 Z2736 101),Z3997⟩⟩,⟨⟨(R u71 Z320 71),(R u86 Z1056 86),Z2185,(R u121 Z3038 121)⟩,⟨(R Z515 u3 3),(R (R Z1336 u94 94) u122 122),Z2398,Z3327⟩,⟨Z754,Z1614,(R Z2593 u122 122),Z3754⟩,⟨(R u86 Z895 86),Z1866,Z2796,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4074,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,(R u101 Z1939 101),(R (R Z2857 u103 103) u120 120)⟩,⟨(R u71 Z367 71),(R u71 Z1163 71),Z2264,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z576 74),Z1421,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3469⟩,⟨Z781,Z1723,(R u60 (R u56 Z2652 56) 60),Z3948⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,(R Z969 u67 67),(R (R Z2058 u103 103) u120 120),(R u57 Z2926 57)⟩,⟨(R u74 Z470 74),(R Z1203 u22 22),Z2325,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z674 u10 10) u46 46) u142 142),Z1519,(R u57 Z2493 57),Z3601⟩,⟨Z803,(R Z1760 u97 97),Z2677,Z3978⟩⟩,⟨⟨Z247,Z1008,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u74 Z490 74),(R u121 Z1270 121),Z2376,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z723 7),Z1584,(R (R Z2565 u58 58) u178 178),Z3663⟩,⟨Z866,(R (R Z1839 u44 44) u164 164),Z2753,Z4019⟩⟩,⟨⟨Z334,(R (R u86 Z1123 86) u94 94),(R (R Z2194 u44 44) u171 171),Z3105⟩,⟨Z525,Z1358,Z2409,Z3353⟩,⟨Z762,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2615 u179 179),Z3773⟩,⟨(R u86 Z902 86),(R u37 Z1885 37),(R Z2800 u120 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4106,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z943 u3 3),Z2011,(R u56 Z2875 56)⟩,⟨Z387,(R u71 Z1171 71),(R Z2274 u124 124),(R Z3205 u122 122)⟩,⟨(R u74 Z587 74),Z1426,Z2472,Z3488⟩,⟨Z788,Z1728,(R u60 Z2656 60),Z3958⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4146,(R Z163 u3 3),(R Z163 u3 3)⟩,Z982,(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨(R u74 Z477 74),(R u86 Z1219 86),Z2361,Z3247⟩,⟨(R u74 Z689 74),(R (R Z1525 u22 22) u29 29),(R Z2511 u33 33),Z3609⟩,⟨Z811,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2695 u120 120) u124 124),(R (R Z3983 u29 29) u93 93)⟩⟩,⟨⟨(R u86 Z290 86),Z1019,Z2148,(R u57 Z3010 57)⟩,⟨Z496,Z1288,Z2381,Z3317⟩,⟨(R u71 Z739 71),Z1589,Z2570,Z3670⟩,⟨Z879,(R (R Z1844 u44 44) u164 164),(R u56 Z2764 56),Z4028⟩⟩,⟨⟨(R u7 Z340 7),(R (R u86 Z1127 86) u94 94),Z2219,(R u57 Z3116 57)⟩,⟨Z538,(R (R Z1365 u28 28) u155 155),Z2415,Z3382⟩,⟨Z769,Z1639,Z2639,Z3823⟩,⟨Z906,(R u101 Z1901 101),(R u56 Z2810 56),(R (R Z4056 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4063 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,(R u37 Z1911 37),Z2821⟩,⟨(R Z360 u136 136),(R u7 Z1139 7),Z2251,(R u121 Z3137 121)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1385,(R Z2432 u103 103),Z3390⟩,⟨Z774,(R Z1653 u94 94),Z2645,Z3870⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4113,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z950,Z2029,(R u57 Z2919 57)⟩,⟨(R u74 (R u65 Z421 65) 74),Z1187,(R (R Z2299 u46 46) u173 173),Z3211⟩,⟨(R (R Z625 u5 5) u29 29),Z1437,Z2483,Z3505⟩,⟨Z796,(R Z1737 u33 33),(R u60 Z2662 60),Z3965⟩⟩,⟨⟨⟨Z184,Z4153,Z184,Z184⟩,Z997,(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨(R u74 Z482 74),Z1235,Z2368,Z3261⟩,⟨(R u7 Z710 7),Z1562,(R u121 Z2529 121),Z3633⟩,⟨(R u65 Z840 65),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2722 u181 181),Z3992⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1047 u5 5) u22 22) u29 29),(R u74 Z2161 74),(R u57 Z3015 57)⟩,⟨Z509,(R (R (R Z1313 u10 10) u58 58) u154 154),Z2389,Z3323⟩,⟨(R u71 Z748 71),Z1606,Z2590,Z3750⟩,⟨(R u86 Z891 86),Z1862,Z2784,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R u101 Z1936 101),Z2850⟩,⟨(R u71 Z364 71),(R u7 Z1149 7),Z2258,Z3167⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1391,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3430⟩,⟨Z778,Z1657,(R u60 Z2649 60),Z3943⟩⟩,⟨⟨⟨Z156,Z4135,Z156,Z156⟩,Z961,Z2048,(R u57 Z2923 57)⟩,⟨(R u65 Z430 65),(R u56 Z1200 56),(R u101 Z2317 101),Z3231⟩,⟨(R (R Z646 u69 69) u93 93),Z1512,Z2487,Z3551⟩,⟨Z800,Z1754,(R u56 Z2666 56),Z3973⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4161,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1002,(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨(R u74 Z486 74),(R u57 Z1250 57),Z2372,Z3294⟩,⟨(R u7 Z719 7),(R Z1574 u29 29),Z2560,Z3645⟩,⟨(R u65 Z856 65),Z1822,(R u101 Z2742 101),Z3998⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1075 u69 69) u93 93),Z2188,(R u121 Z3039 121)⟩,⟨(R Z519 u3 3),Z1341,Z2401,Z3328⟩,⟨Z758,Z1620,Z2594,Z3756⟩,⟨(R u86 Z897 86),Z1867,(R u86 Z2797 86),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,Z935,(R u101 Z1940 101),(R u56 Z2862 56)⟩,⟨(R u71 Z368 71),(R u71 Z1165 71),Z2267,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z577,Z1422,Z2463,Z3470⟩,⟨Z782,Z1724,(R u56 Z2653 56),Z3951⟩⟩,⟨⟨⟨Z160,Z4141,Z160,Z160⟩,Z970,(R (R Z2060 u103 103) u120 120),(R u57 Z2927 57)⟩,⟨(R u74 Z472 74),(R u86 Z1209 86),Z2356,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R Z675 u10 10) u46 46) u142 142),(R (R Z1521 u22 22) u29 29),(R u57 Z2497 57),Z3602⟩,⟨Z804,(R Z1761 u97 97),Z2683,Z3979⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1010,(R (R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u74 Z492 74),(R u121 Z1271 121),Z2377,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u7 Z725 7),Z1585,(R (R Z2566 u58 58) u178 178),Z3665⟩,⟨Z868,(R (R Z1840 u44 44) u164 164),(R u56 Z2754 56),Z4022⟩⟩,⟨⟨(R u7 Z335 7),(R (R u86 Z1124 86) u94 94),(R (R Z2195 u44 44) u171 171),(R u57 Z3106 57)⟩,⟨Z526,(R (R Z1362 u28 28) u155 155),Z2411,Z3355⟩,⟨Z764,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2616 u179 179),Z3811⟩,⟨(R u86 Z903 86),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2806,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4107,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z944,Z2022,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u1 Z402 1),(R u71 Z1172 71),(R Z2275 u124 124),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u74 Z588 74),Z1428,Z2473,Z3489⟩,⟨Z790,Z1729,Z2657,Z3960⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4147,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨(R u74 Z478 74),(R u86 Z1220 86),Z2362,Z3253⟩,⟨Z693,Z1553,(R u121 Z2516 121),Z3610⟩,⟨(R u1 Z814 1),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2698 u120 120) u124 124),Z3984⟩⟩,⟨⟨(R u86 Z292 86),Z1020,(R u74 Z2150 74),(R u57 Z3011 57)⟩,⟨Z497,Z1293,Z2382,Z3318⟩,⟨(R u71 Z740 71),Z1597,Z2573,Z3689⟩,⟨Z880,Z1848,(R u56 Z2765 56),Z4029⟩⟩,⟨⟨(R u7 Z341 7),(R (R u86 Z1128 86) u94 94),Z2220,(R u57 Z3117 57)⟩,⟨(R Z540 u67 67),(R (R Z1366 u28 28) u155 155),Z2418,Z3384⟩,⟨Z770,Z1641,Z2641,Z3854⟩,⟨(R u86 Z907 86),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2811 56),(R (R Z4057 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4064 u29 29) u93 93),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z918,(R u101 Z1932 101),Z2824⟩,⟨(R u71 Z361 71),(R u7 Z1143 7),Z2253,(R u121 Z3142 121)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1388,Z2435,Z3424⟩,⟨Z775,(R Z1654 u94 94),Z2646,Z3939⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,(R u56 Z2030 56),(R u57 Z2920 57)⟩,⟨(R u74 (R u65 Z422 65) 74),(R u56 Z1189 56),(R u101 Z2304 101),Z3225⟩,⟨Z626,(R Z1444 u124 124),Z2484,Z3519⟩,⟨Z797,Z1749,Z2663,Z3968⟩⟩,⟨⟨⟨Z185,Z4156,Z185,Z185⟩,Z998,(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨(R u74 Z483 74),(R u57 Z1239 57),Z2369,Z3262⟩,⟨(R u7 Z713 7),Z1563,(R u121 Z2532 121),Z3635⟩,⟨(R u65 Z843 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2729 101),Z3993⟩⟩,⟨⟨(R u7 Z314 7),(R u86 Z1050 86),(R Z2164 u122 122),(R u121 Z3036 121)⟩,⟨Z512,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2392,Z3324⟩,⟨(R u71 Z749 71),Z1608,(R Z2591 u122 122),Z3752⟩,⟨Z892,Z1863,(R u86 Z2786 86),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4072,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z924,(R u101 Z1937 101),(R (R Z2855 u103 103) u120 120)⟩,⟨(R u71 Z365 71),(R u71 Z1158 71),Z2260,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z573 74),Z1392,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3445⟩,⟨Z779,(R Z1658 u94 94),Z2650,(R (R Z3944 u29 29) u93 93)⟩⟩,⟨⟨⟨Z157,Z4138,Z157,Z157⟩,(R Z964 u67 67),Z2052,(R u57 Z2924 57)⟩,⟨(R u74 Z467 74),(R u56 Z1201 56),(R u101 Z2320 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z651 u69 69) u93 93),Z1513,Z2488,Z3598⟩,⟨Z801,Z1755,(R u60 Z2667 60),Z3974⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4167,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1003,(R u121 Z2109 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u74 Z488 74),(R u57 Z1251 57),Z2374,Z3300⟩,⟨(R u7 Z720 7),(R Z1577 u29 29),(R (R Z2562 u58 58) u178 178),Z3651⟩,⟨Z859,Z1825,(R u101 Z2745 101),Z4017⟩⟩,⟨⟨(R u71 Z330 71),(R u86 Z1106 86),(R (R Z2191 u44 44) u171 171),(R u121 Z3040 121)⟩,⟨Z522,Z1353,(R Z2404 u39 39),Z3351⟩,⟨Z759,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2606,Z3757⟩,⟨Z899,Z1868,(R u86 Z2798 86),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4078,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z938 u3 3),(R u101 Z1941 101),(R u56 Z2863 56)⟩,⟨(R u71 Z369 71),(R u71 Z1167 71),(R Z2270 u124 124),Z3186⟩,⟨Z579,Z1423,Z2464,Z3471⟩,⟨Z785,Z1726,(R u56 Z2654 56),Z3952⟩⟩,⟨⟨⟨Z161,Z4142,Z161,Z161⟩,Z971,Z2064,(R u57 Z2928 57)⟩,⟨(R u74 Z473 74),(R u86 Z1210 86),Z2358,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R Z678 u10 10) u46 46) u142 142),(R (R Z1522 u22 22) u29 29),(R u57 Z2499 57),Z3604⟩,⟨Z806,Z1765,Z2689,Z3981⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),Z1017,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z493,(R u121 Z1276 121),Z2378,(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z728 u143 143),Z1586,(R (R Z2567 u58 58) u178 178),Z3666⟩,⟨Z873,(R (R Z1842 u44 44) u164 164),(R u56 Z2755 56),Z4025⟩⟩,⟨⟨(R u7 Z337 7),(R u86 Z1125 86),Z2217,(R u57 Z3110 57)⟩,⟨Z529,(R (R Z1363 u28 28) u155 155),Z2412,Z3359⟩,⟨Z765,Z1637,(R Z2618 u179 179),Z3816⟩,⟨Z904,(R u101 Z1891 101),(R u56 Z2807 56),(R (R Z4050 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4108,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,(R u56 Z2023 56),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R (R Z410 u10 10) u137 137),(R u71 Z1174 71),Z2276,(R (R Z3207 u94 94) u122 122)⟩,⟨Z597,Z1431,Z2475,Z3495⟩,⟨Z791,Z1732,(R u60 (R u56 Z2658 56) 60),Z3962⟩⟩,⟨⟨⟨Z179,Z4148,Z179,Z179⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨(R u74 Z479 74),(R u86 Z1222 86),Z2365,Z3258⟩,⟨(R u74 Z696 74),Z1558,(R u121 Z2519 121),Z3611⟩,⟨(R u1 Z821 1),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2700,Z3987⟩⟩,⟨⟨(R u86 Z293 86),Z1021,(R u74 Z2152 74),(R u57 Z3012 57)⟩,⟨Z499,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,Z3319⟩,⟨(R u71 Z742 71),Z1598,Z2579,Z3690⟩,⟨Z884,Z1851,(R u56 Z2767 56),Z4032⟩⟩,⟨⟨(R u7 Z342 7),Z1129,Z2221,(R Z3129 u29 29)⟩,⟨(R Z541 u67 67),Z1378,Z2420,Z3385⟩,⟨Z771,Z1642,Z2642,Z3866⟩,⟨(R u86 Z908 86),Z1905,(R u56 Z2813 56),(R (R Z4058 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480239 ok2480239)
