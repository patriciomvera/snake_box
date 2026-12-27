import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2455598 : Store4 := (node (node (node (node (node (lf 155653) (lf 4362477613) (lf 68725718605909) (lf 1148555359906676926)) (node (lf 1269907) (lf 16980074653) (lf 1013430876934635680) (lf 11275395112)) (node (lf 12819095703) (lf 6778691653) (lf 16040943787) (lf 11274936360)) (node (lf 100616656707747) (lf 6510223377) (lf 2056419) (lf 16913031292))) (node (node (lf 188423) (lf 3959840803) (lf 139103322218715) (lf 3326223)) (node (lf 10256524826167014998022) (lf 69823350956087) (lf 59380406698052) (lf 14228185172)) (node (lf 35736342700049) (lf 5436383241) (lf 68726792429613) (lf 123156845821996)) (node (lf 12416524455) (lf 50583441154130) (lf 15638143161) (lf 125358553464916))) (node (node (lf 24740957921293) (lf 531454995955236886) (lf 1826911) (lf 3350935)) (node (lf 10805780631) (lf 140200686117047) (lf 131407277777123) (lf 105563317338136)) (node (lf 123705863905425) (lf 1925315) (lf 8523735087) (lf 139650191573046)) (node (lf 26391299309580) (lf 122059885166742) (lf 8255135803) (lf 26391299309580))) (node (node (lf 1187857) (lf 12953526425) (lf 53332690051105) (lf 3342687)) (node (lf 51129505521691) (lf 4362469408) (lf 7047274537) (lf 10469531676)) (node (lf 15369347235) (lf 15906611405) (lf 59380607877168) (lf 116561118134336)) (node (lf 12819226795) (lf 1794139) (lf 16980599021) (lf 12819226795)))) (node (node (node (lf 1204359) (lf 3288670225) (lf 68725987057749) (lf 3252619)) (node (lf 10537345171) (lf 16979959965) (lf 7181492323) (lf 12214919222)) (node (lf 18144022470681) (lf 46734412128261) (lf 8389501035) (lf 125355600674856)) (node (lf 127005875314855) (lf 5704933395) (lf 1728691) (lf 14228774996))) (node (node (lf 1237127) (lf 12282388627) (lf 139103053766813) (lf 3195163)) (node (lf 10671562903) (lf 34638576148511) (lf 130307766132933) (lf 15301927012)) (node (lf 87045020344130017658339344) (lf 468422744456331272) (lf 130307900350637) (lf 139649520484396)) (node (lf 1400875) (lf 14832804051) (lf 134155989614776) (lf 125359358771296))) (node (node (lf 42334217805837) (lf 855785096552530086) (lf 12913288357382577569822) (lf 3162443)) (node (lf 7969822190145161576584) (lf 140200551866543) (lf 128108608413863) (lf 13892780056)) (node (lf 1335331) (lf 5436448837) (lf 140203773452463) (lf 12482895930)) (node (lf 1417357) (lf 5973385241) (lf 16980598971) (lf 1417357))) (node (node (lf 2214731785) (lf 34638576050203) (lf 53332287299617) (lf 3309935)) (node (lf 2214846491) (lf 869299194036617376) (lf 860201) (lf 116558702215196)) (node (lf 15302230178) (lf 778319) (lf 974899) (lf 138551351017536)) (node (lf 16040583343) (lf 6376087579) (lf 2089087) (lf 16040583343)))) (node (node (node (lf 1597603) (lf 106114751733905) (lf 68725987057693) (lf 3350935)) (node (lf 10470228114) (lf 138551351410844) (lf 15772459235) (lf 12886007872)) (node (lf 53328528793625) (lf 125358017388738) (lf 68726792478765) (lf 100067101294636)) (node (lf 1384489) (lf 14698586323) (lf 2007253) (lf 15302516836))) (node (node (lf 22541666164741) (lf 1499191) (lf 139103322218701) (lf 3178785)) (node (lf 6715326495144419672198) (lf 69823216672815) (lf 1892455) (lf 16912539772)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 130307497500845) (lf 13087719478)) (node (lf 58827831894059) (lf 14967054535) (lf 8523849851) (lf 126459138850916))) (node (node (lf 1187975) (lf 855784546461073558) (lf 15101321375) (lf 3293515)) (node (lf 50031738724379) (lf 7084410014100092207262) (lf 1071984270166769830) (lf 126454038577176)) (node (lf 1368227) (lf 7315628109) (lf 7449976881) (lf 125356808634426)) (node (lf 7449485359) (lf 14564368537) (lf 16846250171) (lf 7449485359))) (node (node (lf 2951695242168969035784) (lf 549471593488007194) (lf 436900847076114464) (lf 3277175)) (node (lf 2080595991) (lf 811075) (lf 15638241449) (lf 138548935098396)) (node (lf 56627600613411) (lf 1827023) (lf 811091) (lf 14228676692)) (node (lf 3288719405) (lf 14832853203) (lf 572024230804963390) (lf 3288719405)))) (node (node (node (lf 4630618117) (lf 450611) (lf 68725718491165) (lf 3211535)) (node (lf 1237015) (lf 35738356244511) (lf 1876069) (lf 1695751)) (node (lf 53328528777241) (lf 1035941177349128326) (lf 8389501005) (lf 13087637548)) (node (lf 57177826205734) (lf 14698569875) (lf 8523800679) (lf 16913129596))) (node (node (lf 1677860873) (lf 65424633159703) (lf 121510330736797) (lf 3195179)) (node (lf 48380659310614) (lf 106115691405495) (lf 4353927054535982596166) (lf 92369177608216)) (node (lf 106113677893777) (lf 1925325) (lf 7449960551) (lf 123157516910646)) (node (lf 129205167038635) (lf 122060287918278) (lf 8523833451) (lf 139653412798566))) (node (node (lf 1433735) (lf 101717107875993) (lf 9371954918371161129118) (lf 3342685)) (node (lf 120407060603027) (lf 35738289045536) (lf 7047274597) (lf 94568469331996)) (node (lf 12013887651) (lf 14027432133) (lf 60480388137008) (lf 12885450816)) (node (lf 4228243495) (lf 15101272277) (lf 8389607532) (lf 4228243495))) (node (node (lf 1812127763) (lf 12953542813) (lf 1013431976714764496) (lf 10201653272)) (node (lf 10805829783) (lf 1859779) (lf 7315742763) (lf 102265856147496)) (node (lf 56628540137507) (lf 6510223437) (lf 2056437) (lf 15302418532)) (node (lf 35737416605737) (lf 1810525) (lf 140204511707358) (lf 35737416605737))))) (node (node (node (node (lf 286725) (lf 3288702993) (lf 51133398294557) (lf 3187075)) (node (lf 1466515) (lf 12953428125) (lf 6913040483) (lf 11543085063)) (node (lf 14966579351) (lf 5704818693) (lf 9224444023324234498218) (lf 13892911144)) (node (lf 127004935774371) (lf 114912791199888) (lf 2056403) (lf 17046683715))) (node (node (lf 319495) (lf 3959840787) (lf 123709890977949) (lf 3211543)) (node (lf 10256632915856606773254) (lf 69823350956079) (lf 59380608049220) (lf 15033171975)) (node (lf 53328528744465) (lf 5973254153) (lf 59930162339885) (lf 125355869110316)) (node (lf 11342766217) (lf 48384216547396) (lf 16376463576) (lf 126458065109076))) (node (node (lf 24740957888517) (lf 531458844581478422) (lf 69825498701915) (lf 3227975)) (node (lf 12416393367) (lf 140200686117023) (lf 128108608643271) (lf 10201096216)) (node (lf 123708011454617) (lf 1925339) (lf 110621361574202983892762670) (lf 105565599039546)) (node (lf 59376849494058) (lf 1777753) (lf 17114833147) (lf 59376849494058))) (node (node (lf 1140957193) (lf 12416524441) (lf 53332689952801) (lf 3228003)) (node (lf 50579682598938) (lf 12953575609) (lf 860261) (lf 13087506460)) (node (lf 15369347241) (lf 8707854109071898083468) (lf 1007735) (lf 123158187999296)) (node (lf 16040452267) (lf 6376104027) (lf 16980549869) (lf 16040452267)))) (node (node (node (lf 1335431) (lf 4362477585) (lf 53332555767837) (lf 3285391)) (node (lf 14295441555) (lf 105565599924380) (lf 6913024035) (lf 12482723847)) (node (lf 35736342749213) (lf 55530505150469) (lf 7315742765) (lf 126455112319016)) (node (lf 127005875298467) (lf 6107586579) (lf 1126034062429536434) (lf 15033172047))) (node (node (lf 1368199) (lf 12550824099) (lf 123709890928845) (lf 3244315)) (node (lf 12282175639) (lf 69823216705591) (lf 15906709733) (lf 15435874311)) (node (lf 87046200935750735069642768) (lf 468422745127436296) (lf 139104127639725) (lf 102266795671606)) (node (lf 32438747504683) (lf 14564368581) (lf 15571026104) (lf 126458870415456))) (node (node (lf 9887797112474236461060) (lf 855785096552530070) (lf 15101321435) (lf 3195211)) (node (lf 32437673631771) (lf 140200551866527) (lf 1071984270166999238) (lf 116558433779736)) (node (lf 2886000675) (lf 7315529805) (lf 1076488969238724782) (lf 13893058618)) (node (lf 1941677) (lf 6510288921) (lf 17114816747) (lf 1941677))) (node (node (lf 3288473609) (lf 279255615845777434) (lf 436900847076180048) (lf 3342703)) (node (lf 2214846487) (lf 565315) (lf 15638257893) (lf 123155772080156)) (node (lf 15302230184) (lf 909391) (lf 1007715) (lf 139650862661696)) (node (lf 8781505959783715651750) (lf 8255135771) (lf 69826975227967) (lf 8781505959783715651750)))) (node (node (node (lf 106663500726406) (lf 864788446912544936) (lf 68725718556749) (lf 3178765)) (node (lf 14228324498) (lf 1564735) (lf 15369789603) (lf 1597447)) (node (lf 53330676293663) (lf 125358554259650) (lf 8389501029) (lf 102266124582956)) (node (lf 26940786663433) (lf 14295916691) (lf 16980549861) (lf 15435874383))) (node (node (lf 1677795333) (lf 34638307581975) (lf 123709890863261) (lf 3277089)) (node (lf 1253401) (lf 69823216672799) (lf 61029808365607) (lf 17046683655)) (node (lf 123705863954585) (lf 1695949) (lf 139104127393965) (lf 12214460470)) (node (lf 58827831861283) (lf 14967054487) (lf 8389615723) (lf 138553766936676))) (node (node (lf 1302673) (lf 106115288719529) (lf 140202833862815) (lf 3342667)) (node (lf 50031738740763) (lf 9371810785588751483038) (lf 1071983720075411622) (lf 138548666662936)) (node (lf 1466531) (lf 6241755149) (lf 7449747505) (lf 126456320278586)) (node (lf 3154468903) (lf 1843417) (lf 16846119099) (lf 3154468903))) (node (node (lf 14027071633) (lf 12819325099) (lf 436900846807679008) (lf 3187075)) (node (lf 4228112407) (lf 1614019) (lf 128108541542568) (lf 139648446742556)) (node (lf 30239724216359) (lf 1958095) (lf 811059) (lf 15033172035)) (node (lf 35737416622121) (lf 16846151899) (lf 572024230268092478) (lf 35737416622121)))) (node (node (node (lf 37384200716293) (lf 483379) (lf 105180088500219139439820828) (lf 3244303)) (node (lf 17044108140563) (lf 69823350956091) (lf 486445941139456068) (lf 1105999)) (node (lf 35736342732817) (lf 4765294601) (lf 8389500973) (lf 11543371820)) (node (lf 57177356419080) (lf 1744981) (lf 8523800631) (lf 17046683727))) (node (node (lf 2751602697) (lf 279253416822489110) (lf 139103053717661) (lf 3244331)) (node (lf 48380189523976) (lf 140200686117051) (lf 4353927054535982596134) (lf 94568200896536)) (node (lf 123705863938193) (lf 1794255) (lf 8523735147) (lf 125356540198966)) (node (lf 837765199746654370) (lf 122060287918230) (lf 8523833435) (lf 139654889193596))) (node (node (lf 1695903) (lf 12416639145) (lf 1843297) (lf 3211615)) (node (lf 981871590655615122) (lf 4362584112) (lf 57731273498665) (lf 100066027552796)) (node (lf 15235113123) (lf 15906513101) (lf 495455339618631728) (lf 13087801408)) (node (lf 7449468967) (lf 123709622493337) (lf 8389607516) (lf 7449468967))) (node (node (lf 5570256915) (lf 16980123835) (lf 1013431976714764448) (lf 10469212167)) (node (lf 12819112095) (lf 1613893) (lf 7449960491) (lf 105564391079976)) (node (lf 56628540203047) (lf 794705) (lf 2007267) (lf 15435874371)) (node (lf 26941055115281) (lf 53332555817045) (lf 140204511707326) (lf 26941055115281))))) (node (node (node (node (lf 286739) (lf 35737416572945) (lf 68725718605853) (lf 3195139)) (node (lf 10403111059) (lf 16980123821) (lf 7181475939) (lf 11543830572)) (node (lf 14966841503) (lf 6778560517) (lf 1941613) (lf 116559507521576)) (node (lf 100617059377319) (lf 1728595) (lf 2056371) (lf 17047249022))) (node (node (lf 581639) (lf 12550856883) (lf 139103053766869) (lf 3227927)) (node (lf 100615582834835) (lf 69823350956063) (lf 130307766132963) (lf 15033491552)) (node (lf 53330676293657) (lf 468422745127436356) (lf 68726792233005) (lf 126455380754476)) (node (lf 15637881001) (lf 50583239802948) (lf 16376463544) (lf 138552693194836))) (node (node (lf 42333143932933) (lf 101717107957911) (lf 69825498701855) (lf 3260743)) (node (lf 101715631349911) (lf 105015911309487) (lf 131407277777095) (lf 13087473688)) (node (lf 7084274890716363292816) (lf 1053962173398220994) (lf 140203773485287) (lf 12482797626)) (node (lf 59376849494028) (lf 6510288981) (lf 16980599019) (lf 59376849494028))) (node (node (lf 2214731789) (lf 864792845495894168) (lf 53332555800609) (lf 3211631)) (node (lf 50579682598924) (lf 106115691389089) (lf 7047258153) (lf 10469629980)) (node (lf 11544101026) (lf 663631) (lf 974947) (lf 125357211287616)) (node (lf 12819226791) (lf 6241869907) (lf 16980484317) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 68725987057741) (lf 3293443)) (node (lf 14295474323) (lf 138551351525532) (lf 106993846205060452603936802) (lf 12483354682)) (node (lf 53328528793629) (lf 125908377247941) (lf 68726792478821) (lf 138549740404776)) (node (lf 6715398561535624495238) (lf 12470404363979179180050) (lf 2072821) (lf 15034081376))) (node (node (lf 1630343) (lf 12550824083) (lf 139103322218709) (lf 3277083)) (node (lf 12282159251) (lf 69823216705583) (lf 15638241477) (lf 15436144742)) (node (lf 87046201075363972919820304) (lf 468422745127419912) (lf 139104127590605) (lf 105565330604086)) (node (lf 32438613270563) (lf 9003002018649834406084) (lf 134155989614776) (lf 138553498501216))) (node (node (lf 385041) (lf 828762948696850582) (lf 140202833862875) (lf 3244363)) (node (lf 32437539397651) (lf 140200551833775) (lf 1071984270166999206) (lf 123155503644696)) (node (lf 6644129827) (lf 6241755205) (lf 1144045712696787118) (lf 116560715481146)) (node (lf 3288719399) (lf 15101272277) (lf 17114816731) (lf 3288719399))) (node (node (lf 3288604689) (lf 549473243359494186) (lf 3579091739248066953248) (lf 3228023)) (node (lf 4228128799) (lf 581699) (lf 128108608659625) (lf 125354795368476)) (node (lf 1368103) (lf 1712335) (lf 1007699) (lf 1695939)) (node (lf 1450033) (lf 4501428942933745877018) (lf 572024230805094494) (lf 1450033)))) (node (node (node (lf 872488965) (lf 797232803100295312) (lf 51132995575837) (lf 3244301)) (node (lf 14228357266) (lf 35738356244535) (lf 15772475619) (lf 1105987)) (node (lf 18143888220177) (lf 1630279) (lf 7315693645) (lf 105564659515436)) (node (lf 57727649128487) (lf 1794259) (lf 16980549845) (lf 15436734566))) (node (node (lf 2751537157) (lf 65425170161703) (lf 139103322218653) (lf 3211559)) (node (lf 18143619768329) (lf 96114251527134608856825886) (lf 61029808136231) (lf 17046757502)) (node (lf 106113677893785) (lf 1679555) (lf 1067481769849749676) (lf 13893025846)) (node (lf 10994736874783114616866) (lf 14564253847) (lf 8389615707) (lf 139653278580836))) (node (node (lf 1433745) (lf 106115288719513) (lf 17114587355) (lf 3227987)) (node (lf 10404368998033204142098) (lf 1581121) (lf 1908841) (lf 139648178307096)) (node (lf 1859747) (lf 7315496973) (lf 7315529777) (lf 138550948364346)) (node (lf 4228243499) (lf 15101272217) (lf 2072701) (lf 4228243499))) (node (node (lf 14027202705) (lf 9224227823600260169882) (lf 436899747296051232) (lf 3219847)) (node (lf 6375596055) (lf 1630403) (lf 1925227) (lf 94569274638376)) (node (lf 56628003282983) (lf 1712209) (lf 679987) (lf 15033983072)) (node (lf 3288719401) (lf 14967070875) (lf 572022031244836926) (lf 3288719401)))) (node (node (node (lf 1105927) (lf 3959873587) (lf 105181121531399715726917660) (lf 3260687)) (node (lf 30238247673875) (lf 35738356211759) (lf 59380608049250) (lf 1695879)) (node (lf 53328528777233) (lf 5436399625) (lf 7315497005) (lf 13892943916)) (node (lf 468400752277372936) (lf 48933972369477) (lf 7986798647) (lf 17047347326))) (node (node (lf 2751668233) (lf 531458844581576742) (lf 139103053652125) (lf 3309867)) (node (lf 396334361072549896) (lf 106115691372719) (lf 4353900032388126785574) (lf 100065759117336)) (node (lf 123708011454621) (lf 1925327) (lf 8523735143) (lf 126456051843126)) (node (lf 1417261) (lf 118761350283414) (lf 8523833403) (lf 1417261))) (node (node (lf 1695919) (lf 12416639129) (lf 53332690051161) (lf 3277151)) (node (lf 1286173) (lf 4362584096) (lf 860263) (lf 102265050841116)) (node (lf 11611218083) (lf 14832738501) (lf 60480387940400) (lf 12885549120)) (node (lf 7449600047) (lf 14564368537) (lf 68727664902236) (lf 7449600047))) (node (node (lf 369322658980085779) (lf 12550774941) (lf 1013431976714698912) (lf 10470088732)) (node (lf 14966595743) (lf 5704884293) (lf 16040960235) (lf 11274838056)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 2007251) (lf 15436636262)) (node (lf 3288703017) (lf 68725987057755) (lf 140204511576254) (lf 3288703017))))) (node (node (node (node (lf 9518817198302440767492) (lf 4362477609) (lf 53332555767885) (lf 3227907)) (node (lf 12013756563) (lf 16980123805) (lf 6778806307) (lf 12214255623)) (node (lf 1318945) (lf 55531042086981) (lf 7315742821) (lf 123156577386536)) (node (lf 127005338443943) (lf 6107603027) (lf 1859795) (lf 14227767375))) (node (node (lf 1122439) (lf 12282388643) (lf 121510733455517) (lf 3277079)) (node (lf 10268893331) (lf 34638576148527) (lf 128108474425541) (lf 15301640199)) (node (lf 53330676293649) (lf 468418346409820168) (lf 139104127639781) (lf 138550008840236)) (node (lf 8560118009301034123400) (lf 50583441154116) (lf 16376332472) (lf 139652204838996))) (node (node (lf 42334217674757) (lf 105015777091735) (lf 12913153249393756454942) (lf 3342663)) (node (lf 12416458905) (lf 140200551866551) (lf 131407277777063) (lf 10201194520)) (node (lf 8265006124671624773776) (lf 1679437) (lf 140203773485231) (lf 13087752250)) (node (lf 1417387) (lf 53332287332377) (lf 16980599003) (lf 1417387))) (node (node (lf 5435957261) (lf 1531963) (lf 53332555735073) (lf 3285391)) (node (lf 1319069) (lf 12953526433) (lf 7047258153) (lf 13892812828)) (node (lf 15302197410) (lf 647239) (lf 974931) (lf 126456722931776)) (node (lf 16040452263) (lf 6241869851) (lf 1139548161054703836) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 106114751766697) (lf 53332555702301) (lf 3326211)) (node (lf 14295474329) (lf 138550948757660) (lf 15504023779) (lf 12885426183)) (node (lf 35736342749209) (lf 116561924366530) (lf 59930565189677) (lf 139649252048936)) (node (lf 8486285992611741450374) (lf 1745107) (lf 2007269) (lf 15301640271))) (node (node (lf 1140924421) (lf 837769598262853778) (lf 123709890928797) (lf 3326235)) (node (lf 12282224791) (lf 69823216705567) (lf 9003074085041039229124) (lf 16912449543)) (node (lf 106113677910173) (lf 876621) (lf 139104127590573) (lf 12214362166)) (node (lf 58827831877675) (lf 14564352199) (lf 2056315) (lf 139653010145376))) (node (node (lf 9961593105864873607174) (lf 855785096552431766) (lf 17114603743) (lf 3260747)) (node (lf 50029725442067) (lf 140200551833759) (lf 1044962122311188646) (lf 125354526933016)) (node (lf 441380254091886627) (lf 5167947789) (lf 7449976937) (lf 123157785346106)) (node (lf 4228259887) (lf 1777877) (lf 17114816699) (lf 4228259887))) (node (node (lf 5436088337) (lf 549473243359494170) (lf 436900847076180000) (lf 3252619)) (node (lf 6375612447) (lf 680003) (lf 15638257833) (lf 126454307012636)) (node (lf 30239321546787) (lf 1695943) (lf 1007667) (lf 14227767363)) (node (lf 35737416622125) (lf 14967087323) (lf 572024230805094462) (lf 35737416622125)))) (node (node (node (lf 4630585349) (lf 864788446778294416) (lf 68725718556701) (lf 3162383)) (node (lf 14228357272) (lf 35738356244527) (lf 15504007331) (lf 1597575)) (node (lf 35736342732825) (lf 12027736546106338197510) (lf 7315693613) (lf 11543273516)) (node (lf 26391030841352) (lf 1728659) (lf 16443547861) (lf 16912449615))) (node (node (lf 22541666230281) (lf 65425170161687) (lf 139103053717709) (lf 3227943)) (node (lf 17593863946248) (lf 96114251522628260181950494) (lf 65427854647335) (lf 85772107743256)) (node (lf 123705863938201) (lf 1794253) (lf 1957999) (lf 116560447045686)) (node (lf 10994736881380318601250) (lf 14967005383) (lf 8389615675) (lf 138553901154406))) (node (node (lf 1302663) (lf 12953526455) (lf 17114587295) (lf 3277149)) (node (lf 120407194837147) (lf 35738356162593) (lf 7047274597) (lf 92369446043676)) (node (lf 11476983971) (lf 3984911095072614285324) (lf 60480388137040) (lf 139650460008506)) (node (lf 7449468971) (lf 1777817) (lf 68727664902236) (lf 7449468971))) (node (node (lf 1204243) (lf 12953542829) (lf 123710025212121) (lf 10200743943)) (node (lf 6375858207) (lf 1728707) (lf 7449976939) (lf 100066832859176)) (node (lf 56628540153895) (lf 6510223437) (lf 549504032302579762) (lf 15301640259)) (node (lf 4362477615) (lf 9224371956933029675162) (lf 4686022498755334094910) (lf 4362477615)))) (node (node (node (lf 73735) (lf 3691405331) (lf 123709890978005) (lf 3293455)) (node (lf 30238650343447) (lf 35738356211743) (lf 57181383442500) (lf 14227767303)) (node (lf 53330676293661) (lf 5973352517) (lf 68726792429645) (lf 116559775957036)) (node (lf 57177826205704) (lf 414379549934633028) (lf 1684415537855905846) (lf 123159530176596))) (node (node (lf 92919001391241) (lf 531458844581576726) (lf 8265136760400524181660) (lf 3277119)) (node (lf 48380659310600) (lf 106115691372703) (lf 4353927054535982366758) (lf 102264782405656)) (node (lf 106113677861009) (lf 1794243) (lf 7449927727) (lf 138550679928886)) (node (lf 59926672416811) (lf 122060287819926) (lf 8255266875) (lf 59926672416811))) (node (node (lf 927837191354318982) (lf 12953526441) (lf 53332690051153) (lf 3318163)) (node (lf 18143888236557) (lf 35738289045536) (lf 7047274537) (lf 105563585773596)) (node (lf 15369314467) (lf 15906480325) (lf 60480119504944) (lf 13893107776)) (node (lf 16040468655) (lf 15101272217) (lf 8389492828) (lf 16040468655))) (node (node (lf 1237139) (lf 16980074669) (lf 1013431976446263456) (lf 11274616839)) (node (lf 14966579355) (lf 6778626117) (lf 16846282987) (lf 13087604776)) (node (lf 88859811120685952352403462) (lf 663569) (lf 2007219) (lf 16912449603)) (node (lf 35737416605713) (lf 53332555816989) (lf 140203706269886) (lf 35737416605713))))))
set_option maxRecDepth 524288 in
private def p2455598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c46e870f118e06fc3d385c90eae237c2bc83ab0b4e096c12f874111621daa46fc5c30f0a1e740df87a70af217143e98583079e0eb230cc619009d23762e188ad0daa231c441c3cb1105236e1e785a2915b170c0df87a7115a2366468876a91af120c25c48d184c21f7a456c5c90b861d5c46381bf0f4e234438788ad0fbd23562b288d3875a0bec24f48d18b8606fc467c7a71197098c3ef48c78b8606fc3d388c711961f7c36a48cb8b8606fc3d387850f3a20d42e287d3020e234446548c7820e170c3ce85c50f0a06fc3d387d3106a231c387826304be233a468c119024a21f437948c78b86231c3a0825d0daa23442e181070f3a17143c281bf0f4e1f4c41a82870de6046446548d18b861e143ce8835037e1e9c2e287d3020e231c3a0825d119f1b543b5812511971ebc1ec88c98b0615e446448c78322041c2e1879d0b8a1e140df87a70fa620d411888c70daa232c3d788cf0de6047c130876a919f170c0df88cd811e1e9a465c5830af20f6c46448c7820e170c3ce85c50f0a06fc3d387d3106a160c2bc80b3118e1bcc08c87af07b2232624083590759231e1438264918b062412448c386f611d2460c565093d19363268330917f045c16e48bd80aa0b4a45dc207117300f40cf48b78906126a459c3010745229620583a0914302ac1de48958602138c25141bf8bc206fa445c25b049522261e38125017121de1eb85a8837f170c450876b0b921d5c44587b511121bcc14485790e5206fc2d184d50b4e0c0444f83c5114a1eba0dfc21b0b5e15e41e183d30f5e22cc2d28877112a0e8c387857104c6096c25086d50e82049414a881b037e09b245ac1f905c122ce1e184d5115f0c0444fc49f0ae20e8a444c5c30b921d5c450888b0f6a227c3b5821b11561ebc2d785791112168c26a8301115e045c36a825d0e820a5424f826f0ae203841d248af915e1c3c12d874111630a5416e48af8602135424f857107460f2436a88ad84ba081c40d87409157102c454c3c5112122862e1888b0f6a0a1c37988a10daa0a1444f825f0e1e22943d788a7878e225a452c7290af222242d183010a2e2192444c5a11111227e2bc85a7113e228e1e987ae913f0f0c44f48a18af209842d383c307be1ebc44fc40b11230c041d3488d84020b82445c5c3111a1ebc44586f30b921d5c2bc828705121dac39488910e1e13c42d2825b04c61d0436a82950fc522462bc81f91122168c44ac3c507ae1b54449c125110522462c284d509d622440cc87b9024a05b40bb86d50e820b6c12e8293049122362e1888b0de6223443e488b8b8622543b588930f5e0a14394888909aa13ac27887b90e1e07f444548938af2102c44984f10e1e0f1444b889d8daa226e130889987ae169a44bc1191105224e2c08579112522562e185810af222343d7840b023e2244449c5a3095e0f0c17d83a6912313c4387888f840e0b82446c88909aa13ac27887b90e1e081c445c19f033200f40bb86d511021d02444c579110f0f4c2d148858792220e01e80be910315e443fc25d07be169a43ec2870ed521de2c0857905f60c0443b487b8602127a43cc517050a1ca243bc4af0f6906060c082488c9f195c305c3310c16193a43ac173054e08f23e6c5930b0212443e685e690e7026405c48718bba21be2b5849c90db163c1eb880090d713a41bd832a90d302ac12648678a361f12432c4d50945218e01080230481218624e856b0bb1217e0bb819890bb05dc270819a8c930de41c08331009619243398612856f013c15b863f8c3a199c31f485b88960e541dc485987220eb242bc189099d21562eb88538ada0e82301c6030c920cc22fac3810ac10fd62d885d881ff03fc1fa84588be717d42b185f290a316f4136484f8ad215bc2f8484d8ad6127a425c409102921262cd82ab047d211e29e85568c97192c1984845843a0a54137484385920b2c02f484185021da241fc44f0bf920f6155876a907717242e787ba90730b1c12548378382071427c81b6906b17142e383449067120c24f48318572092a417c181049920b62c685a2905714140e2480b90161bd2414c48f095d209e282882587f2179a0a2c479090203f40a2482386be0d742f3482187be16b240fc5c30bcd20762c785a88c8b199c322481b852a0b6240cc5cf04e9205e2db85da902b0e942b685da9027050c1ef80c890230b042fd45ad8b1a16b2407c185057a093a106c20d00bd20360b187148c47188c314c6750c51202e142870c8c7319d431c47718ee2004a404c6a10f12017a3a3c7470d1a004a403c7a90f6a113c402c5c30bf1200e25985ee900313ac2d147ff879e169a3fec04f0662186433a864a8ff713ac2d247f985420b6a3fbc3dd0b511fd61c783bc8fe7102c08f846e8fe3045c17047ef888217b23f6c3910b151fae1ba855a8fd30e3c1dc47e7882e176a323c2190fc918863238611809e184431047e58b3a05dc11e47e3824a0b723f0c25d0fbf0f743eec5910b4d1f6e07280e300861f6606680cb0faf001c02786050cea1862304c0070c0f182430347d5872a0f023e9c425086e0d123e8c099047d1f3e16082c705151f3621084310689014e029805505a11f2e241849c8f93001c19886070cde19323e3c42d0bcd1f162db85d88f870c041cf43418682004a3e0c17b0a7e12ea3dfc379081e11d23dec20105b5) (q (ReplayFast.packedGroup 6 0xe824b6c21d0b7a166c1e3803d09d20dec3f286930ece05b44b4876512d713ac247890b099925a6180832c92cf004400786708eeb166c0b9823c821b1b042c682850d761b2c086829305561b540df85e70bf6141429b81fd09d21562086c2850d76087436586c70cee1b0c3f2876d0da20a1c35b810d12ca102c3ba496581c6039406580d10082012430887db0ca606b42df826c821b0a1435d821d0fca1b4408687758d9a07f41e98774821b08742c682850d761db436386770d860474086861d0c22189c4b281bf0bce14140fe81c3038a06bc06f804904de17043294965843a16f4424826f019a028231fc63f12c21d5231fc9610e9a1afc31f871303f20b8409282db0e9e0a4c1508757037e20fa31fc7490d160a2436e811705ba0b84150829f0c7d258e4a986ba92c30a544afc20705b5257628b889492b70de43fe495988820c541df4007800e18f40da495789aa141424083750ac1181e370860692ab003c008864a8c47035431180a092a707e416d49518556166c10e8849129f1e1411e494d8022003c3a3494b807a21aa4a4c011001e198a4a3c0bf017200c401b8947081611d41d3836505d61e14481823c928f1dcc3c587af0f0a1dc24a2c03d079621aa342c0110d091e160b98784928719742234941852624fe22085fc927b0a9c3b64607843a166c2de885104de17c40d683e90c0d24ee0d587d6903300dc018821d047a1db43c2c16f11bd1e060fe856087d7102c1d382eb08ea0d94010860f054e0faa310c3670c420bb23bec2010ac11de6282849c8c1f102c23a83a706ca0bac46f43eb813a087430788df035609ac13683eb0ada16fc1d084150ca51dd62c684810b4620041ba84d50d9e145c2b047718b3608f23b6c21d02e606ac11e856304d91d6e2a284ca8e631dcc3c586a30fad1c660fb85090ff91bfe30886608a07151424a85028dc7165c248858a8d8b089416388188d4312142bb469d8a261c2234bc219047d1a4e10c823c8d0b003c33745398b3a14e2009c6a5002519f635886928ceb19e433a46738d1219ca338c6910ce119be35087708cdb1ab433746638cfa19b232fc6a90cc5195635a865e8ca31a0432a464b8d0a19421a2c69d0689190600e864085eb00b417a431986de0c6218bc69d0c950bb61b382ed062d0d1634b8344802300441a2400f801e0d12009c77500251a4e3c080128ceb1b1400946738e62004a338c75b002519be3be80128cdb1b8c00946638ef2004a32fc7850025195637f80128ca31c64009464b8eda004a320c69300250cfe19f801285eb0bd400942f785ee004a19ac33500250bce179801285f30be4009460f8c82183a317c6410c5d0cc632f8330809f197c02740078cbe001a2cfc66f0b3d1236337848c871b19bc1c646378cde18da312c66f0c49190e33786428c3f19d432546058cea181230bc6730c2d167e336859e8c3719c42cf448d8cc612321c6c65507190cc63288330809f187c02746178c2e013a306c61b009d001e30680068c1f183c003453985fa14e231fc2070c7d237e01088de927313a445d464986ca1922245c2f1091524de26d87ca919310ac46447cd85f21f323e0c59d0f81212610e884890270984409417f804605fa0bec02302f90e36177838c891b0bc4246454386d6150a224c3690891111e1b48446862f009418b40a38042028a050c0210141180616386009003163c40049358b221ffa187c2f3061d02c601480b0831f00ac0c7454b86e6152a0c6c02b031911661b8845886230bcc188431385e60c4a2a6c3730a990c6617a83188ff7163c3fd40ff86e203fa499c53d090612ea498c2c105d124be227847a925b189c30ec61d009d18062e786008c0b1814003492b82ee066a494c5570ac214ec10487fc924f16c42eb4925882e205a315c0d504e1181e06a80070c0e18aa491c3bb0b0e1332490c1e900bd247e22083b8923b02bc12542cf859e17f40c285850491246e05583be91ff1d2c47f491987f2205a48bc44108d518c602786170ce618c247ec3f911f924562a285fa922714dc2af46678012025231fc1f504120ad615a863f009d1876333861c92230264120490f814e0eea486c8530bb5242e29b85ee857f0fc41f783b8857b0afc15e805e89ff0dcc1b887350e061e542ff82930fc90e0e29088708423113c1dc85830bf10836108820c859f17fc2fe83730b0a13fc12481890a950b3616682cf00bd0db61b683829213146c2ef490786f615820c3c1870a921332482c48f0995240e2b383a0920316c42ed48ff8d1a017a47ec5630bb523ee04c84410775215e2bd885691f316c42f848f78a26177a406c51b101923d624b858a901f094c40748f3877a0efc1ca845891e31ee42ce874091df0f4c1dd484b8602212a476c4110bb5194e329833091d70f1c05f48e989ca067a473c25f0b5923961be832a91c7161c269453989ba0c0c24584bd097205e429c87c88917122424587c891c310241d048df813e02743eb48dd82da093245bc301116d231e1e985a6915b13c428987b4912f0f2c461483587b2169a3e9c3cb112d0eae28985d881fb170c3c2879d037e1e9c2bc83ab0f5e22b42e287d3106a1ad42e485850b06231c1d688c906b2039c048847900fe03f41de83190b4e168c17384ef0992051413288bd04a1231e2e183ab0f5e06fc1e687a68757) (ReplayFast.packedGroup 6 0x26411e88510be217bc0ed814b0882271c30783bb08f60e1445287068c1f0f0c1e980bf0e0e00cc01c860e938f04644e3847b0e0d271e08c89ba938b14dc26649658df21c144b286b8937f0044007865092cb259437d86fd0cfe1c041e489bf0e0e0f4c23d8441138a113c38749c58792086c2de829b130e0b6c2f885f304de043c09081f70ace240c29d83e70c320e8c17e861e93870a6c4be49c18b1a169c1e189bb137f04941bd898705ba11cc38781bf128126f636b820105121bd24b2c2570b1a169c4b289bb87a61c1a4dcc8b30e11259610d8257050a1bd437e867f0e0226e40f681f105d20a1c14986d7081604644b249b984ae16344ce82850dea0dec26a858d0ac2157c28285170bce1c2407e87fb0a7a1c2a4abc2870dad043608689570e7e1d5436987a5137224e43b449b98da6095c4dc87bb05820ba40f683eb0da526e612b83eb03da0ba4149897d0f6e1fec4dbc9990f6526d631b817e936711044d8c53d0b3217b2283c507135f121424e49ad870e0fec1d049a9855e17c24abc9570d9626a43b089ab850a268c38f49a992721b2a4d3c2930a6e17ea4d2c7f10dd12686103898c92af04344ab4971819a09c204dc973038a070c02480430135180e0e281c3009606bc301861292af255c49c8971134226940fe899a934b0fac4ab49a192e2268427583eb03da07f438a87130e221c9412b82e905260b044be8728934316344d089a383fa0faa04dc21b035a06ac0d7864d0ca618243088389019a026c03e49a18e2a1c444cec2570b49259e3af896692e325c44ce8285133f26643b2499d8b1a13ac29785e7050a0a242c186910dbe0c6401e83c9114e1d8c05d809907a60ef24b8c58d133a0a144b88764933b163429785e7050a0a242c086df095e168c17d83c3074e102c1e9876293371c8c4ccc3c90cb522e626a88b8932f0f24457497192e2168a4cac8870e9d264e010801f017502be05783bc932300f4474498f8e9e263609282e093170a8c152860c9313045c4c3c29b05b9261627e854a9307049408b86ea93031cd4008800f0ce525fe1bd855e815f02bc22c83b8914b0f1c452497d8b7a065a4bdc4cb099e079c2a649778996079c0c6c1510319255e35f86bd0b1a255c360828504ae1aec2d385a507a6135436689770d9e25e60fe8517120d25de2c682570b4a135414286bb0ff61b440fe837b12ee1b540df82c10bce17ec174852703bf077c2a549778a7a157a4bac48310f525c61e1865a92c70fec203865292af163410389570d9e139416d829305361b540df85e70bf614144b54957840e16344ab86d109be25a436a81bf0bce1414297896312db0a4c2fd896b8a6e15624b4c29b05b5255e103880109d60f0c1e986cd09d20dec471494f8536257a4a3c53b0c3d238e24785610abe141429b84af0996206617d83150649065e2cc853d0bdd043608687a50da61d540cb87bb1032181c3d644bd8b3a05dc26d84bc90331b4c3d286af0c7d12f624184bc8c7f00f442e83c7088e00f42748885033621ac08881730c41065e2f4863f032e1eb232dc4e7115d18fe15585bd0b360f4c23d84410be1065e3dd83c7055616f42cd821d0fca08f43db816d007a13a41bd896912d61eca086c63f021a1d0c3a686bf0cb60a1438981fd032e00f41e480ba832f08cc01e81968cb71634142871304321d243a2865b0eae06fc2f382870a0a1b744b986070e9e0f1c08c840b11d602e44818031129d196e14287130e921d142cd823f047a05cc0b7803d110a0a1c36e811511be010c4b84649888611143fe4447806e048c05f43eb807a251a1c5c8e30781043631f858d021a111c15580fd0bce14141f5869f0ede1e1c3b082850e3e0a1c374897303fa0aa415386110c1a08740e281c30092010c13481ad035e194c30488df071601f21f5c2ab0b1a03f42f382930c920a1414383eb0cb51db6018819a87d7141415382a905560a4c10e81fd038a070c13481ad0eda010402183eb12ae1f661c4809d00f91db637985fb0a6e15741bd88188cb71ca436c85fd088220fc39083c70232102c23746498a0a08c4132876b0bf6169429b84d50aae20fc1bd8762888f16344b6844701fa179c14282870a0a192434f876f0f0e1c7c374876d03fa08740e281c30082010c0d688df0d2e158c3ec826e8c93163407e85e7050e0a14324865a92e707ec02081c492e30c0c00d4649843a1db428281fd038a070c0d6864910320104021897104de158c34b809d013e255e39883d312ad25c606f888492af255c2d148198dd6181c379464983fa070c0d681c50c92010402183eb82320f1c1f580b88c930f1c10e81fd038606bc0e2876d0fca1b9437088190ace240c1d183fb080e006430f86490cca150c2ae48198dc21b940fe86971032251e274819e8cb71ca436c88a70e42181e1e9892e888f166c2de84470be2110414386e90fa61e7c1e9847a888f16f42cd821d050a17c41b4869302de212404f809d0bde218c3ba853b050e214413783e90c0e111c32d865d0c5218e430e80d5036a07ec01b8041033e153c0e246078b7a166c2f8821d04de0fa41b48849013e027443185e9128e1b6406a86070c5a00c430e812311d5251e1e3845b0232251a4b6c58d043a08c43b0826512da03f42f385050fca1d9c3fd88950ec925b62c685a707a625b43b1496f8712))) (q (q (ReplayFast.packedGroup 6 0x75415b4977891e25dc2674a3d8906136443d48738b1a21cc2d38a3d07ae1afa51ec58d10e6169c51e83cf0e9928f65388743147a1d3c092858d10e6169c1e1837b15220804541871290e728f43a7837b14e21d0c54882010e262a1437c82630d7e04941e588730e9a2a0e23a840b150521ce5388743150a1be413186bf147a1d3c1e581250b1a1a341e785a309de0c6443987f495232a4435f858d150a1be454ac26311312a4e27785a4952328f43a78a71131a1d0a547c5f9088211ca542ca3d0e9e29c43a18207150a1cac16d87f905261d5c07e85fb0a6e2a361bd84e90abd2a2e28b8558950b2a1435f8a8984ba2a1e2c68898950b29c43a18a3d13421d3a541c2890db92a061308a7d8b1a169a538c58d14e2226c35f4a7194fa1be412f89350e9a29c42788751147a1d3c14388ab0db929f62c68a810e5608441e78a7d0e992a0651e874f14e229fc520875294ff13543a2874909d61d441bd803d079602ec223832d03360c143c24a71947a1d3c2c685a30b4a098412f86bf0df20f3c538874c94fb28f43a78a71914e0a1c36e489f89aa227a51ec58d118e29c43a68a3d0b1a098412f82570d7e1be4395803d133221743a8875309d6221a538ca3d050a1c4c538825f0df223444d186be94f70f642d14a7993321d4251eca3d14ef16344434a7583d2152a51ec58d147a231a538c58d106928f626a8a3d0e8629d429784eb09e21c4c3a986f9040206641f5817714e129d653a874d0ea228f42828a7694e329c435f4a778602219253ac5a1147a29d41af831094eb10b42c68a67871e0eb251ec58d0e96299c51e874d07b210b42f385c70b8a168c2d3894d1192031c0738091001a06940b34a7184ba1caa51ec58d14ce1d0c53885e7037e221c2c688c7034a1be40b582890dba28f435f825d14d61caa538c58d14ce1d441fc88c714e21afc1ef85a309aa29ce18083a50ae2127a538c887034a266437c4a678b1a299c37c8a6f89e2221a536c58d0b49299e3a18a670d7e081c1ef88010ea6137c2c685a704ba217c3954a6b840e1fe2534c21905421f92533c9390e85299608f82e094c705dc1204a618b86162a52fc1190171297624784ce94b70a7c52cc11305b9295e09288ea94ab0f3c3f441e583ca079c2fd4a53889e231c454c57d07711fb62cd8a52891716443f6421184ae169a084c4d501661ac4454848b0e1a13bc27887b706321ecc1e4848306020f4c10889970f76166452b844108a229541de809914b2231c2bf8a5b0ed202642cc80b30f2e1dfc35784bb02da297439f80b10f8205e403b80b9017601a408480330fad29761248293057217dc2de875494b70f2408b80b894b3097c12d876914a61cfa52bc3d3077229561c283a294a70864150823e932f0f4c22783b9077e15f42c18397118e20fc12d81010161084629b853d04221eea245c8a909aa1ac44cb87b309d6163c3db8319147a1da401e83c90f2e1abc05d809907a628dc1df83bd0e7e113c1c2859d02ee02743dd83a30742275429e83030806122c25d4831844a20c24cbc4d5132d294625884f2949f02e447d846e915302cc3d686d31152229c38648a98f5a102c27888a90f6526be18883ac8a1f143c4d74a4d844e08a41794a4b87b6292622787e88baf16c42eb4a2f8a2628bc180856b0935291e2d883aa948b110422787570b620a842cd85f094870f141d389ad05fa1ff2520c03d10b928fe137807904da09bc27c80d50c5e194a51ec117110928ee20085da831b13ac0c64a398a3617620c6c48f099e132c2a4818c946f095c4634a358e420a0c3754a33918e1eaa518c2070fe128be28985d78812175a516c3c711c128ae10e82ab0fc928a62be84ae939303444e44a27882e2402512c4090bb5283e3c58a0e94470e241d14a21888223e250fc0eb01ea11ba074c29905ba03a41374875843a21d24f9c21d013e27ca50ec67b0dc21ff2315c575071218aa50dc1f305460b6a50cc6390c31285e24b818b0999285627b87fc942708743f24a118d661e0c3fe4a0f8d461dcc3fe4a0d840a27f2327c111013e02f220dc64f0835282e078826e941300f41954a07882614642eb4a0586ca0dac2ab4a03890e1272500c99313a21ff24ffc78f0eee1a9c3fe49fd82420b824fdc12505c2080437a49f9807202fa4fbc16f033127d611e8785047d27ce154823e93e31e64008800f0cf927be142871e8d0b1e2434241fb83f6067a46ec19b013223724f6c037022a02fa4f5c099049527a60fe82070e290ace15982b10c31047608e8474928f15844a383810c31279e4f282890d6d279608f82dc9397272c1d089e393aa195a4f0c29b12a5277e4d4821d0e5d27761b2836b0abd276e17b82f90b1527661b2836908e5275e018819e86f30de4203846a93ab0e841a683a28caf182c32b841c93a70e1c068840313960fb24e8c2ef05d60e8a4e7c10f05320b724e6c1f3052e0b6a4e5c38707c60e824e4c38707f6110c1f640ef81da03bc2f8412d8c6204b24e0c36b06d217b24d4c2ef05e215da4b2c5bd088a26a24a3c5610ab20de44a3460f8b7a0ab42a085ee821b043437c870d12ca183c16a87050d7209944e049bf8e0626fa307c6f90e0a259437b86b90df6183c38782870dae181c38389c7878e046420588eb08ea0c841d3460f8b7a0aac2cd8705043a1ae414386d70d2e) (ReplayFast.packedGroup 6 0x265437c825f03b602cc3468a7f158624d41e9858f160a1d32345c9210e921d1434588730eaa247c395898f11fa01ac38c87e303b51c6614f87188a2316cc28885d8931f076c4c689218e9e0b544ca86f903b602cc3468ac3123e1d2c34685790afa0f4c2278921107d23f64ca86f903b602cc48f872b0e961a3447e8a450e86263c1e987f90eae113c56185790afa17f4490c5f90776014c080892095870f4c594498f83b623f4522898f0e8529164ca86f903b602cc3468a450eae29fc5938b06906b164441a4a7f96361d3a522c9950df2097c0ed80b3123e21cc3aa868d15861b74583874f148a29fa583c9950df20f4c5834b1b948a265437c825f03b602cc48f88730eaa1a3453fcb1d14fd2c165838b2d0ea129164ca86f904be076c059891f0d1a0f1c58e874c91fb265437c8b2b0e9e0f4c47e87510b1e13c42d148fd96561d3c1e98b05123e1cac10c89950df221cc3aa8b2d160e1d0c443857d148a0eec04c8b1b020e0b5c23d88fd047d2cb64ca86f909aa13bc36e88b70ea52cae58281db10e61d54591c409078e2432582c9950df2076c059868d0e9a1644582874f07b22c8c594c5a3164f13bc18c899696471d5c3a68935123e1cac2cd874d0e9e265437c88730eaa097c3a182a1071e1a5c04c8a2111dd2c16346891f03b602cc4ca86f9160a2c762c883cf16452c1658e8b04964b0a8447c4b05932a1be4439875504be1d0c34587450e92082c38cc1f7164a2c1438c4b258bb2177c56a85b5081a1ff2590c20b0e33146438c4b1d932a1be448f872b163a1d3c590825f14b61d0a590cb25079e2c82592cb2516432c843a64b25932a1be40ed80b3123e1a342c88b238b5213bc18c8b169643076c58e874f022223aa58ec91f0e56076c04f89950df20f4c58e810f01da1d0c58384ef0ea6167434b4b1d923e1cac0ed809f163702dc0ed4b0784be16aa53cc12301791f5e0b9816f0fad26560ed89950b22163c53c874c945f040c0584995945e2c6c3a981db10e61d544ca84d50b4213ac3a889990a261d341c788730eaa21c41fc8b1d160d2c7e217813d075a12041ac8310932b265446d8b1e90d70c544354b1f83b60f2c439875514ff2ba43a64a2f918e1d3c53f83cf0e9a169458d875310e61d5426a84eb145e1d4253fc1db16361d4c463874f123e1cac53f85a8963b0bec1d64b1b923e1cac52081da9633113c1dc83bf0b060e5c05881010bf92c5e1c783cf15652c5620087fc9627081c4834af1807a0672570c44f07a60efa50ac5910fed076e35f8ae10df2076c54a858f142a1d42562c3d70b55285613187df0e9a21cc3aa868d10961d3c1ef85ab09de0c6452946dd90e628543aa41db8eae076c36e8742942b13c456041db923e1cac43987550d161d143a482a105b60b7403685b10bb60fd41a8859b0b621a4c47c85ef01de076c1f18a148dbb1b74465874c8dbb247c39582630eae2b142cd88730eaa16c43f386dd026a2bc41fc84090e9e16ac23d8b0f0fdd2c46278881c958b21cc3aa83df07ba2b12587c4ef0a7a1d4a586c5db0bb20d441fe864c96130b742cd85b10bb6118447c4b0587fa2c0e2da85da95c31afc5708b03160a1d44436875309c22c22562cac50e992c2648f872b04c21d0c0bb8aa6960b21cc3aa84e7160a0f745848b0b8a2621c2584cb0705f60fe45334b0790e62bf43aa4b0590e61d5456f874c960721cc3aa85910b1e1d343a88b0189ce2b7a570cae10d7d2bfe16d82e114b60a7409387fc95c30f5c43987550fbe16ac2d38ae10e992bf628984a295f7144c44a497789d625da57bc4eb10392a961028aa495e70c041924af18eae21cc480875495c7163c2d3491f923e1be412d8af2923f2bc43a18afb0eae2b8c3a687e10d7e2bdc103874f07b200f4474875110020e3c48f4afb95c61d342c883cf0b462bcc12d86f915e21d0c3f086bf0d1a2bdc103874f089e00f452a88e9063213ac3a84af98b22236a57bcaf10e862bcc12d86f904ba268435f4af58b6228e2579cae3126a1d32578cae30e9a2bae12b893495c721cc3aa8ae307860f4c5754aef8b1e096c576c4f10b492bae3a78ae988122432573c25b09de215c5494ae5858217f41d9824a95c72b8c12e86bf04ae1d0c12d89390df12b8e43987550b56169c570c4d50b1e1d4456fc513150b0c04251491f8ea6166443987550b6214f42f68a85123d2b7620489008f97135c3e54adb89ca066256cc2a3054a1ff2563c4df158d2b562848ad495af07dc38c87fd15ab16cc2ec4ad38a8214ec3fe4ad18b6214f42f64acf85261f8a566c29305b9211e1bd84dd108d2b2e28988b695930dec2354ac78a7e157a562c74f081224043ab48d789ae166429e88d69267135c4994ac390e60fd43aa4ac18a261d4255fc33707de26ba55ec4410fd12aee1fc85da957310242ef4ab7882211d2559c3bd15660ee255ac38f077a2954559c103156301fc0584aaf832e15ac25c48f3877e0ef44798589020a247230bc48f0b1a0ce4293830f861e12ba309c6170c26012a556c33706212aae10582e095530dec2394a9d8b722a72553c20703312a9609382e09547081c5464aa18a7a065c2f985b90c912a7e29e8a8c953b16ec3fe4a9b81320efa54cc4410be52a5e114822705e92a462dd85ec950b1a3418c495b8702256a541c2a10fc512862b884a094e3)) (q (ReplayFast.packedGroup 6 0x1d2c5ce8b7e976f2edc1b7837107712ede059805d0ebe15f4108805b86de016c1b88bc889ff01743af836f00b60dc445486c916aa13fc1dc83bf04222f1a27fc36f06e229543c4805d0ebe22a436484ff07860f4c3c6803d13321e444828795017602fc04c83c1070a14f42f9846107412d561b7837114aa1e242c78b5491530dbc1b8826107ae22a42d34b7f850e1e625aac9990f212ca613d81da89ff01743af879d1652170c3cc8bb70e6a08642d7819107561e4448284fe80bb0dc41b9805d0f3a17fc18bc29312bd017602e895e810b09fc0ed405d979e12c45e58735040e064419d805d067a0ccc149829b03b6089418b8799010a2dfc124825d0d920a043f88948862f0fd428d871d148e1e445e5873506de0dc45aa8316979f1e544828791148e2f2c39a820706760cf419987990b1a257c14d81db050225243f886c9179b097444c490589d624125e5c20705aa08c43fc8bc30f392f261df8bc7872e02c25e2c119017d2f0e02e805b06e20dcc2ff8b290b9e0b425e0c29513c90c5e0b08316977f07e44c64bbd824e18425ddc17704752ede1b88373176d2ee63e2874a810b08942e4833b00ba016c13a828101b60214006818f04a12ede16085fe976b07fc3fe4bb197621e72482c36f06e624123b8c21905421dc25d9c61f03de07fc30c4bb18b862ca25d0c1f90385087e10f809d048120ee10e8ba083070a040af87b303061edc13e8b4d0e4d060e24b815d030613bc26782791766096c14087270ed21cfc100883b0b22163c5d887a4907720ec1158bb50b1520ee3fc883a976b0ebc2d14bb389de1b7414087a502ba1c9c0af8bb192ba1eca121c0f3017108ee1218569047527fe20089fe96db095c5b645738ae6159411e4baf8fda2eb647d85f0975709744344ba9840e1c1a5d3c4e909c61c225d2c73b0f6229a43b24ba38ac61762472c03b11c92e861558770973f1c1c386840b12ad2e762048816973717c40ee85ec973310e421389808bbb16dc2ee490f872e243a313c61d0c4e028a5cbc7b505421cea5afc225071e1fd452a80af005203fc2e9848b04ea056c5af4b9587fa1ff25c9c59107b2084212ac25504952e4622783d508f518c6318812a971f16142c485f9098a0ee25c6c293052a17f42e781da9717213c3f24a63843216745314b8984fa076a56bc70d136e1e924e2c16d1389294e541873e9453161c5144a438b1e26724e8c0fd1397165421285e68c5727444e5412f84a604ba10bc3870c55084e1e98a5280ab084c02a8216940b082c56b4929940a24a229cc3c50a710bbe1778a4293970da44e5497b8b1e25ea565c4dd159518ae2b6862a92f313a44bc4b1d84be2c72569c36b15a5256e1b2895a8faf008c3eb4b87878a0de25c2c59b14c5274e2e089d28c930da43244a118f36284250ec6e514392e0e0c8810c958f07d45634b818b6a28ea4e4c5c113911f6610f87d8916f136445b4a7f84b629fa530c58d14c1188601286208a07172c281475b892a1d6a4aac71d12a925363a5894c863300b418c4b7f82ae063a553c4df154d2df613085aa8a7314e45bc4b7b852a1a5a5bcc37b09ba0c925bbc1fd03312dd6270819894270a545094b73841206625b8c52f0bcd2dbe3ce8011001e1952036c06f00da15725b6c2b9044a0922276c4ed14b9276e27689da96d7129c526848a955b175413d810c903316441e7838f155a20641d64aad8b220f3c1c780af155a0eb25b4c9570e192d9e28d87b296cb058c38f4b638f6e2d8614386ee92f7123c265897b067213f418742c5844a0614162824896bf01fc17c4b5d8dba0e3c1e784f109de0c6455fca55157e02ba5adc51309392d66289873b0a362d5e0b18710964f07bc5934b55872e02b41e046dd8b221b721bec37d024e11d25a9c08d0ce92d462868b0c967b15b42f84ae7967a2b9a5a7c2890e292d3628b87ca969704243d24b4987960dec55b4b47898a17e25a2c37b0aad2d0e14286ba95db163c5764ab782322ada0c0c22703012d0614086b6967f14142ae4b3d83120ed259dc11f0d6d2ce62d88196966f1d84100871e966b1d9c10087249667146c289872102c61ea2598c227045219f2597c27903b525f6155897c965b09f435d412f858209241748185025d2cae28987ca8567166c1598619088a17c2493c513124d2ca61b983710bf10bbe17782eb07492c9e30e862d0ffa03542df826e8c9b00cc05f41b18c9a06c43064b1b889a17342fe4b0f87922432583c79f160b1c1c581c9990f512b06006816694ff2a4c2bf84ef0312215c2d583b5876a0932522c5b111d9276e247815f05ea133a4a4c6e7129126be1c783cd0b2a10b44d74995868a003c00882f705ea113c1e083b907aa02c2117c011045d0e661cc808107ed263e0078090845f003c1a2822f13b514362d9850d0bb124861d1891f8ae2126a1e8c0ab07a21fd247ec4051605234e1ff844308d521ce2ca842d11a51f1e31b860c8e5716543e3468d889e0ee2345c48f0273164c257412f827204bc02f41db932a1be40ed891f0e5623f4345859b0d1a097c3a182a10d2e02d605a82dc8dbb0f3c2d4468d8d1621cc3aa83f510e61d5456089950df21a2c43987550b62247c395868d0e860a842cd85ef161e163c2d2468d8d1a21cc3aa868b0b62265437c86dd0bb11a362d583d314fd1a2e3ab868b0e86) (ReplayFast.packedGroup 6 0xdbe05c88fb15510c4e1d68823062105162cd836f028a1cfc2c68312828b166c1b78145079e1cdc1e9873907861e52189c36f0b36166439e83130dee215c5494085810a1c4242bc59b06de051418986f704be1cb41e98739024a261c0ed888d076b09fc388436f8b320ed40a283130e160f0c2b3836e876b05141e9814510d6096c277818912ae15fc1da885692af239c435491987561e82435c86b028a0f0c18985670e0e1c341e788e10e0921ae2c6886b11cf096c549486b86261c1c1898145079e1c1443586fb04ae29b448288ab12ad21ae1898125149e261c20589190df10516189859b0b3221ac39e86f709de051453b8ae70e7d05162cd814510d61cdc2b38739078e239c470873e91cf166c0a2886b0e6e1ce42cc873d06261bdc27788e70e5a049452789870816076c14086da90d70c4c2cc89b90e1621ac12d8a7d15052db62b388b293730c4c0a289b90b1e29fc5b5c56716c71c145afc70916b30f2445949b98626051440c87050792159c40089b8955b13bc2d54a4f878e240a48cc2810dad05162cd8563028a0fe448c8a4f085a176c39f4a4f9232166c18986f70b321cf427786dd04be1cb40a283f9071e1ce40928a1d8796293a48cc59906262ab40a283f90b220c4c2b18819123210b42ed870c9233164440c8313028a24641fc838f06261c1c1e589270e1a10ec50e86d6828b16642cd83130b22051439e86f715d713bc2d14ae796b20fd20a2c59906260514556c70b1557096c49a4a83948e1eda0a2caab016617a41898591150612640a285a309de2ab20a2cb930b220e3c0a24aad948e1c32555c5e90b320c4c2c88aab0e160c6412d87f500522d72555ca8309c61e42541c313123321cc482c4ef09d61c22439c5910b4521ae38587b104b62c4240cc4ef00b91e461e7838f0b222352189c31310d616643c888dd0f611e4643583130b361e4446e873a8f2306443c8886b062624e42138ba70bd22e4c12b84390dba1ea455583cb06f6076c48c85e91031109e46e8764862724e43c8886b0166109c2f4859b0b3224140c88313174e15941c783cf15061cec39f88730e712a0e2c882108627164439687690ec60e3c1e7842d028b0eb40a28312884f166c3c8803d10d60e6c1e5837b1506109c3e986c8884f1e4401e83cb10d60dec54183cf178a0e3c1e5845b073617a4213879d015d2aae1e78b6d057213245af4a8383222e9c2c883cf117a299a50ec119149d241639e8aeb0ecd22f617d832c90d724e42cc886b0ece1e643c8486b8f22165c2f4886b1726095c45e838f079e1b7418c87f514aa02bc01483f307de2dac1d648bd89d61b72435c5990b361e4439e8799879e20023c8c59b0b3221ac3c8873d0f46095c4cc87b10b1e28cc453879916c51fde14387b68f2321ac2cd87910e6e095c3fb879f146e1fec2c687a108721e923fbc86b0f221fdc3d084390f4a1e344f747f78bd20f2c27587f68f231e4427588bd078e17a43fb48bd8f2213ac2c788870b3621ac3c884eb14861ce23c8c8bd0f2123762b284e516b51e464cc84e910d6166c39d87a904ae28dc01e83c90afe1e4245ec3c710d6159c51683a107f2064405989b7110a22e60838aac90d724e42cc85e90ece1d844cf858f09d621ac443876290d713ac3b083c70fef25ec3cec03d10d51e66204871c8f2b1024481479191ba02ea3c6c5650a2e1e26272849c8ebf253c0ed474b840e22e42d14451930e076a189c9af10462324114c0e7012105161cb80ad077a0eec114858d08a2221c40084c909860c4c18882510b160d642e4808d117a051239ac3d30f591c762b383c90741109e1a18425084d1b9e13e8a1c8d931cfc39b843b0db510e62b183aa806300c405f44278f4a1bc421c842713e1180621d8425086e25221b9c22504990dc612d8a930b5615fc573436f84b62bbc49a87b111661e8a19dc4ef04c61fda02ec25b0b51016e300871d0ebe0dcc3cc858d00ba0dbc1b88a550f12016c13183d7162216a43c884ef0f2a270c3a5833b116d016e364871d0ebe0dcc3cc858d00ba016c3c687350dce2a4c3ca405b86e61e642c6805d06de0dc446383d304b6016a373c71d0ebe1b9c39ac60100ba096c54187348dcf0dbc1b88a550f12180438e875f06e61e6402e8aed0f2222ac37389c305021d2a38ec3730f32163402e825f15261e545768791050a2d3438e470384be2bb2300c37317621e62265c29505b50cee28b833a8703049c555411d870204721b9c05d0c021d7c12f836f06e61c0c3ca84ef099615ec2d2470380ba18043af825f16562bb43c8405d80ba1c0a300c6010e9616dc3ce83ab0f211e763ce89050f291e76595879d0c022ee23cec79100ba1c0c28d8bce8c0318043ce85b100ba1c0c2ec85130a361e445e7c1630e392f0e1eb83be8c030dcc1b8860105aa2f0a5e5c40d07fa28125e4c5190bbd106628c84190bbd2f1e0bb89328f8f1f1c0bf4b55930e2d525dbc12515512dfe0a8818e96ab0a040ed48a995b6280c0bf469987f2240227fc4e5067b144c430433b84fe1c72199c11f111d016e02d83b880bb01743af833311521b22199cbb706660cec1e9878c86771cd434c836f06e2295431f8788866713fc149805d0ebe0dbc19d833d06e20ccc12b8a5516aa28dc3c4899d0f1a1354453894916fe09240b68af103fa0a0c38e4b7f844a)))) (q (q (ReplayFast.packedGroup 6 0xec44fd8735114a2214378810704f204323cec4b70e9616841e181110062221c3cf879d031927ee2e182e30bf9267e4cf8760936b221c581492f8a0a207a25bc4b70222159c5b184b704ae24bc49c899e896f095c3a585a10222159c25b86fb0e0a221c3838b23114a1c3436b828913f522ce0fc819e896f26d412b874b0b420f0c0888567096e22cc3b083a1110e10243b148b38e96095c4da84b70baa04441e988b2937702fc20984010242043c16d8ad5179d12de2d083c3022200c42b389390ec21da43b383a1110e137c1fc8763103e251401e852f096e27a40ce49b58e9616841e181110ace123c4da870507460bec257850513762e8c38649bb84ae1bec29786f5040226344dd49b5891e1d2c2d083c30ace24bc1d182fb095e26d45ebc505174526d624785a10ace0f0c1d182fb095e095c49c87690a5e25b64f483ea8c2b26d430a492f8222095c49c87608e9704442b385a30e9624bc38286f70b3a1c2c5ac8904925f1d2c059826512da168c26a81110062159c4f7871d923228b446e87a9110a1c7408383f9125d24662b1891893df00f44f783c913321cec11cc0bb0472066a4f7c7a5033e07f44f7496d822200c4059856710020c6458c803d10820f241d083f9017602641de8583072a2d7c5df8a2d12da16743d54bbf8f6e167439f4b5f903e149c296827b045d210639b859d0f451d2e08882570e961d8437d899f0222095c3b08231006202cc4008319048e221438e8bb7020e04641fc84091706210436f474b822200c42b3874b0e0a2d7c40083190792091c383812516460b741498bbe979f28040ec8af0848f113c1dc83bf0b06091c41f4b718e42170c5b848bb8e3e0a243744825904a0e82213c247077d04460598bcf079e22ec08884270df61c2c12b8bd18b3a1bda58fc31915652aee39f82850e2128763d8859d0e75109e088838f006202cc18c87f5077200f404c844f156622ec1188bb7079602ea172c5cb119226fa088c5a309d622ec01880b30ac60e3c08887990756109c12b8ab5062a13144a287a9089e17e447785ff0b96173408082e5016223240074111871e168c275803102221c342e18313087610b41fc86d70e0e046450e4111871e168c27584b109aa22ec01880b302220fac5e881fd04ca2f5c3c88ab3098a2f642278b1f0856107c55d85f897b31eb4142872097af1ecc3d485c317a710b41894bd18aca08c412b8bb70eca1da424e85c30a0a1caa5dbc76304ae1ce2088c3cb007a220c0918111033e07d4310894a9577172c4c7493f8ac62aec3c848bb81662f3c45d83d9127e111e49c84470e0d22ee2d18bb709aa24fc45d8798976f168c26a803110020c641c783b90882113c45d870707962eda4d3c55f134e0b6a49fc0b3127e2f3e12d8bb892db2c6439c493f927e00c45e785a309aa25b44dec9390e1925b62e18bd1022e2f4c282896d040e26f25eac2890dad25b62e1896d05b52f4e2f3872b0876260a5e8c5c305c20b745d4820704020a4c39586f5163614ac29989be979f0f6449c8706927f0b54059893f046209945dcc3cf0b4628be2778319156924fe517812500620b8416e820705262ee42d18bcf04b61cfc2e183cb127d2f3e26a85650e121c342e185fd0882127428285550bce0fe42384bb987862efc12d8bb90e7d2efe3868bb98b8624fe49f8aa8945f00c40a28a2e96af12a42f34a2f824a0b8416e8207040207dc517825b16ad28be14981250e1a1bf433f86f50b8614bc2fe85e713a209fc144844107f210dc0ed86d708e226fc14c80e301a213d44ad4661945e0ee21f1c37b14b60e0417081f70c221984554847507c61122593ca2d0ec122ce45987070e1a2c8c38248b38ac6268435187730f161e7c3d68ba90fce1bac506895f05c217642ed8ad5140e03b428d84010ffa1c844e68b888f331a745d14447824a19fc37e87010ac60b8416e85d90bb614641fe8a0501ee0f2c5544031828a00c43d78799088e1c3a3ccc25b0e8216743dc84ef110d111e0a288b313461ca2018c1450ace00c43dd84470e1e096c3a0859d145a1ee43d3877989de236a223c145006222cc3948bb90e82095c5df876a8063051445987290f361e0c35985670ad200c412d825f0e821dac2ce81250f7213bc2d183c3079e1e9c1d08a57080e102c1fd80390de622241408237013e02740ed8b2705b100c60a280fd11661ca43cd87830ace1c3c3bc87a7078e0e844ea89ad114a111c1fc86f30bce0a1c14085050ed6076c0fc81250062180a3bcc14511661ca438780fd0aca1e643da84e70ef2179c21d87d30de51e660a28bcf0ed6095c3a0859d0f321ee25e7c145177e1c3a541c125111922ce0a285671506096c3a0859d0f7213bc2d183c3079e1e9c0b188b30f6902f61e58125131a0b7411b8719007202f2541c1451506095c3a08285177305142ce87b90aca1eec5dc888709aa13ac5ad87b4977305143dd859d0f72159c2b187af145a1e9c1e7880107561ed25d8c315128923b62b188ec841b26643da405b80b608324c7c05b131d265602d8994845f016c117412f80b604ba479c05b11e5003e02d800e8023016c00842bd80b60af2166c05b0599210e02d88428f9b016c3e6405f80b6017a541c1450ed6293e49c870e8f8710243e149b98e5a16743b349578db61674377486b83ea188242bc2870121) (q (ReplayFast.packedGroup 6 0xd14007801105e513b600780110cd9111e2cb8437047314b440f42298aca2d6a0c3c22510710516227838f079a10b41dd847b00fe08a2097c07f0121021e2e78086817b2cc439f4087844a162a018c0bd0166051411c8319132e021c11c825f028a02f401885910b1a13b409783c30e3a21e2097c4ed017a0c64043823904be00c42be83bd07721e742d5810300b608e40438145017a00c42c6857f0ace061c1e388e1177e042409786f082232f443854087817a0c6404380b3028a265c05e80310b22163c2c688b3017a00c42c8858f0b1a04442764087817a00c42be80870632111c346c3d30d19111e3ca80310b22163c223899f0df51e76014802d07791e5601885910b1e163456b437187a6113c18c83b8817b08e405e825f09de16ac1e983c30f3a061c3ca84ec830f00c42c7859112321e7205ec239030e13bc1b883d30179061e0c38aad0471061e05980310af615f42c78591047213bc12d8145030e15e42b380bd107e265c2278293005a23bc080805f00c21f0c3b08b590ec91f0e3ce80310b22163c48c856308720b7416d8a070bb62b5408781f713fd02f63ce80310b22159c2768b2709da1e7459180bc89db00c42c8858f09d902f63ce80310b221e1c3b7869f0e6e02f43cf479d806216442c7858d0ace1ecc5ac87a4828b00c42c8858f028a159c3da8b590f4d08e611c83d3006216342c7859115ae159c5b584e90c3628b43e1471d8af215fc5724239810e00c42c8858f0b1a159c11c8ad6896f084c2278b4684731c745b54087806216442c78145047100c60a280310b4e021c25b879d11460f3c46387630f56167439c894115da13b23cec4b70062169427787fb118e24d4583461b8f5226643cf44b7896e186c04380310b4e0f0c2b389350faa1ffc43c894115da252c48184090f39252e3d087a316561e924a0c2c103ca16141258249076617fc0f38b7e90f32efc3ca88408fff1da43ca87608fab05143dd87950f4d191601487fe896f186c22d80310b4e05142b380fd0c8a12dc5768879126a0a1c45c87d5108122e616088110bfa0ecc22a880f0a960ce427e843f103d21e625b803115da021c2b38765126a2d643b044b790f219140a280fd0c3600c42d383c3096e0a1c0f2884112ae102c48141e5858217f41d9824b049e089c0f2818e90f3175404380310b4e0f0c05986fb126a1d84481803d07f2102c47586df020e0a045c14645828a186c04380310b4e0f0c3b5893511720644576864510f21ed245cc1450f4e02cc387803d120623ac1fc88b891671d943b4876115961d9a3ffc02b049d191601881450e1e2bb43dc87b5116e1e9a30dc0310b4e0f0c2d284d50ace13bc3fd84b70c362dac3e183a1081226da30dc5d50062169c2d284b709de1fec2588087078613542b3861b120a2d64382461b828a252c17686450c3608c44f7899e8f871e843d285130aca12743d042398e1e1ffc3da40878062169c2b38087079e08e43e144ed8ace13b211cc0310b4e021c11c8735079e0f0c2d284d515da0f4c3c5879f0e0e2ea4486803d137508e604380310b4e159c1e7823915da1f0a11cc0310b4e021c1e7856704721f0e1e984ed8f3e2d643d442398062169c04383cf028a228c1e185a509aa0f4c2b3879f0e0e0e8401e83f911662dc20d0c79f086a1ba2043c0310f8613b457684b7010e04460888b230f422cac3d141118f4a1e5c3578110810f00c404385a70786170c0928aa912820b72043c03109da2bb43e1812508b6169c1e181450f721ed42ce874103421e9c11c888d0f76021c394492f87f224ba3ffc9990f4d13b6018893509d91f0e01885a5096e13bc276c125111e1c0433f81110e0912de01887fe847305142b387a70f861ed211bc1630e49068635a8b5c822304941e381450ace295c1d0803907f62224554898d01ea11240fb86fe810f22ac14486f28063159c11c825b096e26d411c825b096e159c0188a2d0b460f0c1d182fb110e1ce42ce8b590f561ea42478bd7095d00c625b823904b6159c4da823904b608dc25b81110062159c2d183c307420fe444387350e72207c2ce8b590f561ea424786170342276c27683970762021a11bc4b70472096c2b38237136b13c427787d596b2287211bc23904b600c412f84b70ace0f1c1d083f9046e0c645df881f1372159c45289570502170c444809916b22874293852d045e11543ea4237822208e4018825f096e159c45283c707420fe411b87690dbe170c40f8b590eca185c29689670342276c22a839501b20fda11bc4b1028a12dc1e38993046e22223cecb590f6508de092898d0702276416e81f7046e03cc3a5c59f0c19021e2e1852d14c2003c04383f6896f044411c825f0ec2096c42084ef0e6e221c3cf81250b460f0c34f8787028a0f8a11cc1110166159c3a583c30b4212dc13282390e0a221c1d0870708122e7a11cc74b0786159c11c879d11c227ea3cec2390f3a1d2c2d089b493f708e43a583c31326159c3ce80b3096e099445289b7050e18fc36d42398f3a12dc3a583c302221cdc3d0803d09ce08e23cec0b3096e09943a585a10786044401885670f3a21041d0888707f227ec5df840916071eac2ce873893f7170c4fd845516bd1e763a585a10786159c247879d07460bec257850517461d2c2b3879d07860e841fc80b3096e09940888031031a) (ReplayFast.packedGroup 6 0xf5c5888a1d126a29f44208bbf0632084c5e78b0287c71af42ce86d0822302a401884ef022213043604111815213bc08883e30983098c56243e380621b3c1f184390da512562c88bb887c700c4277882d07860f3c5b686ca846b003c33a4111815213bc018858f100221b444383cf0d9a1b2c088893f0da504462f5859f015221b401881630d762004277858f110e1b3435e86770d8e0f0c1bd82010bd20f8c3de8293171a2c9c2208537119a11aa062c29d03ee0b6a054c59f0bd6158c05489b902220c640628bbf07ae08d4581844f0772160c18b85fc846b23b44ab808f127e2102061c0c30fe903161eb882d09aa29f418c81110ace081c5ec8b03089e292c1df8841018a2e441fc8903074a0c8c0cf40a98bd6167c05485630df608d43b484e9092a08a43b2449590da158a11ac3d70aca130443684e90eca23041808761093a0e3c3c884370a0a1e744b3808b092a140c1a0815914c102a62f5859f0152158c1eb82350e1a20043cc4235896213a410385eb0bd2067c00f803b03320b844ee82db01da08d40ec874a8363003c008865e8153158c1eb84c1105a135453e80a903621c1c22788050a8a13144df83bf0862031430341b18dee170c1bd81b103b60a542b482890f1b279436b45698dea08044d344c1905a170c22a8395171e17e42608a608363170c4d3820104fe1bd2054c56307ae20b426a886d14fa16342b2820717b221e40ed80a9118215a40cf82eb002e008c24e878d0a0a145440f88070e721e2c390829502de0a2401d81b10dd5201e2e1844f100a10842188545045d02a62e185e9100e1ea42a484c5089e20fc1df80a905a121e626a899511821e3413f8721060221e438f49958b8617a440387a90a8a1314227883f10b60efc16580c5172210c44ca4569840e2b6a2b1c0310ac61af4132859d0da215a41e983cf0d9a1b2c5a8803114da1fec26a8b630d9d2d4651286d2964f170c2fd456994fa2bdc59341b18ac615a4137826d019a03440658609036124fe2b18a248b3f167c12d893f07ae2d1e5a88b710b5524fe12d893515de00c436786cb127e13545b1493f926a00c4497c6cb14da16ac36983d3179e1b32440c5670aca0e7c497849a8b3f17ac2cf8881127e27be18c8212927f0f4c18c824691030f4c400893f164e0f4c227825d16a222045a385aa927f0f4c2278a7714fa2014262824690ef0f7c53e459f8bd600c42cf887716be1b0243bc87713de24fc5afc31916a30f5c12e88a1167f15f42d3493f8062158c35c86cd0da21b4c36784db127e2f6a4f7c58f179a2e5443bca8900621ae45ec86cc8b3f00c42cf86c10ec609741eb89ef0ec229f43b48af7179e1d922cfc5eb0b3e13542758877164e09741eb85a70afe15f45af48778b1a2f3459f459f846217ac2f484b10b3e21dc5ee8b5104ba2b125a8c0310ac61b1c36186cd0da62d443674bdd806216342d285a304ba0f3c35c86cf17af28b436548778bd6163c5eb8b9504ba21da5cac0310d721b4c01886cd0cee1b0c36385630bb2142428c8b9497af00c42e1886d0d722f5c3664b95840e158c551895f07020b842ed81dd01da2e5259fc5c300621ae43668207167d2c9e0188b2697b728943654bd98b862f5e10384e9167f0dec4d348cd87f2119c59f881e8bd717ac478803111e60f5c466826315592f3e2048b6b8ace0c041e2839e919b23c45b588cd17ae1c3c5ed8bcf0b1e16445ec87b497b7135427587b517b610e43dd4bdb90f22f6651687a697af23c45b588cd0b361bdc5ec8bcf0b1e16445eb873a97b3166c26a84eb0e7610e439f887917af28b439b4bcf91e22dac44388cc91e323c42cc859b0e792dae3b5859b0e59233601888f316d61c3c3d78bd7179e16344664bd78f5e13ac3da8207087229943dd86f312f20a2439448cd8f76158c47685db0de610244664b6b806223cc2cd86f70e722f5c5e7858d16d52f5e2cd873909d61cec21c820714ca1cfc36d897917a30a243884bcf806223cc5d1c3d70b452dae39f89010812104439b808f0db523ce36a859b0d7917ae2f588f316d60f7c5bf8b9f16bb15f45ae4b9f87be096c2d34b7f831220642bf8baa964f2c9c36948f384b62dac1eb80ab11e62dc402e857f1756062418c4b7189de0c625b5c03114fe26d25b1c30111812d6e56e86d2945b15945164b3194ce17142e38794960f047c4c345eb8bd62c1c5988b5b07be16ac2d3857d0afe0f7c5afc4c916bb0c6445044c99756132445049ef93de1b725adc031136a1b4c1e98af7164d2c1e59885eb0062159412e86b9136a1b4c1e988010d9e139c49f8b06966317ac2c688c70bd600c42b2825d136a29dc26a84eb0d9e21e4583c87b0d9517ae2f58b07166226ee4dd83d716b615fc2d34b5b87ae02ac5d585ab099223ca598c031136a1b4c3fd8b2788721b3a2f5c58d160e169c1eb85ea960f09742f54ae595ba1c32516c30109ce127a4ffc20705c2047c4fdc08f0de517ae01886b90d9a1b543608207151a17ac4af49ef87a2132454b8baa93770f5c055831911e526d636a85990da1267e56e86ca92b311542fe494b8a8a1254269491989c61272470c09912b1235621b87fe91670b1c112825091470f343ca8a6690f310b42ca838f079a235211cc593086208e241cc1fd01351ffe007801100251f5614387ba8f8700440b24795861a))) (q (q (ReplayFast.packedGroup 6 0x21604288ed0e721d8c5d487f8810b044c07f88f1010903fe04281130df623b4396838f09760a4c15587430b92022c338822b04520fec249815b0ece1d9413a84bd01fe0c5452a44bb82261bec47683d7010a0e3c396808b0ce212ec3a186438b7a0de225dc38f07f612ec3b34379975a1a5a089c37911da044c32182a111da0de4089864313ca2c2437846438e7e291436d454f8efe16c44d4437991da0de404286f70542023c3c644bb971623ec5dd437d85422eba1bcc8ed010a0de4534837d0ebe023c1c786ef07f6125e045866287f7125c1144379811e0ccc36d422984562302089c08f010b02143b088b9010a23b41eb811308821d8437d872d078a0dec3218219096205dc18c8911077d044e0428761022623b439682ab0e860de41148760873f14f425d437988160a0436f41278d2e1a4c2f7809902da14dc4914113810a1d84089876908120f5c47686fb0e5a191c3b388010eca049c1cf4229878a2b22089c08511da153c0898761078a1bec396868f0eb2191c1bd876704520dec27483c506020cb434b8ac906f217cc01d80eb07f5153e3b083c50df61cb42a7837b0c871d9c09382298eca13ac4bb831509d20c9411482fb0d15049e1bd84e9078a111418089bb064a08244354113810a190c3b0408591da021437b82a113ca02143828ae5010a1b5c47683d702261bdc2208791024d23965698a9d0bdd1e4638286f70fda02641dd8587077e0c543b8816d05420dec1e2879109c62bca3c8c905050213343c881da824f11041508319077e026434b4113810a23b437b870511ca044c09382a10cfe1bf438085f30be215045c38a9c91cb02143828643878a2aa20c6c389014102160c6837d010911761e288c2873f0c041e28b3d073d02160c688ed010a0bb6522873e810b047c4c388b5010906361eb89e105da1ba40c6845c8a9f065c2b787e4831b110448786e10cf60a844a986d914d2153c0c686ec8a9f0584331445d85da278437482a115ba26e44a986f103b60ca613f86d885db2784150832913de1e942d888f90bde1e942d887870ede1a7c1508a6907ea240427b845d081a2c34349864302e60bb4324854f11c927be19489e113de2b7422283d714150636222836905420f1418084e70fda1a4c0b9818c9417081c53487b7100226ec3d949ef93c20ca459282a112a61c9c4dc8b8886530a043af418d831a0ca24ddc3c513750fee1fd8ad293c323b439b86db11da250414081db13c22f424ddc4e506020dec196855f064a00ec2a0853d0c4122a62728517169a22a24dcc5bd0be1117e18a8a9a83270a8416e418d88c2117c16f82050326063246ac42511a9118e0898bbc86fb0a844f2423b8042008c11d432986fa287c3108329064a064c1bb82df153a118c2f849b58b62281c56949a785121c824cac351094525ee037863092af0c04391494195ba1cfa49fca650de524be4208756922b0a043ab46458112195225dc4bb0ad626c20a3c14701910dce12c80ab1102092a169c0290056015c02c864506e60b4a481c2e111e7019431848f18ed2023c52286de91db09744dd48dd900e1ba2466c2810ddd1d2e50d871d05ba1d2c17048c18b9216542c548b995ba1da2440c589152e228243dcb4d0e5121e60448012908309f4394482f85121c92403c27d0e3d1f1e14087428f3301a431847918b7a242a3a5c20513151c76085811b0c1919ce13e87208bd709f43a7459f840a00ec0cf456589d625ea2b1c0890cf914c608f88b48a53139c260c52110c112de5058a3e87a3096405583d101162a5c417866c8873057433943e38b2a2f4a12ac437046b004411a42298a0a14bc4f485608427008c3e3418d8c420caa09fc5cb122904c628e8049038902a609f813100bd00c60548031031a084c114826113de02a411483d704520984018818d0426234453e85a70afe163c12a8a1d10822c0c5e78bbe84ab0b040558254845300c40c6821307c60b0412b8229118e15e441f4229806206341f18257126a1b2c10986cd04521c744a08aed0d9e2f3c36985c3050e22e2114c031031a0f8c12b89350d9629f42d386d30b1e10245b586ce8427084c4da88f107ae2d742d3418d898208a413083d70b4e16ac2bc84b7031a10e4294418d8a5208a4468818d0f5224fc3d04529845209841eb85ab09aa29f4468818d0aca1e9443d87b28453063401886cf045224d4365852909de28b435c4529926a24ba114c031031a1b3c29486d3045200c40c6825f0d721b3c298859117ad14c62d183cf17ad14a6018818d04be1ae436784c109ce14a42988b630d9514c62d08257156a13141718b268a53139c2c68031105a0f0c1e786cb06022202114c4d50451063626080310b1e13ac3fd88011486098412f83c30d72221c366818d062a123c1bd84e911c60c940fe82fb0d7612bc0b085050a5214c417a8557001e14dc08844c18062084c3fd893509820f4c1eb86cd0d9e1b2c2b18bcf0da5158e01882130ff613041eb86cf07a61b342c68a930d7225e45a144c18062084c3fd85a70b5615fc2be858d09aa13bc2b184c90062084c2d3858d0ad213043da88dd0e1d13062d584d50b3613022b4c7bb0b361cfa2b1c0310ac61b4a2b3c7bb0b321eda2b1c03104521b3a260c2290e75084e130825711e504462e684550bf102a62cf85eb006202a408883e304c6) (ReplayFast.packedGroup 6 0x2f2232cca27100d024e04986590e1a1edc534873f04ba24e43694659812616c432c867f0dfa1c04385886b032e214e2d882a510a628ec59083f490d716c435c825d11e21bda372c5b1140e0a843fc80c505ba176c56a820b021e2c5232cc0931112097437286ab0f261dec3688659040e214a372c09311120974103896903b61b9443548ed803e008c0ce46e592be0a8c15286e515ea09f4316c2070e2e1a0c38d862c90d7137c29e86770d8e21aa049c09311da1c343db8a690e7d23b604985b111da1bdc38588f18542065a476c0931113222445cca6b0e7922261038a690d0e1ccc397895f05460a943168a690e661a1c29e84df10d7081c513846108b60b84403806f0abd1b9651882070cf61b94370895f10a70a8c152862c8127024c386870b15ea1bd44e181db144e09f436b4807840e286c4af82e1054a18c2049c20712d2076c112839b12be0a4c12580ab044a092c03f80928f8f0fd428d8723144e09f4376477d923e0e923a1c201151519ce1ef8b7e8c4f0c641ef8b9f0afa22822a0c3df15ed14ee1ef8b108a230f7c53e8af70f6d0f561ea891a89ef0e8419183a488c317a41cd82d50145101e090861885df20ec4e285ee8367008431340ff93c6214a00ac0150c25028e05380a30d821d8c3b083c701fe2ba43b441238a322b4a07fc0ff01461d8c3b0812308161b7c0d986fb05021d0c155872d15de1d9444a8517169d06ce05380a30d821d843b1812308161b7c1fc85d505022e0c08388848247028c3b180ff014e1d8436083c7080e03743e383c712de0e9c1d0868f0eb21d7430782af06f60c0c23a81230c320bbc31486050366085a20ecb4d0ecd101e36f811911850d4621e842912cd03fe05187610ec6029c360835108161b7c20383c7135a1f1c34787590b7a17c407f846113f10d461e389ad0d1e1d643ae83a10ada17c42f784450a8214ec4ad847502460bba07fc5ef10d617c2051c0a701fe028c365879f0f4a1f8c14d81db05460a943c3876f0d3e263452289010dd210341fe88070a222ed2051c0ff083a028c3d684f705421ce414d81db044a0a4c1a88121141a0b84383806b04b627ac05b43519202105c375840107ea0d4414d81db05460a9450785110ce513de2d885ef05ba0b6c1fa890103a20484087835109ee100450746598b6217bc16e8a1b141a0fd4480810f0c320d4427b84010c3d028e07f841d164604944c381db0fc60a4c150873f044a028c386825b0496026444440a3854a0a8459187970d5e0f1c32c86f10e96028c44446599646049445a8727130e2e22316c5b105c204844808a0715aa2c5220ec0a716b61b3207fc0ff0f3e029c365812508a209fc1408b37134903fe05380ff0efa1b321c4c6110c3a196431680d5083a0e8206ac387071203523bec77d04fe0a243a7829b0a491df639082010efa076c14087f10dd510764ea83e70839222e04c888a8a4b260c16e40ff814e1494092898703b622e413f8281054a0a8409283c707022a0c07f888913b2262c36c80a38c4a102c05148b98fc61492435c44515a5149605385250536076c14086b70c57047c22ec40b08b9149629280a7051209fc35b8b070d7d16b621e84290469149605384638f7a1aea1aac46312c5028e4b780a2869b17cc2b685b90c5507ce1a6899481ff008434f88890ced029e07f80a710d61eec47687af0b5a1dac3a085250e52205c2ed85df0eae16cc2da88b90e1e07cc1aa827d0de6047c07241f394b61e6c3c186b303e514963cd87830d661444292840d07fa200e52d88028a4b14443cd87830d66176c2ef85b50a4a22e438781f915fd07ce0f98afe9173098c4568a1490d7029c3d387af078a21aa0f9c20503e521ae05380ff0f5e1eec57487a690072ecc57f45ad882227ea0f9c1f3142103fe05387af01fe0f742d6876b13fe1c3a07fc0a711da1e9c1eb80ff04c62c442d58aad0f6a13544ba87b881ff1dac3d7870f01fe0a2419986f281ff1c3c3b587af0e5207e449f87290ed61d0407f87bc8f2305dc553443980761f5a07fc2951229029e04280ff11da1ce43b180a704c61eb41eb84388c470864150857710061dc2053c623014d1e3629e8aae814f02141eb8263155a03fc3d58763014e270c3a740a7810a0f5c2c68281014e02523bec20112d1188e311808481ff03fc46580848c470f742d6c263062316b42ca8a550fea2c440818459066e10940ffc31114cd03fe47681ff0e6e03fc042826307ae1d843d284398b622cfc1be41ff81fe22e407f8add07ae02141318b110c460f1415089e501661bc43d9830103fe09f421c462391da25020ffc7970d5e0a8439381ff0fd903fe07f86230ec20a843be876105020a240ed8b3712d11df64f286e88b5b2dc42d6462387ae188c042826301fe2c443b2877d11561b7a3bec08504c62ab43b3828112fa1d0a311c0ff05422794042826301fe0f5c55682631622188c140827f0dde1bb45a686d88c4702cc21c44bb89c6145c1bd877c887310e40ed41ff944607fa21cc5bd04320a843f6826f12ca17c403c83e90c4508a61c2856d06f107fe16d8a5b03fe07bc49680a082270dac1b485f281ff021413188ed0e6e03fc38883d70225056e1318b1082272c444ae873a81ff0214476873702c61cec07f88ab0db5029e1318397014e16a45b883bc81ff23b404280890871)) (q (ReplayFast.packedGroup 6 0x1a4e13f86be854b00c404986cb0b2210b42d184d5054a253c35f82250b92179c252852d0a4e122c11a42a58d9e253c35f828104fe1adc3a586ba8247257c14d86bf0d8e1b0c33b812310d61ada091c4e9054a081c33988fd07ea03fc0914673840e0fd428485190abe23f41bf8ad88cb300c404983cf0d95189e251819f06421582311c0ab0da5185e01880928be71d142de89de8adf0f4c53e42df823e0b7a11dc0eb01de15bc11f41138476044c38e8637138608742de88f110750c1e18385150ef90ca61408328802b007c00a437980620de2189c59506250ac615887748be30d944bd439f8b320e7a188c3cf06210056031801489930f5c26445bb8b2e228a2dcc599178d153e0188b7a8a7713ac30b447f84ba14ea230c0310d2d117e0188692867710b446a431f8b220cea114c3f9074903fe08d82e081c315b407f40b5803e1e62049c093016a13c42308a7701c2024c05a82290f6e29fc39f82a1063d038622f80930b62038457382a104321a5c010854f13821b92070c093016a13c42c7846104b6038222fc229016a024c230847f0da6117c3db447f88c2024c05a822908fe19641318af502c61aea23fcaf5046d117e13186588453024c05a84f108c229dc114434d84c62082114c093069a08a412d84b10632118429e845f05420f4c34b809915320efa22fc73f0e661a1c397845e869b024c114826304b61b4c35e82a116710c7e3de81630e4d08a623080b50b1e024c27880e187a616a205ac31f01c202d43d840e188c2038404984ef14ed02d618f847f0e7617a45cb846101c214f42ea845b0b720f2434b80b5017e0f4c1148623022e0d322dcc31f08c203842c680930d9e133613188c688ff1184070858d07d2024a18fc0e1147a1184049847f099a0f4c53b8b7109de0c7c39e44cd88c2024c2c68a77118e13bc13186d088ff16341f4c25b118d0c7e3f68099024f0ef41c28b5881c303842be857f0af6024c23081270f661a9c3bb878f0b620c7c22f87b107d21cec1e9837c87d313bc12d818904920fa4266445f90a62ce218fc5b10afa024c23086cf07be0c7c3d8867311f50c7e4e187c703b5049e0708093024e0c7c52387b714fe1cfc15085f087d30a4c485431f8a7a2cac18f873f0542117a18fc57d0afe024c12d84610fde135c18f853d0be611043c6831507710c7e149824902da24ca093c57d0af6024c2308127148e1b4c3db86730e7e0a8427786970ee202640b684cd0a6e17cc22088ee824f024c23084b116561abc3bf87970da6270c5a681db0e4e09f4378847f0542189c39f40e18126118418f81db0b7a0a6c09387b30d4e1ddc10d80e1130e043c090826f0bde23e41f489b481c31b3c4e183df04c603843d84127853616f40498a4713861edc53f81270e7d0c7e049831f0f661a9c3bb878f0b7216ec59c87b114fe1b9439d45bb8f1e1ddc35388528b7316c404984610d9e0f7c13180e10f62065c04984610bd22e7c5cb431f81260c7c52385b90b761edc53f873f0be3049c2b68b58824f024c27784610be2110409387ef88b61cd22ddc5b90126118429e8b4d0e4e16ec39f845f8be6086426b846108b6110439a878d08be08fa2ddc45b0e6a0174084827d0de116e6049829305421cfc12d8225049205b40c489330f6d101e0878406863f024c18f8263148e1b4a18fc09308c2291c357877f0f2e1b4c1ef80e10f6e2d34393831f04fa1bc423fc1970ada16e42dd82db05ba082c0fb810b0ffa0c1c20a83a4863f024c23082a1173e1cfa070c4ef0b51024e070831f01261754230839b0fde02cc44f81db130e041c08b847e913f0c7c230809301c223943f7c58d0d720f7c43f88010dee1c2c15089c30fde076a070c31f08c2024c38480e107920c0444f8a7688ff11fc36b48e5850209fc454c6d70dea154e10087f081c30c7c23080930b1a1ae443f86f705421c2438086fd0cfe1fbc0ed830112ba1bd45ea821d0b7a0a8416e811b021609bc30785ef0ff2034406f80e111ca15442a983568fdf09fc3e6c7bd0de91d2e0fc819900461fe44ee8a1b0e9618dc454431f92720c7a23fc43502190ed62968954863f1184049858d076a241418f83df10fe13a453587330d0e1cbc39e853d1386076c14086db04fe1c444a982a50546081c23082e10ab2157c083811b0a3a0dd454e87ef08fd0c7e2308905121e1b4427482070b1a14f44e181db044a0c7c2828558863f172427482070f9a179c2c583f9070a0e841d2831f0abd0ed648a858d10fe081c3fc873b129e076c4ae83b4922b1b3c4a781db12ba09fc35d490f8d7a29a4368490587a6200247dc37d0e75190659681da8c5b09742d34093812618b44de40938c5a1c3404986d312be0a4c14d82a103b61cfc12e82250492092c0c580a50cf918b62d886410c5a23ec1fa85ef0aa20b6a47dc7010dfa19fc42948f184da1b9e0a5817c8c5b19044af85b10bb61004209829b03b60a941518a31040e2bd456a862d05c20484373488985d60bc424d465987a62bda320c5b1138216c404984610c821ae432c83f50d3a150412e86f70bde15443fc465985260a6c15081db0dee0974112824b049202940c586508c83257c049829305360a840ed86590cee1a1c12e822504960924052818b0c811966274865890d72bd4596465988c2116c2cf865880d301a40cf48078826) (ReplayFast.packedGroup 6 0xc460ed85cf05470a4c41f42a187a62c62116cb8115aa201c102c7fd140a27f20c5c83f0e41060e5c0850d0ffa104c28f85de81cf08840d68850815f002433a40a3847a08fc0bd817911bd01fe2de80cb088a213c137405d818602cc02e807f014602bc1e785e90622096c0c1822d03b616f43f18031071e0df439c40af879e1634463825b0e89028e03f818300ba030c16a818b0b36024c0518a7709e213bc3d087a3169a22fc45d407f80ba030c05985e905aa039c05786170e0a0a843838125040a01fc22840af81ce017406180b30bd20b54057820500fe1d7a102c3cf04090a861e7858d14ee10b45338b3116ad02be02e80c3015e1d7a073c0c300ba060c3a580e70e0e049445f8b550dad039e05983d30062024c382838f135e10b418988c901ce2b04048429b8502260a051c5e9014508b614085248307017406180b30bd20a6c15081db03060a8c0c5838f00fe2c5c18c848f07f6230411682f48547030c02e829b03b6060c05985e905aa02bc1e7807f040b099457b8319162d01fe1c783cf0b920894460848f063201fc21685ba832716341ec872b0b4614b429384a50916263a0c1c5c9054217a40c1818b079e0e3c1f1831104b61cec39c82810db60a8409286870e5e0a8c27183cb017e00e455487bf0a0e19220c5c5e905aa00c405180930ade096c39b4183815e17a416a80b30b920f3c1c783e30b1a24d42d18265044a0d3446084c3063102be018809305021c143748117116a09fc38f405d818617a40c1805d031602bc0c981db05362bbc2b4873f01261e941e7838f0c85064e3d68125040a064c39f42058b1e239c10244cd8fc61eb2102c5e90ace024c3d283cf00fd062e0c1858f14de02be02e874b0e1901760c180c3040a0174057818b03b60a6c57787e30ba5062e2c780b315de0f3c1c78b170632123c2e98697148a1b6c0c584cd0b15062e2e88b990315174e1e786970e7102be02e82050306030c37280af03b60e3c3ce838f053626243f182db0e0e07e42c786eb0e42058448083f90a2102be2c780b305aa136c2f4880100ff0e3c3ce82250b1e0c643fa8a55015e01fc1f785d314ce162c24982f28dcb0f3c102405d840a060c02e83d910011336116822b05e901760c1858f040a0f6426684f100ba030c05986e38632150234cc2d5052115061ec8ab4899b08141ec8183018602cc16a84cd03b615041328af70d3115064c4869909d60a6c01883d90b62163c4a786810dae0e3c37285408d33270c4a7870a899b08141ec818305aa030c059869904ca2bdc2668b3911721c2a266c20507b2060c16a80c301661a641328af706320a84266873c8d330f64400858f07b2089418c8699031616ee1c7885b0dc616ea349c4dd09d21c2a266c5b113662952177c59b05dd08160c180c30062024c2668031012624e43824183818608143b8874b0e1a060c3d68aab14a5060e3b8874b0e1a08141ec80c30306076c14d85bd0d261cfc1bcc38f06f1060e1ec86b10b221a4c39f87750de20e3c0c185408eeb0a8445f4771840a0f3c34b8a470e761d2c55587088e9724e406146e59216285a012c025003e0caa25cc36b09711a4e12d88348cb309f43754541885e14461d6808d05e5136e13285a6869b16441e7838f157d0b4e06e8090840b00c404987a50062024c52387a08247081407f411389b625d2061c5e905aa048c0cb811302b6044c1a682d50bd2048c0cb80c305a61444400870a8a230b542f48197100222e2169c0310bd20b540538591032e097450a85110a821a64385895f0bd20b54169829b03b6196457a87248187048c1a685e905aa065c25883190185196604582250316129c0b082f6894f0eb4253858a8317160c2e885d30f2a0eb2089c2d50bd2048c0cb818b02261ecc32c87090ce7098c53e46598226048c1a685e90fc22e5c4af41138316048c1a68113006217a416a80a7063e098c43b87b7169a118e393815d011619f2089c123069a062c01885e905aa029c0cb87e108c61c3437b842d054221dc3e6827f03b616f404780c7130e1b5c23d811308822e6a21cc035087111fe1c7831288c7253c0ed82070ff2139439f82810db609fc3a587108317048c1a6818b148e2bd4391808b02ba197a0c5c123069a291c38484630f62081c0c587f90e75062e12e895f05260a6c0ed822504960924052818b0cbd118e384859105aa17a40cb84b10c5a2e92061c0c312690d3616a85e90246065c01880a70126118c39b847f0cb21e9433984f1069919ce53587048cb300c40498a6b0e0a133657a8b6488ff00c404982d50bd2065c2318737014e1e8452387a50b1a29ac266870488c700c4049876f0f0e1a7c2f482d5014e097443b87a508c61e8423f8541103a1c143d184d5129e14f44af874d15ea19cc46e44638062024c12e85e905aa029c43b8a470f49065e1ef8031014d048e09186b90cb2065c2788031012621cc36542a582c6118a0cbc2a50da6196409186b90062024c36586cf032e1b442778872832f1b9435e82a1169a065c35d85bd0d251d161c78a7716e22aca372c25b14f90a9632c81230d7200c404986cb0b220a9436784f100ba1b92152c659024600c404986cb0b220a94372c6bd0d2f16c4018838f06f90a9635c881916561b42091c65902461b4c1528a6b0d790a964a786bf040e0a943668a651681))))) (q (q (q (ReplayFast.packedGroup 6 0x16342f3817909e212a438383d9075905e61e7882c821f02f454180010b1a170c06e82d50342091c3cf405380a60db205ec0bd065202f409282dd021e1c9c05e871b0e2e1a0c093c98d07021c62087ca83017b000416a80b3024e02f4083810f03b605e43d688670e4105e60008179040a1c7a0bcc00110ce05e43d2410f8002043c3d287270f5a05e62c88178821f000408787370e221ce405c851b09aa13c4430873a821f0004083810f0e3e1c84102c42f0c0d043e2e782050f7a1a8c3c58773021e0a7416b82178a36177c2ec837d06a60712102c2a30f79073e1e68a488317138c430417987b202e457584f10f6e2d343d9412780020b5405980bd024e05e4446872082f302cc05c83d9145d04ee100874316ce1562093c00105aa2cdc17040bd8e0a1c1c13288348173164453d406b872a11541dd400180ba02e4000858d0b1e1eec57d87b48003017405c806b0172017400080bd12be1c3a05ec3e9017201741e9800105aa02cc3a08461013202f43dd856f14ee09942788b71024e1ed205ec00108c2027c05c805d0f061e6c35980bc80d701ac3d740e192be1c2205cc18b01720004070858d099903860c580b902421264000839b01c204ec2c68a7f15ad04ee2be8370824316342c787b281c3113c2be80e108c2044604c88ee81c3163439f40d797520b6205cc0d7022e02e206bc00101ae03843f186ea81c3035c10b85d500020a040ed87e3134e00043f186a30f161dcc10082d9021e04841e480e081af035c10b8111027610c42108949042e113c4028545040904ee02e81bf039e20fc22783d30c0e00b4166807308f1038610d80e104da09bc0d583888223085c02e80d7037e10d40e7883f0c0e00b409d40e18b7e170407040d7842e000416a80b301ae1f8c3758181005a0a8206bc0d7085210f41fc840700020e6c1e4896f0fc6264c3b9878b0e721ffc22f84f507420e1c1d3830105fa0c0c3d487c90a7605e43d540d780ba101c0df800105aa1f8c40f85050502115c29685270ffe04441ca845507ee17f406b829a88af22543d4440780ba06fc16a840688a308e4293822e880f10d4123c281103e20fc227824701f6201414dc1e905a1091e41f844f00a611f41ad836c845b03ec16842178002062c26682170e1a00044af42178d6202cc561418b842e2c8c351878b0ee600040c5421780020b7408383c9121a0fe430342058632073e46383d3048d04ee09d82cc83170b7416d810f00c106064638ac304c902f6062822c8173000416e406b80021f8a030c80717022812000c061000201740c0858d0f75018603083c7024a0174000879b0d6626340e7806a80c3017400080610f5e231c12d8a4e80c3000402e81810f76163402e80010e8201843d7829f053a0f1c092805d0f361acc1c0845080c301740008741052a1d5c14f829d05aa06043dd80b305021bcc08b8887118e0f4c1328aeb09e21ee43da83c9116e02fc28282810de606fc2f3827f07f210c42108729074203945b783870092018c27a8a1080030a4c05e829b040a076c14b829901720b5c0928121022e08c4593805d037e17f42c6883f08aa115c351878b1306101c144862903160f24352878b0d4600043ff84fd00c2179c05d83f912de0e841d38217002e06b43984001868e122c21e80bb103e06cc28280010c26071205cc20503b60a6414b829b052602f405c83c713262764035451f886214cc40f450d886a0a2a05cc3c900ba06fc593883f0bfa1154352878b08ae08c42c680b9017e01843ff850d03160a2429986eb0bce0fe44b780e500c606ca286c78b0b1a0b540de820109160a2a030c4fd0a8e179c02f83f900c225bc0d9448b81ba0d1c21e80151056207a14dc0bd0792017414981bf040a076c14b82950e661a1c41f8501024a01aa102c0bd00ba0a4c0df829b04090ca65418710853720fc14d420587920812121c8230a5a1a2a102c2e100ba0a4c05e81bf0bfa110410287f304020ca2102c293017a01740df888d04fe062a035c0bf04860b84035850c817b02f40c085830af20a4c2458125078e0812245c3110f5908160c080bd040a0a5439f85850acd11265548039089102f624581810a3e02f2245c2930302122c092851f0e7e14942b3c18105260b84103870d111602e2292c3c70915147e0c0829309160f1c14f829d00ba06043cb86af0526122c0928a5705c201ac228450d824a017422845018e9e0a5439c44498dfe1122261c2950e7d078e28081e30a9512961c383a089431bc421987ac891720fc3d644518c3a19744d6844915510fee20580e2840b170c2e787548303017410286b30f361e0c1fd83c900ba08143ab879b0d66122c118890d082e1bcc0c0870f08a221020c0c757044a0a4c12d8181049602b432a448b80ba08143c1879b0d661d0414e829f04590f8e18084a116b108161f18b230f161dcc351820507f70a5c14c822c840b0f8c591820503b61a8c3c5823105260fec3838ba908a21c843f8865888a3146c02e88b51742043c0908a7087f7089412d8181049602b400943e385260a8c2c185790621090e07682428623113c443868d0bfe131418c420586220a5c14c82950d0e1cbc39988171702104c56a820486230c441f1829f053a2c8c3c587730d462b544038b81140a27f450743e396461ce21bec5b50b6608121a6c5cf107d) (q (ReplayFast.packedGroup 6 0x1734368808b0ba21c922e9c27b0ecd174613d8767024a22d423e45cd81161c9404786ef07521edc2dd870b04f614c43b345bb84c60ab2045c27d0dde022c13f87b7082219b447b81610f61022e13e86ef01161b4413b85b58ece16ce518847c8adf0a1c3b3456996461b422b3c21b04e1154e1308a148aa3064446584488a8f1024235452595aa201c5c08afe899b07f44eb44bd8b6e28e439244958a4e13b2245c0cd0fb100be017801a855f0554276407f855e01fa23ec05d022e1ee2224c1170da1107614087b6880f144c271849a87d318840bb81b2879b00c41ca83b910b6115405343a9882224221c8c5bd04de214406580cd12750e261308ac480cf1274283855b090e019c1beca19036d0286120823d01e6028207fc27703b503e656a88fd08321ff450280fe8183030407c4371868a004400782f305ee0eb21a7c523038a0d3c251436d800202cc08b87a703261c3a1a9c3d71756162445043118412067217ec2ab0c85061e12e80ab030d0b964f4819885af0fe448b85f8858b00e453c429189c22bc2146c4e7090612f442e831b093d09ce040876084ab266437d420b841207d43fe41f7824a0b920f7c0ed0169072e10581f70c61071e2ac85610a7e17c20aac15514ea2c6a0ddc42504a9064e555849482ab1134402408d80ba1e9c00086d4810b0f5c0ad408384e607840dd4081811a1bec0aa876501061dac04286c107d60bf44f486df0122071c0e587d301021d8c05c8835095a09940f786c505190216041876b02aa1d942c8808b011e0f7433885a3092605840a984ab06a60a42041c1550eca020c042808b011e19c40b08290810b020c3b485b102aa1d9404686fb00621a3c3ae87590d820fac17e83f512022b5410481f50dbe14642a884050ffa17bc07b85ec810705543b2808d0df6164404286c105fa1b7c04887d301061d8c0c983d9085a2cc2042c5e902aa1d94046859100620f7404282c50956168a0aac08d0b2200c424c816b15820b5c0aa85e90622221c0534155811a1bec2738591011a12640b581cb02ce05540a9836c85af023424c816702a605540b581cb1582164426a82d706db1dac1a9833d0ed10d4e07e8a610752179a16bc0310bd20c44053803105ae0b161ec842d0bce0b142e285c7018e23244b3431181220a2416bca470ed10ab61ee8a7c811b0ab4046815f0eca057438a84ef08390ab6046800d055a02440af87650b220b5a156c26314290236338808d055a1da414881630eca062e289818a855b164446d81a5079e29f20ebc2ad04da075c2f742fd811e0234360867107d605844f442d7811a19c40ae8715169a1de43b342c590ee170c053429b879e299a123c3cd14cd085e0fe8ada83df16341ec842d0e56160c1d641b98232225a07ac0f508c1060614e81ef05b503e607c8ab0824f03143de829f042d045e09380bd015a000438282890dae045c05983cf071e051414d8706824f02b405e81271556049c05982d6824f17a400087870d3e0a243748117024e09fc0ed83d30f3e0b840fb89cf06d9049e53e81a5105902b6093870d0372076c2db80ad07561c22056c127015a091c38381250e1a06e40ed867f0dfa1c040c04247879e073c40083188373049c38685cf03720b1c41f8707024a08c4133867f0e0217a405e827d0dae104416e898d06a603dc18841b9824e02b416a80b3048d049e0568aab022302b40598494815b00043d28111000202cc38281270f3e049405e876f0d3e1e1c05681db03030bf416e40ad84b6173c11282c7058a061c2fe88c5123a17ec05684550a9609f40dc80db0d89049e53f8319132d044600087a500021c1439b876f0d3e1e1c0598111024a049c16e41118e6e0b543cf8997089e00b45c6818108c215f4088436f8a261e821b6c3cb024a02fc46183ff08910d4e0fb820b056d0ca62db83aa862311c42aa85de85fb0a6440b8bcb05c105e620885de817b02f40bc82fd126a096c36b81170dea0e3c2c88a83159a0c4438342fd817a000437485530e3d0b961bd83cb12262a3a0bcc0bd115205e400080b305ae1c7c541879f14ee2dc44cb42d7879e20b45b88b16840b0a4c102429b87960dba102c09908c106861e7879e82f31a6405ec001017a05e40d087050dea10ec0b585c30b1a179c0008705088e149c4df839105360f6405c84a9075906862c685c30002096c5778a6d09aa068438f843b106a179c390850506f6155c29b8acf164d06862c68a930002068441a8a830f522d343d541a18f422d343d14179817a00040bc87270dea0684391851302f21c9c00080bd0dea06840c587228343096c0d0871e82f305e410242a389aa2182102c20505372a0c38342058402000438283d9017210bc26a82e1040a041c2e682e4840b080416d82e10526041c2fd84810a6e0dd42af4179817a05e4577851b0a2e1eca0bcca83017a05e4102825b106a1eb40c587a8840b096c0d0c4f10db905e605e800115de1e840008a7f0f961e8a087c4dd0ac102f600080bd0b86043c38f87110dea10ec14081db052a0684000871f09e202e43f18720821f000405e85c30baa037408787370dee1b240d080010e6e13c405c8201131a1ce2087c0bd021e10ec14081db02f20812123c2651269081621d85c303430f3c23f41798b8616342f384470a4e08bc0bc81250402206a0bcc3910b86) (ReplayFast.packedGroup 6 0xac2a6834d015e022c35684d30b0e1e741a6808b0d5a00b401584d30af6168446386ad00ae116411c408b81160e2c33c408b8d6a055402c805700a2002c0048353079e0f4c33780131456229c04588fe86a7055435a8177005a00a41df8441073d02be02c83390a9a0d3435a8337005a00ac00584d100f20e2c05783530d52163c2d1803d00ae00b4005802900120f0c1e9801308b20dec1e088bd14510e2e02b802d004e00a4409845917850d4e2dc8154869b00b401584d509be1344356430989aa00b401584e109ce1ab452e86a8857300b40148ae084a310842188344847b0dfc2af4239805a00ac014838a83db00b401481ec844b00f449541ed8afa0ef20aac20502aa08940f6415580160024338805d02a908de1e187f482ab07b400580090caa19c4344823704ba096c057868102aa268400941f789d207da0aac05100b2015c00088090016002432a85c307b21cac01e820711d21aa440082390a4e05541a242378016002433882370d1200b4015811706a619e211bc689005200ac18b824e844b0a1c33341ed83da1ac42db8689005a002c00482050cde089433880010cf2017432a8a250d4a113c1ea422580621a24016802b0052095c126824f0b120a4c16083c114421ad2102c02d00520f3c3fa41ed8d12016402b8051005600a447f822511661ad412882b90016002402e8670811709e4331407980f21d9c0f6808b040a16341308a32840b07b410287a300f21122102c7b7040a1d4c03c8767124a0f44377420580f21d9c13c82770dde1c9420b890880f308dc38580790f6208143a9823d12c21cf211bc0790f620c2411b407980f21edc10283290ea50c26102875300f2219c3db420580f21edc16a82050e4a2cd428d805d0f72173c18485fb0a6e0d343498558869b022c3d581ed07be01e413185ab15da135409d4309840a1c94157c2930f79081613e8205052601e437787b703da022c3d5805d07be1ee44af870b04c6154458887a30f62105c1808814840b022c10287aa847b07b404587ab0b1e21fa102c05d069a1ee203cc0790b9207b404587ab00ba1ee41ef858d10fe1cf418c883f089e08141df41558686055203cc75300f206f416a81ed01161eac02e83df0b1a21fc53e87b901fa20b413182af047a13ca157c50d103d08f604587ab0a4e0554228407980ba1ee404587ab0e4a01e42958533055d01e604587ab00ba1ee42e1872b0f461c9410d81ed016600c43c9877b0d5621dc2c6887f04c6207c28f873d0e160fe42108435052a081c27686ef09ea153c11e887505b205bc085811b0e3a18643128639031a06d41d2826d04d6170403c87fd06121f5a1e8c279050612f43a941ed83da1c2c368847d0ece097c04587ab07a220d43d143d187a21edc0f6870b0da211f43b3825f15da1ec41808b590ae2101a0f6c47701161eac18c81ed0f462e4c2a041ed8da200f418c819107a21edc01887930ef61aac1e4869303da12543dc80bf0b62281c5c080ef15aa082c0cf41ed8da211dc1e4803d05aa0f443db808b00621e4c35582570a4a105c37781ed0f7216c444280bb01de026441887530c1e04b4104819e83db022c3d5813d04ae1b4449881ed07d514961e8890d0f6d125604582a10f5511de368808b0f561d9c00087a308ee10bc2da86ee88ef1d9c23b8107111d11de3b3805d0f72022c30387aa87a31b4404587ab07a21d9c000805d0f4605143dc43d181161eac1e887a31726022c3d586e30f450f4604587ab063214943dc82a10a4a1ee404587ab0b1a08444ce83d10582025c2798b1b08ee08e424a881e8a4b022c3d5858d0a4a28dc39e452581161eac36883d10e1600f41e4831907a602fc05d8099077a0e141e487930ef60e8c181827b050e1d4c377811512a1107612f88c687a3022c2c6825f1465025e2e182c10bf9022e04b83f907a21c2c2d9808b0f6e242439282770ece0ccc2b4408b8b66174c29286d10b66022c39e825d0b1a169c1e1809707f2230c08f88cc811716cc1e8870b0b9a1d9c1038a650dde107404587a30b9a1d9c3c9877b0d5601822e6c5b304f616cc04b83f90f6e177c28d82770e4916ce04b83f90ea616cc40b87b68b671494368858d0ea616cc44d87668b670f4438582070b661cf414a85cd14ca1bba2e6c28912a61c922d9c52515121b421e8c3d10f6e1494368856f8b1a2a521e8c09707f20f4404b83f902c623dc3d845258ade149437781190b6a097c441870a8a4b025c2d987b70a4a17343b345b38b662d842b785b304be1f4c38545b3812e1d9c00087a3087616cc377456f8ade1bbc08c809707f2225a2b7c5d10f6e025c21d87a3000215ba2e8cb23126a1e8a292c3f905060f42030ca5b00c214922b4c27d0ddd025e04587a30ba21b4404b80010ece1fdc04587a30ad2174604587a30ba21edc314c4090c430f1448645d18ba21c2c22d80310b1a22641eb82610b461d9c05384d5040e207c53285050dde20bc1038953052625ac59345d181161e8c1e2837b0632098c44c83d70afa16341dc87b70882151a1e8c9090e49022e2c8838f079e022c3a983d10ece17441088b1e8ba3022c3a983d1089323443b343d180ba1ee4224808f0dde047c17082070e1627941e882950e79112636889a1089117364d0847c8117022c39285d10f6e17343688a8307521d9c13c86ee8ba3))) (q (q (ReplayFast.packedGroup 6 0x1b3405e8289050a1d8c08b8983016e06442fe829301ad02de144858d1306037c3d4852f103e0cec05b844906c20ec424740b7807a0ae405b80bf013208da06fc1911752264205ec7af0f5a019c366872101be1d8c05e81f907d5037e2c6839b01be068410840df8d9a268c0458706815b1b3438180a993461c1a033c7af016623441ee88cb0fc21d8c41687070e7213540548721015a099c14086eb105a1354351878b01be0a4c14f829d164e14dc03387a90f220d82033c1f90a2e2e8403381c481bf07e410c86a30f161f9422487a90a2e117c23089f7174225cc28382d902e603ac1be40ad83f21ce410c80310d461e2c0ed85010fca11243d488e90a2e00ec437826f10ea11840e2881b01e2037c31840a985121bac3f088d10ec600c413f850103b606f439c821907ba20b426a88cb0e0e1a8c3b9878b040e191c22487a911d200d401d845f10ea141c40d816f0e3a042c3048619019a18e40da826a814f257c14f829d01f10256289849908ad0026004851081230024054405b8012016a045c0091639021e0048a4c80d70024179406180120be202fc00905ed016600482bc80af002416640518012210a016c00900bd00ae2ca842d048d009e22280ef08dd004e000866f002619f42ca80b300ba1954013843b0121004e2ea80010cde017432a80ad0056004c004805d0caa0004337859101660bdc17c8335067e0d0417a837107f2205c4a68087003900ae004805d0caa0004337859101660bdc17c8335067e0d0417a83c306e20fe440b8ab3010e2532013c009066a0cfc1a080270ce2000408b866f06e20f0c009c3d91126004a013c0b310ad007633083bc8017105c42a4009840a002c004801d005613c432f805100b2015c404802d116e00ac0058009003a06440138675034e19c4278865f0a26145c33e82850c95009e1eb801d04c6002c004802b09e2197c016802700b2015c028823914fa051c33e8acb101100ae0158169003900ae00e819100160024013802b002500b600e819100160024013801306be05a4015c67100c2069c33a401d840a0072014c53715450076028805900ae2024004800b012a19d40aa8261001600243388031004e029c328808b005a00ac01483d7077e01ac220834509ea13b40058009004e004c1bd83c50d2a1a6c00e8aa908d62b1c1aa41558016002404a867507ae07b444c409580160024028805900ae202432880951332197a04ac009001619440aa8231005a13cc01e885d02a9009e1e9800b0012009c0c882510ce2069c04a88cb0ce9094612880278016002401480270542204c3288155046200b418484b100f22c641a944b18016002401480270542204c33a865102aa08c402c805700a200b432f8999162e2022150c00b00120a820efc4b103bd078e25881e280f3241403c452589622612121c24300f1147e575807885df0bbc03c450d918a01e2281c56500f113ce4bb8078827f04fc03c41e589620792277c82900f113b64a580788993132403c431f863e01e2275c81900f1134e4ed807889a329fc03c44cf8d1601e2263c53b00f113165498078897b2bdc03c44958a0601e2247c75b00f111f6471807888ef23d403c445190da01e2224c80100f11076263807887ab152403c43d18a8a01e20c4c18900f10e2e262807886c313ac03c435f89de01e20c7c4b1031d0d36258854a8633133c03c430d891e01e215cc4b1063104d63fd8078811704d41e981350016002404582a18ce2017415c865484a3097c0f688c6811704d4045835b06c212040f682e70b4d04d6045835f06c2016402b8051026a083c404416783fa23a209ac08b0a0a04d444a86a8826b002c0048013026a0f2c045852d15d21ac209ac67907ae19e400580090026059c340825105420984013802902690a8600580090ce20c24045850516250946045835f06c2083e2c8829a82cf016402b805104c6059c40483dd0472051a0b3c2a100160024009808b0a0a018427784f100f222dc354408b80160024045868102ce004c1288671034e19e4131806109de13c403c86a9150e1ac42898147116e19ba0a3c05700a2009c01483dd011e051a030c2630016002433881550d2a1a6c00e8a1514da19bc03086b0834f002c004805d022e19520b4c02b004e097c0d3820f00162bb40b4425181161a0412f8251005a00ac2778a930af6133a128c08b0d02097c57686a909c6002c00489350cde0c04419807882cf022c34082b907a61ad40f6805d083a1a4204ac00b001219bc0138029000219e413180c9026e0252045c00b0012022c338805900ae0144016802902ce000440487f500a2016402b8001079e20220b3c67907ae13a418682510d620d342c8833d02ce1aa21a6c19102aa08c4016800b001219bc4bb8b010d5109460058009011619c402e8655067216342e185e7100210f412884370d52198c00988ab0cdd0c360058009011619c403c84e9040e217c0aa408b811619e4150c3d70473098446880270052002409ac0c9026a0252057c58f1131022e04580ae82cf13ac18688288117059c0aa80b30116064419c823100b200b4005800905420f3c009866f12ee01e42a582390e8e08743f28293164e2e7435842398576173c2fd416781160554016801d001600a400482b900261fd431f866e815f002c0c8816681170ce419b8059005a) (ReplayFast.packedGroup 6 0x2c1e5836906ca151a05cc6c707a602e42c8858f0f0e1e3c1e481d481730dac1b38031017e084439988c7110e135412f80b90e0102fe363875d000201743c380bf0f35051627f878e817f0ae40e740a98f2e163405483c3057202fc36383cb0792002c3c3838f118e05143cd8ab300ba095c3ae40bf81520f0c3cb858d0b461e5c05483c3017e19cc38040bf829a1e5c26a836700620dac2c6887f017d053605483c30f2e16341b583670062002c1e28787126a1f8413187330b461c040bb84d5097d02a63cb80a90f0e053438081d50f1e068436380010e061d720eac36706ca136457941a18f2e02a43c3814d010a1c02053c48309b2029a0a6c58d06ce0d94270814d11362824363414d89c216341b5836700621d7400086c7179a02fe39980b982ee12fa05bc03d09c20caa054c7970b1a0dac1b280a9001610b405b879b0172207c26a85050aad02de1ec805d0eba09ec5c987490e6620ec0bb870104be29f2054c36906ca11ac1fc87970b1a0d9c14d82fb16f1029e1b384b8812b0d7c1b0870f09fe1ed2034c4ff0f75019e15582ee809f02fc05d80eb0365002e0278763001602dc033804f0ec601a42db83ab0f52176404a88d10d99025605487070ec602542748069044a2edc49a409581521c1c274850500d2165c186836109de154c17d86cd007a0fac0cd855502da0c9c18a8318809f019c0548707012a1d3c0538ba905c21a8c3b9878b12be0a6414b85b704360eac01880dd00d20e6c00581bd15aa176c2ec851908360f9c1f284e90aee159c0a681b50c7618f4246804f00de2dcc259855e814f019c04a874f01521c1c3c587730d461bac04bc9cd012e03e204ac0a70e7202a4383805d0f5e02543758a31030e1b32053c78b0ee61a8c054870700ce029c375800b12c217aa034c0a90e0e002c033878b0ee61a8c034874f03aa1d8c0d080a70cb106860ea87630f3e000436681a10f5e01a43a781870e710756034874f04ee002a0d0c0690e9e1e7c0058617034101a603385b70f3e02a43f381d51752019c3cf81ed100e01a20f6c0670f3e100440b406980ce1e7c2db87e703aa02a4383878b0ee61a8c2748ad5043616dc32980e9139a0b84034861083ab002c0de8a350ec502de13b874e8153019c054876304be1c0c3d480b70786169c2d5859106be2b2c3cf40b781521d8c38187a904be02dc3758067126a1e7c0d3c4171121068613b8762816f002c05482830ec502a605480b70d9a019c1318a1509aa13c419e87a88153019c3cf81a1015203c437541a19666019a054c0b70d9a002c0ae8878812b09f4005c00b0e72025405487a90307163c5e640a983061c8204ac721012a1b340c187a909e202a204ac721012a1ea40c1c4e30982019a0aac939022d025600586cd0e722bbc521870712721d8a032c3cf0891002e03387210a36002c36680650f5202543e583f50f3e1ebc2c881550e0e045c1af876302d3097c2d241558a52019a032c6cd015202dc3818762801702cc03387210a3605543c587730d46002c38381fd038607140ea806502d20a7c05388f3116905a62c7876304c2169409a84d510bd019603387210a361ea427288608017019c390851b02aa1e2c3b986a302d2080414f829d00161ea45a6831f0f3e071417080650305002e100806704c602cc28d878b0d4613c45888a1507861e7c0058903038905a63b181690e061ea2077c26301dd05a60338b2b063e1e7c57d806682ab1c843de872100ce1d8c0aa87a90a4205a43e5876304be05543d480670a4208c41af8ac50d9a022c1f1879e82d31c840aa87a900ce1c1c290816910ca0c043cf81fd11a20fac366416982d20e2436641698e0e2c1430d81a110e5055610c858f0e061c1c3f283610b4a09844d186cc828f0c342c540f1882e177a077c3d7097902de02e87af015b064408b409b81ce0e4204bc29902160b72049c5930a4e207a033c0670f3e1eb42c6809700021b3404d87210ade1c1c04987a904fe11445e687390a02191a049c03101261ebc2c6830109ce128c24f85050ae208a440f409b80ce1e7c04b87ad013625743d4409b8f3e00043668451010a1c1c0fc809b04ba1ce40bb8b748137163400088990d99025e3d6876301ae1eb403386cd0f3e026c3d780fd012e1d8c056825f05c617f422a87070f3e16345828a41098e0d8412187fe815b1d8c1428721015a02dc09a40978ec6163439c8bb7012e0b044ce821110220ecc142824f0e4202b405b841c81371d8c3cf809b01ae1b34056c7a90ec616345828a3d0179026e3b18b290f3e026c3b1858d01ae1b3414282870bca1c8437580b7061a02b206bc58d1135026e3b1858d0d461dcc3c5827b03b603bc2f38285050e1414293852d0e421bac3ff83e101e213c438381fd0136035a078c58d04f6076c2f385270a5a1ffc1f082870dd60a14390850501e21b341308a6c81e31a8c3b9878b0e0620e438340ef8ec6163413d81db0b02171c2e287ff050a14b414387210dd602b63b180ad01af226c36640ad8ec61c0c38387730f160f2401e80b713da04d41b08bb7095e254417d80430035019e3d6806700ba1d8c142872101ae234405640d78f52035c383805d0ec6037e12f893481af01743b182850e422344366803d02cd02f612f84c4816f1d8c3818707007a13840fe819e80cf1eb43d780fd00ce)) (q (ReplayFast.packedGroup 6 0x162c04c81a1048a1dac5c2872c813f0f1445383a10d820e142ba82ef077a05dc48840778b26007404085e70ec2013c37d85a100ee0d4436f83d70152025e45386c080ef164c19c8491061d013e12d82630e5a1b0404084f10eb21a3c00e85930ec2179c1fc85a3079202a41d3896f094a0bec25784cf09220fa41a8831b178a1b7a00ec5930baa16042d785c90b8a171c07e81bb0bc201740ed801d02c61c0c27882f70ec21d6438a813914da086c1a382fb04b6098c2d1872d0d820f0c14582ab08c2037404f826d04de0e8c1d381af070e0354211862f07c9007607e805d037600741798760803b03f402e85e10b8616042c9801d012e1bec03b81390b46169417d819704ca1b04118830907d607d4027407781fa01740b0867100ee13a42e481db0b8a171c17b85e10b260d84256814903920d8c1ba83190d8200f41e483eb110a02ec0cd81cd041203ac14b832a829317142e382f700ba17240ed8351027a1b7c4e383190d81025e142801c80d702dc2d3401d801a03f402e85e10b02164c0a4806b095e007404b86fa803b0d8415c84d501fa17240ed85af0b0616142c9828702a205c4130801c82e305c421585a703fa14f454680a882e300f40cd816d02e20be4126415186c20ae436b889b085a007612b85a10039052607e805d0b92076c10d80310b8a171c3e183470b5e164c0a481510df61bd433f86fd050e1b5c216826104ae1ae437b83c9055627cc24589d304da06ac0d7842106d20454326442d80ba1bec2d3889b0d7205964e380a882a3054407e805d0b92076c2c2859302ca1c54143824c8857226c35d424d8db2017438a889b0d7600f41e487d3017602642158257049910ae3888a2b06bb02a422441658b8a171c3e180970bc206ec07e828702a205242e481db0b5e16142c085930baa0be415e836104c204e41ae816485f3086c01889a91456226c17c43918152084217cc4e1043607f41f588ed033e1adc35e803b006a095c12482930721025e07e805d0b92076c2e1859313d20fac360819705f21122015c02b012d026e015809a842700ac10941cb8056072a105c02b04150e46015839083df00ac0f740f9805603e2211c02b0cad049e0158126884300ac3e440a38056028a20fc02b087102d601580b4883700ac40141b3805606ca00ac02b00291006015871c87eb00ac31843e9805614e21f2c02b12c50ace01582b287bf00ac55043db80561f5a1ecc02b0c250f4e01584b6856b00ac15a43ab8056251a096c02b02590e2601589f486fb00ac3fe436b8056180a1b4c02b14010cc6015833086cf00ac30543658056187a1aac02b0ca50d4e0158610868b00ac30e43418056186219fc02b0f090cee015860c866b00ac46f42b780560ada173c02b0fb50596173810c801b00340b2402f860600ba192c2e704710c662e1819705f10c2618486c10dbe0a244b64309850e0a1435b89a30db10be651582ef8c5a169c130872c809f00ac1e4803d13da288c02741bb85de03f402e81bb01010bde02e896685df17142e387950b0213c42f08138837717142e3879505de17142e387950b2613c40dd82f7137e10dc14d42f785ee17142e387950b261f4c300829a85ef164c05c80a716610bce17989ab0e090bce0dd86cb0b26226a0ddc5c70b8a164c3ca88d103760a6a177c5c70b8a160409c852d0a5e1f0a166c6bb00021c52121c1a1016e0ee20f8c53f03e2157a039c00b00e6090a162c0a90b4d0af61b085a4854306842fc40a38b3a028a14bc36707d1075e2de81d6847703b411d426b89d22dca133c3cb0589094622d843e848f116c22c400b88f6002a121c479001508e6240800a8283050400541338266002a11bc44b00150896211800a840b108400541ed883e002a0a1c14300150756229800a839f113400541a1889e002a0b4c42b00150516219800a827b10c40054137885e002a092c1370015044621a800a817f0f6c00540b9885a002a05bc3df0015029e1ec800a80f304f4005402b814e02dc38080b90d8e00ac3c389990f1e01e40058367128900ae05c86c7016e1c0401e80a706ce0d942c883cf0b46112426a878f128a0c9c00582fb00560a6c3cb83f9161502e6053836706ca02e405f879714da13541b08a7d0f1e1f7c1e18af30f0d02fe05c80b70e02029c09284bd028902e605380b90f2e049405f84490f1d02fe05b84ff0e0102e6130875d04ba1ccc05b8701014e0dac27480b9017e1e1c0b480b70e02081c02e879b0b860dac1b2872b0a0a156a05fc05d0f36029c224878f0b1a168c2e1821906ce0d940188301064a0f14005883f089e0a4c402823f07162a6a05cc36706ca0f0c1ee878708a22bcc3c740b7814e0d7c05b879714da098c363819104be1d7402e81170f3502de0c885d5016e098c12f825b0d8e1d7402e81110f3502de053835f15da1e3c2d584c50b221e1c42580a987a6002a053c0b7014e1c0413180b915da1e3a053c0a70eba138410389dc814f02dc054803104c223443c380bf0b4e163c053878e817f0da41b283c307be02fa0b4caa3001504961b4836507860f741ef8787017f151c00540b98062029a05bc6c70172002c05b875d024a0da41b283cb08e502de05c800b0d8e02a41b38365017e1c041e580b6817f05a405f814d0f0d05a61b5836509aa13c43c785130aad05362c88168817f) (ReplayFast.packedGroup 6 0xdae1b5813d09410dae4f881111291087610e82ab10a10da612f8b1081ff03fc04d436383fa09da14bc233052e1db419a427784ee026a03dc07b07190b4604d82ab01fd078629583d1092a17e40f081d505a10d6628b827f84fe026a141c2830135062e376818b0de21bb42c680bd06a30a145a6809a867f145c1874323815229f2188c591014e169a166c38f05990c3e142809a861321ec3da42fd814e1fa217bc44315210b3605382fc8483080c2fa40678b7a019a0bdc7c102f60a742b9422b8c6e0cea0acc4930456162a06cc01d01b1051e2c98111103d044e0538a6681b3164c0a3409f86c211f204dc09b0e46138c06c833d0e4d026e089871501361c0c37a409b813e0364393809b04820564591871e8483036439384ff0e4507de19f80ba82b3019415c81130e2a24d41e7838f04ae0ef4388809914c5055e49a83cf071e095c5594113813e055c49c86f481b3027c06c871502ae1bd402e80fd0e52026c4f481f681b30c4404f809b01b21f4c37a40d981b21c8c04d825f126a22ac38f40d98e061bd414386d901361f4c04f409b8152036408987270b1a09040ac86f50892026a06cc0d902261c9c2c6824102b21bd404f82cd0b0600742e285c70e46255409e89990e3e029c1d685a706b20c92166c1130e4e163412081590dea027c126871f015211244cd42418152036408987270b1a0844388859d013e168c2d3825f0dea05dc10c82cd0e46007415c82f70e3e0f241208099077e0ef411b8385104a149c1da42f7803a09342968308859b036412f86f509320bda089c1130152169c08980a90b560b3437a84f10e46144c1af8591116e1c7a166c1130152027c166872313321f7438f42cd81522b8c089c0a90226135406c82570e220864018825f0dea0b341b082b902ee090404c83bf088206841cf8728859b0cf4391411381b2097c37a809f059a11242d181130e450b3606c825f0dea0ae4166858f0b45044e2c8811285ef0ae4166c72301b2027c166893502250b36391809f0166095c58b811284b3164405385a2837f16440d1c0a70421044e4cc871e81b303640898715013e055c37a84ff0e4d044e06c84990e2a017404f80b3059a1c7c0ab86f501fa026c12640d98e2a017404f80b3059a1c7c39480a70e46112415c80d8813f0bdc2c683510d76096438f83630e2a06fc08981a30dea027c2f3830f0d760c8c38881a30dea0d8c38a83510e520bdc2c682810e2610f421489551426020a04fc6bb07ae0d8c17b81a30dea026c22885270a5a027c4aa43638d76035c17b435185ee1aec02e80d70e290c8e17b858d179a1aea188c2870db1044e35d82f70b1a096438f81a30dea0c4439481bf06461c8c089809b0bce020c102813d12a90c8e12c871f0d760bdc394858d01221c440df81a30dea1144323831985260202188c6bb016e0bdc02e8a810e290be624c8a5085ef1aec0d186f505ee1c8c17c83610622098412e87150f221c42188c2f70e46163c44c86ba85f30bdc391858f17461aea17bc7270d76068c27f86f484b31aec12c87e10e220f742c881a30dea0bdc39388d10e2a017407e82f90622026c394881f13a210dc4aa879101050c4602e87290b22111c184881f08760c3e19986d88613149c25489550607109442c42f984b2068c37a824d0956026a17bc6bb05ee234438a42f78d761f8438883dd03461bd427f872305e71e44224425987ba21ca0d1c2631196021438f872303460d7c53685ab0e4e212c05b41a3810a1c8c4658a3d0e3d056626280bd04c61c5435d815780ba02b4394409b8bca178c391850509ce128c17d895705361c7a041c5e50b8a04fc1e884950bf2020c0ac847702ae0edc27640338086010410e809a80370c0c019801a83131f140ed41858a7a17da0a0c81703b5041606880cb06f903261eb8259168d00fe0d180ab04b202dc4408869030a062401f802d020a0ae448d403f807e050406441a387ae0dca048c0b70c59016612c80ab101e016404883d70191016612c81a3007e0164127422d8f661d44433872281b3029c1c780d882670504099802c80af0e4c02f4051816e02042fc80730016015c02881e9045903ee07d802c85cb0d9c4a142a18f7603f424c8299814e02e423f4297806e0c42145c0b7162109362ca80b90bcd09160d081cd81520ee20e4c5c3054106ee0de828a82e306841df4165840a04f43424151827a179a066c0cd01a210820a4c51703fa189a09cc29914b103660d083b881ab0864018824081a702a42d14081834217f2031c0b70b55005e437821b033e070c0e284a3069e005c0d5801500c60a641b580d304dd01de2c7858a809f09cc03b804f0a5a149c4b380d501021b0206ac45107ae027e15c83cc8103013c29787150b26268c37d84f102ca168a03bc39b009e14b429389670a5e141400e85930dbe0d4414081db00ee1bec278825b0e5a0e542d1808108c2117c04c816d013e0f041fb82b901b2134a04fc0a908aa0ec43b588470a05020614982ab12b21daa03bc9e900ee1cb412e83eb0d8101de0c8823104ca114426f817705c9013e02786fb00ee112426f80810dbe0a244f4819902ee1cb40cf825d007a1b02040c08100ee112400e85930bce0fe43b0804f0df600c415c82bf013e04f44b3849101aa0e941d083c906461b0442e82ee81ab0e142ba83bd0772)))) (q (q (q (ReplayFast.packedGroup 6 0x4d61db808280f301e4041412f89d2241a089c5bf0d4102be14f837c8107020c05789350dd102be04180af0de2062c36b858d025e1b7c18781fd07d6044a097c0af0de2020c2c680010227226435b40af8baa02bc09c86ec815f020c057858f0106044c162412d83ea04b2089c11308521ba415c83cf025d044e09a80838226098436f818b0dae081c12e86db010604fc0b386ed09ca07dc1ac890683ef132c0ed41678226098436f818b0dae097404d86da827f044c13086df04ba1b6c0c586d702721bb404dc79108a1020e08982610dbe097436d818b0dae02dc041813905e61bb2041c11304c21b7c02e86f304ba1b6c0c586d70baa16342e181670bce08141b580830f2204fa041c18b0dae044c13086df04ba1b6c02e86f30b1a170c0b385e7040a17541b5808304fe1e4404d40838f22020a0f6c1e90265059e08982610dbe017437985c30bca0142089c6b70226095c36f818b12721b5a09cc18b0dae13fc378411383161b5c35b8139076a1ba412286ed0db60a2c370826502260f2c1bd803d09ca0cb40cd88e9060a08240fb41138316086401886d7007a164437684e50dc2059c378851311d2128c104830502260e240b481ed052604fc4a443b583161b5c12286ed13321ada122c13905161adc22480650dd20d7412280010dbe062c36b83b107fa0ed43788363973a076a122c18b09e504e614586db031609941b181db05c604e415c85fd14aa160c2e186e9048a2e74378413983161b5c15c840d0342055c3748b9d03fa04e2206c6db03161b5c0bb82910d6d0d8e0c586d709be0d8c42f428b8d6e062c36b86f300ba1b7c12b86db14821bcc02e86df04ae1adc14586e903161b5c4cc86ed09e60c544a2835c87fb268c187428b8de6017436f82570db61adc0c586d709d200f414586ed07fa1bc40b3c6ed03161b5c0b3830e87fb062c36b85910dc219ec28983fd124e0fe4251811385f6044a1fec2190562144c01e837b0796249c1fe840d0c9e24a2145c18b0dae0d842798bb104b1062e0c5826304be1adc36f80ad00ba1bca0c5c42b03161b7c216828b0dda12ec0c586df00ba1bcc05686b702ba125a216c28b0dda062c36f842b00ba1bcc05686b70dd2212c54386f08857062c36f805d0de602b435b81e5816e169c2d5857d03c9062e145818a88532c8c35b428b89e20e3438186df00ba1bcc05686b704c60a2c50a8a6d0dd21bc4213c4091211108e3ab82790de50f8e29083e284e302a42d54139861e1bc203dc5b7043600c409c89cd154a205c3e2833b06a610341fe8355091213e42bb807b04e1108636980010f490e7e0638238869b04842d180b7002703ec36940118022004a0f0c1e10f410d1621086b68027003c009867483c30e7c3b241bd8622169c05b808c8137078404d4083837a020a184c1bd061108b60de822c862f06f459b400d837a003202ac1bd00a90b7e0de89e8859f14ac04d4299837a14d210ac1bd04290a3e299809a82d706f40b54289837a0a3a142c52f013507ee01b81fa846f07a41a641e78342002a0f2cb71048903d607b80f482bb057404d410d852a20f2014c7a1011e1bb200bc0fb0052163400b8257133a0dec14c82bd0d9e135435c8285046e026a00bc6c101f600a414c86b903ca0ccc35c820700ba163436186b705021afc0f38505021a16b4293852b0d9e026c2728016821b17540868289020e22d404d41e781fa1b542f38289010616b20f2c02905321ae407d84e90666079403286ce83cb081c36186b705020a2435f809b0a2e005a014c1e504ae1b0402e86d505321ae407d81e700522c9a0f3c2570d820a6418b86b883cb0a6435c858d01f6169c16786cf003a079436082070846079c593829305be1adc14489530135079e07d829900521ae20c7c1e7031d0be64898b2683cb1ae407d8285013607f435c81e5153e1b52167c58d0b4a0be414cc25b0b1a131457686cf06a21b0414c829301f612ec4f3809a853303ec12d82990daa16342628aed0d9e0d44360837b14fa0f0c16784410976026c1448b3b08e50a6612d858d00ba1b0453e8703017a1b3c1e786cb067e22da11bc5170f0104a61bd83450c920df43198aa911a604a20b1c38d0d71051e11b800a81f7163421486c100ba1b5407e8147013602a40b185e70a5614cc11a81cf0bfa17e4005807303d203ea0b1c58d0152168c26a81630d9e0fe405c8a730d95058e05484290d8201740a3809b01fa1b540b18a7d0892099415c81a1084e02020a3c4290d82017407e86d50b1a051c36580b9014e09342d18299088e024c254830304690a6621486c100ba03f40a382990d95051e0de84290d82017407e86d50b1a02a40d0808101a617e40a3895d0d9d051e0f484290d82017436a8a7d089213c42928265028e1f3a214c0a914fa0a1404d858d04221af412f86b90852112427486cf0a2e257425186cb05f602e4533442982ee137c5bb439d873a15da211c05d0da9108621086b90d822994100838c88430ccc360412f825e1fd2152c4f104e60a54536826305490fde3d984f10e190f5e1008a8314ca1ada0e8c56103a2155a028c1a100a10f3602e8764876f0a2404d416182c2026a1dac5cf057617f21d6c04f14d90e8e008800f05e909f613e809a873f0004367439583fa2a321c9c177050a2ddc04d438d82c6026a1b9c1170d71) (ReplayFast.packedGroup 6 0xedc041820d0a0a179c1fc8221016e01ac03b882d04c629441e8422186f6047c199870504c629f41e18474841b14dc5a281e58a6e017401a80b700d620b4131870514a2081c1ea83d1026601dc3f58238838f072c29b805d006a055436587a10baa13fc3828263038e07920e5c7a1041a07240e587a4839301740e48034841b0554365820d0f4a00fc1db808306662a54382420d8f42072e1b78860838f1e8427187a506de2d120aac05d02aa00d2067c0cf00f906d61a4834b094506ce28d88d115721e820d3c56d0aea03941368041035a06ac19a4195890e06b41108a03029e06540e141a586760df430481af044625c20b2c21b0062297c0eb81b282b706bc037406d849a14b4293806c825710843b441278d720d7436586cf09ca04fa086c27d024d0346136826f036a0344086410f834200d2082c11513f101de05c816480df09b413781ab020901b605c80bf0b2a0dc2030c6fb00021c12026c6d304021b0c16d82e101da146c02e8ad50bbe201c5c080f106ce0cc420486330cd204ac026806d00de043c2a1405f80be018403b80b70cbe144c27f865104c616ac45b835e829b067c38641398b1a017405b85a70b460bbc28f826109aa166c10c86fb0eb20c044ae827f03b616f415583b70106127c43a821d04de22542838487036a034428a810d866218f2077c03101ea08ec55440d7860213543bf8031093e15c42438485074a105420184c906621cfc31e821d10ea06d204dc1250105015e5978082807f16342c887a4806b00fc26e8034807f00d401f84e30f6900fe01f87a7021a071c07786d4807f043404d87bb006a135401f87830d66138c26e87b5063e1b541c680d7029a1daa004c0570011043601a84e90e1d026e01a84d50b1a034c01a84d514da13a4387825f0ed6138c3da838d04c62a0c36a4095887614c404140698b4612a41814035806a1e9c1e780350f4e164401f823100d2025416a809b0322136a04dc0690daa0db404ac0350f4e01a43b586d50b2200fc11885a70b46097c387809b0f76043404a409b87fa1daa034c0350f4e01a40ad870f048a026c01a87a706662362034c09b006a1e9c0d2870f11b20ccc3da813900d1069601a88ce824f031404140d78402049a04dc0350f4e029c2c883110b46026c0d2870e813700d43d38591014e168c04d803f01ae23443b587910129035e01a87a70136035c053803f0462043615c8ab481af029c2c884490f6a144c43883f915fa0bec533409b8f760c4404d876b11a2097c18786d513461c3a04dc591014e168c01f809b09e211243c8870e81370a843da4035834e1b5406b80b7021a1eec2c685a704c2098c3b5870f013600d43da409b816e16342d382630e1e09843b5809b007d00d6103803f0f061acc180849f109a121c242819f112a257401a851506b20edc3ab8083019a2112086c1a70daa035c05b810d0ed609842d3858f15be1ed20cbc2830105043606b81a7007e1e0c359810d018b031407c810b053e0b72086c083007e04340cb829f01d61182086c2d5007e0b8416e8201021a24ba0cbc03f018a020c16a86b3039617c416d8561021a146c49740d78c52069c36a87bb01ae1dac0cb858d0b4e098c387820714ca020c1db870f007e25743c884510f69069e000876b034e020c1068b230fa908360d3808300021dac3ea80010ed6083438187b50a260f241808920841b069c04180010ed61c3c106870f007e0d740bb8b770505069e000876b034e1ed40e3870f04ca09e620b8b0e84cb0ff43dd41c780021c0c3b541a78792069a0dec513027d069e00081a70f762664387876b0b1a0cfc45b80bc828f08140a34149853e071a046c27d010500fe0a4870f0e8200fc06486d4807f00fc3b5814906d900fe04687bb007e0524387874100b21b541e5837b037a2adc04141bd850602343dd803f10ce0ea4211418b84f2020a046c1490e1e1d0412d858d0b4e023436a8059032d023605981bd04ca02340c541bd837a1ed43a081490e1e163412d8b4d098909960a4870f15561d020dec1490e1e1d0412d81bc848b023c04141bd89e229b201fc149007e1c3c577874081130224041403f807e0524387874104b616340de8309098907e62c6809083ef0a0404141bd807e0524387874104b616340de818a83bb04dc041403f83ba1b540a4870f007e1d020fac4d710c107760a4870f0e82096c3dd80b303ba1dac0468591014e13ac2d48b11115a1ed424180a70b2216a426a849b0bbe0bec1fc829a83bb0524387874104b61c0c18887b50f4e2b2c268418b861e1daa0b3c287010505260b3814912721b520a4c149031607743da808302c219120eec149031601a604183b700d1062e0a481670e8213a404181f912a60a4c0cc816d04ba0924113864482cf0524041876b050621f43dd851b0ed61f14597412f83fa146c09741498e8205243dd858d02ce1dac18789a31139059e10382d50f7616343f886d5032e18b20a4c74100621e0c35984ff0f6a163c0a48411082e1e9c053818b040e13a4015812312be0b8451880ed0daa0adc12e8166831708443b5414989d21d0427f87b500621e0c35985df02920b54103802b0246257c1708a3101da1b5415b825d032e059e0ec81dd097a06742af831d097d052628d876b028309dc0a0413f882e21c209cc7b509ca0522098c1fd0261)) (q (ReplayFast.packedGroup 6 0x6860b0876509c60c0436083c9034206ee28b8920834305843b281a1036f212c0c38768834302a42d3819d82c21d94180819d090616342038768833b05843b2835f14da1da44258270830f22ac09a41858152060608782c50afa16ac5b883b882f7092c1d9814a82c313c41d68769101a163c0b086c100ca2ae43b4416189e20eb42c7816101a505c601a82370295058e08781cc82c32c8c3b440dd81ba06ea088c0dd04a1036e06e80da810704440414145828a020a0afc225010505662f48246806b17e401a414b8bfa00d20a4c5fb006904de2ff8034825f075401a412987a200d2092c2c90069047e1658034822f0b0c01a410d88aa00d207cc3d5006903a615d803481cb0b0401a40e3858e00d2061c5cb006902d62e780348143166c166409f8b32061204ac597094d0016205800481270c3c036408f83a61b9a036c0770ec101a62f3827f027a08ba032c26300d5014618880a70649013610c8031052a16dc40b88450f8a08fc1f3851907a500ae20b881505d60312004c009005601b4041811f009a13c41318a1508ba01da026c04d00da020c032802b00da020c08f8051111e1c32032c06900c9021637e80c480d300ac034806d82aa030c01a800900da061c004808f00da0144015827d010301dc0408003843200c443180028103109c39f406d80da076c433805100120204386815f0ac50206028806d03b6013439f829512a501b60ed800900a201b404081830e7d02060ed808100562e7403b4081811e0022036c02b001225840368b9d011e01da036c05101c501360c18008805701340158155018600d42e78155018600d418c895e809b163c00480b70b461354224806b04c60244028849907ee1bf433f86f7009a146c100815505c203140a487bc809b00242c7806b04c6024437b80b70b46126402883f70cfe1bf4086802b8b1e002405b85a3089201ac131809100a21264026808f010600ac1fb80658dfa19fc06286f68057163c004809103b602dc224802b14261cba015c58f001202dc048806b04c60144224804d011e020c0ed87910e7e1a1c015404d83b601dc026873f14261c32026c1db016e055406185b70fce020c0928035102e0fe40f3400980ca0d740aa80c3006a01341b986c300a21b4c33b806d03b600ac041821b0b6e28e403284e9040e00c4004807701d2273417080b50be206742af84b509660c9c1ce832a8013163c053813702c20022036c155018600d4032804d06e613a402886d306ba055410380c3006a1b0c33b80810d7a05ec0bb864705c2067414f80f903dd01360aa806500a2163c27885a3014e01dc026838c80cb055402886d300da019403dc86703b50196032807702aa0b540618035068a163c2e78b53071e0562036c15505aa0d1413e806d03b6055403280510da616dc2ed837b09d2081c36186770b1e0b8403d8465013d01b60aa816280cb055402886d305aa01341a28b9d0c8101460aa806500a219dc07d80170d7a000c13f83b703b62f04041405180ca01dc028862b02aa030c01a845100a20dec26e8083076e080415782f880a30554061803508a2021402882b9006207e405b86f7043206840b88b8d0fa101460368155018600d4032845100ee170c10384e105720554061803505aa067c028824307f20e1427b406d80ca114403b858f00d20edc10084e102aa030c01a85c306f60f142b08a8d0a0a14dc16b85e680d30ccc041406582aa030c01a85c30b1e01b403283b7050a028404185e708a20fe408f809480cb0554061803500da0e6c2c782d500ca024c4e8806907ba1ae400b86bd054a1afc14083d681270554061803501ca111c2c78093046a0f741b840e582aa030c01a806d040210ec5328082812b0f7415c837b157a11c2032c155018600d404a83dd08921f84032806d088e0e6c2ea879113020ccc3648092812b01940aa80c3006a01b42238011012a024a032c1550186163c4e8806907ba005c35e879100c901b62e1858f01f60934053806900d9038e1c6870c81ab073c01a40a182aa03ec00b83b704fe1af40418bc10d7d01fe07180e500860332023c0dd0511006620583c5134607f4018821b139201fc0eb83ab023a04c42858128800b046407240038f7a0a5403b80d50702000c14e829f0702080453282e106a60d040978639106e00140238019074e0e942348387022e106a002c3410c7220dc0c083d9065e06da001c29d053e0cec3128219040229940188001000600140c0814b014106060e181c10a3a0f62097c3e508ce045e285855d09f6070a06ac7bd052a076c1008a6501060a04213877e8043008401180d50d0d02b628d80c505c206042f8855c80ef01dc0aa86ca8103173c163808080ef02b403b80850e0a11442c780910f221cda056c077015a045c382812f0d960ccc041827d03b625840c18736825f045c4d08704822f02b41c68076815b017401a8077022e02b4382411785aa017408b80350f4a0c5c03b89a112a61b2c1498451164e137c29b897e822f045c0978704822f017401a8077015b02b404286ca80ef01dc08b8b4d0f41045e03b805d006a071c36589a3022d071e3d081c70396138c2c680770a2e07940e441cb80ee12ec3d041c780ee1e8402e80350f4a13fc38280ad06be1b2c13184bb00c501de3d084e302aa1b2c02e80350396071c3d2803f0b86) (ReplayFast.packedGroup 6 0x1b3c56a88fd0eee10641b2866506aa1c24353803109d209e43d0825914a209dc3a8887513e6150c105823d06a500be00180050f66234413b87a1124a1d42014c7090eca00a40aa86cf000a1ecc001825d016e02443f085ab0afe15e43d0841712be205c14987510292052c1258249025e035405280db083900a63b28003000a1ecc3bb86a7018a1cea001c055009a000c3d080290ec9000e0178003000a109c3d94003800600ec03b807901ca094c174805b025e052c09b85850186077c286406f8192078201dc077005e1c240fe803b00dd01de3b281550d9e00bc00180050f6602dc12e80910b5615e443384d50ea204ec29b80e280bf001457a87b28007000c02ac3cd009b062c3a880050f66219c0174003800a1ecc01780030d9e013459187a103260154367404d8d9e00bc026805502aa1d9412f831080ab268c384404d8d9e00143d9802f0f4205543b280790a360f2442a83f90152040a001c24501661cec017804d000600143d987770d4e146c10087bd0bb20a4c14f85af029214dc056400380061cea026c005005e1d940c5822c807700bc130806300d615f40b5803596e2058a017c03502aa1b3c1228035005e00143d980770812023440b8750806b065c3b2402f811a1d440cb876502aa0174367824502aa1b3c05b80050f661ddc03b8035009a1cec316825d0afe15e42d58249029210740178a50806b055436780b7000a1ecc3bb8293009a1cec316857f0af20384017c08902ba017a014c39b02aa00a43674005800a1d942ea812102aa1b3c0178bcd0e7500be0028765006a080401781f709961d42017c0050eca00bc01a820114c900be0028765006a08042ea81550d9e1a9c0908065069a07e438484d50e7600bc3a88295127a11840cf881b007603ac06e83f4805f1754002876500ba055436781f90e7604841a684d5006a019402a8709016e080407e879116ee05b40d0802f0bce141414c81c306b606a411c8133024a03e40f5404186b60e7a01ac135000a1d940aa86cf006a01043d088cb06661c22020c0050c561d9201ac5d5000a1d9402e812101fa05543678065012202dc384873b040e09fc3a88a131036041c0d0802f0bce002c14780d5036100be102813d0361009e06a80c700150016017825f000a006649a87a0800b0104187802f0baa048412f84c50032059c13d85e10ea2001439d8027042204e40db80350a490016205800480830104017409981d20522017c709061e07f4017806f87d61b3a017c5d50242226a00cc0190b8a0d0c19c85d50242179c0b3802f11a20984088806a805f00642e285d50242179c0b3830f06860ce4367802f0222268c384804184be0c8a017c6cf005e0c3a00cc0190f420c3c46886cf005f268c06f870880331754090802f003209ec3a8873b02ce095c191802788161cec10883c30b7a00c44b7889b023a009c0b286ce803300bc39d80190362059c07e81390bce11041fc813d04220f0c44d86cf02320dec23640358766203a017c0190362059c13d8751005e03f42f3830f07f204f4002c21b0eee1a9c44d86cf078e046452f8005114a0fec02180410ae2069c119818304d2053a017c30f04f61d4415585bd02ce086c1a387770d4e2144137803301ce06bc066802f00dd00662ea81670376006439d8035061e09ec3a880990f42048415587770d4e226c3678033000902662e389ca806b006439d85c70baa04842f383f107de05c40a5803505260b8c2308a6d01320e2c1e040198b8e00640868138803306ec2e38167061e09ec3a8858d0bce10943d0899d09aa00644e386ce80330b543bb86a700b2006438441bb8b8e175410281210bcd06de072814881b7078c06d404986ee01220c1c2a705cd05de087814a82eb130c3aa410182920ba407c82148023030c0d0400f801e0e8c08783b9078202dc09b8101002203940584161821e0bf20acc0e9029503fe2ee80fe802300444b3413981ca052a024c523081e012417f8356825b0e3c053810f0775040e087800a81b7036c13a40e381c6052205dc25d0559025e1de810302b1013e13981390eca163c05d804f058a04b439681390eca058437d809705be0fac0c186c0812f04b439680bb02721d940b086fb026a060c04b412d817604e43b2804f02c21bec0db84df0b1e05dc5bb81351132025a07bc537029102ee0b086fb036e1d64347876901761cb410c80f7025a0dec1e2840902ee175c15885190a1211ac1358648825b02ec39681610df606dc347876902ee03dc1bd8a630c8e03cc204826b158e205c15a40f78ed202ec39681b702c21bec15c803114c6026405483bf08822b4408740bb82721d942c7812d01221b041e481610df600f43b481b705721d6434780bb013202a41df80f7021d04b6314876881ef0f2451385b10a7a00c45c0890d082617b42f7888501ee05d4104812c82eb137c1488ad50abe05d41bf837c836f06dc36081390eca0d841d6876916460d720dbc13908a21d9209cc1610df604e41e2865a827304e457d8768834304a40cec10f006904e60ce86c102c21bec272858d01221cb4146813901fa0c0424f8571112a209c1d2419d84aa05860b087650602138c0ce82630d820f240d0858d0ed2144c49041a182c21d9418084e3033a098c36083c90376068405488330a3d06860b081b70ec906760d0819d1131))) (q (q (ReplayFast.packedGroup 6 0x1bf4001851701fa095c4558705079e2c5c1c7802d12320c4c2d180490a0e121c1fc838b00fe02640ed403b8022005c0008003007623444558704807700d401d400f843621bc007845e806f000c4558000806b2d340014029882221c200bc1670023013c00880010976000a008c04f006a00440008003005200dc0aa803d002e1af201ec5bb115601b2014c04f000200d401480368077098c0024037826a00d60278155004e1b4c00884630006000403684e3078a22ba013c00309c60cf40014011804e1bec0aa80270df6000400184bb004e1bec0008011026a1ae4001818700da02ec37b802984fe2f040ed402782d60044027813506660002008c01102aa013a008c02700021c3434e8179004e004412286b8804f013c008805300021b4c1998244802301b401380110001009e013804f000613fc095825d09ca081c0cc895f02da0a4c311824e804f00040368011000201b4027895f004e0044103808114ca0232013c1db173a05d2008c70d0d3a2ae2002c35f14d9000600083230009000600280fd02ee0b8c00040058002016c002400f84da09bc0d5808f019608aa005c51710de09b4098815a800b009c00088d100521c3400989a3004e00040df80290e7e00c4001870d000a2344009827703b627cc01a851504b21354283877f0d5e029c52883eb041605841c7800b07c20e2c0b48011001d00d612c84d511a2004c0df873f0a0e08643bf86af00621e242518a030ad615c413b81db007a0bfc1f5830513e621d40cd8209019a034414b807d07b500a601480268017043c09680c1001500a6001825909aa144c43884a307f20bec10740278052001401380030a4200d44d18705005a04fa01ac0030a42000401a87050d7204fc13084d500c500d60018521000224dc093814304c202dc031806b09aa15e41c1804707f203a411c810100ea0ba2013c005004e00a63d2870d00062664369804d0001009e0008003004e00a401780550e6d00be27281bc804f000401380298e0a1a74014402b816a0562014c41701fd009e0008003004e08c4010803109ca144c43888890a0e07cc13b840503b60d9443a89f30682082c01b88e8804f000c000851316560134093401983160622002c00100f200140ee80a70205001600c8ad70032001400183e313461c1200cc0050006006400fc95d0f4900660018521000200b40268a850d9500160cb8001803e000402780050006055400980a70b22144c0fa851e8003013c0028003003e02a4000825b0301000603680010026144c0548677021e1af43e2802b03b602d400c819d00e6057c0a28235116e04a200fc00500ca007c2be8034803f098c0314019821e02d40ce80290295001600180190df6009c002870d01fa007c05c824d02aa1ae405f831100820a645a68010803f009c0018019000a1c3403086b900da145c2c680b70b4613540174005800a000c0138521014e164415185a2800b0064002801f00d9009e00c86fb000a055435c80b7007601b418887e10dee017c38680fd01720934167828f004e26fa02fc67f010900ee00c86fb02aa1ae405b8003006219fc37e8005003e1c340fc858d0dee168c10c84d504fe076c2a7803b020e046c085805f09061f042008625031a15dc08985c106fa1054183405f816e16342d184d503f203f401780110a0a051c034403b82aa1ae40fc86f704fe22c40ed402f8602126c2b88229005d007e34e80f08033000c027801909fe00ea00cc04f0006139400f8053000a017c3f082070e7e03f4126850512be00642ac405f840e00c4118879104320b6c14e829f004206640cf850702460d4c119866b0a8615642af85150642213424f89a90ae20df4067841e80a713fc001401f809e01b400f8003000213fc009401f80da0014029804f000a000c27480b7021e081c56d816d003e02ac1dd85891755007e103819f003e2b6c28380b7021e0c0444a859f093e14542b882f1074a0fe4201802f00161cfc0838173015e0b62029c06d082e000c2748a72805f03f4087819d001607b40a54005800a00bc37d81550d7100ee0aa8012805f0014027802f02aa03ea017c04f0006055427f86d2800b001404d803b005e1c3407e80830b1a02dc0fc82390bce07dc1ad829909fa014c0a4403b800a00bc09a870c805f013c00184e50166081c0cf819912be0b840ec81ee805b138c001402983d2047c0164019852603da002c0030a262e9c43040038076000c01480050f66097c01786cf16460062017c029000a1ecc0d9802e8077000c3b281550d9e00ec064873a807700ec001c0050f66000c014841100be06e4367405f805200143d980030822017c46886210f41017e384876500520ccc0014029805201743b2806f0d9e017c00180050f66095c18882790f4101be00287b3000600a402e87650b6201ba02fc07700be00a203bc73b00520f3400180050f6609dc3a880770d9e09e405087a080ef00143d980290b62000c037c8d10fce1e82014c0770052096c188805500dd01de39d802900761d9402dc25f030900ee00180050f661a9c0aa802b0d9e232c3d04029807600a402ac257021e0b142bc8138809b098444d80630af215f4528819d0716058a01dc0290e12000c00287b30076146c0fe8a3910ce16bc3a8809901e214dc3d0855909aa096201dc0050f66000c39d8029005e) (ReplayFast.packedGroup 6 0x5e0028197001a0c3c00380170f4a04240694017801a065c002800704f21dbc01283910e6d003600482b902ad0016004853d000a003401683950d7100360028017001a271c4d1802d0e0900361e58af502ce1dfc0064005802e0c3c002899f0da5001600b830f003e1e940cb88a70009007e1e5837b003d005e00482b9004e095c52a838f079e1b74011803507e600e400b402780120ae458b4025801216c44d880f511fa2b5420c82e4800b00143864021849e089c0c7401f956e065a006c00909ba00242cc853d05ee0dec42380250abe07c428e850b04060f7c1be864901da2aa2004c0090042007c003802d0052095c2d1830f004e0ebc017800d02a60bd2010c009003e001c4ce8037006200fc01e8021081600ac4e386d28057007c003802a807b001c01e86cb134602f4382403f8062007c0038005004e0c54069803f00821b4c4a2870c8083007c00380d315ba010201fc021007a1e945a486ca8057168c1e1890c8043008400f8007133a0022010c031006e002400f80070042168c05e8027076200ac0ed804310ce00fc3694041803e001c2d180bd004e0ec401583628043010c0228add0e7e002400f80210081011601e8af50f49010e0cb8008801f11041cc400b803a002c00781508083019c02b403f93461c3201ec01f15f10026027800180120002001c00307ed00ee1b48000806f0d74000403188a20002017c0d90001007600e8000805b1c0c0004029857a0002013c4f3000100861868000803f0d840004017812a0002008c5270001003e29680008017164c00040078b1e0002002c38d0001000e24c80018022003c0058001007e0c3c000803f005a000c00f8011000e001400b8513005100160028021003e1f4c003402180421644003800105720f3c1c7803500460cdc0ff4021800200fc468800b005e1ae4405801f1692001a002c011000a003e00f80010016001c5228036800b001400780270e7d00160028021051a000a010c001007e002c1878001007e2344013808b0e190016000803f003e0044003803100421f4c000803f003e001c37b800505d900c601881db00020aac2de83cf06f100c6000803d007d00be12b835f0db9008639b88d10d79005e3d288d10da5004600f80031156001e0058007002200dc00880070016000402e804f06de09dc3e2874c8023000402e804f001600bc00880b704c209dc03581db0b1a009c018870d00420d7c55d82d1002d00c6017800100ba013c130806b0b1a009c005827703b615f42bf80110006064400f8a5101ad007e005800100ba007a017c00100ba013c005819700020174027800b04ee000c0ed8031005e076c018800100ba013c0058013061e26da018c0030062105c28985dc8063000402e804f002600c4007c00b0002017400740318e1a097c08487350b55008602c880a800f000401f88d1000600ec27f800b0b22068c0cb8013007613a4018800b00022aec10c8021007a076c2f980030a0e00042de803100160aac424883b043a21d404e816f000e034428a830b03e606d402283568077000401d804100ba1bea020c0030076002c187870d0a2609dc3e286f8807f0174027403d801609da01dc00100ba037c02740398afe021c533403781261e9201ac2bf0047025c1dc401f832e013a007c30f009d002e0008af500020174027800f0016007c46889a30025007e001801f001e002c000805d009e16344d18013002b0984035400f801625e4001400b800600f4000805d009e000c01680350b22234400580a70026084400a8b4d017a003c37b40158b22000c28b870d0f96147a007c219000201740278591000600c428b80b9004609ec1a8886f03b602f44d482ab00a219fc007803306ea0454101803900e1002e000805d009e0054005893500690056000805d009e00d44688591005a000c5a680bd0dfa19fc00a86b8806b000c00f8003000201740278b4d000a2574382401580060dec0008b4d0b36145c1e5886f0482074407784a3093a0acc1828487002a1812011c00100ba059c0274017800214f42de859b0006212446b88e10bed002e12b800a802b087c04e817d04ce08aa008c0b716f9002e12f86f68003005c00580110002005400cc4110281005e00c80170022000446886d300461f4c00a402391a2064c3864019802a005c01b87a4800b097c002401780160c3c00840158016065c008400b8002006400a800b002e0ea43e986d2802f000c008800111a222ac1d487a4801703f400a8019000600c401a80010a2e07f4272886f026225cc0e281c3008600ec0ed821b035a06bc0d589a9042e1e240118571002e002c066821302fe03cc31a807d0c0900ee13d8010802f145c3c48571042e05cc272850f03fa27dc10c81c5008604c44b9886f0016033414982a90296069422083ff07d900560088057000600d400c801700760ca427281fd0a2e064401886d3032a07140e1834f029a085c26681fb0356005402589f30c2900ee00b8003002223440c581db0a2e1f1400f4019800600ec00c870d007b145c0204019803200d40088001000602f445583a9007d006601d8003002200f4386851700310106001802d10c100f60018035002202f40c581db12ba219c01f403b800600d400880010076005c2c680bd007a22ac49a8704807b004401a858d017a1ae400081190cfe)) (q (ReplayFast.packedGroup 3 0x1f4c002400d80120014003889b001a00b435c867f0dfa1bdc38281190796102c4b783a111d60e1c1d3831b07d1003e002841112120062005c00700290016003889b000a002c0b386d2801700140cb89a3005a2da2002c197031601ea001c0071136001400b800315ea004a001c017000a007c001800b04ae0c8a005c0090016005c002801f0006059c4d1802d0e0a1bdc33f86fd07920864082827b03b60aac05180330035002e0048017000a007c00181671346002c00e8007014e02e4126827b007600440ed86f706e216f415582d3001e027a001c9a3000e000c069401f95ea005e002800d032e005c0098a270d95) (ReplayFast.packedGroup 2 0x1009e000c0028055001200140058003057202a40878163077e160c1cb8177022e02c2002c007001a267412b800f000a226c49a8011003a2d2c36940118012000c003821101ca095c0168139036e05ec1d98020801b002400780071136003427080110da60e4c35e4011801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455598 : (runProg 6 (evenMask 217) (s2455598,get4 s2455598 0) p2455598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h36 h56 h58 h60 h64 h74 h82 h94 h100 h107 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u136 := (R Z3393 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2455598 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z1197 56),Z2335,(R Z3263 u123 123)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u94 Z1536 94),(R Z2487 u128 128),Z3900⟩,⟨(R u71 Z748 71),(R u36 Z1726 36),(R u101 Z2742 101),Z3988⟩,⟨Z945,(R u56 Z2031 56),(R u121 Z2939 121),Z4100⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1253 57),Z2358,Z3390⟩,⟨(R Z515 u43 43),Z1560,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3922⟩,⟨Z775,(R u36 Z1831 36),Z2771,Z4010⟩,⟨(R u82 Z998 82),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u124 Z3098 124),Z4134⟩⟩,⟨⟨Z261,(R (R Z1365 u28 28) u155 155),Z2382,Z3613⟩,⟨(R u74 Z573 74),Z1586,Z2621,Z3945⟩,⟨Z802,(R u101 Z1899 101),(R u56 Z2815 56),Z4049⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R (R u107 Z2222 107) u123 123),(R u57 Z3124 57),(R (R (R Z1097 u18 18) u30 30) u150 150)⟩⟩,⟨⟨Z334,(R u124 Z1439 124),Z2439,Z3757⟩,⟨Z656,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u36 Z2657 36),Z3966⟩,⟨(R u82 Z897 82),(R u101 Z1939 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4070⟩,⟨(R u71 Z1169 71),Z2276,(R u94 Z3193 94),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z1201 56),Z2341,Z3322⟩,⟨(R u74 Z467 74),(R u94 Z1546 94),(R u57 Z2499 57),Z3906⟩,⟨Z759,Z1730,(R u56 Z2755 56),Z3993⟩,⟨Z952,(R u57 Z2074 57),(R u121 Z2944 121),Z4115⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1277 121),Z2365,Z3443⟩,⟨(R u107 Z526 107),Z1565,Z2579,Z3928⟩,⟨Z779,(R (R u36 Z1842 36) u164 164),Z2786,Z4016⟩,⟨Z1023,(R u74 Z2150 74),(R u124 (R Z3102 u123 123) 124),Z4147⟩⟩,⟨⟨Z267,(R Z1389 u123 123),(R Z2408 u43 43),Z3661⟩,⟨Z597,Z1594,Z2630,Z3950⟩,⟨Z811,(R u37 Z1906 37),Z2850,Z4054⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u36 Z2238 36),(R u121 Z3138 121),(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u7 Z339 7),Z1461,Z2453,Z3824⟩,⟨(R u7 Z707 7),(R Z1657 u128 128),(R u56 (R u36 Z2666 36) 56),Z3971⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57),Z4077⟩,⟨(R u71 Z1175 71),(R u37 Z2291 37),Z3211,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1225,Z2345,Z3328⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u94 (R Z1552 u90 90) 94),(R u121 Z2519 121),Z3910⟩,⟨Z765,(R (R Z1761 u66 66) u100 100),Z2762,Z4000⟩,⟨Z970,(R u121 Z2096 121),(R u124 (R u121 Z2975 121) 124),Z4121⟩⟩,⟨⟨Z155,Z1341,Z2369,Z3469⟩,⟨Z540,Z1571,Z2594,Z3936⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),Z2798,Z4037⟩,⟨Z1038,(R u107 Z2201 107),(R u57 Z3106 57),Z4153⟩⟩,⟨⟨(R u71 Z319 71),(R Z1393 u123 123),(R u107 Z2415 107),Z3668⟩,⟨Z609,Z1600,(R Z2645 u123 123),Z3955⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1913 37),(R u56 Z2863 56),Z4059⟩,⟨(R u7 Z1139 7),(R u107 Z2253 107),(R u121 Z3149 121),(R u7 Z1139 7)⟩⟩,⟨⟨(R Z360 u136 136),(R (R Z1472 u30 30) u157 157),(R (R Z2459 u64 64) u176 176),Z3855⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1678 1) 37),(R u124 Z2688 124),Z3978⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57),Z4086⟩,⟨(R u56 Z1186 56),(R u101 Z2307 101),(R (R Z3234 u64 64) u191 191),(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 (R u26 Z1239 26) 57),Z2349,Z3384⟩,⟨Z493,Z1556,Z2541,Z3918⟩,⟨Z771,(R Z1814 u100 100),(R u56 Z2767 56),Z4004⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u121 Z2109 121),(R u57 Z3010 57),Z4129⟩⟩,⟨⟨(R u36 Z159 36),Z1361,Z2373,Z3519⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1580,(R Z2615 u179 179),Z3940⟩,⟨Z798,(R u101 Z1892 101),(R u56 Z2807 56),Z4043⟩,⟨Z1058,(R (R u107 Z2217 107) u123 123),(R u57 Z3116 57),Z4161⟩⟩,⟨⟨(R u71 Z328 71),Z1428,Z2432,Z3749⟩,⟨Z632,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u36 Z2650 36),Z3961⟩,⟨(R u65 Z854 65),(R u101 Z1932 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4065⟩,⟨(R u7 Z1146 7),(R u124 Z2261 124),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u7 Z1146 7)⟩⟩,⟨⟨(R u1 Z398 1),(R u94 Z1529 94),(R Z2482 u128 128),Z3896⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1704 65) 101),(R u37 Z2710 37),Z3983⟩,⟨Z932,(R u56 Z2025 56),(R u121 Z2931 121),Z4092⟩,⟨Z1193,Z2329,(R (R Z3258 u123 123) u128 128),Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z1198 56),Z2336,Z3318⟩,⟨(R u74 (R u65 Z421 65) 74),(R u94 Z1540 94),(R u57 Z2490 57),Z3901⟩,⟨(R u71 Z749 71),(R u36 Z1727 36),Z2748,Z3989⟩,⟨Z947,(R (R Z2060 u100 100) u120 120),(R u121 Z2940 121),Z4101⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1254 57),Z2359,Z3424⟩,⟨(R Z519 u43 43),Z1562,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3925⟩,⟨Z776,(R u36 Z1833 36),Z2772,Z4011⟩,⟨(R u82 Z999 82),(R (R (R Z2141 u10 10) u58 58) u170 170),(R (R u124 (R Z3099 u123 123) 124) u128 128),Z4135⟩⟩,⟨⟨Z264,(R (R Z1366 u28 28) u155 155),Z2385,Z3645⟩,⟨(R u74 Z575 74),Z1589,Z2623,Z3946⟩,⟨Z803,(R u101 Z1901 101),Z2832,Z4050⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2223,(R u121 Z3132 121),(R (R (R Z1098 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z335 7),(R u124 Z1440 124),Z2444,Z3769⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R u94 Z1633 94),(R u56 (R u36 Z2659 36) 56),Z3967⟩,⟨(R u82 Z903 82),Z1957,(R u57 Z2919 57),Z4072⟩,⟨(R u71 Z1171 71),(R u37 Z2278 37),(R u94 Z3202 94),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1202 56),Z2342,Z3324⟩,⟨(R u74 Z470 74),(R u94 (R Z1547 u90 90) 94),(R u57 Z2503 57),Z3907⟩,⟨Z761,Z1731,(R u56 Z2757 56),Z3994⟩,⟨Z958,(R u57 Z2083 57),(R (R u121 Z2945 121) u123 123),Z4118⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1279 121),Z2366,Z3445⟩,⟨(R u107 Z529 107),Z1566,(R u82 Z2580 82),Z3929⟩,⟨Z780,(R (R u36 Z1843 36) u164 164),Z2788,Z4034⟩,⟨Z1025,(R u74 Z2158 74),(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4148⟩⟩,⟨⟨(R Z269 u5 5),(R Z1390 u123 123),(R u107 Z2409 107),Z3663⟩,⟨Z602,Z1595,(R Z2641 u123 123),Z3951⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),(R Z2855 u120 120),Z4055⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u36 Z2241 36),(R u121 Z3142 121),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1468 u30 30) u157 157),(R (R Z2456 u64 64) u176 176),Z3825⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),(R u124 Z2675 124),Z3973⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57),Z4078⟩,⟨Z1177,(R u37 Z2296 37),Z3229,Z1177⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z1230 u120 120),Z2346,Z3372⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1553,(R u121 Z2523 121),Z3912⟩,⟨Z768,(R (R Z1762 u66 66) u100 100),(R u56 Z2764 56),Z4001⟩,⟨Z976,(R u121 Z2100 121),(R u121 Z2977 121),Z4122⟩⟩,⟨⟨(R u36 Z156 36),Z1358,Z2370,Z3472⟩,⟨Z546,Z1572,Z2607,Z3937⟩,⟨Z791,(R u101 Z1889 101),Z2799,Z4039⟩,⟨Z1041,(R u107 Z2203 107),(R u57 Z3110 57),Z4156⟩⟩,⟨⟨(R u71 Z320 71),Z1425,Z2418,Z3670⟩,⟨Z615,Z1603,(R Z2646 u123 123),Z3958⟩,⟨(R u82 (R u65 Z845 65) 82),(R u37 Z1914 37),(R u56 Z2869 56),Z4060⟩,⟨(R u7 Z1141 7),(R u124 (R u107 Z2255 107) 124),(R u121 Z3150 121),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1475 94),(R (R Z2460 u64 64) u176 176),Z3866⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1692 65) 101),(R (R Z2696 u100 100) u120 120),Z3979⟩,⟨Z922,(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57),Z4089⟩,⟨Z1187,(R u101 Z2316 101),(R (R Z3235 u64 64) u191 191),Z1187⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),(R u57 (R u26 Z1242 26) 57),Z2351,Z3385⟩,⟨Z494,Z1557,(R (R Z2562 u58 58) u178 178),Z3919⟩,⟨Z772,(R u36 Z1822 36),(R u56 Z2768 56),Z4006⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2117,(R u57 Z3012 57),Z4130⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1362 u28 28) u155 155),Z2374,Z3521⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1583,(R Z2616 u179 179),Z3941⟩,⟨Z799,(R u101 Z1895 101),(R u56 Z2808 56),Z4044⟩,⟨(R Z1070 u69 69),(R (R u107 Z2219 107) u123 123),(R u57 Z3117 57),Z4167⟩⟩,⟨⟨(R u71 Z331 71),(R u124 Z1429 124),Z2435,Z3752⟩,⟨(R Z647 u69 69),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2651,Z3963⟩,⟨(R u65 Z856 65),(R u101 Z1934 101),(R (R u56 Z2882 56) u184 184),Z4066⟩,⟨(R u7 Z1148 7),Z2262,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u7 Z1148 7)⟩⟩,⟨⟨(R u1 Z405 1),(R u94 Z1530 94),(R Z2484 u128 128),Z3897⟩,⟨(R u71 Z739 71),Z1712,(R u37 Z2716 37),Z3984⟩,⟨Z935,(R u56 (R u36 Z2028 36) 56),(R u121 Z2932 121),Z4093⟩,⟨Z1194,Z2330,(R (R Z3259 u123 123) u128 128),Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1199,Z2339,Z3319⟩,⟨(R u65 Z424 65),(R u94 Z1541 94),(R u57 Z2493 57),Z3902⟩,⟨(R u71 Z751 71),(R u36 Z1728 36),Z2753,Z3990⟩,⟨Z948,Z2064,(R u121 Z2941 121),Z4102⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1274 121),Z2361,Z3425⟩,⟨Z522,Z1563,Z2568,Z3926⟩,⟨Z777,(R (R u36 Z1839 36) u164 164),Z2773,Z4012⟩,⟨(R u82 Z1011 82),(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R u124 (R Z3100 u123 123) 124) u128 128),Z4138⟩⟩,⟨⟨Z265,Z1370,Z2392,Z3647⟩,⟨Z578,Z1590,Z2626,Z3947⟩,⟨Z805,(R u101 (R Z1904 u69 69) 101),Z2843,Z4051⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R u36 Z2234 36),(R u121 Z3136 121),(R (R (R Z1102 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z336 7),(R Z1441 u90 90),Z2448,Z3820⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1638,(R u56 Z2660 56),Z3969⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57),Z4073⟩,⟨(R u71 Z1172 71),(R u37 Z2281 37),(R u94 Z3204 94),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,Z2343,Z3325⟩,⟨(R u74 Z473 74),(R u94 (R Z1549 u90 90) 94),Z2511,Z3908⟩,⟨Z762,Z1755,Z2758,Z3997⟩,⟨Z964,(R Z2086 u43 43),(R u124 (R u121 Z2973 121) 124),Z4119⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1280 121),Z2367,Z3446⟩,⟨(R u107 Z535 107),Z1568,(R u82 Z2583 82),Z3930⟩,⟨Z782,(R (R u36 Z1844 36) u164 164),Z2796,Z4035⟩,⟨Z1028,Z2164,(R (R u124 Z3104 124) u128 128),Z4151⟩⟩,⟨⟨(R u7 Z305 7),(R Z1391 u123 123),Z2411,Z3665⟩,⟨Z605,Z1597,(R Z2642 u123 123),Z3953⟩,⟨(R u1 Z830 1),(R u37 Z1910 37),(R Z2856 u120 120),Z4056⟩,⟨(R u7 Z1135 7),(R u107 Z2250 107),(R u121 Z3143 121),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1469 u30 30) u157 157),(R Z2457 u176 176),Z3853⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),Z2677,Z3974⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57),Z4084⟩,⟨Z1182,(R Z2299 u173 173),(R (R Z3232 u64 64) u191 191),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1231 u120 120),Z2347,Z3375⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1554,(R u121 Z2525 121),Z3913⟩,⟨Z769,Z1765,(R u56 Z2765 56),Z4002⟩,⟨Z977,(R u121 (R u107 Z2102 107) 121),(R u121 Z2978 121),Z4123⟩⟩,⟨⟨(R u36 Z157 36),Z1359,Z2371,Z3500⟩,⟨Z551,Z1577,Z2613,Z3938⟩,⟨Z796,(R u101 Z1890 101),(R Z2802 u120 120),Z4040⟩,⟨(R Z1046 u5 5),(R u107 Z2205 107),(R u57 Z3111 57),Z4157⟩⟩,⟨⟨(R u71 Z321 71),Z1426,(R u107 Z2420 107),Z3701⟩,⟨(R Z621 u5 5),Z1606,Z2647,Z3959⟩,⟨(R u82 (R u65 Z847 65) 82),(R u37 Z1915 37),(R u56 Z2875 56),Z4063⟩,⟨(R u7 Z1143 7),(R u107 Z2256 107),Z3158,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z370 71),Z1499,(R (R Z2461 u64 64) u176 176),Z3868⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1698 65) 101),Z2700,Z3980⟩,⟨Z924,Z2011,(R u57 Z2928 57),Z4090⟩,⟨(R u56 Z1189 56),(R u101 Z2317 101),(R (R Z3236 u64 64) u191 191),(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z1248 57),Z2353,Z3386⟩,⟨Z496,Z1558,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3920⟩,⟨Z773,(R u36 Z1825 36),(R u56 Z2769 56),Z4007⟩,⟨(R (R Z995 u28 28) u148 148),Z2119,(R u57 Z3014 57),Z4131⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1363 u28 28) u155 155),Z2375,Z3524⟩,⟨(R (R Z571 u28 28) u140 140),Z1584,(R Z2618 u179 179),Z3943⟩,⟨Z800,(R u101 Z1896 101),(R u56 Z2811 56),Z4045⟩,⟨Z1076,(R (R u107 Z2220 107) u123 123),(R u57 Z3118 57),Z1076⟩⟩,⟨⟨(R u71 Z332 71),(R u124 Z1430 124),Z2436,Z3754⟩,⟨Z652,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u56 (R u36 Z2653 36) 56),Z3964⟩,⟨(R u82 Z891 82),(R u101 Z1936 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4068⟩,⟨(R u7 Z1149 7),(R u124 Z2265 124),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u7 Z1149 7)⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R u94 Z1534 94),(R Z2485 u128 128),Z3898⟩,⟨(R u71 Z740 71),(R u36 Z1723 36),(R u101 Z2729 101),Z3985⟩,⟨Z940,(R u36 Z2029 36),(R u121 Z2933 121),Z4094⟩,⟨(R u56 Z1195 56),Z2332,(R (R Z3260 u123 123) u128 128),(R u56 Z1195 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z1200 56),Z2340,Z3321⟩,⟨(R u65 Z430 65),(R u94 Z1542 94),(R u57 Z2497 57),Z3905⟩,⟨Z758,Z1729,(R u56 Z2754 56),Z3992⟩,⟨Z950,(R u57 Z2070 57),(R u121 Z2942 121),Z4114⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1276 121),Z2362,Z3427⟩,⟨(R u107 Z523 107),Z1564,Z2570,Z3927⟩,⟨Z778,(R (R u36 Z1841 36) u164 164),Z2784,Z4015⟩,⟨Z1021,(R (R (R Z2143 u10 10) u58 58) u170 170),(R (R u124 (R Z3101 u123 123) 124) u128 128),Z4139⟩⟩,⟨⟨Z266,Z1373,(R Z2404 u43 43),Z3651⟩,⟨(R u74 Z584 74),Z1592,Z2627,Z3949⟩,⟨Z808,Z1905,Z2847,Z4052⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2236,(R u121 Z3137 121),(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u7 Z338 7),Z1447,Z2450,Z3823⟩,⟨(R u94 (R u74 Z690 74) 94),(R u94 Z1644 94),(R u36 Z2663 36),Z3970⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57),Z4074⟩,⟨(R u71 Z1174 71),(R u37 Z2285 37),(R Z3205 u128 128),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1219,Z2344,Z3327⟩,⟨(R u74 Z479 74),(R u94 (R Z1551 u90 90) 94),(R u121 Z2516 121),Z3909⟩,⟨Z764,(R (R Z1760 u66 66) u100 100),Z2760,Z3998⟩,⟨Z966,(R u121 (R u107 Z2093 107) 121),(R u124 (R u121 Z2974 121) 124),Z4120⟩⟩,⟨⟨(R u36 Z154 36),(R Z1282 u90 90),Z2368,Z3449⟩,⟨(R u107 Z538 107),Z1569,Z2588,Z3935⟩,⟨Z787,(R u37 Z1876 37),Z2797,Z4036⟩,⟨Z1032,(R u107 Z2198 107),Z3105,Z4152⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1392 u123 123),(R u107 Z2414 107),Z3666⟩,⟨Z606,Z1598,(R Z2644 u123 123),Z3954⟩,⟨(R (R Z833 u18 18) u145 145),(R u37 Z1912 37),(R u56 Z2860 56),Z4058⟩,⟨(R u7 Z1137 7),(R u124 (R u107 Z2252 107) 124),(R u121 Z3144 121),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1470 u30 30) u157 157),(R (R Z2458 u64 64) u176 176),Z3854⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),(R u124 Z2682 124),Z3975⟩,⟨Z919,(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57),Z4085⟩,⟨Z1184,(R u101 Z2304 101),(R (R Z3233 u64 64) u191 191),Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1234 u120 120),Z2348,Z3382⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1555,(R u121 Z2529 121),Z3914⟩,⟨Z770,(R Z1791 u43 43),(R u56 Z2766 56),Z4003⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R u121 (R u107 Z2106 107) 121),(R u121 Z2980 121),Z4128⟩⟩,⟨⟨Z158,Z1360,Z2372,Z3501⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1579,Z2614,Z3939⟩,⟨Z797,(R u101 Z1891 101),Z2806,Z4041⟩,⟨(R Z1049 u5 5),(R u107 Z2207 107),(R u57 Z3112 57),Z4160⟩⟩,⟨⟨(R u71 Z327 71),(R u124 Z1427 124),(R u107 Z2427 107),Z3746⟩,⟨Z629,Z1614,(R u56 Z2648 56),Z3960⟩,⟨(R u65 Z849 65),(R Z1931 u166 166),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4064⟩,⟨(R u7 Z1145 7),(R u124 (R u107 Z2259 107) 124),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 Z1145 7)⟩⟩,⟨⟨Z387,(R u94 Z1528 94),Z2462,Z3895⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1703 65) 101),(R u37 Z2703 37),Z3982⟩,⟨Z926,(R u36 Z2022 36),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4091⟩,⟨(R u56 Z1191 56),Z2325,(R Z3237 u191 191),(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1251 57),Z2356,Z3388⟩,⟨Z499,Z1559,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3921⟩,⟨Z774,(R u36 Z1829 36),Z2770,Z4008⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R (R Z2138 u58 58) u170 170),(R (R Z3024 u43 43) u60 60),Z4133⟩⟩,⟨⟨Z184,(R (R Z1364 u28 28) u155 155),Z2377,Z3610⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1585,(R Z2619 u179 179),Z3944⟩,⟨Z801,(R u101 Z1898 101),(R u56 Z2813 56),Z4048⟩,⟨Z1080,(R (R u107 Z2221 107) u123 123),(R u57 Z3123 57),Z1080⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u124 Z1438 124),Z2437,Z3756⟩,⟨Z654,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2654 56),Z3965⟩,⟨(R u82 Z894 82),(R u101 Z1937 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4069⟩,⟨(R u71 Z1165 71),(R u124 Z2268 124),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u71 Z1165 71)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u94 Z1535 94),(R Z2486 u128 128),Z3899⟩,⟨(R u71 Z746 71),(R u36 Z1724 36),(R u101 Z2740 101),Z3986⟩,⟨Z943,(R u56 (R u36 Z2030 36) 56),(R u121 Z2934 121),Z4099⟩,⟨Z1196,Z2333,(R (R Z3262 u123 123) u128 128),Z1196⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455598 ok2455598)
