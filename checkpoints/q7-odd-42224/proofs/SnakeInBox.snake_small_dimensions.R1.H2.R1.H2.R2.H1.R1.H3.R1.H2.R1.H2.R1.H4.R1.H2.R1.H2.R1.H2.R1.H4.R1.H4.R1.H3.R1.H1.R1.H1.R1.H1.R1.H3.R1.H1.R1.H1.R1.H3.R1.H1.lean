import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 286725) (lf 16040452267) (lf 68725718556749) (lf 3473689)) (node (lf 14161207443) (lf 139100906021021) (lf 1892455) (lf 3178833)) (node (lf 51129505521685) (lf 15436792007) (lf 130307900350637) (lf 1277980)) (node (lf 125906229502117) (lf 51132995510293) (lf 16980599019) (lf 125906229502117))) (node (node (lf 13221798021) (lf 12550840499) (lf 123710025195679) (lf 3457321)) (node (lf 46732801122309) (lf 12953575611) (lf 1908841) (lf 3277149)) (node (lf 4228112407) (lf 8560262138234951729288) (lf 16040935598) (lf 1572928)) (node (lf 15503581351) (lf 122610110881943) (lf 140754468946108) (lf 15503581351))) (node (node (lf 9887797121271134789636) (lf 12685058213) (lf 141302345441441) (lf 3522869)) (node (lf 1252047977422446610) (lf 17248559281) (lf 128108407095464) (lf 3539301)) (node (lf 6509830173) (lf 15906513101) (lf 1007699) (lf 6509830173)) (node (lf 96218878664867) (lf 6510288981) (lf 3187075) (lf 96218878664867))) (node (node (lf 5436088337) (lf 11585104749883086422042) (lf 15772475619) (lf 3342661)) (node (lf 32437539397651) (lf 117111478853765) (lf 8389501035) (lf 3449251)) (node (lf 2886000675) (lf 123159329734800) (lf 2023543) (lf 2886000675)) (node (lf 6936768500368374268044) (lf 14967070875) (lf 3211535) (lf 6936768500368374268044)))) (node (node (node (lf 1335429) (lf 8781505959783715651750) (lf 105180088500219139439820828) (lf 3391773)) (node (lf 1946329107) (lf 139101174472861) (lf 108203214782563847118569510) (lf 3342673)) (node (lf 10478164982626875768844) (lf 99135754527527676485877828) (lf 130307497500845) (lf 126455112319016)) (node (lf 8412526040113757855906) (lf 119311307415701) (lf 16846119099) (lf 8412526040113757855906))) (node (node (lf 4899086345) (lf 1466531) (lf 122610177982622) (lf 3309867)) (node (lf 99516339626117) (lf 12953575583) (lf 7047274537) (lf 3408225)) (node (lf 12819112095) (lf 1925325) (lf 7315726417) (lf 1736788)) (node (lf 162734700568614) (lf 9076798002144061571222) (lf 7986733119) (lf 162734700568614))) (node (node (lf 112711552966797) (lf 1564839) (lf 1153045214564843680) (lf 3244351)) (node (lf 1543675913) (lf 55530505183301) (lf 7449960547) (lf 3506535)) (node (lf 6509830161) (lf 1062963875027648652) (lf 679987) (lf 6509830161)) (node (lf 129205167038635) (lf 119311441764553) (lf 3285391) (lf 129205167038635))) (node (node (lf 10805715081) (lf 9224227824150620029082) (lf 1876069) (lf 3342663)) (node (lf 87421711769747) (lf 125907840311429) (lf 68726792478765) (lf 3391869)) (node (lf 11476967587) (lf 5704933395) (lf 16577781975) (lf 11476967587)) (node (lf 8707709976289488437388) (lf 53332555817045) (lf 3326223) (lf 8707709976289488437388)))) (node (node (node (lf 4630585349) (lf 106114751766673) (lf 6510338135) (lf 3359011)) (node (lf 1946329093) (lf 139100905906333) (lf 127008828350631) (lf 3490133)) (node (lf 846763051944411276) (lf 99135754527527676485861384) (lf 1957999) (lf 1409068)) (node (lf 56627600613411) (lf 117112082825364) (lf 208915598884956) (lf 56627600613411))) (node (node (lf 110510650499205) (lf 1482805) (lf 53332555735073) (lf 3457325)) (node (lf 810733704834072708) (lf 21475369022) (lf 57731139051561) (lf 3539297)) (node (lf 14966579351) (lf 5436448837) (lf 202317522370640) (lf 1867876)) (node (lf 15637749925) (lf 1777753) (lf 1720442135784439870) (lf 15637749925))) (node (node (lf 1433745) (lf 1581237) (lf 7181475939) (lf 3408193)) (node (lf 5972959241) (lf 55531042086981) (lf 16846266603) (lf 3375473)) (node (lf 123705863954589) (lf 6510223433) (lf 2023635) (lf 123705863954589)) (node (lf 164929764409356) (lf 119311374647496) (lf 3449251) (lf 164929764409356))) (node (node (lf 1543675923) (lf 106115557187757) (lf 1603340847951945796) (lf 3490121)) (node (lf 120407060603027) (lf 1630279) (lf 8389501005) (lf 3506557)) (node (lf 95119098552483) (lf 14698586323) (lf 1024123) (lf 95119098552483)) (node (lf 7449468967) (lf 51133398294557) (lf 3490067) (lf 7449468967)))) (node (node (node (lf 10000375941) (lf 3557187619) (lf 52232909938719) (lf 3326247)) (node (lf 5704425477) (lf 4362592287) (lf 8781695141208057757862) (lf 3424599)) (node (lf 4228128799) (lf 128107668971721) (lf 7449927727) (lf 1474612)) (node (lf 127004935774371) (lf 103367511432038939215151174) (lf 139105067180221) (lf 127004935774371))) (node (node (lf 24740957921293) (lf 169328347856916) (lf 12986944727638820388896) (lf 3391797)) (node (lf 2080563219) (lf 21475368992) (lf 128108608430249) (lf 3391845)) (node (lf 4362346527) (lf 6241755205) (lf 974947) (lf 4362346527)) (node (lf 32438747504683) (lf 53332287348809) (lf 17249042656) (lf 32438747504683))) (node (node (lf 1140957193) (lf 12886376616) (lf 13060772241828668530722) (lf 3522881)) (node (lf 1261056276323024904) (lf 117111747322053) (lf 16846250155) (lf 3482023)) (node (lf 123708011454621) (lf 12396644407632368042000) (lf 1859795) (lf 123708011454621)) (node (lf 97318390292621) (lf 6376087579) (lf 3178765) (lf 97318390292621))) (node (node (lf 10403094675) (lf 103916399665309) (lf 8707908163813707907236) (lf 3244363)) (node (lf 981871590655615122) (lf 179227241136199) (lf 68726792429613) (lf 3408255)) (node (lf 125906229436579) (lf 14698569875) (lf 1007723) (lf 125906229436579)) (node (lf 12819243183) (lf 53332555767837) (lf 3326231) (lf 12819243183))))) (node (node (node (node (lf 286739) (lf 12819226791) (lf 51132995575837) (lf 3490073)) (node (lf 14161240211) (lf 139101174472885) (lf 61029808365639) (lf 3211601)) (node (lf 51129237020685) (lf 1646665) (lf 139104127639725) (lf 105564391079976)) (node (lf 125905692565637) (lf 12544200349672429731860) (lf 16980599003) (lf 125905692565637))) (node (node (lf 2751537157) (lf 12148170915) (lf 123710025162911) (lf 3506473)) (node (lf 99516339626131) (lf 106115691405487) (lf 7047274597) (lf 3211615)) (node (lf 6375596055) (lf 8560262142083443753096) (lf 16040902830) (lf 125357748158536)) (node (lf 1035923583082487970) (lf 122609976533143) (lf 139105000063164) (lf 1035923583082487970))) (node (node (lf 95118293082253) (lf 12148056213) (lf 141302345375905) (lf 3359035)) (node (lf 14429642899) (lf 17248559265) (lf 1925227) (lf 3359079)) (node (lf 53328528777233) (lf 15906480325) (lf 1007667) (lf 53328528777233)) (node (lf 102816082665643) (lf 5973385289) (lf 3195139) (lf 102816082665643))) (node (node (lf 10035389081661512712200) (lf 138001260044443) (lf 15504007331) (lf 3162439)) (node (lf 50031738724379) (lf 125907571875973) (lf 7315742765) (lf 3187075)) (node (lf 6644097059) (lf 1728595) (lf 974951) (lf 6644097059)) (node (lf 8707709976289488486564) (lf 14698569883) (lf 3244303) (lf 8707709976289488486564)))) (node (node (node (lf 1335443) (lf 97318524526761) (lf 105181121531399715726917660) (lf 3440925)) (node (lf 3556941843) (lf 103915996946589) (lf 108203214782563297027211302) (lf 3375445)) (node (lf 88521223397525) (lf 99135754491495030974873608) (lf 139104127393965) (lf 1376296)) (node (lf 8412490009117514285188) (lf 118761551708356) (lf 2072701) (lf 8412490009117514285188))) (node (node (lf 40134926016521) (lf 1466515) (lf 1843297) (lf 3326251)) (node (lf 117108525670533) (lf 12819325103) (lf 57731273269289) (lf 3440993)) (node (lf 10671579287) (lf 1925339) (lf 1657385143260479568) (lf 1753174)) (node (lf 1333122667058085896) (lf 9076770979996205891734) (lf 7449862207) (lf 1333122667058085896))) (node (node (lf 918828891648401540) (lf 1564823) (lf 1153045214162190496) (lf 3277119)) (node (lf 5972877321) (lf 55531042054213) (lf 109412288176133265261609002) (lf 3539303)) (node (lf 6510092321) (lf 1712209) (lf 13651140118577370775602) (lf 6510092321)) (node (lf 1053937981860438178) (lf 123709622509769) (lf 3326211) (lf 1053937981860438178))) (node (node (lf 14026940553) (lf 9224227824150619963546) (lf 1603340847951945826) (lf 3375433)) (node (lf 102815008792731) (lf 125908377182341) (lf 8389501029) (lf 3416479)) (node (lf 12013838499) (lf 6107619411) (lf 2023655) (lf 12013838499)) (node (lf 1433647) (lf 68725987057755) (lf 3457297) (lf 1433647)))) (node (node (node (lf 4630618117) (lf 864788446912512144) (lf 53332690001951) (lf 3211559)) (node (lf 3557007381) (lf 1564735) (lf 131407143297191) (lf 3539285)) (node (lf 846764701413179532) (lf 128106595147973) (lf 7449960551) (lf 116560312827956)) (node (lf 56628003282983) (lf 118761551593620) (lf 1711436586065690716) (lf 56628003282983))) (node (node (lf 92368641532036) (lf 169328347856916) (lf 12986944728738600517712) (lf 3522861)) (node (lf 954848892909928580) (lf 175926223028256) (lf 7047028777) (lf 3228003)) (node (lf 8191210140627843104918) (lf 6241787981) (lf 202317522337872) (lf 1884262)) (node (lf 15637815465) (lf 53332287348821) (lf 1720442135247568958) (lf 15637815465))) (node (node (lf 1433759) (lf 1482921) (lf 6778806307) (lf 3440961)) (node (lf 1261025489326342152) (lf 55531042021381) (lf 15906726059) (lf 3408241)) (node (lf 123708011454623) (lf 53331750363153) (lf 2056419) (lf 123708011454623)) (node (lf 164933992292394) (lf 123159866687688) (lf 3482023) (lf 164933992292394))) (node (node (lf 1812127763) (lf 106115557187741) (lf 130307497435301) (lf 3539273)) (node (lf 120409073885339) (lf 56630687899719) (lf 8389500973) (lf 3539325)) (node (lf 125905424130211) (lf 14295916691) (lf 8389615723) (lf 125905424130211)) (node (lf 7449600047) (lf 68725718605853) (lf 3162391) (lf 7449600047)))) (node (node (node (lf 13221601413) (lf 3557187603) (lf 6376054815) (lf 3375401)) (node (lf 5704687637) (lf 4228341807) (lf 9076843046387410583718) (lf 3490135)) (node (lf 6375612447) (lf 8560262142083443769540) (lf 909359) (lf 1523770)) (node (lf 15503532199) (lf 103367511432038939215151126) (lf 141304224653501) (lf 15503532199))) (node (node (lf 24740957888517) (lf 169328347856916) (lf 141302345490649) (lf 3424565)) (node (lf 5838659603) (lf 17248559295) (lf 128108474212521) (lf 3424613)) (node (lf 6509830175) (lf 5167947789) (lf 974931) (lf 6509830175)) (node (lf 32438613270563) (lf 6510288983) (lf 17249042624) (lf 32438613270563))) (node (node (lf 5435957261) (lf 1531963) (lf 15504023779) (lf 3547567)) (node (lf 1261056276323008520) (lf 125907840344261) (lf 9224444023324234498218) (lf 3539313)) (node (lf 123708011454609) (lf 123709085556937) (lf 1859763) (lf 123708011454609)) (node (lf 130303739125925) (lf 104576584825608357357961242) (lf 3195149) (lf 130303739125925))) (node (node (lf 12013707411) (lf 139100906021045) (lf 1044961022799544484) (lf 3260747)) (node (lf 981886983952621714) (lf 127008023060679) (lf 59930162339885) (lf 3441023)) (node (lf 95119098552453) (lf 981902380739747986) (lf 1007707) (lf 95119098552453)) (node (lf 16040468655) (lf 68725987057741) (lf 3375385) (lf 16040468655))))) (node (node (node (node (lf 141839281831940) (lf 16040452263) (lf 68725718556701) (lf 3522841)) (node (lf 7748434236364146507923) (lf 106115557073053) (lf 108203214782563847118798918) (lf 3244369)) (node (lf 10477894764999764770828) (lf 44535120453701) (lf 139104127590605) (lf 109962437656616)) (node (lf 125906229436549) (lf 12544182333624451366932) (lf 16980598971) (lf 125906229436549))) (node (node (lf 4899020805) (lf 12148170899) (lf 123160269373598) (lf 3522857)) (node (lf 117108525670547) (lf 106115691405471) (lf 57731273498665) (lf 3318163)) (node (lf 6375858207) (lf 181426532859980) (lf 7449976937) (lf 1638472)) (node (lf 1384489) (lf 9076798002144061571270) (lf 140754468831420) (lf 1384489))) (node (node (lf 112710479126669) (lf 846776247694688404) (lf 1013431976446263456) (lf 3391803)) (node (lf 14429708439) (lf 9445602264933595480224) (lf 7449976939) (lf 3408231)) (node (lf 53330676293661) (lf 13758931085) (lf 811091) (lf 53330676293661)) (node (lf 102815948431523) (lf 6510288969) (lf 3227907) (lf 102815948431523))) (node (node (lf 10805715085) (lf 7010609527555859234970) (lf 15772442787) (lf 3211591)) (node (lf 50029859659795) (lf 125908377247941) (lf 68726792478821) (lf 3219847)) (node (lf 10699552943005631823907) (lf 5839167571) (lf 974935) (lf 10699552943005631823907)) (node (lf 8707709976289488486540) (lf 16846119067) (lf 3260687) (lf 8707709976289488486540)))) (node (node (node (lf 10872832132) (lf 106114751783085) (lf 1826911) (lf 3490077)) (node (lf 5704425491) (lf 139100905971885) (lf 128108608643239) (lf 3391829)) (node (lf 846764701413228692) (lf 99135754527523827993837576) (lf 1067481769849749676) (lf 138549740404776)) (node (lf 8412526040113757855876) (lf 118761551708308) (lf 1711436586065690716) (lf 8412526040113757855876))) (node (node (lf 4899282953) (lf 12550824099) (lf 53332690051153) (lf 3391789)) (node (lf 117110136348821) (lf 12819325087) (lf 7047258185) (lf 3490145)) (node (lf 12819095707) (lf 15705260236) (lf 202317522370664) (lf 1835104)) (node (lf 1333122667058085896) (lf 9076798002144061472918) (lf 1720442135784570974) (lf 1333122667058085896))) (node (node (lf 148437157003280) (lf 1368215) (lf 1859683) (lf 3350935)) (node (lf 2214764553) (lf 46734143692805) (lf 16040960235) (lf 3441003)) (node (lf 87046201075363972919820304) (lf 5436448841) (lf 2056439) (lf 87046201075363972919820304)) (node (lf 1053944579064422562) (lf 123709622493385) (lf 3350935) (lf 1053944579064422562))) (node (node (lf 11879587985) (lf 9224218816401005428890) (lf 1603338648727339076) (lf 3408201)) (node (lf 120407194837147) (lf 954875284611965060) (lf 7315693645) (lf 3441021)) (node (lf 11476983971) (lf 5839151123) (lf 2023639) (lf 11476983971)) (node (lf 7449468971) (lf 53332555816989) (lf 3490065) (lf 7449468971)))) (node (node (node (lf 10000343173) (lf 1466419) (lf 6510338079) (lf 3227943)) (node (lf 5704491029) (lf 4362592315) (lf 9076870068535266394310) (lf 3359063)) (node (lf 1302559) (lf 119311039013063) (lf 909419) (lf 125356405981236)) (node (lf 1324114368627269666) (lf 1761367) (lf 208915598770268) (lf 1324114368627269666))) (node (node (lf 1155085) (lf 20669964338) (lf 12986944728738600517664) (lf 3457327)) (node (lf 954862087049461892) (lf 175926223028256) (lf 128108608659657) (lf 3309923)) (node (lf 1318945) (lf 7315529805) (lf 202317388120144) (lf 2064508)) (node (lf 1400875) (lf 48934106603593) (lf 1720439936224313406) (lf 1400875))) (node (node (lf 11678236816) (lf 1581225) (lf 7181492323) (lf 3473729)) (node (lf 1261056276323024916) (lf 11953868503918762827780) (lf 16846282987) (lf 3441009)) (node (lf 106113677893777) (lf 5436416017) (lf 2056403) (lf 106113677893777)) (node (lf 1351139264859291660) (lf 1794139) (lf 3514795) (lf 1351139264859291660))) (node (node (lf 82814444134824463330082835) (lf 139101174472891) (lf 1062977070778040516) (lf 3162443)) (node (lf 120409073901723) (lf 179226167279687) (lf 7315497005) (lf 3359103)) (node (lf 99517413499043) (lf 14698602707) (lf 8389615707) (lf 99517413499043)) (node (lf 11142328850567594852390) (lf 53332555767885) (lf 3211543) (lf 11142328850567594852390)))) (node (node (node (lf 11074183301) (lf 3959840803) (lf 12913153249393756520478) (lf 3408169)) (node (lf 29139004465157) (lf 4228341791) (lf 9076870068535266164902) (lf 3539287)) (node (lf 2080595991) (lf 7969930299079227113608) (lf 131407411994799) (lf 125357211287616)) (node (lf 11745419427) (lf 103367511405016791359471638) (lf 140754468946156) (lf 11745419427))) (node (node (lf 42334217805837) (lf 20669964308) (lf 141302345490593) (lf 3473717)) (node (lf 5838725143) (lf 141300197744801) (lf 128108541542568) (lf 3457381)) (node (lf 2214830097) (lf 7315628109) (lf 974899) (lf 2214830097)) (node (lf 58827831877675) (lf 5973401673) (lf 17248813248) (lf 58827831877675))) (node (node (lf 2214731785) (lf 11585104751532957909034) (lf 15772459235) (lf 3178821)) (node (lf 1269787) (lf 112713432342661) (lf 1941613) (lf 3359091)) (node (lf 1008911880453079184) (lf 114912724066449) (lf 1728691) (lf 1008911880453079184)) (node (lf 130303739125901) (lf 14967070931) (lf 3244301) (lf 130303739125901))) (node (node (lf 14161191059) (lf 103916399599773) (lf 1062975421309026468) (lf 3293515)) (node (lf 1286173) (lf 14362935495) (lf 68726792233005) (lf 3539327)) (node (lf 125905692598437) (lf 1744981) (lf 1007675) (lf 125905692598437)) (node (lf 11745452199) (lf 53332555702301) (lf 3408153) (lf 11745452199))))) (node (node (node (node (lf 1204357) (lf 16040583343) (lf 68725718491165) (lf 3326235)) (node (lf 1220629) (lf 139101174472877) (lf 108203214782563847118798886) (lf 3293521)) (node (lf 10478164982626875818004) (lf 44535120437257) (lf 139104127590573) (lf 125355600674856)) (node (lf 6641602578041397330052) (lf 12544200349672429617172) (lf 16846250171) (lf 6641602578041397330052))) (node (node (lf 2751602697) (lf 1532083) (lf 123160269340830) (lf 3244331)) (node (lf 117110136283283) (lf 12953575599) (lf 7047274569) (lf 3375457)) (node (lf 10805829783) (lf 1794253) (lf 7449976913) (lf 125358553464916)) (node (lf 162730472685576) (lf 8191327264458147414166) (lf 8255299647) (lf 162730472685576))) (node (node (lf 95118293049477) (lf 1466535) (lf 1153045214564909216) (lf 3440955)) (node (lf 117658348609682) (lf 1613893) (lf 7315742763) (lf 3424615)) (node (lf 4362346513) (lf 15906480269) (lf 811059) (lf 4362346513)) (node (lf 129204227498147) (lf 123709622509781) (lf 3252619) (lf 129204227498147))) (node (node (lf 14026940557) (lf 9224227824150620029098) (lf 1053968771944571042) (lf 3227975)) (node (lf 10404368998033204142098) (lf 117111747289221) (lf 59930565189677) (lf 3375485)) (node (lf 11208532131) (lf 6107603027) (lf 7986798679) (lf 11208532131)) (node (lf 8707709974640019669132) (lf 1126021967331868826) (lf 3293455) (lf 8707709974640019669132)))) (node (node (node (lf 1089541) (lf 97318390276241) (lf 6510338139) (lf 3326241)) (node (lf 29139004465171) (lf 139100905971869) (lf 135805726957799) (lf 3424597)) (node (lf 846764701413228684) (lf 99135754527527676485877768) (lf 1135037413930401964) (lf 102266124582956)) (node (lf 1368103) (lf 972894631594852500) (lf 208915598884972) (lf 1368103))) (node (node (lf 92918464454789) (lf 12550824083) (lf 53332689952801) (lf 3440941)) (node (lf 117110136283269) (lf 1581121) (lf 7047258153) (lf 3514795)) (node (lf 14966579355) (lf 1679437) (lf 1657385143260479568) (lf 126459138850916)) (node (lf 162734700568584) (lf 9076798001593970114710) (lf 1720442135784570942) (lf 162734700568584))) (node (node (lf 1302673) (lf 1107989973884518550) (lf 6913040483) (lf 3375425)) (node (lf 5972860937) (lf 55530236715013) (lf 15906726115) (lf 3285391)) (node (lf 106113677910173) (lf 6510223437) (lf 2023651) (lf 106113677910173)) (node (lf 1417261) (lf 123159866687700) (lf 3416479) (lf 1417261))) (node (node (lf 7674638256168252833928) (lf 9224227823600260169882) (lf 1603340847750594628) (lf 3424585)) (node (lf 102814874558611) (lf 1026932878649892996) (lf 7315693613) (lf 3473789)) (node (lf 8338730055520019054755) (lf 14430150867) (lf 2056315) (lf 8338730055520019054755)) (node (lf 4228243495) (lf 68725718605909) (lf 3358995) (lf 4228243495)))) (node (node (node (lf 11074084997) (lf 3959857203) (lf 6376087639) (lf 3309863)) (node (lf 3556941829) (lf 4362592303) (lf 9076870068535266394278) (lf 3408215)) (node (lf 2214846487) (lf 128107668906183) (lf 909415) (lf 126455917625396)) (node (lf 11342766243) (lf 52232641372183) (lf 141304224768237) (lf 11342766243))) (node (node (lf 24740152582149) (lf 169328347856916) (lf 12986944728738332016672) (lf 3375413)) (node (lf 1237015) (lf 175926223028256) (lf 128108608659625) (lf 3375461)) (node (lf 2214846493) (lf 5436448781) (lf 1007735) (lf 2214846493)) (node (lf 25841543503907) (lf 5973401685) (lf 141304224555201) (lf 25841543503907))) (node (node (lf 1187857) (lf 12953493673) (lf 6913024035) (lf 3506497)) (node (lf 1261056275651919880) (lf 11953940561512800755716) (lf 16040943787) (lf 3457393)) (node (lf 123705863938193) (lf 6510223377) (lf 2056371) (lf 123705863938193)) (node (lf 164933992292364) (lf 6376104027) (lf 3547567) (lf 164933992292364))) (node (node (lf 10134659219) (lf 103916399665325) (lf 1062977070778040484) (lf 3195211)) (node (lf 120409073868947) (lf 179227241021511) (lf 68726792429645) (lf 3383707)) (node (lf 125905692565667) (lf 14430134419) (lf 8389615675) (lf 125905692565667)) (node (lf 11879702699) (lf 68725987057749) (lf 3277079) (lf 11879702699)))) (node (node (node (lf 13221666949) (lf 1482931) (lf 123710025195735) (lf 3424553)) (node (lf 46732801187861) (lf 11732417495893935505438) (lf 9076870067985174806694) (lf 3359067)) (node (lf 6375596059) (lf 8560226109437932765320) (lf 16040935654) (lf 126456722931776)) (node (lf 15503515811) (lf 103367511432038939215052822) (lf 1153060609606910140) (lf 15503515811))) (node (node (lf 9887797112474236461060) (lf 99517816152213) (lf 141302345441489) (lf 3506485)) (node (lf 47830836371475) (lf 12953559201) (lf 128108541313192) (lf 3506533)) (node (lf 4362346525) (lf 6241755149) (lf 1007715) (lf 4362346525)) (node (lf 10994736881380318601250) (lf 53332287332425) (lf 3162371) (lf 10994736881380318601250))) (node (node (lf 5435957257) (lf 11585104751532957909018) (lf 15369789603) (lf 3227973)) (node (lf 32437673631771) (lf 125908377215173) (lf 7315742821) (lf 3252619)) (node (lf 1335331) (lf 123709085524113) (lf 1126035161941164210) (lf 1335331)) (node (lf 130303739076749) (lf 16846151899) (lf 3162383) (lf 130303739076749))) (node (node (lf 10403111059) (lf 139100906021037) (lf 1062977070777794724) (lf 3342667)) (node (lf 15944730714125) (lf 15436677319) (lf 139104127639781) (lf 116558702215196)) (node (lf 99517413499013) (lf 51132995625029) (lf 8255266875) (lf 99517413499013)) (node (lf 12819226795) (lf 68725987057693) (lf 3424537) (lf 12819226795))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b640fa40638db2018a2f6c6d90dad0f6e37b83da82cb1bdc0b240758dee01d2265c6cd0995116635a84588bd71acc22c43db8d3e0f6a192c67d064907d631a81f482cb18440b240758bde01d22f3c5f100e9018e2f580628bc717b4031404d8bce01322efc5df0099172e2f1804c800b172c0024897899a14823e9c2270fa521be150886e88f312dc23c489586e20f9a306c2270c191ece11187b29127145c22784868fdb15a417d849484d709ac0264643800a1fb42fa43ad880a0eb22f2c5e5053d170e2e18004838f071c0f141298dee190a036c06d0251224622f816e911f151c235488d841e01522a5c6f70a95222e0e282669113161c1334887838e05ba442c40d0749220e3a9823c91031f5c2c8487d844e09f443e487f844e21f62c381c904cd18ee20d84170f090eb604f863a874f0e9c2a883ac900715c42c846cf8ad20bec1d645e590060132135c6cf0bc90996135855704c921ee17d83a490f308e443bc621035111e60be845b08f121d61b283828ec714443b1487385520a9c02a4871810e08da437c22704e609a2436c36507391f961a885348c7708dc31d87e50b2121ae0b881c503c121a60e2816e90cf15c42d845bf8dc616fc002465f8dbe197a432c4630abd01a603480150065218e11b88618eb60e0a42fc39107260dbc1e9467f8cfe0c9242ec22104ee091242dc4af035d21660c7824e90af036442ac80f0571214e31c823690a313742d1484f86de0f241c6484d879a0e4a35ec6bd08d5212e22a84570e7521261fb8382908f15041c14845847215241c14799881a0eba310c7990c411f5e3eb83829087163c3bc85349043084410680548f47050421c46bd8f461af23cec3c51041180e3ce86028c0b13ac2c745ff8dc217fa2ebc5d70c0917862f0804c9083055c336483f842e08ce119863901b520f6179883b889e121241cc12f01f520de02481e68ba7174c3104835868216923a2c745035d187e370861e906706bc15b87458e8a187a33cc6790649209609f82b28eff1dfc412483181b6188436c8600905f1ae430e482d859612b4238482b831e06a240bc07f102d20a62368545070920961df8824904f0b2c3c9482585960e1a410c1411041208e1e18821805a036a40fc09b07092076172847c8cf71a842e4c3250b9219ea40dc04903d1206616c83c90715205e09580fa902b1abc30148138aa61672408c2e308f5203e3a285fe8b27164c29f846a861314cc184851105e2127a406c4b306a20c3a405c45b0ad20bec25a849a90131d2c158480788d614fc2c747738a8614f43b9478182961e042c74675869e0d5c192803f0cea1b8c2ec4805813608f234ac6f70d29063611382a104d106260c480090319170602685df0b821a04016835890071794367864a90030b941c547ff86e20e423fec2830b411fee22d82df096a11ea3fcc41f06ea0e923fbc7530fd51fd61b8838a8fe7170433a83248fe3145c20885b28fdf085c11a47ed8dca170a3f5c5710b1d1fa610b87e784761d4c2c747e58dc21bb2103c4cd0a42081c10082668fc704bc1f084248fc30d941cd47df81360f0c2dac2370a920e122d9c5b50a6e16ca3eec57d04b91f6e29e85430b611f6629f854308da1d063a082348faf1bb4347c6e10d1d1f562a185908fa718343e8c0550f9f03ac15682688c1b070c30647cd85be11d23e5c2fb075d1f2622f84768cef19dc192460d8556099a2eac5d50c191f1e2c285b88f8b071413647c386de0e322e6c5f9064a173433f42a585460a923e0c4110b61082e10580548f7f0b7c1c947bd8ab20e323c3c2890b411b0e3c386c28f771d6c1c247b98f160ae23dbc517090d1ed622d84748f670a340ba82448f63060428384768c131bac30447af85721eb63c5823c8f570bec2b483aa8f5315c427c858e8f4f15dc2c847a58a9e11da3cbc1d70f2e163a3d1c6d90ddd1e8616f847a8f3f08e43a0846c854b0a9402a479d8d5e1bc2094c1f9025201523cdc17308f51e662e9863c8f2f1bbc318c6d90c611ae637586b88f2b0dc41c6479386ca0e123c8c6510c5b1bac316478f8c761b84317477f88721a363bf868c8e9b1d3435c478d84661e2e0ab86508f1310841f345cf8d72173c36985348d771b8435d47738ee60ac22f9c6e30be51e1e37b86d08f0b013419285e10dca19da3c1c5850b411e063a582b88d5b1abc35646e9886a1ba43bfc6eb0d511df61b783aa8ef712843b447798e921b4a3bbc52d0b5a1dd63b886d08ee71bd42d7475f856e1bd63af86f48d8f1b8436347718dee1bd23b7c6c70dc21bea3b6c5850abd1dae22d84b7092d1da628b852c8ecf104421a4765827e0ae23b1c40d0b591a6637d86e10d311d860a582b68ebf1bdc32746418bae19023aec36f074918e631c86eb0bf91d6e348863e8dbb10142c8454b8dba152a3acc0ad04891d5e33485e9809a17342f44755858e0e123a9c5d10dd91a462ea86908ea3085c11b416983d207940b481cc8e9f1d2c159474d8dd619423a5c6510e931bac37447478dee1b0a3a2c6e10ca51d0e08481070076038406f85c7800a01342e186e50bc1171600285c70b891d0631e873f8db21af232cc5d70cb11cf6375868c8e77001419285c50dbe19e22cfc2830b3d17462e8863a8e7315dc2c741578dd618e20a8c15702a201521fec34f07fa10e239bc2df0715) (ReplayFast.packedGroup 6 0x14d40eb80b908e1166e394871b009e111c2c08583065a15bc2d2880d09ba141438887310bb612bc14a87b305621944329862d0d72187c0eb81d308e211ac0d481bb0372004c2a3819510de184430988ef0e01111e10f85a10b3a0a0c146828f09ba1c843888701027e025415c86510ca61954304862d0d72187c2f684470e6212bc29688a303ae074c23581a903e200f40dd81bd089e06543a1861307e2196a223c721027e02542ce850509fe0cb447b87210572194c2ff88230e4a193c3b8859b08b612d42af837507ba1cac14a857d119615942d7872d0a22111c22483150929013e02785db84a21c8219bc2db096a11d2120c4a1096611d416d8724842712a428b8776839b1ae412040b9806a0b1c1a58348809f1c6c39481cd0e6212bc0278711117a13bc32886530caa195c31686b90c3e17b40eb81d308d611c40d48535066e016c0dd81b90a8e151422782d3032a184c30b85db0b86013401f80890171013e0e68731095e0abc10f871b0e520a340278701027e02542cd82b90c9e194c3b885ff0c3e208c39282130aa615542b785810b0616f4196829506b623dc41588171036127c28885af0b661594206872b07960e9240dc31705f61114395840d1199205e24b849b0a220bec2d782438aca1caa109c13f057219542f686530bfe194435c873d012a12bc2d184dd0a06142c296832d0a2a146c109855f04831134235421387aa0d8c1ba872b076e036c06a8385004e02f41688784809f0a340e68731095e0abc38d804f0b461374109856b0f661cca109c2af009e073438d8241102d013e14685810b06165c19680490226043c12180a301f6206c029804f0425205e3988733051a12bc2d184dd0f670a5428b88c50eeb1dd42964241851a087c12085810b060cb40248113021e2274051881701f6067c096824e84830a3410f85a30a06142c3d9832d04862274231819f02de157c0ee83e3021d0736157821f0e361ca40e682410e2123d62c084ff0b4509062cd88bd0ca6187c4538725048212d447b459b8ad623da120c21f11ea166c45d873308b6090423b48f5917a194c30f88a70e4a23d42d185530b02160c23a82db065923d645e86530bfe194431684dd0b2e141427f81d703a60cb40dc81bd11ea157c22d88f791761cca47ac3d5006a0dd41f1872b021e0edc380813f012a228c01e80d50cfe02f42f441cd851a060428382450b46154c2c0858308fa0cb400f834503ce07a40fb81cd0426002c02780fb021e02ca479c295104922d645a82b891e30a3c2d045b588da1b0435f86410d2216d2477c0e10b85179e402863d0c6218fc45181d703a600f401d85e68fe7075c0e9803f037a1fcc2ec48ed914e1874475c157047923a62d284dd0ed1239e0c780b7049d179e04d8217037606e40de86790cfe17142f483690173038405c85e691cb026c471c75102ae1944470c2950565237e01684b3100a237631081ae91b7026c45f48c9903e004c19d803e8f170a543a8814b0f160aca1d5c8c90755236617885110929235e31e85ed0c6e1dc425485170ac614cc21785ac91ab193c3b885b291a70a5c14c85ca906320c442d48bf917e1d42468c64f0ee2232a425c44f094a11aa2b3c51705e6159c1b286730d3a1b2c187830d07320e74242834d059a105c05d884a919f141427f832c919b15942d848cb8afa0a543e0438182960e0415b48c9818a10941d248c7878202541fc83828ebf0a543af88c58afa22c21c0c6570d5a194c31a85ff0701230e17184749183125424d8205840a148234cc5ad0d320e6245fc1570ca222f614a82b0917715f414a88b985621bd445848b7852a0ac445ac65102ae1fba459c6b90da61da23e0c5650f8122c62b185170b5d22be2e5866305ed22b631a86d491571c44143880c9153103c20a87848293009c0a480da914f00b425981ae914b15a425084b3092a0bec392481b90360cb23d9c50b0a061ecc089810d008e0cb4078800c82cb06ec22b8164914700e40eb48a186d20e0a44fc6250ce5227605480a30019226e32881570469226604d8236912b0d3c3c2438182960e02417c55907490e061e0802d09660d444118311070210e2416c02d096620b441781ae90df184415880dd0ca2043c316803503ad1846158825f0c221942406c5a10b4a16042c187e98a160cb23e9c02d10191e2601683c510191bde0dc85c68dd714d430f86d48dcb11ec23b834305d91b8e0dd87dc8bc700e41a985e28dc309f402181e08dbf15541c646d9838a222419646d78b120f9a366c58901ee107c1f343a7874e0ea42b482fe8d6b11742af46b3845e08b400646af81e6162443746a58432086c2e2469f86860e4234dc5890cee09a233ec0eb055a0992017c02f00dd03d61b8858901ea1e22106c271041a084433e468788a2152a33ec2a500aa03ac132454f845a09b224ec55d0721126624c854f093919de07b800c8ce309f43e9466f8aee1fa2326c5831129001632680048c57193431546198c9a1862307c64d0c1d181e32686068bf319342fc43258d4a0c92026c6a50099199e35286868bd71b7c2f546158dbe1852331c6df0ccd196e37286768b871b942e145db8dca176a2efc6e30bbd191637186628c4b196c31246338cb618ca31ac6e10cdd184637586448bcf1abc2f345e38d5e178a2f8c6af0d3517be357867083eb)) (q (ReplayFast.packedGroup 6 0x164444c854110c126364ab869293170b2c2da49378d761bb43f547d988e21f6449b4989895e06a24c3c65102ae20124c2c6f313071904402494d86d6105c2b285171299260614b82990f0925fe163839092fb13842b9858e92f7146c28a87848dd31ba42c849798ee2219a4bbc641046925d6159880f01b123ae06d88eb0bf925ce1b788ad810e0e32272c4e50fd500ae015835512e222b42994971894e0bcc187483b8946158c28b883a9127128c449483d8aca145c41e496f8ae218124b6c0ad071925ae1ff880292d3145c49d4967845215ac0cf824e92cb0d4421b478d810e0e3a346c78d0ec1177e458853f090917663468434807f177c2ec803e92bf15e44af496386ca0e62335c7470cd525861b7838a92bf15ec3c2495d88c2157a4adc57b0b5922561ab889492b3024c3ce49578c8208f24aac3bb0ec2193c34a8771073615043e0485390a603524a9c4ef0a591c3e406870e8d93024c11e46c7889e1da436986b908d518e611e86390f3917c624286c90d8e17c437d83990a8224d23bfc3c506a202540a083f90efd254631288a68b6b026c2da494f8a9618da42ac13f10a925361798698928300b44a0494b8282035242ac8551255252622d849a8e8b1d1415c49478b02157a48fc39108e6168a3ebc095080a1f5c48f49458cca0bd24a1c0970f5d25062ff80da8fbf07f43ef488b845a222a49fc22f01de09a23efc16d03951eee0ab873d0fbd16d62da85470a8a1eec11c475785ea139e331867888a3121c24281930eae0bd220cc38b071a007c17740918046024406d439f89ce11421b6c39d073e0db42e28418927b08a4115800c883319e420c85ca8b8f02f405d85c692771fac49cc7790a59131e26384f9126f1cfc377858e926b159420885ac9267163c3bc852a926313ac497c58f125b1d4c11a48d98aca1a543b8839911b216b2303c8170ea61e9a263c4f908d5039e12e825f098e039c303867e9257025409f8822925313cc421479381860ddc3d54225876e1e4a111c22504460032493c3b710e904de06f8137020d21261e08848924b0de4112855e9247010c0894919810e2462490c117024610d248fc5770db924762b58463033e125a48dc6b90e7a0b4c41449198302235a33dc1470571102633d8408922f1004278858c922b1a8416b49139046036c1c3802305ad2446229846a921f116c25a84768f9715a43e5490d8a261212485c1470b95242647380d8920f117c23e4905804e06540d648e791ce06b22abc7b30aae13b432d4903811a1cea480c5810b060cb209ec027027a036a47fc6a50cf123f62e288d291f7009c0a380da91f3051415948f790360e0c477c339081523a61f4843491af087c122433386660cc41c348cd8d5a10da0f8c53303e206a2350c023035d0ce61c183390709102e2e486a10815232628385a290df15f408c859901a920ae09c812301a9206e1b383d70705205e04d875090270d9c1f4840f07b5190e1b283690c8603022ccc57d0246166208dc5df0bc219742e1836907060e1419c82d68233046408d85b08c2f15f420a85988b9b15f414d851b0b5d155e3d9847105a2196a027c04f0e15111e14a88c4885f15f42a5404f809e1cd205cc6150329013e38d804f0e521c6404d80b9117e1c82120c5ed0c7902e6120872901721cb42be8719042e026c2238287051208dc38887010c6e18f43b885d3114e1c9421787310aae204c2ce85810b060cb41ad833708921ccc206859b8a2e158c2d6455789ba141427f85e707aa0cb2217c2370c7a17b439f8631095e13bc238846b0a6a228c2174447888e1c62217c2d1089e114c21744478b4a137410b809b0b4220342c085830e222264196863d065e14142e986310bda1cc442d88a703a612bc01381bb11d214d4217c44706b2199c30b40b98e520f0438c8217013610bc12085a509ba1ca41e08719042e026c2cd880d0172160438888990e62143431f863d095e0cbc40a86910ba618c40d781490e86008c2f387f284831c6410b8729013622fc39085b70e5a0f04120842f850e0a2411b87110e0218fc0a083f9102a175434886ad07fa035408383830e86037c07083650bce030427185cc84831ca438c809b117e1c842db872d0afa085c2cd85530aae15342c085830b2e0cb421787290e3209041e0809b103608e443c863f031e205440b481b8e521c6404d82390c7a235c2e98733114e0cdc392442f865e0f0438c809b0e6212bc11c863f0c7a1a4439f87430f6619fc11c863f102a052431e85ed0c6e1dc42a6855710f2063c217881781aa02dc15d47b389be1146228846a8eef02dc06a474386ce0fa41c142bb8576093a217c13b0bd207bc28d8533085e16ca308c51509be14b22cdc72907821c6410b809b0b46137405c8731095e08e431f863d0d221cfc414846b05a21514227845108a60e0c1f4867f0c32111a2ccc29d0b61111e11c863d0bda14b443c81f1032902e626e8729078215f438c8217013623d428385050e220cb43f783d50c6e18fc31e85e70252205434886310e0205240eb81d3006a06ec0dc8113021e037403c825f016a0a7400785df0b9617642e283691191013e027871b0e52111c2a985810b060cb42cd8283051a0a3c2cc87210e221c0414a88bb027e025441287330ca2194c32a862d0d7217fc2f688230e4a0cdc39884af09de) (ReplayFast.packedGroup 6 0x80c0e2854f01d605c4506815f10761f1c2c58708907709f410181c500121acc196854f01d605c450687c71402057c26e86d90526066650881990e5d0b4e25782d313fd201e31e85d10e7e1bb440347d985f6273a3e3c1c5045a118c0cf816f02ea042c15182588b77161c266855f093e0bec1bd42a3838a080c13e8009002208340f081750b7609f40e2820d040607840ba801102be056434082a3111615bc39681e509ba1c64394877381360fdc1e0898f0b191c3637685470d7611aa374c2b10ee6226a34dc4af1166212a2ddc00b094b02d408943138e8e1dc441d859b05e222120fdc1fb0a41086e2c285a281730c4c24f406d8172234a008ca070e6a0714101827d0436079426e80090d6601b408580110e162834149873103320a84390421b838a01b400882930216080c3858a0704fa00243598a0d041a057c3988721142e066625782b10ca21ae43a4880682bf281c39a4011940e1cd41168a030e3209f400486b3038a080c50686d9065e222c2b7806d02161c2c503837d02be1cc450b84af1262216c42187d90436004418385be82170664434406d838a0024359827d00da1b64132804901d6042c0b8870a8417145c4e3417190d6083c105410b84fa01b4445855300121acc36c87c10aaa281c1168a030e621c643998735094a042c1c882c70d35042e13e822d140606940e28265021609640e2827d04ca03ac00486b30db20124445854d0aaa08b441082c503ca07843e3834302ce0e2c12783c700fd01b61018a0700da09f400486b3038a283450a8171038a281c10685ba80db080c13e886b041e01b40fc8a0b0e1905c6101827d0f0605c4386812d14261ba44354a13840609f43c180090d6607145068a13142f1cc42758734942709f43c18a1282e309f400486b3038a080c506806d02e228560f284dd14270a4c39a8a010e6628462b8899e941f19641584a0d82ee1b840f3481d8562193c3b8857111611f060bb850910391bae45383510dd51c8e2b887c08e0f1c8c25687068e1b09f408746e18a021c32101c0090d660124021832d0b0e19c20b8c1c500121acc13e822d02e221ac3708049065a11942a78203141704b402a4a09882225e2503c0090d6609f42c285a3140b142c281832c940705d44d8470d8a120cb2384c7070e1a24dc3844a01940212bc254872e94031c1c25187088e4712bc259872293ff13ac23849fd812604fc3d749fb8a6e163a025c10d0222019402549f982ae1d243ea82368f8b02743524639812618e2359c27d01e6162435987c49237026c1c140998132246a450c08d114127de2e186138c260652496c92d0fd527d60c089b092af255c37e49f381e6043a3fbc7f7047913e627c879693e316c40f985ac93df18940d748458e7a21122a7c5870a9d27b62c480f304d12226269888893d71bcc2fbc659135109ae13585f7018125e63b089790c9d13de3798641132513962b884e50fd6164427b83eb0f0921a6116846302e221a24ebc6c108d925561fc809f06ca0ecc43146d781e61b5a2b3c4a70acd216e257885a929b15944a6488d86de22323b1c5690ec5159e1da8566805712cc015494d882225520f8c4af03e1084e2b1821280ef156403b490d8af625322f1c1a5009d0eae2b683aa8287050c2f146d9845a1b6241ec4a31079059610e8164838f14040e341ff8b1207fa409c57b10250cde22d83368d9b0ddc36646698ada275a0e3c177038d0da61b38369000a19a433f82f512191886310823493d318940d449e7839209b24f2c80f01a9062e0c582448483090429a4853877a214a34dc4eb0fb10e8e394836f0e550e861d183a1063907fe07b822f0016001c195869b03fe09b24a4c19b0ad625224f1c0ab00191d5e208840f0ead278625d8474929312dc4a44755889a15143aa847a93bf1ab44b2407787160e3400f807700192776208896493b70a242d249bd89de26f21dcc4a70a2e0ee24ecc3730721275e1bb80c3075d0d4e1a9843693ab09f4077811093a70b24167873a93a315c42d644cb8a2606f426549cf86f6157a4e6c37300ee0e42361c6c30a59272e26e8474825713cc3f5407f80fe04aa3bcc4eb07ee14b43bc858c8ec70bec3f687630749269e2b884eb134d27262938934938f13ac49d49c5858e08924dfc585044209ec134493789d624dc4df49c3871a2706053800c83ff07fc0e549bf89d626f622784a308d5224e2b188929377113c2518486850709ec141871b052a1c824dcc56d08221caa4c5c14b136504ae09580c6862f125c18b849e911b0f1c1c64829878612c44c546e983f2223234cc3ff0dd117c639e86b910510ee61798565077210442f8853f0a8a1a624dbc36f078e10624dac505065926ce01683c501b5080e0ff820302dd26c614587589323086c4c849af87da103c21a499987e626624d6c5430b1d16fe2df865d05a9185630a85ca8d0305544d646458c8a1a024d6c14f00a9017602f805d086d26ae2b984e90b1d26a60a582b8934f128c4cf49a587ee0f0443049a382960f041fb84348eeb1dd42d749a187de1e124cfc8b10a2e1dd24cec7490c39266e1f589998aea16424cbc5910b1e0cf41f58678932b024c09f88ea932708f411a80970d492646045823690b713ac42d861d02ae1ae4447c88f0469218604d8861131f1bcc37686410d1e2112430c09b0faa))) (q (q (ReplayFast.packedGroup 6 0x1cd439685650e56158c39980610e1614f42b082550e4226940a5872900ee0d4c38d889b11c10d4e187873500c21c2c12a87210aca26941d187290ac61ccc395853d0ac2089c3468087071a0e441e487250e3e1cc411a814b0c7e174435686530dda1d8414b82990b520d4c272471f88b60b942af858707cf162419640778e5a0ec41e28725097201da187c30f0ac2018438585630e661594395871f0e5e1c941e1853b0a6e14f412a87210ed21c6c40b82950c6e18fc094869104be207c38a80dd058e1cc425b87b5119e107c1ba858307cd1da6030870b061e15842b187330aca1cac38f872f0e4a0f0c29d853d044e161444c863f0d22207c38a82c70e6212dc22d87b50abe0dd4467472f833612e41e5879305f61fe424d846108c60cb4397800c8e3f0c3c39683c10136018438587690e36089c346430f80c21c2c12a87210e5215941d1872b0eee0f1c4b985610ac6162c38f8733061e22fc38d430f878e158411385850abe116c39884ad061d1dde39680610e160954390814b0eee22d438d47778f3e1ca2346c0610e160954390814b0ac61ccc0cd853d0ac21a3411b82930c7e093c40a87768f3f018438582550e5a15842b185650b161c7c2de879f01261c043e3c2810f051e7e030870b04aa1c840a583c50a7a1a3411b85a913be18fa3c5c38b003e0e323b4c2550f161c82310c45b11ea2302307c45b0ed1086e13f821a87bf0f7c2af45398c7e024c30740618c421cc429b853d126215842b1856500c21c7c395879f078e1cb41a883b1034a188418184c1005a1cd439884af06fa0e8c39987c70e4214e429e882f08da053423582c70e2213741c882870b46021c2a985810472230431f82f10bde1f4a417c3030a7a1b0435f86410bde08e41888087058e217a3cfc56500c2188439884af06fa0e8c187c5390a7a0e2c187838c8e3f1cd41be83a30e561ccc39283c907561c7c1c5430f810e0b1c3cf407780ee0bec187462180c215941be83a30e561e7431087248f3b0f2439b460f902a1e72218c5d303550c3e3be824d093507c61ba86d680c31f1c2b285630a7614f42b087210e661cac394809b00c21cd4187872d03e21c4411c863f0c7a1a442e9873f118e1c041448431029a1cc2218c45b11ea229c39282fb096a23020f8c7c70e421ca40308735050e20340f887311192161416185e283e31ca4187872d078214ec29e809b047218fc348891b118e1c0419c863d0bda1cfc2e9881500c21cd42b2872b0ac61ccc3e387210a7220a4257872508d61ecc26e81f101aa02dc2d185550b0616143e58425029e178a0f8c3c10e86052409d843103e21e12187c0610e6a1f1c39085b71156026c29e823900c21cd42b285630ac218f42e9873f029a229c398872b0e661c9438b82fb079612d40cf87f90f26003446782e30f69053629c84ef022f12bc23540618a7a22642e886ed0b161fac50b814d0a7a22642e886ed0fd613742b2872b0ac61ccc23480610e4a1c5c3c984b5033e003427982e30e22060c23f40618ac61ccc22d853d11321744376880307de1fac19e84dd0a6e0eb429d809b0c7e1a4442485ef102a15943e3802d0786208c06b881f022e0b1c030414d8f8e14ec04d853d113218fc34888490e5a14dc1d685d10dda200c1f787eb067a13742f788150aca1cac2b1873307620f2c40f8725058e0b2c01688230e62035c08b845b00c311d4250897d0cfe196c3078665029a0be4030830e8f8f069411887c5855e0962310c02d096618823b4c53b0a7a026c44c83c30c7e174434886ed070a1fac16389ca8e5f0b741ad831a8e4f22f438d471f911a007c3c982fb05b200343fc832d0452118c4a346218a7a18840d743ab8e661cac1d187290e4a0bec03b875d07560f7c2af838b0e3b0e3400f893c8e2f1ccc395872510161cc203bc4630ab20f2403b87aa8e2b0b2c40f470980420bba2cac4f10b291c0e054804702211b6627884070b2918563e2823c832b18540ca406980d20c72368c5410b351ace4a886db0a691a060bc81850cfb0dcc00646138a2e12a42a7c4f31275148e2e1851f8a36184a252c18110b905ee417849e803305ec00c81e8841b19043f7420b8ada1d72104c78f03a5080e3a587ea83f31d044de41e1937a1aec36a84a3033313bc3b4417185621d2c3d4415f8f8e09f400486b3038a080c506822d0cfa05c450081990526222c2a9815f02ea079c0b784dd031e07e40f086d10e8e1ccc3988563137507e629681e18a2e1cca0afc15f04fa071410181f90cfa0ca428f81e103320a4c445856f00121acc5068171002228042c587090012002c05a8209026a044a104c209041a1c541058716841b1ebc15c86510e92163c275809b0e4d082638e82a30e3d066613e8203038a19f40b881f90652057c00486b3141a147c0f0858b0e12066438e89a70e3d028611a823d01421a920f0c2a1038a09f4101820d03c205d40b380110012002c104868109490a8e275869a83330694500881d033213ac39741f984fa002435981c504060cb436c84650b0e0a8c0f284db03f21f1c29142a384fa080c0e280090d660cb42a780eb02e220ec42d82a30e05216e41d885b04fa002435981c50406283425782a30e39216e41d84dd04fa002435986d90526057c42d87c714221c7a42dc0090d6609f415086d890770024359832d04fa) (ReplayFast.packedGroup 6 0x227426e85270a4a243c23e8725058e15ac0cf83c306110336399845b0e3215c431d870105260a5414b82990e3623c41108279025613cc2b589ed0dce1bcc37786590bda19ec15c85e90d1203342508531065e0cb42c38889127e24e423b4531896612841ac85310a2216ac4bd88a506ce1cac1db88d8819b1bb434786f30c4a24a406681ae866715c401b842b0e62285c25780d10c320cca413c0470019153e41387350e16145c2b884a90c76153c45d88f18e321c4438d87790949209e39a89370e611dd604d8775104d0ed61da88268edf22c43b7883c83170884136812d000e002c03c818a90b3161413d85a0901f24ac40788f2908717bc186448b90b2122a3bac9830d251a0e30e81aa827304e448545f1895e0f0c16588a70be21872199c775056e146c09c81470666269c1f7858c8c3312bc32a85ed0a6a194435c89110ca6187c2b887750a360ccc2c683ef122e145401b842b105a19fc32d86190d0624141ac4333895e00dc21586f30dda1bbc32c86250d1e1aec2f682b7122214d409c8147019a06540d640d189d615c42c786f30cb20ae433d86ed0d761a3c3128299052e12bc4888843019a01b40d640cd81a2033419985c091df00b40d645c1804e17023ddc9ef0db50b361e188610802026c3dd82cd11dd180e30180d491df1d244be88fe8e9712a447746dd852e0a644d0463b8eca1d2c36e434d869a18ea0bfc17f02ea00322c8c3ef0b2123be27786c68f9305e43e4406581de01944ea8085009215541bc89e2806f00dc39648cb913a1c023bcc7110ef21c0201bc2af06fa00da3e3c37701860ea23bcc15f113900de01b873507ee27ac401448787ee15c427584af0b1a1de437885ab0d5a268a21cc20102d1018e4f282b6806f00dc396405f91de211a01bc487006e0a3c380828307f202540a583c111f2017c32b86ad0296018a02fc6530cae17fc356805f01b5018e1e084391196193c32887710e7a0f04423833300c51c3e2d085850e1d00de01b8295117e1c6a01bc0370e020fe404a814b07821f1c47c864f0ca2195c3b886090e7a1ab40848387108e232c19d803900c51f1e2de874f901a1c4202cc2530e1500de24385bd101a1c440a583c1056e193c32886530cae1dc431685ff0d5a232c4dd88f10f8e16942b7871b09ba018c0eb81d3006e01640de81bb1206036a2eec22706f601fc43589671132072a243c5dd0e310c3e2b6830e83df07bc24345dd8e9e1c82262c5050b45018e2d789650b6101062b8814b132608f42ee88d3012e19ec013864f0ca219543c087710e92200c4cb83fb1356131402085ad085a018a001c003018123fe0ab89f9046e0fbc47f49a18ae2026c40287af0ba2051c3768803122e25f44d047ad81361eb20fac51b03e926ee1fa834f0871259620a897a91cb2114354476d8a16168a3a7c7290e9e1cb44d287348e9f1cb4394874f07f21cb40a588e50e36246c380474f8e5a1ca41e0809b0296211432882b88d0315542c4858713750e3e16f87fb0d020e3a2efc5170e8e1dc42ef42e785022592008c01104fa15742aa837106e6003413382e703920cb2096c267025a09b21ffc463045a1db20a2c14507fe1d3a23fc2e308fd1b4628b86d093ff25ec4af85ae93cf16cc2d8857b12f504b609680f891ab145c46a82b693c708bc07789e70659076e0ed85a293bf03bc08649cf86ea03e24e5c57d0e35017e02f84388f6312d422d87b0938f0b1c22684748d3315c434c474f8e9e200a4dec8b311ea15542c189bb8e4e0e4200dc01b05dd269e2b8891712f5216e117885a931f1ccc4b9c4ab0e492596079810c92bb08843b649518a2212660c78498928f03bc49f8555010924e60c281790019216e1bb885a8da31d1c3b884870a7e166a1cdc6d1073510661b8841883fb07f4159412182420e6a496c3e306f51eb63d682b0923f0ffc4fc48e9910625aa0d1c227034523863d682b29197103c474466b8cd60c3244dc40511351bd638d88cb0dea2382422c157108907f632786510ee2055c3ed823480bb01740d741a383fa068a48dc281117f161445941fd849e05b413341a3849e099c0fe81a28d3310440a2869890eb0fe404f887484ff09fc46446158c2a08d2459c5bd0b4122b62b886989157011c089489b813e15c41d685491101083610686f28fa31f4444cc56b03420aac12748858fde1c6a187c22b06ee030c187808490d716044ae479f923e23d43cf480788c6201a3e1c0ad0f8521a605380af0019216e07780849093007c23d483b803e11f2417c463093d13d627a803d03ad207e175818308f92066467890e8feb11f428485010fea0cb2403c19f09351f8e49c858e8fa704a43ee479f8b061c9a3cec4dd1259049e05289e280cb0434088812700ca05723bbc36f10311da61bb855e8e5f0f1c39389608e3b0dbc1e3855f0e3a2582393c2e506591c5622f855e8d1b201c11a460f85c20e4a2d4c2e5072112de354896486a70dbc3ce430f8fc60ea2174c50905d10b9e05582e707250ba60c182e908fd01de00a839280c31584030870b0ac61ccc2b2872b00ee1cbc392830f0e6a14ec29e83530786226431f86910e2a1cc425b860e86a70c3c030870b04aa1c842b2872b00ee14f439483a3078e22b411b85d106a6194c3934353844e1cd42b187330ac2174437687eb07161c7c50b4077861e)) (q (ReplayFast.packedGroup 6 0x68432786530ee2187c2d885af081a144406488a70e49032617d83cb02f50266046805f008a018c38d857d0ad600dc412880f0c9e1c943b882fb079616c42d7840d0a221b3c1d28559049a127a031c71b0afa15ac2408037085603342c5837d0e560edc1b280630e02178c09a8151056e07ac0d0864f0ca2194c34a87710bfe187c2d885af0836144428a80990192116c24f854f092d032639e873111ee12bc06481ae81330edc43680d9005a009c4574063876e15f409f8825012a018c32786510ca602f43b886090e7a17fc2e685b10b5e04f420b840312f60e1c19d8108808b017c0468037043e03341be858504f60114033c0f9055a0aac02a80670e0205442d184dd040e092404c8725105a0cd439840998ad60d7c17d83cb0f2611143fc849f0b761564231800d065a1eac16e80310741019e15585850ad603f409f82b70ca617fc495872505f60f2c3c987f9025a168c2c2820709a60cb428587df105e072a022c0cd04f6161402f856b011a00dc10f837d0e56026415682ab00aa015c0fa870102a2168c1a08207008a116c467895d05ce1f041ee889d00ce11140cf831707a101160e7858504f6168c26e856b043e0df4398882d0e4a011444e80a308c6067c2dd895d0a1a0c9c1bd404582260434022808310d614320fac0cd04f6161409f8095056e1944329873d0bfe24ac39281f50f6212d44e2871c83eb0edc09f82b70caa17b4328873d0c9e1dc404a8063017a03343988927095e100c2d1851b03b7137429640998e560edc066827b0b0a017c2b58481011a00dc10f837d137e099c1da807f010606d4380824f0abe04fc04a818f08b60adc03187310caa02f421881f50131017e399805f11761c6a02fc733011a00dc066858504f6017c1ca81db055a0aac02a82ed05ea1c042d18335919e107c0f842f584f6161425485170c750bb602b80cd04f610ac398874b0e220bb4380877902a2248a176c4a90a2e04fc21882b70c9e19542ef85ed05ea191419a41db819a09ec10f866b08cd017e066827b0b0a1ccc2548517011a00dc215872b076e076c15682ab00aa0bb438081510b460d0426e874b133e14b439886d3119e1cf4173808700bd0d0638087110ef2248a176c3b7095204fc04a82b700c6235432783970bbd076e18080cd04f61ccc01b821f034a19ac25e82ed03b5023614a871b0a6e0a4c01b80cd011a03e613d85850ad6087c1be80f908b6159c3b4895d048a0ddc1ba80b3119e20ea07cc27b043e161413389bf0ad61cc407c8701127e27b42d184dd1112081c19687c706820d0c3ef882d0e4a0bec1e5849f063a118c006889d002e235a07cc7310ad603f4218872505f60f2c3c987f901f2031409786ce886302542f8408d8a6e15ac0668585043e0df414989bf0106157c22d807f049e063c01b872b076a02343804083810624b2046c53709020a5c14c8731011a02621dac9bf00fe259c13d821f0b0a099c2b5893f13da227429285dc813312bc4f48095095e0d941db86930d3a1b6c19c83830c220fc429887850c02009c218408d895e0edc01682cb035a187431186250e7a02642f789d7076a0c44229808d06aa23f229bc2950e360a4c10f80cd04f619ac06682930a6e119e13d8585034a15b40d180c3018a26fc10f87330e621d2c388888b10fe05fc233800d048a257405489ce8a6f0a4c066827b043e14dc335c0cd0b0a1ccc28b84a90ace1c0431dc5a309ba14b436d86590ec9159e2c289ed098a23d419645378a6e069418084bd0ace1cca298c36511f60ce429888af0731159e0668293006e076e13d821f0b0a099c4df87310e4a1d2c388888b101a159c0ed885c8acf01e4006801f002a0c7c21f83208a6f14dc399453d848a21243724537896600b439589ef0acd0bb639983c3096600b43958731107a0bcc165866a819b0b34030871900b20b342b187330e6a14dc29e837d0c761c04066871b052a0ccc15887110c9e194414581290e92097c3ee89fb01ba06d426e8a1708b60604381890f08fa20dc17640cd859a14dc39a863b0e02090c12d80cd06661c443bc80d1090f05fc42e40d18186216a066c2cd0a6e1cd431d856300c2034447880cd09e61e02068c2cd0e6a158c398848701a11da62b4845b0ed224e238ec45b04f61ed423d88cf03fe24e2201c3f1080627fa1b4c36506d116ee23085ba89c715b438e44cb89c6132a363c3b310e90da629d83688b770cac2dd405f8ae2017a292c27d0a49128e25186c68fa3089c3e846d18ac61b422efc5630bbd132e2bf84ca8f9f09f44ef429185222032117c22f128d1f1e148876c8f830a044f9476b844e1f3a381c28b0e051c1e22f87c08dbb15b43e34689844e226230cc56b100d0d16181870680370d1400d454f896a0bf223cc56b0e650cd62968533066a0d62197c6410c290b361668734861304fc04a80d4859b1864197881d0e66026c19987110ae20c240cd856b130a1fac26e84eb142e11e43b582c70a2216bc37c873d059a153a30cc6dd065d153e11287168a6320ac40d87848a4b057c133893f038600340a888aa86672024095432f8612094c38c430986121cd202fc5790af6150402f430986121b743d643098e6a1c2c2a783330ae218ec01b842b0e321ccc380845b019a0ac432786510ca619543b887490c6a17b42d7812b0e22060414588d70fd6) (q (ReplayFast.packedGroup 6 0x1c640e580250ada000c19a81450e361cb41138098804b072c00282fd12921ccc001881d0e69000e00281cb0e6a1c9414982950e36089c01283950ada006439483a301321cb40a583c504a61c64148870100061c440af83b5024e16a2001c3c502960a6406685f70de61fac40189ab01660cf41f585f91286215c00182dc819b0a5c14c802911a617a427b80b38fd6200c1f58102804b072c00282fd12921ccc392872b04860a5438d822705261cd4166872901461c641dc872d01a61c440be80250e0209f40af83b5024e142402488370a4a098c088402585e60ef4149813f0126009406d82330bf617f42a385490d2a1d1c3a480b307320e743f584a10b5602dc26e87a509150096049813f05e6009401482ad0432115c11b86370e8e0332069c2f3077a0a5c06983a10d3a1bcc401810903a1034e1de899500520cba051c253000b072c39a870b000a1c6c14a80a9014615b41c0871101a61c041178719008a0ac2069c735052a1c9401688250c9e194432980450ee21d242ff86350e3204fc1b781cb0e6a1c940a287eb0e5a13741e3896104060e3416387c9010e128406980b70efa0e9c178840d0616149c2d94381800a1c6c14a83330e69028e39a80050e361c94385802d04860bf4051422f843e27d2051c2950ae2028a0e8c7eb100626ac0a3c33d0811028e0a388bc800b1c2c15780a30152001412c407182be09f408987cf104d001611381cb0e4a07442b680990e5a00143b087110ca612942ff80871315001639281cb044e07442b680990e5a0f1415886530bfe262c00280870e02034413c89390eb1001609f87350562194c30f85ff0ca21d243168725005a02444ba80db00e200120e8c72505fa090c01687350ae20ac40a3c64f0ca61dc430f85af0a220322081c4fd09d219fa064c1af034e128424c898e8153006439440a38e160abc051825903960a4c1138725005a02a4396814b078a26a432986570bfe187c356898b010e03242b6836f1212263c38f885e81931c944ee872a8153072c14980d70e22089c05d8701015215b404cc3c706de2584064809881af129413b80af014e21fc006870707ce222a05dc0ad04f21d644f68939045e273449f85870e4d02a6392872b077a00b439a813f10ae0ae405d86510ca618b43a485ff0c3e036c04880058fd6200c4d5899909fa040c33f8005034e05840e840a3855e0964392872907861cd4149822704b61c2c01681cb0ae208c442a870111e209e41c08135028e0ebc04380a3113a02a449c845f0e5614f42b684a106ce035c37989ab0fd613f44c040d78bae189447380d686cf0fbc1b38880875f09e446b89df127102a639483650e4a1cd442a870103960f0c0168571010e028c44e80a9110224e422f86e507de1004250898113de1bcc4d5438184f20f0c385802d0572215c32980b70bfe208c04388d7045e24e2148c56d115a0e0420680b7075e00dc17f41cb8e62072c12987190e6a0a4439243b584fa089c43e89ed06590e9614b87a90de60e8632c864102720ae21cbc3bd0ee9072e38587250e6a072c398431784f21d6204cc099062d0e06049860312d5011619a804486f716242af436b8b121c9a1a0c45509090cbe14b829911a60cbc37987eb1356266427e8784866b04fc04988e2808b085c14a80610ae2193c32881290ee2055c3a4825f10ce1d443f587a7023e0f640458044862f0dbc3fc86b50e5d0c1e25384a90e0904e64c9813885eb1964320867b1326234a176c8b70e350b9e149829500221c6a16ec67913021a942e28029011608ca059c06101b608cc2fd85490d2a1d1c0598398855b0a5c2e388d30d4a214a148c4eb095a1fac386868c84ff0184504420982ae264a008c0110411092609f809311c108260af81f484071e2c4e141f5871a1e2c052800c839713ac453899d0fd505ee27582030ec904261eb836b073103e6285850308320cb2073c58504fd033628b84a70909032638f82fe8043008400640b38b561212036c29700d902662aa85870b120236393838a80e715c4257893109d6151c35e87ea80d30a340bf824480cf12bc27782b10e9a11c2031c4ef0ca2194c32a86b90c3e17b423881af060e14d2022c33d01cd0066022801911b61c6a022c01f0e3100de2b5819b049d006600c801f0f5a1c6200cc01f0032018438c4019852601140668585003e00dc38c870101360a0411382670ace06d439887c500321c44277820904790066140822713da161449f867102be149443f820f001a1fa400c405f823a01cc1354045803e1c644c38764803f016406682af008a158429d856304861ccc02f801f0e5a16f41c087610e4a194417d873d0d72231c380828f05221c440a68731096a188200fc05f008a158c39982430aca03342c5837d00c6007c2f1813502a20adc0d086510ca61ae430f80670e220534453871680cf05440d0828f043e2034220843d0dba05fc122889d08c607040b7401f808a033412185630e66017c031871b0ac2087c0d2858b06fa1c04412880f0ca21c9435c82fb07961e4c3fc80670e620534388828d101a05fc12280b3003e013c221806880cf24e440c4063843e0df42c2827b00cd017e02285630e66090c06682af05260a54141871b0b0a03e44594045811a00dc066858b06fa017c2b580450e3615f403180990e02178c09a8151056e) (ReplayFast.packedGroup 6 0x1c4405480190e5a0a4c14a80410e36004438040298e6a019438c801f0e2202a400c872d00060abc1d883c90e5609fc34c809905320a5c380871b02be09f40648227024e00a4024800d0222044c00780eb02ba015c27288d30de61a944bb406581a21c4410f80650e6a006439680a9017605143b087010c9e02b44d8877102fe1c8c187872a817703443888065015203e439a407787761a62032c0a907620064396873500060f2439586990e0202b410f80d10e220a2c4d8817f0053006439687350d321c04157809900ca1c6a00cc01901761c6200cc003015200a409582df079a006403b87110fea060c0bb800d04920dcc0fa870080ef006400180a90e6a0f341be857101ea1b9c37987710cb2190403b80e681771cd4014800301520f342b880bb1172029e39987fb071e029c49c412b879a156439b40198152000c1e6812b0e220b9c380873505ea1bcc3f58803067a0062095c0f505ea1bca085c1270ab21e6a05dc2950e36089c14987350052000c05483cd01a602ec3888701027e0ae4082c6550bda13cc39b855906e624e43fd87a10ef61cca07ac12b0e6900a6398873501ea00a2038c01102be0aac093815100e103d6398873501ea1c6400f8711000602a41e680f985260a5438d801102f61c0207ac7310e6a02a4068871101a600a2073c5af0b6615842b185650486103439980db874621ea069c003079a0a4c14a871b04ee21fc069888b0aaa162404640d384060dcc434848681a31cd40b887350f521bcc32c80a90ae20a5438d84f9057200d409a813f0e0202b413c8112819b1f2449c847f001903261498295076a1c6a059c34b1199028e4d4879103a502462aa85810b0602361c5808985b20cb203bc2b30a3604e2035c2df06420c6c03580770065018e2ac84630405016604c871a808325ac0498882806f1ee402040298ae22024302401f874a0cca00cc97d0eca266432882090cf1000e00c871905da0064001801f005202a401b82af117d00de2c2836f078e22342d1838b0f160d0c4db88cf083e1b340f880b08053006438c82ed006e0066129805900321cb40a5801f072a1c9400182af0e1602a403188bf0e360a5404488250ca600a42ff8711123226ca044c0b30e01018e392870b005a016400c872d0296000c1578731096222fc38d82951065016639280190e5a000c00f839504f60a0c146828f0e361c443808059005323e432781290ee200bc32985ff0cae15f41e2814b005a26cc048814310ae0224014402f8afa037c20a87db04bd00a613580c1037217d412e821d0b850066001801f072a006439483a3078e080c017802900060064394801f072a0e8c1e3896d0e020e2c10189b700360ca41a185a30aa615342c2871b052a20943278771118a1ccc031871102ea079c0f4816d03f6125c0d984c080c7007c1ca8003005200641d18729078e25b4380838b136e0d0c2d185850e360a5441287250e6212b403180588053000c00f83950052006439483a3078e080c017c08d08be138a014c003051e1c04146871104f61c6c141801f0e6200a41b783c707160b1c0018283051a1c4403380588053209432985ff0ca21cf432781290e6204fc2be801f072a1c9439483c30596025418480db070a00a42a4825d04be06e402f401f8146007c38d802f05fa22ec4a487328147007c38d80a30e320a5417e87250e1600b445e86e90ca6144430f80c8816702b44de40a3803e1c6c14a87250562194c30f8253114e1c2a00fc003055e161400f80a31165007e0018585005e007c38c80a300321ca42d085a3119e0dc406680b305621c0432786510dae1dc40ab840d08761f6c4388794819b000c01780a3003e1c6414982270ace034a059c2490e31028e00f803782fa1c6200fc0030b0a00bc392872b077a088413d801f0e52039c2d188cf03fe24e400282450e02021c09f82b904a6194c4a0870a805f1cac017872d02961bd4395802f0e5a10440a580cd0e3200dc0fe402f819a1c6417687250e62000c39580b3019a1c64068872902fa12b42c285a309ba168417e8227040e00dc051871101f2140c285860d088210fc21d832d0c9a03d407b80dd01e60154380820f027e024c50782b30d96194441e86090e660414085800d006a00ba051c1e105621ccc23c86510336073424f4037844e1c9439880030e5602cc066871902fa12b42c285a309ba0a4c134807f006e028c399417d8006040e14080d393fa1c02068c3970e49033612980b381661c6c2be829504861cc4392870b096200b417e872b09821dbc39982b10c9e194c3b8861f0b5e25440d640b38006090c39887250e1612c4016872b077a16140598719132a1c0414085a309ba229c30d861d0c3e1a5435c86d508e224443d9852d0a6a0b3c16483050a360d542e3836c8167000c2c280a90e621c9438584b105fa1cac13d82210b46081c26084dd01461ccc23c8619092a21a42ac88d707221a7c38440a3907a145c361409991a222f2046c5550b02160c0464025812623aa002c221062d000e39a81cb000a000c012839501461c64066871102fa006439483a301661c0404c871b008a085c3b0872d078e07d41c681970452117c043816f046e06d43e986368133072c066871100321ca40598701004a15b4113815f0132049c068800d05d6217a066c73500060cca059c7350146))))) (q (q (q (ReplayFast.packedGroup 6 0x94c266824a85331b542954009801600240584297877a25c2085c09b06ca08944e3810a852b0bc442140bf86620b5405f835882df067c0b74293914e18740ab8749135a08d2148c45f00190a360cc855e85170f2410440118022037a141c1fd08f208a42af42818502168a13fc2a504d1057e00e80b0825b002c0e2815f0259034e20880d284f711e4127427986de07ec2af4119882a046421a42778126252a036c57100d9028e0518732834712040d1426b8d121cca131c6190e65097e3e5873284bb1d8c39942598fda1cca129c8c10e65092e3da87328493259c399424591b21cca119c7930e6508be19b87328443243c399421f923a1cca10ec7fb0e65083e405873284131eac39941a183421cca103c4930e65067e0cf873284070bec39941ff8a3a1cca0fec4630e6507ee2b4873283e312d439941ed893e1cca0f3c4970e65074624d8732839b125439941cb891e1cca0d9c4910e6506b6246873283371184399419988b61cca0cbc4810601062e24084bc82ff120417f417d890212fa0bdc097047105d603c811e82e30f0c430416d8542089c13340658de21afc03241678d22211a0b2c287119105862ba836682bb19043a841518eb61d42036c99300d9052e2ba83eb0b190516279853482870fe43d1413f8b16178a01ec68f007900be14e802e827323d417581358ffe0cb2095c6e1120d00960a08024823f0f8441c410b80c2085c217410584761e3c0eb40df8afa097c3ee80df01c21bda081c2d5037e18ac33040f989f6075c19d847081eb15542c185810d3e0cb2073c5650d2a1dc41cd40dd8a32064c24440db92fe11b206bc4ab11dd00f6355803c81a7050445640d18b0e0daa064c351125102fe32f86848177161c2af40b9853a097c08f85b08153144c1a040a38016118c3ec4099853609740f685ae80ef08ec35d8547022d01c6193832b0a1901b64d5899680d31e9c3a9875080cf0d8c3cc40658b1a14fc08b40058aee0012031c21710c501660c88164808b0fe408340378dc21c42014c4d70fbd007e2008594803315d42c84011843a1b8a002c217129e1d42001c029000602a40088353003e1c641578003000a02a400880190e5a1cac04c81030e35007e00f8029855e000c00280a900220064396835311661cac2c28058803f0abc00180050152004400c828f003e1c0200cc2df079a04ac39b837306e2233c23e89e112720962008c0190e5a052c00280110e020abc0148719116a246c38d402980221c0400c872d000a02a400182af12361c6c04c872b07921f0a00cc005015200443808003079a00a400c871900c200dc2d180450e220b9c03887c70a061c6c196857d042e1e5404387510c6e04a43b8825f0b620374206864c808b001400180a900520044398870100321c6401b85a309ba0f340f088b70e6611e438d876b008a04d4031837306e20dbc06384290fa20d7c222406387fe07d2022c2b90f5e194404381570d72213411a82c70a8e11ba01bc00505020bb200cc003000a02a401483cd00221c04398821f051e02b44b682530eb2168c42687bd0aa20dcc38584dd058e0b641708069001a12bc238850d0e22059c35d84cd0daa066439980b9123900463988011006e006201ec3bb0ecd00de00282af0b7a011439682af0b7a00dc054837d00060c0c277825313521c2c32786510ca6195425787710c5a1ae430f85ed1146028c0eb8471029a06a435086110a5a06640f68161007a22a423c806d13ce16fc1d580bf1299007e39682af0b7a00dc002813f01520df4001830304f6007c38d872b0ebe15b41d540458e220a3440640378152000c1e4872b000a04fc00f80990f061c6a00fc005050609ec15a88d10e350046008801993fa1c62008c7310022087c0018005015200a41e6813f056e19542f680190e220a3412985a30e161374281850b095e0cb429683710a2e080c399847910c9006609f873100220adc328862d0c9e1dc410f8003000a02a401483cd06fa007c38d844700321ccc23c856500c60e8c2af401f8e6213bc0e780fd04f6094c385806703a60b1c0da838b06e2062a00cc13f00220adc3278771043e000c00280a900520f34215837d0afa173422380e70b621ccc23c8511081a018c2af801f06e6106c00c891d10d2183c0064029879a024200fc0db0e550066277813f056619542f684a1097214d438580670e8a0cc42e04011843e02a40028293052a034c141871b0e221614277876504ce19440da862d03a5001600280290152000c00882df006e1c0400c870b09761cdc0858392803300a438c80a90006004416f80190e5a052c1be801f0f5e0e8c3c64037800a1c6400c873500821cb2014c7190e6a0064396814b015215c400183b107921cac208827f05ea1ac437986fd086e27243f5401f8e6a0064396871900ee09fc030814b006d0016054800300221cd400c872d000a1d8432787710e460d4c3954005800602a400880050e6a00643968293052a1c6c06b8711020a26a2002c0a90e6a0064396800307921cac121841112f202a4001801105be0a5438d801f0e0202b400289d91271007e00c872d0152000c1e4872b00ee1cd2008c0190e5a052c054837d0e6a1cc4032871900c2007c3888029017609fc159814512f21cac1d180450e0210344dc871b0752092c00840bb80521cd40328719003e) (ReplayFast.packedGroup 6 0xc2e10181ec85df1374279847d030306043884185830a07c44084107856e1cda057c56d015d038e3c283ed01c6041c30585d104790486254851706a20d5c1a786950e8e1dc405682d90da216cc2d681930a7e15042bc895f090a196c090894485b312a428b835106ae0d3c208841508a21154454875701b90a1e279892e819b0c9c066828708f505de0bb871085371fbc3a98738850f060428740cd924a03320fec1fd00190a062ec86c684e3190440b426783420152120c45509950486209812081bf10443b88695126a02b42d985430a82037c1cc41f984ea02420f9c457070107be0cc829a82e7094c26681cc82730fdc2c6413584e21c4208fc55d0aaa0dd41bb8267111600340e482e9065903d61438710815f0b9c3ae40ad881e256a046c1f303dd01762aa85810b0602241c8404b8e52006c38881730e421c940258289011a017402782df098a23d409a832d024e0dc4141408d8eee213c1b789010506049a02ec7110e620a24048872b00ba1c6c046858506520b6415080ad04ce09a43ef807f04f502b611681270939023614489010b461434269816c80bb0eec20884ef00c2085c3f786370c7e18f41a081290ee21ab42e9873f095e026405c8989122201740ca404b8512145c392809100961c6c10b857d03f21cc402782df098a0d4c09a872b010e0cda025c5850502078439886af119d006e394801b05121c8200dc7210036047c388804b009e168c2628719119e02b405783710ffe088c3cf87588097012c1a283510e320d9c39884ef0d65012e12b871880371c8408f8303048203d402585a30aaa013c1c8801b0119012e18180f506860bbc09c804b11ea04d439380f1001a1e541b88597061608a62b68228826b23d409a434386860e1434f42ef860601c428682ef07370e441c2c39b07250bbe269830301ea165c00d82ef02260444003814f02da03ea07ac5a501ea1e1a120c11f0e220e140438731073a013c1a885a309ba090411e439d89660d021c2c3850e3612b43f7863d0bda13bc3f24385810e161414084dd06a212b412082390a8e173c235411f8e420ae40ac83850f0615542c08583065a169441a869f068e0bec052811f021d0e6e1b7830a872f154c2d0409185720242104c1fb04110e3e0cc879d0f990e361b782e707190b5615b82d4870f013c2d0428d809e0a32104c36f079208220f2c4c103c908a61148714870b0ae42d043058db20c120bdc4eb02f50c164cc861512fa19e205dc479017508261018209060a1d7205dc19b01750c16098830482f7264425786b90296045c23889110b7e151c0bd438183221eda0a5c4eb0966055c35c87491322244423887b30296274a1b6c5730a261f8a1b5c36507661044122401392de1b9c37986ed0c661aec009436784ae1c2a069c3bb01a50d6e0cd84da86830cf4385416788221b4206fc77101be0bdc49a86650af2196a06fc5a70a96037c26484e705ed02be0578138829b066423b40df8ee21a542088545073214fc2418934817f0f041fb809b09d601940b3877280b717b439f8471017e14d201fc2a504cd004e3b881290ae213bc2578929098e13e40a6839f122203e4238893b0a8e151402d85cd002602e44bd803f01be03841f985ab07b5038607080e30e75079617e81cc82b710e40f2415382a6056c02a42d586e21cda12ac8a7113e1e2211dc2d50cbe19e209fc475058e26341c3412f818619a4042812f0609013e0d880098476013c12a8009068216141ad82bf027e0d9c049809b0dfd0d9e2b1871b0e521c0410b83c107f21fbc0a0802512aa211431f80270bfa1be42ea80d5008a173402f436181361ca215fc2510e3108ee128871906822404117804f06b6095400485850e361ca43928217013604fc3808539047504fe09f89da809f00242c28255034a162c15f804e86bf001c005818684ab0954385435b857216921a0c5830b0226d209fc585027d0cf612a81b086770f0c04f835107f20cce47281428363000c390413f858604fa0bcc00302e7176c38c408d8586044a004c5830b02154c393808d0b02160c393855502e60e4400480fd82f22702004c0fd0e32000c004872082e7155400e839081fb16042c187270aa605cc4678474816303f405841738b02160c3938553036202364da847c801305cc2c085830e4e0ccc004808c82e716042c187270aaa0e440b98333011a021c476870a82e71c042c085830e4e15541c8855302e6233c23e417382e6049a004c0fd0462002431c870a801316042c187270aaa154c15c8391065a0024282847d0b4a00741438186811b1c942c085830e4e15541c880870ade07c404683530e56145c19bc95712690cd604988ec8667160c2c08553136a11d2198c3dd07bd0cbe1f183e50abd0c860f881990f99024604885a080cb13ac03240998afa026205cc57d01710c6e2bb8930800b0184002408d856e023206ec4a901b9024615b8090862f10ac2dc430f88560f3a185c42b07a50c262158360860b10ac21243018856109a17fc4450e590bee224872c85eb112c396415b82b61cb20a9c1530e590bb620f872c85cf0f1c39642dd87961cb2167c35f0e590b36211872c8597108439642c986b61cb20acc1590e590ae62db872c856f0f3439642b589fe1f32159c505045d0ac60fd820303a10ab610a82170abe162438d429b839a)) (q (ReplayFast.packedGroup 6 0x42e10b831a807f05dc01f4109895e0ca207ec4af12a5031e2b181f2818b0f040a140218b0e008205dc1770339029e116812c8147089c05d409b88ba0e12040c04f02c901f60ab81c080c725f42a187d50b1e13c4204401b80361e9a02bc56d018a0b341d440538572160c3fe403384fa1c02010c1c906b5006e0a38738802f024c04d801b0e01003e4f687008017044c380400781fa001c1c4400989e61fda003c4a908f2000c390819900661284003800b02e60bc4004400b82be11e40a6824b014e0084131821f0016148419584d50145002600384a10952057c23c803300061c840cc8009043e079c006800f05c6061423d87190306005c02984d30755014e26e87290e560d941b083b70fee1cd402788cf07aa014c02b806304221c6a031c21700c61fbc2f38105067e18f431887f280a713740cc83610fee1cd415981a108f221cc02a824700a60c24187832280a7054c46782cb065e09340994009894212a40cc847902e6137400380330e52057c39583650486000c3908303040e13342908053054e08041288719001211ec005800d03060d8406383b704f609ac10a871b0472018c31b863d0ba2049c082833f0d2a18c4376810903a61fac2f381bd0815002e153805307d90026171893d08e62244006400781020bc4115800b094212a40af872b048611e4019872900061c840cc800706f20cbc1bd855f0e36002439a813900fa021c1b283b70fae1c0446581590e320ab4002875107ca028431f82850d22043c3aa81df021501f61158085016e0edc436869d04a219040c040078016001c25084a900061c840cc81a500fa0b6c117816b08f501f625084a902be1cac01980030e420cb403e858709a21c6c12582c7057e1ca41b08151044901f625084a903320cb40c380030e42069403e88cf033605320c3c479034207fc0f3407d895200cc39a80030e4201f4110825109ba1c643f58361110501f625481990942057c03e416b806e09440c3407d80061c8423c872b00661ca439a813902a608ac2af808300fa06941db816a810308ac25084a902be1cac12184790066000c3908199034a07340e885110342094c19584cd09ae13540a6855f0106066c39a85710102103421485ad05521bf4137864104a21c6c0c0c7ef0e310206001872108f200cc39487350272054c115855f010206041678873026601520cdc25106be05920c0c4790456157c03e80330e52000c39081a50e6a04e40a982ff076205ae15f823106be226c38082850219057e23c819904060964131815f001a24f41bb855f09aa07ea0afc20305c607ba09cc3f70ae212841d9841106d61a9c37384330a5204e2093c41106ca0f0404d80610c6e18fc34a8245102a1a443f0857b02920ce41e940a78ab6230c49e404b878209da019c4a900061c841c484a100960adc0af803305920b3c19684af03361cc419080a7006e0ad426e87190e6a0f642b881270b1e1c6c37982a51112190413983db0479057e16a80fd895e1cc2028c6c90e3100ce1c4804b056e12840d284af0e620b7c10e8321014e00dc191835f002e0034019821f00a2225a066c71900821c04357806d85361c6a025c04b0e6a100c1c484a1095e1cc416f821d064207bc26e82f10406090c395806d0aaa134406683270b120e7438d83910302021c19b40cd8776104426e8037065a1a7c043801d01fa1c641ee83cf073101b61c484af0e62128420182df03de080c395832100961cd40668037043a06642b881270abe0d8c1b98245127218dc373806d0e31049e0cc8215024e06141114127850e1c6203dc16b024e01ea066c19905be1cd41958371019a157c38c8215071d012e201838906fa000c257873105be066410e8321009e0d9c467804b06e21ffc2af807b80f608fc0af4403895211e2122c411077609121c2c38507950e2625987248663030c1b7832f066202141c486dc866f19bc38c41fb83f60cda1bdc22706f50ffe0d081e687e7021c1c643ed8016031c12443e7812a024c38943e58ae20a1a1f1c2df05aa04aa050c6370dce02820fac7010cfa07d21efc2850e010f762a485410fcd05d60ba82fa87b7024c38043d9842e15dc14341c18e9202820cec19d03822242182c15706090f5e0ac870087a702f44bd80de842309d40b641e38572167201fc135120e071411680d1007e08440f1428b86de0a2a050c019003e25f4050867887a315fc343412b82ee04aa1e7c69d0d2e19043a4806c839f024c48f403d807a249a038c1cf00e1006e0e7801a8097073c025411f823e1c421e6c76d0e21056e0ad87108797207c388412d825a1c421afc1cf06bd0d161a28710878f28143884029839e00a210dc21b0e210ba61748710838f071c38843b591161c421d7c7070e210eae0e787de874f208438843a590fe1c421d0c60d0e21010e021871083bb077438841c183821c420ecc1d90e2107260e48710873b073c28741df83be1c421c2c5010e210e060e7850c808f011c38841c5838a1c420c3c1cf030d05a60b487108093012438843758a121c420c4c1cf0311078e0f1871083d307a438843678a0e1c420c1c1830e2108461088710850b0a14388427d84fa1c421abc027035d0d1623288868387070c388428187f21044140434390ee08d2095c12b0e210c163a48304866f080c129432989de14d20b2c1650e21) (ReplayFast.packedGroup 6 0x14543d989d10d7610b414c404d8e62094438c834100e2042c275806107f60fac2b882af0b92192c026808f10ce27c414f813b0e4a1cc4038814b096d023e03883fb07d619e4331834108220be403882550e49013638d82a10022094438c806100e215c41ef82af019a0c5c104872b009a104439189f1053e04540ce406780621ca201ec3570bc100c60018721057e01c439880310efe1c941a084af028202541fc803d0e5615b41e088450d8a17f4354804b018a26bc21a80b702461034099825f04060d8c03388c70aae1a4c2fa864113220302033c3c10d821afc2eb86910d5a03541c18435016e019a018c07106fa02741a0801100061c8439a825107821c641b0873110521c94018871b042e08e431f88150292018431b877110de12bc2da808f05a20dfc1f485e3029e054402a81eb07a21e12047c07106fa02741a08731095e0f0439a80030e4200440308361105216d4422872505a217f437c814900621c6c10b886f0b9a08e431f863d0d221cfc3a187b30f0900c607a8585011e00cc0c68227054205ec07780eb030e0e9400683a700860544018832c813b06c415f89a500e101ce26081e505fa01ca03bc5710e6213ac2c686f30dda190403b409187be05ac1d3405b80160434024804701de03cc196805b0019023e2c283a080e301c40d84079827a21bc3c24073840a0742038c2bf0e620d0403980110e6a01be07a82b90e9d016e2c380a680b309ec074826680a302940ef404d838609ac155807f04c900ee02a81c304c900e62518730805f1e543c580b08023000c39082bf00220244398401180061c8412880030e421cd401780130682069400881d8805f1cc4008806f068213bc0ea40138572050c1eb81730b421e0c480883500f1004603883030e6213bc00885710c0a1bcc37686ef0c661aec2f6802f06fa0d042578013122203f427c81d3073e11c407c851b0076040a017c0110ae21cc403886050dde17b437686bb0de618cc373830309de1ca41a084af002624a445182d3122203f40e980f9073e146c0df86270c521714333804d064a039440983588023000c390825106821cd4038830300061c8438c801106fa00bc0fc871b0126085c39884af09de1d44082863d007600e402d402f860601c41a0871900220df439884af0e6a000c39084ef005e1c6c13a858502da06d40e9862f0c5a1aec07d86d3122211c404e808f02120d3c2df402f8e621c640f0807100c212bc27782170126014443c8185020a18f432386fb00721cfc01785cd12220652008c0710e320d04398873500061c842778729013e03ec31781d3036a01640a38071013e1cc427780fb0c5e075c01d81d31146191c10b8751037206ec008863d053a174c0ca898880b31cc427787190e52027c07d862f03a606d4001872100b2051e38d82750b0a05b207dc5d100ed01c603880c78e62000c390834100e60afa048c073068101c6001872102ba01c439a8143012101c6001872102ba0f5c39a8143057205cc1a08071028e216448082c900f30d1c0ba40718e6212bc0018721057205cc038814307ae13bc38c80c706c206f438d82170fde061408288790c7a18bc01a85d30e7e074c005810f06ae24440dc807901f604540ca41bd88f2050c15c839702e601c41eb858505420634113816d038a222407581f703920eac290830b0851031e39884af09de145c42586b70d821aec3a386410c4a1b5406388930a5e064c1a5899106ae1a8417a82fb0b860b7421481150bc1062612c81bd040a0ac20aec0030e420944398871902ba000c39084ef0e6a050c1a081a5095e1d2c0c481850c5e074c0eb81b5006a05bc005805d058616820b7c0ab014a24f40fe816f001907061e4823303810576001872104a203fc39887190e520d841e0815d06822014277863f0c7a1a442e9873f0bda1d0c0d4891101fa155c28f415d83c21cc207fc731095e0d0202cc731109601640ae86c080b3023c04e82170afa1cc442586b70d8204a402c863301fe171445181b900220a742e541df815600320eec7490d72164a0eac6eb0e4903fe0ea80ff04c105d60058175021d076638581cd8e320cd439241c982e60bec41a8380838b0f5c0a682c4828f051c2d04171880a05c20b5c0eb02d507061b7884f041202ac2c18283001906f626784cd04b100ce1168032824f03cc093810f054a06860ee8264833b0e9c02a81510589066e024800a830f09fc075805480df1cc42568724806300c41ae806e82d3168c2c08168830b174435d888e83030b84196831f002a1ffa0bdc0f3031905ce0a185a4826301fc3268131060105ae08781d904c90596055867c82bf1d04238415985e60ef418640d78ae2145c2cd80d71161018e339866d0c821d241828063046d00ce01981c5014e03cc1364157878a00b404981411061055626e8932824f010c08740d7824a12a406b81270a66064c1aa878482a7089420e40838abe020c134410f821e1c02088c1110e0104360868700829f053c380404380861c02023c0470e0102ae055870082a30554380414d84e61c020a3c28f0e01050e1448700814b0294380404980921c02079c0f30e0103b6076870081d703ac38040e981d21c02078c0f10e0103be0778700827315141b440bf817e05ea090c563024104ce2b182d8825b08ac198412789c20db2089c3b30501))) (q (q (ReplayFast.packedGroup 6 0x1409a8028800b1c6c00287190682000c1b087510ba21bb431e85d30c6e1dc4094821700c21ca405c8019003e25f404c86790f0a027c0138163034d01b60458109011d014e38c800300832694394403f88f203ac1bd80a3006e03541964029854203ac23c855f01d2000c0b6808304b2036c01480fc803b07a400e80ef0169003e11382a1029a003a01ec2b9009e014c059859e8077013c03b859c807303ac16e825c806b037c17b851509cd00ce079812702a2053c152803a804303ac0748188802f12cc375400388f200841a08003036201ec12887250e32020400b88ec8063013c0a185a2804305e439a81b10ae20084018803309ba00241ec808701261e5c38d83d7006a05340054033868203e439284f3052500c61a080070ae200c426e87eb0de61bbc32086250bda08d44c8823d0432025c0d485230a5900c61a0800701f20324392402182f21cd423c80eb00621cd40bc81b100820d04003847906fa03ac07c81070e4a24f4016803307620ef439583a307e609e40108105001a01b438d88dd0ea100860d88341000e0184075806500421c6c10b87510c6e18f42e881290ee2174c37686df0b9a02e439c897d007a13c432d83d51332033426c816e80670d0407c8725005a03ac083893d0e6a05e40d88041000e018423c803f020a19f4006806d0e361fbc31b863f0c7a17443b888150ba61bb401c8051006501b62af8341000e0a840678391139a01441278305031e1a0a01fc34101f21c9401680eb020e24f439a817903620104003806100421c6c01f8093060a1d442fe861d0df217443768038807f03ac03282c7020e00cc04380a50ea200fc14a863e808311e407580410063137401b803100d901061a08007036211e407580f9020e1c9449e83c5005a0d4407d81050cfa157c020805107220344163871b062221043f740fb81f21c941a88341000e03ac03282c7062219cc3208885004303ac032807300ce041c49e84790062008419640e584560dbc072812e80e301c4055839a807f11e4075800d0176067c01f40e5801a0294096839a80f7013407c80e501660dc43ff807b01f5025604a832c80230a4400841159002004204dc09b00210446114801082170f8c00840bb81760042084c183002100de01b8010820f0f2c008410582ee0042081c2ef0021040608380108103020400840ff870e004207ec11f002103ee146801081f30c84008404f809e004207bc2d5002103d609f801081d7066400840e983e20042072c21d0021038e3df801081b7083c00840d98256004206ac22f002103463408010819f0344008406b80d60042066c7270021031e1a98010818b0ba400840bf838e004205bc3af002102ce4678010805f00bc48940ad805e2452053c02f0235027e01785ea813b00bc22c409589fe0042047c47b0021022e1718010811300bc16b407986ea004203bc505002101ce172801080e30bac008406788ee0042032c47d0021017622f801080b31174008404d85be004201fc3450a4207b201cc5cd10061ce44cc840709c201e432d8101007a166406c4033871a0f7c1eb810d001601fc023804310e60924006822b00b100c61b8837a804300440cc83cb007e0084068867d0396157a017c469002300c439483410362094438c803300e21cc40ab8725005e0d040d280110362031c39a80f5031601c40198731028200e439581970776104403382a10b0a06341d283b5079a0cb42d180f7001a13740c0804d109500e639881b104a21c641b7856d079200e426e80650e3622142be83130c6d00be39880110362094438c8341006601c4020873501ea055c392802f0e560eec20880670b0a01942d0805d078d019e1a08731095e01c40d882510e3200cc049814100c2221438d86370c7e18f410b883f02521dc4356873f004e026430b83fd0f66038a032c011043501760388033002206c4128871906821cc401784af01ea024c0a0803107aa160c09885a309ba0174442871b0c7e18f410b883f0d5a1cfc0af802307fa1ecc11d405d802206c407a85830b4613741b8828306560c9c03884790e620d04113837b031a0aec2268677036606b408b8181009b02cc35f402f83620944019807106de0a2c10483c9018600ba019c1b100220f7c398804d00ce094401987190682017434d8731089e12bc030821700e213742d1855500e6185c03240738dfa1be432086b900ee08e2032c73109be13b428b84af0afa01c42e6859b015a22a444a8533004e1eea02ec011009a019c12883410e6212bc1ef874f0e3200cc10b805d09ba0f1c2cb8371050601443ff82c702bd017623c8011009a0d040d2806707be168c2a985550b02160c480804900ca01cc02e808900a20e2c1a4819f06320c540e84065802201341ef80670b4624040248341034a1d3c019825b00e207040324077810e036a032c4c10582168c2c0855308f2056c1ff816880670f7c38d870f0b0a086c01983c700a2049c07982bd03420442026c7350e620d04151804d068201c42b8873104a21c6403084eb095e019403b858d03ba1ab404580970dda187436986f90d7614b4488851b0b8627dc01e81ab019e0462026c0710e62019c128804d078a0eec27580710e4a0334104872a809b01c41fd83410e62094438c804d0dfa1be432080be809b1cc427582510e32018407f8071009a) (ReplayFast.packedGroup 5 0x30200ec3f907820cca00cc001000e013c0a180158a2e003e2d18001068212a438c80b303b6003c36d82710e3500260008007055e031c3958719068210441dd80090282024c00a8437024218dc3644015800212a41dd84110a2e1a9c358877102ce039c2eb87f1126a064c05e813d0afa1792004c001068200c426e80b30426003c4e540078e6a094400080150012001c18182af0ac615c400e87190e520f9c40186e70de61d1c3b886411162166c1a08125095200641d686150a8e1924046829e803b005400384050e5100560008009018e065c15b801504ae01ac250804d020215640818968802b0004063819700120d040038001056e03dc026810101c60dcc0588015063a0b2419686130135002639a8009000e034c39540098e6a094400480410e310026003884f010e23a438c400784a2000400387350012184c1a040098e320c0c004872906c20d04002871b003300043a885d10dda18fc3488217095201842b88607014201f41f7840102521dc430e80b90b3625f433c865b0cbe1a8c0568152800b0a840024009809a0adc085839302ca0e2a003c251000e1cd44d28718800f1ca4128833d0e6a1c64004801907b21c6c063834100120064003804d003a021c11e863d0ba2174c31885ed0dda13cc0a286a112fa266c33a81d680130024028884f009a00741ec871a801301440268008803b0a841c880d10aa200040a6818d00fe068a00cc05d009a0f7c08280d900ca0dc426e803307221c6c043866e802f01641964009872215641b8867d020e026c03c832c800705040894001836209441a08001002e000c0e68018800706c400e80090002005c38c80030e520ae400f871b0042137405983d50bcd0086000804f0b39007e027822704ea00a200ec0170002006600981b0802f06c400483410e32000c0d2872901d60d841e0801703b21b241fc8141004a03a431f863d01ea009c01188150baa1a4431884dd0096011446386c703a6047432181b700bd005e1a08001009e050c00c872510a2005a00cc001028603a4001872907821c641b080eb047a18dc31f86910e86006407a892700421caa00cc69506060004027871900c2000c39483f50b4600843958411006a258a004c1b10102000638c800106821c9400188df0e5100161eb83df001e0e9401b832d0092043c048801d00b5000639a80050e3200242aa803f0e361c6400183610ea21744376863f0d2218dc3b88577042e014c074830300c21ca43f584e109e200e400c8679064a1cac32f8365044a152c04480010139001639a80050e32002600183610011001638c800306c206c4074847901d601b449e855f06c6)) (q (ReplayFast.packedGroup 4 0x2c04380a500a202ac0088105011e0b1c03181588017003c1be800b00b6043402180470e3624f4006832d0986083400d400d81e203b400680bb00a900261ef800305ce0dbc0048057074d005601580a901ba0d32007c0c5016e066c052800c801300040bf82e706de04543c581f5017e0cb4176820a800f000428b800700061c9438c8009009e0cec0a1800e8013001c0018725077e1cd41fb88610e31001e3948001000e013c0018725068206941dc872b074607640888008800f1ca40008003067a05f418387190e6a1c941a080170002145c2b880030e4a0d4400383b90e56055400a8008802f073c2fe895880130144004401580ba04140334009800215b41b7817f00e20e6c0068073127a03940618669002e0f84042400789e624ca001c007000600f400080030012001c15c801300de013c18183e70e3203fc39482750e36085c1a084a9047a0d0c31b863f0c7a17440c981910e8e175434885d30c6209043508357035e13d409c80e1002a04dc1f8859d09ba179a00ac0a70bc2032c03a85c28013001c15c803b009e03dc04a81e2800709440048019002a1cac38c80030e5100560008009000e013c0a180150e51006600483950e320d0439483610032007400083f902820f04090834f0bf61a2c353802f0096228432e89210be6) (q (ReplayFast.packedGroup 2 0x1c641a080030e4a001c00580090e520d840b883c3000a1c6c034807d02c2100430e86d30df2035a004c0010a2e15c40018725068200b44b9806102fe002418286c50cda1be42d6840d015e1cac17983bd002a0a5a005c6130001002600083d706fa000c1a081a502fa1c94016897307be002439583bd121a) (ReplayFast.packedGroup 0 0x362094400187250e32001c1a080010e6a0cd400940018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h18 h24 h27 h30 h56 h58 h60 h63 h64 h92 h110 h122 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u91 := (R (R (R Z4047 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1171 71),Z2346,Z3436⟩,⟨(R u65 Z428 65),Z1536,Z2594,Z3689⟩,⟨Z665,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2786,(R (R Z3977 u60 60) u124 124)⟩,⟨Z908,Z2135,(R u121 Z3136 121),Z908⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),Z2412,Z3512⟩,⟨Z460,(R u91 Z1580 91),Z2647,Z3746⟩,⟨(R u7 Z722 7),Z1868,(R (R (R Z2856 u103 103) u120 120) u127 127),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u91 Z961 91),Z2203,(R (R Z3207 u110 110) u122 122),(R u91 Z961 91)⟩⟩,⟨⟨(R Z272 u5 5),(R u92 Z1325 92),Z2480,Z3570⟩,⟨(R (R Z519 u3 3) u27 27),(R u92 Z1650 92),(R (R Z2699 u120 120) u124 124),Z3783⟩,⟨(R u12 Z771 12),(R u101 Z1934 101),(R u57 Z2924 57),(R u12 Z771 12)⟩,⟨Z1050,(R u12 Z2236 12),Z3318,Z1050⟩⟩,⟨⟨(R u7 Z343 7),(R Z1472 u30 30),(R u121 Z2525 121),Z3641⟩,⟨Z605,Z1753,(R u56 Z2755 56),Z3861⟩,⟨(R u1 Z823 1),(R (R Z2061 u103 103) u120 120),Z2999,(R u1 Z823 1)⟩,⟨Z1123,(R u101 Z2317 101),Z3384,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1177,Z2351,Z3452⟩,⟨(R u12 Z441 12),Z1542,Z2619,Z3696⟩,⟨(R Z678 u30 30),Z1839,Z2798,Z3994⟩,⟨Z912,Z2158,(R u121 Z3150 121),Z912⟩⟩,⟨⟨(R u12 Z159 12),(R u121 (R u91 Z1276 91) 121),(R (R Z2434 u103 103) u127 127),Z3524⟩,⟨Z483,(R u91 Z1585 91),(R u56 Z2654 56),Z3759⟩,⟨(R u71 Z739 71),(R u101 Z1892 101),(R u56 Z2871 56),(R (R Z4137 u60 60) u124 124)⟩,⟨(R (R (R Z992 u18 18) u24 24) u28 28),Z2219,(R u63 Z3230 63),(R (R (R Z992 u18 18) u24 24) u28 28)⟩⟩,⟨⟨Z293,(R u92 (R u91 Z1372 91) 92),(R Z2485 u110 110),Z3609⟩,⟨(R u12 Z548 12),Z1724,(R u37 Z2712 37),Z3791⟩,⟨(R u12 Z776 12),(R Z1957 u110 110),(R u57 Z2928 57),(R u12 Z776 12)⟩,⟨Z1058,Z2251,Z3324,Z1058⟩⟩,⟨⟨(R u71 Z365 71),Z1496,Z2541,Z3651⟩,⟨Z626,Z1757,Z2762,Z3874⟩,⟨(R u65 Z843 65),(R u57 Z2074 57),(R u121 Z3039 121),(R u65 Z843 65)⟩,⟨Z1128,Z2330,Z3390,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1222,(R u63 Z2388 63),Z3477⟩,⟨(R u12 Z451 12),Z1546,Z2636,Z3713⟩,⟨(R Z703 u110 110),Z1844,Z2806,(R (R Z4014 u60 60) u124 124)⟩,⟨Z921,(R (R Z2168 u110 110) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64),Z921⟩⟩,⟨⟨Z180,Z1288,Z2450,Z3531⟩,⟨(R Z487 u76 76),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z2663,Z3764⟩,⟨(R u71 Z749 71),(R u37 Z1906 37),(R (R u56 (R Z2883 u24 24) 56) u64 64),(R (R Z4155 u60 60) u124 124)⟩,⟨(R u92 Z1011 92),Z2223,(R (R u63 Z3234 63) u64 64),(R u92 Z1011 92)⟩⟩,⟨⟨(R u71 Z321 71),(R u92 (R u91 Z1421 91) 92),(R u57 Z2493 57),Z3615⟩,⟨(R u12 Z564 12),Z1729,(R u101 Z2734 101),Z3826⟩,⟨Z788,(R u56 Z2028 56),(R u121 Z2937 121),Z788⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R Z2273 u76 76) u124 124),Z3333,(R (R (R Z1097 u18 18) u24 24) u30 30)⟩⟩,⟨⟨(R u1 Z389 1),Z1528,(R (R Z2567 u18 18) u58 58),Z3658⟩,⟨Z632,Z1765,(R u56 Z2767 56),Z3878⟩,⟨Z891,(R u121 Z2096 121),(R u63 (R u57 Z3106 57) 63),Z891⟩,⟨(R u7 Z1148 7),Z2336,Z3408,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1244 57),Z2395,Z3506⟩,⟨(R u12 Z455 12),(R u63 Z1563 63),Z2643,Z3719⟩,⟨(R u7 Z713 7),Z1861,(R u56 Z2813 56),(R (R Z4031 u60 60) u124 124)⟩,⟨Z947,Z2191,Z3193,Z947⟩⟩,⟨⟨Z261,(R (R (R Z1312 u18 18) u28 28) u58 58),(R Z2461 u64 64),Z3564⟩,⟨(R u12 Z494 12),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z2683,Z3776⟩,⟨(R u12 Z764 12),(R u37 Z1910 37),(R u57 Z2920 57),(R u12 Z764 12)⟩,⟨Z1025,Z2228,(R (R (R Z3311 u120 120) u124 124) u127 127),Z1025⟩⟩,⟨⟨(R u7 Z335 7),(R (R u92 (R Z1446 u76 76) 92) u124 124),(R Z2511 u33 33),Z3619⟩,⟨(R (R u12 Z571 12) u28 28),Z1749,(R u101 Z2746 101),Z3830⟩,⟨Z800,(R Z2033 u39 39),(R u121 Z2942 121),Z800⟩,⟨Z1105,(R u37 Z2291 37),Z3372,Z1105⟩⟩,⟨⟨(R u65 Z418 65),Z1532,Z2590,Z3665⟩,⟨(R Z647 u69 69),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2771,Z3882⟩,⟨Z899,(R u121 Z2109 121),(R u63 (R u57 Z3116 57) 63),Z899⟩,⟨(R u71 Z1163 71),Z2342,Z3430,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1172 71),Z2347,Z3437⟩,⟨(R u65 Z431 65),Z1539,Z2606,Z3690⟩,⟨Z670,Z1818,Z2788,Z3984⟩,⟨Z909,(R Z2140 u58 58),(R u121 Z3137 121),Z909⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1270 121),Z2415,Z3514⟩,⟨Z472,Z1581,(R u56 Z2648 56),Z3752⟩,⟨(R u7 Z723 7),Z1870,(R (R (R Z2857 u103 103) u120 120) u127 127),Z4108⟩,⟨(R Z966 u67 67),Z2214,(R (R Z3209 u110 110) u122 122),(R Z966 u67 67)⟩⟩,⟨⟨Z287,(R u92 Z1328 92),Z2481,Z3589⟩,⟨(R u91 Z535 91),(R u92 Z1651 92),Z2700,Z3784⟩,⟨Z773,(R u101 Z1937 101),(R u57 Z2925 57),Z773⟩,⟨Z1051,(R u12 Z2238 12),Z3319,Z1051⟩⟩,⟨⟨(R Z360 u24 24),Z1493,(R u121 Z2529 121),Z3642⟩,⟨Z609,Z1754,(R u56 Z2757 56),Z3866⟩,⟨(R u1 Z827 1),Z2064,(R u63 (R u57 Z3010 57) 63),(R u1 Z827 1)⟩,⟨Z1124,(R u101 Z2320 101),Z3385,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1209,Z2353,Z3454⟩,⟨(R u12 Z443 12),Z1543,Z2620,Z3707⟩,⟨Z679,Z1841,Z2799,(R (R Z3996 u60 60) u124 124)⟩,⟨Z913,(R (R Z2164 u110 110) u122 122),Z3158,Z913⟩⟩,⟨⟨Z160,(R u121 (R u91 Z1277 91) 121),Z2435,Z3525⟩,⟨Z484,(R u91 Z1590 91),Z2657,Z3760⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),(R (R u56 Z2880 56) u64 64),(R (R Z4144 u60 60) u124 124)⟩,⟨(R (R Z994 u18 18) u28 28),Z2220,(R u63 Z3231 63),(R (R Z994 u18 18) u28 28)⟩⟩,⟨⟨(R Z296 u69 69),(R u92 (R u91 Z1373 91) 92),(R Z2487 u110 110),Z3610⟩,⟨(R u12 Z555 12),Z1726,Z2722,Z3792⟩,⟨(R u12 Z777 12),Z2011,(R (R u57 Z2929 57) u58 58),(R u12 Z777 12)⟩,⟨(R Z1072 u69 69),Z2254,Z3327,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),Z1497,(R (R Z2563 u18 18) u58 58),Z3652⟩,⟨Z628,Z1758,(R u56 Z2764 56),Z3875⟩,⟨(R u65 Z845 65),(R u57 Z2076 57),(R u121 (R u91 Z3040 91) 121),(R u65 Z845 65)⟩,⟨Z1129,Z2332,Z3395,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1233 u120 120),Z2389,Z3500⟩,⟨(R u12 Z452 12),Z1553,Z2639,Z3715⟩,⟨(R Z704 u110 110),Z1847,(R u56 Z2807 56),Z4025⟩,⟨Z924,(R (R Z2169 u110 110) u122 122),(R (R Z3183 u30 30) u58 58),Z924⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R (R (R Z1309 u18 18) u28 28) u30 30),(R Z2456 u64 64),Z3534⟩,⟨(R Z488 u76 76),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2666 56),Z3769⟩,⟨Z754,(R u37 Z1907 37),(R (R u56 (R Z2884 u24 24) 56) u64 64),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u92 Z1014 92),Z2224,(R (R u63 Z3235 63) u64 64),(R u92 Z1014 92)⟩⟩,⟨⟨(R u71 Z330 71),(R u92 (R u91 Z1422 91) 92),(R u57 Z2497 57),Z3616⟩,⟨(R (R u12 Z567 12) u28 28),Z1732,(R u101 Z2736 101),Z3827⟩,⟨Z794,Z2029,(R u121 Z2939 121),Z794⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z2274 u76 76) u124 124),Z3335,(R (R (R Z1098 u18 18) u24 24) u30 30)⟩⟩,⟨⟨(R u1 Z398 1),Z1529,Z2586,Z3660⟩,⟨Z635,Z1773,(R u56 Z2768 56),Z3879⟩,⟨Z894,(R u121 Z2100 121),(R u57 Z3110 57),Z894⟩,⟨(R u7 Z1149 7),Z2339,Z3422,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1245 57),(R u63 Z2401 63),Z3508⟩,⟨(R u12 Z456 12),(R u63 Z1568 63),Z2644,Z3722⟩,⟨(R u7 Z714 7),Z1865,(R u63 (R u56 Z2815 56) 63),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u91 Z952 91),Z2193,Z3199,(R u91 Z952 91)⟩⟩,⟨⟨Z264,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2467,Z3566⟩,⟨(R u12 Z497 12),(R u92 Z1639 92),Z2689,Z3778⟩,⟨(R u12 Z765 12),(R u37 Z1912 37),(R u57 Z2921 57),(R u12 Z765 12)⟩,⟨Z1028,(R u12 Z2230 12),(R (R (R Z3312 u120 120) u124 124) u127 127),Z1028⟩⟩,⟨⟨(R u7 Z338 7),Z1447,(R u121 Z2516 121),Z3620⟩,⟨(R (R u12 Z572 12) u28 28),Z1750,Z2748,Z3832⟩,⟨Z804,Z2048,(R u121 Z2943 121),Z804⟩,⟨Z1109,Z2299,Z3373,Z1109⟩⟩,⟨⟨(R u65 Z421 65),Z1533,(R Z2591 u122 122),Z3666⟩,⟨(R Z651 u69 69),Z1799,Z2772,Z3883⟩,⟨Z902,(R Z2112 u97 97),(R u63 (R u57 Z3117 57) 63),Z902⟩,⟨(R u71 Z1165 71),Z2343,Z3432,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1174 71),Z2348,Z3439⟩,⟨Z436,Z1540,Z2615,Z3691⟩,⟨(R Z673 u30 30),Z1819,Z2796,Z3987⟩,⟨Z910,(R Z2141 u58 58),(R u121 Z3138 121),Z910⟩⟩,⟨⟨(R u12 Z156 12),(R u121 Z1271 121),(R (R Z2432 u103 103) u127 127),Z3515⟩,⟨Z473,Z1582,Z2651,Z3756⟩,⟨(R u7 Z725 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2860 56),(R (R Z4111 u60 60) u124 124)⟩,⟨Z970,Z2217,(R (R Z3210 u110 110) u122 122),Z970⟩⟩,⟨⟨Z288,(R Z1339 u122 122),(R Z2483 u110 110),Z3591⟩,⟨(R u91 Z538 91),Z1656,(R u37 Z2703 37),Z3786⟩,⟨Z774,(R u101 Z1938 101),(R u57 Z2926 57),Z774⟩,⟨Z1054,(R u12 Z2241 12),Z3321,Z1054⟩⟩,⟨⟨(R u71 Z362 71),Z1494,(R u121 Z2532 121),Z3644⟩,⟨Z612,Z1755,Z2758,Z3868⟩,⟨(R Z833 u18 18),(R u57 Z2067 57),(R u63 (R u57 Z3011 57) 63),(R Z833 u18 18)⟩,⟨Z1126,(R u101 Z2322 101),Z3386,Z1126⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1210,Z2382,Z3456⟩,⟨(R u12 Z444 12),Z1544,Z2624,Z3708⟩,⟨(R Z701 u110 110),Z1842,(R Z2802 u120 120),Z3997⟩,⟨Z916,(R (R Z2166 u110 110) u122 122),(R (R Z3179 u58 58) u64 64),Z916⟩⟩,⟨⟨(R u12 Z161 12),(R u121 Z1279 121),Z2437,Z3528⟩,⟨Z485,(R u91 Z1591 91),(R u56 Z2659 56),Z3762⟩,⟨(R u71 Z745 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u56 (R Z2881 u24 24) 56) u64 64),(R (R Z4150 u60 60) u124 124)⟩,⟨(R (R Z995 u24 24) u28 28),Z2221,(R (R u63 Z3232 63) u64 64),(R (R Z995 u24 24) u28 28)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u92 (R u91 Z1375 91) 92),Z2488,Z3613⟩,⟨(R u12 Z557 12),Z1727,(R u101 Z2729 101),Z3805⟩,⟨Z782,(R u56 Z2023 56),(R u121 Z2935 121),Z782⟩,⟨(R Z1075 u69 69),Z2260,Z3328,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),Z1498,(R (R Z2565 u18 18) u58 58),Z3653⟩,⟨Z629,(R Z1760 u97 97),(R u56 Z2765 56),Z3876⟩,⟨(R u65 Z849 65),(R u57 Z2080 57),(R u121 (R u91 Z3041 91) 121),(R u65 Z849 65)⟩,⟨(R u7 Z1145 7),Z2333,Z3397,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1235,(R u63 Z2392 63),Z3501⟩,⟨(R u12 Z453 12),(R u63 Z1557 63),Z2641,Z3716⟩,⟨Z705,Z1849,(R u63 (R u56 Z2808 56) 63),Z4028⟩,⟨(R (R Z943 u3 3) u27 27),Z2170,(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨Z247,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R Z2458 u64 64),Z3540⟩,⟨(R Z490 u76 76),(R (R (R Z1630 u24 24) u30 30) u64 64),Z2676,Z3773⟩,⟨Z758,(R u37 Z1908 37),(R (R u56 (R Z2885 u24 24) 56) u64 64),(R (R Z4165 u60 60) u124 124)⟩,⟨Z1023,Z2225,(R (R u63 Z3236 63) u64 64),Z1023⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u92 (R u91 Z1425 91) 92),(R u57 Z2499 57),Z3617⟩,⟨(R (R u12 Z569 12) u28 28),(R Z1734 u33 33),(R u101 Z2740 101),Z3828⟩,⟨Z798,(R u56 Z2030 56),(R u121 Z2940 121),Z798⟩,⟨(R (R Z1101 u18 18) u30 30),Z2276,Z3337,(R (R Z1101 u18 18) u30 30)⟩⟩,⟨⟨Z410,Z1530,(R Z2588 u122 122),Z3661⟩,⟨Z641,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u56 Z2769 56),Z3880⟩,⟨Z895,(R u121 Z2102 121),(R u57 Z3111 57),Z895⟩,⟨(R Z1151 u24 24),Z2340,Z3424,(R Z1151 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1253 57),(R Z2404 u39 39),Z3509⟩,⟨Z457,(R u63 Z1569 63),Z2645,Z3724⟩,⟨(R u7 Z716 7),Z1866,Z2845,Z4073⟩,⟨(R u91 Z954 91),Z2194,(R (R Z3205 u110 110) u122 122),(R u91 Z954 91)⟩⟩,⟨⟨Z267,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),Z2471,Z3568⟩,⟨(R u12 Z500 12),Z1642,(R (R Z2695 u120 120) u124 124),Z3780⟩,⟨(R u12 Z769 12),(R u37 Z1913 37),(R u57 Z2922 57),(R u12 Z769 12)⟩,⟨Z1032,(R u12 Z2232 12),(R (R (R Z3315 u120 120) u124 124) u127 127),Z1032⟩⟩,⟨⟨(R u7 Z339 7),(R Z1469 u30 30),(R u121 Z2519 121),Z3632⟩,⟨Z599,Z1751,Z2753,Z3833⟩,⟨(R Z809 u76 76),Z2050,(R u121 Z2944 121),(R Z809 u76 76)⟩,⟨Z1112,(R u101 Z2313 101),Z3375,Z1112⟩⟩,⟨⟨(R u65 Z422 65),Z1534,(R Z2592 u122 122),Z3668⟩,⟨Z652,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2773,Z3886⟩,⟨Z903,Z2117,(R u63 (R u57 Z3118 57) 63),Z903⟩,⟨(R u71 Z1167 71),Z2344,Z3433,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1175 71),Z2349,Z3449⟩,⟨Z440,Z1541,Z2616,Z3694⟩,⟨(R Z675 u30 30),Z1831,Z2797,Z3993⟩,⟨Z911,(R Z2143 u58 58),(R u121 Z3149 121),Z911⟩⟩,⟨⟨(R u12 Z158 12),(R u121 (R u91 Z1274 91) 121),(R (R Z2433 u103 103) u127 127),Z3521⟩,⟨Z476,(R u91 Z1584 91),(R u56 Z2653 56),Z3758⟩,⟨(R u71 Z736 71),(R u101 Z1891 101),(R u56 Z2862 56),Z4134⟩,⟨(R (R (R Z991 u18 18) u24 24) u28 28),Z2218,(R u63 Z3226 63),(R (R (R Z991 u18 18) u24 24) u28 28)⟩⟩,⟨⟨Z290,(R u92 (R u91 Z1369 91) 92),(R Z2484 u110 110),Z3593⟩,⟨(R (R Z541 u67 67) u76 76),Z1712,(R u37 Z2710 37),Z3787⟩,⟨(R u12 Z775 12),(R u101 Z1941 101),(R u57 Z2927 57),(R u12 Z775 12)⟩,⟨Z1056,Z2250,Z3322,Z1056⟩⟩,⟨⟨(R u71 Z364 71),Z1495,(R Z2537 u97 97),Z3645⟩,⟨(R Z621 u5 5),Z1756,Z2760,Z3873⟩,⟨(R u65 Z840 65),(R u57 Z2070 57),(R u57 Z3013 57),(R u65 Z840 65)⟩,⟨Z1127,(R Z2325 u110 110),Z3388,Z1127⟩⟩⟩,⟨⟨⟨Z35,Z1220,(R u63 Z2385 63),Z3475⟩,⟨Z446,Z1545,Z2625,Z3710⟩,⟨(R Z702 u110 110),Z1843,(R Z2803 u120 120),Z4001⟩,⟨Z917,(R Z2167 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64),Z917⟩⟩,⟨⟨Z179,(R u121 Z1280 121),Z2444,Z3530⟩,⟨Z486,Z1606,(R u56 Z2660 56),Z3763⟩,⟨(R u71 Z746 71),Z1905,(R u56 (R Z2882 u24 24) 56),Z4153⟩,⟨(R (R (R Z996 u18 18) u24 24) u28 28),Z2222,(R (R u63 Z3233 63) u64 64),(R (R (R Z996 u18 18) u24 24) u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R u91 Z1393 91),(R u57 Z2490 57),Z3614⟩,⟨(R u12 Z561 12),Z1728,(R u101 Z2732 101),Z3823⟩,⟨Z787,(R u56 Z2025 56),(R u121 Z2936 121),Z787⟩,⟨Z1076,(R (R Z2272 u76 76) u124 124),Z3331,Z1076⟩⟩,⟨⟨Z386,Z1499,(R (R Z2566 u18 18) u58 58),Z3654⟩,⟨Z631,(R Z1761 u97 97),(R u56 Z2766 56),Z3877⟩,⟨Z859,(R u121 Z2093 121),Z3105,Z859⟩,⟨(R u7 Z1146 7),Z2335,Z3401,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1242 57),(R u63 Z2394 63),Z3505⟩,⟨(R u12 Z454 12),(R u63 Z1562 63),Z2642,Z3718⟩,⟨(R u7 Z710 7),Z1852,(R u63 (R u56 Z2811 56) 63),Z4029⟩,⟨(R u91 Z945 91),Z2188,Z3186,(R u91 Z945 91)⟩⟩,⟨⟨Z259,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2460 u64 64),Z3563⟩,⟨Z493,(R (R (R Z1631 u24 24) u28 28) u64 64),Z2677,Z3775⟩,⟨(R u12 Z759 12),(R u37 Z1909 37),(R u57 Z2919 57),(R u12 Z759 12)⟩,⟨Z1024,(R u12 Z2227 12),Z3306,Z1024⟩⟩,⟨⟨Z334,(R u92 Z1431 92),(R u57 Z2503 57),Z3618⟩,⟨(R (R u12 Z570 12) u28 28),(R Z1735 u33 33),(R u101 Z2742 101),Z3829⟩,⟨Z799,(R u56 Z2031 56),(R u121 Z2941 121),Z799⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R u37 Z2278 37),Z3339,(R (R (R Z1102 u18 18) u24 24) u30 30)⟩⟩,⟨⟨(R u65 Z415 65),Z1531,(R Z2589 u122 122),Z3663⟩,⟨Z644,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2770,Z3881⟩,⟨Z897,(R u121 Z2106 121),(R u57 Z3112 57),Z897⟩,⟨(R u71 Z1158 71),Z2341,Z3427,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 (R u91 Z1265 91) 121),Z2409,Z3510⟩,⟨Z459,(R Z1574 u27 27),Z2646,Z3733⟩,⟨(R u7 Z720 7),Z1867,(R (R (R Z2853 u103 103) u120 120) u127 127),Z4074⟩,⟨(R u91 Z958 91),Z2195,(R Z3206 u122 122),(R u91 Z958 91)⟩⟩,⟨⟨(R Z269 u5 5),Z1322,Z2478,Z3569⟩,⟨Z506,(R u92 Z1644 92),(R (R Z2698 u120 120) u124 124),Z3782⟩,⟨(R u12 Z770 12),(R u37 Z1914 37),(R u57 Z2923 57),(R u12 Z770 12)⟩,⟨(R Z1049 u5 5),Z2234,Z3317,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1470 u30 30),(R u121 Z2523 121),Z3635⟩,⟨Z602,Z1752,(R u56 Z2754 56),Z3854⟩,⟨Z811,Z2055,(R (R u121 Z2945 121) u122 122),Z811⟩,⟨Z1121,(R u101 Z2316 101),Z3382,Z1121⟩⟩,⟨⟨(R u65 Z424 65),Z1535,(R Z2593 u122 122),Z3670⟩,⟨Z657,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2784,Z3971⟩,⟨Z907,Z2122,(R u57 Z3123 57),Z907⟩,⟨(R u71 Z1169 71),Z2345,Z3434,(R u71 Z1169 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
