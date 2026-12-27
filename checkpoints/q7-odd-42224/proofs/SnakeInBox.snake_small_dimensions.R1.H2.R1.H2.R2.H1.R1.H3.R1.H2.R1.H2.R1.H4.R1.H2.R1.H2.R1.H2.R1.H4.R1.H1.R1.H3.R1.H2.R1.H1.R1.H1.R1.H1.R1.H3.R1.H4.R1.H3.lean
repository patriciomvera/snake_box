import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 155653) (lf 132503030800529) (lf 139103053766869) (lf 3326217)) (node (lf 14026940553) (lf 69823350956063) (lf 1071984270166769830) (lf 1105999)) (node (lf 2214846489) (lf 8560262142083443753096) (lf 139104127590605) (lf 126455380754476)) (node (lf 26940786647049) (lf 120960776315028) (lf 16712016089) (lf 1867855))) (node (node (lf 188423) (lf 64875347197974) (lf 105785658223678075989245982) (lf 3178801)) (node (lf 117110136316053) (lf 4362592305) (lf 132506789404873) (lf 16912449543)) (node (lf 123705863954585) (lf 15906513101) (lf 69826438291503) (lf 131953475846196)) (node (lf 3288703013) (lf 123709622509781) (lf 2089087) (lf 138552693194836))) (node (node (lf 79791760533807327459983364) (lf 1531963) (lf 53332622934048) (lf 3342667)) (node (lf 17593863946248) (lf 11953868503918561476612) (lf 9150634525732254580904) (lf 131951596797976)) (node (lf 1400995) (lf 1712209) (lf 508967238281003056) (lf 12885549120)) (node (lf 11745452199) (lf 136904298930377) (lf 141304359002353) (lf 16107995248))) (node (node (lf 927837191354318982) (lf 8389140533) (lf 1892515) (lf 3252619)) (node (lf 2214846487) (lf 1035945575865442438) (lf 68727060930637) (lf 126455112319016)) (node (lf 125906229469349) (lf 8855446076609906966728) (lf 1007699) (lf 16107044931)) (node (lf 62126769446929) (lf 14967070875) (lf 141303956250817) (lf 62126769446929)))) (node (node (node (lf 1327238) (lf 417827) (lf 139103053717709) (lf 3260687)) (node (lf 1220629) (lf 8523341871) (lf 62129454243881) (lf 14362001415)) (node (lf 53328528793625) (lf 1925325) (lf 9298240007368016167116) (lf 139649520484396)) (node (lf 468400752277372936) (lf 47834326425623) (lf 8389615675) (lf 16107823216))) (node (node (lf 1237127) (lf 12953493657) (lf 123710025162911) (lf 3211583)) (node (lf 1237015) (lf 12953575585) (lf 128108608430249) (lf 92369177608216)) (node (lf 123708011454609) (lf 13758931085) (lf 132507192058031) (lf 105565599039546)) (node (lf 792728653582860428) (lf 123709622509769) (lf 572024230805094494) (lf 126458199326806))) (node (node (lf 756688309946753158) (lf 12550750362) (lf 123709890961617) (lf 3162463)) (node (lf 7969714099905612644488) (lf 125908377247941) (lf 7449976939) (lf 94569274638376)) (node (lf 29140078338083) (lf 62128917192777) (lf 141303419363565) (lf 123158187999296)) (node (lf 1450033) (lf 9150593986187843240136) (lf 141304358969569) (lf 131956831289446))) (node (node (lf 2214731785) (lf 434221) (lf 15906676933) (lf 10201653272)) (node (lf 6375596059) (lf 44535120437257) (lf 13429788191944845393964) (lf 139649252048936)) (node (lf 2751782947) (lf 5839167571) (lf 8523817079) (lf 116561655005256)) (node (lf 97318524526761) (lf 6510321755) (lf 3162371) (lf 97318524526761)))) (node (node (node (lf 1409392645) (lf 29140413874196) (lf 1826911) (lf 3227927)) (node (lf 1677893637) (lf 106115691405471) (lf 66528037642313) (lf 1867783)) (node (lf 6509830169) (lf 5436448837) (lf 62129856929895) (lf 109963242962996)) (node (lf 10994520702001000833058) (lf 531472590289027094) (lf 8255135803) (lf 16913129596))) (node (node (lf 22541666164741) (lf 16711590041) (lf 8265145767599913156766) (lf 3227973)) (node (lf 5838659603) (lf 17248559265) (lf 136904835899593) (lf 105563317338136)) (node (lf 1008911880453030032) (lf 663631) (lf 8855513644349823500462) (lf 123157785346106)) (node (lf 1062946280693858444) (lf 119311441666201) (lf 572022031244836926) (lf 139652339056726))) (node (node (lf 253969) (lf 3959857197) (lf 9445746397716005191840) (lf 3318163)) (node (lf 12483543195) (lf 1630279) (lf 1941739) (lf 11274838056)) (node (lf 10773096719422698307588) (lf 101553901283135817486237712) (lf 9445818464107210014896) (lf 136352327729216)) (node (lf 62126769446959) (lf 9150593986187843141784) (lf 141304358772929) (lf 136355548954736))) (node (node (lf 5436088337) (lf 11658900736126495391788) (lf 57731273252903) (lf 11543830572)) (node (lf 3468267126628559306774) (lf 128107668906183) (lf 139104127639781) (lf 11543273516)) (node (lf 6912532515) (lf 5839151123) (lf 8523800663) (lf 126457259802696)) (node (lf 132504104607919) (lf 6510321749) (lf 3227907) (lf 132504104607919)))) (node (node (node (lf 4630814725) (lf 3422871575) (lf 69825498701911) (lf 3326235)) (node (lf 46730922074117) (lf 140200551866543) (lf 132506789404901) (lf 16107044871)) (node (lf 35736342700049) (lf 7315497029) (lf 62129856897071) (lf 117659824472116)) (node (lf 129205167022243) (lf 122060287959190) (lf 17181941996) (lf 15302557780))) (node (node (lf 40133852274697) (lf 16711491737) (lf 53332690051153) (lf 3162443)) (node (lf 1253401) (lf 680003) (lf 136905372803241) (lf 117657945423896)) (node (lf 11208532131) (lf 1712335) (lf 62129856946257) (lf 138550948364346)) (node (lf 4228243495) (lf 123709622493337) (lf 140754602934462) (lf 136354475212896))) (node (node (lf 1302673) (lf 8389091373) (lf 1892581) (lf 3211631)) (node (lf 270357) (lf 98531217821735768159698950) (lf 1941613) (lf 116559507521576)) (node (lf 99517413499043) (lf 132506252353737) (lf 9445818463007429755056) (lf 14227767363)) (node (lf 62126769446957) (lf 6107586587) (lf 141304224686305) (lf 139654620758136))) (node (node (lf 11879456909) (lf 4362592303) (lf 531481937547149350) (lf 12885426183)) (node (lf 14966579355) (lf 7969930299079227113608) (lf 132507057823917) (lf 116559775957036)) (node (lf 1035923583015338118) (lf 46734747664404) (lf 974935) (lf 14227767375)) (node (lf 106114751766673) (lf 6241820749) (lf 3350935) (lf 106114751766673))))) (node (node (node (node (lf 286725) (lf 132504104607889) (lf 123709890928845) (lf 3162383)) (node (lf 14027071633) (lf 4228341807) (lf 1908841) (lf 1695879)) (node (lf 4362346527) (lf 876621) (lf 139104127590573) (lf 131952938975276)) (node (lf 216195324652584968) (lf 118761551593620) (lf 140754200363224) (lf 1867983))) (node (node (lf 319495) (lf 64874541793302) (lf 123710025195735) (lf 3211569)) (node (lf 12080840853) (lf 4362592289) (lf 132506789404841) (lf 16912539772)) (node (lf 123708011454623) (lf 14027432077) (lf 110620845065368920025317422) (lf 136351522422836)) (node (lf 7315234853) (lf 119311441764553) (lf 69827243663455) (lf 139652204838996))) (node (node (lf 79791760605864921497911300) (lf 12752216234) (lf 53332622835744) (lf 3178833)) (node (lf 17593863929864) (lf 117111747322053) (lf 9150666052579047833768) (lf 136349643374616)) (node (lf 1351717) (lf 53331750395977) (lf 508967238012370992) (lf 13893107776)) (node (lf 16040452267) (lf 123709622395033) (lf 141304359002337) (lf 16644866168))) (node (node (lf 1187857) (lf 532525) (lf 1925283) (lf 3187075)) (node (lf 4228128799) (lf 1646665) (lf 68727060930605) (lf 131952670539816)) (node (lf 125906229502117) (lf 8265082710607389065360) (lf 1007667) (lf 16912449603)) (node (lf 91880723694654925561987088) (lf 122060556427418) (lf 141303956119745) (lf 91880723694654925561987088)))) (node (node (node (lf 1409359877) (lf 417811) (lf 1008927827197329612) (lf 3293455)) (node (lf 1677893651) (lf 8523341855) (lf 66527500755017) (lf 14362402902)) (node (lf 53330676293663) (lf 1925339) (lf 8855504637150434525356) (lf 102266661453876)) (node (lf 468400752277356552) (lf 52232641372183) (lf 8523833451) (lf 16643981391))) (node (node (lf 1368199) (lf 16711688373) (lf 140202833862815) (lf 3277119)) (node (lf 1677910035) (lf 17248559295) (lf 136905372803301) (lf 94568200896536)) (node (lf 864779649745617040) (lf 15906611405) (lf 140203907735727) (lf 13893058618)) (node (lf 1062946280693907620) (lf 136904298930391) (lf 572024230805094462) (lf 131955757547606))) (node (node (lf 900812294652502150) (lf 104466155389082) (lf 123709890896033) (lf 3211615)) (node (lf 1269787) (lf 116561924391109) (lf 7449960491) (lf 98967321215016)) (node (lf 29140078370853) (lf 53331750363153) (lf 132507192107217) (lf 15302393920)) (node (lf 26941189365801) (lf 8265118743802991411352) (lf 141304358969537) (lf 136354877866086))) (node (node (lf 3288473609) (lf 8389042221) (lf 1062977070777794724) (lf 11274616839)) (node (lf 4228112407) (lf 468414498119122952) (lf 132507057873125) (lf 98967589650476)) (node (lf 3154452519) (lf 6107603027) (lf 8121147479) (lf 117661166649416)) (node (lf 106114751783085) (lf 68725718605909) (lf 3187075) (lf 106114751783085)))) (node (node (node (lf 4630618117) (lf 12148056213) (lf 53332690034775) (lf 3277079)) (node (lf 3556974613) (lf 140200686117051) (lf 66528037642281) (lf 1867911)) (node (lf 4362346513) (lf 6241787981) (lf 69826572574827) (lf 12080242740)) (node (lf 102815948431523) (lf 531476438915268630) (lf 2072701) (lf 17047347326))) (node (node (lf 40133852209157) (lf 12953395353) (lf 9371954918371161129118) (lf 3211591)) (node (lf 5838725143) (lf 1153027620231053472) (lf 136904835899561) (lf 10201096216)) (node (lf 1335331) (lf 647239) (lf 9372026984762365821102) (lf 15302344762)) (node (lf 3288719399) (lf 136903762043033) (lf 141304358756543) (lf 15302656096))) (node (node (lf 385055) (lf 483381) (lf 9445746397716005126304) (lf 3342687)) (node (lf 14631026843) (lf 56630687899719) (lf 15906726059) (lf 109962437656616)) (node (lf 10773132750418740527108) (lf 132505178579145) (lf 8892402629997261095088) (lf 138551351017536)) (node (lf 35737416605737) (lf 9150593986187708924056) (lf 141304224751857) (lf 138554572243056))) (node (node (lf 5436219409) (lf 1564735) (lf 61029808136231) (lf 12080021511)) (node (lf 10805829787) (lf 119311039013061) (lf 139104127639725) (lf 109962706092076)) (node (lf 6912598055) (lf 1744981) (lf 1040503) (lf 131954818023496)) (node (lf 106114751766697) (lf 68725987057741) (lf 3252619) (lf 106114751766697)))) (node (node (node (lf 2508919334607006007301) (lf 4228177943) (lf 53332690001951) (lf 3178789)) (node (lf 46732801155093) (lf 140200551866527) (lf 136904835916005) (lf 16107233392)) (node (lf 53328528744465) (lf 7315628109) (lf 69826572574767) (lf 123157382692916)) (node (lf 1053937981860438178) (lf 118761685827734) (lf 17181941980) (lf 126458065109076))) (node (node (lf 40134926016521) (lf 105565197238424) (lf 53332690051105) (lf 3195211)) (node (lf 13745439023113) (lf 1613893) (lf 132506789159081) (lf 123155503644696)) (node (lf 11476967587) (lf 1695943) (lf 62129856716849) (lf 139650460008506)) (node (lf 7449468967) (lf 136903762026697) (lf 1153061708313116862) (lf 138553498501216))) (node (node (lf 1433745) (lf 1024059) (lf 1925349) (lf 3285391)) (node (lf 761889) (lf 127008023060679) (lf 68727060930667) (lf 117659019165736)) (node (lf 125906229436579) (lf 123709085524113) (lf 1007735) (lf 14362001475)) (node (lf 35737416572945) (lf 4501428942933745877018) (lf 141304224686273) (lf 139654889193596))) (node (node (lf 14026940557) (lf 4362592287) (lf 4353927054535982366758) (lf 12886007872)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 139104396091597) (lf 117659287601196)) (node (lf 1384489) (lf 414377900465750036) (lf 2039929) (lf 14228774996)) (node (lf 132504104607917) (lf 8389369941) (lf 3178761) (lf 132504104607917))))) (node (node (node (node (lf 9518817198302440767492) (lf 434227) (lf 139103322218709) (lf 3211535)) (node (lf 7674638256168252833928) (lf 4228341791) (lf 66528037642343) (lf 14227767303)) (node (lf 6509830175) (lf 12175328519692063703106) (lf 130307497500845) (lf 136350985551916)) (node (lf 468400752277372964) (lf 120960574849172) (lf 8523849851) (lf 15435874383))) (node (node (lf 581639) (lf 64875347099670) (lf 140202833862875) (lf 3309873)) (node (lf 14228324501) (lf 35738289045536) (lf 136904835915977) (lf 17046683655)) (node (lf 123705863905425) (lf 14832738501) (lf 140203907735787) (lf 138550545711156)) (node (lf 130304007577771) (lf 136903762043093) (lf 69827243663423) (lf 123159664394326))) (node (node (lf 110512261177481) (lf 12752216218) (lf 53332488618016) (lf 3211601)) (node (lf 10268893333) (lf 125907840344261) (lf 9150666052578913616040) (lf 138548666662936)) (node (lf 24741763391523) (lf 62128917192781) (lf 508966138500743216) (lf 116561118134336)) (node (lf 12819226791) (lf 136904298930329) (lf 141304359002305) (lf 16913301628))) (node (node (lf 1140957193) (lf 8389140525) (lf 128658297356450) (lf 3219847)) (node (lf 6375612447) (lf 44535120453701) (lf 62129722466349) (lf 136350717116456)) (node (lf 1026919682362613922) (lf 8855378520966094717072) (lf 679987) (lf 17046683715)) (node (lf 91882494582086001678942224) (lf 1810525) (lf 141303419248833) (lf 91882494582086001678942224)))) (node (node (node (lf 2483101701) (lf 3959840803) (lf 1135030266232520908) (lf 3326223)) (node (lf 46730922074131) (lf 96114251527134608856825886) (lf 66527500754985) (lf 15033171975)) (node (lf 2214797329) (lf 128657491869900) (lf 9298226494919463764140) (lf 105565196386356)) (node (lf 8560081976655523119240) (lf 531476438915366982) (lf 8523833435) (lf 16644694136))) (node (node (lf 1630343) (lf 12148088985) (lf 140202699612375) (lf 3350935)) (node (lf 2080579607) (lf 12953460897) (lf 132506789388489) (lf 98966247473176)) (node (lf 1008911880453079192) (lf 14832738445) (lf 140203773485287) (lf 116560715481146)) (node (lf 1062946280693907596) (lf 123709622509721) (lf 572024230804963390) (lf 136353804124246))) (node (node (lf 3020005381) (lf 4362559533) (lf 123709622460577) (lf 3244383)) (node (lf 10404369013426501148690) (lf 125358017413317) (lf 549499634927362090) (lf 102265856147496)) (node (lf 24741763391493) (lf 62128917192721) (lf 132507192107185) (lf 126456722931776)) (node (lf 35737416622121) (lf 9150593986187843240088) (lf 141304358904033) (lf 138553901154406))) (node (node (lf 5435957257) (lf 1024053) (lf 1892455) (lf 11275395112)) (node (lf 6375596055) (lf 468418346611163144) (lf 139104396091627) (lf 102266124582956)) (node (lf 56628003282983) (lf 5704933395) (lf 991351) (lf 123158724870216)) (node (lf 132503030849709) (lf 53332555767885) (lf 3195139) (lf 132503030849709)))) (node (node (node (lf 2483200005) (lf 12148048020) (lf 69825498701915) (lf 3326231)) (node (lf 5704458261) (lf 140200686117039) (lf 62129453998121) (lf 15435874311)) (node (lf 6509830161) (lf 7315529805) (lf 62129856929839) (lf 13893009460)) (node (lf 129205167038635) (lf 122060287959238) (lf 68727664902236) (lf 117661971955796))) (node (node (lf 40134925950981) (lf 16711688361) (lf 9371950412022486253726) (lf 3227975)) (node (lf 84023517438318590189256710) (lf 565315) (lf 128108474212521) (lf 109961363914776)) (node (lf 2617548835) (lf 778319) (lf 9372022478413690945710) (lf 126456320278586)) (node (lf 4228259887) (lf 123709622493385) (lf 140754603065566) (lf 126458870415456))) (node (node (lf 9961593105864873607174) (lf 8389091381) (lf 9445746397715736690848) (lf 3178861)) (node (lf 2214813717) (lf 98530627489893313900199942) (lf 16040943787) (lf 11274936360)) (node (lf 95119098552483) (lf 132506252353741) (lf 9445818464107209818288) (lf 139650862661696)) (node (lf 26941055115281) (lf 1794139) (lf 141304224751841) (lf 139654083887216))) (node (node (lf 2951695242168969035784) (lf 4362592315) (lf 531485236149411910) (lf 12080701492)) (node (lf 10671579287) (lf 128107668971721) (lf 139104396091621) (lf 11543371820)) (node (lf 88859811084653856798556166) (lf 50583239802948) (lf 7986798679) (lf 136352864600136)) (node (lf 97318390276241) (lf 6510321741) (lf 3260675) (lf 97318390276241)))) (node (node (node (lf 1105927) (lf 34088216215574) (lf 69825498701855) (lf 3309863)) (node (lf 5704425477) (lf 1144019871287591070) (lf 128108608659625) (lf 16643981319)) (node (lf 53330676293657) (lf 14027432133) (lf 69826438324327) (lf 15302295604)) (node (lf 1053944579064422562) (lf 999917878962077846) (lf 140754468831452) (lf 131955623329876))) (node (node (lf 40134926082057) (lf 136351522816152) (lf 53332689952801) (lf 3244363)) (node (lf 17593863946260) (lf 46734143692805) (lf 136904835670185) (lf 15302066200)) (node (lf 11476983971) (lf 1827023) (lf 62129722499121) (lf 12885450816)) (node (lf 7449600047) (lf 119311307448473) (lf 140203706269886) (lf 139653010145376))) (node (node (lf 1302663) (lf 4362510381) (lf 1876131) (lf 3309935)) (node (lf 761877) (lf 963883583378350214) (lf 62129722712109) (lf 123156577386536)) (node (lf 99517413531813) (lf 132505178546321) (lf 974931) (lf 15033172035)) (node (lf 62126769446953) (lf 14967087323) (lf 141304224555201) (lf 62126769446953))) (node (node (lf 10805715081) (lf 8523358271) (lf 16040927463) (lf 1105987)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 139104396091565) (lf 123156845821996)) (node (lf 22542605918217) (lf 50583239688212) (lf 17249018089) (lf 14362001487)) (node (lf 132503030833297) (lf 123709890978005) (lf 3211529) (lf 132503030833297))))) (node (node (node (node (lf 1335431) (lf 483379) (lf 139103322218701) (lf 3244303)) (node (lf 1543675923) (lf 8523341883) (lf 62129454243913) (lf 14228185172)) (node (lf 35736342749209) (lf 1794253) (lf 139104127393965) (lf 138550008840236)) (node (lf 468396903785332744) (lf 1761367) (lf 8389615723) (lf 16107044943))) (node (node (lf 1122439) (lf 12953493673) (lf 140202833862871) (lf 3195197)) (node (lf 14228553877) (lf 12953575601) (lf 136904835915945) (lf 17046757502)) (node (lf 123708011454617) (lf 15906480325) (lf 140203907735783) (lf 139650057355316)) (node (lf 130303739125901) (lf 119311441764505) (lf 69826438225983) (lf 15302574166))) (node (node (lf 110512261243017) (lf 104466155389082) (lf 123710025212065) (lf 3342673)) (node (lf 14563877013) (lf 125908377215173) (lf 1925227) (lf 139648178307096)) (node (lf 29139809902627) (lf 53331750395921) (lf 132507192107241) (lf 117660629778496)) (node (lf 16040583343) (lf 136903761928345) (lf 141304358969585) (lf 17047519358))) (node (node (lf 5435957261) (lf 1024065) (lf 15906709733) (lf 10200743943)) (node (lf 2080595991) (lf 44535120453641) (lf 13429734148749316948012) (lf 138549740404776)) (node (lf 1368103) (lf 8855446076609906966672) (lf 67078128812082) (lf 13422420040)) (node (lf 91882494649641645491191824) (lf 53332555817045) (lf 9482770504547611443392) (lf 91882494649641645491191824)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 1135028616763703500) (lf 3211543)) (node (lf 46732801122323) (lf 106115691405487) (lf 57731273269289) (lf 15033491552)) (node (lf 4362346521) (lf 1679437) (lf 1957999) (lf 12080144436)) (node (lf 32438613270563) (lf 531476438915366934) (lf 8523833403) (lf 16912449615))) (node (node (lf 1122313) (lf 16711590057) (lf 140202699579551) (lf 3178821)) (node (lf 5838675991) (lf 17248559281) (lf 132506789388457) (lf 102264782405656)) (node (lf 1008911880453079184) (lf 15906480269) (lf 140203773452463) (lf 117660227125306)) (node (lf 1062944631225090188) (lf 136903762043081) (lf 572024230268092478) (lf 138552827412566))) (node (node (lf 13691388045) (lf 532539) (lf 9445746397716005191888) (lf 3277151)) (node (lf 120409073901723) (lf 125358554316997) (lf 16040960235) (lf 105564391079976)) (node (lf 29139809902597) (lf 101553310987325458780586000) (lf 9445818464107210014928) (lf 131954281152576)) (node (lf 62125695688745) (lf 9150562459341049888920) (lf 141304358904001) (lf 139653412798566))) (node (node (lf 3288604689) (lf 1024045) (lf 61029942616135) (lf 11543085063)) (node (lf 6375858207) (lf 468418346611146760) (lf 132507057873069) (lf 105564659515436)) (node (lf 6912548903) (lf 6107619411) (lf 8523800679) (lf 15302459464)) (node (lf 132503030849705) (lf 68725987057749) (lf 3219847) (lf 132503030849705)))) (node (node (node (lf 4630683653) (lf 4228276247) (lf 53332690034719) (lf 3244315)) (node (lf 29138736029701) (lf 140200686117023) (lf 66527500509225) (lf 15436144742)) (node (lf 6510092321) (lf 6241755205) (lf 69826572574823) (lf 116560312827956)) (node (lf 102816082649251) (lf 999917878962077846) (lf 140754468831452) (lf 123159530176596))) (node (node (lf 22541666230281) (lf 16711688345) (lf 1843297) (lf 3342663)) (node (lf 86871620378758) (lf 581699) (lf 136905372803273) (lf 116558433779736)) (node (lf 225203073663139875) (lf 909391) (lf 1974385) (lf 131953878499386)) (node (lf 7449485359) (lf 136904298930389) (lf 140754603065534) (lf 131956428636256))) (node (node (lf 1187975) (lf 483373) (lf 9445746396616225063072) (lf 3309933)) (node (lf 270363) (lf 98531217785703672605851654) (lf 1925291) (lf 13892911144)) (node (lf 99517145063587) (lf 132505178579089) (lf 9445818464106941382832) (lf 13422362691)) (node (lf 62125695672361) (lf 6376104027) (lf 141304224751809) (lf 138555109113976))) (node (node (lf 9731940489) (lf 69823350956091) (lf 531485236149411878) (lf 12483354682)) (node (lf 12819095707) (lf 8560262142083443769540) (lf 132507057823949) (lf 13892943916)) (node (lf 783718705347707014) (lf 50583239802900) (lf 974951) (lf 138551887888456)) (node (lf 132503030833321) (lf 8389402717) (lf 3326211) (lf 132503030833321)))) (node (node (node (lf 73735) (lf 64875347197990) (lf 105784551419033653416149022) (lf 3309867)) (node (lf 5704687637) (lf 1581121) (lf 136905372803303) (lf 16644104312)) (node (lf 53330676293649) (lf 14832771277) (lf 69826438324271) (lf 126455917625396)) (node (lf 1417261) (lf 122060220711062) (lf 16980476124) (lf 136353669906516))) (node (node (lf 79790579942186610048679940) (lf 136352328122520) (lf 53332622934096) (lf 3293515)) (node (lf 13745371906056) (lf 11953832472922519257092) (lf 8855486620552901755048) (lf 126454038577176)) (node (lf 1368227) (lf 1958095) (lf 508967238281003088) (lf 109964048269376)) (node (lf 16040468655) (lf 136903762026649) (lf 141304359002361) (lf 15436906598))) (node (node (lf 1433735) (lf 532533) (lf 1925351) (lf 3342703)) (node (lf 414348759649124364) (lf 1035941177416278150) (lf 68726792478765) (lf 15302197288)) (node (lf 125905692598437) (lf 132506252353681) (lf 974899) (lf 1867843)) (node (lf 62125695639569) (lf 14832853147) (lf 141303956250849) (lf 62125695639569))) (node (node (lf 11879456905) (lf 69823350956079) (lf 131407277777095) (lf 13422878792)) (node (lf 1318945) (lf 8560262142083443769480) (lf 132507057627309) (lf 15302230060)) (node (lf 26940786663433) (lf 120960776315076) (lf 17249018073) (lf 15033172047)) (node (lf 132504104607913) (lf 139103322218715) (lf 3227913) (lf 132504104607913))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x246449948a9804223aa3f2c5790fc918ee19b863a867f0cfc4544803803e200a452c4f3117d14c610388a482eb008c0ba435186620d4215fc2b5057d148e19b852288430cd4210441f866a107a160c2b50581010e00f80428083007c020403f803e00fa16cc02505b10b5e01282d685ab009416a434f86620d3a05ac02101690d9619f89068093009c024433986720d921b1c33906c50d9e19c836686c30ce41b040b7805202da0d6c1c1035910ce19f853082ef00ac0bb4179805605e219ec33d086514ce19f8532886b0cf421a4431867a10c229ac33f0a69012e013804a81eb00a407a48fd86d223f2304c60900a9205605782228c970c1440a864a8bdb17b4002496d82de061a4b5c4930f8125a6054839a92cf10442de47ff87de16522f4c205043d054600281510bd2198c30d46598cf61ffa31dc3050a4618ec332865892cb10441ca496387ba16e233bc72b0ced05560aa81aa92c314942db495f8b0a16524aec4f908d5256e26785b692b3034c12249578526090a2f7c5ef00a9130e261846a92ab10444a9c50f0b7925463458411072d253e22c8696929b13e44a5c15f08d5251628b8476873b0b6c1ce4735928a1cd24a4c4590e01251e38084590dfd18ae146862b00a9182632d860887170e2c23c494588b21cca4a1c1671283143c240493f828606c249ec3df048924ee13982b2927300bc17f493786d20dd249ac697001124ce2ab85590656133c18649318f9211643e0492f87ba0e52496c4590d7924ae22c874a864b0c9418f82f69253052c36f4927805600b42404925884e0e52491c923092e122c37049238da612343b849218cda125c33f491f813e237248ec90b0e95246e18487ee92330cfc19c8556922f15841ba491588b21ed2489c7b5122311643d9490f88b21f22486c029005a0e7a33bc67700c1242e22c874c921302a42088398920f116422d853488270dbc209838c920b16142d649038cc617a400246318cc218c2480c1b30a8123fe05580be8bff19842ff48fd815e0e3a3d8c5790f6123ee196804e8c83190418248f9840a088a47bc27503f11f3e3e384590f9d23d61d1838091e7022406148f18136030a477c3ef06ed23b62b0837691d702b405585f291d308442b283768fdb10441cf41f9815e15e411041eb83f207ac03041e383c61fb402a48e782221112472c50f0aa9238e05780bc8c0b181402a48e1894a160a46fc0550c86198c30148dd86d20dda46dc1630429236604a88d091af0d24222463d8c7a0c1246ac32d0361234e21d80bc91a3044446648cf8962160a466c03d0185232e04d8378919305340c548c782d60a0c10f48c582de11e2461c03d017d23061d9881c917f06540d748bd892a0d2417648bb8aee05bc10f48b98042008c11148b782de123c0c348b587be034a315c6090cb618aa0f7c1ef00c122ce23080089163080c0f88060915f13b431cc4fb061917ae2f58639060922b60f0834d0a8922ae12283e10b7922a62678533038e070c12141318ae604b628b84890fd101660968059026116c60358069054916be1b4838e8ab716c42ad85ae914f157c2b185ac914b15cc14382208ff71fec10a48a382c61b7a450c5d91081216e0c98242908f216c423489f87ca0e1244ec5cf0b6d226e28b853e913313642cf48978b8a166244ac2db073d224e0ae8891814a0852447c63b060922362df859a91170a6414d806091131d2c27a874e910f170c442c4270b71220e143875485230a3c1484881883216b23ffc7ff048521fe25b858290fb0a5414b806090f70fbc22248798b7e160a43bc193035521d624288738dbe1164370487182b20852437c2630d9121b62e3858290d720fc35e48698b3e140c35e47f58b2e116c3fa4867864e0c942cb4865845e1ab2431c3c10baa160a430c4f50b2d217e29385b690bb13f42cb485b90a20bf417f82c506cd216616782f890ab0b6c1cd484790aa211a42bc67b0ff21d2a42ac2ff05fa0b0c1b34853840a0842148c29100c1214619c833b05fd213e33887f90dfd212e425871c909b13d42ed8598909719d43fc4849852616e2423c2ff05fa0c7416748458bb62102421c1270191029e05380c8908313f42cc483f88b21afa41ec4590e3d20ee34d800890731a7c00448378cea002241ac5030b3120ce338800882ab0554004483187e20df2417c6bd0cd21fe2416c5030b3d20ae116882984661c323bdc6870ef60182413c67b0011209633b80089047170c3a448218bba166a40fc3c707621eb240ec49b0b05206e07c80d290330a1c2d6481780aa0c1430288158cca18ea409c4ab0b052046202838089871164261480f87720e02406c3f1022e1102405c2431013050400440f581ea02da403c4190881201627c81fd036201ec2ac480380aa010c30186630bf520062bb84768fff064c004460d8c6e17e602a85f90c191ff61fb8440835b04f40bc419d83f60aca09dc1b1035a04ec0ce47fb82b200223fcc45d001117ce00280550bda199430245f1800a17cc2f847f789ea16623fac3ff080e0c323f9c08904291fc600283050be2198431e47ef8616103a2fbc0050bf217da3f6c6030cc618823f5c52b0b6d17be30285ef0bda05a400247e982de11da3f3c579015e0e423f2c0b3083609ec3f1c38f0aca08823f0c34507ea11123efc3e9082611023eec2c706fd) (ReplayFast.packedGroup 6 0x220bec17d04452ac61f4841508812abe1a4843e955b036406e844495570fa420a843e90bf170442f4aa98a4e2a82553c3a307292a962768598954701ac03685449543109c2e685b480d301b40348442953f158c0fc4a9d812a237254dc3a5070117be0b585ee82fb05f405f4a998aee02bc16983910aca088a54bc49f03892a561f78440947f2914302407d8782177c1ac82ff009201f403f8a3f08aa0f7445f41c58a4e217c2408461038a05da549c3a5016d2a461ee833c946f28dc0604a8f948a088a546c311102d2a2e25b886c95130eec43f4a878a36144c40b4a8586d2026c4774a8382221ff2540c349088502de1cd80b7072929fe283859e816f03ec05b49c38a76265c2c585aa86370a942ad88810216047c28d85130b1a205c4e18997063610fa53cc58b14f129f61b4838c94f709fc0e882a491330f9444c4a798b1a205a53bc4010701265e1a689968a9f02bc0fc8565071d06fe2ac854f037e14d253ac09311a10d962ac854f037e0d9230dc2d1072515762b2855d0c3529ce2da8411088529c61a484950a8529be200859a94db0eec4704a6b8656166a534c3e50b35299e2b08a4094cb0fc446e4a6382de2052530c3b70b05297e279830c94bb04744664a5b8baa268a52cc1110179231616988c494af10142ea859a94ab133c2cc486790ce0b32529c4050b3508061d2839483df08040f74a518bbe160c24f84b705bd293e1d58924949b097c3a94a4b8c6a18f2306c47708ea05b430682d4949300c404880c2948f158c2d54a458412082c2f648c5891e15dc4624a4381420852520c571083216a251fc5df06b20f0422b49df8b92277a43dc34d023621ea4e3c287138d0a0e14282830be928f622c8a3b88ba24d2070c0e101da1102481c1bb036e0612463c207118d237e10380ad11bd054e4818152947314942da4a37843606224f1c6271432278c40b4a358e6611744124657840e22ea273c62503cd0c16182865709cd17962f28a3394661eca28fc51f0b5528ce22e868e9463042405680c0945f144c2d54a2d89c21652515c16302b620ca05dc0bb030d28a615c82b506e923264bf85f1006223224bfc14502d2061230dc21f12fe08820a9c61b02a5289e31a82d508f128960c581350311237e1428220869f237c1a747918f220c32511c79908b21e6a510c83d0e3918e650e8638943f00dc08680c28f1313f42838788943b13d428087898f120c3231cc7c10f0618e2501c72109ea1c722d7c4fd140515ae2b585ae8e071c0c27a86fe943709cc2db4a1985160a243024a1781d602f250ac1150889270e2a289c3069a1812509c185001a062228ac5ed0be2181428a863c94230f9c2204a0f8042007c0604a0d89ea13f437f4417882e1102505c1430429208e2e285dd0f791d5641187549413170c2e087b6940f0cc419b8542940b0c4c188837c9407140c3e04a01823a27fe1988335088527f60188019031527ee2b289c893f30d141f6843e93ef0ddc18b837893eb036c1bb49eb93d6107a4f9c2b9056a0de24f8c9f10eaa17043a749f18b8a176c3ea49ef8e4e171438649ed83b6046415249eb86d60f5c1bb4075823601d24f4c36b07ce10541ed49e78c06181431785ed06da0ddc1bc8317057d279619b83350b5101d601b81df069a01d24e1c5450a820d144e149e38a3616aa36bc6d70619020617e82f7010201224f0c7c508ba241a4efc3c1119d277628b856f0b51276e221853b0ab527661b583e706ed10f62a1843d0ab5275e27e859e93ab15c43d649d38f86274622e8838939f11643cc47438e860c324c1c983017927361a885eb0c851c5638a830c9397133c21949c9812a0fc41bb49c78b1e22024e2c3e707da19024e1c5130c4d22062b88880938315bc28b85aa937f17d431a82d6934312dc4d049bd813608424ddc3af119d26e62558550936f02bc46149b58b8a166a4d9c0f701fa0f8a4d8c7cb135f11643e149ad882a107440b49ab806e046c06149a990e220e24d3c0c3017a00dc454418f831e04da4d2c36d06ed268e1d58582894b12944d0c3af0b05267e3e6899d88b21f124cdc0550cba148a4ccc4ab0f89262608e8988932f0d1440b499585a20e5a4c9c11d05492646230862c931f050c3f9498d850e15cc103853112fe087a4c5c24f0e71262613e8984930f04744c2c1dd0549260e4848440917b00f445e497f82d625fa4c0c2730b7125fe0b488a892fb0af41be497b83ae15124bcc8a902d6072c0c4497782d205140c349758666183416c46ed849e098c37649738ba625c624f858292df175c2cd46498ae6087a2f9c5f90ca50cee19d86490be524ce1ef82489233081411048fd8af223f2347c68f0011241e351800891d719a400446878d0e0022447c68b0011199634980088cc71a9c00446618cda002232dc67f00111946341830c8c931a04004463f803a0022316c02d00110cee33e8008835b00ac0d642e186760b8216ec33b05b90b7e19d82de85b30ccc16c42d786660b5a16ac33305a90b6615b82d885af0adc16b42d5856e0b5230cc62d0c31185631686148c0318b430043058ca20c1202ac65100a9001632d80048c23198430846358cc218d2313c665111d17b633285ec8c17199431346038cc6180a303c6630c910c1631f830480ab182c02a46038c0601522fac60700a900162fa8004917f)) (q (ReplayFast.packedGroup 6 0x2dd6127882496e70fc448f4b718b12159a56cc11515b129f620c8a7c937f0ccc4df4b6f856e28743ad4a4b8832220450e8937087e162c2c682d70622292a5b6cb69125710044954b6996d2166a5b5c4f50f8d2da62cf8b6789fa179a5b2c33d073d2d8e15e837496c3042c2204b5f84ce1eea5aec2670f412d6e37487a093ab1e8c2b887948fb327543ec4b0d8a5a2c343934b5195ba1fe2217c42f0b7114b62b6852c92571024460c45f061914be41182ec885f10bc030452d8a5a2d444d7852d8a5e08dc296892b046e23025acc5730fb52d163ea85710f551ef63de85710f49256e3ed85710f5d24b621685b48e132cbc2cf452f8a5e097c3a8452f8a5a14bc3848239125715dc35f48c18a5a24b2384c52f08b214b411c86bc8a5f14bc12f895a8a5f24ac297826116b21c244ce85bf11822d125acc20f04752d5e201878c96ab13cc18649258756109c52d8b5308fe2492538c1dd14e11ec62b987b0894f129c25e82de9283059c168894096a7170c2da452d8ada14b259ac74504c21e82296c52d166a2d462bb87ca947728ec3df4b4f88b60b225a6c5c10b352d2e204830c89231f04248876e96930bdc161830c968f125c3b74b4588c21992164c2c906192d0e292830c96830f944da4b3f88b20b7a59ec5c30b9a1f4a59dc8890b312ce65348440966f125c2498772966b14b44d74b338812100422d878c95670b7c1ca491b9236018252fc0eb018105de04480bc827304e40bb4867880a219a458c45b0f251a0e3418a5e83df1a0c0f741eb8d0607aa186c6830619222e341888a90fb1a0c43e47f58d0622c23e7c6830fe90a46341829080c31a0c030452d8a5a08d43e7825f04d21bba3e7c52f0a5a08d452685bf106a1f3a4adc5770e991f3e12f874a8e13097c2bc87468a5f15cc3e7452d8ae602e4107895b04762ccc38485cb156609541358a35052615dc2db87010a5a14bc230819b12ad2ace2b987090b961b9c3838ab30aee052c3e68b350b0626f41d287a08e131c2413587da96672ccc5964b3589361f12599c0b9041e08ec2b98b3310b615dc49a84590cc92cce14987cf8aee1f3a559c5790f5d256e5968ab30172083c11d85d70b3229ac2cd8b3305261a0c4ad896306192cce2b982690e112ace05c820f0476175c2cc8a6b0b3620d42798b33165a0a4c4b1885b15652cce2b987c69663094451a4b2f880210243c6486790ce0dfa596c253146926c62b789b096571f5c3dd83ab0f5d26662ef8998965316bc38384f90fa50c4e22083130885275e3eb870513ae1f4244cc899088928561a68a14964f0b4c1c64179827e05e2592c5ef0445037606e80d9088127d606c89f493bb15844ee413d827a05da3c1c5d30b311a0e34187f90f052c8e08f85f8964305bc10e4b1f871211e258ec51d0c4d2c6e04382229633168414e4b17841602ac1114649840e192229ec53d0f7d2c5622e87c696271c0412e871e96230f041d582dc961f1e6404d86bc8abf1e9c54c876e844b158c10f421d844a157c10e4b0d8ae21c62484c9090b5910f621e82a496171c840ee86ca96131b740ee87b6960f16144404b038a6e2c0c36f4b05840a07e252fc50714bd1ba620c89048dc31b4c36d86e90dc12c0e3e084950edd2c062df8a6b94d6166257fc2d30af211e2374c6e308ea1ba2324c2870c912bf604d837695f7077c0e7885095f3163420a85a90a7210fa179c4ab08d615642c1831d05e60d8a042c55706421542025c04b01092bde1f7837c95eb056c10a4af38b5a06f42d44af1823600dc06049c3874a2a4c54489c2958f134c121487f8f3a2b1c43f4aef807a0302576c14f028e17c256ac4f709d61e4254bc7771532267a543c9df0f89294645388ba933326642c149e78a5615424e1c97105bd0cc619889c293c715cc4f1491b80b6246a18dc419063527964f989e693c727944f144cd8662133248dc02d1235145619b8514937b08144de4a3f803e28fa50ec57115a926b619b8a86932f0cc44cb47e38af21f8a2f7c0230bdd157615c855c8a9f15e42a7463f8aee1fa219dc63f0675214619a89ac908f214442349e98b8e2a5a03ec4b700f908360168a50831f08340c747eb8b9e1faa436c49f10d925d62c689e8904700944ba478989e61e223aac4f114391c0e41187548b5f16bc381485d8bb6217237bc6f706191cae395830c8f1b1e3418642e1805a0b8216fc02d05bd2bae24481dd030928fe01b8031147d2ba62e9884095cf06541244ae589e61662571c0af14b12a660b78a988f271e4c1864ae18e2211d438c453d8ede11d43d344cd8a7a133248dc43305be0d6c48d844e95bf0e7c178839895bb00a4016839a85bb00b416e448788b21c7223ac4870a2e11d256dc34b023e111256cc34b08852b5e1a582ee95ab1064440856107192b4e2c285a88a77156429d855695a316e42da8a55838e29542194acf8b6e16d407e843084ff15bc13f85210b552b360ab883295971eec2e987b695930c9c1674ac78f42174c3ce4ac58e8e076437d4ac3958617842eb87d295871d3c2e987529583209c2f0883a8fd70a543f54abf8ae62864302841d0b5914ee2678534899b265c29d84cc957b025c01980c295770fec46e4a4d84da293223ac2d30ae211d255cc56904fa16b2457c78d115d2ade25482db09012ad6004888f0c5a00a41cf4ab38ca2) (ReplayFast.packedGroup 6 0x2ee43b84001817200040bf87790eb21a1408b879508320c4c2a9400185a609f405c880d0822107420c8bb908761efc00081db0f4d00061f881170b4620343c289ff054a07343028a290ede2d1c000809d178510ee2c9827d022e26141318b290172203420c8bb9054a072421d848702c606ac297845d16e914be22c81931269121e05c880d08322ee41318948887702e45c0825f101a10645dc84871721042e13e87850ab60cdc13e85ad114e156c2b0858b0b1a087c5c381bb07ca10fc22083750622042c320417f870e273c0bf43338b1e2424298417f97721e6a020c18914260102000c16b02fe28a400041db85b60e74054833280030cd40b58169000205fe21d8439054a076c0bf852e80031e1456d80010c0a0884522856516c50efe22d86d6866708844b288a685a70ccc1df83a705a61b743a487b90f4a09f41c58b5f0e92098c37e8b6d0f691a562008b4a85a70ccc1d383bd177e0ccc1df83bd074e0b4c36a86d10cd61b9436d86d30627106413e81171572158c10f87e5054a2b6418981b314f10b4e19983a7077e09f41698b99160e1ba43eb42d386660efc1d383bd022e02e43ab827d022e1d9c462869505a6045c20c8a810b26098c49589d685a7106413e8985157215842c5858d16de0b4a34ac7cb0d2a2e123b3c27d0f5a125c5da87a904c62db437d47578eae1d9c3ba876b0832154a169c38d05a6156a1e4c31b0fca287444088a70ab6162c2c6899b043d0cce1998749079223a612f82310e351bc62c987b715961fda1e4c3330e921b7413e87b907920ec448987a48b47076c08982a487930f2405c87490d1a1ee43ae877f173d0cce19986cf0b460ecc3a386f10fd308c438646f196e61d122d1c74507e219e439e87410b460a2c14486f10e7e0ec43a3841906d224dc53e8441087e0ddc188811501aa29e450c89bf12ea2c742d446f18b460a1c3948289051609cc3a8851d0b4e125c3a584590fd21d3231fc09f11d218fc1bb451d8e8a0fc433c873d0e8210fc56c834314f216a43a58245019625d440b84590a3a1d3231fc36d15d9168e3a283f10e7a1d0429083b10e8e10641b489370882229c1bb8017022a041452545218ea21d141f8873f013a168c08a874b0e821cf433c87510e7e125c29085ad14a2229c2ad843f155e162c2c6821f06862ef22d1c7450e7e125c04e83f1088211141a585a30e95027604e82bd1061168e33c873d0e821486485816f117618fc2d18a450a422afa199c33304be1b2c13186c909fa1b7a199c3330766273413e86f116b61e52378c2670de21eba4e6c27d022e0a9412f8231103f2dec5748b0a8217042c59143338666207c48bc2670fad207e13e80b904ce1e8440684190f5e0ec43bb8497176a1dc64ce8b9a8de31064406433386661dc413e8117054a074c38280c7135113f606388da866709f427e838708320f2417183330eb21de408b855384fa261455c858b0b1a273227ec27d0de20f243be86890f2a0b8c1f88117103e26143d582a5172e111425081c903b607340e9841d06821bec2fc84fd0c8e154c1a8850f0622245c2d546f184fa02e41d88117054a074c37880c70ee21bce46d86f28f0b0084011821c8de721c433246f1822e27fc33786f10de6125c30789468ee32e9413e8771070e0f24171833317011dc613e80b916fe0ec412f87170e22121c24b87710f092efe36787470e7e231448e4bb78dca1b6c3738bb388322eca583c41904fa2dbc1c58b830fca2c1c4408a1d114e156c3c7858b0b1a087c18d899b82d6266c08f82d28f0713d43c14bb38b0a2ae2589c11f13350cce5db8332903f207c3d4492392461f2c24787748f0b2ed43df4771976a1a543c2871f0ee22c4c48c85e9105a05ac0b483e500032b6c07086050bea2efc30880010169244e489838b82de1234528838b16412e7e1c3876d092e244c307c27d02de22ec5288b210c7e082410580ed0a4202d43078613176617b2037c06f173d292e10f8221016217ba199c38716de29f4440833305ae162c2c68a4b0c660fb43134bc3948a087a4cdcab9114e156c2c588b9066e266a5e0c159111d2efe51485ed148a0db4110808706ed2ef60b5863a9777159c2d28476976f1064528481f81722edc1d8881f0db62ee6246827d17692ede369877504fa248c5dac16f11762c8431f84790416229c01083370a420adc20e80b50c1e184c5228bb38c12076c5094bb1842a2ebe0ad866093bb166428384f30b36100418644b593ba0e3a023c047058e12d417e4bad84be1c72570cae10e3d2eae200840908be1c525d4c06903112e9e20c87a8974b097c3914ba3848a2e8645a838096cf098c2cd859f16ce1baa5cfc0730885284620a8a108c5b11743164b9d8fda2032570cae10e4114f629e87c09737099c3e64b9984ce1eba5cbc80d0f292e5612f8b9384ce1c92428c5ab04fe147442845a38b4611da5c8c25f0e3d2e3e1278a3493eb27d42204b8d84c61bf25c5c2a308812e26034818a85730adc15c875b08320e325c3c59f0b3613d42f34b15962a198a5c2c41916de220450e855b0b161634199831b022e0b4a5c1c021004a0e4a5c0c25f0e2d2dfe12f871885a70ccc1528313139a0734169863a939b0a94189844303b6273218dc1dd09260c6a385c24f165a1c2a5bec25f106d2dee12f8b7984c61baa5bbc267120d))) (q (q (ReplayFast.packedGroup 6 0x38405a403b8076056c2fe862504fa08bc5c6810f054a2ba4584463f82d628fa312c5fd00762e3430bc7b9021e025405e80c30d1a1dfc5b483e506ee23b446e856506d609f40568ab9043e16c42d5841f037617ca307c5f3083d180645186c88bfb09f401d8345823a283c1f8811d14220e0c51484450bfa0d1408545fd823a28441c18a2901c2111402880951062281406182e90bf909361268a348bfb0d4432286430c4e180c2c5851e8027004c1be45f78966140c4a5401380260892085c2a503c2042a0adc38b109500ee002803b0d82056c2d1c7830d79056e002815b04e609dc3578243028223aa0adc15b000a1aec290c52107ca2e1c35e452180a21af404483770ac216b433386b308b21afc4288a05022e1112272c31b08c21afa0adc00507161ab40ad86bc80770e2c01d80050d5a1394002851d8d7a001418d883e89cb08bc354415b842a056c475403b8a6e001435d85e709ca29a401d44e584e609dc357843d848a16642cd8a6b07be2b1c186403b80760ddc2b089c110d500ee04486bd0d86014407086670d661ab428e849303ba00ec10a843d15f2058c4d684e50d55147635686a902c210ee10a86ac8077038424981dd030a10f42a281bb0a2600ec4cb438b84be215a189c5070e8508961be8445018601b450282e906a2010c300864683b701a406041cd8b3629ac0e6419589e606540d541cd927a102a0aac1e1054904b61f683450889042e53d82a50a3a10744ed40f78bda17f402140b5816a16aa047c58d082a16b201dc58d082a2e2c2d64005800a2c5200cc03b0bdd00160028001003208b438d401986260016000822d00321c3424380010472006407b800480a713cc0ca88a5035607d40274019800208b400c8b93149a006600082390002001412f822d0cea1c2c13186eb16ce1004204871509e606542cc85e703ee0552002c005000200643a9826d1055006612f8267045a1c92002c00504720002002c001000a1d141168b80800b0004029882b00a60014143872904e609a40964005800217a4002841914fa156c0ed84730e9a12743a54005923217a433c873d0e8202e408583f1013e023c429883100320012085c205026a0e2a029c053045a0002029c00104be2de41f8871d01c2067c389870f0ce609f40bd810b082a045c15280b5088a16ac029822481c310745b040b5854a11140db81cc80a706cc0e64051823e0a940398444800b17dc00285ed0c2602d4029805101c22afc2c589c48717027c1084383866e0cd42ad41db883217a42ad81db08e61d321b7c4ed06190c6e13e843a8627097c3a44001862600044748748862700043d9800101721dfc3ae868d0dba1d243dc8915040309f4246838b0c1d03ee54d8383058e0b7c100839b01f62a42169c419155d0006000885685930dbc1ed412d8cb21bba07bc82704d22cb43778b6903261004069400181ee000418980f71499034e12180d3049103de00082310002097c13e8117103e0a92000c00104be04b41648bb7122e148405c80f70b4609f420c8ab90ac616145b7821f11721e3c3f2816b05a60c6c58945a38f5e099437d8bc1148514863928bb30e310b2609682c90daa1b4433586e50db6045c169c41904fa2ae42b185610b16163410f87e5071a156c22181bb08e60f22164c25f00020b2416987228793265c291863b0cbe0d1c2fc42d384c61482164c12d04be000416980b901ee0b24050811707020f942008409100e23043d442c984fa19cc38787130e3210641e4412d825a0b242a9c2670dcd0b260968917017203dc133899e825b000412f812d0d961b7c0508bb0825b0004169825f025a0b22297c401169d0b2639182c90f85148638280a113510b260508b33070104b6000825f05a602e407b812d04c60b2456e86ff01421fea164c71f17562d9a096c0b901ee098c41e80a107020e0c46d84010e02117c16440f784fa0e2c5dc400181ee00043f480f7025a121e1368752825b03dc00082d3090e03dc367867b025a1482243c593090d1486459874c890f1d3c561858309561d2a07bc00101ee097c243451d935a29e42d5448784621b2a1bac55b0b5a16344d6433186d20db405a408f811e269207bc00105a603dc12f831384ce0cc207bc11704be03dc118827d16160a9207bc25f01ee174c4b982310e3e106438c8583096e0c4a07bc25f01ee0dd413e8117130903de12f827d12e608c4528871e81a703dc069443b9382158c45d437584621c82198c2310e490c4e208846d15650c1638f89730e41076e2f48a7d1282156a000c2d300021b3c3a881db060a169c48e830f82de1234400406787e2027c31f83770c2e17d41b68115019a111403380de860b076c143872905120a2c139874b0e8a1cf41f887410882045421f830f0ea616143ff826f15a627d429c831509920dac182430f8e8219e430186430a3a09145c383df08160c3c53583510a6e179a0edc7450ea219e439e87410626104420c874706621d340ed8520866305bc2468b210152265423c431387e216b44538441087e15842c5858d043e0454082837502d62a32000c11700021b54368866b0db209f41f882a5101a2ac42228263083a07340f2c1b3036e291c10f41cd80e60154198862503c90276281817f0cc10006000809d0f8505fe0ac8876813b2744000c0b900022d74133880d0832) (ReplayFast.packedGroup 6 0x76436c879508ca1da2385c2df15251bc6378852d0ade20f2378c1d917011b461d280b713220b7a364c38b0e2d1abe2ea83b710cd1aae1cf869d81ea0f8a1c1c383122d192e1d28b508c1f1ebc54c87768c031db43d28a990f6913a606786d889cb1c5c58681d887071acc1c144a789fe15621c1c00101720e0c25382671526267416f44a784ce1c94253822f0dcd129e13384a70001135e54f837a894f1ddc3d78465815e00f420fc10f01810e7629681d916690e0e2b981d916b90dee13e888081b302bc06c894304390d3e3cc80230f81042e2d089d500462d12081c3fd16ad000608180011749006601a801882070004085810304be168414f8573000a099c52b8724818b03141cd410384be0004081871682170004085428194b6129c05b410b84be1ab2000c10305021b0c116879f053e00042d0829f0ae60014050826702150a0611886b70462099c362822f0d5223ac27286c102bf174c0aac59b08121004552830c82271a0c2cf410b90221f5a000c5a1074e0ee43ec8000820715cc0ec82670fae076401d80230c0103a61d4839c81cf135c0a084648047039c2b48023021e025450789f304fa0e0c1a740e781ce033c4d740e7819e039c1c387cb0f161a7407481e103a2145c2b9803b086e09f401189c10ab6163413f80ad0c1d03a6011827d0215039e06789af019e1eb4067802304fa1f2c28b80d98ae6291c0fc40cf8ae6076204ec3a905bd008e2b98023013a093c38586af045a1b3204ec0230636093c39a405381d2039c45382208047097c13e8053013a0a940898022813b098c29b8107007607240ee809d045a057c375402380a61b2401d843704fa0a9406c80db0206008c067848502aa13a2067c8dd019e145c5108155845a21ca011c10304fa00ec21b849311ba033c28d8022819f0e0c2ad85ab0a82150c2b0858b0b1a0c541bd841f056a192a011c17b00462374081827d070600ec21b85f90ca627ac47685ac80a714dc08386ad04c61aac01d85a1053e1b44354815502ba07a402982810b3e141c0d2830d0492090c067829c8da3076414f843a8d93098c01d8537020e076438287c3105a20e41ff83c98326034a04ec6cb0d92027436f41558a6e041c01d86ad0d521aac0ae8195050221a208fc11f02a90cde19b83c88d33176437846798ade2512029c30900a5168e29688f88aeb15d42d14025804a26fa335c52d123117a629685e88cab05ec491464585c62c0a194c4f515a90836588820c83830ca4166413d838204f2274c48514410fe6249887482bf1c74416815f080e0ffc0ca87148047007c011866b03ba124c0c44281880e1bba083c267020e1f4c13e86a10ec61e3c0ec87d702320a044cf4375948a08821a7c119007610dc087809504fe29ec05780ad0c12193c4f585ad06ea0fe447642818a2e12144e084770ac615840b98171044222a4056809913ee29e213fc10f012a02f2083c267053e041c100ca4d0e49041e0838267045a1b1208cc11902a9041e3598267133e00ec21b820104ce1b9c35087630f1e1f4c392848903ba145c2a18541062a09fc2c5858d08ee189c2f5816d020e195415284e90502068c322427f8a2e12240ee85410a860c544e0827f05020d3c3228143054617f6479821484030804373831b0fa508060ec85fd0dc61a643c3876104021f422fec58504fa27020ecc25f0da200ec0ec85fd0e45076633c803b0e461754117872104fa076428e47238cf21c7e1178b928da31c7c5d641d98da20764085451d84722192083c1070a391c7e1178679807619e437d803b0cf21754378867900762e3c2ea859b0b3229ac380c3ff16aa142c26980d28df71754374c8350dd11bde2cd859914d60ffc131830d09e61bfa2cec4070a0e1672378c5990b3629ac27686ef87fe0c32374c5990b3629ac27883ff04c61bda36ac2630da31bac2cc850709e6166c1ff87148d7f2a643e646b3853e293233cc03b0cf2099c35d86b30d8a1b9c03e8a968d7715ec21b8b2b13311ace01d867904ce0f144cc407d8782083403e468595321e9a33cc6590ccf099c4ce465984ce1b9c3e9831b0f99191e01e81888c8b12240ee8aeb031605b41a7c037007a0d3a312c4070b2d180630087c28c2f17642cd859907fe22ba300c7d10bfb13d42ec87ce8b470da459343d9861625621b6c161175d03361ec836d01991486300815b82ba2b3201dc2630076168414f80050d761bf40ad82670c2e1eea0adc29f071600ec38d815b045e1b7228ec1190c09056e14f85a1000a056c21dc17b047d056e01d815b0f6609943dd86f1063624520adc03b04ce1eec37e817b15d22c2401d85a1053e09f400286bb0217043c152403b807602d614f815a807702d4505803a816b00ec13e810b087604745078089016a04740d082a4816b04741f888ed016910ee01d827d0bfa042e01d81430b420a7c1c5800508760a7c2d0800504fa042c13385210d89042e28e827d045e168c13386e70076050c10a80890daa1b44335826307e21b2457486e311da16b420a811d025a042a2d1c51d04fa17f401d451d853e1684002822f04ce1b142d186c1053e1684002851d0d5117f608e8143042a02240618181132500ee2d0829f00750cd620c88fc816b16b420a8335145202d201dc27d00750d1601e8497031500ee002803b068a038613386c4816b)) (q (ReplayFast.packedGroup 6 0x1b9c05c86bb041a0e0c4f486bf0eed09ee4ef8b3e820f041c2e489a30756109c527829b053216d4016847f1235004e01d80130d4e09cc13a880b0e75004e12f81d9002509e604a8a6483b302bc13f41cd906a1c72009c01304e60e7401d8719110e1c6c3398713054609e413d809507e20efa065c5bf06f5004e13a8a3504e60e7401d826705020a8c12280cb00261a243be84610f49004e1ce803b04e6099c14082a108ca091400982a301960dcc0e685c103b2098c5038a0f04f209ec1f0843b0bf2194c04a880d13b210821f0c57b01721bf424a83e10db912561b9889283b3283c01d827303b21e1c230c27904f6272404a83f1101a0dac06180df084201942f9401386e609cc0e685c1048a032c15180b90026121413183f91126251a009c1d9012a0fc4230801301bd11961b9829f017228d40e685bf04c61c14449823e88c3123449840cf819e085221dc34d113222b21f0c29f017210ea140c8870502093c39743bf818627644068445084201b42f9439d84ce27821bdc5b70b36258c5358599099e0c321abc0af0ad50d3e26a81c308650c6e27d8624860b0dac1bb41d9910e28240ec87b68323015430f86090c9e17d42ff80c313b20c1421081911502000c02143058c12193c4ec80c313e610842218a811006003c1bc856109990a063d785c314d616642cd824309a61bba0fbc5c70b6e14942dc842d03ee08bc08e828116020c32140c9a10eee2334373420194021dfa0fec68d023a283a0fbc7bb0b8207662dc85b714d610b45a141ad86ae07f425341ab81c6285a0b0c2450b72057e1f0881a820f1724442403b82be041c00085690076008c34c87c082bf099c08387c482af055c10a410783b22e54000856903b2041c011815f021e099c131809501862ca43738707005e12bc0b081f708b206340d681aa83b300042b4803b00460dcc05c80fb04be1c840af86e302c222420afc00102f615ec081c29f017208fa07dc5d90dd10366231830c81471e6401187c10146098c37f826711421f12051c0010ad2168414f800500761ada03ec21f044205cc0b888a8800303ec03e800102062ccc000829f01b201f407d8103014616845c3410b8b362b94597410380021f0a07dc0010f3e008c3e8807d0c2e0a02067c15d047d028e1da845b02061f7203ec9170003036400080b90b4201f406783af045e0764085815f15260b6c10080a301f5080603e822f1759076603e80cf01b20ebc117829f03b20c1436441d980fa08bc14f839d077d033e067810b14ae01f4117800104fa07643a28b7e83b3097c38d410b8d661c7c03e40cf8b421ec40ec80010f2a09f4067810b0e8a1192085c0d900fa12f443140cf88c201f4130822f092901f606c80cf07760c6c03e8b510dbd01f606c831b019e0eec56e87f9000201f410080cf01b20c6c25980b915260b6c085827d130e1f02085c10b0f6d0c6e06c80cf077601f410080010b421ec41a7831b12e609f426b837b130e1eaa1bdc0af06f5135e000807d069e244418d434f8dba1b6c20c834e8637033c10080d909ae000405c80d9019e0b84040827d06361eac3e480af16410c6e18d87be81030eec040410b86361ed2067c07d01b2080408583af000213a42c980cf0f2e262443f44b38ba62682085c001040213a403e85a108ca1ec40ec827d132607740e98601021501f610080d9000202e41e0807d0baa238452b84b309d108060008267040202e42d08b5903b21e84549862d0f89080614f84e504ce0802272c0010b4213943d882670f761ebc057827d06f708842b1837a89cb199c00080b901b20e0c32c408189620b1c04044d78ba62a22259c0cf09ad12562d084e488cb168432244618b421e844ad81d8877f033c38b4383845e01f2140c9b10075036614080d913a10d3e13e854e85031f0c06cc00101720efc36880d882bf0e9414040d9869e0efc0af827d0706000423084650f0612cc06c8b05092a17dc297882c81b30b7438c80d915c1125614f87a50f562b144c9446582be118425983bf070617545304461869e09f41c18001092a11842328b0516fd11961318ae90dd5118629e856f0da611843d384650d1d15be3888b050ed512561df86af07050efe14f834f0ae61cd21a7c22f02bf057c1a783bf019e192c36c43bf82be0d3c325834f077e1bc2182c023060a07621dfc34f07061e0c0008383069e1bec1df803d0ade1e743cb81dd092a1d022b7c02303b215bc48744d78f360c6c3ce434f87060d3c0af80010172135c1d289730e15135e1a784d70705180657486f889af2ba406782630df10c16296856f06090d3e000815f01721b441a743bf8ed2008c3b9415f84fa0e0c000815f09ae1b6c2b881d90db218042e98861081210041df46018b42116437044d78f061bec26b87830df6116430087ab15321f220afc27d0706057c00046458f7a07643cb410b821607643ce415f8e46057c32285d304be29ac2cc859b09da100438a474384be1c82322c72302be1abc32286d38f562c1439046458dbe261408e87b288cb106408e8a8082bf1c8c0af872314ae119436984d78ee6261c3b644658e46295c26b86dd08ca1e9220fc0af083d135e32284d70f55191632287430db61d1620c854e8e8700f40ee874194ba263c0c546018b421b84300831b023a2e9c540473583b21b22391c5a10f62) (q (ReplayFast.packedGroup 6 0x129e51d84850d35041e24184f508b211ac0838a3a894b001c33185c5112e166c53584f10802194224ac5070ca111fe281883288fb1024328447b89ea1a4a234c69701f711643494023800e1a1c0098023014603ec34d4467927a2b1c32841ed83da279a232c1c70a690b4e1d18398823f16fc567410586922aac169841907ea110c56c8105135a047c2a14461858e0e12023c3bd008d0d761f8835c887727e44d6811f0a8110be2eb85bf0009102e43e842e8797138c4bd43918b1e20621c1c5230cbe105420e83370c760fcc222811b0bf10dbe1f2836189b2257a072c0ad017a06ac07287e2866702bc2b68a1f0202230c05f803106660e442b2837116490cce16b80250c6605ac5474101815a040405e43118366208a174c40106dd0afe1f8856d012a030c05e883113b223b4220833305d201b4056800f06220afc31786070c0617ac21082890a3d0d76082844086670fc4473431b8bba294a189c97712f10bc6012839285bb046c01b844500e6062a063c16f1045031606380c483bf073c0ef8608810f0ecc1cd40118022021c2f842818cf609fe33a82610d4509ee129825b0e4903661bf82c301b109362b884b482db14640b6847a8477077c0c44225850e0cca100c969044507f60498ae283ef10e417641e189e60c4a0ecc09912f906fe1a981be83a3123c323407f80fe016c1ae853a839b12ac4ae41a78e8e116454c874c834b2a643ca419988320e4a0c8c199048505e600087a300261b1a0b1c3a505b905761c7838d0166009208fc5a90ab606d453c411984ea195a083c48d06d903b6076866a81c7038c52f405984ce098c3834051840e23da017c013005e014402c81070db216fc58085990b3613cc20086d6820f00bc0288059020e16fc4ee410b8b32166c2008788820f004c1178b8080b3154c3598058820702bc3d740e9885a1a740b140598e3e01465d2802f053e02e40288089019d014648b80510b861ee408e805911c61eb202cc02f00261e7c48b80b9171e1a7c4598059020603d41ef80e8820720e434184630e1103a60b1837b07460b7a02cc8090491014601789170026042c3cf404b8fda2a02017c02f10dd01161d289710e1500ee1dd88ce805f00bc1178b7a805f098c3824013802600ec58a4013805e1bb4022820d00a2043c12780130e621cdc04a804b0549014637685c30b3a166c2cc824f07fe13cc395404b849a0162017c10f0482004c017826300960144152809504be016438d4051805e2dec022820d0e85012e01780450b86097c36a402f80260a9405c829f009615ec12080e900a2041c067808904c60724017805983c207440098985007607f41008103017900be05c829f009615ec022824101d2014408380cf0112004c4c283730dba05740ca827f018602a4057802f0f4a0464186842d02c601641cf83d305b60bc40bc818c8233141c46a859e820f004c1318985007619bc37e86f5012a047c15281d104fe040e57180ad032101460748045009615ec009829f0172040c067820d01121e1c3db83f100a1040e13180130dfa1bd41f8809500a3030c4e4837d00a2003c2ae822481d301142e186e90ded0116022809d84ce262a022c29f009615ec05c823f04ce0254087878f002605ec02287bb07e20a9413f80c31062014422280ad001e0ba40fb8224808b0a7c52682670e4a098c383815d009615b404a810f0d421e3c009804502320a9413f80c30392074405480ad015e00bc30287af084e027408187c4813b00cc3bb80e90139040e35087630f1e291410f807d02ce040c3e6404584fe099c59e87d3009602bc02287ae820712740c640cb8fda2a5202cc2990486070c2de404b971e073414f80b90476041c08185bf0b362c040e6801306e602e40658299009601640d2810f08160c2c1ef82490282066c574843b130a076436d41a58b7e16642cd8b010706277c38040598b7e129413d89a108160f74568404b820e040c06585bf0b32166c58081cd06e60a7c05c804b00b2102c1e583dd10f216d4233854708fa12fa02cc0b9053e0dcc08381cd0206032c02585bf0dd207643d3404b853216fc2cc859b16020e1c13d805908160c2c1ee83df04920efc0a0888b03362ba40d381a506c2012a13dc5bf0502249418d41038206073612f810713a616fc1178263039a1baa106c5c11081041e0838b9482c710b41cc410784ce1f5c0b18013020e28d4103822f041a07e43d7420d8fa61b9c009827b130e1eea083c7d30026041c3dd822f130e1b9a0fbc1d11005058e5ca820d04ce1f5c3dd87c50b8e058c4d082790f5d058e3eb85c7102612ac351837301720f2c127809504c628d40fb87071116058c402420d88c2099c10687d688c308bc48b443b83b21eaa1f0c09515750c6e2e48427110e29545a94301873e2b7c16f42818636109c51c830d03df0ffc2cd4045910a1a8c445835f15521f34550850f05360dcc0f7828107c21ddc1d484bb008a0c021f0c56d091611dc10c827e85031d8c3c78427012a043c009827f01520f84140877687c315b421d409d87c202741cc443b8072030a180c559060211a456443e1873e02a413f43bf800e2ad21cec02d149d0dee21686aa85471d5431c84ed0f810a86268830c85030ea41cc4039807200cc03e427b949e09ec3e24107845e08341b981070f5e2a1c54b86e6841b) (ReplayFast.packedGroup 6 0x1b6208809b005a009c33e8681005211141be834100da0aec44a82fb1476120c03e85a7043611da02cc2e311e2026c42980bd015603dc00689d9002619ec00383e507da0164065883280b316840a1805f0cfa1a0400e81a30296052433687f102e20164263869b0a6604b207bc00d0cfa007454a844100d20f9406586710296052407b40cb896a1a8a063c0130cf6001c33183bf08222a542208b410d45012e003868f002e1a1c0b980430d1600b4014804b01961a8a025c0070d1e23ac2b680170d0e004c33d817300861a2c025882503560f940638391082224320d5c441020f10441df40c7800e0ac2025c0070d1e23ac2b680170d0e004c33d857b000a0f4c0b980430d1619f4340801d018e012c1f283ed07ce167c4da859b0d4e176c34d833f020e04b4221834d087602b41458220825b00ac33e801d087214fc2a2889b0a262bec34b8ab70cd9012e003868f11d6005c34380130cf615ec00283d302e6010c3458441088a10440d586a70372176c34d834d025a012a0dcc0290b36166453588951476119c13988bb037106ae2e288488097041c20880130cf619f400e8415083a26b4171868b0ada1a0400e80290095031e2b680130cf60b8c3458681003a00a426c859f112e16641f286a70bb61104222841d0d361044083834d0a72012e113866d112a183451d401780861a2c00283a30cfe05cc003868f002e031c025847b0d35031e021868b000e1a3c0168029018e167a00bc01709aa19d2025c02d0052012a00bc01700861a2c00283a30cfe05cc00388eb0356001c347805d005a00a41cf8411067a2a0434d8b4d15061a8a0d5c0070d1e010c345802d0052031e1f287ed088100e601e896c802f010c345802d0052005c1ee839e802f010c3458005074619fc0b9856d000e23ac347867d0d0206ac41382c7043e088415281b3015602b401c82cd0622297401e89ed0bde031c00b82ea8623098c29042cd892e0db43494039800e209c475856d02e60a940e480430d1600141d1867f0d1e0b34016802b004e19f43408029007200f434b866d031a0e7c251841115021a6a166c0070bfa23aa163c02d000e09f41bd866283ff00f41a288b70622061a0d5c00711d60c1c021868b000a0e8c33f81730356022446681b9844e19b20d5c057009e001c33f88eb0d1e19f4340838505760b34113866d1242234401e8a490116030451882ef06960d242f783130d36061c41984f903f624fa0b9c00711d6044434741718056009c25d81ff03190166015802709060162083c48508d10166349818d08b207fc2534043800e23ac34784a5000e1a3c47580af008604440604043800e1a3c2b688eb015e15ec002838707a20f34021838f083612a4331805903f20874104820b020e19b40b884bf0676046c2d8806d088a19ec1f283f7095d05c60b98468820f19f4340863e80b311a4349800711d615b4057857b000a0e1c1e883cd0d1e12a402187e700b20e3c20d841105c61a041638107037205bc33684bf1006046c036889f0889041e13980070cc6254c40040598ada001c241848d090a1994238866d0d360b1c111894d040a19d4113810700b2209a021c56d000e1a3c17180af0aca0dc40fc822302e2106c021811b018201b422283e508c21992021c1b90cfa1a0400e86030bf6044405e80c1001617bc02141718ada15940fc80af044606e41b880070d1e0b8c234816f02e219b40ed81ab067612fc05f80c1012e12ca25fc00b001a02f442984b3823a19d4113867a835719f400e81ab01c6002c07b41db8236076a254c2e3015e10643a28199071e0a2414585650ac2088c52084730a1e1a5c012892715e212a433640c988e6088a002c0c9000e0014475868f094a1a2c01680b6894b022457140c981920dd656e868a819312cc2b68007000a23ac347805f00ba015c33e8681003a02bc25f877b094a04743f280bd01821114005806d019208741ba82a503661812064c05f00ba015c13982750cee099c3518a770191135e5a6869a894b129433d44d584da1a8a252c007000a23ac259868f094a1a9c0888806894b015c02f805d097e1dec25286a300be017402b825b0cee0a4c5d144a58b42129434944bf800e001447582790d1d12f632884f10d2512ce003868f000a23ac56e868b15c602241f283810d0e004c1f788fd0cf61a8c20c82b18b36171433140c980ba2562062c0ad021202f2002c0070d1e009c01480050d0e0ac433a84b30192022442980c507ca0fbc35184bd046612fa25ec0070cda052c25e44cd905a20ca062c005004e00a425980c90112001c343802d11ba031434544b3800e001434382b10cea1a3c07f84cd013e12ca266c007000a1a1c1f8868e897f209c00382b10cea097425ec4b510650ac611482b0896700b401488dd12a21102158c007000a1a1c347802d004e00a441382b10192022440683f1082223741cb868a8563017402b812e800b017402b80270052001405080c9045204ba002cadd0d16001c347856d0cea12cc35380050832017402b805f0ada0e4433b8027005209b435184950112032407f82b116711256003885304d2050c4198495080212d64168692892b12d42cf84f3092912d602b840911f6229432844b38cea001c12f826d04d212cc33d86a31066102420085c515ca1942259c25f04da19ec257c9b50d45))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c1a4802b000a1a7c28085050d4619c41358675045e19b402883ca81f71a6c27b869281ef209c0658669000a08e434f40cb800e0014000802f0cc501f6002869f00ae00b40138007108e0eec065404380d619b2015c02b0cda001434f800700d6209c0008663047200bc475402b800a1a7c003802b104e0004331804301ee19a4118807c81ef001434f805f00ba015c016802700261dec16183bb05f20c7c1bf4043800e00ac413867f008600f407b805700be0174009877b000a1a7c00383b7074a1a3c053868a81ef001c0158827008619fc01e802d00520e6c20f868a814f02bc08e80c08087001434f86690462010c01580f7000e001401588270002198c184869f00ba015c013802901f616fc2cb8017081204bc05340fb800e00ac13f882681ef001418483070d3e017c1d983c50d26116421980f7000e001434f88270002198c08f828081ef0014118869e805700ac349409f9532253a015c0050d3e00ac2e580430612017c0038459147610cc04f8825040e286c45d409f852616da036c0050d3e172c00e868b15321a5c40e869280570c1c002869f005601b434b849b0d2501b604f806d0cd103962588692813f001434f805d005a00a434984b10cfe2a64345809f019f2a641ba409f87562d92036c005046e1a7a015c05f00860c24299802d0056120451d816f0d4e1a6c28b806d0ae611da036c02d0056120c24484810d2d010e021806d0cda014404f867e80db0014003806b00da209c00086a680a3123c23440438a6e001434f805f00ba015c00380430d4e000456080510ef603ec072867f000a1a9c000867b0d3e08dc00286a7000219ec035866d018e28ea028c4690a6e001434f800700861a9c0008ac10cf60c2402f846d0a6a014433a80cf013608dc33440cf80d619b4002869f019e26e43494051800a1a7c021805081cb0c2425b81be80a31a9c000822b0cf5010e002869f00a208dc003804300a2027c33f806d0cda00b4002869f13d228ec2e3805711d62a6434589c30d0e1a4c11586750136033c17981430071033e10281fb0ce2052c108409f805a001434f8027096e0d4c17d82c50d250146002869f0b8e001c413809f0cfe2a241a9805101971a1c1e3801311d5027e0038827005a001434f806d13d228ec33680430b8e0c1c02f805d00ae1a4c409809f000a1a7c02e8231076619d42188205130222ea063c0050d3e00b400388eb15262a64345409f91d62a64009868b13861dea03ec0050d3e2c04140406d800a1a7c003817b00d6209c01782390cd101ae00282350d3d0146002869f005a009c25b82fe8097001c41380050d3e2a64019c669046200ca021c0050d3e010c00e868b000a1a7c00383b7078a0f0434388eb0cfe004c33d804b14762a6411a866c8097001434f802d046a27a2021c5c710261a4a00ec005073a1a7a00bc3ff080e1942007c40108f90016002800f0065001600b800f0cea001402b80070cf60074136826910a61a8c41981430bba167402788a503de1942011c3eb06090076044805f00ba015c0138029013e024c3bd86690772210a00bc00f0cea001c1298824801f001c00e8b7500ae017c02e800f0ef6001400b8669077202840118007003a098c4198ae700860ff420186508087015c02f805d001e1dec00b86690142203c002402380ba2e8200bc57b000a015c02f805d001e1dec00e80170d1602bc02886770046099c351402381720a7c02f805d000e10142cd85c3053a0f64121819b021e05dc067401d80ae017c02e800f0ef6001433d801d06361a8a00ec67b000e09bc4198693044e19b400b868b000e08a447580af0ada19f4340801d11b6022419980bf01ca008c0b7848d164228fc0de84768047001c114822711d6298c336401780ae017c02e800f0ef600141d08adc801f00142b6802d00520dcc007868b002e004c33483ad072e104421386a704fa241401186a2802f19ec002800f0d16001c11488eb06e6029404a8add075219fc0808215044e050c166866d143e230c055803d0cfa1a040ff818705d60af42f7400f86e60014003800f104e005c3518023002e1a8c00380050cc6170c2cc859b14d60ffc25e4017801e001c1338826801f003c1148668801f0da4002809507c20ddc35183e510410016021806b0576001c02586870d1e003c002857b002e19d404f8b7304da214c34582690d46050c1d8883304661a4c426806c80d7001c02586870d1e0fc4016802900d6209c49b8b9d0d1501ae003804b0d0e1a3c0078831013e01aa036c503098501ae114867480b3061403581868097012c3518043053e005c33a8005001e0e9c34583bd0cfe001c347805f00ba015c1348253106619dc24a80dd155a10641a489f10215012e00b826d0ce9010e0038827002e00ce12f8674802f005c0038827001e0014131883309fa1a4a00bc229001f005c00380430d1623ac002868f001e0e8c4fd8686801f001c007866300861a2c475868f005a00a433f839f082204443fe844115021a8c1f284d6801f005c10582090aca158c021868b0ada001c47580050d1e012c57985ad0516085c0ed833b0122017c02e8057017e00cc007867f06f20e8c3bd404b8086041a00bc0430d1615b400388eb000a1a3c2bd8173002e1a1c1e982e3009619d404d88f1017a214c055800d018e03dc03683ef00b1) (ReplayFast.packedGroup 6 0xa4c063416d891205b20ccc57103310dd62ed838a86db10dc2064367886e179a1b1c43706c50d7e21b843086b71154519435988a628ca1aac45114650d3e2278a32867f115c5194125824a28ca094c129146504860908a328247048c519433d884628ca19dc3ff14650ce61fe8a32824f049c5194335874228ca199c3ad14650c9e1d48a3286430f0c519431f889628ca18dc44914650c4e2268a3286230d7c519430986b628ca182c35914650c062238a3285fb10a451942fb885628ca17cc42514650bce2138a3285c30d5451942df880628ca16dc40714650b2e2e68a328587177c5194291877228ca140c405146509fe2ec8a3284bf170c51942398bc628ca108c5d1146507d61d58a3283d70edc51941e98b9228ca0e6c5dd146506fe1da8a328373125c01e82ec83430f045194163804e1e020b0c5c7151103ee12f81630b0503de20484011161033e0fa81e9003900163f58004819723240c480370be9031e2e78160817f081c5b840a782f600ba04fc11f0b69021e073824281030e8c0d5407d834602da035c2890a3624042f44061890a251202fc0af0a6101760c381a10311015e42d8006800b0014205404b800a09fa019c00503d500b6002888a805700143fa4029800a0a42013c0050ff100760028060802f287c01e8313017d003e0498a588013075c2a0400780120016003806b0009001e002817b000e03da002c007000a00a40008827002e00ac16d800f0cb60eec02b802d004e00742f0884709621992014c02b05b6001c007865b005a00a404086648053001c331800f0cb6005c16d8237104e00742e3857d00f9007600382db0056003c32d83bb0039003e003802b0cc20b6c016800f107600a433181bf018e08dc1188b7d104d00a600382db000a00044138029046e23aa014c007005600a4019888e801f00ac0038029111e0b6c00789070096209c11b88eb01f61992007c087000e00ac014888f05b6005c347805d00be209c04f823711d61d144e38273146a16644b7800f116a134c123409f800e017c413802b0052223c33082db0cc608dc4758a990216003c4da405f800e005c3478349010e1984002800100be198c539850f14e1021e003802b0052223c2bc80170d1e0b6c04f8087120e175c21780a711d5027e16d8005000e20ec56085c70002198a043c02b000e00a444782db0096209c2e580cb0cc500a616d802d00520e941cd404b809600aa02fc007002e045c347404b853e164c00380170d1e0b6c0168281046223ac54980a7111d00ae00382db000a017c02e80570ef6012c015865b010e209c00080130cc623ac2df82db04620a02043c2db005a001c014829f0b962b04331809f11d6032c043888e819711d4234409f800e0b6c2e586630bae241c00b868f07de0a7c5608349005a00a419a888f0fda10fa015c05700be01743bd8007002e1a3c16d80cb104e172c2f0866300560ebc1e3888f066a23aa015c02b002e015c1b382db005a009c04f88468197015c02f805d0ef6005c16d802b000a00b401380070002004c33188eb0b8e0f1c03e8367013f12c442c404b800e012c47582db046220dc11b88270cca097441988350501012e0038665000e0b6c02b805f00ba1dec0098827045620dc025888f0cc200b40148a3d013e16041cd409f800e223c16d89bb0cb600f401582cb00ae017c02e877b0196027c48340cb800e0b6c4dd865b116e050c0a5883300ae017c02e877b000e005c34783ef00560b6c4dd82cb08d6073422d84d90586194449685950b0a198a04fc007137a050c0a5847f08d5012e003805700be01743bd8013104e005c347866105b60da41158837040a026c33288ef15fa084448383e502961332019c661013e199200bc2db000e005c1e288eb076e0f0432d83ab0066223a00bc2db000e005c0bd804b104e032c11c88ea809701ac00bc00705b6005c11b88eb0cc2012c32d81b9019e28f20dcc0070cc9012e0038665000e0b6c0138017046e23ac2f1805f00ba015c01689bb010212c4447877b05fa08ac1b482bb119620da00bc00705b6001441380010cc6172433080170cb600764678664802f001c41381b905c600ac02b8339000a0004331801d111e0b6c2e4804b02161944212844f002e2dda0dcc007000a209c0008663003a223c16d804b03710b6e002869e859b11b423240e788da039a03fc46d00fd0b1e236834e858b230451d42c388da272a15ec46d06010ac64b88a3a853b11b432a427f916628ea0e2c1c51475097e5368a3a83df217c51d41bf93d228ea0dcc86d147506ae42a8a3a83470b6c51d419b8a5228ea0bbc4a3147505ce24e8a3a82e311b42604149894228ea097c46d086504b62408a3a823f149c51d410b88be28ea083c46d05c10396236853480db11b416f4051893228ea021c49f147500ae072867f00a2001434f800700560f141db83ab11d61a2c019c0070d0e004c33d80050d3e08d4336809f0d2500ae0038043104e00ac0198686805700ac193832b06fd00ce002869f002600ca021c04300ba0c1c028802b06420cac002869f0bc6001c11b88eb089e039433f806d15ba10d2072c05100560c8419380050d3e00b401383c105f101460158321064e001434f802d004e014433f80e505f5029e0038827019600f405340fb88b228ec54c804280a300ac07d8693000e)) (q (ReplayFast.packedGroup 6 0x257c026c75304521b12012c41902ea0a24145802508de11cc05940478032000c144828b04fa15b402387530452089c36286e7015e0444577404788322e0c1c382b9008e2b4a01fc0190e4a1c3c339803f0e221614520800305160a24023c58508320fdc3fe8ad912be10fc06b84c906860b241d4403f80321c940238717007e1c72023c585000610642b6836902ea159a01fc2e306e628f400c87250b0a000c20c83870ada041c020803f015e05d41c980c91481010600184190ada085a00cc00304fa011c048801910d621cc119891c80370f4c2204019808e000c144828b083215b45c180190926125c00d839700aa0574321865d01b5006e00c84970ada0e1c15c8091008e000c13e8419079a01a400d8a410ac216342c5838f071a086c16b81830c660e9c1a3843f07ca0fb4020401b8ada106400c800302ea02442d2856706d2106403483cd0ada000c02384830a1e01340c1827d003601c422083e5008101360b3821b0c3604b2020c4930082052c2cf8889140608a40aa4041947a25ac3a5885d0dfd006e20c8114803315b4023800305120a2c20c801900360d3408a401b88322e0c1c382b9003600940ae841314ce00d628989ad132e0fd421f401b88322e0c1c382b90209006600c84190ada2e0c1c382b90122011c2c98003050e09f400d83d1043605a41c7839306e200d43198ad905ad00d630585ed029a053c138401b883205d45c1838705720a24145828704fa0eac1cb8621006a01041c7838d0162086c00d804d031101061cb86210c160bdc1b88aed003601040c483b3029a09c2020c37115da182c00685ed12fe09c201ac28b05120e5c31085fb075609f420c802502ba06641b8821b0082006e0c081e7029a25dc2f640198ada106400181751706011c144828b00360eac1cb80550c86197400c8223030e02c401a815d01b71584520852306060d4406d403588322e0c02a865d070e0ae401a85ed01ba0e342b08a41026e132c29140dd88322e0c1c382b907120136173843f07ea0ed42b3401980060a2414584190ada2e0c00d83870572011c10d838f07260dc400c8024803710641e68b888033000c144828b04fa106400c818b079a0e5c1d9862103ce013406e801b05ca036e21f80db08850246023800305120a2c20c83870ada02bc15c8175071e0e4c0ed822306e200940b983b30122230a0b9c419015e15b41c982d1000605d41118167008e0e3c2b08a410a1e04b4241828905162e0c0ed8025070e0ae408281730dbe05dc3e0417382e601443714047800610642b68047015e05d41c78393044615842398a40808f000c20c856d008e085e0b7848d016605d62b28217071d02ce1118b1f1775011e10f85a10af6000c13e804702ea02cc11682270d61011e1268047066e08cc36043378bb608cc3fb86bc849b0f0459d421f80061064242824d043619e20aac6b70d82176c0aa41758d5a20a436540b38d9e011e371884d0dbd00fe38b86ad0d961c44023871c80071d1420c83870ada1e1415c87e31102156c45380b3016215842c6858b0a1e087c1c6816703760b44239812d066e120c21f83d9072e01540ae83b50bf6187418b82ef003200fc001817487b310642b688810b1a1e141c382b90ab6162c3f180b3114e087c0dd8561071a11cc19b8115822a110a1e9c071087d0f4620c8ba9079b1064037437586ea210204bc14f012e214a1e5c0af015a289c17b40f78a0603da11dc03704750f061ba836681ef03dc2cf4395812a1f1c3b286a50b32166c53584f107ca1e4c46e82bf06750d9617981f507290b3e1678798867f0be404f412382460bf41ad412f825e16d2183c30706161422073c0e704910c7619d859a85ff048c094801c834b05bc01e803903a225dc0a681cb03aa065a03fc2350db2288c0b783c1040a08dc35b852d079601fc1d788150f2901fe1e5858100fe288c11a86d907820cfc2f08769034a050c0a586f90f3207ec22d895d09f20d942a8831d01ca016c1b141a5944608d436c823700721ada03fca23046a1b6411b86b7034a0f2a024c30505fe01fc02441a5834207d40d243cb8bc2204c3cc43c583ea160a1e1c3110aa90cfe19f83c184561c5a19fc33f15d21be406382510e590cfe13687a0834b06943b4432585e616e2167c45d0d0d03ce1828149064e068c0cd80f3067e0c94167419b8bca04a4091819a81a3068c553814901a10efe3ea801313e22dac2cc43bd8252080c15943bb8c620e421dcc0a110e1058e0f585828197058c065438382c60e0a082c1630209005e0b18016857f058c15f41df82c6077a1dbc1630fe100660b18018876b058c53c406782c6019a0f1c16303c50ece0b185ee8763058c315428382c60a0a1d6c16313c90eae0b18a188753058c40b43a782c6189a1d0c1630c810e760b185f88737058c304405582c601521cbc1630c050e460b1863c85ef058c2fa421982c6269a0dfc1631319065e0b188a88257086423c40f383460c9c17b40d1860a06fc19e81a302162d22041c33906aa001c1c0808307c6028407980d1025600740cb895685bf0ce418642c585be0ce4162438b83462a9a041c35501060d3a1becaa506f90dfe0e6837886fb166c535833b06190dee17985b486f30a042cd419b803a00ac0cd8556857f044415f415d8af2057201cc48f0071014e2b98052818f) (q (ReplayFast.packedGroup 6 0xa7c07b817480f306ec003402d805a08c40258083000e04ac06c809d00f205545c7409d805a15ec00380d9046208bc017814108c6012c041809d02c2037613380d2813b027406e82490532057c09740d98b32052c44640d38c1e1b12016c04b0b7e053c0b380a1000e00b403cc3a5152601b407480d8805b012c04185bf000e050422e812b0b8e027406e80d3005a0c1c0bf80790349059e2bf8380829706c434a40838456087c0f4823101060de4417816703c1020e0a58b8f043e07a411c82cf03d6020c0d3c211000d020e17c8082829708e4167804b045608bc367814b03d6087c0f4874b119e09340d3873e847308ac1218238849b07d410f81e9119e01b41b242438026215a11cc2310d8a08c411582670d6105ce0b9874a843f15ec1128001043e08c40bc826706f21f6a112c22b10ad087e2bd8239004e05d200dc01b109d07860f0884e843b2774427415582aa213a10dca7f109d08661dc884e81ef03dc42742118792213a067c0cf109d0836422884e84172b9442741ed83da213a089c113109d07ce106884e832b065442741d595d2213a0e5c85b109d06760ce884e806700cc42741bb90e2213a0d8c4f3109d067e0cf850c835f067c28541938326213a0d4c1f3109d04ee09d884e834b06bc427418f8a0e213a0acc1b1109d0536277884e828b13fc427412b82b2213a077c8bb164202a44ca812a810f09cc04340cb8ada05bc2468b17061e038c065818700b2240c01883cb1642088c52280ee819705bc58b814d028a17b431980cb043a11e405782d4819705140b78b17029a17b40de80ef044602b40cb81d5019503be0de86290c66004c103847905aa23f42d380ef0519038e0b7803d007206940e88977029a2c840ea81cb0be2038c17b405d807a0172046c08d11fd05fe0bf884e8233000c15f410386660d52076c835109d03560dd81bd0bd1032607780ec816706a442740718b1628ba034c5e508220bf405985ac80370284379400b843201c405c856d091a05bc07e8103040e22ec14282731172088c32488c702320c3c12d820b07e2089400580c900d21d4c06a884f0036081c45d827312a90356287820d0e9e14444b383f1088210fc4fc80d5132e087c2c883da80d305bc32482071176094c12d821904e60464187850f04221c944f785b68037006c0348283031e17c2108c22900e1082e03882530416046442b8211043101a6142814d028a17c403481d50505082e12d87250f42082c1dc8906843305bc32482071176086c03882530431089646e89d906ee0cc4309861107361934210801a81fb0adc23c406f806e01bc51b40718206081c45d828504e615b445c816f044619244638119061e143c246825b00e21ac410d873d0ea616dc07e89f080e315b4246810304b6081c45d828504e622e40b78223118e0c3c2878071044a1b143b180fd113a1f4a112c0710423081c45d8273061e143c2e285b680e315b4246810304b6081c45d8285117205bc1118649118e046418786c70eca1f6c05780fd13e201c207ec11102de144411d87e107960ea41a480fc80e304442cd859907ca1364220821107aa100421082cf0c9e025403883be842329ac2cc879309e21f1a081c20711760a14139856d02de088c3248119061e143c246825b044a090c08186c70fb607341bc8395059d040e2b682070446192410885bb05e6040c17c82f3040e15b445c8223118e20bc58b80af0eb6225c2cd8a6b06020c3415984f30392032c427424384e61ac410d80af04220c943a3410382061b12112c253040e22ec0b78649044a086410d4225823205bc324820704b622ec139830f0a1e16dc108c70304221d4a10fc36b066218541d0421b84ea220a0f0c5990b360cec0f0421984521c9a034ca13031217c403482f680ab015427342178c6618dc2f6839d001626aa06ec24504860b1c45580dd0b79082e12b884e83fb098c02bc057109d07ee420884e83bf0c140a4819a83b709fc1be41c5863a0c320d6c375109d066627c884e830715140db853e824b0c14092407d874601f20bbc07f0f3905d63e380010e95053e0a7884e82e7004c35e416780260b3a0aec57b00021b1c0bd80471386123c0b78aff0d710556003819312660db4195832d035d053e0a78155171d00be01786a8829f05540a78a3482ab001c0c989330791053e115825b0ea5052e11886b0826f096c51a4125804a0d6a090c3f3145904560fd884e821306b44274105856a0eec16040fd888a0f5c22140d78a4a035c51c40fb866a0892029c1090516014a07cc11111ad03c6524821881bb03e41af4053815a014c20e80f08147004c05140db8212105a06bc5b701fa0d7a005c00b002a061a064c20b163502ce015893a816302bc2d1407183be0e6c2a28aa300e2030a048c30506420d6a026c319062a0bba023c04301f60712020c2270dc900fe140859e804b0494090801c80330d641aa8305079d000e012826d0032267c00c800304fa1d4c01f804104661b9a01fc02504da009400c81fd0d8900d631a8390804b00fc023801900060a24145827d083215b401283f70ea608a411386c50dce02bc02081db05e1009601f856d0032000c13e8419088204440128ad300990096001828b083215b401f8b830512006c1cb86430882044421f83870572011c00c827d004a104c01a8351062a) (ReplayFast.packedGroup 6 0x2ec133826f04b606640738728802720bc0098176830f0cac16f407f84ce01fa0c1c95f020d05e60ed850f052205e4083830f0dbd060618786e682f3028c0bbc95f0ea505d61ee815c825f04bc094801c82e7038c0ae414f8212053a0b3c10b02cb28f40cf40a586560a8202fc0a504520f940ed84d912be1b1439c805f0f5d029619581db0fde0cac11481db061a0f7c19c80a50491058e4af87c4814b001c052819315ea067a0b0c9330b35057e2d0836681cb1684072415d8b6a2c520aac5b91629053e2dd8b1482970bec58a414185322c5209dc29b162904be14b8b1482530a5458a412585262c5208fc5b3162904262958b14820f047c58a41058b822c52081c5c5162903be2bb80ee81fb125c0ff40fb8ae603ea06bc28903c90066002801880d70734035400989260022068c0d101ad03de1908124804316142d5401180420042016c02d13a503ce36180050d8103b6204821a81d7097c58a40e9828606042fe40e385962c52045c3a302920e2c0d181ab082202a422180c1068224e2024c2f31629011e1a4853f03061a440bd829f00a6038c2898049008e2a8c08d8ad711ae2af418b8104808f022c02340e3844e1c7206ec26301ba1d2a070c131009503761bf8799039a076c035859b0b3229ac1f281af099e037458a837b0f4e2a7448f86bd04521c7206ec1db039a01ac2cc8a6b035e1f04098810a816f08a435e40698b0a15a42f2831102520ef4034827306b216ac1f2850f12be136405b40d984b21cca06bc5e501e50356193833d06b5034e15183290fa501f6001807d0f4d031e24b8b3703b61dda05dc07f0ea502de18882030aa902d619e810281631ccc02f87a68147028c3cc40a7891a1b7a04fc4870e19027619f8b1480d7082c03581c48117046c55188f0810b051c0b488530176168a037c089021e2332035c2db0435016606a8541036606d42f4404980d6011e0f18544808b05fc00340438b0e136c3ff403b807a02340714025838e009201cc03b162a010c2e780391505010e08a8b150b9e0a7c29b830f0d220114021801e808b143c0b7817b000a14dc171803d03a205c451881b700aa155c042806306c5010e2b68691001612341878115162a173c00285370086083c287816f053e011445d822304e603ac0de82b30b760ec407f841100dd01160b78b1701fa082423c8045146206240db821700aa0b540578af0808b05bc1048b1701fa00c40a9401f891a05bc2b680fd1206061c02c8185003e00c40f383cb151e188a021c17b017208f201dc17b162a02e4002823d02f602e40028a3d061e143c11f8a2b0332173c08a85550aa20564191807b095a0d8a017c08b017900160028857016a00140218856800b17840028049008a00bc01d80470456212c04f826901da027204fca3d0091027613680d2809308ac425826d04d206b43e240058456212c136853702ee0014115884b009202745b987ae813b00bc002822b1096012404e80470bc21f144dd8a750eed027613686c4809308ac42585e104d207ea023c2350bc2036402387f70dcd011e11580c6808b0e9440940058586001425b81a10b050016023809f058601142558a3d022a06642a88559000a116c40982cd06260672022c04503ea0b0c01782b100da02da022c09d0dbe0124023802d1096027c29b804502ee026c3d389b70edd0116017809f013a02c4023820d05860114053802d018f09b4425409f800a15ec42b8001013e1f1a023c0050af6011c0ba822b04d2212a058c2c303d60ac204ec2c3005e00142bd84b9046a215c0b18178808f0b0c01784ab078a027c42b8235147a041c02380b10456027405340b185861fda053c0d30dcd027e161802f000a15ec0bc81eb1025011e161802f000a011a024c02f105d011e0d080488087098c016402f804e08dc002857b02e90016002884b046200ba002c027000a215c021800510ae1f1412e81ac805f001442b809f005e01fc021c26104ca00b4425402f813e001442b802f0d8a010c130851c808700bc354800510ae00bc02186b50b8e0572017c5c71386001442b857b014e011c0028857013e010c2bd80a701ba00ba04fc09f0b8e22342cc8b0105d1027e00280830b8e1fda04ec26b109501fe36280130f41010e0b08a8b078e001404185c715160f1c0b0800510ae0b3c00987f701c100e6208809e800b08ac4258005022a031c59840058b8e08ac00287f704f6031c51a4005800a08ac4254005846a1b7c06b82370d7a171c00287c503de0754494816f00721dbc4d080b10f4d00e601c86bc800b08dc11a86df000a027403f86bd0b8e035c4b080e9061a010c25b83530ab209ac0a24043846a1b7c2e380d712c208dc35e8005013a01fc074830d008605bc102852d0ede01b454c82010f4d027635e85c715120ac43b789c30d09001611a86df046e1af42e3800515120e942af8046800b171c06b8961046e1af403f80e9061a03dc1358581028a08d42e381ed0ab20b8419180050139010e2e3811f0086021207bc07f0b8e035c4b082370d7a1604074830d04d60422074c5b905f210b454287a681b308d436f40d7852628d4115884b04aa1f1412881f2813b0454107809d0526072c0b28158813b045409d830b01ad00b6016807904620292041c1730f3100b6112802d0af6000404182670fb5020e016857b0002)))) (q (q (ReplayFast.packedGroup 6 0x2342022c0530ada0e141f2821502860b741a2804181ae015201dc03d0576070456b82eb02b2050c07e403387ee257a00fc2e3000e1f0c00187a7000214dc2b6820f0ebe1a44045830f02de007c58b80e9142619940998152803b00043a5802b04de045429b80070f86089c36f85e5056603fc00e87a7015e030405e803d01121dbc10a81df0286007c187401d80021d2c07f82270dbe00743b7803d119a0304044809501521e6419a838106020e6200ec0010e96179411386df000e1f0c1828327003a00140a68145069e0cf4186402b84de0104000874b044e1b7c00387c30f821d7c348803307ee00ac07c8a830f321dbc2088155000604c401ac38b0f4d00ce000874b00660ab42c9803a806700043a58041044e1b7c3e082b30066038401a40438ada010c43d83a906d602fa020c0010e960abc2c9826f007701e41098665007600fe12d8732807705fc0c9819101660cbc28440238f821d7c348825b004500ae13c82be804716141fd809512be136c270810100460ddc4f183a1021a186406180cd00ca037a00ec305064e0344091830f0056239200dc0010e96049406c4007800208ac3a5400184c6099c14f87c5000200ec3e080070106199411686df03ba093c39982110326072c0b0827301d6045c1524007803601e405086bd0f8a0004076800700761f0401f86df08c60c34537810f0256022402581930396092409d8141023e03d405e80cf003a04fc05780b30f4e01dc15e818c807f1af40878985049e09cc0e58732807704140fd403582960552012c1b9087e0b6420a803480032eb4000801b849e1cca000c0410f8a028c000857b053e009413180ed00ae00ec10e815f050200fc00d81b1105e001c290830d021e064c4d982a5039202cc027805b163100ee3e280a304c628342cf8401034d009613180250f8a0104051800703760864108882f0802043c2cf8985141a00ec3b9404184e607f413b873280770284037882e804b1f140128041045a09f405180010af60a7c417811d049e0a9439981c904c6056c0768195000e0c340bf803b14dd0106051828100820224050882f021e098c089804511c61e9a022c0a3067a0f8c07a82d28083055c0034025804a1f1201dca0d02bd0096012803b0096093c36f882f023a01043998051132607240e985af008901460438732808300042bd829f0a6e26140af827304ee10f4399403b8dbe028c00081db007e25ac3e084d903ba150428b804a805b029c025402584c6006c051401789b20112002c0050149004e1b78024800b009426c83e503b60ce401680050bca05da002c02509b20f944af8013004a0ce401683dd03b61d4c00281270121001601284d907ca257c0ed87c50332098c3a9819903b60094002805e80270ce401284d907ca076c00b803b0026257c00287c500be066200bc339004a13641f281db002e00ee4af87a0802f009426c83e503b6004c00b895f0d89005e182802509b20f940ed809512be005c020855703e200ea020c95f03b612b43e24017804a13641f2895f07be076c00b87250082071c0e1825304961ce2020c02509b20f944af81db012a0c1401dc2ff01aa23743d7402583b6038c0128051021201b41ee833901ee01fc07180510212009403683dd01ee0ce40ed8017060a027c02080d5059e0f9401d87af0e4a1b1404ec36915f900ee136803b0e3901b6028854d0a8e009418280e3117d014607181750149010617f812900810096195802509d60c3402883dd02e50146012819903b6005c028805f84d21c92028c03b004b076c3e28025002e0126136871c804b00943cc876f03b61f1407180490f4e01442ba841102e50146071832b013a0c340a682650e9609b4028871c809301240ae40418bca0c040a782fe800b08a40ed83e5000a0b3c19c853706c2034c3e2403b84de0662002c05103b6017c0cc8005044e13641f2895f0d8a1a843b1877700761b9a002c05109b20f940ed8005053a01044af848b0eed0106002804080bf13641f281db02c50146036805f00a2076c05d84d907ca058a05dc5e50656042c04e830c80db179400b832b03b60c140a4855702ce045202fca3d0452089c2f28025002e0cac26c83e503b6001405d855706820c7c188831b00da0534159812f00be257c36287d70dce1ddc0dc879105a224ba036c32b03b601b205dc1db022a0cac036c4d1033d00962688186802f0cac26782df002e009411384cf0a1e0cac002806d0f1a1b5c18780e680db133c19581db000a02ec036816503321f0a036c549059e009411480bb044e001437283df07ba005c2a584cf00da03940e381c3048e04da036c53701e6001408482ff06b601b406a83e10f5901b60b7857700da0f3c0aa839f024a02a451a8207044502ee00b8025044e15342a4850f09b20f94073895f02120bfc4af830f0566049412d86cc802f009411482270a96133c2a485470a1e0cac1f281db000a1b143eb87630f2206043738339020e066c167805f012a03543bb80c703b21f1400b8198804b133c287832b03b6001405d822d05be00943a987d70302041c016c0a304c60662012c02504de00b2012c0bb045a0cac1f281db081e0f741ef802481cf13641f28182804b152c2a484d904de096c13381990e5205e4122802506b502ee267832b09b20f940ed830d07be0ce41678013020e) (ReplayFast.packedGroup 5 0x1a4400580090f32004c35e809511ba0afa009c00104521d2a004c00b0f82001c3e180010e9608a411386bd0dbe044407c856d12d6075c524897f001202ac017400982221104208876f0fc228543af86910be217b4319800901b61f7c17b87a705aa05b41c5400988221d7c34883b709ba002428a8511083600d2005c7c100021d2c00387c307ca0fc41fa83e90f3208a411386bd0dbe25ac0eb897f00161fcc008c11114921d7c34888cd135602f457180c50ede02a405587a70a2a0c3c040400b80021d2c11386df04521af400287c5000e1f0c0a18213068a1dbc47a859b0f4e000c081400580021d2c05b80070f8600043a58227005a001c3e180010e9615b4113801504e60aac15382a9001600442c280210b5a143c20880050f8209bc01189c10f32096c3998029051e004c162835880271b7c1a0830900f61dbc262803d05da0b44096813d027202ca002c0070f8600043a5856d0022161400a82730b5a1044010850f00160aa415382ab0026001418880290e6603ec058400586b200142aa4013800e1f0c000874b0ada00442c2801504e616b420880210a1e002c15482a7055602e400b80b1003200a400983c2802f001c3e1801100021d2c00a800b00d200a401f401180021d2c00a8125007d002e00a8273000e1f0c000874b0ada089c36f875f0d220044092801b025e1ccc01c80630b12081c00588df118e1f040fc82211046048402187a7015222f43cc80810edd004600387c300021d2c00a82730ada089c36f875f0d2216140298021011e005c3e08071024226b41c889ab15e208ec03a81690021005e00387c300021d2c2b68585002a09cc2d684110042143c00187a7054e0aac11386df0a6e005c3cc83ef0ffe136426485550aa20d0400e82f501de052200ec7c30dbe1d7c3b78171007a01340124017800e1f0c000874b0ada161400a82730b5a104400187a70042014c15382270dbe1d7c34880170ede00f4019825900ba1ccc0b7816b00520e0c03184df104607dc4af4017874603bc1c54015803a0fdc00387c300021d2c01582270dbe09bc00e80390ebe007c00a81bf0e66045400b895e802b1a44000874b000e1f0c2b6802b0a6e09bc00e82270dbe00e4029801f008200ec05c8031142627f40c5816f002a2bdc03e8798803f00ec00387c300021d2c00e802b044e1b7c1378039041e1d7c34889ab02362bc401b801f01561e641f7809905ba11140a98073144900ee000874b000e1f0c00e802b044e1b7c137803900a6045429b856d0ebe1a443b7803d00661e641f781d9011a00ec08d834b088900ee1d98041031100ce02980030066136401d80450112)) (q (ReplayFast.packedGroup 4 0x4643cc80010e3a024c0428010800f1af400382330dbd001e00285db0f8203840814005800e1af40048001000a166438e875f0d2209a40d8818f061a29bc3cc82bf013602bc04e88d306ad0026035800104d21c72002c005046a1f0a003c233000b000438e826900021c7429686df000a00b42cc81b1031e0c345378799000e002c04d85af09b21d7c3488205012e214c0a3817d015a01ac4d580590011002e2cc81b1031e0c342d780010e3a136435e800b00b2004c1298732802716640d8818f061a29bc3cc83d500021c743af86910482019c064835c80170cec09380b4800f000438e85990362063c1868a6f0f321e9c5b9806a800b000438e82690f86001411b86bd0b32000438e820b031e0c34537859b00d61e6458783e502221b7c46c876f075e260a002c0010e3a1e9c134859900021c74105818f061a29bc0358b730f310006000801300161b7a000c0050f8a00043a5800700d5004e00287c5000e0372004c3ad032e230a003c0050f8a00043a58009041a001c3e180090f82002c1fc86df00261af4088875f0d221994524820f026606ec04480f1017a073c0b580ab02a60612004c0050f8a00043a580090bb6012c29b80070f861d7c348800b0dbe166c11485990d7a0a8c06584010f31002e00082270e95002600387c30ebe) (q (ReplayFast.packedGroup 2 0x2a4004817b0006046442980ab0f4e1e640068151026a002c0308080801700140818691039a1d7c000871d000e175c3e182530e66002408c879901da06a404988530286065418684010b3e13640888ab10bb61f043b78491008d002600281cd000e04442eb87c302062ac42ed87c10fc21d7c34886df12d6) (ReplayFast.packedGroup 1 0x1380030f8a0004024400380061d2c0008bac8007000438e8269000200142eb87c30bb61f040e681030e3a14b43af8691000e0444049800f0186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h14 h27 h28 h30 h44 h50 h58 h64 h66 h73 h92 h113 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1227,Z2361,Z3359⟩,⟨(R u71 Z367 71),Z1563,(R Z2645 u123 123),Z3919⟩,⟨(R u14 Z759 14),Z1870,Z2796,Z4012⟩,⟨Z982,(R (R Z2166 u105 105) u122 122),(R u92 Z3098 92),(R Z4120 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u27 Z1364 27) u28 28) u155 155),Z2408,Z3545⟩,⟨Z482,(R u30 Z1608 30),Z2679,Z3935⟩,⟨Z791,(R u101 Z1934 101),Z2824,Z4030⟩,⟨(R u30 Z1087 30),Z2250,Z3211,Z4138⟩⟩,⟨⟨Z163,Z1447,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1737 u50 50),Z2697,Z3956⟩,⟨(R u113 (R u65 Z856 65) 113),Z2011,(R (R Z2881 u64 64) u184 184),Z4068⟩,⟨(R u71 Z1167 71),Z2266,Z3292,(R Z4154 u50 50)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u30 Z1513 30),(R u121 (R u113 Z2529 113) 121),Z3854⟩,⟨(R u7 Z710 7),(R Z1817 u97 97),Z2767,Z3994⟩,⟨Z905,Z2058,(R u57 Z2924 57),Z4095⟩,⟨Z1202,(R u101 Z2317 101),Z3308,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u57 (R u27 Z1250 27) 57),Z2372,Z3386⟩,⟨Z440,(R u27 Z1571 27),Z2654,Z3923⟩,⟨Z765,(R u101 Z1892 101),Z2800,Z4016⟩,⟨(R (R Z995 u28 28) u148 148),Z2185,(R u57 Z3112 57),Z4125⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 Z1432 92),Z2415,Z3608⟩,⟨Z493,(R u92 Z1638 92),Z2683,Z3940⟩,⟨Z804,(R u101 Z1938 101),Z2839,Z4050⟩,⟨(R Z1123 u94 94),Z2254,(R (R Z3232 u64 64) u191 191),Z4142⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2472,Z3750⟩,⟨Z594,Z1755,(R u37 Z2703 37),Z3980⟩,⟨Z869,Z2028,Z2887,Z4072⟩,⟨Z1182,Z2270,Z3296,Z4158⟩⟩,⟨⟨(R u7 Z339 7),(R u30 (R u14 Z1517 14) 30),(R u113 Z2573 113),Z3896⟩,⟨(R u7 Z720 7),Z1831,(R Z2778 u50 50),Z3998⟩,⟨(R u27 Z919 27),(R u57 Z2067 57),(R u57 Z3000 57),Z4105⟩,⟨Z1209,(R u14 Z2333 14),Z3317,Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3425⟩,⟨(R u14 Z451 14),Z1582,Z2664,(R Z3927 u50 50)⟩,⟨(R u14 Z771 14),(R u37 Z1906 37),Z2807,Z4022⟩,⟨(R Z1044 u5 5),(R (R Z2194 u44 44) u171 171),(R u57 Z3124 57),Z4129⟩⟩,⟨⟨Z155,(R u92 Z1436 92),Z2430,Z3635⟩,⟨(R u27 Z509 27),(R u92 Z1651 92),Z2687,Z3945⟩,⟨(R Z810 u78 78),(R u37 (R u7 Z1962 7) 37),Z2855,Z4058⟩,⟨(R Z1128 u94 94),Z2258,(R (R Z3236 u64 64) u191 191),Z4146⟩⟩,⟨⟨(R u7 Z304 7),(R u30 Z1505 30),Z2484,Z3756⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z1765,(R u113 (R u101 Z2732 101) 113),Z3985⟩,⟨(R Z887 u50 50),Z2034,Z2907,Z4076⟩,⟨Z1191,Z2274,Z3300,Z4162⟩⟩,⟨⟨(R u7 Z343 7),(R u30 Z1522 30),Z2604,Z3902⟩,⟨(R Z728 u143 143),Z1852,Z2784,Z4003⟩,⟨(R u27 Z932 27),(R u57 Z2080 57),(R u57 Z3011 57),Z4109⟩,⟨Z1217,(R u14 Z2342 14),Z3321,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u27 Z1355 27),Z2388,Z3449⟩,⟨Z455,Z1594,Z2674,Z3931⟩,⟨Z775,(R u37 Z1911 37),Z2813,Z4026⟩,⟨Z1067,(R (R Z2219 u105 105) u123 123),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4134 u50 50)⟩⟩,⟨⟨Z159,(R u92 Z1440 92),Z2437,Z3661⟩,⟨Z546,(R u37 (R u1 Z1677 1) 37),Z2691,Z3952⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1988 71) 101),Z2862,Z4063⟩,⟨(R u7 Z1146 7),Z2262,(R (R Z3260 u123 123) u125 125),Z4150⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1509 30),(R u121 (R u113 Z2516 113) 121),Z3820⟩,⟨(R u30 (R u14 Z664 14) 30),Z1791,Z2753,Z3990⟩,⟨Z895,Z2054,Z2911,Z4085⟩,⟨Z1197,(R u37 Z2294 37),Z3304,Z4166⟩⟩,⟨⟨(R u71 Z363 71),(R u27 Z1558 27),(R (R Z2618 u49 49) u179 179),Z3909⟩,⟨(R u71 Z746 71),Z1866,Z2792,Z4008⟩,⟨(R Z969 u91 91),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 (R u27 Z3015 27) 57),Z4114⟩,⟨Z1222,(R u14 Z2347 14),Z3328,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1228,Z2366,Z3382⟩,⟨(R u71 Z369 71),(R u27 Z1564 27),Z2647,Z3920⟩,⟨(R u14 Z761 14),(R u37 Z1876 37),Z2797,Z4013⟩,⟨(R (R Z991 u28 28) u148 148),(R (R Z2167 u105 105) u122 122),(R (R Z3099 u122 122) u123 123),(R Z4121 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u27 Z1365 27) u28 28) u155 155),Z2409,Z3546⟩,⟨(R (R (R Z487 u66 66) u73 73) u78 78),(R u30 Z1609 30),Z2680,Z3936⟩,⟨Z794,(R u101 Z1935 101),Z2829,Z4031⟩,⟨(R u30 Z1094 30),Z2251,Z3225,Z4139⟩⟩,⟨⟨Z164,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1749,Z2698,Z3957⟩,⟨Z864,Z2022,(R (R Z2884 u64 64) u184 184),Z4069⟩,⟨(R u71 Z1171 71),Z2267,Z3293,(R Z4155 u50 50)⟩⟩,⟨⟨Z334,(R u30 (R u14 Z1514 14) 30),(R u121 (R u113 Z2532 113) 121),Z3866⟩,⟨(R u7 Z713 7),Z1818,Z2768,Z3995⟩,⟨Z908,Z2059,(R u57 Z2925 57),Z4099⟩,⟨Z1203,(R (R Z2325 u105 105) u125 125),Z3309,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1251 27) 57),(R Z2377 u78 78),Z3388⟩,⟨(R u14 Z441 14),(R u27 Z1572 27),Z2655,Z3924⟩,⟨Z768,(R u101 Z1901 101),Z2802,Z4018⟩,⟨(R (R Z996 u28 28) u148 148),Z2188,(R u57 Z3116 57),Z4126⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 Z1433 92),Z2418,Z3610⟩,⟨(R u27 Z496 27),(R u92 Z1639 92),Z2684,Z3941⟩,⟨(R Z805 u78 78),(R u101 Z1939 101),Z2841,Z4055⟩,⟨(R Z1124 u94 94),Z2255,(R (R Z3233 u64 64) u191 191),Z4143⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1499 u89 89) u125 125),Z2476,Z3752⟩,⟨Z599,(R (R Z1760 u66 66) u97 97),(R u37 Z2716 37),Z3981⟩,⟨Z875,Z2029,Z2888,(R Z4073 u50 50)⟩,⟨Z1183,Z2271,Z3297,Z4159⟩⟩,⟨⟨(R u7 Z340 7),(R u30 Z1518 30),(R Z2593 u122 122),Z3899⟩,⟨(R u7 Z722 7),(R (R Z1842 u44 44) u164 164),Z2780,Z3999⟩,⟨(R u27 Z922 27),(R u57 Z2070 57),(R u57 Z3002 57),Z4106⟩,⟨Z1210,Z2335,Z3318,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u92 Z1328 92),Z2383,Z3427⟩,⟨(R u14 Z452 14),Z1583,Z2665,(R Z3928 u50 50)⟩,⟨(R u14 Z772 14),(R u37 Z1907 37),Z2808,Z4023⟩,⟨Z1054,(R (R Z2195 u44 44) u171 171),Z3158,Z4131⟩⟩,⟨⟨Z156,(R u92 Z1437 92),Z2432,Z3644⟩,⟨(R u27 Z512 27),(R Z1656 u94 94),Z2688,Z3946⟩,⟨Z811,(R u37 (R u7 Z1971 7) 37),Z2856,(R Z4059 u50 50)⟩,⟨(R u7 Z1135 7),Z2259,Z3247,(R Z4147 u50 50)⟩⟩,⟨⟨(R u7 Z314 7),(R u30 (R u14 Z1506 14) 30),Z2485,Z3757⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1773,(R u101 Z2736 101),Z3987⟩,⟨(R Z889 u50 50),Z2049,Z2908,Z4077⟩,⟨Z1193,Z2275,Z3301,Z4163⟩⟩,⟨⟨(R u7 Z344 7),Z1553,Z2613,Z3903⟩,⟨(R u71 Z733 71),Z1855,Z2788,Z4005⟩,⟨(R u27 Z935 27),Z2117,(R u57 (R u27 Z3012 27) 57),Z4110⟩,⟨Z1219,Z2343,Z3322,Z1219⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u27 Z1358 27),Z2389,Z3488⟩,⟨Z456,Z1595,Z2675,Z3932⟩,⟨Z776,(R u37 Z1913 37),Z2815,Z4027⟩,⟨(R Z1072 u69 69),(R (R Z2220 u105 105) u123 123),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4135⟩⟩,⟨⟨Z160,(R u92 (R Z1441 u91 91) 92),Z2439,Z3663⟩,⟨Z548,Z1712,Z2692,Z3953⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1997 71) 101),Z2869,Z4064⟩,⟨(R u7 Z1148 7),Z2263,(R Z3262 u123 123),Z4151⟩⟩,⟨⟨(R u71 Z321 71),(R u30 (R u14 Z1510 14) 30),(R u121 (R u113 Z2519 113) 121),Z3823⟩,⟨(R u30 (R u14 Z668 14) 30),Z1799,Z2755,Z3991⟩,⟨Z899,Z2055,(R u57 Z2919 57),Z4087⟩,⟨Z1199,(R Z2299 u173 173),Z3305,Z4167⟩⟩,⟨⟨(R u71 Z364 71),(R u27 Z1559 27),(R Z2619 u179 179),Z3910⟩,⟨(R u71 Z749 71),Z1867,Z2793,Z4009⟩,⟨Z970,(R (R Z2142 u58 58) u170 170),Z3052,Z4115⟩,⟨Z1223,(R u14 Z2348 14),Z3351,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 (R u27 Z1239 27) 57),Z2367,Z3384⟩,⟨Z386,(R u27 Z1565 27),Z2652,Z3921⟩,⟨(R u14 Z762 14),(R u37 (R Z1888 u5 5) 37),Z2798,Z4014⟩,⟨(R (R Z992 u28 28) u148 148),(R (R Z2168 u105 105) u122 122),(R u57 Z3106 57),Z4122⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u27 Z1366 27) u28 28) u155 155),Z2411,Z3550⟩,⟨(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2681,Z3937⟩,⟨Z802,(R u101 Z1936 101),Z2834,Z4032⟩,⟨Z1106,Z2252,Z3226,Z4140⟩⟩,⟨⟨Z186,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u92 Z575 92),Z1750,Z2699,Z3958⟩,⟨Z865,Z2025,(R (R Z2885 u64 64) u184 184),Z4070⟩,⟨(R u71 Z1172 71),Z2268,Z3294,(R Z4156 u50 50)⟩⟩,⟨⟨(R u7 Z335 7),(R u30 Z1515 30),(R u113 (R Z2537 u97 97) 113),Z3868⟩,⟨(R u7 Z714 7),Z1819,Z2769,Z3996⟩,⟨(R Z914 u66 66),Z2060,(R u57 Z2928 57),Z4101⟩,⟨Z1205,Z2329,Z3310,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1253 57),(R Z2379 u78 78),Z3390⟩,⟨Z444,Z1577,Z2656,Z3925⟩,⟨(R u14 Z769 14),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2804,Z4019⟩,⟨Z1019,(R (R Z2191 u44 44) u171 171),(R u57 Z3117 57),Z4127⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1434 92),Z2420,Z3613⟩,⟨(R u27 Z499 27),(R u92 Z1649 92),Z2685,Z3942⟩,⟨(R Z807 u78 78),(R u101 Z1940 101),Z2843,Z4056⟩,⟨(R Z1126 u94 94),Z2256,(R (R Z3234 u64 64) u191 191),Z4144⟩⟩,⟨⟨(R u14 Z264 14),(R u30 Z1502 30),Z2479,Z3753⟩,⟨(R Z625 u5 5),(R (R Z1761 u66 66) u97 97),(R (R Z2722 u49 49) u181 181),Z3983⟩,⟨Z876,Z2031,Z2889,Z4074⟩,⟨Z1187,Z2272,Z3298,Z4160⟩⟩,⟨⟨(R u7 Z341 7),(R u30 (R u14 Z1519 14) 30),Z2594,Z3900⟩,⟨(R u7 Z723 7),(R (R Z1843 u44 44) u164 164),Z2781,Z4001⟩,⟨Z924,(R u57 Z2074 57),(R u57 (R u27 Z3003 27) 57),Z4107⟩,⟨Z1212,Z2340,Z3319,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2385,Z3430⟩,⟨(R u14 Z453 14),Z1588,Z2666,Z3929⟩,⟨(R u14 Z773 14),(R u37 Z1908 37),Z2810,Z4024⟩,⟨Z1058,(R (R Z2217 u105 105) u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4132⟩⟩,⟨⟨Z157,(R u92 Z1438 92),Z2434,Z3645⟩,⟨Z515,(R u37 (R u1 Z1666 1) 37),Z2689,Z3948⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1973 7) 37),Z2858,Z4060⟩,⟨(R u7 Z1137 7),Z2260,(R (R Z3258 u123 123) u125 125),Z4148⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1507 30),Z2486,Z3810⟩,⟨(R u14 Z653 14),Z1787,(R u101 Z2742 101),Z3988⟩,⟨Z891,Z2051,Z2909,Z4078⟩,⟨Z1194,Z2276,Z3302,Z4164⟩⟩,⟨⟨(R Z360 u136 136),(R u27 Z1554 27),(R (R Z2615 u49 49) u179 179),Z3904⟩,⟨(R u71 Z742 71),Z1861,Z2790,Z4006⟩,⟨Z940,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3013 57),Z4111⟩,⟨Z1220,(R u14 Z2344 14),Z3323,Z1220⟩⟩⟩,⟨⟨⟨Z88,(R (R (R u27 Z1362 27) u28 28) u155 155),Z2392,Z3505⟩,⟨(R u14 Z458 14),(R Z1604 u91 91),Z2677,Z3933⟩,⟨Z777,(R u101 Z1932 101),Z2817,(R Z4028 u50 50)⟩,⟨(R Z1075 u69 69),(R Z2221 u123 123),(R (R Z3208 u94 94) u125 125),Z4136⟩⟩,⟨⟨Z161,(R u92 (R Z1444 u91 91) 92),Z2444,Z3665⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1727,Z2693,(R Z3954 u50 50)⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1999 71) 101),Z2875,Z4065⟩,⟨(R u7 Z1149 7),Z2264,(R (R Z3263 u123 123) u125 125),Z4152⟩⟩,⟨⟨(R u71 Z327 71),(R u30 Z1511 30),(R u121 (R u113 Z2523 113) 121),Z3824⟩,⟨(R u30 (R u14 Z671 14) 30),(R Z1813 u97 97),Z2757,Z3992⟩,⟨Z901,Z2056,(R u57 Z2921 57),Z4089⟩,⟨Z1200,(R u101 Z2304 101),Z3306,Z1200⟩⟩,⟨⟨(R u71 Z365 71),(R u27 Z1560 27),(R u113 Z2621 113),Z3913⟩,⟨(R u71 Z751 71),Z1868,Z2794,Z4010⟩,⟨Z973,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u92 Z3096 92),Z4116⟩,⟨Z1224,Z2356,Z3352,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 (R u27 Z1248 27) 57),Z2369,Z3385⟩,⟨(R u1 Z389 1),(R u27 Z1566 27),Z2653,Z3922⟩,⟨Z764,(R u101 Z1891 101),Z2799,Z4015⟩,⟨(R (R Z994 u28 28) u148 148),Z2170,(R u57 Z3110 57),Z4124⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 Z1431 92),Z2414,Z3599⟩,⟨(R (R (R Z491 u66 66) u73 73) u78 78),(R u92 Z1637 92),Z2682,Z3938⟩,⟨Z803,(R u101 Z1937 101),Z2837,Z4033⟩,⟨Z1112,Z2253,Z3231,(R Z4141 u50 50)⟩⟩,⟨⟨Z187,(R (R Z1497 u94 94) u125 125),Z2465,Z3696⟩,⟨(R u92 Z588 92),Z1752,Z2700,Z3959⟩,⟨Z866,Z2026,Z2886,Z4071⟩,⟨(R u71 Z1175 71),Z2269,Z3295,(R Z4157 u50 50)⟩⟩,⟨⟨(R u7 Z338 7),(R u30 (R u14 Z1516 14) 30),(R u113 Z2568 113),Z3895⟩,⟨(R u7 Z716 7),Z1825,(R Z2776 u50 50),Z3997⟩,⟨Z917,Z2061,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4103⟩,⟨Z1206,Z2330,Z3315,Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,(R Z2380 u78 78),Z3424⟩,⟨Z450,Z1581,Z2657,Z3926⟩,⟨(R u14 Z770 14),Z1905,Z2806,Z4020⟩,⟨Z1028,(R (R Z2193 u44 44) u171 171),(R u57 Z3118 57),Z4128⟩⟩,⟨⟨Z141,(R u92 Z1435 92),Z2427,Z3632⟩,⟨(R u27 Z503 27),(R u92 Z1650 92),Z2686,Z3944⟩,⟨(R Z808 u78 78),(R u101 Z1941 101),Z2850,Z4057⟩,⟨(R Z1127 u94 94),Z2257,(R (R Z3235 u64 64) u191 191),Z4145⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R u30 (R u14 Z1503 14) 30),Z2482,Z3754⟩,⟨Z641,(R (R Z1763 u66 66) u97 97),(R u101 Z2729 101),Z3984⟩,⟨Z878,Z2033,Z2906,Z4075⟩,⟨Z1189,Z2273,Z3299,Z4161⟩⟩,⟨⟨(R u7 Z342 7),(R u30 (R u14 Z1520 14) 30),Z2600,Z3901⟩,⟨(R u7 Z725 7),(R (R Z1844 u44 44) u164 164),Z2783,Z4002⟩,⟨(R u27 Z926 27),(R u57 Z2076 57),(R u57 Z3010 57),(R Z4108 u50 50)⟩,⟨Z1215,Z2341,Z3320,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u27 Z1353 27),Z2386,Z3445⟩,⟨Z454,Z1589,Z2667,Z3930⟩,⟨(R u14 Z774 14),(R u37 Z1910 37),Z2811,Z4025⟩,⟨Z1060,(R Z2218 u105 105),(R (R Z3205 u122 122) u125 125),Z4133⟩⟩,⟨⟨Z158,(R u92 Z1439 92),Z2435,Z3651⟩,⟨(R (R Z540 u73 73) u91 91),(R u37 (R u1 Z1672 1) 37),Z2690,Z3951⟩,⟨(R (R Z833 u49 49) u145 145),(R u37 (R u7 Z1974 7) 37),Z2859,Z4061⟩,⟨(R u7 Z1139 7),Z2261,(R (R Z3259 u123 123) u125 125),Z4149⟩⟩,⟨⟨(R u71 Z319 71),(R u30 (R u14 Z1508 14) 30),Z2487,Z3816⟩,⟨(R u30 (R u14 Z655 14) 30),Z1788,(R u113 (R u101 Z2745 101) 113),Z3989⟩,⟨Z892,Z2053,Z2910,Z4079⟩,⟨Z1195,(R u37 Z2278 37),Z3303,Z4165⟩⟩,⟨⟨(R u71 Z361 71),Z1557,(R (R Z2616 u49 49) u179 179),Z3908⟩,⟨(R u71 Z745 71),Z1865,Z2791,Z4007⟩,⟨(R Z964 u91 91),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 (R u27 Z3014 27) 57),Z4112⟩,⟨Z1221,(R u14 Z2345 14),Z3327,Z1221⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u27 Z1363 27) u28 28) u155 155),Z2404,Z3524⟩,⟨(R u14 Z459 14),Z1606,Z2678,Z3934⟩,⟨Z778,(R u101 Z1933 101),Z2821,Z4029⟩,⟨Z1076,(R (R Z2222 u105 105) u123 123),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4137⟩⟩,⟨⟨Z162,(R u92 (R Z1445 u91 91) 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1735 u50 50),Z2696,Z3955⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 (R u71 Z2000 71) 101),(R (R Z2880 u64 64) u184 184),Z4067⟩,⟨(R u71 Z1165 71),Z2265,Z3291,(R Z4153 u50 50)⟩⟩,⟨⟨(R u71 Z328 71),(R u30 (R u14 Z1512 14) 30),(R u121 (R u113 Z2525 113) 121),Z3825⟩,⟨(R (R u14 Z674 14) u142 142),(R Z1814 u97 97),Z2762,(R Z3993 u50 50)⟩,⟨Z903,Z2057,(R u57 Z2922 57),(R Z4091 u50 50)⟩,⟨Z1201,(R u101 Z2311 101),Z3307,Z1201⟩⟩,⟨⟨(R u71 Z366 71),Z1562,Z2626,Z3916⟩,⟨Z758,Z1869,Z2795,(R Z4011 u50 50)⟩,⟨Z976,(R (R Z2164 u105 105) u122 122),(R u92 Z3097 92),Z4118⟩,⟨Z1226,Z2358,Z3353,Z1226⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
