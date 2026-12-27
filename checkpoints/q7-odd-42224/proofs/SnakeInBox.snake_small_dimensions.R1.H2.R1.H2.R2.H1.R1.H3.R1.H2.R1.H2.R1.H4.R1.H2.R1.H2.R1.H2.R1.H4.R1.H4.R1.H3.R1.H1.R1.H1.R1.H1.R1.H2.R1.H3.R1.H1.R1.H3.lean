import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 548883) (lf 12148048020) (lf 7449976939) (lf 138548935098396)) (node (lf 1812127763) (lf 864796144299262110) (lf 141304224555201) (lf 12483084346)) (node (lf 10404368998033204142098) (lf 1958095) (lf 3359035) (lf 10404368998033204142098)) (node (lf 12148121765) (lf 16846151899) (lf 3441023) (lf 12148121765))) (node (node (lf 2483200005) (lf 35737953558553) (lf 16980484269) (lf 16912449576)) (node (lf 83418980732527781374738436) (lf 1630403) (lf 3178761) (lf 1695939)) (node (lf 990879889489035404) (lf 1744981) (lf 3162443) (lf 990879889489035404)) (node (lf 10920724719606218145800) (lf 121510733455517) (lf 1105987) (lf 10920724719606218145800))) (node (node (lf 40134926082057) (lf 35738222026797) (lf 1657386792662171696) (lf 105565196386356)) (node (lf 117110136283269) (lf 12101460473106039095364) (lf 3375385) (lf 15033172040)) (node (lf 53328528777233) (lf 1540279456911376406) (lf 3539287) (lf 53328528777233)) (node (lf 7449485359) (lf 6510338139) (lf 10200875032) (lf 7449485359))) (node (node (lf 1433759) (lf 35738356244535) (lf 16846119099) (lf 12214403126)) (node (lf 6715326495144419672198) (lf 5436448837) (lf 3457321) (lf 117661971955796)) (node (lf 2886000675) (lf 48933972287513) (lf 3375473) (lf 2886000675)) (node (lf 62126769446953) (lf 9445746397716005126304) (lf 10469310492) (lf 62126769446953)))) (node (node (node (lf 1335429) (lf 1396146674501730326) (lf 16040943787) (lf 12482723880)) (node (lf 14161191059) (lf 11806208975238779568160) (lf 3187075) (lf 13087801408)) (node (lf 120409073868947) (lf 53331750363153) (lf 3375425) (lf 120409073868947)) (node (lf 30239321546787) (lf 68725987057755) (lf 10201653272) (lf 30239321546787))) (node (node (lf 11074183301) (lf 31339638497305) (lf 7584211051) (lf 105564659515436)) (node (lf 99516339626131) (lf 46734412161093) (lf 3195149) (lf 15033172035)) (node (lf 10805829783) (lf 121510330785989) (lf 3342667) (lf 10805829783)) (node (lf 10994736874783114616866) (lf 123709890928797) (lf 1695879) (lf 10994736874783114616866))) (node (node (lf 24740152582149) (lf 68723570860085) (lf 2056403) (lf 12080242740)) (node (lf 30238247673875) (lf 630851) (lf 3490073) (lf 14227767375)) (node (lf 53330676293657) (lf 972895731106496662) (lf 3408225) (lf 53330676293657)) (node (lf 12819226795) (lf 6376054815) (lf 102264782405656) (lf 12819226795))) (node (node (lf 1140957193) (lf 4362592303) (lf 1153060609606910172) (lf 117659958689846)) (node (lf 84628054144109948558278664) (lf 5167947789) (lf 3391789) (lf 138552693194836)) (node (lf 11476983971) (lf 119311441764505) (lf 3482023) (lf 11476983971)) (node (lf 106114751783085) (lf 1859747) (lf 102265050841116) (lf 106114751783085)))) (node (node (node (lf 1335443) (lf 12752183446) (lf 62129722712109) (lf 589864)) (node (lf 15944596496403) (lf 106115624206496) (lf 3285391) (lf 116561118134336)) (node (lf 85837127663781805736280084) (lf 101553901283135817486237712) (lf 3506497) (lf 85837127663781805736280084)) (node (lf 56628540153895) (lf 53332555767837) (lf 11543830572) (lf 56628540153895))) (node (node (lf 581639) (lf 1414164371881811994) (lf 7449960551) (lf 116559775957036)) (node (lf 99516339658901) (lf 14295801989) (lf 3260687) (lf 917571)) (node (lf 12819095707) (lf 990910679573217476) (lf 3375445) (lf 12819095707)) (node (lf 1053937981860438178) (lf 139103053717709) (lf 14362402902) (lf 1053937981860438178))) (node (node (lf 95118293049477) (lf 35738221912093) (lf 1024053) (lf 123157382692916)) (node (lf 47832447000599) (lf 1679555) (lf 3277083) (lf 15033172047)) (node (lf 88521223381137) (lf 53332287348821) (lf 3514795) (lf 88521223381137)) (node (lf 62125695688749) (lf 53332689952801) (lf 10201194520) (lf 62125695688749))) (node (node (lf 5436219409) (lf 4228341791) (lf 140754468831452) (lf 138550679928886)) (node (lf 84628054252200188107194376) (lf 15906611405) (lf 3391797) (lf 138552827412566)) (node (lf 29139809902627) (lf 14564368537) (lf 3449251) (lf 29139809902627)) (node (lf 33538661720085) (lf 1941701) (lf 10469572636) (lf 33538661720085)))) (node (node (node (lf 2483101701) (lf 35737953558581) (lf 16980484331) (lf 14362001448)) (node (lf 46731190542357) (lf 1597507) (lf 3482023) (lf 12885819456)) (node (lf 720662262378037388) (lf 14698602707) (lf 3375433) (lf 720662262378037388)) (node (lf 89462576903014139050622984) (lf 123709890978005) (lf 12214919222) (lf 89462576903014139050622984))) (node (node (lf 1630343) (lf 137451705688218) (lf 16040706222) (lf 11543642156)) (node (lf 117110136316053) (lf 98530627489893313900199942) (lf 3522835) (lf 647240)) (node (lf 1318945) (lf 990910679573102740) (lf 3359063) (lf 1318945)) (node (lf 130303739076749) (lf 8265136760400524181660) (lf 1106032) (lf 130303739076749))) (node (node (lf 1302673) (lf 68723570810909) (lf 16980599019) (lf 102266795671606)) (node (lf 118208171548823) (lf 1794243) (lf 3260711) (lf 917583)) (node (lf 123708011454617) (lf 53332287348761) (lf 3457383) (lf 123708011454617)) (node (lf 62125695672361) (lf 12986944728738600452128) (lf 123155503644696) (lf 62125695672361))) (node (node (lf 11879456905) (lf 106115691405471) (lf 25636356158) (lf 13893058618)) (node (lf 972865490711134344) (lf 909391) (lf 3424567) (lf 917606)) (node (lf 99517413499043) (lf 14967087323) (lf 3416479) (lf 99517413499043)) (node (lf 1482916) (lf 196819964190790) (lf 117658213859356) (lf 1482916))))) (node (node (node (node (lf 9518817198302440767492) (lf 1499191) (lf 7315742763) (lf 11543085096)) (node (lf 1234000593027235859) (lf 864796144030826654) (lf 17248821441) (lf 12483166266)) (node (lf 102815008792731) (lf 53331750395977) (lf 3522875) (lf 102815008792731)) (node (lf 11611185285) (lf 14698569883) (lf 3473791) (lf 11611185285))) (node (node (lf 4630814725) (lf 31339772715033) (lf 15906480301) (lf 98967589650476)) (node (lf 86321931657363) (lf 1728707) (lf 3227913) (lf 14228676692)) (node (lf 4228128799) (lf 51132995510293) (lf 3195211) (lf 4228128799)) (node (lf 10920724719606218129416) (lf 139103053766813) (lf 1597575) (lf 10920724719606218129416))) (node (node (lf 79791760605864921497911300) (lf 35738222026781) (lf 1657386792661942320) (lf 12080144436)) (node (lf 6641530511650192507012) (lf 12101460469257547055112) (lf 3408153) (lf 835656)) (node (lf 53330676293661) (lf 12617996333166656798742) (lf 3277149) (lf 53330676293661)) (node (lf 7449468967) (lf 6510338135) (lf 94568200896536) (lf 7449468967))) (node (node (lf 1695903) (lf 35738356244527) (lf 1135045110511911098) (lf 12214460470)) (node (lf 7895918115861830975622) (lf 6241787981) (lf 3506473) (lf 123159530176596)) (node (lf 11208532131) (lf 53332287234073) (lf 3408241) (lf 11208532131)) (node (lf 62125695639569) (lf 9445746397715736690848) (lf 94568469331996) (lf 62125695639569)))) (node (node (node (lf 1597573) (lf 11437260579666835849238) (lf 9224444023324234498218) (lf 12885426216)) (node (lf 10403111059) (lf 11806208975238779502624) (lf 3195139) (lf 12885491776)) (node (lf 981871590655615122) (lf 62127843385361) (lf 3408193) (lf 981871590655615122)) (node (lf 56627600613411) (lf 53332555816989) (lf 10470088732) (lf 56627600613411))) (node (node (lf 73735) (lf 35737953443865) (lf 7584211047) (lf 13087637548)) (node (lf 117108525670547) (lf 46734143692805) (lf 3162383) (lf 15033983072)) (node (lf 12819112095) (lf 117112149942421) (lf 3178833) (lf 12819112095)) (node (lf 102816082665643) (lf 139103322218701) (lf 14227767303) (lf 102816082665643))) (node (node (lf 9887797112474236461060) (lf 35738221977645) (lf 1859795) (lf 13893009460)) (node (lf 47830433718291) (lf 876635) (lf 3522841) (lf 14228774996)) (node (lf 53330676293649) (lf 999917878962077846) (lf 3440993) (lf 53330676293649)) (node (lf 12819226791) (lf 123710025195735) (lf 105563317338136) (lf 12819226791))) (node (node (lf 2214731785) (lf 4362592287) (lf 140754468946156) (lf 123157516910646)) (node (lf 84628054252200188107210772) (lf 14027432133) (lf 3178801) (lf 123159664394326)) (node (lf 1017906985415508131) (lf 15101272279) (lf 3506545) (lf 1017906985415508131)) (node (lf 106114751766673) (lf 15772442787) (lf 105563585773596) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 12282282134) (lf 68727060930637) (lf 647208)) (node (lf 29138736029715) (lf 140750441922736) (lf 3326211) (lf 117660629778496)) (node (lf 85837127663781805736230924) (lf 14430150867) (lf 3522881) (lf 85837127663781805736230924)) (node (lf 88859811084653856798556166) (lf 68725987057693) (lf 12080021511) (lf 88859811084653856798556166))) (node (node (lf 1122439) (lf 105015911211163) (lf 7449960495) (lf 117659287601196)) (node (lf 117108525703317) (lf 954875284410613892) (lf 3293455) (lf 1597552)) (node (lf 12819095703) (lf 990910679573217428) (lf 3391829) (lf 12819095703)) (node (lf 1417261) (lf 121510330736797) (lf 15033491552) (lf 1417261))) (node (node (lf 112711552966797) (lf 68723839311917) (lf 696373) (lf 12080431156)) (node (lf 84023517546408279781031942) (lf 1925325) (lf 3326235) (lf 15034081376)) (node (lf 123705863938201) (lf 48934106603593) (lf 3539297) (lf 123705863938201)) (node (lf 35737416622121) (lf 53332287299617) (lf 13892780056) (lf 35737416622121))) (node (node (lf 82209907429036952849055752) (lf 4228309039) (lf 7449862207) (lf 105565599039546)) (node (lf 119307280507029) (lf 663631) (lf 3473717) (lf 15033221216)) (node (lf 29140078370853) (lf 15101272217) (lf 3187075) (lf 29140078370853)) (node (lf 4094074917) (lf 1941669) (lf 10469629980) (lf 4094074917)))) (node (node (node (lf 4630585349) (lf 31339772813353) (lf 15906726061) (lf 15033172008)) (node (lf 29138736029701) (lf 565315) (lf 3522821) (lf 138551351017536)) (node (lf 990879889489084564) (lf 14430134419) (lf 3408201) (lf 990879889489084564)) (node (lf 10920724719606218145828) (lf 139103322218715) (lf 12483354682) (lf 10920724719606218145828))) (node (node (lf 22541666164741) (lf 137451504222362) (lf 62129856946257) (lf 138550008840236)) (node (lf 99516339626117) (lf 98531217821735768159698950) (lf 3178773) (lf 1695816)) (node (lf 53330676293663) (lf 1761367) (lf 3424599) (lf 53330676293663)) (node (lf 792728653582860428) (lf 9298167940976811278492) (lf 16912449543) (lf 792728653582860428))) (node (node (lf 1695889) (lf 68723570745373) (lf 16980599003) (lf 105565330604086)) (node (lf 118209782161559) (lf 1925315) (lf 3375401) (lf 1695856)) (node (lf 8264866511433774596240) (lf 48934106505241) (lf 3506535) (lf 8264866511433774596240)) (node (lf 62126769446957) (lf 12986944728738332016672) (lf 10201382936) (lf 62126769446957))) (node (node (lf 11879587985) (lf 106115691372719) (lf 210014103650366) (lf 116560715481146)) (node (lf 972865490711117960) (lf 1712335) (lf 3473719) (lf 16912449638)) (node (lf 11611185315) (lf 14832853203) (lf 3359103) (lf 11611185315)) (node (lf 1482900) (lf 196819964190758) (lf 123155772080156) (lf 1482900))))) (node (node (node (node (lf 1106053) (lf 1396149973103861798) (lf 7449960491) (lf 12080021544)) (node (lf 10134659219) (lf 1581121) (lf 141304157438144) (lf 138550948364346)) (node (lf 102814874558611) (lf 62128917192781) (lf 3277117) (lf 102814874558611)) (node (lf 12148056197) (lf 1810525) (lf 3506559) (lf 12148056197))) (node (node (lf 78582687194285503361908741) (lf 35737953542185) (lf 139104127393965) (lf 100067101294636)) (node (lf 99516071190675) (lf 1859779) (lf 3326217) (lf 14362001475)) (node (lf 2080595991) (lf 6241820693) (lf 3244363) (lf 2080595991)) (node (lf 32438613270563) (lf 123709890928845) (lf 589831) (lf 32438613270563))) (node (node (lf 84122371432581) (lf 68723839311931) (lf 1657386792527724592) (lf 13087703092)) (node (lf 7822122132367603810436) (lf 12101460473106039095304) (lf 3424537) (lf 917576)) (node (lf 35736342700049) (lf 999917878962176198) (lf 3318163) (lf 35736342700049)) (node (lf 12819243183) (lf 6510338079) (lf 98966247473176) (lf 12819243183))) (node (node (lf 1695919) (lf 4362592315) (lf 2072701) (lf 13893025846)) (node (lf 1253401) (lf 7315529805) (lf 3522857) (lf 14227914836)) (node (lf 11476967587) (lf 123709622509781) (lf 3441009) (lf 11476967587)) (node (lf 62126769446929) (lf 9445746396616225063072) (lf 98966515908636) (lf 62126769446929)))) (node (node (node (lf 1204359) (lf 1396149973036613654) (lf 1941613) (lf 548904)) (node (lf 945840594210685075) (lf 11806208975238511067168) (lf 3227907) (lf 12885549120)) (node (lf 1286173) (lf 62128917192721) (lf 3440961) (lf 1286173)) (node (lf 30239724216359) (lf 53332555767885) (lf 327687) (lf 30239724216359))) (node (node (lf 188423) (lf 1531963) (lf 62129856897071) (lf 11543314476)) (node (lf 117110136283283) (lf 14295867589) (lf 3211535) (lf 835651)) (node (lf 14966595743) (lf 121510599237829) (lf 3211601) (lf 14966595743)) (node (lf 102815948431523) (lf 123709890863261) (lf 14228185172) (lf 102815948431523))) (node (node (lf 9887797121270329483268) (lf 35738221977629) (lf 16779067602) (lf 116560312827956)) (node (lf 30238650343447) (lf 12175328519692063703106) (lf 3195163) (lf 14362001487)) (node (lf 123705863954589) (lf 999917328870719638) (lf 3473761) (lf 123705863954589)) (node (lf 16040583343) (lf 1008928926708908190) (lf 13087473688) (lf 16040583343))) (node (node (lf 3288473609) (lf 4228341815) (lf 140754468946140) (lf 12214648886)) (node (lf 84628054252196339615170568) (lf 14832738501) (lf 3309873) (lf 14362132566)) (node (lf 1351717) (lf 14564384921) (lf 3539313) (lf 1351717)) (node (lf 97318457409680) (lf 1941731) (lf 10469531676) (lf 97318457409680)))) (node (node (node (lf 1597603) (lf 104465886920854) (lf 68727060930605) (lf 1695784)) (node (lf 46730922074131) (lf 140750441922720) (lf 3350935) (lf 123158187999296)) (node (lf 121506572230805) (lf 14698586323) (lf 3547567) (lf 121506572230805)) (node (lf 95668720124038) (lf 68725718556701) (lf 12080701492) (lf 95668720124038))) (node (node (lf 1237127) (lf 104466155389082) (lf 7449927727) (lf 123156845821996)) (node (lf 99516071190661) (lf 1630279) (lf 3326223) (lf 16912449603)) (node (lf 14966579351) (lf 972894631594852500) (lf 3424597) (lf 14966579351)) (node (lf 90673421238059478307651620) (lf 139103053717661) (lf 1106022) (lf 90673421238059478307651620))) (node (node (lf 9961593105864873607174) (lf 68723839311901) (lf 2105561) (lf 12080513076)) (node (lf 100615582834835) (lf 1794255) (lf 3391773) (lf 835663)) (node (lf 123705863938193) (lf 48934106603545) (lf 3359079) (lf 123705863938193)) (node (lf 62126769446959) (lf 12986944728738600517712) (lf 116558433779736) (lf 62126769446959))) (node (node (lf 9731940489) (lf 4228309023) (lf 25636487262) (lf 13087752250)) (node (lf 7969714099905612644488) (lf 647239) (lf 3522869) (lf 15033303136)) (node (lf 24741763391493) (lf 1008925627905638552) (lf 3219847) (lf 24741763391493)) (node (lf 4094074901) (lf 1613989) (lf 13892812828) (lf 4094074901)))) (node (node (node (lf 1409392645) (lf 31339772813337) (lf 139104127639725) (lf 835624)) (node (lf 46730922074117) (lf 581699) (lf 3547567) (lf 589891)) (node (lf 990879889489084556) (lf 14698569875) (lf 3424585) (lf 990879889489084556)) (node (lf 10920688686960707141640) (lf 123709890977949) (lf 12885426183) (lf 10920688686960707141640))) (node (node (lf 22541666230281) (lf 1126004372998013082) (lf 62129856716849) (lf 100067638165556)) (node (lf 117108525670533) (lf 113263053914246) (lf 3211543) (lf 14227767368)) (node (lf 35736342732825) (lf 1540282755513507910) (lf 3473751) (lf 35736342732825)) (node (lf 1062946280693907596) (lf 1826911) (lf 16912539772) (lf 1062946280693907596))) (node (node (lf 1302663) (lf 95509714816837451367415836) (lf 16980598971) (lf 12214362166)) (node (lf 118209782145171) (lf 1925339) (lf 3408169) (lf 16912449615)) (node (lf 8265006124671624741008) (lf 53332287332425) (lf 3539303) (lf 8265006124671624741008)) (node (lf 62125695672337) (lf 12986944727638820388896) (lf 10201464856) (lf 62125695672337))) (node (node (lf 1204243) (lf 105015911309487) (lf 17249050849) (lf 117660227125306)) (node (lf 1269787) (lf 1695943) (lf 3506487) (lf 16912449648)) (node (lf 12148056227) (lf 16846135515) (lf 3383707) (lf 12148056227)) (node (lf 12148048020) (lf 196819494158374) (lf 10469818396) (lf 12148048020))))) (node (node (node (node (lf 1204357) (lf 1396149973103861782) (lf 15906726059) (lf 12214255656)) (node (lf 10403094675) (lf 11806208975238779568176) (lf 3162371) (lf 12885450816)) (node (lf 120409073885339) (lf 62128917192777) (lf 3350935) (lf 120409073885339)) (node (lf 1368103) (lf 53332555817045) (lf 3539327) (lf 1368103))) (node (node (lf 10000343173) (lf 35737953542169) (lf 62129856929895) (lf 102266124582956)) (node (lf 117108257235091) (lf 1613893) (lf 3178765) (lf 14362894422)) (node (lf 4228112411) (lf 12544200349672429617172) (lf 3260747) (lf 4228112411)) (node (lf 58827831877675) (lf 139103322218709) (lf 1105992) (lf 58827831877675))) (node (node (lf 79174032212100) (lf 33539064504349) (lf 2056419) (lf 12080185396)) (node (lf 1237015) (lf 12101460473106039078920) (lf 3473689) (lf 16912449608)) (node (lf 53328528744465) (lf 999917878962176150) (lf 3375457) (lf 53328528744465)) (node (lf 11745452199) (lf 6376087639) (lf 100065759117336) (lf 11745452199))) (node (node (lf 927837191354318982) (lf 4362592311) (lf 1711436585126035516) (lf 116560447045686)) (node (lf 84626873552489231146975240) (lf 5436448781) (lf 3309867) (lf 14227996756)) (node (lf 15235063971) (lf 14564384981) (lf 3457393) (lf 15235063971)) (node (lf 91882494582086001678942224) (lf 1925347) (lf 100066027552796) (lf 91882494582086001678942224)))) (node (node (node (lf 1335431) (lf 12752183462) (lf 68727060930667) (lf 1597480)) (node (lf 1220629) (lf 11806208974138999439392) (lf 3252619) (lf 13893107776)) (node (lf 51129237020685) (lf 101553310987325458780586000) (lf 3473729) (lf 51129237020685)) (node (lf 56628003282983) (lf 68725987057749) (lf 1105960) (lf 56628003282983))) (node (node (lf 319495) (lf 1414164371881812010) (lf 7584210991) (lf 13892943916)) (node (lf 86321931657349) (lf 117111747289221) (lf 3244303) (lf 1597542)) (node (lf 10671579287) (lf 121510599237781) (lf 3342673) (lf 10671579287)) (node (lf 129205167038635) (lf 139103322218653) (lf 14362001415) (lf 129205167038635))) (node (node (lf 95118293082253) (lf 68723839311925) (lf 1024085) (lf 117659824472116)) (node (lf 47830836387863) (lf 1695949) (lf 3244315) (lf 14362992726)) (node (lf 106113677910169) (lf 1777753) (lf 3490145) (lf 106113677910169)) (node (lf 1450033) (lf 1843297) (lf 10201137176) (lf 1450033))) (node (node (lf 5435957257) (lf 4228341807) (lf 139105000063196) (lf 12214730806)) (node (lf 84628054252200188107210760) (lf 15906480325) (lf 3375413) (lf 14362214486)) (node (lf 24741763391523) (lf 15101272277) (lf 3252619) (lf 24741763391523)) (node (lf 1482805) (lf 1859781) (lf 13087506460) (lf 1482805)))) (node (node (node (lf 873787397950718084) (lf 104465886920854) (lf 62129722466349) (lf 14227767336)) (node (lf 29139004497941) (lf 140750441808032) (lf 3449251) (lf 12885737536)) (node (lf 121506840682645) (lf 14295916691) (lf 3342663) (lf 121506840682645)) (node (lf 26940786663461) (lf 105181121517887267174711324) (lf 12214255623) (lf 26940786663461))) (node (node (lf 1368199) (lf 137451705688234) (lf 16040935630) (lf 11543560236)) (node (lf 117108257235077) (lf 56630687899719) (lf 3490065) (lf 16913031292)) (node (lf 14966841503) (lf 990909030104334484) (lf 3539285) (lf 14966841503)) (node (lf 90673421238059478307602444) (lf 139103053652125) (lf 917511) (lf 90673421238059478307602444))) (node (node (lf 1187975) (lf 33538661785629) (lf 2097368) (lf 138550545711156)) (node (lf 118207768879251) (lf 1925327) (lf 3440925) (lf 1695846)) (node (lf 123708011454621) (lf 53332287348809) (lf 3424615) (lf 123708011454621)) (node (lf 35737416605737) (lf 12986944728738600517664) (lf 117657945423896) (lf 35737416605737))) (node (node (lf 10805715085) (lf 106115691405487) (lf 25636487230) (lf 12482838586)) (node (lf 972865490711134356) (lf 778319) (lf 3359031) (lf 138553498501216)) (node (lf 29139809902597) (lf 6376087579) (lf 3391869) (lf 29139809902597)) (node (lf 11363464596172608667668) (lf 129757540286628) (lf 116558702215196) (lf 11363464596172608667668)))) (node (node (node (lf 4630618117) (lf 35737953558569) (lf 16980484301) (lf 917544)) (node (lf 46732801155093) (lf 1614019) (lf 3383707) (lf 1597512)) (node (lf 990878240020267148) (lf 8043744303020015894674) (lf 3457353) (lf 990878240020267148)) (node (lf 10920724715757726105608) (lf 139103053766869) (lf 12886007872) (lf 10920724715757726105608))) (node (node (lf 40134926016521) (lf 35738222026805) (lf 1657386792662171728) (lf 102266661453876)) (node (lf 117110136348821) (lf 44535120437257) (lf 3277079) (lf 14362001480)) (node (lf 53328528777241) (lf 1540282755513507862) (lf 3490135) (lf 53328528777241)) (node (lf 1062944631225090188) (lf 53332690034775) (lf 85772107743256) (lf 1062944631225090188))) (node (node (lf 1433735) (lf 1564735) (lf 16846250171) (lf 13087719478)) (node (lf 118209782210711) (lf 1053962173398220994) (lf 3424553) (lf 16913129596)) (node (lf 2617548835) (lf 53332287332377) (lf 3285391) (lf 2617548835)) (node (lf 35737416572945) (lf 141302345490653) (lf 138548666662936) (lf 35737416572945))) (node (node (lf 1543675923) (lf 105015911309471) (lf 17249050817) (lf 123157785346106)) (node (lf 32437539397651) (lf 1827023) (lf 3522871) (lf 32437539397651)) (node (lf 99517413499013) (lf 14832853147) (lf 3408255) (lf 99517413499013)) (node (lf 12148048020) (lf 1612349146650951718) (lf 10469900316) (lf 12148048020))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb32403c0ef100b1f341474803876a0cca400c54b07b91ffe38787f889c30334064848a899b133427047fd89061fee1b584568ff303441034233846601523eac3630fcd132e1b187d4898b15c4262449d893a132a256c4ad00a913c60fb84f101e11fde15b83f887cb02fc0fd42eb88920f9417583308feb143427c87c489331264270470b8022021438582130396084226fc57109bd1fce04c87d48fe3097c10847ef8ea60f723f6c1a3051a123e24784de8fd70c1c0a482c7051a1fa6247851c8fcf0c1c1ee47e581ba084a3f1c243027a0a223f0c1490fbf07841158041034603c43eec4e10ad2131a3edc35f029203aa3ecc36d08ad1f5609f87d48faf0d843eac04101e11f4e1b984568fa311fc23847cf855a0fda0bac1750345149e120828689230b342488526899315442644705888e0f9c38284688f9b123c26247cb835e06fa3e4c30705891f1e06d82128f8b0644102475984961d6211ec44d047a0c54097810a8f8706440cf47bd873e1ef23e0c3a706de0ce229cc42b0786110c19e8561097715f429c4487810e0dfc08540a180060284243857309751efe15683308f7b0c5419b43cb87960c641a247bb84ce0a1a290c0b706691226244852105991ee60f2830d088901ae036806b051914d62b885348f6f09b410347b58f56019c3d9c10304fe08e23d5c1ab0f551ec622786168f5f114431047ad885610fa291c52305991eae13e82368f531df414747a7830e05aa3d2c1ad04751e8e05987a1876a0c4c199478984ee1e223cfc3c308f11e3e11c823b02561e3a3cec4530c2d1e6e22785de8ed3092c11f86268aab1da42aa479988a61af23cbc4510c011e5622786568f27114c22886e88f23092c127863a8f1f0724033478d82f207fa2bcc17903f113562bc84d48f17114c320478984f2019a3c3c1c50256019a3c2c4530d21133624c84f2892f125c2a544bd897a15d426644e98af213a23c1c0a503f51e0622e877f884211aa3bec1f709d6142a38cc71909a91a8e35180168eef16b436580668ceb19d42cd80168eeb190423f865689b3157c26c47398e920a1a388c1910e211cc62bd828a8e0f1dd439885a70d761a7c15e86c30d8a07ec34f85a70d7a1c1c1a7844f0d8e07cc35d877708b207e439c83f30856021405480a508e217c42e783850e0a1b041ba813f069a0ef41eb877b88ea1de63a385468eef1af422786c703e61dce3b9846a8eeb07cc22b477387e607e23b8c41f0edf0fdc17684708edb1c3426d476b86ce115a398c3d30b4e1a7c39847698afa158227bc4f70afa13023b3c055059a12b42ba852287770b741dd4765841e084c09980e28ec706040fe47618a120a223afc3a906651d6e1b7875a8ebb0ed4236475b874e0cca3acc2670e231c4414347538a22153e2a8854e87eb11541fa833483e707cc36384510c8e1d4c34f85a70e72113c1e986bc8aef15dc2bc85488eaf0c4c1a4475383e61b1c22887528eab119c38b85628e6f110423a87278e8e15820f9c1f308fe1a2a1e9c0ad03f507ce0f986470e6e0f4c2e7847d0d8a1b040a4861104561c9a3a9c1f90c8d1d46215828b0e9315ec23b47378b4e1a7c12f82650cee11740fd81f90472021c39c41f387a6173c23e847f0d8a1b043458227029207cc393c6c30c2210ac0f08477051a15ee393857a8a270f0c24fc5130e6e11e20f9c2270292097c1338661041e061c3618611085607841fd8555093e136c284819b03e60a3a1e9c47d0d8211fc34583d304be1b141338661041e08440c380db0d861afc21583c308ea1d041fd45578ae2155a398c73903f10f4e23f868b08fa1b041e987310c8e169c35d869f06da1b1415e86c30c2210ac23b8581092e155c3a487010692036c33047318b4e1aec34f84530d7a0db418986c5057a1b0c30883490856089406380db08ee1cc433044ff893a13fa1e9c6bf078611e42bd849f0a120f4c3a8864708a61af41b886c50eaa0ccc1da87528eab02cc3a9c5f1049a050c14581e10c211d4635f83c308f215ec24f85470e961af41a881fb016217c43a7c39102860f5a3a6c42b0e011d2e05c81fa87a71b143a4864708a60f4c35e47498b4e1a7c383c1fb03f2022439c43d388920f0c23c8581092e155c29d857b093e158428485a70d761a7c18b86c30c2210ac0f084410e020fec221840d0cc2061c10980c7067e0f4c146822508de191c39c87068e8f15f42bd474584560a323a1c0c104011d062ab85710b011cfe22e844c8e0f1c1c1f383f70652113239ec3c307ad1cee09e828e8e7305f40c280168e6f12742c3473586260d1a399c3c301a211e4398c2070e5f160427cc57109f11cb62c0872b8ae214ea394c31508991c9e2be850889eb127427a472586260d12278c4f10af2130a391c0a7062e0cca250c055008612ac2b984a08e4302fc0ff44b58a2e125602a849509691c7e02780668e3b0e4c1eb471b811e07ea38cc5790a151c5e2bc85768e2b0dc422b47138afa1552388c2050e1f1424386c57d09ed1c2e00b8195010a084a247c5710a19122e0018055091615d4256448d8006123c2464709893a144a383c39f07620b7a299c5790a651c161cd83ab05bd149600182cd091a15bc2924703874e11a2275c57909e108ce255857309d5055611981bc829b05540a6806685b70b6c00b470183220fea37fc1db050d) (ReplayFast.packedGroup 6 0x5bc0c4819a916b08140c6820682bf068c0af81a090cb21940d048b3812a1492458c6df002a002c0098572915f052414448ad84ca078411f828689431b2c25048ab88b2116c45348a9884a2292453c41f114b1b6c00a800b0026005a451c18707f5228622c845b0ed9227e212841d0ed922760ec81e10c51226e13a82730959226605480bb0ce9225e121889582860a22449c0a9017615c2448c38707ad223e016802b01dd223617982f90885222e17182e1064d0a9615182a50899222617982f707b5221e26480f084c7074c1318286910b0be417b847484e30f14138426f84de1366217847686ef1854442426188a618120c9c2610512142438685010e8e1edc102822f0462220c23c8477019203340e1816106ee04040c984d909a1221600580150026147a441c2650fd5220609f839110470c1c411487f906e18ea43ec241048607e40fd863b0c0221de0bf817910ed21ee0fd8163005221da43cc1fb030a05f443bc0a90ae51fc606387f090eb114c32b4873885611d21e8c44307a211ea138c27108f1138e2a784e28e6f10ac39b487188561fac393c727088121be22c841908dd21b613285268943002c250486b84ca1f8a434c1e110561b92433c5090e8e1fac3724489836e06d402581a70912129a432c187018e085a3acc68f0eb11a7e005869e90c713340d1486182e61e1a06fc0df0691217e284874708f521760b987a890b709a4135849290b314243a3884e90af10ac15b855d07f12156272849d1099214e20f84190ed92146327884f84ca1e7a3b6c64b0ed921360d181a102da061c0fe8213011e031c076484b841e084c0998849810a038a423c149027a17ea422c41f1087199400a800b002615a2163c22b03c20524163828c908312ec260483f8396058c0ca40df81be0f341a2483b907607e2411c823088520f62a7856a907705f40c2856701ba20e6108821303960652004c1950022002406242c78a22153c28684b9098a08ac1634837830207e241ac5090e8e1fac33648338f3e19a2418c475105f1cb419e482d870e0e34166482b84ca20a614388278af61faa412c30906061f22411c56b0a9e0f72400c19502c607e23f9c443060e173a3f5c42b08ed1f8625c85648d43002c35047cb88b611b23e4c3c1078a1d9a0a3c03d028e03c23c3c04103451aae00586aa8edb0054009800b0ab11d6600a80130016159a385c17f03f11c16210846e8d4719e435146b7808207843f546a38d5e1a8a359c0a903f51abe236847108b2116c212800a858f052416346ab8026005428e432382da07e2163c35f00820c1c3eb82c706460f72315c70d0f89149e0eb8526890f04fc1c8835f0c56121a353c7c50eda066a351c46d08e2116422d84250d43005400986748d3f005400985228d13142438687c50dc9162e02083630f91128600a858a831b0634250465f88fe11f434a44a183121282322c4fd096e0d02315c3070c1f131440045ef83b211122e6c2f5096a0a722dcc21f044217022d9c5b30bc609042f445b38486094431345b18f9a03c22d6c05903d916a623f84568b4711fc0fc85a187e611c22c8c4490665163e0d6881f002908d640d801283d70f9c22641e988c2163c11c410383d207ac3c48067020608d22c7c10905b1162e00985508b130d8c3f044e1801a13822bec2190eb1005e2dc80168aeb16cc2ba45738b7a15ca2b8c5890ae115a62cc85688acf167c2b345598b2a15622a8c5ad0d4515162d885508a7f16d42a245238b1614fa28fc58f0a4514762c8851e8a0f169c28e42df8b520b7a14cc5a105310a8617e82a0857716a4283429d85ea0a7215cc2f505710a7614e82ba85730a7415c42df8b460b7a00ac01505bd002e00582de8027004c16f40178d66005a2bac6ab002d15ce35b80168ae3173400b45698cbe005a2b3c689002d156632280168aa31a9c00b45458d5e005a29fc5ef002d148e30780168a3f18ac00b451d8d3e005a283c6a1002d0b6616c801685330a6400b42a38546005a168c2d1002d0a7e14f8016854b0a9400b40038a0e000a269c50709a5129628384a480ab151402a45158aea148a254c5750951126e2b9849a8107145404140258a2a0092272c51509c912e62b8851c80e7154403944b78aa214fa259c5690acd12be2b48558895715a428f40838972020a039c4b700e501562598054893712ac02a4493895e0152012c49b0049000e249800289c3004c38544a1805a1382243c35d0fe510e601584a085d70e941754437854a1c12188c41d0f95064e0178192861f0bcc18840438056010a15dc03105750ae601882b885670bcc18740d3805a034a023c29f056500ce019804681c700d407140e1806a03820cac03703290f3617f83cc863f0a8c18f4301860210da15ec30108710a8615082bc822b045424344b189620152281c5150a0514062be850080f701ec3c34821835a08da40fc45f046d207606f82109037117c0d7823687930f241e3876687c70bfc17d83e28abf064421583fe8963157c258437d86fa0dfc11c48198cfe0f0c33e434781ae0d1a40bc37b06f20d1240ac3070889204e06383bd068d0efe1df833c8adf013c0a88120894715bc2514811856e203e160880d867a12ec28c433f81a204fc19f853b87ae125e24b853a90170d241a583190799202627b80ee8a531c4c26d42cd8a52)) (q (ReplayFast.packedGroup 6 0xd6c322448b89160ff2484c1490f3e03bc24e85868ef311e43bc83d6920f0c4c1b3809b0eae038409a8333120b0de41e64903817e1d7a393c72708ed240604780e691ff02cc19c48fd8e8e1faa47dc42b0e8123d647483d48c1f183c07843c7878e10ac47a442f84d209ac3b34429885e10a43b348f385121f3407747ad860e1eb23f0c13f0e390b0615482c0807f00fc18588ed0fc2110a477c42b04d2063c3a0c7eb0e820ffa476c2b7058923a624b833c91cb02e43b1472d8e5a11e244cc58108f11cb63968342903b094c1434811860e0f6a070c349068a04d404280e083e3154c2a5870903e20a3a21ec43d08ed07c626f84c501e207c40d1480b8ea60f6a253c34b101604dc40e404b8936129c02548058a720b023a2c31306611c4605881fa8d4716043f54681856e20ba33ec39f0665132e04b84ca8cf315ec2f446778ea60a3233ac3070885182618386088c4f1a8c313460986ba0f722f4c1490e89166e2aa83f88ab70fe42ad84b7067916260ec8786899b13343c344dd843e07841338710865b08ac0f0813d100a2362195c32b0cfa19ec227868510220cac33e867b065a166c44c85e90cea172434186090cfe0d7c41b86270d02076433b842b11010dee1bd844c865718fc22884530d0a19ec195844708960fb41f383ef11ca11a422a8330865718fc229867b08a21a14304832d09ba05b40b986790c4e10841fb832b0899137631f84530cf6114434284dd0c4e1084477863f0cee114434286830cea1724304832d011e11f423f85890cfd137631f867708a619ec22886850c1219d42e482290d060cb404781d90f0e137427581f7049623a447945898b1219ca33ac59b065a23b431f84530cf602dc053867491db166c19680b5014a19d233ec59b065a02b406086748b37166c47686850d020a84341867d0ced23e61b784568cfb1824227867b08a218fc21588370c4e10540ec84410e6e15841de871301360fe415b867c91db19dc476847f0ce611f433f8683060e23e4340447386c608ac23948f98c12078421584430ac21c4c3a3874d07f611dc32c818711ef097c10748ed91ee23b235bc391060e0d740a186b691ef0fa447948f5856e20c2479c8ef07e6106433c88e508d923be235847108b22392476c67b08a618fc475c17d03f111ce0a481e100820c1c07884c7098a12cc286854b08860a3423983da91d311fc33946a1832210ac104848b07f519e633c845b08b223a43e786a091cb19e41cf88e491bf0adc46f44a9845605240f0842b095120f625b855a865b0cb433d845303f618fa40cc21f04ce232a408c47d0cf2204422d845911d21a841d58470902311b4235839b11d11ef61d3847d08d91d6e0d187dd01dd1ade1ee883d088915361b186b68a7312ac2a643d9845607843c3432d83f618fc22886850a720a9c33b832d062a0e7c3ad8333069e0d9c34086830cfa19fc183881910210cb629c8677055a0a9c0fd863f08a21a1433c88e90d4211641968313065219f4234847d103219fc3418357060e2044340432d8cf214e415686a103f618fc228868508b223a433b859b0eb60a8434186090f7a0e1419683b50bd20f642d486728f83066c25ac4b509b50f6633f8307044a07840a1824d051e14442a783dd07b20d5c1de83450cf91ef647683328a7307ec31f84510d0a19e43e087bd0cfe23a447583f70d021a0c304867711de0ec435084590a720fd42354539860e166c18983170cfa0d5c15b88f10c4e076429c48f182f6060c16d48ef866e0ce422488ed88aa11a2475c7bd0cf2112c1f388e5066d23a633c8419083e1a82322c2b70c89239e24781a091cb0ec435048e382760a22470c24f048a18fa43ec4b30a1d16c643e823f0cad026e1b387248033026c3d4828f003216c2256c1c7095913260828238895b05a40d8427b84ce081a004c6210dfa238400484830d3609ec36344a98322099c14683fb095e143a13dc13d045602641b088d90fbe13140b6850d0e7609340fc865680132384190810d01ca1bec36383610952132425b88d90d36114c32b87fb0de20adc1a080c701a219c44718211042609ec00444a991c21fec2ad86c70df61bc415b86fd024f10ac1fc404d8222044c093804d095212b225ac7130e990ae61fd83f9031e12d415c48e18dee238433886210dfa088c24386c691c31bdc470862091c707f4108821302c609ec0ca48e1872204fc04c86c70dfa0d7c020830707ba151c2a98747093a03a4063821104be1fac37d448b895e13ea067c0cf0196122a46fc191043e0ff42ae84ff0f892376262854a91b70f0c23a473384461cca201c0ef01e2031c047821303fa061c0b68198859b08c4040822f0462100c08084d3059923661158099027a1f5a322c64504111dee3bd83d491af1bcc3fe86ec91ab07e40fd818511a7138406248c98bfa02ec46448d18bce02ec2b4488d85e60bd444687e105891cee0f0873a919f088c115865a8e6709b439948cd84da232e3e2872f8e5e1faa464c5fd015214fa44dc0bb0152154226cc515113613643b348c783a609a41434249848a092432048c5886611da461c1df028a0a3a092c125046123062fd80a9017615d245fc1fb03f206140c0817d0a3a02a42f148bd85e60bdc1ea48bb90de116c20f8376917312ec1a0416f82de12340bac03b02e922de080823082df) (ReplayFast.packedGroup 6 0x20ac4c6c32b123e1dfa39cc22504961ce23e7c98d0cca019412f82650656114436f87cf02d2083a43ec87d0885263636b82670db608940f082d505ae0b3c26e88cd085611443d2824d06561b7c48f84f90bea1c7c2c081bd0da505661b981589303099c140497b82e607da492c68f05aa0b5c167862f0496094432587110be9225612688948417064410542bb82f205fc15d415982b20f8a409c1fb03f223ac409491d80520aea409c0290d660aea3e7c45d046d1e9610d87c48f13114432547498426021415d42098192082238fc47d075e11b20e6c1cd05791a7e1db841f08dd163e44d86c488471f3407343d18e9224920dcc69f0c82087c31e417b8f4a06b40dc817a838b1c343a3827b037f204c23c41bd8a1a15941e8828c83731e9402981b90b1d05ee0bd8789037d040e0d6800f0f4a040c05983710e3e112411b823b037201e43c481bc80f719540f0860480f304c403d81c500ce01e407d41038f4a040c2c78821088e06ee0bd84230f9d047630d81e10de9040e0dc81ad12f606fc0b181bb001e01ec08e8131038a040c48e89809317171432387870c0926060088765050525ee3d28788923b0c4c1b3871e823b06b43d2811d12f60ecc00a4789883626020ddc1b9035a06f41f981ba837306b400787a500a6013c00a878907d625ec22f81310f6a0a0c48e81cd0372102a4c4c6950d321a2c4c3c9590d2d2616212841d00291cb630d86110c32181c30e85c107860adc068872c9303108c00a48338c36184430c89810c391efe419866a8f5f1ebc302471f835a003c3d287bf02f60fa448e8985055a005420d897b037e04c438f498587d205ec19883f70766106c00a47bf8f4a163c1d987be9307114434d47a9812e04f43d442f188d60bc4236498192b2187a1ddc26d04090b4e16983ba81eb0e7c1d8884280670f3402c812d006603d23d2c10708c21e92422c45d10de2114237497f821a1acc0fd88eb11a125f60c0872092f7117c11d481f88c2041c11c44bf880e207a1a3c31b068d118e25884bf01a50a0624f88ae8393121422b416b8726050c1e183570ef104ce099820f02d6072414042db854a0b6c16c846292f316c44154935890623e2461c17702e2123227bc17902fe15ca0f1c0ef09ee082a0c9c221032500fe0f1803e8a9b08ac2a648ad844a22b2084c00d0211136644284d882df088c0b748b5844622d2440c3611101209617b8824867f0d7c19f442985f210a2067c02d019d0066113801887930bdc1e447c985ee1f22270c22b1185001e00384e09137088c49a410988c204222d8c2450b61173601885cc912702fc44d40b18162224a454c41d1151229e20c88a692ef108431c46ab8c5e1aaa48fc45f123d0a8601c82a082d305a40ca419b83c2066a0ccc0ef0fba06622aec55d09ca066a4bac1af047525ce20e846a92e31f3407549358322191239dc2b706b603ac45c84c085bb191c4ac864e84ef143414641e984561cea0d8c277047605940d841098212004400382dd03d224d411d496f856e22e24b4c74708e910fe05e80ab0ab10876072895b043a10fc49389690f5d25b604d896d06f2037a4b6c3670626026c06f896b86620e041f7872892d311fc30e89590c321dac3ce48bb88e222ec236496588b210642354765806e1d924b1c44f0df524a622886fa887f0874302438f88ba11ba10ec96312ca10fc114895b06c6087422a8595060e0f3c32982a108562564327892908960fbc1a280df077a0de43bd8331071e1932494c44d062624a24b3c2b106612596114859512b608741e7844912c6115432982a112b2193c1a2838101bd258e21f822912c6256a1fdc6750ac21c4c1fd49638ca62564327876b125110fe114822b0c82256c3ba86570ca62564327876b087e19324aec7131146083a21fc42b060e0d8c21f845b1142214c4af85e5027e0e4444083dd12ba151c4b0c25f11f9257e1db8470887f10ac1b1843f0ac21d1c3f5825f12ba22042f2846d08d60e8c429495d839e0a4a21fc307087e1034235495b8c2208a4323421d843a18f41118604843b0874114860692b310ac2ad495788a219024aac3c30fc20adc474495389760cf24a8c1310501253e18d80dd0699253618483da9297041408f4497892e0d0a340c3c30d021e7a2bbc3c3067904ce1098133041d038e1b1830701c500de01a80370425038e09f839307ba15dc233408b8116038a499c9330c99252622986e2886b09a421a8476928f11442e24945889e19c24a1c45d0471250622786e6927f1a6423f86fc927b1144338493b870a1de249cc69108fe1ba249bc65f0ded24d60e481b09267089c348493188a618f2497c44f0ded24b61e1892b87221de2494c44f0c9922de22786e2867f0e4419f420d84da0832097c4d1116d03e60a4822b1241038e09780e281ef00cc07c402781ee009c07c4927924e182c11385c0924f089411485ca84331a7c30582190c0d1a7e112821b0cb5096612c824d0d3517d62fa869e924b093c491c1e1044a0a1a2adc2b706ae0f0c2ad492180820d8c078491f88ba1184458491d8392072c0b5491b8f8a1fe42ed4915802a245248cc0130016030a48bc62502e6181a48ac01300160b7c152438b87160f041eb4913860e0f52488c0db06d21d5a487c31306ce0cca486c149051d242e21887668af715ec457464581a2))) (q (q (ReplayFast.packedGroup 6 0x26961e186ec90a3214431f49a390da18ca4d0c0db0542129a4cfc3c30ef126761da859108dd266e06d899a82830d5c0a0499b85421d5a448c3c11121249612589249333114c2ac499788a6193a495c65311d3114c372482f92b2005a1c5c0a5016a15d2057c0af014615d20a0c3c3056e20bc1e182b7067a050c1e1854109761c242a3828911c60e2c0a082e304d21d9c21888da907f050c495471d91d21c720e3c1c701e707ec0fc80f31017084c41f8210838f071c4058650932b1bd408e882a838f071c329836d13270b7432a41c786da114c0e383710dca1af44ac86e6838f0dc43704169846e083c0e38168932306bc205498f8bfa263615b85f0868700b40188342930b09442f249778746046a4a7c24b03ae0a1a4a6c1d70c6924960eb828e923b00dc48cc45d03f6029405a82a4922b1bc42a2825302fe18ca486c1850ae505060a0894c91c709ac47148ff8e8e1e7c35247cf805a00c41a085ae8f231bc442786848ed31e4432b82530c45093e302824f0c4104ee3b4863f0482188a03ac13b07ad011613f845d00ce011403a87cf054921f622e846a90bb1a44409c44f0d351b7e0a181e10dbd202e1b889489003113c31047ff84ca1f7e42c88968f9f041408c47b583ae2172166c509112d049609282cc8f4302fc3d047a7815a0304152478f8d2608ac30c4789820a02323a4c3b10e67002c00a87328a43107c00a423585be08d2158c2b10a411cce00985708953107425446ff876a23fa36fc8110ea60a3a36bc6d706a20d7435f46d78dc20d5c35e456f83c219d214ec693049a092c11f85f90c660cac05983b50ade117401b829c849307bc36b8249049e19ca36bc6d70d351b6e00680050a7d1b5e11f86848da71a4411f867a82bb10641fb412987621b3a08fc41f0da501de08d811f025201dc0ae436586ca0ab43a246d38016004c00a85448d9f004c00580150ae90ab615882ad05be004c00a829e8d97004c00a800b0a7d1aee1f4844c855f0ecc15740c3810a030a35bc0c701dd1abe00a85068d1f00d401c83488ccb1b1c3bf862c8c5f0a9c3174215818e061c12f82148c97076c48642eb85d60dda317c38506711856361835b0dd9174e3d381a08aab052440582888653112c19483f68a2f0ce41f8846880b7016c4c2407980b601e20bdc05b02f5040e02d8102897b016c48c44a980b62452253c05b094d002e02d800a8027016c009443780b61aba00ac05b00290fd602d843687c7016c3c7429d80b61ed2033c05b00cd053602d814c8007000c14e42af817a0abc19c425984b2180412785ea87c311b4178846b0e3e0e6c2fa841d0bc508d602d881b046a002c15240d382e618da040c081020212f406943d188ba1c1219fc9770df90bfe1da85fe85fb19c433383b50bcd0bee382863085c70f5c17183da85af0ed41cf83b10be90b56132823f05110b3e23e87fa857721f4146429788fe11aa0f8c47d08ad06c600d843882b7092c37f40038006145a02dc05b0c29056615b833c80cb06c411c405b80ca192c17e82ff0f9e016c367415782920784114804103e2204202dc05b02ae1b7c23e899282af01943c440e9817207f41fa817d030a0c5c15140658dae20dc03286df0c5e056c33280e90db5019603281590db61b5c02d847d0da620dc0ab868f0cca137449284a90ba506f62c081bc82af055c332815b80ca05660fc81fb005223ac0ca874882af1b5c02d847f0dbe1b6c07488370c5d03a621581d9082a018e22085550e01016e02d868f059e0b5416b80630bea0f4432581570db607840ac85d3027a115c1a780e882b3115c1a782cf05aa0b5c2fa86db0fa61c5436986cb07721aec0a18391060e1adc1ee840d0aa61c24147825508e21b7a031c06308ad054e3ff85e880c70f44325871100c61b4c02d868f0ba605241e8864b069e1b6c074c0e90d75018e02d868f07a2192c3fd86cf00c6054c2e986bb0db60d6c09c80e983f207ec0b6808f0fbd018e17d82ff07c60f841b783af0d96113c36f405b82b2174c02d87fb0d9e03a4332898f0d75016e0ac85d301d219941e8864b00ca018c02d86d30e661b3c19f86cb03f20f4c1f282bb02b607b414b47338db61aec0ac85d307a2192c0ab82fd05aa0b5c17f82cf01361b2c24388130be90cfe16a806500b60b5c16783c30e660cfc19585f503f21acc22781fb05761b7c48f81ed08da045c14b40e981d205642e940e987a2192c16a82d7059e03a436988130bea04fc16782d505ae0f443258457102617d436d80e90da60d3c0ab82fd05fe1aec02084870d96026c3678995078618bc40881d910aa154a074c3d101d2192a0abc3d10c962474369894f0ba608ac34782230cca03a635d80410d761fec367835b0db6019402d86d710ae20dc24e81ed052e04e449a86cb05aa019416b82cf02ae17d404c80e9018e2004109494f923a1f4c369491d923a199411185d30d761f644c686ce923b0f4432582fd05fe2644367894f03f607e4475891c932b07e40fd82bb0f0602b41ba41598fb21b3c0ac89938da626464c686ba931f226c36b43d185fa0bfc1e887cf81361f3a4c6c98d0db50f4636d86cf07a21b4c35d898d92b21b5a1e8c3d10d1e24d43e7c4530d950f4636d81e1059e1b5c21587cf07a21b7c39c862f131e08fc4c6498f8db6078421587390c5e0f4436f8225059e) (ReplayFast.packedGroup 6 0x99c0c887c509f613e4257858108f20ef404d82b507f9042e3d185e7041a071c08585090e8e11e41de82a10135083622e83130562083407a890f014e1aec2b4420d88ba07aa0dfc14304aa0a22098c70d0e8e06fc103412b894e21b4342410b838e225c32c40118256217409580450cb60044136867304be1a4428b878a802304ac348881302561a442cf860b008a196c15e82c1021a04c4320869902160f0c34980110ce61a5c1de819108561cbc3f5820d0b06031c257834b056a0ffa085c39108f216142a7868b06ba244a008c10b00222462160c12b0bd61d3c098c78502570af4022812b0c0e185c09884530c0a200430b8391028604342c6860d0c3e0b341de83c1078a0f0c30c8347093e0cac121861104ce0d7418386090a8e154c2a585010e8e1c2425c822f0fd611dc137828b080a079426c85cd058115e64138896893f07ec08580b5001e147a166c61704ce20fc1ae8610841710a423b41318256178409887110c0904c63ce812b857a04ac0a1813104ce087c10582cd0dd209543448288859b087c133844f0df6232c37e420b8416087c13386890fed082e24f845304161be40a18267043e0e440f0828d0a22153c30486c284170f0c1de821f04ce04340c888cb0caa1bbc1a3820b069600e4085832b0e1e225a105c21f021a031c01a820b02161c34166832a893f087c1338579093e1fda2bcc4530af21be410f82670286078424f828c8af3087c133862b0232142432a85770c7207ec2bc84c9814a02d400b413182560af4022866709920ef41e18669068e25142cc8143021a114c31e866f03c2042c1958243038e20d4145410b88ba24640fc816702ca113411b823b063204c4085481d83c20d744114803885607841e183c5051a0aec2848307061a1c4c15c44c9808a2514229863d0992097c0e3874d88ba07ec11b81f9014a02d4340c1650ad11326336866f0b32050c0f0842b08f6161c384828b0486094419586250af2246218fc1e10856217c146412b8d0204ac10f82670bfe232c2fe41bd90060eea095c1bd0d021b9c09586e4837b114c34087110357195413381ab0e5e194a0d5c653043e0c7a095c1e1043e099c3e2842b09f206f208cc267085611ec2c184af0e99028e22e80a3020a132411d81af035604ac08c811b00a60e8c0094311820a25d4009418388ba1c141d183b700a2060c188800a8d03011433385e7008a1a02276c191077510f60388055087a13b40f3480389f222623c4c17d030a14fa33bc06f07b9066e051819a857b0dc415e4129873e04a21a8c1e10cee204215ec2bd008a0d44335861b0d2a17ec4a486510f121bca387c70f07751e2637a84dd04a220dc31a457783ae09441434351869e01141a8865b0c160db4349868b0d2e064415b8577107a0ff228bc45d03f607e411b80a5016a05942b34351857a0d3c02283510c0e185c2f082670722050c1b6899f0c310d4615e804506da0d3c28b821f0cce179c334866107860d442a384bb0aee0adc336451786da0d3c28b878904ce14a629486688f131e2440186e10a261fda401c14307221de41e186ed11961bba3fbc143051a078437347898286199c49686688a2f0db42f385f90be2099c46f85fc857b0dc415e89490e22194215ec36d069e011428b860b0c0e099c15e4517808a145c3c2874f8e22190236bc4530f29145e28b836d0e22099c36b86e10d7a237c372473188a6188a36bc267132e114c32388df0ca51a06229867f8e2218f2294c6610cda256433745178e2224c4333419b81ae066a141c879040104ae0958282894f075c40e440b820e25da18fc2670f890af630886190d0218720e4c18502fa147a0e3c26704ca19620cdc31b0f1105a6059880281f7164428b40af935218da023c00b008d01160e381c902d21a540e386f5008a1d2c18f867f0de6220c2c184af0de610ac36082a101f61fdc375404582d21a5432881c7094e1bac360861b044a1bd40f086f308560adc02281510cfe114c37180af0c6a05cc39c825f041e061c0cd852907fd02be22e84210e0a1eac1cf83b1057a1b3c0d783e70815011612685fb047e092c33f8635008a05ec05744a7838e26820b4c1c708ae05a4242433d856e0d5c19e4169838e05a43a586d7094d0d461a8874e8daf071c0b4831f06561c4413282a101f620cc36b873107861e7c2c284b70a9e24740a1874f07b61b9c18386bc923b263c2bb48a98486090445f473184ca1bb437785f9110607840a182430e610c7e48e845d134200440fc816702ca0c7a0b4c169038e129e150898901f61a4a0b4c4a70e2a12142538169038e266c4194169838e129c4cd81688f6702cc1da8333062a22a414e416982d21b7e4c9865283e71bb40a886ee82d3089438a846502d207cc19582650f3e161c384886d115a225c19f85ff053b02cc4ce41f38786089422e87b3053a07cc1ab89ab0df21b7c2fe49ab92b216dc35886d9028217fa14ec45d05391ece126829d07e317f42ff89590be10a761da86ff07e211ba0b4c2250dda1bbc14e86bf02a210ac195856f08ba15b4384892304be05a2253c1c7134224ac22b81f31326114c37389590dc105460f0882a81f7036c253404588ba05ec3d987ab006e05a40338151008a03ea4d4c6330c5a256431c4383811e07da18fc44d04760e0c18f49a7844a092c0b9877d129d)) (q (ReplayFast.packedGroup 6 0x84410781fb03f202140b180290ae1011600885d9008a0d742e742199032176a103c2a9041501160fa8011035217140fc80110bb206040be85c3016216fc0a18251008a173a0fac1a9002207ec2e241e784be09942e4845d128611ac23682f106fe12fc39941a983521e12012c03b004907161af832707ba03c4037888b057e0c3c02184a50a5d06fe22e846c830711dc0c18478835306a43c941af807603c20d4c4530dce114c37180110baa07bc49981a90bee06bc19582650af21b920d7c5f70dc617540a4845d037e097c11c80fd035e06cc30b824d012e07a428584d502220e1417d41af849a025c0a481ef126606ba0dfc14903de24cc30b86c90b561b940dcc803063d06be31887b50c2d06a60d481af04be09940b4832a835f004422985d503de24cc37181af10ce22ba0d7c4530c2e114c00885d50dc607d423986bc82ab14442a785090e8e0b8c0aa83d68353004422985d503de24cc318824b0dc6192c28684df0baa185c0b983d90d79066e21586e482d311740b4817b103608e40838234832f08cc0f34189871a0c141ee4183878a10a20b4c3b7084a11ba0aec45d02f61c140c183b707460c442b8415582aa0e5c2a1849108f211dc1e28433096105561e08478829702d40a0c185040104c61f3815c82330c5433e410b87e217e2059c12d079901d61e280748143052c146807107b901160ed87e70ea60a2a019c2f905ee11ea00ec14304a20a22008c0110d2a186c022866b043e099c37988cb0de9004600e8011057a00cc0508640814f161425b833c8143167c08c4033803a00cc4c1407f921e0a8404d8349026a241202ac68b12b21a62019c01d00662624349403380220074022865b057a0c4c03f826d0ce600cc05380b70142159a019c313121e0e7c1d8875900aa0c4c15880330acd01fe00e860b008a00443a581b900fe196a050c3e90e7d01fe34b88cb0d3100ce06b8033068d01561f5873e803b004402a8045003a0864302860704ce0af403f861907861e7c2c284b70c3a0cf4308407f86261a3c03f401d808a01543038267003a188400882bd014217840df85090e1a1d1c103879f08f2031c30c80a3877a1cd2050c055003a1c443d74055803a004415e804500aa087c0dc867101721c442f38143014219a41e1866d0cc20d5c15b871c81430c4c487833505a60bb4150884306f2026a02ac01d00220af402280550142042c13380b30146099c09881bf0e961792098c74b0cad02ce022810b04ce0c4c0598131094e06fc2f288e50bc504c6189868f0cae0466074845682171d2c31e40a381461422081c7c50dd9028602a80450cfe099c05087110c9e1e7c2c384ff0f8a194a050c045057a004400e80550cfe099c189868f00fe195c05080b382621422050c267094e188c050807b050d02860598313066a1a3c0b488e080ff03a43b54055803a011449e8267008a007402a893d00220af403f850902320c4c0e2407f912a1e5a02ac01d008a066c02a40798206112418a8317054608dc15781af001501560508011003a0af4022893d00aa04642844055821a253c22885bb0dba1bc403c83c3065609243c881bd04c60b5414388e30b0e06240cb814b09ea13fc28181f70962015413d822f046201fc26884e702020b2c0d440798216040c05985bd00f20ccc19a83b30742247c188814080f316f408180b308920c5418b82a3055e014400581af046e08ec03c841b02a9028600e80450142066e133893c8143004415e8313003a011449e80a103360cac0e28509115a083622886fc833702cc18983350d1e05a60cd810302830ac414f40a18142042e4a784510c7500760088045003a042c10c81688217011400e860700220af40858619028205a63a586048283181c13381410bc2144c44a414182d20c5422483b50dfe11bc177886f06ed042e13383130f461d2c2f08605112a02860e28508803b0044022801d0e9606e200ec10b00220af4022801d01420cac0e38141053a083415a87df0bca02e43c6820107a605fc29142b58c9e02e43c6820107a605fc2a2420d841a1bb442787df0b0e178c384886c853b0cac0b483150e2221442c3870910da188c44f829c841b06443e281bd0e1a0f0c28489a2828319a431e87df0e22179a050c74b0c9e18f413380a10a260832050c74b08ba05a41da831510a611ba00ec10b00220af4022814104ce007419580a10232142444a88ad0bfd02861958267023214244a788ad0f6618e200ec267003a046428488950141046613380a38e1a1d1c3e2879f0dd902862fc85ff078604642fe401d88ba099c19080e5021a05a437f83b5062a11bc20682ef01460ad40eb8173129e092c4d3857d0a12142c01781890e1a1d1c274827b0f3e06dc03f86a5003a028215ac86f0d55028e37f845d076a11bc1778169062a028c20e82de8283042c00882bd008a0ad40e382c10bce19b412686690cc619742cb81410cc10b360f0866e858305a41da831510890ad623283210582189415a85e705fa02cc0b4829d0b220c5421284a8856b0ad444a40a382d20a7408180a3062a0a8c212841d00150b064a782b58a121d1c3df410b802201143a581b900220af43d18045021618f4133820d0a1218ac329420d8bca050c03d828c8217004415e87a3062601140858267041a071428488950bf9071613381c4841b) (q (ReplayFast.packedGroup 6 0x1bc06382130ce100b61428321035200043ca844f0022177c036808106be052436e86b5009a151c2a980690e8e1c2424e828d03be075c0e981f903f618ec0148179011e15cc08987db00fa1e7c016404d850a0c840d480010f2a113c00885df00da02041af8149112201d41ee88370c76075c2f4871b0099025643d81f88103097c1338671041e061c10880c706be052436380410332075c43f406d8bbe08ac310401b806e07f40c2817d05b603743f2831b00360842016c02d08c501a60a4835f0a8e154c38687470e1212742f4806900d901be1af85090a1a060c26280688093075c09582410a12142c286870d0a0213a426287b7024a01a4024848880db077c0d84069813a06ba026c50d098a142c29985090e8e05241af807100d1012e10e8654808b02ec2b94001808a0714000804b00da0134115861a80db097c13382650cd600be195845d128600bc11b404d8c36026409e811d051a143426287d70d81012e00081c5007707ec0fc817d118100964b8828c803b0e4404c826502920d7c01287e2803702340e58950800301140e2801100020884115860703f607e4014801b021a0314003c00703f5006e11581f903f6178405481c8800301140a4835f038a006c000825f04ce0994195894301fa007404c839104a206d408881db03ae135c26a84c50a6a1524078804d064d00be0fd80870141007622e8237128607ec04380a111a205940fc400182920d7c000809907220074012c06d038100060a4835f005e0cac12082890a12143428885010e8e13142a782710f3e2244000820303f6023c0758081046100060a4835f04820a24288854f11221434262888f0a121d1c23b82710066140438680010cde1edc1dd822f0462070c0d380250192040426884d3096201b4038860d105900960a482410512142428080010cde08bc38683bb02c21d1c118835f0a22153c448850d098a223c138809d012a040426781970c1a1232000c14906be090414485110a9e224428684c5111e14243a3847704e200cc280826f0312009400080710326181a000c42909620004097402586be052412082890a22153c0c481db0a1a1314447850b09d20274192802507ba012c21d81b6805f0d7c0fd808f037200bc30f807106be05240eb828d0a1214343868747098a00cc078803b028d00be0fd81b908ba05241af81db051a143c259802f004a0e14237840d0f7100be0a4835f011e143426280eb019a14442a78189112214243a3802f041623ac03741b983f6023c1af81b90cde187c038808f08ba06cc0a4835f0c3e075c146850d038213141c280eb08de031c0ea41b983f6023c22e81b302920d7c0ed828d0a1a131407580c703720094038838508de075430341b982920d7c047850d098a03ac44785090e8e070422e838508de031c019814903aa181c0dc866c83ab11740fc8213006e00a40b182a50832107c0848012838314442a7814906be044c0f141b1806622d20cbc14903ae0a3428684df032e00f40d14197829202740eb828d0a121c343a38033028f1ac445a401b838a004400d825f04ce0994195845d128608dc0a3810d03f6021c05080c50e1618920a3c45d046e250c0fd80870142189441088d0814307e401b802902ca0a92038c149028e077c035c4c504ed006e0088045038a06a4035801a80df17b405480bb053101ae1c888be80871784301817b015202ec28f401b82920d7c00d871b00da01ac02180a080db143428884c50a9e19dc078402583ca0c343f7828c8037006c1958149004a22a4457402586be1de41e285110a9e1c6c0f1401b82920d7c037871b0226009400d807100da183a021c8dd01e100962c681e10b6d006e037871b032e05241af8233004a151c2a985490e1a1d1c24e8533006603c4193829b003500960a4835f11120f74012861f03aa182421e85870afe127429980f103620c9a012c23302920d7c0e981e100860b2444582e105ce14c429b802503071c3445a404386be060c07884c709321f0c37c401b80361de423b83c1038207d424982a9094622d4021419780de07ec0fc80290e3605241af825d0a8e154c2a487470e1212742998033115e03c4193829b00361de423b83c10492070421c8207032d09760fd81f900521c6c0a4835f1112078c45782490302180a124c22d08ca074c258850504ba043446941e386be0f7444885090a1614343a38533098a01a2017c02d005600bc0f14233859a181a037c14906be0a34284850b0a1a14443a38533098a153c03a83dd046601bc38d80f084670d7c1ee88910e3601a20fac033041607d2034c35f111e00cc078832711160a6c03441f58cde22d430f41b584a20a3c38c8110834b11b422e862683071254297819700820c3a034c2bf030607d2024c1b7036a012403481a7034a22cc07841f5861e14b42958515118a126a0e2c1a903ea1812089c3c50ef1013600d81c4803f026411584c3098a1354299850d02260c9c1478289118e138400f82e903ae01320fac045045606a43288149002208cc2f2839103e908ce02281a90ca208cc1c2823504be0994195845d071e08e40838852846b19541638646846706a4022822b0ca2052400881f58caa01ec323898b09c61822022c011008a1772058c45d0655011600881a90b8a17641198045072216fc0fa88eb016108ce12f82670b8e) (ReplayFast.packedGroup 6 0x8f20aec0d502ba0a14008809d0f25057603880010c99050e1b9801081ab01c42e085c5128e177c11280010baa06dc2ec85dd03c2057406a83b50b7e050c147850f0966173c2b7842b0bb503560ae85dd036e176406a85da82bb08fc125824d0b92170c0ae85be81ab08940f0842b02a2172422e87f30ada1c24491828f04be050c2df886f0d3e03520dbc22500021754058847d074e17742ed81510b92117423483ed083e1064394873282271c941e583df10360d9206ac81f0e6500b601683b307420352038c1130e96000403886170dca199c40c86e6822701c408985c080e300dc00081b700e203a430b41b780e217020b3c9590bad01c6038828502ce069e04e801082cf00040d38071006e1ba4074c0e90e2901c600081a70baa177c2ed85dd036a176401b81e1037206dc18987a10b7e050c03885c903f207ec39f845d02ce1e9a0dcc367036f175c4ac85ce836b0dbc0f841a7836a0a1400881b5034e000401b87d301d21b920dac5db034f069c00081fb01721b9c0d781b1906e18c20d7c1d70349069e2ee81e1034a20dc2e141a58856105422087270ac2097c4ae40db8de2036c2ef41998456089c302402f84be0994017408784be099c0e3894308ba07e40fd82370052021c3404197811e102a0abc36302ad060e112818282cb089c0b2419386b224220a9c22102a5046e3c0811a831309b40de418384961ed20bcc1d70e71059612687a882c308944924159919e181a09dc3e9037504a61d38128824f117414b406f893614ac21580750882110c17282b2808706040214069848a0542026c619103219a2023c44f0c7500060348001009a01bc190826108fa049c195861f028e011c30e412788ba22ec23582f1073610641bb40479056076c02386028223195426e8652820b18e40a8863680d3114c034800100de11f402681250c8e195403d86530222041409d812711421dfa088c47d10560cb4088832a824b11f41908147024a1b0c36281e110560cac22e8772828f11f4023811b065616cc12083af0e3e21bc238845b028b107c355411b88ba041c08d412588fa051c1958125028a0ebc38f886f08e2116c20f88a70026002c00a81e1105614fa023c4210302049c3bf83f507ee116422d8046828f1174083846b08da0bc420c839b114e0cb42fa41458bfe05442fe412f8026002c357412b8e0e191a093c3ab084a11c2092c8d90f9a21aa082c107130a0412058c23f016211f4126824b07c101a6000806f00d20274089411b88d611b41788419073617d412886aa8227177410c85c6820b188c116845d10fa0694178841d020904462f28107875e06fa082c39b0ed901a6000806f08fa1f4c0f3806882030bd417c82f7106102a60c3855d07fd014e2fe80530c6d007e1b0801e808b1804054804481fb131426f884c803f04f41ca801f11b1010e02181fe80a305ec090811b00a204142ac40e78082068206ec14509c200f428684c509be2194073405382f61b6c46481ff02fe14fc08280dd1296046c029804f07c6118406a40dd873a0eb406ac31108be004a037c06f089e1884066c6fd0df6206433840a583f207ec35988eb014901be400806f12c502560fc81fb02fa2322037c09500dd02960148016812b029402681e1089e21d436383610082215442b86f10012180404a87e5050623ac02240a58dae02940fd40c983c220a205dc1630a4502963cd80b5014a23ac050c44f0ae501c613282430ea10136026822b0c3e01341158001050a088430380a103e211f43fd878f069e184430e82b700e2097c05d8213018e0d0439586a28177097c0c388fa8143023402640718422083c063818700e10236115880080df113c37e404d809a01bc000837303e2113c310821f0ce101be2dc85c6809b01bc026808c813b11f43e9408d8002113c040c37303e21bea026c00100de0dcc0f8804d089e1bf4363842b00020dcc0f887eb0b0612bc03a86f111461f1a03ec17d030a005a03bc35302b101be026844f0bbe01a62ed85dd000211f43fd85d703e2173c15b834f00d2084c06383410a7a12bc03a406988560adc0c38740809b113c026806f00d101d615b812680e310ac00e406f80020dcc0f8806d8cae08943104069850a249c2e2404d84ce097c227804d038e171c3a68670809b113c132825f000207e4026821106e6083c0f880d502c62432026c5c90bbe07ec22e8943005208dc04381650ae100761a982b7068220f41ff4001803a0a1419081a90ca20c8c1428321003a0004497402d820a01dc4a5808d00a6112418e8310803b0a1419081a9003a181400e8285064206a422786570022171411a80250b8a1814132863f08ba097c0a4823901fa01340eb865500d217940838853071e0e140164069829202641c881b4809b097c132863f0c4605a42f28655013211cc323404b910e13f2022c0450c010076191801c8093153c444402d8c8e20742158652804b012c2e2401d850a0c84000844f0c420a140088321000206a43ca844f00da177c012832b003a18040168387071a0124026863a80930cac040835f02921b7435a85bb0a4e075c024850d0ce2131426f840300821b1a026c1f910ee07ea012c285064200040d48795089e00442ef806d01020d7c0a486dd0d6a00b41c88601012a1acc0fc81fb0052023c2b9807102f618ec0eb85e9004a))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c14080670ed102360188367069e03944238051007617942f085f9017608ac06a405184aa014414485090a1614342888717098a137c2a7888f015a023430d40ad8e8e11dc23c8255072623fc3cf846707ba1bb435f8401086a2092046c6c10ca2010441b894d08050146142822b0f1e18440b5861a80630d3c1b3804900a2043401d814907ca164c32186470c0a193c329804107860adc2ad81c7038a10c4181803080d30f940cc405184be0d9c1a780e500a617942f080bb117e075c028405384be0954029806907260234308861912aa1872046c84704d209ac12f804900a2077c0eb808d0b26190c323864f0ca60f0c15b88f50ab6071c181890a811b084441b8707018e18dc319804101de0f0c15b807592a61302028c051018e0842034c6510c36084441b80c70c6a075c0284053850a08ac3c782110c22186c30e83c3056e031c24b87e080a308ac4238807008204aa021c4510085013618983cb03d60d92021c01f00da010c195804d00a61814028865280a701ec12280530c3e187413287eb1056161c0ed87090c0621ac0c087210bc1014e03d824504ca0dbc15080510cda1be40f087bb0a121c343db87f9018e1d5c376405180f6091403482a100f619bc3628191113606240dc81f2809b010c195824500da01340cc86050caa0544329404d8656099400f8285009a187430f808d08561fac0c087630b06030405684af0a3e0fa44518132809b0cac122801f00da08ac02688370209013611582a1048a09940eb886d0386142428686c50e8e131426f804108f221341de835b013607ca021c01f00da0144026825304aa010c12781ab0c79010e1b781930232014c021836f1032226c0e6831302fd01360268605022218f2026c07b009a187c30e86070856099c23b85870e121eec14481db027a010e0218602809b01ec1b7804d0d8a1be4337819104ce1914377831302fe18ac09e8760809b01ec0f0804d00ea1b0c31b866d008206043b187bb018202b4286853f09be06b41f485d280eb2064064862504be1d8c06080ad0ad2208409d845f08c2210a026c1e100f6105402686c30daa1ab433682670f761424286850f0e1a137c2598175088a0c2c45a404d882a0784150881908561cdc3308441077a158404d871300ea013203dc28504420562028c01f06de01ec1298255117e16543b481af0bca1eac1d4814d02f610fc028407b80da06940d8860500f6044a0d7c45f08c206f41d2876c8227191c1b78655008223e41508653019206bc12f88f70c4608440c380c70226068432784db06b625ba0d8c06d034a20dc04681b1030e084c10780c704be070c36281b70c72010409e857703ae1fb4286816d098a24040fe41c38542078406482870d86142428680410e8e03f423c861503730ef404d408d811a187a0d8c83700da06c402086c30d8a06bc31641b1906e06c40db8639027a075c473828e836307840d084df0a1a07a40dc41a58456066430f8837011b187430181db034900ee01d8650803f01b43c9801f011a113c30b844f0c9a070c12981b083871b9c06486e4803f097c133801f0002199a00fc08d0f62070c12a813d003e05b400086bd0c9a1b9c020821103fa07a4063808f0845070e0db80010c9a06e645f81af012906de32a80a5814a17fa00fc1b70dce1b6436285b7003d06de00081e103d21af42478786811b08ac0468616824309340f14079836e0cca033c17b07860d8c15b81c2809f0ea42de807902f609fc13e81b9029a019c18b804f0ae602f40904049910a1b442c28149009100c6184842e805700c401582c483a709a411380cf0e7501e603c81d283cb223c420834283c7089c09e80970efa0a220eac25103f20f4c27b863a80d701ac07741d382f606e205fc1e10b161fa42f440718456179c2f885fb008201c2016c2850c6617e40bd8721017e00b448a41198b4e18b42f8817b0e42046448141cd8c6617e40bd872112060c5c48a41c7877e0e2429d41c587b614e416241c392a620e426086b6817709540fd81f907ca0f4c3b280c1017506e61d4875f036f0cc44b380ab053d067e30d86190c0e0f0c110898083270f942f3417f8caa240c2ff415d8d4a197403886a882b70844109825f030e0a24247819e82330c5c0bf82a281ab0f0c140408186c60d6c375407184ce03440c9406d82ba01c406a806d03720a140088451010101b606a815d050a004403680b788fa1c52054c0a90c0e187c13388fd0a120a240ad81390c061084381845908b60baa054c0a90cde1b14377826703221e9415b848a815310ac0f0881902a20cac3c0845d122e1c0c206841f08321104421856d023213d41c1406d80e203540ae81b9050a050c0e1806d0c4202a433888190df902a62de828500220a8436386fd122210ac0f086f112f20adc19580a90c7602dc1cc83a5123e06dc45840a982e605e412f80a9041d070e03880d502ba11440dc41b783d6106c18b88f1065102de39181bd016e070418081cd081206dc10840b78e4606f40e0844b016e106c4c840b7862a0ab419c80b7054604ec00a41c186620fbc22641bd8892117c23081bb855a0cc20dcc653050a00440dc809d0cad06e630286550c86164c21581e1103218f415086471222193c15b88ef07f210ac38985570ac21604220844310e6103c209830b079106de225844900f2) (ReplayFast.packedGroup 6 0xd9c034401980da006c00182cf0456006402780010dce1b8c0f083070292066c15d40038032006c036801f0656000c4198001036a185a001c02100460124115802d0006191c35f86c110b222b2016c6550dde1bd411f8050800708ac01f823f115a000c0a885090e8e1e7c37940238042007c11581b500450096224845908b606ea011c001050a193402686d310d10086011822b004a00b401080330d7d00b637786f50ffe0f942ff40218046009402483e500410096024802d009d008e1158125036a01340a38868803f007c41980010c2e11743de401f803e00ec01280230d7e1b041e186c5029208ac18f86c28047009402480230caa1bbc37a8149078600bc0b9863912760f42017c6d90b6e1ac41908465005e18e41e8812105fd00be0a4822b049605842aa81e306120552011c025009208ac22e803f004604e40a48847076a1a7c1e8886f0c6a1b3c0cb89a6804707840208049045611743f6828d02da05cc28684c501e2025c017842107a20ca40f582d680070784020822b0d4a16bc3758149060e02fc2a684730fda0aec011809302e210ac001402588ba11f4083870302361e0401286470be201bc3164025881a119401286550bfe0cfc037c17303c5009611581e1050e143428784df09660f64220842b01a6194a00fc45d01ca01bc01286bf009e1b14360801f03c2054c330402580de012411580e5005a007c0568529004a1bbc44d86f880df08ac23e87bd024a11b4178846b073601ae20c84a080a315ec427403383c206d43608679109d0086020822b108e01bc3f6828d00d6142428685110e8e131426f854f006603c420181a10042057402887bf031a034418580730dd617e408783dc80df078408e86ef0ffe17fa028c61f0dde19bc2ff804106b6034409e88090f6d00b602680010c2e1b84371822b0059013e00086bc809b00043734043812e13c201fc64f0ca200b61e1814906a100960248833015a20640a489a506a1007e0fc81fb006e212c0b187a6803301b400d82650656039400c802d0076007c1678052803f0d9c22e82a100a20e9c026401980da006c132832b04ce00b401d80430032181c3308669003e19ac1e181570cdd007e036801b04ca0cac016801904ce00ec021801f08fa0dbc05880a90cd9006612f802d0076010c00f845d01ca00940278847009220cc00c86c50dde1be42ff86f500820f0c15b809700ea03c200cc833108e0124134825f03c200fc35c869d0d7e17c4126809702ca07a400c80dd02e2143406784c501d500fe0f080490082223401f810b012e11ca01fc1e1108e1bac35485fb0de6093404b8165085600fc00c817103a5013e23e836f074e1c0c20f841907da03ec39484bc8087117402186df0ca1010e23e836f074e1c0c4298315038100ee00082850c2e19340d4847d020e1e042fb8631027a025c0c1402f815e18d2016c02f010d00960b4845d076a250c2378237011612fc2568216803f0394142822700f600bc012865108fa23e400089328037007c016806d01ca188401d80430656013c13286c7008208ac37b836302920a142d8828911e6142428680c70e8e131407c808f0036195c0d4847906ce028a021c0e50086013e00080530dd1010e00086e906ce014201dc01f005a1bdc018c6fb0de21b1c4ac86fc805b007c31080cd003e0004374836f00da1bf4018832b005a0a8418983cb00760e94458891f03d500ee0de804c805b1b1c01686f0806308ac2d881510df500b61ad80010dd20dbc37e804104560f3c016865700621bec0f08285085623f40bc85090c760a1c027825880630d6c37e81e1008208ac2dd86b50dba09ac13486fb085600fc42d803107b2057c0bb88c3019e024c4b784c101d900c626d84df0e261594037402d83c208ac1f280fd0c0214340ea81e8803f010c00f806d01ca00c4016832b0076014c03d8245011900ee01d80698542019e189896c80770124038402d81ca00ec01680538542241a016c03b08a2012407280530e5a02b403d802d0f3e161c27f87f90a5100b602480e500a61cb4056807b0059014e0248068807700ec028c3130d1e0a8403f87570136037c042837908c21d144b3844d07d20a7a01dc83308a200ea024c08100a61b0201dc03b0292014c0248051018203241e1879f0c8e029c329405381020d6435f404984d209ac01d81490456012402980c10786079406486430c8e194c020806681930f9408540c18c9e0f942fc4053821a014a01dc6c10ca200ec04083e5027a014c02840318086007c036834f06ce00c4195824500e201ec046c08d033d02ee2288622811b091413280ad115e0a0428483c30e1a040c334407180e2184430d861902920f0c42785850a9e204430f407184560914132845100e2052445782810a1a0f0c26286bf0c9e03e4020808f11e607f4063816d02b501c61158245132a1bca018c45106ce00c41a780e5011a1cb4018808d06ce01ec05680bb07861e7c140858704a6095427f80710ff218f44be862481770d9c01880ad011a01ec072802d8cd2193c05d825304aa00b205dc6ed0fea22ba056c6c10dd619ac44d86f2811b0d3c1b380698092099c13582690c0e198432e85970cd219ac02081490cda019e1e182b7038e07142ad83030612242a018c45106ce00c4046810d00d20f9401d86470c0a193c32981490082)) (q (ReplayFast.packedGroup 6 0x192417b82f505e60dc405c880f0c5e23d2028c6b90002192402e805106c6033a028c36706261ae4000864900ba0bd41798051017202a419a8385054e201445e40518ba2184c35c80410d720bd417980510589033e3a585d08193021c22b406780ce033c064807901a7022422b40d1816211c2067c61301920bd436c80030d1a11fc3ec85d10d72162c28c874700220bdc43940c98db20324366801112b21ae2064c6cd00061a3403c80c90ba203360508456819303241a786b900bf017c30940c98d1a01e422b40c1814e11b2021c229008502fe11484ca816f0f3c1dc40b5879e0dd2059c3cf0799007e1cd801e81630eac00f40ad875e007a053c3a7003d02861b9801e8117120c00f408986d6007a043c36f003d01fe23e801e80f3120400f405185ee0be40284057889e1b22028c9690a31000622886dd00ae1ae400085d106c60d6c00f82cf0d99000602886b900ae1b7405b86c906a61b343fe800080a31ae402b86dd003e01441ae83570d921dac366406780061a3202bc05708a61b22000c0010d19017e17b82f505e6010440682c480af015c02ec01f000624d4346405780ae01742a3405780ae1b7202ec7471109015e44483cf00a2015c2f9813f0e2a1742028c47f00a1015e17b82f307aa0e143ae802502020d9c36640518006007c34c808b003e06a40438052805b0d6c476401f805a007c328403d82de068401e8492805b11440164039882a0764438401f805a007c45b402f844613b200fc01f0dd6004436082b7106e18d4016861b0dea076420a8074803f0a8400f402d805a000c34a402d80a21bdc23f8457005a19440fc805f0dee0dd401c805700ba00a40628085011211fc017837901660f3409b829480bf01740168651065e07ea02ec02d0ca2168c37b4057805a194437b847f03f2168437b847f076e0e8c4b286ce80a300b4328878311d615d40a0802d0716194201cc02d03f61942016c9490dee000c34a893700ae04a401686350e2a176430d80510d82017422d86cf083e257c01c85fa80bb01040b9875d0bf61bd404b81d910c6003a028c2290e2a1762016c051086e1f442368575084a00b202bc6c108b225cc31a875d0bf61c542ec8039812e186c1148173001e010427984990346076437a40378c821ff4328401f86ce0c4c033801f0e960382002c00500f100d600282d8802f0014168400f84ae25ea006c3b50eba22ac2384005801e00340028507001e00340028017006e0014007800d006a151403f80b10ae900d601c803506ce1d5a01bc005001e003402f805d00ae1ddc01b80030ace11fc0504037801e001400680370ae2141c00887d90a8a003c002800d00fe20bc2ba403780ae017c02e8777000a003c0068999000a003c006851f0a0e010400880370322005c02b805f0006159c11188370a3a07b40ec81a109b61c34149825f040901fe0078005001a01fc1b583730a8a141c2b880ad0a3d01fe0078005001a029c03f40b192b20042056c037113616d2053c48308ad025602087c2806f00dc2cc407f8006159a034c069079101962ee861f0dde163c3374011812a194c49480110de602c40da86e48023004405380ac803f0c4c03f4011812a194c49480950ca6007c2ed83cf00221c54474401f80ca007c2fe813f012a194c04b83850df21b0c3ea8553093a248430e401f803e1bec0328095076a24aa053c0b10dca0f3c04a8653014e1c52058c09508a6194a053c929002311fc0084065803e1bec053847f00ca11b2056c5db0df2025410e401f812a007a054c31306d20cca021c3630082010a04ac095014d028e20a85ee80cb11c420f8064812b1be4054809501621b9404c80a30cda02b4379813f03f205b40c086370c3a076411186c30fae1f743c340ad879e025405480e5015a097c051866d0dca026430e822311ae02fc36180d1008203b4260870d1235019622d84590d9500660fd81f904f2045400c8064815b02b4054c5db0f0602a2056c0b10dca02d409c80a30cda02fc06086f311ae02b406882930d86073c30e822300820c8c3ad40c1812a02c437286f9014619b4361861d0446121a05fc35506be235a05ac0b10dca02d414a40a98f1223ac05440a3814e028c05881f903f600a422b80f3012a04340628085101502d623f8962814711fc37d80a3016307e40fd802907a623ac29f40ad8906000434b40a9840202d429f40a780061a5a051c44f0dc9027609f804281270c6c06b8348804f009c07b408f88fe1c52043c68b0d32021c046c9870d2501d6215859b0881014e03a83a708fa00940294075811a1a2c00886950d321a5c150895900e9023634a868b0d321a5c150895900ce1a4a045c3cf090a1a5c0d4876b0d262564345408786d60d9c0d44081919e182a03ac9070d2501c60d380710d3501ce008844f013a1a6a038c59f089e03a4348406f912617da036c39f0e9101a621383f880b711f40d4401b8036212a029c46d08d60bc41cf84190eb10146238846d08b6016a027c45508e101361b387448093197c235403f800611fc314403b87461db2019c519058500be150834c8037006c0ca402d88b6004a00cc45f0031008e0b1884a80430d6439e401f88a2194a00dc84b00c2072c42482108033101c11d4003803601b407280030032000400f86168033000c00d801900da039400fc2cf00a6) (ReplayFast.packedGroup 6 0xc2f5810b0071026600185ea8027049c05f801280c710ac031404b80961882021c173027e095c0214077807e0012039c68b08fe1b1a025c6710bbe1bc444d86c680670d6c01940198dfa000c49f80a5021a0c8403b861f00fa00442ee809906be04fc00c868311aa1b1433780410446012c0174019800e11ac055803700e606cc00c40bf8366042201fc837007d02f60d9889c8123250437e408381fe02440418541068100de01b803e817719cc0df8965002902e620684210882076401f4023804611fc05c4023800e02ac4b282f108d61ccc1f6837a8037008c00d40b98006172a058c07f0156259400f80b10e6502a60c0803e8147062c0ce409d88561c4c3a3847508560c1c18683c3078a027203ec78311d601f4264820080ef000c34c406988a6001202cc4530dd100ee2288004806f001c3bf402d882a1d54051401d80e2172a002c6550022000c320800501160074064864c803b181402c80370c9e191c01d85c5056e190c2c9889b003a18f401687f111f500de0018005006d01663238003000a21cc2c284b700ee0162016c0c7030e084a00ec041056e0d8421588b90682007428c853d031e00b416184af05c20c2c0344059806e193a01dc0030c82001401cc08b0199001600285c50022264c1b682a10126000c32080390c9a026c1898027056202cc2ac83810d7500e62278003000a17143ba87d900710016002864d089e01642f280030cae1dd44b2800701560bc401d4059800a193410e8647090e1812002c00500730b7400840058c8e0d8c072830706ce0c4c00882a10856026c3ab83bd026a1dec0598385070202a435d8004804f01640a78135004d00062158191082a076401c844104e609d42b0856d0e1a13941048000816f022c06440af878211d2035c0af08ca24e400380ab0d3e11ac1d1806a815f02bc1da847f015502be1da80ab08aa014a055c00708d9012603c80c0808f04d4059403f807e18ec023863100920f9405d4049808e18c431c803f0c76012405585e3072604fc31687d50a8e1d1c0088639009226a415081b910e5011e023803f8c06119401f80af0bc60124055845700220d3c31c862d060e010402b8623045202fc26384ab11da18cc3b584870c6102be003846b08da0e8c05c4057800e1dca024c0af0c76015c14280b7009202bc003863a816f02dc043863107e607e439840b988320512057c0af016f021402b40af810e02da055c0af007e02ac05bc44f0c6102be05b85c30fb202ba05bc0cd0b8502ae2e187150b8600fc228874b0c4500fe01f863a80670adc02d80328153259c06183328027107c20c8012810b022c22b4073837e21f41be88a680bf18f402ec97f0bcd016e2158713117223f410a83fe809b23ac026402991d600a42ea804d8f06052c2a840298dce004430b80290cce064441b863103b2088c0fc816d0f8100a6373845700221af401487d900bd00a601488d4807b0adc03a402983f623ac4494025816211a200bc0030d21005600f80b10099003604b80a8800f000c0148025001a116c22c8449007a06140be8181000e182c1bb847f03f6115c1508014800f00440558003004a00f40be801700e6172c34c8181113a06142b3845d065605b402d80070cb5005e012803d02fa06040c28029001a116c22c844908fe07ec008845708e20a8400a8013114a1aac28381d9002e02dc05080c4802f10ac05681170cea0a544b08560802b005c02e8783010a02d41a680b3026e005409682908157009401e817d030a117419580030052003422d845908ca128449c855112be1e0c00885d511aa1b9c333806d8446233201ec003001a00f4326869100da004201ec0030f16114c01487d108fe2284302865512be02c432385e50022264c3ec85c5043a121a000c0010079029e0008524813b000415c406180021d9a02ec07901a1016e136819104461a9a014c3f3004b00942298028809f11fc02d40298006003422d8459088e119425089390ee10096001845b08b2111c23281f90eea214c3b7876c802b01842d6400d88b6116422382ad002a0fdc20f80030eb200340fc8852802b00541d8802507e6013a00ac45908b60ab401483f3002600540018567001a1db423f847103f60cbc22b402988b61164224802900160ec419b404d80061d62006c09d08b2116c1568011014e0174006861f06ee25641d8804d0c31027622c845b055a117422381ef013a02ac1fb816d065611fc00880a70d8a091c38a85cf12b610ac04b81f709de1d1c3b588db0d7d02ae22c845b083e04ba04ec45908b60ab422482d7066e11fc2f880bd0156141c2908470801b08a4053847f08ba0cac22c845b055a111c02080b9013a0b5c026810b001a256408f8470813b0d8c0208229048e02fc04e84c702da05cc25983f70c7210343d640a7814e021c01240b988ba0cac22c845b055a111c21087d107ee0b5c053816d048e0d8c04e406d80da116c22c845d088e128433d8617083e08a423f895f0d7a17dc02082470fa20bb405883f706c605b404e40a9845207640b984cd001d01b602e85d508fe019e3ec86e70d7a115c02fc6e112b2028202ec45b08b20ab423f87150bba01b42e78025009a059c0434057800618a2028c42d03a2110a000c0670dba015c00085d100ba1ae402886cd06ae017a000c05d0d72014436683570002))) (q (q (ReplayFast.packedGroup 5 0x1843e481231021018e22986e680b7001c236846b00d2229a007c4f5001d015637486bd00c61752012c007083e009201cc079000e00e4236405380f200da027c007012a11ba021c6c50c3e010c32a404782e61622020c41501c500ce40b801d803a0d1200bc0810051005605885de8007000c019869b12ae182c00882a10d161a6401f804f00661a6c20a8041002a005c03a8737056e0ef439286928083004400a8017010e0d9c02a86928067005400b869900a60d9c043808d0d1500760238348802b1e2c00a8010803707ec00d81f8802b0274305807b0d1601c40448693056e0074020803f009e1a6421583610d0e16741e3803300b60a9c15482ab09b61584220840d082a104434d800700fe11a405d8015007204c4041816d0146029a038c07b00e20c8441d80b4813b182c03d869908561a2c22b881300fe156c41d869280f71a2c00e803f009e1a6432d807b032212d40734097821a031201cc0ad007102561da80388003088c00040838196020a049c2230129003e114800e803f007c0494081800624e203dc07b0101024e03c87ca80d7025c04f806a801f025c007404583f623ac022408f87ca00e2034c3a30071013e0eb80bd0d310136026804f0c4211fc02b404f8f620f4c47581c90e86147a026c0030c15009e026802706da0284027807d00d20044227806680d3009c0a1804f0f0611fc050807d06da0d3c008800711d602ac215846b010a0e1405c85610ad612ec2a787cf013a0f541e1814b0a89013e034804c804f013422780270b52013a042c61112b21862027c027009a0c8400180710c82013c22b402780061a6c04286fd00061a6c00882a10d8e03944ac86f1004e188406380db0ce2023c002821b0d41023e0c8842b011700fc0ec83fa80cf1b1c4ac86f0809b019c1b8804d018216a4047806706e20134060808b0dfa00444ac82a10de20c4c04d87570126036415880b307021aec2b9408f80ce0dc402680c1011e1b1a060c0030181019e02680031272019c00840c180a61a6a045c08b0e2901360608451009a0012060c74b00750296125825700d701ac01c409983b2105440a4063882a096c071405f8116034a01cc0390c02017c22b85ff00c6004421585e1006e17c408581d90cea0db42b685bf09ca015c002821d10c1018e02f8063019217da031c0390c02017c02b806880bf00e4300847f013100e600880a5018217fc2f08451000a00fc20a81d90856110406985610bf200e42df806300be17c44c6835b00b50306052808b013102962ff8451000a00fc20a85e103b21cdc1de83c30bf20a84227809b0bed009e1a4834b0632009c05940398676) (ReplayFast.packedGroup 4 0x7e400240018022001434e85a50002173a015c027001e004402f8064801f009c0068023006e0e4c0158307001e096c0164037802200340118005005610ac00780990ac21c4c380805c80570044006802308ca0a8433781910bba088c322809100a21bba011c04d0009003e01f8004801b1c1c0024001800200fa002c027000a003c0218037004600ac00780050076011c01c800d016e1e72023c005016e016201bc00f000a014c01b87928087114400a402b805600de00780b68047003c00280b70f31003e0028451001e008c2ef400f806e010c027800f000a011c229800d0c2d011e002879300220874002800708fe11ac236896505e2103403487ad0ada13940238376806f003c00280370f25013e00787990009010e007802b80c60012007c011000a0a841428321003a0184021800f12b2175c3528363043a00ac275845100ce01ac05281f702e60212007c011008610ac03082a1003a00142e786bf07861144033808503b21cdc46d840d0b0e003c027404380c21774038804308fe016a030c01105420074002803700c201c61068004806700441e184bb0679007604d831306ce0074019896a806f11fc01b406188a2019a028c31306ce00cc07083328057146c2a485630afe004421580af060e1eb4015844300a2105c20881dd0fd6)) (q (ReplayFast.packedGroup 3 0xbc430380f51086076400b8881003d002e008800f000200140f780230322006400a80770446076401580e709b61c34017832b005a001c01c8079004a012400f801303f625940058096805b004402f804a80570a143638073004a007c4b2812e803300440c8842b000a022c0088005050a1b1c03985cf000e19944b282f100da23ac097832b017e00d40c281f8801f003c03e8004801f004400080050542019402f801900a21b9a000c0270022008c015800f000a0004330803f00be10540ec803d0cd100060088023005610ac0078005000200b40b680a9082a076422085610ada1c4c272855f01260adc02f85d6805b) (q (ReplayFast.packedGroup 2 0x11fc2ef8031003a005c004800b808a0012003c0110542003c00e800d000e059c2ee400780160e4c002803f04b604fc02080070ddd003e0058465000a00fc048844f00a9002e002808f03f623ac227806e800f008401985468003009c008800f08560004002800b00ba19842e38671007e11fc003846d12ca) (ReplayFast.packedGroup 1 0x6009c00080050036017c0138005000e003402b85df0062002c3b580090051003600380050542))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h58 h60 h63 h64 h89 h92 h94 h114 h116 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u114 Z2675 114) 116) 124)
  have u120 := (R u124 (R u116 (R u114 Z2684 114) 116) 124)
  have u100 := (R u124 (R u116 (R u114 Z2687 114) 116) 124)
  have u84 := (R u124 (R u116 (R u114 Z2688 114) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u37 Z2703 37),Z3978⟩,⟨(R u1 Z398 1),(R Z1603 u127 127),Z3306,(R Z4060 u115 115)⟩,⟨(R Z621 u5 5),(R u101 (R u71 Z2000 71) 101),Z3589,(R Z621 u5 5)⟩,⟨(R u114 Z908 114),(R u101 Z2316 101),Z3883,(R u114 Z908 114)⟩⟩,⟨⟨(R u1 Z43 1),Z1400,(R u114 Z2797 114),(R Z3997 u84 84)⟩,⟨Z462,(R u101 (R u65 Z1698 65) 101),Z3351,Z4084⟩,⟨(R Z704 u94 94),Z2117,Z3661,(R Z704 u94 94)⟩,⟨(R Z995 u52 52),Z2362,Z3913,(R Z995 u52 52)⟩⟩,⟨⟨Z161,Z1502,(R (R Z2881 u52 52) u64 64),Z4019⟩,⟨Z486,(R Z1839 u52 52),Z3432,(R Z4107 u100 100)⟩,⟨Z773,(R (R Z2194 u41 41) u59 59),Z3724,Z773⟩,⟨(R u7 Z1139 7),(R u63 Z2385 63),(R Z3940 u84 84),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1554,(R u121 Z3150 121),(R Z4038 u100 100)⟩,⟨Z540,(R u37 Z1906 37),Z3512,Z4132⟩,⟨(R u1 Z823 1),Z2238,Z3826,(R u1 Z823 1)⟩,⟨Z1200,Z2485,(R Z3960 u84 84),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1365 u25 25) u59 59),(R u101 Z2742 101),(R Z3983 u84 84)⟩,⟨(R u65 Z422 65),(R Z1629 u64 64),Z3318,Z4066⟩,⟨Z644,Z2029,Z3614,Z644⟩,⟨Z919,Z2332,Z3896,Z919⟩⟩,⟨⟨(R u65 Z69 65),Z1408,(R u63 Z2808 63),Z4002⟩,⟨Z472,Z1723,Z3373,Z4089⟩,⟨(R u71 Z736 71),Z2148,Z3670,(R u71 Z736 71)⟩,⟨(R Z1046 u5 5),Z2368,Z3920,(R Z1046 u5 5)⟩⟩,⟨⟨Z259,Z1507,(R u121 Z2940 121),Z4023⟩,⟨Z496,(R u37 Z1874 37),Z3437,Z4114⟩,⟨Z777,(R Z2220 u123 123),Z3759,Z777⟩,⟨(R u71 Z1169 71),(R u63 Z2401 63),Z3944,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z335 7),(R u63 Z1562 63),(R Z3205 u122 122),Z4042⟩,⟨Z568,(R u37 Z1912 37),Z3528,Z4138⟩,⟨(R u65 Z849 65),Z2253,Z3830,(R u65 Z849 65)⟩,⟨Z1210,(R u121 (R u114 Z2523 114) 121),Z3964,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2757,(R (R Z3987 u84 84) u100 100)⟩,⟨Z441,(R (R Z1653 u92 92) u94 94),Z3324,Z4070⟩,⟨Z675,Z2034,Z3618,Z675⟩,⟨Z926,Z2342,Z3902,Z926⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1470 u25 25) u61 61),(R u63 Z2817 63),Z4008⟩,⟨Z478,(R u114 Z1758 114),Z3386,(R Z4095 u120 120)⟩,⟨(R u71 Z745 71),(R Z2164 u122 122),Z3707,(R u71 Z745 71)⟩,⟨(R Z1072 u69 69),Z2372,Z3924,(R Z1072 u69 69)⟩⟩,⟨⟨Z290,Z1514,(R u58 (R u57 Z2953 57) 58),Z4027⟩,⟨Z503,(R u101 Z1890 101),Z3446,Z4118⟩,⟨Z795,Z2224,Z3763,Z795⟩,⟨Z1186,Z2444,Z3949,Z1186⟩⟩,⟨⟨(R u7 Z344 7),(R u63 Z1569 63),(R (R Z3210 u94 94) u122 122),Z4048⟩,⟨Z572,(R u101 Z1939 101),Z3564,Z4145⟩,⟨Z866,(R u124 Z2265 124),Z3861,Z866⟩,⟨Z1305,(R u116 (R u114 Z2579 114) 116),(R Z3968 u100 100),Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1395,(R u114 Z2784 114),(R Z3991 u84 84)⟩,⟨Z453,Z1659,Z3335,(R Z4075 u120 120)⟩,⟨(R Z699 u94 94),(R u121 Z2102 121),Z3652,(R Z699 u94 94)⟩,⟨Z991,Z2356,Z3906,Z991⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1496 u89 89) u94 94),(R (R (R Z2857 u115 115) u120 120) u127 127),(R Z4013 u120 120)⟩,⟨Z482,Z1787,Z3410,(R Z4103 u100 100)⟩,⟨Z758,(R Z2169 u122 122),Z3716,Z758⟩,⟨Z1121,Z2377,(R Z3932 u120 120),Z1121⟩⟩,⟨⟨(R u71 Z320 71),Z1519,(R u121 Z3136 121),Z4034⟩,⟨Z526,(R u101 Z1898 101),Z3503,(R Z4124 u120 120)⟩,⟨Z803,Z2230,Z3789,Z803⟩,⟨Z1195,(R Z2459 u64 64),Z3953,Z1195⟩⟩,⟨⟨(R u71 Z366 71),Z1582,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4055⟩,⟨(R Z597 u92 92),(R u37 (R u7 Z1974 7) 37),Z3575,(R (R Z4158 u115 115) u120 120)⟩,⟨Z895,(R u101 Z2304 101),Z3875,Z895⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3972,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1341,(R u37 Z2710 37),(R Z3980 u84 84)⟩,⟨(R (R Z410 u25 25) u41 41),(R Z1604 u127 127),(R u124 Z3309 124),(R Z4061 u120 120)⟩,⟨Z628,Z2022,Z3596,Z628⟩,⟨(R u114 Z909 114),(R u101 Z2320 101),Z3884,(R u114 Z909 114)⟩⟩,⟨⟨(R u1 Z45 1),Z1402,(R u114 Z2798 114),Z3999⟩,⟨Z467,(R u101 (R u65 Z1703 65) 101),Z3353,Z4086⟩,⟨(R u7 Z713 7),Z2135,Z3663,(R u7 Z713 7)⟩,⟨(R Z996 u52 52),Z2365,Z3914,(R Z996 u52 52)⟩⟩,⟨⟨Z164,Z1503,(R (R Z2884 u52 52) u64 64),Z4020⟩,⟨Z487,(R Z1842 u52 52),Z3433,(R (R Z4109 u100 100) u115 115)⟩,⟨Z774,(R Z2195 u59 59),Z3746,Z774⟩,⟨(R u7 Z1148 7),(R u63 Z2388 63),Z3941,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z331 71),Z1555,(R Z3155 u127 127),Z4039⟩,⟨Z541,(R u37 Z1907 37),Z3514,Z4133⟩,⟨(R u65 Z840 65),Z2241,Z3827,(R u65 Z840 65)⟩,⟨Z1201,Z2486,Z3961,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1366 u59 59),Z2748,(R Z3984 u84 84)⟩,⟨(R u65 Z424 65),(R Z1630 u64 64),Z3319,(R Z4067 u100 100)⟩,⟨(R Z647 u69 69),Z2030,Z3615,(R Z647 u69 69)⟩,⟨Z921,Z2333,Z3898,Z921⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1411,(R u63 Z2811 63),Z4004⟩,⟨Z473,Z1727,Z3382,Z4090⟩,⟨(R u71 Z739 71),Z2152,Z3689,(R u71 Z739 71)⟩,⟨Z1051,Z2369,Z3921,Z1051⟩⟩,⟨⟨(R Z269 u5 5),Z1511,(R u121 Z2942 121),Z4024⟩,⟨Z497,(R u37 Z1885 37),Z3439,Z4115⟩,⟨Z778,(R Z2221 u123 123),Z3760,Z778⟩,⟨(R u71 Z1172 71),Z2409,Z3945,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z339 7),(R u63 Z1563 63),(R (R Z3206 u94 94) u122 122),Z4043⟩,⟨Z569,(R u101 Z1932 101),Z3545,Z4140⟩,⟨(R Z859 u89 89),(R u124 Z2255 124),Z3831,(R Z859 u89 89)⟩,⟨Z1222,(R u121 Z2532 121),Z3965,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2767,(R Z3988 u84 84)⟩,⟨Z443,(R (R Z1654 u92 92) u94 94),Z3327,Z4071⟩,⟨Z678,(R u121 Z2093 121),Z3619,Z678⟩,⟨Z940,Z2345,Z3903,Z940⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1487,(R u63 Z2821 63),Z4009⟩,⟨Z479,(R Z1760 u100 100),Z3388,(R Z4096 u120 120)⟩,⟨(R u71 Z748 71),(R Z2166 u122 122),Z3708,(R u71 Z748 71)⟩,⟨Z1076,Z2373,Z3926,Z1076⟩⟩,⟨⟨Z293,Z1515,(R u58 (R u57 Z2956 57) 58),(R Z4029 u115 115)⟩,⟨Z519,(R u101 Z1892 101),Z3449,Z4119⟩,⟨Z797,Z2225,Z3764,Z797⟩,⟨Z1187,Z2453,Z3950,Z1187⟩⟩,⟨⟨Z360,(R u63 Z1571 63),(R u63 Z3231 63),Z4050⟩,⟨Z576,(R u37 (R u7 Z1962 7) 37),Z3568,(R Z4148 u115 115)⟩,⟨Z875,(R u124 Z2268 124),Z3866,Z875⟩,⟨(R u58 Z1306 58),(R u116 (R u114 Z2580 114) 116),Z3969,(R u58 Z1306 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1396,(R u114 Z2786 114),(R Z3992 u84 84)⟩,⟨Z454,(R u37 (R u1 Z1666 1) 37),Z3338,Z4077⟩,⟨(R Z701 u94 94),(R u121 Z2106 121),Z3653,(R Z701 u94 94)⟩,⟨(R Z992 u52 52),Z2358,Z3908,(R Z992 u52 52)⟩⟩,⟨⟨Z155,(R (R Z1498 u89 89) u94 94),Z2862,Z4015⟩,⟨Z483,Z1791,Z3412,(R Z4104 u100 100)⟩,⟨Z768,Z2170,Z3719,Z768⟩,⟨(R Z1123 u94 94),Z2379,Z3935,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z322 71),Z1520,(R u121 Z3137 121),Z4035⟩,⟨Z529,(R u101 Z1899 101),Z3508,(R Z4125 u120 120)⟩,⟨Z806,Z2232,Z3791,Z806⟩,⟨Z1197,(R Z2460 u64 64),(R Z3955 u115 115),Z1197⟩⟩,⟨⟨(R u71 Z368 71),Z1584,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4056⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z1988 71) 101),Z3577,(R Z4160 u115 115)⟩,⟨(R u114 Z897 114),(R u101 Z2307 101),Z3880,(R u114 Z897 114)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3973,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1363 u25 25) u59 59),(R u37 Z2716 37),(R Z3981 u84 84)⟩,⟨(R u65 Z415 65),Z1606,(R (R Z3314 u120 120) u127 127),Z4063⟩,⟨Z631,Z2025,Z3602,Z631⟩,⟨(R u114 Z910 114),Z2329,Z3885,(R u114 Z910 114)⟩⟩,⟨⟨Z61,Z1405,Z2799,Z4000⟩,⟨Z469,(R u101 (R u65 Z1704 65) 101),Z3359,Z4087⟩,⟨(R u7 Z716 7),(R u58 Z2136 58),Z3665,(R u7 Z716 7)⟩,⟨Z1028,Z2366,(R Z3915 u100 100),Z1028⟩⟩,⟨⟨Z178,Z1504,(R (R Z2885 u52 52) u64 64),Z4021⟩,⟨Z488,(R Z1843 u52 52),Z3434,(R (R Z4110 u100 100) u120 120)⟩,⟨Z775,(R Z2217 u123 123),Z3756,Z775⟩,⟨(R u71 Z1163 71),(R u63 Z2392 63),Z3942,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u63 Z1557 63),Z3158,Z4040⟩,⟨Z546,(R u37 Z1908 37),Z3515,(R Z4135 u115 115)⟩,⟨(R u65 Z843 65),Z2250,Z3828,(R u65 Z843 65)⟩,⟨Z1202,Z2487,Z3962,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u25 25) u59 59),Z2753,(R Z3985 u84 84)⟩,⟨(R Z436 u89 89),(R Z1631 u64 64),Z3321,Z4068⟩,⟨Z652,Z2031,Z3616,Z652⟩,⟨Z922,Z2340,(R Z3899 u84 84),Z922⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1447,Z2813,(R Z4005 u100 100)⟩,⟨Z476,(R u114 Z1755 114),Z3384,(R Z4093 u115 115)⟩,⟨(R u71 Z740 71),Z2154,Z3690,(R u71 Z740 71)⟩,⟨Z1054,Z2370,Z3922,Z1054⟩⟩,⟨⟨(R Z270 u5 5),Z1512,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4025⟩,⟨Z499,(R u37 (R Z1888 u5 5) 37),Z3443,Z4116⟩,⟨Z788,(R Z2222 u123 123),Z3761,Z788⟩,⟨(R u71 Z1175 71),(R Z2432 u127 127),Z3947,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u63 Z1566 63),(R (R Z3207 u94 94) u122 122),(R Z4045 u115 115)⟩,⟨Z570,(R u101 Z1936 101),Z3550,(R Z4142 u115 115)⟩,⟨Z864,(R u124 Z2259 124),Z3832,Z864⟩,⟨(R (R Z1231 u84 84) u120 120),(R u116 (R u114 Z2568 114) 116),Z3966,(R (R Z1231 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1392 u92 92) u123 123),Z2768,(R Z3989 u84 84)⟩,⟨Z444,(R (R Z1655 u92 92) u94 94),Z3328,Z4072⟩,⟨Z685,(R u121 Z2096 121),Z3620,Z685⟩,⟨(R (R Z966 u84 84) u115 115),Z2348,Z3904,(R (R Z966 u84 84) u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1494 u89 89) u94 94),(R u63 Z2824 63),Z4010⟩,⟨Z480,Z1765,Z3390,Z4099⟩,⟨(R u71 Z749 71),(R Z2167 u122 122),Z3710,(R u71 Z749 71)⟩,⟨Z1098,Z2374,(R Z3930 u115 115),Z1098⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1516,(R u124 (R u116 Z3095 116) 124),(R Z4030 u120 120)⟩,⟨Z522,(R u101 Z1895 101),Z3452,(R Z4122 u115 115)⟩,⟨Z799,Z2227,Z3784,Z799⟩,⟨Z1191,(R Z2456 u64 64),Z3951,Z1191⟩⟩,⟨⟨(R u71 Z361 71),(R u63 Z1572 63),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4052⟩,⟨Z594,(R u37 (R u7 Z1971 7) 37),Z3570,(R Z4149 u120 120)⟩,⟨Z876,(R Z2271 u100 100),Z3868,Z876⟩,⟨(R u58 Z1307 58),(R u116 (R u114 Z2583 114) 116),Z3970,(R u58 Z1307 58)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1397,Z2788,(R (R Z3994 u84 84) u115 115)⟩,⟨Z455,(R u37 (R u1 Z1672 1) 37),Z3339,(R Z4079 u100 100)⟩,⟨(R Z702 u94 94),(R u121 Z2109 121),Z3654,(R Z702 u94 94)⟩,⟨(R Z993 u52 52),Z2359,Z3909,(R Z993 u52 52)⟩⟩,⟨⟨Z158,(R Z1499 u89 89),Z2869,Z4017⟩,⟨Z484,(R (R Z1814 u100 100) u115 115),Z3424,(R Z4105 u100 100)⟩,⟨Z770,(R (R Z2191 u41 41) u59 59),Z3721,Z770⟩,⟨(R Z1126 u94 94),Z2382,Z3936,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z327 71),Z1525,(R u121 Z3138 121),Z4036⟩,⟨Z535,(R u101 Z1901 101),Z3509,Z4128⟩,⟨Z809,Z2234,Z3792,Z809⟩,⟨Z1198,(R Z2461 u64 64),(R Z3956 u120 120),Z1198⟩⟩,⟨⟨Z387,Z1590,(R u124 Z3302 124),Z4057⟩,⟨Z599,(R u101 (R u71 Z1997 71) 101),Z3578,(R Z4163 u120 120)⟩,⟨(R u114 Z899 114),(R u101 Z2310 101),Z3881,(R u114 Z899 114)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z2618 u49 49) u52 52) u59 59),(R Z3975 u115 115),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1364 u25 25) u59 59),(R u101 Z2736 101),(R Z3982 u84 84)⟩,⟨(R u65 Z418 65),(R Z1628 u64 64),Z3317,Z4065⟩,⟨Z635,Z2028,Z3613,Z635⟩,⟨Z917,Z2330,Z3886,Z917⟩⟩,⟨⟨(R u65 Z63 65),Z1406,Z2807,Z4001⟩,⟨Z470,Z1712,Z3372,Z4088⟩,⟨(R u7 Z719 7),(R Z2139 u41 41),Z3666,(R u7 Z719 7)⟩,⟨Z1032,Z2367,(R Z3916 u100 100),Z1032⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1506,(R u121 Z2939 121),(R Z4022 u100 100)⟩,⟨Z493,(R Z1844 u52 52),Z3436,(R Z4112 u100 100)⟩,⟨Z776,(R Z2219 u123 123),Z3758,Z776⟩,⟨(R u71 Z1167 71),(R u63 Z2394 63),Z3943,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u63 Z1560 63),(R (R Z3182 u61 61) u64 64),Z4041⟩,⟨Z567,(R u37 Z1909 37),Z3524,(R Z4136 u120 120)⟩,⟨(R u65 Z847 65),(R u124 Z2252 124),Z3829,(R u65 Z847 65)⟩,⟨Z1205,(R u121 (R u114 Z2519 114) 121),Z3963,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2755,(R Z3986 u84 84)⟩,⟨Z440,(R Z1632 u64 64),Z3322,Z4069⟩,⟨Z670,Z2033,Z3617,Z670⟩,⟨Z924,Z2341,(R Z3900 u84 84),Z924⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1469 u25 25) u61 61),(R u63 Z2815 63),Z4007⟩,⟨Z477,Z1756,Z3385,(R Z4094 u115 115)⟩,⟨(R u71 Z742 71),Z2156,Z3696,(R u71 Z742 71)⟩,⟨Z1058,Z2371,Z3923,Z1058⟩⟩,⟨⟨Z287,Z1513,(R u58 (R u57 Z2952 57) 58),Z4026⟩,⟨Z500,(R u101 Z1889 101),Z3445,Z4117⟩,⟨Z790,Z2223,Z3762,Z790⟩,⟨Z1182,Z2435,(R Z3948 u100 100),Z1182⟩⟩,⟨⟨(R u7 Z341 7),(R u63 Z1568 63),(R (R Z3209 u94 94) u122 122),(R Z4046 u120 120)⟩,⟨Z571,(R u101 Z1937 101),Z3563,(R Z4143 u120 120)⟩,⟨Z865,(R u124 Z2261 124),Z3854,Z865⟩,⟨Z1288,(R u116 (R u114 Z2570 114) 116),Z3967,Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1393 u89 89) u123 123),Z2769,(R Z3990 u84 84)⟩,⟨Z452,(R (R Z1658 u92 92) u94 94),Z3333,(R Z4074 u115 115)⟩,⟨Z691,(R u121 Z2100 121),Z3651,Z691⟩,⟨Z971,Z2354,Z3905,Z971⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1495 u89 89) u94 94),(R (R (R Z2853 u115 115) u120 120) u127 127),(R Z4012 u115 115)⟩,⟨Z481,Z1773,Z3397,Z4100⟩,⟨(R u71 Z751 71),(R Z2168 u122 122),Z3715,(R u71 Z751 71)⟩,⟨Z1102,Z2375,(R Z3931 u120 120),Z1102⟩⟩,⟨⟨(R u71 Z319 71),Z1517,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4032⟩,⟨Z523,(R u101 Z1896 101),Z3454,(R Z4123 u115 115)⟩,⟨Z800,Z2228,Z3787,Z800⟩,⟨Z1193,(R Z2458 u64 64),Z3952,Z1193⟩⟩,⟨⟨(R u71 Z362 71),Z1581,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4053 u100 100)⟩,⟨(R Z595 u92 92),(R u37 (R u7 Z1973 7) 37),Z3572,Z4151⟩,⟨Z878,(R u37 Z2291 37),Z3874,Z878⟩,⟨(R Z1309 u25 25),(R (R u114 Z2592 114) u122 122),Z3971,(R Z1309 u25 25)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1399,(R u114 Z2796 114),(R (R Z3995 u84 84) u120 120)⟩,⟨Z456,(R u101 (R u65 Z1692 65) 101),Z3341,(R Z4080 u100 100)⟩,⟨(R Z703 u94 94),Z2112,Z3656,(R Z703 u94 94)⟩,⟨(R Z994 u52 52),Z2361,Z3910,(R Z994 u52 52)⟩⟩,⟨⟨Z160,Z1501,(R (R Z2880 u52 52) u64 64),Z4018⟩,⟨Z485,Z1831,Z3427,(R Z4106 u100 100)⟩,⟨Z771,(R (R Z2193 u41 41) u59 59),Z3722,Z771⟩,⟨(R Z1127 u94 94),Z2383,Z3939,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z328 71),Z1553,(R u121 Z3149 121),Z4037⟩,⟨Z538,(R u101 (R Z1904 u69 69) 101),Z3510,Z4129⟩,⟨(R u1 Z814 1),Z2236,Z3823,(R u1 Z814 1)⟩,⟨Z1199,Z2464,Z3958,Z1199⟩⟩,⟨⟨(R u1 Z389 1),Z1591,(R u124 Z3303 124),Z4058⟩,⟨Z605,(R u101 (R u71 Z1999 71) 101),Z3579,Z605⟩,⟨Z907,(R u101 Z2311 101),Z3882,Z907⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z2619 u52 52) u59 59),(R Z3976 u120 120),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
