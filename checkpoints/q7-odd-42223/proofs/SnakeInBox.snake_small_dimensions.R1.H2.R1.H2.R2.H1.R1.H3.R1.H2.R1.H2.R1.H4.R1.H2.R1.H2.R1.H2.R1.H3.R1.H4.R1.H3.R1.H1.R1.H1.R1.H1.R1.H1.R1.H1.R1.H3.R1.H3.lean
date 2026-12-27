import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195197) (lf 155653) (lf 155653)) (node (lf 55528357404677) (lf 125359358771296) (lf 55528357404677) (lf 55528357404677)) (lf 360328107062231048) (lf 486445941139456036)) (node (node (lf 1302673) (lf 1597447) (lf 1302673) (lf 1302673)) (lf 1062946280693907596) (lf 53331750395977) (lf 68726792233005)) (node (node (lf 99516339626117) (lf 11543273516) (lf 99516339626117) (lf 99516339626117)) (lf 30239992635415) (lf 119311441666201) (lf 2056439)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (lf 140200686117047) (lf 53332690001951) (lf 9408965512754617893054))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 7969930299079227113608) (lf 61029808365607)) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (lf 16040452263) (lf 6107619411) (lf 139104127590573)) (node (node (lf 118207768879251) (lf 12080144436) (lf 118207768879251) (lf 118207768879251)) (lf 105565331554456) (lf 6376087579) (lf 2056315)) (node (node (lf 8191210140627843104918) (lf 15301640259) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17248559265) (lf 9371954918371161129118) (lf 3187075))) (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (lf 1368229) (lf 1925327) (lf 7047274597)) (node (node (lf 10134659219) (lf 10201194520) (lf 10134659219) (lf 10134659219)) (lf 12953460881) (lf 50583239802900) (lf 140203907735783)) (node (node (lf 10805780629) (lf 13087719478) (lf 10805780629) (lf 10805780629)) (lf 4362510365) (lf 53332555767885) (lf 68727732019293)) (node (node (lf 123705863954589) (lf 16107765832) (lf 123705863954589) (lf 123705863954589)) (lf 55530236715013) (lf 123710025113761) (lf 3260687))) (node (node (node (lf 13490069641) (lf 3187075) (lf 13490069641) (lf 13490069641)) (lf 96218878664867) (lf 14832738501) (lf 7449960547)) (node (node (lf 46732801155093) (lf 13087506460) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 51682885648454) (lf 141303419347153)) (node (node (lf 2214830101) (lf 647226) (lf 2214830101) (lf 2214830101)) (lf 35738356211743) (lf 123709890928845) (lf 69827243532351)) (node (node (lf 6644080675) (lf 16913129596) (lf 6644080675) (lf 6644080675)) (lf 8412634141899923931268) (lf 7181459491) (lf 3178789)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244351) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611185315) (lf 139653010145376) (lf 11611185315) (lf 11611185315)) (lf 114912455614661) (lf 130307497681093)) (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 12396644407632502292496) (lf 139104396091627)) (node (node (lf 6641530511650192507012) (lf 13892943916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 30239925518358) (lf 123709622395033) (lf 2056419)) (node (node (lf 6375858207) (lf 16107700288) (lf 6375858207) (lf 6375858207)) (lf 140200551833759) (lf 105784551419033653416149022) (lf 141304358904033))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 8560262142083443753096) (lf 468430992672604198)) (node (node (lf 11879587985) (lf 16912539772) (lf 11879587985) (lf 11879587985)) (lf 35737416622125) (lf 14430150867) (lf 8855504637150434525356)) (node (node (lf 6715326495144419672198) (lf 13893009460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4501284809600976371738) (lf 16846135515) (lf 8389615675)) (node (node (lf 53328528793625) (lf 1966147) (lf 53328528793625) (lf 53328528793625)) (lf 581699) (lf 53332690051153) (lf 3252619))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (lf 1368201) (lf 1053962173398220994) (lf 132506789404901)) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 121510330785989) (lf 140203773452463)) (node (node (lf 14563942553) (lf 116560447045686) (lf 14563942553) (lf 14563942553)) (lf 8389140509) (lf 68725987057693) (lf 141304224768237)) (node (node (lf 123705863938201) (lf 14228774996) (lf 123705863938201) (lf 123705863938201)) (lf 97926090784102505085681668) (lf 9445746397716005191888) (lf 3195157))) (node (node (node (lf 95118293049477) (lf 10469212167) (lf 95118293049477) (lf 95118293049477)) (lf 128654538793122) (lf 14832738445) (lf 16040960235)) (node (node (lf 83417800140907063963435012) (lf 116558702215196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 122610110881991) (lf 9445818464107210014896)) (node (node (lf 86322065875085) (lf 15033172026) (lf 86322065875085) (lf 86322065875085)) (lf 34638576148527) (lf 123709890863261) (lf 69827176415294)) (node (node (lf 3615787041520735256611) (lf 123159530176596) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 98530627489893313900199942) (lf 15369789603) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 139653278580836) (lf 125905692565667) (lf 125905692565667)) (lf 128107668906183) (lf 8707908163813707907236)) (node (node (lf 2214731785) (lf 14228185172) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 132506252353737) (lf 139104127639725)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (lf 1499317) (lf 1008925627905540248) (lf 1859763)) (node (node (lf 12819112095) (lf 13423370312) (lf 12819112095) (lf 12819112095)) (lf 1144019320927797406) (lf 140202833862875) (lf 141304224686273))) (node (node (node (lf 10000375941) (lf 3211601) (lf 10000375941) (lf 10000375941)) (lf 10846928735012479320070) (lf 876623) (lf 131407143297191)) (node (node (lf 1204243) (lf 94568200896536) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 14430134419) (lf 1957999)) (node (node (lf 13745439023113) (lf 125356405981236) (lf 13745439023113) (lf 13745439023113)) (lf 8389140539) (lf 14967070875) (lf 8255266875)) (node (node (lf 53330676293661) (lf 17047249022) (lf 53330676293661) (lf 53330676293661)) (lf 1630403) (lf 53332622934048) (lf 3326211))) (node (node (node (lf 40133852209157) (lf 3178861) (lf 40133852209157) (lf 40133852209157)) (lf 1908913) (lf 7315529805) (lf 16175145191)) (node (node (lf 46730922074131) (lf 138548666662936) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 990910679573217476) (lf 141303419363565)) (node (node (lf 10404368998033204142098) (lf 126456051843126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8388976669) (lf 105181121531399715726917660) (lf 1153060609606910172)) (node (node (lf 123705863905425) (lf 15034081376) (lf 123705863905425) (lf 123705863905425)) (lf 125907840344261) (lf 9445746397715736690848) (lf 3277079))) (node (node (node (lf 918828892453707908) (lf 12080021511) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703013) (lf 647239) (lf 9224444023324234498218)) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (lf 12148170917) (lf 9076770979996205891734) (lf 9445818463007429755056)) (node (node (lf 990879889489084564) (lf 16912449594) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823216705567) (lf 139103053717661) (lf 140204310388927)) (node (node (lf 12013854883) (lf 138552693194836) (lf 12013854883) (lf 12013854883)) (lf 7896134315035445444742) (lf 1876069) (lf 3326247)))) (node (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 16913399932) (lf 15369347237) (lf 15369347237)) (lf 128107668906181) (lf 1892455)) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 1728595) (lf 139104396091597)) (node (node (lf 47832446984211) (lf 139649520484396) (lf 47832446984211) (lf 47832446984211)) (lf 1581237) (lf 6241869907) (lf 17114783959)) (node (node (lf 14966579355) (lf 14362001475) (lf 14966579355) (lf 14966579355)) (lf 35738289045536) (lf 140202699612375) (lf 1157564759124213952))) (node (node (node (lf 13221666949) (lf 3342675) (lf 13221666949) (lf 13221666949)) (lf 15503581351) (lf 1679555) (lf 9076843046387410583718)) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 51132995624981) (lf 13503516619794991923246)) (node (node (lf 17593863946248) (lf 139650057355316) (lf 17593863946248) (lf 17593863946248)) (lf 3959791645) (lf 68725987057755) (lf 16980599003)) (node (node (lf 53330676293649) (lf 117661166649416) (lf 53330676293649) (lf 53330676293649)) (lf 46734412161093) (lf 123710025212113) (lf 3326217))) (node (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (lf 32438613270563) (lf 14027432133) (lf 15638241481)) (node (node (lf 29139004497941) (lf 100066027552796) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 990910679573102740) (lf 132507192074449)) (node (node (lf 120407060603027) (lf 12885426234) (lf 120407060603027) (lf 120407060603027)) (lf 11658900732827557789724) (lf 123709890977949) (lf 140754468831452)) (node (node (lf 8265006124671624741008) (lf 15436734566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 125907571875973) (lf 7181475939) (lf 3277083))) (node (node (node (lf 647199) (lf 475143) (lf 647199) (lf 647199)) (lf 130303739076749) (lf 1695943) (lf 68726792478765)) (node (node (lf 99516339658901) (lf 98967589650476) (lf 99516339658901) (lf 99516339658901)) (lf 99517749035156) (lf 119311441764553) (lf 811091)) (node (node (lf 2214846491) (lf 109964048269376) (lf 2214846491) (lf 2214846491)) (lf 96114251527134608856825886) (lf 53332690034775) (lf 9445881521099734106302)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 44535120453701) (lf 59930430971941) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3244349) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 126458870415456) (lf 55528894275589) (lf 55528894275589)) (lf 468414498119122952) (lf 468429893160960036)) (node (node (lf 1433745) (lf 1105987) (lf 1433745) (lf 1433745)) (lf 1062944631225090188) (lf 53331750395921) (lf 13429720636300764741676)) (node (node (lf 117108525670533) (lf 13087637548) (lf 117108525670533) (lf 117108525670533)) (lf 34638307581975) (lf 123709622493385) (lf 2023651)) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (lf 140200686117039) (lf 69825498701855) (lf 141304359002353))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 10805715081) (lf 1966087) (lf 10805715081) (lf 10805715081)) (lf 16040583343) (lf 5839151123) (lf 130307497500845)) (node (node (lf 118208171548823) (lf 13087703092) (lf 118208171548823) (lf 118208171548823)) (lf 4228341803) (lf 4501428942933745877018) (lf 8523849851)) (node (node (lf 1318945) (lf 15302418532) (lf 1318945) (lf 1318945)) (lf 1153027620231053472) (lf 9371954918370892693662) (lf 3195139))) (node (node (node (lf 319495) (lf 3162463) (lf 319495) (lf 319495)) (lf 11208532105) (lf 1794243) (lf 57731273498697)) (node (node (lf 10403094675) (lf 13892780056) (lf 10403094675) (lf 10403094675)) (lf 16174817457) (lf 46734747664404) (lf 132507192058031)) (node (node (lf 10268876937) (lf 109963377180726) (lf 10268876937) (lf 10268876937)) (lf 8389140533) (lf 68725987057749) (lf 8389615725)) (node (node (lf 123705863954585) (lf 138551887888456) (lf 123705863954585) (lf 123705863954585)) (lf 55531042086981) (lf 123709890961617) (lf 3293455))) (node (node (node (lf 13490135177) (lf 3219847) (lf 13490135177) (lf 13490135177)) (lf 129204361732267) (lf 15906480325) (lf 8255299691)) (node (node (lf 46731190509573) (lf 109961632350236) (lf 46731190509573) (lf 46731190509573)) (lf 12282388643) (lf 51682885648406) (lf 141303419347121)) (node (node (lf 6241394717) (lf 1695802) (lf 6241394717) (lf 6241394717)) (lf 69823350956087) (lf 139103322218709) (lf 69826438225983)) (node (node (lf 2886000675) (lf 17046683727) (lf 2886000675) (lf 2886000675)) (lf 8412670172895966150788) (lf 106993846205060452603936802) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 126459138850916) (lf 12148056227) (lf 12148056227)) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 1695919) (lf 1105999) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 132505178579145) (lf 132507057873069)) (node (node (lf 7822122132367603810436) (lf 116559775957036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34088551759894) (lf 1008925627905638600) (lf 2056403)) (node (node (lf 3468267126628559306774) (lf 138551351017536) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 864796144030826654) (lf 105785658228184424664121374) (lf 141304358904001))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (lf 30239724199971) (lf 647245) (lf 495452590436827174)) (node (node (lf 14027071633) (lf 17046683655) (lf 14027071633) (lf 14027071633)) (lf 35737416605713) (lf 14698586323) (lf 9298240007368015970476)) (node (node (lf 7896026205551489900678) (lf 116560312827956) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4362559541) (lf 14832853147) (lf 8523833451)) (node (node (lf 53330676293663) (lf 1966275) (lf 53330676293663) (lf 53330676293663)) (lf 680003) (lf 53332690051105) (lf 3260675))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (lf 1908903) (lf 1679437) (lf 128108608659657)) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 121510599237781) (lf 9372026984762365821102)) (node (node (lf 7969714099905612644488) (lf 117659958689846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557138461) (lf 68725718556749) (lf 141304224768221)) (node (node (lf 106113677893777) (lf 14362001487) (lf 106113677893777) (lf 106113677893777)) (lf 97926681079912863791333380) (lf 8302034753247350751392) (lf 3277077))) (node (node (node (lf 112711552966797) (lf 10470088732) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 15906480269) (lf 16846266603)) (node (node (lf 83418980840616371454885892) (lf 117658213859356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557187621) (lf 9076798002144061571270) (lf 8892402629997261095088)) (node (node (lf 88521223348365) (lf 15301640250) (lf 88521223348365) (lf 88521223348365)) (lf 34638576148511) (lf 139103322218653) (lf 69826371108926)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 98531217785703672605851654) (lf 15772475619) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 16108011622) (lf 125906229436579) (lf 125906229436579)) (lf 119310502125705) (lf 1044961022799544484)) (node (node (lf 3288473609) (lf 14362001415) (lf 3288473609) (lf 3288473609)) (lf 7449600047) (lf 132505178546321) (lf 139104396091621)) (node (node (lf 30238247673875) (lf 126455380754476) (lf 30238247673875) (lf 30238247673875)) (lf 12282405017) (lf 1008925627771322520) (lf 1728691)) (node (node (lf 14966595743) (lf 1597519) (lf 14966595743) (lf 14966595743)) (lf 1581121) (lf 123710025195679) (lf 141304224555201))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (lf 10847144907794593103878) (lf 876635) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 16174686383) (lf 14698569875) (lf 69826438324327)) (node (node (lf 18143619768329) (lf 126455917625396) (lf 18143619768329) (lf 18143619768329)) (lf 3959857197) (lf 9224371956933029675162) (lf 8255135803)) (node (node (lf 35736342700049) (lf 13422420040) (lf 35736342700049) (lf 35736342700049)) (lf 1728707) (lf 53332622835744) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (lf 1908873) (lf 6241755205) (lf 15638257865)) (node (node (lf 46731190509587) (lf 139648178307096) (lf 46731190509587) (lf 46731190509587)) (lf 3959873587) (lf 990910679573217428) (lf 132507192107217)) (node (node (lf 10404369013426501156891) (lf 16107618358) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11658630516849915559964) (lf 105181121517887267174711324) (lf 140754468946156)) (node (node (lf 123708011454617) (lf 15301640271) (lf 123708011454617) (lf 123708011454617)) (lf 112713432342661) (lf 9445746396616225063072) (lf 3326231))) (node (node (node (lf 253969) (lf 12080701492) (lf 253969) (lf 253969)) (lf 7315267629) (lf 778319) (lf 1941613)) (node (node (lf 117108525670547) (lf 16107405340) (lf 117108525670547) (lf 117108525670547)) (lf 12148170901) (lf 9076798002144061472918) (lf 1007715)) (node (node (lf 990879889489084556) (lf 17046683706) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823216672815) (lf 139103053652125) (lf 140204310257855)) (node (node (lf 12013887651) (lf 139652204838996) (lf 12013887651) (lf 12013887651)) (lf 8486430125394151096454) (lf 57731139264549) (lf 3195179)))) (node (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 17047617662) (lf 12148056197) (lf 12148056197)) (lf 119310502109321) (lf 61029942616103)) (node (node (lf 5436219409) (lf 15301640199) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 5839167571) (lf 139104396091565)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (lf 12953493657) (lf 8255152219) (lf 17114783927)) (node (node (lf 12819095703) (lf 14362894422) (lf 12819095703) (lf 12819095703)) (lf 12953575601) (lf 122610245099679) (lf 1157564758318907584))) (node (node (node (lf 13221798021) (lf 3178845) (lf 13221798021) (lf 13221798021)) (lf 15503646887) (lf 1794253) (lf 9076870068535266164902)) (node (node (lf 3422740499) (lf 10201096216) (lf 3422740499) (lf 3422740499)) (lf 16174686381) (lf 46734814781461) (lf 13503584176538449985582)) (node (node (lf 17593863929864) (lf 12214288438) (lf 17593863929864) (lf 17593863929864)) (lf 8389091373) (lf 53332555816989) (lf 17114816747)) (node (node (lf 87045020344130017658339344) (lf 123158724870216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55530505183301) (lf 123710025212065) (lf 3162383))) (node (node (node (lf 13490004101) (lf 3309935) (lf 13490004101) (lf 13490004101)) (lf 58827831877675) (lf 14832771277) (lf 16175145161)) (node (node (lf 46731190542357) (lf 10469457948) (lf 46731190542357) (lf 46731190542357)) (lf 3959840787) (lf 1761367) (lf 141303419363537)) (node (node (lf 86871888846994) (lf 548922) (lf 86871888846994) (lf 86871888846994)) (lf 1564735) (lf 139103053766869) (lf 2089087)) (node (node (lf 1335331) (lf 1966159) (lf 1335331) (lf 1335331)) (lf 125908377247941) (lf 6778806307) (lf 3326235))) (node (node (node (lf 647215) (lf 1105978) (lf 647215) (lf 647215)) (lf 792728653582860428) (lf 1827023) (lf 68726792429645)) (node (node (lf 117108525703317) (lf 100067101294636) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 119311441764505) (lf 811059)) (node (node (lf 2214846487) (lf 12885549120) (lf 2214846487) (lf 2214846487)) (lf 96114251522628260181950494) (lf 69825498701915) (lf 9445881521099733975230)) (node (node (lf 55528357404707) (lf 16107880534) (lf 55528357404707) (lf 55528357404707)) (lf 40136939708425) (lf 57731139018789) (lf 3211569))))) (node (node (node (node (node (lf 286727) (lf 3277117) (lf 286727) (lf 286727)) (node (lf 10773132750418740527108) (lf 16107962464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 468418346611163144) (lf 486444291670442020)) (node (node (lf 1302663) (lf 1597575) (lf 1302663) (lf 1302663)) (lf 1062946280693858444) (lf 53331750363153) (lf 13429788191944845393964)) (node (node (lf 117110136348821) (lf 109962706092076) (lf 117110136348821) (lf 117110136348821)) (lf 34088551858214) (lf 123709622493337) (lf 2023635)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (lf 140200686117023) (lf 69825364451415) (lf 141304359002337))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 8560262138234951729288) (lf 495453140528414790)) (node (node (lf 11879456905) (lf 1966215) (lf 11879456905) (lf 11879456905)) (lf 8781505959783715651750) (lf 6107586579) (lf 139104127393965)) (node (node (lf 118208171532435) (lf 109963242962996) (lf 118208171532435) (lf 118208171532435)) (lf 4228341787) (lf 14967087323) (lf 8389615723)) (node (node (lf 18144022470681) (lf 15435874371) (lf 18144022470681) (lf 18144022470681)) (lf 1597507) (lf 9371950412022486253726) (lf 3219847))) (node (node (node (lf 581639) (lf 3211615) (lf 581639) (lf 581639)) (lf 1450151) (lf 1925315) (lf 7047274569)) (node (node (lf 12013707411) (lf 116558433779736) (lf 12013707411) (lf 12013707411)) (lf 16174686353) (lf 50583239688212) (lf 140203907735727)) (node (node (lf 14563877013) (lf 12214460470) (lf 14563877013) (lf 14563877013)) (lf 4362444829) (lf 53332555767837) (lf 8389501021)) (node (node (lf 123708011454623) (lf 139651399532616) (lf 123708011454623) (lf 123708011454623)) (lf 46734412128261) (lf 123709890961569) (lf 3326223))) (node (node (node (lf 7379382255801213173892) (lf 10200743943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204227498147) (lf 13758931085) (lf 7449960491)) (node (node (lf 46732801187861) (lf 10469629980) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 47834259308566) (lf 141303419314353)) (node (node (lf 6241361941) (lf 14227767354) (lf 6241361941) (lf 6241361941)) (lf 69823350956079) (lf 123709890928797) (lf 69827176546398)) (node (node (lf 3422871587) (lf 17047347326) (lf 3422871587) (lf 3422871587)) (lf 1630279) (lf 15504023779) (lf 3260709)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 16107995236) (lf 15369281699) (lf 15369281699)) (lf 110514274869385) (lf 1062977070778040516)) (node (node (lf 927837191354318982) (lf 1695879) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468971) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 7822230218758660702340) (lf 117659287601196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9076653868811560468630) (lf 1008925627905638552) (lf 2056371)) (node (node (lf 10805829787) (lf 139650862661696) (lf 10805829787) (lf 10805829787)) (lf 1144019871287656622) (lf 105785658223678075989245982) (lf 141304358772929))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (lf 56628540137507) (lf 876621) (lf 131407143526599)) (node (node (lf 14027202705) (lf 17046757502) (lf 14027202705) (lf 14027202705)) (lf 1369121227842879504) (lf 14295916691) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (lf 4362559533) (lf 14967070931) (lf 8523833435)) (node (node (lf 35736342732825) (lf 16912449603) (lf 35736342732825) (lf 35736342732825)) (lf 811075) (lf 53332622934096) (lf 3285391))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (lf 1351817) (lf 5436448837) (lf 15638257893)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 119311307415701) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (lf 8389042221) (lf 51132995575837) (lf 139105067180253)) (node (node (lf 123705863938193) (lf 14362992726) (lf 123705863938193) (lf 123705863938193)) (lf 97926681115943859833552900) (lf 9445746397716005191840) (lf 3211543))) (node (node (node (lf 918820095555379332) (lf 11543085063) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288703019) (lf 8707854109071898083468) (lf 15906726059)) (node (node (lf 86321931657363) (lf 123155772080156) (lf 86321931657363) (lf 86321931657363)) (lf 3557072917) (lf 8191327264458147414166) (lf 9445818464107209818288)) (node (node (lf 121506572181645) (lf 15435874362) (lf 121506572181645) (lf 121506572181645)) (lf 69823216705591) (lf 139103053717709) (lf 140204578693311)) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (lf 98531217821735768159698950) (lf 15504007331) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 138553901154406) (lf 12148121765) (lf 12148121765)) (lf 119311039013061) (lf 1062975421309026468)) (node (node (lf 5435957257) (lf 14362402902) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 132506252353681) (lf 132507057823949)) (node (node (lf 30238650343447) (lf 16107536428) (lf 30238650343447) (lf 30238650343447)) (lf 1581239) (lf 1794139) (lf 1126035161941164210)) (node (node (lf 10671579287) (lf 14227767363) (lf 10671579287) (lf 10671579287)) (lf 4362592305) (lf 140202833862871) (lf 141303419248833))) (node (node (node (lf 13221601413) (lf 3227987) (lf 13221601413) (lf 13221601413)) (lf 11745419427) (lf 12175328519692063703106) (lf 9076870068535266394278)) (node (node (lf 3422724115) (lf 100065759117336) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 1744981) (lf 69826438324271)) (node (node (lf 17593863946260) (lf 16107601972) (lf 17593863946260) (lf 17593863946260)) (lf 3959857181) (lf 1810525) (lf 17114833147)) (node (node (lf 53328528744465) (lf 13893173320) (lf 53328528744465) (lf 53328528744465)) (lf 1859779) (lf 53332488618016) (lf 3178761))) (node (node (node (lf 9739988966106397196292) (lf 3211631) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1044931881714614408) (lf 7315497029) (lf 132506789388489)) (node (node (lf 46732801122323) (lf 94568469331996) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 972894631594852500) (lf 132507192107185)) (node (node (lf 87421711769747) (lf 138550679928886) (lf 87421711769747) (lf 87421711769747)) (lf 11658900736126495391772) (lf 123709890978005) (lf 140754468946140)) (node (node (lf 123708011454609) (lf 15302516836) (lf 123708011454609) (lf 123708011454609)) (lf 125908377215173) (lf 1859683) (lf 3195163))) (node (node (node (lf 647185) (lf 12214255623) (lf 647185) (lf 647185)) (lf 3020201997) (lf 909391) (lf 68726792478821)) (node (node (lf 117110136283283) (lf 138548935098396) (lf 117110136283283) (lf 117110136283283)) (lf 99517816152213) (lf 9076798001593970114710) (lf 1007699)) (node (node (lf 990878240020267148) (lf 12885450816) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216672799) (lf 8265136760400524181660) (lf 140203773386943)) (node (node (lf 15235113123) (lf 123159664394326) (lf 15235113123) (lf 15235113123)) (lf 8486466157489704943750) (lf 59930162520133) (lf 3309867)))) (node (node (node (node (lf 873787397950718084) (lf 3227975) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369412773) (lf 139654889193596) (lf 15369412773) (lf 15369412773)) (lf 119311039013001) (lf 57731273252903)) (node (node (lf 2951695242168969035784) (lf 15301927012) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452267) (lf 6107603027) (lf 132507057627309)) (node (node (lf 84023517438318590189256710) (lf 12080070708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482905) (lf 6376087635) (lf 16577781975)) (node (node (lf 14966579351) (lf 15033172035) (lf 14966579351) (lf 14966579351)) (lf 12953575585) (lf 140202699612319) (lf 1157563658807279808))) (node (node (node (lf 1105927) (lf 3195229) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 1925325) (lf 9076870067985174806694)) (node (node (lf 5570224147) (lf 13087473688) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 51132995510293) (lf 132507192090855)) (node (node (lf 10268893333) (lf 105565330604086) (lf 10268893333) (lf 10268893333)) (lf 8389091357) (lf 68725718605909) (lf 17114816731)) (node (node (lf 87046201075363972919820304) (lf 125357748158536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55531042054213) (lf 123710025179345) (lf 3211535))) (node (node (node (lf 10268844169) (lf 3342703) (lf 10268844169) (lf 10268844169)) (lf 10994736874783114616866) (lf 15906513101) (lf 1925227)) (node (node (lf 29138736029701) (lf 105563585773596) (lf 29138736029701) (lf 29138736029701)) (lf 12282405043) (lf 52232641470535) (lf 141303419363505)) (node (node (lf 119857371898002) (lf 1597498) (lf 119857371898002) (lf 119857371898002)) (lf 35738356244535) (lf 121510733455517) (lf 69827243663455)) (node (node (lf 2617548835) (lf 1966287) (lf 2617548835) (lf 2617548835)) (lf 125908377182341) (lf 7181492323) (lf 3178785))) (node (node (node (lf 9961593105864873607174) (lf 12885426183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693907620) (lf 1958095) (lf 68726792429613)) (node (node (lf 117108257235077) (lf 11543199788) (lf 117108257235077) (lf 117108257235077)) (lf 34638307680295) (lf 123709622509769) (lf 679987)) (node (node (lf 4228128799) (lf 13893107776) (lf 4228128799) (lf 4228128799)) (lf 106115691372719) (lf 53332690034719) (lf 9445881521099197104318)) (node (node (lf 55528894275619) (lf 138552827412566) (lf 55528894275619) (lf 55528894275619)) (lf 44535120437257) (lf 59930162274341) (lf 3326257))))) (node (node (node (node (node (lf 286739) (lf 3326269) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 138553498501216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 468418346611146760) (lf 486445941139210276)) (node (node (lf 1433735) (lf 13422362631) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 12396576851988690042896) (lf 132507057873125)) (node (node (lf 117110136283269) (lf 11543371820) (lf 117110136283269) (lf 117110136283269)) (lf 34088551858198) (lf 119311307448473) (lf 2023603)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (lf 140200551833775) (lf 69825364418591) (lf 141304359002305))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 8560262142083443769480) (lf 495453140528414758)) (node (node (lf 14026940553) (lf 16912449543) (lf 14026940553) (lf 14026940553)) (lf 1450033) (lf 102157552558725185994768402) (lf 9298240007368016167084)) (node (node (lf 118209782145171) (lf 12080242740) (lf 118209782145171) (lf 118209782145171)) (lf 8254873627) (lf 14832853203) (lf 8389615707)) (node (node (lf 35736342749209) (lf 15436636262) (lf 35736342749209) (lf 35736342749209)) (lf 565315) (lf 1843297) (lf 3227907))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (lf 11879637129) (lf 1925339) (lf 7047258185)) (node (node (lf 10403111059) (lf 117657945423896) (lf 10403111059) (lf 10403111059)) (lf 132504104607889) (lf 119311307530437) (lf 140203773485287)) (node (node (lf 10805780617) (lf 13893025846) (lf 10805780617) (lf 10805780617)) (lf 8389140525) (lf 68725987057741) (lf 68727664902236)) (node (node (lf 106113677893785) (lf 14227767375) (lf 106113677893785) (lf 106113677893785)) (lf 55531042021381) (lf 141302345441441) (lf 3178773))) (node (node (node (lf 95118293082253) (lf 10201653272) (lf 95118293082253) (lf 95118293082253)) (lf 129204361715875) (lf 15906611405) (lf 4501501009324950700074)) (node (node (lf 46732801122309) (lf 13892812828) (lf 46732801122309) (lf 46732801122309)) (lf 819754100241744018) (lf 51682885550102) (lf 9445818464107210014928)) (node (node (lf 88521223397517) (lf 14362001466) (lf 88521223397517) (lf 88521223397517)) (lf 69823350956063) (lf 139103322218701) (lf 69827176546366)) (node (node (lf 6644097059) (lf 117661971955796) (lf 6644097059) (lf 6644097059)) (lf 56630687899719) (lf 15772459235) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 138553766936676) (lf 99517413499043) (lf 99517413499043)) (lf 119311039013063) (lf 1062977070778040484)) (node (node (lf 1187857) (lf 14227767303) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 132505178579089) (lf 130307900350637)) (node (node (lf 7822230220957683957892) (lf 123156845821996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953510069) (lf 977398781112287384) (lf 1859795)) (node (node (lf 10805829783) (lf 13422362691) (lf 10805829783) (lf 10805829783)) (lf 1144019871287656606) (lf 123710025195735) (lf 141304224686305))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 745551) (lf 135805726941383)) (node (node (lf 7674638256168252833928) (lf 85772107743256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849709) (lf 14698602707) (lf 9298240007367613317292)) (node (node (lf 18143619768341) (lf 123157382692916) (lf 18143619768341) (lf 18143619768341)) (lf 4362559517) (lf 16846151899) (lf 8523833403)) (node (node (lf 53328528777241) (lf 16913031292) (lf 53328528777241) (lf 53328528777241)) (lf 1614019) (lf 436900847076114464) (lf 3293443))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (lf 1908901) (lf 6241787981) (lf 132506789404873)) (node (node (lf 29138736029715) (lf 16107372568) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 121510330671253) (lf 132507192107241)) (node (node (lf 10404224882845128286226) (lf 125356540198966) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389042205) (lf 68725718556701) (lf 141304224653533)) (node (node (lf 123708011454621) (lf 15033172047) (lf 123708011454621) (lf 123708011454621)) (lf 117111747322053) (lf 9445746397716005126304) (lf 3227927))) (node (node (node (lf 918828891648401540) (lf 11543830572) (lf 918828891648401540) (lf 918828891648401540)) (lf 3020251173) (lf 663631) (lf 16040943787)) (node (node (lf 117108257235091) (lf 125354795368476) (lf 117108257235091) (lf 117108257235091)) (lf 29140413874196) (lf 9076798002144061571222) (lf 9445818464106941382832)) (node (node (lf 720662262378037388) (lf 1966138) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216705583) (lf 121510330736797) (lf 140204310388959)) (node (node (lf 11476983971) (lf 16107864148) (lf 11476983971) (lf 11476983971)) (lf 127008023060679) (lf 15772442787) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 139653412798566) (lf 11611185285) (lf 11611185285)) (lf 114912455598217) (lf 1062977070777794724)) (node (node (lf 3288604689) (lf 15033171975) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 8265082710607389065360) (lf 132507057823917)) (node (node (lf 47832447000599) (lf 138550008840236) (lf 47832447000599) (lf 47832447000599)) (lf 1499289) (lf 6376104027) (lf 17114783975)) (node (node (lf 12819095707) (lf 14228676692) (lf 12819095707) (lf 12819095707)) (lf 4362592289) (lf 140202833862815) (lf 1157564759124345056))) (node (node (node (lf 11074183301) (lf 3277139) (lf 11074183301) (lf 11074183301)) (lf 15503515811) (lf 1695949) (lf 8781695141208057757862)) (node (node (lf 5570207763) (lf 10201022488) (lf 5570207763) (lf 5570207763)) (lf 12953460909) (lf 51132995625029) (lf 69826438291503)) (node (node (lf 13745371906056) (lf 138550545711156) (lf 13745371906056) (lf 13745371906056)) (lf 8389091381) (lf 53332555817045) (lf 16980599019)) (node (node (lf 53330676293657) (lf 116561655005256) (lf 53330676293657) (lf 53330676293657)) (lf 1613893) (lf 123710025212121) (lf 3211529))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1400875) (lf 7315628109) (lf 16175145189)) (node (node (lf 15944596496389) (lf 98966515908636) (lf 15944596496389) (lf 15944596496389)) (lf 3691405331) (lf 990909030104334484) (lf 141303419363561)) (node (node (lf 120407194837147) (lf 139650191573046) (lf 120407194837147) (lf 120407194837147)) (lf 11658900736126495326236) (lf 139103322218715) (lf 139105000063196)) (node (node (lf 7084274890716363292816) (lf 15435874383) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 117111478853765) (lf 6913040483) (lf 3244315))) (node (node (node (lf 385055) (lf 12214919222) (lf 385055) (lf 385055)) (lf 7315234853) (lf 1712335) (lf 59930565189677)) (node (node (lf 86321931657349) (lf 139648446742556) (lf 86321931657349) (lf 86321931657349)) (lf 12148056213) (lf 123709622509781) (lf 1007667)) (node (node (lf 990879889489035404) (lf 13087801408) (lf 990879889489035404) (lf 990879889489035404)) (lf 96111964126363120197550110) (lf 1826911) (lf 9445881521099734106334)) (node (node (lf 8338730055520019054755) (lf 125358687682646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1646665) (lf 55531981545509) (lf 3326251)))) (node (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (lf 15369281669) (lf 8560262142083443769540) (lf 61029808365639)) (node (node (lf 10805715085) (lf 15435874311) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 5704933395) (lf 139104127590605)) (node (node (lf 84023517546408279781031942) (lf 105565196386356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1581209) (lf 8255168603) (lf 16577781943)) (node (node (lf 14966841503) (lf 15033983072) (lf 14966841503) (lf 14966841503)) (lf 17248559295) (lf 8265145767599913156766) (lf 3162371))) (node (node (node (lf 73735) (lf 3244381) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 1794255) (lf 1908841)) (node (node (lf 3025491222364862709779) (lf 109961363914776) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833297) (lf 50583239802948) (lf 140203907735787)) (node (node (lf 10268893321) (lf 12214362166) (lf 10268893321) (lf 10268893321)) (lf 4362510381) (lf 51133398294557) (lf 2072701)) (node (node (lf 106113677910173) (lf 126457259802696) (lf 106113677910173) (lf 106113677910173)) (lf 46734143692805) (lf 123710025179297) (lf 3244303))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380318609451) (lf 14027432077) (lf 7449976939)) (node (node (lf 46730922074117) (lf 10469531676) (lf 46730922074117) (lf 46730922074117)) (lf 12148170915) (lf 52232641470487) (lf 141303419347177)) (node (node (lf 1286173) (lf 13422362682) (lf 1286173) (lf 1286173)) (lf 69823350956091) (lf 139103053766813) (lf 69827243663423)) (node (node (lf 3422855203) (lf 16912449615) (lf 3422855203) (lf 3422855203)) (lf 7822338331541218279556) (lf 6913024035) (lf 3277089))) (node (node (node (lf 1187975) (lf 12886007872) (lf 1187975) (lf 1187975)) (lf 8707655931444491223180) (lf 1712209) (lf 59930162339885)) (node (node (lf 117110136316053) (lf 105564659515436) (lf 117110136316053) (lf 117110136316053)) (lf 34638307680279) (lf 123709622509721) (lf 67076786634802)) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (lf 106115691372703) (lf 69825498701911) (lf 9445881518900173848766)) (node (node (lf 55528894341157) (lf 139652339056726) (lf 55528894341157) (lf 55528894341157)) (lf 468418346611163204) (lf 486445941139456068) (lf 3178813))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc1a50fc3d509a1 0xd84510c4e30dfa 0x1122511c11b0b02 0x1392512c55f0ae6) (w 0x111400e4a27822e 0x7340e0808c888b 0x1cec39e84489453 0x28b6169895e9457)) (q (w 0x152426b80fb11c5 0x26dc2d683e10a6a 0x2424d84df003e 0x1e942eb87a30dfe) (w 0x22fc32b87bd137a 0x45c08c811b00fa 0xc14183822f045a 0x26444d9898f110e))) (q (q (w 0x137c394895e89bf 0x12544dd87531386 0x1bb4374847f091e 0x26e41ad808f057e) (w 0x21843fc44df9286 0x1e9603e82ad0f76 0x270a3fcc2bb0dd1 0x25e41988a2f8ea6)) (q (w 0x2341c28a3192be 0x22244da8a2d09be 0x250c3be87190e0a 0x1ddc38b89bf0e36) (w 0x137c1c18a3089bf 0xcc44af44df8efa 0x29e0538254945b 0x45c518c31f117d)))) (q (q (q (w 0x25e44af82d3060e 0x1c644dc835b145a 0x1a6c4e1871b1286 0x137e3be877709be) (w 0x28ce00487b30f61 0x28d624a82c50ddd 0x137c482833b12bd 0x28e62b18750946f)) (q (w 0x209a517ca37145d 0x2421a87a710be 0x1d5251ec3c31477 0x1a2434c84490aae) (w 0x270c4da8991145e 0x3fc2884a2f946e 0x28fe2ad84d109ae 0x14d426080cd05f1))) (q (q (w 0x28fc4db849b0eaa 0x7e40ff83b7124a 0x11242eb86010bfe 0x1a4c3448699137a) (w 0x26e44da89910ce6 0x204041838a947f 0x28bc51f87529483 0x26fc38c87070e0a)) (q (w 0x137c48287770e2e 0x125a26fca371386 0x116416283df0ac6 0x1d4437486e7043e) (w 0x26f4349860f0c1a 0x270c26f863f0c82 0x1c0c38b89bf146e 0x137e4da89910eee))))) (q (q (q (q (w 0x1122517c2cb05dd 0x13d251bc55b0ada 0x1ea43d34a3f895e 0x1ef23d4c0090f4f) (w 0x2403e87a310c6 0x241419c895e9487 0x289447187530d36 0x1d5435f89b51322)) (q (w 0x7ac13444df89be 0x183a4dac2850502 0x232522c6970446 0x270a523c1c503aa) (w 0x952524c4df066e 0x7bc11f4a4b8452 0x2494524895e949b 0x293e2a485b09493))) (q (q (w 0x1f12528c33712bd 0x20843d9c07d0f66 0x28b418c89788f8b 0x189c37d83089043) (w 0x295608282f894a7 0x15c3dd88610f69 0x13c09c4a5780fa 0x126c2a784c094b3)) (q (w 0x137c41089c294b7 0x74404644df9492 0x3bc25684d29043 0x297625484ea9493) (w 0x112252fc34712f1 0xe2a530c5690ab2 0x1d5a531c533032e 0x12a42774a658ae2)))) (q (q (q (w 0x29a62bb876494cf 0x4a2535c57f0b61 0x18d2063c195018e 0x16c2536c5e50c9a) (w 0x13c2537c5450362 0x158c2694a718952 0x29d639a875294e7 0x184a53bc5710ea9)) (q (w 0x2092263c70f098e 0x1f421a87bd10c6 0x29ee1b6876894f3 0x1ba253ec2c30ddd) (w 0x21ec00e4a7f8586 0x12b40654a8192ba 0x2a16077801c9507 0x2a1e44889c90119))) (q (q (w 0x180a544c70f09a1 0x26f2545c5d70c82 0x109a546c925043a 0x265c00e4a8f8922) (w 0x2a4618f891e932f 0x1c343ab4a93863a 0x1fce43187f2952b 0x95254bc5450989)) (q (w 0x1d4a54cc2190cb2 0xb0c48a4a9b8d42 0xaec4c44a9d91fe 0x1f5254eca9d056e) (w 0x1c6427747d590c6 0x12443ca86f0953f 0x130a550c697057a 0x2a1426a4aa38936)))))) (q (q (q (q (q (w 0xf8a542c70f0bd2 0x2a96213842508b2 0x1d4a553c4ab09a5 0x1ce42ba4aa98d36) (w 0xac6158808c9557 0x2ab614a81910119 0x1092557c2cb0609 0x74558c3af0762)) (q (w 0x2ad61ea86129567 0x1baa55bca8b1309 0x1c742784ab98d86 0xcbc48e4abb87de) (w 0x207e42c881e957b 0x1d4255fc6c10ef1 0x11843a84ac18e6a 0xd8c3b34ac388c6))) (q (q (w 0xaec34d86f0958b 0x19cc29a8750958f 0x2b2e349860e9593 0xbe2566c6a10c1d) (w 0x17943064acf841e 0x2b4e38c84f095a3 0x2b5619f8343122d 0x23256bc34311a1)) (q (w 0x23f256cc383070a 0x2b7619f8adb8656 0x72424885090ba5 0x1ce42244adf8ad6) (w 0x2af2571c73715c3 0xcac46d4ae58682 0x1da2574c8d715cf 0x1e444b74aeb8afe)))) (q (q (q (w 0x15c425484d295db 0x1312578c0fb15df 0x1c2c2774af38a86 0x165438c877a95eb) (w 0x21fa57cc78515ef 0xcac4af4afb863e 0x2bfe196897095fb 0x18e2580c653130d)) (q (w 0x10d2581c3ef0e3a 0x17a43074b05904a 0x2c2619688b6960f 0x2344585c331116d) (w 0x2c3e1f784f4961b 0x183253ac78714e9 0x12642774b1187aa 0x2c5635987649627))) (q (q (w 0xc1a58bc78f1551 0x1bdc3b44b1986da 0x100c04a83fe9637 0x2c7e24d84e2963b) (w 0x2c860cc85310b41 0x2c8e32f86610bfd 0x2c9604980910731 0xfbc55d870f0c71)) (q (w 0x1a2434c8ae0964f 0x1e8a570c7590eaa 0x8b45214b2990c6 0xc1c1828119045e) (w 0x2cb62eb86009657 0x2cbe37f84b70bfd 0x1e863d088230869 0x232598c4930119))))) (q (q (q (q (w 0x1bc215ac2c7056a 0x1cd455f4b338cb6 0x2cd63848778957f 0x2cde360823b0c69) (w 0x2ce602c83d70849 0x183259dc0fd09a9 0x2cfe3438b3d8bce 0x183a5a0c2b30119)) (q (w 0x12bc2754b43841a 0x17ac3194b458b1e 0x1a243734b478d7a 0x13ba5a5c6bf1693) (w 0xf743094b4d8246 0x192c3094b4f843e 0x135a5a8c5e507aa 0xf6c2684b538956))) (q (q (w 0x894108801c96ab 0x1f0442c880a96af 0xdee03e837b16b3 0x2b8a5adc55b16a5) (w 0x2d76570875308c2 0x2d7e02080430611 0x1c741f7864b0c71 0x70c4104b618bca)) (q (w 0x17943268b429043 0x2d8e37986009687 0x184a5b2c1110269 0x1ac1424b6787b2) (w 0xcb4153891916d3 0x8a43144b6b8732 0x10d43d6882896db 0x28243c78a1a8f5b)))) (q (q (q (w 0x28943ac81b71053 0x2dbe4d8873713ca 0xc61e9803108d9 0x5da5b8c2c30de1) (w 0x3841774b7388d6 0x1cd419a897296eb 0x2dde39a893911ee 0x2de650d879115c1)) (q (w 0x183a5bdc0e10985 0xcac4b94b7d8c9a 0x5c25c0c73516ff 0x2de44c64b8382ba) (w 0x2ddc51289391702 0x1cd44d8873713ca 0x1c2432c860e944b 0x2de615b828496ef))) (q (q (w 0x13125c0c1c702ed 0xef42624b85876e 0x2e262bb85ae970f 0x2e2e30186f90985) (w 0x3945c6c545170d 0x2e460db8134971f 0x17fa5c9c5ab0269 0x126c25f4b958bae)) (q (w 0x209e4138434972f 0xcbc47b8b6f16d5 0x131437c8b2f0ce6 0x25cc39080cd0986) (w 0x1cd44d889e515c6 0x234c169835d05f2 0xc4418e898d12ae 0x1cd44b9870d0632))))))) (q (q (q (q (q (q (w 0x2632597c3bd144a 0x85448c8319065a 0x289439a8973165e 0x195c50d4b2f8c8e) (w 0x2dae384821d0c1e 0x28925b7c6490c1d 0x284434f8b6b96d6 0x26c44f28ae3165e)) (q (w 0x119430a4a118e6a 0x2e6611182f8965f 0x13025cdc7911435 0xc645124b9d8936) (w 0x42c00b8268973f 0x9f43758031053a 0xc7417c874b16d2 0x1c3410a8ac70576))) (q (q (w 0x1a6451284b50e6e 0x26c44f28ae30916 0x1cd450889c50cb6 0xc419689188063) (w 0x2e7c4c689731436 0xd7418240318e6a 0x1a945b4410b85a6 0x28465708a1a938b)) (q (w 0x13420ccc19902b9 0x2b8638585d308b2 0x2842571c5d70c49 0x26c401889f3146e) (w 0x284639a89e50e6e 0x2daa3dec7bd00f9 0x28de50887490e6a 0x26325b5c1170269)))) (q (q (q (w 0x23dc4b98319065e 0xc44f98a25020a 0x2e7e0d785b4944b 0xc1a5d0c3e70c51) (w 0x1bf42604ba3822e 0x19cc30a4ba585de 0x2e9e2628747076e 0x290a5d4c3bd1729)) (q (w 0x13025d5c1150226 0x2e9e5d38bad8dea 0x28ea5d7c5430981 0x4ea2eec5dd0bbe) (w 0x1c4c17c4bb181c2 0x12142024bb389aa 0x2ede2ad8532976b 0x2ee625484f909a5))) (q (q (w 0x2bba5ddc57109a5 0xb2c1844bbd89f2 0x2f0633486ee977f 0x1442416c82d0869) (w 0x2f0e26b84d90952 0x13c427984af0b41 0x1c0434c8750978b 0x1c5c2f68714978f)) (q (w 0x1c5c36086329793 0x1d1c1768b629797 0x6ea5b1c543175e 0xc125e6c0e101ca) (w 0x217c4094bcf86b6 0x21843cf80089027 0x2f4e391876897a3 0x15e6250857909c1))))) (q (q (q (q (w 0x13ba5eac21f0c1d 0x28aa5ebc1110aee 0x21ec0464a2b92ba 0x2f6e2f28bca97b3) (w 0x18325eec11109dd 0x126c2724bdf8caa 0x2f8e37a84be97c3 0x2f9623e84770ddd)) (q (w 0x1a1c5f3c5e70c1d 0x2e725f5c65717d3 0x1c043be4bed81ca 0x174057477d8efe) (w 0x1dfe4d5844880bb 0x2fbe24d83e709c9 0x2325f8c1110341 0xac21c4c3870712))) (q (q (w 0xec420f42b18582 0xdf404642c1875e 0x1ac4534437d86fe 0x118422d841e86ff) (w 0x149c29284ea94d3 0x2fd6358876697e7 0x1bc423386690891 0x17943084bf78dde)) (q (w 0xcdc4ac46118432 0x2f3e1148bce97f3 0x12ee37c84bb0c05 0x12fc3a185f50dfd) (w 0x2d8e17684bb16c6 0x13042fe86f50e8d 0xb2c5b18a2f098a 0x13f457a877a96c7)))) (q (q (q (w 0x109a57ac7190b2a 0x1b143be4bfb809e 0x16ec0ea8a4715b2 0x2ffe03080ae97fb) (w 0x1bba600c1a30745 0x236a601c64f0d82 0x2352530c95d14c2 0xebc1f14c05869e)) (q (w 0xb061608bf687c7 0x259a5fbc69d0dd9 0x301e4b489730afe 0x19cc2fe861712d5) (w 0x7e437a83b70e8e 0x38451784c1098a 0x14d419b88b71276 0x1b0459a8bca9813))) (q (q (w 0x3840fc8ba4966b 0xc7c32d8c089817 0x303619b887a9813 0x1f23e0c8590f81) (w 0x303e1bc8b5996b2 0x13ca608c33712dd 0x3042609c71d07de 0x1c142794c099812)) (q (w 0xcdc46d44ed89da 0x2041c844f3869e 0x30245fc4c158106 0x305e35886e89813) (w 0x306634b82190c2d 0x1f7260dc71d14d9 0x6ec3eec7bb10c2 0x1c1c27a41bb80fa)))))) (q (q (q (q (q (w 0x22542bb84ec983b 0x2d8e3238b62983f 0x2fe23eec7dd00f9 0x195c6084c21863e) (w 0x1bd43a386730c2e 0xedc5d281f90982 0xcdc45b80e1098a 0x24ec5b1896b1842)) (q (w 0x302419b895f12d2 0x1b043744b638a6a 0x12ec25f4c238f16 0x161c2c28a78984b) (w 0x30a619b893a984f 0xef44b585e7174d 0x3845d284c503f2 0xcdc4b188b714c2))) (q (q (w 0x2946528815f0a6a 0x19cc30b865711e5 0xedc1de874711de 0x130426281f90dea) (w 0x22bc47180e1174a 0x30245b18a51069e 0x185a471c5351842 0x3845d24a518d2e)) (q (w 0x116c23386ec96c7 0x302618a8bf8974f 0x1e5460848e391c6 0x2f664b18bd89857) (w 0x12c456871b0619 0x11a41404c2d8092 0x14943bd4c2f88ce 0x15dc2754c318a52)))) (q (q (q (w 0x209443188549867 0xe3261ac4350d72 0x1f5a1c6c38f0112 0xe3e0a880090f4e) (w 0x213a3d3c26503ed 0x242f187b1101a 0xafc157808c8bc7 0x10d43598232855f)) (q (w 0x217c43187ed104a 0x152c2c48847108a 0x1ec614881dd0a7a 0x209624884fd0b91) (w 0x2144341484f8b2a 0x1a0e21a882310c2 0x81c3cf88610fc1 0x1c8c3a3479f8012))) (q (q (w 0x214637d86009047 0x2ab261bc7090c69 0x150c5d240a98152 0x30e632b896a955b) (w 0xffa61dc33712d1 0x150c3a34c3d877a 0xcdc4118972987f 0x56400e4c418a86)) (q (w 0x310e13182610892 0x2d5c622c26504f9 0x55c0aa8449003a 0x311e0668a2e96af) (w 0xdd4183818717a5 0x312e19b89729893 0x2d5e5ab8c430119 0x30fa621c33712c5))))) (q (q (q (q (w 0x310461d4c4d8e46 0x30e661c86e89877 0x2ab42628c110bfa 0x22dc4b480e10a86) (w 0x1d9c35883370ce6 0xd6c6258c3b0e46 0x3106134827a9877 0x4340fc8447001e)) (q (w 0x30c4b48aad02ba 0x5cc0bb8337019a 0x2b641c2838300ce 0x30ea627c4b505d2) (w 0x2fe46108c4f073e 0x3045694c3b91c6 0x4343cb851307e6 0x5c432b864d0cb2))) (q (q (w 0x19c0348b570c2e 0x2da4142827d12d6 0x30fc4b386730bfa 0x126437a849b076e) (w 0x2ab45d784c503f2 0x22dc4b480e10a86 0x30ec1d1833712ba 0x238c25a873f05d2)) (q (w 0x30e24aecc2117f2 0x131441183bd0ce6 0x257c0708a2f0f62 0x2d7c2d3895b116e) (w 0x11d435882cb1892 0x124428784db066e 0x2f4c2bb85cd0b9e 0xc1462587230ece)))) (q (q (q (w 0xe7c60882cb096a 0x85c620439f86b6 0x5740868447001e 0x19c0b981770186) (w 0xe7c56c83850706 0x221cfc4b505d2 0x30ac1d147a38f46 0x2fe4471839f17f2)) (q (w 0xe7e614895d1842 0xe7a3d8c7030c29 0x2d641bb439f9886 0xe7e604839e86ef) (w 0x25760048b290f99 0x138a3e0c7c100f9 0x18ca569c49b022e 0x1732594c71d07de))) (q (q (w 0x19144af4b578b2a 0xe7c2794b5992da 0x31e02480c6873f 0x2892590c47b1641) (w 0xec41f94a258e6a 0x1b3623e86cc87e7 0xfd21f8c3b107e1 0x11ec2d143f58762)) (q (w 0x167e23d859e8b47 0x1b2a2d2c47b0b49 0xebc1f046cb88fa 0x168623d85a087c3) (w 0x293211fc04b047d 0x12409542998532 0x4a602481288257 0x19224bc477092d)))))))) (q (q (q (q (q (q (q (w 0xebc1ef4065808e 0x476020811c87bf 0x122208fc041023d 0x1141f4448988de) (w 0xfae02283ea87d3 0x1521f6c04507d9 0xfc02b4055807e 0xf261d383c880af)) (q (w 0x162a1e6c3a70799 0x11cc2c4458b88e6 0x1636239858c8b13 0xf2a35cc4750d71) (w 0x11bc24343cb874e 0x1aee23a86ba890f 0x8ca253c3ab094d 0x10c11842338086))) (q (q (w 0x293632a8aa08463 0x2b3a550c2d31631 0x19045964acf85be 0x2d2e3c18b4a9633) (w 0x2eda59cc5071671 0x258c5304bb78956 0x1846326861094c3 0x2b82593c71d164d)) (q (w 0xfc52b4ae18ac2 0x2a965588aa494af 0x2d72542c3b51509 0xeb42ee4ab1875e) (w 0x2d7623a8c348bbb 0x2eaa5fec79517f9 0x2f941604bab8082 0x1eae3d580088583)))) (q (q (q (w 0x1f2004c7af0011 0x1eec03e47af8f7e 0x1f63e1807c8f77 0x129a21ac82b0869) (w 0x20e425347bf906e 0x129e41a84a68f87 0x210a40cc8611031 0x21843dd482b90c2)) (q (w 0x1f2643187c88f77 0x2042400c8631001 0x218c41e481190c6 0x1e8e43187a2906b) (w 0x207241bc8631609 0x217c3e7481d90be 0x1f8e42f87e28f9f 0x129a3f6c85f0fd9))) (q (q (w 0x21643f244a790be 0x205642c88148fcb 0x223d5c8590f55 0x212c03e40099096) (w 0x10d6425843480fb 0x1f4a3dcc80d0f71 0x20343ed47d3901a 0x1fa640687e88fb7)) (q (w 0x1fda3f8c80d0fe1 0x20343fe47f7901a 0x201e40688068ffb 0x721dac3b50039) (w 0x10e400e43af875e 0xece1d9801c8873 0x721d2c3a50039 0x110c00e43b18762))))) (q (q (q (q (w 0x2036440801c8887 0x7241cc9930039 0x240c00e483d9322 0x212e4d8801c9087) (w 0x7242cc9a30039 0x269c00e485f91c2 0x218e4cd801c90c3 0x72440c9230039)) (q (w 0x250400e48e192ee 0x22f645e801c9207 0x72491c9af0039 0x26ac00e4941933e) (w 0x6600c8448803b 0x1122008c0110891 0x2214224401b8036 0xfa61d483e88893))) (q (q (w 0xfb21f5c3a907d5 0x11c41f443ed8752 0xfae23883ea87d3 0xfca1f6c47107d9) (w 0x11e41f843f388f2 0xfd623c83f487e3 0xe9214cc04b0531 0x1341d843a59106)) (q (w 0x203601e880c8763 0x112241cc88b1071 0x1ce45db4449911a 0x20f6444883c910b) (w 0x212a421c86f1085 0x227442c484b915a 0x217e435885e90b3 0x218a430c8a110c1)))) (q (q (q (w 0x22444cb4863912a 0x2206439888090d7 0x240a446c87f11c1 0x219c45e489190ee) (w 0x23864548922917b 0x7244cc8991281 0x64446401d914a 0x209c33d82069207)) (q (w 0x248e5e887a90fc2 0x21aa4a0c3af09ad 0x1c0c31d49778032 0xb2c18346378c6e) (w 0x264e38984d69323 0x1bfa4cbc70b09a9 0x1eb43df8a330bb6 0x266e2bd857f105a))) (q (q (w 0x267e233846309ad 0x268e16782d10f51 0xfca4d3c5e70e29 0x26ae27684ef0e3a) (w 0xe961d288391485 0x26be36385eb0ce1 0xc2408882490295 0x50c12a49b18452)) (q (w 0x290e38584d28287 0x2c1638b86c70c65 0x2ede197834511f9 0x184c307846307bd) (w 0x235419688da9813 0x1f141f64c11976e 0xefc26247c588e2 0x30a63eb81509843)))))) (q (q (q (q (q (w 0x25da615c5770b61 0x15dc58949778036 0x6c00c885e9627 0x6c00c8a80986b) (w 0x1cdc39c86a51873 0x22f261dc7550eb2 0x13aa620c01b0032 0x6c4214c438e1e)) (q (w 0x1a940084c498032 0x1d543ac87370e72 0x243fa825c989f 0x31460888aa08feb) (w 0x238261dcc4f1875 0x216c35c4c5385be 0xa343328c5580fa 0xa3639787670652))) (q (q (w 0x5442c487db1099 0x258c61d4c578a42 0x316656989669877 0x25f4627801b1205) (w 0x1ce43ac86a50d22 0x4444649038eaa 0x220262dc01b0032 0x317600d80190022)) (q (w 0x1d5434486990e72 0x130262fc9290eb2 0x6442c4c61893e 0x31260088c4898c7) (w 0x319648489150d32 0x319e24f8113017d 0x31a62bd858314f1 0x30e2635c69b0eb1)))) (q (q (q (w 0x16ac2624c398022 0x31be1de8b8a98db 0xfaa638c5d70c51 0x31a2639c7af103a) (w 0x20b263ac4850902 0x28cc63bc5370a82 0x18e415086ca98f3 0x89c5b34c7b8c66)) (q (w 0x31f63978aea96cf 0x31fe06d85450981 0x6c00880191121 0xef42034891928e) (w 0x31764948c5c9903 0x320e397835f15d5 0x321634f868d18b9 0x321e24387a1105d))) (q (q (w 0x32261b283670f5d 0x322e020803f026d 0x31fa61ac0111869 0x25f462d4c8d8936) (w 0x25de008897698b7 0x323e39b868d0ead 0x1832648c04f0275 0x2f7a649c3d10c96)) (q (w 0xdc43b44bdf87a2 0x127429b84c0992b 0x32661af8768992f 0x325264dc6b10c69) (w 0x1bfa64ac72f0b06 0x1d9264ec3ab075a 0xe3a64fc47508e6 0x1f740de4ca18172))))) (q (q (q (q (w 0x5f40bf8768837b 0x130c22983ca8fbb 0x203c3d1849f0982 0x3282651c7bb0f7a) (w 0x257408f4ca18a42 0x329624d849f12bb 0x127429b857b0a45 0x329e2bf811e8a47)) (q (w 0x32a624e85170981 0x32ae0d381870269 0x1d5a656c8450b11 0x1e1c48f4caf8d42) (w 0x1e1c5cd4cb19272 0x26343c189889737 0x1e3c4ed4cb39736 0xe9c2614cb5939e))) (q (q (w 0x32a42c44cb78756 0x1e4c3c88a049973 0x32f63d187ea9977 0x2a8c26084530aa1) (w 0x20ec42485890936 0x20ee65487bb0f82 0x21263d688410aa1 0x32a626084530985)) (q (w 0x32fe23784730b65 0x33061d983b50e29 0x1312661c6a11419 0x2812662c44f089a) (w 0x20a4663c7850f06 0x10401f81389053 0x332e29b85b09993 0x333664e82d3127d)))) (q (q (q (w 0x22f2667c28b0ecd 0x2122668c0f10202 0x2da400d48499952 0x1ce46204cd3841e) (w 0x4ea620c8c30e6e 0x61409a4cd58366 0x3c40808a8099af 0xdd41b987bc99b3)) (q (w 0x240e48188fe99b7 0x337639b873918b9 0x337e48a86931221 0x330a670c4910b9d) (w 0x1a4c4984cc38d36 0x446314ce3926a 0x28344ea86990036 0x1dfe4ee877e93ab))) (q (q (w 0x1dfa631c6930d3e 0x173a672c69b0d4a 0x1a644c44ce7891a 0x318c4ea4ce998b6) (w 0x1cdc39c8c5a93ab 0x33b6349875099d7 0x1cdc46180111881 0x27244bb4c418e72)) (q (w 0x2726131827c92ef 0x2382677c6b11651 0x278400d80110032 0x33ce1b5830699e3) (w 0x335267ac5e90c29 0x1c745874cd5964a 0x33de2578714961f 0x274c4d0889b14f1))))))) (q (q (q (q (q (q (w 0x1794325860e99f3 0x33f65af887499f7 0x33fe1d583a7097d 0x340623784730b59) (w 0x12fa681c6b50ecd 0xb7c00e4d05893a 0x214a683c2f905c2 0xdb41944d09886a)) (q (w 0x34361b687669a17 0x343e1988337123d 0x18d2688c2d31a15 0x344e38f85ed047a) (w 0x1e2c4b48c4d12e5 0xaf41cf4d158f2a 0x21a446f8a789a2f 0x209c2ed87a89a33))) (q (q (w 0x1afc39d87769a37 0xb4c08a8cf29a3b 0x347e2ec85fe99e7 0x1bfa690c28b16b9) (w 0xb6e16d8d23893e 0x349608080f110d5 0x16c2693c2f70509 0x31620bdc17b030e)) (q (w 0x130a62cc5770b2a 0x17945224d29893e 0x34b603781769a57 0x34be25982e10e29) (w 0x34c634a86871871 0xda61b583690f5d 0x1bfa1b5c36d18f9 0x3c417c4d338cc2)))) (q (q (q (w 0x34de2f48a449a6b 0x34e62ff86f9097d 0x189269dc57f0ec9 0xd8c3b44d3d8d62) (w 0x350638784d49a7f 0x184a6a1c59514b9 0x2fda6a2c3d51a82 0x1e8a5fbc2bf091e)) (q (w 0x28ea6a3c2d505ae 0x1d9a6a4c4a10946 0x11845214d4b8dee 0xe41f04d4d932e) (w 0x13446a8c4d31a9f 0x355624884289aa7 0xfa46abc81d104d 0xb2c1b183069ab3))) (q (q (w 0x357639789709ab7 0xbba5a0c2c51681 0xcc448e4d5f8406 0x25526b1c3431ac3) (w 0x13526b2c93b0e52 0x195c5654d678a0e 0x35ae60385b09ad3 0x33b26b6c56d1871)) (q (w 0x1c4c2694d6f9422 0x25bc2f28d689ae3 0x15dc4d54d7396b2 0x179431c4d758222) (w 0x1a3434f8c389aef 0x34f43bb4d7992c6 0x1d4c2ab8d789a7b 0x159c3ac4d7b8eaa))))) (q (q (q (q (w 0x1ce439b8d791872 0x18326bdc9631af6 0x1a4c3a98ab10e12 0x35fe0d781349afb) (w 0x35b64b1855b1ad9 0x36063a987590e6e 0x35b26c1c7390ea9 0x36166c08c3b0d22)) (q (w 0x30e26c3c7371871 0x1d6439c87370ace 0x30e26c4c9630ea6 0x1cdc3a94d8b8abe) (w 0x15cc6bc8c391b1b 0x35e26c7c9630abe 0x363c3aa87590e72 0x157c2b98d869b1f))) (q (q (w 0x361e4b187590ea6 0x30e26c8c70b0ea5 0x1a2434c8d6d1b06 0x16b26c0c9631b02) (w 0x30ec47e4d938afe 0x1ce42ad87549b2b 0x36661f386249b2f 0x45c5d186fd09c5)) (q (w 0x36761eb8b3a9b37 0x134a6cfc72d0ec9 0x17ac38a4da18ab6 0x369637c86249b47) (w 0x13426d3c72d14f1 0x2c6c1824da98952 0x8ec49d83631b57 0x126c2704dad8452)))) (q (q (q (w 0x369e3958da69b5f 0x13ac0ce80c10251 0x1c243074db189e2 0x1b7c3ab4db38eae) (w 0xc4448e4db58eaa 0xedc2ff4db795ba 0x36ee37987469b73 0x2a026dec1af149d)) (q (w 0x9a26dfc0f30206 0x1a4142827b0cda 0x3845d74dc1842e 0x126c5d74dc38936) (w 0xf5c2568a809b8b 0x236c6df84d909a6 0x29e26dfc5350a92 0x17fa6e3c36506ce))) (q (q (w 0x15dc69e4dc99b76 0x372e38284d49a7b 0x37362f285e9047d 0x373e06880df0f45) (w 0xbe25f7c11717dd 0x13926e8c71119b2 0x150c2d84dd38dfa 0xb845404dd5836e)) (q (w 0x1bf41844dd785be 0x376608b83e709ca 0x139a2c5c8450b15 0x18dc4b64ddb87ce) (w 0x1ac418482290c46 0x139c69d86fd07ca 0x377e08b8ddd89c6 0x108a6f0c65712dd)))))) (q (q (q (q (q (w 0x196c3774de380c2 0x34c64b18d309bcb 0x16ca6f3c1570a65 0x1de26f4c0950122) (w 0x1b0438b8777033e 0x16543c487769bd7 0x2f6e3248bda9bdb 0x305a6f7c5731871)) (q (w 0x257c60bc6670cb6 0xf0c2fe8a33105a 0x1be424f849d077a 0x130426282570dea) (w 0x31ac34d853504fa 0x28bc0fc81fd12de 0x21e44ad89611abe 0xb2c6c2896501b6))) (q (q (w 0x37c61a08959056e 0x2cc26f9c3191239 0x25ba598cc031bd6 0x258c323896b1afa) (w 0xd346f94df58c7e 0x358c52288fc9bef 0x8643074df9868e 0x23f26fdc5e50d2e)) (q (w 0x25646fd8dfd9bee 0x25ac4b785e51bf2 0x18fc4af8b590c8e 0x1e5424886ee96b3) (w 0x5bc234806e9bff 0x11fc55c4e0182e2 0x6fc0e585b5011a 0x13cc1cf85430346)))) (q (q (q (w 0x25a4588891d12ca 0xaf45268697148a 0x258c43d85e51bfa 0xc5414c4a4d8726) (w 0x294413e841704aa 0xb0c34b82190dd6 0x1bc420b8a989573 0x1b34134878b03de)) (q (w 0x294413e866f053a 0x23f434b82191572 0x18fc52682c31bee 0xfbc51f41ef96b2) (w 0x301c046818f0e3a 0x124424983a31872 0x258c43d86db0916 0x15dc36086c30d7a))) (q (q (w 0x13ac27c8964947f 0x150c38e83ef095e 0x208c61c8969180e 0xe8c339869d148e) (w 0x25cc4b1887b0de2 0x13e452e4a4d8aee 0xc6448e839f12ca 0x301c38e83ef0742)) (q (w 0xd6c51f8a4d0f2a 0x1c8c3b287670aee 0x1af436186c112e6 0xb0c1c9887b0d62) (w 0x13e42f68dbe947f 0x377c49d4a4d9652 0x2ae618f8315116e 0x25945268967180e))))) (q (q (q (q (w 0x25cc68a88230e46 0x1bbc375878b0ce6 0x29361618dff12d2 0x2ae6391857f1571) (w 0x1e2c5158ad90ef1 0xe7c48e4a2b8e2e 0x13e40c789650632 0x2342cd84eb09ea)) (q (w 0x1c3c2f582391872 0x1c741f78b290c6e 0x28ac4b98ab912ce 0x25a4526848b0926) (w 0x258c43d8a3f1bfe 0x25b46fe82c30726 0x18fc0f7896b0c82 0x34dc6e841ef96b2))) (q (q (w 0xd2446d8d631bf2 0x95251fc34711fa 0x375c6e0805b0472 0x293610a8cd905f2) (w 0x259c4b484fd164d 0x4ec0888117036e 0xbe402780cd026e 0x293411b82df04aa)) (q (w 0x1c8c5624a4d842a 0x1904526896c9573 0x24ec45b8a3f12d6 0x85415d8311063a) (w 0x236c6b18b590c7e 0x25641a388fd0692 0x2c9a0f7c96f03de 0x2b1c6fa895f083a)))) (q (q (q (w 0x45c4b3896f0f22 0xc5449d82550222 0x18fc15b831f116e 0x25a40da87c0883b) (w 0xe8c1ab8793100a 0xd6c0d1817d01b2 0xc1c09c8137051e 0x22dc165841d0612)) (q (w 0xc5418f804f1276 0x18fc43c896104aa 0xadc13581ef12e2 0x157c036441d92b2) (w 0x1af43618c39136a 0x122c2498c3b0dd2 0x257c3c8869b158e 0x85c4b5864712de))) (q (q (w 0x258c15b841d0432 0x25640f789710c7e 0x259427c8b26883b 0x28bc08b80e112ce) (w 0xd6c0cd893b1322 0x22dc0df83a3062a 0x301c6d74a3f863e 0xf941f7896512ce)) (q (w 0x1b0c31b8a2b1b02 0x122c2488493011a 0x3052515c96310f6 0x2f640e583a3062a) (w 0x28ac3778c030d86 0x257c4b782c3147e 0x138a515c63f1bea 0x28fe08b8ddd0dea))))))))) (q (q (q (q (q (q (q (q (w 0x25aa526c0cd1a59 0x2bb46c78a2b03fe 0x107447e834b11b6 0x37cc4ac81ef12e2) (w 0x1ffc1ab441d92b2 0x7f42fd8bd1152e 0x3845178d5f03fe 0x36044b245fb8596)) (q (w 0x25a445b81130bf6 0xb0c1d18a47063e 0x21e44ad896f0f22 0x25644b8896310f6) (w 0x2040df8a4c8bf7 0x2ca44b385a31546 0x1e4c3c385330d96 0x236c6c7855f02b2))) (q (q (w 0x2594540834b0966 0xedc1ec88fd0e72 0x1a3434f8d7916a2 0x183c6b986130d42) (w 0x9042f2863f1ad2 0xc241ad85fb12d6 0xc6448e82cb155e 0x8e411b823b1276)) (q (w 0x7bc4b8841d0452 0x1e446be43d992b2 0x25b4320896f12d6 0x18fc4b1895907b2) (w 0x362a1ecc1ef12e2 0x2da46b48db30bce 0x2b7446d82190576 0x107634989630682)))) (q (q (q (w 0xbe44b280cd0989 0x179c29a8d6d076e 0x35a46d986170e22 0x1a4c20e891d043a) (w 0x7bc4b8863f12de 0xd8c49d441d87b2 0x1ac411d85a38ece 0x1c741f78b290c72)) (q (w 0x17ee37a849b12ce 0x18e436d82430845 0x90e38e83ef1652 0x121c1f58819105d) (w 0x16c42d684e10372 0xf0c1218967180e 0x25bc2fd84bf076e 0x25cc4b4896d12be))) (q (q (w 0xd0410a891c8487 0x25942b888db1822 0x1e0c3c785350486 0x6c46b5424392de) (w 0x15c435e88db1652 0x25a43c185351ada 0xc7445b47ff8f1e 0xd0463f891d1033)) (q (w 0x13841f2863690f7 0x2ca44b38c071b5a 0x236c2af8c390d7a 0x1ffc4b285fb10f6) (w 0x1e3c3c1896912e6 0x25b44af896f12c6 0x1d4c6c48aaa8bf7 0x25bc2fd8d811b0e))))) (q (q (q (q (w 0xa141218ac68bf7 0x11a42b98c110576 0x90e4b785fb08b6 0x1bac35883110b45) (w 0x30441a082bb123a 0xaec5b445a391b6 0x1d9c11b8c9a8bf7 0x24ec17c836319b2)) (q (w 0x17ec56e8db7123a 0x18d41b18bf48fff 0x21ee18882411276 0x1ac37586c31369) (w 0x21ec48e8add0576 0x30e424585a30ffe 0x1c8439c873712e6 0x1d5c3c1870d0e02))) (q (q (w 0x25bc4b182430eb2 0x37ba121c96d12be 0x168a3ffc9630abe 0xbe423f80cd175a) (w 0x6c448e85b5042a 0x1ffc46d8c110682 0x14d44b2896912e6 0x1d5c6b6878f0f06)) (q (w 0x1c2438885eb0ea6 0x90e4b6896f0486 0x18dc21483ef0a19 0xbe45ad8241049a) (w 0x17b43028cd9076e 0x168e18e85d50e22 0x2ca44b38c07147d 0x6dc1cc82710b46)))) (q (q (q (w 0x22dc4b4897306c6 0x1e0c36886e11276 0x1d54188831d0f1e 0x30e448e87ff0e72) (w 0x1a2447e8add1822 0x90c339869b0d32 0x25b44af896f12c6 0x10744b586470c82)) (q (w 0x18fc0f7897107b2 0x1af42f5863483df 0x1af42f58b288487 0x9ec345826887b3) (w 0x1a643ab441d850a 0x192469545a38ae6 0x21ee3248ad08dc3 0x28ae39a87830ea9))) (q (q (w 0x2afa51fc1fd0f51 0x2f2a523c7830e2e 0xa243134a4d8ca2 0x203c1e44aab8516) (w 0x361447e4ac597a2 0xad41c18b3096b3 0x1cd46f58717157e 0x5840b285b4957f)) (q (w 0x2cc629a875882c3 0xd045b4c31f12b1 0x301e2ec8d1a97eb 0x256260ac5350b69) (w 0x1bfa61dc341062a 0x345641387bf0e56 0x14ee29d857b0b61 0x30ec49d8aed1be1)))))) (q (q (q (q (q (w 0xd2c47e8bf5116e 0xd3c4b8834112b2 0x130c37c85fe97eb 0x346e5d687469877) (w 0x3302695c68b1889 0x64008844905ce 0x6400881089a5b 0x12cc06185329ad7)) (q (w 0x34b600d8d2c8967 0x33da597c46b165d 0x29d267bc73d0e32 0xfbc31d4d6d8d42) (w 0x354a31dc71d0ca6 0x35ce25484f70ac6 0x30d26bcc79114f9 0xec431c48e791ce))) (q (q (w 0x30d62f2821f041a 0x361607280d91189 0xf8a171c2e30761 0x1cf43bd4d87805e) (w 0x13dc5394d898b22 0x3ec28384d894e7 0x18d4208863c9b17 0x1d4c38486149b1f)) (q (w 0x1dda558c6931562 0x22326d6c47d08f6 0x160c3b44db785c2 0x374666d87bd1b7f) (w 0x134c26880f5075d 0x377e1f784249bbb 0xf8a6f7c6b10c6d 0x37d62118df188c6)))) (q (q (q (w 0x2b2a6fcc5350ea9 0x1adc3b34acb843a 0xcec47c436586ca 0xccc48b4dfd866e) (w 0x37f66fe89371bff 0x380e0d785490b69 0x1354269846107c1 0x82c10d83b29c0b)) (q (w 0x38262ac85329c0f 0x13d2705c7230ec9 0x1bd42704e0d9642 0x28ea707c57f15d6) (w 0x2e82708c3bb0782 0x16d25d0c6430bae 0x31c2709c4850372 0x8dc31a4c718c86))) (q (q (w 0x36c5c64e158bda 0x38662b987589c2f 0x134c01c80c10769 0x1341f84e1b89a2) (w 0x387629a8b8687e3 0x35da70fc68d0ea5 0x3cc4404d778c9a 0x196459e4e218206)) (q (w 0x1c843ab4b3d87aa 0x15fc2bd8d589c47 0x13d420884ee9ab3 0x8ec38f8d769c4b) (w 0x38a6381860e9c4f 0x1d626d2cda509c9 0x644254e2b8d22 0x6a716c9e50036))))) (q (q (q (q (w 0x35fa717c5550ac2 0x1a443a94d7f822e 0x38ce1ae89909c63 0x180a71ac3d509a9) (w 0x38de2eb8643077a 0x38b64f280111c59 0xfca622c2111889 0x1341fa43f3809a)) (q (w 0x30e64b18c3887eb 0x2c12624c9091891 0x1e446354b058bd6 0x26be39d89ae9c73) (w 0x318a661ccc319bd 0x1a446724cdf8d1a 0x334607c8cd099cb 0x21ea692c1051a49))) (q (q (w 0x193c1ec487b8d26 0x31966728c6487b3 0x2f7a3e2c0450f89 0x17946494bdf8d2a) (w 0x148e39685229927 0x2dba69ac2e11a69 0x1c646f64b6f8bca 0x2ea63218ba89bdb)) (q (w 0x319a622c68f1889 0x1c5c59a4c6785ae 0x17ee34e85fa966b 0x30d26fbc33b1bed) (w 0x239468c4c358c9a 0x32960208ca49a33 0x2afa6a4c3ab1a91 0x3c6e04abf8f06)))) (q (q (q (w 0x2b161d38ac49b83 0x386a6fdc6491bf5 0x11cc6ac4e1b8e1e 0x31a62398c689ab3) (w 0x309a1d2c80d0749 0x11cc63a4c2788e6 0x38461d38e1098eb 0x328a41dc4731075)) (q (w 0x11cc4cd4ca3996e 0x1a9c21e86ae9337 0x11e423e86368d4f 0x12c02686368d5f) (w 0x1cec39e8c389c77 0x29ce2548a729c7b 0x3292633c0d118cd 0xea46ac4ca58756))) (q (q (w 0x266e64e899a9ab3 0x284471fc55b0ea1 0xf542838d409c83 0x35043064e439622) (w 0x391e387860c9c8b 0x392634e868b19e1 0x33c264dc2291935 0x24ea725c6950d0e)) (q (w 0x1d4a726c36306be 0x1a244484e4f8d12 0x1d4c2d1855f1ca3 0x39563c887551ca7) (w 0x395272bc55f0ea9 0x38642af88910e6e 0x395a72ac7910eb2 0x1a244488e578e72))))))) (q (q (q (q (q (q (w 0x39563c88e550d32 0xcdc72cc3191235 0x395672a89551276 0x2d8a72dc24f0dd1) (w 0x1dea72ec1f90a6a 0x1f442d4e5f8e12 0x398e6eb82f89cc3 0x39963b482930ec9)) (q (w 0x1df2733c0690509 0x264c17c4e698d7e 0x39b634487589cd7 0x30ea737c2c30745) (w 0x39ce3238e71877a 0x9ea73ac65704a9 0x5a46934e778536 0x2f0c32a8e469a4f))) (q (q (w 0xfcc27a4e4789ae 0x1bbc22e86e89cf3 0x39f61ee89929cf7 0x189273fc26104f5) (w 0x12642604e819ab2 0x15ac01887549d07 0x395672a89529d0b 0x1302743c0d118c1)) (q (w 0x21441774e8981c2 0x3a3632c83de9d17 0x1c3c25586150c1e 0x1a8439c87569d1f) (w 0x156c2b688909d23 0x3a561b683049d27 0x5c40ba809f00dd 0x2a5654a82f89d2f)))) (q (q (q (w 0x3a663a984670ea9 0x3a6e1e7856f09a1 0x295274ec6a30035 0x1a4400d4e9f841e) (w 0x2b5c4594ea18d4a 0xb2c5d14ad7836e 0x3a763478e9c9d47 0x2baa56bcad70731)) (q (w 0x7e43004ea58e46 0x3a9e140827b0ce6 0x1e8a754c3431279 0x1da2755ccff01aa) (w 0x1bec1824bd797ae 0x3abe24d8a269d5b 0x25fa758c59507e1 0x1bdc1824eb391c6))) (q (q (w 0x83410486a89d6b 0x15cc2af801a9d6f 0x3aee19889629d73 0x1aba74ac2d31d29) (w 0x44c18446af8ca2 0xd1c4be4ebd85ae 0x175c0ff86009d7f 0x3b0418c89289d83)) (q (w 0x11dc23e8d790c7e 0x1abe35789d90ce6 0x3b064b1832d12f9 0x3b0e0ff83111251) (w 0x36b639a87831b59 0x11044ea86af1d81 0x24a2357c9dd087e 0x278475f8319069a))))) (q (q (q (q (w 0x1abe48486af1212 0x3afe16583630609 0x2f92760c3931d81 0x2422125c24b048a) (w 0x92c4ee4be59d82 0x37dc4f0424b8d5e 0x2422760c9090f22 0x30e2762c97d068e)) (q (w 0x251c1b1830505a6 0x25f421f8441086e 0x2c644ec4ec793ca 0x8a4763823b1d86) (w 0x3b144f089d50f06 0x2424339843f0882 0x2774357824b1d82 0x1abe19b8c388497))) (q (q (w 0x339472484370882 0x27664ee843f0496 0x258c198831912f9 0x339472489d91252) (w 0x92e4ee824b087e 0x1abe18c86af1251 0x181a4ecc11109e9 0x85c7334ec1877a)) (q (w 0x110421b86ae9ccf 0x1e444f0897d087e 0x11f44be82c30dda 0x1abe12589dd08ee) (w 0x1eca484c2bb1211 0x3aec3574ec38372 0x310e621863c9d77 0xd8c4f287890ef9)))) (q (q (q (w 0x3b1623d847d06b6 0x1aba763c32d1871 0x1c6c6d64be597ca 0x3b261cb87689b5b) (w 0x30e2765c0e11721 0xc444948ecd8656 0x3b3e21f8441086e 0x10fc2208ecd0d5d)) (q (w 0x1e0c3be4ecd886e 0x11f41ad836313ca 0x2a8461c4ed188f6 0x196c28984ed0222) (w 0x110423d84370ae2 0x27344a38479087e 0x30e2769c9d10afe 0x3b5e4738ed5865e))) (q (q (w 0x1d5c29a85b11da6 0x279421f8441086e 0xe6415386ed0f06 0x3b444e888c3036e) (w 0x11dc125847d128e 0x27645504ed393ba 0x1c845758963139a 0x3b4c4e6c70b0e02)) (q (w 0xa9c376878313ca 0x11f446181b70732 0x92c23c847708f6 0x27744a38ed113a2) (w 0x11e423d89cc9187 0x9a410a827c88f3 0xcbc47380f9159e 0x22c220843712c6)))))) (q (q (q (q (q (w 0x11e43a986e5087e 0x251c76889d10496 0x1e0c3a9408b93ba 0x22c4f2873508f3) (w 0x3b3c76689291186 0x2784357824b17ca 0x3b5a045c9dd1d76 0xe640d185cf0ad6)) (q (w 0x11ec21b89471d8a 0x1bb4153843f0882 0x92c23e89dd0f1e 0x15ac47348c388ee) (w 0xe640d1832f0b9e 0x11dc23d843706be 0x1d6223dc43f0882 0x11ec61c49298ad6))) (q (q (w 0x10dc4618dad13ca 0x1bb4153843f0882 0x92c23e89dd0f1e 0x3aec4f0808b08ee) (w 0xcb4484408b8d5e 0x1b9c3c8897d12c6 0x277423b847d0dd6 0x2782045c08b0496)) (q (w 0x35a2045c08b1d76 0x444273424b843a 0x10fe2ed81e8886f 0x1106080806902e9) (w 0x81223bc3e709c1 0xe7a23dc0090fce 0x2d94276447d856e 0x230e01d83e08d5f)))) (q (q (q (w 0x295a484c3b70845 0xef45bd4947804a 0x156c2b688e692c7 0x1574678497d8ae2) (w 0x27364f888f50ade 0x113e2d8844f0b65 0x28624e8c3d509b1 0x276666189170d2e)) (q (w 0x2776223855b1399 0x353a4f0c4f9143d 0x279626884d31586 0xe6268803909a5) (w 0x954017802d09b1 0xd3447f402d842e 0x572017cad51316 0x85e0b781770a56))) (q (q (w 0x14ae2af86911c59 0x377a5f2cea912a9 0x28a26a7c05b07a6 0x22c0464a298116) (w 0x20860458820811b 0x2f1215ac08b0569 0x22c1574bc58116 0x2ff60458bfc855f)) (q (w 0xe2256cc08b15b1 0x22c05443898116 0xdf6045837c8153 0x313a00dc08b0035) (w 0x22c00c4c4f8116 0x4604580108033 0x2d02669c08b19a5 0x22c6be4b418116))))) (q (q (q (q (w 0x2afe0458abe9afb 0x35aa696c08b1a59 0x22c5584d6b8116 0x36b60458e2e9563) (w 0x3a826efc08b1d39 0x22c1584e2f8116 0x22e0458eb88563 0x15944f0c4a913c1)) (q (w 0x1d2c52189f29d3b 0x16323a5c031144a 0x1632750c5b50a2e 0x132430a4ea9909a) (w 0x15b462d44c98e1e 0x3aee39d8cf09d73 0x184a762c6c10c69 0x4e2766c5e50432))) (q (q (w 0x15ac4744ecf830a 0x284453b4ed193d2 0x3b5e362808c9da7 0x3b66024804d09e1) (w 0x33a276dc78319d9 0x20f2674c9890d12 0x193c5e54edd8036 0x1b0432786e69dbf)) (q (w 0x1e143c48a189dc3 0x3b962488ee09dc7 0x185a773c6c11bd9 0x1c52774c3db0d46) (w 0x1e1c53b4eeb8bd2 0x6c00888609ddb 0x6c1d74eef8032 0x3bce2248ef18032)))) (q (q (q (w 0x16b277ac3dd07b6 0x6c44c4ef7890e 0x218a77cc0190022 0x3bee00880190036) (w 0x2b8277ec4fd0ba1 0x35ac26a4ae189ee 0x641d88a5c9ad7 0x158427b8dad0022)) (q (w 0xb8e17282e29b5b 0xb9625484f91d35 0x5d40c7809f03b1 0x25f44e64e9b82e2) (w 0xb8c6bb4eff896a 0x15b477c42e38476 0x2d3c17187149aef 0x135a171c64d0bca))) (q (q (w 0x2372780c4d30816 0x2242781c959066a 0x2592782c55f0ae6 0x3c264bf8f078656) (w 0x25c2785c32b1501 0xcdc4b24f0d8656 0x395672a88d89e1f 0x3c0e781834115cd)) (q (w 0x2562788cf0d1315 0xba47888d0f0686 0x3c462d388289a1f 0x18da61bcc371bd9) (w 0x36b2789c6510d82 0x194461b4dad8aaa 0x1e143bb4c378d82 0x2dfc4c64f158e6a)))))))) (q (q (q (q (q (q (q (w 0x23dc29589189e2f 0x14ae3aa8e990ea6 0x37be11483e51bdd 0x1df202fc05f0119) (w 0x3c661ad86b10aee 0x18e24d3c9a71de9 0x1024770423d847a 0x2f6c349887b07e2)) (q (w 0x3b8605686e88813 0x6c42c4f1b8dce 0x22f278ec0110032 0x8645664f1f8032) (w 0x3c8611c808c959b 0x1ba456180ad092d 0x192443d8b290dce 0x16643bb40ad8bca))) (q (q (w 0x19443fc4f238e7a 0x3c963528c408ff3 0x3c9e27a87390b41 0x8961ee82250c29) (w 0x185259dc3dd1675 0x1a4c0564f298d1e 0x1bac23f83fe815b 0x1e0c2044f2b876e)) (q (w 0x3cb629a85b08813 0x3c7e008801b1e3d 0x2d340464f2f8ada 0x28d43be870b053e) (w 0x19443c48ee7186e 0x2d3627f85950d82 0x3cc607a81071981 0x8f2577c10515dd)))) (q (q (q (w 0x3dc435423d8bda 0x2d743b240ed81da 0x267c3544f339cca 0xf7c01d8b6e9e6b) (w 0x24da79bc87b0d26 0x3cee6b18f399a1e 0x12fa79ec1ab0b61 0x30945c343bf877e)) (q (w 0x3c2c4404c25877a 0x3cfe19688f89e17 0x23e27a0cadd123a 0x2b5656a8937068e) (w 0x1e6a076c0fb01d9 0x3d0e3aa87570d36 0x355a79bc4611e6d 0x1cac39683eb089a))) (q (q (w 0x2bac7078b970b5a 0x383c4cc4d578afe 0x11c46394f458752 0x3d1e2bf8dae98e7) (w 0x16c42278537106d 0x3d2e19589689e93 0x24b4641cc831239 0x3d3e5fa896a9e9b)) (q (w 0x2fb27a8cf4b125d 0x65c0b74bed8a8a 0xd1446b4f53842e 0xcbc781891c9eab) (w 0x3d6634c8c5c9eaf 0x3d0a02fc04700bd 0x1142734f5b8e02 0x15cc7164f5d8082))))) (q (q (q (q (w 0x1d54349879a9c5b 0x15fc2704f5f8eae 0xea61d483ab1332 0x3be27b0c0990375) (w 0x3a6450286890abe 0x32663978c989ec7 0x3d96379875d0c4d 0x1d9c1b286b318d1)) (q (w 0x3da619589669ecf 0xd2449b4f6b925a 0x3dbe1a188809edb 0x25027b6c3411ed9) (w 0xf9c20149418766 0x23cc34d88d49ee3 0x3dd663e89589ee7 0x2a3632286411519))) (q (q (w 0x2a344df86471415 0x82c10d888c951b 0x1e8c3f582309eef 0x3dee7a589829ef3) (w 0x3df6197832b11ad 0x3dfe25180b309c9 0x25aa7c0c69b0509 0x15ec6654f838656)) (q (w 0x3e1604d85b29997 0x1d5a721c6551c85 0x107a7c3c5711486 0x3ae27c4c3d50caa) (w 0x124c2134eb98ab6 0x3e3624c84e09f17 0x3e2a7c7c3b70c0d 0x3ec5dd4f8b8cb6)))) (q (q (q (w 0x2f541ef860c9777 0x3e46195896c97ab 0x18c1ea86590849 0x3e566b189369f27) (w 0x3e5e702803b09a9 0x32e2588e0d0195 0x127c18380b30981 0x383667f87a31a8e)) (q (w 0x1cac67e847518a9 0x315669f8b1b0ed6 0x355c40d8541106d 0x11c41f5872b0e5a) (w 0x136c7a28f4715d6 0x1ac411486369aaf 0xa443f682329f33 0x176c75688270ece))) (q (q (w 0x115c29b86f30bb2 0xef43038c250c06 0x3e7663a83fe9f37 0x47204bc0971f09) (w 0x1ebc70687cf0002 0x3e16709817b0f7a 0x1d9a7cfc44d097d 0x1f2c0744fa18e42)) (q (w 0x3d842d64fa38f56 0x2a2c7cd4f618b62 0x176c2ec8c789f4b 0x3ea601a83e09f4f) (w 0x1c2c39c8ef509ad 0xc2a7d5cf5f191e 0x1d9a7d6c0410086 0x6ac7614faf97c6)))))) (q (q (q (q (q (w 0x35de2ad8d769d87 0xf0c684cd090d09 0x310a7d8cb191516 0x2c6c3b385770d62) (w 0xc2c18382290dee 0x1f3408e4c438e3a 0x351c37e83be9f67 0x384c7c287bd060e)) (q (w 0x88417c43bf9f5a 0x304c0888c429f0b 0x2f741834c1387de 0x38425eec2c90e26) (w 0x21443b386030cbe 0x1bdc37d82d505ae 0x2a9401d84249887 0x1134761882c954b))) (q (q (w 0x14d42d685b1097e 0x1cb41828f5f0522 0x1dac39086f50e56 0x3ed61b187691636) (w 0x16c27dbc70717b9 0x1d5c41685351d86 0x2c647d886730cfe 0x1d747404fb98e7e)) (q (w 0xaac1cc475d8e56 0x1acc7d88e818372 0xf0c3ae87671ece 0x19042bd8a8b077a) (w 0x11d47da475d8bae 0x3ec61b18fad0ed6 0x1e927dac08100dd 0x352c1824fbb8136)))) (q (q (q (w 0x3eec7dec2890516 0x37bc3b54fbf8b06 0x31726f7caaf1e8e 0x1a244bb4fc18d12) (w 0x318606a8c609f87 0x3f1624d849f0239 0x34227e3cda70ecd 0x156c77a4d0988a2)) (q (w 0x245c19888fc9f93 0x3f3662884ee9f97 0x2d7442e84830f65 0xa4431184838d72) (w 0x288c270876b0b66 0x1bd4395872d060a 0x15fc1b18d3f0dee 0x35d66ba87689f9f))) (q (q (w 0x24ea5ebcbd71321 0xc5c49e8fd18656 0x3f5618e891a9fa7 0x38a27e9c3171fa6) (w 0x191c7d24fd78432 0x3f6656d88fe9f4b 0x3e927edc33312b1 0x188c4c34fdd877a)) (q (w 0x15fc557876b1bde 0x3f7e1b689589bdf 0x1dac6f786231601 0x3f6a580c57f155e) (w 0x1e6a7f0cfd9067e 0x3f8e6d987590cae 0x6e41cc8fbb0b69 0x1f44755822b0f82))))) (q (q (q (q (w 0x34040bd811d0f9a 0x39c06a8fe30a6a 0xd8c7d682cb05de 0x1f32755cebf1ab6) (w 0x131408e802b1c1a 0x3f8c29a8c6102f6 0x3aac0ee8fad05da 0xd8c13586a10432)) (q (w 0x2ed2706cebf1ab6 0x8b41f687af164a 0x1f3c3d1881f0456 0x207e08e87cd0fa2) (w 0x1cac15687fd18ed 0x6ac0bd8d3f0732 0x207c03b80730b06 0x268240fc3631f5a))) (q (q (w 0x207c1d383ad0c06 0x3aae135812d03de 0x3f9623a84730ed5 0x39c06a8eab12bd) (w 0x136c165832b05de 0x3f9475f8d5b0a02 0x1f9c1034eab86c6 0x3eb440f80090c8e)) (q (w 0x260ee83631fca 0x32da3f3c2031f05 0xef47c1481f85da 0x2406a849f0986) (w 0x356c135812d103e 0x3aac3f38afd1d7e 0x3f4c7f0812d1c1a 0x1e6a004c50109b6)))) (q (q (q (w 0x15fc7d8481f9ad2 0x6e45954afd9c1a 0x3da47e78d571446 0xb2c5af80e71657) (w 0xd8c7f28f4507ee 0x28bc3f38b2a9d57 0x3d147f28afd1d56 0xb2c5af8fe1025a)) (q (w 0x142c1fb8fd306c6 0x207c54d40098012 0x316c39b881f8bce 0x8647f1855f0ae6) (w 0x3e9c3014afd8d42 0x261432383bd184a 0x39c06a88dd15fa 0x25d44bd82ef01ca))) (q (q (w 0x2bf47814b2b90fa 0x37443958c769d57 0x47403b807302f6 0x28cc3d587a30fa2) (w 0x34a606a8d289ba3 0x34a46e88aa112b1 0x26141de81fd0406 0x14044bc8b2b1d56)) (q (w 0x25ec165812d09b6 0x2c027c1c87d12ea 0x142c4c08f471fbe 0x3f847e980091f06) (w 0x87448e40099e12 0x2a8418e891c9f07 0x87479f8f829f4f 0xa440148fae9e7f))))))) (q (q (q (q (q (q (w 0x1f443e487c101d2 0x3f94059811d0f9a 0x1f4414887c081d3 0x130437a8fc50ece) (w 0x2412074cfe501d2 0x6e470983990556 0x13040148dd08f93 0x1bf416a82d7097e)) (q (w 0x5ec3e480e9060a 0xd8c7f28fad19fe 0x1ce418e8c848f93 0x1f2429a8f5f1fc6) (w 0x4b40af8fa71e7e 0x3d5447c47c989b6 0x310a3e4c7c9063a 0x310e49289310c8e))) (q (q (w 0xef413bc2770bfd 0x24944988c430c8e 0x1bec7f28fad11f2 0xd8c1838b1b0af6) (w 0x2cc2614c43863a 0x7ec1008dd1093e 0x249449883bd1f4a 0x3f947d6892111f2)) (q (w 0xd8c0968c43063a 0x2428087c909b6 0x188c18247c99fa6 0x355c7a3876b1636) (w 0x24b2621c3630afe 0xfdc6218f3f863a 0x243e4850b8a16 0x207c62e47c99fa6)))) (q (q (q (w 0x3f8c2af857319ba 0x1eca40fc6a10432 0x31d463b8407164a 0x7741488b23077e) (w 0x3a5464a8d3f0ece 0xd8c7f28fad0e5e 0x24741dfc647077a 0x207c49883bd1f4a)) (q (w 0xd8c7f287c9025a 0x249449084db1fa6 0x16d27aac5010012 0x151453783991f7e) (w 0x247aa88d70362 0x3f947d687c904d6 0x142c18e8fd306c6 0x2622285cfd30012))) (q (q (w 0x142c54947c99ad2 0xc74495450b8012 0x3f62004c0090a16 0x39c6af450b867e) (w 0x39c3f38a2e9eab 0xe6404d85b48fcf 0x8ac3e08f838372 0x5ec08e8dd10fa2)) (q (w 0x356c7d68cff18c2 0x8ae1b18fe51d7e 0x3d0c385872117ad 0x1f9c11585351eb6) (w 0x24096850b1c1a 0x8ae26d8fd306c6 0x142e2a08b5d0ed5 0x3b0c1cc80970559))))) (q (q (q (q (w 0x1f467f28c770ffa 0xf9c3f3c29118a9 0x288c7a3876b0372 0x3eb42bf8fcf1886) (w 0x3da43fec3631fca 0xc5c75f822b1e8a 0x2c9a115cfd306c6 0xa247dd4b278ca6)) (q (w 0x16d41458fba9887 0x160c79e4c558732 0x12fc1e38fa29ab7 0x383637e82d50982) (w 0x3a618280e9060d 0x2a2a609cc131265 0x1ff46d54f3d8402 0x3ad23fec3630afe))) (q (q (w 0x31542da87671886 0x207c46b81b10732 0x9ac493887106c6 0x310c2da4dab9ab6) (w 0x3a40d88c438732 0xd8c7c18d5b060a 0x38340d88c549d6b 0x3ad437b82d70ece)) (q (w 0xd8c6ad8dab1262 0x9ac493892110e2 0x34fc58986fe9b57 0x1f42589c72b0bb2) (w 0x1f427d1c0770b06 0x304a3e8c76b0522 0x24943e885770eba 0x2cc10284c3077a)))) (q (q (q (w 0x4747e280070002 0x31dc3e987e91f46 0xc1418381111626 0x249c490887106c6) (w 0xb4c48e4001925a 0x235c40f89310002 0x36ac29a85451eb6 0x24843fe8f4104d6)) (q (w 0x1cfc18b812d0456 0x2e5a000cfd30012 0x3ad2059c7fd074e 0x356c7c180e9068a) (w 0xd8c7f28fad0166 0x618e80008167 0x2cac4c38b2712f1 0x8a416581dd045a))) (q (q (w 0xd5c4038c7681d3 0x17dc37f872f0e56 0x127c6308d29145e 0x26147aa8dd101aa) (w 0x25ec39f88dd15fa 0x23fc165887d12ea 0x2a5c0158dd08457 0x15140728c61145e)) (q (w 0x3f6c47f80e90456 0x25d44bd812d1302 0x26440888aaf10fa 0x8ae0ee823281d3) (w 0x31dc4c287f11f36 0x18fc4c38f610c9a 0x188c395829112f2 0x46c3b58b011bde)))))) (q (q (q (q (q (w 0x15fc5f68f4715d6 0x4b4557899101d2 0x3a643e897512f6 0x2b8a3e8c6471849) (w 0x1acc33347d38c82 0x247ef80e895c7 0x2b2a004c0011fa6 0x2454940e98bca)) (q (w 0x3c1c49540018002 0x188c3f34009863a 0x4004897e8fcf 0x261a18f0c8003) (w 0x2b2e004831d1f29 0x2b2c580cd0f1525 0xc5c7e840018002 0x1dac0dc87e69627))) (q (q (w 0x3f947e78a231c1e 0xb2c5af8f451d7e 0xcac4b3857f06c6 0x418b84fb0fcf) (w 0x2bc43f34b279626 0x2c4c00083171e06 0x35446d447e7964e 0x3a632880e89627)) (q (w 0x1cdc4cf831d18b9 0x29dc3ac870b0e72 0x3cfa593c57101f6 0x1f9c27d8b2b9906) (w 0x3f025afc31d0002 0x12ac3cd87570b46 0x2eec2b88b270e16 0x2c9c7ab88d6964f)))) (q (q (q (w 0x43f38b5f063a 0x1f9c7ca8d0f0fcf 0x28cc3e147e7863a 0x13ec5788f02964f) (w 0x3f7c7ba40018002 0xc5c0008981127a 0x191c59140018fce 0x2d7e2558da095e3)) (q (w 0x247c0008bf91315 0x3dec000c31d0fce 0x2fb618e892e8fcf 0x952000c0010fce) (w 0x2fb23f3c209046e 0x206c1f54c138686 0x320e0008f1698ef 0x2a1263bcc7717c1))) (q (q (w 0xc7449c4d5181fa 0x2192000c0011906 0x223e020888f1d96 0xe9c4ca8b7b1175) (w 0x15ec3b44c838756 0x7f46524da18e5a 0x20441e54dab8046 0x47c1fe81fd0f9a)) (q (w 0x2e742628ca5198a 0x2d8c74485b50046 0x2ec476580e11d0e 0xcac45b8965036e) (w 0x310a408c0011ab6 0x22da6e8cd5b1a02 0xd8c75f8dd1036e 0xcfc000888f1022))))) (q (q (q (q (w 0x329c6f448118656 0x1f3402b8073194f 0x2dec1e387a30f6e 0x1bf416782d112c6) (w 0x1bfc395883680e7 0x2dec02b85f70f6e 0x36fc652496392c6 0x2ec459289630dea)) (q (w 0x3d540db8cbf1d96 0x36fe07082ef03fa 0x17dc6f487610dfd 0xd9c6528b7b12c6) (w 0x3d5417781fd1b7e 0x3847658bb100e6 0x3f8a039c1b7197e 0xc821b3c2190d42))) (q (q (w 0xd9c4b5807305f6 0x150429b88b715ba 0x14d419582e90002 0x320c44788111e12) (w 0x1a6c50240738002 0x1ce0398f4a86cf 0x15a3b0cc550ecd 0x8ca408c7a30f6e)) (q (w 0x1cc687488f8d66 0x15cc352875680e7 0x32963448f1e92c7 0x168c3aa87530abe) (w 0x37461e184c49b7f 0x15463d4883f0aa1 0x37be24e849f02a1 0x3ad66768f3710f5)))) (q (q (q (w 0x8a475fc04f04a9 0x3c1e1a488ec9d97 0x3c5e4d184a70dfd 0x257279bcde90271) (w 0x16ac5d88135004a 0x2c6c5758b7b0b06 0x1bdc37e82cf05a2 0x25d45b182ef145e)) (q (w 0x268a167c0e110fa 0xb3c4c142d1878e 0x1cc4bf80011172 0x15cc2af8c5a859f) (w 0x28f60fe8a3c92bb 0x17de16d85f71a51 0x121c02b87b91065 0x4ec04a8cc507fa))) (q (q (w 0x37ba3dcc4c50b6a 0x7f419487a90fae 0x3aac13e898504ae 0xccc47f8a9d0d36) (w 0x160c3dc81af12b2 0xbac37a802b0ed2 0x25d426084c51d0e 0x3844c481f910fa)) (q (w 0x2dee00088b91306 0x7f42fb838f0651 0x4ec4c282570046 0x16ac34d8eab04fa) (w 0x32543b488ff153a 0xbac4ac872f0666 0x26240fc887d12ea 0x151445c80e1192e)))))))))) (q (q (q (q (q (w 0x25fc00082cf16f6 0x1baa167c0731306 0xb344ac42eb8d62 0x445c80e105de) (w 0x316a5bdc07312fe 0xa3c3134c958d4a 0x4ec65381349bdf 0x1e8c3e687bd036a)) (q (w 0x26140fe82030bee 0xdc419988ff15fa 0x3c0c397836d06de 0x21f44ba897b12b2) (w 0x260c4bf88b901c2 0x2dec167800100e6 0x31a44198ef6859f 0x384556436f8f66))) (q (q (w 0x44c188b91316 0x144c1f98c3286e3 0x197c32486551c16 0x261434186170f62) (w 0x12641db85fd08aa 0x325c5d784c51302 0x25ec61f86731b86 0xd3439180e112ea)) (q (w 0x260c45c897f0a86 0x262c1b8898903f2 0x4039897f059e 0xb2405988b480e7) (w 0xb3e45982f90622 0x22ba1b8c8b3043a 0x328c0d881db19a2 0xee466283c50b6a)))) (q (q (q (w 0x21ec4668f6706ca 0x219445d88c10be2 0x1da426283b71ab6 0xf1606684c10dea) (w 0xc4445a8e0d0165 0x22c445e83450162 0x232c10582150436 0x22ec4598371059e)) (q (w 0x195c6d940b190ca 0x1da21b8c693043a 0x2c643ae86731c46 0x31c74d45f78e7e) (w 0x22fc38e83ef0196 0x22d43fe8fdd118e 0x22ec46082e10622 0x22f2065c0011192))) (q (q (w 0x22fa419c20b0436 0x8a436888c70c76 0xc143aa87fd1fba 0xc44164870d116a) (w 0x32c41982f9152a 0xdc446585f7119a 0x2c429a8545115e 0x22cc43288bb1182)) (q (w 0x22da058c0011192 0x405880cb86be 0x8ec18288b48163 0x22fc466863b0452) (w 0x231c3e8875d0d62 0x126c46587690ece 0x13041e286fd0dea 0x22ec460873f1f06))))) (q (q (w 0x22fa1e2c0cd10ca 0x1ff47ee88c71606 0x194411b85ed116a 0x33442fb88cd0622) (w 0x15141b888af1196 0x22ec46083c50a6a 0x232405880cb10ca 0x446780731166)) (w 0x163 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010686105),(4,16911966261),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,131952268165252),(22,574470677118448055489593131141),(23,138551351410741),(24,139105066270805),(28,990910679573217413),(42,1188963496839159812),(43,1188989885118226436),(46,7674638256168789745804),(47,905319193217540233),(50,900803498022609028),(57,9371954912322101698613),(62,14942214005766452543494),(69,1139539363417579677),(70,95668115996806),(75,53332622581777),(83,8560230599291517042833),(84,105015240040582),(86,5192923331761462159491166986043607),(88,42208120870462020589724799510293807128),(89,30242513010314675922159618470202195992),(99,100065961246871),(116,1139543212379906229),(118,729669461565677652),(133,35738087776294),(142,10256777031044749778962),(143,10256777044239291965458),(148,819742003801809042),(149,963870386419859607),(161,8560081975006121369749),(176,53331682893845),(189,53332488216599),(204,122610177499282),(221,1582186419313723367543556622385158),(222,1947304459941199242945950717706246),(247,860218),(267,5903669758649777143948),(274,8707894651364685750405),(277,1324114368627269669),(280,1324087980348203042),(281,1324114368627269666),(286,9076843046385531412643),(287,1035927981531652258),(289,9076883580983483097254),(293,1139543212245663925),(315,3837377684774584688677),(326,21103563432002498608395526511567962118),(332,126456052408487),(343,1085464828586475654),(344,106114751643782),(346,1085473624947933318),(352,5192893615759615162255549444726960),(359,27252257206319169050760538763358011416),(360,982954919705794484848919207942),(365,549493036313698323),(369,75566940564456010818404535),(370,968391031631978653),(373,8892393620597372223599),(434,572024229798092847),(435,1139541012886429792),(436,119686534117683002794442758),(437,572010484828954679),(439,1416241615949024671113285869504796097314422790),(440,1139543212245614773),(443,1582186424452580546205703156662278),(445,2555776747748960717202868393869318),(446,869299743725060230),(447,131406605836410),(452,1148522920622030982),(454,139650863194294),(455,1825580282690812405835944039596036),(463,435807185773713844138603446325),(466,3286111874179291240596150509764612),(468,117656267792451),(471,887298196832829572),(472,109412279795844),(473,950348591616016516),(474,1022406185653944452),(479,1416234810301564575216648326255291319510671384),(484,11953868503918762827780),(485,11953940561512800755716),(486,11953940565911115702276),(492,1085496718316462281),(495,954875284611965060),(496,1026932878649892996),(497,1026937276964839556),(500,179226167279687),(501,179227241021511),(502,179227241136199),(504,14362935495),(505,15436677319),(506,15436792007),(516,9408979020804251230422),(526,72844274669416807463665804),(538,14942340130748496445506),(539,83019436843078),(540,923326993851793540),(543,3726467505962992566307),(544,8117382639083049926789),(545,986377388634980484),(546,1058434982672908420),(548,128657491853447),(551,53332622811168),(571,463922444504809545),(572,1148557009979580652),(573,163423802844805316831514509316),(574,477897147109416773485173669941),(577,151102985252886795056965713345359145844742),(579,1513254010118275088),(580,1513262256791060496),(587,1008921229187940496),(595,14647120165776485146642),(601,9224371956933029175443),(605,3837377677628765667349),(611,8560320693827207323812),(612,8707894648615906992292),(623,77380661420846271946096712),(630,999917878962077846),(633,10470006837),(645,172881056735826857927990283747032746672174),(657,572010485097603098),(661,77380624540873864767701020),(669,572010485097168925),(680,168796006615221842187011064880922290601988),(700,53332421566534),(708,12913153249393756520478),(709,14462814860124271362078),(710,12913288357382577635358),(719,1008928926708973726),(720,1144037465621479582),(721,1139548160853123229),(722,1144036915530088606),(750,255045572327589054522597621764),(753,2150187987981889525463080228667396),(763,23112447895147299017687361606585886410999609982982),(765,1085480221749313693),(776,1062976521021980845),(795,1071984270166769830),(797,1071983719337238694),(833,269902968788186869195566759980),(851,1135039063399366828),(855,67103352950434535405985812),(860,1648378493627318318),(861,1648386740300103726),(869,1144046262788374702),(870,1144045712696983726),(880,1085494519158710445),(933,9482770507297128644734),(942,11602052032729469454378920938252059027753434120198),(944,172883715090393995504348463188691789266950),(958,1153061708313116862),(959,131957100593356),(975,247607956756579826726766428164),(976,14352044320389790793794),(977,14499438098204019703812),(978,23575861470594266571079686),(979,71032730632416633300484259),(980,14647012050793696116740),(981,14794586003383372529668),(982,14794766178158820032578),(983,14610172612439680614406),(984,1112518865702125732),(985,15089787958356128956422),(988,29319845709387882234544132),(989,14351918195407746891782),(990,14462598659850004201478),(991,14757800630218742456338),(992,14794640053176776130566),(993,15052948535398095282194),(994,3763523139640452431888),(996,9335083949869401145408),(999,3252503),(1000,454914145604149284),(1001,60480052568134),(1002,3219739),(1005,3350811),(1006,69827175915551),(1009,3252517),(1010,3285285),(1011,8560329678483788947592),(1012,3350821),(1014,3252519),(1016,3350823),(1017,3219755),(1018,2150098839976533167854894152990724),(1019,3350827),(1020,9445818464107210006701),(1022,450648561273711394740486283319),(1023,1139539363417530426),(1024,3219773),(1027,3350845),(1030,89070240825351),(1032,178283314187578071569095770116),(1033,3252549),(1034,3285317),(1036,12147179544),(1038,3252551),(1039,5152358506206670869174339027312692),(1040,1013405584475758726),(1041,69827377856604),(1042,77380144799411771899830473),(1043,14610298737421724516418),(1044,141304223744096),(1045,3187039),(1046,15053020595190753755202),(1050,3219805),(1051,14499618272979467206722),(1052,89070240825423),(1053,20604981281222445425494349635869868038),(1054,900808995714924616),(1057,774708206148550700),(1060,168797668211071234014984479319514989953044),(1061,1144003375592931454),(1063,77380661380305079072645321),(1064,486445941139071012),(1068,1026909785281298532),(1071,729668911339962396),(1072,1035916984536039526),(1073,963859390498111574),(1077,954852191243370580),(1085,1139543212379906244),(1088,810737003167514676),(1090,1139532766214004890),(1094,864780198695960640),(1095,88860733714628352164552738),(1096,1053962173263822902),(1100,1008895386771816544),(1118,729666712316706840),(1121,1026932878649893029),(1136,1134996176338190460),(1137,995364242830393397),(1139,1053962173263609884),(1153,9445872497404179644460),(1156,8560226109437932273733),(1169,1393944955634238029669111417706056277599240196),(1172,1153060608667295901),(1184,66498779121444518171295876),(1187,23576710124405548151603209),(1198,9335106465118758871104),(1201,1139548158436941981),(1211,1053962173800874068),(1214,1139539363417989148),(1224,34088551882774),(1225,990909029164671124),(1227,1130522268021588116),(1229,1416263395516071695166875080784786096824303620),(1231,1067470223769706644),(1233,14647012061241271173124),(1235,619044377030187124733630783666),(1237,67103352950441143751065734),(1239,1148547663124029610),(1240,65288156192370657375739954),(1242,8707917141872414662796),(1250,9334975835989278490781),(1252,8707921645472109142180),(1254,9298212976966775767068),(1256,8449599696438547783828),(1258,1139541013557887076),(1260,1067479014090506284),(1262,8154447286004326498332),(1264,1031445275377049801),(1266,5192923331760982463072209833967816),(1288,140754468954238),(1295,8449599696438547857609),(1296,423386197889835030),(1297,436896996973273119),(1298,139105066459262),(1299,391858252256043033),(1300,1013405584475791494),(1301,140204713058524),(1302,109959551975489),(1303,30240126828564),(1304,109964115378200),(1305,15089733908562725355524),(1306,9445818464106941522065),(1307,139105067114622),(1308,9445872513899808170197),(1309,2150158270771006118228631549427716),(1310,1182076984553898236176748768062234628299210756),(1311,982954919004746136508650536964),(1312,105565935550609),(1313,1130524467246309524),(1314,8892375604550803300525),(1315,1148557009375518910),(1316,990910679572750483),(1317,1044931881580167207),(1318,1148550411634622662),(1319,563003286043754525),(1320,8892375604548789969060),(1321,4058752127205888016406),(1322,959366238378950813),(1323,23576710020813959689478148),(1324,75318694191126),(1325,562997787881611284),(1326,9076798002144061595846),(1327,900825486979563565),(1328,1053966022694354972),(1329,5071152112789361013399245108461742),(1330,1139548160517644445),(1331,9076798002144061595798),(1332,8560284664479895593158),(1333,572010485164728352),(1334,1108016365720871078),(1335,436900846606229533),(1336,9076770979996407218326),(1337,1139534415213011092),(1338,140204713017537),(1339,1153060609606721693),(1340,2150158270771006118235229424582662),(1341,572024229194063927),(1342,9445818464106941382849),(1343,9445818464107210014913),(1344,89070240825402),(1345,7859114700806403817619),(1346,567045152502920110435027959940),(1347,954858789118541908),(1348,1022438076189417668),(1349,56631627382820),(1350,8486529204583670816820),(1351,72846340934460285912662152),(1352,98966314680372),(1353,10268180532),(1354,9335115471767519658132),(1355,436895897662758932),(1356,8449514106052710547592),(1357,1153060609606852781),(1358,11878793260),(1359,9408839395470833500310),(1360,69822948237334),(1361,47834460618772),(1362,574473094970082794893888233608),(1363,990912329042010260),(1364,1153060609606951085),(1365,468430992672432175),(1366,4612122914324044087316),(1367,34088551882790),(1368,1153060609002872996),(1369,574469467638996418572978274436),(1370,8560320698775009566884),(1371,8412580045369423429668),(1372,572025879535296567),(1373,8523368657784919367830),(1374,98960409002013),(1375,77078356138428424200396934),(1376,1153061709319864540),(1377,1153060609606656197),(1378,207996898847158477818741964804),(1379,9445872508951737270445),(1380,1153060609605869661),(1381,16912687169),(1382,1139538264443338925),(1383,99517413482644),(1384,1062977070912282820),(1385,423386199433338905),(1386,138550546104385),(1387,76168968148188647481917488),(1388,1148524020670529670),(1389,94562362499116),(1390,11543257141),(1391,77380587593328782958895257),(1392,77380513734289397330321568),(1393,38387896264766051968630826),(1394,12080128029),(1395,85766269476892),(1396,98966516015132),(1397,572024229395619902),(1398,141304224292922),(1399,9335025397028340801693),(1400,499958389288804420),(1401,563003285440069652),(1402,77380661308241986201305238),(1403,9445881521098324631742),(1404,9408979025751650787518),(1405,10268762176),(1407,138546787131437),(1408,138551351255104),(1410,1148547113166889158),(1411,1062977070777532579),(1412,83567246155800),(1413,83571272851480),(1414,138548666179608),(1415,8523395679382683590806),(1416,8707908163813708046537),(1417,564567156804174040833103331528),(1418,572024230066839646),(1419,1139548160853287085),(1420,59380540940324),(1421,69825297104947),(1422,468414498119122961),(1423,51682885672982),(1424,139653010940059),(1425,499958389490360388),(1426,35738288791561),(1427,1825629815405912092242252031639556),(1428,8781695141208057897161),(1429,64684172866369764771504180),(1430,486445941273698340),(1431,1031448573240443021),(1432,140754468831325),(1433,9445818463005819084976),(1434,77380661380308928101400766),(1435,77078097884011944036024503),(1436,8560248627436069265541),(1437,8449581680390569140357),(1438,1062978720045375689),(1439,1085496718383685828),(1440,132503030710406),(1441,129757876101283),(1442,9076811514592278274246),(1443,9076883580983483097286),(1444,77380587593335932066791632),(1445,9408979020804519690448),(1446,631423777865821338644212031622),(1447,1044961022799683717),(1448,1040457422299799716),(1449,990912328840544404),(1450,8449599696438547857613),(1451,77380661308244735987212448),(1452,1153060607122423852),(1453,1139531116543770772),(1454,33551602663466231138893870),(1455,1139531116745236628),(1456,1040457422434017446),(1457,414377898519330841),(1458,83015275585556),(1459,8560320698774204096645),(1460,10268180538),(1461,391843406298685460),(1462,752158319288533062),(1463,1085497268072390820),(1464,9445818463007429755073),(1465,8744747595567029526676),(1466,382835108740366361),(1467,1130533264211648676),(1468,1062955626542694540),(1470,1062976521022226596),(1471,139646432976949),(1472,8117436673482216865932),(1473,66498963579883554308522130),(1474,108308070047764),(1475,454914145604149268),(1476,1004356049392238624),(1477,3837377677627759034388),(1478,3726679198787327729684),(1479,3726679198787327926301),(1480,436884899660742676),(1481,3579096243393221804052),(1482,486445941273698372),(1483,50583374045252),(1484,1031423832416952468),(1485,141304224292990),(1486,50583374045204),(1487,436899746758762521),(1488,463926292795432998),(1489,391847256133091353),(1490,414377898519330836),(1491,9445818464106203160752),(1492,486445391383535689),(1493,1582191373794443236556237485244420),(1494,67626139820052),(1496,382835107532316680),(1497,7969952814327443783828),(1498,3837359656632313847816),(1499,11543257117),(1500,990910129817329812),(1501,9335025395928627650713),(1502,9335020892328396300436),(1503,30240126844950),(1504,77380144853462115059105968),(1505,67707963425188350933532820),(1506,628947897159993720095179522198),(1507,9445872512250876231885),(1508,9408965504506401276067),(1509,9408924972660920434886),(1510,713079154663467799570886598672),(1511,105014568083506),(1512,14351864145614343290884),(1513,69827377741886),(1514,71335183677961896250147016),(1515,4990007617582793217391283436707893),(1516,95668115996730),(1517,1148550411634647238),(1518,74357129233564150310354999),(1519,1085493419445952713),(1520,47834460635158),(1521,67626139820100),(1522,1135012671427887157),(1523,1062978720246833316),(1524,1085496718383685796),(1525,132506923606180),(1526,123155570753588),(1527,3800421139085892444185),(1528,8191210140627843104791),(1529,9076793500193768792262),(1530,55529229951005),(1531,9445818464105129156753),(1532,105561505398837),(1533,8560262142083443769353),(1534,77077913344507563037958278),(1535,7674750854956036792460),(1536,1153027620231053345),(1537,77380661380308376802107568),(1538,774704906203734060),(1539,2048768509300306193827614299308036),(1540,70126147164364328548991108),(1541,743144521755697177),(1542,9060720693),(1543,2555776748051376657561661292544006),(1544,11544002625),(1545,1008890437559910465),(1546,121502545084448),(1547,42540184510200241544432534566057295914),(1548,1085495068914647213),(1549,1071983720276877478),(1550,8191322758108935512214),(1551,7969885235041178214486),(1552,414377899861377029),(1553,77077913394053208803385520),(1554,3837377681477190885412),(1555,2576128491667288936085706539925510),(1556,14610226646838981910546),(1557,122602056810528),(1558,855784546460819582),(1559,995408229403304106),(1560,9445881518899032973502),(1562,9076838541684244783250),(1563,77078097884011393877467302),(1564,128657491853370),(1565,3984965149813551693844),(1566,3837377677628564643910),(1567,563017030879158357),(1568,1139548708125474840),(1569,16118755623713934373320169327583019014),(1570,1058471818326024355),(1571,81917307691044),(1572,1053962173263740972),(1573,139646433468469),(1574,572025879401341013),(1575,1153060607593128069),(1576,83021651206199),(1577,9297974263098257735804),(1578,18445006063051805628919878645652373510),(1579,29017724939451167515303954),(1580,77077323039615229226311705),(1581,1053962173263904832),(1582,1053962173263806516),(1583,9445872508950931734580),(1584,50583239565331),(1585,1139541013557977306),(1586,1139541013557887020),(1587,382836206641291283),(1588,2576128492272046993798200480104454),(1589,1153060609002799277),(1590,3579096238998061064212),(1591,3837377677628094578708),(1592,463926291855884326),(1593,30830265051100522454581254),(1594,2576128492272047016320048250077190),(1595,14462706768784740909078),(1596,17614238568164229386743440200291106820),(1597,628947897750370604595241828550),(1598,572010484828979259),(1599,436895898602283033),(1600,3837377677628564643848),(1601,116558433640501),(1602,9335119980317432512564),(1603,262470492148165809933201719312),(1604,119688341966159519812812806),(1605,1677885447),(1606,436896998315237401),(1607,139103993372892),(1608,75318694191124),(1609,1062976521022054601),(1610,76473302901278406086074432),(1611,53332421550100),(1612,69825297129531),(1613,9076843046387409870887),(1614,8187830322),(1615,8523825231),(1616,1926992330709070757955680631570436),(1618,76473450488741795449733144),(1620,46734747738132),(1621,427877700808679444),(1622,14462679751585358856222),(1623,1139548160047939757),(1624,9482765963556937007156),(1625,141304223744064),(1626,141304223498319),(1627,5704802324),(1628,105784551419031454325391380),(1629,141304224292960),(1630,10883876259756947587076),(1631,6510207008),(1632,75566940325728392431321220),(1633,139104126533676),(1634,46734680629268),(1635,141304359002208),(1636,2147688455),(1637,572010485097603104),(1638,100063745957947),(1639,572024227046498351),(1641,584378428746742609997659922589),(1642,292768062317428753),(1643,283744370790965268),(1644,815240603533221946),(1645,118479416146543790589607942),(1646,1139548708125704244),(1647,139104127590618),(1648,77380144799411771899715744),(1649,1139541009933041716),(1650,139104127500461),(1651,77380144799411771899748512),(1652,1139541012483932224),(1653,1139548708125802560),(1654,9445872513900143747292),(1655,8560329705974398525551),(1656,1135035763589218428),(1657,32439284260889),(1658,1062975419295498403),(1659,1148542164492017842),(1660,564532698138107373520033136656),(1661,1062976521022021796),(1662,12214222855),(1663,6174711875),(1664,6510313551),(1665,572024230066503727),(1666,50583642480708),(1667,1080963427378299012),(1668,307042076882473918948337795116),(1669,38387896044061079367925786),(1670,572024230267805751),(1671,16913006645),(1672,4686022466316049661978),(1673,1071984270166646947),(1674,4460688068078809726915169061851819083729092626),(1675,4888538611627161988944772733599797),(1676,386269332112014665571836854288),(1677,563009333223923732),(1678,9445881518900375281886),(1679,486447590608248900),(1680,33551602663466231138893873),(1681,549493036313624595),(1682,815240603533221972),(1683,71333301871346456875720853),(1684,46733808017427),(1685,8892389086209070366883),(1686,75566940577960761782354100),(1687,9224480046622621212819),(1688,1085497817693896762),(1689,549500184615862322),(1690,99516809453715),(1691,8892375604547783336099),(1692,3984965149814021595204),(1693,572024230268117079),(1694,5192928283521803164900276073914438),(1695,572024229194113079),(1696,1022435876964696212),(1697,77078097811945552831226054),(1698,70126147119328882098208916),(1699,14499438109751106387972),(1700,262469585527588075253608267780),(1701,69826370846771),(1702,1130522268021661844),(1703,70126220906306276716781701),(1704,567045152502920110435028082822),(1705,68916889258320926755881160),(1706,72846340934460285912645768),(1707,38387158345452511361040446),(1708,38387305919409498479984711),(1709,572010485164548127),(1710,138546988941435),(1711,454892702778163205),(1712,98964435640372),(1713,12080619585),(1714,138550679920694),(1715,7859258841836089974932),(1716,1139543212245663908),(1717,38884340976856865366318887820170854552),(1718,1148557008569901229),(1719,9445872508951536042110),(1720,990910679572963476),(1721,76472970819351034809909448),(1722,4381532852081638356040505637715991),(1723,9335106466769972928608),(1724,9335137999664684073153),(1725,1153060608197533754),(1726,1153060609002897637),(1727,3579060193705750372372),(1728,1153060609002741818),(1729,140754468700379),(1730,954846687443263509),(1731,1026937276964839561),(1732,9445881518899301408958),(1733,8117526769666905841817),(1734,140754468831467),(1735,74357719596934553291792550),(1736,140754468831443),(1737,572010485164728400),(1738,1153060607592185900),(1739,140754468692181),(1740,4058752127208774099017),(1741,423386197889835033),(1742,7969952822025367265413),(1743,69826371108955),(1744,69825498669118),(1745,9224480051571229081778),(1746,4058752127208035762198),(1747,2576170576490284032236265043787782),(1748,990910679707459780),(1749,2048733844862700471540044466937865),(1750,74357571995958167096451285),(1751,51682885673030),(1752,609131789255712101706524459157),(1753,9335115478367811109028),(1754,1139548160853352668),(1755,7084364974254185283648),(1756,887268507200036962),(1757,68726725304412),(1758,563003286043729945),(1759,77380587633869972745420824),(1760,792729203539943557),(1762,563003285574426644),(1763,21103644591356310488466182758950109190),(1764,4612172464368527310916),(1765,1112507869512106132),(1766,1031449121452834983),(1767,118780098020886115820675078),(1768,454914145604182036),(1769,47833453846550),(1770,4612122919273994133529),(1771,99517815881786),(1772,3800421132487614578713),(1773,463922444504735766),(1774,544758907139085341769740632196),(1775,1067479020399337635),(1776,15638241338),(1777,8560226109437932765329),(1778,9445818464105330712752),(1779,75566055071195379098968221),(1780,53332622319625),(1781,9445881521099398504607),(1782,9408965510005838848215),(1783,4058752127208773902383),(1784,1067478470241067140),(1785,12952485940),(1786,4807505549160268381303404256886916),(1787,12953034797),(1788,140754468946013),(1789,132506655170733),(1790,138550546104379),(1791,1135001672419336245),(1792,51989713908682455394680964),(1793,563003285104205849),(1794,68916741670855888258367620),(1795,950359038251647110),(1796,75566165760667020611002522),(1797,69827377872990),(1799,572010484829044798),(1800,2150185509078721673959301611405318),(1801,436899746289295377),(1802,1108016365787996323),(1803,3726679198787327729689),(1804,1153060608667132061),(1805,68614657803417266240544902),(1806,995351048690933780),(1807,1153060609606901989),(1808,7859123712404174839860),(1810,74357535088955371766227094),(1811,127008962560183),(1812,1112518865903722660),(1813,1153060608600146093),(1814,76776124651994073097543806),(1815,1139541012483776675),(1816,1153060609606901933),(1817,292766415063523350),(1818,8449581680390569533588),(1819,463926292661215268),(1820,1139543211641413805),(1821,130857454854279),(1822,140204578537530),(1823,9445872513899808121045),(1824,9445872506202085826686),(1825,72846488526425624830746772),(1826,71335183677956398759051412),(1827,4888645091397863576852611242066068),(1828,9298244510966569345148),(1829,9298244510967307911292),(1830,100064081485887),(1831,1153060609606951147),(1832,76473450488741795449978934),(1833,633901773896662851916873834550),(1834,106115086336028),(1835,140754468692125),(1836,106115086336052),(1837,9445818464107209556133),(1838,995386233062858777),(1839,9445881518899435651262),(1840,13540261456164526620678),(1841,815241702440730682),(1842,69827176415279),(1843,1062946280693801093),(1844,9445881516151193452734),(1845,8117526766917120196756),(1846,1153060609002922204),(1847,1153054008711561376),(1848,3984965149813551734804),(1849,486444290798067732),(1850,8892362064610836381832),(1851,7047448965910344532108),(1852,74357424408490929508909206),(1853,9445818464106941358256),(1854,8449599694786998206597),(1855,6494042138999314997388),(1856,436884902143959057),(1857,116004651442196),(1858,9445872500150610411605),(1859,50583239335955),(1860,414377900465627161),(1861,3984965149811403948052),(1862,8597214179225243263108),(1863,71335072952453210844725380),(1864,1139536614571860141),(1865,9335106465120168362038),(1866,69822948237350),(1867,66498447125092136012382340),(1868,140754468946125),(1870,8449622213886928822429),(1871,7859128224800969089181),(1872,866596112242180292797012377630),(1873,391847256133115929),(1874,572025878663061566),(1875,53199119402182096639008866),(1876,15053110669932885622814),(1878,54429986775078),(1879,391859901523484697),(1880,1148541615004516551),(1881,8154415749262129758261),(1882,633901773896662857417586540744),(1883,8855504637148823593123),(1884,9335106465120168443968),(1885,9408974522701309378684),(1886,30239120105491),(1887,1044931881714614281),(1888,3984965149813551734820),(1889,123616244075262640916799494),(1890,77078097884011944036024486),(1891,1053962173262864429),(1892,572024229194113057),(1893,1044931881579372553),(1894,1044962122512498861),(1895,283744370790965256),(1896,9335047913369357680668),(1897,1153060607123234942),(1898,1053962173262864413),(1899,9408924976504311513222),(1900,1108004270019068039),(1901,9408979025752724644060),(1902,70730204146716229030150216),(1903,9408924972110828871878),(1904,77380144857966264442298513),(1905,141304358772860),(1906,77380661380311127124877513),(1907,9408965510005369086167),(1908,8560320691627646886052),(1909,9224480048271284650147),(1910,9408979025750845300893),(1911,1053968771273293926),(1912,8634058123378244501636),(1913,1053962173263945860),(1914,1053968221517553861),(1916,1053965472738410592),(1917,1053962173935091798),(1918,77379554490086765215948960),(1919,1053963823134769180),(1920,8117526774615044055188),(1921,12886179893),(1922,9335106465118087782454),(1923,1008892086827352129),(1924,116561118134325),(1925,810737003167514689),(1926,138546787131445),(1927,116556621840437),(1928,141304224555134),(1929,1148550411634393254),(1930,9408979023553500029150),(1931,540388671385284996306840201641253796888580),(1932,1153061699789250623),(1933,9445818464107210014865),(1934,1053967671761666148),(1935,1053962173263577112),(1936,1040423333747884166),(1937,9445881518900173824215),(1938,9335183035107242082328),(1939,42208120937321059761590064915854639254),(1940,8671001163216125796516),(1941,4888650045273935947001352677826630),(1942,121502545199136),(1943,76473192162267170082062360),(1944,619044376439724661944037318790),(1945,314473646127153998485709750338),(1946,594282856345897863053374226580),(1947,3579091706258489786385),(1948,138551351476348),(1949,138551351476289),(1950,463926291520135173),(1952,12081004609),(1953,76776124724053316537417901),(1956,973052910991620419142946406432),(1957,123151745294389),(1958,7896017181306113237044),(1959,125348218314781),(1960,123157382692929),(1961,7047376898419024085132),(1962,454910295165779973),(1964,76473450488750592482508852),(1966,6308945927),(1967,76776124724056065585152192),(1969,633901773896644839170249039968),(1970,4686026994657910317094),(1971,172883715212100837664991919292865285586950),(1972,117653516066869),(1973,117659824472129),(1974,138550545227805),(1975,6641557529948280823873),(1976,3837386685926861209608),(1977,1139541008321970204),(1979,864790645331607616),(1980,163424407381511107640194809860),(1982,98966516015163),(1983,47833453600787),(1984,9335137965575863828620),(1985,436899745752399889),(1986,815249400699977861),(1987,9335115469570643828884),(1988,72846230213461798211363014),(1989,8892303531561723240584),(1990,116004785676358),(1991,887268507200036900),(1992,126450682830901),(1993,8449581680389965529241),(1995,68916741670855888258506900),(1996,1044962120431427623),(1998,172881056776391677436787119654297764478982),(1999,414377900465856589),(2000,137997233012798),(2004,1026932878649893005),(2005,628950012964681517980135719060),(2006,4161200135),(2009,14462634679850527547410),(2010,918828892655034500),(2011,8191327264456065925175),(2012,1551072569249454853417328455603290671327440870098411487238),(2014,571991241227903023),(2017,76473450488741795987030100),(2019,21103725691283559320436038315513348102),(2020,9335106469518751998149),(2021,138550008356908),(2022,609133602681357536389220491319),(2024,100059920646197),(2026,100065826226228),(2027,1112518865903722669),(2029,105557411668013),(2034,8523472958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc065c6990eb1 0x1ac41548fc6878b 0x195c40f86eb11f2 0x11fc240893119c6) (w 0x356c2da87d11c26 0x24bc493892110e2 0x207c7a04833854e 0x37c0688c78903f)) (q (w 0x180c5c585db0bb2 0x207c49883bd0c8e 0x248443883991066 0x20ce49781b7124e) (w 0x20cc57ec35f1239 0x1cbc19687609067 0x249c4388d5b123a 0x197c6844b03925e))) (q (q (w 0x1d7413985b30ed6 0x33ba3aecccb1632 0x1cbc7a187670e12 0x355c496891d1e82) (w 0x207c498875d1266 0x1cfc1cc8b030a6a 0x24bc493892110e2 0x20cc57e89250cb6)) (q (w 0x1cc49780b1036e 0x207e01287b88ebb 0x20ce2a28a970276 0x6dc3ae88d701b6) (w 0x24d4039892f0162 0x373c09a475d80e6 0xa3416982d9023e 0x3d9c33082db02a2)))) (q (q (q (w 0x1ef42bf8ccb18d2 0x1f043ec87af0f9e 0x1d9c0db8cbf0b06 0x1eec3958d02851b) (w 0x121c418882f106e 0x1cac7a4883085b3 0x32fc2d98769090e 0xd64403882c890f)) (q (w 0x20c6397872b0e5a 0x2c0e4188ccf0f49 0x25ac34986570dd5 0xaa46d387670d62) (w 0x33fc1538b03065a 0x57c39f87d10732 0x11fc7098d5b1fca 0x332403985b50902))) (q (q (w 0x47a5bdc0b1036e 0x1ea409c81e9045a 0x120c52b826d0f9e 0x1d9c1458c550f5e) (w 0x37c37e86f50df2 0x10b42268cc5097e 0x3f947438cff05b2 0x15fc2da8d5b1996)) (q (w 0x3e0c0db83990b62 0x2dec0db8cc904db 0x3d0c480442d8162 0x2dee39f87211062) (w 0x191c1f284ed13ed 0x12f408884070802 0x1e94592813b0272 0x15dc2c185a90516))))) (q (q (q (q (w 0x2dec3b48aeb0ece 0x3f942a085351992 0x2682200c1b70732 0x25aa5d7c3a70c0a) (w 0x1cac5d78b5d1f72 0x1dac3b487210de6 0x14d41b885370a82 0x2ebc6d34c339fca)) (q (w 0x191c2ff4c558de6 0x29e4330896b077a 0x31e63b385831fca 0x31e4651c3ad175d) (w 0xaa4619858318aa 0x1004740832d04e6 0x1cc00083f70a26 0x14dc2a08cc902be))) (q (q (w 0x1d74216853506e2 0x2c40db83991fca 0xb542f086fe8803 0x1f3c3d487ad023e) (w 0x181208fc803100a 0x1d5c4888673180e 0x122c37545e19e86 0x85412789051892)) (q (w 0x1ce439b82f918ca 0x24042f047cf8e1a 0x34425e87cf1e86 0x2c9409d80cd01be) (w 0x160c358828b0f4a 0x33245bd87690ece 0x14d41b885370a82 0x6dc1cc82a71fca)))) (q (q (q (w 0x121c3798bae8bc3 0x295c09d44878ed2 0x1f3e30284bd078e 0x31a25d7c66112d6) (w 0x31543b38baf1946 0x9cc15484870b06 0x10042f08e81065a 0x57c0398fe50732)) (q (w 0x150405881b71992 0x1d74216853506e2 0x33464882548803 0x1bd47cf8830885b) (w 0x3f943b0848799fe 0x2ebe0db85b51ab6 0x2ebc619c32d12dd 0x319262ac15f0e7e))) (q (q (w 0x1d6439c87371866 0x332462a85350eaa 0x1cc200879b036e 0xff416c44018162) (w 0x36c54b8cc50276 0x2ebc6ad85b51f06 0x6dc6658fe519fe 0x23bc3238c8085b3)) (q (w 0xa341b885e1164a 0x1d9c2d4828b11b6 0x150446f8b7b0ed2 0x1cc16c85350a8a) (w 0x3324200875d0e7e 0x2c40db83991fca 0x3a47b388f0851b 0x1f4424088ef1b4e)))))) (q (q (q (q (q (w 0x356c2d885b504da 0x3a646f8fe5036e 0x9b62a08c690a15 0x18042c186470f9d) (w 0x9b439585d90ed2 0x14d41b888ef0bee 0xaa415588df01d2 0x1d74146834504e6)) (q (w 0xe647f28cc90802 0x3a605881b71996 0x23ca136c54511e5 0x3a413682d9068a) (w 0x6dc39f80731992 0x2a52074c4010162 0x3932136c69b042a 0x3a43ae828d8622))) (q (q (w 0x1006080801c81d3 0x2c0a285c2570651 0x3c420045a99fca 0x4ec40f84c48803) (w 0x17de188875c8bc3 0x144c208841304a9 0x1c1c3898bdd09ea 0x4ec592883a8823)) (q (w 0xa9c20882f9019a 0x10462bb88970732 0x10440d9812f1075 0x8a414889f5042a) (w 0x1d9c3b48ba30222 0xb4c6798aa11d2a 0x25341b189690e5e 0x1d7439f890f0bee)))) (q (q (q (w 0x3a40588001112e 0x104e4248bac8163 0x2c42fbc32d12d1 0xcbc4b440b181d2) (w 0x2c607480b10ebb 0x2e9c074c29d1369 0x1d823e7cc2f08d2 0x1f4449847619ab6)) (q (w 0x1bc432d8657124a 0x16d423f89350576 0x150c61f8ad50ce6 0x22cc49b81b70e46) (w 0xb642a08830903f 0x1d1a424c723135a 0x19d43a34ba78cf6 0x198460385e2975f))) (q (q (w 0x3a5437f81e70bba 0xc441ac895505a6 0x37c06884b9023e 0x16a4049813b0272) (w 0x2bac3b483990b06 0x150429b88490ece 0x26b44ef82d90a8a 0x1d82049c1b71992)) (q (w 0x150c16cc76908e6 0x6dc66480930e46 0xd1c57f4093961a 0x2382049c0930bc7) (w 0xa3404947618202 0x1cc0588799103e 0x1a5c37840938002 0x2e643888a44903f))))) (q (q (q (q (w 0xe4c25a80929093 0xd1c16c40938eb6 0xe4c0008b0a95ff 0xa3457f4bdd8eb6) (w 0x1c8c5ee81b71992 0xd41ef4bdd8a86 0x1cc5ee8afc87bf 0x2bfc1c9875b096a)) (q (w 0x2f744598871036e 0x1cc00087230a86 0x2bfe3ad8393096a 0x23d25eec31112a9) (w 0x99414147618ec2 0x5b42af808b1c5e 0xb3c0668bac8117 0x6c42a2834505b2))) (q (q (w 0x24c0fc84b500e6 0xe4c3ad800110ca 0x130437e80b28507 0x17ec6208f428167) (w 0x22dc19688cf1162 0xc4445a80b30a6a 0x7e425a8073019a 0x23440498283115e)) (q (w 0x1d6c000828d15fe 0x16c45f40b38726 0x1b7c1df86e304aa 0x1ff411488cb0f36) (w 0x3d7c3aa88b7117a 0xb7c45a8a95060a 0x14d4164870d05c2 0x2cc16782f90622)))) (q (q (q (w 0x1cc00088d11176 0x7e43ad8393096a 0x2ce1468aff0126 0x16a2141cbad05b1) (w 0x150441887690b06 0x4ec59282830a8a 0x16d2141c1b70732 0x2d72167c2d9090e)) (q (w 0x3a5437f86210cc2 0x4e408f835905a6 0x160c1458b03164a 0x12e441887690ece) (w 0x2f743fe82cf0a82 0x36c06880df0622 0xe6466582710506 0x6dc66489ad13be))) (q (q (w 0x6dc1388398823f 0xb6465b828285b3 0x332406682839fca 0x2bfc14680b3036e) (w 0xe4c25a80730126 0x301c48843598eb6 0x2dec7af86ff1202 0x14d42a084b91e86)) (q (w 0x3f9416c8ccb059e 0xa0c06d80d101be 0x7e417c82c90e1a 0x2cc08f81b71992) (w 0x1cc0498aff051a 0xd643ad8393096a 0x12d40398afc8167 0x47e059875b0726))))))) (q (q (q (q (q (q (w 0x77c0f088310dfd 0xb3c23d85410972 0xa0c06d80d101be 0x249c08f81b705b2) (w 0x2cc45988711242 0x1cc000809315fe 0x24e3ad8393096a 0x1d9a059c213160d)) (q (w 0x1ef208fce951936 0xd7c4b441e18366 0x24c19889688507 0x9c0d9883a859f) (w 0xa444fa847b0822 0x444089822903ba 0x33cc3b387691746 0x1cbc1698aa11d2a))) (q (q (w 0xc443ae894d12d2 0xa0c1678a070162 0x267444b890f042a 0x1cc49780011192) (w 0x24c3ad8393096a 0x210a058c0930bee 0xa0e10a820b0436 0x11da167c9090bfd)) (q (w 0x196c54742d98936 0xefe10588e086b3 0xf8a208c5670ea1 0xeb42ff44879586) (w 0x3c43b044b9874e 0x155c47345a991ea 0x159c62045f78d22 0x188634d8b170eb2)))) (q (q (q (w 0x19862b386a50eb1 0x1b8e39b873911cd 0x1b8c3aa85f70ea5 0x3b722fbcc110cc2) (w 0x7823aec0190022 0x1fac11941e1834e 0x347c2ed8ead106e 0x152c5d347618bfe)) (q (w 0x20c6198896e8ffb 0x32b2209c6f50825 0x14f425e88371956 0x21963fe87470bfe) (w 0x17fc43284bd16d5 0x1d1c35986410bae 0x20c450c48658e46 0x6b406d81349177))) (q (q (w 0x2a3e6a383069213 0x3ea257ec5e51599 0xb7c74f4aff88ca 0x2c1e3498e4a9607) (w 0x27725b5c69b1c91 0x17c44ec49dd896a 0x8f638f823c93b3 0x3c8a3a5c74b1421)) (q (w 0x158c6bb4b7b8e32 0x30be1c98f3a974f 0x3a4262ac0491c35 0x19347664c798abe) (w 0x32463c48ee49903 0x367264dc0611f15 0x1146394ca38a0e 0x329e21d8e8e98e7))))) (q (q (q (q (w 0x30da65bc6531a9d 0x1c645a64c378e32 0xb8e38f82e2969b 0x3422603c3ad180d) (w 0x1e3c3104cc588de 0x120e23a84828c43 0x1d621b7cd0106dd 0x1d2a22dc45b08ba)) (q (w 0x1cd4776474b8e6a 0x33463c88d7c999f 0x2bf2671c6471d81 0x2c6c1834afd8c9a) (w 0x2b920c0c1830302 0x235a0c1c32f1032 0x17c21048199e06 0x4400d8cc080bf))) (q (q (w 0x33be6a58ba29983 0x31e46d9825119a5 0x31e610a8c8f0d42 0x30ec73881b3128d) (w 0x142a684c135026e 0x1cbc666450b829a 0x14241ac4ccd92b6 0x10c314435980c6)) (q (w 0x86c1df4d4b808a 0x191432089bc877f 0x41c07a88bc9a9f 0x356e71787569aaf) (w 0x39426bbc6991881 0x3bd42684d9d8d32 0x24a634d89289b67 0x13626e1c03b075d)))) (q (q (q (w 0x33b2706c3dd01fa 0x35446a24e1b8f1e 0x35461ea8659156a 0x45c6778f990615) (w 0x392638882f89c47 0x2e8a725c0391bb9 0x2bfc26c4dd39ba6 0x1cbc6ba8aa09ca3)) (q (w 0x11401f84049aeb 0x11634e86f0807f 0x374a747c10302ed 0x3d444c4dd3822e) (w 0x1a543064e91820e 0x1eec41784889d37 0x20be57f84d68913 0x19e634086791059))) (q (q (w 0x185a340c56f09ad 0x31c2994e9f8d2a 0xb4c5d14eab89ea 0x3b0639b8ba69d5b) (w 0x1c2c39b87391b65 0x3b362bb8fb69b67 0x4d276ec4cd1b65 0x3cb205cc0cf0172)) (q (w 0x17b47254ee58aee 0xf3c7794eed8e1e 0x366a779c03909a2 0x17a47984d9b8afe) (w 0x184c6a287030e12 0x3bde1ea8659043a 0xc1c117822d1755 0x32b47994f23860a)))))) (q (q (q (q (q (w 0x2312656cc9f106e 0x1d6c1c980010162 0x2b7e3c78ade9e5b 0x3cce009800b1179) (w 0x24d479dc32b12dd 0x3d1610a85fa9e7f 0x233c5868621176d 0x35dc3ac46219e5a)) (q (w 0x22bc2b58d778eaa 0x233c586878f0c42 0x14f468246219e5a 0x3d1e19789709a0b) (w 0x2b2c3104f498692 0x24cc1f7892c9eaf 0x9ac18e8f409eb7 0x3d9e18e8f3e9ec3))) (q (q (w 0x1e3c46b892911f1 0x3d9c18e8ae71253 0x3d5c0c186211ec2 0x15ac6ca4ae79e5a) (w 0xc74494832b15ce 0x60c7b08f670f1e 0x2b9e79686211eae 0x386a74fc3d11d3d)) (q (w 0x35f2796c7390aae 0x11941ef4f578caa 0x15ac19785f687bf 0x1a4c3c787591af6) (w 0x2a5463c84009af7 0x8742f88cc3122a 0x24d4479856b1866 0x10060588d7b1e76)))) (q (q (q (w 0x35ec200832f12dd 0x178c7e544018162 0xcc466c88da9867 0x30cc69b88490b52) (w 0x3d2445d865718f3 0x10062008c2f0802 0x31aa494c9291269 0xcac4b78d7b8f1e)) (q (w 0x3d042b5826b1252 0x2c41c98c2f1032 0x45c6564f6195ca 0x1adc14886b50616) (w 0x335441d4cad8ece 0x335610582f89077 0x1104733868b14c1 0x336410a8e630576))) (q (q (w 0x30cc45d8f610162 0x1d142604f678662 0x327c1838d090dfa 0x34265e98cab0e46) (w 0x23413082350549 0x32b468481110342 0x1d9c2bb8cab0d62 0x393449d838d17a6)) (q (w 0xe4c0b980670622 0x7bc05885a70eb6 0xcc44b587fd12b6 0x145400a87230802) (w 0x34ac00d82f9019a 0xb7c45d85fb0576 0x32b67b08c33041e 0x5ac684ce7f1451))))) (q (q (q (q (w 0x34ac53082f9195a 0x5410782df0576 0x22ec7b080b11ece 0x2722656c3311866) (w 0x5540468c390d16 0x19c540801302b2 0x77c23d49c980d2 0x301c25b86010dfe)) (q (w 0x2a04432801f0ec2 0x14f40bb81590346 0x1a2c4118a611872 0x107414282870ce6) (w 0x2f4c3b38c671392 0x33641888e4d1276 0x9ac17480b10b4e 0x256c0f78879193e))) (q (q (w 0x1004198896b0ffa 0xaec656814d0e46 0x22ec7b082150bf6 0x85417c44b79866) (w 0x257c24a8bfe90cb 0x19cc1308e7117b2 0x3340b4828504f6 0x34ac00d8157159e)) (q (w 0x272610a85fb0576 0x544e481671a11 0x32b410a82bb096e 0x2c4198896b03de) (w 0x30cc45d8f610802 0x1a469a88e082cf 0x20ea200c5a902de 0x255425bce950522)))) (q (q (q (w 0x5c40668cab0622 0x10046958cf10ab2 0x1d9c45380b10b4e 0x25c4397835f0ed2) (w 0x8542fd82bb02ce 0x100661988bb1ec2 0xa9412b8c570651 0xe345d182290226)) (q (w 0xb4c74a8aa119e6 0x1cbc3ad8bdd0622 0x100451482a592e2 0x2c42d383930576) (w 0x22a461988bb1ec2 0xd7c3b386b10ed2 0x10060b389710e5e 0x238403381550119))) (q (q (w 0x22a41528dc1083a 0xb4c5ee41558576 0x5a413d82570652 0x1ac40aa814d159e) (w 0xd7c39787690ece 0x2c42d38f6112e2 0x22ec0b382bb0726 0x30cc10a84011866)) (q (w 0x15ac6bd41559ec2 0x1a647638c6482cf 0x1d543ac8e6d0e72 0x254a0b4c56b0f1e) (w 0x169c6558311096e 0x1da43b388a30e7e 0x5a44b7872f06be 0xa960588f6102aa)))))))) (q (q (q (q (q (q (q (w 0x1d5c39b87390031 0x740358d3504f2 0x9e6567844102ea 0xa4433281e30fe9) (w 0xb244a983050652 0x228c4d482f90622 0x37c13c814d042a 0x245415280cd01a2)) (q (w 0xd7c196872f0ece 0x5542b5816912de 0x17da0aacf610162 0x236c19888f50f1e) (w 0x556058815511e6 0x1ce461c41699e92 0x1e3c58b86610e6e 0x5a41978bb712de))) (q (q (w 0x180a0aac0b102aa 0x1c8c4ef4169980e 0x97c21f4279993e 0xa962bb8ad284bf) (w 0x29e20f3c1e70611 0x3e12200c9991126 0x6dc65f443f8202 0x2ffa2d4c9cf096f)) (q (w 0xd744a946619682 0x2bdc3c4883b92de 0x7345ec489386b6 0x2fbc4af8ce10382) (w 0x1b1435f896d14c2 0x1e243bd877d0e2e 0x25bc46d8ad30aee 0x24ec4b383491333)))) (q (q (q (w 0x224e198889306b6 0x16345c88dcf1089 0x189c28a8303045a 0x25ac03585d71872) (w 0x1afc63c896d136a 0x1b7435886c10d8a 0x1dec3c086d70da2 0xd6c0aa84db0e32)) (q (w 0x15dc1b0895b10f2 0x257a36ec8db1866 0xfe41f2804f0842 0x2e5c5138139076e) (w 0x14344b3849b022e 0x272623f84b5025a 0x1c6436e879d0ef5 0x15dc1a481ef1392))) (q (q (w 0x6dc2a185b51baa 0xd6c1c9893b12d2 0x1b7619888930e7e 0x1dec3bc85971dad) (w 0x23c4b788938f12 0x55461682fb06f6 0x1b7438d82dd06b6 0x25ba58bc96110f2)) (q (w 0x259c57b8b918f12 0xd6c0c28189163e 0x26d434e8c38963f 0x362403382bf0d7e) (w 0x25bc3c488930ef2 0xa1c1a48c3311b6 0x30b439f8b1f162e 0x1c6c16e835b02aa))))) (q (q (q (q (w 0x25409c48938dba 0xa3c186837b0222 0x25ac2eb86270452 0x1ac43608c7912da) (w 0x1dec3c0879d0dae 0x16d46ea85770312 0x6dc2a1834903de 0x21e44b0889312d2)) (q (w 0x1cfc1ad81550726 0x1b7438d82dd05f6 0x11c46d789ca861b 0xc36198830c86f7) (w 0x55436bc33112e5 0x39e2186c30d0dbb 0x1654380870b15ea 0x173c3628a289127))) (q (q (w 0x2bd624685690efa 0x2bd436080491125 0x224e3c485950efa 0xd246198f4511b5) (w 0xc34198873f1c7a 0x1002186c6dd1062 0x79c37f44019396 0xc346b141e79a8e)) (q (w 0x1b760be8cd6861b 0x1121bdc47306f5 0x25c2022c48f057e 0x15046e842bf8e6a) (w 0x2bd61df82f89063 0x166435f8e991871 0x25c43c1877b0ef2 0x15a45034b17857e)))) (q (q (q (w 0x37e46154b1f91ea 0x25343c181b70ef6 0xc457c871912a6 0x646604bb782aa) (w 0x1de461886bf17ff 0x168e3c185a31456 0x3a12615c49d0981 0x19a47824c2d8f0a)) (q (w 0x2ffa62bc7550ea6 0x159c5e34bff8892 0x2b0429a8b9c98f3 0x32ae4a988910d12) (w 0x234030800d1be9 0x17240c6850f02b6 0x1b4c36786c50b9e 0x164429987510efa))) (q (q (w 0x31e465585571e5a 0x21dc46c895301b6 0xfd438284b5025a 0x39a2655c4db0e2e) (w 0x31e45698c390aee 0xd744b7835d06b6 0x315c53788d898f3 0x2b4c0aa8031129a)) (q (w 0xd6c3bd87790aee 0x1df2537c1550062 0x16c446c857718ae 0x25340db8df918fe) (w 0x315e0aa80310936 0x1d4c4b786890ffd 0x31fc46d4cad8eaa 0x20ea63fc49b12d2)))))) (q (q (q (q (q (w 0x258c5ff483b8f06 0x1d4c3348bfe92c7 0x1de43aa8c311d32 0x25541ae89709863) (w 0x24dc188830d19af 0x3d1c47a4cd9861a 0x259c58b896e9a13 0x259a186c35b061a)) (q (w 0x1d5a186c30d0e32 0x168c4a94b1796e6 0xc44a588770e32 0x168e1ad831102aa) (w 0x168c16e8bb71295 0xd6c66c830d06ba 0xcbc1ae88d88b47 0xc442d1830d1297))) (q (q (w 0x28ac772877a861b 0xe5c2d1c9350f06 0x24b457c892f0e32 0xd6c66c81550062) (w 0x1e0c4b7430d861a 0x2dce0aa8031195a 0xd6c61883111075 0x315a5dbc1550062)) (q (w 0xd745db871b1076 0x554616835b16e6 0x32aa5b9ccd9061a 0x252c63f855718f2) (w 0x331c3aa8c310e36 0x2ede0aa803106b6 0x169c188894b18fd 0x36c46d4bb7976e)))) (q (q (q (w 0x1e143aa8535173a 0x45c188894c9863 0xc461888ed1212 0x1e142fb490982aa) (w 0x17de484832f11da 0x33641868b73176d 0x30b441d8a6e9213 0x1c1c66c830d02aa)) (q (w 0x17da41dc90905ba 0x20ec4a588db191a 0xc3466c890905ba 0x33640aa8c2c861b) (w 0x246c38d85a28bef 0x17dc497891d06ba 0x3364018839706b6 0x24722d1c30d02aa))) (q (q (w 0xc3618685a31efa 0xc322d1c5fb1431 0x3d2c18645f78012 0x5542fb803115f2) (w 0x3194598483b86b6 0x15dc2cc86bf0b62 0x1c643c1877b0ef2 0x20ec19f832b12de)) (q (w 0x17dc018830d06b6 0xe5c1868f6902aa 0x11c42398dae9077 0x252e3c18c6a9213) (w 0x2e7429a8f4112de 0x20ec2fb82e90656 0x2b42186c30d01c2 0x25ca2fbcac30d3e))))) (q (q (q (q (w 0x554186895706ba 0x29be24885c89077 0x14aa41dc3111075 0x24e2295c32d065e) (w 0x55441d8ac396fe 0x36c5ce430d861a 0x2dce2b48ce69077 0x2ede3bb86bf17fe)) (q (w 0x3aea618c4af1c11 0x1c6457b8d891126 0x2dcc6188cf09127 0x1afc1c58a29032e) (w 0x1c6445487770546 0x1732449c8930b2a 0x2eda57bcce10a1e 0xe2c51481971862))) (q (q (w 0x165438c8ded0d8a 0x1a5432a86e6832f 0x14c0288f229453 0x12442ca8efc96e7) (w 0x10643784c318f12 0x213e3c4884e98af 0x1774313866503d1 0x39c456484c498f3)) (q (w 0xe2a564c647077a 0x1a2450641918322 0x281263fccdf13aa 0x3aaa655cef90d12) (w 0x24ea656c4af0b32 0x104a66cc2cb059a 0x4ea209c7310e66 0x1a64208473396e6)))) (q (q (q (w 0x1c4c2578bfe8823 0x30c40cd83f309ea 0x3b9c20881910716 0x1c6478a82a31a3a) (w 0x2d2a57ccaf90b2a 0x1a244d74b4b8cb6 0x337e2498b32935f 0x13ba52dc0db14b5)) (q (w 0x2aa2670c4af0b32 0x1a2448a4ce78f06 0xa0a632cce518ca 0x17821dfc3bf068e) (w 0x1fec15645e18a86 0xab61858a8f0512 0x1fee2b485590891 0x35ee13882730c01))) (q (q (w 0xcc462c8b910ef5 0x1c644cc89669723 0x2666198815f1722 0x25bc0cbc789032d) (w 0x5409a811712ce 0x34d417c8a81019a 0xcc46eb893b0726 0x29843628a629723)) (q (w 0x17ec68e87771872 0x3702530c15f0f12 0xa9c5c880691cee 0x266410a830d0732) (w 0x2bda531c3311276 0x65c5308bb70a4e 0x2a0400a896f0f12 0x85425a812d1a6a))))))) (q (q (q (q (q (q (w 0x65e6eb893b18b2 0x65c03481011ea5 0xe4c53181a31a6a 0xcc449d8999042a) (w 0x4dc1178946832f 0x2fbc0d381b30616 0x2e4406681171546 0x10fc17c896712da)) (q (w 0x65c38387190e2e 0x24ec4b0830d1332 0x25b20cbc2150662 0x3c8c27a851307de) (w 0x4b416487131f6e 0x44417c896112b6 0x33406f8719055a 0x16d42bb85e11392))) (q (q (w 0x150c6ea83991f06 0x8540cb8969036e 0x21e4135830d096a 0x65e198893b12b6) (w 0x27f450c8ee31125 0x2554169830d1746 0x30cc1c9819712e2 0x1cc419441a7985e)) (q (w 0x1f5441b81e302a2 0x37c42388450f52 0x150429b813b0b1a 0x5547c18b25012e) (w 0x25e0db830d0732 0x277c679826b0f49 0xb4c1828289114e 0xe64089809712e2)))) (q (q (q (w 0x33cc5d18305060e 0xb4c0d38a07036e 0x26b4453897112aa 0x57c186819713be) (w 0x30bc1888c33185e 0x14dc25e8168832f 0xcc446d41a78a82 0x3424156c3490367)) (q (w 0x9440594197832e 0x8542fd896e887f 0xcc471e8331055a 0x1cc60cb8c33185e) (w 0xcbc47a82150b45 0x30cc398897119e2 0x65c39e873b185e 0x28ac3c18e52832f))) (q (q (w 0x3d8c3a945a392a6 0x224e7aa87b88e63 0x31742d885771a39 0x8c02b4947925e) (w 0x331c39887549333 0x319419687fe8e63 0x28ac3a9855f0d12 0x25c3d249c98f06)) (q (w 0xc1c18281130512 0xcb41698cf31746 0xe644e4896f1352 0x168c3988cc90b52) (w 0x30b40af8031061a 0x1cc204bc155032e 0xc46168097036e 0x3cea04bc155032e))))) (q (q (q (q (w 0x9ac0af892902ce 0x157c4a345a39e82 0x1e0c63585350ae6 0x25a2d4c32b126a) (w 0x36ac5d847318622 0x25ac5b18e8902f6 0x31ac09a8a9b0a6a 0x25a44b780e10f06)) (q (w 0xbec0aa8031123a 0x1cc42d18f41012e 0x25c38d85a9032e 0x65c39885a31e82) (w 0x5ee2ce8de6812f 0x16764da80670119 0x25c0db85a31ea1 0x23ca04bc1970e62))) (q (q (w 0x339c2d1c96f065e 0x30440aa81970062 0x3c442954097812e 0x25cc1988a1d0062) (w 0xc120cbc155012e 0x255c1698cf31886 0x6dc4f188ab061a 0x24647a185351412)) (q (w 0xc41c98197065a 0x25c4b98331143a 0x28fa0cbc31102aa 0x65c561430d8406) (w 0x350a04bc155012e 0x1cd476d415589ee 0x15bc2ae8ef8832f 0x16a638284d68a57)))) (q (q (q (w 0x3a6a398c23b1e25 0xf5452848ab9dea 0x2d5a494c65b0432 0xae46e0494789ee) (w 0x6340ec82b98106 0x4a40c7816e9393 0x1a3c5f340c7818e 0x28fe34a86f082df)) (q (w 0xfcc24a8f21186d 0x251c42785c9031e 0x3b640aa8d1d1b5a 0x16542548a9f0e32) (w 0xd745d1415589ee 0x398435d494785a6 0x114c2ff4a6188ea 0x5f60be8ece94c7))) (q (q (w 0x2a7e1f386450c51 0x2b0e25684ab02b9 0x368a5abc73d0a65 0xcec4ac4b918e76) (w 0x2f9e4c588ff176f 0x2162616c52509ad 0x2f9a42cc8610c82 0x6340ae4c379866)) (q (w 0x84e10983b29887 0x5dc56180331f69 0x89c109403382e2 0x89e39a87568427) (w 0x35407381a71849 0x69e1de86471716 0x3ac05b80b50dfd 0x2d609a81390042)))))) (q (q (q (q (q (w 0x2b0e38d8651166d 0x223240fc657103d 0x31ca59bc10301e6 0x309627184e10236) (w 0x36a262cc0f51eed 0xa3c6074d0989ee 0x10ec22386a89a87 0x22340798f029b13)) (q (w 0x316448f80370412 0x1d6439c8e2e9b47 0x3b126d5c57114ee 0x37063288dad8e2e) (w 0x247c6e8cfdb11fd 0x3b4a62ccda318b2 0x36c6bf4da39966 0x379e2b887589bab))) (q (q (w 0x1a7c26b8c590c29 0x1c2c39b8ceb1d72 0x1cd40394c598e12 0xcdc6ff4ded9422) (w 0x11044e481769beb 0x164478a49c980d2 0x37fe3c88ab09bf3 0x139a704c55b1e5d)) (q (w 0x124c3774e2f8afe 0x2ebe3928bae9ca7 0x139a730c0731319 0x45c6e98da51e32) (w 0x2d4e1db8b529cd3 0x257646e868912b9 0xfc2610c0df1841 0x1a4464a44e989d2)))) (q (q (q (w 0x39de06c8d7e992b 0x39e602981b50271 0x1bfa73fc5771bb5 0x1cbc6864e9b8e52) (w 0x35d61b68d749a1b 0x135c4cf801107c1 0x3aae38587390e6e 0x641d783b309a1)) (q (w 0x3aee224801b0022 0x1d52719c1171c65 0x20a42b185030e96 0x325447f4ec58b4e) (w 0x3b1e19a88fc992b 0x3e4c5a7820d0761 0x22a26a8cd510cb2 0x3b3e43f88730686))) (q (q (w 0x3b5e1eb83cf1de1 0x472566c6571599 0x4761848305030a 0x486258812109e1) (w 0x3b6e166872f0dfd 0x13c20ccc5310331 0x209ec145027a 0x12bc2758b450b32)) (q (w 0x2d162f28b7c8a63 0x2e425becdbb0c01 0x105462b4dbb8e2e 0x39a220ac4d309ae) (w 0x295262bc64507ce 0x1d4a734c2df0416 0x15546b54ee38f22 0x3b966ef8cf49ad7))))) (q (q (q (q (w 0x3b9e34386950021 0x323c1ee8b5b0021 0x1cdc3448a389de3 0x1e3c412858f1dae) (w 0x13c40d18b64904b 0xfcc6b9870115c2 0x284c3c7882513ca 0x33468484a91142)) (q (w 0x17c453980ff119a 0x36cc70d8a12904b 0x3a3a412c8251416 0xcdc4b64ae180d2) (w 0x171c27a851096cb 0x5d406381770332 0x21841eb803507e6 0xb8472587551326))) (q (q (w 0x15c4383870d0e26 0x27b452a81051cd2 0x261c450812d012e 0xc744664861942a) (w 0x218617d88611a13 0x3e44f680971199 0x15145cf4d73820a 0x16341b98d02973f)) (q (w 0x203c41587bb0f42 0x454012844d0796 0x16c45cf83fd012a 0x4d454b8c97175a) (w 0xf2e2a280db0276 0x203e39c87371ddd 0x1a4c3a987590ace 0x30c45fe884e9057)))) (q (q (q (w 0x2e7e3818e5e909f 0x69608a81a50269 0x4d436e817f1441 0x19cc411417f822a) (w 0x12442818f8897fb 0x16d40da87b29863 0x160c2418b5d0a8e 0x217635c885d0af6)) (q (w 0x1d1a53dc72f14f5 0x3e3a681c7270a72 0x12a427c84d7151a 0x282c1b589f915de) (w 0x169c174875b1f56 0x15c443081f91ae6 0xc444a88331142a 0x284a430c319130e))) (q (q (w 0x15c44308a171456 0x261c19888f1142a 0x25c68448618632 0x21844f68319130e) (w 0x261c4b6832f12da 0x2e8c46648618632 0xb4c53989f9063a 0x25441988a1506ba)) (q (w 0x29ce18c89870622 0x2e8c4fc84f71049 0xb4c53980ff119a 0xcc450a856306ba) (w 0xc644c3831112a2 0x23c427b8aee904b 0xb4c5d1832f13f2 0x25441988a1506ba))))))))) (q (q (q (q (q (q (q (q (w 0x29ce18c89870622 0x284c415c78f1055 0x261c4b68331142a 0x2a364308a030632) (w 0xef44df84911695 0x14d42ab8eef097e 0x191c1ac89be95df 0x29be2848a6e86b3)) (q (w 0x12fc68f854d1475 0x338c1de80e303ba 0x46453789bf1592 0x16441ac8307060a) (w 0x2b043448eef0a2a 0xfd44fc849b15de 0x23c45098af90822 0x285c01887851d0a))) (q (q (w 0x23345468a0b15ce 0x280c41289ed012e 0x275c4d2889f10c2 0xcc450a835d05a6) (w 0x261c188895112da 0x126c4fc43598632 0x2b0457c841115de 0x12d45738a170062)) (q (w 0x1e3c1888319130e 0x3fc6a6880e8823 0x27b2412ca390a0a 0x1e3c46688250822) (w 0x10444158a0a8823 0xcc450a83590ce6 0x104618c898712da 0x104404b8a7313d9)))) (q (q (q (w 0x284c18c898712da 0x209610e86168823 0x23c2415c6551621 0xcc450a8571065e) (w 0x2b02430c319130e 0x115c2da49d78f06 0x197c5ae848313f3 0x6dc18287670522)) (q (w 0x34fc466857b0b06 0x275c50b80010e5e 0xb4c4d2889f10c2 0x25441988a1506ba) (w 0x261c50186730622 0x11e2430ca130632 0x27b40588a170062 0x19cc2088a1310c2))) (q (q (w 0x25b41988a1506b2 0x24ca1acc319130e 0x134a208c3591f22 0x1d4a23cc4a909f6) (w 0x1a4c3c88e19101e 0xd645b28932901f 0x23c419a896c90c3 0x24cc4308a15101e)) (q (w 0x282c208898706b2 0x1e444308a14901f 0x3192430c411130e 0x3845c3489f8ab6) (w 0x233429a857113da 0x2854489831f18d6 0xcd419b833311e2 0x203c1ac893312da))))) (q (q (q (q (w 0x203e208898710c2 0x3bbc3378c0b04f9 0x157c2b986e913da 0x1a6c46685350ae2) (w 0x2854489831f18d6 0xcd419b833311e2 0x218416183591266 0x26fc32d8411130e)) (q (w 0x209a1acc96d101e 0x1a445324411861a 0xd64509480f92c6 0x31841018a3c86b3) (w 0x21865d284c51856 0x1b1436988210b9d 0x20862ab85911bf2 0x21da466c0c30331))) (q (q (w 0xcfc43748f1862a 0x24ce25584489227 0x223443b83111e15 0x21de00a80130016) (w 0x11224a8c7911149 0x1d6471587390d4a 0x21da4b1c57114ee 0xcd442f487791e2)) (q (w 0x1c043c88aa891e3 0x261e3ca88a492db 0x209631f86931049 0x22a4421896d1149) (w 0x217c439834f0696 0x149423c80ed01fe 0x13b438c80010b42 0x214026804914e2)))) (q (q (q (w 0x12d400a800b0026 0x22a43c38d94934b 0xcd41a7834b10fe 0x38c422449bf8682) (w 0x1c4c382880e93db 0x2eec5af87351086 0x71c4468ecf067e 0x12400980fb0296)) (q (w 0x21cc02380150016 0x156c3c389ec901f 0x22a415f88430ada 0xd3c1a589bf10fe) (w 0x203c42f8341066a 0x21cc00a800b0026 0x203e53d8bd8857f 0x21403f808710ee))) (q (q (w 0xafc456857f137f 0x5400580131132 0xafe18e89a5112a 0x1245ce8c1f0b61) (w 0x252c45249a5809a 0xc74439833f1086 0x400a80130016 0x22a40e389ed911a)) (q (w 0x14d42a2854310be 0x2c15f886b1132 0x244a501c0150026 0x227445286571832) (w 0xedc2108889077a 0x71c44a888d172e 0x15dc23f885f09da 0x26942d885b501ca)))))) (q (q (q (q (q (w 0x11c02481a31406 0xc744398899009a 0x4c00582bf10d6 0x39940dd4913802a) (w 0x22b404c80930fba 0x4f42bb87190b5a 0x2eb444a849909da 0xf44d28b9d0982)) (q (w 0x4b444c804d1116 0x57c066801510d6 0x124489814b021e 0xafc18e8013008e) (w 0xc7c4f640938016 0x24c29a85431152 0x4c44c82bf10d6 0x4d2049c0150016))) (q (q (w 0x2e4a087c1150352 0x1d5209ecad3022e 0x1c2c5e2814b8f0e 0x21402680490e0a) (w 0x8c0ee83a4857f 0x134c6928873145e 0x1bf42518309051e 0x16ac2718a210932)) (q (w 0x4d442f8a870122 0x35fc0bf813d026e 0x540058013022e 0x21dc043808500fe) (w 0x203c45649138a6a 0x1fc5388719101f 0x15dc43b8087010a 0x2696026804909da)))) (q (q (q (w 0x3b6438089510ea9 0x150c43f88a9057e 0x22644d2886b012e 0x14d400a800b0026) (w 0x22943c5877a857f 0xd74550887f1096 0x5400580131502 0x2142cf835b10ee)) (q (w 0x21dc15f8895022e 0x254600a80931e66 0x15fc3aa87871095 0x150c569887f1152) (w 0x2a9c4f6c86b012e 0x244c066853512a2 0x3ccc43b82bf112a 0x2c00988990126))) (q (q (w 0x15fc0184951802a 0x21ac2a18ad31152 0x5400580131486 0x2f62501c53510ee) (w 0x1fc5d18a0b85a6 0x284e43b8087010a 0x134c4f64a15912a 0x280c50a89510e0a)) (q (w 0xafc44a8913019a 0x2c00988990a6a 0x21dc00a80931e66 0x244e3c588a4857f) (w 0x25c4a8c31910fd 0x2e74070887313db 0x540498f33057e 0x2856324889c9407))))) (q (q (q (q (w 0x38ec1fc8af1114a 0x188c450848318e6 0x1bd42508d3b0d62 0x29ac2d684e3036a) (w 0xf42bf8e2f06ea 0xb2c184828f1106 0x128643b8ea3022e 0x357a50bc6c11149)) (q (w 0x843d44a3981ba 0x6d440481350272 0x222c01e8c0f06f2 0x303445448099106) (w 0x39dc42f8ccf147b 0xc6443984a11096 0x2c009889910fe 0x24c7998877057e))) (q (q (w 0x2145018a87002a 0x2f62501c07f010e 0x21c042807f06ba 0xa243de4a6f90ee) (w 0x29bc1858a8f0732 0x4e42da8021012a 0x280c0db8a23026a 0x220c445803d022e)) (q (w 0x3ccc00580131132 0xafc43b80150126 0x168429281709407 0x6dc4a841719642) (w 0x13b42bb85b114df 0x3ccc15f804d0092 0x4c00a88990126 0x12647444a738016)))) (q (q (q (w 0x4c53884f110d6 0x13400a800b0092 0x2a3438c8170951b 0x6bc42f8a7310e6) (w 0x13b42bb85b10346 0x1340248a03112a 0x2c0098899010a 0xafc00a80931e66)) (q (w 0x12844d2889482e3 0x2c0098899115a 0xafc00a80931e66 0x269638c8a8c8943) (w 0xe9419284a3017d 0x24401181b7181e 0x4dc09a828f03ba 0x45c0bf8ea30612))) (q (q (w 0x12843ad89a5112a 0x21cc08682cb145e 0x4c44c888b007a 0x540498f330016) (w 0x2fe06682bf10ee 0x35fc5ce8d2510bd 0x21dc00a800b0026 0x3a0c4354325819a)) (q (w 0x1240098a711b62 0xbec02680150016 0x22b2250c0cd10ee 0x15dc2508719137e) (w 0x2fc192889509da 0x4c44c804d0092 0x540498f330016 0xdac5404093857e))))))) (q (q (q (q (q (q (w 0x2c009873b115a 0x5c205fc877002a 0x1a0442f40938126 0x2a04224833d079e) (w 0x4c39a873d1152 0x5c638580150016 0x1bf41ac86230611 0x38bc35884e31b1e)) (q (w 0x5c44568d3b0afe 0x1c243808721017e 0x2fe43b81170096 0x1ac445086531c75) (w 0x1bd41848d3b0c46 0x15fc71784e30dfa 0x30b20b8c877022e 0x1e0471d859f0832))) (q (q (w 0xafe50b8717010a 0xc961ad80931142 0xdae58c802b0bfd 0x204220cc1b51e6d) (w 0xf436e817d0042 0x2544439417d9106 0x4d451784a1836e 0x1a0643b80210046)) (q (w 0x4dc09c80dd0941 0x10640be83a50d02 0xfdc26d8325045a 0x24c05f81711096) (w 0x5400580131132 0xc2414784a30932 0x21dc37e8ba3022e 0xcdc18c887281bb)))) (q (q (q (w 0x217c66788a902fb 0x6dc0d7887f06f2 0x5400580131096 0xa3c01e87c11016) (w 0x8402b43259116 0x1ed419281350272 0xa3c445803d0f76 0xafe15f809286f3)) (q (w 0x2c8c2ff84571a91 0x135c1db83d5113a 0x1264445803d1b4a 0x135a250c5350df2) (w 0x8b4250885907aa 0x16d429a82bf06b2 0x4d409c8021012a 0x160426e8379036a))) (q (q (w 0x2e8c184835b01ba 0x45c26d84990dfa 0x2fc0b8884b07ee 0x2c00988990126) (w 0x2232010c877002a 0x21cc18c88251866 0xf541848c190596 0x18fc42c861d114a)) (q (w 0x21dc00a800b0026 0x1b7c3ce40dd8c32 0xe4c55a84d70e9e 0x87438187050f62) (w 0x21cc3c0877d1012 0xb5c16986b10526 0xc2452982cb05aa 0x4c42588771132))))) (q (q (q (q (w 0xf541ad80150016 0x1a1c2458932857f 0x14d44528e4709ae 0x108c0da80950b6a) (w 0xa3c340865914ae 0x11c44583d5057e 0x15dc05f83f7009a 0x289c06e84e30b02)) (q (w 0x4c44c81710042 0x136c288850d0016 0x3ccc43b81170126 0x1b6c3c042bf802a) (w 0x11c21185a90ef6 0x275c4544379809a 0xedc2ff86730e82 0x14d4452865b06f2))) (q (q (w 0x1bfc0da80950b6a 0x222c14782fd14ae 0x175c1ad83f710ee 0x16d40b280b486f3) (w 0x78404a87cb026a 0xa4c1d287ab1012 0xb5416b82d31a8e 0xc2452986f70596)) (q (w 0x22742eb868106f2 0x222c01e80dd057e 0x5c442584b51106 0x16042bb8a27017e) (w 0x1444286802109c6 0x3ccc08b809309b6 0x2c009889910ee 0x285c3c040dd802a)))) (q (q (q (w 0xd6c06e88a10e2e 0x15dc05f81711096 0x1444286802109c6 0x3ccc08b809309b6) (w 0x2c009889910ee 0x285c31b40dd802a 0x12c11788a10ca6 0x22a20b2c877009a)) (q (w 0x21fc29a85490296 0x2543e585b5016a 0xe943d581b5164a 0xb5416b81650d02) (w 0x3a8c18586f70df6 0x220c01e80dd1746 0x2fc0b8884b096a 0x143401084e30b02))) (q (q (w 0x45c04984db0a22 0x4c44c88771e66 0x282a05ac0150016 0x21dc043808500fe) (w 0x2fc1928308817f 0x160443b81171426 0x138c05a8139036a 0x5c428681170042)) (q (w 0x3ccc04984db0a22 0x2c00988771132 0xcdc6a14021802a 0xb2c75188a90612) (w 0x349443f8873199e 0x4d442f81b5036e 0x840668d7f02fe 0x143425a81711096)))))) (q (q (q (q (q (w 0xf426d81170a22 0x2c00988991116 0x21dc00a8f330126 0x77418682068043) (w 0x2f345b181370046 0x208c291867906a6 0x6dc4418c0f029e 0x1f643d787b3035e)) (q (w 0x1f843e088050fbe 0x6d401e828f0f76 0x150c74381a91116 0x2d60db887f02fa) (w 0xc6408682b71c01 0x1e1c3bd83a30332 0x2a8442580310e32 0x2c435887700fe))) (q (q (w 0x28ba05fc0150026 0x21dc5e681371332 0x1eec3da87c10fbe 0x2fc1aa888b007a) (w 0x13e443580b51152 0x8444a809307ee 0x217c0db887f0346 0x1f04402835b035e)) (q (w 0x6d401e81a9051e 0x2c00988991e66 0x226205ac88b002a 0x4c00a80bf94de) (w 0xcdc45440dd8016 0xf43ad8ccf181e 0x2f6201ec87f1116 0x21cc01e88ad1542)))) (q (q (q (w 0xa3c05a851301ba 0x21403f83070612 0x6d443b8093010e 0x6bc42f81b70352) (w 0x4c00a88991e66 0xdb45ec40b58016 0x21403f803d115a 0xe8a01ec877010e)) (q (w 0xd3442182b71226 0xdcc4258ccf1152 0x2c009835b007a 0xf643b801510fe) (w 0x229206ec6571149 0x3c8c450814f8ca2 0x222c06e889d1abe 0x229206ec8771106))) (q (q (w 0xf406e82550586 0x6d40d1804b008e 0x217c0db887f0352 0x2c0098899035e) (w 0x2d40978a2f03f2 0xf643b80151e66 0x11c32d82c304a9 0x144c06ec8a50096)) (q (w 0x24c51781f9007a 0x22640db887f10ee 0x2d4097800b0026 0x2fa01ec0151e66) (w 0x54799800b0026 0x3ca201ec03d10e6 0x398a05ac2230bce 0x21dc005839906ba))))) (q (q (q (q (w 0x38f438c8cac817f 0x4c1b1835d1096 0xbec02680150016 0x39d20b2c43b10ee) (w 0xf8445280bf054e 0x11c09d80cd1786 0x24c27c8f330096 0x2c4468021112a)) (q (w 0x95205fc0150026 0x222c5b988a1029e 0x21dc02580471106 0x24c27c8889017e) (w 0xe641538021112a 0x2c4468f33007a 0x2f6205fc0150026 0x1fc0098283065a))) (q (q (w 0x59405f8087010a 0x2c0098319111a 0x10ec0108895002a 0x22a419e8bd8817f) (w 0x2fc2ae855b10be 0x4c043808500fe 0x22a205fc0150016 0x2c64339867d0eae)) (q (w 0xd6410e8283113a 0x7e400987010e3a 0x1c4452a885e829f 0x1b04454863d1b7a) (w 0x15dc2d088a51456 0x12c024871d09ea 0x4c44c8085009a 0x59625480150016)))) (q (q (q (w 0x22b406683630e65 0x222c383871905f2 0x2e0a0b8c8771106 0x22a46de885f020a) (w 0x15dc2d088a51456 0x5941ac817109ea 0x2264042804d0092 0x12a400a800b0026)) (q (w 0xbe42bb8c1c82cb 0x59429a84cb0b62 0x3ccc44c804d0092 0x13e444484a9007a) (w 0x2fc01088950126 0x54009800b111a 0x21403f831903b2 0xd142b8885e82cb))) (q (q (w 0x1c1c432886f077e 0x132c2d8857709ea 0x12a402680490a6a 0x54009800b111a) (w 0x2bfc111806e82e3 0x4140bb8bc308ca 0x28ac4548dbd10be 0x13d42bb85a1114a)) (q (w 0x1340248171029e 0x3ccc00580131132 0x24c27c84a9002a 0x1fc0ec8021112a) (w 0x2fc18c8165010a 0x3c2c446403d807a 0x2fe19b8bd880df 0x53e01e8a3d10e5)))))))) (q (q (q (q (q (q (w 0x275c3ab87011e4d 0x596042804d0092 0x15c442f833517b1 0x21403f88a502ca) (w 0x540058013010e 0x59601088950952 0xf840ff8c4716b5 0x1a4c4378449113a)) (q (w 0x229434d86890d32 0x21dc005814f02ca 0x8444a809309f2 0x52a010c03d10e6) (w 0x2c009884b0062 0x27b4435403d802a 0x2c0098f330042 0x7e406e414f802a))) (q (q (w 0x384517809710fe 0x144c0a7887310ee 0x2c009802110d6 0x282c00a8f330126) (w 0x21dc043808500fe 0x82049c31d0043 0xc6c43940dd863e 0x229439a8ce6829f)) (q (w 0x21ca0b2c0210002 0x594437833f063a 0x2c009888d0042 0x223206ec0dd002a) (w 0x54009800b0686 0x594049887282cb 0x53a049c0dd1152 0x3744548093017e)))) (q (q (q (w 0x84043808500fe 0xf45508a808043 0x296c26088a90a6a 0x2c009811701b6) (w 0xf624d8877002a 0xf601e831b10cd 0x108a049c6bd0c6d 0x11e02680470922)) (q (w 0x22245f780931141 0x21dc026804b008e 0xef450a88a0808f 0x2222025c87717de) (w 0xedc023804b0cb6 0x14d43fd8b97114a 0x4c42f814f1e66 0xba401e80150016))) (q (q (w 0x2bdc45240478042 0x15dc26d84b50042 0x21dc00a8f3315a6 0x53c02381cf130e) (w 0x5401e885f05d2 0xf6010800b0026 0x25c023c31d10cd 0x4c005803d111a)) (q (w 0x1654407403d802a 0x219c27f84ed0aee 0xf444a8951012e 0x21403f804d0092) (w 0xf60108877010e 0x13b438c8577101d 0x12425484f71db2 0x2a1c0108877009a))))) (q (q (q (q (w 0x1fc0438085007a 0x22544a38bd8807b 0x2144a88877007a 0xf6023807f010e) (w 0x11e01e833510e5 0x22a4421879312c5 0xcac19b887f0666 0x21cc010804710be)) (q (w 0x2c0098a81007a 0xcac57d4047802a 0x2a0401e8873021a 0x11c00a800b0026) (w 0x38ac6c18448808f 0x22a4421806b0ad6 0x21419b8333042e 0x5400580131502))) (q (q (w 0x1e4c4544049839e 0x21cc01083370092 0x2c0098a81007a 0x3c2a010c047002a) (w 0x540058013007a 0x21fc01088f0808f 0x2c0098a81008e 0x2e01e8873002a)) (q (w 0x1b9a009c2b70745 0x7fc51740158d0e 0x19241ac402181c2 0x11e30c83f2807b) (w 0xfd2024c6190d99 0x17941ac404b8c32 0x1fe2f58358809b 0xd62042c62f06b1)))) (q (q (q (w 0x18cc1ac40878d82 0x2fe31c83588127 0xd6206ec63506b1 0x18f41ac414f8c6e) (w 0x5c630c823e82cb 0xd620bec6190531 0x192c1ac41e18c9e 0xa6638f8358847f)) (q (w 0xd6215fc65306b1 0x19441ac43258c9a 0xde638e835886ab 0xd621d2c71706b1) (w 0x17b41ac423b8476 0xfce3168358877f 0xd621fac6bd06b1 0x1b241ac44498d8e))) (q (q (w 0x137636183588943 0xd621f7c3ef06b1 0x18c41ac4237846e 0x8e611c835889db) (w 0xd62291cabb06b1 0x2d441ac45a996c2 0x17ae5a183588bcb 0xd622f6cbcb06b1)) (q (w 0x300c1ac46199792 0x184630883588c3b 0xd62316cb0506b1 0x308c1ac462f9a26) (w 0x18ce67d83588c63 0xd6231acc9306b1 0x2afc1ac463797b6 0x18f66f583588c73)))))) (q (q (q (q (w 0xd62324c87b06b1 0x2dbc1ac464b948e 0x90e12183588c9b 0xd621ecc3d906b1) (w 0x31ec1ac464f95a2 0x194e59a83588ca3 0xd6233ccb2906b1 0x1b841ac46819bf6)) (q (w 0x1b0661a83588d7b 0xd6231dc63b06b1 0x32dc1ac46c3961e 0x8f611e83588d8f) (w 0xd62364cc8106b1 0x10241ac46cd969a 0x1b6e76f83588813 0xd62171c2e306b1))) (q (q (w 0x1fe41ac46dd9922 0x2b605683588dbf 0xd62370ca6d06b1 0x1f9c1ac46f79d6a) (w 0x1c7657e83588e2f 0xd6238fce2706b1 0x388c1ac47339c2a 0x1d3e5a383588e83)) (q (w 0xd623c9ceed06b1 0x306c1ac411f823e 0x17de2fb83588f63 0xd62398c73106b1) (w 0x36b41ac47cb935e 0x1f9e5c883588fbf 0xd623fccdc106b1 0x36ec1ac47fb9586)))) (q (q (w 0x202e5a283589013 0x2fa1acca4d06b1 0x203e1aa82990476 0x204632d84931bc5) (w 0x209639a814b00dd 0x2504692832f10bd 0x52c446809710d6 0x2c5408735104a)) (w 0x104b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(4,16911966261),(5,135),(8,128657491853445),(9,1153027620231028896),(10,77380144857965714686648528),(12,128657491853459),(13,128657491853475),(14,131952268165252),(16,3726625139097782820889),(22,574470677118448055489593131141),(23,138551351410741),(24,139105066270805),(25,4462657539038467096229121128374420),(28,990910679573217413),(30,132506789388390),(31,57179973951495),(34,9445818460806594273425),(35,13423403111),(36,1144045712696524903),(37,14362927207),(38,15369789542),(42,1188963496839159812),(43,1188989885118226436),(46,7674638256168789745804),(47,534852968530387177594783252633),(50,900803498022609028),(55,864790095374467204),(57,9371954912322101698613),(62,14942214005766452543494),(63,15772442726),(66,135805726679142),(67,140203907735654),(69,76472712330718781350584469),(70,95668115996806),(73,9076870068534930620518),(75,5704785945),(83,8560230599291517042833),(84,105015240040582),(86,5192923331761462159490067138797670),(88,123153825833025),(89,1062977070777671843),(90,1058471819668267181),(92,238708374248824851),(95,9076843043636752203878),(99,55011917754734938669858956),(101,1153060609002799309),(110,9076870068534930358374),(116,72242025639115965536231564),(118,729669461565677652),(133,35738087776294),(135,436879402505281556),(142,84023517550922875531362322),(143,4990047234985534171455081400459319),(144,9076770979995400216723),(148,819742003801809042),(149,963870386419859607),(158,29319882611912367979831316),(161,8560081975006121369749),(165,1148557009979408577),(167,1071984267951915110),(170,9445881516150522306773),(176,53331682893845),(178,9076870065234516426854),(179,1139543211976794269),(180,17282012691426659095524608977703845892),(183,1058473471150235812),(184,819750800901554279),(189,77078245363381793302241437),(190,100067035111527),(191,391843406231576596),(192,571991241227755547),(193,4362313752),(200,864796144030826657),(203,1148557009375502556),(204,14966546578),(210,247715023881969684),(211,250093207523070283724399869958),(217,85770296107036),(221,1582186419313723367543556622385158),(222,1947304459941199242945950717706246),(240,132506789159014),(243,7971289056390106629433195319312388),(247,860218),(265,8449559144797226287238),(267,5903669758649777143948),(274,8707894651364685750405),(275,140204713017564),(277,1324114368627269669),(280,1324087980348203042),(281,1324114368627269666),(283,11208515686),(284,11745419366),(285,12282290278),(286,1044943977483362406),(287,128108474212454),(289,9076883580983482564710),(293,1139543212245663925),(303,49515893028487522547644576202355933219),(310,9335137989765656584340),(315,3837377684774584688677),(316,16912474191),(321,99516876472364),(326,99514325671999),(332,16577388646),(338,1004350551364132889),(342,10470006849),(343,1085464828586475654),(344,106114751643782),(346,1085473624947933318),(348,95118293082245),(351,15638012006),(352,5192893615759615162255549444726960),(359,4706034071859358215387355275894882),(360,982954919705794484848919207942),(364,463922444504834121),(365,549493036313698323),(369,9224403478281526370406),(370,968391031631978653),(373,8892393620597372223599),(390,119989614136321549866778630),(402,15638241382),(426,16175145062),(428,1148550411298848870),(434,572024229798092847),(435,1139541012886429792),(436,119686534117683002794442758),(437,3984965150914137309189),(439,172881056634402425068398018199786461724678),(440,1139543212245614773),(443,1582186424452580546205703156662278),(444,16577650790),(445,14361993295),(446,869299743725060230),(447,131406605836410),(452,1148522920622030982),(454,139650863194294),(455,1825580282690812405835944039596036),(463,435807185773713844138603446325),(466,17114783846),(468,117656267792451),(471,887298196832829572),(472,109412279795844),(473,950348591616016516),(474,1022406185653944452),(479,15235047526),(482,1153060609002676381),(484,11953868503918762827780),(485,136129065402321976787519673158081850843142),(486,11953940565911115702276),(492,1085496717242605670),(495,116561655931021),(496,1026932878649892996),(497,1026937276964839556),(500,179226167279687),(501,179227241021511),(502,179227241136199),(503,118210990497894),(504,14362935495),(505,131406874861670),(506,132507192090726),(512,529870376669163829950157144080),(516,9408979020804116889702),(520,17614319690372888063741562890643193862),(521,2515323353119827304677773939015700),(522,5192893616968504065860734058627220),(524,436900842579345425),(526,72844274669416807463665804),(534,70124191539250145991589913),(538,14942340130748496445506),(539,83019436843078),(540,923326993851793540),(543,1062975418288971939),(544,8117382639083049926789),(545,986377388634980484),(546,1058434982672908420),(548,140203773485158),(551,53332622811168),(557,140754468610253),(571,463922444504809545),(572,990910129816936596),(573,163423802844805316831514509316),(574,477897147109416773485173669941),(577,18445188629502782599727253331441336326),(579,77380587633862829611196548),(580,237708971168674583382570696710),(587,1008921229187940496),(592,140203772993638),(595,14647120165776485146642),(601,9224371956933029175443),(603,53331616079897),(604,59380608049219),(605,3837377677628765667349),(611,8560320693827207323812),(612,8707894648615906992292),(622,132507191599206),(623,77380661420846271946096712),(628,122610110759111),(630,131404995551334),(633,10470006837),(645,6309484598225279606834),(657,7969961829224621981798),(661,8634085154322931490912),(664,74357018553099709329178777),(669,572010485097168925),(680,168796006615221842187011064880922290601988),(700,53332421566534),(708,12913153249393756520478),(709,14462814860124271362078),(710,12913288357382577635358),(718,584378427197184580958391869574),(719,1008928926708973726),(720,1144037465621479582),(721,16107405377),(722,1144036915530088606),(724,1031442525658071142),(750,255045572327589054522597621764),(752,4612122914322634711060),(753,16911966253),(754,1031441426146426982),(757,129757741342822),(758,9408924972660584661094),(763,77380587633865029775368294),(765,1085480221749313693),(776,1062975419295572070),(780,9408965492959381577830),(782,77380661380295731948421222),(784,954846692409614360),(790,1148547113166618726),(791,1071984266945257574),(792,77077913394053206253109350),(793,1062975419631042662),(794,1062975419899781222),(795,1148550411500175462),(796,77078356138411930988626022),(797,1071974922304405606),(798,9445881521099397914726),(804,1139543212245418086),(805,1148557009375182950),(806,1085497267937640550),(807,1062977070777794662),(808,628947897750370604594906054758),(809,77380661380308925886742630),(816,596749970494485033661232152710),(828,8781695138458540515430),(832,132506520494182),(833,269902968788186869195566759980),(851,1135039063399366828),(855,67103352950434535405985812),(860,1648378493627318318),(861,1648386740300103726),(862,1085493416425791590),(864,9076829499850306502758),(865,8191322758109136601190),(867,7969961826475842773094),(868,125907236135014),(869,1144046262788374702),(870,77077913344504261818499174),(875,139646433468481),(877,9408924969360372056166),(878,9408924974859540832358),(879,9445818464107209531494),(880,1108016365586137190),(881,1139548708125507612),(891,633901773896662856316933963878),(907,8560081978854344818790),(910,139103590260838),(911,125907370434662),(920,1148550409419677798),(921,1108016365787439206),(928,574464024742419781414476505113),(933,139105067008126),(935,9076883580983482826854),(942,1053962173263970376),(944,1204381815134998452524159677858376845160276014),(958,1153061708313116862),(959,131957100593356),(969,68614657803417267515474022),(975,247607956756579826726766428164),(976,14352044320389790793794),(977,14499438098204019703812),(978,23575861470594266571079686),(979,71032730632416633300484259),(980,14647012050793696116740),(981,14794586003383372529668),(982,14794766178158820032578),(983,14610172612439680614406),(984,1071982619825324134),(985,15089787958356128956422),(988,29319845709387882234544132),(989,14351918195407746891782),(990,14462598659850004201478),(991,14757800630218742456338),(992,14794640053176776130566),(993,15052948535398095282194),(994,3763523139640452431888),(996,9335083949869401145408),(997,9408979020804519182438),(999,633898146602663648769634336941),(1000,454914145604149284),(1001,60480052568134),(1002,3219739),(1005,3350811),(1006,69827175915551),(1007,9408924972660584398950),(1009,3252517),(1010,3285285),(1011,9408947492306915049574),(1012,3350821),(1014,3252519),(1016,3350823),(1017,3219755),(1018,2150098839976533167854894152990724),(1019,3350827),(1020,1148550411298586726),(1021,1148550411298725990),(1022,563017030409297997),(1023,1139539363417530426),(1024,3219773),(1027,3350845),(1028,1148547111690059878),(1029,129757741351014),(1030,89070240825351),(1031,1085491768299282534),(1032,1085478024404041873),(1033,3252549),(1034,3285317),(1036,105565197139996),(1038,3252551),(1039,9445818459157528182957),(1040,42540468506038256817586771620697153670),(1041,69827377856604),(1042,77078356043814895182970905),(1043,14610298737421724516418),(1044,141304223744096),(1045,8892393618949313044681),(1046,15053020595190753755202),(1047,68916889244808477934780557),(1048,454916894383251476),(1049,3579051173862111911956),(1050,3219805),(1051,14499618272979467206722),(1052,89070240825423),(1053,414379000178384921),(1054,900808995714924616),(1057,774708206148550700),(1060,8892375604547783336084),(1061,1144003375592931454),(1063,77077913344504265040208006),(1064,486445941139071012),(1070,1416267479735343668222032581798070109390184454),(1071,729668911339962396),(1072,2150185509683442860699998276976646),(1073,963859390498111574),(1074,99517749108884),(1077,954852191243370580),(1088,810737003167514676),(1090,1139532766214004890),(1094,864780198695960640),(1095,88860733714628352164552738),(1096,1053962173263822902),(1097,2048763558144870112939274641022996),(1100,1008895386771816544),(1103,1139541012685430828),(1109,596757829656321447083443396813),(1117,16913399873),(1118,729666712316706840),(1121,1026932878649893029),(1126,14966546581),(1136,1134996176338190460),(1137,995364242830393397),(1139,1053962173263609884),(1153,9445872497404179644460),(1156,5839167567),(1169,1393944955634238029669111417706056277599240196),(1172,1085493418573504685),(1184,66498779121444518171295876),(1187,391848905669009433),(1189,1148557009375428781),(1198,76473450488743443911147548),(1206,1139546511585583277),(1211,1053962173800874068),(1214,1139539363417989148),(1224,34088551882774),(1225,990909029164671124),(1227,1130522268021588116),(1229,1416263395516071695166875080784786096824303620),(1231,1067470223769706644),(1233,14647012061241271173124),(1235,619044377030187124733630783666),(1237,67103352950441143751065734),(1240,65288156192370657375739954),(1242,8707917141872414662796),(1250,9334975835989278490781),(1252,4543804502870377584351080545943685),(1254,9298212976966775767068),(1256,8449599696438547783828),(1258,1139541013557887076),(1259,1148557009375559900),(1260,130307496837164),(1262,995415928467324956),(1264,1031445275377049801),(1266,5192923331760982463072209833967816),(1276,490945691066671136),(1288,140754468954238),(1295,8449599696438547857609),(1296,423386197889835030),(1297,436896996973273119),(1298,139105066459262),(1299,391858252256043033),(1300,77380144857962414540955849),(1301,140204713058524),(1302,109959551975489),(1303,30240126828564),(1304,109964115378200),(1305,15089733908562725355524),(1306,9445818464106941522065),(1307,139105067114622),(1308,454892702778204165),(1309,2150158270771006118228631549427716),(1311,77380144830940816776732848),(1312,105565935550609),(1313,1130524467246309524),(1314,8892375604550803300525),(1316,990910679572750483),(1317,1044931881580167207),(1319,563003286043754525),(1320,8892375604548789969060),(1322,959366238378950813),(1323,23576710020813959689478148),(1324,75318694191126),(1326,9076798002144061595846),(1327,900825486979563565),(1328,38085258972452033805811718),(1329,3984965149814424313933),(1330,1139548160517644445),(1331,9076798002144061595798),(1332,8560284664479895593158),(1333,572010485164728352),(1336,9076770979996407218326),(1338,140204713017537),(1339,1153060609606721693),(1340,2150158270771006118235229424582662),(1341,69825297080375),(1342,9445818464106941382849),(1343,9445818464107210014913),(1344,89070240825402),(1345,7859114700806403817619),(1346,567045152502920110435027959940),(1348,1022438076189417668),(1349,56631627382820),(1351,118779397026608461018873860),(1352,98966314680372),(1353,10268180532),(1354,9335115471767519658132),(1355,436895897662758932),(1356,8449514106052710547592),(1357,1153060609606852781),(1358,11878793260),(1359,463924643527991334),(1360,69822948237334),(1361,47834460618772),(1362,574473094970082794893888233608),(1363,990912329042010260),(1365,468430992672432175),(1366,4612122914324044087316),(1367,34088551882790),(1368,1153060609002872996),(1369,574469467638996418572978274436),(1370,8560320698775009566884),(1371,8412580045369423429668),(1372,572025879535296567),(1374,98960409002013),(1376,1153061709319864540),(1378,207996898847158477818741964804),(1379,9445872508951737270445),(1381,16912687169),(1382,1139543212245663917),(1383,99517413482644),(1385,423386199433338905),(1386,138550546104385),(1387,76168968148188647481917488),(1388,1148524020670529670),(1389,94562362499116),(1390,11543257141),(1391,9335137992515777699993),(1392,8117526754271327133829),(1393,38387896264766051968630826),(1394,12080128029),(1395,116556755902488),(1396,98966516015132),(1397,572024229395619902),(1398,141304224292922),(1400,499958389288804420),(1401,563003285440069652),(1402,9297974262548636254332),(1407,125357748953229),(1408,138551351255104),(1409,959366238043398301),(1411,1085497817693896828),(1412,83567246155800),(1413,83571272851480),(1414,138548666179608),(1416,8707908163813708046537),(1417,564567156804174040833103331528),(1418,572024230066839646),(1419,76473782453566778778034324),(1420,59380540940324),(1421,69825297104947),(1422,468414498119122961),(1423,9298154421375527026716),(1425,499958389490360388),(1426,35738288791561),(1427,1825629815405912092242252031639556),(1429,64684172866369764771504180),(1430,486445941273698340),(1431,1031448573240443021),(1432,140754468831325),(1433,9445818463005819084976),(1435,7859177755599703285824),(1436,8560248627436069265541),(1437,8449581680390569140357),(1438,1062978720045375689),(1439,1085496718383685828),(1440,132503030710406),(1444,77380587593335932066791632),(1447,1044961022799683717),(1449,990912328840151109),(1450,8449599696438547857613),(1451,9408839397670125191322),(1452,1153060607122423852),(1453,1139531116543770772),(1454,33551602663466231138893870),(1455,1139531116745236628),(1457,414377898519330841),(1459,8560320698774204096645),(1460,10268180538),(1461,1085497816955330684),(1462,752158319288533062),(1464,9445818463007429755073),(1466,382835108740366361),(1467,1130533264211648676),(1468,1062955626542694540),(1469,1153061708313092311),(1470,4612172464368527310884),(1471,139646432976949),(1472,8117436673482216865932),(1474,108308070047764),(1475,454914145604149268),(1476,1004356049392238624),(1477,3837377677627759034388),(1478,3726679198787327729684),(1479,3726679198787327926301),(1481,3579096243393221804052),(1482,486445941273698372),(1483,50583374045252),(1484,1031423832416952468),(1485,141304224292990),(1486,50583374045204),(1487,1153061707574919358),(1488,463926292795432998),(1489,391847256133091353),(1490,414377898519330836),(1491,1139539363417989216),(1492,486445391383535689),(1493,1582191373794443236556237485244420),(1494,67626139820052),(1495,68726658211932),(1496,382835107532316680),(1497,7969952814327443783828),(1498,3837359656632313847816),(1499,105561505398829),(1500,990910129817329812),(1501,9335025395928627650713),(1502,9335020892328396300436),(1503,30240126844950),(1504,77380144853462115059105968),(1507,9445872512250876231885),(1511,105014568083506),(1512,14351864145614343290884),(1513,69827377741886),(1514,71335183677961896250147016),(1515,4990007617582793217391283436707893),(1518,138550612820022),(1519,1085493419445952713),(1520,47834460635158),(1521,67626139820100),(1522,1135012671427887157),(1523,138551351410752),(1524,1085496718383685796),(1525,132506923606180),(1526,123155570753588),(1527,3800421139085892444185),(1528,8191210140627843104791),(1529,9076793500193768792262),(1530,55529229951005),(1531,9445818464105129156753),(1532,105561505398837),(1533,8560262142083443769353),(1534,130300651741276),(1535,9224480051020600803506),(1536,1153027620231053345),(1538,774704906203734060),(1539,250093812170447533423001124868),(1540,70126147164364328548991108),(1544,11544002625),(1545,1008890437559910465),(1546,121502545084448),(1547,42540184510200241544432534566057295914),(1548,1085495068914647213),(1552,414377899861417989),(1554,252568180981081323446043262992),(1555,2576128491667288936085706539925510),(1556,14610226646838981910546),(1557,50583642480660),(1559,16912908353),(1560,8892362091552025682118),(1561,16912842817),(1563,16913006764),(1564,128657491853370),(1565,3984965149813551693844),(1566,3837377677628564643910),(1567,563017030879158357),(1568,1139548708125474840),(1569,119857573224594),(1570,1058471818326024355),(1572,1053962173263740972),(1573,139646433468469),(1574,572025879401341013),(1575,1153060607593128069),(1576,83021651206199),(1577,9297974263098257735804),(1578,8375812720143709257879),(1579,77380660758732454326886425),(1580,76473819387591723306188864),(1581,1053962173263904832),(1582,1053962173263806516),(1583,9445872508950931734580),(1585,1139541013557977306),(1586,139104127500332),(1587,382836206641291283),(1588,2576128492272046993798200480104454),(1589,1153060609002799277),(1590,3579096238998061064212),(1591,3837377677628094578708),(1592,463926291855884326),(1594,2576128492272047016320048250077190),(1595,14462706768784740909078),(1596,9774951978612027426485860510397357251030140633092),(1598,572010484828979259),(1599,139104127500388),(1601,116558433640501),(1602,9335119980317432512564),(1603,262470492148165809933201719312),(1604,119688341966159519812812806),(1605,1677885447),(1606,436896998315237401),(1607,139103993372892),(1610,9335119974268372779052),(1611,53332421550100),(1612,69825297129531),(1613,1085486270942593169),(1614,8187830322),(1615,8523825231),(1616,1926992330709070757955680631570436),(1617,959382182840967301),(1618,76473450488741795449733144),(1619,8707894647516260761732),(1620,46734747738132),(1621,9335119977568653639776),(1622,5172633493307874108342654270357656),(1623,1139548160047939757),(1624,9482765963556937007156),(1625,141304223744064),(1626,141304223498319),(1628,105784551419031454325391380),(1629,141304224292960),(1630,10883876259756947587076),(1631,6510207008),(1632,619044377214654560520776073350),(1633,139104126533676),(1634,37480722275692617059024940),(1635,141304359002208),(1636,2147688455),(1637,572010485097603104),(1638,12214853699),(1639,1148557007496159389),(1640,1139543212447015105),(1641,584378428746742609997659922589),(1642,99517749026964),(1643,1135007169977524287),(1644,12214247475),(1645,118479416146543790589607942),(1646,1139548708125704244),(1647,9445818463005349118097),(1648,9408947483511224983702),(1649,486444290798067748),(1650,139104127500461),(1651,1148557009979580589),(1652,1139541012483932224),(1653,1139548708125802560),(1654,9445872513900143747292),(1655,4685968438514153873433),(1656,1135035763589218428),(1657,32439284260889),(1658,1062975419295498403),(1659,1148542164492017842),(1660,564532698138107373520033136656),(1662,12214222855),(1663,6174711875),(1664,6510313551),(1665,68726725288027),(1666,68725584339012),(1667,1080963427378299012),(1669,38387896044061079367925786),(1670,69826370822199),(1671,16913006645),(1672,4686022466316049661978),(1674,4460688068078809726915169061851819083729092626),(1675,4888538611627161988944772733599797),(1676,386269332112014665571836854288),(1677,563009333223923732),(1678,9445881518900375281886),(1679,486447590608248900),(1680,33551602663466231138893873),(1681,549493036313624595),(1682,815240603533221972),(1683,71333301871346456875720853),(1684,46733808017427),(1685,8892389086209070366883),(1686,75566940577960761782354100),(1687,9224480046622621212819),(1688,1085497817693896762),(1689,549500184615862322),(1690,99516809453715),(1691,8892375604547783336099),(1692,3984965149814021595204),(1693,572024230268117079),(1694,5192928283521803164900276073914438),(1695,572024229194113079),(1696,1022435876964696212),(1698,70126147119328882098208916),(1699,14499438109751106387972),(1700,262469585527588075253608267780),(1701,57181517660167),(1703,125357748199527),(1704,567044850271465209526513451142),(1705,68916889258320926755881160),(1706,72846340934460285912645768),(1707,7859128216003466666008),(1708,38387305919409498479984711),(1709,9335178522164785946787),(1710,138546988941435),(1712,98964435640372),(1713,12080619585),(1714,138550679920694),(1715,7859258841836089974932),(1716,1139543212245663908),(1717,318541684458327229447682945932854155247768),(1718,1148557008569901229),(1719,9445872508951536042110),(1720,990910679572963476),(1722,534855084482621869633850269751),(1723,9445872508950931505176),(1724,9335137999664684073153),(1725,468429893160804397),(1726,1153060609002897637),(1728,1153060609002741818),(1729,140754468700379),(1730,954846687443263509),(1731,1026937276964839561),(1732,1080994217999425708),(1733,8117526769666905841817),(1734,140754468831467),(1736,140754468831443),(1737,572010485164728400),(1738,1153060607592185900),(1739,140754468692181),(1740,4058752127208774099017),(1741,4685909891718998056985),(1742,9335137999113988522038),(1743,69826371108955),(1744,69825498669118),(1745,1139527814250217536),(1747,2576170576490284032236265043787782),(1748,990910679707459780),(1749,9445872493554614689949),(1751,51682885673030),(1752,609131789255712101706524459157),(1754,1139548160853352668),(1755,7084364974254185283648),(1756,887268507200036962),(1758,563003286043729945),(1759,77380587633869972745420824),(1761,887299847174111366),(1762,563003285574426644),(1763,21103644591356310488466182758950109190),(1764,4612172464368527310916),(1765,1112507869512106132),(1766,1031449121452834983),(1767,118780098020886115820675078),(1768,105564659515445),(1769,391851654649405465),(1770,3579060210200169652249),(1771,99517815881786),(1772,3800421132487614578713),(1773,463922444504735766),(1774,544758907139085341769740632196),(1775,1067479020399337635),(1776,15638241338),(1778,9445818464105330712752),(1779,1153060608667197597),(1780,53332622319625),(1782,77380587638364230215270453),(1783,4058752127208773902383),(1784,1067478470241067140),(1785,12952485940),(1786,138550008307765),(1787,12953034797),(1790,138550546104379),(1791,1139543212245393572),(1793,563003285104205849),(1794,68916741670855888258367620),(1795,950359038251647110),(1796,9335106465120168116248),(1797,69827377872990),(1798,8449599696438547390597),(1799,572010484829044798),(1800,2150185509078721673959301611405318),(1801,436899746289295377),(1803,3726679198787327729689),(1804,1153060608667132061),(1806,995351048690933780),(1807,1153060609606901989),(1808,7859123712404174839860),(1810,74357535088955371766227094),(1812,1112518865903722660),(1814,76776124651994073097543806),(1816,1153060609606901933),(1817,3210026235240525504537),(1818,8449581680390569533588),(1819,463926292661215268),(1820,1139543211641413805),(1823,9445872513899808121045),(1824,9445872506202085826686),(1825,72846488526425624830746772),(1826,71335183677956398759051412),(1828,124806717800596),(1829,66498890031626628634001542),(1830,100064081485887),(1831,1153060609606951147),(1832,68916889258320926084333709),(1833,77380144857964063338397841),(1834,106115086336028),(1835,140754468692125),(1836,106115086336052),(1837,9445818464107209556133),(1838,995386233062858777),(1840,9371954912322101182517),(1842,69827176415279),(1843,1062946280693801093),(1844,117110136397981),(1845,8117526766917120196756),(1846,1153060609002922204),(1847,1153054008711561376),(1848,3984965149813551734804),(1849,486444290798067732),(1852,436889297707253777),(1853,9445818464106941358256),(1854,8449599694786998206597),(1855,1004359347591520278),(1856,436884902143959057),(1859,50583239335955),(1860,414377900465627161),(1861,3984965149811403948052),(1862,8597214179225243263108),(1864,8265100711259184210016),(1865,9335106465120168362038),(1866,69822948237350),(1867,66498447125092136012382340),(1868,140754468946125),(1869,563003834994483250),(1870,8449622213886928822429),(1871,8892375604549394178212),(1872,866596112242180292797012377630),(1873,391847256133115929),(1874,572025878663061566),(1875,53199119402182096639008866),(1876,15053110669932885622814),(1877,626473528718366869693612490900),(1878,391847256401567769),(1879,391859901523484697),(1880,1148541615004516551),(1881,8154415749262129758261),(1883,8855504637148823593123),(1884,9335106465120168443968),(1885,8634067138275356352716),(1886,30239120105491),(1887,1044931881714614281),(1888,1139548709266825312),(1889,123616244075262640916799494),(1890,1139534415078695038),(1891,94561557119005),(1892,572024229194113057),(1893,1044931881579372553),(1894,7969961812175077490743),(1896,9335047913369357680668),(1897,1153060607123234942),(1898,1053962173262864413),(1899,8634058128326315778182),(1901,572011034249224245),(1902,76473819387595572737777813),(1904,77380144857966264442298513),(1905,1139548160853377217),(1906,8449590678241492107427),(1907,1085497817693896837),(1908,8560320691627646886052),(1909,9224480048271284650147),(1912,76473007690320083976093829),(1913,70730277996751719241498825),(1914,1053968221517553861),(1915,69218973125754596474896518),(1917,1053962173935091798),(1919,1053963823134769180),(1920,8117526774615044055188),(1921,12886179893),(1923,1008892086827352129),(1924,116561118134325),(1926,138546787131445),(1927,116556621840437),(1931,540388671385284996306840201641253796888580),(1933,9445818464107210014865),(1934,1053967671761666148),(1935,1053962173263577112),(1937,2089281327771814240621441486815236),(1938,9335183035107242082328),(1941,4888650045273935947001352677826630),(1944,619044376439724661944037318790),(1946,594282856345897863053374226580),(1948,138551351476348),(1949,16106659893),(1950,463926291520135173),(1951,16107601985),(1952,12081004609),(1953,76776124724053316537417901),(1955,138546787131421),(1956,16911966237),(1957,123151745294389),(1958,7896017181306113237044),(1959,125348218314781),(1960,123157382692929),(1962,454910295165779973),(1963,1153060609002873033),(1964,76473450488750592482508852),(1965,7416487432919978786868),(1966,6308945927),(1967,76776124724056065585152192),(1970,4686026994657910317094),(1972,117653516066869),(1973,117659824472129),(1974,138550545227805),(1975,6641557529948280823873),(1976,3837386685926861209608),(1977,1139541008321970204),(1979,864790645331607616),(1980,163424407381511107640194809860),(1983,47833453600787),(1984,9335137965575863828620),(1985,436899745752399889),(1987,9335115469570643828884),(1988,72846230213461798211363014),(1990,116004785676358),(1995,68916741670855888258506900),(1998,172881056776391677436787119654297764478982),(2000,137997233012798),(2005,628950012964681517980135719060),(2006,4161200135),(2009,14462634679850527547410),(2014,571991241227903023),(2017,76473450488741795987030100),(2020,9335106469518751998149),(2022,609133602681357536389220491319),(2024,100059920646197),(2026,100065826226228),(2027,1112518865903722669),(2029,105557411668013),(2034,8523472958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169c2828ba71d75 0x375c1418a5490b3 0xd2442f83470662 0x2384141c09710d6) (w 0x1aba433c8e11ede 0x210c43280cd0996 0xd142bb88631bae 0x6dc2d88a6b065e)) (q (w 0x11141d88ba712fa 0x132e005809710d6 0x25046928ed510bd 0x21ac21c8443088a) (w 0x132a357c00b012e 0x219c03786af0a6a 0x3b544be44cb8726 0x21ac21c8443088a))) (q (q (w 0x212a357c00b012e 0x132e26586af104a 0xa0e1a182831101 0xa0e14184cb11c1) (w 0x110c222885915cd 0x22f43ad80010872 0x132e00583930506 0x217c77f80ed1281)) (q (w 0x3b5400584b5088a 0x111414188bd0e7e 0x3b600584430872 0x1abe26583191119) (w 0x16c2412c4f909d5 0x24f23eec5830fba 0x8dc0a7484b9caa 0xac600582b090b3)))) (q (q (q (w 0x2a12046c00b0119 0x2c15a48678016 0xabe00582ae856b 0xe22437c00b15b1) (w 0x2c05443898016 0xdf6005837c8153 0x26aa1cfc00b073d 0x2c21c48738016)) (q (w 0xece00583b28873 0x2aca222c00b0889 0x2c22148778016 0xed600583b48887) (w 0x2d021d7c00b075d 0x2c31c487b8016 0x21fe0058ddc8c73 0x3cc2441c00b1c0d))) (q (q (w 0x2c36648898016 0x222e00589408d9b 0x1e4a44ac00b1c95 0x2c33047938016) (w 0x22760058cc08cc3 0x1672450c00b1ded 0x2c23e459d8016 0x22960058d5088fb)) (q (w 0x35d2454c00b1b85 0x2c76b48ad8016 0x84e005821291e3 0x2082427c00b109d) (w 0x2c68b48218016 0x12a41bc87148017 0x1a9e13586a69227 0x11e2499c0531769))))) (q (q (q (q (w 0x39c603494181fe 0x45c55040e79a52 0x281c058882892a3 0x32ec4c140b193d2) (w 0x2322058ca070162 0x305c4dd4963863e 0x95c2ec83bd0bfa 0x9f443084c5175a)) (q (w 0x243c71c869b0a6a 0x7e45588a0103fe 0x225c4ce89cf145e 0x63c1d145fd8586) (w 0x2186094818f8336 0x25322fec0e10bf9 0x281c50285fd062a 0x17f64b189e90162))) (q (q (w 0x102244bcb311749 0xe2a056c087015a 0x3c6c0cf82950712 0xe2e3bc87770dd2) (w 0x25a41998367121d 0x37b43a94367940e 0x21c1aa838a8813 0x2c41b384088717)) (q (w 0xe2a058c5fd140e 0xd9e6638735074a 0x1a6c71c8ec10ea5 0x10264c18a050f22) (w 0x2a8411981131979 0x3d2c20445fd9d2a 0x25a2058c0b1140e 0x2292204c90f0666)))) (q (q (q (w 0xfd437448a58a0e 0xd543c882c30d12 0x2c6058840892c7 0x193a204cba71de5) (w 0x24ba327c68d064a 0x266605889878632 0x260a4cec5e90495 0x25a44768999065e)) (q (w 0xb7c1058a5511db 0x25c4f480b1125e 0x82e4cc89831192 0x243c4d2c2730c0d) (w 0x27a452a886503f2 0x24bc4c188c9012e 0x36d452549ab8162 0xb2438682f1060a))) (q (q (w 0x21ec05183991356 0x5dc0c681a303b2 0x2804323836302ea 0x26ec50483b715fe) (w 0x2ef451584d706e2 0x25345028a070ae2 0x82c74884a90622 0x260c464809713d2)) (q (w 0x82e058892f1332 0x1d4c74c855b1955 0x281c50488291456 0xbc64148a11140a) (w 0x148a105c20b11d9 0xd540a7437189f2 0x1ac4114862311db 0x374c677830b07ca)))))) (q (q (q (q (q (w 0x281c178811706c6 0x26644c1809713d2 0x253410589f5140a 0x2324058892f0622) (w 0x82c0588bec8417 0x82e04387768163 0x2b2178c6930c99 0x482056c7350f06)) (q (w 0xb8444c492f87de 0x13438a489985be 0x351426384d6929b 0x1343ef44c787aa) (w 0x17a41da4999807a 0x26be67b8ef49357 0x3a6a4ddcb7b07e1 0x1ac40b249bf85a6))) (q (q (w 0xefc11b87f882cb 0x2c419d890e8ff3 0x3c1c058490f92d2 0x9ec336852a939f) (w 0x226403489c91cce 0x3d44487810514aa 0x273c4878a050576 0xe4c096809713d2)) (q (w 0x14ac10a8f508a57 0x304c058452b921e 0x2c2295c52b1192 0x14ac4c18987066e) (w 0xfbc6d840b192d2 0x141c433452b86f2 0x1044341489987aa 0x1a0e39f8d0e8823)))) (q (q (q (w 0x1ba464c7630b61 0x764570817701e6 0x26d40f580830112 0x1ac2b889c50502) (w 0x1d2461c82bb00df 0x3d0c3cd87370e72 0xba419f8adb1b2a 0x1cc2b880010656)) (q (w 0x3c0c3418f0d16fe 0x3eac76e8c5880e7 0xaec3cd41eb9ebe 0x23fc64a806f1b56) (w 0x3c0c4ac8b370666 0xba439b873919d6 0x1cc73086831316 0x18bc59b47498002))) (q (q (w 0x1b4451788dd127a 0x7fc1a58b191b6a 0x1d5447f86730f36 0x3343a48f430eae) (w 0x262c73081eb130a 0x37420f5c0730d06 0x1cc341898b1e86 0x634157806e8c5f)) (q (w 0x5dc0ba88ff0f36 0x267c23283330eb2 0x33ac26b8f0312b2 0x7ac317870b0e6e) (w 0x1a0c4c5800105d2 0x3c0a037c0731cc2 0x262c730806f0ae2 0x47a037c68300e6))))) (q (q (q (q (w 0x11d4312407386da 0x3a746b5411f88e2 0x2cfc02584a913c2 0x7ae1ea8c310a06) (w 0x140c2b08da90095 0x7ae0f583d51862 0x3f92317c097138e 0x2b7c472474986c6)) (q (w 0x243e1a1834113be 0x243e487831f12f5 0x2a644b4c33f120d 0xaec4b4498380c6) (w 0x260e18f897b1306 0x261e4ef833712c1 0x2c468085351ade 0x12dc4bd89e30f16))) (q (q (w 0x260e05889831182 0x25c1bd884f12f5 0x243c46081eb138e 0x195c17489e31306) (w 0x25ec317806e83d7 0x18be17488c119a2 0x18bc487831f0001 0x26cc0f5875b04f2)) (q (w 0x47c31586450452 0x276c32b847508e2 0x274c320811e8003 0x195c6be40018002) (w 0x42eb89d303d7 0x43798c9e8c57 0x11cc23884e08c5f 0x213e6b689de8de7)))) (q (q (q (w 0x261a487c33312c1 0x213c4bd416782ce 0x59c4728341069e 0x278c4ed890f120e) (w 0x42eb89d30c5e 0x213e04b89c682cf 0x277c487c34d120d 0x276c41586930d2e)) (q (w 0x42eb89d30baa 0x278c3c1862a9057 0x16b2315c9db0c5e 0x271c31589df0a86) (w 0x2c4239846f1056 0xd34103462b82ce 0x135c3f480cd05de 0x271c1e684a9102e))) (q (q (w 0x11bc2d685350a86 0x941db842b08e6 0x14d40cb89da840f 0x101410389df0b5a) (w 0x191423b89cb07fe 0x59c058862b1366 0x177c4e9862f13c6 0x437d86f90bae)) (q (w 0x6239847108de 0x13840b3c6f9023d 0x276c0f987ca840f 0x3f441c86190036) (w 0x13542b6855b01de 0x13ec4f1874b1b52 0x3ec47241f38952 0x14d42a484d9079b))))))) (q (q (q (q (q (q (w 0x13ec0f989df0b5a 0x135a0f9c47308de 0x32fc29a8163079a 0xf36239846f0b5a) (w 0x276a2efc5431a01 0x42ef89df0c92 0x18be3238c3c8c57 0x11c4237862b13a6)) (q (w 0x1d2e66789868c57 0x272c27084990799 0x25ec25b88c103e6 0x11c40b188e50e96) (w 0x44f1862b138e 0x32fc239846f0b5a 0x7ce166896082c7 0xedc238846f07fd))) (q (q (w 0x1a04487416382c6 0x191c4e980ad13be 0x278c2d3800102c6 0xd6c60040ad93b6) (w 0x9e47f28cbf0f22 0x1bc4ed82c302c7 0x2b62d380ad0eb6 0xf3664f872f12c1)) (q (w 0x21c3298eb10ef9 0x213c460462b8f12 0x5563c486cd02aa 0x1c2411c863d0119) (w 0x5541f885ed029e 0x28d4315886f12f6 0xf344f180870f12 0xfdc00089db06aa)))) (q (q (q (w 0x276a056c0ad0162 0x26cc4f180010c72 0x446f84155815a 0x355434488210d32) (w 0x142403189db0dba 0x5544bd80971182 0x1e1400083a5057e 0x26cc76289c713c6)) (q (w 0xfbc05f4155815a 0x1ce420440bf86f2 0x552204c70b0e6e 0xcac4b04155879a) (w 0x18e40b189e28c57 0x2b44d9800113b6 0x276a0aac1550162 0x25ea0aac1550586))) (q (q (w 0x271a0aac1550c56 0x4441c41639b5e 0x25a2315c01b0032 0x25ec00081550e3a) (w 0x18f629a8d008c73 0x83432780191071 0xf545a7856d0ab6 0x193e02682bf0bca)) (q (w 0x2c231ac69f0c69 0x194e29a85571a02 0x7e45b1831f1181 0x194c315868d0c66) (w 0x18e429a864f138e 0x2b44d981550c6a 0x1e44328464f8002 0xde41f787550f0e))))) (q (q (q (q (w 0x11cc2388daf1396 0x18ac39c804d057e 0x55431a864f191e 0x18e400080ad1366) (w 0x33451789448c73 0x12ac0fc8b5b05c6 0x18e44e385e507aa 0x193c647862b0e72)) (q (w 0x26cc00081550c6a 0x1e3c0374155815a 0xfd45a4406f8f06 0x140e28180b08c73) (w 0x2c20e7c1cf0161 0x1e3c058464f8f1a 0x158e2b180b08ca3 0x2c2282c5050161))) (q (q (w 0x16dc05846538f2a 0x15ae2b580b08b6f 0x2c20e6c1cd0161 0x159405841c98392) (w 0x1a363c480b08acb 0x2c22b3c5670161 0x158405845698ad2 0x123624680b08ac3)) (q (w 0x2c22cac5950161 0x164c05845918b22 0x165e2cb80b08b27 0x2c22dcc5b90161) (w 0x124405845bb8b76 0x17062e080b08923 0x2c224ac4950161 0x16f405845c38b86)))) (q (q (q (w 0x142628480b08b7b 0x2c227ec4fd0161 0x171c05844ff89fe 0x13de27b80b08b8f) (w 0x2c22dfc5bf0161 0x171405841d383a6 0x15562aa80b08b8b 0x2c22abc5570161)) (q (w 0x163c05845598ab2 0x7160e280b08b1f 0x2c20e1c1c30161 0x75405841c18382) (w 0x7460e880b083ab 0x2c22e9c5d30161 0x173405845c98b92 0x173e2e780b08b9b))) (q (q (w 0x2c22e5c5cb0161 0x169c2cf40b18ba2 0x16862d385a08b3f 0x1e7224bc5a7092d) (w 0x169c3cd45d18b4e 0x14462d385108d9b 0x7622bac5a70ae9 0x169c28641d98b4e)) (q (w 0x144e2d385128a1b 0x1e5a36ec5a70f31 0x1e4403745a78b4e 0x1d2e2b18ed080df) (w 0x10223c2c6571831 0x122c51444098a06 0x1e36280892e8f13 0x22aa330c0810cc1)))))) (q (q (q (q (q (w 0x10c7bc478f8876 0x11f61c9847c8f2b 0x2a0d3c0ad034d 0x1ca4209400b8726) (w 0xf2e0d783ca8827 0x1bba3cbc00718f1 0x1e6604682b509ba 0x17242e9819303aa)) (q (w 0x1e763c889da8f37 0x10243e5c5630ea9 0x20ae34489da9043 0x213e3ce87370ea6) (w 0x3a64455c5570c55 0x1a644ed490f8eaa 0x18ac2b3892f8eb2 0x1e74427890f0e72))) (q (q (w 0x16b429a892e909f 0x11bc39b87390c56 0x14d42d6490f88e6 0x11bc3ce890f0eaa) (w 0x23023cec473109e 0x213e2838503096e 0x25ea487c8f109a9 0x2082497c79d096e)) (q (w 0x278c460892f198e 0x14d42d68562925f 0x11bc270849909a6 0x213c07f847308e2) (w 0x243a4b4c79d12f6 0x243e1f784a90c5a 0x2d7c48789691395 0x25ec427892f01fe)))) (q (q (q (w 0x276a487c9e30f3a 0x242420083ef0db6 0x1ec03c80750e1e 0x24be218842f0856) (w 0x109c21284590021 0x4fc1da859912d3 0xfbc291878d09d6 0x1c5430c89090802)) (q (w 0x1ec03c80750fce 0x1cd4218842f0856 0x1e744bd80971182 0x278c48789c7125e) (w 0x16641e9862a827f 0xfbc275862d084a 0x20e402c89090802 0x24bc09f82e105be))) (q (q (w 0x10ac03d807900ea 0x23044f18431085e 0x25ec48789c7012e 0x8dc05f40598f3a) (w 0x14041bd40bf877e 0x271c04b88c100b2 0x1663ce897b121e 0x12d409fc09715cd)) (q (w 0x10963ce897b06f7 0x2d7c30cc5a10ac5 0x134a3f3c0ff08f2 0xa0a30ccb5f0c32) (w 0x41c07a852b047a 0x6743f388c10c32 0xfbc25484f114ba 0x10944e3884f0eb6))))) (q (q (q (q (w 0x8f63ce897b00b2 0x12dc2048f8d0e29 0x132c46082df077e 0x11c408380f501fe) (w 0x271c3ce897b08e6 0x8f44e58059084a 0x158c7c684d28c33 0x1f9e2398471096e)) (q (w 0x1f9c484c31d1181 0x25ec21289c7109e 0x8f44e586190f3a 0x1d244a2405980b2) (w 0x25ec1d2829913c6 0xafc02c423d8f3a 0x5544934059847a 0x20ac315405980b2))) (q (q (w 0x1bdc4ed41558ab6 0x11c4237862e847b 0x278c39a823c884b 0x271c2128cf9079a) (w 0x10bc03c80591366 0x10c403a807b0856 0x8f63c189da80b3 0x1661e689e300b2)) (q (w 0x8f61e6823d13c5 0x3a643a981550ea9 0x278c39a8059047a 0x59c23b4059879a) (w 0x19144e5815588e6 0x8f624886f082cf 0x81e2398471040d 0x24220aac64502a9)))) (q (q (q (w 0x1640008927096e 0x186418c897a8c33 0x16602c8001124e 0x22aa30cc5670eb1) (w 0x25823a4c0590ace 0x25ec6358907065a 0x16465a89db0f3a 0x1f9e39b8e4e8f3b)) (q (w 0x276c65a879d0e92 0x2ac2e4405980b2 0xfbc41240ab8b9a 0x44d983790e93) (w 0x20223cec4a9015a 0x155441c862b05be 0x134408380f50ac2 0x134588482b89aa))) (q (q (w 0xedc41548ab847e 0x243e13c89e29057 0x5560aa80590c6e 0x2512103c647040d) (w 0x9e408b89e30e62 0x274c103c20709ce 0x23044d983f102aa 0x13dc28285031396)) (q (w 0x276c02c847308e2 0x126441589e282ab 0x11bc270827907fe 0x249c02c847308e2) (w 0x5543238731815a 0x12342b085c89057 0x260e2548b12925f 0x15543158d1d121d)))))))) (q (q (q (q (q (q (q (w 0x20ac20083791306 0x10ac03d807900ea 0x1644978431085e 0x26cc4e9815513b6) (w 0x2a43be890e9057 0x155431582c107ea 0x78424885c90162 0x276c0aa892f1056)) (q (w 0x175c08f482b80b2 0x20ac4e4c641023f 0x1554315482b93a6 0xf5432a85c9167e) (w 0x276c0aa892f0922 0x6340ad482b9056 0x134c2998017020a 0x12ac2aa85cd112a))) (q (q (w 0x1c640b340178e7a 0x5c3158d1d074a 0x55449783cd13c6 0x5e41589b313b6) (w 0x249a0aac21d17d1 0x20ac4d980ad002e 0x30cc77a8784802f 0x25ec13c89e30b22)) (q (w 0x2fa402c80170632 0x195c0568927043a 0x149429684d082cf 0x15845448bde84f3) (w 0x195459f82790c56 0x26ca415c50307aa 0x276c00b882b02ce 0x45c187894482cf)))) (q (q (q (w 0x20ae239847109ce 0x165c08f887b0c39 0x274c24883cd13c6 0x47e4ed801702ce) (w 0x47c4d989c90e61 0x47e4e5816713a6 0x13a446082071365 0x272c08f85050a06)) (q (w 0x274c02c847308e2 0x47e4ed801702ce 0x47c2ca83cd13c5 0x23c420f411f802e) (w 0x140c2c783ef07b2 0x91c0a742078922 0x164c31542478dde 0x91c26e83f5011a))) (q (q (w 0x326c20f8427079e 0x91e2488503002e 0x64c31585610ba5 0x184206808d04f2) (w 0x1c52274c503002e 0x14942968aa705e6 0x13a421488f10a5e 0x5c04284dd07e6)) (q (w 0x21612384910a06 0x164c27488f10851 0x214377887b0566 0x91c2488503002e) (w 0x21ec2cb890e810b 0x124404283f50dde 0x191c32089db1366 0x274c02c811f0c7e))))) (q (q (q (q (w 0xba00bc01702ce 0x21602c82c30576 0x1244042861d121d 0x2b400089b313b6) (w 0x5e02c8017124e 0x12a4404804d135d 0x278c34689da810b 0x5e00b811f879a)) (q (w 0x59e17082df1071 0x276c04283f10c6d 0xffc1ea89b30c8a 0x26cc1e689e302ce) (w 0x11bc1db83d507ba 0x13844e5416788e2 0x41426b84990952 0x16b429a854911ca))) (q (q (w 0x5c239847108de 0x59c123c05913be 0xfce680801682cf 0x59c4938059130d) (w 0x15246c588e482cf 0x5c02c89df0a6a 0xc4419b892689d3 0x277c4b08117128a)) (q (w 0x272c296c4e700b2 0x11c40f080870cf2 0x1cc61e689e308e6 0x4404c247124d) (w 0xfca398c9db0e62 0xfce39888c109d2 0xfcc4d980ad1011 0x134c24c86f287e7)))) (q (q (q (w 0x19e420581051396 0x21c0f086db11ca 0x278c4d985350a92 0x272470583ff0b5a) (w 0x11cc23a847108de 0x274c02c89df002e 0x13a61f983b702ce 0xecc47883f50e65)) (q (w 0xf5c38284ad0956 0x134c427897a8db7 0x152447281050632 0x5c02c89df0a6a) (w 0x19044d986db1a02 0x5c274863f0c8e 0x13a61f9816713a6 0x3cc08b89b11181))) (q (q (w 0x20e44a283091396 0x239433c840b0452 0x1f7c3fc87fb03e6 0x68c2a480870bda) (w 0x382c65f85ad13c6 0x277c239847508de 0x7841eb801700b2 0x249c00080ad1366)) (q (w 0x23c20f9c3f309d2 0xfbc1ec83f397e6 0x7cc4ed440b86f2 0x13e4205879283e7) (w 0x59c4e989db1392 0xfcc62a440b83e6 0xefc03f83ef0a46 0x1c0c20589270002)))))) (q (q (q (q (q (w 0xfce27c81f30e1e 0x9e453480c11139 0x1fc1f7852303c2 0x1c2438180010f3a) (w 0x1c3c26a84d10e22 0xfcc4ed880909f2 0x11c429640c183e6 0x3bc41c427988e6)) (q (w 0x23042838ca309aa 0x249c00083bf04f2 0x272c0f9870f048e 0x18f452442798182) (w 0x2a0a1f9c0170a0e 0x23940798159086e 0x1fc41c88f1069e 0x11cc2388001077e))) (q (q (w 0x7cc388805913be 0x9e41eb80c11396 0x12dc415897a80ff 0xefc41c83f31182) (w 0xf5c03f89271392 0x5c06089cb04f2 0x5e0f9816713a6 0x249c12383b707fd)) (q (w 0x5c4d980ad0c8e 0x11c4237816713a6 0x5c2ef89c6802f 0x47c03fc05913be) (w 0x11cc00b81628183 0x1b1c315411f88e2 0x13ac25784b10766 0xf344f1862d0b2a)))) (q (q (q (w 0x16a411b807f09fa 0x47c200837907de 0x10ac03d807900ea 0x1d611f8431085e) (w 0x21c31b89bb1dcd 0x183c1e689e313b6 0x304192821d1812 0x2b44938017009a)) (q (w 0x271a03ac0751366 0x1d44e98017084a 0x25ec1a3890680f3 0x277c30e82c30576) (w 0x26cc48780c100b2 0x124202cc05900f2 0x26ca02cc05900fe 0x11c423780590c5e))) (q (q (w 0x1d44e98017138e 0xc64493405993b6 0x242203ac0590002 0x249c00b89c7012e) (w 0x1d44bd80590002 0x22c404b88fe8003 0x3e404b8b0a802f 0x22c4a588ce80b3)) (q (w 0x234c107805911a2 0x12d404b8621117a 0x3e400b80f10202 0x1a6c675875680b3) (w 0x22c54e8989138a 0x3c4080888d041e 0x1d607c8059002e 0x21143f6888f106d))))) (q (q (q (q (w 0x29ec1488cb9108e 0x33cc74a8ba31a1a 0xb4c1b688230a96 0x34dc4c240798002) (w 0x34da03dc63f0c82 0xac23d407f8cae 0x175c58c8c3b05b6 0x21f417487f900f6)) (q (w 0x256439481db12ea 0x1e203dc07f130a 0x2634188893d187e 0x17ec62d851500f6) (w 0x25d454e89891a56 0x262c394820f03b6 0x10fc669407992b2 0x944622407b9bbe))) (q (q (w 0x1ee6ef807b0166 0x2234066807500f1 0x22e400b80f10202 0x3a3203ac0f900b2) (w 0x1ec0598cf50876 0x4f42094079841e 0x2e7426185f50dfe 0x261400082d30936)) (q (w 0x12d4188893d00f2 0x25644ba815f019a 0x5c0788101111a 0x19cc07c80591172) (w 0x1e602c898100ea 0x26341c68c510341 0x7d40468cf70b36 0x9f40b5806704c2)))) (q (q (q (w 0x34ac6698d27050a 0xb7c1078a9d1312 0x2234188893d12b2 0x19cc03c80f10202) (w 0x16407c801700ea 0x1bec1808a9e80b3 0x1bec180862880eb 0x1dfc079843880f3)) (q (w 0xdc32b820d11e6 0x17c44ea86150c1a 0x1c2c4be84d70e12 0x1ee39b87391dea) (w 0x22e39c873718c5 0x1c2c26b80ef0039 0x7639b87391dea 0x1ee084815f00f5))) (q (q (w 0x74265888d0632 0x6400d801109ae 0x93c30a869f0e9a 0x28dc38587090cae) (w 0x2b639b87391dea 0x6426b801d00f5 0x1a4c3a68eb7043a 0x18343098b4f0d3e)) (q (w 0x3bd43858709015a 0x132a00ec7370e72 0x316c00c801b0022 0x2b62b684d680f7) (w 0x1cdc38580370022 0x4435740c18e72 0x1ce439b80190036 0x1b342e5411f946e))))))) (q (q (q (q (q (q (w 0x1da414285770dca 0x3e40a08e4d1822 0x25c3108313028a 0x746b489ee827b) (w 0x4f43e441418e12 0x2cbc00e87350e42 0x11843ac814108b2 0x47c34f860f0c2a)) (q (w 0x2a5418c8a370e12 0x47c34f861508c2 0x35a479f811f8e12 0x1c246b489890e12) (w 0x259407288da827b 0x18543508c4881cb 0x4461c83af0666 0x1cdc38480190036))) (q (q (w 0xccc48a41418e72 0x2de40b1c96f028b 0x37fc0a0869f165e 0x24d209ec13d0e12) (w 0x321430781418cae 0x47c09e87390e12 0x4f665d8618823f 0xbba0b3c21d023d)) (q (w 0x18320d0c11f03f2 0xb3426183b71bc2 0x22c38481a10dfa 0x86432b81628343) (w 0x3945c088b683e7 0x1d640378145019a 0x7cc306846508c2 0x7438481a101c2)))) (q (q (q (w 0x396045811f0432 0x11843ac87911269 0x50404587090c1a 0x195c4f740e581ca) (w 0x1d6403789ee8283 0x24ac0a0860d08c2 0x22c00e870901ca 0x195c3bf401d82ce)) (q (w 0x6400d88a90c1a 0x47c39c87370e12 0x8ec370408b8116 0x7600e808a81cb) (w 0x3d02045c48d0ba5 0x452b41418432 0x59e0008baa828b 0x248a0d0c0010bb9))) (q (q (w 0x43d741f38002 0x83e000882683eb 0x1f211fc0010f75 0x43de407d8002) (w 0x94600087c0848f 0x20b213cc0010f65 0x441b43018002 0xfce00087ac879b)) (q (w 0x10d2200c0010f41 0x453c440b8002 0x10960008cda8827 0x6f2215c0011911) (w 0x41b441bd8002 0x10be0008d4886d3 0x3452218c0011c21 0x40dd44358002))))) (q (q (q (q (w 0xdde00083768377 0x301a21bc0011d85 0x46d3443f8002 0x119600087a488c3) (w 0x371a237c0010ec1 0x479144718002 0x5a6000816888e7 0x28ea23ac0010911)) (q (w 0x43cb44898002 0x12de0008c868963 0x21721e5c0010795 0x407344e98002) (w 0x6000841081cf 0x50608f821d0281 0x87447f8333123d 0x5044ac811f0432))) (q (q (w 0x2e14306401d803a 0x24604881bc823f 0x9f20a0c7a903e9 0x52a0dec2650d22) (w 0x204c107414b8e6a 0x12a43a444118792 0xe94105452d86f2 0x561fa80148417)) (q (w 0x172e16e82990e29 0xfbc41281e1040d 0x287a103c4a906f2 0x1e622eec4ab0aaa) (w 0x177e32981d5038a 0x194437b45ed8922 0x159c03d45f5803a 0x215c35c45fb8aae)))) (q (q (q (w 0x187619889648c33 0xa64072462b92fe 0x18b643d86ee81cb 0x18be38c85950ef5) (w 0x25da11ec65b0479 0x109a31bc69d0d16 0x196c374463d8922 0x1abe34c8fc28d23)) (q (w 0x232363c01d19d9 0x1bb20e2c1c503aa 0x13f42e442af855e 0x18ae18c862a8db7) (w 0x1b961bc83ef17e5 0x27ba379c33112fd 0x18ae31589f10d36 0x25dc4f782bb0f9d))) (q (q (w 0x1d4c3ac87370e72 0x3a4140462b8c56 0x27c418c86f281d3 0x2cca315c9650c56) (w 0x46427246f38576 0x242c19689648233 0x23c239462b8c56 0x18ac18c897e8df7)) (q (w 0x1cc619d89648c57 0x1d262ab856712ed 0x1b9a3a6c5910415 0x2323b0c60d08b2) (w 0xcac4954793839a 0x36623cbc9650c56 0x21ec37647998c8a 0x148419a81508f3b)))))) (q (q (q (q (q (w 0x1fd43d48d0b0fae 0x1d423d0c72f05a6 0x7ec24447a58ac6 0x127424f80e30976) (w 0x90a3d6c4bf098a 0xc02121c3550476 0x12fc519853f0a9a 0x1be42ed802701a6)) (q (w 0x17fc73886071a3e 0x10a22a6c647077a 0x26323d7c65b0922 0x234c04b87b38632) (w 0x3b4c50e47bb863a 0x25cc19788f70662 0xc644c687bb13e6 0x2bfc10a8f808f7b))) (q (q (w 0x15c45de891909ae 0x23dc19682a7020a 0x12a41ae832f0732 0xc7446981b70d9a) (w 0x1eec4f98319131a 0x28744b989570f7a 0x1f0650e87bd1052 0x1c0c388888905f1)) (q (w 0x20a43668d69133a 0x1ef43e0821d003a 0x28743dd89f30632 0x255c4a389728f77) (w 0xc744698319131a 0x1ecc36b87bb13fe 0x196455a46d78622 0x13b627686ea8f67)))) (q (q (q (w 0x38b23ddc06f0d99 0x28443aa47bd8abe 0x1b5c49c806f0f7a 0x1f0650887528f7b) (w 0x2f523dec7bd0d12 0x1b5c49c47c98cae 0x1ef63de806f0daf 0x1b7a3ebc04d01b9)) (q (w 0x194c53f47df8d2e 0x4d404881368feb 0xfac40e86188123 0x1dac37a872b09c2) (w 0x16b230cc57f15d6 0x114c5ae40998132 0x18fc30c8de9080e 0x8a435883e5029e))) (q (q (w 0x138431184830b5a 0x2c6c18282910dea 0x1dac3958a210236 0x1cb47d684db0752) (w 0x8ca30cc57f15d6 0x114c20380550006 0x309423087b50fde 0x16b430c823f00fa)) (q (w 0x188c0a784830c7e 0x1384114829107ca 0x1cb439586b1060a 0x1dac58d811b0dea) (w 0x3eb41d48a2115d6 0xe6cd857f09b6 0x7aa02ac6930ead 0x220c17c411b8f22))))) (q (q (q (q (w 0x8fe3448e0883d7 0xdb41b18b69116d 0xbfc27143a98006 0x188c69d42ff8dfa) (w 0x138c27383090dea 0x15fc1d4811705fe 0xd5450643a98006 0x1ae432f8601064a)) (q (w 0x1be411981dd0c7e 0x106403e885b0fde 0x53c1b983751eba 0x138c37a8d3b0d62) (w 0xbfc18482290752 0x45c27383e50006 0x2642d842ff8afe 0xbfc18f88b68133))) (q (q (w 0xdb44ac800306da 0x3bc217fc00306c6 0x216422143a9820e 0x10660268325169e) (w 0x2472230c53517f9 0x2562241c00306da 0xc64001836d06c6 0xc7c4c540038906)) (q (w 0x138617488188907 0xab446e44e3863e 0x14142b18a488c33 0x138c18e88d68df3) (w 0x1ed632888f289c7 0x236a3fdc6531cdd 0x138c45781171542 0x20261b68ba289c7)))) (q (q (q (w 0x140c412c4910ba5 0x1734248850e904f 0xde43eb48298b9e 0x8a431f86b10c36) (w 0xa2614484648c37 0x1f5e25683d70765 0x1dec1c482a30321 0x31943a941918eee)) (q (w 0x12d457380308713 0x15cc58b4031812e 0x12b41d9482b97fe 0x7440e1808c905b) (w 0x115422883fe8387 0x115632c84c688a3 0x25aa263c5630ead 0x14942cf4837866e))) (q (q (w 0x20e63c889c08b3f 0x213e49a86571261 0x260242cc33512e1 0x18f242ec92d1ed2) (w 0x162a31ec0630a12 0xedc545458b879a 0x16442ab85ce9113 0x18f632d863c911f)) (q (w 0x29c20cac1950a65 0x198244ac12709ee 0x13e402544938926 0x45c25346618852) (w 0x12ac4f244a7817a 0x167a460c55b0e72 0x1f740dd48e5833e 0x1cb46658e650132))))))))) (q (q (q (q (q (q (q (q (w 0x1a3431741bb8af6 0x241e18888f88c5f 0x2fa484c5e90f65 0x227c3a940bf857e) (w 0x1cd448a87831456 0x1f5e3eb84d8913f 0x1ce447880ad1891 0x2452056c70b0e6e)) (q (w 0x115c2ff490f832e 0x23fc56e89069247 0x18a41488230920f 0x37f447e49278c4a) (w 0x32ec3e5493985d2 0x255e329823c928b 0x25324b0c3550ddd 0x743aa494d803a))) (q (q (w 0x241e18a890692e7 0x2c24bdc2d71a45 0x208a4c3c4910a12 0x3440b449af8a9e) (w 0x1c94393820e9363 0x243462b88b09367 0x241c47d84f70a0a 0x3ec60288f89377)) (q (w 0x3b1c47c49c781fe 0x2eec23c88d501fe 0x134a4e4c4fb0952 0x245c27d84a9138e) (w 0x1bc36349c79392 0x272e2bb84769393 0x24e44e7c31d11f1 0x194417f89189273)))) (q (q (q (w 0x241c47d86c7032e 0x23046328758832f 0x246417f85050ca2 0x23ec49c8197113e) (w 0x271c48683f7120e 0x266448a4197922a 0x214064884303e2 0x1c642998cad008e)) (q (w 0x65c1fb85110b32 0x1cf425583dd120e 0x23fc327877a810b 0x23ec5d1894706b6) (w 0x164447e82d3120e 0x2a9c27b890d0e7a 0x241c47d81971162 0x23fc6638c3283e3))) (q (q (w 0x7c41d289bb0c9e 0x502042caa7010a 0x4dc58e84a300a2 0x8b4117817f09ca) (w 0x243408b83e71bb2 0x21b41d287190c8a 0x50648388fb1202 0x24342bb81171bb5)) (q (w 0x11c4218db10966 0x22c41fb804d0bd2 0x12ac48388fb032e 0x23fc6678dfc82ff) (w 0x4a4670890d1c66 0xb7c47c810902f6 0x1c54062884311fa 0x334266814102fe))))) (q (q (q (q (w 0x65c458873d010a 0xf741db890711f6 0x2e8c47d40858956 0x1440b34109920e) (w 0x342c58e840303c6 0x14cc27a814d07ca 0x44430d82910aee 0xc1c74a87670ed2)) (q (w 0x424486872f1202 0x23f448388fb06da 0x1ca0a0c2c90e1a 0x13d4023804d064a) (w 0x4240888577121a 0xb4c1b68aa114f6 0x65c458872307ee 0x246447e890711f6))) (q (q (w 0x1d5a0a6c4ab010a 0x245c00e87150c12 0x65c4588141029a 0x21448c84ab076e) (w 0x1c0402a8914810b 0xc6447f4085810a 0x37d419888f90283 0x2140a6c8fd122e)) (q (w 0xf435540859dea 0x5ee02686130c2a 0x5fe30a86951229 0x23f448b833d11a9) (w 0x84c0bf8c4883e3 0x135c38784ad0956 0x243c04281f1020a 0x5fc4878dfc82ff)))) (q (q (q (w 0x41446a417f91fa 0x245c6fa88f9067a 0x2354197814083e3 0x272448a4213820a) (w 0x135c0f8821311f2 0xdb4084890d0952 0x23f4169817f1232 0x23ec0cb88b1010a)) (q (w 0x1acc2fe4085920e 0x33cc51781dd0f42 0x2a8408982d31472 0x31d2084ce950522) (w 0x135c1db840715e2 0x13dc08480cd0262 0xa4448684a9115a 0x2a846868a7b1746))) (q (q (w 0x333c48c836d1d2a 0x2404436832b11fe 0x2354169864707ee 0x22c448388fb066a) (w 0x23fa098c911032e 0x251c55089190296 0x5fe48388fb022e 0x4141138a2b1e69)) (q (w 0x52c47f832f11aa 0x23c31187c48297 0x31d40c681d907fe 0x2bfc578817702ea) (w 0x235408284d7076e 0x240443688ff065e 0xa4453d8cf30c8e 0x22b427b8e951a1a)))))) (q (q (q (q (q (w 0x5fc48684a907ee 0x23ec488813111f2 0xc640cb88b1120e 0x2434254814b1232) (w 0x21409888f902fe 0xbe2098c1971162 0x52e26b899f1186 0x7d2098c13111f9)) (q (w 0x84e11581f18fda 0x2ebc3a3867b0601 0x10c402884028457 0xc141f682d50f52) (w 0xa4435b881d1d7a 0xdcc2bd8767041e 0x100e32382ff18d2 0xb7c17083d71085))) (q (q (w 0xc6461b44b39766 0x1352266c73f11f2 0x310c01946099112 0x118c1eb84ad1d2e) (w 0x2b43ab84d909a6 0x133448b857116be 0xce48588f9020a 0x141c01984b305f1)) (q (w 0x20ba019c197120a 0x2b63858409003a 0x273a0cbc6510f95 0xe4c48580170656) (w 0x15c425a8032802f 0x572019c8f9020a 0x5d41f0818d001a 0x2bfc21e844702ee)))) (q (q (q (w 0x12a448284d70262 0x23e40828571177a 0x4c40bf890c8263 0xce01988b10ae2) (w 0x214482821d08a9 0x23e40828033191e 0x235400b832b0ae2 0xcc448b4017865e)) (q (w 0x9409d4017802e 0x62a012c3c90052 0xce08a81810b06 0x2c9404d81610275) (w 0x1194042c1b10732 0x5e00b88fc8137 0x97a08ac06f0ea5 0x7d43f987a3061a))) (q (q (w 0x2efc5578185048e 0x198c69941318596 0x5fe28185dc82c3 0x60625484f709a5) (w 0x209a0c2c44718c9 0x62e3c885630bda 0x135212fca9d0d21 0x2082204c3d7020e)) (q (w 0x5c0a044b39976 0x133638687548283 0x1d643aa873918c9 0x312439b83888b07) (w 0x160e2c1855f0ae6 0xce0d483750065 0x23e21bac7911229 0x235447e83350282))))) (q (q (q (q (w 0x1da408487668283 0x1224401872b06ae 0x325c08981fd061a 0xc1c51c82ef1062) (w 0x12222eec0e10596 0x7f46158e871062 0x17b67aa80e116ea 0xc9c05c817902a5)) (q (w 0x12241808c670fb6 0x5e61b685dc8173 0x38416588930795 0x10fa193c1af0a8a) (w 0x33c5be86010a8e 0xdd42c145dd85da 0x160e0708e7286eb 0x23fa30dce1d0eb1))) (q (q (w 0x5340a0801706ea 0x3cc0cc8172802f 0x116c4cf846b0b9e 0x38820a0c5710eb2) (w 0x4444581050666 0x50461c801b0032 0x251438587370e72 0x5062b88cbb039e)) (q (w 0x1d620a6c333002d 0x2b40a581770b8e 0x53448f81051486 0x1c34385801d12b2) (w 0x29521bac57107ee 0x135c4c984ad1106 0x19444c44663820a 0x5041ba8a770d23)))) (q (q (q (w 0x1cbc0394141802e 0x192c1aa87bd06eb 0x57452080471b12 0x6340ec819909ea) (w 0x14440bb8175018e 0x256444583a9006a 0x35c41708a65133e 0x1c44383870d0e26)) (q (w 0xc74734857107ee 0xd60828311127a 0x1c0439080731319 0x89c4ac8a8b0e12) (w 0x2614256814b14ca 0x7e410e8f77049e 0xc4449e803514aa 0xedc082857107ee))) (q (q (w 0xd62b886630282 0x247a039c06f1311 0x5c01a80c79fb6 0x19cc5768758806b) (w 0xccc0ff86471d16 0x25aa0a0c0cd0ae2 0x2bb453b4227803a 0x5c0a08333044e)) (q (w 0x3aac53b4141806a 0x89e2b889730eb2 0x58a1d4c33312dd 0x5041fb82270f22) (w 0x4141134141806a 0x58e2b8879118be 0xfdc0b183191269 0x24b201ac0350282))))))) (q (q (q (q (q (q (w 0x2592001c91b0006 0x1cdc70f41418666 0x1e8618c892a82c7 0x5c01a897f0282) (w 0x279c17f8948806b 0x24ac0a080168fe7 0x25fc4f787910c56 0xea61d489348283)) (q (w 0x1a644cf8821820a 0x15c453b87590e16 0x11ac0ae81749087 0x12b44158a65037e) (w 0x135c4c987050e16 0x208421e843b0ae2 0xf3c00b88430f22 0x15c4674875888d7))) (q (q (w 0x1cc48f48218876 0x2082421c3111057 0x198c658486d8d22 0x210c49e82ff00e6) (w 0x11ac4c0882110da 0x5042b882e5079e 0x260417f8da280e7 0xb962b881051772)) (q (w 0xb94235c3111279 0xbfc46342e58282 0xc64172482191a6 0x210e106890885cb) (w 0xea600b87910751 0x1cdc39c88f109ad 0xb941d4486d8e16 0x1a42172c2e51056)))) (q (q (q (w 0xb960a082e50966 0x30e4082833318bd 0x1cdc39c886d0d52 0xb9453b89730eb2) (w 0x5042b8801700e6 0x414199892480e7 0x25e441c822712be 0x50401a801700e6)) (q (w 0x1ce7708496806b 0x1e4a08ec7cd0239 0x15ac65741418382 0x14fc25f4227803a) (w 0x13dc45642e5893a 0xe2c1cd86308753 0x1e0c1d287350c96 0xef467f87ac8717))) (q (q (w 0x12ce33f86770c8e 0x298442a857d0799 0x18941488c690d76 0x14fe2eb8d4b18e2) (w 0x1222318c2931bdd 0x192e25f849f093a 0x180a348c537097d 0x9de2eb864704ee)) (q (w 0x11da354ce1308e1 0x1f43c9c4e5030e 0x249c3ca87ef0946 0xf9c31282911a96) (w 0x1fbe25181608f9b 0x20ae13982711631 0x1aec2a988c91c1d 0xc0442a8841086e))))) (q (q (q (q (w 0x91a41cc3cd07e6 0x1e5451183031d02 0x11dc27384a30f46 0x1fbc3d4430387ce) (w 0x154c1cc883f05fa 0x91c1188e130372 0x1f3217ec2910fd6 0x128c709816105ae)) (q (w 0xbf441a87a30aa6 0xf0441583030b02 0x20e433b8b1903f6 0x18942bc8ba10522) (w 0xe9c1de83bb07ce 0x191c2eb8d4b04ee 0x37a404e42fd868e 0x2f40b04303890a))) (q (q (w 0xfe44938d47151e 0x62413c8ea8817b 0x16b22bcc5b10732 0x21343f6858d017a) (w 0xe5c0d5843703ea 0x1e8c2a98e130af2 0x1acc1d38d4b106a 0x6ac0dc8246817b)) (q (w 0x16cc1fc8926872f 0xc0a0c4c18906c2 0xe640c482470b1a 0x2f43f58845072e) (w 0x1acc58c81fb04ea 0xf042eb8d4b0cee 0x191c1dd83471056 0x2f613b83bd05fa)))) (q (q (q (w 0x1aec1cc85530d51 0xfcc42a83971082 0x352c41580bd079a 0xeec1a383bd0bae) (w 0x2f63238277074e 0x1214181c5170b65 0x10ac35d43619c26 0x794638442b90ae)) (q (w 0x146c28c83f90dfe 0x15f40c485b10b66 0x249a2bcc6470bae 0xfe437f8c7103ca) (w 0xd8c2d885b30a32 0x15e453087630ebe 0x175c6a5842b0fda 0xd8632383610866))) (q (q (w 0x9dc1b0882b0731 0x15ec3968ec886c3 0xd840d581b914c2 0x175c6a580bd0866) (w 0x15ec6cf40bd8c8e 0x147c28d85ac86c3 0x7946a382308857 0x147428c85ac83cb)) (q (w 0x6ac21b8ea88a33 0x1cac2a985b50b5a 0x20d421583cd0e4a 0x199c1378b188857) (w 0x14641e6826f8cee 0x189c1e081e50dfe 0x2f431283f90856 0xe9c1de83bb05fa)))))) (q (q (q (q (q (w 0x191c2eb8d4b04ee 0x9be2eb826e83cb 0x7d2181c3030b69 0xc0418181ab0372) (w 0x7943f687f104de 0xef41d38d4b0856 0x18941fc82fd0776 0x191c13b85d7017a)) (q (w 0x2740c482468357 0x7ec41582750732 0x21041f986771632 0x16d418183470aa6) (w 0xfec0d587eb072e 0x352c05e862507f2 0xef41d385d70c8e 0x22d204ec2770776))) (q (q (w 0x15c433140bd9faa 0x234446288b3115e 0x2ec6a38fb28313 0x2f4117830b060a) (w 0xd1c19f8189062e 0x1dc1e083a71a96 0x175c3188399036e 0xef417e809d0552)) (q (w 0xd143238277076e 0x27627b8a5c80ef 0x19fc217879308e9 0x18942ff83ff15e2) (w 0xf9c2eb86471a96 0x189414881fb00ee 0x2e841f386470bae 0x2a2c1f38647163a)))) (q (q (q (w 0xcd47a740779e7a 0x2f625483a88177 0x62604c8e6506dd 0x5a0d5c2950ef1) (w 0x388446b4045808a 0x7963448f588373 0x22ca137c2bd002d 0x152c21f4275812e)) (q (w 0x34f416c40d181a2 0x7437b427787ce 0xaa65288016852b 0x91e7328099048d) (w 0xbf649886471249 0x1722181c1c30161 0x247a1b7c4910d1a 0x15ac4734397868e))) (q (q (w 0x159c58f43a999e2 0xcbc4e643a98752 0x86400b43fb8662 0x10ae00e8a9a8433) (w 0x10be463809713cd 0x5a21bc3bf0769 0x25c4654475948a 0x4400c83b08a33)) (q (w 0x119c44e451b8036 0x274438984ad0956 0x84400b451d9c6a 0x1b1c7e482948423) (w 0xbfc65d451f8c92 0x31417345539736 0x45c6e78c76818b 0x15e632b8fd685cf))))) (q (q (q (q (w 0x246a2bec56d13ad 0x31ac00b4581862e 0xc0e24883028c4b 0x5a318c55518b9) (w 0x194446746498d2e 0xfc436089088cc7 0x199e25484ad105a 0x5a34bccaf002d)) (q (w 0x65c31040b5816a 0x19446764197919e 0x158c33187588d53 0x1a6446746638c42) (w 0x2c340cb8c410cc6 0x379c7928754832f 0x15c4082826d0d9a 0xcac19788b3115e))) (q (q (w 0x1d6c1c98017116e 0x2c2c46881970c42 0x1a2434c807a832f 0x65e584819684db) (w 0x18861e18be30ff9 0x19e2111c223002d 0x2fdc00b466383c2 0x1bde2b38f1e8d83)) (q (w 0xf43b0c6950ec1 0x1e561f387d28f27 0x1d4a37bc5570ded 0x1a242b38c410ca2) (w 0x1bde3288d770dee 0x177e24881e10bbd 0x1bfa37bc6f7119d 0xcac45947cd85a6)))) (q (q (q (w 0x22e23f5c8b70622 0x2a5a3f5c7eb062a 0x65c45c47ef876e 0x1d9c11481648fe3) (w 0x1f3c71c41659d2a 0x233c3528791057a 0xf1215ecc410e6e 0xf1662088cf0f22)) (q (w 0xef43d684b31a3d 0xce445747ad8c8e 0xaf400b88b7078a 0x35dc11f8752857b) (w 0x8fe15e88cf0f22 0x389427a840f1af1 0x2a843b381110d62 0xdb4397875b1042))) (q (q (w 0x1bdc28987eb116a 0x3a642ba85251f9a 0x208415e87911aee 0x1bdc3ad87eb116a) (w 0xf142578574878b 0x1e446df8d771d32 0x1fac45a8821057a 0x8fc46786f70eb6)) (q (w 0xf161e98486847f 0x16ca1e9c33b1871 0x3b9400b440f9d42 0x15d6315892a890f) (w 0xdbe2ab859106dd 0x1ff63878ca31131 0x4145818d351115 0xc5c49e482195c2)))))))) (q (q (q (q (q (q (q (w 0x2fc59c8876906b 0x1e341f78063057e 0x9ec00b483986f2 0xa441498aae84f7) (w 0x8d413381f6907f 0x1ce43bf41f78bde 0x8d670c87530e6e 0x5a133cf3f1311)) (q (w 0x21061a6847d88fa 0x213618e831f04cd 0x6044fd894712dd 0x25c4f781050aca) (w 0x3cec49a884d119e 0xae40c681d890ab 0x85468388210882 0x233c04b89ef020a))) (q (q (w 0x262479d8935109a 0x110419680168883 0x27bc2b8885512de 0x21344678989012e) (w 0x24d418889531176 0x2862220c9891e76 0x110418c8935066e 0x319411a482192de)) (q (w 0x2ee441742359cae 0x55c0ac80cd042e 0x27646728109110a 0x9ac2b8873f1986) (w 0x3720abc5770952 0x13e402389c5049e 0x1ce45eb84f50efe 0x299438487010e6e)))) (q (q (q (w 0x8a42bb86b102ae 0x3a543b48d0d0222 0xe844fd84a91542 0x1cbc1b682350aa6) (w 0xd46d1826b056e 0x26a4451896f1042 0x254c1c9884d119e 0x110418c8935062a)) (q (w 0xac05c4157896a 0x1bd439584c31952 0xcdc49a40b981c2 0x85e4b784410632) (w 0x4340ae82b91b11 0x25cc0b981770186 0x17b4506410d8eb2 0x157c3bf865d02c6))) (q (q (w 0x228c29a856b0ae6 0x19c0a6415d9352 0x21bc1c2815d021a 0x27bc18a89530596) (w 0x24d442688cf02ae 0x85c50c896f0632 0x28643c380130882 0x24d41998017042e)) (q (w 0x4364b784410632 0xac1138c6d0275 0x4243cf8a0d0046 0x343453d811303ba) (w 0x43450d8aa11d2a 0x228c199801705de 0xc544a982cb1352 0x233c0ab89ef01c2))))) (q (q (q (q (w 0x110418c8935109a 0x42610b8a1912de 0x5c0bc842b1419 0x26a44518a1b0666) (w 0x1d52086ca190726 0x73c086873502ba 0x85c50c81090742 0xb2c0ab89ef12de)) (q (w 0xc6418a893512a6 0x2134467815f0882 0x2ec401187b88213 0x4360708aad0a86) (w 0x168a0a6c5ef0f4d 0x24d20abc9890212 0xc640ab415d866a 0x25bc08488f302ba))) (q (q (w 0x55e17f83268213 0x5766e983e50e81 0x5a0bcc215002d 0x88400b42158576) (w 0x8261048016842f 0x5a110c6a1002d 0x1a7400b42278d36 0xae63458016846b)) (q (w 0x5a142c285002d 0x1a9400b427d84fa 0xc9e35180168577 0x5a035c06b002d) (w 0x9fc00b42818502 0xe864da801684ff 0x5a15bc2b7002d 0x9ac356406980d2)))) (q (q (q (w 0x110634780168857 0x5a2a9c26b0d55 0x9ac038426584ca 0x986130801680e3) (w 0x5a131c263002d 0x2a6400b406780ce 0x17b656380168b47 0x5a345cacf002d)) (q (w 0x9ac608439f873e 0x1a6e71c80168d1f 0x5a34ecc4f002d 0x3a9c00b441d883a) (w 0x1a8e69380168d43 0x5a352cb6b002d 0x2e6400b402d805a 0x1a0634080168d57))) (q (q (w 0xba356cee9002d 0x9ac56a402f84d6 0x1d061358f408e03 0x5a3bfc849002d) (w 0x399c00b471d8e3a 0x1e7e49480168f0f 0x5a3d3c94b002d 0x5bc00b47858f0a)) (q (w 0x1ee6673801682df 0x5a2cec59d002d 0x9ac5f3482190ca 0x21261358c36905f) (w 0x5a40fc81f002d 0x356c00b414d829a 0x21565668016909b 0x5a009c013002d)))))) (q (q (q (q (q (w 0x1af400b46df8dbe 0x21964b680168d7b 0x5a005c00b002d 0x1c5c00b486f9c62) (w 0x184630880168e2f 0x5a364c6c9002d 0x89400b407f80fe 0x6f60de8016844b)) (q (w 0x5a074c0e9002d 0x18dc00b46f38de6 0xabe15780168c6f 0x37f23efc7df002d) (w 0x1f3c00b488584d6 0x5ee135817a8f9f 0x5a01ac26b0069 0x16446e40178af2))) (q (q (w 0x1cdc4374059867a 0x146628c898484d7 0x9da2bcc2171059 0x1f5c26942778bae) (w 0x21be14188bc8faf 0xbe2444c0190022 0x135c2bcc68b0af2 0x37c5c5488b9326)) (q (w 0x6d42124893878e 0x146628c89ea9133 0x24f44a480971169 0x88c1108614913b) (w 0x127c06984c0913f 0x22c62ab8c5a9147 0x1a7e34f85671581 0x9962f782650ce1)))) (q (q (q (w 0x1efa2f7c01b1111 0x1ea41b44671816e 0x22fc04b89b686d3 0x234404b89f09113) (w 0x39042be85ee916b 0xdc433457d8eb6 0x1924154860d1c8a 0x90e14c8242806f)) (q (w 0x219e27b85551305 0x28fa461c66f04f9 0x89c3a948c9891a 0x284447b834b11a7) (w 0x312c50e806f0f7a 0x61c2c646d78dae 0xb8407a86aa8f7b 0x89438886aa91ab))) (q (q (w 0xfd43fa46ab820e 0x173c2c7850e8feb 0x84424348e78ba6 0x39ec04784968423) (w 0x8543e744878dde 0x2844312831900f6 0x89c3a987370e72 0x3e5c57f82848c4b)) (q (w 0x3f459d8ca309aa 0x45b1899a91f3 0x268c3ee83cd048e 0x8b435c4001841e) (w 0x1e8c1bb885b0262 0xa4c123809900fa 0x46d0857b06c2 0x102c42940018fba))))) (q (q (q (q (w 0xc6446b407d8d0a 0xc02149c3330263 0x23d21bbc353100e 0x85411e440b9ee6) (w 0x1ae618e88188d0b 0x214e04b88af0726 0x89c3e786e30ea5 0x1e4434d826b04de)) (q (w 0x237447988db0526 0x138c475429390a6 0x1f3e1d2837911ee 0xc64279c4f311ad) (w 0xe7a429c29311ea 0x22ba086c10d0346 0x214c46e8097063a 0xa4e14988f509e6))) (q (q (w 0x18c05f878d10ed 0x12a41b8439f857e 0x41c1418d5686e3 0x2372279c0ff01ea) (w 0x6cc47a478d8d1e 0x23da429c8dd0367 0x236c1c5871106ea 0x237427983551042)) (q (w 0x214c113829311d2 0x23643e788f30f1a 0x3e84489438b8622 0x138c39988eb0d62) (w 0x236447b87cf06c6 0xb7c18883550ff2 0x23a4479838b077e 0x237457488dd0526)))) (q (q (q (w 0x138e66387a48717 0x23ca3c6c33f11b9 0x13cc1a388f5133a 0x1e3446b829311d2) (w 0x92c47947a591ba 0xd1c47a82f90e22 0x23743c688d7043a 0x195c3bf478d8f4a)) (q (w 0x1dfe40c878d11e6 0x235c279807f11e5 0x237414988e909c2 0x206203fc77f0f1a) (w 0x3ac09d44e18622 0x59c5e88b250f8e 0x44c555822d003e 0xc1c1cc830510be))) (q (q (w 0x2084169835d05c2 0x190446f886911b2 0xe2c03f88ef0bae 0x2064149868b05d2) (w 0x237435c88af036e 0x53203fc4e111b6 0x102a075c1bd048a 0x2c9468c414d8c32)) (q (w 0x112c6868da10d66 0x1b8c512835d06ca 0x5343ab88db0e42 0x236408780eb12fa) (w 0x22bc0db813b09c2 0x3fc27982f705e6 0x186447a807f019a 0x206414988e90716))))))) (q (q (q (q (q (w 0x1ed43ac407f91ba 0x3dcc03f82930e96 0x237434788dd0366 0x3ae16f8eea80ff) (w 0x1fa07fc65b1ca5 0x32a098c3370262 0x23a439b86e31dfe 0x1fc47a87910526)) (q (w 0x1d543448efe829b 0xa4c474814d0ea6 0x4c403f88f50f22 0x37ca03fc8f311b6) (w 0x3ab44b8413197ea 0x1fa0a6c8d113fa 0x177c41241b3839e 0x1b5c08441cf8a06))) (q (q (w 0xa4e2b2807e848b 0xa641718b4f0ccd 0x1c7c192823b009a 0xd2c01a807e8477) (w 0xb8e1bc839e806b 0x12b46b342f38a02 0xe2e1ea88a501de 0x1a5a01ac33f0069)) (q (w 0x3ec03f439f803a 0x14d42a484d90817 0x1fa2efc3b709c3 0x204404646198392) (w 0xb8c29889688ccf 0x196c1ec837907de 0x912171c50100c6 0x12cc2a646978e9a)))) (q (q (q (w 0xf146c344b38a8a 0x8421e2c41f084e 0x38d2108c3d502fe 0x100a2a6c4a909f2) (w 0x199468546b9890a 0x21143ea83cd02a2 0x1fa2c4c2d30b12 0xd344c54105820a)) (q (w 0x1c04371c91f0daf 0x1d2e3c181088e3f 0x3723a6c6890211 0x1c1c388823906aa) (w 0xe5e1cb89368eff 0x270a3bfc4dd0efd 0xd34495478d869a 0x247c759898a8f4b))) (q (q (w 0x1f1e1a6891e8f6b 0x1f3e39a86511c9d 0x1f562ab85671df5 0x25fa3fcc42f1301) (w 0xef403b48198f2e 0x2096444897880ef 0x1944354869f1161 0x316a34fc7cf0e6a)) (q (w 0x28ac354c5570ace 0x89a42dc7cf10a7 0x1dc4376807f068a 0x173c0c880a90392) (w 0x194442d80970dee 0x3b541d440a98e6a 0x216c05485570ace 0x2062054c7cf0e7e))))) (q (w 0x1cd432880a90f96 0x223c0a0868e8153 0x1f3c34c82270bde 0x64605480830ca2) (w 0x6442be87490eb1 0x173a0c8c7cf0ca2 0x64428281d10e92 0x64605487cf0ca2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52250896814489412900045337314082421482343903393508802447131328516),(1,7896026217644439642164),(4,16911966261),(5,72844901795638525223673900),(8,128657491853445),(9,1153027620230922284),(10,77380144844453266335596646),(11,1112521614951227436),(12,128657491853459),(13,128657491853475),(14,16980599013),(16,3726625139097782820889),(18,97926090784102505085403161),(22,574470677118448055489123098668),(23,138551350435885),(24,139105065934913),(25,572010482681241625),(26,139093858492461),(27,596757225082672621383140450348),(28,990910679573217413),(30,132506789388390),(31,57179973951495),(34,9445818460806594043948),(35,13423403111),(36,1144045712696524903),(37,14362927207),(38,15369789542),(42,1139548160853319900),(43,1188989885118226436),(44,475423684476616318183826481196),(46,7674638256168789745804),(47,534852968530387177594783252633),(50,900803498022609028),(51,86321394720812),(52,86321126219820),(53,112710479093804),(55,141304224686133),(56,918820095353978925),(57,5192893617573557357046250717380705),(58,3800421132487614685207),(59,31133566489239492303003693),(60,3837386676579804274711),(61,9335106463470297022591),(62,37480722275692616723480620),(63,1277980),(66,3578961118362238918673),(67,140203907735654),(69,77380144776890474221011040),(70,11678236816),(72,1947269792179342745701316231856134),(73,9076870068534930620518),(75,5704785945),(76,53332622934033),(77,16118207959035718227512280131618152454),(78,9076798001594171441248),(83,8560230599291517042833),(84,5172640919437026283530071280058464),(85,9445732885817342435424),(86,76473819347059323438211168),(88,9445732883617782431840),(89,1062977070777671843),(90,1058471819668267052),(92,1416264753986758792032865923985313460941692934),(93,15301255197),(94,64987622018051469314842679),(95,118210990202982),(96,9335183021914646159493),(98,819754100241744021),(99,105565196386349),(101,1153060609002799309),(104,20771236202649517957442891528949252100),(110,9076870068534930358374),(114,130857253134438),(115,2048768509300564448245748093591558),(116,8818606645399897866284),(117,9224480048271284674723),(118,9335011857087903858753),(127,9445818464104860745873),(130,117110136283164),(132,240),(133,35738087776294),(134,435792676339368005382110019609),(135,436879402505281556),(138,1139548160853377077),(140,391858252256043027),(141,139104396026049),(142,118477903409939807010488338),(143,71335183677961888196108308),(144,9076770979995400216723),(148,819742003801809042),(149,963870386419859607),(152,106109650550813),(158,1139540461855711328),(159,116556756066369),(160,95668317429856),(161,8560081975006121369749),(162,2656538328690782707716),(165,4807495643222139361526742492004500),(166,9298122867041077018679),(167,1071984267951915110),(170,1085496718383685813),(171,2576106205723492392370349476618246),(174,70122383470058209267867673),(176,61030076661810),(177,140754468823269),(178,4990032371242582009589378388025399),(179,163424709612943488351884935172),(180,2109620689871344523598971118075908),(183,1058473471150161964),(184,819750800901554279),(188,12148056108),(189,623992510409806742201983352877),(190,100067035111527),(191,1031444725486919776),(192,990910129816895584),(193,4362313752),(194,139104127639596),(196,172883715272948066174305816511253284372486),(197,626470506219282827942466207840),(199,1153027619291390103),(200,347130055983334356146518387916461872676929),(202,75566055071195379098968215),(203,83571407069208),(204,14966546578),(208,31133492715769044853112836),(210,247715023881969684),(211,30528955996465790372315142),(213,77380661420849021798719663),(217,106113677393948),(220,7859123712403637174300),(221,2576106207840035049013672077885446),(222,9335110943977495617580),(224,88521357631584),(225,95668317397088),(226,106114550341728),(230,88521223315552),(231,633898146012273251822831714400),(232,88520954880096),(233,106113677860960),(234,106113677795424),(236,7084274890716094791777),(240,132506789159014),(242,9335137999113988505652),(243,7971289056390106629433195319312388),(245,950359039124078738),(247,860218),(248,1328587180855132166),(249,170159296342070068353503555246717845684228),(250,1783450743219552262),(251,1058443780712333475),(259,8892299034559366611040),(260,11074297900),(261,9445881521099398430822),(263,1783483732595408962),(264,8449568162991462678572),(265,30829305676288553679716358),(266,16174686252),(267,99516876365868),(268,15369281580),(272,139104127590444),(273,125906229436460),(274,8707894651364685422636),(275,139104396091436),(277,123315045836205289259089986),(280,1324087980348203042),(281,1324114368627269666),(282,132507057627180),(283,11208515686),(284,11745419366),(285,1126025815219691622),(286,9445818463005349118048),(287,76473634757987859889086488),(289,132506923229286),(290,2080894),(291,970583378695953354829416611846),(293,1139543212245663925),(296,1805968741356404742),(303,77380144857966262360735788),(304,96218744381484),(305,129204361715756),(306,9224444023324233981996),(307,16107700404),(309,140754468823084),(310,9335137999113988604031),(311,132504104607788),(314,810731501515186228),(315,42540468498610611526863063246237769801),(316,1841997538375368710),(317,792727003912568876),(318,1062946280492531756),(319,8707655929794820931628),(320,1062946280492335148),(321,729663412841750553),(322,1062946280089681964),(324,1807979099049630498822),(326,99514325671999),(329,121510329843740),(330,77380587593330982720700518),(332,16577388646),(338,1004350551364132889),(340,8892375604548789895212),(342,10470006849),(343,77380144857966262831267884),(344,12953460894),(346,132504104607902),(347,12953460780),(348,132507057872940),(349,139104127393836),(350,1139548707387277336),(351,15638012006),(352,5192893615759615162255549444726960),(359,4706034071859358215387355275894882),(360,982954919705794484848919207942),(364,463922444504834121),(365,549493036313698323),(369,8892299027961693282406),(370,50033483874333),(371,16949421726364764853336067889973862406),(373,8892393620597372223599),(376,1139543212245155942),(377,968384431071985766),(382,1026930678283706420),(383,69825498636343),(384,1837526928123854914),(385,633898146086073738915277381728),(390,119989614136321549866778630),(402,15638241382),(403,130307497500716),(426,16175145062),(428,1148550411298848870),(432,69826371133531),(434,572024229798092847),(435,77078356138431172374741088),(436,1338795032119645340191328261160964),(437,3984965150914137309189),(439,77078356138421828137328736),(440,968391031363125350),(442,74357498213433237096063031),(443,2150158270166174264545839937847324),(444,16577650790),(445,8523522113),(446,106115691372688),(447,131406605836410),(452,1153060609606762540),(453,1031448573777617049),(454,139650863194294),(455,1825580282690812405835944039596036),(459,1135012671293653037),(463,139103590645804),(464,8707917141872414392364),(466,17114783846),(468,8634071641868808749084),(471,108312768168068),(472,109412279795844),(473,116009349562500),(474,124805442584708),(479,15235047526),(482,42540427933787177558455062218501857478),(484,11953868503918762827780),(485,2028481146727829771642927361236998),(486,1769972933713297474),(489,1053962173263355949),(492,1085496717242605670),(495,116561655931021),(496,1026932878649892996),(497,1026937276964839556),(500,179226167279687),(501,179227241021511),(502,179227241136199),(503,118210990497894),(504,14362935495),(505,1806001730732261442),(506,132507192090726),(509,9298212976964091256891),(512,1751958535203815490),(513,11602029736067659326807038243826720089420366741510),(516,7969952822025367494789),(517,117108257234972),(519,105785658232683075817701406),(520,262470492258837264976979705860),(521,262470491963644309505084358662),(522,5192893616968504065860734058627220),(524,71939535862261624540905574),(526,72844274669411859526942764),(530,14462819345579271913478),(533,9298226494919463764013),(534,70124191539250145991589913),(535,963886878691082305),(536,262473817026188621641226010630),(538,544517586435401577992574348369483201396754),(539,124804368728166),(540,112710814679172),(543,30529029805961730265759748),(544,130307900350508),(545,120407396073604),(546,129203489095812),(548,140203773485158),(551,53332622811168),(552,490949539156009030),(554,8449599694788474732692),(557,140754468610253),(560,130306959990909),(562,1807988108997664309254),(565,105565263495222),(567,147019264542846490786566762669879754940462),(568,2576128490155725788161253572739078),(569,255035597656455968619560566788),(570,8892375604550803300396),(571,463922444504809545),(572,990910129816936596),(573,163423802844805316831514509316),(574,7121163857117447626796),(577,138548733771840),(579,633898146676441606318398906385),(580,262470491963644302907209203716),(582,132505178579040),(584,132505178546272),(585,1085478021853487244),(586,132505178087520),(587,941364485729419361),(592,140203772993638),(595,119989208389033215431745559),(600,145658135095417907623300921830533836619780),(601,250093207523047761877435392006),(603,32039854998554296940249104),(604,59380608049219),(605,3837377677628765667349),(611,1139548160517644384),(612,8707894648615906992292),(613,9334782164709875376193),(614,140754468700339),(622,132507191599206),(623,77380661420846271946096712),(624,65289853454955023696666717),(625,9408979025752388968544),(628,172884213834880818874759836638673818034182),(630,596758434119136663959630045286),(633,959366237305086017),(635,119311441764448),(638,119311441666144),(639,119311441272928),(641,119311307448416),(642,119311307055200),(644,119310501748832),(645,6309484598225279606834),(646,977398781111894113),(648,977398780306587745),(649,977397680794959969),(652,1026937276159164516),(653,128657491853511),(654,5071211539049734932918414081597588),(655,77380587593333732640620646),(657,7969961829224621981798),(661,534855084482626399623435165798),(662,999917329072070758),(664,74357018553099709329178777),(669,572010485097168925),(671,144297005627761394798832632867420725854224),(678,1031442526463664276),(680,168796006615221842187011064880922290601988),(681,9298240007368015970349),(682,121510733455456),(683,139103053766752),(684,121510732996704),(688,121510330736736),(689,139103053717600),(690,121510330343520),(691,139103053652064),(692,121509793472608),(693,139103053258848),(698,140751716122676),(700,7859263334439393067052),(704,98966314598452),(705,3984951630217771130905),(708,95043827653611322221783010143458772674279773407772690),(709,311992929976338370547667189790),(710,12913288357382577635358),(711,122610245099616),(712,140202699612256),(713,122610244640864),(714,140202699579488),(715,140202699120736),(718,71335257226218819911131180),(719,1004424227301081185),(720,1144036915529629793),(721,8449514106052240539692),(722,1144036915530088606),(723,1157564759124344929),(724,1031442525658071142),(731,122610379333728),(732,122610379268192),(733,122610378874976),(734,122610110832736),(735,122610110439520),(736,122609573568608),(737,121510599204960),(738,121510598811744),(739,141301808111712),(740,9445732885817342951520),(741,9224389965831564861542),(742,9445732885817342558304),(743,9445732885816805687392),(744,1157563658807017569),(745,9445723876418527690848),(750,170159130148033020083452654309792408453124),(751,65289853261284844677865541),(752,4612122914322634711060),(753,16911966253),(754,1031441426146426982),(757,129757741342822),(758,9445872508951737270316),(759,1053962173263577153),(762,76473450452709699627040864),(763,77380587633865029775368294),(765,9335106465118758625376),(766,21103563402291030823589724152878120964),(772,65289853518002668224421924),(776,1062975419294990380),(780,88520954478620),(781,77380587570742607315804180),(782,116556621840449),(784,563005484933226573),(786,1153060609002479660),(789,140751716917332),(790,9445818464106941382814),(791,9408965510004295057504),(792,70730314867715269238456372),(793,1062975419631042662),(794,1139536613565079654),(795,8892398116500685881388),(796,77380587593334282597826662),(797,1071974922304405606),(798,1085478024403689568),(804,132507057823788),(805,2150163224646783453100124716187652),(806,1085497267937640550),(807,141304358510688),(808,141304224686176),(809,141303418986592),(816,574468561203061794159583101031),(817,8892402624498562048102),(819,8892235975917911261342),(824,14757800630218742456341),(828,8781695138458540515430),(832,132506519912492),(833,12885925941),(834,9445818463005348462636),(837,99516742271020),(838,141304358903904),(840,436899197338927172),(843,77380476912861037133086816),(845,1139543211641413676),(846,1153060607592800300),(847,77078356138427324083994688),(848,53199008586589874149933100),(849,71333301871337660648431660),(850,1085497816954929196),(851,1135039063399366701),(852,9335106465118758371392),(853,8707894644215712358444),(854,8560320691627646812204),(855,9335137999113988767828),(860,11602029736067659326807039755094706603395811319814),(861,1648386740300103726),(862,1085493416425209900),(864,9445818464105128927276),(865,8191322758109136601190),(867,1153060609002873052),(868,125907235553324),(869,1144046262788374702),(870,1157564758318645345),(875,1135012663509033005),(877,77379443800615123703898208),(878,1157564759123951713),(879,9445818464107208949804),(880,1108016365586137190),(881,1135012671293751341),(882,8154447287659701805158),(889,9445818463005819084844),(891,139098422247448),(892,1139527813981954144),(893,359033743667864827568477904900),(896,138550545227821),(907,8560081973354974461996),(910,139103589679148),(911,138551351476269),(920,116556621840429),(921,1108016365787439206),(928,12080128045),(932,9335106465120100548692),(933,17249067261),(934,16980484331),(935,9076883580983482826854),(942,1053962173263970376),(944,77380144857964065217855693),(958,1153061708313116862),(959,132503165067366),(962,132506520682540),(963,1062946279619862572),(964,9445818464106740031689),(966,1135017062092415021),(967,72846414752968926645887181),(969,77380144857962415748915302),(970,495452590638293065),(971,140751716122689),(972,495452590436966473),(973,5192893615759578259755803716927584),(974,9445818464107209818270),(975,1085493418573504556),(976,116561185243188),(977,14499438098204019703812),(978,954862085438341165),(979,1148557009375428652),(980,14647012050793696116740),(981,14794586003383372529668),(982,2048751176628525123498387334995974),(983,8892303531561588949088),(984,1071982619825324134),(985,1031448573777617060),(986,9298154425228381814848),(988,1148557009979580460),(989,9482770507293168246837),(990,12913288357382577635351),(991,14757800630218742456338),(992,140754468831358),(993,15052948535398095282194),(994,3763523139640452431888),(995,864790092890767405),(996,72846488526432772394942664),(997,1153060609606721632),(998,549493036112371767),(999,1148557009375551584),(1000,454914145604149284),(1001,60480052568134),(1002,9335106465120234766422),(1003,8117540287063193305236),(1005,3350811),(1006,572024229395660831),(1007,9445818464106739187756),(1009,3252517),(1010,3285285),(1011,140754468872427),(1012,3350821),(1013,12282167320),(1014,3252519),(1015,887262458610425876),(1016,105563317854232),(1017,7896161326732772384852),(1018,72846488553457667418144864),(1019,3350827),(1020,963886881375977558),(1021,1085473625820364896),(1022,1031449123533430937),(1023,1139539363417530426),(1024,3219773),(1027,3350845),(1028,4685864840329091760153),(1029,129757741351014),(1030,89070240825351),(1031,1085491768299282534),(1032,1085478024404041873),(1033,3252549),(1034,3285317),(1038,3252551),(1039,9445818459157528182828),(1040,99517748903980),(1041,69827377856604),(1042,954873085051469896),(1043,77380144776888824685133920),(1044,5192893612737263701714228334493792),(1045,56631627227181),(1046,117112149655684),(1047,138551350525997),(1048,454916894383251476),(1049,3579051173862111911956),(1050,105563384447030),(1051,125352714993717),(1052,7969961830873889448038),(1053,414379000178384921),(1054,900808995714924616),(1055,61026586763311),(1056,869282697402032181),(1057,125908377215139),(1060,16913006637),(1061,100059853537308),(1062,9335178522164785864748),(1063,128105185050676),(1064,486445941139071012),(1065,77078356138430072863064128),(1066,1139543212245663788),(1068,138546787033117),(1070,117660630548566),(1072,77378373718300618474578066),(1073,963859390498111574),(1074,1139546511585583148),(1075,68916852360329179306721376),(1077,954852191243370580),(1078,9335183025764078002324),(1079,729666712316706881),(1081,8191327264458147430550),(1085,16174686366),(1087,66498890031626628634001540),(1088,810737003167514676),(1089,116010624786578),(1090,138550545178669),(1093,8117526766917120065580),(1094,864780198695960640),(1095,77380661434344975260450912),(1096,1053962173263822902),(1097,3837377677625611460613),(1098,74356870965626973914816608),(1099,77380587570733809074995220),(1100,970583377773463007312172228614),(1102,954868686333870134),(1103,9335083949869669720108),(1104,8449581680389965390002),(1105,50583239368723),(1108,108312969625746),(1109,1062975420436652134),(1110,65289927305007551975219255),(1114,1135023664531472449),(1117,16913399873),(1118,729666712316706840),(1120,77380587534778690275287240),(1121,8818606645949653876780),(1124,77380144830940816575168608),(1126,14966546581),(1129,1153060609606950956),(1130,1031441424804110380),(1136,1134996176338190460),(1137,995364242830393397),(1138,1004424227301351521),(1139,5192841618348624176098336503431264),(1142,1085498365368909926),(1144,1053962173867958469),(1148,584372988396217507817129549868),(1153,9445872497404179644460),(1161,9224389968582357172326),(1169,3837377684776262672452),(1175,77380144785897674012991584),(1177,3837359656632313913361),(1184,990910129817165977),(1190,9335160512713541959782),(1192,572004985391734809),(1195,8892393603553935360096),(1198,76473450488743443911147548),(1200,9445818464105330507878),(1201,1139543212648046694),(1211,1053962173800874068),(1213,549493036313665555),(1219,77380144785889424118587488),(1224,34088551882774),(1225,990909029164671124),(1227,1130522268021588116),(1231,1067470223769706644),(1234,3837377668280635203620),(1235,619044377030187124733630783666),(1237,125909316288644),(1239,572025879401242653),(1240,141574247968184522471087592073047790632964),(1241,1783494180170465346),(1247,563003834994483255),(1252,1139543212245614645),(1253,1004359347591594057),(1258,1139541013557887076),(1259,1148557009375559900),(1260,130307496837164),(1262,995415928467324956),(1264,1031445275377049801),(1276,490945691066671136),(1299,391858252256043033),(1301,140204713058524),(1302,109959551975489),(1303,30240126828564),(1304,109964115378200),(1308,454892702778204165),(1312,105565935550609),(1313,1130524467246309524),(1319,563003286043754525),(1324,75318694191126),(1327,900825486979563565),(1329,3984965149814424313933),(1330,1139548160517644445),(1331,9076798002144061595798),(1333,572010485164728352),(1338,140204713017537),(1341,69825297080375),(1342,9445818464106941382849),(1344,89070240825402),(1349,56631627382820),(1352,98966314680372),(1353,10268180532),(1355,436895897662758932),(1358,11878793260),(1359,463924643527991334),(1360,69822948237334),(1361,47834460618772),(1362,574473094970082794893888233608),(1363,990912329042010260),(1365,468430992672432175),(1368,1153060609002872996),(1370,8560320698775009566884),(1371,8412580045369423429668),(1372,572025879535296567),(1374,98960409002013),(1376,1153061709319864540),(1378,207996898847158477818741964804),(1381,16912687169),(1385,423386199433338905),(1387,76168968148188647481917488),(1393,38387896264766051968630826),(1394,12080128029),(1395,116556755902488),(1397,572024229395619902),(1401,563003285440069652),(1402,9297974262548636254332),(1407,125357748953229),(1408,138551351255104),(1411,1085497817693896828),(1413,83571272851480),(1414,138548666179608),(1416,8707908163813708046537),(1418,572024230066839646),(1420,59380540940324),(1422,468414498119122961),(1425,499958389490360388),(1427,1825629815405912092242252031639556),(1429,64684172866369764771504180),(1430,486445941273698340),(1432,140754468831325),(1437,8449581680390569140357),(1438,1062978720045375689),(1439,1085496718383685828),(1447,1044961022799683717),(1449,990912328840151109),(1450,8449599696438547857613),(1451,9408839397670125191322),(1452,1153060607122423852),(1453,1139531116543770772),(1455,1139531116745236628),(1457,414377898519330841),(1459,8560320698774204096645),(1462,752158319288533062),(1464,9445818463007429755073),(1466,382835108740366361),(1467,1130533264211648676),(1474,108308070047764),(1475,454914145604149268),(1476,1004356049392238624),(1477,3837377677627759034388),(1478,3726679198787327729684),(1479,3726679198787327926301),(1481,3579096243393221804052),(1482,486445941273698372),(1483,50583374045252),(1485,141304224292990),(1486,50583374045204),(1487,1153061707574919358),(1488,463926292795432998),(1489,391847256133091353),(1492,486445391383535689),(1495,68726658211932),(1499,105561505398829),(1500,990910129817329812),(1503,30240126844950),(1504,77380144853462115059105968),(1507,9445872512250876231885),(1511,105014568083506),(1513,69827377741886),(1514,71335183677961896250147016),(1518,138550612820022),(1520,47834460635158),(1521,67626139820100),(1522,1135012671427887157),(1524,1085496718383685796),(1525,132506923606180),(1527,3800421139085892444185),(1528,8191210140627843104791),(1529,9076793500193768792262),(1530,55529229951005),(1532,105561505398837),(1533,8560262142083443769353),(1535,9224480051020600803506),(1546,121502545084448),(1552,414377899861417989),(1555,2576128491667288936085706539925510),(1556,14610226646838981910546),(1559,16912908353),(1564,128657491853370),(1567,563017030879158357),(1568,1139548708125474840),(1574,572025879401341013),(1577,9297974263098257735804),(1581,1053962173263904832),(1582,1053962173263806516),(1583,9445872508950931734580),(1586,139104127500332),(1587,382836206641291283),(1588,2576128492272046993798200480104454),(1591,3837377677628094578708),(1594,2576128492272047016320048250077190),(1598,572010484828979259),(1599,139104127500388),(1601,116558433640501),(1605,1677885447),(1606,436896998315237401),(1607,139103993372892),(1611,53332421550100),(1612,69825297129531),(1614,8187830322),(1616,1926992330709070757955680631570436),(1618,76473450488741795449733144),(1619,8707894647516260761732),(1625,141304223744064),(1629,141304224292960),(1633,139104126533676),(1634,37480722275692617059024940),(1636,2147688455),(1638,12214853699),(1642,99517749026964),(1643,1135007169977524287),(1644,12214247475),(1646,1139548708125704244),(1647,9445818463005349118097),(1649,486444290798067748),(1652,1139541012483932224),(1653,1139548708125802560),(1654,9445872513900143747292),(1656,1135035763589218428),(1657,32439284260889),(1662,12214222855),(1663,6174711875),(1665,68726725288027),(1666,68725584339012),(1670,69826370822199),(1671,16913006645),(1672,4686022466316049661978),(1677,563009333223923732),(1679,486447590608248900),(1680,33551602663466231138893873),(1684,46733808017427),(1686,75566940577960761782354100),(1687,9224480046622621212819),(1688,1085497817693896762),(1690,99516809453715),(1692,3984965149814021595204),(1693,572024230268117079),(1695,572024229194113079),(1696,1022435876964696212),(1701,57181517660167),(1703,125357748199527),(1705,68916889258320926755881160),(1708,38387305919409498479984711),(1710,138546988941435),(1712,98964435640372),(1713,12080619585),(1714,138550679920694),(1720,990910679572963476),(1725,468429893160804397),(1728,1153060609002741818),(1729,140754468700379),(1730,954846687443263509),(1734,140754468831467),(1736,140754468831443),(1737,572010485164728400),(1738,1153060607592185900),(1739,140754468692181),(1742,9335137999113988522038),(1744,69825498669118),(1752,609131789255712101706524459157),(1755,7084364974254185283648),(1756,887268507200036962),(1758,563003286043729945),(1762,563003285574426644),(1764,4612172464368527310916),(1765,1112507869512106132),(1766,1031449121452834983),(1769,391851654649405465),(1770,3579060210200169652249),(1778,9445818464105330712752),(1785,12952485940),(1787,12953034797),(1793,563003285104205849),(1794,68916741670855888258367620),(1797,69827377872990),(1798,8449599696438547390597),(1799,572010484829044798),(1803,3726679198787327729689),(1812,1112518865903722660),(1819,463926292661215268),(1823,9445872513899808121045),(1824,9445872506202085826686),(1825,72846488526425624830746772),(1828,124806717800596),(1830,100064081485887),(1832,68916889258320926084333709),(1833,77380144857964063338397841),(1834,106115086336028),(1836,106115086336052),(1837,9445818464107209556133),(1838,995386233062858777),(1845,8117526766917120196756),(1846,1153060609002922204),(1849,486444290798067732),(1852,436889297707253777),(1853,9445818464106941358256),(1854,8449599694786998206597),(1855,1004359347591520278),(1859,50583239335955),(1860,414377900465627161),(1861,3984965149811403948052),(1865,9335106465120168362038),(1866,69822948237350),(1868,140754468946125),(1871,8892375604549394178212),(1873,391847256133115929),(1874,572025878663061566),(1878,391847256401567769),(1879,391859901523484697),(1884,9335106465120168443968),(1885,8634067138275356352716),(1886,30239120105491),(1887,1044931881714614281),(1893,1044931881579372553),(1894,7969961812175077490743),(1901,572011034249224245),(1905,1139548160853377217),(1907,1085497817693896837),(1914,1053968221517553861),(1917,1053962173935091798),(1919,1053963823134769180),(1920,8117526774615044055188),(1924,116561118134325),(1927,116556621840437),(1931,540388671385284996306840201641253796888580),(1934,1053967671761666148),(1935,1053962173263577112),(1941,4888650045273935947001352677826630),(1948,138551351476348),(1949,16106659893),(1951,16107601985),(1955,138546787131421),(1956,16911966237),(1958,7896017181306113237044),(1962,454910295165779973),(1963,1153060609002873033),(1965,7416487432919978786868),(1970,4686026994657910317094),(1973,117659824472129),(1974,138550545227805),(1976,3837386685926861209608),(1983,47833453600787),(1985,436899745752399889),(1987,9335115469570643828884),(1988,72846230213461798211363014),(1998,172881056776391677436787119654297764478982),(2014,571991241227903023),(2024,100059920646197),(2029,105557411668013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479771 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9dc78e8c7f0f91 0x19141da8a410e36 0x1f5400d80110032 0x137c2e7888f0ace) (w 0x1bdc28484ff03a2 0x1f3c0c884b5012e 0x2a439a86510416 0x726188891e8323)) (q (w 0x1fc5208959066a 0x64435485cf0282 0x19443e780a90106 0x25e405182ce8153) (w 0x2d5c0c68799011a 0x190462d86730d9e 0x173c5e38ac10bae 0x1a7c35489851302))) (q (q (w 0x1944105804b0f9e 0x1b1435887050e6a 0x6462e28a2a8147 0x17462e80710c49) (w 0x442f78341058a 0x223c2b585670752 0x1f3c39f81910b9e 0x19443bd877d0146)) (q (w 0x17639a80a90c5e 0x1e6412585d71e39 0x14241a084df18ba 0x159c1d487d50bde) (w 0x1f3c39f85cf111e 0x1c639a86510416 0x6345e385330bdd 0x23403885c50386)))) (q (q (q (w 0x1ac436280a300ba 0x1dec3be8b9f0e0a 0x1cd432880a90c5e 0x1dc78e405d8f9e) (w 0x1742e18a2a80e3 0x1742db875880bb 0x1c41ac40778ca2 0x1424282875d0d5e)) (q (w 0x3bec2f783b50762 0x33a400d80110032 0x33b403b8699044e 0x1742ca85910b6e) (w 0x1763e787350ca2 0x641da83b106b1 0x82c2c8801b0022 0x1a643e787350ca2))) (q (q (w 0x3c742ab8a2a80ef 0x28e34c86930f9e 0x2a603b86731632 0x642f783b10c79) (w 0xdbc0c8c01b0022 0x2ea426f41d18f9e 0x19442c888c10aea 0x2ea443542cf8e6a)) (q (w 0x4400c875d01da 0x7fc0e882cf0036 0x19cc02e87cf0152 0x28c11386990d26) (w 0x1de3e7885300ee 0x28e03b855713ad 0x3c72054c07713ad 0x191413b86d90c1a))))) (q (q (q (q (w 0xc0c0e1875d0162 0x1ddc27586c50faa 0xecc62d85ef00ba 0x641d883b5075e) (w 0x138c4bb80110036 0x82c3e780a300ee 0x3b605487350ca2 0x641da824b00e1)) (q (w 0x3174312801b0022 0x25dc39f83a90682 0x6443ae40718ca2 0x3b438c87d500e2) (w 0x316c328820b0152 0x28c39a807709c6 0x1dbc3ce40718f9e 0x16e403b85970ca2))) (q (q (w 0x6ac37640ed80e2 0x126c4e541918d8a 0x138c4bb85951df6 0x3b40c8805f0eba) (w 0x16e4328873500ee 0xebc1d880710b2e 0x17bc00c801b0022 0x1f3c051805d18b6)) (q (w 0x1dc4eb807706ce 0x1742b380a880bb 0x317202fca7500bb 0xea41a580718632) (w 0x1743e785570e7e 0x17602f82270d32 0x1d5202fcb750069 0x176328873500ba)))) (q (q (q (w 0x1de2b185051d75 0x12440f08509083d 0x7fc6718b2d0eba 0xec44ea82270ce6) (w 0x6c0088019075e 0x1de34c80770d5e 0x1a6403b831b18b9 0x2cb40ff807080ef)) (q (w 0x1a644ea82270ce6 0xec41da880e80e3 0x1a64008801b0032 0x7fc165805e8147) (w 0x28c6ce831903ca 0x275403b86f700e2 0x36c5c3405f844e 0x158c3a48f1d00e3))) (q (q (w 0x1d6408d85350752 0xb0c11e875d0e7e 0x17c18f86f70ca2 0x225a02fc05f027a) (w 0x19dc300407781c2 0xb0c11e40a38bb2 0x10f42f387c88153 0x19443f340ed8d12)) (q (w 0x1d7202fc05f027b 0x1bc44de848d01da 0x19143208c7f0152 0xb0c02f863f0ca2) (w 0x646323875c81db 0x1bc42fa848d1e3a 0x17c31f86510152 0x6ae07689630586)))))) (q (q (q (q (q (w 0x1bdc01083191101 0x20f4407863d1b3a 0x10dc1d882270c8e 0x1abc00d80110032) (w 0x258c0d5869913aa 0x2752010c05f01da 0x62c3ac86990322 0x158c02f863f12c6)) (q (w 0x26f2076c6510042 0x19143208c7f0152 0x842b186c701da 0x32a010c05f0ca2) (w 0x194409e807b0bf6 0x8602e82450042 0x360a02ec3550de1 0x8632880210aae))) (q (q (w 0x17e12c825b0911 0x24aa054c6730b05 0x1b6a065c0db01b2 0x22d44c540d98b1e) (w 0x4f61fa86de81db 0x5920c5c56116a9 0x596382870f0e5e 0xab20c8c55d00fd)) (q (w 0x844e141ab8aca 0x7463918d3a8387 0x3d6a105c55f00fd 0x255212cc91b05fe) (w 0x286212dc9fd05fe 0x1baa13bcc7f160e 0x194c0e742ad882e 0xb3e2ad89c8839f)))) (q (q (q (w 0x2c21acc6610845 0x1fa1b3c4fd0b1e 0x1c3417c417782ee 0x14142aa84d286df) (w 0x35c42bc43a98956 0x1c4c2bc44df89a6 0x1ce03986e689c7 0xd4037832b16b1)) (q (w 0x157628388388aaf 0x1bfa2afc5950489 0x11fc5fd45658e46 0x15dc08885b30272) (w 0x78429683ef0a46 0x3272291c4f90952 0x62a166c729059a 0x2cfc28d878f0e1e))) (q (q (w 0xf5424886551f12 0x9120c5c17f0a06 0x2fc42ce45678d1a 0x98455086a302d6) (w 0x132c2bb868b037a 0x9f414287871a7e 0x5e43978215044e 0x1d6c1c98311071a)) (q (w 0x5e44a48d350212 0x3c2449589f10622 0xcb4197807f0726 0xe360108108837b) (w 0x6f630e81bd12c9 0x27c408487830f2d 0x6f60de82450c3a 0x24aa2bcc3550211))))) (q (q (q (q (w 0x1d2c122457d869e 0x167634c81088b2b 0x170e01887b90211 0x4243dc813f0489) (w 0x6f449b80310e82 0xdec12240319ac6 0x2e2c168820e86f7 0xdea168cc9705de)) (q (w 0xbbe0de8c2f0b86 0x1040218bbf10e9 0xc419f82ee8083 0x1cdc0c28a650063) (w 0x1ffc3d3896e8087 0x1fc174833f0086 0xbbe004832b0682 0xea47c382bb1871))) (q (q (w 0x365407d87bb0a0a 0x1ffc177824515ce 0xcfc17483930086 0x241a0807f0656) (w 0x89c79d4043825a 0x25c2ab8f3a81f7 0xba40218031032e 0x2617782450012)) (q (w 0x1d4c021c06f1e75 0x10c3a842ef830a 0x17bc15d856d0087 0x3ec02142ef85de) (w 0x17ba021c2ef0ab6 0x286207dc3270882 0x164412242ef8d4a 0xcfe19989708657)))) (q (q (q (w 0x6f409680fb0449 0x50403f40fb812e 0xd063fe838a8283 0x1c142dc85bd1aa5) (w 0xe2e1c6898a86f7 0x6f22abc1bd12fd 0x192400b413f827e 0x164632a8e9e802f)) (q (w 0x21fa13bc5f104ed 0xb1466f45bd905a 0x171610a881e8b87 0x55201dc03b0181) (w 0xf400a40c18cae 0x5561618956802b 0x1d9a07fc2c501fd 0x127434842c58e46))) (q (q (w 0xc0e28483028beb 0x10422fdc04d0f25 0x152c31043a7874e 0x18761b98fbc8823) (w 0x2421b5c5d706d5 0x33fc32540919916 0x91e3ee82468c43 0x14fa002c0050961)) (q (w 0x1cd412244b18c86 0x18be27c8a668a7f 0x912321c71b0489 0x1cec122464b8e32) (w 0x198639e82448ca3 0x9121d2c3a50489 0x1e2c122468d8f06 0x1a463ba82448d1f))))))) (q (q (q (q (q (q (w 0x912043c0870489 0x1b14122469f8d7e 0x1aa63b682448d47 0x91235fc7730489) (w 0x128412243818702 0x16662cc82448943 0x9121c3c3870489 0xe1412243838706)) (q (w 0x11262248244870b 0x912327c64f0489 0x1df412245978b2e 0x1b663bc82448d8b) (w 0x91236dc77b0489 0x1e0412247058eee 0x16963ad85a4848b 0x122365c75b0d95))) (q (q (w 0x1d6c2d040498eb6 0xe463ad83908b43 0x169a36ec75b0db9 0x1d6c36645a78eb6) (w 0x5660ac807e8d9b 0x1fa2b9c57300fd 0x1ac03f456f8ade 0x3e607c807e80d7)) (q (w 0x1fa078c0f100fd 0x15c403f40f381e6 0x71e0e3807e8ae3 0x1fa0e5c1cb00fd) (w 0x40403f416b82d6 0x40e081807e8203 0x1fa07bc0f700fd 0x5b403f406980d2)))) (q (q (q (w 0x19e033807e82db 0x1fa0dfc1bf00fd 0x15a403f45598ab2 0x15ae2b5807e8ad3) (w 0x1fa0e6c1cd00fd 0x5d403f41c18382 0x1fe0b9807e82eb 0x1b20adc15f02b5)) (q (w 0x57c0eb406d82be 0x5ce25c846e82bf 0xcac43d8bc111e1 0x209c32d85c90326) (w 0x1a8c04641d78922 0x1ac43ca808688df 0x1c6e43d82c08e33 0x3792157c2b9055d))) (q (q (w 0xd54049473590f6 0x1cf65d189808e77 0x1d260e685590b9d 0x26023a5c1c10119) (w 0x1d462bb855f05b2 0xf941f78eaf1301 0x1d9e1058c5a8eb7 0x1db608080f11119)) (q (w 0x3af23b7c06b0509 0x15cc3b347718452 0x1dce0ce85a08ecf 0x2d7c2d0477589e2) (w 0xdc4296852b033a 0x2134416452b8952 0x19b633682848b43 0x1dde205829309b1))))) (q (q (q (q (w 0x22323bcc191154d 0x2a9a3bdc0f30206 0x102c23c477d8aaa 0x1e0e14984d28f03) (w 0x1e1e2bb81110d85 0x12a3c5c06700fd 0x18bc439478f8a02 0x12a427b864b0abe)) (q (w 0x262401086d68c5f 0xca465087688f27 0xcb434543298e5e 0x25c0de832f020a) (w 0x1e5e01082668f2b 0x1e760db8d7b0731 0xa123d3c1e11ca5 0x1f443d681f904de))) (q (q (w 0x1d6429a84690ae6 0x794225c44b0f22 0x24ac62e89251262 0x1d62234c8711242) (w 0x1a645c785738ae6 0x125a3d6c0210f22 0x17b414280a18142 0x69c0fc81ff044e)) (q (w 0x4440683550586 0x1e443d6801b0032 0x9bc02e45ed8042 0x15cc22d834b0f22) (w 0x17b463f8f1d00bb 0x17222dc791052a 0x11a422d89770d5e 0x17222dc791052a)))) (q (q (q (w 0x11a422d875d0d32 0x2dc202ec791052a 0xc6402e445b86aa 0x384518405d92c6) (w 0x11a64db8319124a 0x82c51781ff0d35 0xc7c4a188bf02ae 0x844c78887062a)) (q (w 0x1abe10587548bdb 0x26f44db84690bd9 0x11a63c8829500ba 0x11a42f6c3191249) (w 0x1eb6105875888d3 0x36c18c8a931165 0x1ce43c886af0726 0x1ee63c8857500ba))) (q (q (w 0x2e343d686731ce5 0x17414a83191262 0x8423487910aea 0x1ce477142958f72) (w 0xd2c357446980ba 0x11a411387390f22 0x1ca02ec05d052a 0x1a4c01e85f707ea)) (q (w 0xf6010801d0a3e 0xa5602e84b50069 0x3bfc234c3351b01 0x1cfc14a869b04d6) (w 0x1d4a135c79100ba 0x15b42ad8cdd03ca 0x9ac18c829598be 0x224202ec79100ba)))))) (q (q (q (q (q (w 0x9ae77d82ff101e 0x1c2c268851b09f2 0x1d5447886990e12 0x365c0108e6d0eb2) (w 0xc3c19a829489a3 0x1574430451f8f22 0xbfc161886306e2 0x4400d851f1d26)) (q (w 0x8439b8d810032 0x13442b8856d1b2e 0x14b228fc79100ba 0xa521b8c3710ee6) (w 0xbfc74985cb08d2 0x20b421b83711df6 0x1a2400c80110036 0x15b42b8851f0ea6))) (q (q (w 0x843c88d9709a2 0x9ac010446980ba 0x67c0c983a284d7 0xbcc046886109ea) (w 0x137440788110586 0x10e413583790cc6 0x111421b83b1075e 0x9ae02e87910766)) (q (w 0x122c179c69908b5 0x18e417980108763 0x42179c1e10f22 0x9ac179848b0fce) (w 0x6a135c05d0f22 0x1743c887e70762 0x1f9c1d8801885e7 0xbcc135805d0f22)))) (q (q (q (w 0x4941f1866684d7 0x1b0c006c861001a 0xf1418a831f0a1a 0x53c26e86d50da6) (w 0x1747ab81e10042 0x149c3a9843b08d2 0x1e4439c87550a4a 0x1404006412584d6)) (q (w 0x36161843b17e6 0x206040831f0255 0x34040818f0119 0x8fc45b400d8586) (w 0x11fc2da81af0103 0xc7c124850d084e 0x1d5410585350042 0x3427a87910e72))) (q (q (w 0x3d5c0f083150472 0x1494293846900ba 0x9ac3c887390eaa 0xcd4496400d824a) (w 0xcd448d412592ce 0x49609282ff1276 0xa641bc80210632 0x1ce400687550416)) (q (w 0x1aba006c26b0f22 0x1e440108319024a 0x341f7826b0e72 0x14aa006c31500ba) (w 0x6740ca405d89f2 0x1a6424786ec824b 0x6421b873a8257 0x4ac4b180110a36))))) (q (q (q (q (w 0xe1415a8383011a 0x21c1d2853f0db2 0x1d52095c791001a 0x14fc382812b0a4a) (w 0x1e440068087074a 0x63e28d80928257 0xe9438486610ca2 0x25c44a889fc832b)) (q (w 0x8fe3218704833b 0x92633086511e39 0x1b12135c5ef18b5 0x159c11f42998d46) (w 0x1a5c1d2818e847f 0x18b20c7c567032a 0x1c1436c85b9033e 0x29f2179c355074a))) (q (q (w 0xec632d84910ca6 0xece1c283830119 0x22d21e2c8231315 0xcf44ac43e38692) (w 0x1fc404b83c4886f 0x22e406d8d1a888b 0x156431580ed0692 0x14d4010826b0aaa)) (q (w 0x19a436884670ce6 0xec422dc319063a 0x16ec14c81c488d3 0x159c17942998ca6) (w 0x157c325809c8917 0x8c42518118813b 0x80442b87ed0f52 0x2c640ee82910d76)))) (q (q (q (w 0x27f45d083e70f32 0xbcc02385d7013a 0x8445389ad1386 0x19a41a885670ce6) (w 0x119c215865d0cd6 0x283a08cc2930042 0xa4c010811906a2 0x1a9419e8c388233)) (q (w 0x155423381190572 0x192c38241198526 0xef469c42318abe 0x270c50789f10c8e) (w 0x128e1a78558891f 0x15d40ff84dd8c6e 0x19cc29a8d390c0e 0x15d41a684dc8a1b))) (q (q (w 0x123c2b3850d077a 0x8429a86730232 0x1984328875c89bb 0x1d7425189248a1b) (w 0x123c233866908b6 0x137401085350ce6 0x26fc4af451f8232 0x1a5c11f85d71286)) (q (w 0x19cc247875d0a4a 0x26e44db85350936 0x119c286851f0462 0x8408c84dd0ace) (w 0x123c18c8a5e8a1b 0xae426e85350ce6 0x147e01081190a1a 0x2494293c34711c5)))))))) (q (q (q (q (q (q (q (w 0x26dc28682b90a3e 0x19cc08c848f09ba 0xbca26ec0210a6a 0x18fc6a78087032a) (w 0xbce2b3846709ba 0x8b43d489b30e8d 0xd6c4a78075060a 0x13947bf86c5047e)) (q (w 0x122c16c83e70aee 0x126c5cb80290772 0x14d411889f7173a 0x268444d85670ce6) (w 0x8429a8673091e 0x92408c89eb137a 0x24c2124c46705e6 0x19a422d8f1d0946))) (q (q (w 0x46424782f30492 0x119c33985350042 0x9261a885588233 0x119c124852718b9) (w 0x116c08c86870c92 0x24dc1a585588493 0xd3432442d984ee 0xbcc318857485e7)) (q (w 0x8422d82d90492 0x1a1c324856708ce 0x155439842498232 0xa4a179c1190c92) (w 0x1924179897706a2 0xbce23381190d0e 0xbcc13b855513e1 0x162a179c1190042)))) (q (q (q (w 0x1e640c3807502c2 0x11dc1dc81a117c2 0x2e5c1f3802901a6 0x25544fe8b9d0936) (w 0xd4445389ad1386 0x156434b823f0462 0x8428a85250a52 0x46432485670a6a)) (q (w 0x34c2014c2f30492 0x8467886490676 0x46434384670052 0x9ac1c081288053) (w 0x13d427f86c50336 0x146c2af864b09d6 0xecc13540758032 0x16dc28480a50d8a))) (q (q (w 0x1bbc1d7841f0846 0x3b9c28d801b0032 0x159c23386870caa 0x9aa052c0290922) (w 0x1bbc20f826f0a12 0x441d7851b0922 0x10ac32d801b0032 0x294014856708ce)) (q (w 0xe0c14c40198042 0x196c014401b838a 0xae40108848814b 0xecc2cb86c481a7) (w 0x1bbc06982c7056a 0x12442b38019014a 0xec401440198052 0x34e0d68292814b))))) (q (q (q (q (w 0x466025863d085d 0x260447184691259 0x844fe89e70232 0x847b687b48233) (w 0x642aa8559014a 0x61e31e88b88253 0x142405881470841 0xd1c41041478922)) (q (w 0x36c0c3814701da 0x2e5c5ce83b7019a 0x46405285570252 0x1a5c382804b0e0e) (w 0x149429485550ab2 0x159c29a80210032 0x194403a40198052 0x64118870b0cc2))) (q (q (w 0x238a00cc56708ce 0x140c28489770bde 0x8467882c118ba 0xa4248856708ce) (w 0x116c36a86690d9e 0x20ec45940758032 0x29629a88e3125a 0x234408cc49b1d11)) (q (w 0x14d405289fd126e 0x15d41a789f0814b 0x1ed400d8367014a 0x1554010845b0922) (w 0x1d429283030ab2 0x159c00c86a30052 0x15542ac830307c6 0x6435180750a4a)))) (q (q (q (w 0x6601085670052 0x65c00dc0970379 0x29642c893680eb 0x208c2ac802108b6) (w 0xec400c86730a6a 0x19cc29a8021088a 0x208c4f841298032 0x14d40108129028f)) (q (w 0x4a62aa80190ce6 0x123c49b834b0c91 0x51c22288230632 0x19cc29a80210252) (w 0x4a62ac85550032 0xd144c5831905b1 0x14d4010848f0c92 0x208c2ac85550ce6))) (q (q (w 0x51e00c86730a6a 0x262c0a381d3130d 0x155409f85250042 0x14d441181290032) (w 0xf12094c0190ce6 0x155409f81290ca6 0x6433985350042 0x51e23080188253)) (q (w 0x61e01083451315 0x61c18c834b126d 0x19cc29a848f0526 0x4a40a382770d4a) (w 0x19a41d841878042 0x119c094814719e2 0xa4a0c3c1870042 0x61c4c5813f068a)))))) (q (q (q (q (q (w 0x6409481470d4a 0x169434840198042 0x6405886ed0a4a 0x61e18e88d08253) (w 0x1c1c1ba419b835a 0x68641089710e22 0x3d1c0828bdd0bc6 0x4fc31f8641037b)) (q (w 0x12b457a41d3941e 0x3b32124c1050e26 0x25c40a68c9909f2 0xa6618889551042) (w 0xa64163cf470209 0xa664158395063a 0x41412485030f05 0x66e468819b036e))) (q (q (w 0x42432d82990379 0x2f741b1819b0732 0x66e507813f063a 0xf042ed8167060d) (w 0x9cc303860110a2 0x6820b3c2710556 0x6865ee8355058e 0x2f423286231265)) (q (w 0x5346798e951a1a 0x28640b381a112e2 0xc745ee88d10c3a 0x59e4e189ad114e) (w 0x135c0d0caff02ed 0x6b414981050492 0x283c0b3813e835b 0x59e1ca819b03a6)))) (q (q (q (w 0xc7446881b70359 0x2f741b183990346 0x59e09f819b02ce 0x66e27c86090a45) (w 0x6b6082829309bd 0xcbc3ca85710b79 0x1d5c11386cc837b 0x926372837083a7)) (q (w 0x15c20e9c1d30ea9 0x264c182893b065e 0x95417c82290592 0x16e02d821b07ae) (w 0x53a10dc2df19a9 0x3c0426887570da2 0x9042b8810910da 0xb8441082f9068a))) (q (q (w 0x16c10d84cb105a 0x6dc1cc82a7057e 0x4ec11b8ebe80b7 0x16c06684f305ee) (w 0x6dc15f8399054e 0xc743f8405b9c9a 0xc441c9805b029f 0x26a02dc38d027e)) (q (w 0x26e0db8399068a 0x9062b881051771 0x4fc0cb81bd12d5 0x13e42548409063a) (w 0x4fc4a782ff13ee 0xcc04d41bd871a 0xc740cb832f1276 0x41443681d28137))))) (q (q (q (q (w 0x1e74555809b0ae2 0x65c0db8e4d0732 0x175c3208d4b063a 0xe3409f8393037a) (w 0x16e188816700b6 0x214019861d08c9 0x21e418881831276 0x840d8832f0732)) (q (w 0x3812042c3450212 0x2140b3409b91f2 0xbfc4b34085851a 0x60e18989411276) (w 0x1dac39583e71a41 0x15fc5758e0f089e 0x26920dec1b71b42 0x107436641d384e2))) (q (q (w 0x74c345817916b2 0x5d40c681d90106 0x135c1db8aff02ee 0xa9c0de89670952) (w 0x60c0cb81b70732 0xe4c4b5895b0c8e 0x60e09f81050ae2 0x16d43e2861f1245)) (q (w 0x9e41808c751f3a 0x1cdc1d041bd9646 0x1b3434e41d38eae 0x74c4cf822707c2) (w 0x5d40c681d90106 0x222c2718aff02ee 0xe4c1cc832d054e 0x4b409f81050ae2)))) (q (q (q (w 0x5240bb4271836e 0x135c269814995fe 0x9b43664273820a 0x9cc38584ab0eaa) (w 0x9b609f85710726 0x1c2c521814909ad 0x9c43f8826d0eae 0x4142b883930306)) (q (w 0x171c0bb4149827e 0x1d6452180ad0307 0x52a056c571098e 0x60a0a5c70d0e16) (w 0x60e26b84d315fe 0x1c4c0f5c4ad03d5 0x52c3e5818304db 0x2b60828571015a))) (q (q (w 0x9c44dc89410fe1 0x2b40a4895f18fa 0x21409f85710726 0x16e0b3805b051a) (w 0x15c2042cfd11235 0x2d7c42640ad868a 0x15b403d41498816 0x1d4c3ac8d970e6e)) (q (w 0x9c62b887548297 0x5da139c1a10eed 0x76421c807f0186 0x20c04482610076) (w 0xa9c0e98281050a 0xe4c0cb81b70732 0xd7c03585710eae 0x15c43ab891d19ba))))))) (q (q (q (q (q (q (w 0x15c43c087410077 0x847a68021157a 0x1fc3a0822680ff 0x16c09f80091e7e) (w 0x30e004893680ff 0x5da03fc05b00fe 0xa4c27b81b31ca2 0x1a407b817683a7)) (q (w 0x21c34786d881ef 0x24c11883f08503 0x25c41ae898a851b 0x3b343b44299829a) (w 0x44431784f70e5e 0x1b62155c2c9060e 0xfa43e942bf810e 0x25c14a8556858f))) (q (q (w 0xb6661780090726 0xb64346832f0075 0x155c0968021044e 0x24746178393012e) (w 0xe4c13387410012 0xb662cc85108077 0x1dfa179c4cd0bc5 0xa1420e8673172a)) (q (w 0x25bc17bc21505be 0x191c57f88a9076e 0x25ac4c983d712be 0xb8443784f31cfa) (w 0x25c2ab812d05be 0xcc4180c03b0726 0x290436d42f385e6 0x13dc0cc818d03b2)))) (q (q (q (w 0xcbc4fe817702ea 0x59c4aa835d1746 0xb2426682f312e2 0xe416e870d0e0e) (w 0x264c1eb8aff0e26 0x4b4170886f1cfa 0xe4c04b855709e6 0xc020b3c03b05be)) (q (w 0x1a344b84199868e 0x39f44b7819900b6 0x13cc09682e110de 0xb7c1c980970aae) (w 0x16520ccc1670076 0x13cc73e873f00b6 0xec16f82e110de 0xe4c04b8557025a))) (q (q (w 0xcc450742f382ce 0xcc414c89548603 0xc0e1c985d109ee 0x2bfc1db85e305ed) (w 0x66417983031152 0x13cc73e899307ae 0x21bc389803902ce 0x155c09682df05c2)) (q (w 0xec16e8393012e 0xb844378e7d0602 0x25c2ab84f3025a 0x66401d82df0726) (w 0xcc44e1403985e6 0xbcc01c83010c8e 0x264c1eb8e7d0332 0xb7c170886f09e6))))) (q (q (q (q (w 0x25c2ab812d0076 0x6dc06940398726 0x34e1c980970aae 0x4e451388450f79) (w 0xe9c1fe83f9079a 0x37242da85b1089a 0x25ac4ad81ef0356 0x1c8c39287270e86)) (q (w 0xe4c04b85570662 0x59e37a80d30a6a 0xe641558f830511 0xa6466b8cf30216) (w 0x7c6b2816712e2 0x33f401c80d30a6a 0x4b416f82e110de 0xb241c980970aae))) (q (q (w 0x9ea00fc03b05ba 0x1a4153810b8cda 0x335c19783fb0732 0x34e069809712e2) (w 0x1a4142821512dd 0xcc43a383490ce6 0x14d416e801f01a6 0xb8443782170072)) (q (w 0x7e01d812d05be 0x440c285950ea5 0x1cfc2b6855b00b6 0x25c2ab870d003e) (w 0xb8443780390726 0x46096803b05be 0x3ec44f8f490321 0xe4388801107ba)))) (q (q (q (w 0x4b416f82e110de 0xe4c04b85570076 0x25c05685568023 0x212400880390726) (w 0x1a9a008c3930022 0xb84629401f8032 0xa0201cc71116ce 0xe9404383b3032a)) (q (w 0x16e3ee81888077 0x12c575863d0211 0x298c11540ad89b6 0x161461382790cf6) (w 0x2bac1c640d38b0e 0x8543248f2a81f7 0xc7c48f83470f0a 0xd2454841678cae))) (q (q (w 0xef449585050eee 0x175c0698b1d076e 0x1acc35b81671262 0x3a9416287690d62) (w 0x2b4492864507ce 0x42449b88711242 0x254448e40ad81f6 0x24b45d188b281a7)) (q (w 0x174c169855f0a0a 0x125448e891b0b9e 0x3ee1ad83b30702 0x1ca0b3c3151235) (w 0x84344806f06aa 0xfd421e8bf91316 0x24f20c2c3d90012 0x262c01082ff0486)))))) (q (q (q (q (q (w 0x240c28bf91302 0x6263468624830b 0x3e607c81050a31 0x283c03f81891419) (w 0x4446541998692 0x66407c831d05f2 0xd1c07cc39302f2 0x1d543468a0c8333)) (q (w 0x283c03f853f0ae2 0xe4c18e85190332 0x6ae1ad86da8333 0x3e607c83450331) (w 0x1c1436c83850b3d 0x72c04641998cd2 0x39ec24a803a83df 0xc22121c0870dde))) (q (q (w 0x140c0c14279822e 0x4140d6829309c6 0x222c28181a08307 0x68608281ad0526) (w 0xa261d185c10dd9 0x1c8c29c857b00b5 0x173c0a386ec854f 0x3e418c89848557)) (q (w 0x4a609485d281f3 0x38fa16ec7390ea5 0xcd44b542f38e72 0x3c742b980f91262) (w 0x2b4a16ecd8d05ba 0xc0608b81191726 0x25aa16eccc305b9 0x3e449882dd0666)))) (q (q (q (w 0xaee15d876e85bb 0x24c416e806f1419 0x102c13942dd81f2 0x24c2139c2930a0a) (w 0xb7450780f9106e 0xd54327824281f3 0x75c3d742438586 0xb760a385c883af)) (q (w 0x552181c5970b9d 0x39ec01d43138ce6 0x1a3c0f087a70077 0x1c9c394837683c3) (w 0x37243a38baf0786 0x10043f08204865b 0x347c01385db01ce 0x191c73986070bfe))) (q (q (w 0x209c13940e7877a 0xcbe14986190ace 0x2342198c10110dd 0x15ac3aa435d8dee) (w 0xabc360826a86bf 0x194434f823086e3 0x1734055815e86ef 0x9ac3308555024a)) (q (w 0x12a427b892f06ee 0x11b2055c55f0c5e 0x1a7c13588f1046a 0x57c195809f06e2) (w 0x27e41384910326 0x64e33086510bdd 0xdbc02cc05912b1 0x1d243a585ce86e3))))) (q (q (q (q (w 0x8d43518c5b0656 0x1a0c48f43958572 0x34142a580e68773 0xf161de86471a72) (w 0xd6c0ee83051139 0x5a423d86fd0622 0x308425f83710db6 0x192c2af8d051d0e)) (q (w 0x19ec3a28b971302 0xba44ba887d078a 0x191c0bc831d1172 0xe520b4c557077a) (w 0x124434286ef028e 0xee40b489790cb6 0x5a607c8989153a 0x4221b8c0870dbd))) (q (q (w 0x5a60b483958ace 0x77408e43d9869e 0x38c25d81f3079a 0x228c33a867b0dfa) (w 0xf1425f84c505ca 0x25d443e812d106a 0x191c2a783bd172e 0x22e406d84c481c7)) (q (w 0x38e2a783bd01c6 0x2e742e484fd1301 0x22e462d80db0656 0xc740a382b9046a) (w 0x38c4bc84910d0a 0x5a42a780f91312 0xe541ec891f0aae 0x5a61978108823b)))) (q (q (q (w 0x8a43628e7f11d9 0x9e408b81f386b6 0x2e8a172c2cb1746 0xb2438385bf0356) (w 0xdbc45c8981127a 0xc4417c81a10306 0x6b4082850509ee 0x60e1dc8179023a)) (q (w 0xb4c5d181f304f1 0x260438c811712b2 0x17220d0c3f707e2 0x12443428147013e) (w 0x24f40d089790a06 0x26242b380ab0622 0x47407c831d1172 0x27e1c581830772))) (q (q (w 0x21c3a78e7b18b5 0x9ca08ec3a506aa 0x1e4c54941478c32 0x8040684183813e) (w 0x338c7398d390bfe 0xef4323867d1a0a 0x1c6a068c87d0716 0x2c42e481c10ab2)) (q (w 0x13f44c4865b0922 0x1a7c37340b18abe 0x15a40d0c01f18b6 0x1cd20d5c09f0ab2) (w 0x20a40e081cd08de 0x196c24882a50356 0x25e405889811312 0x22e449e855701a2))))))))) (q (q (q (q (q (q (q (q (w 0x2c607c809f0306 0xe54058853f06bd 0x36c2a78d1a8163 0x155c4c5867d0162) (w 0x3e404f81831172 0xf9c08e40b1871a 0x165c19584e710f6 0x8a447640d18aee)) (q (w 0xd6c6e9830b07ce 0xfc438c80d10d8a 0x3464c0811712f2 0x23c404681f70b79) (w 0x734256888307ae 0x134c26c8d710382 0x3442818827154e 0x1b5c48f81050302))) (q (q (w 0x22e404f80f91312 0x2c41498183127a 0x68208ec395071a 0x27e04f85610aaa) (w 0x57c03081d70b85 0x27c41385c90b2e 0x344281865b0922 0x22e407c89890156)) (q (w 0x4740588183127a 0x722030c395071a 0x1861c680611a1e 0x30a04fc3511315) (w 0x2c2c1ae40b1863a 0x2b2c2ab809701a3 0x124416e823c823b 0x47608e806082bf)))) (q (q (q (w 0x12220c1c08712c1 0xe3408e41a1845a 0x6ae0828820823b 0x1841a481690239) (w 0x2c3418e80610186 0x6ac6b040c380c2 0xd1c1a480110012 0x5a6061811d00c2)) (q (w 0x4242b380ab0531 0x4400489370356 0x30c0b4811d025a 0x60414c40ab80c2) (w 0x2449b8293020a 0x474061812d02d2 0x184055834500c2 0x5a45ee89368157))) (q (q (w 0xe3403080090156 0x22e2b0808a80c3 0x5da055c1b30745 0x30e033878b119a) (w 0x2bc126810b1a59 0x19c06185b90ad2 0x143c00f80fa8217 0xec4376834d0252)) (q (w 0x193c0858109092a 0xecc0ea83850562 0x1aa434886bf0656 0xc7c18c83810abe) (w 0xcf4098401f80c2 0x18407c801f01f7 0x173c149850e803f 0x42424a84930252))))) (q (q (q (q (w 0xac418f806703aa 0x173c00c83a08217 0x42c084849506ee 0xac41c1864f00ce) (w 0x1841d981d5070a 0x15a41e9410b803e 0xaac2e787490d3e 0x193c0858109092a)) (q (w 0xecc0ea83850562 0x3e200fc01f00c2 0x2fd448e40fb81f6 0x7c07d80608217) (w 0x1843278012803f 0x8d41a78c5c81f7 0x1b14144832b0572 0x2ac07d81c50d46))) (q (q (w 0x18418c82c30c9e 0x1fec1a881b281f7 0x184084801f01f6 0x3ee1618108803f) (w 0xddc022874919e1 0x2bc4fe82530abe 0x19c08484951746 0xb2c18f88d10c9e)) (q (w 0xd6c00f8319126e 0x1841cd839d0766 0xc6449b833f0176 0x2aa022c01f00c2) (w 0x193c05540af856e 0x47644289708157 0x24da055c0fb0155 0xc6402280ab0176)))) (q (q (q (w 0x7e030801f12aa 0x7a022c2430211 0x7e1c68061062a 0x18607981030505) (w 0x1d4a055c7670eb1 0x2624659875512ba 0x192c36c40fb8a7e 0x1d541058c648253)) (q (w 0x21c33141318ea6 0x606078833082d3 0xafa021c0431165 0x239438241c1874a) (w 0x33a20e2c0870382 0x247a0e6c7531b2e 0xb8c4c041d79a1e 0x7de58088b883e7))) (q (q (w 0x8f610d8db705f1 0x19cc129c28500d2 0x150c4ba832d00b2 0x2a74086891f02f2) (w 0x392404940598aae 0x25e4399876d0eb6 0x191c49e83a5010e 0x16431f83110c82)) (q (w 0x43448f81790212 0x178202cc557153a 0x155c02c81af01b6 0x3a2a02cc01f01f2) (w 0x64413542738bba 0x16642cf42838ade 0x8d4122888b04d6 0x1a8c131829b076e)))))) (q (q (q (q (q (w 0xbdc13d82850112 0x8f43838069083a 0x4140d5836f0d16 0x424096843702f2) (w 0x1a420e4089953a 0x4140d5823d0efe 0x21c399843702f2 0x22431f8641074a)) (q (w 0x1640848a9d03ae 0x7c07c898b03ee 0x30bc18e8b0a80b3 0x2c4468408980b2) (w 0x30ba044c0590112 0x155c00883490356 0x2c602c8089012e 0x2c449b8f470355))) (q (q (w 0x2404b80110aae 0x34e202cc0590112 0xc8c18240898786 0xb2c0fe822d03d2) (w 0x80c54540b18bae 0x14fc09841e9878e 0x42411387c083ef 0x39a122c0591966)) (q (w 0xef42fa8d390a82 0x42434681f681cf 0x914084818915ca 0x7cc4bc405980b2) (w 0x7de424805883e7 0xc429f868d04e1 0x31c18e810903ee 0x9aa063c31d00b2)))) (q (q (q (w 0x3a643a9820b0d12 0x42429f868d0eaa 0x1da063c0c703ee 0x39aa03bcb190ce6) (w 0x2c642ff81f9076e 0x7ac26b41f78bae 0xd1402c41eb9326 0x1e3c2114245818e)) (q (w 0xd2c48f42718852 0x91406380590513 0x2542d74299863a 0x1edc42280570b1a) (w 0x7ec116800480af 0x1bf402b87a3079a 0x69445184c1192e 0x24f41e183c70276))) (q (q (w 0x25d41888c8d152e 0xd2c48f8641035e 0x7c06d854510fa 0x31c1fb82991172) (w 0x1612280f900b2 0x1402bc1cd0aad 0x914084853f0d1a 0x9140638059013e)) (q (w 0x18ec169873c800b 0xe1c14f893d12b2 0x1c141ad819f011a 0x14fc34681c101fe) (w 0x27c0848087074a 0x16414c88b9000a 0xeba002c245018e 0x12cc07c409f85be))))) (q (q (q (q (w 0x21f40638059003e 0x914002897912ea 0x91429f868d00ae 0x1641a8898b0212) (w 0xc7c002c245018e 0x16619988b680af 0x7fc02c80770069 0x82c0f240599736)) (q (w 0x3172063cc5f0ea6 0x2e6c063419f8d3e 0x16602c81090a7e 0x67e37482f3033d) (w 0xd2c0d2c3391239 0x15c07c800500b2 0x7961a6833e80b3 0x24dc122c33b1239))) (q (q (w 0xc6402c81e50533 0x2e243624059800a 0x3fc37783b308fe 0x3fe161868f0cb6) (w 0x42214dc3190009 0x164002829f8256 0xaae18a8948854b 0x21c158c2c303c1)) (q (w 0x72c15a803a857f 0xee043868f037e 0xe1415a81e10f19 0xa0604383a50502) (w 0xa96152834d0239 0xac604382b11385 0x164002812b1269 0x1661528299054a)))) (q (q (q (w 0x1620f7c1bf03dd 0x2e6c09840598536 0x4c600280590a7e 0x786043826f03c1) (w 0x98c152c1bf0119 0x1ac1d98cf10026 0x1a94142827d00ce 0xd6c37d83b280d7)) (q (w 0x1a8c09489fc84c7 0x72c09a808d022e 0x98c00981a3037e 0x7e4101806b0cc2) (w 0x234407089ad16ea 0x24dc4aa82cb13e2 0xac405483708253 0xadc18a81090252))) (q (q (w 0xc7c49b88d113e2 0x4a63478a188153 0x1407c81310152 0x234c08440a980b2) (w 0x164002853f1736 0xad615881088263 0x2a605481310149 0x2e6c29f8d970711)) (q (w 0x1a82098c059000a 0x3cc0b588e104c2 0x2d4c2ff416b8206 0x3fc33986a50a6a) (w 0x396a07fc39304be 0x27f42cc806b0d4a 0x3fc4e1804705ca 0x5ac0d186a30d8a))))))) (q (q (q (q (q (q (w 0x4c0e581bf011a 0xb2c4d68a3904c6 0x1904468831512aa 0x286449b82b70bae) (w 0x2774061870480d7 0x1a9401d8195092e 0xdc41aa83f708ba 0xadc15880870306)) (q (w 0x30540bb40c3874a 0x286207fc0cd025e 0x7c07c806b0186 0x164054813100ae) (w 0x4cc202406b800a 0x211c40d840f07da 0x45c089830d0f46 0xa3c10940c383fa))) (q (q (w 0x30c5df89911cf2 0xb2c51c8a2f021e 0x1ac09480048187 0x4c405280a90262) (w 0x422035c29b0152 0xcdc45b40a58d1e 0x15c087c8b30153 0xd3c459405780d6)) (q (w 0x42e19e810a8253 0x2202097c06b01f2 0xea07ec0ef01fa 0x93c3b7403b86aa) (w 0x4c637686e9092e 0x30a099c3150081 0x60c323847f01fe 0x28e4249847312be)))) (q (q (q (w 0x336404780671322 0xe041d9895b1276 0x9bc34783a306b6 0x257c17289668187) (w 0xec39a85990096 0x1b141c9884b1872 0x1bb411a82af073a 0x234351826f0d1e)) (q (w 0x11fc18a81cb037e 0x1a8c36285770b66 0x6fc0e5839d011a 0x4cc19b80c30346) (w 0x16400281090d1e 0x7c035805701f2 0x1efa061c06b069e 0x814003822d04f2))) (q (q (w 0xf2440b88150fd2 0x2c641b585ff0dfe 0x24940f085d70c82 0x10c43b880dc81ff) (w 0x21c2ea85d90bb6 0x180430383a506aa 0x9ea06ec6471632 0xecc033878b0a16)) (q (w 0x9bc347801306b6 0x44c12887be8027 0x4ec09a8053022e 0x317416c84d880a7) (w 0x14c11a82b9019a 0x1bfc09886c5076e 0x175c14386a30bfe 0x72c1ce803b011a))))) (q (q (q (q (w 0x7e400981a3037e 0x3fc1fb864701ba 0x1d1c49585350a8e 0x1a3c4388c3f1a06) (w 0x246c67982d30e52 0x4b41378315123a 0xe8c0d185b48027 0x170c37983b308fe)) (q (w 0x12c201dc26f0d1e 0x16d42d8848507f2 0xf0413183a30346 0xe8c35182a480a7) (w 0xa1403383b30262 0x24940298a8b03f2 0x19d433d83710076 0xb4c00986730e8a))) (q (q (w 0x248418a891b123a 0x1449a826f0d1e 0x30c02b80f900b2 0x2472002c01f00d6) (w 0x4bc0024013867a 0xdcc0a240058536 0xee253820e803f 0x16b40dd81a11ec9)) (q (w 0x35425d84bd0dfe 0x7a42eb82cb145e 0x20d407c80050c82 0x196c031827108fe) (w 0x2adc71b83b712f2 0x7fc58c867f0cee 0x25d443e80f9025a 0xbfc41a40538042)))) (q (q (q (w 0x155c2b887811302 0x1fc4c5802100a6 0x14e084831f000a 0xb8c4bc81a70069) (w 0x7fc00282ff1302 0x262c41a887d01f2 0x42418f800500fe 0x84241405380a6)) (q (w 0x424002807f00a6 0x1dc0a5855680a7 0x1fc458c806f0ce6 0x1407c807f1316) (w 0x1dc620875280af 0xb4202cc7910ae6 0x320c02c88d101c2 0x19cc33f86771a96))) (q (q (w 0x175c0ff84b51632 0xd408e40598c82 0x4240ff805700b2 0xcfa029c0f900a6) (w 0x14e08480530042 0x3f6a02bc00d067d 0x1402b800500fe 0x14e1a680530212)) (q (w 0x1ac42d68d590fa5 0x196c37886e908fe 0x19cc33f89251662 0x1e4458c8e370146) (w 0x3e409586410042 0x31a02bc2c3000a 0xb1a02cc7910e42 0x1e8c244881b0d66)))))) (q (q (q (q (q (w 0x21c402c806b92f6 0xa5449585d71242 0x1fc48f812b0f22 0x24dc01082ff01f2) (w 0x14dc02d4059800a 0x164219872d0af6 0xa54495892110e2 0x24d449b80210f22)) (q (w 0x166002807f123e 0x2262a0867f0111 0x19cc33b8b310c41 0x8040fd83bd1752) (w 0x30c02c81668187 0x21c402b81fb0402 0x190414a892b0112 0x1e4407c80210256))) (q (q (w 0x1fc48f8935126e 0x14c1228053000a 0x8cc73c81f080a7 0x14a02bcebd0226) (w 0x69402940598696 0x140a7805380b2 0x30e029831b00b3 0x3a643a9820b1949)) (q (w 0x23443c882bd0eaa 0xca202cc0590186 0xdb416d8aa100be 0x319a02fc72f05a6) (w 0xfcc24487d902a6 0x3a546d081a08187 0x2564397836d05b6 0x21f44ba80a31126)))) (q (q (q (w 0x1432080890bae 0x368402f40a381f2 0x7ec100895906da 0x175c32080890146) (w 0x3e4019887d12ea 0x5943c3405f800a 0x28e1b68a7b1542 0x26c206ac75b12b2)) (q (w 0x2244498c6f0a6e 0x25e432387d1077a 0xbfc4c0887d01aa 0x22602f800501f2) (w 0xdd473986770185 0x20c405f83bf12f2 0x25d4066876d192e 0xde407c803310fa))) (q (q (w 0x2fe00282ff1302 0x1c44066c37512b1 0x7ec10080bf05f2 0xde41aa808903f2) (w 0x3e417f898100be 0xa440de405f800a 0x29ec6868e951b42 0x764047895906da)) (q (w 0x5d40bb818d0346 0x25e41db8aff0c8e 0x4142b8824103d6 0x25d4096805f0aae) (w 0xcc17f898110fa 0x212a02fc00501f2 0x262c02c805f0622 0xc64029800500fe))))) (q (q (q (q (w 0xc64029405980a6 0x1cfc1a3882e80bf 0x14c18c80590113 0x23e1f780a280b3) (w 0x2fe06d81af1065 0x8f206ac72f0f99 0x13e40cd840903f2 0xce44ac40dd8952)) (q (w 0xc64002807f00b2 0x1e444f840ff80a6 0xd4407f412f8c56 0xe2a02cc10900b2) (w 0x14c002807f0632 0x44c593405380b2 0x14e044805280b3 0x194c0d98293104d))) (q (q (w 0x14e02f805281ff 0x260202fc42517a5 0x532098c951017a 0x4ce4b8836d017a) (w 0x9520a2c29d0091 0x189c1f28229154a 0x140412f86b10fa6 0x89c03780630cb6)) (q (w 0x14c4c589791302 0x19042eb8005027e 0x4fc54e831f01f2 0x52e00282ff00a6) (w 0x4fc0a5831f03e5 0x230a0a5c00505fe 0x5363ac876703f2 0x1bc0ab807704be)))) (q (q (q (w 0x262c4bc87f1044e 0x14020805301f2 0x2194040407785f6 0x206029800511a2) (w 0x325c0fe80b900d5 0x3840ab8b751062 0xbfc2eb80770102 0x147aa82fb0082)) (q (w 0x2aa035c2cb01f2 0x614113806f02ae 0x104029898b0fe2 0xc3203bc2fb000a) (w 0x2e440185d912f6 0x28c0fe83570186 0xfbc5178831192e 0x270c07081570066))) (q (q (w 0x1dc095808113fa 0x2a740a58c8300d6 0x10417f8053027e 0x3e40028f5505f6) (w 0xbb45c3406b8596 0x262c03787590a6a 0x3e417d8041034e 0x39a055c31f00ef)) (q (w 0x3e432380530972 0xd5c1c78d108187 0x200c04080330172 0x320c13e87a904ae) (w 0x30c33980770156 0x17d469481f903fa 0x1ac1de8b8f034e 0xbec16580411eaa)))))))) (q (q (q (q (q (q (w 0x4fc54e810901f2 0x20d2035c053000a 0x53444b4077863e 0x1bc07080bf04be) (w 0x262c4bc87f1044e 0x14c54e8109000a 0x2e618a884a8157 0x1dc0558081017e)) (q (w 0x1ac002813f0212 0x2e3c05c883480ef 0x38430d408181f2 0x262c3f8822700de) (w 0x2e4029800501f2 0x1ac03b8b8f0102 0x42400280f9027e 0x8f40b6875680d7))) (q (q (w 0x2fc15d806919d6 0x1fc41138179050a 0x424002898b123e 0x246a03bc053153a) (w 0x207418a81f5045e 0x16d41f481b50352 0x11fc3e986271b26 0x249412f86f30d62)) (q (w 0x175c32088711166 0x1e4400685350c4a 0x14c07c82270d36 0xc6449b4081800a) (w 0x2a4c03b80810157 0x337406340818212 0x33fc459844b01b6 0x18942eb8d4b098a)))) (q (q (q (w 0x1a6c3c8800d0a6a 0xef43238053044e 0x1dc055800501f2 0x1ac08480811526) (w 0xaaa035c005027e 0x97c35889651a1a 0x14c1138005027e 0x13aa03bc5570f22)) (q (w 0xaaa040cbf30eea 0x364404089e705fe 0xc7c03b80470a26 0x1a6c4328791001a) (w 0x1ac4f88557044e 0x36084800500a6 0x16d4339847f0de5 0x150c00280531046))) (q (q (w 0x1de3418a9280d7 0x97c21286b10589 0x19d40da82a7079a 0x208c03584110ce6) (w 0x150c00280f900a6 0x21f44ba897908d6 0x1dc3f8873f0dba 0xd4a035c005027e)) (q (w 0x8ac4568081900e 0x12fc2fa89810932 0xc440718b97127a 0x1ac1fb83bd0a26) (w 0x1dc3f8810d123e 0x4fc0298975153a 0x14391810901f2 0xc7c035c00d0a86))))) (q (q (q (q (w 0x2e608680a880ef 0x30e084805304de 0x3442063c3191165 0xd4c35b822d04ba) (w 0x201c3e9862902a2 0x8ac6ac87db0fee 0x19046a582a700b6 0x104439180530bae)) (q (w 0x3e42a18cff000a 0x28c040822a81c7 0x21c44968259054e 0xbfc17d872300a6) (w 0x1441186750822 0xc6407c854319fe 0xcc33a8e8701c6 0x3e40638823017e))) (q (q (w 0x17b40618543000a 0xc5472c40818186 0x1ac03b80c30102 0x206002813f001a) (w 0x344444081271235 0x5441a9806910e6 0x91c70b81db0aee 0x21c4459892d040a)) (q (w 0xc643ed87e9100e 0x9c24c822b079a 0x17d45cb8257016e 0x1f7467f8b87097e) (w 0x19d433d828504fa 0x144c61f81f90ce6 0x2041fb83bd0fa2 0x3e409f80770186)))) (q (q (q (w 0x342a180050e46 0x424029806b04de 0x3478787a080d3 0xc1a035c0690aae) (w 0x356425387d30ec6 0x19ec153805b041e 0x175c37f8823175e 0xb2c002872301f2)) (q (w 0x44c5c98e0a80b7 0x7f41d38ac50d66 0x1d1458c85dd0bfe 0x190402d85390a8e) (w 0x3e41658a390bae 0x93413d405b800a 0x12c016842700da 0x7542c782a1053a))) (q (q (w 0x73c2e985c90092 0x6435282350572 0x140c32d81550762 0x9bc002849101fe) (w 0x36c2016c0530ca6 0x22c2e685d306f6 0x2ec14981b303a6 0x12a427b80470ca6)) (q (w 0x2e8c3b184e68097 0x27f408b83e70f32 0x270c16585d70096 0x24dc4688955000a) (w 0x33c2025c0f90042 0x1e6a03bc02110ce 0x2063298561091a 0x219c03b86a50fe9)))))) (q (q (q (q (w 0xd5402984f70102 0x2554016804b033a 0xc6400288d1062a 0x1fc1c5831f0042) (w 0x259a016c109000a 0x3a8c2bb85cd09ee 0x6cc19b835b17a6 0x14c1a78293015e)) (q (w 0x212a025c0050ca6 0xe4c0258315069e 0x12e01681090152 0x1de00280bd1239) (w 0x1403b80d31259 0x22cc18a83191236 0x57a025c04b0632 0x12c28183b106fe))) (q (q (w 0x854002802d0e46 0x12e084865300a6 0x12a03bc2b90279 0x13cc446404b863e) (w 0x22e617891e8103 0x12c01086830622 0x247a051c109005a 0x2de34180a99ac2)) (q (w 0x2f649e813112b1 0x2f400240c38692 0x30e06181aa81a7 0x28c05b80d30022) (w 0x12c3f8802d00a6 0xc446b040b7800a 0x247c21b81ac81a7 0x140c02980211a1e)))) (w 0x1c7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,52250896814489412900045337314082421482343903393508802447131328516),(1,7896026217644439642164),(2,1867902),(4,532533),(5,72844901795638525223673900),(6,125358553661537),(8,12013019161),(9,98964435533853),(10,9445818462457472614502),(11,135805861142572),(12,132507057758304),(13,14227611673),(14,16980599013),(15,314458532967777120910179377156),(16,16980516960),(18,97926090784102505085403161),(20,8892398118149148360800),(22,125358620770400),(23,138551350435885),(24,14228553793),(25,572010482681241625),(26,139093858492461),(27,596757225082672621383140450348),(28,76170886956406666973044860),(29,2150158272584653147121198188142615),(30,9445872508951535878246),(31,57179973951495),(32,12214247431),(33,626473225601252040322817818648),(34,106111328632928),(35,13423403111),(36,1076488965479981159),(37,125358621335648),(38,15369789542),(41,1867821),(42,1139548160853319900),(43,16949624520745101754493477851335122950),(44,122515942996420459395015581964159135301636),(45,310358289908658392922954021724629179244550),(46,5131982008323481636112199580434529),(47,118479416358230015506251782),(48,7859042640457881583641),(50,900803498022609028),(51,79724055724060),(52,125358553440341),(53,15302557793),(54,918813498284212253),(55,141304224686133),(56,3726656680789190877209),(57,633898146676459638310974324833),(58,116558434132033),(59,1153054011529412652),(60,3837386676579804274711),(61,9335106463470297022591),(62,37480722275692616723480620),(63,125352849408065),(64,64382384259443911017250948),(66,100067638255670),(67,132507191197798),(68,12885925933),(69,138551351476276),(70,11678236816),(71,7933005245046042615863),(72,237703832053142425012367704084),(73,9076870068534930620518),(75,5704785945),(76,53332622934033),(77,39216850799899130851231053662316036140),(78,968391031161602144),(79,887308644407984260),(80,941364485729394785),(81,125358621253728),(82,17248559230),(83,8560230599291517042833),(84,105565196886068),(85,138551418126388),(86,445704660241359649037070352436),(87,9445602264927420383260),(88,3800484175185816494115),(89,1062977070777671843),(90,1058471819668267052),(91,1026937826451849312),(92,435800837621722126997912985644),(93,15301255197),(94,527422910110922177827842818073),(95,53332018438169),(96,132506923606197),(97,289953811211207502553499311004398404337689),(98,819754100241744021),(99,106113073053720),(101,954862078995406869),(102,609136625364737826013508534327),(104,83569326694424),(105,100613703082036),(106,572011034249224247),(108,77379370009135229238321248),(110,2687532474653264723161036095450345502025187353),(113,596756015566489630851212247104),(114,130857253134438),(116,8818606645399897866284),(117,9224480048271284674723),(118,1135023667216056444),(120,99515802738716),(121,117107988783132),(123,8117288052494147354652),(124,1867876),(125,1139516267297243164),(126,7859123712403906404404),(128,99515802624028),(129,117107988668444),(130,117110136283164),(132,240),(133,98964435935261),(134,435792676339368005382110019609),(135,98966248071192),(138,1139548160853377077),(140,414379000178581529),(141,139104396026049),(142,138550545711149),(143,71335183677961888196108308),(144,9076770979995400216723),(146,9224362949183414722711),(148,810731504199245848),(151,8892285512764026224724),(153,623986162479108384007203323959),(159,14228119617),(160,95668316930076),(161,8560081975006121369749),(162,1076488965278654567),(163,8412674674293616672796),(164,5132068666242405338996892368207900),(170,1085497266058829920),(172,120406926319644),(173,86871821664285),(174,70122383470058209267867673),(176,61030076661810),(177,140754468823269),(180,8892348575254779510886),(183,1058473471150161964),(184,819750800901554279),(185,17946687566265440769844575520957063214),(187,990879888884989980),(188,12148056108),(189,623992510409806742201983352877),(190,100067035111527),(191,1031444725486919776),(192,6678451021395375169564),(194,8892389095002075873333),(195,138550612819992),(196,1139543209023619116),(197,1085493418573504608),(199,4888650044669473167813821923639392),(200,121510733455388),(201,1130515666857607233),(202,9261337509270549151846),(203,83571407069208),(204,42540367076656357704712202592598343777),(207,348491185451052776855128222026636205211700),(213,959366238377967644),(214,7969952806075401338908),(217,106113677393948),(220,7859123712403637174300),(224,9445858998150035914854),(225,1085477469681352776),(226,5192915902912300551024341989245025),(227,106113677860892),(228,105565397712948),(230,9445872513898264395840),(232,572025879535558743),(235,138551351476288),(242,16911867949),(243,7971289056390106629433195319312388),(245,990909029164687508),(247,106114550341660),(251,544757999263849746767484346469),(259,8892299034559366611040),(260,11074297900),(263,1783483732595408962),(264,8449568162991462678572),(266,16174686252),(267,99516876365868),(268,15369281580),(269,12148039828),(272,139104127590444),(273,125906229436460),(274,8707894651364685422636),(275,139104396091436),(277,123315045836205289259089986),(280,9445858996502446194784),(283,11208515686),(284,11745419366),(285,1126025815219691622),(286,7084364966006908551232),(287,75566756128536620809830496),(289,1085473621524922464),(290,98964435533869),(291,118479416344720868509450246),(292,547234787291456600406026403937),(293,1139543212245663925),(296,1805968741356404742),(297,4787124090147267136224735529369628),(301,9298122883533953269857),(303,77380144857966262360735788),(304,96218744381484),(306,9224444023324233981996),(307,16107700404),(309,1053962173263904920),(310,117112149811348),(311,132504104607788),(313,170159130148033020083452654315839990841348),(314,810731501515186228),(315,130307497607292),(318,1062946280492531756),(319,8707655929794820931628),(320,5111786262984765279475649523130413),(321,8634071639124593541148),(322,1062946280089681964),(324,864790088796971037),(326,42540367076656659825509152104693678176),(330,9445872508950461972532),(332,138550545121325),(335,16980123750),(339,2576175536713696786917350842056710),(340,8892375604548789895212),(342,596759038729728511355871690889),(346,9298028277155251404872),(347,12953460780),(351,1085478024067924070),(352,5192893615759615162255549444726960),(354,69827377872958),(358,68723973513269),(359,9335137994716009373749),(371,16949421726364764853336067889973862406),(373,8892393620597372223599),(375,1135037412856004652),(376,1139543212245155942),(382,1026930678283706420),(383,69825498636343),(384,29319661241959791401836564),(385,77379369959565393478533216),(390,119989614136321549866778630),(393,1085478024067784800),(402,15638241382),(403,130307497500716),(405,122610244370528),(415,138546787033133),(416,125908377215129),(426,16175145062),(428,70125556787483128968052839),(430,83571205996568),(431,1153060609605763100),(432,69826371133531),(434,572024229798092847),(435,77379333097628834548940896),(436,1338795032119645340191328261160964),(437,486445941273698309),(442,74357498213433237096063031),(444,16577650790),(446,106115691372688),(453,105561438552128),(454,2072672),(456,860287596064129151),(459,1135012671293653037),(463,139103590645804),(466,16576921702),(467,32039855012065095822385156),(468,986405426651365472),(471,108312768168068),(472,1085498365570457696),(474,124805442584708),(476,105565196886080),(484,11953868503918762827780),(485,2028481146727829771642927361236998),(486,1769972933713297474),(495,116561655931021),(500,179226167279687),(501,179227241021511),(502,179227241136199),(504,14362935495),(505,1806001730732261442),(513,11602029736067659326807038243826720089420366741510),(516,7969952822025367494789),(517,117108257234972),(520,68726255427661),(521,262470491963644309505084358662),(522,5192893616968504065860734058627220),(524,71939535862261624540905574),(530,14462819345579271913478),(534,70124191539250145991589913),(538,544517586435401577992574348369483201396754),(539,105561505398813),(543,30529029805961730265759748),(544,130307900350508),(545,120407396073604),(546,76169410870062912071499861),(548,131407411134566),(552,490949539156009030),(554,8449599694788474732692),(562,1807988108997664309254),(568,2576128490155725788161253572739078),(570,8892375604550803300396),(572,990910129816936596),(574,7121163857117447626796),(579,633898146676441606318398906385),(584,132505178546272),(586,132505178087520),(587,941364485729419361),(592,131403384602726),(595,119989208389033215431745559),(603,32039854998554296940249104),(611,1139548160517644384),(612,8707894648615906992292),(624,65289853454955023696666717),(625,959382731254562860),(628,172884213834880818874759836638673818034182),(630,596758434119136663959630045286),(638,119311441666144),(641,119311307448416),(642,119311307055200),(648,977398780306587745),(653,128657491853511),(654,5071211539049734932918414081597588),(657,596752086557575833826491629593),(662,999917329072070758),(664,74357018553099709329178777),(669,572010485097168925),(678,1031442526463664276),(680,168796006615221842187011064880922290601988),(681,9298240007368015970349),(683,14228652116),(684,121510732496924),(686,968391031363149926),(689,139103053717600),(690,572025878730129458),(691,141303418437728),(696,139103053717532),(698,140751716122676),(700,1908838),(702,954862085438341149),(704,98966314598452),(705,3984951630217771130905),(708,95043827653611322221783010143458772674279773407772690),(711,122610245099616),(712,1085493418036633764),(713,122610244640864),(716,122610245099646),(718,16980484301),(720,626473225859677627685494882348),(721,8449514106052240539692),(723,1157563658806485089),(724,1031442525658071142),(738,1153054011127627820),(743,9445732885816805687392),(745,9445723876418527690848),(750,170159130148033020083452654309792408453124),(751,65289853261284844677865541),(754,1031441426146426982),(757,129757741342822),(763,77380587633865029775368294),(765,9445818464106740031590),(766,21103563402291030823589724152878120964),(776,1062975419294990380),(782,69822679752751),(793,1062975419631042662),(794,1139536613565079654),(798,1085478024403689568),(804,132507057823788),(805,16577650814),(806,1085497267937640550),(808,16846250110),(809,141303418986592),(816,16846119038),(824,14757800630218742456341),(828,8781695138458540515430),(832,132506519912492),(837,99516742271020),(838,141304224686206),(839,141303418986622),(845,1139543211641413676),(847,132507192090750),(849,132507191599230),(850,1085497816954929196),(853,8707894644215712358444),(854,8560320691627646812204),(860,11602029736067659326807039755094706603395811319814),(862,1085493416425209900),(865,8191322758109136601190),(867,1153060609002873052),(868,125907235553324),(869,1080995317913337983),(870,1157557058515492961),(878,1157563655585259617),(879,9445818464107208949804),(880,1108016365586137190),(881,1135012671293751341),(892,1139527813981954144),(896,138550545227821),(898,9445859000902036996222),(907,8560081973354974461996),(910,139103589679148),(911,138551351476269),(920,116556621840429),(928,12080128045),(934,16980484331),(936,552179290609664534924084453440),(944,77380144857964065217855693),(947,9335106465118758109212),(950,7084364964907463475228),(956,986407079945338908),(957,7859177755599165718556),(958,986407079945338976),(960,990910129816936476),(962,132506520682540),(964,9445818464106740031689),(971,139101107290208),(972,495452590436966473),(973,5192893615759578259755803716927584),(975,1085493418573504556),(976,116561185243188),(978,954862085438341165),(980,14647012050793696116740),(981,14794586003383372529668),(983,8892303531561588949088),(984,1071982619825324134),(985,1031448573777617060),(993,15052948535398095282194),(995,864790092890767405),(1001,60480052568134),(1003,8117540287063193305236),(1007,9445818464106739187756),(1009,3252517),(1010,3285285),(1012,3350821),(1013,12282167320),(1015,887262458610425876),(1016,105563317854232),(1017,7896161326732772384852),(1020,963886881375977558),(1021,1085473625820364896),(1024,3219773),(1027,3350845),(1028,4685864840329091760153),(1029,129757741351014),(1033,3252549),(1034,3285317),(1038,3252551),(1040,99517748903980),(1041,69827377856604),(1042,954873085051469896),(1044,5192893612737263701714228334493792),(1046,117112149655684),(1047,138551350525997),(1055,61026586763311),(1056,869282697402032181),(1057,125908377215139),(1060,16913006637),(1061,100059853537308),(1063,128105185050676),(1066,1139543212245663788),(1068,138546787033117),(1070,117660630548566),(1078,9335183025764078002324),(1085,16174686366),(1098,74356870965626973914816608),(1100,970583377773463007312172228614),(1102,954868686333870134),(1103,9335083949869669720108),(1104,8449581680389965390002),(1108,108312969625746),(1109,1062975420436652134),(1110,65289927305007551975219255),(1117,16913399873),(1118,729666712316706840),(1124,77380144830940816575168608),(1130,1031441424804110380),(1136,1134996176338190460),(1139,5192841618348624176098336503431264),(1153,9445872497404179644460),(1161,9224389968582357172326),(1177,3837359656632313913361),(1190,9335160512713541959782),(1192,572004985391734809),(1211,1053962173800874068),(1224,34088551882774),(1227,1130522268021588116),(1235,619044377030187124733630783666),(1237,125909316288644),(1239,572025879401242653),(1247,563003834994483255),(1252,1139543212245614645),(1260,130307496837164),(1264,1031445275377049801),(1276,490945691066671136),(1302,109959551975489),(1303,30240126828564),(1308,454892702778204165),(1319,563003286043754525),(1324,75318694191126),(1333,572010485164728352),(1341,69825297080375),(1344,89070240825402),(1349,56631627382820),(1353,10268180532),(1355,436895897662758932),(1358,11878793260),(1359,463924643527991334),(1360,69822948237334),(1361,47834460618772),(1368,1153060609002872996),(1370,8560320698775009566884),(1372,572025879535296567),(1374,98960409002013),(1378,207996898847158477818741964804),(1385,423386199433338905),(1387,76168968148188647481917488),(1393,38387896264766051968630826),(1401,563003285440069652),(1407,125357748953229),(1408,138551351255104),(1411,1085497817693896828),(1413,83571272851480),(1416,8707908163813708046537),(1418,572024230066839646),(1420,59380540940324),(1427,1825629815405912092242252031639556),(1429,64684172866369764771504180),(1437,8449581680390569140357),(1438,1062978720045375689),(1439,1085496718383685828),(1447,1044961022799683717),(1453,1139531116543770772),(1457,414377898519330841),(1462,752158319288533062),(1467,1130533264211648676),(1474,108308070047764),(1475,454914145604149268),(1483,50583374045252),(1485,141304224292990),(1486,50583374045204),(1495,68726658211932),(1499,105561505398829),(1503,30240126844950),(1511,105014568083506),(1513,69827377741886),(1514,71335183677961896250147016),(1520,47834460635158),(1521,67626139820100),(1522,1135012671427887157),(1524,1085496718383685796),(1525,132506923606180),(1527,3800421139085892444185),(1530,55529229951005),(1532,105561505398837),(1535,9224480051020600803506),(1556,14610226646838981910546),(1559,16912908353),(1567,563017030879158357),(1574,572025879401341013),(1588,2576128492272046993798200480104454),(1591,3837377677628094578708),(1607,139103993372892),(1619,8707894647516260761732),(1625,141304223744064),(1629,141304224292960),(1634,37480722275692617059024940),(1636,2147688455),(1638,12214853699),(1643,1135007169977524287),(1656,1135035763589218428),(1657,32439284260889),(1663,6174711875),(1666,68725584339012),(1670,69826370822199),(1671,16913006645),(1672,4686022466316049661978),(1679,486447590608248900),(1687,9224480046622621212819),(1695,572024229194113079),(1696,1022435876964696212),(1701,57181517660167),(1708,38387305919409498479984711),(1710,138546988941435),(1712,98964435640372),(1730,954846687443263509),(1739,140754468692181),(1744,69825498669118),(1756,887268507200036962),(1758,563003286043729945),(1762,563003285574426644),(1765,1112507869512106132),(1766,1031449121452834983),(1770,3579060210200169652249),(1785,12952485940),(1787,12953034797),(1793,563003285104205849),(1797,69827377872990),(1798,8449599696438547390597),(1812,1112518865903722660),(1824,9445872506202085826686),(1825,72846488526425624830746772),(1834,106115086336028),(1836,106115086336052),(1838,995386233062858777),(1852,436889297707253777),(1853,9445818464106941358256),(1854,8449599694786998206597),(1859,50583239335955),(1866,69822948237350),(1878,391847256401567769),(1884,9335106465120168443968),(1885,8634067138275356352716),(1886,30239120105491),(1893,1044931881579372553),(1901,572011034249224245),(1914,1053968221517553861),(1919,1053963823134769180),(1927,116556621840437),(1931,540388671385284996306840201641253796888580),(1935,1053962173263577112),(1948,138551351476348),(1955,138546787131421),(1963,1153060609002873033),(1973,117659824472129),(1974,138550545227805),(1976,3837386685926861209608),(1985,436899745752399889),(2029,105557411668013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2479771 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdac28b8453074d 0x1bac33987470bfe 0xd8c16286b10d66 0x175c39180851a7e) (w 0x39e00280f90c82 0x39c07fc3490359 0x12d410380e301cf 0x12441fb8053042a)) (q (w 0x2562071c65b0a06 0x144c0893d12a2 0x12d402980e6824f 0x2141b1815c81cf) (w 0x3fc042c7f110ba 0x28c071812701ce 0xfdc24885030cb6 0x42410a87f1016e))) (q (q (w 0xb4002804b00a6 0x2de0108b008147 0xc7448f834f028d 0x38e051804b005a) (w 0x2b2073c349028d 0x2b62c0892d06c6 0x28c01680e701c5 0x7e45b6825481c7)) (q (w 0x39e2eb86411516 0x12c05b831d1ac1 0xb60518109005a 0xb40c2877d0a35) (w 0x39c38b83af01de 0xf941db83cf07ae 0x196c031863d0f5e 0x12c051850501c6)))) (q (q (q (w 0x14c00280f9042a 0x4cc4aa402d8212 0x3cc08188e08097 0x2de1a484368147) (w 0x247a071c1c31381 0x4fc21b4085810a 0x4fc1c58005005a 0x2fd2073c02d000a)) (q (w 0x2ec54940ef866a 0x3fe002802d027e 0x3bc093c38d126d 0x1c449240ef81f2) (w 0x153c07c834f1166 0x1c4189882280e3 0x3bc084854f000a 0x39c18c80e701fe))) (q (q (w 0x39e18c80e680e3 0x1c4077c02113dd 0x39c2be40ff805a 0x1c401680ff13e2) (w 0x3434089858880e3 0x25446798aa114f6 0x14f407fc95901cf 0xe2c208872312ea)) (q (w 0xc7444e87f101f2 0xb40388005027e 0x1484688412b8632 0x95c4ac8a7b01ce) (w 0x4ac3a3867304fa 0x2a740bc8975113a 0x3e41c584110e46 0xb409f831d0fe2))))) (q (q (q (q (w 0x1418c807100a6 0x127c2a8412b8622 0x130c0fe8203093a 0x270c32383bd18de) (w 0x229c339845702aa 0xe42098c021135a 0x173c15186a50b26 0x38c24883b102aa)) (q (w 0x3e429a81310b06 0x6cc18a83a3000a 0x9bc18f835d01c2 0x4c602980710ca6) (w 0x196c2e983670581 0x27f407184fd0922 0x3840108119170e 0x194c18f835d0262))) (q (q (w 0x3e4084812704de 0x1c40d980530256 0x3414073891c81c7 0x1ac41d88925077a) (w 0xd6c4598411058a 0x2c1d18921063e 0x424425826f0ca6 0x4ac07c802d027e)) (q (w 0x1c8c03881b300a6 0x2e18a800501c6 0x14016813f0716 0x4fc00583b880e3) (w 0x14038812b005a 0x85c08082f88017 0xb400580ee80e3 0x194c787857481c7)))) (q (q (q (w 0x38c4f8855713de 0x1a4005c00b005a 0x15ec123402d896a 0x19ec402880107e6) (w 0x3e44118baf06a6 0x14391800b00a6 0x40c07988bc80d3 0x39e035800a81c7)) (q (w 0xc6418f810f11a1 0x21b40a487d681df 0x43e20585710a0e 0x2d6c26b870b0b41) (w 0x5dc07b810f15fe 0x15c402981c70816 0x1ae077800b00d6 0x23142b8869b119d))) (q (q (w 0x14c01680ef00d6 0x10fc56285fe80d7 0x7a077c02d01f2 0x4d44c88137036a) (w 0x14077801f8226 0x1eac21a40ef8016 0xb478789f081ef 0x3ba087c02d0f42)) (q (w 0x22644c840ef83fa 0x33c08983cd026a 0x2ebc33d8001054e 0xcdc39180531046) (w 0x1400582cb1472 0x3bc139411981f2 0x14e42a387450bba 0x2c51c80330232)))))) (q (q (q (q (q (w 0x3be165800501f2 0x44c02b83731321 0x15e0058005000e 0x208c5d7867b0001) (w 0x2c19b872300a6 0x3da000c0f9000a 0x9cc21f81fd061a 0x429c85470e8a)) (q (w 0xbfc01680ef00ae 0x2c1658a390066 0x28ba02bc0f9000a 0x208c00085f9019e) (w 0x3e400282cb1472 0x10d440a83c881df 0x33c21f8f170c0a 0x28e417f802d145e))) (q (q (w 0x3e4002800b0596 0x1bfc00f8b26819f 0x33c0fe82ed0be6 0xcc17f8723005a) (w 0x1400582cb1472 0x151c3a280f90c8e 0x2c02b80ef0a72 0x39e41178412803f)) (q (w 0x19ec0898ebd094a 0xcc4118baf0002 0x1bfc016805b1472 0x1c8c07c800b0bae) (w 0x104a000c2cb000a 0x39e411785ab162a 0x2c9c0898ebd026a 0x1d1458c85dd03fa)))) (q (q (q (w 0x1bfc00085390a8e 0x7c2eb864100b6 0xbfc01982cb1472 0x2c39180f9005a) (w 0x1044258001800a 0x13a200fc06b0726 0x343474a8a7b0522 0x1a402bc0050016)) (q (w 0xf2202dc0f9175e 0x176468f86010056 0x200c402881307e6 0x30a2015c02d01f2) (w 0x5840898d11094e 0x343455080570cca 0xcc391802d05a6 0xb1202bc0050016))) (q (q (w 0x24cc12884250d6a 0xac40e83f307da 0xd4c40188051002 0x2c01982ff00a6) (w 0x9c09d402b800a 0xaa067c023004f 0x14e402b85470e8a 0x1bfa015c00b00b6)) (q (w 0x81400381df0f86 0xb402983c90c0a 0x16ac02f400781f2 0x17e0058005036a) (w 0x17c01280cf0c09 0x1f8c1f985d9000e 0x201440088071026 0xb402983531006))))) (q (q (q (q (w 0x151c00282ff0e46 0x2c02d853900ae 0x1e07c802b0c8e 0xae25386710269) (w 0x16c29c80571be5 0xe4c035801f0016 0x2a2c011813880af 0xb41f4802500f2)) (q (w 0x1904002800b05fe 0x9c545402381f2 0x1ea401183c100a2 0xac37f82d505ae) (w 0xf34409881d00be 0x1c8c01683f3041e 0x3e42eb800505fe 0x8e00585470a72))) (q (q (w 0x8141a987e51009 0xdac3138d0d03c6 0x19d43598ae31632 0x175c002872300a6) (w 0xea013c0f90c82 0xdb455089bf1b42 0x8c41180690cf6 0xb402b85d7004e)) (q (w 0x3e4035801f0726 0x21c2013c0050016 0x9c72a403b8632 0x83a00fc01f0076) (w 0x180478b84510cbe 0x191c2ed81dd07ca 0x15dc4e185fd09ea 0x368441f81110226)))) (q (q (q (w 0x3a545508a7b011e 0x25c4397836d1a1a 0x12a4453802d06f2 0xb2c51c82ff13fa) (w 0xc6449b80050016 0x3e4087801f12aa 0x368402c402780d6 0xdb455080d50162)) (q (w 0x175c016800b000a 0x229c013897101f2 0x2c1658a3905fe 0x255418c8937000a) (w 0xc5403580f9003e 0x24b42968924803f 0x4242b8869a804f 0x2c029800d0077))) (q (q (w 0x6e2006c01f0e7e 0x3334002401f820a 0x256a02bc00d00a3 0x15c1878921059a) (w 0xec00689ad001a 0xb4006899500a6 0x105457f80e8801b 0x9c08284e303d6)) (q (w 0x1ac40e88e0b0aee 0x14c03b82150dbe 0xb400685570016 0x14c03b8283000a) (w 0x19cc016800d0aae 0x449e403b825a 0x24f2000c0090082 0xfb4499840308e2))))))) (q (q (q (q (q (q (w 0xd8401f820f103a 0x11fc16281d10eca 0xd5436f86f10d62 0x1c8c0058053042a) (w 0xec07c8647000a 0x3e433a867b0002 0x262a01dc673001a 0x246a01fc00500fe)) (q (w 0xc74358891f1572 0x2c36e80530dbe 0x343c006803f000a 0x19cc084803b0fe2) (w 0xfc002800b0dba 0x1c49e403b801a 0x1e006800110fa 0x214291848708c9))) (q (q (w 0x14084821506aa 0xb42ab800b00a6 0x18743588cc9025a 0xd8c0198ad7058a) (w 0x6dc00881ab1236 0x14c0968001000e 0x2c36e802d0aae 0xec006803f000a)) (q (w 0x5cc1458398800f 0x34fc1db85ab058a 0x208c29c854709c2 0x24b427d855d05fa) (w 0x247c48d836305fe 0x3e40168557063a 0x3401f87230016 0x1c3f88d0f000a)))) (q (q (q (w 0x1e01d8005001a 0x2a74082817904a5 0xb42ab8053123e 0x119201dc00d0ce6) (w 0x8c0198ad71f06 0x440d5891b06c6 0x46a5803b06ca 0xb42ab8053025a)) (q (w 0x175c00287230016 0xfc33a80070c82 0x3e0a019c0f9001a 0x2f4c1b28c690e8a) (w 0xc7448d887106c6 0x1c391800b0076 0xfc07c867b0cea 0x1400680330fe2))) (q (q (w 0x1f4c6ac8e0a8077 0x14c4bc825f0d62 0x19d433980050016 0x26a020c0f90cf6) (w 0x12a427d804107ee 0x2f9454e82ff1302 0x1fc4205803b0012 0x155c02981090066)) (q (w 0x1400586dd005a 0x3401f8673000e 0x208c29a81f68067 0xb42ab891f020a) (w 0x1904006803f000a 0x1acc162403b81f2 0x246c43883630046 0x14c00888230356))))) (q (q (q (q (w 0xfc002802d0aae 0x1c019803b001a 0x208c6dc84e08047 0x1fc418e80ad09f6) (w 0xb42ab803b0046 0x3401f87230016 0x1c32085d7000a 0x177a011c03301f2)) (q (w 0xbfc4c085ff09f6 0xd0c41187f1127a 0xb42ab80230002 0x3401f800b000a) (w 0x3e400386410bae 0x1c340d540018066 0x1bc113891f0eae 0x15c403f89030d9a))) (q (q (w 0x14c00280010e7e 0xb400685570016 0x34c00681c88003 0x343c006803f0002) (w 0x1bc0e44007801a 0x15c403f89030d9a 0x1400080070e7e 0x342ab800b00a6)) (q (w 0x6ac4904001805a 0x14c0cb80090022 0x44ba802d0aae 0xc74003c005001a) (w 0xb2c18b893e8047 0x1c01189210aca 0xeac1d6897500fe 0x6002800d0002)))) (q (q (q (w 0x29ac2bb8319004d 0x152400281af1b7a 0x3962003c0010016 0x19d46648dbd0d72) (w 0x1c2da88230902 0x1c8c07c80c7035e 0x40058549000a 0x4ec06b8204800f)) (q (w 0x18a404a860303ba 0x146ac84b7004a 0x3e42eb802d00a6 0x204c0058001035e) (w 0x1ae411587e9041e 0x6bc2da8a4f0a76 0x352c00085490e46 0x190400285d70016))) (q (q (w 0x19ec72c80c701f2 0x3e400388230cea 0x40058549000a 0x405b802d0f42) (w 0x1c055898a800f 0x4243c88294800f 0x8e18c8007001b 0x14c03e8cc513f1)) (q (w 0x40d780050a76 0x34344ac40258016 0x1cfc012865f004f 0x1ac40134025800a) (w 0x14c11380050dd6 0x9c22f80a0804f 0x2a741138355050a 0x17400580531312)))))) (q (q (q (q (q (w 0x2c49e82ff1302 0x10b406e4027800a 0x2c00081af0cb6 0xce029817901f2) (w 0x1bfc313875f0609 0xac10281df03ba 0x14c10783f30fc6 0x1429d82ff005a)) (q (w 0x175c0058001035e 0x2b8a015c0f90c82 0x25e41dd802b0e56 0x9f412b817d0066) (w 0x89c58c836b0bfe 0x26044c48a9d004a 0x14005893d05fe 0x175c48f805302f2))) (q (q (w 0x5e401380f90c82 0x1fc40038053123e 0x27ba005c0050046 0x2c2ab892b025e) (w 0x1e003873f005a 0x4187810b126d 0x32005c00701f2 0x724003800b061e)) (q (w 0xc3c2ab400b800e 0x2c4958007005a 0x2ec0004007805a 0xd3c42c4007800e) (w 0x418e810a8017 0x1c18e893701f2 0x1c18e800c8047 0xc7448f400d8046)))) (q (q (q (w 0x2006c007001a 0xc7c0034023866a 0x1c0118958800f 0x1fa003c0e7001a) (w 0x600280010692 0x360008051000d 0xeac0028edb12b5 0x341878921075a)) (q (w 0x6000800712ea 0x1a0400040058be2 0x1c19d8df2800f 0x1af4084400d8212) (w 0x4417c40238002 0x2d3c10e823d004b 0x9e000804d064a 0x8c01383510209))) (q (q (w 0x9a011c00d0152 0x11242a94027820a 0x184c04983db010e 0x134192821d1016) (w 0xeba015c001074a 0x19842558d2f01d6 0x1b24356816f04d6 0xe940268325169e)) (q (w 0x2862016c0010446 0x9a019c0010d7a 0x9e019898b068a 0xfc41ed81931225) (w 0x87401586130bca 0xae000804d064a 0x8c49b80ab004d 0x434089348047))))) (q (q (q (q (w 0x1fc40164027848a 0x184c170809e805b 0xc945a7821d0056 0x22e40168001009a) (w 0x9c006831d0fe2 0xdd44b8400d8046 0x340c38936804f 0x1964000400d8046)) (q (w 0xae1ea80008047 0x2016c3d10001 0x1a4c0004033843a 0xfe32b80008077) (w 0x2020c6490001 0x179c000405188ea 0x15e2f4800080a7 0x202cc6170001))) (q (q (w 0x1834000405b8c1e 0x17e1ee800080bb 0x2034c60b0001 0xc9c000406b87b6) (w 0x1e634a800080ef 0x203ec6550001 0x834000407f843e 0x2563098000810b)) (q (w 0x204dc4410001 0x168c000409f8d0e 0x2a65bb80008143 0x2055c6150001) (w 0x1b1c00040ad8552 0x2de64780008163 0x205dcb110001 0x2ac400040c78496)))) (q (q (q (w 0x34e55a8000819f 0x206ace290001 0x329c00040d7960e 0x39e59e800081bb) (w 0x2074c9d90001 0x3bd400040eb93c2 0x3de264800081df 0x207ccb3b0001)) (q (w 0x2cc000410b9c86 0x43e70680008167 0x2089cbe90001 0x2284000411997aa) (w 0x4b63cf80008257 0x2097c7850001 0x1e24000413182de 0x4d64d380008267))) (q (q (w 0x209bc5c50001 0x1934000413990aa 0x4f62d480008277 0xf2a0a3c5e50001) (w 0x1af40004149800a 0x53631980008297 0x20a7c5f70001 0x13400041518bd6)) (q (w 0x54e4058000809b 0x20abc6e10001 0xbc4000415f8f62 0x59631a800082c3) (w 0x20b3cf570001 0x47c000416b967e 0x16002884e823f 0x20b6c4550001)))))))) (q (q (q (q (q (q (q (w 0x5400040c18182 0x5be20c8000802b 0x20b9c7b30001 0x394000417582fe) (w 0x15602a800081cb 0x20bbc7df0001 0x1d84000411b8236 0x7600e800082ff)) (q (w 0x20b1c1630001 0x253400041839156 0x61e4218000830b 0x20bdc17b0001) (w 0x1b24000418d9392 0x66e1cf80008327 0x205ac0b50001 0x1ab4000419d8a3a))) (q (q (w 0x68e2fd80008343 0x20d2c2250001 0x18440004017802e 0x6a638e8000834f) (w 0x20d5c2210001 0x227c00041ad8432 0x6de1088000836b 0x20dcc54d0001)) (q (w 0xdc00041bb9192 0x6f61a08000806f 0x20dfc23b0001 0x1aac00041c391aa) (w 0x7265f58000838f 0x20e5ce7d0001 0x62c00041cf84ee 0x74616780008317)))) (q (q (q (w 0x20e9c5910001 0x26ac00040398072 0xf601e800083ab 0x202000cdcd0001) (w 0x1dc055408181ea 0x202055c0ef04d6 0x1c0844081820e 0x41c1a6800c820f)) (q (w 0x41c19f800c83b3 0x92407541db83b2 0x5642cc853281d7 0x6443bc84430a22) (w 0x4220eec82d0cc2 0x1cfc0ec403f807e 0xebc267868a83b3 0x6ac00e81c30eae))) (q (q (w 0x76c0b0810883bf 0x4414f891e82c3 0x13400e892d1226 0x12d417f80350066) (w 0x78401a891a83c3 0x1fc20f0c033096a 0x6a40b081e1053e 0x1d3475d416183b6)) (q (w 0x60c0ba850302ca 0x5841c641658ac6 0x3a40c1416183b6 0x73c33082808353) (w 0x6a4004898b1432 0xfc20d4c3f70306 0x1c1404981cf0b32 0xd540d1819500e6))))) (q (q (q (q (w 0x13450c868f010e 0x262c0b081a9074a 0x1ce0ec800d0012 0x262c03982431431) (w 0x5840ec800d0012 0x6940ef81b480e7 0xbd406241a38356 0x12ac5ad818503da)) (q (w 0xac0c18147039e 0x51e346803c818b 0xe940ec80c50212 0x262a039c16100e6) (w 0x24083834d062a 0x6fa006c00d00e6 0x36039800d003a 0x422039c0330275))) (q (q (w 0x39607280c5810e 0x55a09dc3170019 0x1bc01e41578472 0x5862b8819a807b) (w 0x50e36582970285 0x24720c1c29f03b5 0x1ea0c2c91b115a 0x1b340a78d9702c6)) (q (w 0xc742bc8185007a 0x3ac2548183003a 0x3ae0ed800d09f6 0x340de803d04cd) (w 0x76c07580030306 0x16743a6807a81d7 0x3418e80ea80f7 0x13bc091815a81d7)))) (q (q (q (w 0x131c03d858f0a66 0x741bc84a90f02 0x76c37c85050ac6 0x2140a14123801a) (w 0x1df4221816f046e 0x15e40068505088e 0x544454805c810b 0x15e4042807b02a6)) (q (w 0x43c01086f9009a 0xfc400685630a0a 0x76c07581650246 0x6f4006407b8306) (w 0x3ae2b88780810b 0x2140a3818304cd 0x3418e81db00f6 0x6b40a9400d8276))) (q (q (w 0x2161ef828480f7 0x49427740ad815a 0x382c6ae410f8b36 0x1ac429985770eca) (w 0x1fc1d786790192 0x54c0a8805d0232 0x1c5421d800d0af2 0x1761bc804d095e)) (q (w 0x4441a68bbf12a9 0x46409e86c30452 0xa64006804d0af2 0x10ec257805d0a5e) (w 0xd3412d405d80f6 0x1ec02e80c98006 0x174020810880bb 0x24ac62689368233)))))) (q (q (q (q (q (w 0x49601389548247 0xde41aa8123069a 0x19cc08c80c90aa6 0x111c21d804d00ba) (w 0x15e4092405d801a 0x3241bc8299069a 0x3a208cc04d00f6 0x13140fc83b702f6)) (q (w 0x27c446880e116c6 0x46433981231046 0x10ec006805d0a6a 0xd5449a405d888e) (w 0x246c1bc804d06ea 0xc7c02e4119923a 0x4660f2811880bb 0x6b415b8085034d))) (q (q (w 0x150c4bb4085801a 0x1dc04d82ef1046 0x174006807b0ce6 0x174064811900bb) (w 0x1ce039810880bb 0x1cc4028409b80ba 0x30fc2ba85a706aa 0xba4006804d0e46)) (q (w 0x26e04d867300ba 0xde40268355004d 0x9e04d89550212 0x150c411867300e5) (w 0x343f9825b0137 0x1ea013c05d004e 0x1c8c1a68c3f0ce6 0x155c617898b123e)))) (q (q (q (w 0x26c2ab405d801a 0x262a02ec05d001a 0x9c02e807b827e 0x17614f8027801a) (w 0xde402685790199 0xc449e82ff1302 0x42202ec00d00ba 0x17404dc04d018e)) (q (w 0x1cc40034027804e 0x344f88109001a 0xd3c0f7847c80bb 0x57c5e781c0818f) (w 0x1a3c1618e7b032a 0xb2c0848579010e 0x64a066c1070532 0x24b42a18b97076e))) (q (q (w 0x12840ab4119926e 0x3841804123874a 0x31c4fe831f11a2 0x24a08cc1230232) (w 0xad41fb83f1018a 0x13408c8299069a 0x1740668579074a 0xd34063405d804e)) (q (w 0x1744a489551236 0x17600680270246 0x522016c02d00b1 0xa7c02e40939baa) (w 0x2f8c61f405d8632 0x16c1db86730a86 0x15e40d680c5812a 0x155c026898b069a))))) (q (q (q (q (w 0x1740068031123e 0x6340b481c4818f 0xe9402681091966 0x34018891f003a) (w 0xf601e8108819b 0x34018891f019a 0x9e02e8027018e 0x155c02680c501d9)) (q (w 0x15e4019831d001a 0x9a02ec02700ba 0xb9a013c05d0136 0x24440d80df03ce) (w 0x2f842c3837307d6 0x126c08b8ad302ba 0x174047892c80bb 0x3449583f71166))) (q (q (w 0xc7c39188711242 0x247449b83930af2 0xd74404897080bb 0x1e6c27e834d13fa) (w 0x12440aa81370032 0xb2c2bc81090ca6 0x17602e891a811f 0x23c4a4884112a9)) (q (w 0x9c0d9831f00ba 0x13b412a405d801a 0x18c248863d042a 0x65c45d81ad0082) (w 0x15e448f8397012e 0x174687800d0aae 0xafc084405d804e 0x343c045405d80ba)))) (q (q (q (w 0x24b202ec05d00c7 0xdb40ae837506f2 0x13448d88b3123a 0x23e6fb81068117) (w 0x25c40848333000d 0xc7c2bc808b011e 0x1c38f8106800f 0x22e13a891e800f)) (q (w 0x424043856702ed 0x21c2b3828c811f 0x424048c3a5009a 0x159c0bf8194812f) (w 0x42404dc04d010e 0x26c0484097812e 0x17400380968123 0x1bc2003c0270af2))) (q (q (w 0x194c248826f0082 0x19cc042405d8212 0x153c013805d1046 0x341a4891f1256) (w 0x1c49b83510af2 0x1160138044810b 0x9c0228397011d 0xd2c0834045810a)) (q (w 0x2b2003c045000e 0x540c740458082 0x159c04884910266 0x56026808706aa) (w 0x25d428a854b01fd 0x22ec3f8826b088a 0x21240a5831d0262 0x15e404a84630ce6))))))) (q (q (q (q (q (q (w 0x1c8c0398033009a 0x2272026c00d0aae 0x3418c804d063a 0x422026c007004e) (w 0xba42ab85750ca6 0x340398673135e 0x1360038027009a 0x34026831900f5)) (q (w 0x3c44104007800e 0x6043b6404d85c2 0x1c00a810880e7 0x741af4007804e) (w 0xe3400340159976 0x15f44f84007804e 0x1ee18a8006804f 0x216006807503ae))) (q (q (w 0xc5c04280e5000d 0xc440034085800e 0x39740a64085810a 0x3f6c00e81ab0eae) (w 0xf40068557010a 0x247c00380850fd6 0xc5c006807b0062 0x1e0038311000e)) (q (w 0x7c07983371501 0x6440b681030146 0x1c0c384871117fe 0x6b406981a10262) (w 0x20b2006c1870046 0xf60b684d700fe 0x7c0dc80030149 0x474006834d030e)))) (q (q (q (w 0xac01e401f801a 0xd34122403d830e 0x66203fc00d00f7 0x32477f80e70cd6) (w 0x1fc05181b9007a 0x360068187003e 0x28c01e8191039d 0x3438180bb00fe)) (q (w 0x3618a81870046 0x1c24388805317fd 0x3618c800c803f 0x6b401180770059) (w 0x27c4787892a805b 0xda2006c319001a 0xc241838099045a 0x13c427581110aee))) (q (q (w 0x103449680df0932 0x2e5c57984bf0836 0x3540be83b70142 0x30fc339827d00b2) (w 0x24741698e870e52 0x8c48d88711166 0x1c2a18cff035a 0xf615b83930172)) (q (w 0x9a4050829d0559 0x4bc020827d02fa 0x42400381ad0046 0x106c0874077888e) (w 0x27f429a80a1011a 0x13140be826100ce 0x9f414280dd1546 0x10400b83b70152))))) (q (q (q (q (w 0x1c00781ad025e 0x38415b80770212 0x105c375810880ef 0x164337817d0142) (w 0x1dc1778cf104fa 0xb401e88d1126e 0x1c01182b7035a 0x37dc08e400d801a)) (q (w 0xed2006c315001a 0x134388805700e2 0x3c408081d4805b 0x3201ec2f9018a) (w 0x372c0ce400d8632 0x102c085816b132e 0x13603e802b0a0e 0x172006c31f0019))) (q (q (w 0x3414c805d8046 0x1de020815480e3 0x34038834d00b9 0x12415187fa80bb) (w 0x35c04f85cf0656 0x194c0aa83b10032 0x6cc50c80070922 0x3618c800d00ba)) (q (w 0x34009c34f0025 0x75401981728033 0x12a420481b901ea 0x24a02ec01909f2) (w 0x259449d895b10f2 0xcf445b4071867a 0xc3c02e800d00e2 0x5244f840198032)))) (q (q (q (w 0x24dc42c800c80bb 0x17427c812a80e3 0x8c187803912aa 0x26b445384db001a) (w 0x6600c88d100e2 0x11fc08b8a5906b1 0xd3c701892d1236 0x4a4003802b035e)) (q (w 0x8c0068019062a 0x32c5ce892c8047 0x371201cc549069e 0xe445988c71b0a) (w 0x3400c8023004e 0xd2c09681088033 0x27c2011c937001a 0x23440068023017e))) (q (q (w 0x6618f83190032 0x141c015807d006d 0x341a880768047 0x122006c1090032) (w 0x3403840198542 0x1e440b3400d8632 0x3c7a006c109001a 0x743ab80b70b3a)) (q (w 0x17608d81088073 0xac2b8810503d5 0x70c0e381d480e3 0x95203bc1ab0346) (w 0x9f4033817d00ca 0x4bc0d6828500be 0x1c161800d0082 0x24d4002824500cb)))))) (q (q (q (q (q (w 0x9f40e4814480cf 0x11fc02081ad0dd6 0x22cc0338e0306a2 0x1c49a82c3000a) (w 0x192002c937063e 0x14084803f03ca 0x1618f80050016 0x6b4084803f0089)) (q (w 0x1e94005c00d056e 0xc5402e800513e2 0x15c104805a800b 0x15e25a800a808b) (w 0x24dc1228005800a 0x19c0f2800480cf 0x194005400580ba 0x42402ec03f0017))) (q (q (w 0x1a8c00080a680cb 0x684374805b092e 0x10401f81ad026e 0x9c084868f04de) (w 0xc54006800500ca 0x9e14c800180ae 0xc7c01381e50001 0x2e6c01d87528003)) (q (w 0x424000801d000a 0x2bc1be800a8003 0x4dc24a803f063e 0x42400080058ca6) (w 0x9fc007806c8017 0xc540be82a102e2 0x1254203804f04aa 0x1ba40dd83b708fe)))) (q (q (q (w 0xfc0978137035a 0x1c13780410ca6 0x344e18645001f 0x9e00381090042) (w 0x2494322800f0009 0x160038109001a 0x14005834f004d 0x3c02e40058002)) (q (w 0x191418a82450002 0x1c084800d124a 0x172002c005069a 0x24dc4b88a190666) (w 0x2e0008005002a 0x14093834b004d 0xc7c18a800b0002 0x6400340018632))) (q (q (w 0x24940048978800b 0x4190400b8002 0x3e0008f38801b 0x7448f806f0399) (w 0x43200cc001002b 0xec08a4027842a 0x15e007804f803a 0x1ba424b80830091)) (q (w 0x854096806b0392 0x10409b812f035a 0x1f1a02ec007007e 0x1ec02e40658002) (w 0x4033c73f0dba 0x3dc47658a9e80db 0xebc2ea889510ba 0x1141db805f00b6))))) (q (q (q (q (w 0x4bc00b81ad042a 0x2c32280470082 0x4003803f0316 0x1c0400087c70017) (w 0x1b439f800d0016 0x5600a800e801b 0x582036c001001a 0x1b43a08009157a)) (q (w 0x9a004c00d001e 0xe2a006c05700ca 0x1d4045800d17f2 0x43f880090aae) (w 0x1740008bb68013 0x36000873f0dba 0x414013c03305f1 0x2400683490022))) (q (q (w 0x152006c0010fe2 0x400e80c11d72 0x400680091316 0x1dc36e805c801b) (w 0xcc01240578002 0x941a28104804b 0x243f8800d00ae 0xc4405e400d8002)) (q (w 0x343f8818b0012 0xc4406140258002 0x44006818b0012 0xd1c00087f1004a) (w 0xc440254025804a 0x62c01280210012 0x105c24b400d801a 0x124002808304aa)))) (q (q (q (w 0x85409b86e908b2 0x1c01f8041025e 0x140008088800b 0x1b7400480330182) (w 0x152002c0010e7e 0x2fc000801d0ece 0x155c3f880090182 0x3400280ed00ea)) (q (w 0xb402840058002 0xb603982f8804b 0x1d40028bb70715 0x2401f8025001a) (w 0x2e1409740098002 0x241a8854f01b6 0x141c587f10aae 0x424000800d00ea))) (q (q (w 0x9b403484d6800b 0x4142b882f90eae 0xcac2994009803a 0x7540c881dd02b2) (w 0x3bc3bd87090e1e 0x4c4022805b00be 0xfc0d6812f025a 0x44c48041000a)) (q (w 0x14d40c68d0e801b 0xedc48f80e1098a 0x262401f812f004a 0x445c800d0aae) (w 0x960008436801b 0x32cc0c481d1033d 0x6844c482150082 0x12600081ad007e))))))))) (q (q (q (q (q (q (w 0x9ac02480251315 0x3400281a10262 0x9600081ad007e 0x2a5c262854f0715) (w 0xedc012855701b6 0x344c488b9025e 0x62400c400d8002 0x32cc2b880b08033)) (q (w 0x1441780011312 0x732012c001001a 0xd444c5801d1966 0x1400680250002) (w 0x21ec0a08302804b 0x14c08f40498566 0x63401d85350ece 0x247c032800f01c2))) (q (q (w 0xf2025c0011312 0xcc4c580c50e22 0x401f804b01f6 0x22e40068289007b) (w 0x40128557000a 0xcc3f780588097 0xec06d803f0096 0x155c01e83511316)) (q (w 0x1445c800d004a 0x12201dc0011312 0x504414403d8ace 0x9ac351832b01b2) (w 0x1bc40dd86ef013e 0x142b38491007a 0x84371403d8002 0x156413540218002)))) (q (q (q (w 0xf6000803d03a6 0x16c05987110059 0x239a016c0010066 0x159c35186d30282) (w 0x1fe2014c0050052 0x8fc118893d17de 0x1e413586610052 0xf44128751005a)) (q (w 0xfc01080c10066 0x942ab800d1172 0x2624002803b0ace 0xe2c1a88001000e) (w 0x36000800d0076 0x2d40408d410155 0xac0ba8503036e 0x772010c00102f2))) (q (q (w 0x11402f80ef00c2 0x6b4097812d0226 0x1040068005007e 0x772012c00104ce) (w 0x72402f80ef01c6 0x6b4097812d008a 0x940208005007e 0xc82012c00104ce)) (q (w 0x9413380010016 0xd24006400b8002 0x3dc09a400b8016 0x39040d6812f002e) (w 0x14133868d0162 0x7402180110356 0x2c0078001001a 0x7600683470017))))) (q (q (q (q (w 0x99c012c68d0161 0x7400780050ae2 0xd14006400f8002 0x34018800b001e) (w 0x3400880270017 0x32007c00b020a 0x772008c00f1616 0xe40e580710436)) (q (w 0x4446885710012 0x2c0028105001e 0x2c03b8f468013 0xd14004800d0692) (w 0x3ab2004c00d0012 0x464b8895519ae 0x760068349001d 0x27f400683110021))) (q (q (w 0x740028047013a 0x2c03b80090042 0x3c0068345000e 0x3c00480d0801f) (w 0x6c5854009801a 0x33a007c00d0012 0x3b401988cf0d1a 0x6c0058005001e)) (q (w 0x160008009001a 0x2600080670211 0x992005c0010771 0xebc077869f0ca2) (w 0x3e4090877909aa 0x10432584a909f6 0x1c0028023008e 0x4240118a2c801b)))) (q (q (q (w 0xbac3cc400f800a 0x16c1ff85d508fe 0x85409781ad076e 0xf9c3228041007e) (w 0x3dac0078011800e 0x2c0048109001a 0x2c1a3800b0692 0x24009840a8013)) (q (w 0xc740024009800a 0x2622004c0090017 0x247c4c58571031a 0x27f2006c0010012) (w 0x44c77f80110f02 0x5844e1803f035a 0x14133804d0012 0x2cac012400f8002))) (q (q (w 0x340758571031a 0xbc49b400d800a 0x24133800f001a 0x17400c400d8002) (w 0x2448f898b00de 0x13ec298400f8002 0x1ac00f801113fa 0x5c09781ad00b6)) (q (w 0x2407489c3007e 0x41338023008e 0x92003c007000a 0x3f42ad84790006) (w 0x4e4022806b003e 0xc5c01f8017025e 0x1c133800901d2 0x4da001c001000a)))))) (q (q (q (w 0x1bc29a85b508fe 0x6c40038003031a 0x4133800d001e 0x99c00480148007) (w 0x3400183450002 0x72407740038016 0xc2828037035a 0x40eb4007800a)) (q (w 0x158c01a819a8013 0x247c00184b50012 0x1c7c00340098002 0xc13383a9007e) (w 0xc3cb8001000a 0x3db400440078002 0x1e5c00280070816 0xe00580010006))) (w 0x247a002c00100c5 0x4240028031009e 0x580030002 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h93 h94 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3599,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,Z4147,Z883,Z883⟩,(R (R Z1840 u44 44) u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z320 71),Z3912,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1126 u94 94),Z2022,Z2773⟩,⟨⟨Z483,Z4003,Z483,Z483⟩,Z1355,Z2258,(R u121 Z2935 121)⟩,⟨⟨(R u7 Z716 7),Z4071,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1586,Z2389,Z3263⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,Z907,Z1866,Z2607⟩,⟨⟨(R u71 Z364 71),Z3930,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1174 71),(R u57 Z2076 57),Z2797⟩,⟨⟨Z523,Z4020,Z523,Z523⟩,(R (R u92 Z1443 92) u124 124),(R u37 Z2291 37),Z3105⟩,⟨⟨Z754,Z4091,Z754,Z754⟩,(R u92 Z1651 92),Z2432,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3746,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 (R u84 Z998 84) 92),(R u101 Z1896 101),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z415 65),Z3949,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1225 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2837⟩,⟨⟨(R u92 Z584 92),Z4037,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u30 Z1512 30),Z2340,Z3166⟩,⟨⟨Z788,(R Z4110 u56 56),Z788,Z788⟩,Z1728,Z2470,Z3386⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3866,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1050,(R u101 Z1936 101),(R u37 Z2712 37)⟩,⟨⟨Z456,Z3967,Z456,Z456⟩,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2899⟩,⟨⟨(R u30 Z664 30),(R Z4054 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,Z1559,Z2366,Z3227⟩,⟨⟨(R u1 Z821 1),Z4129,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1761,(R u57 Z2506 57),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3609,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z891 84),Z4152,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1845,Z2573⟩,⟨⟨(R u71 Z330 71),Z3916,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),(R Z2035 u56 56),Z2781⟩,⟨⟨Z487,Z4007,Z487,Z487⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2267,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z725 7),(R Z4075 u56 56),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1598,Z2404,Z3298⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,Z917,Z1870,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z368 71),Z3936,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1184,(R u121 Z2093 121),Z2802⟩,⟨⟨Z540,Z4024,Z540,Z540⟩,(R Z1473 u157 157),(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨⟨Z765,(R Z4095 u56 56),Z765,Z765⟩,(R u37 (R u1 Z1672 1) 37),Z2437,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R u84 Z1004 84) 92),(R u101 (R Z1904 u69 69) 101),Z2674⟩,⟨⟨(R u65 Z430 65),Z3953,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1235,Z2148,Z2850⟩,⟨⟨(R u92 Z591 92),Z4041,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u30 Z1516 30),Z2345,Z3186⟩,⟨⟨Z797,Z4115,Z797,Z797⟩,Z1734,Z2482,Z3413⟩⟩,⟨⟨⟨Z290,Z3897,Z290,Z290⟩,(R (R Z1075 u69 69) u93 93),(R u101 Z1940 101),(R u101 Z2729 101)⟩,⟨⟨Z461,Z3971,Z461,Z461⟩,Z1288,Z2201,Z2907⟩,⟨⟨Z683,(R Z4058 u93 93),Z683,Z683⟩,Z1564,Z2370,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z833 u145 145),Z4133,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1787,(R u121 Z2523 121),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4157,Z897,Z897⟩,Z1852,Z2590⟩,⟨⟨(R u7 Z339 7),Z3922,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),Z2054,Z2788⟩,⟨⟨Z493,Z4011,Z493,Z493⟩,(R u92 (R u84 Z1422 84) 92),(R Z2274 u124 124),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z739 71),Z4080,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1605 u93 93),Z2411,Z3305⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z938 u20 20),(R u37 Z1880 37),Z2639⟩,⟨⟨Z387,Z3941,Z387,Z387⟩,(R u84 Z1213 84),(R u121 Z2106 121),Z2806⟩,⟨⟨Z548,Z4028,Z548,Z548⟩,(R u30 Z1504 30),(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨⟨Z774,Z4102,Z774,Z774⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3327⟩⟩,⟨⟨⟨Z156,Z3810,Z156,Z156⟩,(R u92 (R u84 Z1014 84) 92),(R u37 Z1908 37),(R u84 Z2680 84)⟩,⟨⟨Z444,Z3958,Z444,Z444⟩,(R u57 Z1245 57),(R Z2164 u122 122),Z2887⟩,⟨⟨(R Z621 u5 5),Z4045,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1520 30),Z2353,(R Z3205 u122 122)⟩,⟨⟨Z802,Z4119,Z802,Z802⟩,Z1750,Z2486,Z3427⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3903,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u30 Z1087 30),(R u37 (R u7 Z1971 7) 37),Z2748⟩,⟨⟨Z472,Z3975,Z472,Z472⟩,(R u92 Z1316 92),Z2220,Z2911⟩,⟨⟨(R Z701 u94 94),(R Z4063 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1569,Z2374,Z3255⟩,⟨⟨(R u65 Z851 65),Z4138,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1813,Z2541,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),(R Z4163 u56 56),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1858,Z2594⟩,⟨⟨(R u7 Z343 7),Z3926,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),Z2064,Z2793⟩,⟨⟨Z509,Z4016,Z509,Z509⟩,(R u92 (R u84 Z1431 84) 92),(R u37 Z2281 37),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z746 71),Z4087,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2420,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z950 84),(R u101 Z1890 101),Z2644⟩,⟨⟨(R u1 Z398 1),Z3945,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1220 84),Z2124,(R Z2829 u56 56)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4033,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u30 Z1508 30),Z2332,(R u121 Z3137 121)⟩,⟨⟨Z778,Z4106,Z778,Z778⟩,Z1723,Z2463,Z3359⟩⟩,⟨⟨⟨Z182,Z3823,Z182,Z182⟩,Z1028,(R u101 Z1932 101),(R u84 Z2689 84)⟩,⟨⟨Z452,Z3963,Z452,Z452⟩,(R u57 Z1253 57),(R Z2169 u122 122),Z2891⟩,⟨⟨Z632,(R Z4050 u93 93),Z632,Z632⟩,(R u30 Z1525 30),Z2359,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z809,Z4123,Z809,Z809⟩,Z1754,(R u57 Z2493 57),Z3446⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3907 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1121,(R u101 (R u71 Z1997 71) 101),Z2762⟩,⟨⟨Z478,Z3999,Z478,Z478⟩,(R (R Z1339 u94 94) u122 122),Z2251,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z707 7),Z4067,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1577,Z2383,Z3259⟩,⟨⟨Z864,Z4142,Z864,Z864⟩,Z1819,Z2554,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3601,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z4148,Z884,Z884⟩,(R (R Z1842 u44 44) u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z321 71),Z3913,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1127 u94 94),Z2026,(R Z2776 u56 56)⟩,⟨⟨Z484,Z4004,Z484,Z484⟩,Z1358,Z2260,(R u121 Z2936 121)⟩,⟨⟨(R u7 Z720 7),Z4072,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1588,Z2392,Z3292⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,Z908,Z1867,Z2613⟩,⟨⟨(R u71 Z365 71),(R Z3931 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1175 71),(R u57 Z2080 57),Z2798⟩,⟨⟨Z526,Z4021,Z526,Z526⟩,(R u30 Z1449 30),(R Z2299 u173 173),(R u57 Z3106 57)⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,(R Z1656 u94 94),Z2433,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z999 84),(R u101 Z1898 101),Z2650⟩,⟨⟨(R u65 Z418 65),Z3950,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1226 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2839⟩,⟨⟨(R u92 Z586 92),Z4038,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u30 Z1513 30),Z2341,(R u30 Z3167 30)⟩,⟨⟨Z791,Z4112,Z791,Z791⟩,Z1729,Z2472,Z3388⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3868,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1053,(R u101 Z1937 101),(R u37 Z2714 37)⟩,⟨⟨Z458,Z3968,Z458,Z458⟩,(R u121 Z1276 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2900⟩,⟨⟨(R u30 Z668 30),(R Z4055 u93 93),(R u30 Z668 30),(R u30 Z668 30)⟩,Z1560,Z2367,Z3231⟩,⟨⟨(R u1 Z823 1),Z4130,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1763,Z2511,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),Z4153,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1846,Z2586⟩,⟨⟨(R u71 Z332 71),Z3919,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1139 7),Z2049,Z2783⟩,⟨⟨Z488,Z4008,Z488,Z488⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2270 u124 124),(R u121 Z2940 121)⟩,⟨⟨(R Z728 u143 143),Z4077,(R Z728 u143 143),(R Z728 u143 143)⟩,(R Z1600 u93 93),Z2406,Z3299⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,Z928,(R u37 Z1873 37),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z369 71),Z3937,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1196,(R u121 Z2096 121),Z2803⟩,⟨⟨Z544,Z4025,Z544,Z544⟩,(R u30 Z1501 30),(R u101 Z2311 101),(R u57 Z3116 57)⟩,⟨⟨Z768,(R Z4096 u56 56),Z768,Z768⟩,(R u37 (R u1 Z1677 1) 37),Z2439,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u84 Z1005 84) 92),Z1905,Z2676⟩,⟨⟨Z436,Z3954,Z436,Z436⟩,(R u57 Z1239 57),Z2156,Z2856⟩,⟨⟨Z594,Z4042,Z594,Z594⟩,(R u30 Z1517 30),Z2346,Z3187⟩,⟨⟨Z798,Z4116,Z798,Z798⟩,Z1735,Z2483,Z3417⟩⟩,⟨⟨⟨Z293,Z3898,Z293,Z293⟩,Z1076,(R u101 Z1941 101),(R u101 Z2734 101)⟩,⟨⟨Z465,Z3972,Z465,Z465⟩,(R u30 Z1293 30),Z2217,Z2908⟩,⟨⟨Z689,(R Z4059 u93 93),Z689,Z689⟩,Z1565,Z2371,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u65 Z843 65),Z4134,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1788,(R u121 Z2525 121),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R Z4158 u56 56),Z899,Z899⟩,Z1853,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3923,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1149 7),Z2056,Z2790⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,(R u92 Z1423 92),(R Z2275 u124 124),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z740 71),Z4083,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1606,Z2412,Z3306⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z940 u20 20),(R u37 Z1885 37),Z2641⟩,⟨⟨(R u1 Z389 1),Z3942,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1215 84),(R u121 Z2109 121),Z2817⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,(R u30 Z1505 30),Z2325,(R u57 Z3124 57)⟩,⟨⟨Z775,Z4103,Z775,Z775⟩,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3328⟩⟩,⟨⟨⟨Z159,Z3816,Z159,Z159⟩,(R u92 (R u84 Z1016 84) 92),(R u37 Z1910 37),(R u84 Z2683 84)⟩,⟨⟨Z447,Z3959,Z447,Z447⟩,(R u57 Z1248 57),(R Z2166 u122 122),Z2888⟩,⟨⟨(R Z623 u5 5),(R Z4046 u56 56),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1521 30),Z2354,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z803,Z4120,Z803,Z803⟩,Z1751,Z2487,Z3430⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3904,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u30 Z1091 30),(R u37 (R u7 Z1973 7) 37),Z2753⟩,⟨⟨Z473,(R Z3976 u56 56),Z473,Z473⟩,(R u92 Z1317 92),Z2221,(R u57 Z2923 57)⟩,⟨⟨(R Z702 u94 94),(R Z4064 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1571,Z2375,Z3256⟩,⟨⟨(R u65 Z854 65),Z4139,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1814,Z2545,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R Z4164 u56 56),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1859,Z2601⟩,⟨⟨(R u7 Z344 7),Z3927,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),(R u57 Z2067 57),Z2794⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R u92 Z1432 92),(R u37 Z2284 37),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z748 71),Z4088,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u92 Z1637 92),Z2421,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3742,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z952 84),(R u101 Z1891 101),Z2645⟩,⟨⟨(R u1 Z401 1),Z3946,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u84 Z1221 84),Z2126,(R Z2830 u56 56)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4034 u93 93),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u30 Z1509 30),Z2333,(R u121 Z3142 121)⟩,⟨⟨Z779,Z4107,Z779,Z779⟩,Z1724,Z2465,Z3382⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3824,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1032,(R u101 Z1933 101),(R u84 Z2692 84)⟩,⟨⟨Z453,(R Z3964 u93 93),Z453,Z453⟩,(R u57 Z1254 57),Z2170,Z2893⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z4051 u93 93),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1553,Z2361,Z3211⟩,⟨⟨Z811,(R Z4124 u56 56),Z811,Z811⟩,Z1755,(R u57 Z2497 57),Z3449⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3908 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1123 u94 94),(R u101 (R u71 Z1999 71) 101),Z2770⟩,⟨⟨Z479,Z4000,Z479,Z479⟩,Z1341,Z2253,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z710 7),Z4068,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1579,Z2385,Z3260⟩,⟨⟨Z871,(R Z4143 u56 56),Z871,Z871⟩,Z1822,Z2557,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3602,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z885 u20 20),(R Z4149 u56 56),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z1843 u44 44) u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z327 71),Z3914,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1128 u94 94),Z2029,(R Z2777 u56 56)⟩,⟨⟨Z485,Z4005,Z485,Z485⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2262,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z722 7),Z4073,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1589,Z2394,Z3293⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,Z909,Z1868,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z366 71),(R Z3932 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1177,(R u57 Z2083 57),Z2799⟩,⟨⟨Z532,Z4022,Z532,Z532⟩,(R u30 Z1450 30),(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨⟨Z759,Z4093,Z759,Z759⟩,Z1659,Z2434,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u84 Z1001 84) 92),(R u101 Z1899 101),(R u60 Z2655 60)⟩,⟨⟨(R u65 Z421 65),Z3951,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u84 Z1227 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2841⟩,⟨⟨(R u92 Z588 92),Z4039,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u30 Z1514 30),Z2342,(R u30 Z3178 30)⟩,⟨⟨Z794,Z4113,Z794,Z794⟩,Z1730,Z2474,Z3390⟩⟩,⟨⟨⟨Z189,Z3895,Z189,Z189⟩,Z1056,(R u101 Z1938 101),(R u37 Z2716 37)⟩,⟨⟨Z459,Z3969,Z459,Z459⟩,(R u121 Z1277 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2903⟩,⟨⟨(R u30 Z671 30),(R Z4056 u93 93),(R u30 Z671 30),(R u30 Z671 30)⟩,Z1562,Z2368,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R u1 Z825 1),Z4131,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1765,(R u121 Z2516 121),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R Z4154 u56 56),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1848,(R Z2588 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3920,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1145 7),Z2051,Z2784⟩,⟨⟨Z490,Z4009,Z490,Z490⟩,Z1393,(R Z2272 u124 124),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z733 71),Z4078,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1601 u93 93),Z2408,Z3300⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,(R u37 Z1876 37),Z2632⟩,⟨⟨(R u71 Z370 71),Z3938,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1205 u20 20) u56 56),(R u121 Z2100 121),Z2804⟩,⟨⟨Z546,Z4026,Z546,Z546⟩,(R u30 Z1502 30),(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨⟨Z770,Z4099,Z770,Z770⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 (R u84 Z1010 84) 92),(R u37 Z1906 37),(R u84 Z2677 84)⟩,⟨⟨Z440,Z3955,Z440,Z440⟩,(R u57 Z1242 57),Z2158,Z2858⟩,⟨⟨Z599,Z4043,Z599,Z599⟩,(R u30 Z1518 30),Z2347,Z3192⟩,⟨⟨Z799,Z4117,Z799,Z799⟩,Z1737,Z2484,Z3424⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3901,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u30 Z1078 30),Z1957,(R u101 Z2736 101)⟩,⟨⟨Z467,Z3973,Z467,Z467⟩,(R u30 Z1305 30),Z2218,Z2909⟩,⟨⟨Z696,(R Z4060 u93 93),Z696,Z696⟩,Z1566,Z2372,Z3253⟩,⟨⟨(R u65 Z845 65),Z4135,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1791,(R u121 Z2529 121),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),Z4160,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1855,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3924,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),Z2057,Z2791⟩,⟨⟨Z499,(R Z4013 u56 56),Z499,Z499⟩,(R u92 (R u84 Z1425 84) 92),Z2276,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z742 71),Z4085,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1608 30),Z2414,Z3310⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z944 84),(R u37 (R Z1888 u5 5) 37),Z2642⟩,⟨⟨(R u1 Z395 1),Z3943,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1217,Z2117,Z2821⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4030 u56 56),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u30 Z1506 30),Z2329,(R u121 Z3132 121)⟩,⟨⟨Z776,Z4104,Z776,Z776⟩,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3351⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3820,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1019 84),(R u37 Z1911 37),Z2685⟩,⟨⟨Z450,Z3961,Z450,Z450⟩,(R u57 Z1250 57),(R Z2167 u122 122),Z2889⟩,⟨⟨Z626,Z4048,Z626,Z626⟩,(R u30 Z1523 30),Z2356,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z804,Z4121,Z804,Z804⟩,Z1752,Z2488,Z3443⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3905,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u30 Z1093 30),(R u37 (R u7 Z1974 7) 37),Z2758⟩,⟨⟨Z476,Z3978,Z476,Z476⟩,Z1322,Z2222,(R u57 Z2924 57)⟩,⟨⟨(R Z703 u94 94),Z4065,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1572,Z2377,Z3257⟩,⟨⟨(R u65 Z856 65),Z4140,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1817,Z2547,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3645,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z905 84),Z4167,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1862,Z2604⟩,⟨⟨(R Z360 u136 136),Z3928,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1171 71),(R u57 Z2070 57),Z2795⟩,⟨⟨Z515,(R Z4018 u93 93),Z515,Z515⟩,(R u92 (R u84 Z1434 84) 92),(R u37 Z2287 37),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z749 71),Z4089,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u92 Z1638 92),Z2424,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z88,Z3743,Z88,Z88⟩,Z958,(R u101 Z1892 101),Z2646⟩,⟨⟨(R u1 Z402 1),Z3947,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1223,Z2135,Z2833⟩,⟨⟨(R u92 Z575 92),Z4035,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u30 Z1510 30),Z2335,(R u121 Z3143 121)⟩,⟨⟨Z782,Z4108,Z782,Z782⟩,Z1726,Z2466,Z3384⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3825,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1046 u5 5),(R u101 Z1934 101),Z2700⟩,⟨⟨Z454,Z3965,Z454,Z454⟩,(R u121 Z1265 121),Z2181,Z2894⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z4052 u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1554,Z2362,Z3225⟩,⟨⟨(R u1 Z814 1),(R Z4125 u56 56),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1758,(R u57 Z2499 57),Z3469⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3909,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1124 u94 94),(R u101 (R u71 Z2000 71) 101),Z2771⟩,⟨⟨Z481,(R Z4001 u93 93),Z481,Z481⟩,Z1352,Z2254,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z713 7),Z4069,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1584,Z2386,Z3261⟩,⟨⟨Z873,Z4145,Z873,Z873⟩,Z1831,Z2560,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3604,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z4151,(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z1844 u44 44) u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z328 71),Z3915,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1129,(R Z2034 u56 56),Z2780⟩,⟨⟨Z486,Z4006,Z486,Z486⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2264,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z723 7),Z4074,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1597,Z2401,Z3294⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,Z1869,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z367 71),Z3935,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1182,Z2086,Z2801⟩,⟨⟨Z535,Z4023,Z535,Z535⟩,(R u30 Z1457 30),(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨⟨Z764,Z4094,Z764,Z764⟩,(R u37 (R u1 Z1666 1) 37),Z2435,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1002 84),(R u101 Z1901 101),(R u60 Z2661 60)⟩,⟨⟨(R u65 Z424 65),Z3952,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1228,Z2145,Z2843⟩,⟨⟨(R u92 Z589 92),Z4040,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u30 Z1515 30),Z2343,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z796,Z4114,Z796,Z796⟩,Z1732,Z2480,Z3412⟩⟩,⟨⟨⟨Z287,Z3896,Z287,Z287⟩,Z1062,(R u101 Z1939 101),(R Z2722 u181 181)⟩,⟨⟨Z460,Z3970,Z460,Z460⟩,(R Z1282 u93 93),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2906⟩,⟨⟨Z680,(R Z4057 u93 93),Z680,Z680⟩,Z1563,Z2369,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R u1 Z827 1),Z4132,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1773,(R u121 Z2519 121),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z4156,Z895,Z895⟩,Z1849,(R Z2589 u122 122)⟩,⟨⟨Z334,Z3921,Z334,Z334⟩,(R u7 Z1146 7),Z2053,Z2786⟩,⟨⟨Z491,Z4010,Z491,Z491⟩,(R u92 Z1421 92),(R Z2273 u124 124),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z736 71),Z4079,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1602 u93 93),Z2409,Z3304⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,(R u37 Z1879 37),Z2637⟩,⟨⟨Z386,Z3939,Z386,Z386⟩,Z1212,(R u121 Z2102 121),Z2805⟩,⟨⟨Z547,Z4027,Z547,Z547⟩,(R u30 Z1503 30),(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨⟨Z771,Z4100,Z771,Z771⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2457 u44 44) u176 176),Z3325⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,(R u92 (R u84 Z1011 84) 92),(R u37 Z1907 37),Z2679⟩,⟨⟨Z443,(R Z3956 u56 56),Z443,Z443⟩,(R u57 Z1244 57),Z2161,Z2886⟩,⟨⟨(R Z620 u5 5),Z4044,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1519 30),Z2348,Z3198⟩,⟨⟨Z800,Z4118,Z800,Z800⟩,Z1749,Z2485,Z3425⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3902,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u30 Z1081 30),(R u37 (R u7 Z1962 7) 37),(R u101 Z2742 101)⟩,⟨⟨Z470,Z3974,Z470,Z470⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2219,Z2910⟩,⟨⟨(R Z699 u94 94),(R (R Z4061 u56 56) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1568,Z2373,Z3254⟩,⟨⟨(R u65 Z849 65),(R Z4136 u56 56),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1799,(R u121 Z2532 121),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z902 84),Z4161,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1857,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z342 7),Z3925,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),Z2059,Z2792⟩,⟨⟨Z503,Z4015,Z503,Z503⟩,(R u92 (R u84 Z1428 84) 92),(R u37 Z2278 37),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z745 71),Z4086,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 Z1609 30),Z2418,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z947 84),(R u101 Z1889 101),Z2643⟩,⟨⟨(R u1 Z396 1),(R Z3944 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1219 84),Z2122,Z2824⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4032,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u30 Z1507 30),Z2330,(R u121 Z3136 121)⟩,⟨⟨Z777,Z4105,Z777,Z777⟩,Z1712,Z2462,Z3352⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3821,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1023,(R u37 Z1913 37),(R u84 Z2686 84)⟩,⟨⟨Z451,Z3962,Z451,Z451⟩,(R u57 Z1251 57),(R Z2168 u122 122),Z2890⟩,⟨⟨Z629,Z4049,Z629,Z629⟩,(R u30 Z1524 30),Z2358,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z805,Z4122,Z805,Z805⟩,Z1753,(R u57 Z2490 57),Z3445⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3906,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u30 Z1094 30),(R u101 (R u71 Z1988 71) 101),Z2760⟩,⟨⟨Z477,Z3979,Z477,Z477⟩,(R u92 Z1328 92),Z2250,(R u57 Z2925 57)⟩,⟨⟨(R Z704 u94 94),Z4066,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1574,Z2382,Z3258⟩,⟨⟨Z859,Z4141,Z859,Z859⟩,Z1818,Z2551,Z3525⟩⟩⟩,⟨⟨⟨⟨Z35,Z3647,Z35,Z35⟩,(R u84 Z906 84),Z1865,Z2606⟩,⟨⟨(R u71 Z362 71),Z3929,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R u57 Z2074 57),Z2796⟩,⟨⟨Z519,Z4019,Z519,Z519⟩,(R u92 (R u84 Z1437 84) 92),(R u37 Z2290 37),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z751 71),Z4090,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u92 Z1639 92),Z2430,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3745,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z969,(R u101 Z1895 101),Z2647⟩,⟨⟨(R Z410 u137 137),Z3948,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1224,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2834⟩,⟨⟨(R u92 Z580 92),Z4036,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u30 Z1511 30),Z2336,Z3158⟩,⟨⟨Z787,Z4109,Z787,Z787⟩,Z1727,Z2468,Z3385⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,(R Z1047 u5 5),(R u101 Z1935 101),(R u37 Z2703 37)⟩,⟨⟨Z455,Z3966,Z455,Z455⟩,(R u121 Z1270 121),Z2183,Z2896⟩,⟨⟨Z652,(R Z4053 u93 93),Z652,Z652⟩,Z1557,Z2365,Z3226⟩,⟨⟨(R u1 Z819 1),Z4128,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1760,(R u57 Z2503 57),Z3472⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3910,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1125,Z2011,Z2772⟩,⟨⟨Z482,Z4002,Z482,Z482⟩,Z1353,Z2256,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z714 7),Z4070,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1585,Z2388,Z3262⟩,⟨⟨Z882,Z4146,Z882,Z882⟩,(R (R Z1839 u44 44) u164 164),(R (R Z2562 u58 58) u178 178),Z3598⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
