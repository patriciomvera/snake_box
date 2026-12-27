import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2411740 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 96114251522628260181950494) (lf 132507057627309) (lf 141839281831940)) (node (lf 32437673631771) (lf 62128917192721) (lf 136905641238713) (lf 32437673631771)) (node (lf 11544101026) (lf 139103322218715) (lf 3522845) (lf 11544101026)) (node (lf 132503030833321) (lf 1071984270166999206) (lf 3187075) (lf 132503030833321))) (node (node (lf 148437157003280) (lf 175926223028256) (lf 1144046262788374702) (lf 148437157003280)) (node (lf 4228112407) (lf 22817710148) (lf 16846119099) (lf 4228112407)) (node (lf 1035923583082487970) (lf 1826911) (lf 3408193) (lf 1035923583082487970)) (node (lf 105015777091735) (lf 7047258153) (lf 125354795368476) (lf 105015777091735))) (node (node (lf 1237139) (lf 6912925767) (lf 1085498367919587504) (lf 1237139)) (node (lf 35736342732825) (lf 136903762043093) (lf 140204511707358) (lf 35736342732825)) (node (lf 1351139265060642828) (lf 1585320401457348640) (lf 3178833) (lf 1351139265060642828)) (node (lf 136901614182553) (lf 1080992019110461608) (lf 1867876) (lf 136901614182553))) (node (node (lf 100615985504407) (lf 1679437) (lf 16712114389) (lf 100615985504407)) (node (lf 123705863938193) (lf 9224371956933029675162) (lf 3211535) (lf 123705863938193)) (node (lf 62126769446959) (lf 15369789603) (lf 3506533) (lf 62126769446959)) (node (lf 16979959965) (lf 62129722662957) (lf 131955757547606) (lf 16979959965)))) (node (node (node (lf 4630618117) (lf 140200686117039) (lf 9298226494919463764140) (lf 4630618117)) (node (lf 837756402579759250) (lf 132505178579089) (lf 136905574121656) (lf 837756402579759250)) (node (lf 30239321546787) (lf 123709890928845) (lf 3375401) (lf 30239321546787)) (node (lf 132504104607913) (lf 1908841) (lf 3416479) (lf 132504104607913))) (node (node (lf 11678236816) (lf 106115691389105) (lf 62129454063665) (lf 11678236816)) (node (lf 12819112095) (lf 9003002018649834406084) (lf 25502392412) (lf 12819112095)) (node (lf 10920940892388331929608) (lf 123710025195735) (lf 3522881) (lf 10920940892388331929608)) (node (lf 828762948696850582) (lf 8121032745) (lf 1376296) (lf 828762948696850582))) (node (node (lf 14295441555) (lf 7047094341) (lf 2056437) (lf 14295441555)) (node (lf 35736342700049) (lf 136903762043033) (lf 3187075) (lf 35736342700049)) (node (lf 4228243495) (lf 123710025212121) (lf 3490133) (lf 4228243495)) (node (lf 172627486793754) (lf 16040960235) (lf 2064508) (lf 172627486793754))) (node (node (lf 819742003801809042) (lf 7315496973) (lf 1040505) (lf 819742003801809042)) (node (lf 123708011454617) (lf 53332555816989) (lf 3211543) (lf 123708011454617)) (node (lf 35737416605713) (lf 1603340847951945796) (lf 3441009) (lf 35737416605713)) (node (lf 1564735) (lf 68726792429645) (lf 131956428636256) (lf 1564735)))) (node (node (node (lf 2751602697) (lf 140200551866527) (lf 69826572574767) (lf 2751602697)) (node (lf 1279072873855819788) (lf 14430150867) (lf 17114833147) (lf 1279072873855819788)) (node (lf 100616656707747) (lf 123709890863261) (lf 3506473) (lf 100616656707747)) (node (lf 12550856883) (lf 7584161895) (lf 3539325) (lf 12550856883))) (node (node (lf 3288604689) (lf 869299194036617376) (lf 13577312605488510795824) (lf 3288604689)) (node (lf 14966579351) (lf 119311441649815) (lf 16980484317) (lf 14966579351)) (node (lf 15637815465) (lf 140202833862815) (lf 3408201) (lf 15637815465)) (node (lf 106115288719513) (lf 136905372803303) (lf 138549740404776) (lf 106115288719513))) (node (node (lf 14228357266) (lf 1477237857080344584) (lf 2056419) (lf 14228357266)) (node (lf 87046200935750735069642768) (lf 136904298930329) (lf 3350935) (lf 87046200935750735069642768)) (node (lf 12819226795) (lf 123709622460577) (lf 3440993) (lf 12819226795)) (node (lf 9224227823600260169882) (lf 1941613) (lf 126456051843126) (lf 9224227823600260169882))) (node (node (lf 153933775577110) (lf 14832738501) (lf 1040487) (lf 153933775577110)) (node (lf 1368227) (lf 68725987057749) (lf 3408153) (lf 1368227)) (node (lf 62125695639569) (lf 9003074085041039229124) (lf 3539313) (lf 62125695639569)) (node (lf 69823350956091) (lf 132507057873069) (lf 138554572243056) (lf 69823350956091)))) (node (node (node (lf 24740957921293) (lf 1581121) (lf 140203907735727) (lf 24740957921293)) (node (lf 4228128799) (lf 981902380739747986) (lf 17114816747) (lf 4228128799)) (node (lf 100617059360931) (lf 139103053652125) (lf 3178801) (lf 100617059360931)) (node (lf 12550824083) (lf 7584161893) (lf 138548666662936) (lf 12550824083))) (node (node (lf 11879587985) (lf 125908377247941) (lf 132507192107217) (lf 11879587985)) (node (lf 35736342749209) (lf 972895731106496662) (lf 8523604031) (lf 35736342749209)) (node (lf 837765199746654370) (lf 1144037465621479582) (lf 3539273) (lf 837765199746654370)) (node (lf 136901614297241) (lf 132506789388457) (lf 1572928) (lf 136901614297241))) (node (node (lf 47832447000599) (lf 1794253) (lf 1728691) (lf 47832447000599)) (node (lf 106113677910169) (lf 14967087323) (lf 3522821) (lf 106113677910169)) (node (lf 1450033) (lf 1013431976446263456) (lf 3539297) (lf 1450033)) (node (lf 16980074653) (lf 68726792478821) (lf 126458065109076) (lf 16980074653))) (node (node (lf 10268893321) (lf 62128917192781) (lf 843831) (lf 10268893321)) (node (lf 12013887651) (lf 68725987057693) (lf 3522841) (lf 12013887651)) (node (lf 132503030849709) (lf 131407277777063) (lf 3449251) (lf 132503030849709)) (node (lf 69823350956063) (lf 132507057823949) (lf 69823350956063) (lf 69823350956063))))) (node (node (node (node (lf 1335443) (lf 106115691372719) (lf 139104127590605) (lf 1335443)) (node (lf 32437539397651) (lf 12396716473473078755344) (lf 136905641107641) (lf 32437539397651)) (node (lf 15302197410) (lf 123709890977949) (lf 3440927) (lf 15302197410)) (node (lf 106114751766673) (lf 1044962122311188646) (lf 3219847) (lf 106114751766673))) (node (node (lf 1302673) (lf 1441187619047604256) (lf 1144045712696983726) (lf 1302673)) (node (lf 6375858207) (lf 186923151433796) (lf 2072701) (lf 6375858207)) (node (lf 1384489) (lf 69825498701915) (lf 3440961) (lf 1384489)) (node (lf 101717107859607) (lf 8121098345) (lf 126454307012636) (lf 101717107859607))) (node (node (lf 10403111059) (lf 179227241136199) (lf 1085498367919390896) (lf 10403111059)) (node (lf 53328528777241) (lf 119311441764505) (lf 140204511707326) (lf 53328528777241)) (node (lf 1450157) (lf 12986944728738600452128) (lf 3391829) (lf 1450157)) (node (lf 864792845495894168) (lf 1117020816129425576) (lf 1884262) (lf 864792845495894168))) (node (node (lf 118209782161559) (lf 6241787981) (lf 16980549861) (lf 118209782161559)) (node (lf 123708011454621) (lf 1810525) (lf 3260687) (lf 123708011454621)) (node (lf 35737416605737) (lf 15772475619) (lf 3539301) (lf 35737416605737)) (node (lf 105565599924380) (lf 68727060930637) (lf 136353804124246) (lf 105565599924380)))) (node (node (node (lf 1170973287317045253) (lf 140200686117023) (lf 1957999) (lf 1170973287317045253)) (node (lf 1286173) (lf 132506252353681) (lf 136905573990584) (lf 1286173)) (node (lf 30239724216359) (lf 139103322218709) (lf 3408169) (lf 30239724216359)) (node (lf 132503030800529) (lf 62129454243941) (lf 3441021) (lf 132503030800529))) (node (node (lf 1187857) (lf 106115691389089) (lf 13577312605488510992464) (lf 1187857)) (node (lf 14966595743) (lf 1761367) (lf 208915598770268) (lf 14966595743)) (node (lf 1333122667527872520) (lf 140202833862875) (lf 3547567) (lf 1333122667527872520)) (node (lf 855785096552431766) (lf 132506789404901) (lf 116559507521576) (lf 855785096552431766))) (node (node (lf 14295474323) (lf 5436383241) (lf 2007267) (lf 14295474323)) (node (lf 53328528744465) (lf 136904298930389) (lf 3195139) (lf 53328528744465)) (node (lf 11879702695) (lf 123710025212113) (lf 3244383) (lf 11879702695)) (node (lf 172627285327898) (lf 16846266603) (lf 2080894) (lf 172627285327898))) (node (node (lf 963857191877664914) (lf 14027432133) (lf 991335) (lf 963857191877664914)) (node (lf 123708011454609) (lf 68725718605909) (lf 3277079) (lf 123708011454609)) (node (lf 62126769446957) (lf 195720318353509) (lf 3457393) (lf 62126769446957)) (node (lf 35738356244535) (lf 68726792429613) (lf 131956697071716) (lf 35738356244535)))) (node (node (node (lf 2751668233) (lf 140200551833775) (lf 132507192090855) (lf 2751668233)) (node (lf 1286299) (lf 14698586323) (lf 16980599019) (lf 1286299)) (node (lf 127004935774371) (lf 139103322218653) (lf 3522857) (lf 127004935774371)) (node (lf 12282388643) (lf 8121032807) (lf 3359103) (lf 12282388643))) (node (node (lf 5436088337) (lf 1613893) (lf 13577312605488242360368) (lf 5436088337)) (node (lf 14966841503) (lf 122609976631495) (lf 1139548161054703836) (lf 14966841503)) (node (lf 8560118009301034123400) (lf 140202699612375) (lf 3424585) (lf 8560118009301034123400)) (node (lf 136902151184567) (lf 132506789404841) (lf 1409068) (lf 136902151184567))) (node (node (lf 1237015) (lf 1477237857751449608) (lf 2056403) (lf 1237015)) (node (lf 87046201075363972919820304) (lf 1008925627905638552) (lf 3416479) (lf 87046201075363972919820304)) (node (lf 12819226791) (lf 1013431976714764496) (lf 3473761) (lf 12819226791)) (node (lf 12953542813) (lf 62129722712165) (lf 138550679928886) (lf 12953542813))) (node (node (lf 153933305790472) (lf 15906480325) (lf 1040471) (lf 153933305790472)) (node (lf 1400995) (lf 53332555767837) (lf 3424537) (lf 1400995)) (node (lf 62126769446929) (lf 1892455) (lf 3375481) (lf 62126769446929)) (node (lf 35738356211759) (lf 139104127639781) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 24740957888517) (lf 35738356162593) (lf 140203773485287) (lf 24740957888517)) (node (lf 2080595991) (lf 1744981) (lf 17114816731) (lf 2080595991)) (node (lf 127005875298467) (lf 8265136760400524181660) (lf 3359035) (lf 127005875298467)) (node (lf 1499191) (lf 62129454227497) (lf 92369446043676) (lf 1499191))) (node (node (lf 14027071633) (lf 14228750533) (lf 132507192074417) (lf 14027071633)) (node (lf 53328528793625) (lf 999917878962077846) (lf 69826438225983) (lf 53328528793625)) (node (lf 1417261) (lf 1843297) (lf 3162443) (lf 1417261)) (node (lf 106115288604825) (lf 136904835899561) (lf 1736788) (lf 106115288604825))) (node (node (lf 10256777044239291965458) (lf 1925325) (lf 1126034062429536434) (lf 10256777044239291965458)) (node (lf 123705863954585) (lf 14832853203) (lf 3547567) (lf 123705863954585)) (node (lf 26941189365801) (lf 1013430876934635680) (lf 3391845) (lf 26941189365801)) (node (lf 12953428125) (lf 59930565189677) (lf 131955623329876) (lf 12953428125))) (node (node (lf 119307817394327) (lf 7584096337) (lf 712759) (lf 119307817394327)) (node (lf 15369314467) (lf 68725718556749) (lf 3195163) (lf 15369314467)) (node (lf 106114751783081) (lf 128108608413863) (lf 3473785) (lf 106114751783081)) (node (lf 34638576148527) (lf 132507057823917) (lf 34638576148527) (lf 34638576148527))))) (node (node (node (node (lf 1327250) (lf 106115691372703) (lf 139104127393965) (lf 1327250)) (node (lf 50031738724379) (lf 132506252353741) (lf 136904835801273) (lf 50031738724379)) (node (lf 15302230184) (lf 139103053766869) (lf 3178785) (lf 15302230184)) (node (lf 132503030833297) (lf 1071984270166769830) (lf 3375485) (lf 132503030833297))) (node (node (lf 1433745) (lf 175926222913568) (lf 1974385) (lf 1433745)) (node (lf 86441664369572614550798358) (lf 14832804051) (lf 208915598770268) (lf 86441664369572614550798358)) (node (lf 1333122667527872550) (lf 69825498701855) (lf 3473729) (lf 1333122667527872550)) (node (lf 855785096552530086) (lf 66528037642281) (lf 131951865233436) (lf 855785096552530086))) (node (node (lf 14161240211) (lf 1753287) (lf 1085498367650955440) (lf 14161240211)) (node (lf 35736342732817) (lf 136904298930391) (lf 140204511576254) (lf 35736342732817)) (node (lf 4228259887) (lf 1585320401457250336) (lf 3424597) (lf 4228259887)) (node (lf 1531963) (lf 7449976939) (lf 1966192) (lf 1531963))) (node (node (lf 118209782145171) (lf 5436448781) (lf 16980549845) (lf 118209782145171)) (node (lf 106113677861009) (lf 53332555817045) (lf 3326223) (lf 106113677861009)) (node (lf 26941055115281) (lf 15504007331) (lf 3285391) (lf 26941055115281)) (node (lf 138550948757660) (lf 68727060930605) (lf 138552827412566) (lf 138550948757660)))) (node (node (node (lf 22541666164741) (lf 140200551866551) (lf 69826572574827) (lf 22541666164741)) (node (lf 1279072873855819802) (lf 123159329734800) (lf 1121530463204868280) (lf 1279072873855819802)) (node (lf 56628003282983) (lf 123709890928797) (lf 3424553) (lf 56628003282983)) (node (lf 132504104607889) (lf 7047274597) (lf 3473789) (lf 132504104607889))) (node (node (lf 1140957193) (lf 12953526449) (lf 13577312605488510992432) (lf 1140957193)) (node (lf 10671579287) (lf 122610110881991) (lf 208915598770268) (lf 10671579287)) (node (lf 11342766217) (lf 140202833862871) (lf 3342663) (lf 11342766217)) (node (lf 855784546461073558) (lf 136904835916005) (lf 117659019165736) (lf 855784546461073558))) (node (node (lf 14295474329) (lf 7046995977) (lf 2007251) (lf 14295474329)) (node (lf 53330676293657) (lf 123709622493337) (lf 3227907) (lf 53330676293657)) (node (lf 12819243183) (lf 123710025179297) (lf 3277151) (lf 12819243183)) (node (lf 12819325099) (lf 16040943787) (lf 117659958689846) (lf 12819325099))) (node (node (lf 1253401) (lf 14832771277) (lf 991319) (lf 1253401)) (node (lf 7084274890716363292816) (lf 68725718605853) (lf 3326231) (lf 7084274890716363292816)) (node (lf 35737416572945) (lf 195720049893444) (lf 3482023) (lf 35737416572945)) (node (lf 35738356244527) (lf 132507057873125) (lf 136354877866086) (lf 35738356244527)))) (node (node (node (lf 92919001391241) (lf 140200551833759) (lf 140203907735787) (lf 92919001391241)) (node (lf 1319069) (lf 14698602707) (lf 16980599003) (lf 1319069)) (node (lf 100617059377319) (lf 139103053717709) (lf 3391789) (lf 100617059377319)) (node (lf 12282388627) (lf 7047274537) (lf 3383707) (lf 12282388627))) (node (node (lf 5436219409) (lf 6778691653) (lf 13577312604388730732592) (lf 5436219409)) (node (lf 1318945) (lf 999917878962176198) (lf 2089087) (lf 1318945)) (node (lf 32438747504683) (lf 140202699579551) (lf 3457353) (lf 32438747504683)) (node (lf 101717107875993) (lf 136904835915945) (lf 1490998) (lf 101717107875993))) (node (node (lf 30238247673875) (lf 1477237857751433224) (lf 2056371) (lf 30238247673875)) (node (lf 106113677910173) (lf 1117012018962530456) (lf 3482023) (lf 106113677910173)) (node (lf 16040452263) (lf 1013431976714764448) (lf 3490145) (lf 16040452263)) (node (lf 12550774941) (lf 68727060930667) (lf 138550948364346) (lf 12550774941))) (node (node (lf 1261025489527685128) (lf 15906611405) (lf 1040439) (lf 1261025489527685128)) (node (lf 11476983971) (lf 68725987057741) (lf 3473689) (lf 11476983971)) (node (lf 91882494582086001678942224) (lf 7449927751) (lf 3408249) (lf 91882494582086001678942224)) (node (lf 69823350956087) (lf 139104127639725) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 9887797112474236461060) (lf 1441187619047604256) (lf 140203773452463) (lf 9887797112474236461060)) (node (lf 4228112411) (lf 186923151433796) (lf 17114816699) (lf 4228112411)) (node (lf 127005875364007) (lf 9298167940976811278492) (lf 3277119) (lf 127005875364007)) (node (lf 34638307581975) (lf 8121032805) (lf 1277980) (lf 34638307581975))) (node (node (lf 14027202705) (lf 15302492357) (lf 132507057856721) (lf 14027202705)) (node (lf 53330676293663) (lf 999917328870719638) (lf 1720444884026638398) (lf 53330676293663)) (node (lf 26941055131661) (lf 1585320401457348688) (lf 3195211) (lf 26941055131661)) (node (lf 136902151184553) (lf 136905372803241) (lf 1753174) (lf 136902151184553))) (node (node (lf 100615582834835) (lf 1925339) (lf 16980582645) (lf 100615582834835)) (node (lf 123708011454623) (lf 16846135515) (lf 3178765) (lf 123708011454623)) (node (lf 35737416622121) (lf 15504023779) (lf 3424613) (lf 35737416622121)) (node (lf 16980123821) (lf 68726792478765) (lf 138552693194836) (lf 16980123821))) (node (node (lf 14564139161) (lf 6510223377) (lf 2039929) (lf 14564139161)) (node (lf 15369347235) (lf 68725718556701) (lf 3391773) (lf 15369347235)) (node (lf 132503030849705) (lf 131407143526599) (lf 3506553) (lf 132503030849705)) (node (lf 34638576148511) (lf 139104396091597) (lf 34638576148511) (lf 34638576148511))))) (node (node (node (node (lf 872488965) (lf 140200686117047) (lf 8855504637150434525356) (lf 872488965)) (node (lf 10404368998033204142098) (lf 123709085556881) (lf 136905574121688) (lf 10404368998033204142098)) (node (lf 1368103) (lf 139103053766813) (lf 3211553) (lf 1368103)) (node (lf 106114751733905) (lf 1071983720075411622) (lf 3391869) (lf 106114751733905))) (node (node (lf 1433759) (lf 12953575609) (lf 62129856946257) (lf 1433759)) (node (lf 10805829783) (lf 121510599237829) (lf 25502392428) (lf 10805829783)) (node (lf 1333122667058085896) (lf 12913288357382577635358) (lf 3506497) (lf 1333122667058085896)) (node (lf 855785096552530070) (lf 7584161833) (lf 139648446742556) (lf 855785096552530070))) (node (node (lf 10537345171) (lf 1884359) (lf 1085497268139327664) (lf 10537345171)) (node (lf 53330676293661) (lf 123709622509721) (lf 140203706269886) (lf 53330676293661)) (node (lf 4228243499) (lf 1585320401323032608) (lf 3473749) (lf 4228243499)) (node (lf 172627486793770) (lf 7315742763) (lf 2031736) (lf 172627486793770))) (node (node (lf 118209782210711) (lf 5167947789) (lf 16443547861) (lf 118209782210711)) (node (lf 123705863905425) (lf 68725987057755) (lf 3457297) (lf 123705863905425)) (node (lf 62125695672361) (lf 1876069) (lf 3408241) (lf 62125695672361)) (node (lf 138551351410844) (lf 62129722466349) (lf 139652339056726) (lf 138551351410844)))) (node (node (node (lf 22541666230281) (lf 140200551866543) (lf 69826572574823) (lf 22541666230281)) (node (lf 10478164982626875817996) (lf 131955422757008) (lf 136904768684216) (lf 10478164982626875817996)) (node (lf 56628540153895) (lf 139103322218701) (lf 3457321) (lf 56628540153895)) (node (lf 7084346957107568115856) (lf 57731273498665) (lf 3506557) (lf 7084346957107568115856))) (node (node (lf 3288473613) (lf 12953526433) (lf 111225344864161882050265136) (lf 3288473613)) (node (lf 12819095703) (lf 122610110881943) (lf 16980599021) (lf 12819095703)) (node (lf 101716705222823) (lf 123710025162911) (lf 3375433) (lf 101716705222823)) (node (lf 106115288719529) (lf 128108608659625) (lf 123156577386536) (lf 106115288719529))) (node (node (lf 10470228114) (lf 1477237857751449668) (lf 2007219) (lf 10470228114)) (node (lf 53330676293649) (lf 136903762026649) (lf 3252619) (lf 53330676293649)) (node (lf 16040468655) (lf 123709890961617) (lf 3408225) (lf 16040468655)) (node (lf 12819325083) (lf 9224444023324234498218) (lf 125356540198966) (lf 12819325083))) (node (node (lf 1261025489527685128) (lf 15906513101) (lf 991287) (lf 1261025489527685128)) (node (lf 8264866511433774596240) (lf 53332555767885) (lf 3375385) (lf 8264866511433774596240)) (node (lf 62126769446953) (lf 1603340847951945796) (lf 3506545) (lf 62126769446953)) (node (lf 35738356244511) (lf 139104396091627) (lf 139653412798566) (lf 35738356244511)))) (node (node (node (lf 11275468937) (lf 7084410014100092207262) (lf 140203907735783) (lf 11275468937)) (node (lf 2214846487) (lf 14430134419) (lf 16980598971) (lf 2214846487)) (node (lf 127005875314855) (lf 139103053717661) (lf 3522861) (lf 127005875314855)) (node (lf 12550824099) (lf 66528037642341) (lf 1245208) (lf 12550824099))) (node (node (lf 82209907429036952849055752) (lf 5704818693) (lf 132507192107241) (lf 82209907429036952849055752)) (node (lf 18144022470681) (lf 999917878962176150) (lf 8523735103) (lf 18144022470681)) (node (lf 58827831877675) (lf 1008928926708973726) (lf 3490121) (lf 58827831877675)) (node (lf 136901614297257) (lf 136905372803301) (lf 1523770) (lf 136901614297257))) (node (node (lf 30238650343447) (lf 181426532859980) (lf 1859763) (lf 30238650343447)) (node (lf 123705863954589) (lf 6376087579) (lf 3514795) (lf 123705863954589)) (node (lf 16040583343) (lf 1013431976714698912) (lf 3514795) (lf 16040583343)) (node (lf 16980074669) (lf 62129722712109) (lf 125358553464916) (lf 16980074669))) (node (node (lf 153933775577096) (lf 1712209) (lf 843863) (lf 153933775577096)) (node (lf 15235080355) (lf 53332555702301) (lf 3490073) (lf 15235080355)) (node (lf 106114751783085) (lf 131407277777095) (lf 3424633) (lf 106114751783085)) (node (lf 69823350956079) (lf 139104396091621) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 9887797121270329483268) (lf 175926223028272) (lf 1080995317913796782) (lf 9887797121270329483268)) (node (lf 6375596059) (lf 22817767509) (lf 16846250171) (lf 6375596059)) (node (lf 819750800968704162) (lf 9298154428528259072156) (lf 3375425) (lf 819750800968704162)) (node (lf 105015777091751) (lf 66527500738601) (lf 100066027552796) (lf 105015777091751))) (node (node (lf 1812127763) (lf 1630279) (lf 1085498367919587536) (lf 1812127763)) (node (lf 18143888220177) (lf 123709622509781) (lf 140203773386943) (lf 18143888220177)) (node (lf 1351139265060642858) (lf 12986944728738600452128) (lf 3342667) (lf 1351139265060642858)) (node (lf 136902151184537) (lf 1117024664621465828) (lf 1835104) (lf 136902151184537))) (node (node (lf 118207768879251) (lf 15705260236) (lf 16712114405) (lf 118207768879251)) (node (lf 106113677893777) (lf 14967070931) (lf 3162383) (lf 106113677893777)) (node (lf 62125695688745) (lf 15772459235) (lf 3457381) (lf 62125695688745)) (node (lf 16980123805) (lf 68727060930661) (lf 126458199326806) (lf 16980123805))) (node (node (lf 7969822190145161576584) (lf 7583965201) (lf 25233924200) (lf 7969822190145161576584)) (node (lf 15369347241) (lf 123709890978005) (lf 3490077) (lf 15369347241)) (node (lf 132504104607919) (lf 1071984270166999238) (lf 3539321) (lf 132504104607919)) (node (lf 69823216705591) (lf 139104396091565) (lf 69823216705591) (lf 69823216705591))))))
set_option maxRecDepth 524288 in
private def p2411740 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7ec2b6408388ba1722000c47b000100de26285ca80170bcc061868b04f613cc35f400188ba121c1c48013006e030c05b80bf0b7e0d6c13b800100e613d426f84750d2a12cc1e8843d0b8a059c21a400184ee004c1c4845d0002002c0ff819d0d2a12cc1e8843d0b8a059c0948435003714342b440018026142429780a504aa08dc000810b02b604a2005c0130a3615b423c824304a614e428980a50b06006c11b800a806f11740098487071201dc27884f509e613f42fc84d50aa200dc2df82f306820a8c046809f046e020c04280a508ea0c9c266854a814b04240934037802601dc27a84d909de146c279838906b60d5413b832104a6059423a8695096610f4137828f005600dc0fe81fb08f2090a01bc037010202920b2c01309aa015c01b819d024d00de2b6847909b2094c1218165003200da121c52d04851a160b584348b0715b4000458188ba15e61d884868adb04d40e3456b85f2031c046455782c20f5431b453788360d8c1e7453588ce0d7c22d4033813200ca299c3a90d0914ae24a86c489ff160c27f40218b020082005c52b0015144e29585128a2f14ac28b45038af214ca273c5570a6d00de2b6803689bf15b42b544d98ada14d2052c503014900de27380368043137c010400b89b2002a36dc1b50db518661d386188caf0c2432b46c585261b1231dc45f0c7518e623086388c63117c31846eb840e08c2271c4e30041165611a82508a37165428d46e988a20e020bcc18502f200a2373c067034d1b9622a84c48dc70b7416c84c48dc3106422146df8836130a2b2c40b0865138e2b284e28cf3105c33c86d48dbb11b423785cc8db7069c0d280610cc90b6e35d84a8840b0b6c16c82b4830f0814101802882f7061c0bd46d984260854014431f84b60c7a2bbc5770af2162c25446d784f610d22cdc44b0b351b5620b837e8da70d9422d46d187fa12ca324c1af0c911b3e15c82bb052a0ce2366c2c5056d1b2e1de848e8d9314a4110453f85f212a212bc53f04ad1b1e03a867f04491b1618282e08d870e5c360c3df0a3211fa2a2c0550a8a12a235fc551068d0156178829e8003015c02a80008d7b08d41b446bb8a8a0a7a35cc2c5091518d625386250869060e088863482ef060c0bb80288d6f030c1a34651894a157e328855e89f30f7c25344f38af213ca26dc4db09f11ad60b5865489c31384010465788a611241ad826b0551143e32b850e89ab135428746b3822e0692358c0c70cab195423f46af88921222356c4cf025514362bc850c8d57088c267c4cf0a191aa613d83468d4f0db4352c64b05411a8e03281a88d430304110461982de004c09580770a1e15b427a45438c32150a34fc55b0a151a7611a839906dd1a6e06680708d3308d41b6469785e61a4234ac4910b951a4e11a82a08d2308d4151468f80c6069a346c2c909151a2e0618689802601da343c11103491a16009847f0d0201ca341c47f00e21a062be84f78aae13da33fc4cf09e519f622f82c90c7518be1d3827b04a5169e03181a88a3b07ac25384c98c12087a087c10f072a049a0ddc45f076e12220a4c0cd0c5e129a092c0e5030e06ec11840338066049409581490042137c264850500260342100c0210402138c2b2851c8a3314642534039815600e401442398472097a2d2c41507de10fa194c329052a0ad22d0c061005105f60be80288727167c1c985a48b3f0e8c23f459b822e0e0a1c9c47f07120ea41ce83930b3616842d1835d08d211bc2d3859f0cf7105c08b83808cf31144261465d8922197233bc18d02fe00a229dc4c90a76095a33ac3c506d119ce1d4847e8a8b162c29ec5790a89103e207842a89ff14f412b44d789ae13fa269c4d30a860a82108c20f042200a2338c32d098913b60ea85b289a313b412b84d10a7d19be1f085c08cdb124c24a825e8cd7077c2e446698412082c014466781e204ca332c1150051198e22e84868b130d741b844fd8b1213f2330c215034d09ce13982710965197e24884b28cbb105c261465b88be123232cc45d0919195e26a857a8cab17f4112465387d6129a07fc0ff0b8119462b6858c8c9f04440c981a88c9b081c261464b8abe15b42a34649822a080c0d5450189b614020bdc17b0051191e21a836f0c8b159c2adc5890ab5190e07d800489f717f411144e989d2160c27d45158b121452320c3470c5318a42a1463f81fe16ca31ec1c10b8d15762bc855c8c770eb424346398582122a31bc02104ae13842c1853c8c6b06940d480af00d518ce1db84868c630eb4244462f8c120892316c5270aab155c2aa462b8682161e2c386298b12153a313c2910571189630385668c470bcc06383408b2716542c946218af215da021c0ad008601a230fc0c1044918761ae83808c370a4415a46198b1213c230bc2fd0951185617184a48a5b14b4272c02109a21392309c2f90681184606682208a93135c2a4460f8612097a306c6090441182e06682210952182629086078b12161a302c1b90c070b3c230848a8c030a2c1ab45ff877a12222fec577099f15e429144cb8122023400d80830102000600080210996160c27044cd8002133c26645fb8ada157a294c4db0a5117e62c485428bef008c0128216863f097418f45198b0e16242ba4175804205d426f85810a3117d607080d700510bde13c82f7068d17ce0f5816b043d) (q (ReplayFast.packedGroup 6 0x1d5e11d83708eab05cc11246298c520a7239ec73d0ab11d4e06782248ea30a44154474f8c8a06a23a6c35d01e303c41c1474b876a12223a4c4c109860c840f483450c5a088a3a3c32109811d16205874384f60e9c219474187c210b239fc5f9053d1cf629482248e770da439cc64b05391cde165848a8e6b1c942164733819a05bc25dc01304f60e9c03b84f509e6137c29185510866088c25d83448aa7030c03844d989b2154a398c16f00311cbe39282248e5b0d741c1472b80a60c8415b46ad8d5a0892394c6950df91c9e05e82208e4b137c29246bb85fa1aec30b47238582186a0c5c15302aa130a0bec18b02f91c8624383b1048d1c7e0d9848a815f0b1419682b50576113422982970d7219c40db80af00d11c76060861887830dcc1e045a1847a0aa2006c00d00ed04760d281a7023a16821edc3db06d51c6e0ca80048e33131422982b48c4b129c312842c8e2f182c1f587158bf61634253414987be0522389c2f10952162c29e86908e2306cc192844f034d1c3e009810e8c170fac1b5457387060dfc0aa811e8a870b1424345338542150c039450781821a22069c0d3094913ee26c854687bb05bc30f4081810202dc04643c78aba0dba0e3c2f10c1505260b78148801f0ea400740d38b1614f4151403182c60522007c5b70b2e16ec0008031043211fc2ba86070c2e167404b847f0aea181c25482fb05d60bc4253861707ba003a04bc1db0b6500c62dd84fb08fe15cc2bf85750afa14a426d860709ce12a425385b905e20bac17d87050b2a19bc31b83c7038d003e23f857f09b6144c34480970062003c095409789fe1a2428380d30a66025c344470d882a126426041c78a36071a385c36502360e02384c2fd0e0f16cc0ed859c89f713ec2dc470582da090e0648224838f1b14236846b038e07bc01082430a82004c141825280af02ec02b80748e07081c0d3470185f60f8c25244fb82de11fc27d86550afe15d406485290c0e165437fc4a709520f8c1ea82eb0c6d00062d480010b9112f625e8128800300042dd462f82de087a000c597000218bc2db46fd88c60fdc259462f88d218ba37dc28506ad1be62ad84d48c5f0ea431746f78b8a0fdc2e0462f8c5e1a5423f85750ab61be425984630ded1be623f85c50aea156c1fb86f789aa1702317c3a508fe15fc289862f0b7207742d986f582ce0062317c3a508fe15fc294816f0c5e1bce23685bc8de307ac2da46ef88f616f2376c46f0b691b1600780c900ed1afe0638220824f004c09346a585ca0d0227dc1ef01720e940b784fb08fd1a861d2816f0ca919be05c81ef044116560ae81ed043d164e2ce81e183c216ca2b6c4db03be1a2c2ce40018b5200042e4450982de033405f8224800300042e343d387a60daa0a0c2e5053d000600085ba803b050409f801d026e134629d84dc897b041c02981ac864b06cc2444269802604d61d0812a80df15b415c40018002165c22e806f0b6e16d42e281350b7206cc0dd81df091612242e0859d07120ec42e18013046a0db42b084e70a920944151824105e616f40a7c2c50b7d04d62e28135029d063e2698530829f16f422e85c5029e17040c785b302c6004c1d082350256134c285418f88ba0ffc0f084b30b3a1a54084c0c103e20424110414f87ee12cc2398694826b117409a8389076e1704009814f0b660ffc0f084b30b3a124c24a814304be16fc1428594826b117424382c50b7e033400981350b820e840a1859d03c216cc0a7c1630d5a18ba0a1c2f304d21a2a09ac21907ee12cc2288493092a1a541b8825f03e209841358221087e111c28f840b0286053c28d8593097a16cc0c781c7064a0c8c0158135026e18da1e2c55b0a6109a627882498bf21a42037c0010b2e117428485b50b7216dc12481b30b66122c24481670712077c2ce806f0b7a11dc2e183ad0cde02142e0406f85560b1403785be810b08d4352869c80df030c179801304f60d1c2ac85530a02136c26f808d012201bc21a8433007e0204042826900b60f1426845098b6e165c0b785090a46143400c469983c21672323c40307e6097a322c19503260012284c16f08ba087c11281e903e203342e586950b7e130c25984c508160f241e8832b04be100c2e0839b0a1210b2317c225043e03340f481f10b7e172c34a86708b2b0b141ad45838bf20a8a2b6c06706720ad22a5c5550add068e1c181a3057110861bf838302aa1082078c37f02aa03c408f452f82ce0f8413d86468a5b09dc1ab45098c8a1a72277c35d09b2137c21a843307a2102c1b8837f046608fc12740018002172226ac3a10d3100062db80010b8d042e19183250c6d006600980188003042c000859680330e9c0954001849216e42d985bb03be167400c8000899b077c2ce44cb89aa04aa21ec5130a7109260ee85b8846f089c261410b8b8e042c2e441ff87c21a720adc4510981042e0ad81e1021506761d0859482b7020c2db859703d606742d9815b0a4613cc23d85bd058a07ec2df41fd876212220fdc0cd0d1102fe29180cd017d067610c819b02cb070c245415b82c6087a085c5970b6e16740f580c10d42042629180bf89e61a22052c0130c5d00662db859d08f6006204fc321098900662de82c50b7e004c06182f300ee13bc27884f509e6146c27e85f909aa154404882a3068e006412480a50996) (ReplayFast.packedGroup 6 0x172241bc39d0b8120d623185c0826705f409941a7836a018c32281a6809b01342ce483385e61a62418c59d009a16ea417c3650b8520b60eb85b2871f0e3c305460d8c1a14fa415c49708ca116a414c277068d1a9619186a48f4b0ef43d247398aaa15f2332c66503550db611a873906d9209e11a84d2904b058c1124011802204aa11dc271047517f62fe847e847708ec3c841a9836a045c08583b5035110861d68420904711740fe48218592171a25dc0cd0b52171421384ba903f1edc2e547ed88ca1fb240ec57708fd00f623183f70079206e19a84c68dbf126436f40e58092001206cc0e501b200a240cc4c1055a0dfa0c0c3b3030109ce24d8333098100f61d58791087e1104139803d051907ce0f98161043d205e22f8632902b102c2ef48138922130a3e5c1170e9f06d43a746db887e00f422045e78db21b6a08ec6d90239177e0b7874286fb0b2408b87e1089e1f2a0d4c383070a115c0d4805d06f9011e023800485870b0c3b4437b8762123a161c2c306f619143e544738bce11c423985de9023166c12f480f89221302374c41707661ba2406c3b3082e0e12374c6e90f1d17b620d8363070d016e04d805a8bc7178c235846d0bbd178e2f184770bd917ae1d1839d0bd5202e15f82390ea1201e231830f100d20262338315100f100c32f4805882e1e3a401c041009d20062ba847e8fff05bc28747fd89b607ea3b2c449089e1d923f5c2c50fd51fee36c84c509860cd420c80288ff30b141968247056917be1d882450da910de21b864c8bcf17bc23b85e68fef05ac3c447f5833e0e0a3f9c41707011fc600981288fdf068431347ed86161f9a00dc01b02510a9e153837106be097a3f5c32d0569173623c85cc8cf319e420b819f0709173623b85cc80d301a415a47e9893a065c36947e7855209cc11e47e588ba150a3f1c45d09151f861da87da89d30f84043c39b06d5016e01f808709d2016a3efc45f076e150a34fc69f0e611f7634f836c897318ac25484b90c19098e1a0826306890ac60db874b091e113c15847db836e1232219c43304451ad606686b48eab033c3aa47d982d60f9431247d78f3e15d2069c23507be034a219c72508650f161e282508fab156c35e468d837e1a323e9c609094d1f4616584868f9f0b1412247cd8b8216a41cf85c68f9706e42d344278b8a05bc2d440198b2e171400c85a8882311c42e1433d874e0e842f5410b85920912065c42708220d1c19e80cb0215143e1d2847f0a1e006227dc23509f51f26222826f08811f1e12382bc8f5b0fac3d644eb89c613ac02d47c587d20bd4256479585ce18da08fc38506fe11441b2864d0f2a047a34ec69f0d391f0e0ea85b68f83117c19247bf8d2a155e2328305096514be0b985568843117c21044fb874e14ba10ac39909f5029e10a80a68d7b0e3435e43cd836e0f32373c3b10dcd1e461fb87908c0706fc3014537893214da3dec38d046a1a9a3ddc5830a61012e02586428aa701642a947b98cfe01c23dbc4730b790ebe08b83ae8f6b045c0d286870e351ece171833c8f57012c002475787c21e2c2e4472d85e613321d7c3af0e5910861ae837f0842096c1e487568f1707742d9464181860bcc320869682270d9408983808307000c0c1476988c21e2a348c27d019e0d1a158c2b10ed113ee11a827b09f61a423a3c40b0e8d01ae0ca806a895709ec3d543c789560f1c2c547b18daa105c12287af855a13023d6c6510d791dae22f876a8b0f0be406385868f57030c17c85878b0e0d1a08ac115042606920c1c19303051a1e0c986868f53122422484c48f4f07642ce47a187ca129a158c11705611cfe06382f30e7d1c561ef87150f411e9622e84888f47082420c84c28f430f7c0fc473f8e7e0d023cfc6070c2d1e7623085ba8b370cac24d84c48237064c08d81a8802f005c03f41038006040a1e6c74b089e0ed408b859b091e0ac60d482b104890df61be83cc8d47031c17c862a8c53065435143cd822e0ed41c1836500090746314833c808b06441ae83ad08be0e0c210837f0236127c1e6845b03a2011400245a185220afc232830b0b411e6e1fe83ef04bd1e661ec84a68f2f09ec19e42c380c60b0c31342ed85da12a23cac41d0412130a3c9c0b504491e461d5835d01bf118c1b840d581be0352209c41306c60e0206ac0d500511e3e19684c08f1b105c26080b309851e2e160848c830306042204789819a0892057c2c5015e1e1e2438785876a091a39bc4610e6d01562fc80548f070ed43c0c2470ef501a605880688eff0a44367477d882e19e436a838506ca054c08f477b85220b0436746e78dce1b523bcc369078a093a3bbc3bb0cb51dd617884a88ee70bc419e477185ce12a23a6c3ad0e991dbe1d6865a8ea705b43a946e5836e17fa330c2070cee10ec32684c7015711540588660814f029c05586e48edb117c0db876b877612223b4c1b7076a166c3a54767846a0e341b64765898a0abc0d341f987160daa0fbc1f703f218da3b1c3d5094d155e2ab84a68c5718ac2544761844219fc03a440f84f60e4420744fb89f6095239fc73f0a9d161e2c384ac8ebf0b8c154475d82de1d6e10f85230a1a1cc22a2c2f10a891d661c8824104a51b9637281a68dcf112c24346cf85720ad4058804100d1116615d82b90d9e116405986e687e70d7422e825b07e6))) (q (q (ReplayFast.packedGroup 6 0x164428b813e813720a43cc863705f60fa425640958d8a19fc382405b88d20062027c03f0119010630384f8803300642e340318026065a00cc2c300da006401880410f6e013c25a8339036e07da027c2c108ba1ae40db824a808b0ed424340418062006423a8360806316a402787b700320b0c03684b50432016c1608045008216dc0188094808b0b04022405b809e1edc155819100320b0c0368219047616dc04d87df0376070c0cd85bb002616fc06686110ec2042428f85270a3615540e486a500b5026e08185bb013612ec2f44103896a0b1441f81f101360252027c5a9009e006416185bf019a0b6c2db81090331013e00c804f084a1edc162809588e21602027c2c3009e171439985be809f1edc00c82c300da0b140fa82910b420c2c3f38657012a040c02741f5867a16ea0f8c4710bb106661758592832f058c355813483230064161806d096a07c40fa85b706de06443db8361052201043bd824706ba065c415819900090646161801903e216dc1b7806d096a08643db823b05820104022c1c30ede1e02020c2910582125c0c8882b06ba091c020830b008908ee24b84710b76170c04d823b0b890dbe24b81f5096a0b6c3db836105820a443f68339036e16d21b0c5b50b7606dc04d87a50b890ca639b85be85b70b6c41642eb8b5217041d0801303450b6e2d485c10742004c0d181d901821672021c2bd00860b82039c4db0a2612f403942b185d60b6a141c7fd0b21006600c85c682cb00842a08282803300642e4403182de07c43ad4019806200643b681f680df0fe41b8401980320ac4018845f058601b410c832900de16dc0b2819b0f6e0aac0f885a90b7e004c06686110ec2147c25c851b0c1a0724173805a80df117c036821902ca12d43db863b00830a440c8845f048e189c03780410942116c1b0800486530ac416087b683cf08640f3404585220ca429a87ce80330ac4165803108be00641dd87db03ed006602285b703e20ac4165803108be0b0c0368633084e0062022c2b100620b0c02282cb00da08642da81c30ede211a022c2b100620b2c22f8633032212d422c836f08220eb41ae845b052209143fa804486df127c250860f06dd1166165876f08210dee23b85bc85630dec16182b10b750dee018837b096a1f7c40f44018802111a018c0310b91068e0b186ac806300c42e04075868a1364129403183461184161806d006201d43db82c10ef61e1c2d441f788ea16d20b6c3bd090d01d601881a300ea11642e140758e2a11842e286e50b5100c6161847103461edc03a85c30b3a0b0c24685c503ee16fc01885b30f8602fc308407585820a44009808b02da170c2e281f70b7e20e4395807483ef1184165857882db0f7c3e983dc80eb03043b086c700ea05b42788607094e1e6417683e903ed068e16181a30b761724158c5bf05e2033425c403187d600c20d1c1a306f611c423a82b10b690dee2dd809b0b89068e16184b7096a11c423a85bb0b52207c2e185b500260b141d8857906f6112c22681a3047e170411a83c587420f1426a44b78b8a026c2ee85d70b5612361ef869f010d103603187cb048d0b0e16185c686df114c24f84a104720aa2161c36f0b2e12d42388475103e170c16185b486df10342dd424b85221f943c286ce82570f8429085230a4a156c28684df06de04ac1258434881b171c23a8471013612d42cb85c50b6a207c2e181b900c60b241d88843023612342df844d056e011c190873f0b390df62f280630b31026e23485c708e211d42e185b5079a0df4212809b097616fa04dc5a90b8e11c42e184b5081a0df4212829b107e0cf201fc09b007e13aa206c47108ea11a42e385b50b86103422cc3cd0b511036212837d00da048c0b7840d0b6e07c400cc21f0a46143400c440d86fa172441e859d081a212c276440d86fa172441e859d096e0e9c3ec437d896a11c423a84690b2e13242e385b50b86207c1be81b900c60b24206876f08b216fc2e0823f04f613ec12788330b65132623485c70b2e11a423a8471096a17242da85c3103e0df40dc806302de046c322868f03d2011c2ce84c90c2d103616287e2835306a43f0437d8b8e16d42d485c306fa207a1c6c5b3072e03fa1b6c38d06d90b0e0dc82c28197103406547e788ca1f9a19cc2c10671003e091800e8f9f119c40543f3875a0fca390c7cf0e41019e0338028818b05cc062822480e303040384223819205cc111484d89da1672425c16b09921e82424c3cd0b850ac62e183bd0561138605c84e08fab07042cb439187221f52423c4790b850cf619e85c5084e004c03684a305361c742ce831303b2000405a86ac907f20fc31d47c383e21f0a422c4790b69210e2cb82d103720dea420c1b909151cc61cd82350fba1cc234ec69d0e6120fe3e784208fb31f64276483d87ba182630486168a7b162c29e82a08fab1d041f087d50acd1d060b5874090530bac25447bb87be1af2270c0c909c11e461db85c08d0b20a4221465982c604d230ec61d0b8508ee37e823b0f210ce632c84650e46189c3bb80b106720964182823d847a1d4232cc7850cb118b61cc83e104f61a121b2c62d0c45065e1b2819710551836063860c849f0e6411a87bb049d1b263648558907718ec2e144ef8b860eb41d384ee8b03170c2c085c48e9b09143a64133877a04ca41cc59d0d46) (ReplayFast.packedGroup 6 0x5341468442832f16d402d85c50d2a01b432f83ef04be065c20b824700861bba0cbc2730ddd010e14a8333008504262ce803f001a07840cc81970b8a05ac08485c7043e148c310859e821307840cb85c502d6003410f81e1032e17140b583130cbe0f4429085250ab6137c0fa85a9074e084c32381090b81084e189832b0b36203c109840b0bea14b421741f5879a1db40fa85c2832f0c4c0cb865e833316d40578184832f04541f7825f0656203c20c84390bea0d5a054c0a9042d00fe2e48053032e066411d800d0b8a00fc2e183cd0eba16a201fc5c5007e1484291855b0c0e13cc28688290e021d8c27f82430b52109c1d3801302521a2408684e084871db43dd85c0807f17140068221043e02e4213803f0eda162c2e0855d0f75013e027870d04bd08ee0cc8721038e071410dc1c90b79071e1d886790911071635c82c5065a1fac15d8453034219c20ccc199035b171c2e2859f001a06b20ccc1990b3a171c00681c50442148c310867308da16a42de81170dd107162e380b50de6105c196880504e6013c24c825e835b15fc2ba85290c0e01aa0ccc1f10b8d065e0c880af00a5056e2bc83b1082e0e141c082ad02b502be2da821900da1bbc35c80af0385062e42385b482431bbc2da405380a616fa084c3e10d3902562bc83b1082e1ebc3be407386061802038c16f074a17f410f406b8442087c05c803e80a700340e3404f86221bea01fc701105214ba006c00d0067016c2e5401d880a197a006c03f020600fc08480730b6a016c34a82ab03d20a6c03684c5064201ac2df8071001a167404a842706ca1e22006c03f021201b414d82ab00e616d403580710b5216fc06681e9001a00740b782250a4613cc34d401d812a1712006c08b007e0424036829b055601cc2da806b00e216a42df80cd03d2016c34a84c5064200cc041804f02de089429085230a4e14542798555001a098c1a0834505c60b9414081d9096616dc0f083d10039013e02981e90556171432e804e822b0ff418c865e80e306dc16987e280d700fc08480730b6a07a402d86950066020c155859b012a1714035859d022a01c427884770bf2156c2e1829f0dbe0f34171825f0b5212cc40384050b8213a42d94115807e04240f480730b6a025407b85a90b8a166c08a86df04be201c39885c0822b00fc08481e900e616d4019808300b61a54155805301ee0a6c027c645098a013c0d640f7879a0722035c5c500b61a5426283310b36204c036831309660f4432383c90b8201ac34e85a880d70f34035841e812b19740e4407388f600fa027c18b0242000c07b845b05be0a6201fc5bd00b6042434a807303d607b40f486710b7e033404a804f0b8e1a842cf85a90afe14a43fb838d007e164a027c1e900b6042434a867100e616fc04a80cd03d616d40f680330106204c262840b064204542ce82f30c46156429484db0a021d540274115822a05ce28485a8822b1db40db874b0b82170c1c881e0812b07a402d86950ce216fc0f585b5038a00cc10c85c50cba1fec26284c30b860ccc20a825f012a11ac2e3409585120ff40118083032e197c2d483190b3a078c0a18791012900fe06686b108fe1a0c0b9857f007e140410d404f809e01c2084c0330b9101ce0398033021216f42db81e90066172433885bf098a0c840ec882d0b3a0d943fb407383d200cc08a819900e6171210dc2f3011901ce019810903d216f42db821b098601cc2e485bf082e16a400985c3072a0764416859d02c61a2c26584f4843707a401985c90b8e19740f8c46b0b8506662e281e90066045408482190b7a06442db84c509860ccc19a8419082a01b42e485bf04be00a41fe828903b2065c2ce85a90386050c0dd85c0832316d40c2c46f0b8d051e2c18574822b042433885bc8213124424e85d48067016c2e580330a8a16fa081c46d0b8d02561448185080101ce1de81b70dca1d94247406b804a06dc08a806b0cc900ce0f4803300e612742db81ed03de040c08480950b89042624d849904be051c37941038322167204ac1090b3d01ce01981e90ce21bca019c19903d2171c2cd803308aa1124229849d093216dc12f81ed03de098408181f10b7a086c2d483a700e60f5404a421b836e08ea0f8c32d0a861fac2638377048d040e229844908a2171439087eb0b7a03260e480a187621b52019c0a1043603040f885c503d2171c261840b0ce216f401981ed0b6e213408187a08067032405c81990336016c10086ff04360cec0cc81e90b1a137c12185a9074e10b41f18032848706dc3b685c107be08ec312844f07121222050c1f10b8a07a42e38671033202841218145044a1484291860709e613e42e0876d0d1216a2050c6bb03e207bc05085b704961ee4112424b8b8a05ac42642438b8a16f412182250a421494303882909f21d8c38085c10c6e117c3b685a904fe11dc27742438b7a109c0db86870e3608ee35981c883eb1af42e041f183d219c42de84c3082e072623b85c283331bc40cc85b7093a07a42df80cd05e2027c31541998b6e16d40f4849d0ce21bba0cbc17d077a111a0c8c7d70d760e4a0a3c32d050a0c442638357083217d2019c1ed04361aec0f780950b22144c1ea80330c6904262bf85750a52181c41487630e0218dc297824280e705bc2538591002601ca04ac095056218da081c14707ca)) (q (ReplayFast.packedGroup 6 0x1c2c2e142958a6e170a146c6d30b850a2633e85c285030de42e1427f883a170a133c41b0b85045e08b85c284c70ddc2e1424d875a170a125c3b30b85091e1da85c284870dcc1e1423b86e6107a111c3870b8508761c085c284370e0c2e1421386fe170a100c4170b8507e61ae85c283eb0dcc21141f386e60efa0f8c373048d079e1d585c283af0ec42e141cd8c62170a0e5c2f101a507260de85fe838f157c27c41c585261f9a0dbc1c10ed506b639e86a880f7036403d8648827f05bc3c44137826e04fa0d0c2e7094901ae03581fe806b00d43064199873e0646400855b0c15017e14b805f0571060e0c1838e83170ec420b811e83070fac32841738c2a0aa20b4c4c302a20f3a087c23507421f74087407388ba0edc039881682c70ab4122415b872a1fc209ec2f106d904e61de87da825f05c40af863681370f642524085819a0212022c09b008904860e68151027103fe16787e281730b0412240af8aba13a2047c2c10ea101ae325869280cf0ecc33d403585f215dc035813b00ce1e240a282f9019a11fc29f86a30b1e028c2aa8347006a10a4339817480d7019c3c4814505f211a406685b302d211b4237853f0d4616142c880a30a36140427182010a9a0c9c16b81cb027a023a033c5210c0e14fa025c235033100862d485c70042019c02581b7079a18e410d404b80da012c09040218b52171c0338461004201b403581b70e6e17fc04d81830b9216fc2e287ab0b3a12ac1ef80fe813706dc31c406b80ce171c03685b50dde01161608461008a1e02010c5a90b8e019c2308021036e1b943b687370b6601ac2df406f847201ba04ac1171019008601085a8810b09ec2b2874881030b042bc878080a70b2c2df40218042171c2da80530ddd01ce40484b507ee00f43df82a680a701b4033804b85821e0c331402183ce16cc2d480210b8e019c02581b708c217fc029806b8b8a17043fb87250c59014e01085c700ce06dc194404b836e01b41dd876903061eaa010c5b50042171c0338491062e012c37782c105221f9a025c5a90776198c16086ee807b124437e40218b6a16cc01085c70b92033401e822100ce012c29086070ca61702025c04b0b5100f60f585b700ce1bbc230806d05820a443d586cf0fd2091a010c009043201b42e380530b7e019c230800900da0b2c01e804507761e143bf80210dde174c2e887150b9d019e00485ba80a716ac2d781c30e6d00f623087d0804316ec3ce85bf0b8a0b2c0b6400980b6172c004846d004216f2018c8350b9100361ef808480130024017803d0042002400685bd0b8e171422f85c107be11ec2da80310b860f342d487d30c5d013e30384a6806300f42e280090b8e117c2e083df006207e201fc725043d00f601080090896171c2f785c306f6008601e803f001a002401085c50b92118c2e0839708fe15fc2948221043e03040b58592807b013c01f847d00420024224800d0b7e1724066846f044216d401e846b0a461fec1fe82890b86188420b847f071210fa027c03f0012112440281f0807f0084004802f8106171a010c02108fa06b4010847d0322014c1968009089200bc402803e8043014c0278009089a112419685c708be19c43f582c50d9a13041238377091e06842da85c500421702027c0530012113422488050ff2171a01fc44d0f8d00c600685630aba14a42c5806a805f05cc00484490f1e1064196880500ce11ac2d185f500e6013a010c00d046a209c290822103e6088c05c853d013500260188009038e02bc2df4009807e02bc04080310182003437285bf00a61724004821d0a4613cc121400985e6030404a84fd0bf2024415185a9005e0024133816302ba007c2d984dd03ae008204ac4f1048500fe05780310182003401f85bf0442148c27985bd0aa616d201fc18b015e016c04080310182003401f8695012a16fc17981c4812b0ec42bc815b082e208c04a812f04e620643e4836304bd071e17980c1001a07162e286c90d5102be0408031053602bc0e483cd038e071415581f5048a092c1f9835d0c620eb44038383033e20420e2c081039202bc01f85bd038a0cb4109403f80620304006803f0b91071e39081c683eb030400681f50e3a141c2f8879f09e107260e4823a849716a428384f10bf21a4c2e042438a0e16a211dc0af0476090c0408031048e07142d6871d0bc1090e0578081036e1ae42de423b815e020439081c50b79084e2a18377101d02be057808083eb00fc2d840818062030400685c70442148429185f909e618841508077049a11fa010c5b7010200820ccc39d0d4d065e01486d9083a130a0b9c0c1001a00fa084c3ef0a6d00fe3048220806304242df81970062003406682210a4618840cc852509be167401f81e10c5a17043b681728333167c2e34031832e04242df80cd0b3a016c01f8695001a171408a803d0dca164c2d48163043a149c2aa819905c60c1c12f870d06420cfc13b85a5076e00c42e041998b8a1b942d4800d0cbe00c437b403d8b8e0884291862108da11fc23585bd0712170c20b803d04e61f3412f81170825065e08485bf019a167402d803f0d2a00340cb82210a4a149c26f855503320b8c3544199819a197c0f083d102d609ec218840b0e91065e01f859d0b8a0454084805b0d2a08640ec8197060e12c412f84150e1a130c05985f7042e) (ReplayFast.packedGroup 6 0xf1c0ed83d1063e07d20cdc59700261e7422f85c1021e165c22f85c10f3a075c10a819b0447071c0a74215802608d42de80590a65066e0cd8013024608d4034823f078901a6226844b00d107ce3d685b2838f11f4017879d08be1c4c2e041c587c21e2a0e0c2bf0c3502ce20a80b30e1906d61538201088219dc1ae40e1909216d206bc0d701c106ae26084c304160cda0d4c2f90d6d04ce15f81328167130c0598336834f0cb412241278752049a0bdc00102f5064e19980dd06ad05ee2318364817307f40eb80b9055905560428571027f14a409f413985e60852099c0e3061a1d4411e826b06b504c60de86ca825b06cc10386eb0cc219dc19887a882230a441d64103840e13142638455093208ec0aa81a481f30c1424a81c481eb0c2c3f340038962124c12e82cb04ce0a5426080b3024203e4001828d01ea0b0c15982d906160a6207dc2070c9a131c24d8336815b03741184095815a0b8203dc1af00c30c0c321405f86560c041ab401580b6172c02f82ab002a171403d8094802b017c00a80fb0b8201842dd81b502060b443f1800d0b91018603086050b8d03fe02f8849020503ee00a805f036a0ec408140d987c215d42ad836a80c311b402f401580be040c00a829b036a1e7416781c1027217042e2827b01fe172402ec3df0b0e013200ac0d900ba001407d80d900ba001408881b500c204c42dd805b0b96064c2f380150266171409685c08263040c02f412d80be072c04184770351045e3d5859c81b31d3c08b807b88ee017e0da85bd00c6193c02f81f1022e18a4002405f8b7a017c16485c700f616f402d8063025a0af406c81b50b9612fc23581170446115c2d3412d8b7a06d4031864f052e001202fc1b50b7a018c327812d00be0012096c40d0b7903660d385bc80f701ec2dc4047808e167203fc38b07be071c1b4407b862611ac03cc1b500f2018c324812d01b2208403f40798b8e04c4030807900f60c4c0bd833b05b501e60d58079026106ae0da813100c205ec02e831306fa07cc00281ab0ccd07ce1be81b502620c4c0368777077e077c0f943bf82620174302805086fb06d436585c683e717040f9871508ee17820f9c47706f906ae00280fb03e504c609885c6825b06d40968015030e06aa098c64901b20efc103833b02621c421dfc2db06250ee62e283b90b810b6616c83368627045c0da86450626169c103881e877b039c06d80288153130426286d90422055c05441d385aa0d520a5c1d30b39005e0d8818701d20b441188017091600a4227814b03490eee0748230876b05bc39743b3849a18721d8c2d10eed0ebe232830b0965081624d820500850eb6196814f0569078e09d81e281c30384014437186e209ac21f415b899e056a1d5c32b06c50e6e18784b2872b0e6c38b439387820aea1c8c1ef0e4d0e0e0b7862f07be0e6c39a417982f2110a06ec0dd01d600a21c0c38108fd0bee14583588513053c122402386020c3c12f40178046005a138c43d0149007e1f28518800f001c132801e81bf0cac12f408f85120bea000c695070611f400c8385092e0e0c23e8695003212bc047849509261144251825f0b720e4406f86af04e206fc000439188e209321c7c68d0f6d0e3602d85b883eb07d4221422f80b61a52000c22f00010e1e142835a8203000c08043038606045c3148244870b16e419f85c6811f023c1c1c69508d2171a047c4630cda0c54249849504721a5404787b687031ce41a0437f850a0c241a94377851619a201dc35500760d4a095c399025501be12c806e867706cc37541c183820dda077c33b01dd0c7619d831c86370cec18d42d386760b4a19bc33b066d0d661ac85be86af0d5c2df435586aa16fa1a9c3530b7d0d6e1ad85be81cf039c2df40eb81d616fa06bc0d70b7d036e06d85be81bb03742df4301860216fa17fc2ff0b7d03a607485be869b0d342df42bf857e16fa163c2c70b7d0d3e1a785be86a30d442df4287850e16fa145c28b0b7d0d2e1a585be865f0cbc2df4331866216fa195c32b0b7d0cb619685be850b0a142df4309861216fa188c3110b7d0c3e18785be861b0c342df40e181c216fa1a4c3490b7d0b3616685be86170c2c2df42d185a216fa071c0e30b7d0de60eb80a10216123a15dc281034902e623080b9090d0ab615d82ac81e307e412687c101e10a8611f821a843b08040eb844b0892087415884c3054e123c0cf821680d30a84001806886ef0eec167865a812b091404a40a183fa112c05043738a16156c1c7436f8f4600a21b6c20109850d960fc845a802f018400b4021824600821b1c20109810d86417819308b50d7626184c108821b6c0598211029a1b6410b4313836a0c4a1a2c1bd05510cfe0de876a867b1aa426c80a486730a4422d433582ce10b2034c06905710cce20c8209098d07f60fe85c281e303c42e143278f6a170a033c0670b85062e0c585c286331fcc2e14197832e170a084c1090b85025604a85c2814302842e143178af2170a089c1130b8506a60d485c286271acc2e14303875e170a17dc74d0b850bae21085c28237046c2e1411d823a170a16fc3730bc506060c085c285b70dcc23942cb8dbe170a162c5890b850b0e2f685c2857719e42e1411f823e170a158c7b10b850ab63be85c285531d2c2e142a78f1a170a151c6e70b850a862b985c2853f)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4040402b804e205c00685970056122c24784490f3a075c00485b9038e1e8c06e812d108900ae0138817001a04740e38027102e003403985c1023a165c2d4807d0b72070c03f807505ea00aa03ac5b9019a18ac25483210b22131429481e90c2100ae01388170b820e840068597002601cc08e831700fa16e4066807f005603e42d982e705f216740ea85b7014202e405a402b805601d43fd82410b7902d605a863681730574086815b0b2902d61418798814302fc337407f893a126424d85b704be09840fd84f109e6181c29184a90f32165433787530f2901f6013812b062d01ce0138817001a165c2e480830fc605b403985a8804f01f40dd85c1014216e401385c901d212443d285970f4616a403f80dd01ea04b42da402780fa02d401380b3816616ea013c13d0b2e02e403e80a10b7202d40dd85c102c616f4111814f091217fc17885a9028608c406a8025004e03bc04581830e0d050e33b843b103503562d4823101aa050c2ce416380fa11dc05a413d80fa06ec05a85c1059e0b4409e85ba826b081c42240b9814216e410385b500fa11e405ac1fd03ae112c22482b0814301f40a9809f048a028204fc15306f501f604f807d0b2d027e09a85b902a616f424185b9016a00242dd8477017101d6015827d0db2027c03a415385820b240a8c5bb029b00242cb4135890607240d985a90b6a03d40df84850906048c095820101720ab4169816304e61c34263825f04521f2208ec597023a120c0298485051202d42dd814d0559047609a8597023a0536004812b0b7104d618b8201054611240d384c0825706cc422411d8f3a16ec18b81f1022304441bd410f86560bfc01d810b8db2131207cc3730cb101ce2e4849100e60d9c03f810b0b76014c1d780f90f35042e2e4807300fe020c00485b9036616d407a83170026043a07ac123051211e40c54073892210942e086f7076e205c039803d0b7600242dc8227045a077c26286e3088e0d24136831a81d3020c23e80e90b5218f42ff40e9884a172424880e90b821bdc1db8817037606d416481b90b9903a60918367001a0b2408585bd08ee075c156837880ff172404180b50b52004c03f85bb001216e437c8531033a08fc0c58767019315842a48697099902d623e81c9010300842dc407f80da17242488083024602e40f8807f0b7202d404083150da102d609180b9092212d43df84790b6a10dc192407f8106048c05c81f100260e8403685c909220d9c066807f010203e4059c2c106f5020612f84150166130c16086390fde0202042c5a9074203342e28427076a021203fc47d0032172c18a865f080a068c2d9401d86ce020c2e4847d084a00742dc80190b961a5403c8597001200842dd85a900a603e4185832901ea0ebc24381c305220f04122807f04be09bc1ad80b50c3101fe165819f058501e6168800c803b007402985bb0b921a4c02ec5470bf607fc3c5401d86ce1724006859703ba017400e85a880bb004c2d98167026a142c2ad84e8803b06f43f1401788fa00642dc871f03ed003600688410b82017400680170b7217043ce87bd08fa00642e580150372123c1c4879d005e113c0eb811d0b8a109c07383df01a60b8c1ad8277086a209c2b34017801a06e42478449089e11f403c81c701d2005c103864d025a0e4a00bc00d0372071c23e8079002e123c1c4879d005e170400e83c1031a061c1dd401d88fa00bc03c85a90372123c3ce81d70b8a034c1ca8708801b170423e801d005e1e7400685b500fe16e40df85b5091e11e40eb407f8f3a08d423e802f043200642e580c90b6e01fc2e284790892112c0eb836d043a054c18c407f83d611f403f84f90b2214a431785a9048e18f424740c980ba11f400c85cb0f3a00bc064800d801a1712064c44b02560cb42de8245019104ae22484c5041e08441de82fa80bb11f401787130f3900fe13d805c803b16d4101847d003a006411d401d8b8217141cc801d0b6a01b42e58487091606fc3ea85b90782109c165803f0b920f7c28e85b7093a053426184c5081610b42b3860702560ef4198832b0052097c143861506b504ae2e483df073209ec0fa403f8b960b2c036848b0faa16a40df85b910261a54205827f098a0c84095827b0bbe15c42b785290aaa1ecc01f81eb044a16dc06387a682570ef4198832b0052097c143830f06b5007603685c103d207cc2e4823d0b96121c34a87e3071206fc3ea85b90b5209ac2e283c1084e0074095821e803b17142dc81e9003a09ec0a8803f8cbe0f4401f86d682a30b8c0f0821f0b3a149c063855506861d1c219401d8b6620b42fb8151042e0c3c00e4217851e097c195830106a505461fa8267052a13040a88331042d09ae10185b4847b11f400c85b9037e1f8a0f9c1f3047716e40df848a83e716d42e081f30b8a080e23c831683e716d41cc83df03e6122a0fac425084e18d20f9c42508fa00642e581e900da1f542d484270c5e147429085250b6e181c26f820f095a1b5c21a82e3077a09dc1ad40418b7207a4020821e82e71304262840b03d20e0a020c0410a41053610784c308f209fa08cc14d098502b6229817280cb1e7400485b90366117c2e0847d005e113422781c703e20eb415a82b9091e0cbc03283c10cee061c0d280ad023200120c3c23508ba1184101818701ba0a2c1ad82e303e6) (ReplayFast.packedGroup 6 0x16a40e585c1004e06f42b3840f08ea01842da402787ca025a010c00d0b9600742dd84250042072c2e08027047e11c4175402785e2029419e85310a0602ec30385510ad21c04252879707aa032c191812f0e850086005859d08fa00342e580190cd616e2005c01d0b7600342e5827b08fa006400586410b520e142e0401d801a207c160800d0b96005c00dc47d001a172c00c85b9003616a400e85c50262088c2de847b08ee038200ec01b0b5211f400685cb08be1704017871508ea038200dc00d0036088c40f401b8036165c009845f0b820e84091802108fa00342e580190b72071c3ce802f091e00741248531033a009c2de80d30b8a075c032819b0b69009e3ce847d005e117c2e0824103ae034c2e2402188fa00342e580190b72071c3ce801b0b2e117c2e0802f090606f40d984810b5216d4009801d049214c40ce823f042a11e4034401d80260e8411a82e305fa1674071835b04ee063c12a401b88be071c03c400d8036165c00e85b9004e1714010800d059e0b442dd802b0b82072c11a85c9010601042d484fb0b66124413d8833053a07442a3832109be2054260404188fa18f4154402b836e07340dc808e801b20ec00640218036165c010800d08be21044224021803a027c2dc401d8036165c0df801d08be0734346837a803b006c2cb86030b76009c2e285c100f2072c11a85c90e5a017414e401b804e1714036801b003a00842de802b04f6071c243848b071206f42d480130082014c2dd80570b8208d412a85310ab6011202bc01b003a00842de802b038e010438f848b037a16a42da883b0e1e144409a805706421c6202bc06d0036007401085bd0056071c02080530b76122c0de85a9004e171413d84f70aaa1a2c2ce81df0ee61722029c71f0ef5010600e801b0056071c24581bd0b52004c24383890e3e16d401385c504f600842de823f03e2029441d82630a7214c428185c104e6136c2ad86070ad2015c11b84910932172412f81cb07be010413085bb034210ac0b8815f015a18dc1198674808b004c0ff8072805700842de801d0036009c2e2832d005616ec02284c50cd203ac01d835905c609dc029844d08be0eb42e0823f049d014e00d80210b7a0cb402284c50cd200740758359007609b410384c100da121c245812b04c6099c102825e808b00842de832d003a006c22484530932126c243848b075a097c0f88263098e19a4115828706b100ae01085bd065a007400d806d08c21c8c14881f1056e20ec09988028043007400d80210f3a1c7c0224021803a006c02985b500b201ac41d85c1046a00ac0de80210b5100ae00e806b1076170402985b5091e091c01585a880d72114029c01d00361c7c0d98207089e112424781a50c9a11dc140401d803600740a785bd00ea16d40d9805308ee0732029c01b00ea16d410381b3003a053c2de80530b761704413853101ee16a4009819d048201ac26384c50f52115415d406b803601d42da801d004e171402985bb0b820d34198833b02ee01ac2d94075803a053c377402b846a0164010c0130a65007600d80270b8a007401085c1067e16a40b38707004e171401085c10036007419f85a902ce16cc0ee85c904f6030c0d482f90a9e0cf4303823f005609042de82c10c2e16ea015c33f01e1008600e801b038e009c2e2827b073200841a285a902ce16cc015840b03b6167403a81dd0b9101d61ef81a90a9610aa039c1390e0d00ae01385c5003a006c0e38021068a16a40b385b3002600ac16085bb039604e434c85c88057007400d81c7068a05642de8245023e1214015804588f616d2010c021016500ae19d80a701f5008600d80270b8a072c01080c90b91007600d81c7004e171413d801d0b520cfc1a285c10716011402085c9005607142dd842f046a0dd43bc404580360cfc2e081c7068a009c2e2806d0ace156c01085bb008a0dea010c1cb0eae1af200ec021003a170400980270b8a0e9c00d827b0082172401585bb02721332015c2c1005501061ef86d6805712d424881c5085e102c0d5825904ba1efc0ee8406804300742e085710a2609a200ec0270b8a048c00d801d0ad2140c052823f01e2009c2e2801d0ad2140c05285670c0e006c12085bd058216ec01087750b9100862b68570803b009c2e280210e8a004c01385c5074e00ac1d9801d020e08fc13881288057006c03682d3004e21140d9864d0206115415787028043006c01385c5058209143a1840b003a11e42da81b30c9a03ec0558102803b07e412682128037009c2e2847d0b72002401085bb0b52109c00e815300a616f4122801300561704020801a805716a401585c480370e9c0fc824d0426086c20581070036177a020c27b00261d6409f8538803b009c2dc847d0042109c2d480090b761e742e28487003a09340f88111074e00242dd80cd02aa114c24c849b04721d7c0d6401d88fa16e401085a9004e17142e0801d0057021424881490b910076013847d0b720084004879d090e0f042e085a90b8a0e9c21385bb003a0f7c02082cb0056126c12f84f90c6a0c242c882770a521e4c1ad402b804e11f42dc802100121e7424383c10b8a01b424581c30b82109c00e804105960f7c2d483a70b7605cc08784c30662097c205827f032e0c24143842d06b615c406b852907ba1672013c47d004e205c00685970056)) (q (ReplayFast.packedGroup 6 0x165c03a80b1058e021400c85c90d2a01f4064830f0602097c2358090810b17042dd82fd00320e7c40e403b804602a414882bf06fe021412f806f05fe02541aa803b014902160348085019101f634a802301920d5403e803680eb16a42e080750032066405f8075003217041cf85c501b2009a065c7ff0b8901d603a80190b72164c06d85c9084a17040a685bb073e165c23f857f0aea15f4294860709ce213438285b7094e165433783e902ca0e7c0098253047e032c37940db8b2617242e08019073e1b042e2407580ea20c2055c6f301b61bb203ac0ab0b51017e02f8074815700642e0839f046a02ac23f40a783d2029a06dc063015103560c4824b01a902261aa80db0111038e24a855681c300cc05e405786ae015c22140d580ee11143e4828b01a9037e31f85a88127006404980230de5037605d809681af005c072408b810e025a017c25d04b6022c017846b017100be12e825b01160fbc2dc80c7004e016c042802e8187030c1c040d5805202ec04040d3804600da067c0270afe14a430f409f801a19142da408d84260324122408180ee025a032c6bf043e002c0b585c480af02d402b83ed04ea097c00c82dd08d6020202bc5c100320e7402b83d105c616ec11a873a80af015c046800b04ea01941e483cb013e008c2de405785fe09d402b825e8197008c0e040c98046027a046c46d003100a6047808d005102fe00585c8817b021c01b40bb80de01a412f40b9816a01dc34a8097010e020a058c6f3003102560588094816b11a400c40b3835e0c9a056c3970e8102ae269857481530a4415f8023056d01d603a8096814f102c04b408b81160c72052c08b01d9014604580508113022c04440a18622167204fc4c10b95025e26185ca8127131c2e5409184ce172a047c20b0b95023610485ca810f081c2e54085882a172a03bc2010b9501d610685ca80df126c2e540698932172a02fc49d0b9500be017800a80b311ac00c4045874a0cd2021c837003100f600585c480670cac2e5402b81160162012c46704b601ba001c0030b7600e42e48033004a009c2bf852903d21afc2c94025804e15f42aa822f098a0c8431185928007010c2db85bb004e15ec26f85750bf215fc28b85290012165c00185f302d616d400a85a9074a00941f38279086900960a0816b043e07b43aa83910c6e0f5c01240038b76009c2bf8529008616dc1c880330aea156c01c85c90012165c23e85c500060b8c17282ef007a017c067802b00630054376402b8b8216a43e6859507b618da001c5c9043201142e08031007a078c015846b00050116022802680bf009c2bf85290012165c23788250b6a00542d440438b76009c2ba80430b3a0bcc02f82490b81017e2dd80270afa1554021859d05e6031c1a382770afe14a401c85c906ce20b4112882502b205ac2d485c50dee0ee42234043807207642e440398a8a16ea012c225017a1d4c2ca81370c6d008e19685ca804306c4031811b01c9006e36185c88017006400584690b95002e034800b07fa037c02f801b03260ddc021400b807201a4011801b00420094248800b0dfa064c19886770052110c2238201097e0494121405f80d2008a01cc01b051619a42488038804b006c2488025051619a401cc04306620dba012c01b09220ebc034802101ba008c005819306b60cb416a402182fe1b8200dc4910016006c012830f050a008401c832d05be0802012c069004a097a010c01b09220082012c01b09220cac180802186aa00ec054401b8042002c00d832d05bd006e248800b06c6006c145810b010a0092021c491098900962488363003607c41a7828500d2097c021801b050a01a412f8491069e0a2c1a8800b03a60ebc03b852b0872131c108809303c5006e24884c50b7201d4034801b0012165c073802306ad006e0348025003616ea012c075004a01a41fe805304be017c06b81e30b76073c2954085858e0b7a03ac49100d2008c054835680d312440348415098101a624883ef082a002c19880850b4a110c0be806902120f3c1af824280d30cc420a83ef010a124403a84c301e601a2042c33107de12441a5828b0cbe00a4225816880730ff41878443070e046401c4083801a16d2040c3ab0b9501fe071859c80fb055c1de407987be13e42af8086803712d43df801b04bd01de2488053075d000e09d800280eb05e42d9407382760402035c1810b6501a609d812080cf0fd42d9406582761022030c4050b65017609d810480b304ec0f2405787e216ca029c3ff0b65011611a8146805f15fc2be85290aaa08940ac802e80830fe41b8402f85c61a12016c3fb0b65001e06184f709ae155403b8091011a0d041a3802d000e099416b84d08057128c25a85c100621ca4183811504bd009e013800b0b8e11a42e5846b08de16d400585c7073a0e8c1d485c10b8a16a40fc8066804f002c23f85c68043124400585c706c60cb4379401d802a16d200dc465062a197a00cc00b0b8d005e07e85b2801b0614005c01b08fa00342e580190b72002c2e2801d03ae0c940fb400b8016006c00685cb002e053c3db401d801a11c42e5400b88fa00342e580190b72002c2cb801b071d002e00685cb08fa00642dc800b0b3a19ac00685cb0016167400e85bb08fa00642dc82f1004e1294303801d0b7600342e5847d003216e4005859d0042) (ReplayFast.packedGroup 5 0x16a437680870165002600c85c10012007400d4023873e036423f401d873e1c5c2e4401b803200242e485c10b52006c2f581908037006402c800700ee092c0c487c90176003604586ec80131334003c5b9001a001c011800b0b82006400e85c5003601d4004401d872e05ac358401b8d2a006400680070b8a009c2bf852900520192006c5b90032002c00e800d000e00bc2e285eb003500be34a8597019a009c2bf8529044200a60f4846b0101007602685bb0b82012c00c400d8046002c00c801d0b8a16e400680098b9200242cb401d8b820064003800b072e00342dc801b8d6a165a006c02300ea16e2003c0230036001c2e2805300b201aa003c5b90036008c00585c1001a00a400c801d072e031c2cb80270afe15d42be85290ab6155417b882d0caa031411085b702c207bc27283d304ae0ba400340298b26006e2e485b90036002c01180290b8a0064004c46b006a00242dd824b00ee044c08b4029814a170200dc5c90b72008c00585c10052006c1ce80188037006c00c85970246013423f857d0aaa15fc29482f9018e1ac435f86130d2205140518174805316e400585c10032165c01f8002804716a402e8029004616ec23285b90d2a002c2c980190076171402980e309660c54017825e807717041cf800b02de1ac2011c29b004500a62d485c9005216e401d800b006a006201dc0290b72002c2e08019073e11fc2bf85750c0e14a40cc884d0b6e1c143b887990f8a19bc04a40298b5217242dc80230b2e002c2e080190ce615fc2ba85290a02181c02682f9018e1afc176809b044a1d4c3e2815d0c6e02742b54023801616e400dc0030031002e00d86950016020c04380d30161006e0058023003200a400c85c100361712014c46b01a9008e2e485a900321704005802300f2171423580770125008e03c808f005203ac011846b0b8a0a2c03b867700ad008e04380230db900ce0348091012d00c6019825e805701dc02f802a8017170401d85b900fa0064027800b0b8a0214024816b0062033c2cb40498d2a0ebc03380610092165c12f80c10066009c2bf8529044207a401b40498d2a0ebc0308067105a0122042c00b0b8a1a542c9816b004e15fc2bd852909be087c05380ac809f172404285c1004e013c2ba40858032170401d808507a20f7c2e2846b00d5021628c8026809f0fac027404984be00cc024852a80fb16e42dd80090b2e16e401d8075802a020a024c30b059a0124044406b80ee01aa01dc5a900ea17042dc807d010a00ec2cb85c9004e002c2bf85c50a520f7201dc019014a171401d86f2814b1b0c00c40958b2a18da042c019015601f62dc85bb0012))) (q (q (ReplayFast.packedGroup 4 0x16e2003c0090b2d001600c86ed0c8a002c00282a5000d001600586ed000a004c000801b09650016000801305260d840028195000d00961d185c4800f05ec00340018002001a010c041000d007e0fc8006803b079c003401b8c8e001a00bc403000d005623180068027119c003400b810600642e480170b72002c00a85a9002602d400d85c5003e19ca00dc00703ce01dc14f80e48027005c2e4800701ae002e04f80270aea181c00580b500261e842e24013800e07e423381e7004a01dc05d821306720912005c0070b72009c2cb8019001618fc06585a88017004c00540178b92020c00b801900421bca00bc00d0b52006400d85c5074a11fc2ba86070f42001c05a80870b2e003400c801b0b8a16a41d2847f0aea181c2bf84db003a00cc011825f002e098408b8689094e0bb428780b707aa04ba011c06f01c1007629f8007002e045a00dc00703f2079c01280b500ee021c06e4013800e15f4273857f0a26079c2cb801903f2119c01682c500260ea4119812704a2041c150400d80f6001a005c0df000d002634585a8800f006423480070016003417c801900862072003c5c900121e2c003400d80121c1c00340098012170400c8059000e006c00680230b8a00ac376400d8d2a02e42e283e1015e15a4022840b0019006e00c8059000e) (ReplayFast.packedGroup 3 0x3c0418007001200142dd85c90b7200e400585c501fe001401c800b084e16a403686730aea181c2bf85130a520e9410f86a10ec620a438080990a76141400880d0801f0e34004c0090b92001435d85ba8013020c00381b10de6018c08d8046800f001400380090b75001e2e48469001e00142dd8007001600943eb847e800f020c00685a9000e1a04339400f810611a400680870b52005c0118033001d005e1d480050b7611fc02a8574801f01fc00285a904be02840a5800e802716a42dc807103d2004a00ac001002a005c1cd4013806e00cc018400b803a002c224801f00ee008405d400b803e01dc0464009829a)) (q (ReplayFast.packedGroup 2 0x4a005c0830012001c00580ff000a1e2c0398050801300140a885b90106001c2cb80050002003405c800b001e11a40438033017a0c840048023002a097a004c025018611fc179857f0a260022007c78b000d002e2668006801316ac37a85da800f020c003800901fe00142dd85c90b520bf42bb86728013) (ReplayFast.packedGroup 0 0xc846b0032001c041800901fe002c00080050b72000c02d803d002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2411740 : (runProg 6 (evenMask 217) (s2411740,get4 s2411740 0) p2411740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h28 h36 h44 h58 h59 h64 h74 h82 h94 h100 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2411740 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1579,Z2795,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z602,Z2031,Z3093,Z602⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2358,Z3458,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨Z1221,(R Z2642 u123 123),Z3866,Z1221⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2856 u103 103),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z722 7),(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),(R u121 Z3150 121),(R u7 Z722 7)⟩,⟨(R Z966 u67 67),Z2382,Z3615,(R Z966 u67 67)⟩,⟨Z1373,(R u36 Z2663 36),Z3974,Z1373⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u36 Z1773 36),(R Z2907 u128 128),(R u74 (R u65 Z415 65) 74)⟩,⟨Z770,Z2252,(R (R Z3258 u123 123) u128 128),Z770⟩,⟨(R (R Z1102 u18 18) u30 30),(R (R Z2458 u44 44) u64 64),Z3689,(R (R Z1102 u18 18) u30 30)⟩,⟨Z1440,(R Z2696 u100 100),(R (R Z4028 u26 26) u90 90),Z1440⟩⟩,⟨⟨Z525,Z1905,(R u121 Z2975 121),Z525⟩,⟨Z799,Z2325,Z3384,Z799⟩,⟨Z1191,(R u121 Z2523 121),Z3782,Z1191⟩,⟨(R u94 Z1546 94),Z2766,Z4143,(R u94 Z1546 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1588,Z2804,(R u1 Z42 1)⟩,⟨(R Z646 u69 69),Z2053,(R (R Z3100 u123 123) u128 128),(R Z646 u69 69)⟩,⟨Z919,Z2366,Z3508,Z919⟩,⟨Z1226,Z2647,Z3875,Z1226⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1637,Z2878,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z739 71),Z2164,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R u71 Z739 71)⟩,⟨(R Z995 u28 28),Z2409,Z3619,(R Z995 u28 28)⟩,⟨(R Z1391 u123 123),(R u36 Z2667 36),(R (R Z3981 u26 26) u90 90),(R Z1391 u123 123)⟩⟩,⟨⟨(R u74 Z470 74),(R u36 Z1830 36),(R u121 Z2931 121),(R u74 Z470 74)⟩,⟨Z775,Z2259,Z3318,Z775⟩,⟨(R u7 Z1146 7),Z2462,Z3713,(R u7 Z1146 7)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R u101 Z2729 101),(R (R Z4032 u26 26) u90 90),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R Z540 u67 67),(R u37 Z1915 37),(R u59 (R u57 Z3000 57) 59),(R Z540 u67 67)⟩,⟨Z803,Z2333,Z3424,Z803⟩,⟨Z1196,(R (R Z2562 u49 49) u58 58),Z3828,Z1196⟩,⟨Z1553,Z2770,Z4149,Z1553⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z1595,Z2815,(R u36 Z160 36)⟩,⟨(R (R Z678 u10 10) u30 30),(R u121 Z2093 121),(R u121 Z3132 121),(R (R Z678 u10 10) u30 30)⟩,⟨Z945,Z2370,Z3514,Z945⟩,⟨(R u121 Z1274 121),(R u36 Z2653 36),Z3879,(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1657 u128 128),(R Z2883 u64 64),(R u7 Z342 7)⟩,⟨(R u71 Z749 71),Z2205,(R u94 Z3204 94),(R u71 Z749 71)⟩,⟨(R u82 Z1009 82),Z2418,Z3653,(R u82 Z1009 82)⟩,⟨Z1426,Z2678,Z3997,Z1426⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u36 Z1842 36) u44 44),(R u121 Z2939 121),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨Z780,Z2268,Z3328,Z780⟩,⟨(R u71 Z1169 71),Z2479,Z3760,(R u71 Z1169 71)⟩,⟨Z1499,Z2753,Z4045,Z1499⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u101 Z1936 101),(R u59 (R u57 Z3010 57) 59),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2341,Z3433,(R u82 (R u65 Z840 65) 82)⟩,⟨Z1201,Z2588,Z3832,Z1201⟩,⟨Z1557,Z2783,Z4163,Z1557⟩⟩⟩,⟨⟨⟨Z261,Z1606,Z2841,Z261⟩,⟨(R u7 Z713 7),(R Z2112 u97 97),(R u121 Z3142 121),(R u7 Z713 7)⟩,⟨Z954,Z2375,Z3545,Z954⟩,⟨(R u121 Z1280 121),(R u36 Z2659 36),Z3958,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z368 71),Z1755,Z2888,(R u71 Z368 71)⟩,⟨Z764,(R Z2220 u123 123),(R u59 Z3230 59),Z764⟩,⟨(R Z1070 u69 69),(R Z2432 u103 103),Z3660,(R Z1070 u69 69)⟩,⟨Z1430,Z2686,(R (R Z4019 u26 26) u90 90),Z1430⟩⟩,⟨⟨Z503,(R u101 Z1891 101),(R u121 Z2944 121),Z503⟩,⟨Z790,(R u101 Z2304 101),Z3338,Z790⟩,⟨Z1182,(R Z2486 u128 128),Z3764,Z1182⟩,⟨(R u94 Z1536 94),Z2758,Z4135,(R u94 Z1536 94)⟩⟩,⟨⟨(R u74 Z574 74),Z2025,(R u59 (R u57 Z3014 57) 59),(R u74 Z574 74)⟩,⟨(R u65 Z854 65),Z2345,Z3439,(R u65 Z854 65)⟩,⟨Z1212,Z2627,Z3861,Z1212⟩,⟨Z1563,Z2791,Z1563,Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1584,Z2796,(R u65 Z31 65)⟩,⟨Z605,(R Z2035 u39 39),Z3094,Z605⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),Z2359,Z3463,(R (R u82 (R Z914 u66 66) 82) u90 90)⟩,⟨Z1222,(R Z2644 u123 123),Z3868,Z1222⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1631 u28 28) u64 64),(R Z2858 u103 103),(R u71 Z320 71)⟩,⟨(R u7 Z725 7),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3158,(R u7 Z725 7)⟩,⟨Z970,Z2385,Z3616,Z970⟩,⟨Z1375,(R u36 Z2664 36),Z3975,Z1375⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2909 u128 128),(R u65 Z424 65)⟩,⟨Z771,Z2253,(R (R Z3259 u123 123) u128 128),Z771⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2459 u64 64),Z3708,(R u94 (R u82 Z1113 82) 94)⟩,⟨(R Z1441 u90 90),(R Z2697 u100 100),(R (R Z4029 u26 26) u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨Z529,(R u37 Z1907 37),(R u121 Z2977 121),Z529⟩,⟨Z800,Z2329,Z3386,Z800⟩,⟨Z1193,(R u121 Z2525 121),Z3783,Z1193⟩,⟨(R u94 (R Z1547 u90 90) 94),Z2767,Z4144,(R u94 (R Z1547 u90 90) 94)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),Z1589,Z2806,(R (R Z61 u10 10) u18 18)⟩,⟨Z652,Z2057,(R (R Z3101 u123 123) u128 128),Z652⟩,⟨Z922,Z2367,Z3509,Z922⟩,⟨Z1227,Z2648,Z3876,Z1227⟩⟩,⟨⟨Z334,Z1638,(R Z2880 u64 64),Z334⟩,⟨(R u71 Z740 71),Z2170,(R (R (R Z3183 u30 30) u58 58) u61 61),(R u71 Z740 71)⟩,⟨(R (R Z996 u18 18) u28 28),Z2411,Z3620,(R (R Z996 u18 18) u28 28)⟩,⟨(R Z1392 u123 123),Z2674,Z3990,(R Z1392 u123 123)⟩⟩,⟨⟨(R u74 Z473 74),(R u36 Z1831 36),(R u121 Z2932 121),(R u74 Z473 74)⟩,⟨Z776,Z2261,Z3319,Z776⟩,⟨(R u71 Z1161 71),Z2463,Z3753,(R u71 Z1161 71)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R u101 Z2734 101),(R (R Z4033 u26 26) u90 90),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R Z541 u67 67),(R u101 Z1932 101),(R u59 (R u57 Z3001 57) 59),(R Z541 u67 67)⟩,⟨Z804,Z2335,Z3427,Z804⟩,⟨Z1197,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3829,Z1197⟩,⟨Z1554,Z2771,Z4154,Z1554⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z1597,Z2833,(R u36 Z161 36)⟩,⟨(R u94 (R u74 Z684 74) 94),(R u121 Z2096 121),(R u121 Z3136 121),(R u94 (R u74 Z684 74) 94)⟩,⟨Z947,Z2371,Z3515,Z947⟩,⟨(R u121 Z1276 121),(R u36 Z2655 36),Z3880,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z343 7),Z1712,(R Z2884 u64 64),(R u7 Z343 7)⟩,⟨(R u71 Z751 71),Z2207,(R Z3205 u128 128),(R u71 Z751 71)⟩,⟨Z1021,Z2420,Z3654,Z1021⟩,⟨Z1427,Z2680,(R (R Z3999 u26 26) u90 90),Z1427⟩⟩,⟨⟨Z493,(R (R u36 Z1843 36) u44 44),(R u121 Z2940 121),Z493⟩,⟨Z782,(R Z2271 u100 100),Z3331,Z782⟩,⟨(R u71 Z1172 71),(R Z2482 u128 128),Z3761,(R u71 Z1172 71)⟩,⟨(R u94 Z1529 94),Z2754,Z4048,(R u94 Z1529 94)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u101 Z1937 101),(R u59 (R u57 Z3011 57) 59),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u82 (R u65 Z843 65) 82),Z2342,Z3434,(R u82 (R u65 Z843 65) 82)⟩,⟨Z1202,Z2594,Z3858,Z1202⟩,⟨Z1558,Z2784,Z1558,Z1558⟩⟩⟩,⟨⟨⟨Z264,Z1614,Z2843,Z264⟩,⟨(R u7 Z716 7),Z2117,(R u121 Z3143 121),(R u7 Z716 7)⟩,⟨Z958,Z2377,Z3589,Z958⟩,⟨Z1341,Z2660,Z3960,Z1341⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1760 u66 66) u97 97) u100 100),Z2892,(R u71 Z369 71)⟩,⟨Z765,(R Z2221 u123 123),Z3231,Z765⟩,⟨Z1076,Z2435,Z3661,Z1076⟩,⟨Z1437,Z2688,(R (R Z4025 u26 26) u90 90),Z1437⟩⟩,⟨⟨(R Z519 u3 3),(R u101 Z1892 101),(R (R u121 Z2945 121) u123 123),(R Z519 u3 3)⟩,⟨Z791,(R u101 Z2307 101),Z3339,Z791⟩,⟨Z1183,(R Z2487 u128 128),Z3776,Z1183⟩,⟨(R u94 Z1540 94),Z2760,Z4136,(R u94 Z1540 94)⟩⟩,⟨⟨Z579,(R u36 Z2028 36),(R u59 (R u57 Z3015 57) 59),Z579⟩,⟨(R u82 Z894 82),Z2346,Z3443,(R u82 Z894 82)⟩,⟨Z1213,Z2630,Z3862,Z1213⟩,⟨Z1564,Z2792,Z1564,Z1564⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1585,Z2799,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z609,Z2051,Z3098,Z609⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2361,Z3469,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1224,(R Z2645 u123 123),Z3873,Z1224⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2859,(R u71 Z321 71)⟩,⟨Z728,(R u74 Z2150 74),(R (R (R Z3179 u58 58) u61 61) u64 64),Z728⟩,⟨(R (R Z992 u18 18) u28 28),Z2392,Z3617,(R (R Z992 u18 18) u28 28)⟩,⟨(R Z1389 u123 123),Z2665,Z3976,(R Z1389 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z2910 u128 128),(R u65 Z431 65)⟩,⟨Z772,Z2255,(R (R Z3260 u123 123) u128 128),Z772⟩,⟨(R u7 Z1137 7),(R (R Z2460 u44 44) u64 64),Z3710,(R u7 Z1137 7)⟩,⟨Z1447,(R u37 Z2703 37),(R (R Z4030 u26 26) u90 90),Z1447⟩⟩,⟨⟨Z535,(R u37 Z1909 37),(R u121 Z2978 121),Z535⟩,⟨Z801,Z2330,Z3390,Z801⟩,⟨Z1194,(R u121 Z2529 121),Z3823,Z1194⟩,⟨(R u94 (R Z1551 u90 90) 94),Z2768,Z4145,(R u94 (R Z1551 u90 90) 94)⟩⟩⟩,⟨⟨⟨Z155,Z1592,Z2808,Z155⟩,⟨(R (R Z675 u10 10) u30 30),(R (R Z2059 u100 100) u103 103),(R Z3102 u123 123),(R (R Z675 u10 10) u30 30)⟩,⟨Z924,Z2368,Z3510,Z924⟩,⟨Z1228,(R u36 Z2650 36),Z3877,Z1228⟩⟩,⟨⟨(R u7 Z335 7),(R u94 Z1643 94),(R Z2881 u64 64),(R u7 Z335 7)⟩,⟨(R u71 Z742 71),Z2201,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u71 Z742 71)⟩,⟨(R u82 Z999 82),Z2414,Z3651,(R u82 Z999 82)⟩,⟨(R Z1393 u123 123),Z2675,Z3991,(R Z1393 u123 123)⟩⟩,⟨⟨(R u74 Z479 74),(R u36 Z1834 36),(R u121 Z2933 121),(R u74 Z479 74)⟩,⟨Z777,Z2262,Z3321,Z777⟩,⟨(R u71 Z1163 71),Z2468,Z3754,(R u71 Z1163 71)⟩,⟨(R u94 Z1475 94),(R u101 Z2742 101),Z4042,(R u94 Z1475 94)⟩⟩,⟨⟨Z546,(R u101 Z1933 101),(R u59 (R u57 Z3002 57) 59),Z546⟩,⟨Z805,Z2339,Z3430,Z805⟩,⟨Z1199,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3830,Z1199⟩,⟨Z1555,Z2780,Z4159,Z1555⟩⟩⟩,⟨⟨⟨Z184,Z1598,Z2834,Z184⟩,⟨(R u94 (R u74 Z690 74) 94),(R u121 Z2102 121),(R u121 Z3137 121),(R u94 (R u74 Z690 74) 94)⟩,⟨Z948,Z2372,Z3528,Z948⟩,⟨(R u121 Z1277 121),(R u36 Z2657 36),Z3881,(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z344 7),(R u36 Z1726 36),(R Z2885 u64 64),(R u7 Z344 7)⟩,⟨Z758,(R Z2217 u123 123),Z3211,Z758⟩,⟨Z1025,Z2427,Z3656,Z1025⟩,⟨Z1428,Z2682,(R (R Z4017 u26 26) u90 90),Z1428⟩⟩,⟨⟨Z496,(R (R u36 Z1844 36) u44 44),(R u121 Z2941 121),Z496⟩,⟨Z787,(R Z2273 u100 100),Z3335,Z787⟩,⟨(R u71 Z1174 71),(R Z2484 u128 128),Z3762,(R u71 Z1174 71)⟩,⟨(R u94 Z1534 94),Z2755,Z4063,(R u94 Z1534 94)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R u101 Z1939 101),(R u59 (R u57 Z3012 57) 59),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z849 65),Z2343,Z3436,(R u65 Z849 65)⟩,⟨Z1205,(R u59 Z2611 59),Z3859,Z1205⟩,⟨Z1560,Z2788,Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z1627 u28 28) u30 30),Z2850,(R Z269 u5 5)⟩,⟨(R u7 Z719 7),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z3144 121),(R u7 Z719 7)⟩,⟨Z961,Z2379,Z3610,Z961⟩,⟨Z1358,(R u36 Z2661 36),(R (R Z3962 u26 26) u90 90),Z1358⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1761 u66 66) u97 97) u100 100),Z2897,(R u71 Z370 71)⟩,⟨Z768,(R Z2222 u123 123),(R (R Z3235 u61 61) u64 64),Z768⟩,⟨Z1079,(R (R Z2456 u44 44) u64 64),Z3663,Z1079⟩,⟨Z1438,Z2691,(R (R Z4026 u26 26) u90 90),Z1438⟩⟩,⟨⟨Z522,(R u101 Z1901 101),(R u121 Z2973 121),Z522⟩,⟨Z794,(R u101 Z2310 101),Z3372,Z794⟩,⟨Z1187,(R u121 Z2516 121),Z3778,Z1187⟩,⟨(R u94 Z1541 94),Z2762,Z4138,(R u94 Z1541 94)⟩⟩,⟨⟨(R u74 Z588 74),(R u36 Z2029 36),Z3052,(R u74 Z588 74)⟩,⟨(R u82 Z897 82),Z2348,Z3452,(R u82 Z897 82)⟩,⟨Z1215,Z2632,Z3863,Z1215⟩,⟨Z1565,Z2793,Z1565,Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1586,Z2802,(R u1 Z36 1)⟩,⟨(R Z621 u5 5),Z2052,(R (R Z3099 u123 123) u128 128),(R Z621 u5 5)⟩,⟨Z917,Z2365,Z3470,Z917⟩,⟨Z1225,(R Z2646 u123 123),Z3874,Z1225⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1633 94),Z2862,(R u71 Z330 71)⟩,⟨(R u71 Z736 71),Z2154,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R u71 Z736 71)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z2408 u39 39),Z3618,(R (R Z994 u18 18) u28 28)⟩,⟨(R Z1390 u123 123),(R u36 Z2666 36),Z3979,(R Z1390 u123 123)⟩⟩,⟨⟨(R u74 Z467 74),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z2911 u128 128),(R u74 Z467 74)⟩,⟨Z774,Z2256,(R (R Z3262 u123 123) u128 128),Z774⟩,⟨(R u7 Z1143 7),(R (R Z2461 u44 44) u64 64),Z3712,(R u7 Z1143 7)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u37 Z2710 37),(R (R Z4031 u26 26) u90 90),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z538,(R u37 Z1912 37),(R u121 Z2980 121),Z538⟩,⟨Z802,Z2332,Z3395,Z802⟩,⟨Z1195,Z2541,Z3827,Z1195⟩,⟨(R u94 (R Z1552 u90 90) 94),Z2769,Z4146,(R u94 (R Z1552 u90 90) 94)⟩⟩⟩,⟨⟨⟨Z158,Z1594,Z2811,Z158⟩,⟨(R Z676 u30 30),(R (R Z2060 u100 100) u103 103),(R (R Z3103 u123 123) u128 128),(R Z676 u30 30)⟩,⟨Z926,Z2369,Z3512,Z926⟩,⟨Z1229,Z2651,Z3878,Z1229⟩⟩,⟨⟨(R u7 Z337 7),(R u94 Z1644 94),Z2882,(R u7 Z337 7)⟩,⟨(R u71 Z748 71),Z2203,(R u94 Z3193 94),(R u71 Z748 71)⟩,⟨Z1001,Z2415,Z3652,Z1001⟩,⟨Z1425,Z2677,Z3992,Z1425⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u36 Z1839 36) u44 44),(R u121 Z2934 121),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨Z778,Z2265,Z3322,Z778⟩,⟨(R u71 Z1165 71),Z2472,Z3759,(R u71 Z1165 71)⟩,⟨(R u94 Z1476 94),Z2748,Z4044,(R u94 Z1476 94)⟩⟩,⟨⟨(R (R Z568 u10 10) u44 44),(R u101 Z1934 101),(R u59 (R u57 Z3003 57) 59),(R (R Z568 u10 10) u44 44)⟩,⟨Z806,Z2340,Z3432,Z806⟩,⟨Z1200,(R (R Z2567 u18 18) u58 58),Z3831,Z1200⟩,⟨Z1556,Z2781,Z4161,Z1556⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1600,Z2837,(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u7 Z710 7),(R u121 Z2106 121),(R u121 Z3138 121),(R u7 Z710 7)⟩,⟨Z952,Z2374,Z3534,Z952⟩,⟨(R u121 Z1279 121),Z2658,(R (R Z3942 u26 26) u90 90),(R u121 Z1279 121)⟩⟩,⟨⟨Z360,(R u36 Z1727 36),Z2886,Z360⟩,⟨Z759,(R Z2219 u123 123),(R u59 Z3229 59),Z759⟩,⟨Z1032,(R Z2430 u103 103),Z3658,Z1032⟩,⟨Z1429,Z2684,(R (R Z4018 u26 26) u90 90),Z1429⟩⟩,⟨⟨Z499,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2943 121),Z499⟩,⟨Z788,(R u37 Z2291 37),Z3337,Z788⟩,⟨(R u71 Z1175 71),(R Z2485 u128 128),Z3763,(R u71 Z1175 71)⟩,⟨(R u94 Z1535 94),Z2757,Z4134,(R u94 Z1535 94)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z2011,(R u59 (R u57 Z3013 57) 59),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u65 Z853 65),Z2344,Z3437,(R u65 Z853 65)⟩,⟨Z1210,Z2626,Z3860,Z1210⟩,⟨Z1562,Z2790,Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2855 u103 103),(R Z270 u5 5)⟩,⟨(R u7 Z720 7),(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),(R u121 Z3149 121),(R u7 Z720 7)⟩,⟨(R Z964 u67 67),Z2380,Z3614,(R Z964 u67 67)⟩,⟨Z1372,Z2662,Z3963,Z1372⟩⟩,⟨⟨(R u1 Z398 1),Z1765,(R Z2906 u128 128),(R u1 Z398 1)⟩,⟨Z769,Z2250,Z3257,Z769⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z2457 u44 44),Z3670,(R (R Z1098 u18 18) u30 30)⟩,⟨Z1439,(R Z2694 u100 100),(R (R Z4027 u26 26) u90 90),Z1439⟩⟩,⟨⟨Z523,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2974 121),Z523⟩,⟨Z798,(R u101 Z2313 101),Z3382,Z798⟩,⟨Z1189,(R u121 Z2519 121),Z3780,Z1189⟩,⟨(R u94 Z1542 94),Z2764,Z4142,(R u94 Z1542 94)⟩⟩,⟨⟨Z597,(R u36 Z2030 36),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z597⟩,⟨(R u82 Z903 82),Z2356,Z3456,(R u82 Z903 82)⟩,⟨Z1217,(R Z2641 u123 123),Z3864,Z1217⟩,⟨Z1566,Z2794,Z1566,Z1566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2411740 ok2411740)
