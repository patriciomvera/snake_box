import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2391772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (lf 1335331) (lf 106115691372719) (lf 1941613)) (node (node (lf 647215) (lf 13087506460) (lf 647215) (lf 647215)) (lf 1400875) (lf 13960265864) (lf 1859763)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 12953460911) (lf 6376054867) (lf 141304224555201)) (node (lf 103914654638235) (lf 12953526455) (lf 123709957996704) (lf 3440955))) (node (node (node (lf 4630814725) (lf 11543830572) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 1581121) (lf 15906676909)) (node (node (lf 5436219409) (lf 13892943916) (lf 5436219409) (lf 5436219409)) (lf 26941055131685) (lf 1925315) (lf 8523833451)) (node (node (lf 6715326495144419672198) (lf 16912449603) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 1794139) (lf 3490053)) (node (lf 4228112411) (lf 9224227824150620029098) (lf 57731139264549) (lf 3244363))) (node (node (node (lf 1122439) (lf 15033171975) (lf 1122439) (lf 1122439)) (lf 15369412773) (lf 9445602264933327044768) (lf 16040911023)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 8707655931444491223180) (lf 647239) (lf 1711436586065690716)) (node (node (lf 720660063086346376) (lf 123159664394326) (lf 720660063086346376) (lf 720660063086346376)) (lf 169328347856916) (lf 53332555702301) (lf 3195163)) (node (lf 1318945) (lf 106115557138589) (lf 1062975421309026468) (lf 3490145))) (node (node (node (lf 1155085) (lf 10201096216) (lf 1155085) (lf 1155085)) (lf 15503646887) (lf 15369543813) (lf 140753461969072)) (node (node (lf 10268876947) (lf 105565599039546) (lf 10268876947) (lf 10268876947)) (lf 11745452199) (lf 15101206673) (lf 141304358756543)) (node (lf 102815008776339) (lf 34638307581975) (lf 140202833862871) (lf 3211569)) (node (lf 123705863954585) (lf 35738356244511) (lf 1108016365720617126) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 140200686117023) (lf 68726792429645)) (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 876621) (lf 17114783959)) (node (node (lf 84023517438318590189256710) (lf 139650862661696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766673) (lf 12617996332616565440534) (lf 3187075)) (node (lf 6936696433977169445004) (lf 106115288703129) (lf 140752589553824) (lf 3408193))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (lf 10773132750418740527108) (lf 175926222913568) (lf 139104127590573)) (node (node (lf 10805715081) (lf 126455380754476) (lf 10805715081) (lf 10805715081)) (lf 59926672416805) (lf 6241755205) (lf 16980599003)) (node (node (lf 1253401) (lf 14362001487) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 6241869851) (lf 3211529)) (node (lf 6375858207) (lf 9224227823600260169882) (lf 59930430971941) (lf 3342675))) (node (node (node (lf 1122313) (lf 15435874311) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 680003) (lf 140203773452463)) (node (node (lf 14161191059) (lf 102266795671606) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 1695943) (lf 140754468946156)) (node (node (lf 828750302635262088) (lf 139652339056726) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973740181) (lf 12839492372788972978204) (lf 3490077)) (node (lf 35736342732825) (lf 139101174472861) (lf 61029808365607) (lf 3391845))) (node (node (node (lf 95117487743109) (lf 117657945423896) (lf 95117487743109) (lf 95117487743109)) (lf 8486322024707295297670) (lf 1630279) (lf 1007667)) (node (node (lf 86321931657349) (lf 13893058618) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 1761491) (lf 9445881521099733975230)) (node (lf 981871590655615122) (lf 1396149973036613654) (lf 140202699612319) (lf 3391797)) (node (lf 123705863938201) (lf 69823350956087) (lf 7449976939) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 15235080355) (lf 140200551866543) (lf 13429720636300764741676)) (node (node (lf 1433759) (lf 139648446742556) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 12175328519692063703106) (lf 16577650871)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 1581233) (lf 1108007568553951382) (lf 3260675)) (node (lf 846763051944411276) (lf 1531963) (lf 15772459235) (lf 3547567))) (node (node (node (lf 11074183301) (lf 12886007872) (lf 11074183301) (lf 11074183301)) (lf 15369281699) (lf 141300197744825) (lf 1957999)) (node (node (lf 14027071633) (lf 102266661453876) (lf 14027071633) (lf 14027071633)) (lf 130303739125925) (lf 14027432133) (lf 17114816699)) (node (node (lf 10330320810210796666888) (lf 15301640271) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388643) (lf 16846151899) (lf 3293455)) (node (lf 14966595743) (lf 139101174472891) (lf 13134550210374361710628) (lf 3342681))) (node (node (node (lf 9731907717) (lf 17046683655) (lf 9731907717) (lf 9731907717)) (lf 56628540203047) (lf 1728707) (lf 16040730801)) (node (node (lf 29138736029715) (lf 12214460470) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 15101206733) (lf 140754468831420)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 69825498701855) (lf 3309861)) (node (lf 35736342700049) (lf 139100905906333) (lf 13208364209366475784230) (lf 3359079))) (node (node (node (lf 112711552835717) (lf 138548666662936) (lf 112711552835717) (lf 112711552835717)) (lf 12416508041) (lf 14027382981) (lf 2056439)) (node (node (lf 10268876933) (lf 126456320278586) (lf 10268876933) (lf 10268876933)) (lf 35737416622125) (lf 14430134419) (lf 17249067261)) (node (lf 51129505521691) (lf 9076653869361651925158) (lf 9371954918370892693662) (lf 3522869)) (node (lf 106113677861009) (lf 69823216705591) (lf 7449960491) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 10201653272) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 7084410014100092207262) (lf 130307900350637)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 1925325) (lf 8523849851)) (node (node (lf 100615985488019) (lf 15301640259) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 794711) (lf 3350935)) (node (lf 2214846487) (lf 105015911276699) (lf 15772442787) (lf 3227975))) (node (node (node (lf 73735) (lf 1105999) (lf 73735) (lf 73735)) (lf 12148121765) (lf 7121298999747529801888) (lf 16040943847)) (node (node (lf 1543675923) (lf 12080242740) (lf 1543675923) (lf 1543675923)) (lf 130304812884133) (lf 13758931085) (lf 68727732019293)) (node (node (lf 101715631349911) (lf 16912449615) (lf 101715631349911) (lf 101715631349911)) (lf 6863008549520194945170) (lf 68725987057755) (lf 3211543)) (node (lf 12819095703) (lf 103916399599773) (lf 130307497435301) (lf 3244383))) (node (node (node (lf 10268844169) (lf 98966247473176) (lf 10268844169) (lf 10268844169)) (lf 12282290339) (lf 1679557) (lf 140753462198480)) (node (node (lf 29139004465157) (lf 125356540198966) (lf 29139004465157) (lf 29139004465157)) (lf 7449468967) (lf 14027432081) (lf 1720444884831944766)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 105785658223678075989245982) (lf 3195179)) (node (lf 88521357631641) (lf 9298023808193998979228) (lf 1108016365720846534) (lf 3285391))) (node (node (node (lf 139271) (lf 100066027552796) (lf 139271) (lf 139271)) (lf 96768164659336) (lf 13960265924) (lf 2056419)) (node (node (lf 12147990677) (lf 13087801408) (lf 12147990677) (lf 12147990677)) (lf 106114751783085) (lf 14094467220) (lf 17249067201)) (node (lf 10478164982626875817996) (lf 9076653868811560468630) (lf 6510338081) (lf 3506487)) (node (lf 7084274890716363292816) (lf 106115691405495) (lf 15906726059) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2617548835) (lf 106115691372703) (lf 68726792478821)) (node (node (lf 9961593105864873607174) (lf 10469629980) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 13960249480) (lf 1728691)) (node (node (lf 30238650343447) (lf 125357211287616) (lf 30238650343447) (lf 30238650343447)) (lf 12953460909) (lf 6376054807) (lf 17248821441)) (node (lf 86322065875085) (lf 106115288719513) (lf 140752589668512) (lf 3522875))) (node (node (node (lf 78582687194285503361908741) (lf 12080021511) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894341157) (lf 35738356162593) (lf 16980484301)) (node (node (lf 9731940489) (lf 117659287601196) (lf 9731940489) (lf 9731940489)) (lf 59926672416811) (lf 1925339) (lf 8523833403)) (node (node (lf 7895918115861830975622) (lf 16913031292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405331) (lf 6376104027) (lf 3514795)) (node (lf 6375596059) (lf 9224227824150620029082) (lf 59930162520133) (lf 3260747))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 15369281669) (lf 9445602263833815416992) (lf 17114718383)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486540) (lf 778319) (lf 208915598770268)) (node (node (lf 828750302635278484) (lf 125358687682646) (lf 828750302635278484) (lf 828750302635278484)) (lf 1387137825643986964) (lf 68725987057693) (lf 3244315)) (node (lf 35736342749213) (lf 139101174472885) (lf 129757741613220) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 13087473688) (lf 24740957921293) (lf 24740957921293)) (lf 100617059360931) (lf 15369609413) (lf 140753327751344)) (node (node (lf 99516339626131) (lf 12482797626) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 6107619411) (lf 140203773386943)) (node (lf 120409073901723) (lf 1396149973036711974) (lf 123710025162911) (lf 3244337)) (node (lf 123708011454623) (lf 69823350956091) (lf 9076870067985174806694) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 11476967587) (lf 105015911309487) (lf 68726792429613)) (node (node (lf 1695889) (lf 125354795368476) (lf 1695889) (lf 1695889)) (lf 102816082665643) (lf 745551) (lf 17114783927)) (node (node (lf 84023517546408279781031942) (lf 1695811) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953460909) (lf 122609976533143) (lf 3195139)) (node (lf 720662262378037388) (lf 12416622745) (lf 1859683) (lf 3440961))) (node (node (node (lf 13221568645) (lf 12482723847) (lf 13221568645) (lf 13221568645)) (lf 10773348923200854310916) (lf 106115691421857) (lf 130307497500845)) (node (node (lf 11879456905) (lf 138550008840236) (lf 11879456905) (lf 11879456905)) (lf 59926672416781) (lf 7315497029) (lf 16980598971)) (node (node (lf 1677910037) (lf 14362992726) (lf 1677910037) (lf 1677910037)) (lf 12148170915) (lf 6376087635) (lf 3162383)) (node (lf 10805829787) (lf 106115557187765) (lf 59930162274341) (lf 3490135))) (node (node (node (lf 1188959098322862084) (lf 15436144742) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8412526040113556504708) (lf 811075) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 1827023) (lf 1153060609606910140)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 103915996995749) (lf 1826911) (lf 3522845)) (node (lf 53328528777241) (lf 103915996946589) (lf 13208364209916567371846) (lf 3424613))) (node (node (node (lf 95118293082253) (lf 123155503644696) (lf 95118293082253) (lf 95118293082253)) (lf 11879637157) (lf 12027664488512300269574) (lf 811059)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 1794259) (lf 9445881521099197104318)) (node (lf 981886983952621714) (lf 135802505339063) (lf 140202699579551) (lf 3424565)) (node (lf 106113677893777) (lf 69823350956079) (lf 7315742763) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 12013887651) (lf 140200551866527) (lf 15906726117)) (node (node (lf 1695903) (lf 98967589650476) (lf 1695903) (lf 1695903)) (lf 129204361715875) (lf 1695949) (lf 1144050110474928310)) (node (node (lf 100615985504407) (lf 14362894422) (lf 100615985504407) (lf 100615985504407)) (lf 1450129) (lf 1108003719927611542) (lf 3285391)) (node (lf 846764701413179532) (lf 11585104751532957909034) (lf 15369789603) (lf 3178821))) (node (node (node (lf 13221666949) (lf 548871) (lf 13221666949) (lf 13221666949)) (lf 99517413499043) (lf 141300197744801) (lf 69826438291503)) (node (node (lf 14027202705) (lf 105565196386356) (lf 14027202705) (lf 14027202705)) (lf 103915460059277) (lf 15906513101) (lf 16846250171)) (node (node (lf 88520954929301) (lf 15302516836) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 14967070875) (lf 3326223)) (node (lf 10671579287) (lf 103916399665325) (lf 13134568224772871192612) (lf 3244381))) (node (node (node (lf 10268778629) (lf 17046757502) (lf 10268778629) (lf 10268778629)) (lf 10846928735012479320070) (lf 1859779) (lf 17248919761)) (node (node (lf 29139004465171) (lf 13893025846) (lf 29139004465171) (lf 29139004465171)) (lf 3154468903) (lf 1712333) (lf 2089087)) (node (node (lf 50031738707987) (lf 126459138850916) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 69825364451415) (lf 3211559)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 131407143526599) (lf 3178861))) (node (node (node (lf 112711552966797) (lf 139648178307096) (lf 112711552966797) (lf 112711552966797)) (lf 11879620745) (lf 13356277897) (lf 2023651)) (node (node (lf 12147957909) (lf 138550948364346) (lf 12147957909) (lf 12147957909)) (lf 35737416605713) (lf 14698569875) (lf 141304359002337)) (node (lf 51129505521685) (lf 9076653869361651925142) (lf 9371950412022486253726) (lf 3359031)) (node (lf 123705863905425) (lf 69823216705583) (lf 16040960235) (lf 3473785)))) (node (node (node (node (lf 2483134469) (lf 10469212167) (lf 2483134469) (lf 2483134469)) (lf 29140078338083) (lf 9371810785588751483038) (lf 139104127639725)) (node (node (lf 3288473613) (lf 11543273516) (lf 3288473613) (lf 3288473613)) (lf 1053944579064430763) (lf 1794255) (lf 8389615723)) (node (node (lf 118208171532435) (lf 15302418532) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 712729) (lf 3416479)) (node (lf 4228128799) (lf 105015911211163) (lf 8634112179769926238370) (lf 3342663))) (node (node (node (lf 188423) (lf 1695879) (lf 188423) (lf 188423)) (lf 11611185285) (lf 9445602264933595545776) (lf 17114718443)) (node (node (lf 1812111379) (lf 13893009460) (lf 1812111379) (lf 1812111379)) (lf 130303739076749) (lf 15906480269) (lf 1711436586065690716)) (node (node (lf 88520954912905) (lf 16913129596) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 53332555816989) (lf 3277079)) (node (lf 14966579351) (lf 139100906021037) (lf 129757741859012) (lf 3318163))) (node (node (node (lf 10268844169) (lf 100065759117336) (lf 10268844169) (lf 10268844169)) (lf 15503515811) (lf 15369609413) (lf 140753462198448)) (node (node (lf 10182728842672787832836) (lf 126456051843126) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449600047) (lf 1843409) (lf 1720444884026638398)) (node (node (lf 120407194837147) (lf 139653412798566) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 123710025195735) (lf 3309867)) (node (lf 106113677910173) (lf 1564735) (lf 1108016365720846502) (lf 3309935))) (node (node (node (lf 253969) (lf 102265050841116) (lf 253969) (lf 253969)) (lf 101166211170440) (lf 114362498449544) (lf 2056403)) (node (node (lf 12147925125) (lf 12885549120) (lf 12147925125) (lf 12147925125)) (lf 11879702701) (lf 14094467220) (lf 141304358772929)) (node (lf 10478164982626875768844) (lf 106115288719541) (lf 6510321697) (lf 3522871)) (node (lf 8264866511433774596240) (lf 106115691405487) (lf 16040943787) (lf 3219847))))) (node (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (lf 2885984291) (lf 140200686117047) (lf 59930565189677)) (node (node (lf 1187975) (lf 13892812828) (lf 1187975) (lf 1187975)) (lf 32438613270563) (lf 647245) (lf 1126035161941164210)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 52232641470487) (lf 1157564759124213952)) (node (lf 88521223348365) (lf 12416639129) (lf 1153045214564843680) (lf 3350935))) (node (node (node (lf 9463472261) (lf 12080701492) (lf 9463472261) (lf 9463472261)) (lf 55528357404677) (lf 175926223028272) (lf 16980484269)) (node (node (lf 10805715085) (lf 123156845821996) (lf 10805715085) (lf 10805715085)) (lf 59926403964965) (lf 1053962173398220994) (lf 17114833147)) (node (node (lf 7896026205551489900678) (lf 17046683715) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959840803) (lf 6241869907) (lf 3547567)) (node (lf 4228112407) (lf 9224227824150619963546) (lf 59930162520101) (lf 3342667))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (lf 99517413499013) (lf 565315) (lf 140203773485287)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 8707709974640019669132) (lf 909391) (lf 139105067180221)) (node (node (lf 828746454143238280) (lf 126458199326806) (lf 828746454143238280) (lf 828746454143238280)) (lf 1387137825643986964) (lf 68725718491165) (lf 3326235)) (node (lf 35736342749209) (lf 106115557073053) (lf 1892455) (lf 3539297))) (node (node (node (lf 24740957888517) (lf 10201194520) (lf 24740957888517) (lf 24740957888517)) (lf 127005875298467) (lf 13758931077) (lf 1007715)) (node (node (lf 10537312403) (lf 13087752250) (lf 10537312403) (lf 10537312403)) (lf 16040452267) (lf 5839151123) (lf 9445881521099734106334)) (node (lf 120409073868947) (lf 1396149973036711958) (lf 140202833862815) (lf 3326257)) (node (lf 88521223381137) (lf 35738356211759) (lf 7047274597) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 15235063971) (lf 105015911309471) (lf 59930162339885)) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (lf 102815948431523) (lf 876623) (lf 16577781975)) (node (node (lf 87421443301523) (lf 1597519) (lf 87421443301523) (lf 87421443301523)) (lf 11879686289) (lf 1108007568553951430) (lf 3227907)) (node (lf 846764701413228692) (lf 12953526425) (lf 6913040483) (lf 3506497))) (node (node (node (lf 10000375941) (lf 12483354682) (lf 10000375941) (lf 10000375941)) (lf 11611185315) (lf 141300197744829) (lf 139104127393965)) (node (node (lf 14026940553) (lf 139649520484396) (lf 14026940553) (lf 14026940553)) (lf 11068532859376786292772) (lf 7315628109) (lf 17114816747)) (node (node (lf 2214797335) (lf 15033172047) (lf 2214797335) (lf 2214797335)) (lf 12148170899) (lf 6376087579) (lf 3211535)) (node (lf 10805829783) (lf 106115557187757) (lf 13134568226422340206660) (lf 3211609))) (node (node (node (lf 84122371432581) (lf 16912449543) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 1614019) (lf 17248936173)) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 1958095) (lf 140754468946108)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 103915996995733) (lf 69825498701915) (lf 3178785)) (node (lf 35736342732817) (lf 139100905971885) (lf 13208364209916567371814) (lf 3457381))) (node (node (node (lf 112710479126669) (lf 125354526933016) (lf 112710479126669) (lf 112710479126669)) (lf 12416508069) (lf 15503909063) (lf 679987)) (node (node (lf 10537345173) (lf 123157785346106) (lf 10537345173) (lf 10537345173)) (lf 8781505959783715651750) (lf 1728659) (lf 9445881518900173848766)) (node (lf 1286173) (lf 135801968320663) (lf 8265145767599913156766) (lf 3473717)) (node (lf 123705863938193) (lf 69823350956063) (lf 7449960547) (lf 3408249)))) (node (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (lf 15235113123) (lf 140200551833775) (lf 16980484331)) (node (node (lf 1695919) (lf 100067101294636) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 1679555) (lf 3080296)) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (lf 12953460881) (lf 1108007568553853078) (lf 3293443)) (node (lf 1302559) (lf 11585104751532957909018) (lf 15772475619) (lf 3227973))) (node (node (node (lf 13221798021) (lf 1597575) (lf 13221798021) (lf 13221798021)) (lf 125905692565667) (lf 106115557171361) (lf 13503516619794991923246)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304812884139) (lf 14027432077) (lf 16846119099)) (node (node (lf 84122774184073) (lf 15435874383) (lf 84122774184073) (lf 84122774184073)) (lf 12550824099) (lf 14698569883) (lf 3178773)) (node (lf 12819095707) (lf 103916399665309) (lf 13134568226422339960868) (lf 3277149))) (node (node (node (lf 10268778629) (lf 85772107743256) (lf 10268778629) (lf 10268778629)) (lf 10847144907794593103878) (lf 1613893) (lf 17248919729)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 7449468971) (lf 15101206733) (lf 1720444884832075870)) (node (node (lf 10404368998033204142098) (lf 138553766936676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571364) (lf 69825364418591) (lf 3227943)) (node (lf 53330676293649) (lf 9298023808194401632412) (lf 135805726941383) (lf 3211631))) (node (node (node (lf 918820095555379332) (lf 94568469331996) (lf 918820095555379332) (lf 918820095555379332)) (lf 828759099600830600) (lf 14027382921) (lf 2023635)) (node (node (lf 99516339626117) (lf 139650460008506) (lf 99516339626117) (lf 99516339626117)) (lf 1369121227842879504) (lf 1720516) (lf 141304359002305)) (node (lf 10477894764999764770828) (lf 9076626847213796245654) (lf 1843297) (lf 3408183)) (node (lf 123708011454617) (lf 69823216705567) (lf 15906726115) (lf 3506553)))) (node (node (node (node (lf 2483200005) (lf 10470088732) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 9371810785588483047582) (lf 16980484325)) (node (node (lf 3288473609) (lf 13087637548) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 1925327) (lf 8389615707)) (node (node (lf 118209782145171) (lf 15435874371) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 794649) (lf 3449251)) (node (lf 6375612447) (lf 102816351084699) (lf 1876069) (lf 3162443))) (node (node (node (lf 319495) (lf 14362001415) (lf 319495) (lf 319495)) (lf 15369347237) (lf 9445602264933595545760) (lf 16040943791)) (node (node (lf 3422724115) (lf 117659824472116) (lf 3422724115) (lf 3422724115)) (lf 6936768500368374268044) (lf 1062963875027648652) (lf 208915598884972)) (node (node (lf 101715631349909) (lf 17046683727) (lf 101715631349909) (lf 101715631349909)) (lf 29140480991253) (lf 68725718605853) (lf 3408153)) (node (lf 14966841503) (lf 139100906021021) (lf 129757741858980) (lf 3342687))) (node (node (node (lf 1187977) (lf 102264782405656) (lf 1187977) (lf 1187977)) (lf 12282355879) (lf 1876165) (lf 130857723101360)) (node (node (lf 86321931657363) (lf 138550679928886) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 15101206673) (lf 14093884496544365527102)) (node (node (lf 102814874558611) (lf 139654889193596) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 140202833862875) (lf 3457325)) (node (lf 123705863954589) (lf 35738356244535) (lf 1071983720075411622) (lf 3342703))) (node (node (node (lf 647185) (lf 105563585773596) (lf 647185) (lf 647185)) (lf 101166882275464) (lf 114362498449544) (lf 2056371)) (node (node (lf 6641530511650192507012) (lf 13893107776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460911) (lf 1605780) (lf 17249050849)) (node (lf 88521223397525) (lf 12416639157) (lf 12986944728738600452128) (lf 3359035)) (node (lf 8265006124671624773776) (lf 106115691405471) (lf 15772442795) (lf 3375485))))) (node (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 2886000675) (lf 140200686117039) (lf 68726792478765)) (node (node (lf 1302673) (lf 117658213859356) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 745549) (lf 17114783975)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 1450157) (lf 47834326425623) (lf 3162371)) (node (lf 103914654638229) (lf 12953526453) (lf 1153045214564843680) (lf 3375425))) (node (node (node (lf 10000343173) (lf 12214255623) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 175926223028256) (lf 15906480301)) (node (node (lf 14026940557) (lf 125355869110316) (lf 14026940557) (lf 14026940557)) (lf 26941055082509) (lf 1679437) (lf 16980599019)) (node (node (lf 7896026205551422750854) (lf 17047249022) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282405043) (lf 8255152219) (lf 3178761)) (node (lf 6375596055) (lf 9224218816401005428890) (lf 59930430971973) (lf 3195219))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (lf 125905692565637) (lf 581699) (lf 140203773485231)) (node (node (lf 12013707411) (lf 139650057355316) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488437388) (lf 1712335) (lf 141304224653501)) (node (node (lf 828750302635278472) (lf 138552827412566) (lf 828750302635278472) (lf 828750302635278472)) (lf 169328347742228) (lf 12839366271999406604316) (lf 3391773)) (node (lf 53330676293663) (lf 139101174472877) (lf 61029942616103) (lf 3375461))) (node (node (node (lf 86321394720901) (lf 13892780056) (lf 86321394720901) (lf 86321394720901)) (lf 127005875364007) (lf 15369543813) (lf 1007699)) (node (node (lf 12147925139) (lf 12482895930) (lf 12147925139) (lf 12147925139)) (lf 12819226791) (lf 12470404365078690807826) (lf 9445881521099734106302)) (node (lf 837756402579759250) (lf 1396146124410372118) (lf 140202699612375) (lf 3375413)) (node (lf 106113677893785) (lf 35738356211743) (lf 1925227) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 11476983971) (lf 140200551866551) (lf 68726792233005)) (node (node (lf 1433735) (lf 138548935098396) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 876635) (lf 16577781943)) (node (node (lf 100615582834835) (lf 1695939) (lf 100615582834835) (lf 100615582834835)) (lf 12953460881) (lf 999917328870719638) (lf 3252619)) (node (lf 846764701413228684) (lf 864792845495992472) (lf 15504023779) (lf 3522881))) (node (node (node (lf 13221601413) (lf 12885426183) (lf 13221601413) (lf 13221601413)) (lf 12148056227) (lf 106115691389105) (lf 9298226494919463764140)) (node (node (lf 11879587985) (lf 100067638165556) (lf 11879587985) (lf 11879587985)) (lf 103915728511147) (lf 7315496973) (lf 17114816731)) (node (node (lf 2214797333) (lf 15034081376) (lf 2214797333) (lf 2214797333)) (lf 12550856883) (lf 14967070931) (lf 3244303)) (node (lf 12819112095) (lf 106115557187741) (lf 13134568226422340206628) (lf 3227993))) (node (node (node (lf 9731907717) (lf 16912539772) (lf 9731907717) (lf 9731907717)) (lf 56628540137507) (lf 1630403) (lf 16040960209)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 1712209) (lf 139105000063164)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447573) (lf 69825498701911) (lf 3178789)) (node (lf 53330676293661) (lf 139100905971869) (lf 13208337187768711561254) (lf 3539301))) (node (node (node (lf 95118293049477) (lf 126454038577176) (lf 95118293049477) (lf 95118293049477)) (lf 11879637129) (lf 8486466157489704943750) (lf 1666398938913718322)) (node (node (lf 99516071190661) (lf 125356808634426) (lf 99516071190661) (lf 99516071190661)) (lf 1450033) (lf 14698602707) (lf 9408965512754617893054)) (node (lf 18143888236565) (lf 7010591510958326464662) (lf 9371954918371161129118) (lf 3506485)) (node (lf 123708011454621) (lf 34638576148511) (lf 8255299691) (lf 3424633)))) (node (node (node (node (lf 873787397950718084) (lf 10200743943) (lf 873787397950718084) (lf 873787397950718084)) (lf 8338730055520019054755) (lf 140200551833759) (lf 15906726061)) (node (node (lf 927837191354318982) (lf 102266124582956) (lf 927837191354318982) (lf 927837191354318982)) (lf 837765199746654370) (lf 1794253) (lf 2056315)) (node (node (lf 118209782161559) (lf 15033983072) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 9076798001593970114710) (lf 3326211)) (node (lf 2214846491) (lf 11585104749883086422042) (lf 15504007331) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 1695751) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436579) (lf 106115557105825) (lf 13503584176538449985582)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 130304812916909) (lf 15906480325) (lf 2072701)) (node (node (lf 101715094462613) (lf 15436734566) (lf 101715094462613) (lf 101715094462613)) (lf 12550824083) (lf 1126021967331868826) (lf 3227925)) (node (lf 14966579355) (lf 139100906021045) (lf 125909316706469) (lf 3211615))) (node (node (node (lf 1122437) (lf 94568200896536) (lf 1122437) (lf 1122437)) (lf 11745419427) (lf 1459208065340948484) (lf 15906513073)) (node (node (lf 29138736029701) (lf 123157516910646) (lf 29138736029701) (lf 29138736029701)) (lf 4228243495) (lf 123709085556881) (lf 1720444884832075838)) (node (node (lf 10404369013426501148690) (lf 139653278580836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 846777897163571348) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 87046200935750735069642768) (lf 9298010295745849426076) (lf 131407143297191) (lf 3244399))) (node (node (node (lf 918828891648401540) (lf 98966515908636) (lf 918828891648401540) (lf 918828891648401540)) (lf 101166882275492) (lf 14027366537) (lf 2023603)) (node (node (lf 10537312389) (lf 12885450816) (lf 10537312389) (lf 10537312389)) (lf 11879702701) (lf 1720468) (lf 17249067233)) (node (lf 10478164982626875818004) (lf 9076653869361651826838) (lf 6510338141) (lf 3424567)) (node (lf 123708011454609) (lf 69823216672815) (lf 16846266603) (lf 3539321)))) (node (node (node (node (lf 4630683653) (lf 11543085063) (lf 4630683653) (lf 4630683653)) (lf 55528894275619) (lf 9371806279240076607646) (lf 15906676941)) (node (node (lf 3288604689) (lf 11543371820) (lf 3288604689) (lf 3288604689)) (lf 1417261) (lf 1794243) (lf 8389615675)) (node (node (lf 118209782210711) (lf 15436636262) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 189122443132952) (lf 3482023)) (node (lf 2080595991) (lf 7010609527555859234970) (lf 59930430972003) (lf 3195211))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (lf 12148056197) (lf 9445602264933595480224) (lf 17114718439)) (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 1695823) (lf 208915598884956)) (node (node (lf 6789122479188201341064) (lf 17047347326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 169328347856932) (lf 68725987057741) (lf 3522841)) (node (lf 8191210140627843104918) (lf 106115557138605) (lf 125909249589412) (lf 3408225))) (node (node (node (lf 1253513) (lf 105563317338136) (lf 1253513) (lf 1253513)) (lf 15503581351) (lf 1613957) (lf 1153052362329948336)) (node (node (lf 99516071190675) (lf 139650191573046) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 1712273) (lf 141304358887647)) (node (lf 120409073885339) (lf 1499191) (lf 123710025195679) (lf 3178801)) (node (lf 106113677910169) (lf 35738356244527) (lf 1108012517094375590) (lf 3482023))) (node (node (node (lf 647199) (lf 10469531676) (lf 647199) (lf 647199)) (lf 101166882259080) (lf 13289160840) (lf 1859795)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 1450159) (lf 1761367) (lf 17249050817)) (node (lf 88521223397517) (lf 101717107974297) (lf 140752589668560) (lf 3391803)) (node (lf 8265006124671624741008) (lf 140200686117051) (lf 9224444023324234498218) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x257e46a851911ad 0x21a24b0c45d09e9 0x5a4b1c5190a3a 0x98413e44a18942) (w 0x8bc11f801692cb 0x7b40ee809692cf 0x1ab435784a492d3 0xee41cd82c292d7)) (q (w 0x1cac3fc875e92db 0x196a4b7c08305ea 0x20043b44971860e 0x1fb24bac7ed12e7) (w 0x1a544bbc7ff1002 0x1c5a4bdc6bd12f3 0x198238bc0030e32 0x1af24bec4e10626))) (q (q (w 0x1c743b5497f8d3e 0x9fc10482688e3b 0x1fa43d0498184fa 0x260e00184910e1a) (w 0xd024c2c7250f1d 0x1f7c3e649878632 0x1c324c5c76d1313 0x1c3e001870d8e1e)) (q (w 0x20c38587fb0e59 0x1fc43c5498d8006 0x2646213898f8fde 0x198a4c9c20d0b35) (w 0x2656189827f015a 0x1e1c4cbc80d0ee5 0x1f4640687d09333 0xd624cdc3870875)))) (q (q (q (w 0x20043ff499d8482 0x109c4d0c789133f 0x269618d83409347 0x9f24d3c71d1005) (w 0x16f24d4c31300b2 0x1644c049ab8c42 0x26062048311012e 0xe4c35e82a30849)) (q (w 0x26061c68980935b 0x1a524d7c7250fed 0xe3413b49b18fd6 0x7dc04b49b38622) (w 0x93413c49b583c6 0x26e61078268936f 0x2d24ddc223067d 0x1fb434a49bd80d6))) (q (q (w 0x1cca4dfc7690e36 0xb1a38cc0830e32 0x3e41ad473380d6 0xc440ef84409383) (w 0x1f863f0866e9387 0x25a4c0c4051301 0x13b427b49c583e6 0x20343fe49c781c2)) (q (w 0x272e20286e89393 0x1cf24e6c6010d79 0x14324e7c7691002 0x1c943b849d189d2) (w 0xb1c05386628ee3 0x1e1a4e9c621061a 0x1fc43bb49d5901a 0x14424ebc8110eef))))) (q (q (q (q (w 0xccc00b49d989d2 0x27762a586d493b7 0x277e0d980cb0241 0x202a3f7c7f10fdd) (w 0x1c943bd49e1901a 0x27564ea880a8ef7 0x278e19680e706ad 0x1efa4f2c4e90a25)) (q (w 0x1f023dfc7ff1002 0x268421447c18f86 0x279e2dc84f88fff 0x109c4f4c99906c9) (w 0x27b622a84f893d7 0xdc41ba81b90245 0x1cb43fd879e93df 0x1b624f8c0830922))) (q (q (w 0x6dc0b449f387e2 0x27de188866093eb 0x1b5a4fcc0f30289 0xc4432d49fb8b8e) (w 0x27fe0fa814693fb 0x280648181f51295 0x5a501c6f31201 0x1f2a472c8e5105a)) (q (w 0x13b406647cb8fe2 0x281e0708016940b 0x13d2504c4db0b11 0x28362dd8a0b8cfe) (w 0x283e2c685e50b61 0x1a52508c4db0901 0xca41aa4a138bca 0xe2c1c688b2942b)))) (q (q (q (w 0x286611c88a6942f 0x1d6250dc55f0a6d 0x3840a247598ff6 0x287e4b98788943b) (w 0x288618383111131 0x9d2511c0e109ed 0x28961818239070e 0xd5a513c30704f1)) (q (w 0x28ae1968a2981be 0x1d02516c3c306ad 0x1d060ab87390ff6 0x1a52517c46d0bbd) (w 0x14423c7c78f135e 0x11b424049af8d12 0x1c6c3f68a129463 0x281c27c4a338f92))) (q (q (w 0x1b42503c67f0b26 0x1c0c2c44a358c4a 0x13da51cc4db146f 0x113c23f4a3b89d6) (w 0x8bc1aa4a3d889a 0x9f4104824a947f 0x20043e44a4184fe 0x290e17e80968f93)) (q (w 0x291622e8a070b7d 0x25a523c0f306b1 0x1f7c3ae4a4984be 0x1d2e392874a8ebb) (w 0x292e26384c90901 0x293617e825d04f9 0x25a527c40106dd 0x294e16e8a51835e)))))) (q (q (q (q (q (w 0x295612c833106dd 0x100452bc67706ed 0x25a527c25d149e 0x12ec03a4a5987fa) (w 0xd8a52dc2bd057e 0x262c2d84a5d8632 0x28f651e801694bf 0x2986202868b0dcd)) (q (w 0x9fa531c3190685 0xcc41ba4a659442 0x11742df4a6784b2 0x2414507890294d3) (w 0xc0c11c827e94d7 0x29be380844294db 0xe8a3efc7df1009 0x29c61b988058ce2))) (q (q (w 0x120a539c69f0d7d 0x29d626d865d0b72 0x283a3c7c78f0851 0x13b427c4a0f9466) (w 0x2914118801701c2 0x182c35e4a3388ba 0x10a253bc699148b 0x10a238dc71b0f12)) (q (w 0x1a34289498f931e 0x1c7c3f94a7988da 0x29d238fc7cd0d2a 0xbfc13e827f05d2) (w 0x136c24084c9012e 0x29d631f86e68fe7 0x1a943644a7b8d0e 0x1c6e38d876894fb)))) (q (q (q (w 0x190c04b4769868e 0x2a061e6835494ff 0x1b22541c26104f5 0x105c1b94a85896e) (w 0xc1c13f4a878d16 0x6c40fc4a898472 0x198a545c57f0b12 0x16f2546c3070c4a)) (q (w 0x180432e4a8f8c3a 0x1d1e40087469523 0xd6a549c6290b79 0x163c2dd4a958466) (w 0x18941e386d0952f 0x8c413d4a998dfe 0x2a7617180969537 0x9fa54fc2ff1481))) (q (q (w 0x9f2550c307047a 0xa3415f4aa385fe 0x2a9e12e8096954b 0xdca554c25906e9) (w 0x82413f4aab87f2 0x102404b4aad84fa 0x27843fe4aaf880e 0x1fcc54f80969563)) (q (w 0x222426d81e1151a 0x1fce525881d111e 0x29e254fc1e91411 0xf243664ab389d2) (w 0x2ade35484a4956b 0x13442c44ab98d4e 0x2af633f84f69577 0x2afe12e840b06dd))))) (q (q (q (q (w 0x25a560c40f06e5 0x6bc54e4ac385ee 0x6ac54ec3a3074e 0x2b1e2a786d8958b) (w 0x13da52cc3fb14b1 0x2b2e0768ac989d2 0x1b32566c28d074d 0xcc44ed4acf8de2)) (q (w 0x158434486e893b7 0x2b4e30e890295a3 0x2b562088413012d 0x1d2256bc9ff1085) (w 0x102c1d047238e46 0x11b434685de8e93 0x2b6e3cf849095b3 0x281256ec5930b79))) (q (q (w 0x11b428b4adf82ba 0x2b8e348837295c3 0x16ea572ca9910ad 0xe1c5364ae788ba) (w 0x2ba6173827c94db 0xe8a3a4c28b0e91 0x1d2404b8159081a 0x2bb633486be95d7)) (q (w 0xd92537c1f514dd 0x7a44804aef87e2 0xbfc3304af183ce 0x262c19f4af38c86) (w 0x2bde33486d895eb 0x177a57cc6a30725 0x2bee2368a790cfe 0x1b3430a8623156d)))) (q (q (q (w 0x6d40b34ab78da2 0x2bf63f8880282cf 0x1af257fc9a70d79 0x1a644484b018d32) (w 0x2c0e37e86f7111e 0x16ba582c7fb0e15 0xc6c19f4b078b1a 0x1c243ce84909613)) (q (w 0x2bc16f80968e13 0x2c2e26f809685bf 0x290a586c38d0881 0x116427a4a43862a) (w 0x25ae33d896b161f 0x176a53ac6a514e9 0x11fa588c63f04c2 0x177a589c05508be))) (q (q (w 0x2c4c00b859704b6 0x11b43468a790222 0x2c562748881103a 0x117458bc0f109f1) (w 0x17944458a331633 0x221c2748b15111a 0x207428e851910aa 0x16ea519c6951102)) (q (w 0x258258ac6130b22 0xbfc04b4b1b89d2 0x2c7e4cb87fc963b 0x2c86405880d0ecd) (w 0x8c42de4b238682 0x179458d888a964b 0x2ca622e8478964f 0x222c26d8b2708de))))))) (q (q (q (q (q (q (w 0x220440e888d0bca 0x13d2593c889110a 0x184c2528b2b89d6 0x163c22e85bb0c3e) (w 0x96c31c85da965b 0x13b42758017094a 0x2c02597c6750cfe 0xc644dd8b31934e)) (q (w 0x223c43a896710ee 0x17e430a8617042e 0x259e440881d0c02 0x2c044e4c9c90ef9) (w 0x182c1f4832115f2 0x223c43e887510f6 0x1c0c1838281052a 0x196432e85ff0dfa))) (q (q (w 0x1a3c448887912ce 0x176c33886770d0e 0x220440e801704b6 0xfa421249678c72) (w 0x222c51189669667 0x288e511801692cf 0x2cd6440881d04b6 0xc6427b80f310ed)) (q (w 0x202c36c850306ca 0xc1c43a47738ee6 0x298c10c822304f2 0x202e06780f310ee) (w 0x13da59bc1c1084d 0x1fca405c7671016 0x2adc1db84f7027a 0x1624447887b03e6)))) (q (q (q (w 0x220458186990d46 0x17c241845f110a 0x16223f9c88909b6 0x1dca55bc70303ea) (w 0x1fcc1f4880b101a 0x2adc43e8b351116 0x117c40e8459165e 0x2204596805f0906)) (q (w 0x146c42a84db110a 0x157437247739112 0x1a1c31f896b0dee 0xc4c08980968fe7) (w 0x176c13e83750c82 0x21e4347838513b6 0x2cd43f988910ee6 0x2cbc5968967094a))) (q (q (w 0x17c241845908be 0x222426d851b10aa 0x1dce40e8881110a 0x2cbc3b985971445) (w 0x17c241845908be 0x2214440881d09b6 0x146c42a8b271112 0x156c277850c8ee7)) (q (w 0x18e42ca85d88fe7 0x11e43f98459094a 0x221c236868d09b6 0x22144408b270ee6) (w 0x185432c47739112 0x1a5451987729017 0x185431c86588ee7 0x202e31d880a92cf))))) (q (q (q (q (w 0x25ae12184670b7d 0x1b324edc58f14d1 0x13ac27d4a238786 0x1c1c3fc87349467) (w 0x25a39ac00301b6 0x2c0e0d88ab7815e 0x2c3250ac3ab1429 0xe8a586c1f1061e)) (q (w 0xcfa593c32f07f2 0x2cb63b9897592ea 0x16bc597c6650d79 0xec01e8366966b) (w 0x27160f089c49673 0x2cee1dd828f0589 0x5aa59ec6790d91 0x83c14e4b3f8366))) (q (q (w 0x19ec5874b4185c2 0x2d1603982c69687 0x1e8a5a3c24d0b9d 0x1c4e3da84910e26) (w 0xdc23d1c6fd12a1 0x2d0c55c47b584b2 0x2ae63528927127e 0xdca5a4c3110cc5)) (q (w 0x2c225a5c117070a 0x32c59f4b4d94be 0x2d3e0e48426967f 0xdd23d0c7a10921) (w 0x12e42e04b51823a 0x2d56130837096a7 0x5aa5abc1110199 0x19ec27a416b836e)))) (q (q (q (w 0x2d6e07c835696b3 0x11025aec0ed09ed 0x3cc27b4b5f87b6 0x2d8e33d84f696c3) (w 0x21ca5b2c58d0b95 0x1cb40414b678a3a 0x2da63c484268e5b 0xd02392c7250e7d)) (q (w 0x1f7c3e6473f937e 0x25a3efc5ad0f9b 0xd9217cc30905f2 0x9644f74b6b820a) (w 0x3fc2a5851693df 0x40c080898c96db 0x2dc618c833e96df 0x16ba5b9c05f08fd))) (q (q (w 0xf041ae4b758f9a 0x2de634184f896ef 0x1a0c1ad4b7b86b2 0x1acc5934b7d89f2) (w 0xdcc1738a5096ff 0x3541a04a5186ea 0x2e0e33a84f49703 0xd6a5c2c31906cd)) (q (w 0x19825c3c3290766 0x26642134b898be6 0xd044e781309717 0x2e3628d8948939f) (w 0xd723d2c7a50921 0x150c35f4b8f870e 0x15ba5c9c69f1723 0x2e56289851509de)))))) (q (q (q (q (q (w 0x2e5e18c80d5139d 0x1b22527c381149d 0x165c3424b998c46 0x17c13e4b9b8d0e) (w 0x2e7e1ed8362973b 0xa3cac7e90f29 0x1b625d0c7f90e0e 0x17413e4ba38d32)) (q (w 0x6325d3c313174b 0xa3410b4ba982ba 0x8b414682bc9757 0x17ee2fd8298975b) (w 0x2ebe2c785910c95 0x3fc5d8c54b0a21 0x1dac57e86be9767 0x2ede4168096976b))) (q (q (w 0xd025dcc3110881 0x19242ed4bbb976a 0x131c330464984be 0x1640a44bbd899a) (w 0x136c2b08586977f 0x1bb433886ea9783 0x1bb6111886c8dd7 0x25a518c05f1461)) (q (w 0x1b925e1c415082e 0xebc43c4bc58cf6 0x100c2008096978f 0x277631889dc9793) (w 0xdc25dac6991769 0x44c5534bcb84ba 0x1442553c37306e2 0xf6c1d04bcd822e)))) (q (q (q (w 0x2f461c68442979f 0x10fa5e9c63f0cc1 0x2f5e1d68bd587fe 0x2eea5ecc6270cbd) (w 0x6225ddc6990632 0x137c4de4bdb80d6 0x23d42a788ea937b 0x2bf45394bdd91da)) (q (w 0x2f7e10c827895fb 0xe7e1d2867d073d 0xe3421c43a58516 0x2f8e34c86be97c3) (w 0x143e28786750a29 0x145626584c70b0d 0x107a322c6450dcd 0x170a20fc089010e))) (q (q (w 0x1d325f2c621047a 0x5023a6c72b0ff2 0x1d340414be7819e 0x1be431f865a8e9b) (w 0x2fae126827c97d3 0x19dc19a85fb0dcd 0x290c0ac839f0746 0xffc1d783010df2)) (q (w 0x180432f4bed8d62 0x15542a989f097df 0x2cfc0a045558daa 0x2fc602c813e967f) (w 0x2f561d78bed17a9 0x240a5f6c6210b85 0xe0421c4bf38bca 0x25de4bb86ba97eb))))) (q (q (q (q (w 0x1daa5fbc63b0dcd 0xa3c1d0476b95fa 0x2fe61978afd8d66 0x2eda5fdc05f0291) (w 0x1141b74bb791d2 0x2edc04b832f0086 0x2ffe33e86e897fb 0x3006348811f06e5)) (q (w 0x1faa601c54b0a19 0x136c2c04c0593c2 0x1e7c3fd87d4980f 0x1d0a3cfc4910c6a) (w 0x25a386c0030e1a 0x16c4de4c09860a 0x302e35983a0937b 0x2b0a606c28d0741))) (q (q (w 0x20343f04ac3861a 0x194632886ea8fc3 0x1584607c4db0afd 0x1fe43e986109823) (w 0x1d3a248c4910f3a 0xc11587070ff2 0x1c1e08e83728c23 0x294a3cec66b0b5d)) (q (w 0x20343be47d3815e 0x1e0e3c887828efb 0xa043c8c601057d 0x1c2e3858002901b) (w 0xbb2529c4730bbd 0x1ac43774c1384be 0x1be45eb4c158d16 0xc5828738982f)))) (q (q (q (w 0x2dca60cc109160b 0x11b42ec4b7388da 0x1bec2204c1b8d1a 0x137404b4c1d880a) (w 0x277e02189de983f 0x192a2fdc2e50bf5 0x113c237464b899a 0x15c6265857088df)) (q (w 0x15ca2b6c4cb0ad9 0x114c2cd45738996 0x264e22989928b37 0x9a22b7c4cb0add) (w 0xb844dc4269808a 0x49602181249373 0x49a090c0430241 0x10c09141278086))) (q (q (w 0x2c0e2658b028247 0x305216fc4cd05bd 0x13345d74c15881e 0x42601d8108975f) (w 0x11aa085c03b0215 0xe4025446b807e 0x12e22284568073 0x156222bc4c30aad)) (q (w 0x131431a45578986 0x18d626286368ab3 0x952273c44909cd 0xf41294255807a) (w 0x18de1c08a4c84a7 0x2afa526c32115dd 0xcbc3a44abf865e 0x2bbe2f28b068e93)))))))) (q (q (q (q (q (q (q (w 0x2cea405c6f11015 0x13ac29b4b078c36 0x30860fa8a389677 0x305a611c6870c91) (w 0xe344e14c178616 0x29c61978a709387 0x281a57dc68d15f5 0x24c5624a0788a6)) (q (w 0x1e7e262879e958b 0x2dba575c32f15d5 0xe145534b6f8076 0x2f5660b8bd4954f) (w 0xa388c7110005 0x1c8401140038e2a 0x1c5639780828047 0x20a390c72b0105))) (q (q (w 0x1e9c27340838e62 0x139e3d484e68e57 0x19ba397c7e30cdd 0x1f9c33747318fca) (w 0x1e9e3e187aa8cdf 0x1dfa011c7c30045 0x2004397477f9002 0x1cc63f887308e5f)) (q (w 0x1c2a390c7f90e41 0x1fec56d470b8ff6 0x1cae3fd872a8f53 0x1cda3ccc7e90f31) (w 0x1fa43aa47378fd2 0x1eae3f487ae8eab 0xa388c7d90e21 0x1eec04140038f76)))) (q (q (q (w 0x1d163c287448107 0x1d923abc7850ead 0x114c00b47658f0a 0x1136226801688a7) (w 0x5a24ac495002d 0x113c00b445188a2 0x127e24f8016889f 0x5a3c2c90d002d)) (q (w 0x227400b47af921e 0x1f0e49380168f77 0x5a3ecc91b002d 0x247c00b47e39102) (w 0x1f9e48980168fcb 0x5a3f4c8b7002d 0x233c00b47f191f2 0x1fee43180168ff3))) (q (q (w 0x5a400c923002d 0x4c2524017922e 0x2e00584a48027 0x129200ac0150949) (w 0x111c23544a5906a 0x20ec3d7446b8982 0x11be264846e8f5f 0x113a41ac0451371)) (q (w 0x20e43c2444f808e 0x129641d84a48f0b 0x1eea41cc6a91675 0x214c3e147bb9042) (w 0x1f6642387d88f87 0x1f923f1c81d0fc5 0x20fc3f347e59096 0x1fa641287e88fcf))))) (q (q (q (q (w 0x1fe23f8c8310fe1 0x20643fd47f99052 0x200642788008ff7 0x2b1200bc843002d) (w 0xee4575481d811a 0x20ee37c8bd49043 0x1fc2423c4071301 0x1824115484f8026)) (q (w 0x2e84387874f0f42 0x218e01780748457 0xcd4440c44d09f5 0x59424f489d8d06) (w 0x177433985e0916f 0x233e18c83648bbb 0x1e8247cc335074d 0x1af429e85450d36))) (q (q (w 0x5641cf490d8d86 0x332487ca59012e 0xcdc276810d02c2 0x244e19b8a04821b) (w 0x286a402c6771009 0x245e27586b502c6 0x103c48dc6b10741 0x22dc1d1491f865e)) (q (w 0xc7c38749238d6a 0x3845ab4927863a 0x16c26f80b49303 0xcdc19a849e9373) (w 0x2b1628c89489437 0x1ad429b4adb92a2 0xd044b9877495d7 0x21aa5abc319119e)))) (q (q (q (w 0x2f564b189410a36 0x305e00b851d0ff5 0x235c612c51d10b5 0x1fec28d87e6984f) (w 0x30ae27684f49853 0x30b6497851d10cd 0x2bf619b8afd0025 0x30be1858703087d)) (q (w 0x302e1468c0b0029 0x25a5f0c30317c1 0x43409f8abf00b2 0x9d2618c0e1021e) (w 0x102c04b8059060a 0x19cc1ba83710226 0xa341168259042e 0xbdc5fe4c33865e))) (q (q (w 0x1b842c04bfd860a 0x3fc5f34c358b12 0x265c3b888cf0682 0x2f9e18c87eb0fee) (w 0x115c04f87190f79 0x109435f819d0a46 0x26144cf8ba3084e 0x1fac3fb87ed13c2)) (q (w 0xee43994c378d32 0x50413881428e67 0x9341b380ff1873 0x138437b85889877) (w 0x24b4420898c987b 0x252c10f8c3f922a 0xee403582bc9883 0x3116141898c9887)))))) (q (q (q (q (q (w 0x311e00a80130fc5 0x312600a801311c9 0x1b4435386a90c5a 0x4c3fd4c4b8d9a) (w 0x19fc2864c4d802a 0x4c00a87ba989f 0x2f765ee8af698a3 0x1a9c354862d0015)) (q (w 0xa22629c6cd0da2 0x17c43adc0030eb6 0xcb4071835698ab 0x316633f85d898af) (w 0xd52625cc531895 0x156262dc32b0466 0x1b7c62c4c5d8fb6 0x1ef236fc50f0a26))) (q (q (w 0x23a462547bd8e8a 0x31664eb86d69897 0x23f46298015109d 0x1aa4368862d0c36) (w 0x2c3f8484f8d9a 0x1fa2629c0150026 0x317e00a80130016 0x1b3430a86230d52)) (q (w 0x1f62630c8bb0da2 0x2c6284c638026 0x3196450862318a3 0x319e0da81bd0a6d) (w 0x3122634c3c71895 0x4c3fc4c498016 0x31ae46980150016 0x31b60e981c91111)))) (q (q (q (w 0x317a637c0c30245 0xfb438a4c5f9176 0x287c2134c7187d6 0x1c6e38d89a498e7) (w 0x1092623c00b188d 0xf8c6394c75943e 0x23f46294c73934a 0x31de1e786cc98a7)) (q (w 0x16ea63cc3e3169d 0x27542134c7b88b6 0x31f61f186d893ab 0x176a63fc24506b9) (w 0x112c3f04c818c62 0x130c36a4c838892 0x67436c4c85898a 0x2c140854c878336))) (q (q (w 0x322e3db84569913 0x2422646c6290d9d 0x24b2647c6ff0de2 0xf842134c918dfa) (w 0x114c3424c93838a 0xf3c43a4c9588a2 0x1bc43d14c97879a 0x280e50189088f47)) (q (w 0x326637a870112a1 0x326e193837b06ad 0x32761e183cf10f9 0x327e64183211199) (w 0x328607180f50ff5 0xe52651c1cf084d 0x1aa46264ca58636 0xd52626c8670d4e))))) (q (q (q (q (w 0x2262653c32706f6 0x1874445484f909e 0x32ae30e88a69953 0x318a656c24d0b99) (w 0x24cc31180150016 0x32be3118c5298c7 0x1b22631c61d18c5 0x2c6264cb18c3a)) (q (w 0x313635486a710ce 0x1b62659c1d3084d 0x200265ac5830a96 0x24ec00a800b0026) (w 0xfbe1f78364996f 0x170265cc1c5084d 0x74438a4cbb8b26 0x32fe1908364997b))) (q (q (w 0x27c2570c68d15c1 0x33064988919108a 0x5a661c32d0ff1 0x331644480e301ea) (w 0x21d2663c19f0729 0x151a664c3c1077e 0x1bdc4ab45478e26 0x24944f847139296)) (q (w 0xfc436b4ccb90a2 0x165c13285da999b 0x21fc4f84ccf8d1e 0x40c1f74cd19036) (w 0xb443cf41038642 0x334e0cb839487df 0x1d663ac87d50ab1 0x334e1f08cd3084d)))) (q (q (q (w 0x1f8266ac6310da9 0x13c453c45ed8bda 0x3d43fc4cd7823a 0xf144494cd990f2) (w 0x1d143d24cdb90ee 0xe542f5815582aa 0xe540608cdd8726 0xc2c1df844299bf)) (q (w 0x338e4d3833e99c3 0x1b62672c54f0da9 0x1b9a673c69907d2 0xf0443d46478c8e) (w 0x33ae1e2844299d3 0x13e23ffc7ff0d85 0x11742df8ced8cfe 0x33c60798b8699df))) (q (q (w 0x2f6618684d917b1 0x33ce19883330899 0x279267ac295042d 0x260a67bc691022e) (w 0xdd2271c4e309ca 0x1b5a272c32706fe 0xfa41b28cf98cd2 0x16242b28c1e99f7)) (q (w 0x1a042ec4c1f8b06 0x136c2414cfd8cee 0x34060d6812099ff 0x340e2a581c10b05) (w 0xd52555c32f1555 0x341611c83290766 0x341e18c83e906c9 0xa6258ec3131639))))))) (q (q (q (q (q (q (w 0x5741d14d09841e 0xcd46064d0b866e 0xd0e1138342981b 0x12f2684c2e11a11) (w 0xba43734d0d89a6 0x71c2134d0f85ce 0x200a689c3e71a23 0x1a7c46e47318e62)) (q (w 0x2ae46584d159192 0x346634184f69a2f 0x173a68dc58f0bbd 0xdf44f74d1d8fa2) (w 0x1aa43664d1f8656 0x3c407088e49a43 0x7ac18784429a47 0x188c6908c489a4b))) (q (q (w 0x349e47486d10c2a 0x2c5a694c1cf0af9 0xac0a24b1788be 0x13d2695c0f109f2) (w 0x13a45b04d2d89d2 0x2a0611c8a8096c3 0x2e5434181bd1801 0x482287c50f0a26)) (q (w 0x144c28681bb0186 0x2ffe5ff8372972b 0x16b2697c3bf194d 0x3cc5bd4d3188aa) (w 0x2c041f489a29a67 0xaf42fc829c9a6b 0x34de11d806f058e 0x34e6013803104f5)))) (q (q (q (w 0x34ee1f583ed13e1 0x86469ec0cf068d 0x34fe22e89db09fa 0x11ea656c6311959) (w 0x180c3d0447b8162 0x6b40d88bfe9a83 0x1e763ce833e97ff 0x1c2c49380d10681)) (q (w 0x249a6a1c72d0e2a 0x35161a3833f01ae 0x16b26a3c0cf09ed 0x1f246984d498cca) (w 0xf940ea89f09a63 0x352e21284291a26 0x1af425685390f41 0x1a7435f4d4d8d7e))) (q (q (w 0x13e26a8c5391a9f 0x88c44b4d538cea 0x355e07684fc9aab 0x9343188c5914b9) (w 0x16b262cc5df0bb2 0x3e427b4d598f92 0x1b7e23686de9ab7 0x13d26aec4591891)) (q (w 0x351c1a04d5f88aa 0x35860dd81209a8f 0xd9a6b1c5230a8d 0x183c17a4beb97d6) (w 0x1b0c34d869d13e2 0x3596390875f0d7e 0x359e34d86070d79 0x14e429f87a505ea))))) (q (q (q (q (w 0x1c64390875f1aca 0xcfa3afc3e507ce 0x17423e4d658406 0x1b940de86e688fb) (w 0x1af26b4c63f0d0e 0x2ffc16f4d499a92 0x1014345843d0876 0x2ffe0f38bd085bf)) (q (w 0x2c2e5e98d691615 0x35ae38184db0cc1 0x2d126b6c1db012d 0x16542ed4b45860e) (w 0xe1c13b4d6f8c72 0x2db436d4d718622 0x19fc47a83e919f6 0x17742ef86310c7e))) (q (q (w 0x165460d4b6d8d1a 0x7ac6b64cfb8c72 0x35ce31283d29adb 0x1c3a6bac22305e9) (w 0x19ac2d84d77843e 0xd026bdc33f1af3 0x249c3858d7d81a6 0x2a326bfc21f044e)) (q (w 0x16946a44a8d8dfa 0x1dc43e4899f067e 0x19ac34a87f70fda 0xcfc2d086949b03) (w 0x202440187710fde 0x168c6c04d838cd6 0x19946c186bd0b3e 0x360602f84808b47)))) (q (q (q (w 0x14744758a3110b9 0xf4c3664a318a32 0x1aa437e833b1b07 0x23cc210816d151a) (w 0x2a341e94d858b46 0x5b419d86230da2 0x168c47986fd0842 0x361c4b38c489b0f)) (q (w 0x23c447486fd1b0a 0x136c2d188f30b1a 0x1bc43438a748b47 0x96c08888e492cf) (w 0x11b42ef89e51626 0x1474475885d0d1a 0x162c2d188ed0a32 0x1a522d1c58d11e2))) (q (q (w 0x1fdc34a4d858fde 0xb4416685cc9b0f 0x1c3c4938d7c9b13 0x70c0e68d890e2a) (w 0x1f444c28771084e 0x35f634a87eb0fee 0x5d40bd852902ad 0x362e03d81cd0136)) (q (w 0x1c526c6c0d30e1d 0x297c1a34d8f8eaa 0x13dc27a80cf08aa 0x16bc255804a94bf) (w 0x1a543f687c90b62 0x9f40898b1c8b63 0x98402f868f06ea 0x16c42f288f1070a)))))) (q (q (q (q (q (w 0x23245d0885d0f26 0xc7418f80d501b2 0xcfc1a383170632 0x23a4416882b11c6) (w 0x6b458e45b18b46 0x98413e8149028a 0x6b40a24d91870a 0x2af42ed4d938292)) (q (w 0xfa447a863f0d0e 0x50461d80ff06ca 0x23a402f8d911192 0x1a344e84d95905a) (w 0x1464475846d1b2f 0x36660f081b111da 0x23b40fe84df1461 0x2a442d94d9b8842))) (q (q (w 0x33fc4e284550c82 0x20b458e8d9b09b6 0x17c2f288f111d2 0x36761c289649b37) (w 0x17944788d991b35 0xe1408981469b37 0x23d467388f29b3f 0x16242a585650dfa)) (q (w 0x2bea673c4db180e 0x23b428c88eb022a 0x3c451e825b19ce 0x232418c8d9501c2) (w 0x27844cb882d1b3e 0x2db2673c05f0ece 0x33dc5db88c904be 0x23ac518846d09be)))) (q (q (q (w 0x1d9c4f089970a32 0xfac04c855496db 0x1a6430486030dae 0x190447988f5012e) (w 0x197437e86f70c62 0x16cc47586010cc6 0x33fc240845508da 0x2c745b688ed09b6)) (q (w 0x239c02f8d9b19ce 0x23a4416882b11c6 0x1db44c4876713c2 0x35722aac5e511e2) (w 0x33ec34684790fe6 0x357626d88e908da 0x35746cdc51b11d5 0x368628e88ec9abb))) (q (q (w 0x23c42aa885d1aba 0x16c42d1816d0bca 0x23922aac5b1137e 0x51450e8a5501e2) (w 0x16c602f8385022e 0x1cec08489b706cd 0x344c1a080d30e22 0x23ac2d888c90632)) (q (w 0x147442e805f0a32 0x109c21483db05de 0x1fdc4cb89850ee2 0x238c0e78a130fd6) (w 0x89c10f82191056 0x271461d48e58aaa 0x136c37b827915e6 0x1c540e6842905de))))) (q (q (q (q (w 0x23d406780d30e1e 0xf9c1f483e50682 0x20ac47188e70632 0x368e02f88e9105a) (w 0x9644e28d230291 0xe14474882d04ba 0x2ff44e28d9e9a47 0xe14691827505ee)) (q (w 0x20b41ed8da31192 0x10925fec05f11d2 0x1a543fb89851afa 0x350c0d281309a47) (w 0x1d0c3948d8b0072 0xc7c4938d890e16 0x3540e483410852 0x1d2c6918bfd10ba))) (q (q (w 0x1f444c287710e4a 0x1a543f587f7132e 0x239c2f288e511da 0x8642d1882b11c6) (w 0x88c44b8227043e 0x357447845a38aaa 0x2a0a394cda10b46 0x36646734743870a)) (q (w 0x23b437b897c91cb 0x18fc4728b6d012e 0x97c52e83e911ea 0x265c1838279049a) (w 0x2324474882d0ece 0x3652472c05f0e86 0x23cc4e2890d163e 0x136c13c8a8d04be)))) (q (q (q (w 0x238c47385a9060e 0x17c10c88e9105a 0x2ff459b8be69507 0x1fac3fb8997130a) (w 0x1c3c0678a830d2a 0x225c472834101a6 0x1d0c46483190446 0x23c4394885d00be)) (q (w 0x20ac47182190b46 0x23962aa821f044e 0x279413c81bb1491 0x11b4346830713a2) (w 0x146451888eb09be 0x217402f88e511da 0x225c2d188f10e52 0x20b42aa82190446))) (q (q (w 0x1e4c025455591d2 0x101c58545a39742 0x35a43438a751486 0x18ec53047298d4a) (w 0xf1c1818a6e91cb 0x2d8c3644a31871a 0x19ac06785af0c02 0x225c111833f068e)) (q (w 0x1f243fb87711462 0x155447087010fda 0x31a46aa83469463 0x1dc4518885d01aa) (w 0x155447087010fee 0x19044da85889463 0x136c524c3111ad6 0x1c0451885e511e2))))))))) (q (q (q (q (q (q (q (q (w 0x155447088e9105a 0xcfc33486bc9463 0x3502537c2230c16 0x29d635e853d0a8a) (w 0x19a418e8aed0e1e 0xd1c19f80d301b2 0x2bb44938a749507 0x14f46a74a758cd2)) (q (w 0x182430187a1166f 0xd04069870f121a 0x2a0c10f822714ea 0x1dc44cf8a3111e6) (w 0x238c47387f70fda 0x1c0c5244a319056 0x1a542f288f109b6 0x155447088e9105a))) (q (q (w 0x2dd453b4a319462 0x1a645f488f49493 0x29d636186bf0c02 0x259410c8b711191) (w 0xc441c6805f04fe 0x2e8628e885c96db 0x29d4404877116da 0x23842f288f10622)) (q (w 0x28c447685430aaa 0x150c4bc8a7497cf 0x51c0f88bc894eb 0x270c53f45b18b62) (w 0x1be4423865b161a 0x1afc300869911ea 0x25e4474882d0d86 0x21745f38a750a86)))) (q (q (q (w 0x238451888ed0a3a 0x155447083110aaa 0x17c08b85b0908f 0x23a4416851911d6) (w 0x1c3638681568b63 0x11041bb81ad03f5 0x25945d3805f1792 0xc441c082610d1e)) (q (w 0x2c344e1809694eb 0x97c4cb8a5d07b6 0x2db413e8767049a 0x147442e838d00be) (w 0x1bfc1888a751192 0x23a441685e511e2 0x23b42aa88e102da 0x20b642388f31462))) (q (q (w 0x225c1e386ff1895 0x23cc18c833f0446 0x1a543fb8771108e 0x20b62aa88e1105a) (w 0x2322423c10f1439 0x23b41c6882d0b62 0x15562aa88e11462 0x2f2404b811306ed)) (q (w 0xdde1c6830f05fa 0x28c447685551741 0x16c622a84fc8aab 0x93413a482d819e) (w 0x1a6c30186bc9463 0x2db61e589c094ff 0x2c25283391929 0x28a25f3c0150026))))) (q (q (q (q (w 0x145a514c32d0712 0x132c2668689178a 0xb9c10b45178992 0x1ad465b4bc585c6) (w 0x11b42f04bfd8d56 0x6ac55b45e18d1a 0x312e37f89f6956f 0x311a1b7ca5706dd)) (q (w 0x113c2ef4885910a 0x295e2c782430462 0x2e425a8c33316a1 0xb746044b918d32) (w 0x9dc055827a9813 0x311e198844e8157 0x31a60a18027028d 0x339e198826506e9))) (q (q (w 0x348e2ae86af0dd1 0x26326a0c1b30245 0x108c1c982050596 0x17413f4d4f83aa) (w 0x357602f827e9aab 0x1b926b5c5f30c95 0xd726bec4cd0996 0xcb43f84d8b8796)) (q (w 0x366630086629b2b 0x101c6d0c6430dcd 0x36961fc843a9b47 0x369e020804504f9) (w 0x11326d4c2e30531 0x36ae27b84f501ce 0x10e26d6c7650f49 0xe8a6d7c3af1ada)))) (q (q (q (w 0x36c63558329076e 0x1f0a51fc32b147d 0x278c6d9c22f047e 0x36de25b86629b6b) (w 0x36e602b824304fd 0x1b5a08cc119150d 0x1432543c3eb0c66 0x27762368c1b13ba)) (q (w 0x243c0d98b7f0531 0x36bc181830f012e 0xdcc1b8825d04b2 0x2dfe19783f9075e) (w 0xdc413e805d1791 0x32c6a04da79b4e 0x36be10d870e9a83 0x13ea6ddc26106e9))) (q (q (w 0x1ed26dec4ed0186 0xcc44f747b58662 0x9dc014827c93df 0x370610c83589b7f) (w 0x370e12e841506e1 0x3716021804506e9 0x371e117823f08a1 0x13b46e3868306b1)) (q (w 0x372e11183449b93 0x3736358840f0dcd 0x373e1ba81b906e1 0x6426e8ca7f1a99) (w 0x1b0a6e9c3b902ba 0x444f74dd5933e 0x165c12d85da93df 0x10f417e8d6c9baf)))))) (q (q (q (q (q (w 0x30c2294dd98876 0x376e27a84f70066 0xcbc12e840b06e1 0x2f2460080969bbb) (w 0x2f226efc6811803 0x369a692cdd91a4a 0x28bc340867304c2 0xbf46ef4da784c2)) (q (w 0x11b46d385df061e 0x35026d3c68f04c2 0xcbc1b84ddf8d22 0x19cc2de4de187f2) (w 0x248c6d483a69bc7 0xcdc00880070946 0x82c14c4da982ca 0x2d726f2c3fb074e))) (q (q (w 0x4c3e14de78cea 0x51a6f4c93f002a 0x37ae0438059024e 0x29726f6c9a70d85) (w 0xc1c32e4b8b9716 0x37c605884809bdf 0xe9a6f9c45d09f1 0x364c0934df5851e)) (q (w 0xd626fbcd2b024f 0x37ee0778df9847e 0x37a649f800b1bd1 0x10a41ef81d50e29) (w 0x5743e143df884a 0xee40c9818d00de 0x11be023846e9bfb 0x2ff2431c4b910c5)))) (q (q (q (w 0x3840864bfd8d66 0x31264748c48821b 0x32aa628c8a118a1 0x32645014cab8c4a) (w 0x32660758ca09407 0x2a5a650ccc919b5 0x1a445a84a978c3a 0x2076043881c96a3)) (q (w 0x2602632c62518c9 0x187c63d498189e2 0x31ee2c78c7a9993 0x16f266dc33519e9) (w 0x1a2c6e14cf58b1e 0x368e37c8da29b87 0x22726d4c6b51b51 0x286c491489d866e))) (q (q (w 0x2e0618d8b809247 0x27ba5a2c6271689 0x371452849ef801e 0x302e19a8c0a94a3) (w 0x30ca487c3af121d 0x220c6684c33870a 0x332e49e8cca99a3 0x347a271c44909c5)) (q (w 0x1bc43944d1f8022 0x34de0048d368e53 0x168a36fc6870dbd 0xe0469245a3888a) (w 0x2dfe1c08b7e9a4b 0x369a6edc67f1bb5 0xe146184da78702 0x145628a8c1e9863))))) (q (q (q (q (w 0x17724eec68d13b9 0x336a60fc4c9099a 0x346d44cdb8b32 0x30ce0078c329b53) (w 0x30c268fc00f1a3d 0xe345f84c31801a 0x37fe11188ac97e3 0x33b2700cab90d91)) (q (w 0x2baa676cae708ba 0x18e42ff4e0382be 0x642702c28f0c2e 0x185c65b4e0782be) (w 0x9346404cb78c4e 0x3826321865a9903 0xcd42cb822d1755 0x75e3a681d69757))) (q (q (w 0xdc410b82e30835 0x14e44f8474d9b9e 0x29fc58086bf0c12 0x14fc3614e0b8d32) (w 0x2362707c6091c1b 0x288a708c95707d2 0x1bfc3664e138dfe 0xaf270bc6ab1c2b)) (q (w 0x184c2de4e198516 0x23e635988f89c37 0x1fe270ec0ed184d 0xa5668583a1052a) (w 0x7bc46b81e71849 0x38865ff8c269c3f 0x1fe25fbc6ad17ed 0x20c3ed4e23847e)))) (q (q (q (w 0x1b6416d86d49c4b 0x330e1958cc29c4f 0x1b42714c06f058d 0xc4421f4e2b8c2a) (w 0x38be1c68c269c5b 0xbc27e4e318872 0x13f2017c19300ee 0xbe0c9802f0972)) (q (w 0x372a719c3110871 0x1c0c70e4dcb8636 0xc4471bc4431c6b 0x200c5804e39805e) (w 0x88c59883469c77 0xe1c4574b318c16 0x237c0678b311c7b 0x38fe46988291076))) (q (q (w 0xa642c9820b0b81 0x1dc24c84b90976 0x564487818f005a 0x2d4a180ca430602) (w 0x63c1cf80770416 0x31aa25cc5930012 0xa441d086b31992 0x12e40ac815f012e)) (q (w 0x164c19a882911a6 0x31ac0af818e8973 0x12e4309861f00ee 0x3dc49144b98012) (w 0x20a4309861f18d6 0xc401985c2921f 0x37461349238ff2 0x1c0c25c890f1246))))))) (q (q (q (q (q (q (w 0x38fc46c8301087e 0x234c52c8e1711ba 0x38e401788951052 0xbc71a8e2c8603) (w 0x12ec25a86628973 0x52c0c7802d00ee 0x26943b3877d072a 0xbc71a80cf0636)) (q (w 0x1a8c71c842f07b6 0x20a425c8aaf11be 0x38f418088c911a6 0x3484635402d9c72) (w 0x1bfc3688e2b0c46 0x198c5c4862e805f 0x18ec32f40778b3a 0x1b8c59d43018c26))) (q (q (w 0x1abc35e86010cbe 0x2362180c30118d6 0x1b4053830100ee 0x200c1ca814b031e) (w 0x26943b3871d0efa 0x232468a83db0636 0x234c37c883b087e 0x33c01683151052)) (q (w 0x29da03bc02f11ba 0xd1c180c71d1006 0xe9c1078278896b 0x1ad450d87f91bca) (w 0x198c3098c6b1b52 0x28c0538b3111b2 0x20a403680670306 0xbc46e8895019e)))) (q (q (q (w 0xc5421f841f11be 0x19e4578077005a 0x164c1188271042d 0x2cc401388d90ff2) (w 0x22bc0678315016a 0x1b42708e2080db 0x63c062839b0732 0xc5421f841f00ce)) (q (w 0x1dc46f8895005a 0x38d401788dd115e 0xb418a8e37070e 0x19e0a48c24805f) (w 0x57c63586b30529 0xcfc15286bc80db 0x1df43b8899f072e 0xc6c3f587f70fda))) (q (q (w 0x28c717806680ef 0xb4017819311ae 0xbc0c980a7146e 0x2624577402d805a) (w 0x1bc6618356805f 0x3ac61340678326 0xe1c670870300ce 0x27341614067805a)) (q (w 0x63c0a583970502 0x200c3b3877d0616 0x32d470e40b58e3a 0x10fc1ed8aaf11be) (w 0x278405a806b1c6a 0x234c06789a50ece 0xc6c68a830b1052 0x2a6446e8067115e))))) (q (q (q (q (w 0x1e4205ac8c9005a 0x1ff419f86bd0432 0x1e043be82e30e3a 0xf6c0da8395012e) (w 0x38c214ac14b0636 0x20a44698295185e 0x19c4578d150616 0x1ac4648a9911ba)) (q (w 0x2d40c6802d0326 0x189c30b8c6a80cf 0x1ac0c7896d02be 0xc2c41488d314b2) (w 0x1fe205ac067005a 0x64c07b80e5175a 0x1fe4146839e852b 0x60e03780e50306))) (q (q (w 0x60c0c6889d00d9 0x20a414a807300de 0xb41858067016a 0x19e6718b00805b) (w 0x196a016ce1f0059 0x368a036c6610966 0x19f46d140b58d62 0xd541958cd88307)) (q (w 0xfec1cf429586ba 0x107e6028ac68733 0x2b32259c3ff1235 0xee40af86b51436) (w 0x12ee06c89268973 0x25cc4cf8aed0681 0x1e461f883628c27 0x52487c98b068d)))) (q (q (q (w 0x186c00a491b8c56 0x6d404b49238c5a 0x542cc88f9178a 0x8b45d68c4300e6) (w 0x2425c83b9066a 0x17fa4b6c28d001e 0x10745e282eb0576 0x23e435981b51042)) (q (w 0x5452c8ad50b32 0xee419a807300d6 0xa3400780090972 0x273618c8b6a9317) (w 0x63a48dc6191235 0x1a645634a378772 0x2b3635586cc958f 0x25b600787d312d9))) (q (q (w 0x28dc0da8c091759 0x262c1dc800f12da 0x180410c85ae92db 0x2eb251bc2c3057a) (w 0x2cc60ac800f1586 0x25b4605839f00e6 0x3c00484b90772 0xc644ba496d851a)) (q (w 0x96c5d549758d2a 0x1cc4c58c0a9677 0x3c00484b90772 0x2d4e5d986d89317) (w 0x1c744c488031669 0x2cc447c4bab8eda 0x12e4146898b002a 0x12e61dc800f0012)))))) (q (q (q (q (q (w 0x29da47cca1f130d 0x25a4c5c4251342 0x28fa598cdcf1bba 0x17944bd4bb3870e) (w 0x18045e2cc1f126e 0x188449988e90d3e 0x302660f8936980b 0xa7414d820f1809)) (q (w 0xa7649d8095093a 0x219c28d8d971255 0x13242658a4b00be 0x3ec3d74c05926e) (w 0x13f2605c35b01ce 0x30963348341019e 0x267c2d686bd08aa 0x1fdc3f687710f92))) (q (q (w 0xca46054c2f8d2a 0x302c61788ba9817 0xa7414686010bca 0x163449d82b50562) (w 0x11e214ec6211266 0x131c3e585ad08aa 0xa7460242b18992 0x82c10a8a68853b)) (q (w 0x124c14e82990c5e 0x5a214ec095093a 0xad624d809301f2 0x1bc428b851b1255) (w 0x48415a83a3083a 0xd6c1be838b10ce 0x88c45d83b706aa 0x1a543f687c915de)))) (q (q (q (w 0x180404a80930bca 0x133462580110d56 0x1c7c57742b5898e 0x82c15a8c088a2f) (w 0xa6c14c8d090426 0xa743128c6518c6 0x84e24d8095093a 0x88c14dc71f0b5d)) (q (w 0x1b34378841c853b 0x254049835506fa 0xad410c829a856b 0xa7445d83290742) (w 0xa6e355858d0bca 0x1db214ec5e50a2d 0x88c14e402f805e 0x18041db88bb056b))) (q (q (w 0x22ec709829a8a2f 0x18043558517056a 0x145e57a85ae8537 0x312a57ac0c30f5d) (w 0x2c22602c4c7099a 0x16bc3e78c098ee2 0x302e2c682230bca 0xe4c21282a115dd)) (q (w 0x1df44c282a18f92 0x1a543f587f70fda 0x1064375893f0d46 0x13341af832107ba) (w 0x23f404a80930996 0x35f2617c5e511d2 0x17c6374c4b8d16 0x292a635c27b06b2))))) (q (q (q (q (w 0x1a445de8c6b04e6 0x312c20d837106de 0x30bc469837d064e 0x1b1c3628c0b1176) (w 0x24dc30080950126 0x9ce4748c05183e 0x22ec363c37d06a9 0x19dc14e82190446)) (q (w 0xdd40188af49897 0xc9c1ab8a3f06aa 0x302c45d4af586fa 0x24dc3008c4b15ea) (w 0x9ce13988e9183e 0x1fb43c587810541 0x1a8c2f286950562 0x163430086f1127e))) (q (q (w 0x30bc46983dd0642 0x301447e827311a6 0x1274631829b11d2 0x24dc10986010936) (w 0x131c5944273983e 0x124c14dc62f0992 0x9ce4508273093a 0xa8618c83e906c5)) (q (w 0x292a158c0e70f5d 0x9ce1398bbd04de 0xa6a3d7c2f313e1 0xa6e24e84930d6e) (w 0x30b457ac05f1495 0x24ec605c6fd180b 0xd9a139c2730536 0x1c5c469829b8172)))) (q (q (q (w 0x1e9410f8227182a 0x14fc19f83411892 0x29fc334869f0d3a 0x1bdc49786bd0d86) (w 0x12742658493099a 0x242c41b84bf0936 0x1fdc3b887eb132e 0x24fa497c7ed133e)) (q (w 0x32dc300892f1602 0x1884499849b0c4a 0x1fb44cf824d04e6 0x10741be8d04925f) (w 0x24c1d3839f0d62 0x2561d98329012a 0x30be194823916d9 0x940b48a6d0129))) (q (q (w 0xaf46178a5b000e 0x126c049808b0766 0x25fc47440258472 0x267c1838601004a) (w 0xa8458f8b00804b 0x1c0c37b88fd127e 0x24da045c24d180a 0x22c46982611426)) (q (w 0x189465b8601125e 0x9cc31089330936 0x9c415883588117 0x96c5258cfd00ae) (w 0x13242668a13126e 0x943f682391266 0x32dc109808b1176 0x9cc310849b0c4a)))))))) (q (q (q (q (q (q (q (w 0x24ac34889d0804b 0x941838bbc8117 0x305449f402584e6 0x133434f86991892) (w 0x126c24e84cb0926 0x18844998601178a 0x233c5bc8bce8127 0x261c38780cf0172)) (q (w 0x11544858837043e 0x2e7c1d040958042 0x22ec1148329049e 0x1c243d0874f012a) (w 0x16b436180210952 0x1dc43e4899f1892 0x1a7c34e869b132e 0x1fdc3f686690d2e))) (q (q (w 0x1a5414e897b0fd6 0x12fc24d849d0926 0x163414f86011216 0x24cc60f89370bca) (w 0x25604988d30c42 0xecc474869f12f5 0xac66c687a084e3 0x1b0c1dc84a9110a)) (q (w 0x267c62489870b5a 0x1a7434d87710f92 0x1fb410f82270d3e 0x1a5414e897b0fee) (w 0x127424982711176 0x242c41b84bf0936 0x234c04a85e50b1a 0x9460f89370126)))) (q (q (q (w 0x189465b82130c02 0x9cc31089330936 0x132c28d808a804b 0xc843c8408b8992) (w 0x25611c8b8e8127 0x25ea109c23b1c51 0x313c2f142718c16 0x24fc37b86ea84e7)) (q (w 0x132c26683db07d2 0x126e10f89828927 0x328a24ec3b706ad 0x8e45c344bf87ba) (w 0x178e33982168997 0x131c0128c0b0cb1 0xdfc1ab4709899a 0x43c1ba474f864e))) (q (q (w 0x131c2668dee8f23 0xdfc1ac4837804a 0x117449948bb864e 0x234c24984791316) (w 0x228426484c70116 0x1bdc47e893f106e 0x196432e82ef0e06 0x24ec26684c7004a)) (q (w 0x30b457a88670e12 0x904547402595ea 0x124e27684508117 0x13e2124c2370492) (w 0x1d3a263c4e901e6 0x12ec1a344c981d6 0xdc46ef836e8977 0x1c262a286c2899b))))) (q (q (q (q (w 0x1d3e07a806f0321 0x8a241bc2031319 0x1c5a114c0030ea2 0x2f823a8c0d101ae) (w 0x1e64235486783ce 0x1a441978b4a9143 0x23a61ee842491a7 0x1b3a264c3cf0991)) (q (w 0x10c6ed48fd8776 0x165c33f8a791217 0x24be19783749257 0x13f2499c3e3084d) (w 0x1acc702493788ba 0x2ed419f493b8b2a 0x26362988684927f 0x292e06383350ff1))) (q (q (w 0x29b627a803309ed 0x13f257ac3bd1599 0x8ec13c802b004e 0x2c7e2d885b28057) (w 0x3dc5a5c46509f9 0x1ac419a8b9a973f 0x25a601289689737 0x296204bc025012d)) (q (w 0x944104a59804a 0x2a760128a9c9043 0x27124dac0251369 0x9452149c5804a) (w 0x29460128a509487 0x2a9a561c0251585 0x9441d4aa7804a 0x2abe0128aae9077)))) (q (q (q (w 0x2f0a56ac02515a9 0x943e94bb5804a 0x2ef60128bc88fa7 0x30ca00ac0250029) (w 0x9417c4bc3804a 0x2f160128c3085f3 0x4a57ec02515f9 0x940054013804a)) (q (w 0x2c760128b1c8017 0x35b2394c0250e51 0x946c84bc9804a 0x143e012850e979f) (w 0x29d2585c0251615 0x946924a75804a 0x30060128c00980b 0x2f9a5bfc02516fd))) (q (q (w 0x946ec4be7804a 0xdde01283769817 0x25b255bc025156d 0x9448d496d804a) (w 0x248e01289229237 0x12e260ac0251b4d 0x9459844b9804a 0x8f42c789aa804b)) (q (w 0x19fc30085bc9357 0x307e6b0850c9663 0x176a601c46d1805 0x2ae43664c2d8c7e) (w 0x10c022836e985f 0x14564b485149863 0x25a16fc2df14c1 0x1b9c2b58c338c86)))))) (q (q (q (q (q (w 0x144a624cbb50dd2 0x1962625c043008e 0x32c2627c62309a6 0x18546574c6b8de2) (w 0x32d622f84fc995f 0xcfa66cc0c301f9 0xcbc5604bab9756 0x118c31585c29583)) (q (w 0x338e53687c299c3 0x1f9267ec6f51569 0x345600980150016 0x298637c863f14c1) (w 0x349600980150899 0x119c2318d61894a 0x2c00a801688c7 0x543f34d6d8026))) (q (q (w 0x311a6bec00b0026 0x13c43424c478666 0x2c3e2748b0e9b1b 0x7fa495c92b145d) (w 0x6340c881ad014a 0x364623185be945f 0xde26cbc25d012d 0x35b26d3c40f065e)) (q (w 0x92c13c4dd982be 0x177c6df8c469bb7 0x37826efc68104c2 0x2dfe1c08b7f008a) (w 0x37964dd860b15fd 0x21e26f7c3c91809 0x1a9416f402d805a 0x18fc2ee42df8dea)))) (q (q (q (w 0x1a9437986e49c0b 0x385e2b386e89c27 0x9d21f7c5e907dd 0x31a40a287d30062) (w 0x1f4c09f4c6980a6 0xdbc1ba8ddf1a72 0x34e6029838504c2 0x25a70ec1e50291)) (q (w 0x71c6a74e1f80b6 0x16e02d8e1c9a9f 0x7f2026c04d0291 0x96454d4e1d8112) (w 0x37145da8aa69537 0x38a613285de9c43 0x2ce32c80b30cb5 0x26f618681e51379))) (q (q (w 0x1f6a715cb1d12c9 0xeec36540038006 0x4c00a87d88fb7 0x79404b4e2d8016) (w 0x52408a8e1e9c5f 0x4c3fd4e318286 0x2a4e11e8a929c6b 0x1b9271bc1110289)) (q (w 0x25a71cc6af0ace 0x170271ec1f103be 0x342a123c467048e 0x159c37745c18d62) (w 0x2dd435e4d0b8d5e 0x9841bb827c96eb 0x38fe2b5809686ef 0x385a322c6ad0c89))))) (q (q (q (q (w 0x137c5e94e178d5e 0xe14130836e9c83 0x346c62383749c87 0x346e1c282611a72) (w 0x391635686af0029 0x38d600580151c69 0x391e45583c5111d 0x113a6a7c0bb1a9d)) (q (w 0x392608b8cf71a56 0x33271fce3f0dd1 0x2aa43f24e4b82ba 0x28740a280f1188e) (w 0xe1408b8cf700be 0x39c07d8c949553 0x393e07c8ac89c9b 0x1d32714c5971c51))) (q (q (w 0x9841938597045e 0x331c66f4e5186fa 0x99c2058378998f 0x43c56f42678d1e) (w 0x13ac7014adf865e 0x287e50f8b0899bf 0x380e713879f0da9 0x339a713c6ab0d95)) (q (w 0x18943674ce78d1e 0x600080da9ca7 0x344206dc4bb067d 0xeec64644bb87da) (w 0x3956310894a991b 0x395e0e181cd0e29 0x23ba72cc3d1185d 0x73438c4e5b8aaa)))) (q (q (q (w 0x397e17585da9cbb 0x340ae8bdb012d 0x387e0208e1e97b7 0x1f6a730c1d90311) (w 0x93468e47db8d56 0x398e3518c7c9a3b 0x365e6188d9706dd 0x4fc717c1d91c5d)) (q (w 0x1640f2813e9ccb 0x39a622888809ccf 0x1092735c62510e9 0x26141ca89331a9e) (w 0x1a8c3f587f70efa 0x353e00e831b07c6 0x399602980e91cc9 0x39b6117823f0fcd))) (q (q (w 0x39be117823f0fe1 0x94a738c0dd002d 0x2952739c70b0ea6 0x2e9c04b4e75881a) (w 0x210c12c8a55081a 0x39c273bc385157e 0xbc40eb40e981d2 0x39c62138425013e)) (q (w 0x39e6117823f002d 0x106a73dc25d04e9 0x9d270ec1af1c3a 0x18d273ec22d1586) (w 0x287c4994e7f8faa 0x2ff65fe8a9c943f 0x1b64740c579084d 0x1fac3fb89e1130a))))))) (q (q (q (q (q (q (w 0x3a162fc8d7c9d07 0x1a12743c45f006d 0xf447294e898d56 0x12ae25585a29d17) (w 0x3a361e88b630d9d 0x5140a180a914a1 0x311a747c691022e 0xedc1aa405580aa)) (q (w 0x251c5c888869d23 0x3a3c02a81449d27 0x15634881170a1e 0x2c22730c1591cc1) (w 0x1fdc3b889a51a9e 0x3a5631886da9a9f 0x3a3274bc5191289 0x85a746c0ed0c4a))) (q (q (w 0x34f427c4e998502 0x143e08b850e9a7b 0xcfa74dc4df0901 0x1e244f0897315ee) (w 0x224a74ec4270f0e 0x199428b4e9f8776 0x14644a145178cd2 0x43c06e81449d43)) (q (w 0x30c4497841a9d47 0x10c022808d011e 0x13a450e8e489d4b 0x45c724ca67022e) (w 0x2942753c05f070a 0x33cc08781470162 0x120423f8461147a 0x118602f83851536)))) (q (q (q (w 0x3a94753846f1d42 0x1f4c5204ea9870a 0x13dc22f8683154e 0x355c746805b0292) (w 0x16741c28ea501da 0xdba755c05f1d52 0x392270ec92f1c3a 0x28f2724c11700be)) (q (w 0x22846384ead955a 0x2a9c12680990b9e 0x109c19783db06e2 0x221c6a781cf0aaa) (w 0x1464494883d1222 0x1fac3fb87d1130a 0xe142c685e51426 0x3aac7538ea51d2e))) (q (q (w 0x22f2450c3851d52 0x3a9c4508ea98a32 0x1f9a753cde71143 0xe140a28a5501c2) (w 0x3abe22e847e9d57 0x1a44237805f1d42 0x17c7574eb19142 0xe146958eaa9d67)) (q (w 0x34ac1b6827c9a57 0x10a41ed82ef00be 0x1a543fb8985084e 0x251444385e5039e) (w 0x22843488675070a 0x3ab21b6ceb11d4e 0xdb2450cb1d1626 0x17c450436d8a32))))) (q (q (q (q (w 0x299c634844e9143 0x45c2878b511c86 0x143e130868f070a 0xdc4175805b012d) (w 0x2af434185db1b9e 0x1a3c1c280ed16ba 0xe143478ea504c2 0x2bc0a44c6986da)) (q (w 0x23ac067832f004a 0x8641778a1f0ed2 0x73c02f874304fa 0x1a3c1c28887117a) (w 0x165c72f4d2b84c2 0x34ae28c8d2a9cbf 0xe143478ea50a1e 0x1a3c52b87429d4f))) (q (q (w 0x3a9c1b64a5784c2 0x1a44724436d98d2 0x3c43f84c69870a 0x3a9e28c88fe9c93) (w 0xdb61b68eab98d2 0x3ab650e80f1089d 0x29443418cf309f1 0x5140a18e6700a6)) (q (w 0x2282528c0ed070a 0x3a8c0a28d930086 0x11bc1c280ed00be 0x1fbc5094ea398d2) (w 0x3abc40189431d63 0x14644a28e9300be 0xdb4634846f1d46 0x377450f88ea86db)))) (q (q (q (w 0x52404b82190382 0x22f402f805b0e86 0x3b452881130a32 0x143c695868f070a) (w 0xe141b6868f1d4a 0x39dc476405b9d56 0x33c0788017134a 0x17c1c28145143a)) (q (w 0x43c08988a086db 0x1a543fb877106da 0x17c757894b0bca 0x210c1c28c6908de) (w 0xdb602d894d117e 0x143e07080f1002d 0x339c1ba8333002d 0x397c3da48a18d1e))) (q (q (w 0x43c0898017012e 0xe1402980591142 0x2286130868f1086 0x51a528c1131c55) (w 0x3b45e74ce79c3a 0x29446734d2b9086 0x1a3c13088a11a56 0xe1402d884306da)) (q (w 0x37c087814480b7 0x8bc6e3888086db 0x5141ac8dfb0086 0xdb61b6888181e6) (w 0x17c02d8327070a 0xe1402f836c80b7 0x88c1a3436d864e 0x7410187349143)))))) (q (q (q (q (q (w 0x1545338eac94a3 0xe14348811719ee 0x15602d8adb00be 0x232202dc4f11c95) (w 0x1f6a533c3e907c6 0x1a5c36b46298c52 0x16e088805a99cf 0x16a24ec3290939)) (q (w 0x118c27d405b866e 0xec01e836899ef 0x38764d18be29a57 0x9ca06ec0dd00b5) (w 0x2bdc36b854b0c62 0xda41b2824d0cd2 0xb641b142738d1a 0x392e122835a86d3))) (q (q (w 0x11fa139c0ff04e5 0x23e42134e5f806a 0x8ce1198aa49cef 0xb341688cf906c5) (w 0x5746fa8012954b 0xf444494cf9866e 0x275c36c4df5879e 0x31fa4ebc6a30126)) (q (w 0x6d40b44c7f81de 0x3a8e1e88a349d27 0x9ce53c846d04e5 0x38760e785431c39) (w 0x107e3b9841f110d 0x165c755c3351d11 0xe8474983a69d5b 0x248434c8c829d27)))) (q (q (q (w 0x2e7c147800a9d6b 0x13ac27684510742 0x25b41dc86830cf6 0x3ae63468eac9d6f) (w 0x233a75dc68d1209 0x2d4e4cb89e116a6 0x2eea724c0e11c91 0x150c43e4bbb819e)) (q (w 0x2eee48380ed1776 0x1fe275ec6151ad9 0x315c14a4ebf8462 0x388a14ac879079e) (w 0xa541e78c57045e 0xbdc70c429590f2 0x388e1218ebe9c33 0x2dc412682ef17bd))) (q (q (w 0x26143b882a1084a 0xfa43f587f7132e 0x131426186da97bf 0x3b0610c8b709d7f) (w 0x2a3a5b2c5e516c9 0x6540fe4ec38b26 0x9e439c80af0212 0x80c06781410e16)) (q (w 0x3fc05c8219003a 0x25cc6838b71130e 0x1e1c3c4824d132e 0x5b40e78ca31716) (w 0x512762c3e90252 0x3a045d14ec780a6 0x1ff440489e1130a 0x15ec4ea8ba29d03))))) (q (q (q (q (w 0x275674086bf0aee 0x11b446c8a1311b5 0x133c067848119de 0x2bdc2be82190682) (w 0x6c3864ec99d3a 0x15342a8817b02ee 0x278446688271d92 0x1e2c3f787470f0e)) (q (w 0x31cc1a3878d0f82 0xd0418f831d039e 0x6e651878912e6 0xd0400d857715ed) (w 0x27844b98ac9019e 0x6e65187870f12 0x1cb438a8d7f01b5 0x1b3c32a82788a9b))) (q (q (w 0xe84107820b0d9a 0x2b240708a4b0ff2 0x6c1ed8a670d56 0x2b2c43c805f162e) (w 0x1544af805509d2 0x2a3c22e8a06841f 0x153406d88d90432 0x1dc421482f30e2a)) (q (w 0x23444668827130a 0x164c53445519052 0x236a3c6ce230e1b 0x1e3446c85e51d72) (w 0x1a5456480e10ff2 0xeec44a85510fee 0x6c1f683eb14ce 0x21e40e7805f162e)))) (q (q (q (w 0x83c4af84e91596 0x2e4528401b80aa 0x1dc41508d07130e 0x2cb43f587f7132e) (w 0xc6440d887f0ee6 0x13fc02f8ec4841f 0x247450989188aa3 0x33c2a8827319de)) (q (w 0x1fbc5b889870432 0xf44cb89e112e6 0x2e2c3c387890f16 0x4a410781cf1946) (w 0x2b2c274801b07d2 0x251412d8d6e8aa3 0x35f411189750bca 0x116445187e71286))) (q (q (w 0x13ac276845d08be 0x2d746ab8e8d0cea 0x244402f8ec5041e 0x6c0948519107a) (w 0x2b2c754401b8aa2 0x258446045518036 0x9cc4618a130f1b 0x13a44cb89e10fde)) (q (w 0x109c45e87870f16 0x154443b81cf0a32 0x15400d88af07d2 0x44466188808037) (w 0x13a402f89f9162e 0x2fea2a8c95f0716 0x1dca525c38b01e6 0x17c4404a519322)))))))))) (q (q (q (q (q (w 0x29345ee48818716 0x1e1c4cb89e106ca 0x52407f81c1084e 0x15441f4805f13f2) (w 0xe2c24e8b6100aa 0x3a7200dc01b01e6 0x2f8c2d4857b0aee 0x3a0c74086951602)) (q (w 0x277446d45518d32 0x182c3fe829d13c2 0x12e444a8a770446 0x1544533805b0ff2) (w 0x2af46ab845f08b2 0x13a40768df311b2 0x1a34601405b8d32 0x284c05088db0afa))) (q (q (w 0x234446688270a9a 0x388c2df4a8f839e 0x117458c80e1140e 0x10a454788d91be6) (w 0x26143b887ef0f82 0x200c40383ed07d6 0x73c5c88e1d1012 0x237402d88790a86)) (q (w 0x83a02dc4e91052 0x3b12107c1291596 0x83c70e8921109a 0x16c1f484ff00be) (w 0x275202dc0550036 0x2314457869907d2 0x16e02a801b00b6 0x33b2107c519128d)))) (q (q (q (w 0x2c044a180ed0c02 0x38747408551083e 0xfa428c89470d32 0x15402d8ea912be) (w 0x372427b401b8036 0x17c4fc804300b7 0x15461c5841f81e6 0xc1403a401b8036)) (q (w 0xeec1478b07057e 0x164c592461b8c36 0x17944818ad312bf 0x1fb453c8695120a) (w 0x4dc3f8898712e6 0x2b2406780e101e2 0x15400d88cb09d2 0x1794118890293ab))) (q (q (w 0x9cc126890504f6 0x179475d4a8f94ba 0x8c410689031d56 0x29a45f94ad389d2) (w 0x9ec12d8211120a 0x2a3c1f888e115a6 0x27843f6805f0d2a 0x261c3b38973132e)) (q (w 0x33c07080f10fe2 0x6c46589d51592 0x6c75384e900aa 0x13a45dd84f68423) (w 0xc044dd49d591fe 0x84428c89d48603 0x15400d88cb1166 0x27565b08ea68423))))) (q (q (q (w 0x5a00dc2110036 0xca451f8a2b1bf6 0x28ac00b4211876e 0xcb406f8358951f) (w 0x8461c5821081bf 0x3af2569ce7906b9 0xef451d86cf0c46 0x30fa583c6ab01da)) (q (w 0xb340e1809f01b2 0x109c1a080b90406 0x1dc446782a1084a 0x1fac3fb8997130a) (w 0xc641f4869512ea 0x171458d846e964b 0x2cb454b894c965b 0x2eee02f845d1d5e))) (q (q (w 0x9525eec0f11969 0x1c5412587550402 0xb3417981c304f2 0x1094213824d05de) (w 0x1c744cb878b0542 0x22941118b710ece 0xcec1f48841125a 0xeec7294bf39296)) (q (w 0x252c2f28bdd17e6 0x2c1c4448b251776 0x240402a88d70d56 0x113a583c05f0036) (w 0x31645f38d6f04b6 0x19ec276845908be 0x355c51d867f0cea 0x2c9619d80ed16ba))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10182728842672787832839),(1,13540207406371123019780),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(13,9371954901324368175201),(17,129659803073003585993244677),(18,609123023399700154888886550662),(21,96768634437765),(22,869298094389772316),(23,1391671665398423588),(28,145136608681988),(37,178125984538628),(38,6789122479188067098757),(42,1144037463540818073),(45,101167217672326),(51,4686036004052832501796),(54,140753461944496),(59,113945870734168820793319450),(65,14942214005766452543494),(69,139103590695093),(73,1396185707433091110),(74,869298094323638420),(75,95668115996806),(85,101166211170449),(89,140753462198417),(90,1148553157863235759),(109,119997251088368065554128902),(110,968376734759198867),(111,828761848245592211),(116,8264871014483444801632),(129,1396148323769114649),(132,10256777031044749778962),(133,10256777044239291965458),(134,102815008759955),(140,9408668240540568117395),(144,819742003801809042),(145,963857191877664914),(146,963870386419859607),(147,529893954117149007195187331208),(170,2150158270771006118226433197432850),(179,860289793879400594),(181,1004422576154566802),(193,1148553157863170223),(235,1947304454500553425822304321011718),(263,138552827412577),(264,9335061410430049263712),(265,8707709976289488380037),(276,163423802844805316831514509316),(277,1393944955634238029669111417706056277599240196),(281,71333560175307484032245923),(291,1062975421308838021),(292,1031440325292630150),(297,1324087980348203042),(298,1324114368627269666),(307,8523238035801391882390),(308,1035927981531652258),(312,563017030610755629),(313,945879890288414815214912389175),(330,9334881263696174563356),(333,11437229051169768382483),(334,59380540940324),(336,11437553318590417379366),(344,144294678971646624732074203901694396383236),(346,486445391383273517),(367,77078355922232001445683334),(380,869292046472691846),(384,4686036000204541804589),(417,11363649242107861958661),(436,11437481259347111985199),(438,12282405017),(439,855785096552431766),(443,609136321915761815484114206854),(460,7121289991997915218074),(463,855787295844155546),(466,7010609527555657932954),(495,8032626513990533241755717719015430),(503,33551713343930673396203569),(527,12349513881),(550,887298196832829572),(551,109412279795844),(552,950348591616016516),(553,1022406185653944452),(555,12913153249393756520478),(560,9076829517443700564102),(561,128658230165701),(565,21878194247),(567,15436792007),(573,891820489164595336),(574,114362498449553),(584,269902968788186869195566759980),(585,116009349464196),(586,923326993851793540),(589,144296506903534699018170883200149044117508),(590,1139513522411446420),(591,986377388634980484),(592,1058434982672908420),(594,128657491853447),(597,4021700975135876497412),(601,9408708775686597656746),(602,38388006913675606127575060),(604,918837139931947165),(605,1441221706257014815),(607,11806353092076055748637),(611,118210654806169),(612,1139511323186667673),(613,102816485318804),(614,57430765657770610398552216),(625,262469585527588075253608267780),(626,9076622342513851834518),(627,1837518131762454546),(647,1008895387241717856),(650,9445881507351006257286),(651,4538385488073688784932),(675,262472305979671133941301526556),(678,51177326554227825285614408649511403526),(680,1482905),(682,837725059920863261),(683,12913288357382577635358),(684,1648378493627318318),(694,1008928926708973726),(695,1144037465621479582),(696,1144037465621446814),(697,1144036915530088606),(717,1053968771944571042),(721,2804215866271046090756),(728,1212485),(736,9408695264887715373203),(750,130857387475110),(752,130857387614374),(753,9113493306615820222627),(758,15237560105068705497138),(765,131403183644834),(776,247607956756579826726766428164),(777,1878069770264682516),(781,626468691797418628885549121668),(788,1153060608197222573),(794,1648386740300103726),(795,106115154436232),(802,9445881518899972595902),(803,77380661420849021597499567),(804,1148553160413692079),(805,1144045712696983726),(808,9445881505704087896241),(823,1945622115810689074),(867,846777347407757476),(879,1157565307470667926),(885,1153061708313116862),(886,8412399873894994190360),(899,74356870862036485904154771),(900,1711436585125912605),(901,14499438098204019703812),(902,15369273507),(903,14647012050793696116740),(904,14794586003383372529668),(905,1157550457016320096),(906,14610172612439680614406),(907,15089733908562725355524),(908,15089787958356128956422),(909,2398342471100536193044),(910,3449141),(911,2924648),(912,14351918195407746891782),(913,3514653),(914,3547417),(916,1148557008704118918),(917,1769964137351897106),(918,14462598659850004201478),(919,1878068121400131634),(920,1715938534814793778),(921,71333523232275341860118673),(922,163418362088262686699541282820),(923,3252501),(927,57178161823764),(928,10293688548984243838994),(929,1040432130243633288),(930,3350811),(931,3416349),(932,9224218816401341014189),(933,3547421),(934,345767763136843860664083333211401401696419),(935,6936791018365638623365),(936,123615100264523036400721926),(938,3252519),(939,3350823),(940,1346637318593495086),(941,2150098839976533167854894152990724),(942,3481901),(943,517249968874847473924858459855352206852102),(946,3350833),(948,2398315446753187594260),(949,169882935853115),(952,3547445),(953,25234210844),(955,3449143),(957,3547447),(958,3383611),(959,3416379),(961,3547451),(962,89070240825423),(966,115460801331252),(967,57178967113760),(968,74355727132375418844422291),(970,3252549),(972,3252551),(974,107605761626497342771732516),(975,33551602663466231138893870),(976,14610298737421724516418),(977,141304223744096),(978,15053020595190753755202),(979,3514711),(980,14499618272979467206722),(981,3252569),(983,144294678971646624732516993322805295824902),(986,1107989974287311011),(989,774708206148550700),(990,2875675),(991,3121505),(992,3514721),(993,1144003375592931454),(996,3416421),(997,3449189),(998,3121509),(1000,3383655),(1001,105015240040582),(1004,1026909785281298532),(1005,1153060608666984621),(1007,14056905430107817787460),(1008,1860053722890649650),(1009,729668911339962396),(1010,1035916984536039526),(1011,963859390498111574),(1012,810737003167514676),(1015,3449209),(1016,864780198695960640),(1017,1108009218089869510),(1020,819744202422255670),(1021,729666712316706840),(1023,4612172457769041264672),(1024,1134996176338190460),(1026,1112493574183149722),(1029,140204713009360),(1030,6936768500367971164203),(1038,9224218816401005355167),(1040,75564763632451740893315206),(1046,565269),(1050,126456052408487),(1051,12961311711839042777250506621497425924),(1052,139103120875674),(1053,9408708775135029731462),(1059,828762947018973320),(1063,9445872482010748420140),(1073,108312365498509),(1075,7121298999746791448729),(1088,99517748945042),(1090,1053962173263609884),(1102,842271546542178436),(1104,1387164214124453908),(1115,8080516166485946712196),(1117,824258248618221716),(1127,1396149973036736534),(1129,968378386040152217),(1138,9445881521098995540151),(1140,1441187618846335024),(1148,176475307679764),(1150,1139548160517431469),(1157,15235039383),(1158,119697676230353639839383581),(1159,196266382622740),(1161,842257802781163667),(1163,123709756498079),(1165,1067479020399337635),(1167,1148521271623344298),(1169,1139541012483776675),(1171,14647012061241271173124),(1173,135255434125478),(1175,9076640358562769715350),(1177,1441221704109482016),(1179,1876116),(1181,129208119943341),(1183,4686035995256739479588),(1199,15839568035),(1200,1876178),(1201,14362542177),(1202,1040432681274704008),(1203,140204712976574),(1204,1013405584475791494),(1205,15369781381),(1206,102815948365981),(1207,23575861470594266571079686),(1208,140753462198445),(1209,3416373),(1210,57178296066084),(1211,1697925787183579228),(1212,3121256),(1213,68727664902248),(1214,140753462108305),(1215,208915598770235),(1216,968371786755547283),(1217,2150158270771006118228631549427716),(1218,3547457),(1219,169328482099220),(1220,3481957),(1221,38388006913682204338290733),(1222,9076816020391130185906),(1223,207262304305184),(1224,207262304419872),(1225,1053968771944571045),(1226,1153051259328299153),(1227,3383607),(1228,2629943),(1229,9445602264933595521200),(1230,1031425481885761684),(1231,3416445),(1232,3121473),(1233,209461327675424),(1234,169328750534676),(1235,3121461),(1236,101166211080337),(1237,15504023725),(1238,63144820948320800601846590331817443373),(1239,1148539965200285846),(1240,3375208),(1241,106114013495449),(1242,1013416030708703366),(1243,96768030212135),(1244,792721505616273548),(1245,1387164214124494893),(1246,95118293147793),(1247,2531432),(1248,846776247694688413),(1249,1153027620230914201),(1250,1013405584475758726),(1251,1253523),(1252,3121467),(1253,77380661420849020725108919),(1254,11437373172956055117849),(1255,16020111928430140967780360),(1256,135254830145734),(1257,9445764393419662459025),(1258,864790644525899840),(1259,4685896367176019271718),(1260,135254830145686),(1261,15504023716),(1262,115460939186890867376906362),(1263,100065961246871),(1264,3383679),(1265,103366442524819),(1266,135254360244374),(1267,1067479019862401172),(1268,1445689568937787414),(1269,2398355982999064150038),(1270,14094073925),(1271,9076761955752708694168),(1272,2150158270771006118235229424582662),(1273,14093884496543291498551),(1274,1004422574141300882),(1275,140753461969089),(1276,828761847507370120),(1277,115457101795688694222929959),(1278,140753462198465),(1279,8301904129062719373448),(1280,8412440461270913384512),(1281,1157564200911634496),(1282,801725406134829203),(1283,8449631210636796018820),(1284,17181712544),(1285,1859780),(1286,15839568068),(1287,56631627382820),(1288,15101116552),(1289,25233776741),(1290,869297544769216676),(1291,101715093749812),(1292,1026920231916568620),(1293,986391134744920196),(1294,828746454143230088),(1295,4685765761137155276832),(1296,11878793260),(1297,1153060609606557877),(1298,869294245496012936),(1299,95118897217672),(1300,869298094323474579),(1301,846777897163366547),(1302,9334921797192333541524),(1303,554655172975874786884079247508),(1304,828759099466383399),(1305,14698446996),(1306,140754468438189),(1307,7221003337553885376090680167538786),(1308,15101075616),(1309,1794196),(1310,729663413110751364),(1311,103366442524835),(1312,68915560930597689567019140),(1313,106114751643782),(1314,1711436586065633325),(1315,828761849185206425),(1316,314474552895314696800511041572),(1317,12148015257),(1318,1396185707433091094),(1319,106115154436246),(1320,702597280158711836),(1321,9076838540037057724553),(1322,855785096552407190),(1323,8523427186984063484040),(1324,869299743993495686),(1325,465518653890705178656339263620),(1326,1396149973036736550),(1327,7748100940851172515876),(1328,1148555359436677303),(1329,1387138925356941332),(1330,828752500516978732),(1331,837769594772398143),(1332,15369781412),(1333,107602884474902175663259684),(1334,1720453),(1335,14020912673430744506413),(1336,57430913249740898260172950),(1337,208915598639163),(1338,77379775860010752679313542),(1339,1711437685778587693),(1340,127008023134358),(1341,1153061709118496958),(1342,140754603188460),(1343,208915598762085),(1344,1139511872942653613),(1345,63144577091456966753701091441725644806),(1346,1153060609606656197),(1347,14093884496543895527471),(1348,101167217877128),(1349,77379554427023722558980240),(1350,139103322112173),(1351,554653963902589310454398484576),(1352,130855843790957),(1353,139103590695085),(1354,6936791021115491508372),(1355,139103724937412),(1356,16980123821),(1357,1031425482019856520),(1358,619026846056096037842839535750),(1359,140752589136025),(1360,125906430828680),(1361,101166815166600),(1362,115463853326514027334344751),(1363,74355948493304302486552710),(1364,9076834030389176770662),(1365,9076667381809868628118),(1366,101166882250888),(1367,1148524020670529670),(1368,3137917),(1369,15503909014),(1370,1153060609606557853),(1371,797232802361991302),(1372,16980598910),(1373,140752589529248),(1374,1859732),(1375,842274297670394006),(1376,9408947465916891193494),(1377,97318390186118),(1378,139652339056737),(1379,14093884498192760496190),(1380,1761428),(1381,14429692057),(1382,140754468438203),(1383,140204713132220),(1384,9445881521098324631742),(1385,67706782702952795746746464),(1386,1148522920890466438),(1387,58337459887358198282248288),(1388,127008761372838),(1389,139653010866302),(1390,129757741351075),(1391,6899906528621112754323),(1392,1040453574143393942),(1393,7932955736791659724950),(1394,1139516818797723672),(1395,15839568098),(1396,860288695710113928),(1397,999919527893885082),(1398,208915598639155),(1399,1603340847884836900),(1400,725165861937872960),(1401,140754602819759),(1402,140754468429981),(1403,1720444882952634419),(1404,11585127269531094761514),(1405,127008022773910),(1406,65893984296366659362726035),(1407,169882936098924),(1408,208915733127276),(1409,1004400035360940166),(1410,10293580449398241935364),(1411,628950012780069943908995424309),(1412,169328750534692),(1413,77380661420840771300737158),(1414,1153027620230865041),(1415,1761485),(1416,1148553160413692087),(1417,13288808581),(1418,15772459204),(1419,14094114949),(1420,125908175495301),(1421,1876183),(1422,11879563398),(1423,13134748372606458282020),(1424,3137845),(1425,210560033898516),(1426,38385231357133355324370288094891925557),(1427,9224241334949502181530),(1428,15369633990),(1429,1794244),(1430,15369560167),(1431,208915598770275),(1432,125908242694253),(1433,1441221704109449264),(1434,114861087508179586827198500),(1435,208915598630941),(1436,170427993702407),(1437,127006143783075),(1438,140754468831459),(1439,65893320078453872773988488),(1440,128655344099495),(1441,2056397),(1442,923341289315139741),(1443,13208620915095327490118),(1444,140753327751361),(1445,13758529669),(1446,31435797993673398709297188),(1447,1441187619047448601),(1448,968375087236694163),(1449,8377244297794979301006968348926005),(1450,9076838520244976148658),(1451,279253417023684628),(1452,2056388),(1453,846777897163571357),(1454,14094147737),(1455,9445602261634255159359),(1456,14429888665),(1457,2056340),(1458,1612349146651205702),(1459,139648178307169),(1460,228702781161504),(1461,11437373172956055093273),(1462,815249400700108957),(1463,1582191373794443236556237485244420),(1464,169328482099236),(1465,127008023019673),(1466,37783433354957087979618340),(1467,7121271974300132548756),(1468,13154803860),(1469,882806694182420628),(1470,882808893205676180),(1471,1107991623756079261),(1472,1387141124380139545),(1473,2023620),(1474,1396146124611698710),(1475,842272647731773588),(1476,1153051812507025584),(1477,2398355982999265525792),(1478,139652339056665),(1479,869298094323564692),(1480,1711437685778554909),(1481,1711436584387567645),(1482,74356870952116174965637269),(1483,16624685518704097037041672),(1484,140754468946125),(1485,1148544912666878115),(1486,101166882275481),(1487,13758603397),(1488,102264782725178),(1489,1720444885033271358),(1490,101166882275473),(1491,12349390993),(1492,6936818032816577216659),(1493,37782916828106973113630756),(1494,6936818041613744103564),(1495,1144045712361414830),(1496,1108003719927218271),(1497,106115490029731),(1498,1148522920622030982),(1499,837765198806908986),(1500,1153027620231119008),(1501,1139536614839754848),(1502,869299743725060230),(1503,828750302635262097),(1504,1153061707440644256),(1505,842273747243393177),(1506,842273746370896019),(1507,7121294495598011400220),(1508,869290396399935622),(1509,9076653869361651925167),(1510,9076798001593969991833),(1511,8523220004908194398342),(1512,9445602263833278415001),(1513,1153061707843240112),(1514,15034138776),(1515,77380661164111403284799648),(1516,1153052360249286801),(1517,3813556047655863219273580453986451),(1518,1253509),(1519,13909457590949675196469),(1520,7121298999746791473305),(1521,208915733127260),(1522,15369535661),(1523,619044377214654560521313239220),(1524,1148547662855282864),(1525,93698540214661191054016534),(1526,125907236135076),(1527,1153052360450637933),(1528,7121163872514973270161),(1529,2542589874214412842934680491021010086662676509),(1530,7121298999747462693024),(1531,1153061708850094270),(1532,8670825501939333521581),(1533,101165808427156),(1534,4138077081123561902506967917707388),(1535,9445602263833278390425),(1536,532372554352735999789439778950),(1538,9445602263833748152454),(1539,15101313184),(1540,238048227270692),(1541,77378373754336014710841478),(1542,9224227824150619988131),(1543,17181712606),(1544,140754602959063),(1545,8781690615065086386346),(1546,1040449724376080518),(1547,1008895387174584452),(1548,1744450644276205706123557501714436),(1549,130857387704535),(1550,77077322904561674620371104),(1551,609131486839735705318500524178),(1552,15101075609),(1553,140203236540591),(1554,169337945022517),(1555,123157517369398),(1556,963859390900879492),(1557,1605779),(1558,1148553160413692070),(1559,140754468438142),(1560,104465954168967),(1561,1148549307223376006),(1562,1148541613997809824),(1563,62642445476897851486942866028865372166),(1564,752189108969980052),(1565,93697912953314442981335090),(1566,140202833346705),(1568,37887541377321827859103476480848560132),(1569,56523776100114064710279313),(1570,106179065807071620372715647736749119029252),(1571,109413689352324),(1572,633902378359595173931130159238),(1573,135254360342663),(1574,1139548708125474840),(1575,140754468847821),(1576,1053962173263740972),(1577,1053962173263904832),(1578,2251510887994791519974630409420804),(1579,846777897163399315),(1581,846777897163530403),(1582,1819515279467397166),(1583,1053962173263806516),(1584,1153060605445701684),(1585,1139541013557887076),(1586,1139541013557887020),(1587,1126020317460291743),(1588,14429905049),(1589,140204713132261),(1590,1008892082800304153),(1591,963857191877664917),(1592,119688341966159519812812806),(1593,4685765761137155244052),(1594,169878909075504),(1595,1153060609606459549),(1596,11806488200064876650521),(1597,129757876101325),(1598,14093884496543291547707),(1599,6936804533563640979589),(1600,1108012517093662759),(1601,227057338966066),(1602,210015244730447),(1603,1720444884831445023),(1604,1744450650320982405170890815881220),(1605,14462679751585358856222),(1606,1139548160047669421),(1607,141304223744064),(1608,141304223498319),(1609,1441187618846138393),(1610,75566940325728392431321220),(1611,1139514621720625180),(1612,815240603533221912),(1613,869298094457921684),(1614,1139514621720789020),(1615,1860086709849972795),(1616,869298635421351964),(1617,1441205211435089949),(1618,11585104751532957933594),(1619,869298094457921700),(1620,1139541008322428956),(1621,139104126533676),(1622,13208945208903181590626),(1623,1139541012483932224),(1624,140754468946149),(1625,1441205211435089945),(1627,1135037412856406140),(1628,1441187619047464985),(1629,1062975419295498403),(1630,980472087565787576298069237766),(1631,1396149973305188374),(1632,564532698138107373520033136656),(1634,8264956585624875040796),(1635,3501383072076922303766703468608220092350824471),(1636,15369781453),(1637,628911625031406149845175746576),(1638,14093884496544365240375),(1639,130857387352227),(1640,386269332112014665571836854288),(1641,96725650673923516201844767),(1642,1720506457818873950),(1643,127008022913171),(1644,6641530511650326749316),(1645,1058448727910678691),(1646,28683330126454147512456834814838538996538088325138),(1647,122060489056413),(1648,125907840114852),(1649,1144029764945854590),(1650,14093884496544365551703),(1651,1720513054888542270),(1652,7121294495048188510236),(1653,77378373727307819138678941),(1654,15839568020),(1655,15369273492),(1656,842272647731773593),(1657,887309743919513732),(1658,129757876101284),(1659,1053968221517529236),(1660,619035913626977496358974627987),(1661,15772475607),(1662,1148557009979187357),(1663,15101100168),(1664,819743653069250706),(1665,140752588628001),(1666,102816686710957),(1667,11437553318590417379350),(1668,128654404575399),(1669,9408947493956786774206),(1670,129756131000460),(1671,9445881521099733590183),(1672,1441205211435089951),(1673,1441205211435032607),(1674,1053968771273293926),(1675,140754468774014),(1676,1466516),(1677,74357461333486678307946630),(1678,15237762763203378167878),(1679,9076761955202818662552),(1680,140754468692156),(1681,9445881518899301408958),(1682,8634058123378244501636),(1683,1153060605445750842),(1684,106389051217826614904102941),(1685,170428463505415),(1686,1761476),(1687,869295345544568996),(1688,15385471825980966084706),(1689,882806694182420633),(1690,4686036004053637849120),(1691,56826376503412194704334981),(1692,74357461126304602573029509),(1693,21103644591356310488466182758950109190),(1694,1387224147104800804),(1695,169340294701109),(1696,117658147291287),(1697,419240837358325359305714266051415610802180),(1698,119997251088368065554096134),(1699,169338883973170),(1700,114861087508179586827198532),(1701,435579043897361967706576557386363226685446),(1702,980563363679120083354257047618),(1703,7646782886665987351421507783270406),(1704,208915598680155),(1705,16577495188),(1706,101166882259089),(1707,13154623641),(1708,15385071003414905503812),(1709,14094344349),(1710,101166882259097),(1711,1720389),(1712,1053962173263945860),(1713,262472306053471621035021844508),(1714,1387137825644011555),(1715,208915598762029),(1716,1153061709118496927),(1717,1144045712898310318),(1718,1053965472738410592),(1719,135255702692006),(1720,106115020144804),(1721,76473302712111278415315100),(1722,91882088771732427979923472),(1723,982954919004746136508650536964),(1724,13134550210372348305444),(1725,107605761608481292780216356),(1728,13960265881),(1729,633901773896442156293545099420),(1730,3448936),(1731,3539048),(1732,13208337187768711389231),(1733,6789217065776431997076),(1734,9224480046622352752787),(1735,10883930309550351187974),(1736,1053968222054465700),(1737,828749752879448200),(1738,7084364974254185283648),(1739,7010591510956984156304),(1740,140751448440941),(1741,117660226895897),(1742,1040432131048939656),(1743,824246703410585736),(1744,9445881521099733713071),(1745,1148555360443310255),(1746,77378373745328265700499632),(1747,9408947465916823945366),(1748,986391685037916307),(1749,945855438422851716),(1750,11252991316006586122306),(1751,982944340424173133789904551940),(1752,1139515171880214682),(1753,1144013822228578430),(1754,9371792767341615685758),(1755,1153035867575066800),(1756,125906430853253),(1757,9076838516946374115478),(1758,13154574483),(1759,101166882275461),(1760,828761849185075237),(1761,1148519072331612335),(1762,1107986675685277831),(1763,950359038251647110),(1764,950360688592846982),(1765,11363649245406598373396),(1766,9445881518900173562039),(1767,9076626847213796245663),(1768,980563363679120080605477978178),(1769,6899861492624503496844),(1770,229256563884124),(1771,135255904018595),(1772,70730425507637967457575008),(1773,564555066070044688018870173828),(1774,1107988325019869359),(1775,9076838516946374123696),(1776,9076667381809868628134),(1777,135805525598372),(1778,4612235513110821486637),(1779,16577175705),(1780,1144042962843959422),(1781,64684320570944889342279825),(1782,169882935984220),(1783,9445872482560169451654),(1784,108862456864904),(1785,15369650324),(1786,1139514620110077996),(1787,4340955645615260336688058367803525),(1788,828761849185075333),(1790,628930063622343284177279025278),(1791,9371720677856370925605),(1792,140754468831358),(1793,7748194942241065255946335701008450),(1794,140203236311206),(1795,8080520683829603762316),(1796,1153061708178522287),(1797,517250301749810843667535316035428029693958),(1798,1711436585126076493),(1799,1711436584656314445),(1800,9371972910221762240575),(1801,9408979023553500029150),(1802,139104999710908),(1803,9445881518898898723006),(1804,6936818041063988297868),(1805,129207986045092),(1806,4686035998006323953693),(1807,95668116070537),(1808,77078097627279823683657872),(1810,13540261456164526620678),(1811,1153060608666992827),(1812,1108012515215204515),(1813,8523224525001167274118),(1814,1053967671761666148),(1815,783714856385847430),(1816,64986551989819749617008774),(1817,869299194305118368),(1818,1053962173263577112),(1819,7932928698149116207240),(1820,9445881518900173824215),(1821,230905965682796),(1822,869290396399902854),(1823,5192928283521803664847668568522886),(1824,1153061707842977937),(1825,1040435979809398934),(1826,140204578537635),(1827,9298028311789867204636),(1828,864780199165861952),(1829,6936791021115491385477),(1830,75566940339247988480319622),(1831,14429888669),(1832,628947897418140034792131305635),(1834,1067476268599771232),(1835,119686534126683053747314694),(1836,1153060604438880382),(1837,1026922973514604573),(1838,1012658528587207463445446500358),(1839,108862725226629),(1840,56826413320329801267052684),(1841,1720444882952659003),(1842,55617007876359857164566661),(1843,6789108968389319229585),(1844,729664513293467780),(1845,1139541008321970204),(1846,963869837133758550),(1847,864790645331607616),(1848,53171067135856878937199985573459329030),(1849,163424407381511107640194809860),(1850,6899911046515062464662),(1851,2398355982999265476628),(1852,1008905833407463520),(1853,6789226074625692434568),(1854,55616971023409604486824070),(1855,1765480330611736622),(1858,8744738593318530015318),(1859,738671712145571973),(1860,9335160511064274591922),(1861,139104999547037),(1863,7932928714643803938964),(1864,9334894775594569318564),(1865,619035913036677177452637946002),(1866,1720506457818644542),(1867,126458199326817),(1868,8338730053320861573163),(1869,13288743048),(1871,9334903784443023360044),(1872,125358687682657),(1873,140754468315293),(1874,9372053980518251159687),(1875,117660629868608),(1876,117659824562228),(1877,9335160511064274591907),(1878,9335160513813053661347),(1880,28253675621),(1881,15369552025),(1882,1860125193092489266),(1883,7785381785850579492998),(1886,9335119977568653639776),(1887,210015244378174),(1888,169335864090677),(1889,139103590187171),(1891,828746454143238277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2391772,get4 s2391772 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2391772 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x300e116825b04f1 0x300c61fc9c7002d 0x22245ee8bf3060e 0x252c2f2894d164a) (w 0x1a8c5ef86951776 0xfa402f8b0711da 0x15400d88d71202 0x5c0298df6960f)) (q (w 0x3cc6e4832d0656 0x27aa592c38b1086 0x5240a281c101fe 0xe2c07983e900be) (w 0x84447683211202 0x6c46b8b07117e 0x27ec150421180aa 0x27ae1f4899713c2))) (q (q (w 0x1f8415085c90dad 0xc641f4899713c2 0x1a542828c368b93 0x17244678ba3150e) (w 0xfa44cb89e113d6 0x33b44a545058d32 0x2c0406785e50c02 0x1fac3fe89870d2a)) (q (w 0x210449685050ece 0x2acc28189408a0b 0x27844678ba301fe 0x22922e4c3e9132e) (w 0x16a4154894b1356 0x2dc459986951602 0x1d9c3c387eb0ffa 0x235c282894d0b92)))) (q (q (q (w 0x8444a7890100aa 0x182c69a45058036 0x8e40e088a50b93 0x11741ac81491296) (w 0x235c59284f900be 0xe2c42180f31b92 0x253c28288bf16c2 0x15400d89010422)) (q (w 0x27c16688368037 0x846212842714ba 0x6c282cacb15b5 0x256c5098956906f) (w 0x8640678a7919de 0x233c5b8898701fe 0x265c4b987ef09d2 0x1e1c3c4878b15b6))) (q (q (w 0x37fa421c9511946 0x11746f489570c36 0x33c51d84f908b2 0x186e5b889870432) (w 0x255c5098cfb12b5 0x13e422c845d1bd2 0x3b0a4d5c4e91476 0x256c50989570462)) (q (w 0x28f4556813714f2 0x10a417789ab01c2 0x1c744b9878b0fda 0x13a402f8b170c36) (w 0x23d444881cf10a6 0x22444218adb07ba 0x237c4848951106e 0x281a09bc0550036))))) (q (q (q (q (w 0x92427c461b81e2 0x2522124c45d13b6 0x231c4a8851916c2 0x4de00d8137106f) (w 0x7446780b90421 0x38411887c28423 0x117450384f90b7e 0x214c56d84e91632)) (q (w 0x359c3d78d4a9087 0x1acc67b49ab9a26 0x37b24f5c67b0d6a 0x23d24fdc9bb0c16) (w 0x1dd425c899f14e6 0x3fc08888cf0f86 0x7040768b0f0282 0x2c5c65184271122))) (q (q (w 0x2dc3e144b989d2 0xc644b98d46940f 0x29e408887c29567 0x1fb4509895b1676) (w 0x2c5c1ee88f51566 0xc644fd88ad09d2 0x1b0c2d486949567 0x25cc4cf87ef16e2)) (q (w 0x2acc25c87890f16 0x2b6c02f89fb115a 0x210c4ab831912a2 0x150c28288908973) (w 0x4dc4ae89510972 0x6c484805511be 0x362a00dc01b106e 0x18b4367405581d6)))) (q (q (q (w 0x12e62c885bc826f 0xc36410830d0e65 0x1972282cd670f5d 0x286c1d1462d8c62) (w 0x1fea399c6b502be 0x1b423d7c22f047e 0x28fc64c48378c46 0x16cc48c4843879e)) (q (w 0x2a02559c44b088a 0xd5a540c32706fa 0x9d256dc32706fa 0x2a42583cdcf163a) (w 0xca47484a918c62 0x2c961be88dc9633 0x1cc33d84f319f1 0x5745178dd3019a))) (q (q (w 0x2eee11b8adc945f 0x27840498c810dad 0x31b42134bdf932e 0x8bc11f87ba97e7) (w 0xecc42b4c378472 0xcc67f4c5990ba 0x1a3c5aa4027804e 0x320611f87e296ab)) (q (w 0x29dc30587cd15dd 0x2c743d782768f9b 0x1a441938dcf16a2 0x25c17586609933) (w 0xdc46e78b1d196b 0x106c04484db1d4a 0x1bf464c8c6f093a 0x373c1ba83711d4a)))))) (q (q (q (q (q (w 0x3266347832704c2 0x330e223844b0b95 0x229c02ac23900a9 0x11a45a34cf79116) (w 0x33fe1178800968f 0x387a6bec60115dd 0x35fe0a181490226 0x1bf430e8b3d0b75)) (q (w 0x362e2378a10967b 0x25a6f6c25904ed 0x9da6aacb1d1aaa 0x37de58e8d5504ba) (w 0x4a6fdc1990421 0x16b267cccf90d66 0x9526ffc4450896 0x394e1c98e23840e))) (q (q (w 0x75a65ec1c51979 0x9145c3419d833a 0xf361e68a349d03 0x28d635583b70d99) (w 0x3a0e35386a91109 0x3a363d4875304a9 0x1f6a2fac5f50b35 0x361440847db8c4a)) (q (w 0x316662c88589b0b 0x25a02ac38b00a9 0x37ec5b84e9185ee 0x1dc46838427130e) (w 0x1fac3fb8997130a 0x10c08f80969bf7 0x3abe18f83409d3b 0x2a4a74fc3b71d3d)))) (q (q (q (w 0x189465b4eb98b1e 0x2561df8094996f 0x38a25d9c3c31765 0x1a1c3224e298d1e) (w 0x2b063458ac08c8b 0x38e26d3c68b1b4d 0x1a246854e398d12 0x99e19782669a17)) (q (w 0x1d3a5f8c1f117e1 0x1a94567474f8796 0x33e61dc8cf89d77 0x3a6a119c3b30465) (w 0x39456f4e9b80ba 0x3b0e1bf8a2a95bf 0x377a554c6911551 0xe147104ddf8cee))) (q (q (w 0x39f60078e7c9c43 0x33da732c0051cc9 0x25b46fe4cf78716 0x966e280249bfb) (w 0x312269cc0051a71 0x1a3c7284c498d16 0x2f6e1dc8bda9ca3 0x28d24ebc3f113ad)) (q (w 0xe041bb4ec58dfa 0x2c1e6e28b0686ef 0x33f23a6c3310e99 0x1a2c7104cfd8d4a) (w 0x9619780249c43 0x34e268dc68f1a35 0x1a7c03b4d398d1e 0xdde347837680ef))))) (q (q (q (q (w 0x672282c2f10a09 0x6762138425013e 0x24a764c14b02f1 0x394e19086a31ca6) (w 0x664643866906c9 0x3b2e51f87e2990f 0x3252766cc3706b9 0xdba767c00b002a)) (q (w 0x3426540837d1a12 0x1282571c37d15c5 0x28fc6188031018a 0xdf4684835506ae) (w 0xedc19483a11b62 0x8542cd40c58d56 0xc464a45fd8bfa 0xd5c51f8c31023a))) (q (q (w 0xdf4571869106aa 0x2b8e0ae87e486af 0x32561be868f1b75 0x327a684c37d16a9) (w 0x284264fc8e30d46 0x1d5c3ee4dbb80be 0xb642f88e530ab2 0x27840498af90dae)) (q (w 0x1d5e19089970efa 0xfe01f803d0b9d 0x337267fc23f19fd 0x39c3fd4e53895a) (w 0x12dc27a4ed181f6 0x1b4433d8c4d1da7 0x1b3a76bc6cd1dab 0x3dc3fd49239246)))) (q (q (q (w 0x11546bc4ed981ca 0x8645984d79867e 0x1ff45b88d471602 0x132598c3190ece) (w 0x33c51d404d81e2 0x3b7623184f49db7 0x17c4698b551b15 0xd42264edf870a)) (q (w 0x119c07884fc806b 0x3b8e37e8cb09dc3 0x2ab2131c26306dd 0x1aac6464ee5963a) (w 0x23f635588fc991b 0x1174534861b19dd 0x16462c88e1a8c37 0x1d32524c60b1491))) (q (q (w 0x29da70dc217051a 0xfa470e4ab19562 0xca41da8b5a9c3b 0x29b4072844c9dcf) (w 0x36aa774c4f709ea 0x25b47744dab94da 0x278c07d88009dd7 0x39407b80169ddb)) (q (w 0x3ade75b8eea9ddf 0x29fc59b831f0455 0x25cc4cf83411602 0x3bc622a8d2c9dd7) (w 0x87c11382231dd5 0x1c543b88d449dd7 0x3bce53b82f31012 0x39da77ac0f70325))))))) (q (q (q (q (q (q (w 0x109a73bc1c901aa 0x2d5a77bc1c10f0e 0x3447294ef981aa 0x2c0453981a30a5a) (w 0x267c1ca8ba3134a 0x1e243be89e112e6 0xc6c1f186990f0e 0x72406a8c728a5b)) (q (w 0x115c39587b69ca7 0x1e1c641852c8e57 0x14b6729831b0d32 0x3bee07d80e7002d) (w 0x270277ec61f0b75 0x351465e4eff876a 0x3bcc4c287710852 0xfb453b82231012))) (q (q (w 0x88c5244f0187d6 0x3bcc4c28cb89493 0x88c4c5880905e2 0x28c0c5498b94ee) (w 0x3bce27085808147 0x3c0e30786070f49 0x359c782c4ad0a8d 0x3bfa783cb0117c6)) (q (w 0x148c1f74eff8652 0xfbe5808be3095a 0x2daa784c219068d 0x1aa476e4f0b8642) (w 0x25ba76ec67b0d4e 0x2a2a786c3ed07d6 0x36aa787c4db1d36 0x1fe2788c67f0b2e)))) (q (q (q (w 0x3c4e44a896d19f2 0x22a44b68cf90fc9 0x13d422c8d609e2b 0x3c044c54d6194da) (w 0x19e42c98e4c9317 0x9042df8cef0ce6 0xedc36745bf88ba 0x19ac2d94f018d56)) (q (w 0x5de0a581769e2f 0xd94128824f16dd 0x322c7014f1986c6 0x2a2278dcc850f52) (w 0x44c0b44a8980be 0x28fc07788b7018a 0xedc24e8db11d86 0xdfe1bf8c310992))) (q (q (w 0x326224ec6fd153d 0x2a944b744c986fa 0x109421381cd0386 0x27843c58ebf1a56) (w 0x261c3b3871d132e 0x230c23688bc953f 0x2a261c58a889933 0xcfa6d8c5a91601)) (q (w 0x3b0e38789270436 0x1b5a316c62d0da9 0x202440a8b011522 0x25b43f24f1d8d32) (w 0x374c0398cf89e3f 0x1cc0358bfc99f3 0x1b5a5fec191031a 0x8bc1ad4f2185b2))))) (q (q (q (q (w 0x3c961be8df69e47 0xa16192828515f1 0xc9664286991271 0x25bc17a88331b59) (w 0x36b630786c2990b 0x3c9e488883d13e1 0x392a794c23906b5 0x14cc4fa4e4b81ea)) (q (w 0x1b9c2b28c3293eb 0x3c9a619c6f70dd2 0x4c7674f2b9252 0x188c53e4ecf894a) (w 0x23b41ee88d69e5b 0x3cc63788ea29e5f 0xd52799c6231109 0x2b6c1be80e31b66))) (q (q (w 0x253a79ac3cf064e 0xdf41b84f378dee 0xc9c11c86c69e73 0x268e4d186bc8d8f) (w 0x22a279dc40f06e1 0x2086478884b1042 0x30425e0c6f71781 0x15a43744c118dee)) (q (w 0x318e30a8c628ad3 0x3cf618c831b1191 0x190c374815b0831 0x38e427785670a6e) (w 0x29f4796861517ce 0x1b02796c68915ea 0x198a257c17b095e 0x2b546d046c189be)))) (q (q (q (w 0x14bc2b94da1812e 0x13c11d80369e7f 0x13bc2b38510806f 0x319630a8c64809f) (w 0x632114c3230451 0x21d27a0c191014a 0x35040624a819502 0x31619783a306ae)) (q (w 0x38e07a80e30f85 0x233a07ac2271aed 0x14521abc4271332 0x8846a1451595e6) (w 0x388c156499996e2 0x267c3c389ac855b 0x1a7c3ba89970efe 0x2dc410d8998935b))) (q (q (w 0xd040688ec29333 0x31ae3528c6a9a83 0x35026a1c22316e1 0x1a746a64d41924e) (w 0x8c413b4d778f42 0x29cc4d389a49d87 0x38161308e049e87 0x328a77ec4631df9)) (q (w 0x26861ee8b931342 0x2ae0558e9104ed 0x2fb2748c46f1e1d 0x14525f6c23d08ba) (w 0x2cec726451589b6 0x8e43588329170e 0x3a1e02b8e869e8b 0x34da7a3c5671071)))))) (q (q (q (q (q (w 0x7fe0ff8089060a 0x155c2be4d378356 0x1c1e19987069e93 0x3a1a25cc6190971) (w 0x28ba743c23b00de 0x632517c3b9066e 0x207404b4f4b82be 0x119401b8b790326)) (q (w 0x8ec0378e19000a 0x278c61b481d8772 0x3d3e1dd86cc9e9b 0x17941778bd31289) (w 0x16fc0e489430852 0x136c28a8329110e 0x1a5428d883f11d6 0x202440189850fde))) (q (q (w 0x182c14e884a9ea3 0x113c3ec8e690bba 0xe842e0826d0bf6 0x904117823f16b6) (w 0x3e477f83b50432 0x3caa136c3290d62 0x221a2e0c51b0a8a 0x1a742e08b5b8a36)) (q (w 0x118a2e0c6bd0d86 0x16446f185c31a46 0x2d6c59b8cc10482 0x1704300860b0c1e) (w 0x17944a244639ace 0x1a5461989430d0e 0x146c3f7883f0b7e 0x26417984290f16)))) (q (q (q (w 0x118a619c3290d62 0x2512231c3e507ce 0x16fc4a185e514f6 0x1fbc34a851b107e) (w 0x30cc23184270f16 0x366c358832904da 0x11bc74d426d9ea2 0x104456a8b1d1616)) (q (w 0x20fc47586b10826 0x146c46a44638a36 0x9b6231826d14f7 0x118e1f282f10849) (w 0x9b613681c11411 0x136c28a80991515 0xa0c294860f1e4e 0xe546b386bf0d7a))) (q (q (w 0x267c494883f0726 0x1e245b581030efa 0xf7421389ad0f0e 0x1a7c21081290642) (w 0x4b41b2410394f6 0x29ec19083dd135a 0x2daa081c26d0206 0x228a136c32107ba)) (q (w 0x304408189ad8a36 0xbcc6cc85c08207 0x200c2148d6705de 0xf941f3871d0f16) (w 0x221c06a8e77130e 0x20fc45e84db0a2a 0x145444345c18a36 0x17040e4851b107e))))) (q (q (q (q (w 0x35041108d448b83 0x26b42e08a7a9867 0x251a081cc110206 0x3d0454e45c18a36) (w 0x40c60885c09983 0x8544fa83a88207 0x14744a642158022 0x350605f87e09a47)) (q (w 0x264c2cd8eff0429 0x1a142df863f0c76 0x1ac419486e70dd2 0x1a2462583db1e5e) (w 0x3c444a6421589d2 0x1a142df894b0bca 0x1a2462586b10652 0x25844a54d9989d2))) (q (q (w 0x23b434f86bd0c16 0x267c3f786951b32 0x366627487890f16 0x8546cc8d5b17e5) (w 0x13a4081851d114a 0x136422c8482842b 0x15ac04b8d6d00ba 0x1ba431d86430ace)) (q (w 0xf6c79786b10dce 0x136627486891896 0xd5c213812b11f1 0x4b40978b5691f3) (w 0x22fc26c88f991f2 0x85608182150a3a 0x2f5226cc3e71971 0x40c10a8cb98252)))) (q (q (q (w 0x8560818129184e 0x40c10a851d129d 0x8560678cee8207 0x389431a4d9b8432) (w 0x312c7884de3898a 0x389634484e90d0a 0xe45b787250261 0x89410e87f7019e)) (q (w 0x179414e869509ee 0x252c3058e251a46 0xca439085bf0e4e 0x10a479782f30d62) (w 0x13a43448c4b084e 0x118c420892d122a 0x31b201ccd9909b2 0x13a428e80391ab6))) (q (q (w 0x29b400b40398dee 0x1c9e3428337066a 0x13e402480cf139d 0x9341b0845d04fa) (w 0xc642f285d10e26 0x2e6c48586de86c3 0xbbc6f183611a46 0x200c23584291ace)) (q (w 0x1c743cd87d10f16 0x1b4c4cc87190ece 0x2104496891509fe 0x1c9c2c583e707ca) (w 0xd8634484e90d62 0x2dc44c38d9b0e25 0xbcc1b045d19a86 0x1a5438e878b0852)))))))) (q (q (q (q (q (q (q (w 0x1b4c2e889730fda 0x88c2f282ac86c3 0x1d5458d894b0c16 0x4b42118cbd06ce) (w 0x1d743f6869506c2 0x1d9c3b68973132e 0x23e41f28f2f0ba2 0x24b442088bf0632)) (q (w 0x1bdc01c838f0a3a 0x40c36984210252 0x1bdc28e88a48073 0x32e201cc1030072) (w 0xe601c81030dee 0xe437b8129184d 0x147479b40398206 0xd865d38bb4855b))) (q (q (w 0x27844cb84e904e5 0x7cc71e801a84e7 0x1b7e0d388ce8ba3 0x109416582a312dd) (w 0x1df44c2839319a6 0x1a544bd87eb0fee 0x14a478242a38d3e 0xe4c1ca86bf0bd6)) (q (w 0x1fac3f6877d133e 0x1c9e34f869512f6 0x23b2091c1ad0245 0x1474437475d9742) (w 0x1f942f287d89333 0xc9c1be8df896df 0x29fc6b388a69737 0x1a2c6e2805a9743)))) (q (q (q (w 0x16e07c832706fa 0x312e02080531cd1 0x2cd2093c1270289 0x343c13a4b358c16) (w 0xab40814cb985fe 0x3d3465341038072 0x329e2708588855b 0x39f2588c68b1621)) (q (w 0x39c5c34d0f84b2 0xea415983a29a47 0x28be0728a2e8567 0x32ba6adc0e71cdd) (w 0x1bf436886cd0d52 0x125c251862e9b33 0x371653c88fe9b37 0x2b9a6f1c51b120a))) (q (q (w 0x23fa6fccb010c02 0x39be6088e258a36 0x24246fc85b709e9 0x24046cc89071cde) (w 0xd1c38e88030a3a 0x1fc406480e110be 0xc406782190462 0x30b22dbcd5b1166)) (q (w 0x284c4828c2d8d0e 0x366453b89069bf3 0x1fb46fc89090036 0xd1c38e89731006) (w 0x824116820d1132 0x33c10c80e10fe2 0x22cc2db89030062 0x12d44834df99ab6))))) (q (q (q (q (w 0x147448044b59132 0x86425a8d991e0b 0x22cc2db8903019e 0x12d66fc885f1ab6) (w 0x371628d8dc514d5 0x241c58086950b4e 0x1fb428e89011b32 0x30c06489891006)) (q (w 0x1fc43b6871d12e6 0x86425a822d068e 0x16dc4818031019e 0x37e442f8d5b1166) (w 0x217c7378f04896b 0x12d625a89091bf2 0xfcc1c982d50dad 0x1a542f28de285ab))) (q (q (w 0x30c1ec823d1206 0x394070885f0192 0x8641a389730fda 0x356c45980cf096a) (w 0x13d422a8dc487e7 0x217c06480c3047a 0xd1c3b6898901c2 0x356c45980cf0432)) (q (w 0x117459e8f048193 0x217c1f980c90496 0x356c01887f101c2 0x115456c8a6a8193) (w 0x217c28d88ff1a5a 0x78409e8ee487e7 0x1bf4418805f1412 0x24041f980ed07b2)))) (q (q (q (w 0x12d40678219121e 0x8c4106822d0412 0x8266ad88b30192 0x23fc27486891d55) (w 0xf641e9801b0a32 0xfce2ba801101fa 0x3b42d3c51d10bd 0x12d4018820907e6)) (q (w 0x356c064820d045a 0x1a2c1b083708193 0x18fc13085e08413 0x284c28c886f10d2) (w 0x8361c2886b070a 0x1cd41b0c5a51a81 0x2e4c35e8227043e 0xc6c34f8b09134a))) (q (q (w 0x1af41b0870e87e7 0x38346a543619ba2 0xaf442d860105de 0x2c147891f058a) (w 0x1fec40e806f1c0e 0x34c42a83b912da 0x21944308817016e 0x1fb44cf87f7130a)) (q (w 0x8ac70642c5819e 0x1a6443982c51306 0x87c1b086970d3a 0xcfc1a08219044e) (w 0x29bc42b8a7f10ca 0x1fdc3b883f310ba 0x21843f6899f0fd6 0x28bc3fd42c5902e)))))) (q (q (q (q (q (w 0x249c42a801912da 0x19a45768dd10a86 0xfcc42b885d058a 0x2194430881714de) (w 0x1dc43f5886b0842 0xb163f6899f0fee 0x1d3c1948d370325 0xcfa1b0ce4b00de)) (q (w 0x200c3b887cb1e2e 0x12d63058a771012 0x26722dbc4ed1b55 0x384a3a7c32706fa) (w 0x73c214481d8aba 0x2f241458398921f 0xc6c4dd43998772 0x29ae77f8854933b))) (q (q (w 0x1b6256cc3b11c4d 0x68e1fa83950346 0xd8c1c9824d1d31 0xfd619087830ef6) (w 0x92a59ec68b1e75 0x4413d827d060e 0x13d41c780fd08e6 0x1a3c2ee84f714da)) (q (w 0x34de6b786390cea 0x3f254fc3e9153d 0x116427e80271856 0x376a615c16d0676) (w 0x2bc054897d0bae 0x28245458f0f0022 0x136c01386fd01fa 0x2be28c8868804f)))) (q (q (q (w 0x1a12495c68f1255 0x14c46d58f110656 0x29e44e881bb0ade 0x2f5434684e908da) (w 0x35062368bd492fb 0x24ae130892b17a9 0x219443088171bf5 0x28ec2b74d5b87d2)) (q (w 0x27945ca89d10376 0x24ac5ea868d09d2 0x2b22495c6d31a82 0x32c26a0c4e9172a) (w 0x11b46a04d999dba 0x61c0134d418d1a 0x1bf45468ed71412 0x258427b84f508e2))) (q (q (w 0x6c479f4dc58842 0x1bf45048ddb8afe 0x37166e28de389b6 0xcfc58085a910d9) (w 0xc643b387fd1662 0x36c419f4b3190e2 0x2e8a6fcc7670ffa 0x265c4f083650a06)) (q (w 0x21c45988e0d87d2 0x8c42494b318632 0x163c4ed896112d6 0x28240c384f68927) (w 0x1bf46f18a8b1dae 0x2cc46e28e9b09b6 0x1b4c19d8d4110d2 0x1a5442d892b0842))))) (q (q (q (q (w 0x1a8c3ab8ef69663 0x3b1437e885d1412 0x350649583e90b8a 0x9244ed82371da1) (w 0x2cec42b42499032 0xfd44cf885d14ee 0x1a641f48815101e 0xc1c60143f58b2e)) (q (w 0x172427a885708e6 0x24ac26d85810382 0x18c42ee8dd70cea 0xfd45d186d70a96) (w 0xfa4195825b045e 0x117c61443f58d32 0x13dc27e84e909da 0x21b41fa8ed11b8b))) (q (q (w 0x21646a088710492 0x28221fac85b1662 0xfa421381c10dfa 0x1fdc495898510b6) (w 0x2cec7684b3187ea 0x215c42e8c591e52 0x383453b83170642 0x9244368b3110e2)) (q (w 0x21a43f6899f0676 0xfd43f583e904e6 0x3b646e2424990b6 0x9246fd885884e7) (w 0xfa44328861102e 0x1092124c3f510b6 0x267c5d186d707de 0x1fdc3f689e1130a)))) (q (q (q (w 0x37221fac6990fd6 0x2cc640c84f706fa 0x9243188ccf1da2 0x9dc0738c369a83) (w 0x2cc4282837d04c2 0x2f8c17781c30a8a 0x267c2128427166e 0x1b5c40a880f130a)) (q (w 0x219443088171a82 0x34226a0c6990492 0x9241938d4107b6 0x215407c8b309a83) (w 0x21b2598c2491a82 0x215c5378d3f9a7e 0x1dc442c88191d6e 0xf6c3f6899f0fee))) (q (q (w 0x2cc41fa83e310ba 0x350643085c510e2 0x89c10f82b11dd5 0x34fc4cf8a8314fe) (w 0x12b46a08855166e 0x1fb43b8899f17c6 0x205c34a897b0fee 0x216434c886510c2)) (q (w 0x124a158c8711662 0x2cec45b4d3f9032 0xf8c2a5885d15d6 0x278478e86310daa) (w 0x1d9c3b8865d0056 0x16a442b8a83060e 0x205c580860114ee 0x1a6440c886510c2))))))) (q (q (q (q (q (q (w 0x34dc71a84eb09b6 0x21b4615842102da 0xac412482611a7e 0x24ac4388b3110b2) (w 0x182406d87a095d7 0x2c7a06dc5a90c06 0xd1c19f80cf0cd6 0x2af452984fc963f)) (q (w 0x99c48b809694a7 0x3f44d280c310ba 0x9e402e8a53019e 0x88c42b83070056) (w 0x1f2c06d8b1f0432 0x148440488030ee2 0x30ac69b8e3515d6 0x205c0b68d3f10da))) (q (q (w 0x1a3c40c886510c2 0x10844388b3110b2 0x92449582b104c2 0x267c6d8834684cf) (w 0x1b5440a880f0ee2 0x136c4b485810a96 0x2064249886d0c82 0x21c459888590d32)) (q (w 0x3b646eb8631019e 0x924347826710aa 0x38d2133c92b0562 0x176c22c86391476) (w 0x9841338abd09fa 0x28ea133c2490d1e 0x136c71a8a8d004e 0xcec69f8c2b1a6e)))) (q (q (q (w 0xac642a892b0842 0x1bf432089691411 0x333c13949699032 0x132442c82b112d2) (w 0x92421086d304c2 0x215a124c92b04ce 0xf8c1fa426792da 0xac626f866084e7)) (q (w 0x132634d86030d75 0x21f24b4c9a71375 0xcac54a4a53876a 0x2a562698482951b) (w 0x2992575c3f116ad 0x3732532c2190446 0x1a8c6664b318c7e 0x33361988e1a9857))) (q (q (w 0x2eac28b866b16e9 0x2dd633a8ece8a2f 0x61c27b8a3b0d06 0x92c00880fc9757) (w 0x2c745208df700be 0xe140138e909a6f 0x15fc0d88d370702 0x2eac37e84db0b12)) (q (w 0x1b342c48b990c2a 0x3b8c4298a6d0ab6 0x189426d857f0aba 0x13ac55c86fd0d92) (w 0xd3c1a98df69a6f 0x16240d886cd1a6e 0x136c2bf855d10a6 0x355269bcab90dfa))))) (q (q (q (q (w 0xd3c1a98a8b0112 0x2eac0d880f30786 0x1b342c48b990c2a 0x157455c86c910a6) (w 0x34fe37e84db0afe 0x19044da89c5004d 0x16344ad8b1d0cc2 0xd143b689890b66)) (q (w 0x34fc46382230632 0x22b422a8d3711be 0x157427a885312ae 0x15fc0d88ee309d6) (w 0x18545d586250c02 0x136c2c48b990d92 0x33c55c86fd0d9a 0x113422884f4804f))) (q (q (w 0x540058013068b 0x9c51d44a5894a 0x1b245cc8615094a 0x3582013cab90dfa) (w 0x217a429c67f0b32 0x250a5d5c8ff0a36 0x34b46ed4d378a36 0x2a1455d84d109ea)) (q (w 0x2a161268a5c89a3 0x113a69fc1051df1 0x186c759896b0462 0x36c64fa839e9a83) (w 0x3492323c6ad0c8d 0x3402692c45f08b2 0x2d7a680c1330186 0x152c2b186d91486)))) (q (q (q (w 0x80c62a4b5f8b0e 0x24c57c86d70172 0xb5400e83f1149a 0x81405d875a98ab) (w 0x2be41ca86d70be2 0x21ba3adc2d5003a 0x69408442498492 0x286a6e6c36706c6)) (q (w 0x57c0c88bfd00de 0x376e0f8844297fb 0x2be40a6814f1889 0x29620a6c6a3072a) (w 0x3116221843b03e2 0x378e27881110a25 0x5aa6fdcddf16a9 0x159c00d416b8a66))) (q (q (w 0x1fce277850d0fe6 0x184a706c4ed1dd1 0x1a5411587ed01a6 0x2cdc2d48227043e) (w 0x1b0c30586bf0d36 0x386e29287e09c27 0x1af425685470b4a 0x1a7c18d8a7314fe)) (q (w 0x389e3f6899f0fd6 0x3aba725c05f04f5 0x5746604e6f81a2 0x11646ab4cc1866e) (w 0x841148f189d23 0x1fb44cb87c90b5a 0x163414e86950fd6 0x3d46a242298bca)))))) (q (q (q (q (q (w 0x146c58d89449a8b 0x3aae292872e9d33 0x355a48dc91b1975 0x1acc68a4cbb88ba) (w 0x38ec4ad4eaf8d6a 0x345419f86af0e3a 0x29a430085f70432 0x332418d867915ce)) (q (w 0x19e477e45f78cf2 0x23c435a86b31d5e 0x212c69245f78bee 0x19ec27a8499092e) (w 0x253400d89989c77 0x3b1628d89449d6f 0x3b3e35386150d91 0x1bf4607855b1a4a))) (q (q (w 0x146c4a28d2d1dc7 0x151a77bc9591096 0x1a54304859f1c36 0x1fb453f86bd17c6) (w 0x1d9c38e89731006 0x167e34c8319130e 0x3c6c0d481a706c9 0x2c0459b86091c06)) (q (w 0x265c4f0880314fe 0x261c2cf87670e3a 0x1a6418c8935123a 0x13fc608895b1c07) (w 0x15d4461895312b2 0x3bd60378ef49c37 0x1af2144c7590511 0xd023acc3951392)))) (q (q (q (w 0x1dc46698b710422 0x1fdc4cb877d130a 0x388a4e4c3210fd6 0x334c166809f1b1e) (w 0x23a421383630726 0xc844c2877b0f06 0x2cdc2824d8f87ba 0x6642bd896f03ae)) (q (w 0x109c166809f025a 0x1af435f84ad11d2 0xc841b183650d3e 0x17ac7464ef987ba) (w 0xe4c29482d3040e 0x3be43c3877d072a 0x12b41ee832106c6 0x363c40486bd0d7e))) (q (q (w 0x5c42a342d38d3e 0x109c29485eb0af6 0x1dfc3c383950726 0x12b41698775132e) (w 0x363c40486bf0d7a 0x3a3634f83dd0642 0x3c1649a891d1092 0x136c37b8f1d12b5)) (q (w 0xfbc36b4a099412 0x230a1f7c6991746 0x212424880db1512 0x3c3e4548935123a) (w 0x271c3f2823515b9 0x29fc7874add9dc2 0x205456e877112a6 0x180428288a907de))))) (q (q (q (q (w 0x2cdc35f86bd095a 0x1a6449a891d1092 0x152c60343ef8386 0xfbc3fe89e11746) (w 0x15d421181c1129a 0xfbe36984210036 0x2b72603c32f1dbd 0x19343744add8c42)) (q (w 0x189c68a85671a16 0x3c7a326c6890c2e 0x1b4c75b40dd81ba 0x146c56489449a17) (w 0x3b7c1b6886e9dbf 0x146c28889449dbf 0x37dc3488dce9e1f 0x8bc12c851b128a))) (q (q (w 0x3cc3f2886f06fa 0xc9c4258edf01f6 0x3c5c0738ede9e2f 0x35263058d489dbf) (w 0x110c21e84031485 0x3c9e381894c9e2f 0x8fc79bc0fb06b9 0x3cee4f18a3f0fca)) (q (w 0x10ea79fc6890dcd 0xffc4ad4f4d85fa 0x3d4634f869911e2 0x3d4e35486a71a29) (w 0xfc43ab87fd14ed 0x30444ad4f558d3e 0xefc4548ec51eaa 0xeac47883c312b2)))) (q (q (q (w 0x3d5e76f88db1e76 0x138455786510881 0x16fa270c7030b0e 0x13a422e84f9069a) (w 0x3d5c4a9851b128a 0x147479d884b129a 0x161e5b08944869b 0xd3443786518a32)) (q (w 0x3d6626d8b289eaf 0x3b7c46d8f5512a6 0xf0c4ac83ab11e2 0x253479d83bf1152) (w 0x3cee27f846f1eae 0x290c2208c3d155d 0x1c0c0fa84e10aca 0xd344378f57129a))) (q (q (w 0x161c79d895b1096 0x36aa1a6c34d10de 0x3aba270c84b181a 0x13a427085879686) (w 0x27ce35189f289c3 0x1aee34e85390d75 0x27921a6c3870699 0xd9407f880b08e2)) (q (w 0x328c6928787132e 0x13a451d888d09f2 0x251407986891596 0x147475b851910de) (w 0xf74190884b0aea 0x236c4788f0512b2 0x3ade1a689051dbe 0x271c27b86831101))))))))) (q (q (q (q (q (q (q (q (w 0x3cec28d886e9e77 0x21ba7aacac9128a 0x3c147aa80f31dee 0xd344828edf11b6) (w 0x3ade4788eb7129a 0x27e277bc6f114f9 0x19444cc4f558222 0x172401c895a8ca3)) (q (w 0x241476f88db053e 0x28222e4c6b7069a 0x2eb44c28a5b014a 0x253427083db084e) (w 0x146c4a2816d0ca2 0x3ec3f2828d060e 0x22a411c8d23170e 0x16fc4a981c90b92))) (q (q (w 0x24144258eb70652 0x172445483b3069a 0xca42df89530392 0xd34482884b1d6e) (w 0x220471b846e869b 0x36ec079838b00be 0xca41a6886f09c3 0xd36328894d1d6e)) (q (w 0x22344378e4f1d89 0xca4270434d869a 0xd34328894d1d6e 0x138637e894c869b) (w 0x25641db8acd0ca2 0x34521a6ceb7069a 0x2b0c16386270c2e 0x3b44258e071cc2)))) (q (q (q (w 0x2b5439945c98772 0x1bc03580731e2a 0x194645483b91096 0x146411d80dd1289) (w 0x37645486510b92 0x27ec35d853f1355 0x172623183190c16 0x17244a989e719d9)) (q (w 0x200c28c894509d2 0x212410c833f0e3a 0x230c18c8935123a 0x269c2e44651869a) (w 0x194467789531a86 0x247442480ed01ba 0x23c41a688c3126a 0x13f206ec9991e0a))) (q (q (w 0x9e441a82c110c6 0x21244b7805f0132 0x147443782ef126a 0x5dc1d445c99152) (w 0x1dbc19a828d0e46 0x3c407083410fca 0x5de1a688c3019e 0x1c8c19b8ec91301)) (q (w 0x8b404d876f0fca 0x8644b7833f0476 0x22a432681770b92 0x23c4358831906be) (w 0xf6c28e886f0a86 0x73c28c894507ca 0x230c4ac8f05111a 0x5de4248935069a))))) (q (q (q (q (w 0x202430d87711d81 0xbcc4fd875f12a6 0x150c651886f02ee 0x374446890f0a3a) (w 0x2474425884912b2 0x230c6898319126a 0x349454a40dd869a 0x1ba431d85671a2a)) (q (w 0x25143448f3f00be 0x212c28e851910de 0x1bc43528ca307b6 0x3cb474b417781ba) (w 0x1a943788177111a 0xd34210895b01ba 0x15d468540dd86be 0x2e460c41778842))) (q (q (w 0x9341b1836707ce 0x22a4183805f04f2 0x21bc4a98d43043e 0x7410c851d19de) (w 0x261c5b88519019e 0x1e1c3c4899712e6 0x212418c817701ba 0x3761a688c3123a)) (q (w 0x14744a28aa910dd 0x37446d81778a32 0x24141c6899881bb 0x38f40a345c981ba) (w 0x17c4258637021e 0xd9c07f8a1c8c9b 0x265c32688db0ca3 0xd34461833f0ece)))) (q (q (q (w 0x2ab43f2827f0432 0x17c13e824d1b72 0xc442e4851d10de 0x1102326c0dd120a) (w 0x23c431b83f91c7a 0x193418c831b11b6 0x172428e886f00be 0xc441a688c31096)) (q (w 0x34f22e4c0dd120a 0x1dc422e84e90432 0x1464404861b128a 0x150c28e86bf10de) (w 0x1be44ac895b0d32 0x241442585c90dfe 0x254c1a688c301ba 0xe5e18d83968b93))) (q (q (w 0x19360f3838d17f5 0x266407680dd120a 0xb0a2e4c5c9111a 0x2f241cc828b02fe) (w 0x1cce12c8ec28e47 0x1b0241ac3b11b49 0x137c04486611ad6 0x574072818c9303)) (q (w 0x269e4b68ef50fca 0x189c30b815f1a29 0x212c4d387230732 0x1a524d3c9050622) (w 0x1d5a4f3c7eb1bf2 0xe34532475787e2 0x150c437893f00be 0x256418c85c90a3a)))))) (q (q (q (q (q (w 0x241437c895b0dfe 0x236c1a688c301ba 0x269c4464a0982ee 0x1d5c4788a09075a) (w 0x1a6418088a913ce 0x1bfc37c895912b6 0xc642e480dd120a 0xd34461817711b6)) (q (w 0x282610c8d5c934f 0x230c4048771067e 0xeb46224a65869a 0x22a45328b9311e2) (w 0x150c43789fb071a 0xc442e4884b0a3a 0x269c18c80dd120a 0x5dc46d834d1186))) (q (q (w 0x3d4452288a8952b 0x2ffc5328441078a 0xc442e4838d03ce 0x269c18c80dd120a) (w 0x5dc46d834d1186 0x26664cc8a95111a 0x9da522c3c917fd 0x1d9c532c33f0432)) (q (w 0xb9c4ad86a30eae 0x23c40f88e3d155e 0x212c622843b0886 0xe341a688c30632) (w 0x17c58b8a40952b 0xf1c28c894509d2 0x1474437838d152a 0x241418885c90b3a)))) (q (q (q (w 0x236c1a689a701ba 0x3764cc895902ee 0x5de3448aaf1c7d 0x29622e4c38d1889) (w 0x10f42218315862a 0x269e3118f529333 0x25b40c68ef515c5 0x3dc0728f1e952b)) (q (w 0x10f41848a589553 0x3d43d043098886 0x17c1c6827e959b 0x2a561dc8a9495c7) (w 0x1d6a5c9c3d10d9d 0x1a8c62a475b8d46 0x101437a86e897ff 0x3c9a60cc68b0d4a))) (q (q (w 0x1a447624ced81ba 0x253442589b51bba 0xc6446d886f01ba 0xd34461831b11e2) (w 0x236c47883f91772 0xd3446183190636 0x26d45dc4cef99da 0x253442583f91bba)) (q (w 0x25143488ced01ba 0x2d7a5dcc86f0a36 0x2ef44ad84dd0d46 0x25344258441183a) (w 0x158c7874b5f81ba 0x1a4406e894d023e 0x3076437851b128a 0x1c1c3da8dbf0fc9))))) (q (q (q (q (w 0x2d7c4da840104ba 0x2ee44788c1d1486 0x3744a6884b0d22 0x146c4a284e919da) (w 0x3b8c27a440190de 0x13a406e894d1096 0x26d6437851b128a 0x236c4da8b1b1c35)) (q (w 0x146c4f089450802 0x33bc1a084018ece 0x230c43780dd129a 0x290c5204b5f869a) (w 0x117422f84770ac6 0x13f42c48583128a 0x25341a6884b0a36 0x7bc676886f01ba))) (q (q (w 0x2d7c06780d5111a 0x230c43780dd129a 0x7bc6754477869a 0x3542008b8096bf) (w 0x11dc1818b5f111a 0x21bc06e894d19da 0x2962200c34d1186 0xeb4221843b03ee)) (q (w 0x11dc181840111e2 0x33b406e894d1096 0x1df44f082d48803 0x10946fc81d112de) (w 0x1a544a98c931266 0x9cc74c852d07c6 0x21bc49a891d1092 0x1a7c1a688c30636)))) (q (q (q (w 0x14b66088ec488ef 0x11dc4ad8b5f90de 0x26d44ac80dd129a 0x256a5dcc401120a) (w 0x3a64437452d8a5a 0x324c6f289529927 0x230c18d869f1772 0x2ee64da8959069a)) (q (w 0x2c7e1a68b1f1185 0x109c09881a50215 0x39bc06a81c9130e 0x25b470687e499d7) (w 0x12402b8ceb111a 0x22a439c830704fe 0x89c10f82230e16 0x39bc28d8b1f0432))) (q (q (w 0x26143b887250f96 0x212435e88091006 0x230c437891d1096 0x24144da8959069a) (w 0x2c7e5dc88f10802 0x374c66080731d5d 0xee454a82130fca 0x33ae4258aa912da)) (q (w 0x1a5429e86130fd9 0xc7411385a91306 0x18247378341068e 0x256a676c0d50c06) (w 0xbd4608807b1e36 0x1ea428d8761128a 0x109c2148b37059e 0x1c744f0878b1006))))))) (q (q (q (q (q (q (w 0x22340e48ced0ece 0x180c454830719d6 0x2c7c30086090c16 0x21bc49a891d1092) (w 0xd3446180dd129a 0x100448289b512b2 0x14b203dcbb911e2 0x2534437807b0d32)) (q (w 0x1ee4da895901ba 0x21bc03d8e9912a5 0x3745af894c80f7 0xbae175864a8803) (w 0x14b606e8a391299 0x254a3b0c38100f5 0x251470184e912c2 0x21bc06a80dd0a36))) (q (q (w 0x1b3251cc34d1186 0x28e44ac86d1134e 0x7bc446876111b6 0x10044ad852d086a) (w 0x1ec06e894d0e06 0x189c75788208803 0xc1c54a8ceb03da 0xd34200838f053e)) (q (w 0xe4406e894d00f6 0x256c37b85148a5b 0x212c424898b0a2b 0x3744a68935123a) (w 0x230c200890510de 0x11dc28a4761869a 0x241406e894d1096 0x14b223bc7610802)))) (q (q (q (w 0x22a423b88f11552 0x324c4a944778ec2 0x2604545447788ee 0x304460e8b1d09b6) (w 0x253403d838f1096 0x146c4a284e901ba 0xd34437840108ee 0x4744fa85808a2b)) (q (w 0x102c14583790752 0x1a440fc809704ba 0x31c45b4452d865e 0x39bc1a380f51dd6) (w 0x10a23b0c1c901aa 0x1dc43c58f1d1e1a 0x14b404c87610e3a 0x22a458e84db0b0e))) (q (q (w 0x31cc4c588f1183a 0x13a428a86f712b6 0x324c4a9851b128a 0x11dc44680d50392) (w 0x24d448e884b1092 0x230c43780dd129a 0x1ec200838f120a 0x26d44ac407b869a)) (q (w 0x704639407b80f6 0x3d4c5b18abb019e 0x253437e86250d92 0x22a41a688c301ba) (w 0x11de17d8e088803 0x1bcc35286250d91 0x256c45480dd129a 0x27142c244018802))))) (q (q (q (q (w 0x157440e86430c9e 0x287c68186d88a2b 0x14544ad86a307c6 0x2674111876713c2) (w 0x18743118d1512a6 0x3744a6884b0c2a 0x230c478840100f6 0xf4c3684515869a)) (q (w 0x3744a68515093a 0xa7c1a6842100f6 0x138224ec8f10802 0x379c6c144e181ba) (w 0xa7c270849d0ce2 0x1ec1a688f10802 0x3b8c6c544018842 0x345427584f500be))) (q (q (w 0x1ec4258b990c2a 0x3744a686ab0d92 0x3744a686fd0802 0x374607894c8803) (w 0x2bf41478db0893b 0xe9404b44e19a2a 0x212c27089170a66 0x25321d2c0dd129a)) (q (w 0x32d228ac0dd09b6 0x7cc2c4452d9096 0x6f4561852d0b0f 0x1ec06e894d1096) (w 0x14b42c383a48a5b 0x3744a6849d0a2a 0x29b450d43a580f6 0x1384299852f0746)))) (q (q (q (w 0x109224eceaf1096 0x26141f7c42707de 0xfd45d18695102a 0x12741ed86e112b6) (w 0x223403d891d0a96 0x12761d2840112b2 0xfd434a83ef00f5 0xfbe2008959123a)) (q (w 0x17a42a280db0921 0x1b5c59b8be31602 0x1e244f08973133e 0xfd434a83ef0f0e) (w 0x2474424895b0d32 0x25641a688c3126a 0x253437b80db8802 0x13861ed829f01ba))) (q (q (w 0x145606e86f71299 0x34540b18ef3012d 0x1d245fc83a3138a 0x36c1f488db065e) (w 0x1274270851512b6 0x25344258eaf074a 0xa7c446807b01ba 0x3b844e387e481b7)) (q (w 0x3c45a5416380f6 0x25c02c8140874b 0xe8c14580cb138a 0x38408683370742) (w 0x38ec60683a50fca 0x1ec06e894d1096 0x7cc26b8c34874b 0x189c4b8449d95aa)))))) (q (q (q (q (q (w 0xe94270849d05d6 0x253442580db0932 0x36e446807b01ba 0x254c300895f02c5) (w 0x1e244cf8a771602 0xbae200895907de 0x253403d81f31879 0xbac4ad8ad501ba)) (q (w 0x2532175c84b07b6 0xe9603d80dd180e 0x160c2c086530b79 0x82c14889f5138a) (w 0x22a417583a48417 0xe8a148c88d01b6 0xcd42c983a10416 0x212c2fb8163138e))) (q (q (w 0x3744a6840112b2 0xd3446182eb00f6 0x58e44680db1152 0x1ac437b8ad108dd) (w 0x254c180895b1b76 0xa4446d831902c6 0x256403d80dd129a 0xbac1a688c30802)) (q (w 0x36e44680db1152 0x4419a89f50745 0xe7c19b89f482c7 0x1ba40b185fb0742) (w 0x260a0b1c6b10dce 0x34c709821f0a8a 0x2cdc4c38b7101b2 0x1824486420b94fe)))) (q (q (q (w 0x147c3d687ab0f52 0x29fc6dd846f09fe 0x253449a891d166e 0x256403d812901ba) (w 0x13fc28f42918802 0x36ec38b846f0f62 0x2dc406c80d3043e 0xa444048771130e)) (q (w 0x3744a6891d1092 0xd34461807b0252 0xa4456e89528523 0xe9446d829180f6) (w 0xd3406d83d9111a 0x2232175c4210802 0x10041a683d90522 0x329a148c0db0842))) (q (q (w 0x10344e2809709c2 0xbac14888db0816 0x212c44680db07b2 0x108403d80dd129a) (w 0x11ba06dc34d0802 0x3744a68dbb1782 0x253406d81e900f6 0x1ea148c07b01ba)) (q (w 0x12d2175c0db1976 0xbac4a983a58446 0x13f454a84551152 0x7a4148895b01da) (w 0x1ec06e894d01b6 0xd34461840112b2 0x236c6348d8a81b7 0x36c478805f1e0a))))) (q (q (q (q (w 0x3744a6840112b2 0xc5421e40db80f6 0xa461c683b1188a 0x253406d8c211209) (w 0x20a203dc07b01ba 0xe1440c40db8702 0x1a4441f851b1862 0x2dba175c82901bb)) (q (w 0x1e2c3f786951d66 0x340a381c1084e 0x10400780050086 0x346148315808e) (w 0x30a21a6c00f000a 0xfbe0078005001a 0xfe41b5834d0fe1 0x1a3c34882eb07b6))) (q (q (w 0x2edc0078005001a 0x20a40468085011e 0x1141c2892e85d7 0x340028c290086) (w 0x11c4f2434d801e 0xbac1a6836b8086 0x23c0468085176e 0x177c18a42eb9052)) (q (w 0xe14340836f07b6 0x20a402180471c42 0x3a92022c085008a 0x20a42108045070a) (w 0x2b5a022c36b07de 0xfbc02080430a32 0xdac06d8085907e 0x212022c0451062)))) (q (q (q (w 0x36c41480450d22 0x21420d80dc810b 0xe44022868b011a 0x116414808f05d6) (w 0x10602380411421 0x2094023c3190e7d 0x2c6c06780f316de 0x20fc2748a791592)) (q (w 0x10400b8c170a32 0x3c0028043001a 0x35c1a14005808a 0xa7401085ac801b) (w 0x1060cc8426801f 0xba021c303087d 0xbe18c89bb0446 0x1ea022c5c50d25))) (q (q (w 0x1714325408592ca 0x23e2e2846e811b 0x1ea06dc58f00f5 0x17142cd40dd8b2a) (w 0xc562e2899285d7 0x1ea1a1c5d500f5 0x176403d434d8c7e 0xfbe2ef807a86d7)) (q (w 0x1ea200c5db00f5 0x1714134446f8bba 0x1276347807a84d3 0x1ea25ac68d00f5) (w 0x98403d44d78d0e 0x13862cb807a84c3 0x1ea28ac5d300f5 0x190403d451f8c72)))))))) (q (q (q (q (q (q (q (w 0x11b6236807a8a5b 0x1ea132c26500f5 0x175c03d425b84b6 0x97e12f807a8b0f) (w 0x1ea2c7ca7900f5 0x276c03d459595f6 0x166e5e9807a8b2f 0x1ea2e9cc2300f5)) (q (w 0x333c03d45d59826 0x17665f4807a8baf 0x1ea2edcc7b00f5 0x1ca403d45dd99ae) (w 0x17de6b4807a8bbf 0x1ea31cc74300f5 0x259c03d463f952e 0x192e67a807a8c83))) (q (q (w 0x1ea329cd6f00f5 0x2f3c03d468799f6 0x1a3e60d807a8d1b 0x1ea349cb0b00f5) (w 0x178403d46f394ea 0x1ca64ee807a8bc3 0x1ea3a1cb3b00f5 0x24ec03d476195c2)) (q (w 0x1eb660a807a8f57 0x1ea3d8cd1b00f5 0x34e403d437786ee 0x20665b9807a8fcb) (w 0x1ea40ece2900f5 0x191403d482194c2 0x2096721807a8c8b 0x1ea414ce2b00f5)))) (q (q (q (w 0x377c03d48319c82 0x2126728807a907f 0x1ea425ca5700f5 0x300c03d486f9d5a) (w 0x22a675c807a911b 0x1ea461cb5500f5 0x325403d48db9a12 0x17d62e285f491e3)) (q (w 0x1ea482cdd700f5 0x367403d490d9e22 0x24765ef807a922f 0x1ea497ce0500f5) (w 0x30b403d49359e8a 0x2516588807a9277 0x1ea4a6cdfb00f5 0x25f403d492b9256))) (q (q (w 0x1926324807a92a7 0x1ea4accb3100f5 0x17142fe407b8926 0x17162e289808927) (w 0x17f632184070dd5 0x144a1a2c0050689 0x3544c34513983e 0x11f626f847c92b7)) (q (w 0x3222016c02d1195 0x14a4781495f8076 0x1a7c35e8a7300ee 0x290a4b2c7ed133e) (w 0x1404b4967800a 0x25f60028a58812f 0x2c0a4c0c0051539 0x145614993800a))))) (q (q (q (q (w 0x26d60028aa6934f 0x2aba41dc0051075 0x1456a49c5800a 0x27760028bb493b7) (w 0x2ef23e9c0050fa5 0x1424a49f5800a 0x11460028450892b 0x28f2250c0050941)) (q (w 0x1424f4a11800a 0x114e0028452893f 0x2272226c0050899 0x1417c489d800a) (w 0x286e0028a1a85f3 0x2c7245bc005116d 0x146794a39800a 0x177e00285de947b))) (q (q (w 0x1a32521c0051791 0x14349468d800a 0x1bce00286f28d27 0x300252bc0051809) (w 0x146e34a59800a 0x29d60028c0a94c3 0x1eb253cc005156d 0x1472647ad800a)) (q (w 0x1ec600287b09517 0x31221bbc00506ed 0x144144a95800a 0x2a5e0028e309053) (w 0xb7a54ec0051c79 0x1473442df800a 0x11860028460954f 0xc32554c0051b91)))) (q (q (q (w 0x146fb430d800a 0x2ade0028daa955f 0x3b9255dc0051aa9 0x1430d4ac3800a) (w 0x2436002890c8c37 0x3ba2568c0051e49 0x142df4ad5800a 0x24d600289348b7f)) (q (w 0x3682055c0050155 0x146224ad7800a 0x2b860028d4095bb 0x16da01ac0050069) (w 0x1410445b7800a 0x2bee0028e2e8413 0xe62581c0051a49 0x144a94399800a))) (q (q (w 0x2c2e0028bfc92a7 0x330203dc00500f5 0x142e84b11800a 0x1c8e00287228ba3) (w 0x17220bbc00502ed 0x144cc45c9800a 0xc2600283089333 0x37ba148c0050521)) (q (w 0x1478b4b1d800a 0x233c0958986800b 0x1ff440489970ee2 0x12d43424b1f9602) (w 0x17413a4b3189d2 0xa344b68e929677 0x77c17c4b4b8022 0x25a184c30915ba)))))) (q (q (q (q (q (w 0x1041084add84be 0x84608980968083 0x2d561c282611c95 0x51a5afc3851185) (w 0x17942ec4b6980b2 0x2dce4be83a296df 0x276c16e89dd0831 0x1b9432d80b3037a)) (q (w 0x20c2059c34d0dce 0x17dc4ed82dd9472 0x117c5194bb58c82 0x15c25dbc3451dde) (w 0x21bc25a8805037a 0x36a466f86f1176e 0x13ac57a83bd02be 0x2f522b8c6231d7a))) (q (q (w 0x254400d86a30e52 0x108412d84e11276 0x2c243b389e115aa 0x3af4275857111da) (w 0x18744a582230c46 0x20c44ed4571914a 0x3aec51c83d3176f 0xcec37886410bee)) (q (w 0x163a5dcc6a90842 0x2f545368a3b19b2 0x13ac2b88bb90036 0x108419d86231d7a) (w 0x2e5440e80168ae3 0x163c25a846d0186 0x13ac5ea8a6d1476 0x108477b801b1773)))) (q (q (q (w 0x34b43438b02977b 0x2f0677b801b17aa 0x2f025e4c4d70165 0x15c62108571177a) (w 0x2ef637886a51791 0x2ef400d8bb91781 0x253c21085710c4a 0x1cfc0978a1e8ae3)) (q (w 0x252c5a285e50432 0x21ac5498d6d0636 0x19e435486a711da 0x2e4c47e89510036) (w 0x18942108f3107a2 0x6c729886a943f 0x3bdc549c42112a2 0x287c444862511da))) (q (q (w 0x228250fc62511fa 0x252a4dfc5e5137e 0x31ac4a84b939636 0x3af42758a5e9773) (w 0x88c2f28ef70c46 0x1b4c5dc894b0b1a 0x26fc4168a0e94bf 0x2f525e0c2231773)) (q (w 0x2f044a58bc99636 0x287c4528a5f0036 0x15c6210894f0ae2 0x240250fc3bd0d9d) (w 0xcc43424a5f9532 0x297a5e0c4e1093a 0x2e6252fc94f0ae2 0x24045ac8b998dfe))))) (q (q (q (q (w 0x1bfc75e86c8979f 0x24045ac8bcf17a7 0x12645e9890096b3 0x1bfc5a444998d4e) (w 0x35b425b84b11693 0x12664808b590932 0x1a9c06e851f0bfd 0x15c424c894e896f)) (q (w 0x10f417e8a788933 0xec441a83f9164e 0x1ba241ac3810d56 0x357c2da416782ce) (w 0x1f5c2ac86dc94f3 0x388c41c87550a96 0x2be40a58283050e 0x1a8c1f88093072a))) (q (q (w 0x177c379895111ae 0x1df44f0898915de 0x26743b3876d132e 0x252c47682230636) (w 0x32c455a83b10c02 0x1aa437f86cd0d92 0x27142b480968507 0x22941418900850f)) (q (w 0x253c2b88a5f0932 0x5c73c8f368507 0x3bc547449993c6 0x12622b4c283117e) (w 0x22fc1e183871766 0x1d5a2b8c94f0506 0x31e43c3878b1d62 0x2adc45f46f38d46)))) (q (q (q (w 0x174c20c48398506 0x20e252fc6410bee 0xa0c45f8efb1552 0x3d1c2b381669073) (w 0x1a2436486231d7a 0x253c35286f10022 0xf3c1db8bd502cf 0xa0c45f8839147e)) (q (w 0x373c5574a8f929e 0x2d6612c8b278d22 0x252c045c5930115 0x2f545ac88d70de6) (w 0x23b44448a8f12a2 0xcac11783b7079e 0xa0c45f8839147e 0x15c4480886b129e))) (q (q (w 0x1bcc0b389509073 0x252c2b889010722 0x253c14188bf0116 0x14cc4ec41679112) (w 0x124c1d38e9313be 0x44339867909c2 0xe461db808b0656 0x1a543fb898517e5)) (q (w 0x1a242f2895107d2 0xe443558e891662 0xdf446b816711da 0x240443584e91072) (w 0x22c4a5832b0ae2 0x59e4a78283117e 0x8bc0b383cf1381 0xa0c45f894f0656))))))) (q (q (w 0x59c77d8ac882cf 0x254a0b3c283117e 0x1e2c3f786950bca 0xe4636983e9084e) (w 0x2b4a0b3c16717a9 0x22fc1e7884318ae 0x2b4a379c94f0506 0xe2c51f8a2b0ad2)) (q (w 0x9ea2b4c283117e 0x1bc465c8a5f04d2 0xcac00b80530036 0x1a0433b867d064e) (w 0x37c2b483b70ae2 0x22fc0b3838b129e 0x22fc1c58a470506 0x41cc1670506))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10182728842672787832839),(1,13540207406371123019780),(2,9445602263833815474336),(5,128657491853445),(6,11363649242107861999621),(7,107598382910852910686158853),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(13,139653010686105),(17,129659803073003585993244677),(18,9076640358562769715344),(19,16980385918),(21,96768634437765),(22,846776789799190556),(23,3984960646211910934573),(26,108312969625746),(27,7231902881003271716997),(28,77078318979195458072092697),(31,1612345848116297735),(32,3568541194861193425228125765881074309761507334),(33,9445602264933595455648),(34,1144050109400924263),(35,57178296066068),(37,178125984538628),(38,828750302635237509),(39,1148553159608295574),(42,99517413433497),(45,140200014946461),(51,4686036004052832501796),(54,140753461944496),(59,13909408013969573388314),(61,1876070),(65,14942214005766452543494),(66,828762948562387046),(69,139103590326435),(70,1144045712696524903),(71,14362927207),(73,1396185707433091110),(74,106115020202132),(75,11678236816),(81,5903665253400882323593),(85,828757450333388958),(87,117657945514008),(89,77380661420849021664624742),(90,1148553157863235759),(98,626473224752737860978570862744),(100,105564190449728),(109,15369789542),(110,15772442726),(111,828761848245592211),(113,9371761230047985442942),(116,8264871014483444801632),(122,119989614136321549866778630),(129,9408974484765070073881),(132,10256777031044749778962),(133,10256777044239291965458),(134,102815008759955),(140,9408668240540568117395),(144,819742003801809042),(145,963858841145106578),(146,963870386419859607),(147,64684320570941040716038280),(155,1139548158437064877),(166,28683385836118142332270315980964047803659843584004),(170,2150158270771006118226433197432850),(177,633902378211769004919182688412),(179,123155503874144),(181,122608030015634),(187,77380661420831976348565648),(193,1148553157863170223),(206,53171067177950769392573696896862978054),(209,115464000900499602628034591),(235,1947304454500553425822304321011718),(255,37222278570143221767241675094258548869),(260,1148519072331612326),(261,63144577091456966753701092542378123270),(262,113648435892160767932014616),(263,138552827412577),(264,824254399589310608),(265,8707709976289488380037),(266,15369273365),(276,9866284677848356572777258909820419691067195129862),(277,1393944955634238029669111417706056277599240196),(281,8707705475438841536675),(291,1062975421308838021),(292,684616969194315800),(297,1324087980348203042),(298,1324114368627269666),(301,11208515686),(303,11745419366),(304,12282290278),(305,7010591510958125113494),(306,100616522457190),(307,6899816456628497383448),(308,819750800901554279),(310,11437373174605591011353),(312,563017030610755629),(313,113945944534679554886213691),(321,123153624596533),(322,11585127269531094720547),(323,633902378359595176130824749200),(324,33551602663442039735410722),(328,9445872482560437911705),(330,9334881263696174563356),(333,11437229051169768382483),(334,59380540940324),(336,11437553318590417379366),(337,2535558715561082000561052422635526),(342,7121289990349184737324),(344,140753461706897),(345,75564874330933331513000077),(346,486445391383273517),(354,933474495075448350398547927064),(361,6287856492972325566014228819009542),(362,115464000900499602628034607),(366,1153061702943776870),(367,9408978994413086113975),(373,1053967672365301863),(380,106114751766686),(384,4686036000204541804589),(388,77378373745328265700417689),(390,75566571431390861570900125),(394,1053967672365326439),(402,210023633379407),(417,135805726679142),(418,10872832132),(422,17114718310),(427,2398355982999265476630),(432,4543735177019251783441057020280965),(436,11437481259347111985199),(437,1108016365385072742),(438,12282405017),(439,855785096552431766),(443,869295343665217638),(447,9334908288042853114009),(456,554651847101570136215042580512),(459,11585104749883287748634),(460,7121285480700766822554),(463,855787295844155546),(466,4686036000205548462125),(486,140754468380845),(495,8032626513990533241755717719015430),(503,1108009766435995750),(505,562209614730481798608949528846823449624582),(506,113945944534679554886213694),(512,1108016365384810598),(527,12349513881),(550,108312768168068),(551,109412279795844),(552,116009349562500),(553,124805442584708),(555,12913153249393756520478),(560,1108011415703576729),(561,1441187618577834029),(565,21878194247),(566,14430036070),(567,130855172620390),(571,1153061708178514093),(573,891820489164595336),(574,13289160849),(584,269902968788186869195566759980),(585,125359560679527),(586,112710814679172),(588,8264988122919042564192),(589,144296506903534699018170883200149044117508),(590,16577388646),(591,120407396073604),(592,129203489095812),(594,15705260236),(597,4021700975135876497412),(599,7708018837113382139980744094883860),(601,9408708775686597656746),(602,16577650790),(603,1139540463868788838),(604,129207985610916),(605,1441221706257014815),(607,11806353092076055748637),(611,118210654806169),(612,1711436585059000412),(613,102816485318804),(614,57430765657770610398552216),(616,9445877019149642506445),(619,17114783846),(620,1441187618577702937),(624,15235047526),(625,262469585527588075253608267780),(626,9076622342513851834518),(627,1837518131762454546),(642,517249968732870609721648218416342255255558),(647,1008895387241717856),(649,74356870952116174965637266),(650,131406874861670),(651,4612172464368526991396),(655,16040943718),(662,16040452198),(675,262472305979671133941301526556),(678,51177326554227825285614408649511403526),(680,1482905),(682,837725059920863261),(683,12913288357382577635358),(684,1648378493627318318),(692,1008909680892674144),(694,1008928926708973726),(695,1144037465621479582),(696,123158255337568),(697,1144036915530088606),(707,131404995551334),(711,118211594076262),(712,15772459172),(714,118208641286246),(715,15369273446),(717,1153061706299474022),(719,21104029984378900974457840432400531476),(721,2804215866271046090756),(723,105563317608512),(728,1212485),(731,12148031635),(735,15369412786),(736,138552827412505),(738,1153061154395922535),(740,9445602263834016743577),(744,1144009973669503121),(745,140202900578406),(746,8781505959783715651686),(747,130854165962854),(748,1148547660305006694),(749,129757741686886),(750,118209782112358),(751,140204712665190),(752,130856313471078),(753,9113493306615820222627),(758,15237560105068705497138),(762,1067478471247413351),(763,1153061709117907046),(765,131403183644834),(766,1153061707239137455),(776,247607956756579826726766428164),(777,1878069770264682516),(781,15369273497),(788,1153060608197222573),(790,115461123573245365132935262),(794,1648386740300103726),(795,106115154436232),(796,824248902031048806),(799,139103590449254),(800,140204712640614),(802,1153061708111528038),(803,9445881518899972260015),(804,1148553160077729894),(805,129757741351014),(806,106113409425556),(808,767578440590003833850321846310),(809,135255702159462),(823,1945622115810689074),(835,15772344422),(838,824242854381551718),(839,130857052069990),(841,9445881521095035961446),(861,1711436585126076507),(864,140753327489169),(867,103366375415981),(879,11437409201753074081823),(885,1153061708313116862),(886,8412399873894994190360),(889,8264970093673300361240),(899,9076766462650938220691),(900,1711436585125912605),(901,14499438098204019703812),(902,15369273507),(903,14647012050793696116740),(904,14794586003383372529668),(905,1157550457016320096),(906,14610172612439680614406),(907,15089733908562725355524),(908,15089787958356128956422),(909,2398342471100536193044),(910,3449141),(911,2924648),(912,14351918195407746891782),(913,584366036150313937223810293917),(914,3547417),(915,2535558721001727822188848538337308),(916,115460754669907780031168614),(917,29017724957496356041375762),(918,14462598659850004201478),(919,1878068121400131634),(920,1715938534814793778),(921,1031425482019963043),(922,163418362088262686699541282820),(923,3252501),(927,57178161823764),(928,10293688548984243838994),(929,102815948365926),(930,3350811),(931,3416349),(932,9224218816401341014189),(933,3547421),(934,42207978898540510334971110010352074915),(935,125906363785364),(936,123615100264523036400721926),(938,3252519),(939,15237582629113820569655),(940,37783433354933995416469530),(941,520003631430057976609522833652068470923270),(942,123157785804858),(943,517249968874847473924858459855352206852102),(944,999917328870326374),(946,3350833),(948,2398315446753187594260),(949,169882935853115),(952,3547445),(953,25234210844),(955,3449143),(957,3547447),(958,3383611),(959,3416379),(961,3547451),(962,89070240825423),(966,115460801331252),(967,57178967113760),(968,74355727132375418844422291),(970,3252549),(972,3252551),(974,107605761626497342771732516),(975,33551602663466231138893870),(976,14610298737421724516418),(977,141304223744096),(978,15053020595190753755202),(979,3514711),(980,14499618272979467206722),(981,129205167038566),(982,118210453495910),(983,815242252465094680),(984,1031424930250670182),(986,1107989974287311011),(989,774708206148550700),(990,2875675),(991,3121505),(992,3514721),(993,1144003375592931454),(996,3416421),(997,3449189),(998,4686036001307274616868),(1000,3383655),(1001,12819243169),(1004,1026909785281298532),(1005,140754468429997),(1007,14056905430107817787460),(1008,1860053722890649650),(1009,729668911339962396),(1010,824242854515744870),(1011,963859390498111574),(1012,810737003167514676),(1015,3449209),(1016,864780198695960640),(1017,9076784490794282647705),(1020,819744202422255670),(1021,729666712316706840),(1023,4612172457769041264672),(1024,1134996176338190460),(1026,1112493574183149722),(1029,140204713009360),(1030,6936768500367971164203),(1036,118210654576742),(1038,108863933407334),(1040,1148555356886458470),(1042,855784544783220838),(1044,828762947354427494),(1046,565269),(1048,1153061704151736422),(1050,1153060605781303479),(1051,140754468577468),(1052,123156309180512),(1053,1148524020402225309),(1055,828762948764041318),(1057,9334881263144808914968),(1059,828762947018973320),(1060,76773873933023405214556262),(1061,8449433028613221974118),(1063,9445872482010748420140),(1065,15235498147),(1073,108312365498509),(1075,7121298999746791448729),(1079,9335160502266637869158),(1088,99517748945042),(1090,1053962173263609884),(1094,792728653112868966),(1102,102816350896260),(1104,1387164214124453908),(1108,139103590260838),(1115,986391133604241540),(1117,824258248618221716),(1121,855785096552530022),(1127,1396149973036736534),(1129,968378386040152217),(1133,855784546662498406),(1138,9445881521098995540151),(1140,1441187618846335024),(1144,824258249557721190),(1148,292768064330965017),(1150,139104060137645),(1154,135255903461478),(1157,15235039383),(1158,15235194982),(1159,1441205211434975261),(1161,842257802781163667),(1163,824255499100815462),(1165,8449590678241492107427),(1166,8377244301116463122901969540702263),(1167,1148521271623344298),(1169,9335178521063261053091),(1171,14647012061241271173124),(1173,123155503898726),(1175,140201021595750),(1177,1441221704109482016),(1178,9408947465916689784934),(1179,1876116),(1181,140202900504678),(1183,4686035995256739479588),(1186,140202900643942),(1190,855785096552513638),(1193,1144037462802366566),(1196,9445881518896750977126),(1197,1387138925356883993),(1199,212945636025510547506212257796),(1200,1876178),(1201,14362542177),(1202,1010273017927406318603567800365),(1203,12953460894),(1204,1715926986922541101),(1205,15369781381),(1206,102815948365981),(1207,23575861470594266571079686),(1208,140753462198445),(1209,3416373),(1210,57178296066084),(1211,1697925787183579228),(1212,3121256),(1213,68727664902248),(1214,106115691405456),(1215,208915598770235),(1216,75564800543957035869487248),(1217,2150158270771006118228631549427716),(1218,3547457),(1219,169328482099220),(1220,3481957),(1221,21104029984373460365543212132409221126),(1222,9076816020391130185906),(1223,207262304305184),(1224,207262304419872),(1225,122607426191521),(1226,1153051259328299153),(1227,3383607),(1228,9445602263834016809120),(1229,9445602264933595521200),(1230,1387164214527172653),(1231,3416445),(1232,4612122903329330618397),(1233,4612235516959917588512),(1234,169328750534676),(1235,11879686302),(1236,101166211080337),(1237,34714232175998011382568290275386300969195655241734),(1238,117659287257113),(1239,1148539965200285846),(1240,3375208),(1241,106114013495449),(1242,9076653868811560362128),(1243,96768030212135),(1244,792721505616273548),(1245,1387164214124494893),(1246,95118293147793),(1247,463926290513502228),(1249,1153027620230914201),(1250,140200686117008),(1251,1253523),(1252,62642343948474401817282578744437284870),(1253,77380661420849020725108919),(1254,11437373172956055117849),(1255,16020111928430140967780360),(1256,135254830145734),(1257,9445764393419662459025),(1258,864790644525899840),(1259,572008833682432038),(1260,135254830145686),(1261,140200551866512),(1262,140200551833744),(1263,100065961246871),(1264,3383679),(1265,103366442524819),(1266,135254360244374),(1267,15200689142615601750066),(1268,1445689568937787414),(1269,138004078747796),(1270,14094073925),(1271,9076761955752708694168),(1272,2150158270771006118235229424582662),(1273,1720444882952609847),(1274,106115691372688),(1275,140753461969089),(1276,828761847507370120),(1277,4612140932570844381229),(1278,140753462198465),(1279,8301904129062719373448),(1280,8412440461270913384512),(1281,1157564200911634496),(1282,801725406134829203),(1283,1144003374653358099),(1284,101166882168869),(1285,1859780),(1286,15839568068),(1287,56631627382820),(1288,89070240858244),(1289,25233776741),(1290,869297544769216676),(1291,101715093749812),(1292,1026920231916568620),(1293,120409074065540),(1294,828746454143230088),(1295,1139548160517431453),(1296,11878793260),(1297,1153060609606557877),(1298,869294245496012936),(1299,95118897217672),(1300,869298094323474579),(1301,846777897163366547),(1302,9334921797192333541524),(1303,67706930290411786862788755),(1304,828759099466383399),(1305,14698446996),(1306,140754468430005),(1307,7221003337553885376090680167538786),(1308,1450142),(1309,1794196),(1310,108314177724548),(1311,103366442524835),(1312,68915560930597689567019140),(1313,106114550341789),(1314,9445872482559699689625),(1316,38388006927212796845662253),(1317,12148015257),(1318,1396185707433091094),(1319,106115154436246),(1320,702597280158711836),(1321,7084401007450525270044),(1322,855785096552407190),(1323,1153027620096893085),(1324,64986884076261718724296848),(1325,465518653890705178656339263620),(1326,1396149973036736550),(1328,116010624786578),(1329,1387138925356941332),(1330,11364023108504683716658),(1331,837769594772398143),(1332,15369781412),(1333,6899897525270080618520),(1334,1720453),(1335,14020912673430744506413),(1336,57430913249740898260172950),(1337,208915598639163),(1338,9445602264933595545757),(1339,1711437685778587693),(1340,13135027595783556603940),(1341,117659958427673),(1342,140754603188460),(1343,208915598762085),(1344,9334876759545113575452),(1345,63144577091456966753701091441725644806),(1346,1396207697866973237),(1347,14093884496543895527471),(1348,12148121753),(1349,9224480021880857968789),(1350,846776247359135892),(1352,114361021358189),(1353,76775054119255276788293661),(1354,9445881521097653280912),(1355,7932928709694793654420),(1356,16980123821),(1357,1031425482019856520),(1358,106114550341785),(1359,38385793097221178055172116),(1360,125906430828680),(1361,101166815166600),(1362,115463853326514027334344751),(1363,89070375157892),(1364,116010826244244),(1365,9076667381809868628118),(1366,101166882250888),(1367,101167352021150),(1368,1724948484660699181),(1369,1603406818917769252),(1370,1153060609606557853),(1371,14094344354),(1372,16980598910),(1373,101166748041374),(1374,1859732),(1375,842274297670394006),(1376,1148520721666203798),(1377,101166009794696),(1378,139652339056737),(1379,14093884498192760496190),(1380,1761428),(1381,14429692057),(1382,17614319690372888063741562890643193862),(1383,140204713132220),(1384,100617461989534),(1386,14094188701),(1387,77380661420849018376011920),(1388,1153060608667033787),(1389,103366375415956),(1390,91819825299558),(1391,842273746169569427),(1392,125909249237138),(1393,106114684584089),(1394,1139516818797723672),(1395,15839568098),(1396,860288695710113928),(1397,4685738737340367683604),(1398,208915598639155),(1399,1603340847884836900),(1400,725165861937872960),(1401,140754602819759),(1402,140754468429981),(1403,1720444882952634419),(1404,11585127269531094761514),(1405,95668317429913),(1406,65893984296366659362726035),(1407,169882936098924),(1408,208915733127276),(1409,15705260229),(1410,10293580449398241935364),(1411,74355727132375418844512392),(1412,169328750534692),(1413,66195625441940910717960316),(1414,1153027620230865041),(1415,1761485),(1416,75564800543947689752166547),(1417,13288808581),(1418,15772459204),(1419,14094114949),(1420,1139513522411446436),(1421,1876183),(1422,1153060605781270685),(1423,38388006945205751992721433),(1424,3137845),(1425,210560033898516),(1426,1135008823070654518),(1427,7932928714643804045476),(1428,15369633990),(1429,1794244),(1430,15369560167),(1431,208915598770275),(1432,1126024166086426726),(1433,1441221704109449264),(1434,114861087508177387602157604),(1435,208915598630941),(1436,170427993702407),(1437,828759099600830609),(1438,9408681751889541742758),(1439,65893320078453872773988488),(1440,128655344099495),(1441,2056397),(1442,923341289315139741),(1443,13208765064918086770786),(1444,139104060309697),(1445,75565907353110007013286051),(1446,31435797993673398709297188),(1447,1441187619047448601),(1448,968375087236694163),(1449,8377244297794979301006968348926005),(1450,100616321048678),(1451,279253417023684628),(1452,7932928714643804029091),(1453,117658213384217),(1454,14094147737),(1455,855784546460967014),(1456,14429888665),(1457,2056340),(1458,1612349146651205702),(1459,139648178307169),(1460,828750302635278481),(1461,11437373172956055093273),(1462,815249400700108957),(1463,9408902433218614861925),(1464,169328482099236),(1465,75564985015906321535549584),(1466,9224425999028509573298),(1467,7121271974300132548756),(1468,13154803860),(1469,882806694182420628),(1470,882808893205676180),(1471,1107991623756079261),(1472,1387141124380139545),(1473,2023620),(1474,1396146124611698710),(1475,842272647731773588),(1476,1153051812507025584),(1477,2398355982999265525792),(1478,139652339056665),(1479,869298094323564692),(1480,1711437685778554909),(1481,123159731535968),(1482,74356870952116174965637269),(1483,16624685518704097037041672),(1484,139104999809217),(1485,100617461858437),(1486,101166882275481),(1487,13758603397),(1488,1711493214270103659),(1489,1720444885033271358),(1490,101166882275473),(1491,12349390993),(1492,6936818032816577216659),(1493,117660630319168),(1494,6936818041613744103564),(1495,1144045712361414830),(1496,1108003719927218271),(1497,139101174407331),(1498,9445881522749269565542),(1499,9445881488660181155942),(1500,463926290513502244),(1501,129757741490339),(1502,1148557009039655014),(1503,828750302635262097),(1504,1126015367845797990),(1505,842273747243393177),(1506,842273746370896019),(1507,7121294495598011400220),(1508,15369765016),(1509,9076653869361651925167),(1510,9076798001593969991833),(1512,9445602263833278415001),(1514,15034138776),(1515,77380661164111403284799648),(1516,1153052360249286801),(1517,463042169349179571497212215443),(1518,1253509),(1520,7121298999746791473305),(1521,208915733127260),(1522,15369535661),(1523,619044377214654560521313239220),(1525,93698540214661191054016534),(1526,1876141),(1527,1153052360450637933),(1528,869278850789572753),(1530,7121298999747462693024),(1531,1153061708850094270),(1532,8670825501939333521581),(1533,101165808427156),(1535,4259869779082362584854504896625700583462051846),(1540,238048227270692),(1542,9224227824150619988131),(1548,1148557008100139191),(1554,169337945022517),(1555,123157517369398),(1557,1720444884026351671),(1559,140754468438142),(1561,119997251088368066158075910),(1563,99516876472364),(1564,752189108969980052),(1565,93697912953314442981335090),(1567,1008895387241578592),(1568,37887541377321827859103476480848560132),(1569,56523776100114064710279313),(1571,109413689352324),(1573,729667262206853257),(1574,1139548708125474840),(1575,140754468847821),(1576,1053962173263740972),(1577,1053962173263904832),(1578,34896853230242715430960374287311592325429187485702),(1579,846777897163399315),(1580,6973553838894898053144),(1581,846777897163530403),(1582,1819515279467397166),(1583,1053962173263806516),(1584,1153060605445701684),(1585,139104127500388),(1586,139104127500332),(1587,1126020317460291743),(1588,14429905049),(1589,17114833125),(1590,1008892082800304153),(1591,963857191877664917),(1592,119688341966159519812812806),(1593,4685765761137155244052),(1594,169878909075504),(1595,1153060609606459549),(1598,14093884496543291547707),(1599,6936804533563640979589),(1600,6678464537692285845532),(1601,227057338966066),(1602,2150158270771006041674036698923024),(1603,115463853326514027334213663),(1605,14462679751585358856222),(1606,139103590375597),(1607,141304223744064),(1608,141304223498319),(1611,1139514621720625180),(1612,896315288739037236),(1613,869298094457921684),(1614,1139514621720789020),(1615,1860088912900251715),(1616,869298635421351964),(1617,1441205211435089949),(1618,11585104751532957933594),(1620,1139541008322428956),(1621,139104126533676),(1622,13208945208903181590626),(1623,1139541012483932224),(1624,140754468946149),(1625,1441205211435089945),(1627,130306759041148),(1629,15369216153),(1630,119686534126683053747281926),(1631,1396149973305188374),(1633,1612349146718330947),(1634,8264956585624875040796),(1635,3501383072076922303766703468608220092350824471),(1636,15369781453),(1637,628911625031406149845175746576),(1638,42207978898540510261179624618328359075),(1640,386269332112014665571836854288),(1641,96725650673923516201844767),(1642,1720506457818873950),(1644,6641530511650326749316),(1645,1058448727910678691),(1646,28683330126454147512456834814838538996538088325138),(1648,125907840114852),(1649,1144029764945854590),(1650,14093884496544365551703),(1651,1720513054888542270),(1652,7121294495048188510236),(1654,51177813408821174384747076754975432710),(1656,842272647731773593),(1659,8412530533263460368412),(1660,8043622684385975894163),(1662,140204712665245),(1663,1135006622973837436),(1664,100066363891861),(1666,102816686710957),(1667,11437553318590417379350),(1670,129756131000460),(1671,6789226072975619637384),(1672,1441205211435089951),(1673,1441205211435032607),(1675,140754468774014),(1676,1466516),(1678,15237762763203378167878),(1679,9076761955202818662552),(1680,140754468692156),(1681,842272647731773587),(1683,1153060605445750842),(1684,106389051217826614904102941),(1685,170428463505415),(1686,1761476),(1687,869295345544568996),(1688,15385471825980966084706),(1689,882806694182420633),(1690,4686036004053637849120),(1691,125358687682585),(1693,21103644591356310488466182758950109190),(1695,3210012722242485723161),(1697,1387164214258737197),(1698,983017482207241834319828893702),(1699,169338883973170),(1700,114861087508177387602346029),(1701,435579043897361967706576557386363226685446),(1702,980563363679120083354257047618),(1703,7646782886665987351421507783270406),(1704,208915598680155),(1705,16577495188),(1707,13154623641),(1708,15385071003414905503812),(1709,113946866880870097915125784),(1710,101166882259097),(1712,15705260242),(1713,262472306053471621035021844508),(1714,1387137825644011555),(1715,208915598762029),(1718,1053965472738410592),(1720,106115020144804),(1721,76473302712111278415315100),(1722,91882088771732427979923472),(1723,980563363679048020811141709890),(1724,107605762027317709607706660),(1725,107605761608481292780216356),(1726,1603411766384828452),(1727,6789226073525174083732),(1728,13960265881),(1730,3137640),(1731,3539048),(1732,13208337187768711389231),(1734,9224480046622352752787),(1735,1072092950022124671798241320966),(1736,1053968222054465700),(1737,828749752879448200),(1738,7084364974254185283648),(1739,7010591510956984156304),(1740,17181941989),(1741,1135037413527871660),(1743,824246703410585736),(1745,1148555360443310255),(1747,1148520721598955670),(1748,986391685037916307),(1750,1711436584052170797),(1751,982944340424173133789904551940),(1753,1144013822228578430),(1754,9371792767341615685758),(1755,1153035867575066800),(1756,125906430853253),(1758,13154574483),(1760,828761849185075237),(1761,1148519072331612335),(1762,10872881300),(1765,11363649245406598373396),(1766,767606847874486693312988381202),(1767,9076626847213796245663),(1768,980563363679120080605477978178),(1770,229256563884124),(1772,70730425507637967457575008),(1773,77378373745326615895941265),(1774,1107988325019869359),(1776,9076667381809868628134),(1777,1108003719121936531),(1780,1144042962843959422),(1781,64684320570944889342279825),(1782,828762948562616483),(1784,108862456864904),(1785,15369650324),(1786,1139514620110077996),(1788,124524045456309211781046322),(1790,76773689407023226968768638),(1791,1603340847951945795),(1792,140754468831358),(1795,8080520683829603762316),(1797,517250301749810843667535316035428029693958),(1799,1711436584656314445),(1800,9371972910221762240575),(1802,139104999710908),(1803,9445881518898898723006),(1804,6936818041063988297868),(1806,4686035998006323896349),(1807,95668116070537),(1808,1148518522240049296),(1810,117660629598233),(1811,62642404852657522002701813265184628764),(1814,1053967671761666148),(1817,869299194305118368),(1818,1053962173263577112),(1820,1153061708313092311),(1826,140204578537635),(1827,9298028311789867204636),(1828,864780199165861952),(1829,101166211170457),(1831,14429888669),(1833,4685765761137155219481),(1834,1067476268599771232),(1835,119686534126683053747314694),(1836,1153060604438880382),(1837,1026922973514604573),(1838,1012658528587207463445446500358),(1839,108862725226629),(1841,1720444882952659003),(1842,6789185531782209126533),(1843,6789108968389319229585),(1845,1139541008321970204),(1846,963869837133758550),(1847,169328347652115),(1848,53171067135856878937199985573459329030),(1849,163424407381511107640194809860),(1850,6899911046515062464662),(1851,2398355982999265452057),(1852,1008905833407463520),(1853,6789226074625692434568),(1854,6789181033131055235208),(1855,1765480330611736622),(1856,842272647731642501),(1857,1139548708125507612),(1858,8744738593318530015318),(1859,95118293106821),(1860,9335160511064274591922),(1861,139104999547037),(1862,309515840307734590580920344582),(1863,7932928714643803938964),(1864,13758603417),(1866,1720506457818644542),(1869,1622161),(1870,968374536876777616),(1871,1139514622123343916),(1872,125358687682657),(1873,140754468315293),(1875,117660629868608),(1876,117659824562228),(1877,15385134050510616879154),(1881,15369552025),(1882,1860125193092489266),(1887,210015244378174),(1891,828746454143238277),(1893,56826302738944000586186780),(1894,6936804533561963200556),(1895,17181941995),(1896,815240603197677592),(1897,15906521293),(1898,9445872514446342160408),(1899,1153060605445472280),(1900,729669461498568728),(1901,1794069),(1902,16980599013),(1907,102816686710941),(1910,76169263440255200909238396),(1911,1008895387510153312),(1912,1761349),(1914,846771848440160389),(1915,17114833132),(1916,63144820938417278664254574895078760454),(1917,1008905833206161504),(1918,1053968222054465741),(1919,102816485245085),(1920,139104060137653),(1921,123315045777652445849600045),(1923,7707630123940087290875945656098844),(1924,169335864074260),(1925,11437373172956323569689),(1929,539803519245128170964003504172),(1932,51509674117993261889263145027350167556),(1933,519972560624343503476501620839113801875486),(1934,15938923725173092753470),(1936,14093884496541143916583),(1937,846776247694680212),(1940,846776247694762132),(1941,529870376669163829950157144080),(1943,8264979114614571147327),(1944,140204712501405),(1945,9335119983066211385372),(1946,9372085500767638888574),(1947,846777897163456645),(1948,9076653868811761893542),(1949,12147957908),(1950,102266795630643),(1952,846763051944411281),(1953,563000534916046868),(1956,58493130969887786238063657035741003806),(1957,8080520683829805162644),(1958,9445602264933595545775),(1959,1153060609606508717),(1962,7932928713542614540424),(1964,15369773254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2391772 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c34284f30025 0x1bc44058663062a 0x164135813f0162 0x1a943458e2109ca) (w 0x15c408788f10036 0x39e41a9894f0716 0x9040b385690696 0x9ae14188bf1072)) (q (w 0x2bcc13e847508dd 0x17dc20c8a3905ce 0x1bc43528641069a 0x7f40478e9a8697) (w 0x5140a48d930222 0xe2c379834b00be 0x20e473c83530252 0x22fc4a78569076e))) (q (q (w 0x59c135801b0506 0xd3437241678ae2 0xa0e2368de284d7 0x30ba1a5c1df12cd) (w 0xcb400b4419879e 0x36c34244758656 0x22244b68eee89cb 0x5c11d8c4289e7)) (q (w 0x13cc0c48bdb0736 0xfec1d7896d00d6 0x22244be81eb07fa 0x1e9478187088313) (w 0x4b438c8e71166e 0x118c6b3809f0332 0x18ba096c425084e 0xd34373439b80da)))) (q (q (q (w 0x33c49b43fd89ae 0x26ec4a584f38682 0x1dd44b988a50632 0x148c256879e8ad3) (w 0x1b5c6b38be31602 0x24ea2b8c6991746 0x368c34946f381b6 0x4b448083110df2)) (q (w 0x26ec38e878b1006 0x1bcc49d894b0cf2 0x24b448a884109ae 0x15c2379c31902ce) (w 0x1a6440188111e42 0x21ac4d9801a8f3f 0xcfc1a082190256 0x1bcc4a8879f0e3a))) (q (q (w 0x93418c8167122a 0x1e7e1c68b9c8de7 0xba405c3111792 0x1b46b648118c16) (w 0x38e4323c6470c86 0x202c48048398c86 0x1c743c58803025a 0x24b448a884116e2)) (q (w 0x1bcc408894b049a 0xc642b4836514ba 0x1442096c167114a 0x5dc04b867b0ad6) (w 0x1a244e288390d12 0x16446b6480b8df2 0x3c0c2e1852108b6 0x202c4a88b1f0c02))))) (q (q (q (q (w 0x3c644a087170132 0xe3443589cd0202 0x2454420831104ee 0x93c12680ff125a) (w 0x297437988111296 0x4060b3831906ca 0x1e244b982150681 0x9e402f838e842b)) (q (w 0x85421282ef04ee 0x86411081011202 0x1bcc408894b025a 0x15a41b28a5d049a) (w 0xd7c0b388a50676 0x397421441018632 0x24041f383e50a0a 0x12a437c87a50a8e))) (q (q (w 0x1a744a885b307fa 0xc044fd86970cca 0x24544208d670d7a 0x1e2c3b68989125a) (w 0x26ec408871d1006 0xf6c30582230632 0x2294080894b02ce 0x13e2096c07b0203)) (q (w 0x23c50884e901c2 0x186c75982310486 0x2f2410ac45d00be 0x18d2080c101025a) (w 0x27d44a6412d85b6 0x9841c08311174e 0x90e521883a8463 0xa744a8846d125d)))) (q (q (q (w 0x22245bf89011316 0x26741a388ed01aa 0x2c6c4a5860b0446 0x59c49689151082) (w 0x254222dc69110d6 0x11b4480892f1316 0x182c1118aef0462 0x59c49689151082)) (q (w 0x1db44c4886b1726 0x235c4528bd508b6 0x179428b445b8202 0x252a2b4c60b0446) (w 0x59c047856908c2 0x235c345845b114a 0x267447646f38202 0xe143e78ac10ee2))) (q (q (w 0x88c2f2858d0b5e 0x45c10a894b0c16 0x235c0b388a50de6 0x251208bc45b0202) (w 0xe1413083750d02 0x40446b868b08b6 0x17c41446f3822e 0x44c405c3850f9f)) (q (w 0x40446b81170de6 0x17c1bb411788b6 0x17942c68a488de7 0x1ccc6dc80169073) (w 0x252c1c1883b92ce 0x43c08986f31072 0x17c50e492f82ce 0x254400d892f0706)))))) (q (q (q (q (q (w 0x40422d811711ae 0x6c1c1883b114a 0x40422d811711ae 0x77c02f8d9e9077) (w 0x116c08b801b1076 0x372a41dc10111ae 0x27d44768bf1019e 0x127441287711556)) (q (w 0x252c53b88391012 0x6c1c1892f1076 0x235c22d811712a2 0x40645281670202) (w 0x252a08bcaa909ed 0x229410c82410f9a 0x116e0b38101117e 0x1f360808f3b117d))) (q (q (w 0x97c4e289c3012d 0x1be4188827d1062 0x2efa412c5e500be 0x3cc3e6483b83e2) (w 0xd623e6c101117e 0x1f346e2492f9df6 0x24de08088bf1df6 0x159c02789cb0241)) (q (w 0x1a140bb8853010e 0x4422c8e451b46 0x13d434484e90df2 0xcac3e68bd509d2) (w 0x48608088bf126e 0x214e270825b1275 0x2294138c5e504e1 0x35c24a7c1670d32)))) (q (q (q (w 0x253c4c5c22f04b6 0x22fc4a5812112a2 0x25ea090c9370202 0x8dc386494f8d32) (w 0x40445f89370242 0x2d412181628243 0x12746f040b58df2 0x8de120859682c7)) (q (w 0x40445f86d312a5 0x98401c42438f9a 0x48448081670d6e 0x90c4a887cd10d6) (w 0x3bec12c80388e1b 0x22fc3e6886b0d6e 0x59c09089010202 0x1adc3a78038926f))) (q (q (w 0x21ac090890102ce 0x254e08088bf0f9a 0xdf43058dc10539 0x254c01c894b064e) (w 0x59c35b88a5126e 0x1f3443581211202 0x24de3868101117e 0x254e193837d06b1)) (q (w 0x16fa138c69904e1 0x116c4d9ca690d02 0x24dc4a882711296 0x229408088bf0e1a) (w 0x9044d9445b82ce 0x2cf2386c101117e 0xe4476832706fa 0x9c44bd89510d3e))))) (q (q (q (q (w 0x1c344a5860b0bca 0x24043e6886b114a 0x22fc0b386b70242 0x2542386c45b0202) (w 0x1c3412148a58486 0xe42078f388487 0x1adc121895109ae 0xca4386845b02ce)) (q (w 0x4844808101117e 0x2b9a121c7cd10d6 0x16c01c445b81b6 0x1c34452405b8d6e) (w 0xdf41ea8498914b 0x229401c885300b6 0x484480870d0486 0x40445f87cd10d6))) (q (q (w 0x343a02dc1670d6e 0x4066e789dd00ba 0xdf413088db125e 0x135c02d8239064e) (w 0x48474688d68243 0x210426b893511da 0x59c02d892d122a 0x15142f284908243)) (q (w 0x1afc59b86950bd6 0x1df44cf87ef0726 0x2d3c3c387890f16 0x3cbc34f83211346) (w 0xa7c496891511da 0x59c4448c6d00b6 0x1840ba424391ae 0xc143c482bd0e8e)))) (q (q (q (w 0xf6c4ed814b084e 0x3bec1468c0d074e 0xecc5c386b1019e 0x8e44448c6d0652) (w 0x4043da406180b6 0xdf4345892f04b2 0x4840308243064e 0x2f52030c05b0472)) (q (w 0xc9c1be892f16b2 0x40602d82390252 0x18044a58bbb1df5 0x90c69a8391170e) (w 0x31b4094810111ae 0x254402d823902ce 0x192c4a5410180c2 0x34d41c886010243))) (q (q (w 0x8e40b38c6d0252 0x404030895100b6 0x3414270874c8487 0xdf424e8261125e) (w 0x40412188d7064e 0x108402d823900c2 0x1774429801680c3 0x1c6c1778bd50056)) (q (w 0x31b4094805b1526 0x222403088bf01aa 0x33b4090410184c2 0x25cc4cf86bd0c02) (w 0x273c09886690e7a 0x31b449689151082 0x18445f80d502ce 0x3a745ea41219112))))))) (q (q (q (q (q (q (w 0x12413c830505ee 0x4a402d80ff0242 0x16545ea412184c2 0x146c4a042438252) (w 0x48411d8017023a 0x40447687430486 0x2e5a080c05b04c2 0x10a407f896f013a)) (q (w 0x1c74274878b0b1e 0x261c5ea83e707ca 0x210408088d71cee 0x4a402d829f125a) (w 0x18445f80d518da 0x33b44bd41019112 0x1cfc3fb86690ee2 0x48606a85e50d2a))) (q (q (w 0x252c121cbed00b5 0x210448a892d0242 0x222403088bf0202 0x164c56a406182ce) (w 0x8f431085bd0cfe 0x486030810180b6 0x3e45b6836108e9 0x7fa182c05b0796)) (q (w 0x3bd40c88e0702b6 0x84c15e85f91ada 0x56e02d806f01ee 0x7fe46b8f2f11f1) (w 0x16c4b68a2f002d 0x1fdc7138c0886c3 0x11b440e8ad48723 0x1a545ea85e509d2)))) (q (q (q (w 0x11d647681ff0722 0x24545a2815b06c2 0x252c0b68167125a 0xc1c18288bf0242) (w 0x1084094806100b6 0x56c1dc847482b7 0x5b40b3892d122a 0xc1445f81211296)) (q (w 0x1084094806100b6 0x2f542f285dc82b7 0x23b40ff83910d2a 0x8ec00b88bf06c2) (w 0x252c0ad822d0472 0x4a4030816d0242 0x16c0b3892d122a 0xccc3c840618842))) (q (q (w 0x135c130820d0243 0x1a5477c85e511ae 0x265c3c588030fda 0x2c243b3871d12e6) (w 0x5c45f894b0036 0x8b411c823b047a 0x24b448a88410432 0x184435842100b6)) (q (w 0x9a20adc16711da 0xc1c6ae41ff85d2 0x56c1b0c05b060b 0x21aa23ac06110d6) (w 0x252a1b0c06106c2 0x1c362f2859397da 0x1a541c288d71d1a 0x24b448a884106c2))))) (q (q (q (q (w 0x59c0ad88ed00b6 0x27220adc06110d6 0xe1445f88d71e5e 0x21040ad84750716) (w 0x184435892d122a 0x56e0b388ed0d3e 0x19421b0c10f1581 0x265c02f827d049a)) (q (w 0x235c18c8b710ece 0x8b411d801706c2 0x6c0ad805b0432 0x3574210806110d6) (w 0x184435805b060e 0x2e4001863486c3 0xd9c2e68a7f07ca 0x265c3e8899f14ba))) (q (q (w 0x1fac3f6801d043e 0x163434a89750e7e 0x25ba001c3190bca 0x6c421481fd0132) (w 0x1e2c61d81c115f6 0xa7c49688410e3a 0x184435842100b6 0xf9418c8367034a)) (q (w 0x1cd223ac24d14ba 0x2dc410f801d0416 0x25c0d88c3a8ca3 0x2dc400e8c410132) (w 0x6941f280b908ea 0x97c18c8a5d06ce 0x1b4c4a5824d0006 0x1084030886b0036)))) (q (q (q (w 0x33c420891502ce 0x30e40dd8096834b 0x82c4448afb137a 0x6943ba8973133e) (w 0x97c02d892d019e 0xe1446b824d0006 0x21ac00d86d306c2 0x24540b3842100c2)) (q (w 0x11d20d2c94b1082 0xd043b389970a1e 0xd3412f86ef034a 0x93400184d710a6) (w 0x1ac436989151082 0x59c0ad84210036 0xd841c288d70632 0xe030886b1296))) (q (q (w 0xc0d2c05f04f1 0x184435805b060e 0x261402083648007 0x1cfc3f587f7132e) (w 0x10618c869512ea 0x1dd44b9899f0415 0x9344de8a5d1112 0xc1ed89db034a)) (q (w 0x56c49689151082 0x108400d805b060e 0xd841c288d702ce 0xe030886b1296) (w 0xc116823b187d 0xe030886b00b6 0xc02d823d0c35 0x33c2001c06110d6)))))) (q (q (q (q (q (w 0x16c00188bf0472 0xe0ad806110d6 0x1867a089810319 0x265c3be89e118a9) (w 0x29cc7a1893f0ffa 0x2c220adc31b0d3e 0xb8c38e82bf0432 0xe5404b86010f02)) (q (w 0x6340a581b50eb2 0x16c1e2819300d6 0xc6c0b3869f07b6 0xe4c406897e8297) (w 0x1d9c38e877d1006 0x33c07489a5045a 0x23b434f831b0296 0x219c45f83db0312))) (q (q (w 0xc0c0b38af100aa 0xc48083c502da 0x14a42a3405580b6 0xf6c1c983950bd6) (w 0x1a7c0b6892d122a 0x3a6256831b02ce 0x167c2f2885312a1 0x2f5458d8eef1296)) (q (w 0x10e41c088d70d2a 0x5b4181892d122a 0x16c0018901078a 0x626067816700aa) (w 0x180c0d0852902a9 0x252c1c98397016e 0x8b411e8281002e 0x6240c282c70586)))) (q (q (q (w 0x1804256821301d2 0x25cc40187ed12fe 0x33c4d28f430e3a 0x5b4181892d122a) (w 0x16c0018901078a 0x3a618d81670d3e 0x5560ad8d6313e5 0x25342f283910d29)) (q (w 0x27840aa88d70702 0x180c37c895113ce 0x24b448a88410c12 0xc4808303053e) (w 0xc6c0b3816d00b6 0x56c080894a82b7 0x35b429084e682b7 0x146c34387e1168a))) (q (q (w 0x25ec2f285a117aa 0x4044a5821f0e2e 0x269458480d70432 0x1ff440487711cde) (w 0x2454420815b12fe 0x16c0018901078a 0x59c34f805510d6 0x10cc0a541018636)) (q (w 0xc0c0748101030b 0x3a602d80031202 0x25fc067818502b5 0x1df438e87fd134a) (w 0xc0c0b380e90f02 0x3a602d80031202 0x2540b68c5b1989 0xc48083c5070e))))) (q (q (q (q (w 0x3e404a410180b6 0xc48080e9117e 0x33c0a540e980b6 0xe4c3c0871d134a) (w 0x290c2218387117e 0x1a7c181828105c6 0x295c46b832102ce 0x240402d83c501d2)) (q (w 0x1d5a0a5c3db0006 0x253c0adc9e70bca 0x26920c2c3210d3e 0x265c3b883650256) (w 0x18044bf87fd1012 0x1544358303057e 0x3a452b88d70642 0xc480805b078a))) (q (q (w 0x52c08088bf07b6 0x18c4615412b82ce 0xaec4e2865b12a2 0x25420c4c05b00d6) (w 0x6146b687610ace 0x1804313861715de 0x252c18181890586 0x1db44c489e1047a)) (q (w 0x2504278836501fe 0x2c243b3899716d6 0x52c08088bf0432 0x235c19083db02ce) (w 0x24041e280e914ae 0x5c02a886b0006 0x16c095823b045a 0xafc172865a8203)))) (q (q (q (w 0x552095c23d0c42 0x279c304860313c2 0x2104095894b030a 0x5b414f892d122a) (w 0xc0c21f8a430642 0xe1c45f8a5711ae 0x16c1e2810114ea 0x59c001890101d2)) (q (w 0x1a242b386468297 0x290c2fe805517aa 0xf141818101087e 0x2544001890100b6) (w 0x376202ac0e90296 0x1c8c1cc86270c2e 0x35b2074c05b078a 0x3bbc31386171e96))) (q (q (w 0x5a080c05b12da 0x3bbc08082131752 0x24041e2830301d2 0x154476805b12da) (w 0x265c4f340558006 0x2a8407f894b06ca 0x240402d805917e2 0x3a618c81670006)) (q (w 0x261c3b884df1e39 0x235c0b3886b01aa 0x40428780e88203 0xfe44be895111ae) (w 0xc0c1ed843107fe 0x222402d80031202 0x11b45ca40e980aa 0x1c3402d414b896a)))))))) (q (q (q (q (q (q (q (w 0xe8c33c83ee82ab 0x144c1b38337049a 0x163c23680ff13be 0x265c2748155096a) (w 0xc643b38bd50e7e 0xe0406a88d7130e 0x3a45f0843910d6 0x240402d83ad0606)) (q (w 0x3a602a88890006 0xf6c1fc810112f9 0x17245eb843f12a2 0x154444830301d2) (w 0xc480805b075a 0x7ec0248df081d3 0x11b407f81ad139e 0x2f5427481550b1e))) (q (q (w 0x35418c81c10e7e 0x235c02a888910d6 0x17c550404981d2 0x16c34a85e51296) (w 0x4060018901071a 0x1c0b4853509f5 0x86470c8a5b10c6 0xc0c4c3833f019e)) (q (w 0x24041d6831900aa 0x55602d828b0006 0x1fb4080852d0ba9 0xa2c1cf815512e6) (w 0x77c54e81f10866 0xeb418180490b92 0x3a4001890100b6 0x3c24163404991ae)))) (q (q (q (w 0x253c3fb86010ee2 0x2a844a585e50d2a 0x16c00189010606 0x1be44a8410182ce) (w 0x29443580d50202 0x15444481f10152 0xfe421d832f1186 0x16c1d683810606)) (q (w 0x29c2080c0031202 0x1d220aac1ad0356 0x7ec04b89b50ce2 0xcbc1c0810102aa) (w 0x154074804907f2 0xc480805b075a 0x22fc1c384988093 0x240402d83ad0092))) (q (q (w 0x179472a40498006 0x59c300805b129e 0xcd425982bf12a2 0x1243a1822d051a) (w 0xc4808303075a 0x2cdc24d404980b6 0x1fb43b8899f1612 0x180c06c80d30fee)) (q (w 0x25ec39f86950c12 0xab2074c31b0d3e 0x8c2080c29f077e 0x245442080e90bca) (w 0xc4808167125a 0x12447680551112 0xe0402d8101117e 0x1262080c0031202))))) (q (q (q (q (w 0x16c1df8387147e 0x3a20b4c0031202 0x235c190869f02b6 0x24b448a88410202) (w 0x22240b3804911da 0x5a445f895100aa 0xa1a074c05b0b26 0x2d0413c41018d5e)) (q (w 0x56e05380ad0582 0x35b20b3c7711701 0x18ec0ad810109a6 0xc0c23b865b0cc6) (w 0x240437c804900b6 0x266a080c0e90006 0x2f520adc303077e 0x40434483031aba))) (q (q (w 0x16c001890101d2 0x5a41c68bd482d3 0xc48081010d12 0x368c0bb410181d2) (w 0x16b422a8bd51706 0x21ac5c0876d1312 0xff42c685e50c02 0x35b435786f9138a)) (q (w 0x5a602d86170c4e 0x27140ad88bf15c6 0x23b402a88890606 0xc48086f90092) (w 0x16c08082431296 0x22455d410181d2 0x6260808087030b 0x9e42f2858d1959)))) (q (q (q (w 0x17426f88310cc2 0x21ac5c087670fa2 0x6241c3838d117e 0x222402d83030202) (w 0x1be402488ed00aa 0x252c07480031202 0x35f441841018486 0x1a2402741898d82)) (q (w 0x134c5ea811b1ada 0x196c33180970c76 0xc0c0c4816908ee 0x240437c80551112) (w 0x90c4a580e90006 0x2624116823b002e 0x8e445f8b090eda 0x23b4080821900b6))) (q (q (w 0x209434a40178092 0x25cc3f68017071a 0x86411c88bf1612 0x2404121894b0202) (w 0x124476805b0006 0x3ec740400381d2 0x4400480fc802f 0x13e1d683088093)) (q (w 0x15628e8b9110e5 0x124202dc51d10a9 0x169c00140e9959a 0x147400141018036) (w 0x21b41628a128237 0x46c439892b1792 0x215a0b4c01b0202 0x313443689bf1d16)))))) (q (q (q (q (q (w 0x2b2458780cf12c2 0x13a40b488711256 0x6c439800312c6 0xe841dd8856834b) (w 0x3a242a6849305e6 0x1a4435583db059e 0x12ec651890f065e 0x26143b88c270eba)) (q (w 0x284c3fb8d5b1a9e 0x219440b886110da 0xc4b184e91256 0x258c0d288551636) (w 0x5a443888730006 0x404001851d0036 0x40619a87f08037 0x172a0b4c3f11239))) (q (q (w 0x3d620d2c4c1098a 0x3afa0dac11b165a 0x85443241f187d2 0xc443cf41b5836a) (w 0x15ac08a81be8417 0x147443241bf82b2 0xa1e3e889b08487 0x6d449885e5034a)) (q (w 0x24e457f833e836b 0x29a4300861d0432 0x1994335858b15ce 0x6d60da858d1262) (w 0xfba156c23d0c95 0x223215dc4b508da 0x21bc5ae83d3056e 0x1b342f984a509d6)))) (q (q (q (w 0x241402f84d10d92 0x1a9c3548d60856f 0x324415b42c18cf6 0x1e1436981b50676) (w 0x15d41608bdd138e 0xc6459181f0856f 0x127427b88d1019e 0x9c0da82b70cea)) (q (w 0x20743c241f191f6 0x2794536814b0186 0x12d423684e91592 0xade432851b1252) (w 0x3fc0678aeb11cd 0x23444ff81490522 0xddc380838d03ea 0x6d415b805f03e2))) (q (q (w 0x16544944027804e 0x103c32041f181fe 0xa46013801b036a 0x147410c8b5510c9) (w 0x6d43fb87711612 0x2a541068ba6856f 0x146428e89290de2 0x1a9414888e7056e)) (q (w 0x9c00189310036 0x6d411881b504c2 0x9343cf8864841b 0xc4449e89d70a3a) (w 0xc0da84c30bbe 0xa4610688d1004e 0xec437f83110b91 0x2194013811a856f))))) (q (q (q (q (w 0x46e14888e7056e 0xa4632084131471 0xa4432086f1176d 0x9c08d81b50036) (w 0x146412681f08523 0x1e1c4cb8a5d119e 0x2b2c49441f1836a 0x220c28e88650a32)) (q (w 0x239c1ee81f1097e 0x234408d88fb0522 0x9e0138003041a 0x54009800b0f09) (w 0x6d403d80268237 0x1bc437e801a804f 0x1ee0f780028037 0xa0f7c6fb0005))) (q (q (w 0x1c0c00141f18dfa 0x7b60f68002841b 0xa0f4c1e90005 0x135400142918dee) (w 0xb962b08002858b 0xa184c55d0005 0x159400143618abe 0xe5e2b1800286ef)) (q (w 0xa1ccc4db0005 0x7d400143ef89ba 0x10c62ad800283eb 0xa0f1c1e30005) (w 0x77400141e183c2 0x7de0fb800283bb 0xa0f9c1f30005 0x15fc00144758b12)))) (q (q (q (w 0x12662c1800288ef 0xa24dc5850005 0x15d42b640038b02 0x12ee2ba856e8967) (w 0x7ea0fec57503f9 0x15d438241fb8aea 0x6e37f801a898b 0x17f2268c0890ba1)) (q (w 0xe0400244d58df2 0x136e1c6883a800b 0x2d20aac1af02a9 0xdfc06240b587fe) (w 0xdfe24b8efc818b 0x321a26ec03d1ce5 0x1a8c0d1419b8336 0xb5635182d48347))) (q (q (w 0x11d226fc69f0eb1 0x14b433044f183ea 0x144e04b89670a1f 0x13e229ac2c10d99) (w 0x12c4005455b9606 0xaea2aec48108fe 0xd122afc4e104b6 0x3ec073814b103a)) (q (w 0x11b42748b6109ee 0x3cc28d88648ac3 0x21922b1c5611252 0x24a42b1851b1e76) (w 0x9c45c45618ac2 0xe6433140278ac2 0x146c2a888648ac3 0x24a401381b51172))))))) (q (q (q (q (q (q (w 0x15961cc84768ac7 0x21922b6c5191251 0x6d445c851d16c2 0x2e3a013c563004e) (w 0x15922b7c23f01de 0x35822bac0271922 0x3244274857f9d9e 0x9c2b185750862)) (q (w 0x12640588476804f 0x15d6236850c8ac7 0xc922c0c2c508ed 0x13d22c1c0271b0a) (w 0x282c66445858a5e 0x117458a85850236 0x16340d245858aca 0x69451c859a834b))) (q (q (w 0x1fac49e87d106ee 0x24c41cc86950b06 0x11e20d2c5650b0a 0x10c423686871606) (w 0x9bc23745898732 0xd8408d426f8cc2 0x9bc296851f012e 0x3a6c23c848108b2)) (q (w 0x11d208dc3990aca 0x159402e80970362 0x2adc1a48ac284df 0x14bc1b08a3b0d0a) (w 0x9bc2418b030a62 0x15941a1852d0a2a 0x120a08dc11b0732 0xbfc1b0826f1606)))) (q (q (q (w 0x159408d86611472 0x2ac4192411b8732 0xddc44f826f927a 0x147c3308a39060e) (w 0x6942f283990236 0x161449880271272 0xddc137411b8aca 0x227c01389391472)) (q (w 0x267c35e41a5860e 0x180434c8325101e 0x6942cd8663127a 0x46c45c81b50732) (w 0x24e42c289310aca 0x2534468411b804e 0xf6c1f482ef0bca 0x16fc21384291262))) (q (q (w 0x1e14668832b0392 0x13dc07d80e701f2 0x13a42c18815130a 0x1544432851b1e56) (w 0x12142458027064a 0x123403e808100fe 0x16fc2f28930834b 0xdf427483490296)) (q (w 0x3cac27481a509ee 0x1f42a888650a36 0x122c242808100fe 0x14220d2c583091a) (w 0x594494891301fe 0xac3c28b030576 0x1d0c3d584fd157a 0x234447380cf04c2))))) (q (q (q (q (w 0xc6418d8347060e 0x37e42d4889f0cda 0x180422d893114ee 0x69445c81b51602) (w 0x278449c84c30982 0x203c4cf88150ee2 0x9c19288130f4e 0x24f2013c8fb0b06)) (q (w 0x83408d80270522 0xcac3c240278236 0x131c432411b865a 0x1f428c851d1e56) (w 0x122c242808100fe 0x387a0b2c027091a 0x163c174847f022a 0x69615d868f08da))) (q (q (w 0x22e2137c51d004d 0x13a40d281b502ca 0x1fc03e85191e56 0x123424584850102) (w 0x5961378865004e 0x2c0c0d2c51f1209 0x19d427684eb08a2 0x3d54440426f88be)) (q (w 0x46e02f811b0716 0xaec141825b0f09 0x46c45c81b5096a 0x1474795886508be) (w 0x20403f807d0a32 0x9c246848b090a 0x117c08d407d82ca 0x163a03fc0270486)))) (q (q (q (w 0x22e40da84e11216 0x282c03e867f00fe 0x9e013856d00fa 0x2cea03ec39908f1) (w 0x1ed46e789f512ce 0xdf4193822f04b2 0xfbc0fb849a80ff 0x46e0f180968103)) (q (w 0x14320b2c2411431 0x26320dac68905ca 0x100c17c42438a5e 0x3f2192c43d0886) (w 0x70423a434982da 0x8ae013822a890b 0x1e82245c0270e29 0x9c390448d804e))) (q (q (w 0x20e01380828983 0x1c62261c0270e59 0x9c3d244c7804e 0x15b601387a88a63) (w 0x12422a3c0270a8d 0x9c4f84491804e 0x16160138c708b07 0x138a2c5c02719b9)) (q (w 0x9c66344e3804e 0x1656013875e8b27 0x35322cfc0271a95 0x9c54145c9804e) (w 0x17560138dd08ba3 0xf7a2fec0271c15 0x9c0eb43df804e 0x186e0138e5683af)))))) (q (q (q (q (q (w 0x39c2323c0271a9d 0x9c4d5466d804e 0x1bde013896e8ce3 0x1532282c0270a09) (w 0x9c0ce454d804e 0x1bee0138cbc833b 0x3c1a37ec0271a75 0x9c6424701804e)) (q (w 0x1c1601389828e07 0xa8a386c0271e05 0x9c0a642a3804e 0x1c560138e26829b) (w 0x3be238cc0270e4d 0x9c4b24721804e 0x8a601382288e47 0x363a169c02705a5))) (q (q (w 0x9c6764727804e 0xe4601383908e5b 0x102328c0270ca1 0x9c7464041804e) (w 0x3a601380e88e7b 0x122a013c0271aed 0x271c09347498e1e 0xa5445741279592)) (q (w 0x12c3ca848c852b 0x2e3a3abc53f0e9b 0x13a42ba47598786 0x135c1354575896a) (w 0x1d761e08c5684d7 0x13a430a84311ac1 0xe644a486c908ee 0x1d7e55c851d0a36)))) (q (q (q (w 0x12d423685890a19 0x16264a4850d89d2 0x36423b0c4eb12c1 0x78c28945918b22) (w 0x15ca289c20d03ee 0x1823c2c1430226 0x1242030c6b502be 0xd023c8c4ad0bd2)) (q (w 0x169418f87e1017e 0x150c49f47a181ea 0x200c59785b28f4b 0x2dc43b6871d1312) (w 0x1f3602e82788f53 0x203634482e50dd1 0xa8a171c2e3012d 0x26144748427013e))) (q (q (w 0xc8434a83dd0fee 0x204e1cc84808547 0x23e240ec60b0539 0xe64242482587d2) (w 0x20ee2188476890b 0x21060f181f7012d 0xb8a432c9a70cbd 0xb1c15f80a5035e)) (q (w 0x15ec0b88546835f 0x109c25685290bd6 0x1e1c35f8393072a 0x1dd44cb88090efe) (w 0x1a7c1ee82d30e4e 0x179424841718642 0x1afc34a85eb095a 0x267c3f78393166e))))) (q (q (q (q (w 0x1e1c3c4878b0efa 0xb8e1ee83210d3e 0x15ee20b83770dd1 0x106a1f0c3e11a21) (w 0x259a2f5c52d069a 0x7dc00247278812 0x25e4361477f93ea 0x21ae18985c490cf)) (q (w 0x220e0f183970935 0x2eba444c601129d 0x227e2de865b05d2 0x19c2452c97d0741) (w 0x25a45cc53f0a72 0xf7402048bf83da 0x1ec4087884a91a3 0x1bec00e870e8f63))) (q (q (w 0x269473782cb040a 0xe4c21284271612 0x1fdc3be89850ee2 0x35ea102c31b0fd6) (w 0x146c439484b8446 0xed45d448d780be 0x8400f834691cf 0xcac58b87c28043)) (q (w 0x3cc1ac8aa901be 0x271c6d948ed8716 0x15b473f48ed91da 0x194e130865291f7) (w 0x120a480c25f1545 0x38c5bb49138732 0xe1c3ae8a3f1b66 0x1c2466540e38782)))) (q (q (q (w 0x24946b38b370e1a 0x255a3aec851098e 0x16242df89158bca 0x16fe3f786950a36) (w 0x118c179875d1006 0x14740e4842909b2 0x1d7646f88ed10e6 0x14743ae85bf0f15)) (q (w 0x2c622dfc8ed10e6 0x25723aec3b71b6a 0x2244456875d0b7e 0x247677383291a0a) (w 0x182c274896112ad 0x146c0b882e31292 0x21440e48b4f1346 0x1a7c1ee8873124a))) (q (q (w 0x224407c81169253 0x247447a88ed1252 0x1d7c439491d91be 0x6160c281f88ebf) (w 0x24744ae88ed0ebd 0x13a44a4475f9212 0x3e448ec51b09ee 0x21cc49488911257)) (q (w 0x1b341a7891c925b 0x21cc496895d1572 0x22b42df8890925f 0x24c619483b3076a) (w 0x21ac49bc28d14b5 0xd142df88ad060e 0x3ec274814b1122 0x25241a880f901ce))))))))) (q (q (q (q (q (q (q (q (w 0x2574498851b123a 0x24bc47a8329146a 0x23b443989090ebe 0x3cdc3e1435191be) (w 0x1d7e4f18a3f1b66 0x35c444182571575 0x147428d89490732 0x1d7c1a988ed10e6)) (q (w 0x39c07d87c3070e 0x2474439435186a2 0xd464768351123b 0x21cc1a8851d0f45) (w 0x36ca497c95d11da 0x239e07c8eff11ce 0x7240e5820d1211 0x24e61a888ed10e6))) (q (q (w 0x239c47a892d11bd 0x24e444880e31212 0x38e49788ed0382 0x1f0a473c60b0d85) (w 0x8e46918099126e 0x16fc45686f7002e 0xf9417783291262 0x2d3c26c842911ea)) (q (w 0x237c42888911252 0x24bc476887301c6 0x23b4495887281c7 0x22b45f6891489b3) (w 0x1a542df851b0b12 0x1e2c47a87ef0652 0x136444880e31252 0x23b44398421098a)))) (q (q (q (w 0x24bc35b835111be 0x136628e820c81c7 0xd44071890910e6 0x23b45b340e391da) (w 0x24741a98aae86a3 0xe644a4875f1106 0xdf447688730a36 0x29622dfc20d01c6)) (q (w 0x245634889f51796 0xd4648483510b7d 0xc9c28d8b271291 0x39c1a2825906fa) (w 0x23b4439895301f6 0x2d445c645bf81c6 0x38c1be829d04c2 0x36cc10c88ed10e6))) (q (q (w 0x255c11c88ad0c16 0xd12120c5bf0482 0x16fe0718b9b0b6e 0x21242df8ab91515) (w 0x1d742108327093a 0x38c1be824112ba 0xbbc13b45bf86a2 0x22440e485e50f1e)) (q (w 0x16fc120895d1e6a 0x9641be875f06a6 0x21cc07d80e7068a 0xd46071835111da) (w 0x254c6d9822f0b6d 0xd121a8c0e306a2 0x1d3c07d80e70116 0x9044ae835112ae))))) (q (q (q (q (w 0x235c241408b81c6 0x16cc1cc894908aa 0x1b0c33285430a1a 0x1c744c488030d7a) (w 0x1a32071c29d0eda 0x237c439835180be 0xd1c18c80cf01aa 0xa74071833f0b6f)) (q (w 0x4342f287ce81c7 0x1fbc4398695070a 0xc6440180d511be 0xcfc2e8834711ea) (w 0x16fe49288511612 0x1542c4c51b0b11 0x1a542f289c710e6 0x1c744b988030fda))) (q (q (w 0x2e3443940558b7e 0x2234270805f0576 0x11b44a445bf84b6 0x117c489847f0a32) (w 0xc1c2df405780ae 0x22442db89ba8b7f 0x267447a822315ea 0x257404588c70036)) (q (w 0x16de04588c714de 0x34c5f6865112ad 0x22b44928851130e 0x1fb44cf87f70ee2) (w 0x17444ab46518d2a 0xe1413f8aa10432 0x4a402f865111be 0x22b4183892510a2)))) (q (q (q (w 0x1fb44cf87f70ee2 0x1cb44bd427f8d2a 0xd045f6866912ae 0x1dc413f887301aa) (w 0x249442886950fee 0x14742c4427f915a 0x2fb44ab85e50b13 0x2c4c086844c8ca3)) (q (w 0x1b042c3809708fe 0x1d7612f805f0cb6 0xe6424085870cb9 0x120602f875d098a) (w 0x107409c82b31371 0x3840868a05012e 0x1ad43e18a1b116e 0x244c40c8ac4821b))) (q (q (w 0x189c6f4810d08be 0x357413c825f0902 0x18e418387ab0e86 0x182c071410d80be) (w 0x43447a42b38446 0x17c31c88df0e7a 0x9fc32885e510e6 0x257414f892510a2)) (q (w 0x257407182190842 0xc7c069873e821b 0x1fb44cf8b3701d2 0x180c13fc5a90d2a) (w 0x267c2e8441d8c12 0x12063fb87ed0ee2 0x15402b85bf0f85 0x15624086950bca)))))) (q (q (q (q (q (w 0xacc456810d083a 0x15e4ae892510a2 0x22b4492885100a9 0x180c304827f0566) (w 0x156159892510a2 0x1b0c06984a90b45 0x1f244cf873f0b5a 0x25ec3f686690cca)) (q (w 0x1624439410d8d2a 0xc0c08685e515c6 0x38c10c821f044e 0x214415988ad00aa) (w 0x15402b890880ab 0x31a44a440558d6e 0x252202bc8df0a32 0x38e28c8a130d0e))) (q (q (w 0x1dc4111829d0b6d 0x9fe3f6899f0fee 0x12d423687f31bd1 0x14744a488730c46) (w 0x9fc14e851901c6 0x180431288ad0446 0x108400d8ab90d92 0x31dc4638d1712ae)) (q (w 0x29145b340e39572 0x38e07189090622 0x9fe1f781ed08e9 0x11d2159c1e908e9) (w 0x38e07185898732 0x13f42dbca3b1605 0x38c36681870b7f 0xe6415940e39572)))) (q (q (q (w 0x38c30a8e008567 0x18e604588c681c7 0x2b52071c0e30036 0x88c28b465192da) (w 0x1d7e1968d8c8ebb 0x58e1c0826102c5 0x1d721b3ca3106cd 0x8343bf475d8c16)) (q (w 0x1dfc106843a8eff 0x1f6a3bfc3810622 0x3ec24a47cf8036 0x263c3b9449581ce) (w 0xfd42e380408fb7 0x1a641f482a10dae 0xa863f589e1132e 0x212610681f50881))) (q (q (w 0x3ec3fd8bb310bd 0x2ab40ff48d781e6 0xe1c1c5885e83ff 0x216415b88b291db) (w 0xc4437f8a44923b 0x24a642e88e110f6 0x294a495cce911c1 0x3b621d5c92b0756)) (q (w 0x99e42e885504ce 0x1962495c38d1c65 0xfa41fa492d8732 0x24c60ce89f2925f) (w 0x222c6a18f4f10e9 0x21d249bc6ab0036 0x24da49cc81b0cda 0x24c2314c01b0c52))))) (q (q (q (q (w 0x24e4314887b05aa 0x21f41f48d07020e 0x265c18c881b0a32 0x26143f589e10efa) (w 0x18a63b987f70ee2 0x24a4049824d14c9 0x108415b838d0622 0x265c18c81290c52)) (q (w 0x1dcc3fb87710fd6 0x2be4152875a8c53 0xfc458489a512fe 0xc6440d887f10f6) (w 0xc4444f8276854b 0x8646a1888b041a 0x1fdc3b88319067e 0x25f244fc6010ee6))) (q (q (w 0xeb421c84db89b6 0x33c44f88750606 0xc6436983411602 0x1dc43f6899f054a) (w 0x1fac3be89e10fee 0xa961c681f50ee6 0x223c15282a110f9 0x21fc28c87730c52)) (q (w 0x27c0eb42a59036 0x294436b86330336 0x21fc1f483f51666 0x27844cb86991036) (w 0x1dcc3fb89850fd6 0x21ec1d589988337 0x154c2c9430390fa 0xfc41908a4d13e6)))) (q (q (q (w 0xe240fa820d0606 0x2c04256819b10fa 0x4a443f851917c6 0x265c34c82a510ee) (w 0x267c3f589e10efa 0x66e44787730fda 0x1f8c64080ef0eb1 0xe241e18a2b1766)) (q (w 0x3be15288770336 0x19b4351832119a5 0x28fc58c8c9710f6 0xc0e1f4881b045e) (w 0x27cc61582d90339 0x206c58c887b0126 0x32021d5c3e90252 0xe2c18183ab138e))) (q (q (w 0x265c3be89e1130a 0x21f43b987eb0fee 0xa9443b819b01de 0x2152077c5190252) (w 0x1262077c0ef0a36 0x1c3c30d419b8a96 0xc0e04f86f6854b 0x41c2128427059a)) (q (w 0x1d9c4cb88cf14ba 0x9e21d5c71d0f16 0x13a44d7461b9876 0x18ce07f8b848c53) (w 0x114244fc2cd0ded 0x432494c4ed08be 0xcdc030410d883a 0xbcc178848a9263))))))) (q (q (q (q (q (q (w 0x24e614f83d2926f 0x86c387893707bd 0x11421efcb0907c2 0x87c08643e189da) (w 0x1fdc3b885d1044e 0x23c3d8410d8d2a 0x114602f8c691d66 0x7cc2e8c1e1012d)) (q (w 0x24fe33f8960927b 0x1820dac4e90369 0x28ec63249418772 0x25462188b029297) (w 0x1f9a4b2c0f11001 0xa140a6496f81e2 0xa16070896e829b 0xe145278a9d027d))) (q (q (w 0x2ab209fc10f01c2 0x2c4c6cf8a1112ce 0x4fc31b8a9d070a 0x17c3798c69011e) (w 0xc7405e84aa827f 0x964117827a8c6f 0x212c31b8aee8de7 0x1dc411189bf1376)) (q (w 0x1a543f687c90fee 0x88c4df8a0f003e 0x212e1988e208c6f 0x25a17bc2f71cf5) (w 0x32920b0c161157e 0x51a4b7c6a307c6 0x19d41b9497989a2 0x58404b80cd081a)))) (q (q (q (w 0x25a0b0c333157e 0x1f9a4c0cabf081a 0x212e02980591096 0x260e3f382851d8d) (w 0x33c4d2898111d5 0x7040a3814300b2 0x260c52a83db084e 0x5bc4d24981870a)) (q (w 0x1fac3be893312de 0x5be3fb8771130a 0xa924b7c38517f5 0x19a418f8221150e) (w 0x25bc0678341068e 0x250a152c2010382 0xbc41f6854d0e66 0x1e3c21382ef05e6))) (q (q (w 0xe145e188a3054a 0x1fac4f08911107a 0x23ac3fb8771130a 0x354a152c69502de) (w 0x9746ee8275006a 0x13443c7809705de 0xa1402981490382 0x260408982a50fce)) (q (w 0x1fdc3b88985070a 0x252434a816f11d6 0x5140548160854b 0xa9408780e1178a) (w 0x1a540b788eb070a 0x39d43f3410f9292 0x3b47338e65012e 0xa961c28abf15be))))) (q (q (q (q (w 0x5840fe8e751305 0xe140a2814300b2 0x17420b0c2a5027e 0x5840a2814300b2) (w 0x25e20a1c385157e 0x2954206809700b2 0x2b0455f8143050a 0x2a6c4a14143870a)) (q (w 0x228c4148385137e 0xa1409a88bd1786 0x44c1c280cf01e6 0x179408741358286) (w 0x4fc47f805f0d1a 0x17946cf8828821f 0xc6c639873f0382 0x17c067813511d6))) (q (q (w 0x23fc4a48385021e 0x11444a1410f827e 0x22f2087c10f026b 0x3a12087c10f06da) (w 0x8ec10982bd1c0e 0x1f9c4d3806f173e 0x2b7c1dc896d0226 0x6720a1c0ed0286)) (q (w 0x261432386d905aa 0x1fac3fb877d13c2 0x58618d83e30d46 0x251c5b18601143d) (w 0x228c111875d0f3a 0x1dc43e488eb0286 0x1a543fb87ed02c2 0xdb445e8911107a)))) (q (q (q (w 0x23fc4a4812901da 0x50e0878887027e 0x3b40a185e506a1 0x43e09a810f110e) (w 0x17c3d8808f08c1 0x11fa09ac10f0d16 0x43c3408945011e 0x23c130414380be)) (q (w 0x50c710820908fa 0xc120a1c10f070a 0x50c01a88a3070a 0x388402c8846833b) (w 0xe140ce82098666 0x824087419d821e 0x3845024209870a 0xd41c28aae8427))) (q (q (w 0x388404381430412 0x17945a64209821e 0xcbc45e88eb0446 0x9842c68209064e) (w 0x50c22a81351286 0xd413d419d833a 0xe140ce81211096 0x4860a1810f0d16)) (q (w 0xe143458dcf1015 0x4841988259021e 0x39b45a688bc833b 0x16342f28b070432) (w 0x212c59e88eb033a 0x484008833104b2 0x4d44a1814308aa 0x31a4087868b070a)))))) (q (q (q (q (q (w 0x1640f98146821f 0x4d64c886948243 0x9f20a1c519021d 0x28e413e419d8626) (w 0x204a104c25d070a 0x82404b428580be 0x364c0a481f30413 0xa9602f8143070a)) (q (w 0x51c1b787d304f9 0x3843f48259070a 0xcce02f82a501e2 0x17c19981130411) (w 0x1fa412c819c8413 0xe1415280f101c2 0x11d20cec20900be 0x192410841f383e6))) (q (q (w 0x38844ee868106de 0x826130849d070a 0x7f2108c3990005 0x115450742a589a2) (w 0x223a1a8c4fd0667 0x11ec0264461992e 0x3742ff404d88be 0x27d44b38ba488f7)) (q (w 0x14da23ec3810806 0x92c55741b38366 0x48c0d680070022 0x1e1c0836f0882) (w 0x3784266c4cd1009 0x13da268c32f075a 0x11022a6ca6d19b2 0x11022e8c1f70dfe)))) (q (q (q (w 0x46e37f85d10236 0x13b4274812306e5 0x21aa091c6830cea 0x11022e8c9f5085a) (w 0x5322ffc20d1082 0x18e03280630642 0x215a032c1e90931 0x3ec3dd414d827e)) (q (w 0x6ec25d464793c6 0x1a362768c368c93 0x2742399c0f909ee 0x1926236858f0c92) (w 0x38442b85dd1359 0x2f0427b8a6d0f76 0x1d7628e88568bbb 0x224a3d8c29107f9))) (q (q (w 0x23c594480586da 0x2b6a11bc399046e 0x191e1be8a3f0c8e 0x2b4208bc37d022d) (w 0x146c45186911b9e 0x39c1a9834504b2 0xdf4323811701f6 0x201442b8893064e)) (q (w 0x191e2f28134822f 0x1592402c3e30269 0x152c2a7880b83e2 0x204e4a586c88a9f) (w 0x99613284e10575 0x156a425c92909f9 0x156e33d86a70d52 0xd6407989ef1515))))) (q (q (q (q (w 0x19d4193837d14c2 0x24a633d84e909da 0xe42399c7331dfd 0x228a0b3c7f702ce) (w 0x1a542f2851b0a1a 0x26b20b3c89b02ce 0x25e6453894b9636 0x22ac28e889702ce)) (q (w 0x179439f4167822e 0xb0427b85dd019e 0xc6c28d88a309d2 0x31922eec117112e) (w 0x17744bc49818612 0x28c710416782ce 0x7a4341816b0292 0xf4c0768b5d00ca))) (q (q (w 0x271c1c286f10d9a 0x7a451d87848147 0x1b341e980ed00ca 0x13fc1c280a30036) (w 0x45c19d8857021e 0x215c08785190582 0xc4c48b406582ce 0x2aba051c5e50412)) (q (w 0x1dc46c98b090432 0x1a5439f87f7019e 0x45c18d805f0146 0x1eea051c897070a) (w 0x18c4047845f0bae 0x2b1c36b82851226 0x22b41f189e713c2 0xc6c02f80a3108e)))) (q (q (q (w 0x43c27f8385022e 0x28e44b869f1132 0x28c0b5c451114d 0x59c42b80651156) (w 0x96458987ba80cb 0x211c08784ff011e 0x35e2051c05f070a 0x59e13d847f0432)) (q (w 0xc7418f80210955 0x82619f8d7b0f3a 0x1dc43e480a302cd 0x23c34a87f70fda) (w 0x13fc1c281170bca 0x92051c05f021e 0x28c24e82611352 0x1960b5838500ca))) (q (q (w 0x39bc26e831d1ac9 0x59e4a588568147 0xb64129416b80ca 0x146c69688a287a7) (w 0x172c1e985ce88ff 0x1e5c3a9846b07a7 0x1f443b88e6f0e16 0x1fac3fb8227043e)) (q (w 0x179428d8695141e 0x319436444ab8b1a 0x11fc22a84aa8bbb 0x147444d881f0a1a) (w 0x45c1af851b1146 0x19442b816b114e 0xb6c168842480cb 0x5ae1cc865c822f)))))))) (q (q (q (q (q (q (w 0x1ec2168c2910b35 0x45c31a447f8d62 0x362416b84248b37 0x1b223c2c58d0b9a) (w 0x228a3cbc6a51302 0x25e62b3894b8a32 0x1a9460c87970bba 0xc222eec0650df2)) (q (w 0x1be435786e912f2 0x1e5e3458065080a 0x2c24539852501d1 0x1f843b8899f017e) (w 0x1fac3fb87ed0c06 0x207c34a873f12f6 0x225c34f831b1136 0x1be44208588817f))) (q (q (w 0x3a428e814c81d3 0x3a6032868b1b46 0x129c07486b1017d 0x16342f285dd1156) (w 0x1be435688e4817f 0x208433c8944829b 0xdfa05fc065017e 0x2fc45380e90cf2)) (q (w 0x1e5c032814d18a2 0x4fc3ae877e817f 0x1a446ee40e980ca 0x147428d85ff1146) (w 0x4fc510838110ae 0x17fa0a6c0650842 0x215c13b851d04ba 0x108409f8a210702)))) (q (q (q (w 0x1dc4584821900ca 0x53444b897f1012 0x83403d8588829b 0x17762748648894f) (w 0x1474324c20d0ac1 0x4fc42b86010f2f 0x53403284211442 0x46c2a68a4e829b)) (q (w 0x215c22081230a3a 0x4fc5108381163a 0x10840a688ab0036 0x11f208dc0650676) (w 0x1744074412384c2 0x2fc08d80650246 0x10144358122817f 0x194074842d13ea))) (q (q (w 0xdec28e85fe81d3 0x224c074813f10ae 0x1941878089017e 0x3a448a89ac81d3) (w 0xc9c09f885706f6 0x19603280bf1126 0x326a05fcc371125 0x30c3dd40e98786)) (q (w 0x229c0b285c28237 0x5362a580028247 0x12320b2c3230535 0x366214dc69b0d3a) (w 0x34c11543238036 0x10b60768bfa86f7 0x1eea23ec38d03ce 0x2df4195832d08be))))) (q (q (q (q (w 0x174639988928b87 0x2fc00884ed15a9 0x2fe19984f88023 0x4600885c306b5) (w 0x170e03288e91129 0x109a399c3090ac9 0x19444a83dd090a 0x37d4008482183e2)) (q (w 0x692008c89301f2 0x1eec58186750bca 0x28ec27b89c7114e 0x3b465d8bdd1aae) (w 0x234421381d310ae 0x208425f88750022 0x22541ee889b103e 0x854453401180ca))) (q (q (w 0x234447c85e510ae 0x22ac44d881f0e7a 0x19444a83dd0022 0x13f413784f6834b) (w 0x21d438c80f90bca 0x292c42b851d169e 0xf7421381c10642 0x4445581a51126)) (q (w 0x74e44d8065112a 0x1ff44cb889f06c5 0xc8426f86bd032e 0x65e04f869f07ba) (w 0x65c300845d0245 0x69444981d3114e 0x170c00888ab084e 0x19444a83dd103e)))) (q (q (q (w 0x14a4256858a8023 0x1afc0cf80c105c6 0x1a7c16983950d7a 0xd943c4899f0efa) (w 0xf741908787132e 0x30ac63588ac8183 0x1a542f285c7114e 0xd8c3c587ef13c2)) (q (w 0x207c44d80c11156 0xc840088787132e 0x48e032889507ba 0x2be42f882070511) (w 0x65e1908c2b05aa 0x31941848e391295 0x1bc41a6826b177a 0x10840cb88ad0d4a))) (q (q (w 0x265c1b189e10efa 0x22ac1ee83210f0e 0x19444a80110182 0x46091881f1136) (w 0x16343f68d3109e9 0x13ac5da8a130bca 0x1aac3008cab18ca 0x1b4c7008011112e)) (q (w 0x225c35586c88247 0x3b6c54f41978022 0x65c63286cd1d3e 0x19444a8123115a) (w 0x225c57a88750d56 0x1d740f841238022 0x14644518b610246 0x48c0f8801b1126)))))) (q (q (q (w 0x65e1f383648247 0x17b20cfc3e506d1 0x19fc57041a58bde 0x59c0e9c961138e) (w 0x23c142885682cf 0x22b414883fd0072 0x48c45583db07d2 0x3752103c065112a)) (q (w 0x29745b88775083a 0xb3452588930756 0x27c0e188570dee 0x10942138b4f0382) (w 0x229c44d8519040e 0x207c032889502ce 0x81e45181231156 0x1dc44c38a4b1125))) (q (w 0x152c4568ba3102a 0x215c2c480030522 0x109c5a781c102e6 0x48c45585430732) (w 0xb9c065112a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10182728842672787832839),(1,122059750637664),(2,1153027620096893088),(3,348487031065834414156223734792736463962264),(5,128657491853445),(6,11363649242107861999621),(7,107598382910852910686158853),(8,94562362548268),(9,128657491853459),(10,128657491853475),(11,102816485318789),(13,17249050677),(16,169329421623301),(17,129659803073003585993244677),(18,9076640358562769715344),(19,119697676230352541602906178),(21,96768634437765),(22,846776789799190556),(23,3984960646211910934573),(26,108312969625746),(27,7231902881003271716997),(28,77078318979195458072092697),(31,1612345848116297735),(32,31434506572966152534138886),(33,9445602264933595455648),(34,1144050109400924263),(35,57178296066068),(36,810737553594581141),(37,178125984538628),(38,7305739399642790035589),(39,9445602263284059578521),(42,9371513511723756068893),(43,1143998426448142390),(45,85772108308508),(48,8080520683831013122196),(49,52174774864004437486456014873999548422),(50,12282331180),(51,4686036004052832501796),(54,140753461944496),(59,13909408013969573388314),(61,106113677893728),(62,13289160800),(63,1107991623487627427),(64,1153043563350728800),(65,1823983139865886726),(66,828762948562387046),(69,17047134334),(70,1144045712696524903),(71,14362927207),(73,1396185707433091110),(74,106115020202132),(75,11678236816),(81,762591013468304966751510274052),(85,828757450333388958),(87,117657945514008),(89,77380661420849021664624742),(90,9408947469215694545068),(95,945837292521300004),(96,794795286588340077791671582726),(98,76473782318449445920235701),(100,105564190449728),(109,15369789542),(110,15772442726),(111,828761848245592211),(113,139654956556414),(116,1139516820879220884),(119,702631366697082908),(122,119989614136321549866778630),(128,7084391995850875764800),(129,9408974484765070073881),(132,10256777031044749778962),(133,10256777044239291965458),(134,7707625165833253955718643559145478),(135,12282175574),(139,175929310060591),(140,9408668240540568117395),(141,6346409627518847975468),(144,828746454143213664),(145,139099764170796),(146,963870386419859607),(147,828762397263167624),(149,9445764393419863875757),(150,1648386740300103743),(154,57178967228448),(155,1139548158437064877),(159,12953510041),(161,12282175585),(165,7933045807682614894694),(166,114359947493471),(170,6936818046012461686943),(173,1153027620231094445),(176,7646782877296332602530418688983046),(177,106115422937190),(178,1396146123604926483),(179,15369338924),(180,1022612829726130752307369304119),(181,130857722839136),(183,13909417024467765731357),(184,309517956813362631720034557958),(185,96720411668002193696718877),(187,77380661420831976348565648),(193,1148553157863170223),(194,58035228482000185680167064),(196,107603843827182407573610532),(203,11437274089915626545174),(205,140748226560095),(206,100617394790452),(207,11437481260996379426863),(209,14094726672420039966751),(210,1860047676180676658),(215,71333670860272776936456353),(217,9224371956382669463703),(218,140202162569312),(223,631414406808953235628243525785),(233,1876121),(235,237698391407338813264566026246),(238,88521357631584),(240,88521357598816),(241,106113677910112),(244,88521223381088),(246,88521223315552),(247,141304358510688),(248,17249050720),(249,1153035864084979808),(250,106113677860960),(251,106113677795424),(253,5940563246247708852321),(254,7084274890716363227233),(255,72240106943545118716657767),(258,7646770497895939762241768792465414),(259,792357190902350423524351770653),(260,107605761608481291773444102),(261,12953370777),(262,17248559200),(263,138552827412577),(264,14899478624),(265,801725406336172179),(266,15369183335),(276,1204380453838667315629469122786234045867098118),(277,170159296342070068353503555246717845684228),(280,12953509990),(281,8707705475438841536675),(283,125908444160096),(288,139650124464253),(289,1108009768114151602),(291,1062975421308838021),(292,684616969194315800),(297,1324087980348203042),(298,1324114368627269666),(301,11208515686),(303,11745419366),(304,12282290278),(305,7010591510958125113494),(306,118209782243430),(307,5608481266640972120088),(308,819750800901554279),(309,1153061709118423142),(310,11437373174605591011353),(311,14161584230),(312,572025879065829421),(313,113945944534679554886213691),(319,140748025634912),(321,1108003716101988454),(322,13288808544),(323,2941032),(328,17249067104),(330,9334881263687651721244),(333,1783494180170465346),(334,59380540940324),(336,933445177627932783490850267142),(337,4612154428526722211846),(338,76773873820419668957143137),(342,129757741424742),(344,140753461706897),(345,140748025700448),(346,486445391383273517),(347,139101174456473),(349,124259243704422),(352,2072827),(354,14027432032),(360,1148532266000760928),(366,1153061702943776870),(367,9408978994413086113975),(370,140202699579488),(373,1053967672365301863),(379,6789226074075802402952),(380,106114751766686),(384,4686036000204541804589),(385,1807988108997865750534),(386,101166680932505),(388,140202699612256),(390,75566571431390861570900125),(394,1053967672365326439),(401,16980418613),(402,77378373745326616365867168),(409,108308808376356),(417,135805726679142),(418,10872832132),(420,6641512495602214141981),(421,106114751668377),(422,17114718310),(424,81370773495844),(427,2398355982999265476630),(432,122610244640864),(435,767578441438630622434626519062),(437,1108016365385072742),(438,12282405017),(439,855785096552431766),(443,140202699120736),(445,11419197076555677695628259049006548057626903625732),(447,128658230231245),(456,933444572279714369177049800732),(459,122609976205408),(460,1712224),(461,633901471222468083241954181292),(463,855787295844155546),(466,4686036000205548462125),(486,140754468380845),(489,886453928013460644046087569442),(495,435612606904196111780845518657596449406980),(496,14161297540),(503,14026940512),(505,562209614730481798608949528846823449624582),(506,113945944534679554886213694),(510,1153061709118160998),(512,1108016365384810598),(524,1153060604975751294),(526,2535571101912835170095422731689990),(527,12349513881),(534,101165808459929),(536,122610245099616),(550,108312768168068),(551,109412279795844),(552,15369429145),(553,124805442584708),(555,12913153249393756520478),(557,15839567974),(560,6973684497164993396764),(561,1441187618577834029),(565,21878194247),(566,14430036070),(567,130855172620390),(570,140751448309856),(571,140752388227168),(573,9224444023324234039398),(574,12953297049),(575,1148522371134308448),(576,933444572279579254039859404806),(578,17180655649),(581,1783450743219552262),(582,1783483732595408962),(584,32947139744651717296799788),(585,125359560679527),(586,112712089878677),(588,140752387833952),(589,1153043564357484640),(590,16577388646),(591,120407396073604),(592,129203489095812),(594,15705260236),(595,12953296992),(597,255046175978788067306157318150),(599,7708018837113382139980744094883860),(601,1004422578033639521),(602,16577650790),(603,1139540463868788838),(604,129207985610916),(605,1144036915529629793),(607,11806353092076055748637),(608,1751925545827958790),(609,1765436344710070278),(610,1157564759123951713),(611,1841997538375368710),(612,1711436585059000412),(613,102816485318804),(614,5010225646143304472153520015196312),(616,477902286040499527512594104472),(618,140202632290479),(619,17114783846),(620,17248559129),(621,869299743993569428),(622,19949268479188367631859716),(624,15235047526),(625,32039744327097051387052036),(626,9224480048271284650086),(627,1837518131762454546),(632,1153035866769399904),(633,169340159041586),(642,63140865323836139518937934852383817734),(646,14429241440),(647,1153035865628729446),(649,936854836170506336),(650,131406874861670),(651,4612172464368526991396),(655,16040943718),(662,16040452198),(664,1837526928123854914),(666,17181941948),(675,32040076413534073833144348),(678,945854888264532119),(679,139096744517719),(680,1482905),(682,837725059920863261),(683,12913288357382577635358),(684,1648378493627318318),(685,16980598932),(686,1053962172860792965),(687,14429741158),(688,140753327489120),(689,140752387711072),(690,17181687904),(692,563006585048571949),(694,1769972933713297474),(695,869298094323474565),(696,7748821341412801909143127047127085),(697,1144036915530088606),(698,14899929190),(701,77380661420849018107584608),(703,140754468683986),(704,140752388202592),(705,262470491963644309505084358662),(706,14610393299268996825094),(707,131404995551334),(708,17181180000),(711,118211594076262),(712,125909249769636),(713,427414925790639929054189556803002207272983),(714,63140865341164277717481730080164151302),(715,15369273446),(717,13504457883112832843841),(719,53171270007002193249724695823788670982),(721,2804215866271046090756),(723,105563317608512),(728,1212485),(731,15705088148),(735,1917076),(736,138552827412505),(738,1153061154395922535),(740,119697676230361338300080194),(744,842267698854789164),(745,140202900578406),(746,119697676230361337964535874),(747,130854165962854),(748,1148547660305006694),(749,129757741686886),(750,9372053994813982031969),(751,140204712665190),(752,130856313471078),(753,9113493306615820222627),(757,8818408463377464803430),(762,1067478471247413351),(763,1153061709117907046),(765,131403183644834),(766,63140905975318706502330627941512380422),(767,7121298997547969658976),(776,247607956756579826726766428164),(777,1878069770264682516),(781,6287982781597708536715911585259570),(788,140202632470678),(790,115461123573245365132935262),(793,1396198901304172582),(794,1648386740300103726),(795,3837386693622100238342),(796,17046683700),(799,139103590449254),(800,140204712640614),(802,1153061708111528038),(803,463926291318947872),(804,129755325530208),(805,129757741351014),(806,106113409425556),(808,115461271691421),(809,135255702298726),(822,6490608777303409496357242902085638),(823,1945622115810689074),(824,4237577169921632248848063414657918930960883718),(835,15772344422),(838,116010624786476),(839,130857052069990),(841,9445881521095035961446),(861,1711436585126076507),(864,140753327489169),(867,103366375415981),(879,11437409201753074081823),(885,1153061708313116862),(886,8412399873894994190360),(889,828762948898152584),(891,1807988108997664309254),(893,14610114065644726198278),(894,2576128490155725788161253572739078),(896,940872817863780186873699606556),(897,262470491963567748312358699024),(898,262470491963644302907209203716),(899,9076766462650938220691),(900,1711436585125912605),(901,14499438098204019703812),(902,15053106174029839482925),(903,14647012050793696116740),(904,14794586003383372529668),(905,1157550457016320096),(906,7646777936115420112298391967670300),(907,15089733908562725355524),(909,2398342471100536193044),(910,3449141),(911,2924648),(912,7708108024709140407901392850051078),(913,123324343008709994086834221),(914,3547417),(915,140200686117041),(916,115460754669907780031168614),(917,29017724957496356041375762),(918,6247291675881490959712726928269318),(919,1878068121400131634),(920,1715938534814793778),(921,140754602909792),(922,163418362088262686699541282820),(923,3252501),(926,37782695296021511952326662),(927,57178161823764),(928,10293688548984243838994),(929,102815948365926),(930,3350811),(931,3416349),(932,163421989087109479419942584324),(933,3547421),(934,3911115109378961195012),(935,125906363785364),(936,123615100264523036400721926),(938,3252519),(939,309517049934652090945563541508),(940,1139516820744863892),(941,520003631430057976609522833652068470923270),(943,9224480046622352777363),(944,1876187),(946,3350833),(948,2398315446753187594260),(949,169882935853115),(952,3547445),(953,25234210844),(955,3449143),(957,3547447),(958,3383611),(959,106115490046048),(961,3547451),(962,886461786252653574370724683823),(966,115460801331252),(967,57178967113760),(968,33551713334925124348428332),(970,3252549),(971,129755325530137),(972,3252551),(974,107605761626497342771732516),(975,106114684600473),(976,68629448161616872110954949991909859334),(977,141304223744096),(978,38388006895661207953637405),(979,3514711),(980,37782916814578032423903268),(981,129205167038566),(982,118210453495910),(983,815242252465094680),(984,1148555356684468320),(986,1107989974287311011),(989,774708206148550700),(990,2875675),(991,3121505),(992,3514721),(993,1144003375592931454),(996,3416421),(997,3449189),(998,96768164659345),(999,139100771688501),(1000,3383655),(1001,12819243169),(1004,1026909785281298532),(1005,702597279219187740),(1007,14056905430107817787460),(1008,1860053722890649650),(1009,729668911339962396),(1010,824242854515744870),(1011,963859390498111574),(1012,810737003167514676),(1015,3449209),(1016,864780198695960640),(1017,9076784490794282647705),(1020,819744202422255670),(1021,729666712316706840),(1023,4612172457769041264672),(1024,1134996176338190460),(1026,572014331643256864),(1029,16980361312),(1030,9445881521097653338208),(1032,4612149944718035689517),(1033,1153060609606189100),(1036,118210654576742),(1038,563006585048506404),(1042,571992890495377433),(1044,828762947354427494),(1046,565269),(1048,1153061704151736422),(1050,1153060605781303479),(1051,140754468577468),(1052,4686036001307274682413),(1053,1153041915560198240),(1055,828762948764041318),(1056,106114550341728),(1057,9334881263144808914968),(1059,828762947018973320),(1060,7121298997547969486944),(1061,14161297556),(1063,9445872482010748420140),(1065,17114095718),(1073,108312365498509),(1074,9445804952206936744094),(1075,68726725345372),(1079,9335160502266637869158),(1088,99517748945042),(1089,9445701354021337686112),(1090,1053962173263609884),(1092,130300651741288),(1094,792728653112868966),(1102,102816350896260),(1103,1807979099049630498822),(1104,1387164214124453908),(1106,75564985015906321535680656),(1108,139103590260838),(1115,986391133604241540),(1116,517282369375199250033286291367509145001990),(1117,824258248618221716),(1119,783714856452989024),(1121,855785096552530022),(1127,1396149973036736534),(1128,31434506572964503266697222),(1129,968378386040152217),(1131,9334867734753001865240),(1133,855784546662498406),(1139,1711436584656273453),(1140,1441187618846335024),(1142,101716972797976),(1144,824258249557721190),(1148,292768064330965017),(1149,38085258972476226149040174),(1150,139104060137645),(1152,101166814920806),(1154,135255903461478),(1157,15235039383),(1158,15235194982),(1159,1441205211434975261),(1161,13154451552),(1162,7932969247590541836432),(1163,824255499100815462),(1165,8449590678241492107427),(1166,9334894773387693293592),(1167,1148521271623344298),(1169,9335178521063261053091),(1171,14647012061241271173124),(1172,14161469621),(1173,869299194304921753),(1174,140753462198368),(1175,113945944534679554886213687),(1176,8080520683829603762323),(1177,1441221704109482016),(1178,9408947465916689784934),(1179,14610114067294798987270),(1180,7084401006900703100973),(1181,140202900504678),(1182,95668317397088),(1183,1876195),(1184,8080516175283247882388),(1186,140202900643942),(1190,855785096552513638),(1191,69827377856616),(1192,1053964922781212768),(1193,100617461989524),(1196,9445881518896750977126),(1197,1387138925356883993),(1199,212945636025510547506212257796),(1200,1876178),(1201,14362542177),(1202,9297888680411887976572),(1203,12953460894),(1204,1715926986922541101),(1205,15369781381),(1206,102815948365981),(1207,100616052613268),(1208,140753462198445),(1209,3416373),(1210,57178296066084),(1211,1697925787183579228),(1213,68727664902248),(1214,106115691405456),(1215,208915598770235),(1218,3547457),(1219,169328482099220),(1220,3481957),(1221,106115020120166),(1225,122607426191521),(1226,1153051259328299153),(1227,3383607),(1230,1387164214527172653),(1231,3416445),(1232,4612122903329330618397),(1234,169328750534676),(1235,11879686302),(1238,117659287257113),(1239,1148539965200285846),(1240,3375208),(1242,9076653868811560362128),(1243,96768030212135),(1245,1387164214124494893),(1247,463926290513502228),(1249,1153027620230914201),(1250,140200686117008),(1251,1253523),(1256,135254830145734),(1257,9445764393419662459025),(1258,864790644525899840),(1260,135254830145686),(1261,140200551866512),(1262,140200551833744),(1264,3383679),(1265,103366442524819),(1266,135254360244374),(1267,15200689142615601750066),(1268,1445689568937787414),(1269,138004078747796),(1270,14094073925),(1273,1720444882952609847),(1274,106115691372688),(1275,140753461969089),(1276,828761847507370120),(1277,4612140932570844381229),(1278,140753462198465),(1280,8412440461270913384512),(1281,1157564200911634496),(1283,1144003374653358099),(1284,101166882168869),(1286,15839568068),(1287,56631627382820),(1288,89070240858244),(1289,25233776741),(1290,869297544769216676),(1291,101715093749812),(1293,120409074065540),(1296,11878793260),(1297,1153060609606557877),(1298,869294245496012936),(1299,95118897217672),(1300,869298094323474579),(1302,9334921797192333541524),(1305,14698446996),(1306,140754468430005),(1307,7221003337553885376090680167538786),(1308,1450142),(1309,1794196),(1310,108314177724548),(1311,103366442524835),(1312,68915560930597689567019140),(1317,12148015257),(1318,1396185707433091094),(1326,1396149973036736550),(1328,116010624786578),(1329,1387138925356941332),(1331,837769594772398143),(1333,6899897525270080618520),(1334,1720453),(1335,14020912673430744506413),(1337,208915598639163),(1339,1711437685778587693),(1340,13135027595783556603940),(1341,117659958427673),(1342,140754603188460),(1343,208915598762085),(1344,9334876759545113575452),(1346,1396207697866973237),(1347,14093884496543895527471),(1348,12148121753),(1350,846776247359135892),(1352,114361021358189),(1355,7932928709694793654420),(1356,16980123821),(1358,106114550341785),(1362,115463853326514027334344751),(1363,89070375157892),(1364,116010826244244),(1366,101166882250888),(1369,1603406818917769252),(1370,1153060609606557853),(1371,14094344354),(1372,16980598910),(1373,101166748041374),(1374,1859732),(1377,101166009794696),(1380,1761428),(1381,14429692057),(1383,140204713132220),(1384,100617461989534),(1387,77380661420849018376011920),(1388,1153060608667033787),(1389,103366375415956),(1390,91819825299558),(1393,106114684584089),(1394,1139516818797723672),(1395,15839568098),(1396,860288695710113928),(1398,208915598639155),(1399,1603340847884836900),(1401,140754602819759),(1403,1720444882952634419),(1404,11585127269531094761514),(1405,95668317429913),(1406,65893984296366659362726035),(1408,208915733127276),(1409,15705260229),(1410,10293580449398241935364),(1412,169328750534692),(1413,66195625441940910717960316),(1414,1153027620230865041),(1416,75564800543947689752166547),(1417,13288808581),(1418,15772459204),(1419,14094114949),(1421,1876183),(1424,3137845),(1426,1135008823070654518),(1428,15369633990),(1429,1794244),(1430,15369560167),(1432,1126024166086426726),(1433,1441221704109449264),(1434,114861087508177387602157604),(1435,208915598630941),(1436,170427993702407),(1439,65893320078453872773988488),(1440,128655344099495),(1441,2056397),(1443,13208765064918086770786),(1444,139104060309697),(1445,75565907353110007013286051),(1447,1441187619047448601),(1449,8377244297794979301006968348926005),(1450,100616321048678),(1451,279253417023684628),(1453,117658213384217),(1454,14094147737),(1455,855784546460967014),(1456,14429888665),(1457,2056340),(1458,1612349146651205702),(1460,828750302635278481),(1463,9408902433218614861925),(1464,169328482099236),(1465,75564985015906321535549584),(1466,9224425999028509573298),(1468,13154803860),(1469,882806694182420628),(1472,1387141124380139545),(1474,1396146124611698710),(1475,842272647731773588),(1476,1153051812507025584),(1477,2398355982999265525792),(1479,869298094323564692),(1480,1711437685778554909),(1482,74356870952116174965637269),(1484,139104999809217),(1485,100617461858437),(1488,1711493214270103659),(1489,1720444885033271358),(1491,12349390993),(1493,117660630319168),(1494,6936818041613744103564),(1495,1144045712361414830),(1496,1108003719927218271),(1497,139101174407331),(1500,463926290513502244),(1503,828750302635262097),(1505,842273747243393177),(1506,842273746370896019),(1507,7121294495598011400220),(1510,9076798001593969991833),(1512,9445602263833278415001),(1516,1153052360249286801),(1518,1253509),(1521,208915733127260),(1522,15369535661),(1523,619044377214654560521313239220),(1525,93698540214661191054016534),(1527,1153052360450637933),(1530,7121298999747462693024),(1531,1153061708850094270),(1532,8670825501939333521581),(1533,101165808427156),(1535,4259869779082362584854504896625700583462051846),(1542,9224227824150619988131),(1554,169337945022517),(1557,1720444884026351671),(1559,140754468438142),(1561,119997251088368066158075910),(1564,752189108969980052),(1565,93697912953314442981335090),(1571,109413689352324),(1573,729667262206853257),(1574,1139548708125474840),(1575,140754468847821),(1576,1053962173263740972),(1577,1053962173263904832),(1580,6973553838894898053144),(1582,1819515279467397166),(1583,1053962173263806516),(1584,1153060605445701684),(1585,139104127500388),(1586,139104127500332),(1587,1126020317460291743),(1588,14429905049),(1589,17114833125),(1591,963857191877664917),(1593,4685765761137155244052),(1594,169878909075504),(1595,1153060609606459549),(1598,14093884496543291547707),(1599,6936804533563640979589),(1600,6678464537692285845532),(1601,227057338966066),(1605,14462679751585358856222),(1606,139103590375597),(1607,141304223744064),(1611,1139514621720625180),(1612,896315288739037236),(1614,1139514621720789020),(1615,1860088912900251715),(1616,869298635421351964),(1617,1441205211435089949),(1620,1139541008322428956),(1621,139104126533676),(1623,1139541012483932224),(1624,140754468946149),(1625,1441205211435089945),(1627,130306759041148),(1631,1396149973305188374),(1633,1612349146718330947),(1638,42207978898540510261179624618328359075),(1641,96725650673923516201844767),(1642,1720506457818873950),(1645,1058448727910678691),(1648,125907840114852),(1649,1144029764945854590),(1650,14093884496544365551703),(1651,1720513054888542270),(1656,842272647731773593),(1659,8412530533263460368412),(1660,8043622684385975894163),(1662,140204712665245),(1663,1135006622973837436),(1664,100066363891861),(1667,11437553318590417379350),(1670,129756131000460),(1671,6789226072975619637384),(1673,1441205211435032607),(1675,140754468774014),(1676,1466516),(1678,15237762763203378167878),(1679,9076761955202818662552),(1680,140754468692156),(1681,842272647731773587),(1683,1153060605445750842),(1684,106389051217826614904102941),(1685,170428463505415),(1686,1761476),(1687,869295345544568996),(1688,15385471825980966084706),(1689,882806694182420633),(1690,4686036004053637849120),(1691,125358687682585),(1695,3210012722242485723161),(1697,1387164214258737197),(1698,983017482207241834319828893702),(1699,169338883973170),(1700,114861087508177387602346029),(1704,208915598680155),(1708,15385071003414905503812),(1710,101166882259097),(1712,15705260242),(1715,208915598762029),(1720,106115020144804),(1721,76473302712111278415315100),(1722,91882088771732427979923472),(1727,6789226073525174083732),(1728,13960265881),(1731,3539048),(1732,13208337187768711389231),(1737,828749752879448200),(1738,7084364974254185283648),(1739,7010591510956984156304),(1740,17181941989),(1741,1135037413527871660),(1743,824246703410585736),(1747,1148520721598955670),(1748,986391685037916307),(1750,1711436584052170797),(1751,982944340424173133789904551940),(1755,1153035867575066800),(1758,13154574483),(1761,1148519072331612335),(1762,10872881300),(1766,767606847874486693312988381202),(1767,9076626847213796245663),(1773,77378373745326615895941265),(1774,1107988325019869359),(1780,1144042962843959422),(1781,64684320570944889342279825),(1782,828762948562616483),(1785,15369650324),(1790,76773689407023226968768638),(1791,1603340847951945795),(1792,140754468831358),(1799,1711436584656314445),(1800,9371972910221762240575),(1802,139104999710908),(1803,9445881518898898723006),(1804,6936818041063988297868),(1806,4686035998006323896349),(1810,117660629598233),(1814,1053967671761666148),(1817,869299194305118368),(1818,1053962173263577112),(1827,9298028311789867204636),(1828,864780199165861952),(1829,101166211170457),(1831,14429888669),(1833,4685765761137155219481),(1836,1153060604438880382),(1837,1026922973514604573),(1839,108862725226629),(1841,1720444882952659003),(1845,1139541008321970204),(1847,169328347652115),(1854,6789181033131055235208),(1857,1139548708125507612),(1859,95118293106821),(1863,7932928714643803938964),(1864,13758603417),(1866,1720506457818644542),(1869,1622161),(1870,968374536876777616),(1872,125358687682657),(1873,140754468315293),(1875,117660629868608),(1876,117659824562228),(1877,15385134050510616879154),(1882,1860125193092489266),(1893,56826302738944000586186780),(1894,6936804533561963200556),(1896,815240603197677592),(1897,15906521293),(1898,9445872514446342160408),(1899,1153060605445472280),(1902,16980599013),(1910,76169263440255200909238396),(1912,1761349),(1914,846771848440160389),(1915,17114833132),(1920,139104060137653),(1925,11437373172956323569689),(1929,539803519245128170964003504172),(1933,519972560624343503476501620839113801875486),(1934,15938923725173092753470),(1937,846776247694680212),(1940,846776247694762132),(1944,140204712501405),(1945,9335119983066211385372),(1947,846777897163456645),(1950,102266795630643),(1953,563000534916046868),(1956,58493130969887786238063657035741003806),(1958,9445602264933595545775),(1959,1153060609606508717),(1962,7932928713542614540424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2391772 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca40fc89c71101 0x4342c188930132 0x1a543f6899f1742 0x162423b85e50362) (w 0xf94456829107fa 0x5cc1ed83e907ce 0x150c2a2853d0732 0x4444b8421040e)) (q (w 0x229c09188ab1136 0x207c032889502ce 0x1ec4456420790ea 0x19444a83db07d2) (w 0x2bcc49e85888513 0xa169c3990522 0x3c742a582ff127a 0xe6416988ad1746))) (q (q (w 0x215c14481231156 0x1a5428c851b0bca 0x1e2c4c289e10fde 0x59c45382070f0e) (w 0x1ad46b042079146 0x225c103867b0d66 0xb9423b42078022 0x5cc5f142898522)) (q (w 0x267c14488ad07d2 0x1a543fb87ed130a 0x21d41cc850d0bca 0x59c45381231156) (w 0x5ce1038065112a 0xd3458989050f75 0x1a242f2846d0506 0x27e40d681fc85ab)))) (q (q (q (w 0x224c02f8a4b0716 0x267c37b810d0132 0x1e3c3f683e707ca 0x22b416a8695026a) (w 0x73c28e88571c3a 0x226c43a842102e6 0x59c45381231156 0x81c40f8065112a)) (q (w 0x81e1cc828882e7 0x5cc00885d1112d 0x174416a804085c7 0x147428c88571146) (w 0x19444a889b103e 0x59c4538011112e 0x1b84001436982e6 0xda40f683ef08ea))) (q (q (w 0x4444b83db13b6 0xa44159436982e6 0x81c451851b10ae 0x2bec0df42b382e6) (w 0x93413c82ff1472 0x265c02f873502ca 0x1fac00e8219043e 0xb5434a804712ea)) (q (w 0x19444a889b103e 0xda40b68167114e 0x147442b85191146 0x225c0b982b30ba2) (w 0x12d45a940118022 0x140c451417389d2 0x27840b988cf1746 0x1044f385e5132e))))) (q (q (q (q (w 0xfa434c82e30632 0x59c4538011115a 0x226c40f81231156 0x1622008c065112a) (w 0x834091c3990a26 0x4444c85e502e7 0x1694271872e837f 0x1dc419f8227043e)) (q (w 0x1fdc3f686030c12 0x14640df8695129e 0x19444a8319103e 0x3aac24641bf8d32) (w 0xcfc5f187a10b4a 0x180c3048771133e 0x1a544a787f70fda 0x1ca2159c9e70d32))) (q (q (w 0x17942c7855f1216 0x6fc45184e90566 0x226c40f89e713c2 0x1a6403288950632) (w 0x8643008066837f 0x19e06d859715ce 0x2c5430f876118a1 0x1e5c0df88a708ba)) (q (w 0x19c10a8a2110ae 0x225418c80111132 0x19e0df88a700ca 0x204a0dfc4a318c9) (w 0x261c067855b0dfe 0x19444a80111132 0x1fdc3b880671156 0x12d42ee42d58d2a)))) (q (q (q (w 0x229c37f8d9885c7 0xda600888990bca 0x163a1d5c6ff0245 0x157c51d8a6d0236) (w 0x146445184e905c6 0x4444c83690756 0x19c45582d50da6 0x19141a6839a80cf)) (q (w 0x1a544e285e516de 0x1be44c487ed0312 0xcfc510876d12e6 0xc6400888990432) (w 0x229c35b8065112a 0x146c10388a28237 0x288457188570a3a 0x59c08d80111132))) (q (q (w 0xd9a08dc067115a 0x364c0a2896701fe 0xcfc10c838d00be 0x3544cb877110ae) (w 0x11c3f587f7019e 0x19444a83190d2a 0x46c4558cfd10ea 0x4444c8067115a)) (q (w 0x1942f285de80cb 0x22b40088899114e 0x19608d88ab00ce 0x4444c86f51b31) (w 0x22b408d88ab00ca 0x288432d406580ce 0x14cc0db84b280cf 0x117c07d84f88237)))))) (q (q (q (q (q (w 0x6de37f853482cf 0x224c28e8b6110ad 0xb5603285191146 0x18f445588890cbd) (w 0x11642188c510afe 0x162469684771082 0x259c58d88a70bca 0x14341448883115a)) (q (w 0x4444c820d09d2 0xa264d682d50732 0xe2407981f517f5 0xb54144885705c7) (w 0x19444980111132 0x203404089c48023 0x97c3cf406585ca 0xb563008a788513))) (q (q (w 0x16d20b4c6a302d1 0x2b2475343678446 0xe6e35484a486d3 0x14740f843ab8d4e) (w 0x6c45980f310be 0x137c1b481f089bf 0x137e0ee88be86d3 0x1904059842f0bb1)) (q (w 0x10be37884d70d4a 0xd3405989670cb5 0x94a059c5f709ae 0xa5446e425385ae) (w 0x21543788418852b 0xb5e438887310b2 0x71e0e381d50985 0x216c14a838b115d)))) (q (q (q (w 0x1814306856c852b 0xeae1d586c88833 0x138e462891d1161 0x14a61d683c711e5) (w 0x20d22c1c0d51141 0x2e0472d458b8dfe 0x10f439384428b2f 0x320479b87e28b6b)) (q (w 0x267400845c393c6 0x174664e83c710ee 0x170a2ecc3c70021 0xb8420045c3947e) (w 0x5ea14bc5fb052e 0x101c7a642e18af2 0x15e61c685b5153a 0x16d62a181cf0ffd))) (q (q (w 0x422eec5431a51 0xc2c00843ad875a 0x15b464586d48617 0x267c32e8b370c62) (w 0x1fb417783ed13c2 0x180430186090fd6 0x25ec34a878f026a 0x7241cc850d0bca)) (q (w 0x146c45e851d116a 0x14322efc8c50d32 0xfbc00145ed84e2 0x276c37745ef83da) (w 0xa4437545f18d62 0x22c415188af13ba 0x172c31885ef0be2 0x163434a87eb0fa2))))) (q (q (q (q (w 0x208c58d88c10bca 0xb944e88469118a 0x15344d745cb8d12 0x32642e584e905ca) (w 0x4a434482e513a2 0x172e28d88bd0a3a 0x22f458d85df1181 0x177e2e588c70a36)) (q (w 0x33522f7c5e50a19 0xc1c2a3865d0a46 0x180c30486bf0732 0x17b4008894f0c02) (w 0x1fac4f08699116a 0x17bc34a87ed133e 0x22f42ef8b1b1182 0x172c463851d0a36))) (q (q (w 0x3bc42d645cb918a 0x180432445df8c02 0xe644418967129e 0x22f428e85ef041a) (w 0x23142e588b30a36 0x146c45e84e90f1a 0x1abc5a18c5e8bdb 0x231c0f780650d5a)) (q (w 0x14742e588b30bda 0x11da032c51b117a 0xb9437889d108e2 0x15fa2f6cd2d0d12) (w 0x15fe27483991076 0x147428d88bd00ca 0x19628e806503e2 0x17be19083f115f1)))) (q (q (q (w 0x36b22f8c6bf1189 0x118c302c6710a7e 0x179410a88c08d6b 0x1c6649e849a8deb) (w 0x1fa2393c6f50969 0xa0c64c855f1626 0x1a5403288590e4e 0x216434a86f5117a)) (q (w 0x1f4c33146f580ca 0xe6417286e90936 0x1a7434486710522 0x231c300860f0d2e) (w 0x208c5f186c30be2 0x17c623186b7116a 0x2302331c29108ed 0x198a393c60b1636))) (q (q (w 0x81c46346638732 0x1fb44cf87271602 0x267c23185f11172 0x1bd43fb87ed130a) (w 0x22cc45a8823117a 0x10a41f385048be3 0x23c23c4505884e 0x230422d845d0732)) (q (w 0x231a22dc6010c16 0x216422d8b0105a6 0x17c428c84ff00ca 0x2e8c0e0814c8deb) (w 0xb4c46383e91a6a 0x116c03288590732 0x14643fe89e109fe 0x5362f888b30dea))))))) (q (q (q (q (q (q (w 0x2cdc38687090a61 0xbcc6b3866d098e 0x7bc22042d3884a 0x9a222dc38d03ea) (w 0x8f400845f1955a 0x19b62708452847b 0x113a37ac76b1611 0x1c2600a800b0026)) (q (w 0x164a11ac2350021 0x29cc4bf8a4d0a7e 0x265c18c869907e2 0x1c7440187670efa) (w 0x1c3618c87a48b27 0x164a278c39909e1 0xfc436e45938a72 0x3943ec46dd8a96))) (q (q (w 0x674457472781ee 0x1dae0f886c88ebb 0x4238cc3990e31 0x286c342478d93a6) (w 0x188631080108f2f 0x1f23b5c6010ed5 0x253a03ec08f12c6 0x21523cfc2490bca)) (q (w 0x107442e82c70772 0xacc507831b0432 0x18042f2881710c2 0x3b423ddc60b0022) (w 0xdf44a9827704b2 0x194442a47ff8472 0x182c0088a0f083a 0x1794159831b10ba)))) (q (q (q (w 0x107640b88610492 0x1dc420e80210b45 0xacc3fb831f063a 0x13a43ff88590d2a) (w 0x9242f2881710c2 0x182c00883070c12 0xc3442e46518f3e 0x1d433d831b0432)) (q (w 0x1eec20e82b3141e 0x117c22c87ff10b2 0x23c03e8e9b08aa 0x179440b88610ca2) (w 0x4418386010492 0x3ca203ac79f0c16 0x216419482331da2 0xa8c150885d18b2))) (q (q (w 0xc1c03a885b0d2a 0x1e7c300860b0022 0x92440b88610bca 0x1f6696807c80eb) (w 0x1d4436824908ba 0xf34008407590e2 0x16240e08134861b 0x217443683e30bca)) (q (w 0x9240f88a351b32 0x201442e43cd80ea 0x1f242d686011e02 0x16342f286950fda) (w 0x117442a886d039e 0xf344b18d2d1c9e 0x1f21e6c0750492 0x1f612483cd08aa))))) (q (q (q (q (w 0xf442f286370021 0x13dc366886d0092 0x6c12488170646 0x13a403a807d10b2) (w 0x2d0c62643cd92c6 0x18944df8010883b 0xc8c36480cf10da 0x92420e83cd1b8a)) (q (w 0x1d403e88590036 0x18de3b582b4879b 0x217435587cf0022 0x1a543fb89851266) (w 0x21b42c485e50382 0x216400d83cd0646 0x1d6124807500fa 0x197203ec16f02c1))) (q (q (w 0xfd20b0c31307de 0x278434c8a8707d6 0x188c252416f8fd6 0xb9413542498c2a) (w 0x2f64008426b8522 0xfd61118208879b 0x1f243fb87710bca 0x1c82328ca130fda)) (q (w 0x1e043be87770ffa 0xb2e16586f68e43 0x27c390839319a6 0x1a7c060842711d2) (w 0x1cca060c32107ba 0x18543118e350de2 0xedc25f885c8e43 0x1dc46a1885905ae)))) (q (q (q (w 0x189400886b7130a 0x21cc390861d10da 0x52c51d42d780ea 0xb5c3fb8a1312c6) (w 0x38d4436872109d6 0xd7c311861d0c2a 0x29f216bc07510e6 0xb5c42f461d83e2)) (q (w 0x1bac34589c510b6 0x7c41f7864f0dca 0x185471a83090d4a 0x7c423b42d78c46) (w 0x185471a830905ae 0x7c4366861d0c46 0xf0c76a42d78d4a 0x7c476b461d9446))) (q (q (w 0x126c36e885a8e43 0x18c457785130462 0xe6432486610c02 0x1d442f83110d46) (w 0x1d9c3b689e11312 0x1c841d8885d133a 0x446cc886d0446 0x217c30e88591532)) (q (w 0x7c416b887300ea 0x144e1cc851285af 0x265236ec9f50875 0x1c1c71a87af0c46) (w 0x6ec31d80970ace 0xc9c6e183730dd2 0x90a390c6a50dce 0x12cc1ac874f062a)))))) (q (q (q (q (q (w 0x6ec31d872118de 0x1a9416b86e70dd2 0xc5619388c306e6 0x2b6a390c41715a1) (w 0x1cce1be83cf1086 0xdf456d8a3f1da1 0x1bc439083148ed7 0x21cc3b5835306fa)) (q (w 0x191c418472180ea 0x1bc451c831507b6 0x1ebc4368119012e 0x73c39083590e9e) (w 0xdf46e1873310aa 0xc9c03a887305ae 0x1d463588728233 0x17dc16e89dc862b))) (q (q (w 0xc5443685e50c82 0x1d443986a50de2 0x443128ef685bb 0x34c4c2877107be) (w 0x1a5439f87f701b2 0xb5c40b886105ba 0x216418d807510e6 0x1bb400843158232)) (q (w 0x21cc3788f311a2e 0x1a543fb87711612 0xc5416e885500ea 0x1f3208cc11910b2) (w 0x28e456b81890432 0x17341268da70376 0x1fac3f687d10f92 0x256450985e50b1a)))) (q (q (q (w 0x103c37386310dd2 0x21b20c4c07510e6 0x1a9437881891b32 0x1d4439811910ba) (w 0x2a42e288288233 0x10ec00289f50806 0xe0416f83110036 0x235a002c11910be)) (q (w 0x3a61c080e913c6 0x217c074800510b1 0xc8c42c40058232 0x46442f80050786) (w 0x6262f287ac81d3 0x1fb428c869510d2 0x3a4436899d12e6 0xf0c1e388590022))) (q (q (w 0x162c42e82d7000a 0x217a002c11910be 0xf1c36640e980ea 0x1df44f08bfe8233) (w 0x1ebc3ac42dd932e 0xe1c5d989e31da2 0x2d4c3b342df8786 0xfc419086a31376)) (q (w 0xc5430e8858862b 0x216c05784e90dfe 0x462057c2d7000a 0x107405780110dfe) (w 0xc560f8857e815f 0x2fba1e3c9551286 0x115458185ad0c7a 0x250c565888a87bf))))) (q (q (q (q (w 0x171648d80108b17 0x11dc51d81e10ae5 0xe640f880f30b12 0x51c06181488bef) (w 0x215408288868187 0x1a241728510820b 0x112c2e7414789d2 0x19442c4149888e)) (q (w 0x187608788ca888f 0x284231ec6910009 0x11b402f855f1626 0x42320c4b50506) (w 0x190442d42bd857a 0x1bb628c88d50a3a 0x180447e8f3d0681 0x1dc43e480110b5a))) (q (q (w 0x283c3fb87ed0446 0x33c2f2858d0d2a 0x34b456488d908aa 0x1bb428c88d51636) (w 0x179424086948e43 0x87c113837a8e67 0x132430986c3166e 0x267c2b485430e66)) (q (w 0xdee2f286950fda 0xfcc46489411e25 0x21e40768e911a32 0x1fb43b8899f06f6) (w 0x1a5400887eb0fee 0x85446c85e50ad2 0x147442d872111ba 0x2c5c37688cd104e)))) (q (q (q (w 0x147442d88d509d2 0x1dc4104437b8a32 0xfce3f687c90fee 0x1a543f589971672) (w 0x289a264c3190bca 0x21840a4805f049a 0x1a7447d8b648ddb 0x1e643d0825108d6)) (q (w 0x1cd4159802702ca 0x1f4428c86090dda 0x265c59c87f70ee2 0x204400883190fd6) (w 0x29fc113821f0432 0x1fb44cf851d0992 0x1d5a013c5e50d2a 0x1b0c2d686bb1bfe))) (q (q (w 0x1f242c68a7f004e 0x179434a87ed133e 0x1b7a013c4c9044e 0xb6c52e41a98352) (w 0xa2c008425185b2 0x95c14982168517 0x8cc00842938b32 0x2c043008a0c8467)) (q (w 0x24d401c42d988ba 0xa7c1ec42db89ae 0xefe1df801087b3 0x421e5c3cb0021) (w 0xf1400843b98772 0x8e611c8010878b 0x42183c3070021 0x8b40084245848a)))))))) (q (q (q (q (q (q (q (w 0x8ee11d8010845b 0x421d9c3b30021 0xae400843bb8776 0x132631280108573) (w 0x422ccc6270021 0xa7c1eb46178c2e 0xf5614f83d487af 0x42163c2c70021)) (q (w 0xa7c12542bf857e 0x189631580108497 0x42038c0710021 0xb0c008407380e6) (w 0xa6614f82988587 0x421e8c3d10021 0x1bc008428d851a 0x189e14f862e80df))) (q (q (w 0x4230cc6190021 0xbec008428f851e 0xabe157801085f7 0x42034c0690021) (w 0xa7c520406b80d6 0x18be51280108c57 0x4235dcb870021 0xa7c2fd46df97f2)) (q (w 0x1bb65d680108bf7 0x42390cbc30021 0xbe400847339532 0x1d3e57e801085f3) (w 0x423abccf10021 0xa7c6d447599a5e 0x1dde60680108ed7 0x423c0cdfd0021)))) (q (q (q (w 0x32dc0084799946e 0xae01580108f3f 0x4204ac0950021 0x338400847ad92da) (w 0x1eee72c80108f5f 0x423e6ce7d0021 0x23f400847ff9152 0x20366468010900b)) (q (w 0x42409ca890021 0x2f94008481f9d46 0x12e625c80109043 0x42055c0ab0021) (w 0x1b1c00848319e9e 0x20d670c80108d8f 0x4201bc0370021 0x2a34008483b9e52))) (q (q (w 0x215e69180109087 0x4201cc29f0071 0x248c008486b999a 0x2206687801090eb) (w 0x40a441cb0b0021 0xa7c6cd4103853e 0x224e77a80109113 0x42021c0430021)) (q (w 0x1eac008489592e2 0x1d0e3a180108f57 0x42446c88d0021 0x56c00842ad855a) (w 0x4ae095801082b7 0x42192c3250021 0x2d2c0084897934e 0x5e00b80109133))))) (q (q (q (q (w 0x2d244dcc7f0021 0x13c00840b5853e 0x6be0d78010809f 0x423e7c7cf0021) (w 0x3a1c00848a399f2 0x91e1238010914f 0x4209bc1370021 0x132c008486590ca)) (q (w 0x1e14f80068997 0x42182c3050021 0x134400842f785ee 0x14a6294801089a3) (w 0x4214bc29f052d 0x18445140118232 0x46612283e080c3 0x3b42122c84b09ed))) (q (q (w 0x4641ad429f81e6 0x22641f041199086 0x19ee33d83b3002e 0x166c3c280a30b99) (w 0x249c08687d70e6a 0x1114010831d017a 0x25d45078347067e 0x1fdc3b889850ad2)) (q (w 0x16343f587d1007e 0x1a543f6899f14fe 0x94c2e640a38bca 0x27c6ba40bd825a) (w 0x43621281351b12 0x1d8c3eb8753017a 0x261418f89270e16 0x1fac3e8803f0fee)))) (q (q (q (w 0x89c2c685e50d2a 0x1634086412d843e 0x179434a87f7130a 0x25ec254829a821b) (w 0x1f242c685ad0d86 0x94e2f286950fda 0x16ea2cdc5f104f9 0x41c0cb45bb806a)) (q (w 0x65e5d7865c820f 0x17562ea8e0f0535 0xc6479e8bc70059 0x35142ea402d8842) (w 0x16522f8c973133e 0xf9418c86f712d2 0x39bc2f8476387ce 0x16ac35e45f192e6))) (q (q (w 0x1fb42558669133e 0x28c34a80470e7e 0x214458d89570bca 0x146c4a4850d124a) (w 0x834484801b12ba 0x2c4422647858a3a 0x23d43c083b90f5a 0x2d8c34a845f0e2a)) (q (w 0x17942b480a309fa 0x3546f9889112ae 0x25744848785019e 0x1434492801b041a) (w 0x146c4a484e90a3a 0xbbc3e483de8147 0x1e3c26f84310fda 0x162423b84fd0d2a)))))) (q (q (q (q (q (w 0x35444884a71212 0x17940518399019e 0x146c4a4850d0b1a 0x29fc09643df8a3a) (w 0x1dc44cf8909068e 0x22443fb87ed094e 0x15434a80470e7e 0x14344ab85e5124a)) (q (w 0x4b628e851b1292 0x15fc4ae895707be 0x147428d89490146 0x28e28d89491636) (w 0x37a4047861f0bb5 0x2ca43b08b1b162a 0x194a1efc39908ba 0x28c31c44a7893a))) (q (q (w 0x69e0d385568147 0x72c0e48a030909 0x38e05180e31122 0x4b20e5c2350b89) (w 0x28c12088c7025e 0x14741ef80e312ba 0x38e126820a8147 0x13c2096c51d1081)) (q (w 0x1a2c2bd4235841a 0x1216468887a8483 0x3b2a2bdc3070ac1 0x8e41c580df1136) (w 0x6c26480b28aff 0x224407788868167 0x21922e2c4d7096a 0x22141bb8599058a)))) (q (q (q (w 0xff432286eb0d5e 0xdaa1fec291069a 0xa0c50845db8cda 0x21ea2afc05f0abe) (w 0x163a30fc8790182 0x3fc082858f89d2 0x1dcc3f5899706ca 0x107e20f83dd0642)) (q (w 0x6e42f5890d0801 0xc9c461826111e2 0x21ec20f8879093a 0x2e9c01241b990fa) (w 0x960dc849d04c2 0x224416d855110a9 0x9443c8773125e 0x170c0dc83b7111e))) (q (q (w 0xd12012c87d10fe 0x1d0c0dcc0e701f6 0x171443c42db8996 0x8fc1f084f6883f) (w 0x221a2f5c1b906b6 0x18e643d826d1592 0x1fac4cb85eb0652 0xe2c42a81b90ee6)) (q (w 0x18e22f5c37d10f2 0x1dcc3f58997076e 0x40c49788908c73 0x21e42f58639111e) (w 0x21fc1c5837d10aa 0x21f401281b90ee6 0xdf416d861e8207 0x21f443f881b111e))))) (q (q (q (q (w 0x22422f5c103004a 0x21ec217868102d2 0x1dcc3f582db1076 0x132464b81b9004a) (w 0x21e42e281030bd6 0x10be264880482d3 0x40c2f58a8102d1 0x18c46738b308207)) (q (w 0xfa40778905110e 0x214c43c88910b8a 0x40c270832b06fa 0x943b987eb13c2) (w 0x21bc43d402590fa 0x221c31884e91856 0xa840778905111e 0x278443f881b0b8a))) (q (q (w 0x214c44887730fd6 0x1a8c1f182048207 0x81629186d482d3 0x40c43c8265110d) (w 0x99643e802510ee 0x153c2a98701111d 0xa8643f8ce50daa 0x26ec44783231115)) (q (w 0x278415086690d32 0x267c3fb87710fd6 0x2152150c7730fda 0x1d0c5aa887b02d2) (w 0x18c413282a1045a 0x224408188790bae 0x1dcc43f881b10a6 0x40e43e802510ee)))) (q (q (q (w 0x192a132c16900f9 0x135c3cb42a18c42 0x25fc448869710f6 0x22141f0894f0d7a) (w 0x25ac3d78601111e 0x36c15687ff0972 0x40c3b987ed133e 0x3d412a8164855b)) (q (w 0x127420f44b98eaa 0x1564102822a883f 0x1a640b78b0117c6 0x1fb44cf87eb13c2) (w 0x2244207847e840b 0x223c53f85f1040a 0x87c3f6899f085e 0x39bc07a87d7044e))) (q (q (w 0x21543b987f70ee2 0x8641838277070a 0x81643f881b04c2 0x2cc44785f10721) (w 0x5a444889450cf2 0xe1442a820510f6 0xc1c15082771116 0x1fb443f881b04c2)) (q (w 0x21f401288770ee6 0x12e42ea422b8432 0xf6c1f2821f07fa 0xab402088911116) (w 0x265c43f881b125e 0x8643f6899f0fd6 0x1dcc3fb8771130e 0xab6012887710fa))))))) (q (q (q (q (q (q (w 0x21fc40d87cf0909 0x9443b82ad111e 0x8ae115887910fa 0x18042d4864b1115) (w 0x10bc44742ad8432 0x99443d8b010723 0x1fb44cf887f1036 0x21f401288770ee6)) (q (w 0x2ca1fec22b055a 0x3d42ea40b38d4a 0x1a4c126829102ca 0x21e455e85d31276) (w 0x21ec1a08205019e 0x1af44bf86690d2e 0x206c18380b3111e 0x1dc43f5899710fe))) (q (q (w 0x1dcc3f6899f0fee 0xab443e802510ee 0x2ce1fe88910456 0x86405982a11115) (w 0x1a1412383e08167 0x33c35e89eb0c02 0xcfc1a383170cd2 0x267c06d880d111e)) (q (w 0x21ec20f81030fda 0x1fdc3b880b31612 0x81601288770ee6 0x249c25e85d50589) (w 0x221400c846500e2 0x21fc40d84eb07c2 0x13dc33486bd0c02 0xcfc1a380cf0f56)))) (q (q (q (w 0x21ec08187ed133e 0x1fdc3b880b31612 0x222c01288770ee6 0x2c2443d8391040a) (w 0x1dcc3fb87710166 0x16ea00cc02510ee 0x27ac342864b09da 0x1af4445860101b6)) (q (w 0x107c3f6899f14de 0x19a418b8b0910f6 0x1dc41a380cf067e 0x18fa038c7730fee) (w 0x107c27283e108ce 0x223c355833f062e 0x1dc4584887b00e2 0x2ce43b87730fee))) (q (q (w 0x16cc44284551465 0x222c30086230c2a 0x1aac059801b0d92 0x19ac0678071111e) (w 0x2c2419f834710f6 0x1fb43e487f70ee2 0x21ea038c8770ee6 0x223c1ec87230ed6)) (q (w 0x192c3b98ca90b22 0x1f8c05b87170432 0x88c44580db12d6 0x86c43f881b0442) (w 0x21dc00c810300e2 0x1bc43644019804a 0x75c619848a804b 0xe645968b2880e3))))) (q (q (q (q (w 0x85402d40b38032 0x221a059c0b30032 0x2c6c11b40db8a32 0x2e8c29187908207) (w 0x75e58086990dae 0x206c4bd85ab0955 0x1dc41a3873f0cd2 0x11c43f87730fee)) (q (w 0x64059888b0bca 0x8141428854840b 0x17243a983d308d2 0xc7c11380f50e16) (w 0xd1c53f8669063a 0x21fc40d80470e7e 0x222c00c858d0bca 0x1dc43f587d10166))) (q (q (w 0x1dcc3f6899f0fee 0x3d43e7888e81eb 0x1dc406789a510f6 0x2242102c7730fee) (w 0x1f3c43d82651dee 0x1dcc43f881b0992 0x8ae43b888f10fa 0x1494397833d06a1)) (q (w 0x642c6869d0d7e 0x1fb44cf80b31116 0x15ea11bc0f50ee6 0x151c5f188910522) (w 0x29fc43f86010c12 0x222c3b987ed133e 0x81411582370166 0x12a42a342a190ee)))) (q (q (q (w 0x8dc15085ad0d86 0x642c685e510fe 0x8ac53f82050f92 0x21dc3b987ed133e) (w 0x16b211bc0b31116 0x642c685e50b62 0x222c3b987ed0f92 0x1e8410442a18166)) (q (w 0x179415086b9055b 0x1fdc3b887eb0032 0x222c4cf85d50f92 0x21fc3b987ed0166) (w 0x9c05e42a19036 0x2bb419f821f021a 0x1d943ea82a117c6 0x383c3aa85310ada))) (q (q (w 0x29fc11b85d51aa2 0x267c102822b01ea 0x1fdc3f687d10ee2 0x21fc43b87730fd6) (w 0x642c685e510fa 0x254a05ec0b31116 0x21e207ac0f30472 0x1d5c45d887b0546)) (q (w 0x222c2f2887d1036 0x2f407980190166 0x86434680be821b 0x147442a80f3021a) (w 0x2f4059888b0032 0x2f4230857e817f 0x1b4205fc0bf00b6 0x2fc05e8c9703e2)))))) (q (q (q (q (q (w 0x1b1c43c42059cd6 0x34b444380ef0457 0x17943e485ad08aa 0x643b987ed0b1a) (w 0x8de05e80b31116 0xf6c4ed80990451 0x1ac448f877710f2 0x80414682371122)) (q (w 0x43435d88550372 0xa744bf821910f6 0x222c00c887f1036 0x1fb44cf833b0166) (w 0x2f4102888f0ee6 0x1aec11981b8821b 0xa8c43d8239060e 0x642f2887d1036))) (q (q (w 0x222c0868601017a 0x436102888f0166 0x8aa114c4eb0cf5 0x1622086c0bd021a) (w 0x6d45ad422b8522 0x2d9449e846910aa 0xb1432f86310c86 0xf6c1778bf7110a)) (q (w 0x8ac0e084270fb6 0x31f444882910d16 0x1afc2a385230a42 0x1a7c300860910f2) (w 0x29fc43d897f0546 0x814447810d0766 0x27844c2899f017e 0x1fac3fb87ed0fa2)))) (q (q (q (w 0x21fc40d80bd0ee6 0x222c00c85e510fa 0x185479940bd8166 0x3bdc44740bf94fa) (w 0x2cc44586010c16 0x1bc405f410d817a 0x2fc4bd888e817f 0x2cc44585e5021a)) (q (w 0x2fe29385210032 0x22ec27e82190665 0x347c0dc41b581e6 0x6d41be8359040b) (w 0x15220dac3270d16 0x1d343ca87b31ace 0x16b400784a90096 0x1dcc3f687c9133e))) (q (q (w 0x642c685e510fe 0x43405e80b31116 0xe2c699400f817e 0x21e41368854817f) (w 0x13f40da887b01e6 0x21dc10c8455076e 0x221c15a85af0b5a 0x1a9456785ed021a)) (q (w 0x1f244cf88e7111e 0x1dcc3f587ed132e 0x642c685e510fa 0x3c05e80b31116) (w 0x115405f805a801f 0x16bc2d688770432 0x642c685e5056a 0x3c3b987ed0f92))))) (q (q (q (q (w 0x434059888b017a 0x17c6c982a4801f 0x3c079838b1496 0x2f440d865110ee) (w 0x16c059888b0032 0x28d41fa887680b7 0x4d41f181f110f6 0x1dc400c85e51036)) (q (w 0x223c02d87c90fee 0x1dcc3f6899f14ee 0x222c0078891017a 0x31205fc87d0166) (w 0xfa443c83db076e 0x223c1f1887b0d56 0x1dcc3f6899f14ee 0x222c0078891017a))) (q (q (w 0x21da062c87d0166 0x21ec35580c50c6e 0x29dc447801907c6 0x2f43b987ed133e) (w 0x2cc445800f1122 0x66a00cc05b10fa 0x267c53b888f03e2 0x222c05e87730fda)) (q (w 0x16c05f81c10166 0x21da05fc00f1122 0x1b3443d83b71376 0x1b6457b86970d46) (w 0x1dc43f589e1017e 0x16c0f880190fee 0x1fb44cf8a77111e 0x3c44880bd0ee6)))) (q (q (q (w 0x221a007c0b31116 0x65a00cc5191636 0x1e342de80a70df2 0xc2c163882110c6) (w 0x1fb44cf82d880b7 0x10dc2b040b38ee6 0x180400781ef0456 0x2ce00c80b31122)) (q (w 0x1dc40598c250d79 0x1dcc3f6899f0fee 0x64081845d10ee 0x2f600c81028167) (w 0x86c2a381530e2d 0x29cc39180770442 0x267c3fb87711612 0x2e8c44840778fda))) (q (q (w 0x278400783db07fe 0x2b9a05fc7730fd6 0x2d600780b50ce6 0x267c05a82d91121) (w 0x21ec30080b30fda 0x181c05e887700ee 0x21fc3b980190c1e 0x19a427940779036)) (q (w 0x1dc405e86bd10ee 0x1fb44cf80770fee 0x4ac02d40778ee6 0x8341858621047a) (w 0x3c00c80b300ee 0x16e37f86c88033 0x3b742ce8ca90d9d 0x21da03bc019111e))))))))) (q (q (q (q (q (q (q (q (w 0x223c03b8c9d0646 0x6600784210032 0x370a03bc311001d 0x10141c085ff0306) (w 0x1de00780770d16 0x1be426a88410931 0xb945ad40b3801e 0xc4422d88550166)) (q (w 0xe345b440b3801e 0x2d40a38104816b 0x2104190836501fe 0xffc20389c510f6) (w 0x1dc43c80b307b6 0x1dcc3f58997001e 0x2ce1c385c280ef 0x271431486e30561))) (q (q (w 0x2d600783110df2 0x2bcc241805d012d 0x221405ecb0309a6 0x2d45fb85670ad6) (w 0x3c37c868901fe 0x1a2427480ff0a22 0x21ec65f8878816b 0x3c1ed83ff080a)) (q (w 0x3163b987eb132e 0x5da081c6891c2d 0x2f404880871686 0x3145fb8103110a) (w 0x1a2400786f9016a 0x175203bc07701b6 0x1a7c35e80878f42 0x16a415940b59612)))) (q (q (q (w 0x2f618d8b0912fe 0xafc43c82810bdd 0x18041858ca10eb2 0x1df400786bd14ee) (w 0x2f443b86a30fd6 0x6444580771122 0x1fdc3b887ed133e 0x8e440d887f0ee6)) (q (w 0x224405e887714ee 0x267c00c888b00ee 0x1dcc3fb87710fda 0x3a062c81b10fe) (w 0x20dc74140b38166 0x1b34007888f0dfe 0x36e007888f0dfe 0x1084062888f0ba2))) (q (q (w 0x1dcc3fb8771001e 0x223a062c0191116 0x3c1d883ad14ee 0x222c3b987ed133e) (w 0x21ec03b88910032 0x2cc43b4103818a 0x267c3fb877114de 0x6444587730fda)) (q (w 0x17f2082c10301b6 0x222c3f6899f10fe 0xf6c36b82510032 0x6a440d869913c2) (w 0x224408180db017e 0x265c1fc887900ee 0x25f404c87730fd6 0x66062887b001e))))) (q (q (q (q (w 0x152c00c820d0101 0x21ec007897d017e 0x6608180db018a 0x1dcc3fb87711a8d) (w 0x40c05988770632 0x2244077888709d2 0x1804580408180ee 0x7ec04680b10cba)) (q (w 0x38cc268815504ba 0x58c1c0813f0dbe 0x6404088790efe 0x1fb44cf80b310ee) (w 0x36c062887b0ee6 0xc2c03b88910206 0xd32007c00f020a 0x3c2c47940198bca))) (q (q (w 0x3a03bc871128e 0x28c439407b80f6 0x2c649e8d7e8103 0x10b2059c45111bd) (w 0x255c02a800f03d2 0x257446f83850166 0x2ce040808b118e 0xd44058849d1bb9)) (q (w 0x231c11188df070a 0x21cc45080cf0116 0x231c4ce80a311ea 0x271c67140bf8116) (w 0x37a427588df0e42 0xeec09b8805037e 0x31605f80b30d56 0xbdc33a886b1895)))) (q (q (q (w 0x2c427b8abd04ba 0x8641c2813f138e 0x23d44d28b09019e 0x2fc0518873018a) (w 0x22c463895711be 0x11dc48089928147 0x17c1cc89170b12 0xe1434a85e50f46)) (q (w 0x1fb404080b311be 0x28e4ab80a312e6 0x1e8c0518d990165 0x15e04080570166) (w 0x14644a482150c81 0x19044a440a392ae 0x231c28c85690167 0x281a05fc0a30116))) (q (q (w 0x87c47a87350f5a 0x25d439f82a3044e 0x3c18c892510a2 0x15c04588c700aa) (w 0x1f0c4988de8818b 0x23d444683b90f56 0x3142f280c1060e 0x3b402f88a71d22)) (q (w 0x3c094892510a2 0x22c46380a300aa 0x242205fc0bf00ae 0x3c07680bf0c9a) (w 0x22c46380a300aa 0x176437f8c2e817f 0x36e05f895d018b 0x1a5428c85e50165)))))) (q (q (q (q (q (w 0xeec25f88f48167 0x6c3dd8c2f001e 0xc644dd80db1212 0x257402b808b118e) (w 0x1fdc3b88985017e 0x32c2051c0a30166 0x3b7404588c70036 0x2fe25a855e8167)) (q (w 0x231c6a184c90d91 0x36e55c80570116 0x6c449e8a390a1d 0x17941cc847708ea) (w 0x36c4b987ed0d2a 0x28c3d180b312ae 0x36e05185888167 0x19842dc82e904f1))) (q (q (w 0x17c1cc89130ac2 0x3c51c805512ae 0x36c0f481e1127a 0x231c059895d0146) (w 0xc1c30d40db8116 0x261c4dd8219019e 0x1fdc4cb8771067e 0x1ea2077c3190fd6)) (q (w 0x3b43c082230c16 0x1a542f2873d11ea 0x244c484845501de 0x2494428805f041a) (w 0x36c02a800f03d2 0x22c46380b312ba 0x255a02ac0a300ae 0x156051805507be)))) (q (q (q (w 0x20202bc2d50d91 0xf14007405580aa 0x22e076800e8103 0x2ce2a180a389fa) (w 0x14c22740db88aa 0x1640618dea80a7 0x3b60f4800e80b3 0x11b405f87f30ab9)) (q (w 0x3be02f8687096a 0x7c429a8d730d91 0x2d3c0e182d28207 0x267c3c38463084e) (w 0xb42082c775132e 0x1d840e5410d8732 0x1d342d6412b88ba 0x1af42a282250cca))) (q (q (w 0x1f2430588e7166a 0x1fb44cf8b371ace 0x3e607c800e828f 0x23120a9c23b1069) (w 0xaf20aac8af029a 0x920b1c8970476 0x12920bbc6a50c2a 0x5dc0f885650612)) (q (w 0x9635280250c46 0x2f420bbc3831d1d 0x24f454b418383ea 0x66e0f8881e832f) (w 0x4920dac2c10d91 0x4960d68d011592 0x6b612481f10369 0x6c423b86570d91))))) (q (q (q (q (w 0x7c40d686a91472 0x126c1b08a38836b 0x6d424b83ab0cae 0x9f20dac1f1035a) (w 0xa1402f86610b0e 0x2d842fb41cb8732 0x6120f4c02505ae 0x28ec1b0834f06a6)) (q (w 0x31dc1cc858908ee 0x7c40d686a90d9a 0x19820c2c1e90252 0x158c0fc41e98732) (w 0x14dc0f884990356 0x6b421886a909de 0x60436641ab8252 0x13bc29b81f10932))) (q (q (w 0x6ac0d684310d52 0x6045e682d68303 0x6b421884ef0d22 0x4f4131849e8303) (w 0x28ec536840b0266 0x11d449e89c70206 0x6140f886a90732 0x6b4405852f05ae)) (q (w 0xb5c405852f16ba 0x17942874103835a 0x278474a86608267 0xf6c71284270f0e) (w 0x7e404482990752 0xd8429989390092 0x11dc0e081870a96 0x13241cc8589147a)))) (q (q (q (w 0x1b345958a3b14da 0x40c09484eb0756 0x6d435484a3092e 0x6b40128055030a) (w 0x2aea081c18103e2 0x24f41b080c9071e 0x162409984771476 0x1db44c480570732)) (q (w 0x232c1118319067e 0x6140da89031166 0x132427581031b32 0x1aa40f884970756) (w 0x143453d4057835a 0x366441288d9056a 0xeac26486010206 0x15c0d681f1092e))) (q (q (w 0x2b0a0c0c02500aa 0x162409e813b03c2 0x271c51d8a6d093e 0x7c4275818105ae) (w 0x4cc09a413b835a 0xe642c481c1127a 0x7c46cc88c1036a 0x61409d88af07d2)) (q (w 0x15c01280550206 0x15e0c2813b088e 0xbac1218d970089 0x10d42158513018e) (w 0x3f423b81e303ee 0x15341cc85890092 0x13ac2518a3b14da 0x288c0128e15156a))))))) (q (q (q (q (q (q (w 0x6b46cc86a900ae 0x7c4278831503e2 0x97c237402580ae 0xddc20b86ea808b) (w 0x13b412387e68093 0x258458d812b0cfe 0x40e1f9869481fb 0xaf2095c3811229)) (q (w 0x4ce317830b1682 0x4ee22c80731a19 0x4f629682e708dd 0x4620c0c193001d) (w 0xaf208cc4f71a32 0x1b2a0c2c3bf0616 0x3d543ec418798c6 0x18ca0c9c05f047e))) (q (q (w 0xc43b38145132e 0x64c460862b16e2 0x3574556824d0432 0x23641c683110416) (w 0x15e20c9c05f027e 0x60a0d5c0550df2 0x8643d28183841a 0xc641c683111aba)) (q (w 0x4fc46c88c10356 0x60a0d5c47d001e 0xb9402a41838622 0x330c5488dfe835b) (w 0x1fb43e887c9060e 0x15a42f286950fd6 0x6d6488850d0732 0x137429185cd1e35)))) (q (q (q (w 0x1b5c5f186d507da 0x15434c816f104a 0x15ec32e82910c62 0x88c28d81b5060e) (w 0x18041cc821f044e 0x1f442d286030c12 0x1fb44cf87eb13c2 0x1a543fb87711cde)) (q (w 0x3514129416f8b52 0x1dc44cf80d1007e 0x1fdc3f6873f0fa2 0x25ec34a86690fd6) (w 0x1562068c5e50b1a 0xcf409841e1822e 0xc742d1895f0b66 0x8401141f18632))) (q (q (w 0x860f8822701ae 0x1bec214809d0136 0x1b5c1f583ed0b0a 0x39bc243848f03c2) (w 0x122401040238fae 0x27404d86d50ab2 0x1541f6858508ae 0x27843e5851d021a)) (q (w 0x1af43fe8803100e 0x1f5c3dc80d10cd2 0x109c3b88e6f0e4a 0x261437d842905de) (w 0x1a643f089e68043 0x7c639886bc81af 0x7c434b851d0f61 0x1c5c27380d700aa))))) (q (q (q (q (w 0x8419f800d043e 0xf6c3b88e6f01a2 0x364c286fb084e 0x199419f85a112f5) (w 0x143441e40218cd6 0x28e4024803883e3 0x64148810d060e 0x8c06b40198d6e)) (q (w 0x1b541f5800d0a56 0x278440380d10dae 0x1f2c39289850ffa 0x847378d451006) (w 0x8e35e88090ee2 0x45c2ac848f0019 0x643eb80550046 0x1dc47378d450042))) (q (q (w 0x1af44bd8809130a 0x36068851b03e2 0xf6c20788f911a9 0x15413587b111d6) (w 0x3434b86990d3e 0x3628e80d10a36 0x17942c68287007d 0x43402a402183e2)) (q (w 0x148c21486d505de 0x123409785e503c2 0x82457687d70536 0x39bc6a28347067e) (w 0x26143b887c9133e 0x1fac3fb87ed13c2 0x840b786030c12 0x8e28e851b001a)))) (q (q (q (w 0x197428f813b0949 0x3c290842905de 0xd1c396848d025e 0x26143b88e6f1a8a) (w 0x180c304860b0c02 0x34010816f0732 0x1a542f2851d0a36 0x335402a40218046)) (q (w 0x1261cc810d0cba 0x1241f685231e35 0x15434c8f1d17c6 0x202440a8019060e) (w 0x8c34a85e50042 0x182c30486030732 0x147428d800d0c02 0x3428d81b4801b))) (q (q (w 0x24fc1bf400d8a3a 0xe645948b150e12 0x15200cc76108ba 0xa3c23d40218522) (w 0x12628e80748047 0x66416682030e91 0x297404f80b9003a 0x109c4c38b71119e)) (q (w 0x26143b8877b1666 0x171c2b8401d87d2 0x1b5c18c8a5d033e 0x151a03ac69907d2) (w 0x148c03a8577020a 0x2e8c25681d70bd2 0x205458086bf0dae 0x1a641f4801d1012)))))) (q (q (q (q (q (w 0x1afc291848c80eb 0x25cc4cf8ba31866 0x1a643c3878913c2 0x2d5a05cc6070c1e) (w 0x3a068c0ff019e 0xee40074105876a 0x45e6d78936821b 0x267c3c38d510d69)) (q (w 0x71a09dc775132e 0x5be59c8363059a 0x341a0ccc3dd06c5 0x209a084c5190212) (w 0xee01d803d170a 0x1c1201ec2c51b6d 0x20020cfc0d901a6 0x1820dac0f701ca))) (q (q (w 0x99c4414061866e 0x1b220e3c00f10ba 0x198a0ebc4c90036 0x81c4a141e18612) (w 0x12920fac51b03e3 0x7840fa86250c32 0x7d4006879e83eb 0x81c4a341e183c2)) (q (w 0x3f428d81f1001a 0x3c7207ec51b03c2 0x7c621381e1930a 0x5d4085853d0e81) (w 0x1d2c737813102f6 0x42e06a87710e4a 0x152c04881f90005 0x197436a85e7011a)))) (q (q (q (w 0x180425687910922 0x20545808b3717c6 0x26c04e810b1012 0x108416786f70132) (w 0x394c34c816d0252 0x1540e481f107da 0x4c4113895e8217 0x1dc4392809d068e)) (q (w 0xb3c1f687f70dee 0x4d434a831d063e 0x1542f288250e7e 0x213449080fd0a1a) (w 0x3542108057128e 0x146c28e800d0392 0x143402b8946813b 0x147428d809d137e))) (q (q (w 0x27600680d50842 0x1f3c098c50d128d 0x88c28e85550bca 0x1da438d851b0f1e) (w 0x340e480d5013a 0xfb41108116813b 0x109c21483471cde 0x1bf208bc9850ee2)) (q (w 0x1e2c213842905e6 0x12b42468c330e3a 0x2c046b38b3717c6 0x81c02a81171012) (w 0x255428e851b1286 0x246442281c901aa 0x146c1e34117813a 0x45c35b809d0a3a))))) (q (q (q (q (w 0x7d635281d6822f 0x45c0fa851d01f9 0x15345d886d483f7 0x184c5808b370f22) (w 0x1e1c3c489e1133e 0x1434183810b0852 0x5b4094833b0732 0x236434881c901aa)) (q (w 0x255434c894309d2 0x15472988ef0f9e 0x147428d88451232 0x45c0fd8055104a) (w 0x54c26f409d813a 0x1f64085c06f1126 0xee43d6872700c2 0xb040eb411791de))) (q (q (w 0x1dc409789a482a7 0xf8c1cc8f1d03e2 0xc1c08b812f80aa 0x274007815312aa) (w 0x66c00741178a3a 0x20020cdc09d0a3a 0x1eb40da80610216 0x14740cd88f30772)) (q (w 0x2740078117001a 0x146c2f2813080c3 0x213449081690d2a 0x14740308153001a) (w 0x3f2030c055022e 0x18628e806103ea 0x146c4a1851d040d 0x47c1cb851081fb)))) (q (q (q (w 0x4bc1e3410b8d22 0x209446c810b1472 0x250c27480fd00aa 0x2b5a08bc51d0a36) (w 0x47e120827f0d16 0x15438988d90d62 0x74437d858508c6 0x18b2097c8450852)) (q (w 0x42c29186011472 0x1c045808be30d32 0x154708839909d2 0x4c628d80fd1286) (w 0x1e1c3c489e1133e 0x255448c8061013a 0x4c20a9c42100ae 0x1d9c38e89e11006))) (q (q (w 0x3c0a9812f1866 0x24644228061013a 0x15c4aa811711de 0x2e4580412f8842) (w 0x1e244cf80fd00aa 0x2114030812f084a 0x108402b89551232 0x1541cc8f1c8173)) (q (w 0x25544c280fd81fa 0x2e4177842100ae 0x1c43b880fc825f 0x2740978427038a) (w 0x15c4aa8919108a 0xbc417982ef0842 0x5aa038c0610172 0x148c30086d50c62)))))))) (q (q (q (q (q (q (w 0x200c3808b0117c6 0x30cc3b3871d13c2 0x211404e85850d32 0x108402b89551232) (w 0x18405c82f305de 0x47c01c407180e2 0x1c402a87130d62 0x184210805712aa)) (q (w 0x274007811711de 0x2ee428640398a3a 0x147402b851b128e 0x18401c800d0446) (w 0x147400c400d8842 0xc2402a400d801a 0x15e38789368073 0x3a030c545095d))) (q (q (w 0x94483407189be 0x2e622a8912813b 0x236a07ec5d91c8d 0x1a443834117864e) (w 0x4be30a84b6823f 0x2e6a098c4b50505 0xca4114415381f6 0x5ae18986c082d3)) (q (w 0x6ba01bc069006d 0xc4432440698fa6 0x6be1be86f28337 0xac20dac3351131) (w 0x8e40c241c58626 0x8e3598022830b 0x13420e8c6990dad 0x14402641f187f2)))) (q (q (q (w 0x146222874c809b 0x662058c3850161 0xfdc55241998642 0x7ee358805483eb) (w 0x152101c68b00a9 0x1ab402a42078d12 0x8863578054842b 0x152114c4d700a9)) (q (w 0x1be402a422b8de2 0x8f62078054846f 0x152120c6e300a9 0x18ec02a4247869a) (w 0x94e321805484a3 0x152131c6e100a9 0x159c02a426b87fe 0x9f620a805484db))) (q (q (w 0x15213fc40700a9 0x104c02a42818812 0xa1e20880548507 0x1520f7c1ef00a9) (w 0x1bac02a429186ee 0xa6e37380548533 0x152150c6e900a9 0x1bbc02a42a58dca)) (q (w 0xb06369857280ab 0x12ea046c6d30119 0x1b4c20d42c58da6 0xb4636984c4859b) (w 0x3a0aec15d001d 0x564007417f82fe 0x57e0af800e82b3 0x3a039c073001d))))) (q (q (q (q (w 0x39400740eb81d6 0xb4e1e0800e81cb 0x3a16ac3c9001d 0xebc00742d9879e) (w 0xb9e1de800e85cb 0x3a0f3c1e7001d 0x7ac00741e583ca 0x5f60be800e83d7)) (q (w 0x3a07bc0f7001d 0x1ac007406f80de 0x76e0ed800e80d7 0x3a0ecc1d9001d) (w 0x77400741ed83da 0xbae1e8800e83bb 0x3a184c3cb001d 0x644007418d831a))) (q (q (w 0x62e0c5800e8323 0xf5a007c18f001d 0x5b40fc418f82da 0x7f60b681fc83f3) (w 0x24e2189c16d07a9 0x267c05e416d82da 0x2f63fb87ed0ee2 0xc5601082470cb1)) (q (w 0xe451c8b891605 0xe642c484770362 0xc8e1298096863b 0x2192199c2530535) (w 0x28e4330433d8c2e 0x17401e8482869b 0xd3e1cc80971472 0x12642b181dd012d)))) (q (q (q (w 0x85e33c821686a3 0xb121a9c1bb0589 0x15d40a581bb1476 0xe9a162c4e90b1e) (w 0x43414681b502be 0xd8e11e829a86c3 0x13da1bbc08b1591 0x31c080437f8116)) (q (w 0x1ac0074101913a 0x1bb40b188b6801f 0xe9c299849b014e 0x81c0d689d8814f) (w 0xe0e123846e82c7 0x44c6cf87d306dd 0x96402f87cd04ea 0xe140648e4a84eb))) (q (q (w 0xd82064ce4904b2 0x216210bc28d042e 0xc444a6436f8a3a 0xb54693438f8702) (w 0x1e743008ad90aaa 0xd4c2ba43918dfe 0x2419c43538b1e 0x13dc34280c70692)) (q (w 0x161c28a84eb0416 0x8c428f87090686 0xb144b180248013 0x3604063c231004a) (w 0xf0c16a83b10012 0x6dc5a486c50c46 0x147c1cd86c88013 0x1bfc004864f09a6)))))) (q (q (q (q (w 0x6ce0dd81b28013 0x31a0ddc4711655 0x1aa463386ff1386 0x6ec02240c789d6) (w 0x259c1588661012e 0x11600486ff018e 0x5428c84b50fcd 0x18545f3800b0026)) (q (w 0x4ba00ac0250d8a 0x176a063c0dd052e 0x31c00587090026 0x27f2005c49d0bae) (w 0x313c022800b002a 0xec42ec83c30012 0x25a004c6ff036e 0x259c13f800b8562))) (q (q (w 0x2ae4123829b0502 0x4e00482290dfe 0x88410a870906d5 0x9da00ac2290cf2) (w 0x8344fb404584c2 0x9fc04b40c78732 0x25dc34a40dd8502 0x80c1b1412f8d32)) (q (w 0x6b410389d0836f 0x6b410382a484ff 0x51e0a38694852f 0xe2c52589011279) (w 0x34d446a42c580be 0x7ca19cc1c90a36 0x21240c7897d07de 0xd0e1f4804083e7)))) (w 0xf6c1f4811711b9 0x14342e088708693 0x363858a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10182728842672787832839),(1,122059750637664),(2,1139545957937119256),(3,348487031065834414156223734792736061194285),(4,139101173964902),(5,1153052358303137950),(6,4362510361),(7,6936696432327297171484),(8,1153060609606557740),(9,16980123750),(10,1130534362044940390),(11,102816484991020),(12,1876064),(13,17249050677),(14,130870905743551643613831174),(16,17248010336),(17,8781713157802972463148),(18,2072672),(19,309516143387879327719340867605),(21,96768164405292),(22,869294787197820956),(23,3984960646211910934573),(26,108312969625746),(27,882786900556947500),(28,122610244370528),(29,170436516552711),(30,1153034217770582112),(31,1612345848116297735),(32,31434506572966152534138886),(33,9445602264933595349036),(34,828762948562616422),(35,57178296066068),(36,83571407331393),(37,178125984538628),(38,891813891557957765),(39,9445602263284059414572),(40,477431043625361412),(41,896305396557430921),(42,9224480053219892379774),(43,1338799980857118997800977933844484),(44,7896035225945421062289),(45,139105000063169),(48,940920268202317147510011043860),(49,52174774864004437486456014873999548422),(50,12080021529),(51,1153052362328768556),(52,8707723493684836311084),(53,79724055724060),(54,140753461944496),(55,77524495597596),(56,95668316930076),(57,112709404557340),(58,2576175536411575899882096666517510),(59,767598994579615708725048229943),(61,106113677393948),(62,933445175451212475894826467334),(63,1107991623487627427),(64,106115556016156),(65,1823983139865886726),(66,828762948562387046),(67,4605621163872106946201624259201222226892595206),(69,10268876828),(70,1076488965479981159),(71,14362927207),(73,1396185707433091110),(74,106115019997228),(75,11678236816),(78,105561438552128),(81,13154590748),(83,23386814088562857093046044541030646283385252347948),(85,828753601908424748),(87,626472015937436548214215368728),(88,824254399589285984),(89,882789647993544797),(90,68629103360654516431756534283059503110),(92,9127592005),(94,933445177628090410027832483846),(95,118207768723558),(96,37781367125941306433830918),(97,828750302635253896),(98,139101173956652),(99,15973490784),(100,864791744037953600),(104,680125461510414389),(107,38388006913700347622367282),(109,689119468974743621),(110,106115691053182),(111,828761848245592211),(113,12953264167),(114,10000424988),(116,105563317854232),(117,99516071190556),(118,88520954478620),(119,118210386141286),(122,100617461899308),(123,10000310300),(124,12147925020),(126,869298640253190172),(128,864793944805900352),(129,468429890140798982),(130,103916399665180),(131,11437373174605322534943),(132,51513223661001394067337082204403728402),(133,968389380887797856),(134,103916398542876),(135,12282175574),(139,104465887043686),(140,103366240927788),(141,122609909063777),(143,968378385838825619),(144,828746454143213664),(145,140750441201760),(146,100066363900055),(147,828762397263167624),(149,968380035039117456),(150,106114550341657),(151,572025879401398364),(152,118207768846438),(153,4746561748936031561914460931162156),(154,57178967228448),(155,1139548158437064748),(157,770036486946335111761843560454),(158,108864470376550),(159,12953510041),(161,12282175585),(163,4612154448318401191965),(164,1612345848116043814),(165,7933045807682614894694),(166,7084360440960562659373),(169,12282404997),(170,9298023804345707298861),(172,102815008776220),(173,1153027620231094316),(174,102814740275228),(175,120409073868828),(176,130857722585184),(177,118207567347808),(178,1396146123604926483),(179,14094344325),(180,116011027570732),(181,17181802641),(182,7084401006900702191645),(183,7951472116774661223595516512051233),(184,309517956813362631720034557958),(185,12952846432),(187,7932969247040450273428),(190,88521089130524),(191,88521089064988),(192,846764700809134108),(193,106115489800288),(194,869294245294473260),(195,9445872513898599907428),(196,968380035038519397),(197,720660612707876892),(198,846764701211852828),(199,9298010295745848385565),(200,846761402274250780),(201,8412683677644580749357),(203,7932928709694323851360),(204,1396151622572630054),(205,15839273056),(206,100617394790452),(207,2150158270166174214993048353546246),(209,14094726672420039966751),(210,1860047676180676658),(211,12913288357382577635351),(212,1396168114978594847),(213,68915893008022011106009188),(214,122609975935072),(215,100617461981320),(217,1126020317460029591),(218,9224353924940186279980),(219,9445858996500567613566),(220,12148031637),(221,14698553543),(223,139104127639596),(226,17181819025),(227,542274562328887124627315458072),(229,9445561724838018334816),(232,1720444885033402430),(233,1876121),(235,139104998563884),(236,88521357598748),(237,106113677910044),(238,88521357131804),(240,11843746540809572294718),(241,106113677910112),(242,88520954880028),(243,106113677860892),(244,140753461706848),(245,106113677795356),(246,88520417607708),(247,141300197212256),(248,58337570707452372943306796),(249,348491018323881261893343656355391821160477),(250,14094708658021262041135),(251,106113677795424),(252,7084274890716094791709),(253,16845856894),(254,7084274890715557535773),(255,72240106943545118716657767),(257,16577388670),(258,9076761955202818572437),(259,16577650814),(260,107605761608481291773444102),(261,12953370777),(262,17248559200),(263,138552827412577),(264,14899478624),(265,801725406336172179),(266,16846250110),(267,56523849855561863553974300),(272,16846119038),(276,16576921702),(277,17249050750),(278,11074297900),(280,12953509990),(281,8707705475438841454636),(282,12953264224),(283,17248559230),(284,12148056108),(285,11074052140),(286,105015911309438),(288,131406606360702),(289,1108009768114151602),(290,1327252),(291,16040050790),(292,16980484314),(293,8412526036265064235053),(296,16040943742),(297,16040452222),(298,1324114368627269666),(301,11208515686),(303,11745419366),(304,12282290278),(305,141302211010686),(306,113945944268946835436380166),(307,5608481266640972120088),(308,819750800901554279),(309,106115691405438),(310,122610245099646),(311,14161584230),(312,572025879065829421),(313,113945944534679554886213691),(314,6789226068027817271340),(318,105015642808446),(319,118210788573280),(320,106115691176062),(321,105015911112830),(322,13288808544),(323,105015911243902),(324,869291496851054694),(325,102816082649132),(326,102815814148140),(327,129205167022124),(328,122606217838688),(329,1058443780712333475),(330,6715173318874374570008),(331,9445858996502446194784),(332,1153052361390276734),(333,9445859000902036734078),(334,59380540940324),(335,99516675170328),(336,9445859000900962992254),(337,4612154428526722211846),(338,9445859000902036996222),(342,562212440313981594932141524961356339912710),(343,103915728494636),(344,140753461706897),(345,314474552747727214167479173126),(346,486445391383273517),(347,139101174456473),(348,130304812818476),(349,124259243704422),(350,6936768498718703976492),(351,8707709976289287110700),(352,1004422578033639551),(353,8707709976289286914092),(354,99516070805600),(355,8707709976288884260908),(357,1807979101248653754374),(358,7084410014099555205247),(360,1157563655585259617),(361,106115557138460),(362,139101174472732),(363,139098422247448),(364,139100905971740),(365,102816484737068),(366,68623971311841864571679445136055640070),(367,1139516820744765464),(368,85837312288881515138547724),(369,106115020038240),(370,106115557187612),(371,139100906020892),(373,139100904849436),(379,6789226074075198193708),(380,106114751643692),(381,11879702572),(384,4686036000204541804589),(385,1807988108997865750534),(386,101166076862508),(387,1450028),(388,103915995889692),(389,12953460780),(390,140754468380716),(393,9298023808194400591901),(394,1062963869725278304),(398,1153051809956216928),(401,131402243899518),(402,77378373745326616365760556),(409,9445859000898815385726),(412,529893347624971227337911935001),(414,9445804951657180807212),(417,38387231992805121109434374),(418,10872832132),(420,76169004929101650106785855),(421,106114751668377),(422,140753461969054),(423,1153034216226930784),(424,1153043562075258908),(425,981902924790415457),(427,2398355982999265476630),(432,9224214307852568068124),(433,1135006620222013536),(435,107598382910851808959569965),(436,141304224284736),(438,12282405017),(439,98966247841844),(443,14429659164),(445,100062068129845),(447,14094114844),(449,108862792253542),(455,106115624263782),(456,7221300466435873467442196981915684),(460,1712224),(463,855787295844155546),(466,4686036000205548462125),(470,106115557187628),(473,103916399665196),(479,106115557138476),(486,1153052360249057324),(496,14161297540),(505,13909313461467142717446),(512,1108016365384810598),(524,14499631789826468495405),(526,139105066483736),(536,122610245099616),(547,12080840756),(550,108312768168068),(551,109412279795844),(553,124805442584708),(555,12913153249393756520478),(561,1441187618577834029),(565,21878194247),(566,14430036070),(570,140751448309856),(571,140752388227168),(576,933444572279579254039859404806),(582,1783483732595408962),(585,125359560679527),(586,112712089878677),(588,140752387833952),(589,1153043564357484640),(590,16577388646),(592,129203489095812),(594,15705260236),(595,15772082278),(601,1004422578033639521),(602,16577650790),(607,11806353092076055748637),(608,1751925545827958790),(609,1765436344710070278),(611,1841997538375368710),(612,16980484140),(613,102816485113900),(614,5010225646143304472153520015196312),(620,17248559129),(621,869299743993569428),(625,6641386348077497352216),(642,517282369375181913734801562681486497546246),(646,14429241440),(651,4612172464368526991396),(655,16040943718),(660,869298640253304876),(664,1837526928123854914),(675,32040076413534073833144348),(680,1482905),(682,837725059920863261),(683,12913288357382577635358),(685,16980598932),(689,140752387711072),(690,17181687904),(692,563006585048571949),(694,1769972933713297474),(695,869298094323474565),(698,14899929190),(701,140753326833708),(704,140752388202592),(705,11363649242107526488089),(708,17181180000),(709,1026904834391588892),(711,14429634662),(713,51344007512726369056915780211176808476),(714,63140865341164277717481730080164151302),(715,11364221272378262659097),(716,15906480172),(717,6789221571025997725799),(719,53171270007002193249724695823788670982),(723,105563317608512),(730,4612172460517820334109),(731,15705088148),(735,1917076),(736,138552827412505),(741,1135006066506367001),(746,14611532742962621194306),(750,106390084249006641032732701),(751,13135149251797367693410),(752,130856313471078),(753,9113493306615820222627),(762,1067478471247413351),(765,131403116462125),(767,7121298997547969658976),(770,517282369375199249126591926656537263972358),(776,247607956756579826726766428164),(777,1878069770264682516),(779,15906725932),(782,864775246866546742),(787,9298226494919463764013),(789,68915560930597687151067181),(794,1648386740300103726),(798,1139528915506888728),(800,14429659238),(803,463926291318947872),(808,463926290513502214),(822,124804368728166),(823,1945622115810689074),(824,4237577169921632248848063414657918930960883718),(835,15772344422),(839,130857052069990),(867,103366375415852),(878,77378373745326616365891728),(879,8670825501939333521452),(890,563000534916046884),(891,1807988108997664309254),(897,262470491963567748312358699024),(898,262470491963644302907209203716),(900,128657491853511),(901,14499438098204019703812),(902,38388006895662307666591773),(903,14647012050793696116740),(904,14794586003383372529668),(905,1157550457016320096),(908,1153043562075725920),(910,3449141),(911,2924648),(912,842273746572222508),(916,115460754669907780031168614),(917,29017724957496356041375762),(921,16980123692),(922,163418362088262686699541282820),(923,3252501),(927,57178161823764),(930,3350811),(931,3416349),(933,3547421),(935,65893984296366659362512940),(936,123615100264523036400721926),(938,3252519),(939,842272647127703596),(941,520003631430057976609522833652068470923270),(942,98966314598452),(943,9224480046622352777363),(945,170157966931473175581349521817321548677126),(946,3350833),(952,3547445),(955,9224227824150619906092),(957,3547447),(958,3383611),(961,3547451),(967,57178967113760),(970,3252549),(972,7221003337553774560498457678463020),(975,130306758639660),(976,68629448161616872110954949991909859334),(979,3514711),(980,37782916814578032423903268),(981,129205166456876),(986,1107989974287311011),(990,2875675),(991,3121505),(992,3514721),(996,3416421),(997,3449189),(999,139100770705452),(1000,3383655),(1004,1026909785281298532),(1007,14056905430107817787460),(1008,1860053722890649650),(1010,824242854515744870),(1012,810737003167514676),(1015,3449209),(1016,864780198695960640),(1017,9076784490794282647705),(1020,819744202422255670),(1021,729666712316706840),(1024,1134996176338190460),(1032,4612149944718035689517),(1033,12147957804),(1036,118210654576742),(1038,563006585048506404),(1044,828762947354427494),(1046,565269),(1048,1153060609606508588),(1052,4686036001307274682413),(1053,846776247694557228),(1055,828762948764041318),(1056,106114550341728),(1059,828762947018973320),(1060,7121298997547969486944),(1063,9445872482010748420140),(1067,842272647127654444),(1074,9445804952206936621100),(1075,68726725345372),(1082,9335178521063260971052),(1088,6789226067477725773868),(1092,1135037413527871533),(1094,792723153742512172),(1098,140753462198316),(1103,1807979099049630498822),(1106,75564985015906321535680656),(1127,1396149973036736534),(1129,968378386040152217),(1142,101716972797976),(1154,135255903461478),(1158,15235194982),(1159,1441205211434975261),(1161,13154451552),(1163,824255499100815462),(1172,14161469621),(1173,869299194304921753),(1174,140753462198368),(1177,1441221704109482016),(1179,14610114067294798987270),(1191,69827377856616),(1192,1053964922781212768),(1193,100617461989524),(1197,1387138925356883993),(1201,14362542177),(1202,9297888680411887976572),(1203,12953460894),(1207,100616052613268),(1209,3416373),(1210,57178296066084),(1213,68727664902248),(1214,106115691405456),(1215,208915598770235),(1218,3547457),(1219,169328482099220),(1220,3481957),(1221,106115020120166),(1225,122607426191521),(1227,3383607),(1230,1387164214527172653),(1231,3416445),(1232,4612122903329330618397),(1234,169328750534676),(1240,3375208),(1242,9076653868811560362128),(1243,96768030212135),(1245,1387164214124494893),(1249,1153027620230914201),(1256,135254830145734),(1258,864790644525899840),(1260,135254830145686),(1264,3383679),(1265,103366442524819),(1266,135254360244374),(1267,15200689142615601750066),(1268,1445689568937787414),(1270,14094073925),(1273,1720444882952609847),(1274,106115691372688),(1277,4612140932570844381229),(1280,8412440461270913384512),(1284,101166882168869),(1287,56631627382820),(1288,89070240858244),(1289,25233776741),(1290,869297544769216676),(1291,101715093749812),(1293,120409074065540),(1296,11878793260),(1297,1153060609606557877),(1300,869298094323474579),(1302,9334921797192333541524),(1305,14698446996),(1308,1450142),(1309,1794196),(1311,103366442524835),(1317,12148015257),(1326,1396149973036736550),(1328,116010624786578),(1329,1387138925356941332),(1331,837769594772398143),(1333,6899897525270080618520),(1337,208915598639163),(1339,1711437685778587693),(1343,208915598762085),(1346,1396207697866973237),(1358,106114550341785),(1363,89070375157892),(1364,116010826244244),(1366,101166882250888),(1369,1603406818917769252),(1371,14094344354),(1372,16980598910),(1373,101166748041374),(1374,1859732),(1377,101166009794696),(1380,1761428),(1384,100617461989534),(1389,103366375415956),(1390,91819825299558),(1393,106114684584089),(1394,1139516818797723672),(1396,860288695710113928),(1398,208915598639155),(1399,1603340847884836900),(1404,11585127269531094761514),(1408,208915733127276),(1409,15705260229),(1410,10293580449398241935364),(1412,169328750534692),(1414,1153027620230865041),(1417,13288808581),(1419,14094114949),(1421,1876183),(1424,3137845),(1426,1135008823070654518),(1435,208915598630941),(1436,170427993702407),(1439,65893320078453872773988488),(1441,2056397),(1443,13208765064918086770786),(1447,1441187619047448601),(1450,100616321048678),(1455,855784546460967014),(1456,14429888665),(1457,2056340),(1464,169328482099236),(1465,75564985015906321535549584),(1466,9224425999028509573298),(1468,13154803860),(1469,882806694182420628),(1474,1396146124611698710),(1477,2398355982999265525792),(1479,869298094323564692),(1480,1711437685778554909),(1482,74356870952116174965637269),(1484,139104999809217),(1489,1720444885033271358),(1493,117660630319168),(1497,139101174407331),(1503,828750302635262097),(1506,842273746370896019),(1518,1253509),(1521,208915733127260),(1525,93698540214661191054016534),(1530,7121298999747462693024),(1533,101165808427156),(1564,752189108969980052),(1565,93697912953314442981335090),(1571,109413689352324),(1577,1053962173263904832),(1580,6973553838894898053144),(1582,1819515279467397166),(1583,1053962173263806516),(1584,1153060605445701684),(1585,139104127500388),(1588,14429905049),(1593,4685765761137155244052),(1594,169878909075504),(1601,227057338966066),(1607,141304223744064),(1615,1860088912900251715),(1617,1441205211435089949),(1621,139104126533676),(1623,1139541012483932224),(1625,1441205211435089945),(1641,96725650673923516201844767),(1645,1058448727910678691),(1659,8412530533263460368412),(1663,1135006622973837436),(1667,11437553318590417379350),(1673,1441205211435032607),(1676,1466516),(1678,15237762763203378167878),(1680,140754468692156),(1685,170428463505415),(1686,1761476),(1688,15385471825980966084706),(1689,882806694182420633),(1691,125358687682585),(1695,3210012722242485723161),(1697,1387164214258737197),(1700,114861087508177387602346029),(1704,208915598680155),(1708,15385071003414905503812),(1710,101166882259097),(1715,208915598762029),(1720,106115020144804),(1731,3539048),(1737,828749752879448200),(1738,7084364974254185283648),(1758,13154574483),(1762,10872881300),(1766,767606847874486693312988381202),(1767,9076626847213796245663),(1773,77378373745326615895941265),(1774,1107988325019869359),(1782,828762948562616483),(1791,1603340847951945795),(1792,140754468831358),(1806,4686035998006323896349),(1810,117660629598233),(1814,1053967671761666148),(1818,1053962173263577112),(1828,864780199165861952),(1839,108862725226629),(1841,1720444882952659003),(1870,968374536876777616),(1872,125358687682657),(1875,117660629868608),(1876,117659824562228),(1882,1860125193092489266),(1894,6936804533561963200556),(1897,15906521293),(1910,76169263440255200909238396),(1934,15938923725173092753470),(1937,846776247694680212),(1953,563000534916046868),(1956,58493130969887786238063657035741003806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2391772 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14744a3864110e1 0x21c21b1c3630a32 0xdae0e081c91496 0xd8a1cbc26f09f9) (w 0x336a1b1c9550bca 0x113467f807704b6 0x13b4581845f11ba 0x2b2427b84fd1252)) (q (w 0xdac52580f91476 0x265c1a481350382 0xd6a12dc6950fd6 0x33fc1f48077020a) (w 0x24a427484ed11ba 0x33203bc0f90d06 0x283c0ae84551b7a 0x4141ad821919fe))) (q (q (w 0x842066c0f90652 0x4d4659854b0382 0x33447983e31cc6 0x27844cb887100ee) (w 0x1a543fb89850fd6 0xfa409a407784b6 0xdb452582950382 0x1de19d80770252)) (q (w 0x1702066c22f1bd9 0x21c40668801023e 0x2374592815306da 0x1e3c1ed83e905de) (w 0x1de03b836b026a 0x2552082ca3f0371 0x6e203bc36300ee 0xc2408c411f8eee)))) (q (q (q (w 0xcac791411981f2 0x14742a880e88423 0x1dc012842104b7 0x47e08f84ca80ef) (w 0x9214acac91285 0x3e427b433b9946 0xc6c4ce875a8693 0x23ac45e8b09134a)) (q (w 0x327c4b986411a56 0x17944cb877d13c2 0x109c09a87870f12 0xd8e28c8a67039e) (w 0x22f41328a1304dd 0x13f4475883d1222 0xd8c0458ac909ee 0xdec457426f8a32))) (q (q (w 0x9be0a1826f06c7 0xd4c23684b50fe5 0x31cc0678ac886d7 0x14642c58943039e) (w 0x1dc13788c111de 0x6a4582810884df 0x261c36d80d301b2 0x1e244cb89e112e6)) (q (w 0x328c2e3824f0f0e 0x23641f480411716 0x24644228129021e 0x13fc2c5836b039e) (w 0x42603b88c10842 0x28ec17382490d9d 0x3a820d4c6ab0116 0x350c3e741098212))))) (q (q (q (q (w 0xfa4651878912e6 0x6a428c814311aa 0x179407f858e8493 0x190432887ce849f) (w 0x93c09a436b8492 0xdaa127c3e906ae 0x924127810f104e 0x9260d481cf0a32)) (q (w 0xfa40d481cf0c8d 0x90a0d4c249115e 0x4c425a8a1b0cda 0x13a458b83530aea) (w 0x90c08781a88487 0x4241248ea909fe 0x426024807704de 0x22c1758a3b10e9))) (q (q (w 0x42608480248353 0x2372121c2e70d99 0x19540e0891706ae 0x152c28184770006) (w 0xb2a124c00d10e2 0x26ec57c824f813e 0x1e0c499842519a6 0x1a8c1f189850ee2)) (q (w 0x31d419f426f8636 0x19bc32e85a105de 0x1b5c28082490c62 0xe6413788151cc6) (w 0x17c07789470a32 0xc6c03e86950bca 0x213421083e30d46 0x231400688711242)))) (q (q (q (w 0xcbc24e89b480fb 0x58451c88dd081a 0x140c124865d1a0e 0x21c436b86d90c62) (w 0x2a1446e4161801a 0xc1c10c891704f2 0x58433489bb067e 0x1e1c3c4899712e6)) (q (w 0x1b6a0b0c00d10e2 0x7d4281808318ba 0x1422041c10706ca 0x50400180ff0a96) (w 0x25cc3d38987019e 0x1a8404187750ef2 0x1972041c3190cce 0x1b5c36c86310492))) (q (q (w 0x27c48b88dd0106 0x109c21281c105de 0xe64142846902c2 0x1f4479884d0a32) (w 0x21c4077894700be 0x23142f28421001a 0x23741978b5e8107 0x227a0b0c3db07d2)) (q (w 0xc640838a5d1a86 0xbbc04f891711ba 0x1dc43bd8427084a 0x5840418815130a) (w 0x179402f80ef128e 0x34438884d0842 0x20e03e88f3118a 0x864111827512c9)))))) (q (q (q (q (q (w 0x7045e283f317f6 0x1a5403e88f3026a 0x20c1a188dd070a 0x34438884d1242) (w 0x13404b409f918a 0x1c844b288011b26 0x864111884705ee 0xe1442683f300be)) (q (w 0x13fc04f8161011e 0x1a541a188dd021e 0x21c403e88f30106 0x24844aa88c5001a) (w 0x13603b8109109a 0x23ca03bcae3120d 0x1f61ed897d0eb6 0x16342e7851908d5))) (q (q (w 0x20e1268abb04be 0xf6c2018a5d11b9 0x93404181db0872 0x3f4185821904ee) (w 0x1ac03e40838446 0x20c03d81810872 0x1df44cb8921109a 0xc2c3f589e10fa2)) (q (w 0x1fdc3b88341019e 0x1f611180fd0d2a 0x200419b815d16e5 0x1ac037897d0eee) (w 0x57c581408381fa 0xaf4147819109fa 0xb744798b630106 0x1e6c03e838111ba)))) (q (q (q (w 0x21c406a875101fa 0x21341a080cf00ee 0x1fdc3b887eb1242 0xc2c10f82190d2a) (w 0x10e203bc9070446 0xfe412e8871025a 0x237409f838103e2 0xc6c18c88f30a52)) (q (w 0x241c111830b00ee 0x1a54026884d07e6 0x38c5c2407792aa 0xe3402f814501fe) (w 0x4fc46e8a63019e 0x1fac4cb87f70ee2 0x28fc776407d8d2a 0x9742668ddc8107))) (q (q (w 0x1474438409f865e 0x3f61448a9c81ab 0xa6a083c28b0741 0x192084c247046e) (w 0x91c14d4065801a 0x10840a680c0825b 0x6420b0c823116a 0x8ec18382bd073a)) (q (w 0x23620c8c06f01ee 0x59c1a241f18182 0x1a0c032832d0656 0x7ec1d9811e83eb) (w 0x3ae075835c823f 0x91c06e80150211 0x129c46440158452 0x42613788e3003a))))) (q (q (q (q (w 0x42441982731055 0x1fdc28f8a770046 0x1fb44cf8b010c02 0x42608788d88047) (w 0x246403a84a711b1 0x9260268695108a 0xe9430b83070cb9 0xe6402f891308aa)) (q (w 0x2252137c51f04bf 0xdec18c83010c2e 0x147c13784a705a2 0x92400680e90d6e) (w 0x97c0744249809a 0x146401289070a36 0x240c28f868711fe 0x2362124c24904bf))) (q (q (w 0x211448c84a7003a 0x1fdc12f804d0046 0x1ac04b40238492 0x9b43a78a108493) (w 0x1ddc22c805f17ba 0x146408680b31286 0x7ec2a585dd0afa 0xe8a0eac0a103aa)) (q (w 0xc320acc10d02b2 0x2554026825f8456 0x7ec143810684df 0x7ec1418158820f) (w 0x246442280c082b3 0x18041198ab684e7 0x47a13ac1690d7a 0x13d2144c3db07d2)))) (q (q (q (w 0x3c741198021063a 0x109c4c283070732 0x23640e4851d0512 0x1d5c363834510da) (w 0xecc00b816910ae 0x373a00bc26f0472 0x33405582af0bc6 0x1b1c4a981b904b2)) (q (w 0x2ae11c832706fa 0x9bc48c884503e2 0x21b200bc01711de 0x3e467b835b03ea) (w 0x5e11c80170612 0x1f620b4c27d06e1 0xdfa0f8c23f045e 0x9be07c838b1552))) (q (q (w 0x21b407c851b0529 0x8f41b9429584de 0x147443642af8406 0xb9e0858ad08597) (w 0x2e8c51c819508ad 0x2cdc2b687b71e3a 0x1d1c4cf80611ace 0x1e1c3c4898513c2)) (q (w 0x23641f48b4f0d32 0x72448c839905ce 0x13fc00b804d052a 0x2b2455b80cf045e) (w 0x5e69b851d09d2 0x5e00b855110d9 0x11c40d781250005 0x6b469681b908e6))))))) (q (q (q (q (q (q (w 0x250c564816304fe 0x21b400b851b0a3a 0x8ac36440178aa2 0x2e3a030cab918c6) (w 0x28fc0f887d901f6 0x3ee00b890313c6 0x1b72092c1eb012d 0xc940ed81eb05f2)) (q (w 0xf424a84fc832b 0x66c2f988891c5a 0x240c18886b7018e 0x23406e403d802e) (w 0x17413b82e90bfe 0xf42f98aad045e 0x3ec1df80c70336 0x5c48183110a3a))) (q (q (w 0x5c0918902807b 0x240c26c851d007a 0x834481403d802e 0x3ee03787d8811b) (w 0x41a039c0730301 0xe1c01e41238652 0x250a01ec0171206 0x21b40c9c5190326)) (q (w 0x204c00b8903007a 0x21b4171803d10da 0xf600b8903007a 0x240c37f867d1445) (w 0x6be01e8955002e 0x28b41aa80e703e1 0x5c48183c3070e 0x5e0d7803d12aa)))) (q (q (q (w 0x1b2201ec9671bb5 0x2d0c36440e78d52 0x196a0d7c0e71c5a 0x17c31541f184a2) (w 0x1a9c02d4277962e 0x162a02dccab035e 0x9416580250a32 0x16c1888276835f)) (q (w 0xe3428c894309d2 0x5c012851d10da 0x9fe19a836080b7 0x1b2202dc6ff00b5) (w 0x1adc0268ab91956 0x230400d805b1206 0x9b40304295802e 0x1341038ab90542))) (q (q (w 0x18635b805b1206 0x3fc0e282410a21 0xa0c1438357012e 0x81c274806107b6) (w 0x90c0e785191286 0x1adc0268ab91182 0x16c4818017004a 0x61e690818680c3)) (q (w 0xa54030816d035d 0x13455c8017030e 0x18635b805b1206 0x1ed408d85fb0751) (w 0x6dc150838511a6 0x6bc0b6832f047a 0x61c03088d90406 0x2ae4460800d10da))))) (q (q (q (q (w 0x9414a86b7009a 0x6c02d8903002e 0x162202dc0171182 0x46e481806180f6) (w 0x6340c0815d01f5 0x61e1b080fb821a 0x2d8c0c3827311dd 0x21b4076808b1a32)) (q (w 0x5c460811b001a 0x62a0d7c05b12aa 0x25c03580ad167e 0x6f4076803904fa) (w 0x10946698302815b 0xb244c28783084e 0x2b473182cd102a 0xf6c0de81af11b2))) (q (q (w 0x152c23a8421108a 0x23bc34f831b0932 0x22c68c8b63030e 0x46c006886d01da) (w 0x16c4aa80171182 0x80c128829a815b 0xe4a0c5c0391c5a 0x109c2128cd3049e)) (q (w 0x398c40a89850f06 0x6bc46c818b07c6 0x23bc18d869f015a 0x2d8c2a584b1030e) (w 0x28c24c84751a32 0x3443680ed0116 0x16c4aa88450236 0x234051c0171182)))) (q (q (q (w 0x2d8c68c8186811b 0x3dc3ec40ad8116 0x2fd2072c0fb01ca 0x3b405640fb8616) (w 0x2304046800d10da 0x1c4c05140ad802e 0x1d44b788d88147 0x22c05182650d2a)) (q (w 0x21b407680ad11de 0x2464422808d001a 0x5c460805b12aa 0x240c04081aa811b) (w 0xb2c02d8955002e 0xd415e40a3811a 0xcdc0bf817d16f2 0x1ddc1458107073e))) (q (q (w 0x9fc07240ad83f6 0xbec05640e583f6 0x7940ec8097050e 0x34436810d01ca) (w 0x2b605180171182 0x211428c80c10211 0x2304006886d1232 0x23bc0518017011a)) (q (w 0x2b602d8955015a 0x236203ac0750685 0x211405680750286 0x23402d89551232) (w 0x2304051800d10da 0x2efc06e408d802e 0x8dc1c683110882 0x1622051c08b03ce)))))) (q (q (q (q (q (w 0x1812056c0ed0e26 0x1c743c588031aa2 0xf9413c821916e2 0x3fc08a88cf1472) (w 0x4ec18c8c3b0282 0x1b0c3df857c81cb 0x180426784710166 0x42651c865b069a)) (q (w 0x1f64477815d0425 0xbb412682570332 0x11c4581865d0bf2 0x22c27e8d1917ba) (w 0x152c136810904c6 0x81c09d851113ca 0x94c51c81c109d2 0x3940ec81e5012e))) (q (q (w 0x5c460808b00be 0x255442285191286 0x28c481891900b6 0x4e45f54109811a) (w 0x76451c810901fe 0x14644a1805f01ca 0x28c48180ad0276 0x23448c88450116)) (q (w 0x236418c805b12aa 0x182046c0171182 0x21b4006890303de 0x21b428e80171182) (w 0x1d44814061811a 0x16c4aa8919108a 0x2fea03ac0171182 0x1d4046c38d0116)))) (q (q (q (w 0x28e076806111b2 0x1ee03d820d0b11 0x28c436800d1206 0x232051c0171182) (w 0x18403a808d83ce 0x18605182cb11b2 0x28e006814310d9 0x25ba056c13f0595)) (q (w 0x3443680ed0116 0x18400b88c11206 0x28c46040ed80f6 0x28e0768061002e) (w 0x3b405180ad1205 0xa4438c406180c2 0xe6418e83148147 0x23c0d68476815b))) (q (q (w 0xa141cc8913015a 0x3443680ad80be 0x3b638980171182 0x38b442080390931) (w 0x31c30b859904a6 0x3b448181ef0336 0xd3c148849a81ff 0x17cc12986271082)) (q (w 0x3fc0cd80c70732 0x16c076890303de 0x8b411d87d881db 0x280402f80c31aba) (w 0x30e1858421071a 0x200c58086010335 0x21b44ad80ff8e3a 0x255403080c30213))))) (q (q (q (q (w 0x1d400b88c100b6 0x6aa061c0ed11b2 0x834188838d03e6 0x18407680750186) (w 0x16c4aa88d9002e 0x18446c80750212 0x16c4aa80171182 0x44c1ba40c381da)) (q (w 0x12741308829188e 0xa14489808f08be 0x21b41c2805f18d2 0x5c4608903001a) (w 0x27c420408f8186 0x4fc1fc83ad01f6 0x3fc2cb409f8702 0x3b400b88c100c2))) (q (q (w 0x4fc436805b12aa 0x1a076c0c3011e 0x17fc17480890256 0x27c188820d018e) (w 0xe04076832f07f2 0x5c061808f027e 0xac40368014800f 0xa1c1994015846e)) (q (w 0x804134408f83f6 0x27e10c861104f2 0x142c0888b130fb1 0x94c0fe80551872) (w 0x8040448091050e 0x864308809f04f2 0x268447781fb00be 0x250c3208207060e)))) (q (q (q (w 0x16c4aa88d90a32 0x21b400388451232 0x34c0678903001a 0x5c460806101b2) (w 0x15408a8322813f 0xf6c04c81d513b2 0x200c651890f0b2a 0x1dbc38e87c10f16)) (q (w 0x211448c800d10da 0x1844d088ef03f6 0x255428c8943040e 0x5c460805b1206) (w 0x27c5b84099800e 0x5c4608099130e 0x264c288409991b2 0x9ec13c813905fe))) (q (q (w 0x1c2c39c8dcd049a 0x27e18c82190436 0x243c65182f30b29 0x392061c78b1006) (w 0x33c06980d9013e 0x30c38e898716e2 0x4ec4a1820709d2 0x17c46c80990a32)) (q (w 0x246402d895500c2 0x344368007108a 0x50c00b88c11206 0x2304481800d10da) (w 0x2b8a04cc007002e 0xeb447786f50432 0x21b40d585430616 0x230403080070a3a)))))))) (q (q (q (q (q (q (q (w 0x27e00b805b12aa 0x25c047867504ed 0x8dc1358b0d1386 0x6ac04f818f0622) (w 0x18428e886d071a 0x1c02d8955002e 0x43c436405b8132 0x1d4006851911b2)) (q (w 0x2304003805b1206 0x64c04f4017802e 0x1c1658017000e 0x5e0108588800f) (w 0x56408382490301 0x9fc0ae87e880b7 0x7ec13f406183f6 0x1f244cf8d4880eb))) (q (q (w 0x27e16c86cc8133 0xcf4432859918a5 0x11dc04b803904a6 0x16241cc81dd03da) (w 0x3dc03040c38042 0x1ac0f6800f0302 0x4340838159012e 0xb5c43840619162)) (q (w 0x24604880a281b3 0x28e19e83cd0949 0x39610a8251052d 0x6cc24c856303f1) (w 0x160407284a50442 0x3960d6816309d2 0x129458185990979 0xe405280a304a2)))) (q (q (q (w 0x16241cc81b103f2 0x151430488668073 0xe6401c84768147 0x67c18f873e8073) (w 0x89c59b8a7f0e0a 0x1fb4240899f043e 0x2252051c6950146 0x9740b440ed848e)) (q (w 0x179412381e881ef 0x30c51080a30042 0x1c41788f71166 0x3cc68c835881f7) (w 0x39471240ff8716 0x3fc42f80210213 0x27406180fb0472 0x182c05c83668187))) (q (q (w 0x1db44c4805f013a 0x30c46583191376 0xd3205cc007142e 0x17941cc82470122) (w 0x2e601080070172 0x20440488a390395 0x2464658025120e 0x24445980f3024d)) (q (w 0x1c05c802100be 0x34644da40918186 0x324058808904fa 0xd32044c0910406) (w 0x91c2c4839903ba 0x3892048c9071022 0x24445980f91592 0x232c42f80c3000e))))) (q (q (q (q (w 0x24601080250112 0x2c6044810910bd 0x3da048c0210122 0x2245d540b98406) (w 0x9f412982988113 0x24404481ad06a2 0x22601080b10042 0x8e41c5830901d5)) (q (w 0x56408380968123 0x70c26140b1821a 0x32612386608187 0x3ae18480f91075) (w 0x23c15289930b11 0xe6411482470192 0x73406140c983f6 0x12a42a385050ada))) (q (q (w 0x1af455987a90d3a 0x182c2318a7f0d86 0x1e2c3b689890446 0x265c01d871d1006) (w 0xd7c0038d430ece 0x2b601080ac8187 0x99c2bd831d09f9 0x218440b80210182)) (q (w 0x3de04480ad10e2 0x3dc05185e50191 0x1c060802110ba 0x2b4438881710c2) (w 0x30442e40c98112 0xa3405381b481ef 0x4d40dc80970382 0x132c09185e50506)))) (q (q (q (w 0x47c14481fb0652 0x8442e8c5905b6 0x32442c80c1060e 0x21c440b8861000e) (w 0xd32053c089015a 0x16242df81dd04a2 0x32601080f90732 0x91c48281b91b89)) (q (w 0x3240a385e50452 0xd7c05380c302aa 0x218443880070112 0x94c33040a7815a) (w 0xe64183802100e2 0x8401c40c3802e 0x189a061c0c30073 0x1004496867f1da6))) (q (q (w 0x91c13084a70042 0x216c06182030ad2 0x1c0568871014e 0xdf40828ada81f7) (w 0x8f43da8ab681ff 0x24a41a480ff0626 0x30c07d885906fa 0x2b4053885b0406)) (q (w 0x3ac0b08060814f 0x4a401c81f5001a 0xa4c038801680c3 0x13b4530845f154e) (w 0x3e42df834909fa 0x1840a6801783ea 0x11da056c089001a 0x84123834d0522)))))) (q (q (q (q (q (w 0x1f246ff40c38732 0x179434a81470fda 0x18430580ad0186 0x18604480a7000e) (w 0x3403080171189 0x170200bc089014e 0x18400b802101ca 0x29a00bc0a70252)) (q (w 0x186064808900ca 0x2b6101820512a5 0x233201cc1290071 0x20740a38219015a) (w 0x39403280c30bca 0x22400b80390042 0x1840538129000e 0xe649483488043))) (q (q (w 0x3a740dc805d1101 0x2b44a981630216 0x2e449481290472 0x32c1d4405d83ea) (w 0x45c3da849308a6 0x7ec11e82af0d0a 0x3fc01c805d0626 0x2c9410181531252)) (q (w 0x5c01088c511ba 0x224053800d03ea 0xe3402c4017804a 0xe612980c68043) (w 0x22c2010c1f70041 0x7bc2c440598aaa 0xe4420405d802e 0x36200bc01700ba)))) (q (q (q (w 0x23744a38d3f0042 0x65c06881208043 0x1760f280b08073 0x1a3c0988b130cd9) (w 0x17402d406188da 0x17617586cc80b7 0x2162032c2470d1d 0x80c002408983ae)) (q (w 0x29e114812c800b 0xf84058845f006d 0x1d404584f70d06 0x16c0c88100806f) (w 0x238202dc10d0116 0x241c47b882f016a 0x267c3fb87710fd6 0x3bc47f40ad8fda))) (q (q (w 0x1a5428c85e50173 0x2ab401a40ad815a 0x357442380b30187 0x16c05640c980be) (w 0x3a9a02dc8b310be 0x28c2f2824700c2 0x22cc02d88f7105e 0x1fc202dc85f120e)) (q (w 0x37c554832b162e 0x8e41c580f306b2 0xd6a02dc85f00b6 0x5a030c2111b2a) (w 0x1c02d80ad8a3a 0x152c2ee405b802e 0x37e01b88b081a3 0x396411875d0546))))) (q (q (q (q (w 0xa8c42d40fb8122 0x3e4535895310ba 0x108c0b740ff902e 0x4162a186c28203) (w 0x1bc058832f0ff1 0x1d408682c700d6 0x41e03580b080eb 0x42642c823901fd)) (q (w 0x199434d80511ab1 0x89c3f6853f0a72 0x145c34a886712f6 0x4562a188668217) (w 0x3fa07dc10b01f6 0x3ec42c8239022a 0x9c12a40fb8216 0x1043aa816507ca))) (q (q (w 0x89c30985d50e6a 0x1fdc3b8833f043e 0x2bb43f589971672 0x9e34a87ed133e) (w 0x29cc013803711c5 0x39434a87ed133e 0xe1418240ff8122 0x41a08ac8c90217)) (q (w 0x43403a82c7066e 0xcfc10c80ff022a 0x1dc41838a7315da 0x1a543f6899f0fee) (w 0x3ec300809101ca 0x2ce4641808681ff 0x21e4cb831916e2 0x8241a3831f0001)))) (q (q (q (w 0xfc5aa4001867e 0x8642d287a10076 0x265c2ea87370002 0xe1406440018fa2) (w 0x1ae40438001119a 0x1dc43e4899f01fe 0x1a543f587f70fda 0x3ec183809101ca)) (q (w 0x24440a480ee8003 0x17c13c8519049a 0x1dec1838b390146 0xcfc10c87eb0fa2) (w 0x1a543f6899f15da 0x21e6c387710a86 0x28c3b2807905e9 0x42c46640798a62))) (q (q (w 0xcfc10c808700f2 0x1fb44cf8d5115da 0xb3c3b885430d2a 0x361c4c284291946) (w 0x1ef42ab4079839e 0x5e428c80bb02ae 0x28404d857d02f6 0x267c3e08d510e06)) (q (w 0x268468987ed0fea 0xb3c3a585430d2a 0x361c4c284291946 0x204c3ae4087839e) (w 0x403c80870193 0x607d86090c06 0x1ae442e802700e9 0x1c143d080b70d3e))))))) (q (q (q (q (q (q (w 0x89c10f8d510baa 0xfcc3b8899f0432 0x1a543f587f70fda 0x218430486030c02) (w 0x2162013c109102e 0x21c051885b0156 0x44308817004e 0xc1c07d86030c12)) (q (w 0xe0c02982788003 0x241405b8165049a 0x2442013c229048e 0x9c39a80538c82) (w 0x146410c8227043e 0x1dc401d898716e2 0xd7c3fe8809132e 0x1d606d87a8804f))) (q (q (w 0xdc55e806511d5 0x25fc01bc08b0a32 0xdea013c307004e 0x9c03cc519021e) (w 0x1edc0808f48804f 0xda043c56d0b3e 0xec28c805302e2 0xd7c5b88767132e)) (q (w 0x9c2d48079004e 0x30406f40278bca 0x9c411875d116a 0x28406840278122) (w 0x328c1ed876300aa 0x265c4c287c10076 0x1ff4404880700a6 0x8a42da81050a32)))) (q (q (q (w 0x15540fd835f048e 0x14c04340379342 0x146401d8d131aa2 0x265c3e0878b1006) (w 0x133c3b3876f0e3a 0x18242d4865d16e2 0xc6401b86010c06 0x150c2f2824706be)) (q (w 0x2d8c02a403780f2 0x17740bd854b019e 0x150c11480a10136 0xb6c4154055839e) (w 0x15437b40879046 0x344c02ac3db059e 0x26143a587c11946 0x16d40828809100e))) (q (q (w 0x5e405d81568143 0x10a42ca809b02f6 0x26143a58ca31a26 0x35444d081cf0a86) (w 0x344c1f389e88137 0x1f142ee8557034e 0x15b43a287b70136 0x14646a88aed0a62)) (q (w 0x154214409b8a86 0x1d2c3e08ca31a26 0x26c4048807130a 0x1974267851900a6) (w 0x28430086030c12 0x91c18389a1010e 0x9c01b80c9039e 0x192013c5e5060e))))) (q (q (q (q (w 0x99c28c8869157a 0xde40b88610182 0x15613085e112c5 0x91c01b806590b6) (w 0x216a01bc0270bca 0x218405582db01ee 0x200c04d4087902e 0x19745b884cf0e3a)) (q (w 0x180430186090b52 0x1942f282470142 0x205c0438859006e 0x91c183802710c2) (w 0x5c00380010bca 0x8e43ab400180b6 0xde320820e804f 0x17c4db406590e2))) (q (q (w 0x89c10f873502ca 0x25d402389970432 0x19450985e50fd6 0x24844268091118a) (w 0x18d2032c30710e2 0x173c2e68507034a 0x9e41268b851b9a 0x1c443eb873b00be)) (q (w 0x87c06983e50e1e 0x11c0208219044e 0x2484426831912ea 0x265c2f2858d10e2) (w 0x10650987eb0fa2 0x23cc02080271189 0x284c3fb8985097e 0xc1c4388065006e)))) (q (q (q (w 0x9c0a188dc804f 0x5c003800110e2 0x3802000c0ad00b6 0x9e0008c8f0992) (w 0x28cc5bc8b7509f5 0x8ac55c805c806f 0x43c1bd875c8083 0x12fc28e85190112)) (q (w 0x20c43fb8059130a 0x8ac07680411426 0x2ae4013825f0992 0x600b80070002) (w 0x2e2013c19d02a9 0x182c01780418a32 0x16e28c861c80b3 0x4459805980b2))) (q (q (w 0x9bc00b8907000e 0x27ea02ec0170b4e 0x182c111831900ea 0x3bc107406580f2) (w 0x9c032884d0ca2 0x5c000826f004f 0x118c3384065800e 0x1e2c401853f0a72)) (q (w 0x218440b871d13f6 0x5340068d430632 0x156123805480eb 0x21e42d800d115d) (w 0x21c02a82b5088d 0x1a3a02ac60b00ea 0x2b244b14075921a 0x1d44b1408981f2)))))) (q (q (q (q (q (w 0x14fc02880988137 0x8943f6869d0d36 0x2074509897b10ce 0x152028c5e50c16) (w 0x17403280d50112 0x1760008017000e 0x185401b808b0b6d 0x2ae411586c90c46)) (q (w 0x2b0a032c05d0116 0x22612c83311b9e 0x21a204cc3771d4d 0x91c28c82a504da) (w 0x111c00682b50452 0x18043118615094a 0x455c822b0d92 0x5c032800700ba))) (q (q (w 0x2ae4115809e8143 0x1942d3805d0142 0xf6c19d405d802e 0x1c742f2878b014e) (w 0x8ac55c8b7112ea 0x27e03c80658446 0x12c29d801f02f5 0x283c30682ab0832)) (q (w 0x1fdc3a581cf053a 0x122431a401f9426 0x16b4126804b0b9a 0x86411282a904f2) (w 0x131c3ca87dd003e 0x1f443e489370986 0xf941f382ef05e6 0x1e3c3f587ed00be)))) (q (q (q (w 0x16342f28a13026a 0x1c02e8001039e 0x1d7445a8823002e 0xa0c51c800a803f) (w 0x8a412380a7011e 0x27c630816d003e 0x5c003805d0002 0x21a005c22b1572)) (q (w 0x111c0068065000a 0x1c02e80010016 0x21c400688c48017 0x1c005802700aa) (w 0x166a005c001002e 0x5ac0fe401f95d2 0x68405d8056804f 0x5e40bd803f1bfe))) (q (q (w 0xa9c3e8874b0f92 0x1fdc3f6821d044a 0x284c09a829d0fd6 0x1562f2858d039e) (w 0x130406781a102e9 0x188c30a8793006e 0x16b4364804b08aa 0x1d2c3e48541007e)) (q (w 0xbc417980550fa2 0x1fdc3f68225054e 0xa743c781350fd6 0x73c2c685e51426) (w 0x4f40dd84b2806f 0x6f404b8075069a 0x91c05382a5038a 0x12e1158ab90452))))) (q (q (q (q (w 0x12c01b86010d91 0x2a01bcab90456 0x14406a404b8aa2 0x144123809a80a3) (w 0x17400080370096 0x2e00b80070016 0x380201bc02f00b5 0x22cc01b86010456)) (q (w 0x1c00b80010016 0xa1c0b686cc806f 0x71415281bd012e 0xdc1148247014e) (w 0x1740008ab90456 0xdc02c8906806f 0x400b80071166 0x2c4ea40018016))) (q (q (w 0x32bc0134037802e 0x3cc5258a3b1b26 0x2013c38b00be 0x2c00b85a7006e) (w 0x8dc00f84408003 0x81c3af400b8622 0x17c72f862a806f 0x85401b84a08097)) (q (w 0x8fc44486270966 0x173c234804b0786 0x179457787c70fa2 0x1b414c86010bea) (w 0x86421d82530cb6 0x166c556824d03be 0x82c0058d5d003e 0x4fc2c68311046e)))) (q (q (q (w 0x5c000805f071a 0xf406e400b800e 0xd2c21e401f8502 0x49200fc01f0876) (w 0x23c21f82a10362 0x8dc0fd826b05ca 0x39c0f88e34806f 0x216c01786011732)) (q (w 0x2ae437f80050622 0x5c00584470a3a 0x352002c001000e 0x1c00284470ad2) (w 0x372002c00b002e 0x147416f402f83d6 0x400280170016 0x10ec0178442807b))) (q (q (w 0x10f2025c2d3005f 0xc3c4b380dd03b6 0x12e16983870096 0x8bc5ca8b471ae1) (w 0x13dc3e8829f00fe 0x1b0c10384e90ffa 0x21c4305854312c6 0x8dc02585e50b1a)) (q (w 0x2c00080170a3a 0x16003803d000a 0x2e12383110029 0x3f2002c0050002) (w 0xf65fd8a9d05fa 0x52025c38701e6 0x200ac2470616 0x19a028c005018a))))))))) (q (q (q (q (q (q (q (w 0x180402f820b03fe 0x1db44c4800b15de 0x108402788f31612 0x8dc09f838d0616) (w 0x23140008007000a 0x864182400b80a2 0x2c438804f871a 0x4002805110e2)) (q (w 0x4ca005c0170a3a 0x29405481850bf2 0x110c13580dd00d2 0xc2c1c383bf02b6) (w 0x14600082370472 0xba005c0050016 0xbe11b80810616 0x400385e50029))) (q (q (w 0xe340004055800a 0x33c4d2826680af 0x19dc0f580b080b3 0x20411b80370086) (w 0x267c05a885d04d6 0x1fac3fb87ed0ee2 0x218440b830b0d2a 0x1c02a805710b2)) (q (w 0x5c0058001000a 0xbe0028001005e 0x216443088170145 0x40038055071a) (w 0x28a01bc00b005e 0x19a021c0150bca 0x542cd82e90572 0x7c02f820b1aba)))) (q (q (q (w 0x4fc1858421046e 0x10a00ac001000a 0x5442c881710c2 0x4003802f006e) (w 0x1fa2000c00b000a 0xe7a005c0e101e2 0x1474000401582fe 0x3e404a4001802e)) (q (w 0x140288000802f 0x16299818c8003 0x13448380990049 0x1dc44dd401f8002) (w 0x1c2f286950fee 0x7e00f813f005a 0x92c41481130fc9 0x12745aa805f0112))) (q (q (w 0x134020402d870a 0x7c046802f8002 0xc441c681ca806f 0xdc0128907041a) (w 0x7e000804d003e 0x401bc51d01d1 0xb5437f86d08087 0x10c14e860100ee)) (q (w 0x179400f80010446 0x1ec4834051800e 0x40268051004a 0x10c00480d480a3) (w 0x26028801f0002 0x40268173120d 0x260288009004a 0x161a980050ae9))))) (q (q (q (q (w 0x88c1d2882d068d 0x453b88090ee2 0x26004801f800e 0x231437f82d518c1) (w 0x24000804d1166 0x1464087844680a3 0x24aa02ac6b702aa 0x23402a405789b6)) (q (w 0x24223800900a2 0xb411a815480bb 0x253c016c0070bca 0x1c30586b70002) (w 0x1740288009088e 0x1c2f2802e8013 0x1c111882f0206 0x3572017c001009a))) (q (q (w 0xe3401e862b0062 0x1794018c05f0622 0x20f40814051800e 0x33c28c837b02ee) (w 0x1a543fb8771068e 0x1dc44dd83170632 0x88c02886950fee 0xe42017c02f000e)) (q (w 0x1fb43b887c91612 0x4c2f286950fee 0x88c017803701aa 0xda017c001000e) (w 0x20e41bd81430462 0x2e44404877116e2 0xbc00382230002 0x38c049402f8012)))) (q (q (q (w 0x1a543f5899709c6 0x22cc46280130bca 0x40948007009a 0x4fc4574013805e) (w 0x402688b30026 0x4e0178447005e 0x402a82710061 0xbc009836f000e)) (q (w 0xfec01c80208027 0x63c42483db12fa 0xc441c6802511ba 0x274004813f0306) (w 0x7c0098001009a 0x180457781728043 0x262411180070336 0x36400385830eda))) (q (q (w 0x4c000804d013a 0x2600f80210012 0x200c3f7802d0d29 0x401288c514ee) (w 0x4c0048447000e 0x1c13880008013 0x7e01a84f88027 0x24000826f006d)) (q (w 0x2aa44f1801e8043 0xb4c1c38b8f045e 0x7e004802101f2 0x241c0748369004d) (w 0x40268009003e 0x44467f8d5c8043 0x14644a3805f028a 0x134476887101e6)))))) (q (q (q (q (q (w 0x2a9a013c3110002 0xb7c2b789e3053e 0x8401383c31766 0x24000804d11da) (w 0x96c00040218a3a 0x27cc03182e0804f 0xa7c066885b07e2 0x34cc5bd885d019e)) (q (w 0x16b410c8455142a 0x1794577803f1bfe 0x1df42a1860b0b1a 0x1d2c3fe89e10fa2) (w 0x2e4440187cb1012 0xc441c380070002 0x12c5648868805b 0xb44c5829f0a32))) (q (q (w 0x7c010851d004e 0x34b4160401f8012 0x162423b8b0303c6 0x31c0cd88890be6) (w 0x83401280010732 0x13404e8021803e 0x1f7a013c01f0002 0x17c4898a7708aa)) (q (w 0x9c305801f0002 0x1c2f2858d000e 0xb400f82c4805b 0x8400080e90012) (w 0x4e0098026805b 0x2407c83970691 0x45c19c402f8026 0x26147128b4f07b6)))) (q (q (q (w 0x14340178a771012 0x182c00f80090026 0x9c000802d000e 0xcc01e40098042) (w 0x4e50b8819017e 0x20a00fc6411179 0x861df8095070e 0x1e7c23b84310b81)) (q (w 0x2410683990336 0x8d40128871004a 0x9e000804d013a 0x1b54407899f1601) (w 0x159430086310a96 0x9c34c819b018e 0x1caa016c20d0002 0xe5436c814f02a2))) (q (q (w 0x1df44f087e10346 0x102c14582ec805f 0x27444a884788063 0x1c412e80308067) (w 0x1b64318854b0006 0x434c800903a2 0x113c11682168007 0x9341bc802b023a)) (q (w 0x1b7c01984690b9e 0xcbc086800307b6 0x2f43e889e111c2 0x22cc05186950fd6) (w 0x2418388f7105e 0x163434883990002 0xe003850d0bca 0xc015c00d0b95))))) (q (q (q (q (w 0xe00080e9004a 0x13a4001823905cd 0x389407440038012 0x9c01680010006) (w 0x3405584468007 0xb407480090006 0xc6415940038002 0x1a543f587d1007e)) (q (w 0x1c2f280010b1a 0xba018c8cb11ee 0xbe34c83f10642 0x215c3f885df0465) (w 0x59c08c802f11c2 0x232c01888b30472 0x13a427f8009060e 0x1fb43e487eb0b1a))) (q (q (w 0x1c28685e50d2a 0x9d4533402f8002 0xbc0158119169e 0x1fdc3f68985133e) (w 0x9428685e50d2a 0x241838699000e 0x4d2017c00101d2 0x7244cf827514ce)) (q (w 0xac34a81190fda 0x1c01280090bca 0x3a2019c0010d32 0x7845a7402b8056) (w 0xac16d811914ce 0xc0178e250066 0xc1c01280e90732 0x9c000802d0012)))) (q (q (q (w 0x211c06189128007 0xc1c1c2805f060a 0x314a012c0030012 0x22340118e491476) (w 0x418388b30062 0x244c22c80091026 0x347413c402b80be 0x283c34a82190fd6)) (q (w 0x317a017c58d0bca 0x30445887ab1476 0x11643ae88b51046 0xbc446844d01c2) (w 0x1154012802b1026 0x9c016828508d2 0x117c0048307000e 0x96001805f1226))) (q (q (w 0x940118a3b0e11 0xbc446844d01c2 0x11a422a845908be 0xc02f82851226) (w 0x40038307005a 0x1acc0da40038012 0xe245148ecc8047 0x22f2012c3bf01e6)) (q (w 0x57c71a40138026 0x2af456e82ba804f 0x400281db03d6 0x1600480810006) (w 0x9e03980270319 0xc28c800510d1 0x1642c98f42800b 0x216400280cf04ce))))))) (q (q (q (q (q (q (w 0x5c046887110b6 0x1600180010012 0x22c2ad81a90489 0x2bc0e3402b8012) (w 0x6fc4348e35096a 0x107409b86cf0a32 0x1c00286b70056 0x2404080030002)) (q (w 0xdd4065800e800b 0x20fc4fa84330ff6 0x1141c78029045a 0xe041308195010a) (w 0x24040813f0616 0x2292002c005093a 0x8ec03587fb066e 0xa3c01182bf0586))) (q (q (w 0x20425186170d66 0x5fc3cc400f8616 0x25c4be828b073e 0x3c01381db03d6) (w 0x1fb442e82670f92 0x21641858695017a 0x205c43885e5002e 0x16340048081011a)) (q (w 0x160008005000e 0x24002808d15c9 0xa2c00a82c2800b 0x7ac17c897d012e) (w 0xa007c08103b6 0x1600280158a3a 0x1c30182ad0919 0x14fc29c80010d32)))) (q (q (q (w 0x14c43040178006 0x8e00185190a3a 0x54430808b00ad 0x140048081001e) (w 0x3c64f89b0801f 0x401185e50c02 0x37fa007c007000a 0x8c2f2800f0e3e)) (q (w 0x2182007c007000a 0x9e001813f0a3a 0x241a002c005001e 0x7a007c001009a) (w 0xc00480910a32 0x2dc459081d0803f 0x3bc46a402987d2 0x18c428c80b90052))) (q (q (w 0xc1688009112a 0x18042d4800f0002 0x5c5f14029800e 0x1dc43e4899f0076) (w 0x1fac3fb87ed132e 0x7c01480178d2a 0x3c000801501d2 0x1040014029800a)) (q (w 0xec00e80788057 0x2c043fe8809132e 0x3c01580030002 0x1400a80e9003e) (w 0xb1a00ec0290002 0xc2411c806100de 0x244598a2101f2 0x196a00fc0050c02))))) (q (q (q (q (w 0xfa44f081d10c62 0xc1c50988af0fd6 0xb44004801f0122 0x1c300801d0006) (w 0x1400a80e9001e 0x179400080170002 0x140078007003a 0x2cc69887ec802f)) (q (w 0x540748695025e 0x4002800f0006 0x1c00e85e50b1a 0x19f4075400f802e) (w 0x6c26488b30d9e 0x1adc175804d109e 0x140048001001e 0x5e07a875c801f))) (q (q (w 0xda00ec5190005 0xd7c00085190c3a 0x7e00780050006 0x3a41af80790005) (w 0xd6a006c01f001a 0x8e407c8309064e 0x12400280091166 0x7e0008003001e)) (q (w 0x2400f835f002d 0x10c0014017801e 0x3400b401f800a 0x3600780050002) (w 0x3e00f80090121 0x22d406b831900f1 0x23dc026801f001e 0x1400684490896)))) (q (q (q (w 0x160018001000e 0x216404a898b053d 0x3600180090a3a 0x1a543f6899f1721) (w 0xc00080050bca 0x401b800d000e 0x84462400d8006 0x36004800d120e)) (q (w 0x3400a82df10b1 0x360008003006e 0x27840a58abd0e51 0x21a44f385e509d2) (w 0x146418c86990146 0x5442d8871102e 0xc0008005000e 0x107400d8010801f))) (q (q (w 0x34004800f002a 0x3e0018001006e 0x21c440b81890145 0x14003851d12c6) (w 0x18f44b140118006 0xdc00180110a3a 0x340018001001e 0x283c00589ec801b)) (q (w 0x4c6ae8219045a 0x22f42748007071a 0x146400480250616 0x204a005c00d0006) (w 0x3400588b30012 0x251c027870c8017 0x146400280090c82 0x1f2007c0010006)))))) (q (q (q (q (w 0x2e44185838d1412 0x179434a87ed133e 0x1c0028009001e 0xc1bd80030002) (w 0x2c2416e8046801f 0x1dc43f583190012 0x4600086950fee 0x340048733001d)) (q (w 0x1794077400f8016 0x3400280070146 0x1f3a009c8ff105e 0x179432040178012) (w 0x241c00b88e10022 0x232c28c88ff0026 0x1c005800f105e 0x32005c00d0006))) (q (q (w 0xd7c02d800b027e 0x2e00680030016 0x1340028e1d0005 0x2d8407440058002) (w 0x1446a84210a3a 0xd8c0008003003a 0x7408780050006 0x4210851d01d2)) (q (w 0x8c00540038006 0xadc75a40058006 0x179434a87eb193e 0x9445a8319000a) (w 0x24466801510c2 0x2c47b8001000e 0x2c47b80270006 0xe0e980018006)))) (q (w 0x2002cb1b0001 0x144b140018032 0x10006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h100 h106 h110 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u120 (R u100 (R u84 Z2692 84) 100) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2391772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,Z811,Z1584,Z2753⟩,⟨⟨(R u7 Z316 7),Z3967,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2943 121)⟩,⟨⟨Z496,Z4072,Z496,Z496⟩,(R u120 Z1217 120),(R u44 Z2171 44),Z3306⟩,⟨Z681,(R u84 Z1425 84),(R (R Z2483 u108 108) u110 110),Z3593⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,Z881,Z1606,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z344 7),Z4007,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1077,(R u101 Z1899 101),(R u57 Z3116 57)⟩,⟨⟨Z540,Z4099,Z540,Z540⟩,(R u57 Z1248 57),Z2276,Z3336⟩,⟨(R u7 Z719 7),Z1495,Z2545,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z905 84),Z1657,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z398 1),Z4028,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1125,(R u37 (R u7 Z1971 7) 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z594 u108 108),Z4140,(R Z594 u108 108),(R Z594 u108 108)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2344,Z3443⟩,⟨Z758,Z1538,(R Z2592 u122 122),Z3762⟩⟩,⟨⟨⟨Z247,Z3946,Z247,Z247⟩,(R u84 Z952 84),(R u100 Z1754 100),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u106 Z470 106),Z4050,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u71 Z1167 71),(R u120 Z2057 120),Z3247⟩,⟨Z637,Z1358,Z2414,Z3546⟩,⟨Z791,Z1556,(R Z2645 u116 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),Z1589,Z2770⟩,⟨⟨(R u71 Z321 71),Z3973,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1046 u5 5),(R u37 Z1876 37),(R u121 Z3037 121)⟩,⟨⟨Z515,Z4078,Z515,Z515⟩,Z1222,(R Z2196 u59 59),Z3318⟩,⟨Z699,Z1432,(R (R Z2487 u108 108) u110 110),Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z885 u20 20),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2797⟩,⟨⟨(R u71 Z365 71),Z4012,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1089,(R u37 Z1910 37),(R u121 Z3137 121)⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,(R u121 Z1268 121),(R u37 Z2285 37),Z3352⟩,⟨(R u7 Z725 7),Z1499,Z2554,Z3706⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,Z910,(R u37 (R u1 Z1677 1) 37),Z2850⟩,⟨⟨(R u65 Z422 65),Z4034,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1129,(R u101 (R u71 Z1997 71) 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R Z598 u108 108),Z4146,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1317,(R Z2354 u42 42),Z3456⟩,⟨Z770,Z1542,Z2607,Z3776⟩⟩,⟨⟨⟨Z285,Z3952,Z285,Z285⟩,Z969,Z1765,(R u57 Z2925 57)⟩,⟨⟨Z477,Z4055,Z477,Z477⟩,(R u71 Z1174 71),(R u121 (R u106 Z2093 106) 121),Z3260⟩,⟨(R Z647 u69 69),(R (R Z1366 u28 28) u59 59),Z2424,Z3564⟩,⟨Z797,Z1560,(R u37 Z2703 37),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z853 65),Z1594,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z330 71),Z3979,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1060,(R u37 (R Z1888 u5 5) 37),(R u121 Z3041 121)⟩,⟨⟨Z523,Z4087,Z523,Z523⟩,(R u120 (R u84 Z1226 84) 120),(R Z2219 u108 108),Z3323⟩,⟨(R Z703 u110 110),Z1447,(R u121 Z2519 121),Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3910,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z894 84),Z1639,Z2806⟩,⟨⟨(R u71 Z369 71),Z4018,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1109,(R u101 Z1932 101),(R u121 Z3144 121)⟩,⟨⟨(R Z567 u28 28),Z4120,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1276 121),(R u101 Z2316 101),Z3388⟩,⟨(R u71 Z740 71),Z1530,(R Z2565 u58 58),Z3732⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3937,(R u100 Z180 100),(R u100 Z180 100)⟩,Z935,(R u101 (R u65 Z1703 65) 101),(R u120 Z2895 120)⟩,⟨⟨Z443,Z4039,Z443,Z443⟩,(R u7 Z1139 7),(R u100 Z2048 100),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z609,Z4152,Z609,Z609⟩,Z1328,Z2392,Z3495⟩,⟨Z775,Z1546,(R Z2620 u59 59),Z3784⟩⟩,⟨⟨⟨Z292,Z3958,Z292,Z292⟩,(R u84 Z1004 84),(R u100 Z1845 100),(R u121 Z2935 121)⟩,⟨⟨(R u106 Z481 106),Z4060,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1184,(R u121 Z2106 121),(R u120 Z3292 120)⟩,⟨Z656,Z1389,Z2433,Z3570⟩,⟨Z801,Z1566,(R u37 Z2716 37),Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,Z864,Z1600,Z2786⟩,⟨⟨Z334,Z4002,Z334,Z334⟩,(R Z1072 u69 69),(R u101 Z1892 101),(R u57 Z3106 57)⟩,⟨⟨Z531,Z4091,Z531,Z531⟩,(R u57 Z1239 57),(R u60 (R u44 Z2229 44) 60),Z3328⟩,⟨(R u7 Z710 7),Z1485,(R u121 Z2532 121),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z901 84),Z1653,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z389 1),Z4023,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1120,(R u101 Z1938 101),Z3166⟩,⟨⟨Z578,Z4128,Z578,Z578⟩,Z1282,Z2332,Z3424⟩,⟨(R u71 Z748 71),Z1534,Z2586,Z3753⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3942,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z945 84),(R u106 (R u100 Z1749 100) 106),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z457,Z4044,Z457,Z457⟩,(R u7 Z1148 7),(R u120 Z2053 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z628,Z4160,Z628,Z628⟩,(R Z1338 u122 122),Z2408,Z3519⟩,⟨Z785,Z1552,(R Z2641 u116 116),Z3823⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3963,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R u84 Z1019 84) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2939 121)⟩,⟨⟨(R u106 Z485 106),Z4066,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1210,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u120 Z3299 120)⟩,⟨(R Z676 u30 30),Z1393,(R u44 Z2442 44),Z3578⟩,⟨Z805,Z1580,(R u101 Z2736 101),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3876,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z814 1),Z1585,Z2758⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3969,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1025,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2944 121)⟩,⟨⟨Z499,Z4073,Z499,Z499⟩,(R u84 Z1219 84),(R u44 Z2177 44),(R u120 Z3310 120)⟩,⟨Z683,Z1426,(R (R Z2484 u108 108) u110 110),Z3596⟩⟩,⟨⟨⟨Z61,Z3903,Z61,Z61⟩,Z882,Z1614,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z361 71),Z4009,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1080,(R u101 Z1901 101),(R u57 Z3118 57)⟩,⟨⟨Z541,Z4100,Z541,Z541⟩,(R u57 Z1251 57),(R u37 Z2278 37),Z3337⟩,⟨(R u7 Z720 7),Z1496,Z2547,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z906 84),Z1658,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z415 65),Z4029,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1126,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z595 u108 108),Z4141,(R Z595 u108 108),(R Z595 u108 108)⟩,(R (R Z1312 u28 28) u58 58),Z2345,Z3445⟩,⟨Z761,Z1539,(R (R Z2593 u116 116) u122 122),Z3763⟩⟩,⟨⟨⟨Z261,Z3947,Z261,Z261⟩,Z954,(R u106 Z1755 106),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,(R u71 Z1169 71),(R u57 Z2076 57),Z3257⟩,⟨Z641,(R (R Z1363 u28 28) u59 59),Z2415,Z3547⟩,⟨Z794,Z1557,Z2646,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z843 65),Z1590,Z2771⟩,⟨⟨(R u71 Z322 71),Z3974,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1051,(R u37 Z1879 37),(R u121 Z3038 121)⟩,⟨⟨Z519,Z4082,Z519,Z519⟩,(R u120 Z1223 120),Z2214,Z3319⟩,⟨(R Z700 u110 110),(R u84 Z1434 84),Z2488,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z887 u20 20),Z1635,Z2798⟩,⟨⟨(R u71 Z366 71),Z4015,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1092,(R u37 Z1911 37),(R u121 Z3138 121)⟩,⟨⟨(R u44 Z550 44),Z4117,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u121 Z1270 121),(R u37 Z2287 37),Z3382⟩,⟨(R u71 Z733 71),Z1527,Z2560,Z3722⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3930,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z915,(R u37 (R u1 Z1678 1) 37),Z2858⟩,⟨⟨(R u65 Z424 65),Z4035,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1999 71) 101),(R Z3206 u122 122)⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,Z1319,Z2382,Z3458⟩,⟨Z771,Z1543,(R Z2615 u59 59),Z3778⟩⟩,⟨⟨⟨Z287,Z3953,Z287,Z287⟩,(R u84 Z997 84),(R Z1787 u36 36),(R u57 Z2927 57)⟩,⟨⟨Z478,Z4057,Z478,Z478⟩,(R u71 Z1175 71),(R u121 (R u106 Z2096 106) 121),Z3261⟩,⟨(R Z651 u69 69),Z1374,Z2427,Z3566⟩,⟨Z798,Z1562,(R u37 Z2710 37),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z854 65),Z1595,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z331 71),Z3999,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1062,(R u101 Z1889 101),(R Z3050 u124 124)⟩,⟨⟨Z525,Z4088,Z525,Z525⟩,(R u120 (R u84 Z1227 84) 120),(R Z2220 u108 108),Z3324⟩,⟨(R Z704 u110 110),(R Z1469 u30 30),(R u121 Z2523 121),Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3911,(R u65 Z70 65),(R u65 Z70 65)⟩,Z895,Z1642,Z2824⟩,⟨⟨(R u71 Z370 71),Z4019,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1110,(R u101 Z1934 101),(R u121 Z3149 121)⟩,⟨⟨Z573,Z4121,Z573,Z573⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3390⟩,⟨(R u71 Z742 71),Z1531,(R Z2566 u58 58),Z3745⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3938,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z938 u20 20),(R u101 (R u65 Z1704 65) 101),(R u120 Z2899 120)⟩,⟨⟨Z446,Z4040,Z446,Z446⟩,(R u7 Z1141 7),(R u120 (R u100 Z2049 100) 120),Z3211⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,Z1331,Z2394,Z3500⟩,⟨Z777,Z1547,Z2632,Z3810⟩⟩,⟨⟨⟨Z293,Z3959,Z293,Z293⟩,(R u84 Z1008 84),(R u100 Z1848 100),(R u121 Z2936 121)⟩,⟨⟨(R u106 Z482 106),Z4063,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1196,(R u121 Z2109 121),Z3293⟩,⟨Z665,Z1390,Z2434,Z3572⟩,⟨Z802,Z1568,(R u101 Z2729 101),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3897,(R u1 Z41 1),(R u1 Z41 1)⟩,Z869,Z1603,Z2788⟩,⟨⟨(R u7 Z337 7),Z4003,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1073 u69 69),(R u101 Z1895 101),(R u57 Z3110 57)⟩,⟨⟨Z532,Z4092,Z532,Z532⟩,(R u57 Z1242 57),(R u60 (R u44 Z2233 44) 60),Z3331⟩,⟨(R u7 Z713 7),Z1487,Z2537,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z902 84),Z1654,(R u120 Z2834 120)⟩,⟨⟨(R u1 Z392 1),Z4024,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1121,(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z583,Z4129,Z583,Z583⟩,Z1288,Z2333,Z3427⟩,⟨(R u71 Z749 71),Z1535,(R (R Z2588 u116 116) u122 122),Z3756⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3943,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u84 Z947 84),(R u100 Z1750 100),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R Z462 u42 42),Z4045,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u7 Z1149 7),(R u120 (R u100 Z2054 100) 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z629,Z4161,Z629,Z629⟩,(R Z1339 u122 122),Z2409,Z3524⟩,⟨Z787,Z1553,(R Z2642 u116 116),Z3824⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3964,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u84 Z1020 84) u116 116),(R (R u100 Z1866 100) u108 108),(R u121 Z2940 121)⟩,⟨⟨(R u106 Z486 106),Z4068,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u120 Z1212 120),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3300⟩,⟨(R Z678 u30 30),Z1421,(R u44 Z2448 44),Z3579⟩,⟨Z806,Z1581,(R u101 Z2742 101),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z817 1),Z1586,Z2760⟩,⟨⟨(R u71 Z319 71),Z3970,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1028,(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,(R u84 Z1220 84),Z2183,(R Z3313 u124 124)⟩,⟨Z689,(R u84 Z1428 84),(R Z2485 u110 110),Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3904,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z362 71),Z4010,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1083,(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121)⟩,⟨⟨Z544,Z4101,Z544,Z544⟩,(R u57 Z1253 57),(R u37 Z2281 37),Z3339⟩,⟨(R u7 Z722 7),Z1497,Z2548,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z907,(R u37 (R u1 Z1666 1) 37),Z2843⟩,⟨⟨(R u65 Z418 65),Z4032,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1127,(R u37 (R u7 Z1974 7) 37),Z3193⟩,⟨⟨(R Z596 u108 108),Z4142,(R Z596 u108 108),(R Z596 u108 108)⟩,(R (R Z1313 u30 30) u58 58),Z2349,Z3449⟩,⟨Z764,Z1540,Z2594,Z3764⟩⟩,⟨⟨⟨Z264,Z3949,Z264,Z264⟩,Z958,(R u106 Z1756 106),(R u57 Z2923 57)⟩,⟨⟨(R u106 Z473 106),Z4052,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u71 Z1171 71),(R u57 Z2080 57),Z3258⟩,⟨Z644,(R (R Z1364 u28 28) u59 59),Z2418,Z3551⟩,⟨Z795,Z1558,(R u60 Z2649 60),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z847 65),Z1591,Z2772⟩,⟨⟨(R u71 Z327 71),Z3975,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1054,(R u37 Z1880 37),(R u121 Z3039 121)⟩,⟨⟨Z520,Z4083,Z520,Z520⟩,(R u120 Z1224 120),(R Z2217 u108 108),Z3321⟩,⟨(R Z701 u110 110),(R u84 Z1437 84),(R u57 Z2490 57),Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3908,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z891 84),Z1636,Z2799⟩,⟨⟨(R u71 Z367 71),Z4016,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1098 u30 30),(R u37 Z1913 37),(R u121 Z3142 121)⟩,⟨⟨(R u44 Z553 44),Z4118,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u121 Z1271 121),(R u37 Z2291 37),Z3384⟩,⟨(R u71 Z736 71),Z1528,(R Z2562 u58 58),Z3726⟩⟩,⟨⟨⟨Z178,Z3935,Z178,Z178⟩,Z917,(R u101 (R u65 Z1692 65) 101),(R u120 Z2887 120)⟩,⟨⟨Z436,Z4036,Z436,Z436⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z602,Z4148,Z602,Z602⟩,Z1320,Z2385,Z3469⟩,⟨Z772,Z1544,(R Z2616 u59 59),Z3780⟩⟩,⟨⟨⟨Z288,Z3954,Z288,Z288⟩,(R u84 Z998 84),(R u100 Z1799 100),(R u57 Z2928 57)⟩,⟨⟨(R u106 Z479 106),Z4058,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1177,(R u121 (R u106 Z2100 106) 121),Z3262⟩,⟨Z652,Z1387,Z2430,Z3568⟩,⟨Z799,Z1563,(R u37 Z2712 37),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z856 65),Z1597,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z332 71),Z4000,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,(R u101 Z1890 101),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z526,Z4089,Z526,Z526⟩,(R u120 Z1228 120),(R Z2221 u108 108),Z3325⟩,⟨Z705,(R Z1470 u30 30),(R u121 Z2525 121),Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,Z1644,(R Z2829 u56 56)⟩,⟨⟨Z386,Z4020,Z386,Z386⟩,Z1111,(R u101 Z1935 101),(R u121 Z3150 121)⟩,⟨⟨Z574,Z4122,Z574,Z574⟩,(R u121 Z1279 121),(R u101 Z2320 101),Z3412⟩,⟨(R u71 Z745 71),Z1532,(R Z2567 u58 58),Z3746⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3939,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z940 u20 20),Z1712,(R u120 Z2900 120)⟩,⟨⟨Z452,Z4042,Z452,Z452⟩,(R u7 Z1145 7),(R u120 Z2051 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4156,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1336 u122 122),Z2401,Z3501⟩,⟨Z778,Z1550,Z2637,Z3820⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3961,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1017 84),(R u100 Z1851 100),(R u121 Z2937 121)⟩,⟨⟨Z483,Z4064,Z483,Z483⟩,(R (R Z1205 u20 20) u56 56),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3294⟩,⟨(R Z673 u30 30),Z1391,Z2435,Z3574⟩,⟨Z803,Z1569,(R u101 Z2732 101),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3898,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,Z1604,(R u120 Z2790 120)⟩,⟨⟨(R u7 Z340 7),Z4004,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),(R u101 Z1896 101),(R u57 Z3111 57)⟩,⟨⟨Z535,Z4093,Z535,Z535⟩,(R u57 Z1244 57),(R u60 (R u44 Z2242 44) 60),Z3333⟩,⟨(R u7 Z714 7),Z1490,Z2541,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3923,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z903 84),Z1655,(R u120 Z2836 120)⟩,⟨⟨(R u1 Z395 1),Z4026,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1123,(R Z1957 u110 110),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z584,Z4130,Z584,Z584⟩,Z1296,Z2339,Z3433⟩,⟨(R u71 Z751 71),Z1536,(R (R Z2589 u116 116) u122 122),Z3757⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3944,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u84 Z948 84),(R u106 (R u100 Z1752 100) 106),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z467,Z4048,Z467,Z467⟩,(R u71 Z1163 71),(R u100 Z2055 100),(R Z3237 u59 59)⟩,⟨⟨Z631,Z4167,Z631,Z631⟩,(R Z1340 u122 122),Z2411,Z3531⟩,⟨Z788,Z1554,(R Z2643 u116 116),Z3825⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3965,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u84 Z1021 84) u116 116),(R (R u100 Z1867 100) u116 116),(R u121 Z2941 121)⟩,⟨⟨Z487,Z4069,Z487,Z487⟩,(R u84 Z1213 84),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R u120 Z3304 120)⟩,⟨Z679,(R u84 Z1422 84),(R Z2459 u64 64),Z3589⟩,⟨Z808,Z1582,(R u101 Z2745 101),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z823 1),Z1588,Z2762⟩,⟨⟨(R u71 Z320 71),Z3972,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,(R u37 Z1875 37),(R u121 Z3036 121)⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,(R u120 (R u84 Z1221 84) 120),Z2185,Z3317⟩,⟨Z690,(R u84 Z1431 84),(R Z2486 u108 108),Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z884,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2795 120)⟩,⟨⟨(R u71 Z364 71),Z4011,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1088,Z1905,(R u121 Z3136 121)⟩,⟨⟨Z545,Z4102,Z545,Z545⟩,(R u121 Z1265 121),(R u37 Z2284 37),Z3351⟩,⟨(R u7 Z723 7),Z1498,Z2553,Z3699⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z909,(R u37 (R u1 Z1672 1) 37),Z2847⟩,⟨⟨(R u65 Z421 65),Z4033,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1128,(R u101 (R u71 Z1988 71) 101),Z3199⟩,⟨⟨(R Z597 u108 108),Z4145,(R Z597 u108 108),(R Z597 u108 108)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2351 u42 42),Z3452⟩,⟨Z768,Z1541,Z2601,Z3775⟩⟩,⟨⟨⟨Z284,Z3950,Z284,Z284⟩,Z961,(R u106 Z1758 106),(R u57 Z2924 57)⟩,⟨⟨(R u106 Z476 106),Z4054,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u71 Z1172 71),(R Z2086 u42 42),Z3259⟩,⟨(R Z646 u69 69),(R (R Z1365 u28 28) u59 59),Z2420,Z3563⟩,⟨Z796,Z1559,Z2700,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z849 65),Z1592,Z2773⟩,⟨⟨(R u71 Z328 71),Z3978,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1058,(R u37 Z1885 37),(R u121 Z3040 121)⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,(R u84 Z1225 84),(R Z2218 u108 108),Z3322⟩,⟨(R Z702 u110 110),(R Z1443 u124 124),(R u121 Z2516 121),Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z892 84),Z1637,Z2804⟩,⟨⟨(R u71 Z368 71),Z4017,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1104,(R u37 Z1915 37),(R u121 Z3143 121)⟩,⟨⟨(R u44 Z559 44),Z4119,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u121 Z1274 121),(R u101 Z2313 101),Z3385⟩,⟨(R u71 Z739 71),Z1529,(R Z2563 u58 58),Z3727⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3936,(R u84 Z179 84),(R u84 Z179 84)⟩,Z932,(R u101 (R u65 Z1698 65) 101),(R u120 Z2888 120)⟩,⟨⟨Z440,Z4037,Z440,Z440⟩,(R u7 Z1137 7),Z2011,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,Z1326,Z2388,Z3488⟩,⟨Z774,Z1545,(R Z2618 u59 59),Z3783⟩⟩,⟨⟨⟨Z290,Z3955,Z290,Z290⟩,(R u84 Z1002 84),Z1817,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z480,Z4059,Z480,Z480⟩,Z1182,(R u121 Z2102 121),Z3263⟩,⟨Z653,Z1388,Z2432,Z3569⟩,⟨Z800,Z1565,(R u37 Z2714 37),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z859,Z1598,(R u120 Z2783 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4001,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1070 u69 69),(R u101 Z1891 101),Z3105⟩,⟨⟨Z529,Z4090,Z529,Z529⟩,Z1235,Z2222,Z3327⟩,⟨(R u7 Z707 7),(R Z1472 u30 30),(R u121 Z2529 121),Z3644⟩⟩,⟨⟨⟨Z87,Z3918,Z87,Z87⟩,Z899,Z1646,(R Z2830 u56 56)⟩,⟨⟨Z387,Z4021,Z387,Z387⟩,Z1117,(R u101 Z1937 101),Z3158⟩,⟨⟨Z575,Z4123,Z575,Z575⟩,(R u121 Z1280 121),(R Z2325 u110 110),Z3415⟩,⟨(R u71 Z746 71),Z1533,Z2577,Z3752⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3941,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u84 Z944 84),(R (R Z1734 u36 36) u42 42),(R u120 Z2901 120)⟩,⟨⟨Z454,Z4043,Z454,Z454⟩,(R u7 Z1146 7),Z2052,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4157,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1337 u122 122),Z2404,Z3506⟩,⟨Z780,Z1551,Z2639,Z3821⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3962,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1018 84) u116 116),(R u100 Z1857 100),(R u121 Z2938 121)⟩,⟨⟨(R u106 Z484 106),Z4065,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u84 Z1209 84),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R u120 Z3298 120)⟩,⟨(R Z675 u30 30),Z1392,(R u44 Z2436 44),Z3575⟩,⟨Z804,Z1571,(R u101 Z2734 101),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,Z873,Z1605,(R u120 Z2791 120)⟩,⟨⟨(R u7 Z342 7),Z4006,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1076,(R u101 Z1898 101),(R u57 Z3112 57)⟩,⟨⟨Z538,Z4094,Z538,Z538⟩,(R u57 Z1245 57),(R u44 (R (R Z2245 u36 36) u42 42) 44),Z3335⟩,⟨(R u7 Z716 7),Z1494,Z2542,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3924,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z904 84),Z1656,(R u120 Z2837 120)⟩,⟨⟨(R u1 Z396 1),Z4027,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1124,Z1958,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z593,Z4131,Z593,Z593⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2343,Z3439⟩,⟨Z754,Z1537,(R (R Z2591 u116 116) u122 122),Z3759⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3945,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u84 Z950 84),(R u106 (R u100 Z1753 100) 106),(R u120 Z2909 120)⟩,⟨⟨Z469,Z4049,Z469,Z469⟩,(R u71 Z1165 71),(R u120 (R u100 Z2056 100) 120),Z3245⟩,⟨Z635,Z1341,Z2412,Z3545⟩,⟨Z790,Z1555,(R Z2644 u116 116),Z3830⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3966,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u84 Z1022 84) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2942 121)⟩,⟨⟨Z493,Z4071,Z493,Z493⟩,(R u120 (R u84 Z1215 84) 120),Z2170,(R u120 Z3305 120)⟩,⟨Z680,Z1423,(R (R Z2482 u108 108) u110 110),Z3591⟩,⟨Z809,Z1583,Z2748,Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
