import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 16107823216) (lf 127005338443943) (lf 127005338443943)) (lf 1794255) (lf 7449976939)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 14430150867) (lf 13577312605488242360368)) (node (node (lf 100615985488019) (lf 123155772080156) (lf 100615985488019) (lf 100615985488019)) (lf 105565331554472) (lf 6241869907) (lf 208915598770268)) (node (node (lf 4228112407) (lf 16107618416) (lf 4228112407) (lf 4228112407)) (lf 17248559281) (lf 123710025162911) (lf 3277079))) (node (node (node (lf 73733) (lf 3424599) (lf 73733) (lf 73733)) (node (lf 32438747504683) (lf 126458870415456) (lf 32438747504683) (lf 32438747504683)) (lf 100344827939109294114897932) (lf 68726792478765)) (node (node (lf 14026940553) (lf 10469212167) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 121510330785989) (lf 811091)) (node (node (lf 1261056276323008520) (lf 117659019165736) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 9224227823600260169882) (lf 68725987057755) (lf 7449862207)) (node (node (lf 6509830175) (lf 12885450816) (lf 6509830175) (lf 6509830175)) (lf 11953868503918561476612) (lf 141302345490641) (lf 3522845))) (node (node (node (lf 581639) (lf 3473761) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 1712335) (lf 139104396091565)) (node (node (lf 14161240211) (lf 1597575) (lf 14161240211) (lf 14161240211)) (lf 3557187619) (lf 103367511405016791359471638) (lf 974951)) (node (node (lf 981886983952621714) (lf 117659287601196) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905906333) (lf 105181121531399715726917660) (lf 141303419248833)) (node (node (lf 106113677893777) (lf 1695939) (lf 106113677893777) (lf 106113677893777)) (lf 98531217821735768159698950) (lf 1892579) (lf 3178801))) (node (node (node (lf 756683911430455428) (lf 3309933) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288719403) (lf 101553901350691461298487312) (lf 110620845065368920025317422)) (node (node (lf 99516339626131) (lf 2031751) (lf 99516339626131) (lf 99516339626131)) (lf 12282388631) (lf 6510288981) (lf 8389615675)) (node (node (lf 103914386137229) (lf 123157382692916) (lf 103914386137229) (lf 103914386137229)) (lf 106115691372703) (lf 139103053717661) (lf 3547567)) (node (node (lf 1017911383730471075) (lf 116561655005256) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 114912455614661) (lf 108203214755541699262988326) (lf 3506497)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490125) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 16913129596) (lf 127005875364007) (lf 127005875364007)) (lf 1925339) (lf 109412288176133265261609002)) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (lf 35737416622121) (lf 14430134419) (lf 1153054011731837136)) (node (node (lf 963857191810515078) (lf 138548935098396) (lf 963857191810515078) (lf 963857191810515078)) (lf 1531963) (lf 14967087323) (lf 141304224653533)) (node (node (lf 10805829783) (lf 12482797626) (lf 10805829783) (lf 10805829783)) (lf 565315) (lf 53332690051105) (lf 3424537))) (node (node (node (lf 172037) (lf 3359067) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 131956831289446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14027432077) (lf 13429734148749316948012)) (node (node (lf 7674638256168252833928) (lf 11543085063) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 121510330671253) (lf 2056439)) (node (node (lf 10404224882845128286226) (lf 16644374568) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399665309) (lf 68725718605853) (lf 1720442135247568958)) (node (node (lf 6509830173) (lf 13893107776) (lf 6509830173) (lf 6509830173)) (lf 14295834821) (lf 141302345441489) (lf 3227943))) (node (node (node (lf 1630343) (lf 3309923) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 1712209) (lf 15906480301)) (node (node (lf 3556941843) (lf 1105999) (lf 3556941843) (lf 3556941843)) (lf 12550840499) (lf 9076798002144061571222) (lf 16712130775)) (node (node (lf 10477894764999764770828) (lf 16644407340) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1564735) (lf 123709890977949) (lf 3162371)) (node (node (lf 864779649745649808) (lf 15033172035) (lf 864779649745649808) (lf 864779649745649808)) (lf 8486466157489704943750) (lf 15504007331) (lf 3473717))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 132506252353737) (lf 131407411994799)) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (lf 105015642742935) (lf 119311441764553) (lf 16980599019)) (node (node (lf 8117288054694580748428) (lf 138550545711156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581121) (lf 9298167940976811278492) (lf 3162383)) (node (node (lf 3557138473) (lf 131954818023496) (lf 3557138473) (lf 3557138473)) (lf 7969930299079227113608) (lf 1108016365720846534) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 131955623329876) (lf 1384489) (lf 1384489)) (lf 6241787981) (lf 16040943843)) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (lf 62125695672361) (lf 51132995510293) (lf 1153054011731607728)) (node (node (lf 5972959255) (lf 102265856147496) (lf 5972959255) (lf 5972959255)) (lf 94905178124557991190806554) (lf 14967070931) (lf 1153060609606910172)) (node (node (lf 14966579355) (lf 13893058618) (lf 14966579355) (lf 14966579355)) (lf 1614019) (lf 12986944728738600517664) (lf 3162395))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 138554572243056) (lf 102816082665643) (lf 102816082665643)) (lf 15906611405) (lf 132507057873069)) (node (node (lf 3422773267) (lf 1490951) (lf 3422773267) (lf 3422773267)) (lf 132503030833297) (lf 990909030104334484) (lf 2056419)) (node (node (lf 102815008792731) (lf 102266124582956) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 68725987057741) (lf 141304224751841)) (node (node (lf 4362346513) (lf 126456722931776) (lf 4362346513) (lf 4362346513)) (lf 117111747289221) (lf 9445746397716005191840) (lf 3424553))) (node (node (node (lf 2751602697) (lf 3424615) (lf 2751602697) (lf 2751602697)) (lf 130303739125901) (lf 62128917192781) (lf 7584211051)) (node (node (lf 1946329093) (lf 14362001415) (lf 1946329093) (lf 1946329093)) (lf 12282388627) (lf 1777753) (lf 16577650871)) (node (node (lf 10478164982626875768844) (lf 105565196386356) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 4362592287) (lf 123709890928845) (lf 3260675)) (node (node (lf 1335331) (lf 16107044931) (lf 1335331) (lf 1335331)) (lf 44535120453641) (lf 1851588) (lf 3391803))) (node (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (lf 91277957943850287122169894) (lf 8855378520966094717072) (lf 1076488969238724782)) (node (node (lf 954848892909928580) (lf 105563585773596) (lf 954848892909928580) (lf 954848892909928580)) (lf 16711606453) (lf 136903762043081) (lf 16846119099)) (node (node (lf 8117414157133615890572) (lf 1597622) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1441187619047604256) (lf 6510338135) (lf 3326223)) (node (node (lf 1315075283132628996) (lf 14228774996) (lf 1315075283132628996) (lf 1315075283132628996)) (lf 972891882211803272) (lf 1108016365720617126) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 126458199326806) (lf 7046766601) (lf 7046766601)) (lf 7315497029) (lf 16846250155)) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (lf 62126769446953) (lf 12544200348022960848916) (lf 974899)) (node (node (lf 1261025489326342152) (lf 109962437656616) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 9224227824150620029098) (lf 16846119067) (lf 1153060608667254972)) (node (node (lf 1318945) (lf 126456320278586) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 123710025212113) (lf 3326235))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 663631) (lf 16980517101)) (node (node (lf 12013707411) (lf 12885426183) (lf 12013707411) (lf 12013707411)) (lf 7084346957107568115856) (lf 52232641470487) (lf 1859763)) (node (node (lf 120409073885339) (lf 109962706092076) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472861) (lf 51132995575837) (lf 141304224555201)) (node (node (lf 87046201075363972919820304) (lf 13422362691) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1630279) (lf 1859683) (lf 3309867))) (node (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486540) (lf 62127843385361) (lf 7584210991)) (node (node (lf 5704425477) (lf 15436144742) (lf 5704425477) (lf 5704425477)) (lf 169328347856916) (lf 53332287348809) (lf 2056315)) (node (node (lf 121506572230805) (lf 12080242740) (lf 121506572230805) (lf 121506572230805)) (lf 106115691405495) (lf 123709890863261) (lf 3350935)) (node (node (lf 6644129827) (lf 16912449603) (lf 6644129827) (lf 6644129827)) (lf 99135164195684672269221896) (lf 61029942616135) (lf 3375425))) (node (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 6107603027) (lf 62129722695761)) (node (node (lf 1237015) (lf 10469629980) (lf 1237015) (lf 1237015)) (lf 12953493673) (lf 136904298930377) (lf 208915598884972)) (node (node (lf 6375612447) (lf 14228570196) (lf 6375612447) (lf 6375612447)) (lf 17248559295) (lf 6376054815) (lf 3227925)) (node (node (lf 10846892702916925472774) (lf 15034081376) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1695949) (lf 57731273269289) (lf 3457353))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 2031695) (lf 127005875314855) (lf 127005875314855)) (lf 1925327) (lf 7315742819)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 14698586323) (lf 13577312604388730732592)) (node (node (lf 118209782145171) (lf 126454307012636) (lf 118209782145171) (lf 118209782145171)) (lf 136351657132200) (lf 6241869851) (lf 141304224768237)) (node (node (lf 6375596055) (lf 2031798) (lf 6375596055) (lf 6375596055)) (lf 17248559265) (lf 1008928926708908190) (lf 3326231))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 32438613270563) (lf 131956428636256) (lf 32438613270563) (lf 32438613270563)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 11879587985) (lf 10470088732) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 117112149942421) (lf 811059)) (node (node (lf 1269787) (lf 123156577386536) (lf 1269787) (lf 1269787)) (lf 106115557187757) (lf 53332555816989) (lf 1720442135784570974)) (node (node (lf 53330676293663) (lf 13087801408) (lf 53330676293663) (lf 53330676293663)) (lf 117111747322053) (lf 123709890961617) (lf 3178785))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 1695943) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 13422362631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 103367511432038939215052822) (lf 974935)) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (lf 7084401006900703232156) (lf 105181121517887267174711324) (lf 1157563659344281824)) (node (node (lf 123705863938193) (lf 14227767363) (lf 123705863938193) (lf 123705863938193)) (lf 127008023060679) (lf 1925347) (lf 3375413))) (node (node (node (lf 900799099506311300) (lf 3342701) (lf 900799099506311300) (lf 900799099506311300)) (lf 3288719399) (lf 123709085556937) (lf 132507192090855)) (node (node (lf 117108525670547) (lf 16912449543) (lf 117108525670547) (lf 117108525670547)) (lf 12819292327) (lf 5973385289) (lf 1007723)) (node (node (lf 121508719730837) (lf 126455917625396) (lf 121508719730837) (lf 121508719730837)) (lf 105015911309487) (lf 139103053652125) (lf 3178761)) (node (node (lf 3020234787) (lf 117661166649416) (lf 3020234787) (lf 3020234787)) (lf 119311039013063) (lf 108203214782563847118569510) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 117661971955796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1053962173398220994) (lf 16040960235)) (node (node (lf 2214731785) (lf 3441021) (lf 2214731785) (lf 2214731785)) (lf 62125695688745) (lf 14698569875) (lf 1153054011731837104)) (node (node (lf 963870385950048390) (lf 94569274638376) (lf 963870385950048390) (lf 963870385950048390)) (lf 11585104751532957909034) (lf 14832853203) (lf 141304224653501)) (node (node (lf 14966595743) (lf 13087752250) (lf 14966595743) (lf 14966595743)) (lf 581699) (lf 53332689952801) (lf 3473689))) (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783114616866) (lf 16644882534) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14832738501) (lf 13429788191944845393964)) (node (node (lf 1543675923) (lf 11543830572) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 990910679573217476) (lf 2023651)) (node (node (lf 10404368998033204142098) (lf 138549740404776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021045) (lf 53332555767885) (lf 1720439936224313406)) (node (node (lf 35736342732817) (lf 116561118134336) (lf 35736342732817) (lf 35736342732817)) (lf 117111478853765) (lf 123709622460577) (lf 3309863))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (lf 11068532859376786292748) (lf 53331750395977) (lf 139104127393965)) (node (node (lf 5704425491) (lf 1695879) (lf 5704425491) (lf 5704425491)) (lf 12148170915) (lf 9076770979996205891734) (lf 16712130743)) (node (node (lf 85837127537679366701088780) (lf 138550008840236) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738356244511) (lf 139103053766869) (lf 3195139)) (node (node (lf 1008911880453079196) (lf 15033983072) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1646665) (lf 15772442787) (lf 3506485))) (node (node (node (lf 9887797121270329483268) (lf 3375473) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 132505178546321) (lf 1080995317913796814)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (lf 9076653868811560468630) (lf 136903762043093) (lf 16980599003)) (node (node (lf 8117414157133615939732) (lf 12483739706) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1441187619047604256) (lf 1826911) (lf 3211535)) (node (node (lf 3020234757) (lf 16644636744) (lf 3020234757) (lf 3020234757)) (lf 936859236700815496) (lf 1108016365720846502) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 16644735060) (lf 3288670247) (lf 3288670247)) (lf 7315529805) (lf 16846282987)) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (lf 35737416605713) (lf 12544200349672429731908) (lf 1153054011597390000)) (node (node (lf 2214764553) (lf 105564391079976) (lf 2214764553) (lf 2214764553)) (lf 105015911211163) (lf 16846151899) (lf 1153060609606910140)) (node (node (lf 14966579351) (lf 116560715481146) (lf 14966579351) (lf 14966579351)) (lf 1630403) (lf 12986944728738600452128) (lf 3195163))) (node (node (node (lf 10000375941) (lf 3244383) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 16913465468) (lf 129204361732267) (lf 129204361732267)) (lf 14832738445) (lf 16980484331)) (node (node (lf 82814444134824463330082835) (lf 1491079) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607913) (lf 990910679573102740) (lf 2056403)) (node (node (lf 120407194837147) (lf 105564659515436) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 53332555702301) (lf 141304224751809)) (node (node (lf 6509830161) (lf 131954281152576) (lf 6509830161) (lf 6509830161)) (lf 13758931077) (lf 9445746397716005126304) (lf 3457321))) (node (node (node (lf 4899086345) (lf 3457383) (lf 4899086345) (lf 4899086345)) (lf 846773498580123788) (lf 62127843418129) (lf 62129856929839)) (node (node (lf 3557007381) (lf 15033171975) (lf 3557007381) (lf 3557007381)) (lf 12550824099) (lf 53332287348821) (lf 17249018103)) (node (node (lf 88521223397517) (lf 12080144436) (lf 88521223397517) (lf 88521223397517)) (lf 4228341807) (lf 139103322218709) (lf 3285391)) (node (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (lf 44535120437257) (lf 15839543492) (lf 3244351))) (node (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (lf 11879702699) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 954862087519248530) (lf 10469531676) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953510057) (lf 123709622493385) (lf 1135045110511911098)) (node (node (lf 2214846491) (lf 13423263816) (lf 2214846491) (lf 2214846491)) (lf 1441187619047604256) (lf 53332690001951) (lf 3457297)) (node (node (lf 1368103) (lf 14362001487) (lf 1368103) (lf 1368103)) (lf 745549) (lf 9076870067985174806694) (lf 3375433)))) (node (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331929608) (lf 131955757547606) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 5167947789) (lf 9224444023324234498218)) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (lf 62125695639569) (lf 12544200349672429617172) (lf 1007715)) (node (node (lf 1261056276323024916) (lf 11274936360) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 7986864223)) (node (node (lf 2214846493) (lf 131953878499386) (lf 2214846493) (lf 2214846493)) (lf 46734412161093) (lf 141302345490653) (lf 3391773))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 647239) (lf 16175177933)) (node (node (lf 14161191059) (lf 12886007872) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497287824) (lf 52232641372183) (lf 1728691)) (node (node (lf 120409073901723) (lf 11543371820) (lf 120409073901723) (lf 120409073901723)) (lf 103915996946589) (lf 68725718556701) (lf 141303956250849)) (node (node (lf 106113677910173) (lf 13423370312) (lf 106113677910173) (lf 106113677910173)) (lf 56630687899719) (lf 7181492323) (lf 3391789))) (node (node (node (lf 110510650499205) (lf 3359083) (lf 110510650499205) (lf 110510650499205)) (lf 1062952877763674252) (lf 62128917192721) (lf 7449960551)) (node (node (lf 5704687637) (lf 16107044871) (lf 5704687637) (lf 5704687637)) (lf 12685058197) (lf 6510288983) (lf 1024123)) (node (node (lf 103914654638229) (lf 13893009460) (lf 103914654638229) (lf 103914654638229)) (lf 106115691405487) (lf 139103322218653) (lf 3449251)) (node (node (lf 11476983971) (lf 16913031292) (lf 11476983971) (lf 11476983971)) (lf 99135754527523827993837576) (lf 61029808136231) (lf 3408193))) (node (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 5704933395) (lf 13577312605488510992464)) (node (node (lf 5838659603) (lf 13892812828) (lf 5838659603) (lf 5838659603)) (lf 16711688373) (lf 1117015867454570696) (lf 208915598884956)) (node (node (lf 2080595991) (lf 14362787926) (lf 2080595991) (lf 2080595991)) (lf 12953559217) (lf 105784551419033653416149022) (lf 3162391)) (node (node (lf 10847144907794593103878) (lf 15435874383) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1679555) (lf 62129453998121) (lf 3490121))))) (node (node (node (node (node (lf 286739) (lf 3293515) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 2031823) (lf 100617059360931) (lf 100617059360931)) (lf 1794243) (lf 7315742763)) (node (node (lf 927837191354318982) (lf 3375485) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 14295916691) (lf 141303419363565)) (node (node (lf 118209782210711) (lf 131951865233436) (lf 118209782210711) (lf 118209782210711)) (lf 136352328237224) (lf 6376087579) (lf 141304224768221)) (node (node (lf 6375858207) (lf 16912924796) (lf 6375858207) (lf 6375858207)) (lf 9445602264933595480224) (lf 1843297) (lf 3375385))) (node (node (node (lf 106501) (lf 3490135) (lf 106501) (lf 106501)) (node (lf 58827831877675) (lf 16644833376) (lf 58827831877675) (lf 58827831877675)) (lf 14832771277) (lf 68727060930605)) (node (node (lf 14027071633) (lf 11274616839) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 121510599237829) (lf 679987)) (node (node (lf 32437673631771) (lf 126455112319016) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187741) (lf 68725718605909) (lf 1720442135784570942)) (node (node (lf 2214830097) (lf 109964048269376) (lf 2214830097) (lf 2214830097)) (lf 13758963909) (lf 141302345474265) (lf 3178789))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (lf 59926672416811) (lf 1827023) (lf 16980484301)) (node (node (lf 1220629) (lf 13422878792) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 9076798002144061571270) (lf 7986798679)) (node (node (lf 51129237069845) (lf 126455380754476) (lf 51129237069845) (lf 51129237069845)) (lf 9298010295745849426076) (lf 123709890978005) (lf 1157563658807279808)) (node (node (lf 123708011454621) (lf 14228676692) (lf 123708011454621) (lf 123708011454621)) (lf 7896134315035445444742) (lf 1859747) (lf 3391797))) (node (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 114912724066449) (lf 132507192090799)) (node (node (lf 117110136283283) (lf 16912539772) (lf 117110136283283) (lf 117110136283283)) (lf 12819292311) (lf 6510288969) (lf 1007707)) (node (node (lf 121508719730829) (lf 131953475846196) (lf 121508719730829) (lf 121508719730829)) (lf 105015911309471) (lf 9298167940976811344076) (lf 3227913)) (node (node (lf 3557105699) (lf 123158724870216) (lf 3557105699) (lf 3557105699)) (lf 119311039013061) (lf 108203214782563297027211302) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 123159530176596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1679437) (lf 16846266603)) (node (node (lf 3288473609) (lf 3473789) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 8043744303020015894674) (lf 1085498367919390896)) (node (node (lf 2214780949) (lf 98967321215016) (lf 2214780949) (lf 2214780949)) (lf 11585104751532957909018) (lf 16846135515) (lf 141304224522429)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (lf 680003) (lf 53332555735073) (lf 3490073))) (node (node (node (lf 565253) (lf 3277149) (lf 565253) (lf 565253)) (node (lf 10994736881380184383522) (lf 138553901154406) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 15906480325) (lf 16175177963)) (node (node (lf 1812111379) (lf 12080021511) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 990910679573217428) (lf 2023635)) (node (node (lf 10404369013426501148690) (lf 98967589650476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916399599773) (lf 68725987057749) (lf 14093861976347205419070)) (node (node (lf 53328528777233) (lf 117660629778496) (lf 53328528777233) (lf 53328528777233)) (lf 13490495621) (lf 9445746397716005191888) (lf 3375401))) (node (node (node (lf 2751537157) (lf 3359079) (lf 2751537157) (lf 2751537157)) (lf 97318390292621) (lf 62127843418185) (lf 1957999)) (node (node (lf 29139004465171) (lf 14227767303) (lf 29139004465171) (lf 29139004465171)) (lf 12550856883) (lf 9076798002144061472918) (lf 16577781975)) (node (node (lf 10478164982626875818004) (lf 12215287860) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 4362592315) (lf 121510733455517) (lf 3227907)) (node (node (lf 1008911880453079184) (lf 15435874371) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 44535120453701) (lf 15839543492) (lf 3522869))) (node (node (node (lf 95117487743109) (lf 3408241) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 132506252353681) (lf 1080995317913600174)) (node (node (lf 117110136283269) (lf 12215091228) (lf 117110136283269) (lf 117110136283269)) (lf 12953510069) (lf 123709622509769) (lf 16980598971)) (node (node (lf 8117414157133615939724) (lf 12886392896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 175926223028272) (lf 53332690034775) (lf 3244303)) (node (node (lf 3557105669) (lf 138551887888456) (lf 3557105669) (lf 3557105669)) (lf 972888033719779464) (lf 1071983720075411622) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 138552693194836) (lf 2751782921) (lf 2751782921)) (lf 5436448781) (lf 16040943787)) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (lf 62126769446957) (lf 12544200349672429731860) (lf 1007735)) (node (node (lf 5972959253) (lf 11274838056) (lf 5972959253) (lf 5972959253)) (lf 138001260044443) (lf 14967070875) (lf 1153060609606779068)) (node (node (lf 14966841503) (lf 117660227125306) (lf 14966841503) (lf 14966841503)) (lf 1728707) (lf 12986944728738332016672) (lf 3244315))) (node (node (node (lf 13221601413) (lf 3277151) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 8707854109071898083468) (lf 15906726061)) (node (node (lf 10134659219) (lf 12482723847) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 1761367) (lf 2056371)) (node (node (lf 102814874558611) (lf 11543273516) (lf 102814874558611) (lf 102814874558611)) (lf 106115557073053) (lf 68725987057693) (lf 141304224686305)) (node (node (lf 6510092321) (lf 16644571200) (lf 6510092321) (lf 6510092321)) (lf 14295801989) (lf 9445746397715736690848) (lf 3522857))) (node (node (node (lf 40134926016521) (lf 3506535) (lf 40134926016521) (lf 40134926016521)) (lf 1062952877965025450) (lf 62128917192777) (lf 7584211047)) (node (node (lf 5704491029) (lf 15033491552) (lf 5704491029) (lf 5704491029)) (lf 12550824083) (lf 48934106603593) (lf 17249018073)) (node (node (lf 86322065875085) (lf 13087703092) (lf 86322065875085) (lf 86322065875085)) (lf 4228341791) (lf 123709890928797) (lf 3293443)) (node (node (lf 352291) (lf 2031683) (lf 352291) (lf 352291)) (lf 48933703852041) (lf 1933508) (lf 3277119))) (node (node (node (lf 918828891648401540) (lf 3506545) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 1728595) (lf 62129856946257)) (node (node (lf 954862087049461892) (lf 13087506460) (lf 954862087049461892) (lf 954862087049461892)) (lf 16711688375) (lf 136904298930389) (lf 2072701)) (node (node (lf 2214846487) (lf 1491023) (lf 2214846487) (lf 2214846487)) (lf 175926222913568) (lf 6510338079) (lf 3490065)) (node (node (lf 56627600613411) (lf 14362992726) (lf 56627600613411) (lf 56627600613411)) (lf 876621) (lf 62129454243913) (lf 3408201)))) (node (node (node (node (lf 873787397950718084) (lf 3359063) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96768366002312) (lf 16644751446) (lf 96768366002312) (lf 96768366002312)) (lf 7315628109) (lf 1941613)) (node (node (lf 10805715081) (lf 3506559) (lf 10805715081) (lf 10805715081)) (lf 62126769446929) (lf 121510599237843) (lf 1007699)) (node (node (lf 1261056275651919880) (lf 13892911144) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 9224227824150619963546) (lf 1810525) (lf 7986864191)) (node (node (lf 35736342749213) (lf 16644522042) (lf 35736342749213) (lf 35736342749213)) (lf 46734143692805) (lf 123710025179345) (lf 3440925))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 778319) (lf 16175177901)) (node (node (lf 10403111059) (lf 1597447) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 103367511432038939215151174) (lf 1126035161941164210)) (node (node (lf 120409073868947) (lf 13892943916) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971885) (lf 68725718491165) (lf 141303956250817)) (node (node (lf 123705863954589) (lf 1695811) (lf 123705863954589) (lf 123705863954589)) (lf 98530627489893313900199942) (lf 6913024035) (lf 3359023))) (node (node (node (lf 110512261111941) (lf 3391851) (lf 110512261111941) (lf 110512261111941)) (lf 1062952877965025420) (lf 101553310987325458780586000) (lf 7449960495)) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (lf 103366241173652) (lf 5973401673) (lf 8389615723)) (node (node (lf 121506840682637) (lf 116560312827956) (lf 121506840682637) (lf 121506840682637)) (lf 106115691405471) (lf 139103053717709) (lf 3482023)) (node (node (lf 12013854883) (lf 13422420040) (lf 12013854883) (lf 12013854883)) (lf 99135754527527676485877768) (lf 108203214782563847118798918) (lf 3440961))) (node (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 6107619411) (lf 13577312605488510992432)) (node (node (lf 5838725143) (lf 116558702215196) (lf 5838725143) (lf 5838725143)) (lf 16711590057) (lf 1794139) (lf 1711436586065690716)) (node (node (lf 4228112411) (lf 15033876576) (lf 4228112411) (lf 4228112411)) (lf 17248559293) (lf 123710025195735) (lf 3211543)) (node (node (lf 100616656707747) (lf 15436734566) (lf 100616656707747) (lf 100616656707747)) (lf 1794253) (lf 1621357445551800392) (lf 3539273))))) (node (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 16912449615) (lf 127005875298467) (lf 127005875298467)) (lf 1925315) (lf 7449960491)) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 14698602707) (lf 141303419347153)) (node (node (lf 819742003734659206) (lf 16644276252) (lf 819742003734659206) (lf 819742003734659206)) (lf 136352328220840) (lf 104576584825608357357961242) (lf 139105067180221)) (node (node (lf 10805829787) (lf 105565599039546) (lf 10805829787) (lf 10805829787)) (lf 1597507) (lf 53332690051153) (lf 3408153))) (node (node (node (lf 4630618117) (lf 3539287) (lf 4630618117) (lf 4630618117)) (node (lf 32438747488291) (lf 138553498501216) (lf 32438747488291) (lf 32438747488291)) (lf 15906513101) (lf 68726792233005)) (node (node (lf 14027202705) (lf 11275395112) (lf 14027202705) (lf 14027202705)) (lf 132504104607919) (lf 119311307415701) (lf 13651140118577370775602)) (node (node (lf 32437539397651) (lf 131952670539816) (lf 32437539397651) (lf 32437539397651)) (lf 103916399665325) (lf 51133398294557) (lf 1720442135784439870)) (node (node (lf 4362346525) (lf 12885549120) (lf 4362346525) (lf 4362346525)) (lf 112713432342661) (lf 141302345474257) (lf 3211559))) (node (node (node (lf 1368199) (lf 3539297) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 1958095) (lf 16980484269)) (node (node (lf 1946329107) (lf 1695751) (lf 1946329107) (lf 1946329107)) (lf 12282405043) (lf 8191327264458147414166) (lf 16712130791)) (node (node (lf 51129237020685) (lf 131952938975276) (lf 51129237020685) (lf 51129237020685)) (lf 9298023808193998979228) (lf 139103322218715) (lf 1157561459784024256)) (node (node (lf 123708011454609) (lf 14362001475) (lf 123708011454609) (lf 123708011454609)) (lf 8486430125394151096454) (lf 15772475619) (lf 3424565))) (node (node (node (lf 24740957921293) (lf 3211631) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (lf 12282290327) (lf 123709622509781) (lf 1007675)) (node (node (lf 6936696433977169445004) (lf 16644472884) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 864796144030826654) (lf 8265136760400524181660) (lf 3195149)) (node (node (lf 3557138467) (lf 126457259802696) (lf 3557138467) (lf 3557138467)) (lf 972891882211819716) (lf 131407143297191) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 126458065109076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5436448837) (lf 15906726059)) (node (node (lf 5435957257) (lf 3506557) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 1744981) (lf 9445818464107209818288)) (node (node (lf 2214780937) (lf 12215189544) (lf 2214780937) (lf 2214780937)) (lf 11585104751532957843482) (lf 14832853147) (lf 139104127525053)) (node (node (lf 12819095707) (lf 12482895930) (lf 12819095707) (lf 12819095707)) (lf 811075) (lf 12986944728738600517712) (lf 3522841))) (node (node (node (lf 10000343173) (lf 3342685) (lf 10000343173) (lf 10000343173)) (node (lf 96218878664867) (lf 16644964464) (lf 96218878664867) (lf 96218878664867)) (lf 13758931085) (lf 139104396091627)) (node (node (lf 1812127763) (lf 12080701492) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 972894631594852500) (lf 2023603)) (node (node (lf 87421711769747) (lf 12215222316) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021037) (lf 53332555767837) (lf 141304224751857)) (node (node (lf 53330676293661) (lf 123158187999296) (lf 53330676293661) (lf 53330676293661)) (lf 14295867589) (lf 8302034753247350751392) (lf 3408169))) (node (node (node (lf 4899020805) (lf 3408231) (lf 4899020805) (lf 4899020805)) (lf 130304812884139) (lf 44535388905489) (lf 62129856929895)) (node (node (lf 46732801122323) (lf 14228185172) (lf 46732801122323) (lf 46732801122323)) (lf 12282388643) (lf 9076798001593970114710) (lf 16577781943)) (node (node (lf 10478164980977407000588) (lf 102266661453876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4362592303) (lf 139103053766813) (lf 3252619)) (node (node (lf 1008911880453062800) (lf 15436636262) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 40136939708425) (lf 1933538) (lf 3359035))) (node (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 8265082710607389065360) (lf 1080995317645164718)) (node (node (lf 810733704834072708) (lf 102265050841116) (lf 810733704834072708) (lf 810733704834072708)) (lf 12282405033) (lf 136904298930391) (lf 16846250171)) (node (node (lf 8117414155484147122316) (lf 1491011) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 175926223028256) (lf 6510338139) (lf 3260687)) (node (node (lf 3557138437) (lf 14227767375) (lf 3557138437) (lf 3557138437)) (lf 972891882211819656) (lf 1108012517094375590) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 3288670217) (lf 123159664394326) (lf 3288670217) (lf 3288670217)) (lf 6241755205) (lf 15772442795)) (node (node (lf 82209907429036952849055752) (lf 3408255) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416572945) (lf 12544182333624451366932) (lf 974931)) (node (node (lf 5972959241) (lf 13087604776) (lf 5972959241) (lf 5972959241)) (lf 7010609527555859234970) (lf 14698569883) (lf 1139548160517701820)) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1859779) (lf 12986944727638820388896) (lf 3277083))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (lf 129204227498147) (lf 1695823) (lf 139104127639725)) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 52232775721031) (lf 1859795)) (node (node (lf 120407060603027) (lf 13087637548) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 68725718556749) (lf 141304224686273)) (node (node (lf 53330676293649) (lf 138551351017536) (lf 53330676293649) (lf 53330676293649)) (lf 7822338331541218279556) (lf 9445746396616225063072) (lf 3195179))) (node (node (node (lf 4899282953) (lf 3539303) (lf 4899282953) (lf 4899282953)) (lf 1062946280693907596) (lf 53331750363153) (lf 62129856897071)) (node (node (lf 3556941829) (lf 15435874311) (lf 3556941829) (lf 3556941829)) (lf 1482805) (lf 5973401685) (lf 140754200477912)) (node (node (lf 103914386186389) (lf 109963242962996) (lf 103914386186389) (lf 103914386186389)) (lf 11732417495893935505438) (lf 139103322218701) (lf 3326211)) (node (node (lf 3422904355) (lf 2031811) (lf 3422904355) (lf 3422904355)) (lf 99135754527527676485877828) (lf 1892455) (lf 3350935))) (node (node (node (lf 9961593105864873607174) (lf 3539313) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 5839167571) (lf 62129856913489)) (node (node (lf 954862087519248516) (lf 109961632350236) (lf 954862087519248516) (lf 954862087519248516)) (lf 16711606441) (lf 136903762026697) (lf 1711436586065690716)) (node (node (lf 4228128799) (lf 1695926) (lf 4228128799) (lf 4228128799)) (lf 12953575601) (lf 6376087639) (lf 3522835)) (node (node (lf 56628003282983) (lf 15033172047) (lf 56628003282983) (lf 56628003282983)) (lf 12175328519692063703106) (lf 62129454243881) (lf 3424585)))) (node (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 138552827412566) (lf 1400875) (lf 1400875)) (lf 6241755149) (lf 68727060930667)) (node (node (lf 11879456905) (lf 3539327) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 119311307530437) (lf 1007667)) (node (node (lf 1261056276323024904) (lf 116559507521576) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 9224218816401005428890) (lf 53332555817045) (lf 7986733119)) (node (node (lf 4362346527) (lf 138550948364346) (lf 4362346527) (lf 4362346527)) (lf 11953832472922519257092) (lf 141302345490649) (lf 3490077))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 909391) (lf 139104396091597)) (node (node (lf 12013723795) (lf 1105987) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 103367511432038939215151126) (lf 2023543)) (node (node (lf 981871590655615122) (lf 116559775957036) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971869) (lf 105180088500219139439820828) (lf 141303956119745)) (node (node (lf 123708011454623) (lf 1597519) (lf 123708011454623) (lf 123708011454623)) (lf 98531217785703672605851654) (lf 13060772241828601151522) (lf 3457327))) (node (node (node (lf 110512261177481) (lf 3195245) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 101553901283135817486237712) (lf 7449927727)) (node (node (lf 83418980840616371454885892) (lf 2031623) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282388647) (lf 53332287332425) (lf 8389615707)) (node (node (lf 121508719763613) (lf 117659824472116) (lf 121508719763613) (lf 121508719763613)) (lf 106115691372719) (lf 121510330736797) (lf 3514795)) (node (node (lf 15235113123) (lf 13893173320) (lf 15235113123) (lf 15235113123)) (lf 99135754527527676485861384) (lf 108203214782563847118798886) (lf 3473729))) (node (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 5839151123) (lf 13577312605488510795824)) (node (node (lf 10256777031044682629126) (lf 117658213859356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711688361) (lf 6376104027) (lf 1711436586065690716)) (node (node (lf 6375596059) (lf 15436529766) (lf 6375596059) (lf 6375596059)) (lf 12953460897) (lf 123710025195679) (lf 3227927)) (node (node (lf 127004935774371) (lf 16107044943) (lf 127004935774371) (lf 127004935774371)) (lf 1925325) (lf 1925227) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fae285850909892fa6215842507cd0d863268a8886bf0d841af808497cf0e641f34be587220e4c1f34be3818a0b625f0c44708821a425efc47709812f762e085e896771a6434b8bc68f8f0b643e38b3b0df52f6e07c856b09912f662e085c30ce12f5e30a823e97ab08d40f04bd388fa15b425e4bd18db61c9a3a4c8810e9200223f4c87d0fd12f3e2b8858e8ecb21f43b248218db61bda3adc5910eb620825e6c63f0e212f2e27784c89793294c3d64bc785b22f1653a8494978729341b74bc1896212cc24084fa977f034c5d94807900e0fda3e2c2d90f8a04625dec4e101b62eca5ddc2c9064e0b725dcc1f305d52ede08f8bb596c60dd25d9c12117631f1416c4baf8c3a1c5a5d6c45707b92eae2578ba98d760b725d3c83f0b2d2e962dd85bd148d2e8e296849497431a7424a481390260f6c44487f4973f1a9424a46ff8dfe2e765968494973707cc10d4b998df22a8c34142a3855a0a8c04247c18f8201da5bdc1a90b2d2bb62728b888f1f13945bd478d95da1e323c4c87f0f111d863b0878e8ed71dac03b4b97947a1fd25cac19102811ece039825a8ebb1d743d94b9388be2e4603b880b11021da25c7c427084a1c623d8c87f0f612e3606a8b7a971711540da83df06e6294652887f6971311542cb480190020fda5c3c1a706dd29de53b8812970b13840da811a96d302f45b44b7b83522dea5c1c39909352e063548b7f89f21b5a5bec4e316f7015c0904b79866e1ccc38c4b778d62173a5bac0db092d2dce1d285cc96e315ac2d94b6f8c8a173a5b6c3af0ba5200e416875387ee1d4c4014b6b80e609725b4c18d02812d9e422878c94931ac42e18a490e212d961d685d096c729443c44b61865e08e412d4b5f8bf611541ee4b5d8b821b341e185ee839f1b1c0e74b0996121be2586ca5906d92b2e34f869915952c2e585871308562c325adc1b5155a1be25acc55309ea12ca40ec89510392d5e166835906351f563b788690fa92d561d784aa96a70ccc38a4b518b822bc25a7c3b50ba12d3633185c70bd12d2e2be848709892d265318b3e9127224c44a87c2968f184c35e4b458c5a0ade2e185cc854f0adc1538084968719542b887289683220c3a54b3f8db61be259eca630df12cee43f888a9673182c336828104f60c62585c7190e2a18bc31f8b0a839f0f0c57d86b70bdd072e0e5807b039d2cde0c885150b052cd623b84be96670f6c04783d68e57036c27182d90d4a125a394c72b0d2a1ca2598c6e706152cbe34c869f0e4d2cb6445881590fe2052595c47509912ca634f86fa964f1e7c0428b2582620d9418d479f84621e7a591c3a90b992c8623c852509312c7e32a867a963b1ac438b4acf826a2b3a58dc5c50b9d2c663ff83f68f3f0d8c18c475f8ebe1e7a58bc63913652c5611a831e8f3b158424084ac86bb1e740a4435b86b60d72589c5710e4d2c46198871482af0c640ab83208f3b29043ce4afd95fa0522587c3a909652c363748b0b8dd6102a584c72715322212560c52d0b2d2136560884c960f2b741ba4b058b821732581c6470b9d1e6e444879a960318e42e74aff95d60fb41f783a508e52bf652e837495f70f0c36684ca95f31b8437d4af78d8e1b241e44af58d56173a579c6a906352bc61d485d095df00741c8839307d90d761ae808495db21144474aeb8882110c1f747a18ec21e82574c6410e252b9e24184ac8eb71d6c41f4ae588ee125a571c77d15c3220c3c947bb91121eea553caa710252b7e323871295bb28f43ed4adb91061eda2bfc57f0a352b6635b85d095af1ad438b4a5d94ba1e6a4e2c9c500392b561d485cd0d6e12aa569c8cf13e20212568c4690b6d2b3e24280c29317262c45b801c959b25444b4873312cd2b2e54e836c95931b1c36b477b91021dea563c723158b2a6441d4ac38b8a1742560c89510d52afe03b83f70ed6220c3ff4abd85e225ca55dca4d06e92ae635b849f0ba12ade2aa84ac956b13d45574ab38dda2ac62b08714955f154c2564aad94b20dd2555c7e1108721144214aa98b22221e4438aa7911220f2552c48109952a8e52b886c954319f43918a9f953221aa54eca7b0e492a161b98a7b94f6224a3f1c7e3150a1c9a428c87f10a12a6e29781af0b212a6644a8892952f214443f8898952b1bb435e4a93909a177a548c5c10bd52a3e0c680bd020d2a362b885909517069c1ba4a898ad61c8a543c7e30e462a163b0889e95072264540c87f104129fe24186bc94fb06d41b94a7b912a1f623e6c7610f9929e624084c48f8b1f1453bc8890f0d29d640c87ca94e714ec37d487990f21a9a3b1c07700b21da4440876294e303ac16e4a6f80de09723b8c7f10eb301dc3ac877094db01bc0424a6b8a6a1642534c399092d299e31e85ce94cb0afc37f82d914c7290444548198ebe2062530c2bf05b1296e0da8a5a94bf29641b74a5d91121f6a52dc36f0df629663ed8a579112221a52ac48b0d79294e44a884c94a321fc3ee4a4f801201dc3a588830ed51d3e004874d8e9e1d32526c7610fc5292e44488129493151c2ab840a948f00241fb874d10fa2002522c5530e21290e199871294831d6c3e3446d8dc21be215ac46d056a1a4251fc139063d28f644487c48f831da444087c094770cb41898258837b070c0de8084880f101c00e4a3988a214cc2cb4a37875212aa51ac29506d9) (ReplayFast.packedGroup 6 0xf7a627c95b0e321c54317863f0dd6313600d80190022216a625c01b0032004442e4c498a56165a623c0e701c22192622c4ef0dad30a64c88c2898870da4620c2d7060130fe06d82d8987b13c436b4b8b80ae0a642fd8b8a985330d46144c3b8eee0f6a61cc451157d30de00487b9045530d638a87190dd21bac325801098671fdc4218490986306d424848458032006c4224c2f8d6e1312248c4e100ae17ec22a8b7d07be12442cb4c2d851e0db2537c1a90a5e13845378b8c98571c5438c86e90dd6192c5d34c298e2a1c6437486eb0c96309e00d80191315309602b8b5e9097006c00c884a965703e42b58b2a9813015c2728b5e97cb1c5438c86e90dd6192c43dc01b10f5275e06a84d1051e069c1ba87dd0fc21e24421812100ae25cc27c84f112fa275c4bd4be185f625b25d3c01b00322192593c7330e6226ba58cc39d09352bce06a87330e621cbc4d289af136614bc0d4878f14df11544edc789174d274e1a689d293af14bc54649d38dae1afc37387270ad615c42d8897c939f182c33649cb8b8227162e885cf085a01824e0cb63024126fe36389bb8e5e1b5a4d1c06708ae1da24b8c32d00de094a4aac6b3095924de146861f157d245e1968a6e904b1d6441c4387870e209452748f5846a219c00d48dd85aa302400c48cf8de2146a464c6f1027a15f428d48c1898e132436683c6917b170c35e48ab85aa0b4c202488185820b0c3a7457f8de2220418d413b89061bc409d85450afd228e3578af2912b0b4c18f48898d6612ba441c6bb096117b62f686ab0be1220609e840490f7006443d4829872212c23d2c231046a20a404241f18e921e940f8487f935208e400889a9046a08e400c885c90fb0cb4593401d91ba0072438c8d510e121a6472886890cb2384432485f9166217a42ec8bb10b9216e457885a90f7233c4e2485391b2214a425c8a3109521264538848908b22ac4224837918a20da205c8cb0815209646488248faf00e43eb439380920e4a1c3c8bf070d21ce1408be0876f110c1db43c988860f221e2c44307890f1e22183c69053232c41443c188760f021dfc43b077d0ef621d83bc87830e2c1e043bf87160efa1dec38b0779102e460840a8037006c20540118022102a00cc019081500764e9801c90e3272c00e486993b60072432c9d70039217e4b8801c90bb268c00e485b92aa0072429c9cf0039212e47a801c9093245c00e4845926e007241bc9bb003920a64e0801c904b26fc00e47d7917a0072202c40500390e4e1c9801c870f0e1c00e4395872a00721fdc3fb00390e461c8801c872f0e5c00e47578fae1d5a3ccc7d70f311e0e3eb878287ef20dc1fb4009906e00223a8c8690ea11ea643e87a88eff21f43bf477990fa1de23f7c87d0fdd20264418b188e97220c3a548059106217a3b3c8830ecd01de44080768fd72204432479191021e423f2c8810fd502ce3f280b28f6b1f943da47f790fe1fda353c8890d4d1dd644487748fa322243e84421908a10823b4c8450ed11fee42288248ff321143fd476d90e61db204bc873012d1efe43988708f7b21cc429477790e61fe2304c8950c11141e44a850684e3225413846a790f61a9a304c85b0c111dd642e86088b7f21242df4773909616fa283c8290a0d1086404842087ef20141fb42718f7a09c23b6c7bf04e102ce3bb80b2812f1dcc04b47698eea025a03bc76900ed1d563b6807680131d5400447518ea200223abc75700112f8630586850cd90f3626c83cc97b32f845f24b27859a2c9a3ffc43f0ffd2e961c78ba4971b137c5c64b0b87222c2a59cc44716711d8e01d876294930e5c5244bcb8d922f2a0e7c4f1039d2d8631b8b608f3f0b343cf41fb807e07ea0fcc03f03f116fe1c785be88bf10e422f439f87120e7a330c43f0cc115ee21e857a87430e241d04059807601621e0c04107810efe02083be877b01041de445d88721172230c43908c103fe01e80fe95ef111c5ec431d88820c721dbc39315ed01861c883b68087010c03040638086018a238c44108e111be220846e88e711042394109808a0422083c045020d0836023820c8417011c1054583888a160a246c395091919ae223866a8cdb111c336466f888e19ba1e4c39307910f161c983c48ce3111c338420f808e083a1e3c393078d042e022810a97af09ec5eb4b37888a2cda547c045151d308e5d086fa98431b341e185e88edf1dbc03b4b4180122d043be44cd8a76133260fc2c3058207b43a74c1d8e4a19f414587230cfa061414d87d58faa0d5a3a5c74b0011306e30e8254983308dc12a47cf912a1f3a60bc5c503c121e644a8878854b0ac41528084982b08d418c48678dde0c623a6c12b00121d343ca47ff87ee19843ff888310cd1ede35b85ea8f27220c3c987b7025600141154b9f973e0b62609c43108660962608cb9d0df5303e1668c0d865a3022605c2cd18131bbc11c8318980f077435e4c058af215dc55f4c03980601da1e6c58f079a12f2601c76911021e8a600c63d0ba92ffe326868a899b03743e344c7898e1ab42664bfd8db61bea5fdc6cd078613323eac7d500ed1dbe434876e863b10942394317863a1ad418b4bf98a1a143c18d4bf1932e15c44ca4be597ca2fc2549c89515252fde1e184c497eb0e642ea4bf388ee12525f8c6910d2610c4305840a97df0d245f6c64d0e49)) (q (ReplayFast.packedGroup 6 0x1ac438185ce96d318e438b406989c206d406a852f171a2e1462b814d02a2165c092812700d2117c07f8783101d019627081b5140a0cf432087170dd21bac5d38b69120e03542978b870fb61f843cd8a4b1086054424d859700ca0e64224843496d30cf438b86e9140a1bac5d386a9058e01cc0b8816d188e03845b481410f66063c0ed82ea817702ec4c14ccf8d862872120ca9f0cf902ee3398369058e267412080bb12912f9637486330e2d02ee14c80bb0e162f942e740bb8532333466587db0f76274c16382dd11c228142e085d10b9e10b401b861d0e0618cc35e8ba70176145c1c880f102da081c03281e1043e092a666c6cf13a531f614c8c7297cb17044e9cc7314550906502833d0c8e0b7438b86b10dd21bac2e98ba7006e10bc12d825d04e6090415d801700f605040b680f0892312444c9897905e225744e98be505ea26aa5f2c99317ca31f45084ccb869a30b243dc01110f533261a68b8697cb257414c8be5198f07a449f4be593e22f941a088fd01a6069c5c149d38e661cbc4d58a11053231cc50781e918de24fa248c9d30921331617a896a98f70bd44c049d398f6274a65ec2f512fd274e4e981e91979330e0f98cc181f20baa65fc2f5130d32f649982f5125d32ee4d28cb585ea25ca625c9a91895274e4e980db0c8e1c643888b7906821ac4354898711e2173436b82bf0732134461f87cb1032126c5ba852f08ee26bc27789ac98f732d44e98c7a996f036c659ca61147a1f6c64bc34d06dd212e008884a98f7325c142828f18f6251c49e86390d261c4435886e90dd617342118844992f036c64b81a7196632da65cc03d0076047265ac29913a6036c64b81a7196a32de4778c9b068230a265ac2991967036c2f84cab81f61d3a64bcb83193631ee3238c7a97072c1c53049d381b61ccc398872f13a6266c4d98a23164f0d3453081b515ba0dba4e9c733170625b44e9898695e7325c26549d38e6632ac1488933057e1b2c593873313a632cc478847703522bcc4d64cab857e1ccc65589ad08ee2cac659cb270e66274c4788c3f14ea2a12658c3b9195f19342f449d38682274a655c2bf0d962c9c270873301b632ac5798b2b83d224ca579cb2709c21ccc06d89d3068230fc47887cb15e614bc5b38819108613c408d8a8516561642655c2bf0dce2c9c397873305b21b2c3e48cab136232344d285fb08aa319a655c7c90f7e1f0c54c85f70caa1b04340858b0e452e0e39880db053217c45c1899699471f6454c8728986706d41a08c329707036c14c81b5193613844e9864706820dd447787db0a5e17545258b82993707a44984c798aea03fa5f0c34f06a21d524e9c64716ee1c5a2f8cc7914c1124624885f113a631f44b24b718fb2275e54c8ca693a72f84178896b13022dc419e833f125e23b414789d7034e0dd43ec8a990dae1b244e9897a96e31c6438a862f0c7e1bac64f45f1892217c45b88c9b05ea254264dc5f117c30bc45b8cbe1129917c664d829916e21b2c65182f1115e257c65287d90fba2a643d88cab12c21b5c27c8957078a015c2fd85f1043532b63228633189917c60f986e7069a31cc36189630e4a19342f84cab994a1f6454c8ca31953257c653c6e7069a2c4a652c29918ed31364ad8c4c99471b2c1788299069a31cc4b18c3d12ae30c44b084ef15912e3e0da81a712012dc614c894d194625ec5b8833d067e24bc47689d7034e0dd43ec8a9913a52dc638c87150db21ba43758c9f069a1b0c3258b8f125e30b43ec8a9919261c9c5b8897c99471b24651833d067e24bc47689d70dad328e38c87150dd21bac650c645193f25dc00d80110032217a618c299036a30c41b944918e5e124464ec98105e22592248c491193725ac64cc2f1129d30ce1ba88ef0fb6292c5424acd903a1e1243ac4550d0221dc43788750ec230ca248c733092225b41788acc992f04142c184c49913210c43a4a8589c20354297849489231cc414c84910d8e1b2c4bf897d036a1f8e1a68a851929124614c849119120bc43f14c938dce2c4a647c5c10b9d1f8e398896112be1b9c1a686c30ae21f8c6474c8999120bc46494c958dce3192649c29912c61b0432a86e7069a1c9453d8c8e98631f8442187dd0fee1e246184c918d621acc2f782e70995323e3988373036a3212644c72f0e6217046468c8909c617441cc82f112c20d345c54c8d8b8213c41e18b5d0bd2011c1738209040e2bec3368489080e182c645c3ad0b9932261788956990b0bc44b0449185321cc44be81b50dce0d341b987d90fba1f8454c87890fee210c632849112fe25cc6428c87962625ea642c72f1901320e2f485ef04fe19b2640c3c30b822d742f4827f0cda182c2e74c7f8e462a0e54184bc98fb18e463dcb770e2131e651e87db18ef0d341b64c758c3a193433e4c738dce0d34638c36d14f63192637c5c1160531b622485b298d7115c634c44b18b1319e2e087770f7e1a0c340861d0c9a17342f4839907720f5a589c6c31625319636086550e49318e3aa87ef077d31863fb886e98bf18f43454c5d8fee2262613c011184d316e50287190c5e18fc5d386eb0e2930d619b86410e312e9e0088ba69857281461a8c2a98b315bc2ba8abe98af01440d9812098ab1b342fd85e9078627aa629ca23137e28825f2cc3517c92116008884498a311ec24a4b97972e) (ReplayFast.packedGroup 6 0x15c3fe882710ae0f6c1ee8bdf0bc217741ce839b08b203ec07e81f51a0d352e43b889f0d021c8c2248d4a9b131e2441f4d878bf20eec36283db07ba0e6422485cd0d1216e432685dc9b0b0abc19a83849b071b0c2b887228cf71be4551867a99631b0c40e8a99097a32c43914d8189be126c5b4839b157d35fe6728a6315f1082e36385ef0bd209fc1054c458d92311253bc49714ee04726bec5c514cd35ee39d846909f216da6bcc30d015e35de185830d0c0a04ac3cc88069aeb03540d38b7c9ac311e42928d610df535ce3128291173135c639f8b7e958f2b1c2c74d6f91da039c42f4d6d8206122457d4ae589ae2b926b5c439087633fc63083dc9ad3138c1c5838d0712254c4098b7495170a645454d6789ae2fca6b2c3c30bd217bc579827f081219b252dc52d14b5358e60089309ac3222c40a84929abf27941e18a169abb17045334d5b88f6125a6a8c8031aa135662b58bd083070314680417582ea060c2c84d578dc229ca6aac1750239354e35085e08ca70a2c3294d5185122afc0cf835106dd0a26144834f06d9353e36785c91a9b081c2f54d4b8ad616ba6a4c76b03ca1d2a430c62907ee218232ec65d0e49200e14b81b106e914fe401853e9a8f05ec1864d458a6e350e31186f69a8300b41cf4d3f96fa048424d804d073d34f665c8cef157d34ee49d88a9126a2afa69cc295121534de02981209a6b20742604d3383621d52698ccc3023d34be2e283969a5b17142e94d2b83a6086a694c1fb0435194e329867c9987330c10d4b9197221172693ca090036004400c88689a4b15ac3934d23836a0dba690c29906d9347e22485ae90f727c443d4d1d8dd21bac6254d1b80a206940904d198c721914500801b0022006400e4d178c72251a68ac6e90dd63132689c8811001344616082c303da1d3c5f04d0f80a234360d881209a1706b42cb4d09835e0dba416ccf31059341e3a5874f0ed6194c4004d058a3e1642681c03d0076047a680c2dd058e0c1267fc439087e1a0267ec411081e126a67dc8430b2933e61ca83970d7933de21c843d0b2933d6228852b0b1d33ce24a8417092d20b63a9882d0a8133c6673857a99df0e341c4849699db1b34640434b833e0d2c1b74ceb8c8e1c5a674c19f0306046a673c47909fe1252672c0db14c1338e23b847b16832d0407f4ce180ee1dac3f3874b08f6125424b8417073d05de0bb81790e4d300e60181b899bf10fc21e872299bb0e341c7887893a71b9c2ba89d2963b1b9c1a986590e49076658e85d280cb019449581d91251335e48e8cd683b307644874cdb8c9a17aa66cc89b0f7a17720ecc91103b231de178890c8e0f187438841d98d96247c06d82f51226076463b89270e0e1b5a66ac34d0e4d1c1e48f80db03b21c1c48c84e314c21f2c40c891d19aa248c277892108ee125c1cc86391492173266accd5123d335e008801b0032212263bc0db05ea244c0ec8a610f860afc3658915114a246c63b891919aa248c66b85b10ad6138c06d8a61147a1f6c3e588190f862a643e782bf0dce0d34659836d0e4e1ca4186819f03620a3434b8b3b0ca2140c3b584970736202266bc8a709de24841e2847715321b9c1a68b830d8621e439289250b7232ba63bc0db05ea244c0ec86cb0e0f1c1c36b4b83869a3252568c6e710f11c1e06d8a610f862a6427884f91242329c49141d98e622c9c491406580ca261450a899f14661c1c0ec877385e225a20ecca310d96281c47180db057e0bd44db8a610f861f2c51e8b6710321f6c63b8ad113da015c2718b7d023a06d40cf81b1144e1b5c2778a1f08ee03ec24b849507360e7454c87cf0dce0d34361872506160c341b6887904ce181c0ec8503174a1d643b94ad19462036c63b8b8319aa2b445134cd581b62c9a5c1c0db14c21f2c5b384d109f2289c0da8b8319a7085c0904c778e762c9c5134707930a0bc450a896901b6267c24880bb136d124617a8984885f1ea40fd4065892226740328707145e10bc4b382bf1426036c63b8c5b05b228f43ed8cd3136a0d341478b8712920d044834c778e0e10bc4b382bf1426036c16c8a3d0fb6334c63b89b499a728bc61a85f08e0f284c4b380db0e0e02ec4da4cd18ad62a8632a86c10e451c1e4b38aa1085e1c1c38c442f9426259c06d842f145e1cdc39a89b5164e2892217c9671426036c05d89b5085e2a8619b85f0885f284c4b380db017626d45028aa10d621ba43758703174e07a42e98949085e0e0412e4ccd81f2046a5b4c4790a3e1252550c7070e2d274e1aa87268e0f259c32385f183d2252205dc2990be101965028a1300ca02ec5178c5b06660cf419f89b51292241c14781a701aa0dd43ee878916fa27ac1f186b10dd21bac3838b73174d0f8e31c8710817701944ce8a05142602ec35886e90dd62e9c1f18333067e1c1c4da8907069a069c06a8b870fba1e245be8b7313d50f8e509899d00ca02ec3748a050dd62e9c32287188177260c163871506660cfc48389b50532069c06a8711140a19143198ba713a626d414c83750fba1e245be89eb0fb22a6466685c10d7a121c2888a1d069a1b9c65386c30e4a289432685b10b660f8c2f440659306019417689b480d317dc32a8aa080cb260c4ce8a13017628bc39a8a25069a01944a48ccb0fb21f6c3ee87e115321e6c3c48843194e01a4483833f16d2))) (q (q (ReplayFast.packedGroup 6 0x11544ca8bf109b2379c4888299036a38322c5cde90b16263407b86d30e5e266c2fb89990cee3204662898701ee1cbc4cd8299174a265c67a889f149a06d46e24cf5974a2fc466289870e520d4467a4dc5998a0dd44c34cf5974a265c662898701ee1cbc4cd899517e222d44c4898f0e52360c1a786e30dca276c707467781ee1cbc4cd858b0bee26642e0898d0da633144c38ba5132e22d44c4898f0c9a196433b85e907720f0c4ca8bf10d86384432385cd07320ea44c984d308ee12f440f881d1502292c41d88990926165467a851f034606dc702458b81ee1cbc4cd8cc5130e2e944cb8de9053206d470a8cc5130e2e944cb80f70b1625ac0da834f06a21cbc4cd8e131bd20a6425a88b51312263c4288dc5133219541ba87d90fbe2a643df86810d82195422d84510ee21a6c2dd8c590e45162e662898701ee1cbc4cd8e131bd20a6425a8ba5132e22d44c7896b14fa1f643ef8a990f7e37144cc86550d82319439486810d3615d42c54e1798ca1a6c2ee4e13916e263470983c91b8a25aa70ac7dd06e93716178894f05ee37144884abb9576211a709c0f7132a2e945f886d50e5e33144c386f51336384c14c8de89c27265c0da837509b61f743f08789108616542c884490a3a0fbc1f3804b00620484062896b05ee010c04e8d9300c9384649882951c1f06d426d8e0d86ea2aae5558594954f2a9c2c84e0b8c66323a704c4d1132e13ac5f881b50b29381e1b98d570cfd38163618e05157e0efc371865118fd35263718d489c0b1fc43f7875917c219643944e0388ee12f2700c34f051a0dca6ffc481095535263728abe8b170a6422d858b1a921dc26fec6a10bb9334e2a584ac98731b9439149db88b630e207bcde712d60bc44a7891101ee37144cc40f781ee266c4c885d713b61ac437586e9184e18fc61ec5cd084609d6349868904ea19c24edccc5130e2e944cb896b05e2253c3658911036a03dc4cd8cd31bfa0dd4142828f1262190438987110682147447780d3187a1b5c349898d09a211244ed878e9bfb25ac178894f0d96244407b899b174a265c3ee87890c721c4c0f48931187a0d044c688ef1bf7034c3c74df98d261a2413a8af699a733144c38ba5132e06d407b899b132a2fc426d8cd306ea1f8442185910a3a0f8a669ccc5130e2e944cb81b501ee266c14789310c821c4c38883410a3a23bc2c880d3108e1d846694bb19762046a426c84d0d0137de555837281ef37a407b896a9beb11542fd868095bb2b7416c4c3388aa30ca6dbc6eb0a961c526dac6c7193713dc36b4c3389be165a07bc0f70bee0bc44cc8dc5129d30a6525849481ef33144c38299174a265c0da8dc7198a261c5d28997036a1b2c14c80f706ea1f743ef87b10fee0bc436b894f09a2176c4c684f7187a264c4ca81e908ee30cc49845db88aa015c3408c6704362d7c2ed899881ef2e94614861d1b6e1c6438980f70d621bac2b3842b0b9930a63658cc5130e0a645d2899705e21b5c4a784d1036a37d44c68ded09ee26544c9847701b6326c6198c290a3a125440a883f1b6937d60da829908aa371c341484d909a17726f1cbf10b1d21562ee885510a21fec44c84bd0d3a360a07bc9910e321c4c2a785631bc503ce079800d01ed37ce37487129bdf13ac3ce4ded8d9230f26f2c477092a12f4525881e9b8b07a4647864712612e966628731174a264c27a8dec974b1cc46228ba513321b1c36b88b709f20f146f286390c6617046414ba59bde13e44c68de50e6231144ca8639133617d432389311b8a261c5d28de89be32b7461f4def8e6237b25d2c8b51312263c0f4894f067e23bc5d28d749bdb1b5c365896a9bd721e43e14de99222379e17b896a9bcb1cc44c88a490b9d2ed614c81a71769378e3748c269bc30ed42ea4ddf9aae19f26eec4e51bb1376e1dd8c7e9b6f1c4c38c86e91b6d36ae02b8daa9bb306d414c805708aa17ec090878b0f121efc3ee883f0d020dcc39085949baf193432a8d4f133137563988c449b6f26442a58db69ba706a408d4b0b8c721c4c5858dd18d6217326e7c42b0ba92ed65da8d749b9b1f741b54dc59322373437586e91b8a309c2ab87189b9b1c5438985471b89372e2a987310e292e2e2728b8a9b931ddc4204dc79aae0dd26e2c9910c6619146134dc38b8217ba6e0c0f91b7f15ac4604dbd932e13442758db49b771aec2564db98dd21af26dbc55d184d36d65f885908dfb1bf4551867e9b6725ac37089849b63068c1b74a7594ea0b625dec1b51779355e3df87de973b035429d8b9d1aad36be36484eb14f10ef63f683bc9b5b035c1ba8021138136ae3c481209b4b09dc6d24da981ae00840908787149600b45ba48699b4e21a460ac2d31829369e16a8135063536960ed823e9b471cec36b4da185ee26121e8c7d90fba1f7c52987890f7e177409083d10d01367e51e8a4b0e5535261b987bd0fbd341e0f68d48974b1e1c5258785103a1d8427180d50d8a11dc1dd8d6715ca33cc5ef8527073a03ec5d28d069b3b19542ee417d829a05440be806b0ece1daa6cdc9691b330bc44c24d97877a1fbc40047718bbe17740fb877097b72d9c421811b17b616423b8c7710779034602680d10241365616782d10721293e07e80fb149d364e1d485d11b231adc2574aad955a1c026c7cd11187d363659f8d8b954619f2683c3bb09c6) (ReplayFast.packedGroup 6 0x262c477899308ee1b0c07b899f0db61cfc4c3873b133602cc45a8989131e0bc417b894f1222036c37f861d0c46187c64789990caa2b54442889111162a6452688150e46339c6a846ff85321b6c59f86ff1b1a224429285370ca2376e5268d509b8b20844cb898b11de264c23b80f7133e1b6c39f89870e76266c05986cb116a26244c782f105ee253c48885f713321704647861d167e22144488cb1149a1f342bc8803051230fc3b581ed03ca0b0c3a54ad59b8a379a477c0f7133e20844cb86db0e7e261c39d899b016622d44c4898f091e376c477898d05ee0bc4488894f0bf637a456a834f06a2224470f86fb167e188c6a88abf0a7e1f7406987891a352b563da8761149a20844cb873f130e1cec4cd898b016622d44c4898f0532015c6f48803051234ac1a8876b03da293c3a580c9023923be410899709ea03dc4cf873f130e1cec4cd82f712222b544488a4d151623bc2aa83a91c3b2b6451b4ddb9042265c27a898b0d8603dc4cf86db0e76266c05986cb0aee11f470e898d15aa221454c87230caa376c4cc4ad58db61bec59f851d0c3a2b5270ec47d0aee03dc4cf86db17e226646ed8e19967e378e30e8c8e9bb722142e08cb097e311f42bb86c30caa376a410ccbf1042388a45bc34f06a22afa410c98b1c321b0c2c284b517e2208407b899f1bc6148445b80c50a5a264c0da80b3116a26244c78e0f0b2a38746a887d915322f441a78351157e115c4c68e2589ee364a70ec44901ee267c36d899b1c3a2cfc5ad8885050a0a3c54c89311b06193431e868c9c3b03dc4cf86db036a22d44c4898f0c02360c44f82f1149a253c1b788030192035c5f08e1b83ca1d3a707c6db1076211c41e8a99149a295c70d8d829bc706d407b899f1042262c05988b51312263c707899b1bc61bec38086950d3a1b7c70e883b108e20745268375053a24dc2b880fd097d378e44788431c3920862c2898b096a02cc07b899f0a62383c4cd862308a2208444788431bc5208607b8821133d22de45b8e2385ee244270fc61f1c3d38861468937157e387e36e86f89c3b262c05981b5151922de45b8cbe9c2b19643288abe916f262c2b886c301ee267c2c284b5016622d44c4898f06d206d43a28e1d1c1e048429680571326263427b812100ae263445b8e149c3b1b6c3c287870f122a6452b87dd0e46386e59f86011aa138660da80f7133e0bc44a786d505ee24444c584b501661b2c45b829906ea1f6c3ee87df14961e243d887f70bb626345d189930752385406284b31b2214742e6861d155938561d4812100962d441e483ec974711dc06d8ba29c1f16144c584b5016603dc4cf873d130e2fc40da86db15532aa437d4dbd95322f42688c36f16c6047a634c0f7133e1b6c6de8c29910e1bea613c4550bea2c7a4c8c1a914d5262e707898d1316266c39e89870e76265c0da80f7133e265405986cb116a26244c782f705e21b54488894f00ae26445d981210f121f7469188031a2126464cb81b50db630a44c9848100ae264445a8989131e031406984ad095e23bc28e842b0a9a0e6437d8af3184e2244445888f077217fc52687f710860f64144880318d21642707c0f7133e262c4cd86db0e7a261c39d8997036a265405986cb09e20bc44a78c291326120470780c51c270ea42574e0f836a1b6c61489930902383c708c51d146d383e37d8e0d97b6223a614c52d01b61bec445888f102a2f6c23a8ba2931726544c58cbe97eb30a441e4ac1991e26624c5c0f7133e22d44c4898f1582265c27782f105ee253c488829917ea0db44018a8b17c223bc4c5899301b6379c44887cd1c0b307c16c4de78db6375e59f86fb1a8a187c2928d5093170a6445a8989131e120455b8de701d2038c4c6898b0bf6375c2e28d8d0c3a173a5fac2f712220da46e24ac181ee267c05986cb036a2b0417882f7129e244414c83750fb61f743ef87e1147a295c3d887f70bb626345fa89930a5a2ca461f4bf589020ea451b84af0a3a03145ed45db8f7e17ec2ed4ac1836a03dc4cf84f109d626344c984550a5a2b0441e8a4b14ae1c0437d861d0d3a2fd42494de986d20a646e2836c98c3015422c850118c21a026ecc655069e07dc6a5cc65152f2a5c2f145018bea0eec1ee41158dee221c2c741118b0a1d12059c0f7133e0bd44c386db131e262445a82f712220bc44a781770df21bec20e851d0c3a13440f681e50b9e323c6ec8999132e1b0439d899b0caa0a646e2861f0bee0db41ba88031aa22f840cc8111022a140428188810e9e02cc6a54177910a224454c8a4d0f9a200c14481ed03ca37a416c869911021d545f0817706dd37a606481150e9e2f841b74de78db60ea451b84af0a3a031437d8891149a1f344018d1105b137662e286b7116e147429a852d11de264c2568de101c60e5a6e2c7df0f7e1f6c52b87d91532261c14c80f7133e19cc10888b7116a26244c786db167e1d1437d861d083a187c2c28c8f133217dc360865518ca1a04391834f06a2112427f8abf1012021c22c8831131a15ec27c84b50baa0f241d6804307dd33d629a8bfc998b0b3c367820705d5320622a859481ef03dc4b54bed899613140c98ba5816a041a33bca9917d9162e56e8d2281ef2e94662898701ee1cbc4cd858b0cee1b544cb82f705e224444a784e51bb2031406d80d313261e744774677932e)) (q (ReplayFast.packedGroup 6 0x3da527c03d149d01a63608068980b10f460247d78d8631fa1c3c7d7070d316621e8c589b2f10f46cb4e958d6e3a525f8c6e517e121a6196886899c700f46714ecb84220192579c6d115e5268e0d689a299231b4464848f585a623d2188c2c50621383e3218e0e974713845d14d618dbe358260cc635183104f6378813c97b30abc5ec4ec98e762dfa763c5c116e53b1631d8b72919312244644e8d8da23a32729ce5d1ca53b0e31c8b049d8318cc68c4d178c8e345a61ac7371869211649e8844974f28145d34e398dde38e21dbc049076d0f2602483c8878f01241e343118dc2088c1884ebf83b6083275eca4b1cd52ba63978ae89d771aac5784eb984720c7a0abc6a90d5e055a031c06304393ade31b871287af11542fa83d69d6b2d8c08d4eb394c61c02758c5450aa2006a5d8c4dd17613abe4ab8e9312bd3ab625585af084611c272bca13090228722bfc1950a22160a09ec13d05aa005c00684090afe395c18f4dfd8bea0eec40e8a531bfa1302755c3991d53036c5724ea785a22192752c2030d9e370a751c0e910c92ebe5d7867c9b2f15c42b78d969d430ea415b4e9f8dd218cc3894e9d8b721a8453485d09d3706a45a343c580920f1274cc84319013a5e2b881149d2b12ac2568037016a0e5a749c5f50caa2152748c5c903fe17aa747c3990ba13a362448103099d3a2e22b81b70b2d3a2622b85949d0f0cb409a816e9d0b15c4589869d09793a0e59b84ce9d031b6c39144278d161a4421380a508dd39fe1a089329cfb139422a88869cf723b419a892e9cf32d3c1da8e790b86157c2a68010910f06a429a8597110e1c0273ccb4f01d21adc2584e77890a02d42584a3f847e28fa73ac61d0b990fae3128b3e8097112402583ea821302f40844361878630841b084c49ce71b041a7865f0e4939c624580189cdf109c2394bf5835e14bc5fa467589a614b42b886db111620fc44c86f70b1e19d46c14e6d81aa14ec6084e6b87322b92734c6ed05920cac18d4e678a3a1c52732ca270e5e288a731ca150e5e2842730c2cf05a2217272fce5f0e7a1ccc5184e5f93661cbc4db4e5d8e761cfc4d94e5b90ba1cf400e4e59895a12ac07283909caf09e411f4bf597ea164272ac9951021394e4d7873d1445394632a8a0e9c9f393c50684db1415393e27084d7142d39361c68389093126761958333133a0d344da418d836a38ea084c18d0211392e06b804f02412abe2738aae9c9314ec6b34e47859e0e4a5a3c535155123ee5a3866c909723ec4254e4587c614745e34e438d8e1704720cc830bd2182c647485587761b0c26c857110aa1a6c3508c7e9c7f28143198645174d38f6502863f0c5e2e9a71dc05709ca048271cc6ed0de2349a13ec27904fa078271bc48b016e146a71ac019002203ba719c92f1c6307a44874e2f867629c2291c5230ade1642716c4550b1d264e40085298a52264a132c2650b2e164404a81850ea938ae0a885030259033606682d89c53158c31f87169c1307047044e278cc6171c6104e2381662672707c2ab16d538260dd80849aa7354c25e476388aa1d8a6f4c1e71319379e24084eb0959376636e86210df137160da83749af714b46b1c4e11789356654c8d589aa31bec5e8872509fe1074300853e80c701f40314d4b8cb62afa53dca7b1a4524de14e8623126d32fe39f8652820f064c0834cab8e7e31124ccc2d913321bea62fc555146d2f6639e8c5e813f2fb42cd84ac813b13e439d846907ce0fbc0188043013a027c6bd85b50a122f6264cc1b51626047c3b0889e98d31c9c56285909753120427586c91b5e2a945f68193095a2c7e284858295ab1cec6224ac181d62ada551c11d150f032c06c874a933703ac5d48ab68483319432a8240816702cc4b549959532360a136c6df17a609b437d49938dbe1bea4c7c6fb0df21074290880093131b6c37b8aa3163d176e14b81b706e915b632a8d4a84db295c40f40f78ae615b455f40b39932388c059826d13261b2c07b85db133522d636086550bf60a6426e83bb17e231846ec8d51180a2a1a07bc0f7133e0bd44c386db016609b44c986cb116a26244c786d709d613d44ca8997036a31a429085311c1e38242248ac10c3a1a4c34482850c9a0dd453d8d8295831b6c5ad8b3f050a22143488a990c9a360a4ccc0c50a3a12b24c6c76b0eaa1d2c410c88101920b622edc5db132e194e27a86d68bb70bd44c382f7122209b44c980b30d96176c64d898c8bb70a640da83750fba1fdc3d887df09ca176a136c0f7133e2664268826d09de2b02136c0f7133e2664268826d13362b544c682f7122226544c78989116a32fc02b80db0bf62f1429285371956208408e81e503da20046878a4f0c3e387c55186529957036c02b8821023a07940f68caa95ab266426880f7133e13e4560c997126314b45e2426d9332134407b899f116a26244c780db05ea261c5e2852d132e13bc27c8995131a11dc17b891100ae358c1cc8ad51b3e29dc40d87db109e1f3440181e905b224c40f286990d4618f41368ac09ac707a46b14bc581b62f14448888b0f9a20545cf4bc581b62ca437d8c3f0d3a2f1256ac4d101ee267c572849b132a14b4277899684db0eec2fc81ed0bba17841368a4e933302cc4c5c6cb0dad23be28e8bfc90431e1c3c48a570fba379a37fc88b167d02ce6e28821132e) (q (ReplayFast.packedGroup 6 0x6642c6851d0b6627e21eac9bd118e110c222856f180a11744fa83d307aa36bc6b089f09aaf1b6c435886d1532295c39184ff0df52806045808f06ea1fbe6ab86808da73c5c4fe42b9940a3c3c03f86d3140211042238a050d1a020c344873d0fde0ae4121872f14121b6c4d4873b13f20a1478b89fd137a110c21b84451b8a35ec5ad87d90fb627c454c8a571b5e1bec4fa85210a62360c792c65b10c100c61f3803100851e9612a825d00e21e92791cc2f0be53c86019825c85d30ba42f94f1f83d2256a78ec44300fe110427b83e715d60eac0214f1b8da229e278cc293157d3c5e22184471e2b1b1c5ee4f1385ee281258acb1513513c46178895a8fdf3c4450246d38fde28143698f0f8cd2256a369c93d03d21b4a58ac2f512ed1fbe31e8a008da73c4448e466985e225da13ec51d0ac231444f8407580ea0bdc17f896c80eb368433480750d9625dc03a86cb0d5a1aac1b482d30da62c6c13e86450c660d9c00d81950a9e233a369c3310dda0b4c4518319027208f400d86d3175901d6376833105a619cc3f787170ac6153c78780750b9608f430d8b1506313c3e2018f0e8fdf1fbc788c40108060fe4787c2f7193d3c36398855b0e292c56140866e8fdf1fbc31980748fdf0cc437681df8ac6191438b407591ea0cc437682fd05a6003c00b801b0272153c18f807503be29fc07a46698ce6172436381ff0fde17ac17f82f7130a1b1c2e482d30dda1af419886ed05a62ce4334489589f213bc1e246698b920b4c35987170a16158c00d823d112a186c334831902620d9a47ac32d002a003c58a823511ea3c0a54ec6db153a3482785c6c70bd53c26361895e8cef19dc3e14ef78fb20db2217c42f17c123d600a800f162a0cb40398ef711e92f560ff8bd49e0f08441814f058aaa16ba781ceed04b53c064b2829912193bee1968015001e2c5477d88f5182a1ac45b6c64916d93bfe491829914453bf636a83849df708d41968ef704b600540078b151dd93be636d8b129ddb18d47764ef7846a00540078b15065a0b4c039806f00360d6c2e588950dde063c43e827d06cd3bd62b88dbc9ddb192400d4edf924624644908edf12493b8e4b28c6512c539c654c8c87990e25f2536c235002a003c58a832d05a639c42e2827d1dc60ebc00d8635112a096c0c78a6c9dc7171425585d30abe18d400d4e71846a00540078b15065a23d42af84ab085a1eca6afc3a30abe12aa439c3ab01d212ba10cc6d505ee0bd410c82df040e011c17889610d8e17044fc8c8f15e21744738861d141a0e641d68391144e036c6b68a1715ca1bfe40a86fe84330bc44b089af12460f2c36385c10bde2d742f580491abe19346478af10ba218743428873141a393c1cc83ad1446036c5728d950532206c40b82eb0ec21efc07c867d04320472738c5c1191e174438186450c660eb435e8e7107212eb638984310e292b5e56b82dc80ab01545d64edf9d26249a03ac16b02de026403a4e09947a295c59482d89b67152c2ae8c9e9b0b0d0432386eb0e2d2c5619681390de222ac58a4ca189ee28da628c0db092930d60658c5098370a6c1458c5897b31bb45f28ca10e2d0ace76e894d1dc6260c1598977116606ec1538e0917b218f413d8254947714b46bf464381fe358a159cedf1b0a306c76f82af056622cc4bb835b00de05b451d81390c8618c464f4c1b85663bd40b58edf02e201bc4b58c35130a3b744a68db3055e22cc4bb8c1b1b0b3bb46c24c1b82460afc1a4818f061a02143e78279110a306c37c4ef59dbe0acc61a898512d636cc76e894d057e031453082af1dda0e143e187cf06920c2c1868a411116090c339897512de1be45fe841d0c0a140c4304ee39dc638ca779c1ef11013bae11e88948c7f18fc64f4ee7827205b276fc98305f60bfc719894c9db31c9c13787229ac706cc028811e85673b7c1598ed90a3a25e42138eeb1ac625f2213c5c31dcd0ace4c1842705660abc71944279dda109c1c283491db215544be851d17fa221454c86db162625ec777c6c909d61b5a332c63104a9109e7768ed9116625dc70481bb054e071437a8eef07fe10242b28665084e3bc62e18af09ddf3b647728979038a25f4270851d17893bb639e89829dd715242ac8c9e9dd30bfc7194ed99db2261244ac6ef11293b9e31685ce9db31cdc2a785631db237cc64f4ee58abe153464f4ee385fe260a76cc4311db13b8637881390635219e30788669dbf253476ec2fb13053b6e3898e291db3153c3178c9e9daf18bc3894ed58ede3b4e3c080fe9b7b348c6de87d89da30b343688481154a36bc5798045166e1bc453f85090642077c74a4e1b83da386a767c63b0c5a349a5eac2d30b922f52766c6c90dad3a1609c816e919f04e44674e4d8d6e1732710c54b0e21318614d8c60987b18ec61e4d978716365a671c38d19c52cd61db8da2827b004c09e4aaf89022aba3f7c443088e17b21e6c52d0db61bec4428a991b06134c40e84770d8615c425e888b102a124c4478843079a2c4c1378b35030210fc01e85910b1e024c3aa87ef077e103c03b880b0caa117a60eccdf183933be14e8e2087a317d41e84ce199de33826c0ce4d1b010d8636683609acb1b446b248758bf621d2646c6cf1919099667b826498c317ec6304c6b887a31aa70ac6c31d0931fe21f8e1493b710e44ed40f7887a) (ReplayFast.packedGroup 6 0x1e043b681e9036a1b045158a1313522d444f585af0bf6115438f871b08851b4e3b6821503d206d436186c1127a28645168945141e1ee424080c5194232cc4f38e231bba0cbc369493d8eda085436186c10d7e1e2e0f482110b82323c2e8842d116a19cc3c586470c6624fc719884519060ed43758a7f009236523c5c6730f1624f40628ddc916b345c4a5863d14611e063b6821503d21b0c3608299042e1e0406289a90f7222d46478d170f1526a651589491aba28ba45ac2150eda0a6410b8781018a1b0c36087b90cea286c6f38a108f7328646f38a0e8ceb07a4647861d0c7a2cfc49d8935115219d44484781836a1a645d9476d8d321db410b8bbc8edb1a646f88dc4845b06d434b8c5110362054526883f137908560da86970a3a08b410a80db18a2206c40a8a4d0ec220fc0908591042e26a2116c1b50d32034c1164215836a14741fa81e503da085414c81b50a3a277c33983f511961b0c360869906ea0b643ee87e1018a03243c48843116a340c67b85970b221d5c22a84510ade24f44c988070bfe1e921fac69515521bec38f8a5e842b14740da8699042a08b65d982d9042e277a10ac1ed03ca27f40da86c3018a032445a82151a460dd41a8871f042e164442387611a062d0408f421583ca07b40f486c30fb61f743ef87e1147a1e244218d0319ee165c2c8874900121d4438f871b0aea202c3dc878101fe358c08f898d00ae085410b845f0eda0fd411649fd836a1b0c34a869919660d3464b80c501921f643ee87e1116a1f3c3c48843061a340c2c885050ea215d43cb812a93f3345c2b0871313eb1cbc48249f1930a25e42b088ec9327283c4c98a0a93bf1f2c52088430fba26f62c889a98e3e0dca4c9c9e1191a25e24bbca2b143a2d744f5495b945628744c18e57142627ac27484471ac924f650f8a2d130a32344f6491d99d624fa465ca13120e158451944118b2210442ca48c78dda1c5a45ac9d5138e23cc4e18def13b11fbe50a89090abe153469347a58ac2152c2ae884a8f17287c6f38a148da71bb468b87168c5718ac33e46758f9a2934691866990060a241a881ed0b1b07944c644478b921adc1e184e915f629e457980450a123a52222ce8f16e9110e3f7837287af0eec1eb4401836e0fe614e837487ab116c68542b98eae1fc213ec4550bea14b44c4415f852a16320aec3bb097900c64bb80311e262472041cd9f112d02063118700806300c4502407f8c4614f4380403192ee0fe40ae8211057219cc46584430106020403f844500623a340af89f90e621cfc50489a905760a6478b89fd0bee19546398d8d1c461874312893d065a1e920afc15f0062110c2228daf13e213842c2815d0cd2256c06d83f9057219cc200844706d20a640da8ddd0e8a32dc4ef8e2309e20cc437684c715e603e435b8475170a30843c3878b13fa292c3df85f70caa09f45d7403193ea0f5410886750da600c44ef44418d3a2a82018c585057219cc221807f088200c457f46d387aa0ae474986d28ceb1b540ae45af836a10de14c8abb19010f561ea815d057226f4463843713f21cc439f8a0913521b6c14c85af09f213d44ef89f10bf614dc78b89fd0caa22d430f8d8c8b5f19a44ad815d13f21cc4504873f13520ae414c851d07f2050c4de88c7088610dc22084450b5e06641ba87d90fb62a645258a571c3e2cfc20e8f1713fa2a8445a857713be14fc75583e687ab19a44ad83f902ba0ae44de88c7086e1104222899307aa27e4398873f141226a436d86f705322ab40bb8bc5033227c427a8f0487ab084415c844300fe110478b89fd0cea0f524c9c2110572110c03f84411e2e27f433a899313f20f5674983d513bd264e78b89fd0cd2256c0ae8211057226f446384370e621cfc50489a90db6187c31186fb116a05dc4ef8bc51e3a27c233ac66912b60574268867513f21cc427a8a09178a27c233ac4d10cd2256c0ae82b91d2615c44ef84f713e211dc6288815107e19d42c88a09036a1ccc4d443f987f22c52201ce1b10010fe66b08a410cd2256c0f682b91e2e27f42fb829907f21004201884b15d628244de88c7086e19546c6861f0c462a2c06987db05b2295c44089929ac30ae41fc84010806212c3ee8a8a95d71b4c0ae873313520fe4200840310961cc44fc81af05720a641ba87df0f7e1f6454c89bd118e110c22285f70caa31cc33e86811c4618743768aeb127a0cbc38b85671b5e27d45a18d83069e0d4437186e513b52bae3348f1e940319542fb82910b1b18946c6415d92ee057478843d587ce2bac1d680428393032470d415d92ee05740afc2f513510576369815d05720a6432a81e9127a1b0454e8a0907f231cc7118e3902bd05761a68e2302ba28241fc8e3903d224f40afc32f15bd057636986c1057219542fb8299137a231c21b8d8d0c46187c0ae868110ee355c6ed415d857225dc365815d08b611644fc8b7f13bd057615c82990da617dc1ea86551b1a189449e861f0c46187436d8351069e1b0403f82110ce6020c1b482bb137a231c21b80810882111455f858d0e4615bc60289f913ea13bc2da85ad0392057c0ae825c8b1b231c21b82b9053226f444f87cd0f6a34ac0f6898c87ab0ae432a8d8d0c3e188c36d8351069e1b044de88c7086e11042228a01157e1d644078d570d020f54550889f112e293452b83750df6))))) (q (q (q (ReplayFast.packedGroup 6 0x138464689a51c86015c1dc8b5f088b1fd45258444955b164c05d86c30d821a5c34c8aad136226b44d589b315c6134427789af15ba26dc7618a058732281256ec0db15b92b8e06d89b3137e26dc5648e5309c22b762968b3a955b164c3608cbd0b260bd44c085c114ce3ba2431c2f512f520de17183848f7331bc515475f9856155c2a38ba70dd23ada2c9ca130b2628cc3608a2b03d231bc4a445a1815e04ac57180fe8b27164c34c8c3f1482222c59f861d13061b0c50e86c1145616844f589771ada081c314c865075a17522d0c6c10bda28aa2c9c6970d3230fc3e588191482222c59f861d0d8228ac2688b75042b0e6458240bb84220b5c1b480bb060d05de34c82d9018a12b205dc0310176085436186c10d321afc2c983cb00ae1684247875f13f6235c50c897f14420f1c277848116962a9407c8045020605dc55687b91bfe0b643e28037075e0e4452081b1033e36542e2801b0fba222c35e85ff0dde0a2459f8bfd1c461d6420e8ca51996218c31441778d8208543af8a2111ae27344fd85a10b26015c05d86950d3214742aa86fb120605dc0d38bbe8ebf16842c983cb01761afc3af84f50dae1cec41b89bd0c23290430849bd8b821b0c34c86bf05b207a40628c8f1bce0f144a08635190520de34a86990a3a15542a885450df622443e682d903d2034c4748c8f0c6a212a3afc36901761bd42d086bf0d86085450b84eb0dae1d140f48d5d128518464458e188b43164c05d82150b4218442f68a0c8c2316842c980bb0d86184450585ed8b8217b2308c4ef0b42164c02b80bb0d2a2b242e0873b1c860ee42f689ef119a270c50885fb191e174430e8399167e222c0bb87f707b517b634b869901b630fc27187cb148220644458497167e0e6473a45a1842a1b0c36089fb139a235c50c8a21141e168456a8a288b27085436186c10d7e17b44fd89cd11ae286451089e70b26283c2d0875e8b2713bc35f84811d9228a42c98c5f120517b610a86c30d7e08642f689c711a227cc4f18ec9143616845a88a0a8bdb00c43618215043202ec1b4821105ae1a6435f84ef06020fbc4ee88c313722b2439d89e90b2623dc2d089e10aaa379c06280e301d20b6441b8a410fba222c6528b3f1c46189477d89388b4302ec34a8699187e29043ee888b1bad0fbe62281cf89de35b41f7803109de0f0c5a585ed039e17bc30880450b920e5c00883a7874e118c1f343ef80620f0c6488d6d008e081c16f820905ce33e45fd85810b42021402d83ee8433285c4be89e509e2086456444158786027205dc2150d861b0435f8415017628cc5138a1f145a261433a89931462164c4de890895770f0c72149bd9466264c518829903d2252c2e08c8f0c3a18d43248d27190615f424383c31796233c4f682e71c4617ec2f58ca50c9a377a05dc415042a1b0c36089bd017628646ea8a20955b031406d87b8817702ec504c5c10ba102ee10a86970d320e6405d84d1141213bc2758a051419282626886c30d2e1a6450b84f5141628165ba881b0eef1f3461f40bb842a1b0c05d89df142d02ee1b4821105ae0c044df8399042a1b0405d89df18a6323434b86bf13ca015c27185fb16ea1704705881719061ddc1dc83da8177085450289df0d821afc6298a0d0902379c062803710e20b3c2e486bd0dda02ec4cb4a05842a1b044ef8c53141a379c2c980e31201277e3988ac8937b0da410882d7060d1e2e55780371ada0f0c1d1886516962e9c16785c91b71105610a86c30d2e1a6428e841509a219d44de8a250aa61e2c50949bd89a2147410a86c30d2e1a644de8a1709d61e2c50649bd89a2147434b869909ea13bc505878b81b62f1a33aca33144e13bc50f44158a3a1b0c36086970d3210543c58a33143e28b44c289931462164c4848555142a036c564859b137a19d44f649bd96ba0b9c5fd49938e763b323c5c51d0aae151c2a9855b0f151fbe27189ea8f171b0c360878b145628745098ba7120e036c2c98b3b145e138c71389ea8f171afc39886d68ebf3b2451444158a3a085436086970d3228845128a27137e314c20a85931202158450680db0ceb138c5e345938d32034c56e8a8a882b08544be8a250d86285c3608a21191a279210ac6c30d821afc2c2821509a2139427086750f0210545078a15137e264a20ac675042a138427284d10b0a1b0c360878b0a3a10543af85930902287c2b088fe8ebf10242a587ee8b2727c44ef8561143e28b44de89ec882b06d434c80d30b161c7c16c834f03d207b43e58a4116ce1d7c42187dd02a2164c1ba8803082a10e410b817d007a04624efc9f1120623fc47b89bd87862bca3c5c6bf0d821b0c2c2821509a2139427086750f0206d43c584ad194203144b989e713da32cc71189a9859a1bb449ec5c10d791e2e35f86c10d86161410a84d109ca138433a878109021e2c50c4781945628744c18e57142627ac57d83c3088e011453c8af30a26142435e84ab0edb12b401b8d948ceb085427084e509a21b0c34a86751406275446f8e57142627ac0bb8e1117f91b4e6f380e301d2217c1c98ed08ceb085427084e50d861b0434a867513f6273446b8a19141e279c0bb848117fa147465046758dea0854268858506d22b2433a8744842b06d436186c10d2a1a6410a876d0f0224f43698b5b06ea18743ed8a3d05b2031464787b8927b) (ReplayFast.packedGroup 6 0x13ac48f80db07de249c39782f5122606d465b89110dda39121f7c07d039e1b0c49084eb123e1d8c03e891b0d3206d41168cb70f8a147429789111216239c376833119d5073e36186c10d32073c1f7897f12f625e43f68dd5130a184461f47ed839e0fbc4bc80db0d2e1a544be84e10fda2614424c52d18211fb60e783ef12f225f4360897f00fa243c34c89bf05fe26044b681b50f8a31bc49747c5852a2c1c61f478b806e00d40b745938b822f9464143ef80fa1b043c582f70b260fbc03e89270da71cec564459387de01f40e782f7124e247c49189bf1af624aa1f7c6d313be01f40e782f7123e1afc36185930da60fbc48c85ed12551d8e17a8912845b138434b8c51102a20fc40d8761149a036c03e81b51c022e141168da90242165c0ba829d0ec51b4e03e82f71246073c48f84e101b619cc35f86c30b261b5c17a89130e8a06d46598911059a1bb42e086bd090e247c34b86991c16335c3228a051c99073e03e86c30d821a642c984810da6073c4ba896f116225fc487898115aa26fc4be8ba905fe26141e1896d12e606d427283f50a3a14d429885211bce12ac47680c5006e038c6598bb30b160b6442f8e2300a60d3c1a88a4117aa2afc4458dd9125d073e03e86c10f1600c435f86c100fa1b0c2c981cf0da6120434c82f712362454452892715aa26fc17a89231256244c0da84e507ea147429a85310a42379c25588e7018a00dc0718cb31766162c16c88491222014c1a78351148229b455f888b1bb2242a369c6950d321f1428e87ed110e154c2aa89850da623b2443c7ed00fa243c36086c30b2625fc17f896d0d7e1b5c3e2851d0ce61204247869912fa2ea43a281b507861bd44b989f109ca034c44347ed8d8201f43c587c50a3a01f434a869905ee1fb42a9855512561b4c47347ed8d7e1f1433987ec910f2f6c3e582d88fdb1b5c17a87450e12323a3e2c6c10d8601f42c984810d321afc6f384ab018a1f144bf86d7110e1cc43f68984910f01f448786c112fe0bfc4b68de7006e031433984810d7e25f43a281b51966388c376893d01720b4c42f47c58d8201f43e2878a906f2d2416c47c58f8a1b0c03e85931bce031434c86bf0dae0bdc398892b0fdb184416c47c58d8201f43c586730d8601f42c98de7090212ac01b80c50d7e1b5c17b82f50e8a244c49185c1036a2ab465980491222365454a41cf8f161f1436b82f7039e24623e2c2f702ee24623c5c2f71249164e49082f712f5111e28986bc843328cc2478e571306287451589eb09d21e042a9878b095505de22383c3155902ee4bf82f5136101f6360807d145602ec51781e91aba252205dc0bb0a3a164c71187c50d8201f451588df13aa08643618af91122222c3e687f714c2035c06980c903ca241c5a8874b0aaa27ac3f68a2509ca0f0461240bb80fa0864361848f1cae1f1450e80bb144a139c0bb8a4111161b0451587438d2a378c37c40bb80fa1b0451585c101761d0c03e85f08e87299c517471b89d228da05dc7c50b0a1bd4360807d145617044c180bb136a086424786c30d2a1afc339874312b613942fd84551ae625242e7861d0cf62cfc41b871b111e066474c48378d2a1afc443867b1732241c3268285066a20dc2f547c58d8601f450e8219091e1b0434c86bf14661f142a988cb144a034c16c87cb16ce1e3c4f584e90f011f1e37486eb174d1f1603e8219017626d42f883370c8e33ac5f286eb174e0ebc0ec45938d8201f451585c10d8608642478e5713061afc16686bd0dde1bc42c98ba68da7034c3e345938b822db42f8407d843202ec36186c10d7e164c4d8896d135a17042758aad078602ec36085931362086436189ad09d62b2424085c112da1afc03e86730da61af416782d105be396c2f583b50d0a1732369c5930176269410c86c3135a13ac03e86bf0d8226c44b685c1155a2cd44d784e5159219cc72f89bf0092120434a87c5118215ac2898e9b0b0623c40ca8cc50da618b464746d389d61bcc625855f0da51f162758ac90b821afc17385eb05c31a14647407d8b2602ec4d280570d8226c410c86c3135a12042e0896d0d7e26f456e8bcb05ce0b842f586bd0c2619b403e87c50aa2151462547c589022f2c07c84eb0d32379c75680c503321f1256ec4eb159217045568049090215f42cd8de7095600dc1d78d9518961af43068c8e937b02ec2c989b3134a015c35f82190d8226c44b686c3135a17042758aad00920ee45648481135e1d1422a84e5184a1ff43fb87cd0ec220fc56e88c10ad6163c28e89bc95bb03e4170811d0d7a03143828954955b2a9417385ee8b270bd435f86c10d8608642c986950d3225fc4bd848109d632fc564897d17521cf41dc83c3130225cc2728c250ffa1fd44ccc7cd14ae26622c9c2f512f6261427587330dad0866360859315ba086465e486383d2251210ccadd0b260864222c2f512f1086656e8aad0ce6164c35f85c10432390436183c310c508662c985c1043213842228aad15ba19cc72183b9184a32d2222c697088908662c98add155a19cc36186bf0432390c1e28cab0b262b74575c2f512f908661e58d7104312b76556859301761b0c36089b112da26b44d580db0ce61afc2e08add135e0fbc4d28e4300ae138c2fd83b915d61f2c3fc8aff9d1e0f6a575c69905b12b8e24388ce95bb17044d586730d2e)) (q (ReplayFast.packedGroup 6 0x1042614f1185260dd20edc2eb03b60c62744c54f02d50836175831904ee08325a3c571035e2d1a5f9c52f01ba2fca0d6c1ad1d1106ae14b8be0833b06740d587549e1f0cbc6754f098b22104428f88089b630d446d84e038ae2380a631c43b18c5341e14b8d069e073c0c38a499f943e329c4cf4f038e2e19043a34ed9834616423ffced90ffe1c8a77dc34d16e23422776c6db168d3a9e23b8ea69dd3037436d84cd0d4a3042768c6b3090e38f438b4d798912040c0618b371d19351e6a38d788e3f06d434a84e10a5a296c38f8aa88a070b4424481030a06030a766c54d0abe31326efc5c91bbd21d60da807d121a25947808c310e3a21d275bc6c314153ac607280ed19f13ab603e8f089d5704d40614ea781ba2fd2751c0370ba12b7e19b8ade9d3700dc2e94e998b9217ca10cc40b04312ebe1688bae9d2b03146084e8f876a174a73cc6c3143539d63608a2c9cb71b0c50b4e4d8d86287a723c63b0c5a2e9a722cc5f120d38d61a4836e9c67192431a8ba69baf38fc64748178d2e1a5444688171bae1bda713c3b510b9384619787129bdf15445d34ddf840e17ba6edc8bd164d375e24982158c3a08526c5cd8b0df136e6360897e9b531b0c4bd4d718f9e2cc26b2c557048d358e37486eb164d35861a68e229abf06bc6594d178c72323a685c6c10d86286265fcb27160932f60cf898c910f15144434cb581c63a8a655c8cf193d3246009800b10a516862a78563193d05ee0bd85a098bf153c2b18ba698a7192c5d34c258c66174a5edc54d174d2f5620e8860831317045a781890d792f2e2ae88708313080c5af8dc2813305ac0b78189013207325dfc33106352ef624084e91abd2ebe24486bc96bf0b4472348878aa2139c443801100320e4c53c4b3b89ce2c9c6ff476d8aa6120427386bd0eda37fa438c0190022006c4384b27876a0ebc58ac40b0032006c1c84b0b8b8a1af2583c3af0c921752575cec5174d0ec62af83b095bb1c545d6854b174d2ace1678ea6955b157c1d784b09557233c66b4a6d808a01242654a498a9e21ea502c2951b8927f62ae8c4a93e32bac4d749df93ce137450c49bd836a2aac1b749a98d6e12842e94107820e13124adc3a91c9a3282488c1ef1bd123d62aa871b89021c6a018c03111e923760188eec910f00c4758487d80623c0a424c0311df520ae0188e348f2f00c473c475180622c2a008c0310021006601880188c2300c446e42a380620a8a00dc03100350d7e018835e854b00c415242a780620a9a302c031149117b6018887c86b700c41ad4085806202120dec03103790f062e0863d16450ae615c83c08a072cdc26443ef8c920e9a1d8c0e9076212ca1d3c3b30ba9091e0188bf9003200442058cf8843300c460588dd002233e20f8c0db1709073e01784b280fb073c35f807d12521b0451586c3143a260c0f883a713d6086451985ed039e0864519807d1252260c17989b50d8628740f888df13aa280c34a86991426395c27383ef05b21f0c52082470f9e1f744458e23192e0d2c5fe8b3f069a06c420e830b061a0db4302850304c22afa1f7c0c501a62adc483424793060b3451986c114561afc520888b17fa14742a184aa83e3073c10c8a33144a260c3618a1d0d8228ac46f89d500fa24a434a86990d7e0bcc4da8d7b036a284c1f787511c4618441a68c9701ae03243ec87db0f9e295c1858b3f03aa091c0f84751839e0864519807d1252260c17989b5036a0fd428e86c31af6395c50986c114561afc1668849018a12c42a1c5c1075e1af437786f1174d0fbe51284d109ca05dc4f542198432073c35f807d12521b0451586c3143a260c1f783a713d6138c06d86970d2a1a6417989b50a86388c672834d0f861f2c59d87cf103214741868b7502460e645828e3f0afa121c375851a8a87073c03e89291306086435f86c114561b0c50e83ef074e27ac27186970d320b343768c3f0f9620645ba83990b822c1435e84871c7d0e9e10184ed1ada0f0c5a585ef0b8e17245d383a710c90fbe10c81cf144a138406d898300fa24a43088e23059a212210cc1cf00fa24a44c182f3136a284c3618e57143a086427385530ec60fbc55786c11456080c34a86990a86388c1a68a6119661f0c0d387cf120e0c2c071821f10ca0b3c2e481e08a871afc4d442198d7e1b0436186f5039e284c10c8a2509ca260c46f89d500fa24a434a869905e626d40da88871c4618441a68c9701ae034c06487d90fc21f3c421830b061a07544fe87490ea2140c41587970a8604ac2ba8410910f073c4c186bf0d821b0c72b89a9145521260e7807d1252260c17989b5036a1b0451582030d321afc2c582d906921f2c1758b6719991fb61988ab28ec712ac01b84ac8c230bcc59389b487df0314069879d120d08b62a5855d174d073e1f781cf045a26120e7c3ef039e1b0c4bd84eb12f2036c277897d09a21a5c34a8848845b0fbc0e786c312f613ac4bc80db09de25f403e890f09a21a5c34c82ff0daa25b40da8cb71c461bb41168e45130108b61f781cf0d8625ec275897900fa243c17f896d09de25f40da8cb71c461bb436a89750d3208b43e2851d125e0cbc38a43ef839e01f436183ef09de0bdc49043ef85ee0fbc0e784d100fa1b0c34b86951242248c49584eb123e036c42443ef85ee073c268807d0d861a5c34c89211246) (q (ReplayFast.packedGroup 6 0x1bb427080db19c2090c0f483cf0f0e2e1407c8d3b0dda1b2c16682eb0632369417b88671eb6249a1e7c6ed01b628f45cf8c3f0a3a0af438b8bbf10ce04e468c400796820d441a48df7036a32dc05984e101b6001c1e787db0f0e20f46e284011f262e1467b829917c21dfc3ba87c111d91dd6753852f18f10f3e37684e101b628f45258b9f187e3e545b4851d0a5e14ac15e869f0d461a9438b88a111f20c645ba861d043e00b4440818b8eea2002003cb41069e0d441a48df7036a32dc05986ed09c2036c6d3818b0fb6207c3c3883d080228147c98b850242341467b8be101f21dfc0038e071891062e0da84e101b628f45258b9f031630fc7ca852b140a1f643ee87e1103a1e244218f93170a0f3c0904ce18dda338469dcedb1301338637682cd04322efc4a381390e5e38a476b884499832fe42b340078716001c70180fe9893138449786cb059a0bac18c82f71b4a242c2ff80511a76276c62441cd89c23e9a0c5cb41069237dc0da8cb70166062c45882191151062e6fb81b5196e02cc5a083490dda369c670808708b633040188f9f0432217c0388b610b42327c09c8bbf02da1aec0e6818b119d1dd632887749983292c37680db125e1b2c1668bbf063204e4660851d0e2e219c3228844998306d427084950b2e11d442386bd0ec2185c5c28da5198133860da8cb701660d243768da7069e0d446708e07806208647b6885e84331bb47cf80310d960b346078bbf02720862670ca4b127624bc70384e101b637740f68ce0968306d427080db06de162c3ec87db0fba1a7c35282c105862a64525878916261c9c5ba8f951f262e142ba802d16813e9e62b87c185ee239a14fc7c1053d3dee29584510b2d161e63f8f7d0b0e3dea703c2f71215161e14685871c0d3e962ba8c7e9f472e7c41e4d5f81a6357a7d0c5c30b9d3e7e2b1864b0e2d37de5098df7144a35ec5194f9d8042036c028805719c307946704f9b8d9e080c5484df7944a284c0da8cb71c461bb46fb851d0a5e241c198820c9bef289450984e101b606d446f8b9f0fb61e1c41e8db11a460dd4132cb850b2209942b8877f18f303fc3a4c2c31bed0f3e35282c105862dd4011874b0e921df43f3839f07a60f3c2ca8e0318f13e6610883069f2f15d45974f95871a0e245ba89c29f2700f40f888cc9ab71e540964d2f8baa173c1d68d2e97570ea45d54a75819e29d46ad4f898b923e2270bc65514a62a6470b4c258b863092669c48319a53cf679e88fe9f2325fc7c7c98112f63a4c4b94f8d966e0c827b5c5c30c66173a76cc5751db137de0678f6a97130a546fb8b889ab7033c6ad4f8b887e10f43944e8986623a22753c57109a63a9a7c4c1ff0bdd399637a8e650dad354e44e889b0ff61ef46a94b1f8d92379c25783a9078e36bc2658193163d3e1e16a86bc9aa713642fc83bb1aa538b62b884d91c592126424832d0d761acc2418485072a0c641d882390021063e18c818f063d3e165f288449ce339c43ec4f839a1223aa7c0c5c905a62a520d7c1af0a6a297a7bfc5c10d8e382e7058c829e8f19547a34f7d98fe35243924f7b8e521c9c3728c7e831f063c09f4c898532137c6fa8c891711345632a82990ae215d41b984430fb2115422d845114a62a643b8869b1d7d328e14c865519460dca52ac2d514a918be38a8bad0e26153c317887a989f34546274c6792c6255c2fd8c669ef3258c4df89649eef0cfc1a0892c9eeb0f140074f738e5e38a438a87130a9e18bc6264f7185aa04d475c80189edf04e40084f6d8dda0cc4675854f0ac601c45b080109db71cbc76d87149ed711ec5e34f698e5e1d4254dc57115352bee3738e228aff2fec57d8b370d7615fa047c08f0b2d3d9e2e08b0119d92f2e2a58bca9ecb0a646fb8c809ec71bd45118e650ea13d861cc85b90b992d1e36d8b4694bf297c5fe4f5f841a2f943598f5d8dd62c9c2584f5b8e5e1c4a7acc6db1a8a31fa755c2d51d5534562b18d149eaf28ac7aac5f913d53d4e0db89429d1304e47444f5185922a52007c5c10416003c4e540958c8e3842048c09101293d3e1a6896a9d07122474180c29d5712247554f4d80aa03da7a5c7f507b53d262698a129e8f294c54c85df0d362a82220c441097d3d161d483ec98bf0cc438a871310ce317a757ceaf12c53ce679c89449e8724047a0c53b035622445fe4bc99792178a54dc4d315353cfe50c8c7d14353cf648189051d2623da79dce09112d3cbe3e68a4d1e5e23fa79cc94112723a4c4a349fd8a9627f20c0c181097d3cde28b848c9e6b22440d5ca4d0f9a06aa799c3490be63cc63268728995332a44a74f2d942a3cb44488cf49e5f27cc46889c703553cb63e68a4d13de23344e181aa8aff15fc18d41ab833a033670d82c301990676144819d06de06ac1ba4f2b8a6a3822794c3a907cd3c9e5308986812b02542ca4bff850a2ffa0edc2cd03b534162b78d048be317c44944eaf9d5e259278fc3cd14653ba654c881d17a227b47748a1e9e3b098c2f24ee987763852414c395105135e61688d789d7f1c94739865b18b1190629d8ee8836f0d043978ae90c821ba437587190ac621c20d1c6db0ae22ff4554826d111e068c0db8843157e112c2c74e118dda38425cfca3d14962e7a13bc2771d7d3c5e1c5838d138e15c425e420d8e2e1c5431c874683b7076c1064f13807a) (ReplayFast.packedGroup 6 0x1d40d988f10dda26ac45d89af03d229bc49989a50c8e0cbc6758d2f0baa0b541d28cc080eb1bb433983490662369c09e8075122504f645d81e9036e24cc51f8031080101d619886f50dda01d47b58a3f027a1c5a046c6f5000e26bc4d580db011a07c64ed8e5f04e6147429788f1122e261c67287cb16ce07c2139c4e101b62e7c3c381f183661bd472f89b303d22c5c4998f6906822bd42ea85cf0dae23c46fc878f07ca2692046c007135e26ac33989db011a147429788f1036606de0f48e7f03e1023627080db117226844d38b9f0f0e20f444b808d10361f3461f869f05822cbc4b687250aea0bdc32c891303da06da0f8c6f5042207a44998ceb0c8e2f946c286ed18963b2c3d98b6b04e6028c15d413d8dda18cc6758645189604e409e885d03e21ae43c585d083e318cc3228c4b02721bb4675831f03e209e45df4a3f8ac6153c62549db800e26d248bc6ed162106ce1b58912811b13845b488b91342269c24a8d670d3a26b439387250d9215d432c8651011a276c4d28597036636021b5c2f712d907c63768be50c8a28fc62540f38e4a3e94393408d892a359c23a869d135a1c9c63284f10ad62fdc4d840079bee001c0468a0d142a07c44bc8917142203cc4bc86cb069a02cc1a482111e5a07a447e893f065a18f464785cf0d620dac670c04503b5325605a80f49927376478c4917811a37dc0038a0d142a25e436d89ef138623340798821853207b46e28b5b0fb6187c51e8a57131e208470d41f18db627bc4e188cd1a4636f43ec87db0ade2a6452b8725167e2ff4300841d100e20040f8886103ce07bc3ab88810192162a46ac1e910c107c630e86db18ca049e6478a0e811b001c6fb812703e2289c5118917069a25f405988d5011927d652b8dd91649235646a88d3139227dc0f489430c7a173c358836b1e85245e511891713e92d0636d87d90fb62a6452b8e090e4a2cfc29285371e49245e48b88d511a627244fb81e904ca250c67280b312fa247631e85cf0d620daa48bc901171e21a629d8a5e86d717b4158891684cb1b6c3e18a4115321f74445872506de0a244018b3f17fa067c3b5841d0c02149440441f19bee001c0938d7b1682261448e83511af6281c47184e101b60dac484852f173e1f6c3c3819d04ca07c21b5cd7b036a07a44a58cb701660cb41a481b5196e02cc6bd898518160b3445a85cf0d6221a418d83ef1edd01360268120800b001407f4127800e37dc0938351069e0dac513897d05ee234c4e489f7124631e60f281ed18822cfc4488a4d0f9a200c4c64c4181b6188c30f8b250fb6200c4c68abf148214944458bfc964b28f470482d90a4a344a1b5cdf7000e049c1a8834f01b635ec27089d911c6281c4c2836b123b0bdc495436b836a0a646e28dad0fb61f740f28a3d0f1206de62b898c824f001c6fb8b41144e27d46908a9d0fb6195452b8e191441001e6fb86f5000e28340da81271cc628440db80b30dce0d3464b87d90fc22a644218c930e4a282c32686c90c7237b436b86890d16134422480a70b2e11bc28e84231ba20f8a0dbc1b70dda2ba41b5462f8dda0cc43174127800e28346fb8127036e02cc48e8d5f11f924761a0836a836f0cbc1b54127800e28346fb81b711fa049c6af80b2824f23f450681b50dda2c941a48979059a0c6c0918127048603cc0698a8b0fb61e6c0a6851d12392c960da836b16c227bc4e188cd18de283c524c99719450dae1b5893e836f06dc0038df714922c940594b6195a6247a592ca0d036a325c3ec8a99170631bc5074a499492001c6fb8ad385ee25e2524c007036e1bb47cf8c41059a1e7c5928ad300de1bb41218b61149224724cbc5f71a290dae4bc82f703d2247a0dbc00712f2001c6fb8127998e03ce17b891e800f37dc00380f318f2288c64a81b7065e24045c7899719ca1b9c1a682bf0f8629043e787dd16620c341b58125024e27d413088d3139227dc6834c79992a0cbc1a08997069a31e23e0cce5069a29043ee8a3481e7001c6fb80f31ec5140e38a8bad198107367a9890081e7001c46a8df705ae1f041a4834d12fa02cc36582cd0dda0c6c18c8123043e325410c80f312022e3c0e684d11c9e138c28189e50c8e34ba0e6c67311a627244fb818b0fb607341ba418b81b61e6c51e8b9f029230fc28e85270a72009434f86a305820b0c38b874f0c3a062a64ac97d12860bdc0f48922970b3bcc61f47c1800e37dc63c87c1132e33943e18a4115321f7464a8a35170a288263ccb8f06de25f43ec87db153228f461f869f18ca288417b892303d22e1663789428f832e144a186ed1f3e1f04624c54f1b092e160f489f592460bdc4be47c18dda00c446a88711ee210023bac63704720952200cf6d080d0f3e2a78ee6839b0bdc77f408d85ee248a003cdf701b613840da8cb701661bb45a08351000e0cbc19881cd079e1f6c3c3883d06ea3e4c5c2812119ee02345f0877f0eea23b447481e90f810f3e27080db173e147429789050e5e0f8a0e6c34f06a206d427080db039a1f6c3c3883d080228147c98b8519ee2f8447482658efe1dd20e6c4e101b628f45258b9f187e3e5429782c1114223e447688e9140a07bc3ee898d0f120732003cb4106a20d246fb81b5196e02cc37684e101b6001c1e789f5173e1f6c3c3883d06ea3e4c13249f58a3a14bc4fa8714879f)))) (q (q (ReplayFast.packedGroup 6 0x19f42ee841308b216ec55f41f18db61f4452b8b31048a1be20dbc267053d05f60d8876a813304d404c8e87018601cc359848b1ee103ce1b4848f000e023c4b0897d05e22892047c369091e001c047896706d2123c003808f09260da42478007011e085c4b480f309c206d44ac8953115a089447581b71eee0cc40f581e31a4602cc3ec87dd0fc21b9c3e78a990f12210c58987251952274c68281f11c76255c0be826b8e5e37b20f8c4e101962a1c3a6877d061e09a432141b7811e0da42478007042e25a4079822511d6084427081b512b2254c45681b712ca3c046188a4914fa255c4b187d903e21b1c40e851d07ca164a112c4e1028603542978f83132e1972079c94d01e6052e17b890c81e70d344a78351069e13840da895912a622b40798331065e23ac49680d50a5e009c0f5828f03c61edc62b811b015e293c01e40f3929a1b2c1a6894f059a1bb41a484e1036a0c6c0918b3701e60a3c7b48965029623ac6d38139195a09ac463851d185d052e0da80d50a5e1eda079c349069a253c376894d059a0c6c09184e1036a2564456892d0432305457488eb12ca03542978ddd01e6211c41e87610f42292c62b814b09362f8420d87e91a8103ce06a8ddd12ae14bc4a686cb06a20d3c27081b512b222b454d8f7b0b2e257c22d84f117c21dac5b487e90ece216c3c7801f10360e7c24d408f811e1e2c0478567042e28cc079833f0c7e241a079c369091e085c2b3808f146606d446f821109c2340406289970596147428f852b07363b2c0e58d230fb21f743f087cf15321e244218e3b13aa08947118a2f0dce03ca1cdc567011e0da410b8a330422340406282cb0a5614bc28e84e1132e06d446f86ed0e2a1d1c69187d90fba1f843e78a990f12210c71d8225120d0b2e27089970cba348a047c93105e2159c10b82cb073602cc04789da87370cac194863f12110b2e17882fd0ace2c5c1cd80b30dce023c61982dd0d720b2c0da8975116225bc2d08d23186229243ec897312fe2a6410583c3190d30ce1cd80b3011e1b9c58b82f10ace03142708997116225bc2d0829914fa1f6432e8a990a3e14ac079439b89c2159c16482dd018a265c58b82f11a461974297839b0b412c5e17882171309276e4ed89848acf0d34711821717ae1e2c10b834906d22f5c519832b0dda159c28e820c8acf0b2419582dd018a39a409186ed036a0da42b38949051e1edc48381590419159e164832b05ba39a405b86ed091e3c0c60a8b1717f221941f7856697b3210c67b4bd7869a0d2405982c905fa0bc44c2832b1cd20b747b48bd911da14bc5eb4bd985920cac16e83491cd204e40ac8bd897af243c4c08299018a048c0da87b711d9085e36d8a5b06d2123c0038bd712ce2f5c1b4848f000e25341a8834f12b20bdc10b890c985f255c61984551912210432a8c6680c318f42ea8b6b04ba00d40304bd78db62f5c52d4bf7988e241a5f3c2ef1251190e321876a97af0d441a78bd71306280c177821712512f5e36d82fd05e2296c1a7835112ea243c10bc4e1036a14b41e68bfd1122222c5268761102a200c6e28c35042e00f408f4ba192922c5c483403d807a3b5257bc63d14ce1a3412a823115ed039e0188bbb14ce039c0708396809b03640264b698912040c2644b178062311a588c2eb0d9e1b4450c4ae39d6a0dca52ec2f112f92096412857a905b20b45d0408f8a5e03541a6808e93b70cfc4ed463f8a5e0354047c1b509c23424047865c8b4329744c086eb0dd218fc2d0480d85e2243a1cdc1b509c203143ee878902361f844218f7b1a0a340c3ec8a990cba0bf4376851d0e2e187407c8f8b036a0bc44b7890f1492161c618897f01fa25cc1cd897a8cbb1f8442181b509c2203432e4a5d93023b6c47649db85e223b24cbc1b518ae0a5c3c48dcc92630bc42bfc2fd121d0e6e278857e811f1f743f087891086023c09040598712008c14c8c7f073601622d0c8ed130216843978718901b15d476c8c69107a292c5d0465d89c2165c68287d90fb61f7454c8a4b0f1213846818f8b0242126c5d08cfd071219723dbc37514ba05323c7c7610f420344035814a8cbb0f4c079865c8f1724a422fc2ef130508964f589d50ce6117c2b58571143a3b443c587171e0638f44a484010a36388c09186e7061e1c94112826918b11e2e2b88a1d13aa1ac436c87251d7e19346108a2a88bf33dc2ca872708be1b8c784880c8cbb117c406880b101201dc371865c89272434201c2f7129910062a78ae282fb255c0598ca90dce0d3436484f10e4a3b8c393864d078630842b58c2e804f03543c387890f36292c3ee815109360dd41b782891006009c20d828f02f907c600381f112c10f961dc83c31c06257a139c6cb09e20f0c5fd8ddf098a0b9c5eb87b684d722bc6568d2e83e325941088f01036a13844ac8953115a29f461887d90fb61f844ab8a991496210c68285970b221124228845b0ae2265c079895f12c61a7427883c317ce124a0dbc72f189e3dca03ac7051d95001e00389af1356138403a8931136d04f627080db16d230d42014075800e26bc4d580db0dea01d40f8408d84d6177a03ac08d000e26bc4ed8075130e25b41a98355027a0bdc489413d930e0afc4d584e101b622e44d3813d11e23c9c0d48bb30f9620647ce413d83d224cc3238673036e3e8451f40758692) (ReplayFast.packedGroup 6 0x187459f4387949a1d843da88031a561dac5278aa2845323b43e8892e804f138c01341138452044c4958a31070e10e42e080db053234843ed8a3d1496174461f839915962b946cf864d143e30844f647f1833e34ca21cc387022624ac114835101b6281c4ec88e308721f6c3ee8a3d0f1230fc22982c1058607b45f0874b03620144687877d0232135c07f443991c6281c4ec812901e628c472183b906a20d3c06d82990bae16144018a8b17c21d643d48453107220bc3e4875d0872287c55d89ed0bf6015c23dcd2b1a5110e6413881b08ee135c25e8cf30aee11ea1c3c1131b350a5e6478c750bd5044e1148113124e236c4ff89d110d225941c38265187e0b040f68c8f0c3a2cfc4488a4d052d0e1e4b289d113fe236c493842d025329340944027834e14ec0138d74822708a4089880d121a38642e080db1122222c3e688150ba20e643958ae512322aec49041138db608a414c8113087210fc66f889b0f7e378c33f41138452044c3a982d706d20c041a680b3059a0e1c216c8911c310e1e2e0834d01660d441a783490db614ac52687cd100630fc16082c303d207b464785d1085a1fc431a880500620cb4770861100220e1a402c8a111e626323f8c93511521682089c22902261d4a315c891111622343da88150f7e086c01d8682874f00c445782cd04120b8c0de8ee1181e31342ac80730c920e9c315816d016e216a3a9c2990dfb0db43ed865d94ae3862089c2290d8e1bf46f180f30b0a175c2e088b106a20d3c14c86db0df22214448888b111a207452688150f7e200c1ba875902261fc440785fb077e25cc676865d12f51bf66f180f30db616142eb82f1115a17041a8834f05321b1c37c88851122222c446881d149a20543df880306ea044c2fd89570eb2318c55d880f12be197623b84d719622f7c390810d0cfe33cc22e4117912a390a089c6db0df2222c40a88910f6a36345cc864d00762e6c2f5403b8076045c0898cfd109918ae018817102d601c409a885a8c1304d4498816a845308a449588e313b2281c5188a2d0532261436582f118e625a4059828d859a0a322a0c057043511ee2a08d670af50a3632a8299051a0db45658df0851b036c32a85f705320d241a78351071e2f8422987c90f7e19f434084131a920a32229cc1f187d0e3e0d8880300a21f743c487b119860462146c2990bee19541a7835103ca07b40f48be10ed6201470d8881131a11ec3e187c910f21efc2dd862a845303cc2c286db071e229448a891b124e249432a880d121a036c0008c65113e225c52687cd14ae38241b6836f19ca00866a28525051a067c01040018caa1b6c1a6834f06a2000414e8be10eb220e44cb893700422cfc29b8885178a2a6426b857b1541008649b829d0ed62b6c14a8cef1012221444885bb0c121f3411482c1187d00061a8834f01b6195436d800107e614dc3118bc51c121bf426b889708a62094550400186a2036c4ed81b106ea1f6c3ee8a570cba38243c48e1f000236b401085250ea6135c769811893b70d441a786550db62f843ac880f132e22dc30f8e1f1b1a22342fa87bf08ba19fa4cbc0db0a4a1bec448888b0f9a205461f8b21106700b4440438f871e236c4ff89d1145221a44b280db0a0f02c413281e9187e0b040f68b41052f0dbc1448803197902c636d834f06a2141c29b852501620a5c4cb40b18a0e149429b8351069e1b6c05888330362265e5f088b70b7607b40f28e1b1102263423d8dea9067141c2928351069e036c36d80f30b0a0dd43ec87db0fba07b40f28a99147a1e244c68723187e343c44084d7106615ea058c5070a6e196c39080b08a0f036c36d86fb1c1222443ed81298f9a200c6c740b186a20d3c1a680db1e821b6c4cb81b1116e1dac292847915c21bec44288910a0e1f3409480b1187d265e1ba87db03da2c92434c2f113010e3e36d8869071e235c4fd89cd12c6036c2d08a9d1a4219443ed81ed14ae351459245a1869e0d4463c438f90d2168414c8c73071e02ca4a7c6a10bbd2136028805717210e3e36d82990bee0e3c2b3ccdf153e33fa1c7c2990bee19546c686230db604bc1a8834f0c7e03cc2c2856707160e241c7895304ce213442b884f149a367c4018b908c7f010401d803f1792086a2b3c6db025e0d441a782990bee19546c68567053217dc32a8d8d0db604bc1a783510c7e0d240af894f181e0cb4311861f0c3a22bc4cb87db14ae1bec29288b7010e2ddc2f649978caa17dc0af82991b1a1b6c097834f06a2253c31f86230c3e03cc2c283751006066445b875909fa14946ab8479101e3134340845d0ab201cc2718e9502e1253e4968935115224ec2b3486985e221a44bf49318a921564463cf710dde0062434c6db0bee19540af852b125e23b463e80b30fa300c45dd80e11add16864bf82990bee1954458897512de16844a6478f89c62f1429b80db1b3e0e7432e478d8f1a046a32eca571c3e2c92321c1a710d118fe36d852b053223ac45088f911e6168654e8d8d069e0d442b3c1ed03ca3102295ca8b14b229ca28fc55902e104be14c8c708203040409780c28113022414f44d598b6155c2a38ba71c7a37ca249c73504890f962268c0487371cd431c86050b990b2e2fc892884cf0e2c1c785dc82bb11dc26a815c848b18e43028b00844b149437d4217877619542fa8bf10d02)) (q (ReplayFast.packedGroup 6 0x25ec35b85c30b3a37e430e863b167e327c44288cf103a15ac0ae459d88ce167465547c58b9e174430e8399167e2cb45ba47a381e600d43d18731126221a417b80db1baa26044bd892f0f820a543e280b312e602c45bf88ed0d56069c1ba87db1d7a1742498c6470c0a2c0a3e2c0f310d21e8c01a873105ee37544bd84d71302195406d87c1052a02cc05888ed034e1f141ba86a307a11e8e01a82f7130221a407985850f45020e392839901051e8e4c28975116225bc3d149178b9e27143248635002123a619f8f0c918b0bf420148c38db637644048801170a1f0c5208a990fba39cc0be836e912702cc15f8deb19c921a63c8803510970bf44a647a38002008636d802118ca224c672479185ee00d21fcc12b0f221e8a010c0db0db61954632889f112e293452b8e0906da00841b7417d833e05f2073c881131a1fc41fc403581e600d408b80e7006a1bd4079848f101a243443480b3196e06640d3884a90d3039c0798035101a243406d89270e6202c404a88e71216069c14a87c506ea1a8c62186cb16fe246408984e3124a214e32a83d0909b18cc66b484b9096239a073c0f3006a1cc41b480e709f22b2413a8b7f17021b2c1808731109a0cac41780b2909b1c543898bad0a8e18cc64f482f930231f44bf428d928e31f44a240e781e600d439886f501ce20bc4ee89b91186045c08989e913ce0a64639897301661b2c146482f81e600d4073811700ae138c06d87310dea123c089882f01660afc5d98199034e19d4425c55b00c920be0588095105e07a4474482f9aea1e240f487dd1516251a073c0f3006a1cc44028957022e044c4b28f0112c61cc46398bb501ce02ca402c117157a1cc40898805105e02cc28786750ab63c345f287190dd6191476080190022006c14c8c7310a520be37680b10e261c545d686330a8e3b045da884a900b0cfc19580b30a1e19d64828c7d1205143e6ba8b63199109163258c9e842b0d247a786ed059239a418c87150e262eb4287860f193d045e39882448227045c56440e791d602c62ad8916806b03cc089827501ce044c01a892b130a27b405885c103d2299c4a540b1945a03cc058873b04290e366cf8f4a842b015c26b847711ca281c4ec88e30ce607a44a588b502d23394059891d180224241cc81ab10362dd20b4c7c30f96294c3fc8d8681cf00d46cd40b18b0a19d44c98a1e806b03cc08980e70162310c3658ec91232138c5e2851d0c82239c06d80f30e76123c3658ad50dae24841e282150b8207ac2f485ef0f9a199c331804719ca0e340de80b30c76272c2e88cd7006e00d409c8168842b03cc56a89210e761b2c36b891909c62f1429b851d0c82239c48a88a50db6249410a85e5167e18741c687c314822a643ee872517fe0db21c6c73b19ca0e3405945e5910a224440e8a99149a0574739872506de196c0d88c04842b24940798ad512421cec36586d71232138c5e2851d0c82239c1a680b3059a085459f861d071b0e342e7450787fe30f21c6c6b70b8637e4233859d155508561a483bb09c62214448881d14a61f340ae8bdf187e1c8407c86a302532ee42f240b181ce044c05880f305ae0da418086cb1d9102c6073811301e6036c058812913ba26e44618ad513c620140f5c81b11222b9410a8b3e825302c436d80f309c62f1428e81eb0252015c27186c701b61cec247838b071a0e247ca8d9f0b822b5440887870fea271c6588b7d07b215ac0cc8c6c83d72b540f5412981e62b5427180b10d8e036c36d83c50b8217a432681290e4a227c44b8a4d0f9a1d846cf836f051230fc65c839d11021fc2094c5c103d2323c533861d11522cfc0948890870f22144488a99149a2f4440182890af21d52058c38713ce23144dc88c313ba25cc7a088f7016209940f48ce512722474059438785ae03cc39d84e300ae141c1c3897515aa25ec4bf88b10fa2201652687cd02520dbc14484530fe10e1e0798ad505ae141c27186db03d60e1a283c057139a17e46b441eb93e611dc0f5438789c619041c388d71206286423b850704ca07a46728945016600c4648891c8a0f235c094881b11222dd459f8399087718742ea438789c6036c079873b0ce6141c02b88d119721d843e841eb887610fc21e87d681cf039c406890c81cf03cc08980e70d8e3b2408980e7070e0da418080f315aa1b1c1e2838712be255c36d80f30b8217a42f7864d03d61c9444f8a4d185a299c49641eb915a256401388eb12a60d3405981eb125a0e9e19683a683d711dc5048399105e03ec2168a4d10062f840f58804905f138c147834f00ae29dc5db80cb01b21fc4402c1e30e9d0e1e36380f305e23b2456a848f1ee9039e079811301ce09d627c8b350139039e0898275129a03cc56a873b12f6039c4bf84d70db611dc73680f30e76123c476897300ae1f445268c2d06da24bc142833b00c1039e26b86db08ee39b41a783511e9e25fc4ba88b3116225bc4b988ed0bf2015c07387d1070e24ba13ac2f112ae03cc39d82f112c62b544af83bb00ae17e436586d709a2256445686db004e23ac3e88a4d04ea30b41b6892d050a18f4349868b089219341ee8c5d0e4909d639d86cb0dae134456a82f112be2564456895306920d341a7835101660b341c3892d0c7a0cb460782751dc2119c6264387851e07ac1c347d18ffa215c4488d870873) (q (ReplayFast.packedGroup 6 0x5420efc03705e21a5407982c7053200ec33986ed0656077c09fc0f1027e0d8c37686cf0286069c1b987dd0f1235d44f583c309da35b45a5818f04521c4c38b85570b362e9c5fd85c70c2a0ba2114c6ed1672183c5d3864b1b4a3a6411f41df80760cac37680370d9e0bc4470869501e60b1c3398a1d03be0d8c11489070ab606f438b8b390b8238fc7448d4d188d08a614c81a701aa0dcc3ed8a4b1cd628220efc03b0dda00dc36782c7091e1d0a01bc2f1053228ac01b8c731c4500de1788a2b0d2a03cc01d86ed065609041148365006e04fe483855b0e2e38fc2be8400806f0cac37685f70caa23841638143034e077c65187130e2e15ac2ab85470b4a20b45d3813f1dd6101c612803705b9090601d832b0dda0bc451585f70caa280c4ea88e10d2a03cc2c28299143a135c29583630976241c2ad81bd0e2e1874120867d10da38fc5258e89018a10fa25dc4d70bee0a640d380d506e62b8c65187d90976272a34ac34d1c461a541a480f305e200ec3db80f186561b3c163848f0b8205e47a882dd0912121c0788e3f1d351ede34a86cf00761bb4163848f06921d0e734893d0e3b030479b4695869a388c1a4852b81e608a617882c700760cac734812304510e9e008801b19f108a601d86ed053228ac32a85f702f2241c0d381df01aa1c5c28e87b683bf0a6430e867d10ee293454541798dda156c77081df17ca2e9a0a5c2dd1d46271201dc67302f201f401d8967129a052c339817900761b0403e896312d20a6454e803b0ce605e403e869512d214ac475829904223ab43608963129a259c35f82290b4224b455d85c11c86255c1dc84e310ea17ec02b896109de0e9c2f5864d0e3a378c33e471d90d621dc43787bf153229343fb88170e520dcc1ee851d0ad6066468f42298ce605e403e803b129a0b3434a89690a5623ac1088ead0d82258c4b386c306921c7455d895710ea17ec4b0815f125a00c41968c0f074e3b845888c4d02060fbc42d403b8076260c2bf803b0ce605e46dc8985053208a47a78742845319cc0bc86950076261429589170b4208a248bc6950a5623b419482c91b5236e4339848f06921c7477085c119da25cc2fd815f122e24ba01dc2f117ce19cc0bc86c105e228ac519829900762a76711834d0e870db43ed8a570e8500ee178867302f21a54519852b061200ec2d082018402252254dc1bd02e129260818eaa807719cc0bc8695146614ac14c86c100fa167401d862516b514e62938539149129de23b8498834713640d14a75850e324a0bbc6cf02ed1db6368876c8b5f13942d74a5989a62fca44ac4d31129068e36181a294933e2c7be443f8db610fa4f9c4db1931114e1c484528a3f0cb428f417789d205da136c52104d915b6360856c93b71bb462f49cf8d823d1a4e5c6c11c2d264e3628d5283131b3c0c448c78d8a37f2304c32d0c11135639a84d484330cc410c47ed858629d2317c7ed0c5d22563618e0282030b4408043cf86620f3a3bac32f0ee90576362815c91270cb446348698dda2efa419c5c516d920b63688b68901f1b1c7c447c58aa62f2a3d1c6cf1bbd1e4631c8ece8f1f225459a46fd946a0a543ec87db153228f416c869f1596319437e472b8d9e28aa372c9290cff07a44b3445d995a1c5a067c0cf08270b0c16c421780ee202c32a82170cfa1a04209845c8cb30114082808488a720cc16c41fb8f9a1e8416c8149004a2202010c69d004105e601a8001146500866798d48800300d45178035130600d446f8a030002114c4ea80211456036c36d81fb04061b3c0bc8b3f0c3a2c1454883990c9a1c9444b8a4b0f1e19fa0bcc03511be280c4ea80210db622144488a99149a2f44392836f02f2196437246fd945619347cd400186a20d3c22981fb006a03cc2c289d511be280c4c180011456080c70c86e581b6280c46f89d51122222c52687cd102a30fc073802d0e5619fe572897681cf0b04073462b99d2339c69e451f8062238477083191b4e08c411c8865037a2e9c038851e8b430a5458683ea88a707ec01a845f12cd07ee01a81fb146510fe37186e50d3a20b20fdc1fb006a28bc01a85a112521b6c01a8d21153a1f6c21f8651147a295c5fe8d450a4a275446f84531001168601a8929006a275446f8a030b4107ee01a8a33006a28bc01a89290f220a6401a80f30b0a28ac37e803b945617044b386db0a56241c50188df05320d241a6834f06a2388c2ce898305920ca41f586250d9e3b844428891111a29343df880306ea2f843ac87a9101e00ec0fd840d174e219c2e741fb8bf6237c4ea845d0cfe19343908c7f18aa11e450e84d7196100ee445881511221ed43128d730c5600ec69581fa8f2300d45198035145e00d449486550db600d42fb852b02be31f42cec9671292388c100cba1177500d60798201092603cc01a82010e760bdc56a88690b3a170456484d1130a25ec23b87c48b3b00d417b859d12fd08062ce803501e6080439882f7022625fa100c0351b4221a42ce80350f2225fc2e08de3167e22443e68c3f0d4a323c3e284e309ae25cc4bd8b5d184208044e7459d81e61e8c249803510d203cc3d18ad505ee26144bd847709ae16744b98ec90d561f122cec869006a03cc3d1873b05ee2b544bd84d7178a147423b86db1cda23b43e285b90d561b5c449803501e61e8c39d82f715aa) (ReplayFast.packedGroup 6 0xeec2fc81e503da137402b807d06de34443ec87db0fba03f454c8a3d14ae1fdc39287271ce6263459f83dd0cb615dc22788d4833b1e2444087dd03391a5642486948d4f340c5668f12834723fc48088a111e623e40d18902803b0cb401886a70d6612143cf801d001603a40388a9a8d4f12b43b180e300391a5601885f28ca31d8c72c464b853230245288a7c8c1f2f4c290875a8c1316546e483dc8be7155455b85f189561d8c07183908bb706d46de8dc11a2116964e38b471391164e27a86d28aff1b040d18ef48adb139426e8a168aaf0bc44af447d89fe11f425e45398e3e25f2293c5390e76149c2ab8c451d59155e39d82f1188a36a229cc5030a57008464e4527806a140e4ae84bb85e225e2229ceb7004239e221fc5451bdd10e63768f0e885f1cd41f1442d8caa17d42ee41ab8db601f40d58891113e2cfc37d85290e4a10743008801019a29043ee8d21185a21821e7c543078d092603e81ef1bb20924400836d11021a9c3ed43b387660fea1b3c34f085d09e62a9873104f10d762a9873116fe1ab4650425f91b627444ff86db04bd0ba635986ef0de20aa659384aa85431bc400d42799b461aa41f14273952e1c92138c6550db6294c428886b113219f43408aa10c3e188c22c8c0484bf14742aa86fb1e6a2412120ca5708722bd2114c9cb0fb108263168b22834713640d14203835610b20dec2991b1a187c31181ab10ee2244340852908b222da0d1c34f0bf20eec42a81bd0cb614c40d141bd87762154136865b116e015452885da813302642af854d11250656312870083170eec2fa856c82931b2c3954041883a35da01fc041007e178201dc22103ee197c1384021807601f401a818b0042388c46f8a0319ca32dc37387c1057e1f0c0d3819f0f9e2a64598830d163a1c94393850502fa19443c9403b806e259c4a682f7006e259c01a894d0d82258c7568673007605244b0403b806e259c01a86c112c600ec33987310225062e0108d6080d71b3c10182ea804300dc035807d12ce253417b806b00fa00dc01d86ed004223ac4b383311e1a25843608963129a3ab4339814990ea32344ab406b8292008401b803b06d203cc01a8967120e036c0c5806b12921bf44c1406b8ab60cc447086ed006201ac0ca886500e2082415482a1010a06f4098816c832b238416a81351b4e0c7c13c8239037a0d9c0b68609032a01cc71b8ba684130cc447080710eea094c12e82310c9606f41e78ba680d7156c19888e10dda17b403581c300de0aa40b6831312e1062e01a82288293008401d86ed006e19cc1a4814900fa1b04756896711d625344b1833104320b3418c831b1e1a2cdc4b082f710ea09cc4ab41498692008401d80f3006a241c4c18331059a05e2035c331059a3b843768da711c217b4018851f18160aa44328c531e41008610480d5006e00ec011807d006a00843ec87db153228f416c869f130601ac37e8c650f722522035c0370412008c06a80210fb628f416c82bd0f3601f401a8a0313aa237c0d3803b0dda0c241a4805912920cbc18d8123029a1474675405986a2033c06a81a7170a1e545f0806702920544293812c8043069c1b78209006e008403e80238806259a010c1a71c020dd401a88df140600dc4b389d5034e00ec3768983059a0d2414a8949065e0c6c0918319043e03cc011818b0f0e0082011c32f0dda305460582cd09ae28743688d6519d5008614e8be101aa069c0fd889f10360d443ac88390ed61d9c3b2829501e6161401081210236008c678803d0e461d243f6852700b1008e06a847715ca33cc229802300d60d7211fc32f027d0826104803700761f6c5258229006a1a5c03e8ead150a37544b04229806e0da41834209806e069c3398209006a01f4780837484132a2c49441df8be2259a09fc1a7151634e41ba40f18a3a359a01bc0f1130600dc2bf40f1806e0bc45f34037806e00ec07880f31b7236a44be813f18623d9c4b9413f807600dc078897d13061bd45eb40f1806e00ec0788da91baa260a078c03704220da401a8304806f0a6401d867305e200dc35f86970d82333c51580f1027e28946188a7d13d61f6c1e18a4b150a241c19f85930a9e375a09fc0f105e200dc4ea88e111be1b045158ccf0d861a6414c803b0dea123c09f8e2303be156c7658199037a0dcc12f82090fb21f743e787890f6208a44a48b3112ee088c2fd8057047e2df2114c8e1037a082419f82c705ba311c2e4822f03c1077e01b803b05e2333c3608a2b01e204fc71186bf120e143c4f583c309da2d2c6eb413f858e0a6433986ed065604fa078c03705e21b045158ccf058e00ec339848f06d20d241a6899d1c461bb4078874713b6140a01bc69501e60bc414c821100761bd4247836911c200dc36781df1c461b9c1148241120e0cfc2ad8ecb033206f41b982090fb21f7454c87890e4e1c942b5864d05d227ac0c18b7c85d30f0c2768f2284830bc434a803703be08a471186e70d9e03cc5c3850f0fb227ac54c83c309da1c9c392856b0c9a2fec26286b705ce17ca114ce230dce1b3c4ea88e111be03cc14c803b0dea123c50e8229120e156c7658199037a0dcc10487d915321c943268a90847f2a1c3d3847a8453135c3738299034e2e1c06a8ae30fb21f6c3ee80fd15321e6c5258789163a1c9c3928d1b0aee14e463f849b0836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a43138abe809304341a68048821b25fc36d8c65113e225c5268a5706de0db459f897312ea25bc458897b033e24dc26e8bf0809325cc4ba896f116222cc4bf897b0bea19540af892f0f6e0124476409f89ea12043648daf013e3112024c0d3034e19542fa807d09ba01246c683750c3a0f442dc85ce80930d3c1a8829d17c21dac570812c803b05a416b806106d20074711830103560d3403e84f50db61b2c6d1810d02c2249c48281e904be251c0fc8049051905861a6807d09ea1b6c2d08161114e242c473855503f20a361e284811bce17cc0628d4f0cee29820fcc5c109ea1b2c6d18c830c6a323a0d5c1a701a632ca0b0c34d0ea5043627a8da3069a0f1c0fc8927145227a44ff89d111b607a4146825f035619d4020836d050a043479f84811696379c53685f31676237411b8c1902c2095a086c5f907760432020c2bf069a01f436d87d90fb61f3c54c8a3d14ae0c345e88a61167e2be40bf850501920102086c4dd00ae0d3403e828906de0d2c0cc817d15c20a5c5e8889f113a1f343fd8a61021a130a14bc4dd057e1b6c2b585771e0a11241ee87f30ffa1f3c3e6830d14c2032409541f9857e0d3403e86db03f2050c14b8925139a235c69087d90fb607940f687cf153228f41868bd114c205fc28280c90e990a5e15f834d0db62e0c14b889f112e12044cc401d82d20b5c0308369060213d436582cd1b4600742e08ac9057600fe24086bd0dde0ba42cd8886803b13d43658da3059a0f1c01f892713d227fc4e888db04be015c17483671436137405181e9003900fe1e382cd0d9613d401f85a103f215541748367052e23644a28031065a17b42f9806f038612140b880e907290a5e36d812f18ca246c45289151232248444f889709ba293452b8bf106de0db459f819f126d07e60fc892513f6273446b81ab120507e636d812f18ca239c44f81a7178500fe13883c7059a1b2c18484f50b0a00fc2aa82e9052e0d9c0fc886312490d9e2408b4b117a2cea14bc3490f6e0cb4670427184ce24942fd89e684cf17d42fb891883f30d3c1a8807d0caa057c4858939126a22a449d8941053206f413884dd10ee318410b403f86920f1c365803f124a27ec4e688d712060a640698a8b071e1f6c5f08a3d019900fe1a7807d091e1b6c32a82970fb21f6c5298a99147a295c1338cdf15422cfc5fe8e1f0c4613fc400853f0f52034c16c86a30582177c01f80cd03f10a5e1a783510db60a5c48d88a5122a246447381a701a60dd414e8be10ed62b8409689211b5e15ac550889714ae3824294853d19dd04b606981a70caa13745f88937167e221444888c703f603ec09642978caa01f436d82991516200c31f85671b1a23cc311861f037a22dc448889f17fa13fc5504169918a05a213bc4851f0d05a6030836902d2388c13b8301121e0d3414b859313020a641b687dd0fbe1ec43df897304370a642e086c700ae17ec10d4297905e13d456a8da30d561ab45338ac106cd09de0b48e23069a018427a86cb1b460bc44ab890d12ca3c0402b8c7d0bf60db44b187dd0fbe17043d887bf0437086c0f9829682d301840b48369060213d413b859315aa368c35586ad14ce2b044878367925e1aac147897312fe25ec47680570bf213741dd81a706ea1f743fb8afe84ef09dc487898109ea1b1c2e083b306ce24ba1d9c2c91776174425184a905d21af21b3c5d70c4a168414c897312ea22c402b85fb076623b454587dd0fbe078c3d887bf04361a0c22c836687670ca44cd4277921e260436d827712fe04bc4978349064e2eec07680e510be305441986ef0de2327a13bc97f0bee19540af416980c213d43658da3059a0bc448689651e0209dc0b485c10d7a120415dc3c51c8505a636d896302d20d2409742778dde1bc41748551189905a64ab85fb00ae22bc16686cb09ea1b6c1e3896302d224b434a88eb034e2a2c3ec87dd15321e243d88aa11a6215ac26e8daf12bd05a632a85fb02bd01861b4806102d2080e03e800682d3018428180350a7200d438f8c8480c30184711852700fa00d44f08b6100fa00d44e189ef119a0d340f48203127e284431e873b15aa282c09384dd00ae1f440b48a4d14c20a24401834b01ae1632030c52700fa00d4569806080f301f401a8ad280c301f401a8585123e018403c897880c301f401a89c313de233436d81ab11fa0184448889f1aa22cfa030c07d006a080c5088a4d185a0db449f8285065a0182101c07d006a1b6c690812f0fb6197450740798d9601f401a89e1123e015c4e189ef119a01e439d8ad51b46282c26881bd11221f4459f8de3141d06f652687cd0cd1067670d80c91c09028e0d380d3176604840f6819c80f30d2416686cb00fa00d448f8369142207a449f81bd11fa303c018832d1dc221ec324855900e61ecc6478b6b046209dc15d80a701460bac03c843502e202d41d941bd8bf601f401a89c313de23341018e510379205e6d487ff806a25e23f6c9790f8300844c047b992ba3ab401a45f18be212b23dbc349069a1a54711479b819200f23cac351069e26323c9c0d30a6a383467a47759b8a29d43b3c091053d1d9636d8cdf13ee22740da8bd88eb7200445b88810e9e014c0648bb28e87115c45b472b869e293c5f08881176100764a389050aaa0072369c07d1de91b3e6c187ff0c022cfa227c6db025e) (ReplayFast.packedGroup 6 0xd3401583690d9604bc2408a6d02ae0f1c2e082f115921d140b481ff00fa07d46918dbd087a01020fac92303d207d20ffc95709ca25820b4c481069a05a403e87650082348c1b68923051e07d2020c1ab057e01f436d87d919ba01020faca67128505a625a834d0db624344ab896100ae06d469185db1a221f6434c83f50f9e06bc186852102f5055e365848114da2a946d78af3020614242898dff0ec60e446ca8b0a825f01540ab402b86d200ac0b484810d922ea41e385c106020b24097416980560da41e281690d8e170456485e905c21d120b4c1f512fa36a40b441f580aa36a43b28351069e243c4b9896f116225ec4be897f00ae06d4023402b8d960b340158481008a1704097c6bd0dde1bc459385d0808b1b2c2408a6d059a0f1c58f8aa51b5e2bcc05a85090de237fc3b186bd0b8a0e42015c48f06d20f1402a81c900560bc44868045025d072616686cb0b822b242f487450d0a198c5828b2700c71bc453f402b80aa123c015804500c501562b681ff13c900ae68586db190a06d40ff87650392155c17885711626254c4ab8963113e227402b83bb0bf2264c3b087f913e60f6c02a81f703ea38ec0158a4e83ff15b426d89e283930d3c1a88c85036a342c3b285570ae21a9c178895312ae258c02b8046803f007403084d109d6007c7118157034736a41a6897d02d336f42b8897a82af0d340ab812f18ed055e365834d078a1b6c0ab85c10bd219340b4807d0eca1c9444f8a4d0f9a348c144836f14c2234c4e481c90fe105a61a68c851a461f6454c82f11951055e1a68d0b00c6055c6de85710aad055e1a680631909007e27583c509a2007c6d4876502d2068c487806312f625f40ab897282d31b1c2e085e90416173c2e88ab905a605a20fcc6f10d79068e00f81a309d636a44be8ef509d6007c4bd41a389a213ac6d48765078a0d441a7890f129a25cc4b788b112f625f41648057036a011c4bf86c70b8217a46478ab90ba205a630581618d7a057e3788b26808f15c41dd85f90c1e182442a844b08ae352a00fc4eb078a134436d86cb003e01f43b28047025e018c2e085e90c9a1c9444f8a4d0f9a348c144836f11a627240ce87f0825f248c369892080c701f43b286db00c61b4c6918a19138e23443ec87db153228f452b8725033a196c4c7406380fa1d9436d88d31392279450b8a21025e0eec2fc844f00c6197c0fb827280c706c40cf80570fe201dc405819d0f9629043fc888b07b60f7459f841908c1011e26884eb00c601f43b286cb078a123c36d8351069e01142e085e91c8619343398047114a24544918921036a15c46c18aa9113e225c44e85310a42293452b88430ee9011e36584eb078a17042f780471c8617a4331864d09a201f43b286db02be06d40b081690ae21a9c6c1889f113a06f43fd8f1682d307a448e894082c31b6c45088f311fe06f444f8d8282bf134403e87650db6234c4e48901037a224444f8b3f17fa1c8c30e851d0ad62c1424f88cf164d01161a7835100fa1d9436d8045114a245448c892312423b7c49281b50ae219cc1dd8aa904da14c406f865b0e4604ee44f8897113a293452b88431b8a37643b340df90022afc3f4805308ae1654423883f0ec21fdc72583a107b1011603e806301be1d9436d813b036a01142b886a7155214c429081571372279c0de8891113e2cfc6c18aa10cb623520abc6db036a15c455485210a6201f4353805702ae0e2c1c48f17139a208c2fc8c3a82af15c42d7807d0db606f42bf8891113e1b3a022c3490d961b6c4e388d103d220844a08a1b123a0cb453380450d62076a09dc07d0eca234c4e489e5142e28840de80570bf20eec3fe882710ae22441ed8b3f17fa106423e853f0c0204b62dd85dc81bf239c0d188f680c701f43b281430b4a018c5a38cf512423cbc448406391a62794491804980ae028a00fc6cb09d60f1403185c10f4617a4326801f190a0bc4756812c803f0b3427584d1091e1b6c09d8c85036a012417888ad12b2255c486895f00ae15c46c1889f113a1d84421818d023e165406280ab01f2115c5f0877901be007c567885a827732142ab86db0ae2360c562899080c713ac685806305e23214096cef512bd018e26884eb1a161d9464281b505e222b44a98957121a257c4b180570bf215c41dd88550c1e182432d844b0e85012617888ea803b018427a8169003a0bdc02486c70b82164c5a7812d1c463d3c0d5813b090229b44ba896f11da01042f9836d163607fc74882850c16018c336413b8b822d3c36384f505ee0f14476880f1b86155442f8047090a17c2096c5c1169e13d456485930d8e0bdc04f83c5007e043616a82d30725027e363880f1906217c37782768093018427a801d05ee05a41e3809f009204347118f4f035623b42aa81ab057e0bdc03e897512de2604020873b1b460dbc1b686ab0332299c2d8892f0ad607c444b8bd0821b13d417b810d025a23b42aa84f505ee01f445989810e76368c35586ad0a0e17cc58d861d0c5a2cfc64f88851ab2233a096c1a706de26043ed82411b45043627a82f7069222cc4c0873b1b461aac3568a67021a15542f98ab709562c6c0ab862d04762c9c338813b056a0212086c8ed034e034c47688b112de25d41a482d706d224bc1a388a302460434149806715f904361a7835117c207ec4488b3f1bb2)) (q (ReplayFast.packedGroup 6 0x332c0208967120e03ac3ee87890fb6295c3ec8a990f9e120425a834d00ae1b6c4ea8dd9167e2ff420e851d095a13442738a25036a06344c785211a2202ac3bf81a2823300740138e231252332c3ee87890fb6295c02381450da20d344f58057034e07242688481003a28cc59f8bfd0c3a147425680c50232323c07c83c715490516023848f003a28cc0138e23069a27ac49480570db6280c46f89d5143a333c26e81471292051448381d712ce010415f8c9710060a243f8819d0f8629043e78a9911162cc45e8872515f22cfc303841d1809075e1638e2e828b13741a680570db6280c46f89d5034e2e1c68887d90fb61f7407d87cf1532295c3c48bd10e4a034409085770db62cfc5fe841d0c020514403830f061a075c3ab4147869a1b6c66587d90fb61f7454c87bb14ae1e246538bd10e4a15dc0f18147009b2cfc5fe8dd9083a14fa023c01d1466009c711834d125227ac50188df13aa0da450980210a1e28bc483804d096a011c4a4824b12ce01f410b424b8c7a0cec031cd011636311a023c6db069a296c2878ccb0fb21f6c3ee87cf1532295c3c48b3f17fa376420e8525100e20244188047033e05f42bd8221165e0c2a023c4e300ae3444023817b0621013600e80271c4624a44f58a331426143c4838021145e138c1a680571406237c4ea8369143a333c1e2804d1292018c4b3821784ca3392031c63d08ee24a44f5833b1aba34045158f57018a311c1dd85c50ba60e644098496809b007451986db004e388c1a6892913d6280c46f89d519961f643ed87dd1532295c3c48bd10e4a2cfc5fe8dd90aee193420e81ff03c62024023817d1ce628ac0a48bdc808f138c5be804d01961d5a013c01d12520da40238027060e0b3400e89eb042e1b440b08a2500c6348c4a487dd17761e24062818c80c700744f582cd042e1b440b08a2509ca018c0e4c1a7003a28cc61687dd0f121f6c52b89eb00ae280c46f89d501a2344409080ab0391085e00e89eb143a137416b830900ae085c4a4859d1776069c06289c106dd085e00e89eb143a137466782cd00ae28cc36d8a0311be275461687d90fb61f7454c87bb14ae1e245e887250aee078c0318147851e069c0688bb7024203ec3ab81ff0e0214f40a388070c0e092a0ffc6270c42201a023c01d12520da40138307069e0d441a482cd003a27ac02b8a331406085c4a4828f03fe28940da84e51b8a2edc3ec87dd0fc22a643c487b11086063406280ab008e12d43688481007a34c47458f570a3a150c5e040478db627ac50188df13aa287466783c5008e360c5158149048319345ee41ff803a0d2410b8949059a018448381ff0da205862408161087e08ee37788bc82c3139c2408dff079e058210bcbbb064e03b40728c0b10ca20cc1508c1483ff0a3c00e89eb143a137402b8a331406237c4ea81a7176e0dd407d87db0fba295c3c480d103932cfc6ec85290c4e201c0f187568297289438f808e804f00741b48307003a27ac5098a33059a24a450188df06d2009c48383290392311c2e2814a83eb149423c8c1083930ca4680412f8db6296a035c6d11dda04bc2b580f9099e01ac1e341a39a8e3e5c07f41699c1e04ee19682cd181e3b845d34077947a0672031c90700c30ca4538401f80ee202c230401d803a368400e801f125601840318e23130a1b9c1a689ed00ae289c27281b511ca0da41b78d110fb203e454c82f112d201f4003872709d612046df4063930a1b241b482cd00c6170409d8a1509d6120436b86bd0e8a1bbc3788791197d04ee01a807d0ee5018e73a8035142a13ac0224061803a007c51380611c46267c1a68a7a80c3393401a8a15144e0f140308a2d130a1704363836903920b34721813b160a018c3c8413b875e127c71c86bc80c3287c2b88e4d13da015c27281b511c6276450383bb0bf23a4c304885514622614224844b08ae193432d86cb059a018477487d91a4501860da8349116e13f45e98791104e1a343b087b5050a34c200fc01d1b42007a01fc6c70b82164c720401f803a24ac4c2801d003e285427a89ed0d96368c518813b1c460b340308169078e170401f8ac882d312045a581610aa2349c71c88bc82c30ba41b3406193da0f147268061143d04ee14c834d18fa0db4516810d8fba1f7c3d887bf04350186365801f142a13d46d18a310b0a0bc44b48061021a390c516410d8bf60a641dd89cb1ded018626e8a310bf60a6402b88e313b2281c1a8834f1c8628b432a8c6117c2018469581ed1c36293c06488c70f0a0472030c7ad0f62294c4378216803f008401a8a3115aa393200ec061003a007c0868e23069a0bdc17e897d1a4625344ba8040821b0bdc09d84eb09021b245d482fd078e17045a7897d036a25344b984e50f2623b40b0810d0d7905863778ee505d104ee17b80551b521d944be884b0422123c0b08351069e04ec4b9896f116225ec36380df12fd0586369897a827706d41e28211091e1b6c1a8834f12e625bc458897b0ae22d1c55488ed0a3a1e5c06f897f0b82203c2f4809f10be198c24282d501c604d406181611ced037e36d81b50ae22aa4290853107763a4c06f865b0276360a097c0d30f1a33d2015c63b0b99007e00e8061003e00ac711834d025e068c24086c914da25f40da8d230fba1e244878973031a015c06284ad0a3a13941fa85da825f) (ReplayFast.packedGroup 6 0x1145d483c70b823e045a7806b952a0b541c940618dda0f14756803515a60bdc4b9804712fa018439783e31ed636ca030c3c51f2201262e08b4f013d011e37687310aa602c4522803f012a0f8c476861d12fe24bc4c081a70bea195414a8dc70cf90076000834d1c460da400e8047004e0c04022c48109d61b2437682cd152a17041e380450aa60d9a013c06100fa1b044ae89630042345c4b2401d80020d347118369003a0c041a4801d1d5a018404186ed0d96009c03580490e5e26ec31c83e3094a1752024c055059a1b2c1e28e431dbe02ac4f489d111b624144ff804881573b7c5c78055069e0d2414c8271015627744dc89e311ee034c5458dad071e07943ee8a4f0f12046a055c29900aa015c6b580ab1e7a034c6ee40ab85322e3c50b88d31392240451080d30caa31846d681e50e55020e376894d0d960b34035896101061cbc4dd83e30aba152c24e823b1899020e1e28e431d5d01ae398865280c300d41b4891f12ba001c3988095198d013e03c8402809b3ce44a1404786920bc4734804711662a3c398872f0daa2cdc3e088c1090225e2023c2f106560852013c6cb04320b343768561066221a438b83190212219c6d282ea803b0bc4195890f12e625ec10a84dd0e621cbc52e8981036a15c421b4001803a00044c140238db6296c1b7836d033e06c4143876f0eb220d40ff857b1611001616480608003007451989eb11c2280c46f8027000a008c25a814712ce011c4a480011426395c0268907009e388c02082bf1a46289427385f3156e07f416785c5018a078416c821f1ae21f0a027c01d11be280c4f58a33004e00140a38967008e25240008a13009a241c01186d1059a00c40b08cb5144a292469188650fb60ed452b88ef1781000603e82110db600840008c010732367c3ed889706de0db4392819f036206da023c01d1466051c4b380230da212d400289eb008e284c02689070f2e2acc0358e2302c2013c2728a2480d71684517807d096a280c46f8041057e0d2c691836f06da28940d8828703e215543b78897106a2f442bd842709fa2cea027c01d13d628cc0028023096a051c4b380471426013448387971566395c03e86d11406237c4ea823b02c228940da8d231b7a1f6c3ee856b0ade295c3c48b3f17fa3764725841d0a3a200444088cf0b162c9c0628bc0809b0074519814712ce008c3688005035606bc7118a25059a0582023c07d1406237c4ea84e3025e2f14292853701561f6c44b836f06da2f440cf81b1050e2092011c01d143a27ac01383c51d4a28ac1dd84dd199e00141088a330db6280c46f89d50046051c4b386d3008e0134027836f06da067c0d8806b112e227444d8a570ff61ef459f8bfd083a11f429f8cef0c06180478e829e80d73194739829e809f1b6c3ec87db1532295c5e8872518ca2cfc5fe85770cb62f52026c6db034e034c1b787d90fb62a6452b8e090e4a319459f85290a7a3c92023c6d3008e013452687cd06de0db40cf81b1050e2442023c6db034e034c1b787d90fb61f7454c8a3d14ae38243c48bd105b22cfc294853d023612e435182488047137451986db1406237c4ea802100020bbc4b38bc50a4a14dc2f28b3f11862524430860101063002002c027003a28cc4f58a0311be27541a4834d1c460b3402384b50da2008c5098e5702c228940da84e505de259c0358907000a2524018813b196a2ab2002c4e5036a0d3c1a8804f0232224459f8bfd1bb2037c20e85210f0629d46d68bb7000a1d6a08cc1b5149a1d846e28121023e0a4c3cd404f869e0d4402780530eb2037c44887cd1bd1037e59f8bfd0a4207fa011c349069a388c50188df13aa00842718a2f0046241c1778967028a138c5e285370a4a036c055878701be014c68640df869e0d4408c8be0804719041778022808f007401383c51d4a28ac4f58a1d09ba333c1a68e23059a0d3c1a88349042228cc50188df13aa011c509814712ce037c512817d129204a44838555065a00c409d8cb50c9201cc3d9851f062a05ba094c3bb09ba0d240d380d3034604845d987850f0e1a8c352881d14a6295c25e84c1167e1c8407c861d15ea04a20d1c0d3034e0eec1a78351009e014c39582c10b7a0b643e18a4114a61f74216829f06e905f61dd84dd02fa068c02687cd039206c40ebc1ef03ce1e520e4c76109ba392c0e4404d904e22445fe847d009907261a78a4d0ec20dd408f829303ce293a0d1c3bb09ba0d3c027805317c2079c52787950e9e1f0c23f8d3482fb13740d380d302fa04845d98789058207bc3ee8f110e5505f606981a7009e014c0b4c1e70e55051e1778026808f13741a68e23069228cc36d8a0311be275423b80011cda241c1778967008e05164a4832d02d1011e5e285370a4a036c1a783510db6011c0558787024206c43f88119957e2e145318dd88157036c6cf839d13e9011e1a78351009e014c5f08abf170a22042dd8dea804f007451986db11c2280c46f89d51252009c711834d008e051424080ab1292046448381d712ce01f402082bf1a42348c64b8289145e28940be87f10c7a139c2f98adb033a07443e18c8f0f9e2a645158b310e4a196c1154119803a28cc1a68a03170e1f6c0208a5712ce120400e8a3311c206bc59f8bfd144a187428e84e716361942055c047028a007451980271c4627ac49481191406))) (q (q (ReplayFast.packedGroup 6 0x259c02784d5145e0084509855308721c5438b89491c7e120c024806b146a241c3ec87db119e2a6451e856b0b3e2cbc5f18cd280930074000804f09aa28bc0108a130aa610e44a4804512ce28744f58a0311be27541a48983059a05e40248906809f00740228001065e0cc4483804f00d700744b380d3129200040ef849313061bf4517405598ca28aa027c01d008a259c0008331120e0cbc4a48a1d13d6280c46f89d5009201362498a2e8093034c0d384dd052a0dd46d681e70fc21cac029845900ce1da2022c01d000227ac50e84dd05920cac26a8a2f006e284c2a9843912920a5400282dd120e03140d38375004e1f746d58928807f289422a89bc804f117c00ec001003a009c0268045007e1b24275848114da375417b8ba9078e26fc2e08c6f169e012471186e7129a01f44be81b51a461f6454c87250e4e25cc4c0892f0c9a15ac2728b891d22230428e8393016a379a024cf8100d500fe0268027003a000401f804f091e1bb417b80490e5e0f8c317851d171e01541b787e1108625ec546897c80930bdc1e280490289011e3ec881d1532385201fc027008a0f14026801d00020da439884f501be154c01f893105ee1b5c09786ad1b96291455a8645008e388c1a1815b0b6e11c405080a7043a07cc373897312f626040c5897e808f0f1417b804712e5013e71182f70dce25f47388d22809b009c027804585fa009e00e800106d2013436480271232020c48f84eb090237544dd8923124e06d42728455014a2434180807d008a055c71183c70dce325c4de85c10fb215ac54c84c90e4a0b9c66d40a5804e2032041c035101a01f44864027809a00740008369004e13ac24080831baa0c0402281571c460f1c052895713ca0afc0d5858b11ee03143ce40a58dce1b244dd8a6d00ae029408b8a23036a139464b8d110fb203e4058ca991a4a2302052c10d1949020e02686c90002009c27589bb003a020c1788ba9078e25f469187dd0fbe1ec43df897304362602041c4eb0e622abc2a982db025e1c52013c04d0d9212d400e800106d2020c01380a51c4602c456a89bb09a204643738057006a1a6403e8961036a348c688850f0fb21f843e78843061a34140bd40b1814a0da40588119004200d443a8a2281631cc42778113014602c450840a38042045c01a40838002020c31c82f1191e36e43ff4083800204a400e80830146284450682990bf6115432581b508860ee432a8e43141d04a640284ba8233257403e811e822f01f43608f78814b255c4f0807d0069028e17887c08107278401089e8809b0074000804d1c46020c49086c3006a247c05180df0231028e04189210d8600d448f892701461cc427a8553159204bc4928a4518e6191c69c40a39242246426e89231dbe06d436380a281070f141b480a51d5a00d408b8055023e020c0c681471a4604a43ec89d713c5063639786c7137e3b0c5a684a5164e1bac1f141478c721cbc339897d0d9639940a387110f8a05f625282b6828f1cbc35886e90dd6141c43841299d5a04a408480570c721cbc37381470fb21f745298a990fee361c3928a210c9a3c520a3ccc9185a0732094c0571d5a1b9c4af8a17057e06d46918d110fb21f743e78a990f120c34393818d0a0a034c0bd408380aa04a404189e313ca2dc465241299436042451140838dce020c65281c918fa1f643ee87df15321ec43df8b130436288208bc0a5022e1cc409484f50aa62b240978a450c3a191c0a38c7d02fa279a0a3c73109ea262c4c0412f8d661ba437582a882533ab401a8128814b02940978f6905e20cfc5c786e71ce20dba097c147014b045c05240df89ea09e2052c805078a04a417880df1efe25cc6d486e700ae26044768299034e1f8c4ef80a482530f1404f8e43016331f4507404d8dda013448c89210d86137401a891f0162248c0da890f0d960b34051872f07c626ec2ae854b093a22f466b40a39242248c2b88919078a249c76f8c810b8217a4051883a81631b0c01a891f12321bb439880b11b9613d42a988e715920f8c49289270776099c114823e809b0f140978027034601344ab89e313ca15c44b986cb025227a43978095036d04a60da8299194629f44f387d90b8217a4051ca991e6101360d18055091e1bb402b804d0e5e0f8c317851d171e0dbc3ee87e10f12210c09080a301a623fc54689008147257c5468960809b015c0d180550dda01344b289d111b627fc0f4894708720cbc05189f8809b068c02a8083009a06d45c78561087204a2026c29900ae0154376837303d21f743ef87890f621efc090821b01a6051436582cd009a191c21c89a9117a1e920e4c2990bf6271c4688a17036a11543258b8b1bba110c01680c903ca195415c41a38dda1cc427a8553148a025456483e30346255c0dbc1e91271068e30e86f502fa25940f488b482fb17ec14c836d0fbe1efc33e865510c6258a097c6ed06563da40978147878a0bc47bf81459f2225f2097c7311b96201438a8bad0e26151c319887a825307a44a1411f800e257208cc923021306d46538bc3113d037e27a88e90d662b02052c55309ea1cc41b987d90fba2a643c48727024215ac06285b10b5a2d6421180a508e102ae72d80351419027e22980351421020e4af89610ae206d47b2406185e2205a00ec001069a388c00e82fd00c21b240278dd50902) (ReplayFast.packedGroup 6 0x1b6c6328b5112490096184800109f200dc026804f112201f436d88851532337c01c8915114a1e843e68a4d06a20d3c029890b065a239c0d380d306ea0b6414e82c301ce2f843b5802503f62b84715405385ae0da4121803f068d00e652681e91a42329454583491c46014c0de803911521a544504053917e23cc34a8934809f2cfc5fe861d0a3a256a026c03700fa00d4569803700fa00d450a804d142209d4000404d806e01f401a858516c21b6c4e189ef119a01f40238891113e2cfc1f58bfd1c3e188c49f804911fa14fc19684ff19aa388a024ce1f151614a43ed80771001011e52681bd1a4100de293800109f200dc023896508d21e3c79440478a4e00dc20180010a4e00dc01f86731e02243400083a911d62a2c5a88963008b1f7c3df86550bee10ec33e403f8aaa328435b8af0806f000427c82db1b25009e01384ba803b00740004027800214ac17e8274803b25744a68021006a25943608ead12c60bdc20a40098d7e1b2c3ff4001803a275446f8a0313d6009c4b3807d008e388c1a686e7057e000451281b509ca348c3ec87dd0fc21f3c54c878910860c3459889d30e4a1c9c72580490c0e09a42b78c6b0b2e07543a6874f0a662002000c001006e00fc004801d0aa6139c0228949025e33aa022c01d000200dc01f84d5145e00242738553004e259c0238e23090207a414a892918e604bc0224047803a00040048027007e00dc02386ed06d208342a5822d1c7e170c3898b010e8d011e37684810aa6139c55787170ec638fc2be88c9080203ba01fc01d004e259c03e89eb11be27541b4803f1c460d3437382bf008e28940da84e51a461f643ee87cf15321e241868b3113a61c943938e4b0c0e09a42b78049009a075461b404d8486088c1a181430e99012606480af0235011e01f8e230dce0d3400480370902000400e802712ce01f4470855309ce2abc3b1804712920d0448380ef199202d405887d8808f007400080370aa60024273812f085e28bc01f8e230902009c4b3829503d231cc4948045945606244c1403f800200dc00e802712ce00244f588e10dda0cc448381a701a6011c51284e5008a348c3ee8789023603e401f8a2f0c722c0457a85d5191e1ae42e283b5078e33e455284a71d0500fe00e89eb00020cc448381a7004e259c0698047144a13940228d230fba1e2409080530fc2210c29187d915320cbc4a486ed00fa280c46f89d506d219cc01f8b8914721d1c2ba851d0e0e161a022c01d008e2894022802712ce0004198890701a6069c19789490dda002401b848100fa27ac1a489830da20b340c48a95117a28ac1e385b90b8a01245178639009a040c6f08864809b0b3436882eb099e36947c6404989ca281414a8852808f00740008331001200dc24080270aa6139c557876301de0b540b086d11305011600e802700020cbc0ef4037803a0004013896700fa0da400380451425009e013801d0092011c51281b5001227ac0008369125201340338e23069a00dc0278b86806f123c37a8907119600da033c4810dda0b24106822d04761b44182404f8fba1e240c18e3a809b00740238001142600840798a2f0d82345c5154049803a27ac0238a250002002425a8a0311be2754195899d067a0cfc7118949120e1e2c68487d90f9e2a6402687dd0f121f8437384e5036a015c1478e3b01a2268c5db80c70091013637381250aea2cbc1864049807a03fc110877d06160b143a54047803a000400484b511c2011c5098e570aa6139c328812f0b8a1db44c14047803a0004022c0210099002600e89eb140627540008a1d199e0114711800912ce0154512804909aa28bc01080471426013c4a48553120e191c3af8c4917ca33ac5d38b27025e01cc2d4843480ab0d340844049803a00244b380451c4600046678a1d13d6280c4ea804912920d04483804f81a6069c15f86e7069a13745c387d90fba1f3c54c878906161c947258121023609a40ea8053149d0126004804500020da412183430ab600740008049008e28bc2178d630735011e02380451c4600741e2829518e628ac7528982809300740048967008a388c4f58a1d09ba0004509802108ee339406d8a2f0f960e6c40c8a68808f00743728009808a388c00e8ccf143a000437a8369001228940478efb1426241c465833f006f03ac7af40098002007402384d5145e00dc5098553001225243238ceb15ae0764253812e80130074000804709aa28bc01b8a130012241c075845f06d23402004c01d00121e2a023c01d00020cfc48381a7067a25240228e230dce0d341e2836f0fb22a6400489290926260c5178ea500a900260228e23069a007466781a706de1f6454c87dd0f621e2400089eb143a137446f89d500ae0a3c6ba80d103c634440908a1301f603142a980090f56011c517842f0d661ba47ae40478dce319458e85fb08f5011600e89eb143a137466780010dea0da43768045144a023c0da85711426011c106851d045a232c2c88847149a34240da85710b22211c3d08a4d0692260c1668c0b06362524091814d06ea034c147878b12cd011e00e8045144a27ac50e84dd078a280c46f89d500020cac197833112ce2524483898303be3a9451583bb0092011c684404989ba15c402480d3036a07bc0b44049836a014c149845700ce06b404b8840808b007400086ed008a)) (q (ReplayFast.packedGroup 6 0x1f3c1308b30803b00241a4834d0276388a004c001001200dc27882fd003a120417b8ded004a37545d483c30e362c7c2ae854b0ac21c24750882a804b00dc00e8481000213c41d484af018a1c6c28e800905ee1b2417e8025130a25340278e0911221f6c3e682d914c20af4711823b15e2175477286b10b8a10c44768247034e38d200ec009006e000427882fd06d200740518dd50231007600e800905fa014a00ec00905fa01e400e4037800200dc5a88044806f000400480250792011427b803700720ea47b48f4507ce017c18e8e6f12b500de000804509ee0f2401b804912fa06d44c2897b09b615c41d4804f07ce223c2248cfa8093000402284f707920ea41f38ebb075213dc36b85a715b23282022c817006f0bdc00440278b8a3ac2004c04906d20c040008037001201140248ba9078613dc364848114da009c6f6871b163e1c240728d2e8093011401b8001001205dc022803709021b2400084f70012009c6f6871b02ae2c7c178855d0a96158438487051bc220ac5af88bc806f0da401b8301008a002401380010d9601240308923124200fc37682cd075217045828a7f0c8a2132030c045000201246da8027006e00941d48b050e121c0c32286471942120c22e81e91f09012600080450792011e27b804c808b0024013800106d20114278804705e2028c08c40478002009c022826b0fd9011600480610089002601380250002002401cc4f90aa6372c35986e90dd600d63b184ab07462c52004c027000213e439880090dad009e013800100720124023896900fa00d450a8369125607a44a58ded075230043a24049804e011c4b4807d006a2854000803906d20122023cd99004f000401c8369004e011c029830102ee0da402380010072009c029830100ca12042788873177a37b438d8157163e1d142a680e307261714104801a80cb009c5c78369008e000401c80530602120427886c9004a37b438d8b1f0e8a147452f800106920d3471182cd17f215a4762863b0d62378418d81db017a03ba029c369023200d403e8052808f009c000803905e2011c5d483c3090213c41d48b1f01da03945618392808f009c178806a804f000401c8369004e011c024c48109e237b41d4871b11ea0c04257859b0b4e20b41f8802f01dd011e01380010072007403e8035123e011c50783c3013a33b2023c07d006a270c46689ef0b0a1b6c56a8a11008e0a642fb86551122227c6c68bfd1c3e2a8431184ff0091009e0008039004e1b246f6871b0b363bc4443402785ae009a01cc001006e00e402284f7012e01361d483ed07ce0284021802f1b2500e601b836906021b2c000803916a200e400084f907920ea45bf83ed07ce028402185a7039d0126024853e807300dc756801d009a00d44f789c30b0a1b6c466891f000209d404f80471122227c59f8e1f17fa187431180490a7e13fc5508126806f00040308b510002009403084f707920ea41f683e701422eac0768042804b00041b48025006e00e4278806505fa019a032c001007213c401b802506d20194033c0a30232019c6f64065800200e43648037004a0cac711834d0dce01dc1788d230fb22a640328ba9078636e4392897f0caa26043978c9a80cb0da40128037067e072c19580390dea0004032870d1bd901de1b48025006e0cfc0e5832b000200e437a89231bda1c3416d8de71d9500fe02a8e22807300dc000803909ee00fc033c70b0e1a256a01cc025007201161b48ead000e1ee201cc025015600dc19582f11c4636a402a8035141500de01c8da1000200e4012836900ce13dc17b8037090237b45d482fd0e8a0f0c1d4871b008a2c7a01bc0010072019c17b86db006e00941e58da9009e25f44428891111e06d454c8a4d1086337c1b783751b620d3c458897b09b615c42ca841101222e4a01cc037004a00041b48039144e28c403b84f70752020c38d8481011d020e00083a909ee287c02a8e23130a1b2c16686d701060f242e08b051d8a1e4471c8a7e80ef009450a803500fa01dc4c24039800200941b4806709ee0ea401c871b1bda12043a2808f895e0b6c022c16318020d1a01cc0670db600940008369008a01f4027888511222a645268cdf0072348c047890f116225bc0de408f89ee1b2c36b80a50e8900e603e86db110a2a6466f88910f9a248c50b88d3139206f401c40458002019c27b803706d2023c4c08045014b020c04bcb510791023e1d484f70d960bc436b896501060f241e085c1160a0d1c762862d1d9a31342418ca081070ea479483ed08d61a1c6f0804280cf00941b4806709760462033c03500ce01f403bc2f100a501ae4bc80678a7200d2029c95d12c225a438f8034809b28547268034806f009400083690ce600843a28ded006e0bdc6d4804d008a047a026c2fd006f000401283690ce61d1401b82d700fa001c27b86d70d960c0201bc001004a0da43398745006e011627b803f9d761b5a01bc0210a05009600080250e620d740048b7e804b00dc000804d004a0bdc029892f160e2bc435b85c31942151464f4025809a00dc03e800104ea009451889d111b627fc493804f04be224438d87cd037a286c01cc19d070d0096000804d004a24ac01f829900020ea44848b51151601145164025809a000401b807d09f21b6c027888511222a6466f803900ce0d340128e2280cf) (q (ReplayFast.packedGroup 6 0x1ac468e86450ba502663988202812f08f418c409181b6034c4d5856111e1023e39281850e45022627b8047076e1b5a041c353061609a4392408189d60f1203cc6cb12d901de2758dfe800f136c2b885850d8612d442388270ffa26941e28e2d08aa3a4c640851d136206a436388f1010612fc087807912da020417b891305e217ec4a883df000e0e6403b40838d8e227c34e82410e4501e62b8884709b6269464081a911e23a4c4d886c71c5a147422a84b5078a161436187fd01f2043c4b680830692170403c408385ee0bc4662891312a217ec00383df073212c407480e310b9020674989b10d8e15c44238e2d0a3a1b0c44f86730d6e1acc36a85e9190619343058e810e2226da03cc89f195e1ca203bc6c3113e209c25584b30d6e11d424280e9097e217407c896d040e3ccc662406b86d6019e0f4891280c3038c0304065830e0502031c6170d79018619682d5013101662a68e8480ab18d47d0402b964e00aa029caf914c62982027ced715b9012e06a8e4880930afc4b5401d8dc20072022c2bf178d00fe205803e808311e424a403f80320e9a01dce33129100e630a8da4804f14dc04040258dbe0892010c6ef1d71007615f8deb14c10016018892e800300244c1801d000a002400080211292191c01280391d4208b2012c009003a001400083a9004225240128a25065e388c02a8a1d0e363094116402180120004002801d004200e42a5822d1c7e3a82010c0090002001400e80210e3608b43878ea08043002401089670002001400e8025144a0ea450e84db0ae201547118331120e00ec0138a2e8077034c0da83a9140a1f743f0878910862d4409085950792012a010c0090002001400e8025144a06d424782c700420bbc494828f06ea1f8442180390a3a157411680230f8e287472b86d1117900e600483690002001400e8025144a1c6c1068a1d0dda00fa010c0010012001400e802507520cfc4838021004f18e42ea40258752154c2798027146e120c71f85d28047136c54640218012289451783690e8e00940028021034e0074247800107960cac0118e23143a1f8c3688780804b001400e8009000213a450e802512920cf46158efb045a388c31b8e10804b002400e800109d228742b884d1000a00840d3824300460bbc09f80550fc2388c42186ed1cce1642011c00500122674195837116e2388a010c29917cd00760048983000200245098021145e001431c801d120e008c079807d0d82333c4b38a2b008a0f0c0708d78804718e439a86050ab63b143e3842e803b00040048a13004228bc00286390046289407984e10d2e1b04667801d145615ac02283c31d19008e0048a13004228bc2498004803b03545fa40058012260c0048a33007228940da801d14060004002896700461b4c1b781af0082241c01d8e228047008c004801d00020ea45198039144a06d436d834d1c460094483803b09b615c4554851d1c3900ee166848f143a395c368871b177a08ec5ed4025869a388c1668349001200144b38039003a00041d48a33144a06d4247853501a633d401d8e091122287472b87db0f9a1e84368871b0baa2bc4012814d047610c435885c51292048c123824f0641008e0048a33007228940da801d0db6000426884e9143a15c401d8aa9120e14741d48ab915e212c42e28cb4800b002400088e1003a0b1c011801d001228cc01c8a25000213a450e8ccf0ae236f400e8009069a388c0248005120d01260048039144a007400084e9143a28cc01dc4db168d00e60048001003a2bc4013c4f30d6e170c21f8a36804b002450188df13aa069c1ba829303ad008e1d485d11b261aac3588026803b00245198a13029600245198a131306007400480211406237c4ea80391c4600ec4b3807d01b6008c65b804114c20afc0cf81b106da1f0c13280248077002400e8643120e008451782c7007625246be833b188e0b7201dc00917ce00e4711801d0012000461687d90fb62a6452b8b3f0c3a00ec27680451ada20b4515856b0d822f42022cb1b0c5100ee00489d5140630b43ed8a5717fa149459f81ff0f321f6454c87cf0c86237c50e8ccf17a215e401d80cb01b204ac1888756807730b43ec8a990012333c5e88a1d09ae1f6c52b8bfd0a6e37643ee8789149629341478a0303d6343c315803b145500e6004801d0c86241c0108a2f11c200e44b38023123a2522011c0db0012280c46f89d500a600244ea88df14061b6c022807d06de0db4011819f03620a1c4cb8754808b036c26b81f5178a14dc02287db149627d40168ae4808b0dbc1b6819f03620a1c53a875511221f345c2403980120074321890706d208041778329125230b43ed8a57167e1874031401d8012008451786db00020d241a68e23130600e44b3804512520124483804f12920aac31e801d065a2daa027c0db0012280c46f89d5009e06c4149837500a71f6c0f78e090a6e27d2027c34f06a21b6c0048a0311be27545f08759132e2e140ff8b488093036c1a78351069a008436d80091406237c4ea81a714e614ec4488a4d0f9a1e841ba815100b20222022c00900021b6c0108a2f06920d34711898300720da47cc4039859a11a45f38369042200e448381a714e622445268375050a0a3c4a4832715ed00e61948ee10072311c68040398b8a3b142138ba6806f147479d4025853e) (ReplayFast.packedGroup 6 0x81a139c5b3040d09c62d8820684db16dc10341c7838e081a0dfc1bf040d09ae2be820684d3152410342658a8e081a130c545040d097e273820684af13b4103424f8b46081a125c5ab040d09262348206848f166410342418b02081a11fc467040d08f62a8820684671564103422d88c6081a115c555040d070e0e1820684531d0410342258aa6081a111c73f040d08862778206843f13d410341c5838a081a10ec731040d080e39c8206834f13cc10341578862373a003c735000d036630e846c819713e410340b7940600044d382f512e902060d380810dad027615e82bf0d7a1bc47114007800226d40d98007136a0034339874504060b5c10881e901120c0449986cb013a050405b83c5029a06b40ad86130c6a0b7c06585cc813b26940068207025e3a4c4d684eb02ad001e10180070dd61ba4593809c800f081c4da8203000e25b403286d515620d0417b80d8800f003447880d30352019427b84eb134a26b44b6800705ee1d8471d891284371374280410981b611dc5728f6102110866215842507e1085e06e853b178d08562e281ee841f05840b48a7f0061083633980011ca5081e1038a2484171cdc5e6420983aa0c6a103c00113e1040637383530cbe04020c7c0011cbe35ec7294031802e08d4018818e81a315c406841278902059435e400b8016049a100c00b0be107fe0058d2e83fb002c41441fb801636520fac00b19f107ce00588aa83e3002c15141ef80160e5a0f5c00b0809079e0058aee83c7002c20341e180160e520efc00b07f5076e00588c083b3002c1af41d780160a9a0eac00b06b502160058084839f05042e8400592d6001447641cd92da23b41598980825b034c6e9410789d6041c26540bb8bae04b205bc0b70175032e06580ba83972d3405d400f801e02ea0e4cd17017506f63d180ba836f3c2c05d41b586c202ea0d8cd5d017506be61080ba835b320c05d41ab960a02ea0d3cdb50175068e65880ba833f082c05d419d9d8e02ea0c6cc8f0175062e6a780ba831333b405d418796a202ea0c1cb5d017505fe56480ba82f7179c05d4179878602ea0bbc667017505be33180ba82d3172405d41658d9a02ea0b0c6c70175057e2f580ba82b717bc05d414d8bd202ea0a5c5d70cd5051e2eb866e828b171c05d41418b8202ea09fc5d7079104ee2eb820e825f175c1e340418c5a1a2200ac5250081004e2148470801700540058013025e22cc17a88e0825f000442e412d850219c2095c53b173d04a62718bc4815b1b9c056408b81160f72093c6b91d3622aa092c359059a0c62091c45b05361a0a08fcaed1b1237ea08dc33719d5046636f81f4822f1f3453040bb9456000405d41138a5e2dea03ac6f500e9043e46e8d2c81930324209410d801a26d2085c5151729042603e82bf15a1013e62d804f0dd208b2080c1010e5a1a84541410199b21cb2056c08300522cc418687250c0e07540568c3681f702d408540f38816006c008801907220e5425540eb8d86207454c844081cf195c058c1f70bc50196006867301d6019405886cb01ce170405b83c51c150196398806481d72bc435b85c313fa3282058c0b1001a19cc7bf80b7078902c64d289af001a26c41e38e930161039e4d789a5001a26c41e38e9302ae26b205bc4eb0902003433986c912da2b242e08157016e1d1435e8b5f0ec60ed438485cc81c3192431a8c4a816f003433986a90dae1d14382812e814f3a4c4d2400d814e0dac48989b3016e00342e089b0812b025449940d99656244a065c5c11592127c35e400d801a029a04fc0d91631018e2fc8540801b027c06589b303d224cc6008399013e038400689a509ee080a006c09f136607a44998c010732038405b85b90c7a01f4268800d079617e41dd806313562c1c02b83db0fe6294c2ee864d0d161a24158846e80c7027c4d981e9126630041cc806301c3134427c84f5134a26ac2fc83bb00ae0e32065c9ad09de13ac10140b783d2299c49940a7817a254204fc00d00cb01e436b4063891e080a030c0bd091e16141018950801b00344b64059816e0c6a006c0cb1366394c72f800d11e2029c29a81a913560bc44a8836b01a6244c70487871c7630041d489a4801b26cc72e80cb001a01641788951040630046be8e2680b30bc44a882030d9622ec24282d101c6040415286d5095a15340b2855f189618c412b861900c5003606582f112a226cc72e820300b2003436a806101c635f442e406180c201cc037806510ba027c62584830a9a12b204fc5cb14cd019645d8485095a04042a682a5010a312c119866480c322ec0308485095a04042a6855f054a312c318825c80c32174030854d0abe312c11b863104b5003606582f112a226cc72e820300b2003407480710daa0ec4030854d00aa312a030c4ad02e205bc241806480b300c41968061013e2174038805901c21b541d840e19176312c43f86ef0c62096415885ec81bf01ac49940d183523bb2065c96d12660bdc48982f103d22542063c6ef02bd02f6178896c81632ea44d640ab85360a2c55f40a7814e20544458cf4814f0354270853b0936029c542804b136a06a4270883d14d615ac29d878701aa33344d686c908ea13842cb84c909e226941e98120814f292c52b8c22814b1bbc35e40a386aa0c340bf87268143193c096409f80620184074885c813b))))) (q (q (q (ReplayFast.packedGroup 6 0x74e18c8d2d046a0b4c06382d7055a0952067c1d30579009e0678025004e387c70d82a085170a2c158437b80020dec478438b84460bba1aac6db1511093e204848d0149013e05d804e82ff0d640bf41cd8462095205dc67306aa19cc17a82fb001202ec0a1820d06d207340f48e7a81770bd4476873d049e3bbc10682fb00120bd405d897b01a207a4146898486f70bd4476424f888a0bec00482f50176093c160cd7b1309093e17d8009041a1cf4125c1e90519083617f82c081770f041bd80bd00120e9c17a83b3041a0ef4163824f130a0ccc157868b0d2611141c580db0b721aac2e186d70176092c0bf8e23003a11dc4bd43c186f60abc1d38af505e50ece33982ff06a90dee3398001001a0bec1d98008849f08343398001001a01d43a8863907c60dec349824f0b9e1aac36b43bd82c20bcc00743b38ce6000400683b185fe0bd471843ab817a00221d3c67306a90e8e0698f2a846f172c11b861a87432bb46c48e3a817b000417d80bc872b0e542e74361800202f2146c361051905fe0bf828c86970d2c14641f583ea0a320bec17d0519083e107828c806300c4146439d981a0a32070c0e10519090e1218b2a80ab0154146402180420a3201cc24300710e6e449828c836306c4146439787de0a321cac8dd05190e4660c828c871f20cc146438d90fa0a321c5ca6705190e26308828c83e307c4146438798560a321c1cc1305190dd6605828c86e72de414643718f3e0a32037c06f051901b6036828c84a30944146422f845e0a32126c24d051908e611c828c846f08dc146436f8c6a0a32038c071051908d611a828c86830d04146425b84b60a3212cc259051901ce039828c86db1924146425584aa0a3212ec25d05190d16121834486cf191c14642ad855a0a3219ac33505190cb6196828c86c301d456f423184620a321a6c52f0ae20d32129c25305190d7e1248692821f043c146407f94ae01fa1aec1790359046e08d828c86b7069c51b432389fe0aa215dcceb05190ace368832e855f18f414640938bee195422a845b08a220745298a9906560abc4e787290e4607dc34d869d0dc60aec2ee82a501260ef2157c5f70caa115422d84510ae215d415985bb18b2365c073417f855e0c8c1c2400f801e05fa179c22305e50d56000800c86a311dc36d857109a61f5a1a7ca6308d9006e00d801100320e4a16fc6c905bd0d365538a588697120c07089a88303077c0f58284812715cc0c0408b8126022a1a3c00912cd0d0e2988d42858f1b24163433f98020a3219ec1ad0c16053219dc52d0ded0cde614858e86670abc146420b8aba082a18cc323051907d635d86b3090e122418c8c1503ea08e41f7801086630cdc146432f84be29e2195c56f18710236137808c806b13dc01a432985ea0bec4a64033806603d2188c4b1062212ca182c6d106090c9e0f4831d85c2260a18ac4590d050c462408278812f1bbc169809681db0eac07684ae861f120412f84ac848b069c12243078b8a0b4c35e41db951e076a182c2cf161501fe03f8529019a387c15042fd8752120438d84af0a3a031402942f78b8a2bc2052c149028a0292146c28d125d064e0c9827485e7087c36b428d92920bd414642f18dba193c6c541a388ee134c2b881a285df032c0bf42eb84be2a92173c26b0a35034626d80d085c324a400082f313690b7e00089ac85bb15c44e742db845228ba0f0c48503c109ce114824902ef05dc139429f9c360a7a02cc0b900b10b0e3008660801f0b0c065800e85af075418c4207837e090410341c7837e071c04242c9800226aa163c2210dad0b163708a648587032c11083c482ef08a40e381bf02ed09162418261146d06ce16381490d7901060b7804082fb18dc12240df81961b5a048c0910c8e037a04ac9510122191c0d98b2b12a1024603a817d01321c44048817d01320b0c4d5836b122602543e5881900ea1c4428e86d70d561b242e689ad073229da161c07502fa0264388851d13560dac48984d11f4228fc47880dd173e1e1c04a87cb1032125423b89ad09e208845c689a4812b07a404a8f2682fb01d403286d50e2205f44fe419182063a34061819104e90026004895105ea2532160c2f5121d02de00089b4815702dc05542bd816e291a00fc0b7003d04f605b813c807b02dc01e42bb816e352215cc0b70fa90ad605b898c856702dc3b842b1816e300a155c0b7157d0aa605b853e854f02dc1fb42a5816e2022151c0b70ed50a8605b8800853f02dc3aa429d81b6284a14bc29512cd08fe11f826c852b0bb44c140758dd61ba403a829516ee19143238cd703d2211204cc73301310a5614a82ff052d0a6627180dd08aa14bc089cfa302250a5e1798982852b000437586e90d620a5a03ac0010dd61ba43588075052a0be414bcb6f18950a564a882ff12cd01d614a894d052e1bac37686b105320ccc17d8e3f0f8e24a42e9842b0e320e0c03a4299800225b214ac00105320bb414a42998002254417a896681df050c07742978dd21bac59386b10ba10a5617889b485271444223428f8a2e146435e428d800224ca144c5090a2212aa0bbc08503ae05dc34841018d8a0402041c6e70105028e37380a280570ff4015401d80fa0072073c5f701cd001e39b8006850f16142b442858b0a159213cc58509f509de2c2847284eb16142c142078b6a) (ReplayFast.packedGroup 6 0xd52139c9b70042269405e89510a5a137c5e2426f877617dc42787f50142039c7a6408f828e1e1454c808e828f138c02b8d5516f90246271864101b61b6c32a807d004e05c408c8bc515321e1c3d7886d0a6e1c8c3928b7d030a018c14d828a80c717dc03181ab0d0207dc22c82aa804300341b5891304ca00841038a01136d008605e89510122008206ece6112d900860108987136e1b8405e8951057e173c30e86f90eee2242060cae50af5008613280bb00420b5403c817b01c209cc37782390d7a186c06083210502051a010c0bd12a2008406e8b6504de1bc40f985d10b9e0e6430e8367136e14ec03c86bd08ea1bfc24c402196ca0434010826f0de204e40f9831f046a2172010c10d05aa04d4010827300f205ea139c0e116e6312a137c0e1072a322c42e4269826a008212ac2550d7909960e78399017a25440c6861d012226dc59f888b102a099475489ac84cb02f44a88161012226dc0c6861d167e22443e6836b122607a40708141090e027461f42558e3a0c6a127c37b0039090e2e885d50d62038410e82e68287050c143424182860d120b3c16704a905b60b6825482d705ac12a4233868209520e1c1c304a908be1198254843b09a412a41bb83760952037c06f04a901c6038825482b3056412a40e981d209520b1c16304a907060e08254841f158412a41cb864a09520e2c33904a9038e071825480e701cc12a41b78abe09520d9c56304a904e609c825482ab055412a413382660952098c13104a9054e0a98254826f04dc12a4135826a0952049c6c1012506b616883d28357187c17841a389a60d320c5c2d3041d041e364810683130004121412b81ba04aa0bdc6f114a900c61698030814b0b340524081876e020204fc4e3013d05e62e183d882cb09940b241778176391a08dc0750235026e22282c88027026c0094171947a08ba0b7ce1f0d3e2ca437c8623055104163688105048213220b2c2030dd62d4a056ca990f9e0afc03e80ad14c10436196825482131624191402b848a069c1d482491e522d1400d802b0d6e035a06ccee104a902660b8825480cf088c1634019879e019c00c898280830d3c5304019821a06340338019021a0504020818b01b1010608681410292010419e8067003205ec305866d04f617441d681fb182e2192020c10d00ce026400089b507960f5c33985fd10b21f943f583bf008103665b288648083287450980d90082142c288818d0c7228cc1e6827281b3391c0c640418292284c02080d90d6a059206cc14902821af40d983c907c501063398149028205dc35e83e30c723c7a00cc067021a026450e814907ae284c00089b502820f2c16880d90772042433985fd10b21fac00c848b0d7a05dc0b2401982823b147238019035605bc1f0868d070201020bbc8951502226440f8a570db201d451983510a5a3be413782c30ded05960a08ec5045209240208ba7052614340bb410985a2005c033810d013228740a483d7142600044da8141145e0424245828f03f21af471180750a1a28cc0d18165018a11dc26b8b9d17ee0d1c00e8a610f96206474e416588ee135c5ce8255038a0bb40b5834703d20cd2084c10d028204241d285d08213019c00c8001136a0154176835c81b30b44033810d013228740a483d7142600044da8141029a03640d6860b031903660a0814d0c9a0f2c3398ec5039617f45d3885909160a4c3f286bd077e01d42868a3306a209ca04cc149028205e40d781bd0132219455984891d1a1af4149861315d6059204cc14116c9019e08680bb0312000404c88b913420f5c4d580bb1366043410889ad09ae0cec10e89b7017a2544180806701b6190412a81b7130e298401387cb1482206444580d9021106de05d8141059a0d7c1b182e3036e19b412783ff08120e6a1afc32d1dc20e74070819d18950cee04c8001135a0f5c4d580bb136604340b08141034626dc103c09106c2002204cc09907ae11120d1c52d0db6134c2b881a3107622142c7867906750266194810d07160f5c6bd82f5130a0264125410d800217dc0868207017631ea103c5f7040e00041e842078bee28bc000810d07d60d1c1eb85f7145e284c000810d053a081c50e835f09ae1b6c360852d0ae22e8c6f288110bb226521afc35f03d20cca1afc22907de0d7a103c3471af6095c1148249040e075c34983ef83d20aba1f5c3471466001e003824a87c71ae46458ab2825b138409643d780020f3c1eb89b507c617dc517829507520d7419f43e3830e0f3a1efc1e906610f5e05d800107c60f3c2fb8186879f0f3c1eb800107be0f8e63d810c87bf0f3c1eb80010bf632ea1ecc36f1d1d0f5e4f585fb145d0f3e05d8f55079e06321e9c10309020a3c14980c3094e20b21e8c29502190f3e05d80010ce6043414a83c9855e0d760f4834682cb05941ae43c78a9e09520fcc2cd03f10f0e2a6825483b709ac0ed851a81af08f45aa40cf94ae387c06486fb1c121c0434d86df01ae188c06785e081ab0354069895c8783084418e43bd890213a470942ef87520914087421d843a0bba033c00100cd009e3e18885004d0ece0a3823685bf00044d28e9305bd080612a81e104010e9e19a8254857701d415d422b845609521bdc6a50d3a2cf416c422f94ae009a102c205045e305a16bc4d907ad01fe51e807e8563071412ac37b120d)) (q (ReplayFast.packedGroup 6 0x1cdc027406182722d5a016c06f02d9005e0b6824d062d00360068017039d008607481e0802f01840068161040e26dc05e8951002e00841648141164e120c04e806515ce00b4062861d106d0196030802105922c9c0068161028202f44a883b5040e26dc28e850d078629fc0f9898701a6014a030c00d02c20084164814500c20ed41d480650942037435e4065801a05140b08021059200b4305814d02be0f140938de70172077442e40618c1a00b60c6800d840e26dc05e895100fa005c01082c9001a268445c802d00c201942ff80790d661b6437789551112384c4c3851d07322ff44d2812f057e221444585f50f9e2a643fb8083154215ac6d789ad0776301426e8b3280cb018400b80210592019425984af1b22120c62584310b990196030802d017a254403e801700420b2400689a111720e641d48b27134a04bc573814f00ca17d428e850908aa36bc4d683bb05ae13643f987f70196294c41f80a107aa03dc2c74079805a02f44a88207136e0084164800d134222e41b5891300f203841d489a5025e02fc4d6896d0d96033a070c061002e081c4db80210592003425984af0a3a06541a540cf89ba0eec02b85f70bfe01f41cc83b503f601ac45e87f30ffa1fd423a81e1103a294c3e6876100fe12f40e880cf0192042423e8e4b057902fe030801700420b243648481099612bc45e80bf076a3984083407991161fdc05e895106d6244c03c800d0bee170c204806100420b2471289a500ae062407081790ba60e644b68e61117a12044d6806b877613741ed406584c22b9a030c36b122600340328061134a17d403584fd018a00b410389b7017a25444d088b902221f0c3e48a4115321d743df80ab9116387c031c6db0caa2a8463281850156018a088c07d05b2381435182a11c3e06ac327888504262a4a04ac7fd0fea1f3452b807f02de0b62032c065134a0dac06280210592044404a80e301d22172088c00d07960b7c09784551226081c4db8021059201ac241802d017a254403e8017134222e42e28111027a0e6414485d3095636bc30e851d135a1be426c8a5704de045209ec06b00420b24241800d07960b7c05e89510b8a027448985f7018a003422a8913017a25442728057172e0b62035c13d00aa02f40358950827b00841648c4b164e04f407085d4812b081c4db853512260254006413d827a01944d28207136e0034312801700420b2473e8ad901ad04f601082c9036e04f20a7c3c315cd00b61b58151040e26dc0068623122617dc016841f131100b60068151005a081c4db862302b2003448985f702ba05440a78207136e188c206801700420b2428e853d096612b44aa8ae71b760ed40f08c4b01c2029c11b89870c9a1b8433d415d86d6244c10389b7140200320acc421111e05620a8c00d089a114403089a4829f0034062836b122617dc10389b70c4602f44a8807d117205644428891111a2a643e687bf05b2298434f86551839044610389b70db21b841838986805b106c20b8207136e003431183f3017a25444d088b90222034c162802d11220572016c0d30f9a1e84064802d05b2053c0a8888102e6356a0aec207136e00340acc623167d044620b8207136e00343118eb3081e105c1cc8207136e0034311801700420b2409e822b0222058c38084af111e120442189ad09b62f3a09ec01700420b2456c84aa82230e6410389b7081a005c01082c904560f0c6258111095e12044d684db0db6081c4db800d0c46103c20b8e96822302f44a880210592031407180e902b2298442e8eeb130d017e1f683e700be09da053c10d046a00c409c831e802f0dac0538111002e2172053c021059213ac27b83c5014e06f44b64111814e008416480f1876a073a00bc0a702c2008416484eb09ee0f140a0814d02b609fc05d8017090a067c16888fa8197195c3f987f714a621bc2f182630d01029e01082c9043e13ac4d6800d09ee029a04ac1a90741022e0c984ca80cb00841648af100420b2427b806500c202ec35581110dad018601082c9075213dc122806107ce04fc38d823d1896170c2e8406180420b24122822d1de2312a010c00d134222e405e895100fa0dac48982650bee00842dc86ab0d6e022c4d28207136e018406586550db60254320807f109e225c2ee8aa1077215ac25b84c513590256006836b1226099404589a5040e26dc03080210db6195406585c50bee025409f80f103de0eb41f381ff089203e630e867a81e302544d6800d017a0dac4898265040e26dc03080211402195435c86b10b7211dc36d895100fa0c0406d801d130e043409a837106360d241b28725010a225c0e1806f149603c40b640958116269410389b700c2008435586db04ca003432a80cb0d6e16e41b589130bee02f44a8807d012a0c04081882d099615ac1dc8cd90e45025600680bd12a20dac4898265040e26dc50080db0116269401085c503de0eb403080bd12a2081c4db85c30d6e16e41cb8c4b03fe090c30e8139049e261a048ca4b0279022e10389b7017a25446bd826506d6244c00689a111720242010c0bd012a0dac48980bd12a226dc00689a1117205c4139836b122600844d2805709c602f44a880db0f0e047407c8b7d112e1fd440f884f136e0994097800d0bee01f44d088b904f626b41dd821b02ba0284073808b07c909ee11084c70caa) (q (ReplayFast.packedGroup 6 0x27e51d8978813b07c40aa813100c203ec0cb85090191021e00182f502e6000a041c0b5174a03d403d83ad005e0e5c13b83f080c30e9c0b3806100e60a12020c16d02d601c464a402181760ea427b8021008e010402f402180020ea409f83b700ee0ef40db83c301d2038c00783950725000e0b48003146605bc1a389d511be0f2c010812314260a74517831d1e0e005c711808180022984520888b0f96206415f807d0db635fc01385250a6e1f3c54c80a31542387c15082a50fd220c46a080c0802f0d6400b40218752069c11582ef09660084255400382d2000c5198d7b068d00ce09c81cb038600cc0b5405183960202025c1c1037602a40ea81f10311000e0018a1280830db405e4003852a000a01fc6ab001d000e0208a33068e0b8400181e9007d000e17081e9000500ee5008a2e800705741d48003036e0f0c01d82b7174d01261ac837480830f04181403f8b8a0ea41d3810f0ba6120c1e1861d013a12c471180c50081003e35886b90b8600fa001c4b10d5a12c444186b70d66120c0f08e8f02f20db401f400180060004001800f0e660bec00483b1051900e60d481a2804b07a40b1400f801e0424001400f801e043417d8002801f000c0248001004a088c17f800e804b000c00482c1009225e2001c0b7052a05bc00183670319000e1a38327000602da00ac6e1057e01f401387cf153202b4051830d0e4a2f44520850511163d62001c98305c2000c4f580570092284c2718347053a0da40128a330db600e41a4835903b2388c04382bf19ca2ecc3e187cb0f9e2d9c40c830b061a051c08e8015015e014429d82170096027c01e822719c501461fc81b88073000c4f580491426138c1a38a330c8228cc36d80491426000c4f584e3068e260c170829d004a01f44ea88df074e0ac400b8e23057e33943e187cb0f9229043e78a9916ce20643ae888b028e00546bf8157010611b429b8a2f0c3e17ec1528050802f0ac41d380d906ea00ec5d3822f00e6005c12e4025868e0524519400394660d1c4c182e1007207a43598161016e048c0528a2f1c460d1c024829d14c2290444587cb10321f0c54c86e1057e05841e5807d1426275459f861f0c4603c401282a1054e28743f4847715ca21e41cf80030b7d00e6519834713060b840f48983016e05045b28ab302ca0c6401c41659c460d1c024829d14c229044458b3f0c3a06320b0c34702930124092cd7b142502964c18149028207e4052803b033a2e9a01cc3590282052435e8049024a09540d78183007207d2008c397002103661668359039603620afc20300ea059471f8a4282b7080c146415784520ccc157838517de1a2a0aac2ad03aa005a091c22904920ccc157869281ef08741178c9e81e3050412b81b480c30e9c378813901ee01840b340c982ae0a1205ec3a50ba9027609c80e1010307040dd81d503010196107823305750126086804900ea02740b0814105fe0bd439986d70102067c0ad8ab900c9012604e800105ea027405e800100120124063c2ff1c61012604e8001031a0db41b78187009203c406381ce809302f40c6898500120124711800105fe18740b082f300fa0544236888511222234458896f12e6243c3e78a990f9a1efc2fd808301460322078c0f105fe05840a083190316067c1c9817b003502764ea8983013a0c7405b818705da07244f58347145e07a408fc6f506ce046c0c980b90a3a047a05cc075041e071438b409d82be0c740f48983063a00640af88df146605240a08123036228bc0c6861d0076120c1228155013a27ac711846d110a224444687cf15321f343df819503da079405c4123863a006446f807d029205040c6861d00760abc0aa8a2f1c4611b44428891111a2a643e687bf163a274c064c0c902460a7a006c2d1090200340c841ad876a03a4188400d83d60f0c07181ad06210006000800c8387072c09c816c82bf0eac14b810c82ab120c0fc411f8352047a018c3a706b20dd405f83a7145e00c4199815d046a0c5c0aa8258806300c406583c3174d02fe1d381bb038207c40ea80850462057c12c406180de0752028c7a70546014414d847a80b70cc437681c3014e2d5c166835900c204d409880bf06ea21940f8806f0382016c5d3402d85620e9c0ee837703aa01bc016831304a507761588145002f0e9c00b81f0806302640b5807300e204d409c8ba7006221920e8c13102d9070e3768370806b078401a41bd84460b6a0d5c00510bd064e51983310406064a0bec985066208944c1898504460dcc6db817c80631bbc018419585360c520c9c225070d0576071815c831308c4141408b97d6022c2624181810a08c418b410980020bd4084417385fe243a0b7c67f063905a61768edc82c70bfc48f404f945e013c509415f82a60c5a0aec0e910c902a60dd80a882b30b5413441519306053605d8980828b0ac41d38384827b091c3474129847a08fa093c49114650456039816c821b0004084c00d1369041e29d812881ef04340b3831b086601c40f9828480db01bc04c8167027204d4142838300da08d40c040178262005a053c2d3014d038609c802d02da0754128831681bb1efc61340cf8dd63882065c1b700e6026205fc20902620212054c1c1010901b6036843104b9016e02d8465015102e603e808301460ad203cc0bb0fdd01960b48c06809f) (ReplayFast.packedGroup 6 0x3d5446f8021143a07a400fc00109ba0eec06981bd00ae01f4157833302fe388c15f8a6117661f0c3e5819b034a294c3fc806b07ba1124207868f003e193405840218002002c001812f0da2097c2408f1b05d604a4082826b0206075c5d3800f0056008412082e5070900ae135817709021b440bc8ab301de174c6ed830f0c2604f2014c2e1068e07a4517800b037a0abc19983a700520764037825c80530ccc0a2402398c2028407383e480370e5c1c780cb01c6077a008c1a51a6d0036000812f04be120411580d70ec608041c880f304d60cbc78d86a903b5002e008800b068e0034193800313d6006c537831c8037046c1b38fa11c8900461a3800d145e1cdc193828c801b002c00189eb09be28cc2968bc5068d002e509800b00060d1c4f5831d04220f7c02786e5023d002e509800100060f04006826713060d1c51989eb063a3a4c72b80110002195436d800313d611547498a1d01f20004368812f1636002c0db83c30036022a006c347064e0032005c15d00150086166823a801b0034517401b801e12942e6400d80020f044c18347000628cc4f5831d05960034008c3a30f0e37ea006c001063a000c4f5805709ca28cc36d89d511be0abc1998031074e388c0068279143a0eec2b881010022006c28e8af900a60cdc55488910052079422b81a10f9a0ad200dc1ad0401004600085c5071e0e442e98ba70732053c03580c5022e1ff2006c001074e000c09786d10022057400581b7078600345d340118da2120415783330b8a0b3c0e983050722081412e86f3015201bc28c829303b2021432c8196801b003c0bc800d03c5002e00086d1090204bc0d6831103fa0ebc0fd800d02063a3400785150185001e312867a8007001c17d800700120bd4005890f000e000c399824a80170bfc003c003000e057c003800302de056a003c2950016001c0088a1d068e00e45094011800e002c4c18a1d068e0b845098f4903d2000400181c5002228bc32a847700b6046c711851d0dce39546284007801612d44c1834705c2284c14e801b000e28bc01080010a5e06a427089d511be024c2288785102220ec69f812d186a1f9c0ba877b01fd008629784e10225001e003800280370d1c17081e90002000c0e280110da201d41b3811b078e06cc722800f1916006c55981e3040a0eca00dc6d100ea2eba008c0030e6e1d42005c00306d2002c4c18011145e237c50e834705c215c400d81a901a60084011851d03d2046a010c0010bee136c2b886551076211c54c82dd01d61d845a18d8303ee03f468d86e70571006e00082e100ca02e4148861d1c7e01a406c8afa80230ea4240871b0da213a42a5855d0116309400d400b8752000c03a87370c72082c2e680cf007d000e001800b0022088c03382ff05ea022417d8009130a25e432084d712f500460088a328033071c1bf81cc80230a5400080110016000c1e583690d821b6c00c802111be27541a38a1301aa2ff4442889114a62a643e68c6515420c740c285f70102133406686a30fa602341ab4021801628bc1a383270245006600880030a76284a008c001003204fc00581a700220be402640118002006409f800b063a091400180210a3a08f41a380d30021008600081a7005609141d4835b161e1214077802f07d208b4079803b02f1006600581a7048a12041de80d7003203b4072821515e100661de80c50e36147418e83470023014c0f48ba71c46260c18c804880170044248800a8023002c19480030016006417a80108033000403e853500320ee409f83bd041a0bd40628bfd1c12224442787cd05b2054435185f71b39006617f8046801728cc005800301a22872005ca33052a002c092834680170d1c18e81e900060ef40628983068e0c7400c89d511be13a438d800b145e0bf471182cd06b20c645fc8143081a000429a8e09112e01f467a865511220cac3e6811080170ea419f40038006002c17a898500020bd417f814d00422804487402184460bd417f808905f600240a680df0d5e1aac1e583a716ca243c458896f12f2036c0408e23035600b413480f68017000c17d800a802335ec4bc400b80061244000800b00060024008813f00420bd400086db029a195431286f9110a2a646c18d7b1415008605d83a909ee011c7a2805f05ee01741fe83ff036e00d2008c001001237b41be82ff06f200440108a01031e026a010c0091af6247a008c4f1075201dc1de82fd008e06dc1e180e901c6388c00d80970725002e00182f5130a000c004800b05ea000400180a900420e9c05d82ff013e388c05f805104620dbc09c8153071a052c09d804a8017000c17a800300420024005834900220de46f6401180021b6c0a68c6512f225ec44b8a4b1745002e00180090042021c04f8e230422028c000800300420e9c005813f013a00445f4828517f21ae45b281f28023000c01083a700820154019801101ea0e2409a8114806700cc3788058808301b40b58099026a04e40388215072a010c0f3400b800600841d386c903ea01cc005806100821324284828504ea08641cb807b0085010605d808280170e9c18b823503ea0104264800b099501ce5478131027209d4264400b874e029402a800b003609d403981d080170e9c07085150a26002c18d40a582d6026409a80710725028e0018021074e13c477e809d0166)))) (q (q (ReplayFast.packedGroup 4 0x9f4563861f1162000432a8c1b012221b46fa401980160bd40018972802f002c17a814d0015003600582f50002002c05d8003025e00347c740118e660a32007c0010db60d0c31180dd11190036364848109d6022c5f684ac80170d1c005898305c2003451981e902b50036000834713060b8400189eb13aa237c005800f00220034509829d020e138c00b8e2314c2014c0b88119148214dc3d7886d112e02aa006c0010caa1b6c00189eb05c2015c7aa807d13aa237c097800d00fe213c3fa88970e4615ac1598a1d07761374011821a80232804000400d80020ac4247800305c227ac02b8f5513aa237c1d3800d143a13745f88011018a038c07482150ba20e6404a806a8023006c115809902d601bc0388ab3002201545d34011826e04cc0f58205010900361d3800304be1204006810503e1003e000800313d6260c17083471eaa237c0058a2f0052003c509807903d2000402b80d302561e1c0908199002204740a3884f0a761d240de807d02fe007c711803d008a197c0fb894e801f0d1c0148a2f001606f4170802103d2000400581bf03ae06641a380d3000627ac1708057025e0abc0078a1d09ba2ecc15f8e2306320062007c6d104be120478d82eb01ae09ac0818ba7001e00aa010c001068e00a4517800b037a1bd400189eb05c2) (ReplayFast.packedGroup 3 0x400580bb000e088c10f800d05fe0bd400b80190012000c097817d0002034c10f85f50caa01f44878057001e22c44b7897b00fe0eec26e884f0f5e1fd4436889701422fc4280844d00c5003e36d807d0d9236bc240856b17da1c8c01b8de6801b000c15883a7045609c41368013013205b407180e90216080417480a6800f003c00b8019001a002c004800705320092003c001001611542fa80070922002c00480750e66071438a8e9f175a0f1c17f81e919ad001e00086550db6001a007c00b002e006400682f5001e002c0088984801f0004272800b001217d422a865500fa1b6c00782ff121e015c4bc8d690a5a)) (q (ReplayFast.packedGroup 2 0x25e44bd800509c6036c047847718c22fc4059801d002a35fc2dd83530a6e0aaa006c001001e005c36d800b0012001c11182f50562000c11088b112de25e400280b31afe009c28e8a9919a209c2002c00b04460bd41d38309005a0014117821d193e0dbc0ac8239001a217a007c20d00150036038825a8007) (q (ReplayFast.packedGroup 1 0x24063800b000e056c248800b0012000c0008019020e1112000c00702b6049c000800b0012001c17a8003002e195400c807d0db6003c00688b112de) (ReplayFast.packedGroup 0 0x21a05a400582f50016)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h18 h27 h30 h58 h60 h63 h64 h92 h114 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u82 := (R u18 Z864 18)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,Z4125,Z950,Z950⟩,(R u101 Z1895 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z331 71),Z3866,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1175 71),(R u121 Z2093 121),(R Z2884 u64 64)⟩,⟨⟨Z531,Z3973,Z531,Z531⟩,(R u92 (R Z1441 u76 76) 92),(R u37 Z2281 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z722 7),(R Z4046 u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u92 Z1650 92),Z2415,Z3427⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3719,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1025,Z4148,Z1025,Z1025⟩,Z1931,Z2762⟩,⟨⟨(R u71 Z367 71),Z3897,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,Z2148,(R u57 Z2926 57)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z3991,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1499,Z2332,(R u63 Z3231 63)⟩,⟨⟨(R u12 Z765 12),Z4065,(R u12 Z765 12),(R u12 Z765 12)⟩,(R Z1737 u50 50),Z2469,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3761,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z2794⟩,⟨⟨(R u65 Z431 65),Z3914,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1244 57),Z2194,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z651 u69 69),Z4009,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1546,Z2353,Z3310⟩,⟨⟨Z798,Z4084,Z798,Z798⟩,Z1791,(R u121 (R u114 Z2516 114) 121),Z3545⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3816,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1132 7),Z2035,Z2829⟩,⟨⟨Z472,(R Z3934 u60 60),Z472,Z472⟩,(R u92 Z1370 92),(R u12 Z2236 12),(R u57 Z3112 57)⟩,⟨⟨Z695,Z4027,Z695,Z695⟩,Z1585,Z2374,Z3339⟩,⟨⟨(R Z859 u82 82),Z4105,(R Z859 u82 82),(R Z859 u82 82)⟩,Z1845,Z2618,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3677,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z961,Z4129,Z961,Z961⟩,(R u101 Z1901 101),Z2722⟩,⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1187,(R u121 Z2106 121),(R Z2906 u116 116)⟩,⟨⟨(R Z541 u76 76),Z3978,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1447,(R u101 Z2304 101),Z3198⟩,⟨⟨(R u71 Z736 71),Z4051,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2439,Z3434⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3733,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1044 u5 5),Z4158,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 Z1935 101),(R Z2776 u50 50)⟩,⟨⟨Z386,Z3901,Z386,Z386⟩,Z1220,Z2161,(R u121 Z2935 121)⟩,⟨⟨(R Z620 u5 5),(R Z3996 u60 60),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1532,Z2339,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u12 Z771 12),Z4069,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u114 Z1752 114),Z2478,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3773,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u18 Z1089 18),Z2011,(R u114 Z2798 114)⟩,⟨⟨(R u12 Z443 12),Z3919,(R u12 Z443 12),(R u12 Z443 12)⟩,(R u121 Z1268 121),Z2219,(R u121 Z3028 121)⟩,⟨⟨(R Z673 u30 30),(R Z4014 u60 60),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1553,Z2359,Z3317⟩,⟨⟨(R Z805 u76 76),Z4089,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1817,(R u121 Z2529 121),Z3568⟩⟩,⟨⟨⟨Z267,Z3823,Z267,Z267⟩,(R u7 Z1145 7),Z2054,Z2845⟩,⟨⟨Z484,Z3961,Z484,Z484⟩,Z1384,Z2251,(R u121 Z3136 121)⟩,⟨⟨Z700,Z4032,Z700,Z700⟩,Z1606,Z2379,Z3382⟩,⟨⟨(R u18 Z875 18),Z4110,(R u18 Z875 18),(R u18 Z875 18)⟩,Z1866,(R Z2641 u116 116),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,Z4136,Z970,Z970⟩,(R u37 Z1907 37),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z342 7),Z3879,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1195,Z2135,(R Z2910 u116 116)⟩,⟨⟨(R u12 Z553 12),Z3983,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1473,(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨⟨(R u71 Z746 71),Z4055,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2458 u64 64),Z3441⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,Z4163,Z1051,Z1051⟩,(R u101 Z1939 101),Z2783⟩,⟨⟨(R u1 Z404 1),(R Z3905 u27 27),(R u1 Z404 1),(R u1 Z404 1)⟩,Z1224,(R Z2168 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z628,Z4001,Z628,Z628⟩,Z1536,Z2343,Z3302⟩,⟨⟨(R u12 Z775 12),Z4074,(R u12 Z775 12),(R u12 Z775 12)⟩,Z1756,Z2484,Z3510⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3787,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1112,Z2025,(R u63 Z2808 63)⟩,⟨⟨(R u12 Z451 12),Z3923,(R u12 Z451 12),(R u12 Z451 12)⟩,(R u121 Z1277 121),Z2223,(R u121 Z3041 121)⟩,⟨⟨(R Z678 u30 30),Z4019,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u63 Z1563 63),Z2366,Z3323⟩,⟨⟨Z811,Z4095,Z811,Z811⟩,Z1825,(R (R (R u114 (R Z2591 u82 82) 114) u116 116) u122 122),Z3591⟩⟩,⟨⟨⟨Z290,Z3829,Z290,Z290⟩,Z1151,Z2060,(R Z2858 u127 127)⟩,⟨⟨(R Z488 u76 76),Z3965,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u92 Z1424 92),Z2257,(R u121 Z3150 121)⟩,⟨⟨Z704,(R Z4037 u27 27),Z704,Z704⟩,(R (R Z1630 u30 30) u64 64),(R u63 Z2388 63),Z3390⟩,⟨⟨(R (R u18 Z887 18) u50 50),Z4115,(R (R u18 Z887 18) u50 50),(R (R u18 Z887 18) u50 50)⟩,(R Z1870 u116 116),(R Z2645 u116 116),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z986 18),Z4142,(R u18 Z986 18),(R u18 Z986 18)⟩,(R u37 Z1911 37),(R u101 Z2746 101)⟩,⟨⟨(R u71 Z362 71),Z3883,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1200,(R Z2142 u58 58),(R u57 Z2922 57)⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z3987,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,Z1495,(R u101 Z2322 101),(R Z3210 u122 122)⟩,⟨⟨Z758,Z4060,Z758,Z758⟩,Z1712,Z2463,Z3449⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,Z1058,(R u37 (R u7 Z1962 7) 37),(R u114 Z2790 114)⟩,⟨⟨(R u65 Z421 65),Z3909,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1229,Z2183,(R u121 Z2943 121)⟩,⟨⟨Z635,Z4005,Z635,Z635⟩,Z1542,Z2347,Z3306⟩,⟨⟨Z782,Z4079,Z782,Z782⟩,Z1765,Z2488,Z3524⟩⟩,⟨⟨⟨Z164,Z3793,Z164,Z164⟩,Z1126,Z2030,(R u63 Z2815 63)⟩,⟨⟨(R u12 Z455 12),Z3930,(R u12 Z455 12),(R u12 Z455 12)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2228,Z3105⟩,⟨⟨Z685,Z4023,Z685,Z685⟩,Z1580,Z2370,Z3328⟩,⟨⟨(R u1 Z830 1),Z4099,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1840,Z2600,Z3614⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3833,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),(R u57 Z2070 57),Z2871⟩,⟨⟨Z493,Z3969,Z493,Z493⟩,(R u92 Z1431 92),Z2266,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z714 7),(R Z4041 u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u92 Z1639 92),(R u63 Z2401 63),Z3415⟩,⟨⟨(R Z938 u27 27),Z4119,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u101 Z1889 101),Z2657,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,(R Z4126 u60 60),Z952,Z952⟩,(R u101 Z1896 101),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z332 71),Z3868,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1177,(R u121 Z2096 121),(R Z2885 u64 64)⟩,⟨⟨Z535,Z3975,Z535,Z535⟩,(R u92 (R Z1444 u76 76) 92),(R u37 Z2285 37),Z3186⟩,⟨⟨(R u7 Z723 7),(R (R Z4047 u27 27) u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u92 Z1651 92),(R Z2432 u127 127),Z3430⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,Z4149,Z1028,Z1028⟩,(R u101 Z1932 101),Z2767⟩,⟨⟨(R u71 Z368 71),Z3898,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,Z2152,(R u57 Z2927 57)⟩,⟨⟨Z599,Z3992,Z599,Z599⟩,Z1528,Z2333,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z768,Z4066,Z768,Z768⟩,Z1749,Z2472,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z2795⟩,⟨⟨Z436,Z3915,Z436,Z436⟩,(R u57 Z1245 57),Z2195,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z652,Z4010,Z652,Z652⟩,Z1547,Z2354,(R Z3311 u127 127)⟩,⟨⟨Z799,Z4085,Z799,Z799⟩,Z1799,(R u121 (R u114 Z2519 114) 121),Z3563⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3817,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u7 Z1135 7),Z2048,Z2833⟩,⟨⟨Z473,Z3935,Z473,Z473⟩,(R u92 Z1372 92),(R u12 Z2238 12),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z697,Z4029,Z697,Z697⟩,Z1590,Z2375,Z3351⟩,⟨⟨(R u18 Z865 18),Z4106,(R u18 Z865 18),(R u18 Z865 18)⟩,Z1849,Z2619,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,Z4132,Z964,Z964⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z339 7),Z3876,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1189,(R u121 Z2109 121),(R Z2907 u116 116)⟩,⟨⟨(R Z543 u76 76),Z3980,(R Z543 u76 76),(R Z543 u76 76)⟩,(R Z1469 u30 30),(R u101 Z2307 101),Z3199⟩,⟨⟨(R u71 Z740 71),Z4052,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2444,Z3436⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u5 5),(R Z4159 u60 60),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1936 101),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z389 1),Z3902,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1221,(R Z2164 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R Z621 u5 5),Z3997,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1533,Z2340,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z772,Z4070,Z772,Z772⟩,Z1753,Z2479,Z3505⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,(R Z1100 u30 30),Z2022,Z2799⟩,⟨⟨(R u12 Z444 12),Z3920,(R u12 Z444 12),(R u12 Z444 12)⟩,(R u121 Z1270 121),Z2220,(R u121 Z3029 121)⟩,⟨⟨Z674,Z4015,Z674,Z674⟩,Z1556,Z2361,Z3319⟩,⟨⟨(R Z807 u76 76),Z4090,(R Z807 u76 76),(R Z807 u76 76)⟩,Z1818,(R u121 Z2532 121),Z3569⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3826,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1146 7),Z2056,(R Z2853 u127 127)⟩,⟨⟨Z485,Z3962,Z485,Z485⟩,Z1393,Z2252,(R u121 Z3137 121)⟩,⟨⟨Z701,(R Z4034 u27 27),Z701,Z701⟩,(R (R Z1627 u28 28) u30 30),Z2382,Z3384⟩,⟨⟨(R u18 Z876 18),(R Z4111 u60 60),(R u18 Z876 18),(R u18 Z876 18)⟩,(R Z1867 u116 116),(R Z2642 u116 116),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z971 18),(R Z4137 u60 60),(R u18 Z971 18),(R u18 Z971 18)⟩,(R u37 Z1908 37),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1196,(R Z2138 u58 58),(R Z2911 u116 116)⟩,⟨⟨(R u12 Z557 12),Z3984,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1487,(R u101 Z2316 101),(R Z3206 u122 122)⟩,⟨⟨(R u71 Z749 71),Z4056,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2459 u64 64),Z3443⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R Z4165 u60 60),Z1053,Z1053⟩,(R u101 Z1940 101),(R u114 Z2784 114)⟩,⟨⟨Z410,(R Z3906 u27 27),Z410,Z410⟩,Z1226,(R Z2169 u122 122),(R u121 Z2940 121)⟩,⟨⟨Z629,Z4002,Z629,Z629⟩,Z1539,Z2344,Z3303⟩,⟨⟨(R u12 Z776 12),Z4075,(R u12 Z776 12),(R u12 Z776 12)⟩,(R u114 Z1757 114),Z2485,Z3512⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3789,(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1123 u82 82),Z2027,Z2810⟩,⟨⟨(R u12 Z452 12),Z3925,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u121 Z1279 121),Z2224,(R u92 Z3085 92)⟩,⟨⟨Z680,Z4020,Z680,Z680⟩,(R u63 Z1568 63),Z2367,Z3324⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z4096,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,Z1831,(R (R u114 (R Z2592 u82 82) 114) u122 122),Z3609⟩⟩,⟨⟨⟨Z293,Z3830,Z293,Z293⟩,(R u71 Z1158 71),Z2061,Z2859⟩,⟨⟨(R Z489 u76 76),Z3966,(R Z489 u76 76),(R Z489 u76 76)⟩,(R u92 Z1425 92),Z2260,(R Z3155 u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z4038 u27 27),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1631 u28 28) u64 64),Z2389,Z3395⟩,⟨⟨Z917,Z4116,Z917,Z917⟩,(R u37 Z1875 37),Z2646,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z995 u28 28),Z4143,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1912 37),Z2748⟩,⟨⟨(R u71 Z364 71),Z3884,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1201,(R Z2143 u58 58),(R u57 Z2923 57)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z3988,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1496,Z2325,(R u63 Z3228 63)⟩,⟨⟨(R u12 Z759 12),Z4061,(R u12 Z759 12),(R u12 Z759 12)⟩,Z1723,Z2464,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1060,(R u37 (R u7 Z1971 7) 37),(R u114 Z2791 114)⟩,⟨⟨(R u65 Z422 65),Z3910,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1233,Z2188,(R u121 Z2944 121)⟩,⟨⟨Z641,Z4006,Z641,Z641⟩,Z1543,Z2348,Z3307⟩,⟨⟨Z787,Z4080,Z787,Z787⟩,Z1773,(R u57 Z2499 57),Z3528⟩⟩,⟨⟨⟨Z180,Z3801,Z180,Z180⟩,(R Z1127 u82 82),Z2031,(R u63 Z2817 63)⟩,⟨⟨(R u12 Z456 12),Z3931,(R u12 Z456 12),(R u12 Z456 12)⟩,(R u92 Z1326 92),(R u12 Z2230 12),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z690,Z4024,Z690,Z690⟩,Z1581,Z2371,Z3333⟩,⟨⟨(R u65 Z849 65),Z4100,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1842,Z2613,Z3615⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3835,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),(R u57 Z2074 57),(R Z2880 u64 64)⟩,⟨⟨(R u12 Z497 12),Z3970,(R u12 Z497 12),(R u12 Z497 12)⟩,(R u92 Z1433 92),(R Z2274 u76 76),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z716 7),(R Z4042 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u92 Z1643 92),Z2404,Z3422⟩,⟨⟨(R Z943 u27 27),Z4122,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u101 Z1890 101),Z2666,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3668,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,(R Z4127 u60 60),Z954,Z954⟩,(R u101 Z1898 101),(R u37 Z2710 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3873,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,(R u121 Z2100 121),Z2887⟩,⟨⟨Z538,Z3976,Z538,Z538⟩,(R u92 (R Z1445 u76 76) 92),(R u37 Z2291 37),Z3187⟩,⟨⟨(R u7 Z725 7),(R Z4048 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1656,Z2435,Z3432⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3722,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1032,(R Z4150 u60 60),Z1032,Z1032⟩,(R u101 Z1933 101),Z2768⟩,⟨⟨(R u71 Z369 71),Z3899,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,Z2154,(R u57 Z2928 57)⟩,⟨⟨Z602,Z3994,Z602,Z602⟩,Z1529,Z2335,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u12 Z769 12),Z4067,(R u12 Z769 12),(R u12 Z769 12)⟩,(R u114 Z1750 114),Z2473,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1080,(R u101 (R u71 Z1999 71) 101),(R u114 Z2796 114)⟩,⟨⟨Z440,Z3916,Z440,Z440⟩,(R u57 Z1253 57),Z2217,(R u57 Z3013 57)⟩,⟨⟨Z659,Z4012,Z659,Z659⟩,Z1551,Z2356,(R Z3314 u127 127)⟩,⟨⟨Z800,Z4086,Z800,Z800⟩,Z1813,(R u121 (R u114 Z2523 114) 121),Z3564⟩⟩,⟨⟨⟨Z247,Z3818,Z247,Z247⟩,(R u7 Z1137 7),Z2050,Z2836⟩,⟨⟨Z476,Z3936,Z476,Z476⟩,(R u92 Z1373 92),(R u12 Z2241 12),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z698,Z4030,Z698,Z698⟩,Z1591,Z2376,Z3353⟩,⟨⟨(R u18 Z866 18),Z4107,(R u18 Z866 18),(R u18 Z866 18)⟩,Z1855,Z2620,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,Z4133,Z966,Z966⟩,Z1905,(R u101 Z2734 101)⟩,⟨⟨(R u7 Z340 7),Z3877,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,Z2112,(R Z2908 u116 116)⟩,⟨⟨(R u12 Z547 12),Z3981,(R u12 Z547 12),(R u12 Z547 12)⟩,(R Z1470 u30 30),(R u101 Z2310 101),Z3200⟩,⟨⟨(R u71 Z742 71),Z4053,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2450,Z3437⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3746,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1048 u5 5),Z4160,(R Z1048 u5 5),(R Z1048 u5 5)⟩,(R u101 Z1937 101),(R u114 Z2780 114)⟩,⟨⟨(R u1 Z392 1),Z3903,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1222,(R Z2166 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R Z625 u5 5),Z3999,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1534,Z2341,(R u63 Z3237 63)⟩,⟨⟨Z773,Z4071,Z773,Z773⟩,(R u114 Z1754 114),Z2482,Z3508⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3784,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1105,Z2023,Z2806⟩,⟨⟨Z446,Z3921,Z446,Z446⟩,(R u121 Z1274 121),Z2221,(R u121 Z3039 121)⟩,⟨⟨(R Z675 u30 30),(R Z4017 u27 27),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u63 Z1557 63),Z2362,Z3321⟩,⟨⟨(R Z809 u76 76),Z4093,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1819,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3570⟩⟩,⟨⟨⟨Z285,Z3827,Z285,Z285⟩,(R u7 Z1148 7),Z2057,(R Z2856 u127 127)⟩,⟨⟨Z486,(R Z3963 u27 27),Z486,Z486⟩,(R u92 Z1421 92),Z2254,(R u121 Z3138 121)⟩,⟨⟨Z702,(R Z4035 u27 27),Z702,Z702⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2383,Z3385⟩,⟨⟨(R u18 Z878 18),Z4112,(R u18 Z878 18),(R u18 Z878 18)⟩,(R Z1868 u116 116),(R Z2643 u116 116),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z973 18),Z4138,(R u18 Z973 18),(R u18 Z973 18)⟩,(R u37 Z1909 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1197,(R Z2140 u58 58),(R u57 Z2919 57)⟩,⟨⟨(R u12 Z559 12),Z3985,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1493,(R u101 Z2317 101),(R Z3207 u122 122)⟩,⟨⟨(R u71 Z751 71),Z4057,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2460 u64 64),Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,Z1957,(R u114 Z2786 114)⟩,⟨⟨(R u65 Z415 65),Z3907,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1227,Z2170,(R u121 Z2941 121)⟩,⟨⟨Z631,Z4003,Z631,Z631⟩,Z1540,Z2345,Z3304⟩,⟨⟨(R u12 Z777 12),(R Z4076 u60 60),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u114 Z1758 114),Z2486,Z3515⟩⟩,⟨⟨⟨Z160,Z3791,Z160,Z160⟩,(R Z1124 u82 82),Z2028,(R u63 Z2811 63)⟩,⟨⟨(R u12 Z453 12),Z3926,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u121 Z1280 121),Z2225,(R u92 Z3097 92)⟩,⟨⟨Z683,Z4021,Z683,Z683⟩,(R u63 Z1569 63),Z2368,Z3325⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z4097 u60 60),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,Z1836,(R (R (R u114 (R Z2593 u82 82) 114) u116 116) u122 122),Z3610⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3831,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),Z2064,Z2862⟩,⟨⟨(R Z490 u76 76),Z3967,(R Z490 u76 76),(R Z490 u76 76)⟩,(R u92 Z1427 92),Z2261,Z3158⟩,⟨⟨(R u7 Z710 7),(R Z4039 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u63 Z2392 63),Z3397⟩,⟨⟨Z921,Z4117,Z921,Z921⟩,(R u37 Z1876 37),Z2653,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3716,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1019 u82 82) u116 116),(R Z4144 u60 60),(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u37 Z1913 37),Z2753⟩,⟨⟨(R u71 Z365 71),Z3885,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1202,Z2144,(R u57 Z2924 57)⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z3989,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,Z1497,Z2329,(R u63 Z3229 63)⟩,⟨⟨Z761,(R Z4062 u60 60),Z761,Z761⟩,Z1727,Z2466,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),(R u114 Z2792 114)⟩,⟨⟨(R u65 Z424 65),Z3912,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1235,Z2191,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z644,Z4007,Z644,Z644⟩,Z1544,Z2349,Z3308⟩,⟨⟨Z788,Z4082,Z788,Z788⟩,Z1787,(R u57 Z2503 57),Z3536⟩⟩,⟨⟨⟨Z183,Z3803,Z183,Z183⟩,(R Z1128 u82 82),Z2033,(R u63 Z2821 63)⟩,⟨⟨Z459,Z3932,Z459,Z459⟩,(R (R Z1339 u82 82) u122 122),(R u12 Z2232 12),(R u57 Z3110 57)⟩,⟨⟨Z693,Z4025,Z693,Z693⟩,Z1582,Z2372,Z3335⟩,⟨⟨(R u65 Z851 65),Z4103,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1843,Z2615,Z3616⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),(R u57 Z2076 57),(R Z2881 u64 64)⟩,⟨⟨(R u12 Z500 12),Z3971,(R u12 Z500 12),(R u12 Z500 12)⟩,(R u92 Z1435 92),Z2276,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u7 Z719 7),(R Z4043 u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u92 Z1645 92),Z2409,Z3424⟩,⟨⟨Z945,Z4123,Z945,Z945⟩,(R u101 Z1891 101),(R (R Z2668 u50 50) u60 60),Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,Z4128,Z958,Z958⟩,(R u101 Z1899 101),(R u37 Z2716 37)⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,Z1184,(R u121 Z2102 121),Z2899⟩,⟨⟨(R Z540 u76 76),(R Z3977 u60 60),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u92 (R Z1446 u76 76) 92),Z2299,Z3193⟩,⟨⟨(R u71 Z733 71),Z4050,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1659,Z2437,Z3433⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1034,Z4151,Z1034,Z1034⟩,(R u101 Z1934 101),Z2773⟩,⟨⟨(R u71 Z370 71),Z3900,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1217,Z2158,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z605,Z3995,Z605,Z605⟩,Z1531,Z2336,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u12 Z770 12),Z4068,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1751,Z2475,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3764,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u18 Z1083 18),(R u101 (R u71 Z2000 71) 101),(R u114 Z2797 114)⟩,⟨⟨(R u12 Z441 12),Z3918,(R u12 Z441 12),(R u12 Z441 12)⟩,(R u121 Z1265 121),Z2218,(R u121 Z3027 121)⟩,⟨⟨Z670,Z4013,Z670,Z670⟩,Z1552,Z2358,(R Z3315 u127 127)⟩,⟨⟨Z804,Z4087,Z804,Z804⟩,Z1814,(R u121 Z2525 121),Z3566⟩⟩,⟨⟨⟨Z261,Z3820,Z261,Z261⟩,(R u7 Z1139 7),Z2051,Z2839⟩,⟨⟨Z483,Z3960,Z483,Z483⟩,(R u92 Z1375 92),Z2250,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z699,(R Z4031 u60 60),Z699,Z699⟩,(R Z1604 u127 127),Z2377,Z3373⟩,⟨⟨(R u18 Z869 18),Z4109,(R u18 Z869 18),(R u18 Z869 18)⟩,(R Z1865 u116 116),Z2639,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,Z4135,Z967,Z967⟩,(R u37 Z1906 37),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z341 7),Z3878,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,Z2117,Z2909⟩,⟨⟨(R u12 Z551 12),(R Z3982 u27 27),(R u12 Z551 12),(R u12 Z551 12)⟩,(R Z1471 u30 30),(R u101 Z2311 101),Z3204⟩,⟨⟨(R u71 Z745 71),Z4054,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2456 u64 64),Z3439⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1050,(R Z4162 u60 60),Z1050,Z1050⟩,(R u101 Z1938 101),Z2781⟩,⟨⟨(R u1 Z398 1),Z3904,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1223,(R Z2167 u122 122),(R u121 Z2938 121)⟩,⟨⟨Z626,(R Z4000 u27 27),Z626,Z626⟩,Z1535,Z2342,Z3301⟩,⟨⟨Z774,Z4072,Z774,Z774⟩,(R u114 Z1755 114),Z2483,Z3509⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3786,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1111,Z2024,Z2807⟩,⟨⟨Z450,Z3922,Z450,Z450⟩,(R u121 Z1276 121),Z2222,(R u121 Z3040 121)⟩,⟨⟨(R Z677 u30 30),Z4018,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u63 Z1562 63),Z2365,Z3322⟩,⟨⟨(R Z810 u76 76),Z4094,(R Z810 u76 76),(R Z810 u76 76)⟩,Z1822,(R (R (R u114 (R Z2589 u82 82) 114) u116 116) u122 122),Z3589⟩⟩,⟨⟨⟨Z287,Z3828,Z287,Z287⟩,(R u7 Z1149 7),Z2059,(R Z2857 u127 127)⟩,⟨⟨(R Z487 u76 76),Z3964,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u92 Z1422 92),Z2255,(R u121 Z3149 121)⟩,⟨⟨Z703,(R Z4036 u27 27),Z703,Z703⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u63 Z2385 63),Z3386⟩,⟨⟨(R u18 Z881 18),Z4114,(R u18 Z881 18),(R u18 Z881 18)⟩,(R Z1869 u116 116),(R Z2644 u116 116),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z982 18),Z4140,(R u18 Z982 18),(R u18 Z982 18)⟩,(R u37 Z1910 37),(R u101 Z2745 101)⟩,⟨⟨Z360,Z3882,Z360,Z360⟩,Z1199,(R Z2141 u58 58),(R u57 Z2921 57)⟩,⟨⟨(R u12 Z564 12),Z3986,(R u12 Z564 12),(R u12 Z564 12)⟩,Z1494,(R u101 Z2320 101),(R Z3209 u122 122)⟩,⟨⟨Z754,Z4058,Z754,Z754⟩,(R u101 (R u65 Z1704 65) 101),(R Z2461 u64 64),Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1056,Z1958,Z2788⟩,⟨⟨(R u65 Z418 65),Z3908,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1228,Z2175,(R u121 Z2942 121)⟩,⟨⟨Z632,Z4004,Z632,Z632⟩,Z1541,Z2346,Z3305⟩,⟨⟨Z778,Z4077,Z778,Z778⟩,Z1760,Z2487,Z3519⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3792,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1125 u82 82),Z2029,Z2813⟩,⟨⟨(R u12 Z454 12),Z3929,(R u12 Z454 12),(R u12 Z454 12)⟩,Z1288,(R u12 Z2227 12),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z684,Z4022,Z684,Z684⟩,(R Z1574 u27 27),Z2369,Z3327⟩,⟨⟨(R u1 Z828 1),(R Z4098 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,Z1839,Z2594,Z3613⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3832,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),(R u57 Z2067 57),Z2865⟩,⟨⟨(R Z492 u76 76),Z3968,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u92 Z1429 92),Z2263,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z713 7),(R Z4040 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u92 Z1637 92),(R u63 Z2394 63),Z3410⟩,⟨⟨Z924,Z4118,Z924,Z924⟩,(R u37 (R Z1888 u5 5) 37),Z2654,Z3654⟩⟩⟩,⟨⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨Z1023,Z4145,Z1023,Z1023⟩,(R u37 Z1914 37),Z2755⟩,⟨⟨(R u71 Z366 71),Z3886,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,Z2145,(R u57 Z2925 57)⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z3990,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,Z1498,Z2330,(R u63 Z3230 63)⟩,⟨⟨(R u12 Z764 12),Z4063,(R u12 Z764 12),(R u12 Z764 12)⟩,(R Z1735 u50 50),Z2467,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),Z2793⟩,⟨⟨(R u65 Z427 65),Z3913,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1242 57),Z2193,Z2999⟩,⟨⟨(R Z647 u69 69),Z4008,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1545,Z2351,Z3309⟩,⟨⟨Z794,Z4083,Z794,Z794⟩,Z1788,(R Z2511 u50 50),Z3540⟩⟩,⟨⟨⟨Z186,Z3811,Z186,Z186⟩,Z1129,Z2034,(R u63 Z2824 63)⟩,⟨⟨Z465,(R Z3933 u60 60),Z465,Z465⟩,(R u92 Z1369 92),Z2234,(R u57 Z3111 57)⟩,⟨⟨Z694,Z4026,Z694,Z694⟩,Z1584,Z2373,Z3337⟩,⟨⟨(R u65 Z856 65),Z4104,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1844,Z2616,Z3617⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3861,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),(R u57 Z2080 57),(R Z2883 u64 64)⟩,⟨⟨(R Z519 u27 27),Z3972,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u92 Z1438 92),(R u37 Z2278 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z720 7),(R Z4045 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u92 Z1649 92),Z2412,Z3425⟩,⟨⟨Z947,Z4124,Z947,Z947⟩,(R u101 Z1892 101),Z2700,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
