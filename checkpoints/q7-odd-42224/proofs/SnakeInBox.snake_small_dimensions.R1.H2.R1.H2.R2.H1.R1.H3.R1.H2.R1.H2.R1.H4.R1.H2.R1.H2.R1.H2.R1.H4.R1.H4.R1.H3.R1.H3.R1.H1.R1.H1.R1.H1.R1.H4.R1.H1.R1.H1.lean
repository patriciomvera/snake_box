import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2458078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1105944) (lf 57349) (lf 57349)) (lf 6715398561535624495238) (lf 1630403) (lf 140203907735727)) (node (node (lf 1302673) (lf 100066832859176) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 123709085556881) (lf 7919698008)) (node (node (lf 10330573015638421454868) (lf 12885549120) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 65424633159703) (lf 8265145767599913156766) (lf 3326211)) (node (lf 53330676293649) (lf 139100905971869) (lf 7047274597) (lf 3506497))) (node (node (node (lf 1089541) (lf 15033171975) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 15503909063) (lf 141303419363505)) (node (node (lf 9731940489) (lf 12483657786) (lf 9731940489) (lf 9731940489)) (lf 132503030833321) (lf 14094467220) (lf 16846119099)) (node (node (lf 837756402579759250) (lf 15301640259) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719529) (lf 1153045214564843680) (lf 3277079)) (node (lf 11476983971) (lf 69823216705583) (lf 132506789388457) (lf 3359063))) (node (node (node (lf 13221798021) (lf 12482723864) (lf 13221798021) (lf 13221798021)) (lf 1053944579064422562) (lf 12175328519692063703106) (lf 13651140118577370775602)) (node (node (lf 10403111059) (lf 12080242740) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 6510288983) (lf 115457101795695841518534718)) (node (node (lf 846764701413228684) (lf 15436734566) (lf 846764701413228684) (lf 846764701413228684)) (lf 9224227824150620029082) (lf 59930430971941) (lf 3309863)) (node (lf 125905692565667) (lf 140200551866527) (lf 68726792478821) (lf 3359079))) (node (node (node (lf 11342585993) (lf 100066027552796) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 663631) (lf 974903)) (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 68725987057741) (lf 141304224686305)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 108203214782563847118798886) (lf 3522869)) (node (lf 1368103) (lf 106115691389089) (lf 132507057627309) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 11275395112) (lf 286739) (lf 286739)) (lf 57727649128487) (lf 1459208065340948484) (lf 8855513644349823500462)) (node (node (lf 1433735) (lf 13087604776) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 16174948497) (lf 8389615723)) (node (node (lf 32437539397651) (lf 125357211287616) (lf 32437539397651) (lf 32437539397651)) (lf 11437512780695877238806) (lf 53332690051105) (lf 3490053)) (node (lf 106113677893777) (lf 35738356244535) (lf 7047274537) (lf 3195205))) (node (node (node (lf 4630585349) (lf 15435874311) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 127557309087940) (lf 9445818464107210014896)) (node (node (lf 11879456905) (lf 1695916) (lf 11879456905) (lf 11879456905)) (lf 106114751733905) (lf 52232775720983) (lf 1711436585126035516)) (node (node (lf 51129237069837) (lf 16107044931) (lf 51129237069837) (lf 51129237069837)) (lf 105565532897448) (lf 6913040483) (lf 3490073)) (node (lf 8338730055520019054755) (lf 106115691405487) (lf 7449976939) (lf 3244383))) (node (node (node (lf 319495) (lf 647192) (lf 319495) (lf 319495)) (lf 130304812916909) (lf 1925327) (lf 2023603)) (node (node (lf 29139004465171) (lf 125356405981236) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 6376104027) (lf 9445881521099734106334)) (node (node (lf 2214846487) (lf 16913129596) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 13134568224772871192612) (lf 3457321)) (node (lf 125905692598437) (lf 9371810785588751483038) (lf 13429734148749317144652) (lf 3244399))) (node (node (node (lf 95117487743109) (lf 13087506460) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 1712335) (lf 7986798647)) (node (node (lf 84023517438318590189256710) (lf 139650191573046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916265447589) (lf 1826911) (lf 1157564759124345056)) (node (node (lf 14966841503) (lf 138553766936676) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 131407143526599) (lf 3506487)) (node (lf 56628540137507) (lf 141300197728441) (lf 139104127393965) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 12482723847) (lf 1335429) (lf 1335429)) (lf 101716168335525) (lf 1876165) (lf 62129856946281)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 1794259) (lf 17114833147)) (node (node (lf 87421711769747) (lf 139650862661696) (lf 87421711769747) (lf 87421711769747)) (lf 7010591510958326464662) (lf 12986944728738600452128) (lf 3162383)) (node (lf 864779649745649808) (lf 35738356211759) (lf 7584161833) (lf 3244363))) (node (node (node (lf 78582687194285503361908741) (lf 16912539772) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102816082665643) (lf 127557309087880) (lf 9445818463007429755056)) (node (node (lf 14027202705) (lf 15436447846) (lf 14027202705) (lf 14027202705)) (lf 8855234388183685070992) (lf 103367511432038389123694614) (lf 139105000063164)) (node (node (lf 85837127663781805736230924) (lf 17047249022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 94905178124558541550665754) (lf 15369789603) (lf 3326235)) (node (lf 29139809902597) (lf 106115691372703) (lf 15906726115) (lf 3408225))) (node (node (node (lf 1630343) (lf 15301640216) (lf 1630343) (lf 1630343)) (lf 6936768500368374268044) (lf 5436448837) (lf 1859795)) (node (node (lf 99516339626131) (lf 139650057355316) (lf 99516339626131) (lf 99516339626131)) (lf 12550824099) (lf 6376087579) (lf 9445881518900173848766)) (node (node (lf 4228112407) (lf 125358687682646) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 1062977070778040516) (lf 3178801)) (node (lf 99517413499013) (lf 11806208975238779502624) (lf 139104127639781) (lf 3408241))) (node (node (node (lf 918820095555379332) (lf 123155772080156) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 1712209) (lf 17114783927)) (node (node (lf 118209782145171) (lf 13893058618) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163571364) (lf 140202833862875) (lf 1157563658807279808)) (node (node (lf 35736342749209) (lf 139653412798566) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138605) (lf 9076870068535266394310) (lf 3440955)) (node (lf 100616656707747) (lf 9445602264933595545760) (lf 69826572574827) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 1105999) (lf 1335443) (lf 1335443)) (lf 101716168335497) (lf 13758931077) (lf 13577312605488510992432)) (node (node (lf 5435957257) (lf 138549740404776) (lf 5435957257) (lf 5435957257)) (lf 132503030849705) (lf 14698569875) (lf 17114816747)) (node (node (lf 120409073885339) (lf 14362001475) (lf 120409073885339) (lf 120409073885339)) (lf 9076653869361651826838) (lf 141302345490593) (lf 3293455)) (node (lf 2886000675) (lf 69823350956063) (lf 16175145191) (lf 3178833))) (node (node (node (lf 10000375941) (lf 11274616856) (lf 10000375941) (lf 10000375941)) (lf 129205167038635) (lf 876621) (lf 1007715)) (node (node (lf 1812111379) (lf 100067638165556) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 1108007568553951382) (lf 14093884496544902529086)) (node (node (lf 88521223348365) (lf 15034081376) (lf 88521223348365) (lf 88521223348365)) (lf 138001528610971) (lf 8634112179769926238370) (lf 3178789)) (node (lf 95119098552483) (lf 105015911309487) (lf 15772442795) (lf 3375461))) (node (node (node (lf 9739988966106397196292) (lf 17046683672) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8707709974640019669132) (lf 15906480325) (lf 2023543)) (node (node (lf 10537312389) (lf 12214460470) (lf 10537312389) (lf 10537312389)) (lf 11363464594523139899412) (lf 14967070875) (lf 141304359002305)) (node (node (lf 10805829783) (lf 139652339056726) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 1062977070777794724) (lf 3391797)) (node (lf 6641602578041397330052) (lf 1441187618913386528) (lf 132507057823949) (lf 3359091))) (node (node (node (lf 647185) (lf 138548935098396) (lf 647185) (lf 647185)) (lf 12819226791) (lf 15101206733) (lf 1144050110474928310)) (node (node (lf 48929945346069) (lf 126456320278586) (lf 48929945346069) (lf 48929945346069)) (lf 846777897163456660) (lf 140202833862815) (lf 3227907)) (node (lf 35736342732817) (lf 139101174472877) (lf 9076870068535266164902) (lf 3350935)) (node (lf 127005875314855) (lf 565315) (lf 132507192090855) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 10469212167) (lf 155653) (lf 155653)) (lf 8486285992611741450374) (lf 1728707) (lf 140203773485287)) (node (node (lf 1433745) (lf 102265856147496) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 132505178579089) (lf 852056)) (node (node (lf 10330573015638421454856) (lf 13893107776) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437260579116744491030) (lf 9371954918371161129118) (lf 3416479)) (node (lf 106113677910173) (lf 139100905906333) (lf 57731273498665) (lf 3522881))) (node (node (node (lf 872488965) (lf 15033491552) (lf 872488965) (lf 872488965)) (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 141303419347177)) (node (node (lf 10805715085) (lf 12886310976) (lf 10805715085) (lf 10805715085)) (lf 106114751766673) (lf 14094467220) (lf 2072701)) (node (node (lf 981871590655615122) (lf 15302418532) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 1153045214564843680) (lf 3375385)) (node (lf 12013854883) (lf 69823216705567) (lf 15638241449) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 12885426200) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 103915728511147) (lf 1695949) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 13893009460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 5973401625) (lf 141304358953151)) (node (node (lf 846763051944411276) (lf 16107044943) (lf 846763051944411276) (lf 846763051944411276)) (lf 9224227824150619963546) (lf 13134568226422340206660) (lf 3326247)) (node (lf 125906229436579) (lf 140200551833775) (lf 68727060930661) (lf 3424615))) (node (node (node (lf 756683911430455428) (lf 102265050841116) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 647239) (lf 8523800679)) (node (node (lf 30238650343447) (lf 126456051843126) (lf 30238650343447) (lf 30238650343447)) (lf 1387141674136010772) (lf 68725987057693) (lf 141304224686273)) (node (node (lf 14966579355) (lf 139653010145376) (lf 14966579355) (lf 14966579355)) (lf 139101174472891) (lf 108203214755541699262988326) (lf 3359031)) (node (lf 30239321546787) (lf 141300197744825) (lf 139104127590605) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 1409159) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929636) (lf 1679557) (lf 9372026984762365821102)) (node (node (lf 1433759) (lf 11274936360) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 132506252353681) (lf 8389615707)) (node (node (lf 10404224882845128286226) (lf 126456722931776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437512784544503480342) (lf 53332690018385) (lf 3547567)) (node (lf 123705863938193) (lf 35738356244527) (lf 7584161893) (lf 3227973))) (node (node (node (lf 2483200005) (lf 15436144742) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034107016) (lf 114362498449544) (lf 8892402629997261095088)) (node (node (lf 14026940553) (lf 14362706006) (lf 14026940553) (lf 14026940553)) (lf 132504104607913) (lf 48934106488855) (lf 140754468946156)) (node (node (lf 51129505521685) (lf 16107724912) (lf 51129505521685) (lf 51129505521685)) (lf 105565532881064) (lf 7181475939) (lf 3522841)) (node (lf 1351717) (lf 106115691405471) (lf 7315742763) (lf 3277151))) (node (node (node (lf 1122439) (lf 1695768) (lf 1122439) (lf 1122439)) (lf 103915460010125) (lf 1794243) (lf 2056419)) (node (node (lf 29139004497941) (lf 126455917625396) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 6241869907) (lf 9445881521099734106302)) (node (node (lf 2080595991) (lf 17046683727) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 13134568226422339960868) (lf 3522857)) (node (lf 99517145063557) (lf 9371810785588483047582) (lf 132507057873125) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 10469629980) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 1695943) (lf 7986667575)) (node (node (lf 84023517546408279781031942) (lf 105565599039546) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103916265447573) (lf 105784551419033653416149022) (lf 1157564759124345024)) (node (node (lf 8191210140627843104918) (lf 139653278580836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399599773) (lf 131407143526567) (lf 3522871)) (node (lf 88858040197222780681601030) (lf 106115288670369) (lf 9298240007368016167116) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 12483354682) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 1613957) (lf 62129722695729)) (node (node (lf 3288473613) (lf 125355600674856) (lf 3288473613) (lf 3288473613)) (lf 106114751783085) (lf 1728659) (lf 16980599019)) (node (node (lf 102815008792731) (lf 1695811) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925158) (lf 12986944728738332016672) (lf 3211535)) (node (lf 1008894837821505680) (lf 35738356211743) (lf 132506789404901) (lf 3260747))) (node (node (node (lf 10000343173) (lf 17046683655) (lf 10000343173) (lf 10000343173)) (lf 129204361732267) (lf 127557309071496) (lf 1007735)) (node (node (lf 7674638256168252833928) (lf 16107536496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320592) (lf 122609976533143) (lf 140754468831420)) (node (node (lf 88521223397517) (lf 14362001487) (lf 88521223397517) (lf 88521223397517)) (lf 94905178115550791936065562) (lf 15772475619) (lf 3391773)) (node (lf 55528894308389) (lf 140200686117047) (lf 15906726059) (lf 3490145))) (node (node (node (lf 1122313) (lf 15435874328) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 7315628109) (lf 1859763)) (node (node (lf 10537312403) (lf 102266795671606) (lf 10537312403) (lf 10537312403)) (lf 12550824083) (lf 8255135771) (lf 9408965512754617893054)) (node (node (lf 6375596055) (lf 126458199326806) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 1062977070778040484) (lf 3211569)) (node (lf 125906229502117) (lf 1441187619047702576) (lf 130307900350637) (lf 3457393))) (node (node (node (lf 918828891648401540) (lf 125354795368476) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 12396716473473078771788) (lf 16577781975)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571348) (lf 123710025195679) (lf 3162371)) (node (node (lf 53330676293663) (lf 138554572243056) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 9076870068535266394278) (lf 3522875)) (node (lf 127004935774371) (lf 9445602264933595480224) (lf 69826572574823) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 1695879) (lf 1597587) (lf 1597587)) (lf 101716168319113) (lf 15369543813) (lf 13577312605488242360368)) (node (node (lf 3288604689) (lf 139649252048936) (lf 3288604689) (lf 3288604689)) (lf 132504104607919) (lf 14161584277) (lf 17114816731)) (node (node (lf 102815008776339) (lf 14362894422) (lf 102815008776339) (lf 102815008776339)) (lf 9076653868811560468630) (lf 140752589668560) (lf 3490065)) (node (lf 11208532131) (lf 34638576148527) (lf 132506789404841) (lf 3211601))) (node (node (node (lf 13221601413) (lf 1409048) (lf 13221601413) (lf 13221601413)) (lf 102816082649251) (lf 745551) (lf 1007667)) (node (node (lf 1812127763) (lf 102266661453876) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 1108003719927611542) (lf 14093884496544902398014)) (node (node (lf 103914654638229) (lf 15301640271) (lf 103914654638229) (lf 103914654638229)) (lf 102816351084699) (lf 1876069) (lf 3211559)) (node (lf 99517145063587) (lf 105015911309471) (lf 9224444023324234498218) (lf 3391845))) (node (node (node (lf 92918464454789) (lf 92369446043676) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 15906480269) (lf 1040503)) (node (node (lf 12147990677) (lf 13893025846) (lf 12147990677) (lf 12147990677)) (lf 1387141674136125476) (lf 1126021967331868826) (lf 141304358904033)) (node (node (lf 12819112095) (lf 125359358771296) (lf 12819112095) (lf 12819112095)) (lf 68723839311901) (lf 1892455) (lf 3424565)) (node (lf 8412490009117514285188) (lf 106115691421881) (lf 132507057823917) (lf 3424627))) (node (node (node (lf 647199) (lf 139648446742556) (lf 647199) (lf 647199)) (lf 16040452263) (lf 16174948557) (lf 7919698008)) (node (node (lf 48930482233367) (lf 131953878499386) (lf 48930482233367) (lf 48930482233367)) (lf 1499191) (lf 140202699612375) (lf 3252619)) (node (lf 53330676293661) (lf 139101174472861) (lf 9076870067985174806694) (lf 3375425)) (node (lf 100617059360931) (lf 680003) (lf 140203907735787) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 10470088732) (lf 286725) (lf 286725)) (lf 8486322024707295297670) (lf 1859779) (lf 140203773485231)) (node (node (lf 1695889) (lf 105564391079976) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 16175079633) (lf 2056315)) (node (node (lf 10330573015638421438472) (lf 117660629778496) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437512784544503578662) (lf 9371950412022486253726) (lf 3449251)) (node (lf 123705863954589) (lf 9298023808194401632412) (lf 7584161895) (lf 3547567))) (node (node (node (lf 1409359877) (lf 15301640199) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 14027382981) (lf 141303419314353)) (node (node (lf 14026940557) (lf 1597612) (lf 14026940557) (lf 14026940557)) (lf 132504104607917) (lf 1605780) (lf 1711436586065690684)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 105565532897460) (lf 140752589553824) (lf 3408153)) (node (lf 15235080355) (lf 96114251522628260181950494) (lf 16175145129) (lf 3277149))) (node (node (node (lf 73735) (lf 548888) (lf 73735) (lf 73735)) (lf 130303739125925) (lf 1794253) (lf 2023651)) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 6510288921) (lf 140204578824415)) (node (node (lf 846764701413179532) (lf 16107823216) (lf 846764701413179532) (lf 846764701413179532)) (lf 9224218816401005428890) (lf 13134568226422340206628) (lf 3375401)) (node (lf 99517413531813) (lf 140200551833759) (lf 68727060930637) (lf 3309933))) (node (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (lf 3154468903) (lf 778319) (lf 8523800631)) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (lf 101716973740181) (lf 68725718491165) (lf 141304224555201)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 131407277777123) (lf 3408183)) (node (lf 30239724216359) (lf 141300197744801) (lf 139104127590573) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 12080701492) (lf 1106053) (lf 1106053)) (lf 89464347790445215167578120) (lf 15369609413) (lf 9372022478413690945710)) (node (node (lf 1695919) (lf 13892911144) (lf 1695919) (lf 1695919)) (lf 11216124826914795094032) (lf 12470404365078690807826) (lf 8389615675)) (node (node (lf 10404368998033204142098) (lf 131954281152576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091751) (lf 53332555800609) (lf 3383707)) (node (lf 123708011454621) (lf 35738356244511) (lf 62129454227497) (lf 3260743))) (node (node (node (lf 4630683653) (lf 16107044871) (lf 4630683653) (lf 4630683653)) (lf 1400875) (lf 1044949476048404616) (lf 9445818464107209818288)) (node (node (lf 11879587985) (lf 15033794656) (lf 11879587985) (lf 11879587985)) (lf 132503030800529) (lf 47834326425623) (lf 1153060609606910140)) (node (node (lf 85835946946058649289785356) (lf 16913031292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1531963) (lf 15504023779) (lf 3195163)) (node (lf 29139809902627) (lf 140200686117051) (lf 7449960491) (lf 3293535))) (node (node (node (lf 1237127) (lf 14362001432) (lf 1237127) (lf 1237127)) (lf 130304812884133) (lf 1925339) (lf 2056403)) (node (node (lf 29138736029701) (lf 131953475846196) (lf 29138736029701) (lf 29138736029701)) (lf 12282388643) (lf 6241869851) (lf 9445881521099733975230)) (node (node (lf 4228112411) (lf 17047347326) (lf 4228112411) (lf 4228112411)) (lf 35738222026781) (lf 125909316706469) (lf 3309867)) (node (lf 125906229469349) (lf 1581121) (lf 139104396091627) (lf 3342703))) (node (node (node (lf 95118293049477) (lf 13892812828) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 1827023) (lf 17114783975)) (node (node (lf 100615985488019) (lf 13087752250) (lf 100615985488019) (lf 100615985488019)) (lf 101716973625493) (lf 105785658223678075989245982) (lf 1157564759124213952)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 135805726941383) (lf 3359035)) (node (lf 88859811084653856798556166) (lf 7121298999747529801888) (lf 8855504637150434525356) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 1597575) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 15369543813) (lf 62129454063665)) (node (node (lf 2214731785) (lf 126455112319016) (lf 2214731785) (lf 2214731785)) (lf 132503030849709) (lf 14698602707) (lf 16980599003)) (node (node (lf 120407194837147) (lf 1597519) (lf 120407194837147) (lf 120407194837147)) (lf 9076653869361651925142) (lf 12986944727638820388896) (lf 3244303)) (node (lf 1008911880453079184) (lf 69823350956087) (lf 15638257893) (lf 3293515))) (node (node (node (lf 11074084997) (lf 17046757502) (lf 11074084997) (lf 11074084997)) (lf 102815948431523) (lf 647245) (lf 974947)) (node (node (lf 1204243) (lf 16912842876) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 1108007568553951430) (lf 2089087)) (node (node (lf 103914654638235) (lf 14362992726) (lf 103914654638235) (lf 103914654638235)) (lf 105016045559979) (lf 15504007331) (lf 3440925)) (node (lf 55528894275589) (lf 140200686117039) (lf 16846282987) (lf 3514795))) (node (node (node (lf 13745036271621) (lf 16107044888) (lf 13745036271621) (lf 13745036271621)) (lf 8707655931444491223180) (lf 14027432133) (lf 1728691)) (node (node (lf 12147925139) (lf 105565330604086) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 14967070931) (lf 141304359002353)) (node (node (lf 6375858207) (lf 131955757547606) (lf 6375858207) (lf 6375858207)) (lf 68723570860061) (lf 1044961022799544484) (lf 3326257)) (node (lf 125905692565637) (lf 1441187619047702560) (lf 139104127639725) (lf 3482023))) (node (node (node (lf 253969) (lf 126454307012636) (lf 253969) (lf 253969)) (lf 12819226795) (lf 12396644407632502292496) (lf 16577781943)) (node (node (lf 819742003734659206) (lf 123157785346106) (lf 819742003734659206) (lf 819742003734659206)) (lf 828761849185206420) (lf 140202833862871) (lf 3195139)) (node (node (lf 35736342732825) (lf 139654083887216) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472885) (lf 8781695141208057757862) (lf 3277119)) (node (lf 100617059377319) (lf 9445602264933327044768) (lf 69826572574767) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 14362001415) (lf 1597603) (lf 1597603)) (lf 128105521160357) (lf 1630279) (lf 13577312604388730732592)) (node (node (lf 5436219409) (lf 12081004596) (lf 5436219409) (lf 5436219409)) (lf 106114751766697) (lf 1720516) (lf 17114816699)) (node (node (lf 120409073901723) (lf 15033172035) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719541) (lf 123709957996704) (lf 3211543)) (node (lf 12013838499) (lf 34638576148511) (lf 15638257833) (lf 3244369))) (node (node (node (lf 11074183301) (lf 12080021528) (lf 11074183301) (lf 11074183301)) (lf 129205167022243) (lf 876623) (lf 811059)) (node (node (lf 10134659219) (lf 105565196386356) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 1108007568553853078) (lf 14093884496544365527102)) (node (node (lf 720662262378037388) (lf 15302516836) (lf 720662262378037388) (lf 720662262378037388)) (lf 7010609527555859234970) (lf 59930430972003) (lf 3227943)) (node (lf 125905424130211) (lf 140200551866551) (lf 1941613) (lf 3424613))) (node (node (node (lf 9731907717) (lf 11544002588) (lf 9731907717) (lf 9731907717)) (lf 3288719403) (lf 1062963875027648652) (lf 974951)) (node (node (lf 12147925125) (lf 117659958689846) (lf 12147925125) (lf 12147925125)) (lf 1387141674136125460) (lf 68725987057755) (lf 141304358904001)) (node (node (lf 14966595743) (lf 126458870415456) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 61029942616103) (lf 3473717)) (node (lf 8412526037914533249156) (lf 141300197744829) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 647215) (lf 11544100904) (lf 647215) (lf 647215)) (lf 16040583343) (lf 14027432081) (lf 966760)) (node (node (lf 48930482233365) (lf 138550948364346) (lf 48930482233365) (lf 48930482233365)) (lf 30239992635415) (lf 140202699612319) (lf 3285391)) (node (lf 35736342700049) (lf 103915996946589) (lf 1908841) (lf 3408193)) (node (lf 127005875298467) (lf 811075) (lf 140203907735783) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 11274616839) (lf 548869) (lf 548869)) (lf 1384489) (lf 1613893) (lf 140203773452463)) (node (node (lf 1302663) (lf 11274838056) (lf 1302663) (lf 1302663)) (lf 35737416572945) (lf 15101206673) (lf 8523849851)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (lf 11437512784544503578646) (lf 1843297) (lf 3482023)) (node (lf 123708011454623) (lf 1564735) (lf 62129454243881) (lf 3178821))) (node (node (node (lf 2483101701) (lf 15301927012) (lf 2483101701) (lf 2483101701)) (lf 8560118005452542083208) (lf 13356277897) (lf 9445818464107210014928)) (node (node (lf 10805715081) (lf 1409103) (lf 10805715081) (lf 10805715081)) (lf 132503030833297) (lf 1761367) (lf 1711436586065559612)) (node (node (lf 51129505521691) (lf 15436636262) (lf 51129505521691) (lf 51129505521691)) (lf 101717040857256) (lf 1859683) (lf 3424537)) (node (lf 15235113123) (lf 106115691405495) (lf 1925227) (lf 3211615))) (node (node (node (lf 188423) (lf 1597464) (lf 188423) (lf 188423)) (lf 130304007577765) (lf 1794255) (lf 2023635)) (node (node (lf 29138736029715) (lf 123157382692916) (lf 29138736029715) (lf 29138736029715)) (lf 12148170915) (lf 1794139) (lf 140203773386943)) (node (node (lf 2214846491) (lf 16912449615) (lf 2214846491) (lf 2214846491)) (lf 9224227823600260169882) (lf 13134550210374361710628) (lf 3408169)) (node (lf 95119098552453) (lf 7084410014100092207262) (lf 68726792429645) (lf 3211631))) (node (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (lf 7449468971) (lf 909391) (lf 7986798679)) (node (node (lf 84022336846697872777953286) (lf 138550679928886) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996995733) (lf 12839366271999406604316) (lf 141303419248833)) (node (node (lf 14966579351) (lf 131956697071716) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 128108608643239) (lf 3424567)) (node (lf 56628540153895) (lf 106115557171361) (lf 130307497500845) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (lf 10920940892388331913224) (lf 13758931077) (lf 1974385)) (node (node (lf 927837191354318982) (lf 117659019165736) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124835161333678096) (lf 1761491) (lf 8523833403)) (node (node (lf 10404369013426501148690) (lf 138551351017536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015642742935) (lf 12986944728738600517664) (lf 3211529)) (node (lf 123708011454609) (lf 69823350956091) (lf 7047258153) (lf 3195211))) (node (node (node (lf 4630814725) (lf 16107233392) (lf 4630814725) (lf 4630814725)) (lf 1342130966160039970) (lf 127556637982856) (lf 9445818464106941382832)) (node (node (lf 14027071633) (lf 15302230116) (lf 14027071633) (lf 14027071633)) (lf 132504104607889) (lf 103367511405016791359471638) (lf 140754468946108)) (node (node (lf 85837127663781805736280076) (lf 17046683715) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 94905178124558541550665770) (lf 15772459235) (lf 3244315)) (node (lf 55528894275619) (lf 106115691372719) (lf 16040960235) (lf 3318163))) (node (node (node (lf 1368199) (lf 15033171992) (lf 1368199) (lf 1368199)) (lf 130303739076749) (lf 1053962173398220994) (lf 2056371)) (node (node (lf 29139004465157) (lf 138550545711156) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 6376087635) (lf 9445881521099197104318)) (node (node (lf 6375596059) (lf 123159664394326) (lf 6375596059) (lf 6375596059)) (lf 68723839311931) (lf 130307497435301) (lf 3326251)) (node (lf 125905424130181) (lf 35738356260913) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 1958095) (lf 17114783959)) (node (node (lf 118208171532435) (lf 12482895930) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 123710025195735) (lf 1157564758318907584)) (node (node (lf 35736342749213) (lf 138553901154406) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021021) (lf 131407143297191) (lf 3391803)) (node (lf 96218610196643) (lf 9445602264933595545776) (lf 1957999) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 1695751) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 15369609413) (lf 13577312605488510992464)) (node (node (lf 3288473609) (lf 131952670539816) (lf 3288473609) (lf 3288473609)) (lf 106114751783081) (lf 14430134419) (lf 16980598971)) (node (node (lf 102814874558611) (lf 1695939) (lf 102814874558611) (lf 102814874558611)) (lf 9076626847213796245654) (lf 123710025113761) (lf 3260687)) (node (lf 2617548835) (lf 69823350956079) (lf 128108608659625) (lf 3342667))) (node (node (node (lf 13221568645) (lf 10469212184) (lf 13221568645) (lf 13221568645)) (lf 129204227498147) (lf 745549) (lf 974899)) (node (node (lf 1543675923) (lf 17047060606) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 999917328870719638) (lf 14093884496544902529118)) (node (node (lf 86322065875085) (lf 15033172047) (lf 86322065875085) (lf 86322065875085)) (lf 105015911211163) (lf 15772442787) (lf 3522845)) (node (lf 10773348921001831055364) (lf 140200686117023) (lf 16040943787) (lf 3539297))) (node (node (node (lf 22541129293829) (lf 16912449560) (lf 22541129293829) (lf 22541129293829)) (lf 8707709976289488486540) (lf 15906513101) (lf 1126035161941164210)) (node (node (lf 99516339626117) (lf 13087719478) (lf 99516339626117) (lf 99516339626117)) (lf 29140480991253) (lf 16846151899) (lf 141304359002337)) (node (node (lf 10805829787) (lf 138552827412566) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 1062975421309026468) (lf 3375413)) (node (lf 125906229436549) (lf 1441187619047604256) (lf 139104396091621) (lf 3506545))) (node (node (node (lf 385041) (lf 131951865233436) (lf 385041) (lf 385041)) (lf 16040452267) (lf 12396716465226540220432) (lf 16577650871)) (node (node (lf 963857191810515078) (lf 125356808634426) (lf 963857191810515078) (lf 963857191810515078)) (lf 846776247694688404) (lf 123710025162911) (lf 3219847)) (node (node (lf 53328528777241) (lf 139654889193596) (lf 53328528777241) (lf 53328528777241)) (lf 106115557073053) (lf 9076843046387410583718) (lf 3326271)) (node (lf 127005338443943) (lf 9445602263833815416992) (lf 110620845065368920025317422) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 14362402902) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 12027664488512300269574) (lf 132507192074417)) (node (node (lf 82209907429036952849055752) (lf 12215222326) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318390276241) (lf 1720468) (lf 16846250171)) (node (node (lf 120409073868947) (lf 15033983072) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 140752589668512) (lf 3227927)) (node (lf 15235063971) (lf 69823216705591) (lf 16175145189) (lf 3342675))) (node (node (node (lf 13221666949) (lf 12214255640) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430763) (lf 876635) (lf 679987)) (node (node (lf 10403094675) (lf 13087703092) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 9076798001593970114710) (lf 14093884494345342271550)) (node (node (lf 846764701413228692) (lf 15435874383) (lf 846764701413228692) (lf 846764701413228692)) (lf 9224227824150620029098) (lf 57731139264549) (lf 3260711)) (node (lf 99517413499043) (lf 140200551866543) (lf 68727060930667) (lf 3457381))) (node (node (node (lf 11342520453) (lf 98966515908636) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 1695823) (lf 974935)) (node (node (lf 810733704834072708) (lf 123157516910646) (lf 810733704834072708) (lf 810733704834072708)) (lf 1387137825643986964) (lf 68725718605853) (lf 141304358772929)) (node (node (lf 10671579287) (lf 131956428636256) (lf 10671579287) (lf 10671579287)) (lf 106115557187765) (lf 108203214782563847118798918) (lf 3506485)) (node (lf 8412526040113556504708) (lf 106115691389105) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 98967321215016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 132506252353741) (lf 966744)) (node (node (lf 10330320810210796666888) (lf 139650460008506) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638307581975) (lf 140202699579551) (lf 3293443)) (node (lf 53330676293657) (lf 139100905971885) (lf 62129454243941) (lf 3440961)) (node (lf 127005875364007) (lf 1614019) (lf 132507192058031) (lf 196615))))))
set_option maxRecDepth 524288 in
private def p2458078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c3c64a878e061df41ec4a858b1619ea53eca7505e929ee34e834694c3108433984ba938b176c242862b086610c413d856f081a2714038825493bb162c32f867a8f7b197c33e43198cc2264a17ec68d0d4d05ae00280e100aa009c01280290042211c400884314f605ac2be85a50b3a168c42a885310a219742948a670f721efc38687070f821d742b08a690be620fc42c8321076619c418c831503e2276a0b5c055108629f414e8021004600a40128027012202540708107000a29ec42588010f7a0c8441f8661057229a43ab875b0eba1c3438287070ec61cd43df8305070e0bf40e4821110a2299c4298a3510aa2774047816b14c129fe34886ae93bb29fc2ff8629048a09fa17ec05510861ef4190883f0cc200140108053004600a4012802701220254070810714f60ae453487570e1a1d8c18283870eba1c1c3df875b0e0a1cd453e829d1096200411289dd10a2299c42981f7011e05ac5308a3882d70e1c1bc836107ce215c420816b05fa0e7c42784f910b1298653f83f3030e213c17e82ff10ad27760298055108629f414e82250f7a0c8441f8661100210442ac85550bb614c42968855040a07dc50b88528f7b01544218a7d053a00840298023005200940138091012a0384083800514f6212c4008847045208ac0cd81c910a2293c0478a61107e07e41d887bd06920d4442089dd15070c54540c6430681298633082b914d21d5c3ad870d0e0a1d8c39a8305070e298453f8a3894c30fbc1fa8379030e298253fc6e70dc6298642782fd10ad1ef602a8801012a01d401380250052008c001800110a6081453382fb0f7a1efc07387050e0e1c7439a875d0dee04c4170872d099a0aec0874a4f949e07dc41f8a6110a529f602a883a94f7210c4008847107a0c8c4f2883b038a29e61b882f094e70c8c5394a778faa1fb253ac98305de2842539c83b053a071411541ef83720a440f7822494e307c4166831694df198450b4a6d8d2e0d02535c6610cf929a615c82de94cf14a42c0854694cb0ecc33886ca94c7160433d4a618572297e294858114bb0b7c4d1854694b7198452cc2b90609295e128825308b601c21d5c3ab011d29460fa8a51075e2956324831894a709bc0ad808e94a30ebc1884a4f852e07d41144a4d88d211ac21847378e161cda525c65d142d292614b808e948f1f44522c7e90f75290e0dd82f094830eb41a04a3f858e0bc2002c05700aa001441c4a3d8bbe1ab2515c491093d287e51889ef88221552180c4850dce149217fc5df0d650bf61ae84e3026107ae2ed82a500ef12143738630800b01d403b805500ae07ac17e830105fe078404b8095004e00940298021000a287c41d883d13de1fcc2d28a388fe7071411282a114711cfe1ad86a88d8319bc25c400580a600a4012802700aa015c0f0807500ee07ac18082fd145620ec421829d1446214416f87570eba1c3438387f30f7e28dc51c80551096211c03a807700ae07ac18082ff004e00a40298005109e1214373862f086618c42f7840b0b7a16bc22785490c72146c27484f10d822162002c07500ee015402b81eb0602001400180010cfa16040f6873f0dfa1c840748a3b898219fa51cca3510a928de2be859d0a8e14a44294a358b1619f2519c4210aed28c62be867c945f043c516c71d0fc61cb2515c83b108620f4514c29d038a0c8c1104a27944e0a74150890c944f228c15588b2944b17943564a238392168c1124a1f86ae287c16c8a21931e1df250fc35707a1287627984da93df20e441d8851108e200441e84110b4607242ac8555044a0924329853113de0bda50dc1c5115d28662428430942f161433e4a158ca21272509c4850a49284624980c2941f1f7c3de48ed91da204c00f4a0d8dae241a505c2ab0c5d07ae00280030002039c0f587210f961cfa504c7f30d71281e2988554940b058c0914a03873e1aea500c1010ec61fd4391471380fe110438987e30f1d27fe189831702ca03da4fec9af060d27ee34886ac93f326ec1ec49f78f021ece3da87b28a1f143c3f387e90f6127d624784ba93e726e43e849f18592035417949ef81aa007a4e9c9d30fe51f0e3ef87c28ed71c2c3b549ed8fea1fca4f5c2f105e603544c149e98f861f7c3fc49e78d2e195a4f2c2c9058e007a4f1c15f018203d24f0c17507b1277e27486b693bb06744edc2cf003d276624784b893af1fe43b3c7df0ecd275616181f9062615dc2bc853304fa182a4e9c7f50ef5274616e87618e161d824e7c7590fd21c924e6c5bd0d49272e3fa87e49393123c25a47d98fb219024e3c0db05ed046e08d801e938b068410249c3830e063c04749c193321faa4dfc2bb05b926f61ea89bb8efa26e63f487e6936f122c29049b58cba19f24d9c32307dd26c63fa87c0935f1dec4d6c7f50ec5003e007801903b526ae3ef877e9353002c03f86f50fc61c4a4d3c00b0df31bec37c49a58a8a268e3ae89a18faa1efa4cfc2b905b91e0e3858782933b020404183c69337002c22086f90fba1e424ccc7050eb5265e34686a4932b122c156862e9327160433e49918cb219f24c7c7e90eb1263603f828d0e221f843a8498b8afa1a024c4c1c505e1261e34c869b089d26160c58185011d260e0dd81cb003d26062cd81f9045125fe26084c5109925f6208849c92f725e44b2858512cd25e62c5858112d9) (q (ReplayFast.packedGroup 6 0x1a5c19f8341046208d408542e180aa00840118029004a009c048809500e620f4421884b1002211c0008003106e1cd42d18851146e1efc383875d05c20adc15d823b10811cd602a802100e6210c40088470e6a276c4fd473580aa01cc4218735064227ee41f86611076262653a87630f772a6c42a476383922ac239ac055107a009c012802100a6008c0148091012a038403988430002000c1ebc837107604464258801108e0a741158aab0452072400f88510926034c52780c30222023a11dc3ab0d2e0cfc1a081170226007c11d808e826f1b644fd411b884212fa085c11b011d01ce02a884b1002211c0008097012a024401380250046014c01083d7107a2794085834900e6215c1ad834f106e20ec42081c50e6a045c00f8235026e0bda39ac1c513ca0bdc17880d1003e08d43b1407380aa01cc2be859d136a214a399c989107501ce02a802100a6008c01280270122025404b800100520f5c41e810b069201cc4238801069227944f5831f109620dc1a6883b108207143dd86970e6a0bda039c83b108e20044f28073038a0bdc068801f0e6621442f287f38a62154a399c1c5063e20fc33087f3146a08540d088550bbe094a37bc57d0b4a168c42a88510b8628dc523861c821701540108053004600940138091012a025c00086f7025a20dc1eb883d02161cca544c78f08811cce02a80250046000404a86f7025a20dc0108801108e014c0138091012e0f5c41e89e501b60bdc0e2883a8e07073417b4073870201ca37bc7330e061df404a809707b10f5e4258801108e1bdc41b8a8906920d641a58857108220ec54f869707ae044c0f7808f0afa08c4535883f0eb30ee419f43d7908e200454f884b068a0d041eb82310efa023c38183bb0eb229a441f41ef8226045c04781ef003d2af60e682f4957719c418a4ab9955e21821e0c3bf0782023a55bc22f06652ad627a866f0d99276e16689da8ec70d14325869f0d4206a4227821500de094209bc113026e1d8c0474ab18bca2a762a9864b0d6129f611a8344940f123c24f49838d2e1a744bb47b18c6e19fa3b1c29104a1001615d835100090eae1d483aa8e6b2a7c05f801f037208d419f8a5702c21bea396ca9910dd1c861a0834502b62a7237dc291011d1bde1ab8003825a000c17142d9877a0c52002c12d05b2000e4cc87348003015c02a883900aa008404a80e1020e0004002883700060c7c41f86610646210c400884713ca025c06d8a111306007c17b834907020d9c1ec885710821dec346838905821c343b1876d060a0cbc0f0822d03520fa6328849e8007015401080e1020e000400288371002211c4f2800282170df441d407385e60bc40688982800727ac06d8a7c8003015441e87211086000c190883f0df61d6438187b1000a20dc0838099012a024403a8021000229ac427818d021604fc09e837707d201cc269c4790a49042e0c6857d1002211c0698301003e21542c58851082206f450340e98d261a5422740e786f61aba001c055107a1bec3ac87030f62001404c809500ea0004085884e8003000c00084d3021a1cb437b871d01ce03a4550c6611475134e26884cd0a21042e02a883d0df61d6c38287eb0e42210c0028837020e024403a80530042000c0008aa110ae2ac4073871d0dee1cb4086810b09a613341a986a69563041c5358ab115670ddc41d4ab18afa06344008847027e05040698301003e2154555858b053a2144039841108f210ca550c18d06f61b9435983f70282116c14e80728e4301540838097012a009c01280210e421d64381877d07af20044238a8907ae0d241ac834b070e215c420869715411bee002805500ea009c0128003000229a416f80e705761c7c08586fb0e5d2abe330867e955b0ed41db808e955708a40cd822a95530d6442b4721800a015403a8027004a000c00082e305be0d2c15c872102152a9e11a8252954b0d6445a4aa3854207241154aa186822a7e16982d1003d2a7613a808e800b015c002805510712a2e535888094eb1b8c2ef83790d6529b62968550938b0dfc3f3c1bf05ed107e2f285528493197432f88950842223a0b5c1bf1519001e3f48732800b001402a807900ea009c0148007000600040b5857d0b3a168c429841f10a105ae02a816b020e025c04a8091004e0094014802300a60084545883d04920c7c41d87bb9002211c4f2883f0cc229d442a8125038a0a8411287bb06920bdc52b80d50342007a3ddc83f0cc2200442389e5079a0494536877d0e061ccc3dd87e7026219fc4e2884f12fe138c2478857093a0dfc2ef840b00e2096a4e2c801090a27142188a9310a21b6c3708a6710b2215c42986870ade1a9454ac5bd0c5529d641d81c514ea19f2536c3d907ae0d241a6835b070e2104536885694eb162c2c2885110a61044296855484930154545883d0042200442389e502d6041c070809100a627ac53a822704560bd413680d5003e07cc0d288530cba2a5412442b38bae154a124c3cd10aa0acc1248553153728d44284a998cbe19fa54bc2a10bbe18c254aca9110752a4e28d852502ba0642548c1c5054208aa547c4590d552a361bf82f0951705ac1ab8097012a009c0128a8985c62a1e54387588f831a44355478d8bfa1b2a390ca2d01cd12ae33b84b8883f197429485470f721c343e085630cf612ac074841f0e42) (ReplayFast.packedGroup 6 0x197c33088dc96af17843164b5586c20eb41f94b538b3217f43174b518b121a025a7c1f50625048634381209587196c56149df8bde277a5a6c3b1075e023a5a5c64d0d912d2633088e2968f2ab427c86ce94930aa452446d187860f1404746cf8da2190c3674b458b16151431a867a96772cec4294b4383ee181c2b94b418b2219f259fc52d0ae12cf62cf8550967707e43344b3981c212e259bc52d16412cd615583f48eb71ec433f82dd0c6604863ad81210d4d2cce0708b3189d212e2597c1b9046a0942596c23503512cae08b813e96530ab4593c06104512c9634386ba96471f84379800a8f171f743c54b218cda17f42b84b1f8bba1aaa528c32114a12c7615c80cb16152c6e14e83ee96331a3458bc4e30d4d2c5619182f896270d644884b1181962c023cbc79708812c3e262867e961b130c33f4b0b85ba273c07f4b0995c62c1e4d783d4960b16bc3174b03858a0d9417b4b01820a273c16e4aff85760d2c16e4afd85720c2257dc64709392be6065835105b92bde1b888b695eb0d9445b42fd86a60bf2579c65505ed2bc61a7899695df0f541c488fe95db190c1894aeb8f7e15121e8c38905820f444d78ae295670d3c55949bf86a626fa574c17510f52b9e35289f30c392b960f889fe95c70394335830694ef0a8c149808e8f7f29dc3df472b8b861a92393c7df0e4d1c2e385872a95c31df41ea4adf939e041256ec4c50d05157e294855e95b70e1c1fa4ad981b60bca56bc58b0d052b56326852508aa12723a4c06f04b11c1e383874895a7163c3404ad183f20c4a567c1cd06460bc2566c1c5116d2b2e078831695930d345624ac78cc223a23c8c79108812b160ba83d4958719744b84ac18b2e154a55fc5a50c6103a63488931129a09cc07447a583e20c4a3c9c4170aad1bf63d284410dfa1e4a399c06f04b50e6e0f2839b060909ce3268732834309cc0d082408e531ed439449ab93561c9a55cc36d04720962334c52d0ce610842ca857683cf19a40f3830495671a341c486a513760f4a558c5450c721a923d0c7f50f412a7e16583a706811dd603f83a50e2e1f2c3ba4a9b82ba29ce056808e949f124425149e586ea1aba439c52d082216542aa4759839e1cb620d85548a8f17f4336862f0e1a0edc27c86d087af151c1eb89e510e61d6443b858510ea108439647598a8e0f5c4f2875890e7151c1eb89e514e6151c1eb89e510e61d663ac867e90e7151c2be88770b161644439885b0a5a293c2bb81f9157129ce43a8a698cba19fa527c6590cfd27ae32d867e93cb21c42be886d10d227ac527886f084219cc4f28877090a10a4533840b089e17e4299857094cf13bc52fc495096927962c589e4949f130c41b4a37872a0f4a4e5c9cb0ed927ae438857d10da21a440288750b0a160443b8873090a27ac21189fb882210a24f5c58113cb261c43949db935a1f924e6c299011d261e247897c8f1b172c3b1c52f0aa10f5e1eb876310ed0f5e2a3857d0b1616442c2887310b621d429683d70cfe196432f866110de218421081f90aed1d8e2a3875907ae19fa3acc57d0cb2196c32e865f0cc221ec43a886f10c217f421085710af214b40fc88730b1e216a37bc5fd03f215ca2a3c6f70a8e21c239ac6910f191bde37b867c8e67102c24e470d855e0a6c04747058912023a37bc6bd10f6196432e865f10ea21bc35fc4f50842272235ec65b0cf909c60568271011d151e34183d7898a20da1ddc5290a890b863f186f484770d0426c86d283df1a1c35241218fbe1faa085c161024102562108a610ca215da039c6bf0c661af202bc68f065d01562a389a305b5009e30082990c5d0096332839f060d000602b8055000220e2011c63b0d4d0016001808f02260eec1a0400384621d62000c099012e0154013802900a601cc421810b10ae1bdc539800300aa01cc421883d00022acc41b4001800601540118025004e025403988430002001442083611075000e014802700aa025c04c805300e6042c42b86f7108629cc014802700aa025c04c8021004a01cc08588570dee210c4008847000220f400182b7153e276c420883f06a629a43ab875b0eba1c3438287070eda1fac3df823b1075044620885508007015441e802100a6008c0148025004e024404a80e1000201cc421810b10ae000c41b884b1002211c0888321107e0ae453487570eb61d7438687050e0e1db43f587bf05c20d4c41d8841075607bc1a0833d0d3e1a84118844f011e01bc0c1814085c301540108053004600a401280270122025407080730002210c0858857000620dc41d884b1002211c11d8841075607bc1a0833d0c9a08d400f80d3018508ee14e86610d1a0cc41c3839f10b208ec4288411039227342ac423b9096211c5338a3510a621542fe866d0dba18bc365862908ae261a088c83d07ae000e4008847000620f44f2832313d5000e1ae800282170154010807310862004423810b13ca0c8c1ba8732821701540118025004e02540398843000220f4085836306f62104002883682170154010805300520094013809101c201cc41e88431096200442382e1021620dc11d8841057604442ce85a310a6297c4284111908e20040858837107629d43b1885510a2162c39a811113b62626535883e8e6b0c8441f8661131108ee54f823a8217212c400884706a2210441d8a9f0756))) (q (q (ReplayFast.packedGroup 6 0xb0c18e82f098130344603c0d711d92ed642586930d2a2ed2022c047008a040a602c2c3063a0bca601c58f0d05300617b82f905860ca25ffc6d90dca258a506ca0d12212ff65fd89750dc2258a5fdc6d70daa257a5fcc37f070221725fbc5e512cd2fd620184050cad2fce23084650a252fc64a586d912012fbe37286e312bd2fb64ad81d311592fae0b8838d07a90e2e49b86e112850a0e141838b07a52fa645b896b17cf17943584be58f4e13aa170c2e101d50ff623384650d6d0fee1fd83fd0fb12f8e4468be297af0d2c5eb4be38026007400d879e97c30e3c5e249d393a60f5259ec5f30cc61ada206c40d16792f7e20685950aa12f7634985d10d612f6e51082da97b30e3c5644bd795fe0e3c5eb47af80261eba543caff06962a1a5ebca2107a92f265e484ba97ab1dec4f6807297a70e5c1cc86fe97a314a42c185449777230c5dd4bcf86260c5c0b28bcd817a03da5e5c17f02ea21c23edc8db003a004c00d87da948f291c30c4bc981e6140c25a4bc783ae1cb25e2c68f1787198c2f986b89783067c32b4bb180262ec25dfc8a9116617745dbc013176d2ef600d87ac9777007400d80130fa92ece4788bb297730b1c0df82f097672ee45d9400b8b5a002c3a6822e97731abc35986930d2a17a40094bb7803600743ca4bb5803a006c3ee4bb38d5e1acc34986950bd22ec600e801b11d91ebe00e801b0f5d0ac604082b0975f19941824bad8cda180c2b84ba992b6163c4484a8986d601ac1284a818c9a127a53dc2850b7e1c4a520c6030a6616ea50ec41b008217ac12d47c7846a1f1c00e4a11927213144254917922e24e24eac493093924c63ee84c30fa524b646f84c5107d24ae42c84c512c5249e3f084c50fb9248e4bf894f0986213a48fc2b910120b744c7876492371a8426d4917898224d248ac52f0cad235e16583bd14f522fe16982d10895229615e82bf134d222622c84a290d30b2c1de80b38d3a0cfa02dc05b0165211e34e8a40823b1244350811d143920661b0829305462062411c6491501206e1698a1090330eac0478113067920561688344901b1934250480985720c1a2bac5750c8a15e2402c11f08951ce61ff84a2836f2c8c4d387390f22171c0db41dd84ae09442e785db003a004c0ee47e98cea2752002c36b0009007e417801e8fc3208c3f047df90621f7a3eec8010fb91f6e40787da8fab20343ea47d3903e1f4a3dac82b0f691ebe40287ae8f5b209c3d647a3906a1e8a3cfc8090f3d1e5640587948fc71a545d4444f9036113a3bcc8190ef110060288400884711ac211478990361e22227c815089d007600e844e8027004c227401b8036113a00fc92b003d1f8648f801e8fbf24b400f47dd908e007a3edc8d7003d1f5645f801e8fa7246c00f47b5924e007a3d7c869003d1eb6491801e8f4724c400f479f9112007a3cac8a5003d1e2648b801e8ef3245400f444b8896007a200c401003d100e201801e87ff0ffc00f4405880a007a380c7790e011dde3bc87768eab1de43aa474f8ef21d3a3a1c7790e851cc63bc873088831ebc220407f8f5e01fa005c7af00151e163d787ac8e7b1f7439e471f8fba1c7a3b7c7e315111bd63f186f48e971f8c3c447098fc21c2238dc7850e9519063ef86408e331fa43b7409f8f6a027a018c7b500611c563da87a28e231f543e946418fb61902246c79f091911063ca8440813f1c6c04f407f8e3201fa384c71100fd1bfe38a807e80631c24018400b8dfe002a380c7010015275618f89d48a8f1b7c2a34005859600123c7c4670f1d08ee350823a812b19cc04a4a8385962a0a5d5c65d13252ca62d28b28968719b45a14ba98922136a55cc5d515710eee2c083ba80070b2c00149c5858e2712012c2c100492a8e2d08aa283d7167c0f541ed809207b2246c3fb091911de23084768bef119c2fb44ed88ca13b2275c46509d510261fc840880b3011402c447588c211d2239c46108e503ae02380ea972f0ef45cb427188de09c254dc46d153505ae163816a80c7012c03140f7809a03da07ac04d01e9080e02782028c1311bc3044201809e0802102c04f0409140e23685028c1711bc3054539880a14e2282c46d0a091406236850088471004211460d88de18324f1c04d13c52e9e243808e974b0ecc36e83f4974717cc5d0c5290ac12e7e1d986df07e92e7636f8b9b89ea147a5ccc673084215c238bc71700fd0b8600582e10e392e5e338869d0da52e565ae8974941307dc13f47f5884e15da37ac6f5001518463fa861114112e4e2c7859112cd2e462c78a6a8ee71e143b94b8f8b1e19f25c6c58b14d52e2e3ab876d8fea1db2529c0ad14a52e2607883148de7002c0db86f30fc21ce25c3c4f5170b121428d47d98fea1f625c1c2a7052a023a5c0c235067d1f1e34f833e8e5f08dc0d446f9821a002c37c872e8f1f11042fb878f0fc61f1a5bfc4e909692df65ae88b296f719dc079831496f3193c3664b77809a013c41a867106352dd6327831296e7164435e4b7185962db61b58b6c96df0b2c5b6c69f04720cfa5b5c839036621425b4c65d0b0a19ea5b3c5db0ab12d961ae835310c52d8e2de862c96c31b742fe8628897b11b42348522896f12dc32384bc96bf1a1c35347cb8cc22d0238bc7cb0e2d2d762c8868286872d044af433d8686193c19e4b5b8cfe2b1e32d8ac696b3) (ReplayFast.packedGroup 6 0x18043654cbb8b8614a42bf85449747198c5d14cb5859e2d3465a808e997311bc23686c8996f16bc3064cb581da0c52657c061045532b60af80f6993713c434d86cc992f0b342004c95844602a41134c9389c6143a565c2cf159521b629681cf037a10042bb47af90da1eba52ac35905120f4a188ca55062129ce0ab8a728af319cc2ce84210af1321e34b86a1182d31fe13a82790351308634d866f18412d2e235846d08de19bc5a584be817f126405f84da95bf006c00980de90270df44e346898d12170435247758cba298a295c77511ea2104262852b0d051d6e271835d019613143ad48118cda20423bacadf0eea23ac4788813192615f42c0858b11f223ec24286e70556325c2ff89c30a4917d626f8c7e81930d7417182db0192033c31d82bd0046269c35284df09ca17d256fcadf11052ece2fd8a6496472ecc450478796461e1c2044adf8b1e3252408c607076a1b2a3bac8410eea06cc4418bab11f216740d58357019605d440888f5098a1ec41ec82810cfe18dc3308b0111a6014c0fc82248f631df44c787b105b920465d588f91022196432f865b11e61afc47f48118eea06cc4418bab11f2167433e8c8719351dd66498caf13321dfc3af872906ae2044477857d0b02162c47c88fb195a21040ba8c8711ea13141ea83d913d619fc0808adf04c219840a880970ee9321e64388f31967197c5864c87890a23c42108ca30ce610a45338c86996319cc4e44caf86ae0b8c656c0cb1081324e33e865d19251cf639e86fe8e6b1b54336873499570b6c29f867c99531b8454b4ca781920b72652c1af134d29b62c98a6c9933062464c4ca38bf214cc5cc4ca185560c8c1114c9f8bf214cc2b9452b8afa19fc32e865f0cc2196c47c88f311a623fc29588fb0bfa327c29688f70b1e220c21081f90ae9327e2be8b988a57164429581f91105327615087329937162c47d452b8b1614aa64cc183011d325e37384850c5d1c1629685db0392154a30ecb5319221c1204cc09701321872138c3b30ce20fc41f78b7904e12cde2c98b36992b2d1c649c8f90cfa196c47f865f11e61a0c32c848f192623d427a84210969324e2628840992317f433686c902d21b2a5a3c65d1317162433e461f8986262a157c2af0e1a187c5a34a7b85720b6a3a8c2a10c511a2e1c883930e121d4434584dd09c231d4146468b8e121d4435386a90d1629ec1464c8f82fe0f623dfc7bf03dd323615c86650d0e0394571891f0eca1d9c06589b90ff207bc3538b250d72132422985a909cd322e1458a7b8b8a29ea0f2c4c909cd078e0f281e3135103d60b380f4991331e416e44b789ea12d425b864d092e03d40b286cc990f102c5d84c8581ca2b8c31f84b0895f18fc2574c8381b6127a523c5c3148d2bce1be80db15e6127a640c4dd18ff1a2c3534c7d8d4e1a9422984dd0f2131ee34387650ece26e43fc86a70a122c9256fc0cb02ea2b7c1714c79818a127a63bc2e305b603344524b7982b205745bc45f58b821e422b0c5ef0ac116fe2df85f498eb0a1453d87130beb1a2435245f18bea17c4389450f8a1e1a9a639c033007a089a120c1c700da096c12885b30481157e2bf86630be6157a5d1c57f174531c60f78395137931be1b88c0a96f32de418a4c6d859a19d40fe831a98d7280440449f7897612d40b380bd01e9144e4fb8512951b07145464c69891e1272633c5330cad2f462de81b317a114460bd851098cb288416e4c638d2a1aba630c18918bf0aa41fb4c5d858e0c7c5724c5b8a5a15da62cc655093d153e251854f0d610ace2d082b28c8319043f54c57872605cc1ea48bb869e22ea62ac47b08b9314e0da82de97030b445c04c5185a6045c1a049cd855a2732523ca470a85313e0e282c506ca0bc2626c4850865312e32486530ae215ec2ce81a3834608025d3c51f0a4a13e45d3474b8c761ae2387c2cd059e0ffa02cc029098a0164204874b0e1d2d5e2618680854f0a9c2418b56989310446038554981313d44e44c078ca212824fcc9f90d5127ce1bb83f68c0b181436548ed83de27cc30c48bb86920d641ad88bb1142218c60381d1037e23b460482c905e5311e4d087ed0d49311635289f30c2d310e2e181b318831a944e082da987f0a941b883f6987b0cc405d8c3b865e0cc42d58c39821a1cc43cb4c3783ae1e52068c87501ae03425e2c0f1092e29824f0c28913c1079e160839f03ce275c5e24c3593d625c2619c5ef0d6d30c6210894e90cf163c45740d190ea03443da452b8cd223da0a3c38d07aa051c198439d8a56150a1cdc2c10735038e16080e30739200e40188670e2530be2cc8c2d8cea14d40fe8572980f0bc417c82c9058e301a53cc1d314f11f161a78353117917261cf86b88883172422087c48dfb21dc1be88b289cf1bf42734abb87662aea615c14b066130a643880d101ae1f82613c65d1681309649d8921104a1c4a611c3b31569308624a8656983f196c33d411b8ce6046a147c751051d30760be86fe983714c42ab439d873a0c1a60cc2c3063a0ecc1894c1792920074009801b0fbd30562628b5c976b1a54349884b00262ed2609c5d70d552ef66088bbc977f2efc607c5df0bd2303a608c5d70bc6303e4a2801d0026006c00f4bbd92ce24f42ee801d00262ef25fbcc0f0bbe2fda2b0c1e10ac1303e45985d7115d303633088b89817)) (q (ReplayFast.packedGroup 6 0x16f45c98387103229044348a4514ab29ac4704a4594aa29ac46a4a4192d62954488481981660e9c40acac70cf9091e16882350b0614d410581a9067a1bec2dd8d211a3a005c0088a7d1032091c529826f102a05840478b830162058400c8a4514820074205845c948b0cac1e586eb0cea27fc247852508422f223e3c6bd12ed1d1e53588e684170cf41c385830df616ec2c382d11a3a0dac00b801114fa08d463f81e1033607f412882590502294c2de881502c22e0c3e3820b0e8b259c3e588e08417163c0d9820b0e8a1d1c4d68a450a8a18f431a83051a451f1e4648b9111710cf62dd836b002e004453e823517021f1c326833d03362a2412c4b2d8b1e1af219ec2d11a3a0dac00b801114fa08d42dd8c7f0b061f1c5c0864d0df6161c689836b067a044c34e864310322e0c1958313158e2a2e5a0867d0b1e259a476c35911a916ee00b801114fa0dac03785bb0f8d1bee0f98b2c8b0f0dac00b801114fa08d463f85870df6044c19e8a531029161e1688d1d06d6005c0088a7d046a31fc44981dd0b0d1bee449836b1706161e44b858b0d7a226c4348a8a8b0734841688d1d046a005c0088a7d06d6160c5c087c7067a192c34e806f0f26044c69386fb10fe224c44a889b0b0e22642c088ec8b0f0dac00b801114fa160c3e3806f046a0cf408986fb1a4e2e0432587930d3a34841688d1d04a207740d58d290b0d23b614088191706221444b83590be623b237dc017165e0a7c37d4d2786d6160c5c0864b002e004453e87c70f261a745618d271a572e3c4b24d278b120dac2c18b810d3a349a694c23506d60cf40898017002229f43e3806f1702193453b8d1384ae2a2622c849c8b0716ec689836b002e004453e823518fe0b4468e8a8903ba160a691cb4111c92a26689836b002e004453e82350b7631fc1688d1d14a6205419c8a890b05344e2dd836b002e2cbc14f8a5304de348c40a45839a260ef42c18a8b0b062d1c53588e29a27160c6934a5594aa344c3bf4d27958619f2692c6970d5d161e43f88931132225c44d88950b0e221263fc1c10f7e0962544c2d1046a0dac19f834502c216ec00b801114fa2e0c54481dc8f2707042f38792902b0dac0a047bf8ba61efa2ddc235002e004453e836b05a201bc035801d07560f0429b88150d3e058400283cb18fe09f412785ba951308d400b801114fa0dac16881b9165e2a24037801d0a6e205463f8d2382c2023a690c017002229f41b586970d62347e2f485d50039077612b85e103b934760df88128f7f179c00e458786b21efa2c1cd1d0b0625942c389668b07160c2c6896c9a3b224c44b857f1129152e2e1854a9a37104c06c84a09a3318cc3524d17873e2eba452c98f1372008c16e40cf819e229268ac3830bca1a543584a7d86d6046435088bf14f9344e2c88a0f0a8a18d45a040b3875a02ca1d4c3a90679344631784570c51343e0e98812847b08f440a4d0d80da096a685c6bb04d61ada40ac69f1029342611882509a0f1a8408c834080cf062403381449a0b13144f54c7786b231da0d8ccdf062606a413a83c8835b06c40d689a69a0719b42ba85710c9614d4532881104012cb6168853503722cb2680c6010c5133fe2f085cf182d33a608c8142998308e42e785f90b7532d608c891a8077106401d486b802e21aa5bcc67116f1321634e86990d362ec263ac04f00a215d250ec46b08de15d2345c28b18e90f3e1e7868a93bf19cc4ef403b807628722f8c4670be12e9e3358c8483c701240f144bd897a2e9a630c321198131763288ce88f0f005465a4625864231821fcc3f90f0d0abe31282ae84830044120486b80323172401c86b10052f2633b8bc88f8f0b443e3486d8b2e21b2572c01715c92c661aa8b189997168c6654b79878a2de264ec5e11939338e32f8a3a95f30aec57c4ccd8b46333265ec6dd1979334e3388cd297bf14b45ef440d8bb21032565c6771595328e33b8ce2982316646514a6d8bae29b2607c5d5181d2ffe2e88c10941b2ffc5064a418d3229025d6c53317592ede4548bb6976323c45d84c878d3e321a211c051084533d64a6801319e933f611c834499f702ac0314cf98822128267bc0af08612c1e5838a5899eb253400e801b0f4501a60348041048a1172679c6450aa533c61d382cb062533be33b8cac9983167433a81f9084233042bb82a9052e33ba660c1f90b3a28cc329864503f2167466047638822168c3b14c6198e631845a64c5b8b2e316a677c65319d927fe66a89fe99db2d345bd808e99d70b2c0fa83b9062533a624e849f007e02f42024ce78626195425a4b1b86f22c6a639c3ef07e20a5c64c4205802200cc639803f04561554136852d0409339629a81f30ae52b9600c8ae499c7125c07884be99c30dac08b814298fb1a2463e4cdf862e05941894cdd90ae20f41ac884299b70b3c07b4cd98926335c32a82f499af06ec0e5840299ab0134027831699a707d41e18312997706ac17a4c478b86311c65d4cd1844600d41144ae5859a2b923d2c2cd0f49333e0fc8316995b03046564cc199820c4c11480611699277e2108b9913be12d2666c05f039e08aa665c1cd13dd33264f88cc78376072c3d14a43858e290a476c5c311d90dce1b98c048f7f170c3df8cba998b10842174cc3893e127406a83fe9983012c0278228997f0e9c1f74cbd876a) (ReplayFast.packedGroup 6 0x11a42d189fa82e70214123893c82570a2c09588db02e624f45c68084851705cc49e8085069e23c42c58ab10cf905ce0b98659190905ce20a8173051623c422388db02560d644618cb911510a2e1a7828a888f05cc535441593b62232145c12b097d05ce042846b08de15f42c28b3f128104ae042812b0cb219d44a085850cf6188c425412b825605cc49e82c313b6223418f81cd05ea10540f8828b01aa04aa20ac2c313b6223418f81cd05ea0c5c05e82c313b6223418f81cd05ea03744ed888d0f1206062988cca82e702140c08173128106060c0812b0586276c446831f08d611bc0fc86750af60c5c29a80bd051703743c44181810a2a242e186a50fd6283c0958449128219d416189db111a0c7c235846f03f228742bd857d0a4e32ec2a2412b810a276c446846b08de230c09588f10d1a14244a08415127a170c35287f10ec206044a6866d0516236c0fc857b0ca231e44df428b9186021409588f10d1a105449e85c30d4a1fc43b087830fca1db415d8913102e117c1c48ab3133e29ec0a3833105160a1401581af017226a20c0c8c3010a04ac478868d082a24f42e186a50a1225041c78181088e236a20ac5091282230c4ed888d08d611bc2cb852d143a34342b881e103f219b446d894d072a1054583450994960212224c08502e715fc4da412b918604ac4a68173072a236c4a6818112820214221c5850d7905ce461812b129a1a1c04289db111a05cc4e98bc31282060446d866518e22c1c2e181e1089224f20c0c9db030222320b9c8c30256105446d894d0d0e02144ed888d0886170c0b9893d16be1f944f68bc3128207e4224c5971439110e343808513b6223452287e513da2f0c4a0818183f228742be86bc82e705b44a680851226205c22f85c5088605cc0c0850909ba322c2f88bd507a5110e1e68442882b05b41e684150887110c49c44478cca1a1c04287e50fe226b44f687830ec2296435c8a3714f6267c134828b1a5d110e35180850c1e11a423686eb0a4510564a6866518f632c2095c46d08de2e5c46d866108de11b45cb88db179204ac4cf8757135a32c2095c08508de11b45cb88db1a5210545e483d51a4622a4142828b0256110c3f287f1135a1d846978a7a8887021435485c3190a24f2095c0c502da111c224844302561ebc693c11706d604fa642c67d0afa32125e4c8db1a4e2f2220ac8a91a5a1052697c02b1226205c22f83d51012296405b8149032e26a220ac08513b6223423584690cfa15f42c289410b1610a437d893d082a1e22696c46f08da2e5c33088da9a53236c3bd89ad0cc2349c5e48cb194b20784042867d0afa16146584d27810a19643368a171281348e04283d3179219b4537894093b702144ed87cb11b5345e06b806d0285276e0428b410cbe276c49a4d1387661b4a677c5c509ca1aa2558c46d08de196c3308ab112992d2e1ad89e096230c4c6778310819f033c1714917922e19bc6894a4d8386075c4a2c49308050ace0bb8b10811b07341594085915202344a2846908de2d2c315846b010a0a845268429006e018a689c46b08da272448b4bc988da110c2378bc89a1b197463f8cb1943a2502625c64503512ec61b482f293b711ac23689da969715f44a2867d0cba16644a04b33838e343258ac1c51629190e235846f0c96190c2bd4a918582345a508c46b08da32c21b9c0db06e5188e235846d09862842046c945011a188c518846b08da11bc32c865b0cba198432f894d1282236c49a86cf16662d2c325830f0af512fe53588da896f24d410cc66f096d0806236846f1521023610c8bb1127a163c103894508d60234236846f189625345d5894116422874336864b0ca214d43698201061e12fc3de8934989708645d88b2d12792ec64a285db11512ebe261884a948b0d640f74219928a223445482190bb6291449e4a89888e1124236844308de1a343438bb1172e2532522ca89148908664a288a9111a0a8463f821908de11a4518862e95230ecc3674a11926a276e33b89c8843322344a288a90bb6188c4ed88c31522071463f893d08d602342378993128207cc5268c4b00be086450882f49523071418f82c303e22a4417a8033142303543c449db928a223463f88a90bb624f42238c0f19fe16f44ed88db03f2264c4a049db98fe078433f8a110dce1b6c481894d06b22ebc4ed81ee98ff19743308c7e99730c7c6274c8588d611a44fd4c7f928207e446d4baf85720e545d74bc9870e0e2464286d296ff0c7c1784b338ce232e2558cb9711b52a262cd8a1c94fb28dc4dd81ee948b2eac4a04a418646290a510cb93112d273e35e8970903328844cf430b971a2202181c30b0c6e0c0a3e3c75d133226843f58ab08e8f273c08045bb8152018a2c3c9b113da157c59e841d16fd160e59986ba848f162c35e420b86d6005c0088a7d046a16ec63f8d210b061bec2c3820b12d2163c3e3858f10d21d1a105c36b002e004453e82350b7631fc2c186fb0b0e0b4468e824703ba2e4c10586bd172625d4434833d94d62392105c36b002e004453e82350b7631fc2c186fb0b0e0b4468e824703ba2e4c10586bd11a221a453588b884170dac00b801114fa08d42dd8c7f0b061bec2c382d11a3a091c0ee8b930d7a160c37d85bb0b0e005c168836b046a004453e8c7f1a3a0cf429a820b035206ac12381dd04ae)))) (q (q (ReplayFast.packedGroup 6 0x11a453b85bb17262b7253bc4c50cbe2eba0d1cb4d0cbe1974234865919da25844b78957098a123c0d18a7699db198432f865d08d2196468984c519d9344e36c8d0d12ba253c46f852d091e0ecc53286570d9a180c16782cd09f6004c3f04d0d8bc61f02681c60314c933b636c865f0cba2d746768c1312d933b62088a6d1983261c4aa40e78db2039a5a6c65b12c624ac5a680e9167e196c4bb875b10f6197c4ac8c7f158523c631a88f0969b196c32c8ac71586197c4ac848f0516195c5e282cd0f121e8a434c5310cad068e65e86dd0a5a17f42c986570ae629940d14865882e179c2ac45bb8dba10842fe85991a0509161228868896f197c4478659049212d2234c46910ca2d3432f888f09ea196412489c888d3197c32e8865169a1964234890b0d7e2412234cb4d10ca12dc32f865d0cb216ec27a8469198232e636d8b8488d3196423486bf14e7261c4b245bb86b2197c32e89530b7631142348950896f197c32e82d50cb232e425b8ced0dae32ec4378a7311550b6616582d899771b5c65d45bb8cb2197432f8cc1090a1b6c31b89530b762e0c4a885bd0366163c3e3c7c705b533064aa86bf12d932e665c865f0cba19646608ced92de1afc4ab4cc19976197c32e8b5912a625542cc8735090a17f450983c316a6146c63a8a9a99771a4427a848f140e1b043c486af0a3e02f409d80de8b7716ec4aa4cb98dae1b6c4b945bb882212142cf8433085216ec64cc9870845319605e80de8b7721cc5a980350b7530c60fe89fe970717f42cc862694ef2d744b94865969a2e0c43288991122197432f86610eb6131444a888f1102216c53b889315ae225c2fe848f185e2f1468d879e94ef197444a8c65110921964328a771212241c601c4c5180529de43286610cbe19745c18b4d0c6618dc32c8a7712c2256c4ae88df129e0d64621848f12be17f46188599185e27d458b8c5d173129de32e8cb1098a326453b4cb1898a2f5253bc17f098a197c658848f14c229dc24f4cb1898a2eba645c4c5191532661ac8c8b980625a2642c4130949219632e8b8310ca2584483895d18cb0d6462248658cbe1974632890f121624143ad8c7f10c931e634e8c7898ff123c2088595084210bc2148d1b19f531960bf8c6498f70d641a588ed11fa260c63cc2cb0cad319632f865d18ca31ce4c3895298cb14ec2ca852d10e604440d58c65188a11ac144846c98cb0d644c3895698c3104c06c84a4988b18cc31b85950a5a21cc620c111035616f46204bf787062f9a5edcb930d052f2636a8c1297072d3432c8b831122197432f8249098a2254447848f096a13ec4c388930d0615f42c58bad112e2f8c36a85fd0bba11ec3134b83970619745e4895d098a261c5eacc0312c92f263308b4d1706123c2108a61130e2f2456e895b0366149a5e4c57d0b1e2e4c47087350bfa0c3c2ba4b838cba197c491895317062ebe6018950970714ec2ca852d089204425a6c65b1136196c5a644bf8842304425f840b19e92d3632f8959091e25f44b581b30b1e149a59fcc0312d52c5e026805109752c4e36886cd0d9613fc300808e960f18cc395427184e2299225ec93909792b7e0268ade856718dc1594adf809e0c42559c0e90d5d29de53b80e10e4a03140804ab18a5a07242aa4aad8c6618dc6214a898bfa15ca09bc961115a0de409b45138c5e11c428949d1893e1fc406289d094ef18dc4c78c888a2705fc28983d494e71a441c186ae81eb03d425a4a5d8ca216f42a94a598c9618dc0e485530b7a34643f8876105ba031454046ad86f21ab2529c9b91a3129263198b16810b02146304a2d810a292250ec0851a4128460428d1e8f7f02143df41dd810a0772105c085041527ee0428a7293b7021463949d3810a2b7a3c3c0850f0d27360428cec8c4b0214312461d810a1872157c085055d270e0428c98935302144e64013810a004a00dc085003526960428a76803b021400e4985810a2d324a6c08514a51b4604286d0878302141e04949810a2ab24a0c08517051c36042870c927b02144e14547810a151a390c0850e4100160428004875702141d547e9810a1fa2047c085011d24e60428984926b14b42ed81108d5b18d431b86ad144a16f42ef896b12ea06cc2c68917934a0b6a489c96f06b2242a481c05f081e3312476c8ed11cd23c60d985c30a89236e02e840f08fa10ca461cb1312ed22a62a4888d880e1292425c48b0a4900de0e38225006e205e01984a48f5f0dbc6924789893a00fc24f46a98b863112321c0ab016208a2311c4d70cad149e31a8637093a149c24f412182420b6a2bfc5330d3e3302293c0c5080e2972284c6350c6e06cc2c685c3134a0b7a086c0bb021a28b407544bf8b32121421444b78c6e032c1ab8c6513c111be24f803f0e1d11b65fb88b50bb625ca235c63717b60f62234c6330c6e0d64621445f88221292224c9510bca22aa095c38f0255111e1658316851714d43288a6102e7013462e412b86960f52042c12b1292021422386d702e62532042c08508d611b4145893513922844337894108862532145c085127213044ee828b1279111e234846d0a3510561b686b084030e241e9412b840205cc4a6812b12061054236846f0cb231fc32e86611282236c3218d12840319fc0b9894d0256240c23589170dbe08045d784b682e705cc145c41508d6) (q (ReplayFast.packedGroup 6 0x7e408642af8cba0abc284895d098a261c4bd86828a1319642848545891e10844fb849e8a1301540fc848f0cb210842ce8b1714c2134e2bb853518b912fe4b78875116223e43488a1d077a31e45f38b710a7111a624788e711a6218444f86910d6217a42ea84690fb512de1de82cb06350b7e0fc80e718b50abe32f865d026e015432c8b591246253c4a9895712aa07e4086865f0cba254c02a859d055e031416f83a595ae254216fc52d0822044452785d10bc629da157c17f00aa197c32e895316b207e431b86830f622c042c58c8f00a625444558281144504363488357069621bc47983bd05960abc16f400986b205fc02a82070cb618cc31b82dd0eae1d7c4cc876d0e521dfc3f58c8f07aa1a943538a4918fa1a24130845309ba1c7c3cb874f0eaa1ddc1468075012e0e9407f80eb021a002455b446989f632d21b7c13f02860564051819485bf0dbc1a042af995a0c6a09bc65b158e04dc02a8ac30cbe256441a8084826f196c495813712d6197c4ac805515862b1c0fc865915ae25d42cd828b851628ca09bc65b158614b432c8055158e07e42cb857318b6197c4ac848f0eb2039c32b80e90b6a230c09b831b04fa182c38288b6826f196c32f8959091e1964561852d158e01540fc8c5b0b2e1d64073865701d225dc2b985b501e22964200886d0352155413b8d190d4208fa073c2cf192d015632d846900aa226c32f8661111e22041d980e70dbe13d455a864d096d039e32d8055113611a432f888f0cba225444884c501ce224c56b85bb112d019e06c806681cf015432e88950cbe223c44880e70eb631fc42d40e780aa2244262865b113611a433088810766197444a88990e6a225c0738ad71125039e02a84690cb6226c33088810cba225444c86d9097e197c447865907661a4436684fb1a1a2f8a02ac469026e015436f80e707660ed43308b59101e13d449e851e81cf11a409b80551346039c36f865919360b541578ab50d322e74540818d1096274a157c65f0cba1b7c32c8c9b0cb62d644a98951097e29dc15780cb10de063426942af8cbe1b7c32c8c9b0cba254c5ac84bf14ee163c0d986350c6e142416f8d2112aa1d7432785fd08fe26845bb85470a8a0abc5b1484b89ea1b7c61144bf8d32340a02ac9a301ce04dc234865b12d6196c2c781b3158e20d431b8055074e261447f818f06a60b6c3ae89a111e225d4373884a80ab196c32f89591586196402a84bf0842299a25fc65b19ea2b5425f80c50196129443d8455031a149225fc65b0cbe25645618509097e25d256ac65b0dce25d428486ad818a102c25240558cb6197c4ac858f03662b0c02a8509182225d202ac65b158e18d431b80c50196129443d84070d5a01524d1c9a316ca11a409b89a30cb22b541d98b59091e2d3256ac65f0cba1b7c32d8659156a1b343658b5912a62f5427c8607082e127456a865516ee24f2611c4790a352d3658b86df156a0ed449e8b9c95ab149424e84810caa2ddc04749a38cb6197c418c98712b11ab61a988b716e223fa073c13708d219643568b4d0dbe197432f866101ce239c4b7895710620ecc27a8ab519361b3c34c8607182e24f456a40e785aa32ec32f89510366163c34886df0c6a18dc07386ab0d5e21bc2de8349019615144d182dc8433108410c4b4d88d204dc356865b12d6197c0d9858f12b2123c29346ad85aa2d343564bd58dbe197c32e865916b2254c1d98a651936180c53b4b4d969a2d9632686990d362d7668c849c969b1b7c330865f169a239c6118956969b32ec36f865f0cb22d6468686ab0766174464d8a778026006c00e87d28d5b196c4bb86e501d229dc35688b694ef03a41a48a25116d11be247865708de31a2159c01b002600743f041a396ba25b209bcb4d026e1a4432f865d08d2068c43c82b314ee310c1eb875b1a3e253a53bc65d169a04dc34881a310f20acc6454879990a25ba159cb4d026e1a6434d8d1903461a7434882b30d3a2d9462242b38cbe25844ab88fd10f213141a882b300a6165466241a38cba068c53b8cb112b929de0d18b4d026e1a7432f84690c6e2f5453b894f12b62ea447a81b306a60b6c3ae89a111e2347e2dd895e97ab068c5a681370d22322a0d1cb4d026e1a6c34c864d0c96197416a81a312ba1314341857d0b2227bc088896d0bb2176c68d801d03b1068e5a681370d321a6c348864d0c96068c5ea4bdb802607625eacd19182e128c06c80d30fbe1e4c45a41378cba04dc5ea8bdb190b25743ad887497b704dc68f8bd518862d34330846917b6237c676895e97b72f6c2344c438c6618dc60a887112b60d746214bd59a3e04dc5a686610cba11a4319863717aa257446f895b17520ecc676895f188614241a48353018a23d4456868318a2082c642892697ab347c32e84c517aa347c5a68469182a2f6e69084c508d216ec5ed4d218cbe2d6467689549a3f04dc5a6865d08d2347c690895d10e20d746224d218cc219743ad887510c233b460a88769a3f04dc5a6865f0cba068c6394d198836105c689c44f048b006c00e83fe834714b432f8c7f188a21cc2ca8b5906920d4c08888f3048a22aa09bcb4d034604dc645cc8b12c133b636e85fd14c904de23486350c6e039c676887112b62ea406581b305be1d744d085450b7a04da676c4c50cba29dc5ea4baf8036007400987b494ef) (ReplayFast.packedGroup 6 0x321c390491583720884148829f011d240e0fa822091fb06ec0e587e091e30e5c4c6473988061ce2476ca63119123ae2c4868291870dfc456488d82f60d6c64948798a5623da437c383156521860b781790dfd06b60d680ce9097176c4ad47c586da2f9a067c0cf05b51ec635786b10bbe1bba3c7caa511391d7e685878f0d6d1d4633a81ff07720c6a38fcc2b18791afe18f81f9058614d40dd81b088d714d4235460b806a010421645bb803230c2033c0d501ba2fd2004c0670cba002442942df8ea21b32033c0670cc2002441f405b8ca6016c16f410d90861b641d98321163620ea033c0090ebe019c41c865f0c162132033c6bf021a081c3af86610cbe196c004884d107e215c0338c4510a22ab42dd885480cf0ecc1a4835306ba210441b883b0d3a0b2c105871f16ee1f7403380048eef0de451246bf821a002435f837910751afe3af810d0db229fa313c013003a189a293c6990d360072240c6d50901043608680090cbe213424788510b1e081c5b58526821b002432f884d0ebe210c08686590d7d1ab62e98556821b0024296865f109a1d7c08688550bfa1ab2086c009109e0a24004865f109a081c63f8873106e06ac086475f8cb6002442c475589122d4a3a8c4ff011d1d3e57586a48e3f1a746284705883607542ab46c58b361d42356c5931731107e0e4841e8c4f006c3ee428587220a141e945478026006c00e87ac8163189c058862889032cdc2eb8a6d084a2e0a237c69b1a3111ae0fe85768433023c3688b7a821b0d5c0bd846a80b7165c3ac40559552210a004c65900aa002402d865d0cc2151c36f810d074a238c27a83b306421b3436787a50c9e1a642898480821b196402a805b0a8e002436f846f09ea043410c446f8dbe19642378b588a8f197c02d80550cb620d45638ac3010a2562240ccd3139a182449e82a9174911be0fc83b306420434188831309f2336a086c1f907660c845ba86cc80b704340048ac3074a13d465c810d00122b0c1d2865d05aa32ec4b7846f12ca016c31a863712da25ec58385c30fe21fac3b08a0f05ba150c062888c88df1b14086c10d158e002432c86bf16b10436237810d00b601540fc80090cb2151c32f848112ad134e2cd85fd0ae9120632f8c4512a218dc24086030bfa255458384d30fe212443b08a770d5a0b72240c59d0cbe31144a8865918ea15cc325865109a6255436d848089a718dc4e88b06890312146488995004e023a237c65b0cbe256402a81f90cb220d42ce842109a60252086c05503f2043423783c508de197c004805505aa196465d86d70d221abc2ce84810d8e147c28d848703220e0c45544818dae1a44364857309e21944299849d151e29da237c65f00121b5c3488659156a1b2c64d860314ee1aac2f488aa86f7180c299857a821b196c074865b0cbe256441a8659091e11bc63487890a6a2f141ff405b80b6043432e8b48821b196c02d8ac3074a002432c82fb06f61974485891306961b5c47c83bd1569016e02d810d0cc223b2086c05b158e002402a82d51976043202dc0550cb6196402d88c30a8e0432157c2d5055e1f141ac88ea855f0abc487410d8cbe24141ac810c80b7002402a865b05aa1a8c02d8cbb0219016e3518349106a24441ab834b10f622dc47f89830df600140c5829f00d6050408c81170f46071c02d8ab9090233d2138c6d90d2209c2289c015001a1ed21bdc2d50c961934348869d18f6243c3e288ea855f0d2c47e410d8cbe0434482413786f61892004c13700aa0024157865d0cc2238c4ae83b30642131438289650a2621e456b896d0dba0aac1f783771161144e02a86610cba144c4714705855e1b164c383a48a270c841d986d9163622c21d2c65d0cbe254a157c2af0cb2151432c8055026e151c15740e78ca607e42bb8cd101cd0abe004813700aa196432f8b59124607e41d983210626193c32a8469074a3482004c13700aa196432e865f0cc2002448589050a8e2352004c2af0cba144c004895c8c3b1a6448a4009898a187432f865d12a624fc4928661130e259400480c5140d187632f865d12a62b5c5394513826e015432c85130d8a166c2fe861d091e10845cc89f707d11b1615783590cc2187449688e515ae3114470461d8a2604dc02a860b8cb2151e0fc848f178a10842ce8579162e12d42bb8bad09f61b14329853517ea240c0094513855e0d64330865f026e015432c8b59124624cc48c894f03f231144a88ad712aa00242cd85fd018a0fa42b942af8cc2197c32e813700aa0b5432c82af1216241446a890f091e07e434884690a2624342cd85fd193e31d461685468a270abc32c80550cba242c33088d50cbe24142478137121e1a442348909120e12ce2628ad688d3165c296875905be195a157c6610cbe197409b82af08d225bc4718953091e1b5434880550cb2169458b8b1309122a5c458446980aa04dc23486610cb2166c2fe8c75096624b446f88e70d221b5439a86c919220e1c27489a90a2512ce02a8137096617f40fc85788a8f1b5458986c9055a13ec31786291a2202ac2ef8013097f077c11244b38b3617f463a865f16b2255c34886d50e6a32441e189a90c3911a6330865d0cb20d241ab834b021a123c23484bf03f2166c2fe85730aea192c28488fd096e12cc5cb45098daa1aba086c65f0cba19645ac895312ae))) (q (q (ReplayFast.packedGroup 6 0x26ec5594caf9a3232ba269c1f909a5270617e89c1137d2f260578190936f1b1c4db47478d222f22379c1970de512f63a3899e804f009c25e4d3387aa26bc4044ca5836a32921b7c0091469087e10f836e99af050c051813e981f07146078cd69a6326a41508c0f802a003400b8794977f303c5df85cd116531760728c5c947b1b5451e4495892a13ec25c4d2f80122b4a696cc4f116d141626a850491db19744764abf89122afa694c5df1159348e15985cd12bd2ef65ff8bbd0b9a259a257c66b095d34860ad83c689fb13f43664b878db62e1a002c8f9105600144584d1f877a0c4a4dec9bd0d492dfe16181c516fd34765a488b69a0f17a43e044838682044c19f8231011e341c61b8941090601a43994d1791ea0e2446f4cdb85ee336c17945b78b6e09dc3044c2b889e006c6154d139a0e004a54bc9331a251d1e0728746940b136450240d781ae2a5a5cbc671172e08ec5024d1392322074389447789da10dc23b43fd87fa1a1c4a34d0f8dc23492686c31f16e124ae0a1813f00de01ac4954aad99c201bc5564d0b84161ed254ac6870fe21ff40f78a950d7134260de84029a0715040f74cff919610844624c6b90aa31ac41d4087863e021a5f2c3fd0ede2f943af4cfd8cee279a679c69706d21ac266dc1c50651333e20885a3039a155462486450c9614c40334cc58f1212742058d128067104421784290156018c01a80331891330e3288535192532e6343872a90bf12140448a928e871d0c42f836b113923c61cc88f096bb1934349869516b92b661c08ad899630b146584cb58586343a658c367138d32be2ec8550995b037406a87e08f431f3415d80090d0e1dec1fd87a08f9b05d40658bd68f430aec1c7835900121a1c3bd877d0eda27b44c789b906622c944df8a4505fa053c26880c70f9912be07289ad0f4212ba653c0cb123d2aa60ba80cb06ae2aa215fc0d9028906de0d781b506b2263c4dc82dd148a1a242fa82bf036d326e06980d90fc1325e4f880dd0fbd12be2578ae299271e246614c8b893e12743c480d307fd299e06e80d5003d1d2e06d82f8860703944d6874b14ce0c0a20ac69708291f1634b87c4955716944d48aaa991301041ff4a5d85720d643ab87e514f6322452281ab14b9321606980d90fb931fe50886b096372c6c3574c7d81b60e0424f865505e531ee06e80d50fb91f362298c3a8e870d941b3885c8b5b196c4c94269858226b43b689ed1522015c35c82690b5a2dd42fb87430f9931e618f8ad08b730c7c33a8cce8a73045c3da41a78b72069c29c4c75838a2c0a3a5c665135a27b43a58ae29857004c00e8bf496eb0b043478b751521165e2cb8c2a866b06f419a49d78cca275a2ddc6750b752dae1628b6a850f0d5c14345838012160a19ac2cd066906c616681b098d71b8417f49d7873e275a35fc6750d7d11a633a8468840b073c1024c5d801231aa48fc009123d31460048680922b002433f4649802e24522ddc2cd0b75039e32480e6989b0e0c5894adf8a5a2b7a044c06101112a9e1b28aa6955b0dac55645098d22142202dc64900b529261ad8a48988b19c463c4ab18b2e2ac2621c37d1a2d24d62c989348f2714c43c948098012202261ec00916812d9633b8b648ea30b2c3a844b78ce212da16cc67105b10dee336837a88d719d4235446d8a7611b2520c37514812c561b88b14986f177c67f4c31858e3472615c52d083d308e2c88838983b0afc16e4bd5809a03cc047417982f20f625e6c291011d2ec656588aa973b17a435942ff86fe0bfa5c1c5bd03dd2dde0e88b0281a30b1443a80d1116105c60b88c1c96eb0cbc289c19903d90ad611882b481a3082c28980d1160607443da811719c204fc037806b0e421a84556caad0d3e006a5b8c5a513522a740fa8222953b16944d48caf011d2a3e0f88222943316f41dd43c98b4a2862043c675058607e466f83170626021c370859b153a2f3454783c901061214043831319be26a4047827d0c5d2a7633b82c319be2b2c4d48a9d04452b4633a8ad08fe700cc01f8c4c893312640e281bb03961e5224cc87d03a206fc3cf436f83861fca061c11706de3384061806f0c9a12645564a23858a288a5b5c36503a60bc25b2c49701e212e254ac5ef15292d8e0e581bb003d2d36161831f05e52d26161831f15192ce62ee86b2953b06ec0e587dc8baf175c0e685a115392c6e35985f1976a17a441d45c58b8a17c258bc5e30d61154e2978552962717a43584b018a8219f2526c41110e6293425042878f061d841ec81ad050d2bae0dc81f304492b7e2cb855495ab336424f407388ce11940394ab9839233ca55bc2911a11160e4d689ed0b062022091c33f02460d12559c17b06b60f52091c1610245275e3478a9113ae1aea556c2d3022e33f400d4aa7837e2a9a554c81907a90ade32482b70caa2ce41834aa5838630da54bc1d105ed0126023804906052a3e1628bb094cf17bc0f0857491a70e541c788d2866b07c43d2853103620cd40d449178b16256a223c4110b4610ba044c5a514cd021e026804f010e022456f8447079118e631d8639122d29fe5988b3c94cf12242184a59845a06a242dc85b06fa21f2519cb47112106b60d682bf194d2896208859f0851288e1b482f0943b0e0c54086b093a313044f549a3968e21fa496c57d13dd0a1e14386fe9257) (ReplayFast.packedGroup 6 0xa2c064813b079a1ad42be85cb03f2021c41e80cf023a30b4282411d8b9615f4400894510a2162c42a86e10bfe24e450940878b9607e42be8675010e0b0c2a2831f0fd210845e740cf906e0a2c2e5857d079a0b543f988510b16176442a81df090a189c65484bf1455032609d86750516200435e857d0b9607e40648837019e0fa425285770ae625143fa840b084a21442c588550bf217fc31389390a3a284c41d84d90c4204fc09e824b0449033e14586bd0b9615f409d8675019220dc6428ce50bde03141e688570ade337441e86870cb620044a288510b1621542ff84851272147427486b70ffa1fdc3b089b91a060b8a064c13b05161af42e581f90afa0f3442b856f19ba20f433a8801109221143ff81250fe621442c585d910aa077c31380c9098e1fc43f58761141e033c40281ab10760a8401b822500c21fd406280df137e02f44208751023a023a3fac3e90fea1292402c2e305b6031431e88a8819f15042e085c7019e1e42064c28b10ae15bc41e86bd0b9604ec0fc857d0fe621442ec83cd024a162c42a81df0c4e12442428cdd0d0e196c4008849108a1ffc0f785bd0a8220ec06482a10eae1d84315803713da2a542f786b7071e13a4420891b0df620123f9c801128915be2b7883701b6109c618883a8adf196c09d856f070e0b0c63c85cb0cf915be1ad86870276196c33e857d0ade1ae43fe878307a60a042e58545040e0c7c0fc822301aa12622b7c65b0cfa15f409d85ef185a31ec2a2c801093e172c18f8cd88a0b321421343a38ce6123c32b82c7192504ee41f865b0cfa15f409d883d0a0a215c2a288510b1e2e3441c83a306b620ec41b81c515e50e8e1d18c7b084f127c252848f0926104c49843a390aa20e434383950cb60b1c0f981bb07461ae42f7857519ca191c24e883b084e0a8457543a38a6a1a1c1ca865b0ffa0e8c42086fb107515164008a4d10e6070c63d45058afa20042e58505128a2142282c28b171a31aa09dc65b0cfa15f441f828b079a1ad440082d50a8a21343f9856f0b9625144288b8d10aa022424286e10a0a2a4c58d8a130276127a4a2c52d10e625f43ac81bd12891fce15c88570fe60e5432d89ad13da0c1c2548b2490bf1d5c3f28d0305b51fce1e6805510ae0ae42be87570fca297416d81ef0a8221422b7c57d1002172c2b786510926141442a858b10a221cc3ac8d088a0b12143708a130a360574282456f879a25f424f849d10a210945c688550dc232a458d8a13027612fa2a2c6730a890a2e35a87f3051627ac4918673091e27d44fb89c902ce28ac281428b909e217c2ce81f9051615ba42fc65b107227ac4918987171e21423f9c84f084215ba3d5c9230ce6123c2108a611392059c28184d71926330c1638656851719d4145456f99c6213225fc4850fe61b8406f8a131526217c00c80ad014e26542b784be8bb3162c42a857d024a0b5420584a50fe6275406f41df993e17e432386750aea127c3c4849d064a037c2138019044e08a415081de8b9720e42be858f1846214442a852d0222172c2ec897d0922189a3ccc6711a3d0e8e16087730ed60c1419781e114b1053e1d18331029e1aea38bc5f507a60f540b7868a87530dac4e182310751152e161831f157909062c5854a81af035c0368c4303a20b140a2824118010e861bf81bf1422096a133c3a1065e099c35c46f780122e3a30ec59b0cda2a2230ac6b30d5e1a54508455f801219f22a6c9b113da2e8c2af8bc3167a078420e838709d2339a061c0d30185149e06a8b028a2b0024587447783e21922237c6710b361bda022c35b098a0c34647826109c627ac0bf867f0d06338c3198a49111a1fc43f7846502aa1c2c3d980450a2a027430a87170e121eac3cc8476861b1df44dc8a490cfd076e69c8c0a8083036c02084a4809f075c56940418ce20b0c0278cd501b60bd402081c30a9a3224249846e8083036c161804f05ea0104179837d0ce233541868ad503b50c3620586710586013c06d82f5003206740cd8527078a0c5c24780f6847f0f0c18681a90b6608fa2a7c381138e036c58b8bdd1a6e153a027c0db08be013a237c4a30c3a11bc32b4ad38386100a027c8190ce20b0c06d8ad31862204c0e884a50816320c540849309222fd46158d41009e0dec6a489311a892b4e40c831f115620ec457887d0cbe130c5694d498f6a16043d64d4792ba131442945278a4e2f026a2c3a50d01350e43981c303ae10026a0cc3108020df406b4d3382b203da54cca99111d319e34c8c6693ff066c4ff419d833606741894c0985860c74189420f8366083a40cc48f19051e3e44f878f0cc234f23c7c6610f1e206458788ac903319bc36d8c091166108453788b08f1f1e3c44f40fb903203ec07e891e903334cc1ea80f910311e3e3c78aaf098a22b269fccd70e411e3e3c78b591a7b2c344554b9b85820e24571478f879a34f43c7889f113a2e6c1c38389156a1a744504b9b89ea123c36080e11a6605b45cd4d3d891e320c5e4c4f5091e1b045cd851b02b22f2269dc36d0d5d34e64f8849881870dac16980c280770dac0368043007608e41284d37892230aa2a9c5d30aa52e261678b888483055c0cac19501060a7c1204d3589f61f8a5e6c1c50d3a0b1458186fb00cd009e2d28485004d2d9e2d281c908222d9a58ccc95179a088a4ddc3891632)) (q (ReplayFast.packedGroup 6 0x214c0d1895d098a1cea0f5c661161d068e02788e303460c8c3cd896d0fe607aa454c485144907ae33088950d02163c4b281eb11611fce0d1804f11c6214c261895306462254535858f14e51e6e0d1804f11c619841918b4111291dce24787730f0309cc3f4477390562e0464944738d0a1a1c23989710dbe2ad2132c72b14e5068e0d182648cd719ac586475f8d2a1a4c5d7473b809e2abc47141cb93e21d7c5dc81cb05f111ce346868711f20eb44b842d9809e1f2c471426585b227c43da80dd04ca0be220bc0dd05f10c365b588b084330fdc1f883b11459072e06e87b4809f08640e580dd01aa1ed4027831d05b32ee445842198346013a0e5c04f180a068e1b888b0809f0b64338890b058620ac0208875009e068c4b787c7112a0c7c66981cb05e20bd406e80d50f6a21ac0f882190f32337c03084770709068e16c81a312ba1b5c3488472809f0b6433882c31056013c24f80dd01aa1ed42988657093a105c3f9404f8ca2124c247804f074a287a16cc30d01aa124c67c830d01aa2b0c1618d2b112a0c7c16c82f4861b25c456182c310560c3406e87b510a61cec18f81bb03e2333c4b289eb0cfa130c4bc895316e219dc66f473b861a03743da8ac3112a099439d8531143d12e626184b912a51cee5618d2a861b0c344294713898627aa186cc350986281c4a941a38a0e068c32d8d470cfd068e4b881a3061a03a4239c4730d5d0c36485896f10a60114020887485b3071445841a392160b6444a804110ea214c262804512de1b540d142d9808221d4485871312de214c022c4c5008a0c3455941cb863e01040e681c50376072c3da89f109260e1416c8c450182069c46b4713969222c2239c37f116109963af88b0841316443c541ed9426121436d8a9512e104a649f89251052027e346834f07120b04330867d0cfe144c3f886a70d4a114c0008765135a1c643bd8331065e0f5426685ab0a1a049c27340018d1a0d3c330867d0a261fc435286a708a60e241608307060a1cf43bd87810eda0cc4197814b0176133413281990b5630ec4cd876f0e2626ec09381290e761e6c00081ed16820824239809e8e7b0e241608661060a0c1c346834f0d4a08041ea825f0c26082404d81491319144e1c482c10cc21e0c3b5877304020f54182832f028e097c04d82090e7a144a3afc1d1037e1ed2344c33113961a9229ec96f06920d741a98913116221d447c818d04160afc3da80d31a4d0afe03682be894f141c465896512de129c29e897102aa0d744898875031a0c044bd89ce82ab1a1c15c8661127e24943fa899f0996183c3ab8999135a27b43f5868903de17d42e3875f17ca05540a983068a7b198433e8b8712f5132e34382b90cc2267c3ab89990fd61a243528b5f0cfa171c29e84cb09cd202e4b7882b09861ce44a98c69101621be3708b8509de091434985cd0d55202e4bd86bc847b0b1c643836919e60d14357823d046a1b842f648018986254a3fac9790d791fce34d8699175d1f9e342864b0fce157c2be859112da10343f488f905760d4c62089ee8fd31a8434f8bae8fcf1bdc4b247bf8f7e306a3e3c7e706b625942c787f10f061a0c3f4828910a613143e3895c8fd30f640ba88528fcf25941ad87e70b1e1f1c4ae8a490cf91f9e2c78b070cf91f1e3ce89650b1e0f344b687c7024a34ac56183a50db62f223e3c87510320e9433e479d92ca163c3c5c55f11951d4637085df0d562cb4074474f801219fc39cc4c318e51a2e6528c768c0b19b463345c985a6045c69f45af818e3072265c4cb0fb115ce2968ac08adf002458045238926322a282c59b01ce2b42043c119028624ac03688be80af021c429400b84ce00ac1cf80251522015c35c80b7032e002a20fc5a1083d12fe29184e909ee1aec5168ada82f316fc2fa8cef0e261a2c0bc42458826102c12242e78d32181213cc0e5194d08fe074850505ce15bc24f86470dae12942058655097e1aac2d786cb0d9213e43578a2b0b921044503857313ca0da41c0823f133a0f1c13c86d7152610941bd8b59115e264c458423f894a104c24f84930caa0fa439c82e9047e1e5239cc4a50826127c24986470caa0bd466a89ff0e7115ce1f4849f0c8e124c25284110826102c32a84bf0dae1aac2d78573140e18e6310867c8ae715f45c9897b175a15cc20081f31126162c51046218012197c462456f85ce12942088a070a0a25d44ac896b0cbe28d2173c2e701d214142b7862111a225d41b7896b12fa194431c85d10bc6113a31cc00914620442310ccbb0dae1aac2e4883b115622742e5c4c31229172636b8d070baa113a173c56f0a0a03a406d85c90dae1aac35789e505ce2f242e545d98ca214dc66245cb86fe2efc405883b1156130c5be887d199e2b5c45745c981aa03742b780e90f4622dc1bf8c7e8adf03a4283849112fa15bc5fe86d7106a25ac2c5855f11a219f464982c70cb22b0c66186568adf12444be8789089a111428280e90d561abc2f6837f10de15bc27880bf01bd15be4b589750a8b0dbc468450581d21b843558b1f0b9a1414227c44f003a004c00d83ff87fe100c24e450581d21b8424286ab0bbe146c27888b6897f28ac24f86471855092e3e386390c7a1d3a0efc68f0b9104f616387e682771e2c3ce411d891218ba067c69f0cad021e32d80870cf90326105883a810f) (ReplayFast.packedGroup 6 0x54493804f0cc2005c006804d002a24c42478a610cfa014400b800d002a15f402580331a91012e2be8051009610bc20883c9104e162c417404f901e01d43388835002e00540068677009d01d603a881f002e003400a865f126219fa03ac051009a27d2027c93113d5009e2fa85bf19de263c0be4005852a3402001c003097225ba001c04f00ea000c1958207064a242c465885301a22574004893f124a20ac414835900ee25b40028875019605d43e289651966254c24780270db625c45eb89eb11f203cc45889a9090a16943c0812b012205444cc87610efe2a5447883d882a305d406583590b5e0b8c65281b717a62b82095c2cb0cee064404781f5077208c418d834701e2281428e4027809e214c00180051966254c24780d112ba01dc4b68075064a0cac4158b8712e227ac07989a9090a072c549400580ee25b4458802711f214e4002402780ee25b402788cb0006242c1ac80750656081c068895d105604ac4b886db004d001619680d112ba01d40278003064a0cac15083cb09ee062c2f087e9000901de307804f1196214c004867d0cfe1ce44bd400380ea013c465885301a22574004800312da082444a832111c60ae4146896f0a7a19f433f897b098610444a9848f08e612840628264800701d4068895d0dce0c044b882df07ce063443a800311c601dc4b786b3061a1aba03bc04f1196214c06580d106ba2454261895302aa29ca001c0d112ba0b7c0c6887500ea0fac415893d07ce0c044b8804f11960c8444a815112de14f434387e7000626643f586a505b216f42be80768007013c465885315f223e400188b0860303444ae86e700ea013c4658853001220ac18083df07c225242458b8712a6130c340857d136e18ba180c0d112ba1b9c03a804f1196214c004882b05be24f41f586010d9e13d428b89530c3e18ba16fc0d10602257203ac2df00ea2254104896d01a2257464c88a885bf01d416f889482a32254068895d041225b402788cb10a622c43a88150851b22c4068895d0dca1e741bc8b9d0ebd05f60d6879080eb013c46580750f8a129a03ac04f1196214c03a81518e9e259203ac96d097225bc02788cb01a22574429800900ea1a1c0be407592da12fc47c83af121612e44b7804f119603444ae853d040e214c004893f124a05442de85c70b8222c415084f710ea05d42918757133227b43bf87eb07aa0f642fa867f04c21dbc261875312a60a345c3807517ca25c2291c0cb00122c0417144f7905614e4105836b07962ccc3da8ce10b9201bc3f44151897e23e41d7890b097225bc02788cb01a2257429e88530012249441588290d4a19f43f887eb0afa1e0c3b0870b141e16bc33f84c309ee06ac0da81af0dea22c438e82a10456014c02f815110ea082c29187b482a316bc0658175133e0f5407f815101d513de0278805119505f60be8970897f12e44b7868d009e232c15d80d112ba14f400484bf12da0994062867d08be25ea25fc207075e242c25c896f009e232c068895d0a7a04ac4b88853001205f65c387b082571a3402788cb0576214c004893f10521d3c3d0838f0cfa25945f5812b07a6091c42f817d131a1db44f682668973013c46580090cfa12e433f44a786de25921d7c7c701a2257441588b1053a0ebc47c836107ee0fbc0c783aa875f013c465885301a225743e388b1053a12fc43a80cb00122be448a8757098627b44a9867d075e12e44718987094d12fe0c689f28973214c2618953091e03444ae882b0e7225ec437849c875f15f442984c312a6123c3e380d112ba20ac33b87f311f203cc51684bf127a0ebc0fa8b890f4a33443da40f390a6130c4a9867701a2257407984f7097112fe068895d009e232c004882b07ea2e7c4c28971090e1a3c25f47f390a6130c4a986770f8e03444ae882b0e720e9c675897b127a2cd2132c04f1196214c16e89151332130c3f5826512a51f1e068895d0dce1b7c4b887f512ca1f1602788cb0e9e214a3d8c8010cfd1e761bc86ae8ec717443b14559946210442ac478b874e0b2c19f438387061ac23b9c1c7156d0f2e1b583ca8413013c104467986f22f9a2a7cbdd1a2a2f9c68c880c8a7303640698d0a8797082c09f82bf0a710cce15d835305b50c362ee875e85bf013c3ce42d9809e1e2a134c66f12920b7a11ec39f04d107b6004885f0cf9072e24480830b4a18bc65b8abe83470d8c65f412985760cca068c04f11961454429404f81a225bc094836903961a5c0d1804f11c622c43d88a3d0f8a07b44b641cb91620b6409480d112de1a5c1b482c50346013c66d81cb01ba03541768d2519e61f143da86d70bd208f45c0823502c20f2c041826f14ad0b6609480d112de1a5c1b4804f058a238c3d78d0f0dae25b440c86790a9e07b65c6896481a304a40f6887506ce03420f6c1a31216013c09481ed112a1f1c194830c83db214c09488b106ca068c485804f11c6198433f812902ea22c40e28527160603743da823505b225b415084c312a619f42be835b024a1fcc4ae8773070e0f54597878314ae028c0f642d9809e238c3308129058a20ac30782d9112a19f4667897a8fe722c409483650346242c02782c510a6336c02280db10e91cee36a87c0847f167c088412991f21cec4ae81a31216013c471812910a625bc11f880b13d51cee2838d470e751e6e3478a028347))))) (q (q (q (ReplayFast.packedGroup 6 0x237c16183c6863305a4463831912c114f64b0808d0d7a142644885910f26257a1e3c6bf0cad0cb614686c8811b0234196895b02d2231c4b088ad16922e3446f432d811a183c44a8169118e2584456831986fe17943598be70d221bba046c169118e0234491896113d6230c09142978cc21ad44f5867d0b021bea091c95f12c214244b1408d82d2231c0468cad140d02360b488c712c20b1c0dd808d0702271a046c96102d2231c4af808d12b60b1c42783c7063e237c14b88f502461a5c18c881882470da404682c70032191432583eb034e0d1409189e309b2276214bc87112c205a4463895f011a256c44a8907040e0cb41a688b1052e258a1e3c95f112a241c427820712c205a4463853d14860b1c0dd834906d20e0447a8871078e258c43988cb11be22c44ad808d8a620232465c1f10cee337c3e24873924627aa1e3c96102d2231c29e8a4307020da44af889517f60a5c1e3867110d50f1e35a887312b61a4446f88cb0b020fac1e3429792c21a445fd801912be19bc35585dd1a4634d427d82969197198445fc9230d0114f64b08169118e230c3d543c7879216542bd853d078d22c6330868f17b21dec18c823c912b25840b488c706ea0c8c52087ab93e21f8447e841682d305a445644fd8e9e13f4047429782161b320d1c3210d2e0d8c0d183a7153e0fc414b87aa834b19140d283128f2722442c48ba90822164a20fc6e3163d05a64b08169083d165e1f583af059a195a20fc90714ea107c448895f0012285c33e8597122d0a1e15d835105b505a64b0816911220a1c20fc00906850a1e69488ad11222d1c30783cd082a23d4143896317fa1a441f0828d065602c2143c6b510da21c41c186950d260acc50e8c9b0abe1e4c5d4416992c205a4143841f115921d634b86b090e71d1c4b1441f8bbe105420f88710bbe23d439d886d92c61f34427441f8bbe0e0c325841f12b60e362c0855e850f25841e68169115a177c436896313d60f24143838c90db183c5fd869107c221b21c6c92318d2166412242878922248c3c48a2b09ee0f2c21080bd13ee11ac3f04169850e2582001c1690cfa256c2be800282df0e340b783d490df34c430f486d851a0f2405848618afa1604137c3e1016105a651a895e81631b2c3648629016205a41e0826f0da20f1a2b6c57d0b0215b2143c95f050e214e0048a16850f157c2c5895b0b2e22b20d6c3570ec20a1c0d68860906b07dc047426d87e209b40ac80ad011d20be00c82350416048a415c4c510a920a61d7831a904f27444aa481f852a19f240cc48f0796195a408ca210cf9203e20984a0901b2fbc692421981962152006c00d043104de006813684d300341344003801a000a043c00d010d1bee00686fa875300341d443a3801a0e8a122c00d0489202e0068c88890700342414805801a2c62362c00d0d8920060068cce8feb003464547f3801a343235fc00d0d7d1fa60068aaa8fcf003454e47c7801a324a3e2c00d16e119ce00686728f6b003466c4271801a09c2033c00d00cd021600680848f63003451647ab801a27ea3d0c00d13b51e0600689cc8c4b0034312475f801a270a387c00d0e1d1d5600689a4880b0034202444b801a112a201c00d08051d4e00689848ea300344a646d1801a1b421e0c00d07811d3e00689488e7300344a0470d801a1c3239ac00d15351c860068720875700341d5408f801a023a170c41908b9011e02382e08e3b2e6c0728a008977032c1ae899e81eb03d425d43ff801a0ffa2adc601076a1b3a0e5c55b0395069e2ad81a68b6f156c2db4003928a000a2b9c57300051bee3d5800285170a2c00143a38746000a302c6050005141628280028deb350c001446f88de000a30ec61d00051b165e6800289a7134c00146bf9986000a181c303000516e62dc80028d5b31e4001467595a2000a2cbc597000519ce52680028cdb2b7c00146698d7e000a2ddc5bb00050e962ad83a480b7016c00140e781ce000a30fc7550005186e36280028c1b156c561437b86f6000a234c4690005120624080028c1333b400146079562000a235c46b0005180e49a8002810b0214001457f8afe000a08dc11b000517fe37d80028bfb277c00145798af2000a2fccc5b0005172643680028b7f2044001459d9732000a2cdcc6d0005166660880028b2b1cd4001459394da000a2bdcc91000515de59b80028aeb2f14001457197be000a2b6cb61000515ae61780028ad330b40014567975a000a2b2ca09000514f65a180028a732d4c00145359642000a299c8730005025604a80028a5b19a400144f794c2000a0ffc1ff000507de0fb800283e707cc00141fd83fa000a210c421000512fe2ff80028973181c00144a78c06000a239c5f90005108e2b4800287d714d400141f983f2000a1f0c66d00050f2e33980028793166c00143b98b3a000a1d7c67500050d1e2ca80028657166400142038ab6080a192c55b0c110c362bd8002860315d400142df8aee000a16cc57100050a562ad897a851b17f400142658ada000a104c565000506de2b5800282fb159c00141558a66000a0a8c52d000504ae2ad842281e7156c30640d19302000a03bc593000501d63b6832e80a30b141af8846809f0e1c1f7404d87e60fc414e8326801b0034557804e8097074c29786ac802f162c30d4015819a314a006c017001a) (q (ReplayFast.packedGroup 6 0x2340018907001622b41bb80950f420c8c463862511be0a741f9875f040e02d44af80f90272256a07cc1c90bb6168412982770c5102d6427808d123a24dc1cf8353191a253c103885303ee04e4296895a812b22b407c81c703721f844278003120e0ddc005862511be0b041c3808d016a025446381ab06661d5c4d68ae3129e125c004830701c21d744d089ed0392256c14e820706de257c2d2814d04ae16f42f085cf077604e4159811b09f6258a0a6c8ad00d6093c3a7862912c617bc0ef40f9811a02d404a88c700120e1c0018907115a0ddc005862511be0b04427829d04a616f410287e50fe226b43b0867f060e03e44df413986a60024160868d0cfa07b42c581218b0208f205ac3870006241c45683770016189446f82c1011a1a3414e822d04ea1d7c1fb8323118e0d4c1978771133226fc0628120801722b400189070016231c06d8b14812b22b4001890706ee0c8c58a8125177230a2005c8ad0006241c14e808d012a1dc43b689990fca26fc10280c50272002a04ac8ad0006241c14e80b5012a04e61f28120812b0aec046835300121a3442788ad0006241c1bb891d1042002c10287e50fe21d842d789bf066603340d5809512b606bc380867d0cfe0dbc2c0853f1246130c4af85990fb2327415984c70919002e005809512b5002e15d808d06a6002409288ad0006241c14e8937123a20842e185c70b82257c36e896303da27b400588df0642264c282400b8012002c0f2879a816b0aec04683530d1a22b4001890706ee049414e8937123a03144df89c113321fac10285bd08a62ccc0b081950272096c12b81b9039208b43f0895b065e04a405a85c1029a133461c4195818a023400488ad0006241c1bb8125053a24dc48e83ed0642237c48a867d1246261c64d895b06de132c2c0895f08ea258a0b0c453057602341a9868d024a24dc48e8387065e0cc42d584cd09cd048615d808d06a61a341c388ad06ee0514035813f020e05843448331011e16f43b882751332094c0d5833280170aec1a9868d00120bf44e081210fca26b43b689ed0015045666b8721027d035e2c0895f01872d9c4ad40038006213a04fc73d0cf9000e1e688ad0006027c4ad80d7037207140e387e1118e030c00481950cfe19f449185810ae9035e1e68003115a035c4638009013e256c08a836b043d04561e68003115a06c44af82a101ae231c004809f12b6327408a80c3043f065433f867d124615f42c0848f084211ac3fa40c3915a082c06187e0832b237c04683590012345c0b4c0fb0cfd0456456806d01b22ccc12885b305660afc0a18ce9022a065206bc8ad06fa036c40980d702d106c604f895b000622b42c5836f118e0df45bf8318813f000c04ac8ad039210442d185550ca214c464d84a280cb08e42e98258800f2d9c4564003915a001c4638003071a256c4298b6712bd000e4388007118e032c046835b1796081c49b891d1042000c46f89151552267c491839307222664247877f0fd613dc1ec817901c2263404b8b1c8007001c46388ad03f2000c47a85ff012a01940e387e101e232cc4a74095896e258c48a86bd124615f404a406583f2001c4638009115a038403280530772089414f82910cfe2f54491406590e2001c46380cb011a0d6c5e58b0b01fe18ec392898f13721a942de8523013d000e0fc8871000e231c0658009179622b44368a87122a157c14089230afa00dc001857508ea1f82003c3cd115a07140038065043e237c161831f075e07e44398c4f07d606c210fc065000e258c45681c5011a21c41ad8bcb18e20a5c2de809f8ae6256a032c00712c622b40e2808d10e20d6c5e5806511be13946388297189e2c0c2de895b195a087c5534065800e258c32d88ad038a21c4161831f10e6313c47a8bd90cfe1dec49189ed17c2232c4af4007915a071404f800709ca0b0c18f867110e607c423b87a4800f22b40e2808d10e20d6c5e582c506ca2c0c34e80c5195a08d45c08345070e0f0408383d5053e1df4128800700ca04b2272c8df0cba0234438835b179624dc48e88f51a2e1a3416089bd15921dec3be876d13720cbc35385f50cfa285c2d584e50b02110204fc08d115a24dc48e882107c21b1447a88e3013e237a471c3e1115a0714161831f03f21ab4439847799be1b440308476847f054411f48d785860c7c17a48c3875e33c244ac2c3063a0bd230ec1bb03e60f24650447587d607cc30e440987c207f460c413b88a2102409d847490e732b417a479383fa06a2396c323147d1bee2d1872c8deb1ed424f4535912219845358343168e15f45d48151024614d2339c1f906420aac59487530a0918566108d188a7b14c420242e785ce180468882b28a130f8414686ca87c7054432b420586a6265a0f3c80b094105ae1028169858e0b243f041238dea0354339408d82d625840b488c70246241c1ba86930d2a0acc0f3808d1122164434883c78d7a258a0f3c95f17de2ce20b5c08d1122048c483896103ce2fbc2c88169118e0dd40b58c05063329ac46f41e782d2231c4b0812313ca241a0b5c8ad011a22440b488c7195a0b1c4b08123120e0dd453a816b12be0c742c888df0c2a28341f18b8111ea079c1f5881912461a0a091c169118e2584456837f011a22441e685090a7a258c3488a3d02461a0c491866f091e0c644ad8b8d168e) (ReplayFast.packedGroup 6 0x5663708002829b1b5c00141398dbe000a099c18d000504a63728002800f1b543708006802f0a2400b40bd801228c401380bd02aa04a4099893a8253174408840bd817a222c0048129171e24ea099c009017a2e3c4454129817a222c01382d502a204a429984110222048452785930bca1a54248803d128607642c8859714d62362094c5e30ae1048600e801b00261de207ccb0f109102f648a8027077221242618933079610842478a0713ea1e2407180bd08d61de207ac64d0d261a5466240ef8796108416f40c7839215ca013c009004e264c49d4027804e214c4a140b5898a05fc5f940a58542229a013c027109101ce1ca8072804f00240138b0f0005009e45489870255002e06c864d190e10642514007800e2164145891500162eac428400b8006261c4bf40078a2a000e00180a517520f1c013895f000e0a3400180a51752002c19580b5118e1a0c29a88df0ad2109a005c007004e257c05a88c7195a031c4b1828d001615ac46f40c7800602945d486bc816b02940018ba90abd0296003802712be180c45640818032004406f4027800622444568027120e02044638371016a000c4488081118e009c48388ad06e232b40df8c0b014902d660280a58f96237a04ac0dd16ed02362e1858d0366092a013c0031122029446f8027012a22b40208cb512c6091c4ad4027811a02d447a834f0d1a000c4488937123a20844388027118e213c5a5877d13721cac5a3895b17da14ca013c34f004e1df4141816f035a1fc40bc40279372009a05ac0a511be0b2c1e6860f00062244456808d0d461bc461e8b7306862d1c46389630cb2197c02083650d3a0ef4366894f068215d450240a580061f2c4484095987a231a040c003187a2242005c0030a69001e0018a32800b0a7c148808e8007000c483800512be001c4ad8ad7149628d44918661010a237a003c00512be22b400189070392168c00388c70abe16142994007915a072458a832314f231bc0b54005811a025447a8081035622b40e288c706661d744d080090372071c3f0800712b602d400189070dba002c438829d0b4a0294063856d000a18a43188681011e17ec23d892301de0acc3378494814b2afc50c861e8103001c4ad80b50006241c36e809511ea002c43888ad053a02940408323118e213c0048af90eae26c42d280610912187c31782250b0214a42b04081814a020404187e6814b02d445680a5000e256c00189070dba025447a800b10e21d3c06188c7018f22b42e785e105661a6c36e874f0a1214a42c0865d0b7a213c57c875d1342150c340840712462bec65e8268814b001c4ad80b50006241c456829d0ada029432c866f117d02962d280a481870a741b889b2814b02d400189070dba0254456829d000a18a431885fb014a030c23d82b2814b0294055825503420892061c69b09f902d645680c7018602d446380c70c1e258c0058871011a025447a820701ea237c33282c106aa1a3435e812103d903d606389630006241c35e85810ce5035e1b881da818f258c0058871011a025447a895f016a231c06387f10ec226fc065884e818f02340058871012a23d40048355115a081465c85bd12b6072450b8572816b22b4001890706e20c8c3d580b386e207143964095915a000c483829d06c202542ff81b9046a0b44059825312c6198c456867d14961604425895e812b000c48388ad06c2025446383230f5502560018907115a0d840058095016a0e9c19080c7032605640ab8a82818f000c48388ad06c20c8414e83a707de0b2c33a8b6f0016020c05380c712c61b7455d8847064a03045cb40c7811a22b435186b50dd22a8c2d6895a816b025446f808d001621c41ae884f01960ae40b689150abe248c2be848f01ae13dc21080e102b22c2c0c9805319ed02560018907115a0d840058871053a023448e8821018e2d541f9884f12c60e1c1d383ab0196237c04880b5012a257a063c08d001621c41ae80090006241c4568361053a031c1f6884f0642032c46f899f122a0ae43ab89230abe26b4247857d01ae0f2c27b842101c2278c07a830905a607841a0864b05bd035e456885301ad038e1e5842113ed031e0058871115a000c483829d011a1a8c1c383ad074e0eac4b186e9016b237c046835d0012213c065899f0abe1d842be848915290256343835d0012267c48f8757133227b43f586bb0d7217d435281530b89002e0018907001623d404a88ad04160ddc3af83a9022e04cc3b987e0812b22b4105890706ee326c59582bf0fc1002e4568003120e0ddc14e800b012a1e841f983230ebe231c05a8963018e257c071885303ee12e42bc40e38006241c00588ad06ee189446f884f0cd6253a063c0b512c6000c48388ad06ee002c04a87a10646231c046829d07e61d7c30080c70fca169431485bd0409031e00580b512c6000c48388ad06ee0a7404a83f30ebe156c04687a10646231c1a9862511be19840c1816d05821a344278125123a20844d6876d01c603e41168233025204e44a789230a02039425e84c70d360c2406680c70b7e07a437c4139915a19bc27d82b305ce087464e40f9936226b44568003120e0a741bb800b012a0fcc3af80f912b602d44b186010ab6189446f87a10cc20234160868d0aca09fc2c0852903c208443ec85630612327412984ad0b9e253c27d82b2816b))) (q (q (ReplayFast.packedGroup 6 0x23a219cb5d1825108e1ca80fa881b0844125427584ea023a05ac5a501690ff633781950d990f3e22983ce822b1a8408c8114879f16a413241518d6a01da03ec85900ef048c4f58b3f07fa048c4f583cf02a201dc33f86590012197c56388d112b20b0c29684210b3210340fe8cf500fa328c5e387a287fb048c4f58b94853f05840c78187053d048e1fe84c3098a081c5a3842316e61af42be80a582a210440918533006610844aa8603081a1e340528429892225f2211c419024630f446843fd968e0ff45a084c3098a106435e858f17260ea44a8441992b225d41d4c48f079610841d484b487fb130c26286590012196c56388d112b2123c21084b5043a1f1c0b286bf18d207f412285b506190ea619583a8879f16243068680878f03a426284c303ca25643558233091e173410e8cc4865b0f8419643a389d20e461e5848f063108de11b85d504a509be2be858904dd059635f83a2813f269c0b24017802e027a1c5c0170a25000600b800082f3005c0bc4297802e0a5a0b8c01702e10c9600b898c83c7005c0f142e5802e0f3a159c0170e3d0ac600b8c3a8533005c5e94265802e110211fc01709cd085e00b876e8407005c3cb407f802e01fa0ebc0170e1105de00b879082cb005c37f41218336080a08fc18d043d03e604582b0817b049406f40a5803a2f6a044c3f107ee0ec43aa407d89aa188a03dc2950cf501e60e68a1a80e7061c047405183d2063c125402783ca10a200bc027002e251c21e843b086a01f403d807908ca01cc32c86330012196c32e865f0cc223044a58a9711b2123c020880309c610842ba84b5109228142628177111a143c480835500a223ba039c0f9004f01cc013813902c2252c4a181d70d79009e00b894700e610f421d843500fa01ec03c846708c22404013894b02de250c15988c103ae0224319865d0cbe198454b88d9091e0b0c020849d100602941ad86a912750296247860502a21852044c073004e252c0b7894303ae19f2013c901002e01cc35a86eb0d7a15f400b865b07fa1fec38a87f713721ff43b089ed128e119423180891182009c1ac8a450b7a08fc49d858f10be1504453888b0c7e0ae415d82e30542236447780c503f217fc2bf84a507d200dc3bc824501de047c499881b01c212c2044c6bd087a10ec21a807d00f601e4044888b0b1e0e2c612408993d61af421e843b086a01f403d80791092130c54b848f0112127c18f848f05ca038c40085811275022621e807900fa01ec21a843b002e196c1fe894713d621242618a97091e1af43fe8783093e037406a80db0ef2200c163817506b620041ea83d912760e1c1ca82810b02141446c407382ca01cc04488c1004e0acc4a1832b075224cc05e867e81130c9449d83910afa075c2c785811286222c0f2808908e60294317408983ca0594044862f1a620a640d88121048a10ca044c08903ca059413284bf08460484219824509ae13540d88a2b0cae1f1c17287e882430594030808f02ba087a044c1e502ca022421484310816085c25f8473011e06c409042178c5e085c18043a983ca08742108599048a10a21c8c16500e619f2192c3911286075c4c3832487230594208859f0f1a0e440908a1508190e4626a849c80e710f421d843500fa01ec03c865b0cbe01cc4a5438b8b12048a0b2c165068b07941194343831a08ca091c347024505964a181d702ca0c963de893283af075c2c5893a83af16142be82b31182048e09184110a6610bc21481cd03ae33ea159c43d087610d403e807b00f2009c2af85910b16222c61285330392229a088c34702a204420b2c943091e05944a5865b0d7a285c15983cb09690c6621084b4856716142104165891e1b0433782b30d9a1b240b2827d011e0b9e11e80af04650ace34c869b04e6048200bc017056610f421d843500fa01ec03c8bab130e3092159c0171266199c51d8933002e009c46082e7002e0e2c2c28683017b130c42440b583ca18c2039c195152d005e00b80bd1181005e1598901087a10ec21a807d00f601e4233846100e60c642be832b07720d1c4a1888b1276005c3eb87b30cfa1af432f894b152e10844e48849016a0652039c2b31202119423183cb07c20ebc499894b11b201cc1ca87fd0ff61dac38a8ba710910c66192893306321c4c42443258842123c24f80dd01aa038c23583fe8633252c4248319029a0b9e173837f114d0c6621e843b086a01f403d8079098a19fc6718661152e2364210848f08d61f1a184c24509410ace15980bd11820dd4173c0f50d5d0ace09482b3098a2122159c6e312860acc1e68c1f17e10ace05e88c106ea10f421d843500fa01ec03c85910b16222c6128acf039a29040a882c90df61de214fc08f0e1a12fc317429786b61c5a145c39f16e9099e3478266829f1a3c0a74283888a32ba06bc31d01ad077e33281de84ff19943cd400d86420032134c5070dd1096628386ec8327141c0c942578a0e1bba12ac5070a05093e283850080071474001424b8a42000a11ec51f000508ce28d8002843f1494001418f831e000a0c2c1850005061e0c38002843b13bc00142118916000a0fbc517000507a6243800283cb121400141db8a32000a0ecc4f9000506c62798002835b13c4001419589ea000a0c6c47f0005062e23c800282df1b6c001416b8316000a0b0c6e70005) (ReplayFast.packedGroup 6 0x16ea0d2c2c3091e19dc0d286570d261a541228c68834b2d441f5410b898a130c07a88ab091e19dc32b81a50bb2042c10e87e289a320ec16184d1098603d4455848f0cee2f043e344d1884e21f416184b7154a12c225bc49301aa0bd467c800e884f20ec103831f096e235c0dd80790932134426a842714c5135626881f9159634f2268c65d0cbe07e45d844b7863e037406a83ff096e196432e8ae5085f0ee421744b781aa037425b83fe899714c411344b7858603d440088af096e264c1d744b7863e2b944c9816482ff228c41d889d058622d425b831f097e132c3a18801115e134406280dd01aa0bbc1ff81f102fe1e6426188b71156196c33b8a3519be1fcc45944d1863e1bd2265c89d096e12fc18f838501b6235c3da81bb0fe912fe18f8a4309122d3225bc8a3116a20ec43e84b710ba011403b8671097e32cc45544bf891e065425a8b47084112de43e883b113a010403b44b190ce1a02256c16f0a11128e2cb87c70f121e5441d889d0aea125e2e588aa819f0554067449591d621f2245c80b094912264f880dd0f29121e0b08601086a11fc3a786c7081912162d1822a88f704e423d447f82c211ee21a83f488f31d4c1ee81ca88ef19543238493091e34cc18a44758b4621942a9842913a63122039c12908ea01cc1fa4475831e04a41fa44678f12319424f44659622208a0afc15f09b50ec619083b10ea61ec4593424d8542058419a824d0c610486188831502420eba223c9931191106e1b780a485230a44481407b8cba01ea01fc03f0e1d100e295886287830d8c40642138a2a21520f4c48f0cde096a0dec1bd044d029642a8009014a225c1e0867d0cfe130c4aa848f079610840f484470bf2084c29943c190aa00241c689670cfe130c66042e1844e0ad6328897c814b2d1c10382b510aa002433e867f0afa130c05242b5801220420e7c493080502ae0de81cf003d019636486cd0da20f0413e8d2080870dac20d806d008633a403280130bce0b843a4873301560ad220cc41912a9118e2498413080507a62be8295144210bc21083cb09ee12d40b3817301de167413d808f00c210c441581e8885f0fac0f980ee84b3078407082588833198433f84c310a9105e0f2821e878f124c2e440c9908220dc0648c848703210c1918838851f073c37d41d783ae0a3a006c321025200341aa81870f620fba19ac32105560cd40b083ee866b05841aa4305864207e4461425980122bf2113c5a313dd00be01782271a3a25da00cc0190f8d089e566802f063e21641828227079a235c06e80d507fe09644b583350cee32cc4ac4259805e0c1442c88d701ba03541ff81f101b621ec0ba80c5063e089c1a482c302fe130c4ac86770f4a337c1c387c507aa25d43be85c314a628d20bfc17505860c7c0bf877f08c20e1c3ba867482ff0b0c39381010d0603842c085b8820b19dc3a98b4f0f0100be182817f0d46041442c83cd158e0964375860f0cfa19fc2618419116e2d9c017436787120b045844305860a24420bfc8e910b225dc1e38911082e25640bf838115d210ba0bfc977020a05fc5fe841712b221641e3891111d211940b6817510f60d9c47f8b9b135e118a1b3c0db19620d9c663446592ee04140bf8bfd082e256442c83c7122223a4232846311fe260c5f4897702fe2164082841712b22ff42618ad688c7130c1c48ac9116e21ec06d89dd0a9e25aa0bfc977078e244442c817f11d2041420b8959085e095c56385d708c5119642c88e9020a25dc1e38911082e256421780e509862b1c3bd877f135a1c9c5cd810108aa23fc062896b058a1c0a217c369085e23fc3bd89ad1735105e4bb841708ca2d74247849f05d62f9c45b446592ee2b1c42c810511d2118e22a896a885f0d241b48aee882f21641e38911020a23a4113842f070223fc43d838905822b243bd89ad082e25ac5638455971a19fc2628bfc882f23a442c8ae310610f1e1918375044d0416082830586462bdc113c9f11486331c20b87a2820b2b1c47488591222041411388ff058a2bd45ad84c3060a20044ac82ed01b6035406e896b091e038c1ff8b8d12ea22dc15081cb046a295a113c859044e25dc07486af05d60f1a113c859044e21ec06d83c78cfe0c16261849f091e2562113c34f08a9041648888591a5a23fc231897718fa21ec0ba810511d2216424787b512b20314261871c820b2444231897701d21abc63e887b1a5a23fc56388e9093e0314177885902ea0b041c48ac90ef61dfc4d6872717360c144ac81e1078e041434180530afa089a1e3c859078e261c4ba8b8d12d5118e4748d2d11fe22ec22a887b01b61bd222ac68d07122164497883302ea2b244de823f024d10be1b48cc9144500be2c0896a805b00bc01682e286cf0d9c59542ad886211542174169801205a212ec25d0649009e2d2802682d705ac04741cb855a072a1aac753031e0032145c2c10d1e0a2c198874109a21e142754275838a0c7c0fc83c90542088a11fc3890cc20b04346877b0efa1db44dc832f047e1a9c50b8a6b0b56114c2c08264847f0d542fa41278cc20b04346834f071219f4000867f07161d944d687f10e321dec353832f06620f5422984cd0b561434093823e84b7065425a425384b6094c051815b82b609d2230c35b158911062618682887b196c592443b8e7218b221ac187031e)) (q (ReplayFast.packedGroup 6 0x9a176c5ad00ad009e095897f004d0ace221805685630db400742ad86fe003a152c6830afa27ac468867f0cba197c330862111720e4467f84fb0ace11ac2ba8bbb048a1f5440b82ac853b177c007429b8876003a138c5a1157109b61f0869107c5081606c80d30f59074e0e9800e838313744cc87eb0eae1db44d682b90d0e0e7c1a982fd040a009427082b2803b0704007401b803a004c00d840084b30fac202424f84b20b7a120c1c9001d08fe0f2816f046508365b6800e83f731a43378195029a2724212823283cf123c27b80e313c62a0462c834083bb079c46884c303ba23120f3c4c3118a13143378195139233fc32e8987088d07764c388c90cb6130c46284c5146a23345d583a883470a94007419d86c2003a0cdc4e30a21064e39c81dc82d7138c0b541858da20c4a0b5c17b13f1058e58a800e82770de40074137853a003a091caf910f1003634b800d024319e4007400d83461b8c190869704e20c143068295001a1e2c0d3867b059625fc2478cfc82171aac3498695089d04165ae8bf681f306140b540798bca003e03c800e81db058c1274099882603742504083891e0f2c2c1400f8132003c44f8083115e2e3445986610177264c1d440999156003c44f8661013219fa041c83b001e227c33089871a7901e60078079113d0006330838905821dec4d683070efa26e43b6868d069e000419886a50d4e052c05d823f099a114c158407983d620ea02dc97f0cfd016629882d10cad008613683ee801f016c44e810b026e003c604807910fa0ebc2c486590cf6016c44e810b026e003c604867701d9003e09b805b113a042c18e80590042003c0cd82ef010603b64558099898620ea041c48f0cee2e240f3400f8042042c02d889d001e04dc18e889501ba035441d8795098a07f40fd847f149622ca010c07910fa00845be405980b62274085831d180a302c0cd8488804301e443e800f0216016c44e8373063a00844f588b7174a1b745bc819311d6187a010c07910fa003c09b805b113a042c18e847f11d607fa007c07910fa04dc085805b113a0c74161800f11661c345bd88ab0cbe008444a80dd01aa20ec3ca84c309a9008609b805b113a0b0c085831d001e22cc3868b7b1156197c14d807910fa0484076883b154a130c258400f850201e443e81370216016c44e831d0586183c2c880f9010622bc08281ab001e048c602834906ea0d7c45a88a10b861a3462386a515ce0ebc3f887eb0fda0c4c0ce871b141e1c440f08795168a0904106802108a2026402c813a824704dc085805b113a0c741778489033a066c33b80f70621041603c887d0b22016c44e810b112a037406a883b0f2a2b5c4da84090245020e03c887d0b22016c44e841101062a944da85328107124c06a84a080f3042c02d889d058604dc356865d10760c741e68083020a22ac261867b16d2160451388af00f2152c2658ccd01aa1e52041c05b113a042c18e82a900c2020c45780790909020e08582a90106016c44e84bf06ea22d41af88a10d1a0b0c09b86ad0cba0d2441d831d0b0219ec26284c308f611fc45588b71166123c33b872b0b0e1f9209bc05b113a042c1d988b70d7a04dc1ee846f0ea60ecc16180731002072c14a413780b6227425f846e80b70bb402d846f116e042c0048073142e22cc23c833480e707e41dc83b080b70bb445b810b05aa0f3402d88b3066622d400383fd144e0c8409b883b07ea11dc682807308ce29421fec05b11660ccc45a80070866109c457433380b60bb445b833307fa042c1e68a27116620ec2de8d05016b058405a43fd85da11ba199c2ed116e016c1fe857d090e228410287f10ec20ccc0d5846f1166042c1e68a27064220ec1118d0503ea11fa243c8b71166042c1e689eb08de289c190883b1a0a130c23f88ab0cee33aa237c87d00ee20ea19ac10b066a341441d43fd85da1af445b405b85da22dc004810b0cfa2dcc50b858b10fa0ebc0fc88af0642016c18943d3859a21a2176c10b07660bb445983d307fa193c23743fd821620ec1d9891509861314455813907f911be085832110a619d21e9c2ed10fa30f445942ed85da042c1e98bb70dba183c1d98009079a11bc45784970a1229945a3867f10fa289c190898712fe121a24bc0090c9628c4141446f82160e34304864b08de109e37b887c87a71b7434c8bb2861310d420b42ed82161b7433883b300121a6c36681ad09f628ec455426b800e1eba131c1e1174207e20e1c16f0a7106f6135826307a506961c683a8833f14c40de410b9076042c28a819f115e261c24b419f80120dbc459867d0cfe160426183a9115505fe24784930c8e0b0c18f8c0f05ea2b94033410b82fe042c32d865d0cbe22dc4558691091e128a085c89d02fe109c43e883b0216069417681c3033e0ebc33b8589088222aa0e1c64d0d261a54184419f913a05fc213887d034a12dc0e188af0b1e067c41d82c30cae123c5ab88aa896f22740bf810b034a0bb4231c7c708c612920d2c89d1076069433f84c31156123c3e341a5913a05fc085883b0586069426284c301ea22ac4c38c69091e19dc205849f0cae0bac29b86af0d6205642f6449583fa0fac19580ee834b22740bf842710fa069429984b0834b05fc44e84270929042e213887d10760b0c56c84b709a20bd451180dd07fe042c0d284d596a2) (ReplayFast.packedGroup 6 0xc7c0bf8855008a0ab44b941a9838a003a03ac90d014a2334118887711f60d341038075035225d432d868f071e21540ba8ac90ef605fc4d689ed063e1aec47284e906ce22c44aa8967056e20020d4c10312e602944668207125220b40bf831f04c505fe52189f114ce08d2081c691029a1aba03ac90d014a2334118887711f60d3403a831f05d60ba442a88e502ea19840bf8a0704ba25d44aa8bfd09862e6c07283d104e61da4140872902061a04029857d052a08940f9846282ff243447d8207125220b41444075921a0294466823110ee23ec1038929105a21540bf837f038a25cc346801711ca0b0c46b80dd01aa299c0f88259035208b412182230afa01d41c3838f0f4a19c44ba4075869a2b2433e877b0c6e01d212cc53104b20a7e32e881e852314dc3974289802e25ca0bfc90d046223ec1c2817f11ca09744ba828903f62552144c23110ee05d405288cd09862e6c07287690e52040406286f484e71f0447d88e517fe06b43f1849113c61b041b3895484bb08c443b8175069a081c458896706ce33020bfc231070a0294466817f0cb609720bfc2c312ea2ff434886710f8205fc32b85b104e617b4444845914ce31a4572427382fe152c1e98a6684bb029446686b504ba299c17786690996207a12ec0a50dea2332118c125014a233437e825d0461098e00b88e480d701ac007425d814a233418f88e5014a233406d8a070831094663a800e84730294466423184621d2a11acb6305f108c64f88b6284572d743bb42298462003a104c251001d0806324800e838f071c00741ff83ba20f20fec0990f5907863df800e83972d745de86b0836f0dc400741ab86ee003a0a3c79d001d048611c800e81db0d0419f85b7047603b4369410d801e29d442a8b5d10a2162c3488146801b003c0db8843001a29d442a400d801a308c02fc0110cf900360db800d10862d74090400d836e210c006884106420194428810d10b21a3c0d587530f4a072c0ff81e103ea1e1c3ee805f082607f442a82ab0dc616941fa822b08ee00f425041fd83fa2e8c4bf87c3091e2f543fc8a7e83ff1d4c19087a506260c4432a82cf0fba017c20981ff10aa07f44bf84a117aa003c01e829083ff0aac2d28cd083970044339808510aa25fc54241ab836e210c19082a900c206ac0fc83b9045106ae0db8843021a072c42a80610552003442088590d1e01944288321002207f44bf854d04e61ee43e781ab0b7a003c1bc86b0835717cc2c583bb0c2e06ac28582210d6e27a413141fd8b16004433d41cb8dc6072c339410d836e0432006c363001906de00881b70cfa009c42c869103fa21542c2858b03f2214429983c708d107f601388590d221b540fe88510b0216542bd886f0da107f6013874710b106de0138859107219f4611858f0b1221542408850830b1d4c1f7406580ca0534094885902fb009c42141478d7a2162032c065028e055609d86b2828f019409d85f10d5d01960328843004e03a435581358baa003a032c843004e03a435586af1086009c074885900ca06b4176862680cb210c0138859047a08cc17384570c4e019432384db02ae04d40c8411b83ca0cac14f401785820e241a7868d00020f54100809b002e0cbc0a3825c802f19843b8876d0ece1f9400b40f194ea003a054c5e1001d0286153800e80c705bc0ca832c80231974004883d0cbe213400883eb18f6281a008c65d0cb621640088855051a197c426805d86561672009c2c3063e2a3400740118cbe213432d88590cba19642108063002203c40ff80a90c9619440aa81b702fa046c27f84fb011e004c02e840f0141046e08d830f0da502a6054865d001220f432f884d05862062054c65d00c6004407881ff0cb6216432f884d0842193434c869b0026103c05484ff011e017423e842a8153196432e865f06322132050c47d0859018e32c865d001220f432d88590cbe21340c2883908420b0c17f85750fba0964204846b03fa0c3442183470bde0a2442880a10c32018c3e840a184b2170c16f406385fe196432e8009107a196c42c865f109a061441c85750fba1024421842103fa096418685ef08d60d1c428800f058606fc0d4823510820a2431a89b90602082403180a101520c1c42b8c2107410c1e1a78b06860321442038a4705bf215c34888188413196c42c865d0cb2197c426842103fa0c3425c837b001220f4161842b0412166c5ea847d1842189a104c6c7072103c610480f10fb9082632e865f0aea2132078c009107a197c426865d0cb21084078830d0ca20262078c0f10cb2197432d88590cbe2134210837b041212e418086d10d8e0b7c52f862685bf017432e865f109a108416f4301801220f4161865906362f5402e8c210c4e0b7e23e840f085503c632c865d001220f432d88590cbe2134210837b05860b7c1808651097203c43ee830706362f5419984fb11b6189a199c65d0842196425a430788421b1c25a40f181e2328c363882883a30744007418588420b0c18f81f9085e0ee40c286431596325430587dc85ff197c426865d05fe21542c58c231676214217fc65f109a1974210865b10b219742bb84d310a2163c41c42fd8b9a17742274027804e27aa176c5e9001d09ce1398bb480af0bfc007404b8096003a013c0570cb6009c159c98b1071009e176885100ae0acc42a841118d2)))) (q (q (ReplayFast.packedGroup 6 0x5a4470430580120b543078a170cfa0564154857518c20ffa181c195072105a60b489088517193c576426b8692001c135834b164509fe0db8137041109c624f8c5904e105160a283d684cf1fac5c141fd82c20a7a037c40b00dd077e24a848f0aea07f20d0cd0510a101be0378c54830301bc1eb414f830204dc0d08208804b0e7c0128a91029e099c0ef827f09521574145418b8466062c22742a192fa261c00e865109260a843e942ff898623dc4c388f285fb07fc56b42e183fe0a92154c2390b22162c2c288c9112610bc00481598cfe19f4261858b12a1042e1548159088a0a7408542a982b20bf407a86aa852f16042c4889281572d1c44c40438156010a118c0091819071e0e3823081b7036c1eb404190721314020822d93d600ba020c83911320104442831d03d62202020c839079a0114194804107ad07a61548297055a216c44c81e9045a118441c4249955e2202116c1e911321a3417f82e10692201c443877b00021db4440867f13d60b0c31b865d0cbe00bc197888f045a123c0ca8b650f8e1afc24c879283d30b8454c838f005e0bfc17081e9049219fa17fc85b055a0bfc44c42e185c20ab444c42e190b60bfc170865b0603197c017888f049207a217fc04510710b86170888f05fe0b7c00e8893146a02ec15b401d882210a400e42ff8cfa123c67c8893146a16041d482b685c3130c41c429780f6220a0e1c1e503850a160e787f482f30a14677817907260a5a01dc0d9007506ae09a844e80fb06ac1eb4077946a0ada017c07d10b201dc15b889b005e25ac12082e0805f00bc2a242ef84760ca413982de853f046c20b413382660f5a143c52b03660a1a127c1b907e508de248829e842b08dc10a824e84af193412b42eb83de1a1c35c843d09920f3a174c14d0d5509b6128826d05bf035406e83fe859b123c27b41e18316087a00ec01d03c1054e0a984ec805f00bc03e889a858303a415686ae80ef0b04468802f00ee226a160c915098625644c384c5098625641d4838d12d50afe0548be2856f007c44b42a9836e2212153c1d30352224a12bc49104ad0a7e326807b012a0a4c0e74271827a0bdc0e881ce822b045414f400f84e2003a0c9c193001d0936126800e820b041400742a39626003a11bc237001d0a86382800e853f2ab400740438086003a13ac275001d094e129800e812b02540074293905e003a148c383001d0016002800e8113022400740c38186003a063c0c7001d0a26303800e84e72ee4007426d8bfe003a131c61b001d0136026800e84bb0afc0074259882a003a043c087001d095e63f800e849f0a4400742438a4e003a09ec13d001d08ee66d800e846b120c007403b8076003a118cab7001d08ae5bf800e844b201400742198aa6003a105cb67001d07ce626800e83ab219400741cd8416003a01bc037001d072e61b800e83932e04007406980d2003a0dfcc3f001d06e63aa800e834f271400741819452003a0bfc243001d05ce149800e8207174c007406d80da003a037c06f001d04062f3800e81db173c00740e58372003a06bc1bf001d02ae0ea800e81030a8400740738546003a02cc36b001d00fe1be800e803f215400f805900e6243418288e5007e25cc118887701022334065835d122a29ac4cf84c30afa1d5c4aa89ad084210bc1e5848f09ee05cc127408180e608644864073803e0294466807311ca0c7c040407390aa0294466803f12e608c443b8059003e0bec330807312ea0e54230867f0ef6130c4f68955074610f2039c3e10d8a1e3a01fc85500b2007c01f890d060a23940f5801f007e0f04486403f803e1a5c42a8059046221dc0528175007e233418f82c506d2239403980ab17fa05941ca89550166031417b849f09262d8a059c0e50986040434187230afa12bc20e8302815701cc05288cd10aa00fc18f88e50cc2007c1b482c5079a016412b86b5015611544b340ab84da0734336849b05ed016602c88548103313c007405980b20a7a03dc365001d016600f823110ee0204162805902ea01ea040c00f039208c423a4059803e0b1402c807b921a0d7c5674059839a01644b9865d003e08c443b835b0302299c63a854b11ca1e3c4ba8c710b7a156203acaa7001d016600f869700ea25d405288cd06d201cc03d86c30102299c055853b00b212440e540ab9756259a040c01f014a0944466407b803e02944668cf300ea007c4ba80a5119a0da408184c5058a020403d80a5119a191466540818d2e0cfc2db80ed0476123c5ff81a713cd01d635a803f003e1a5c35180a5119a0c7c1b486b108da0a5440a4073803e1a5c69d800e807f007c05288cd06d205fa00fc03f119a084c00f403f843201d200fc1f311ca00fc0398655059a0b3c407801e80e701d40f988e5007e0204466855f0afa01cc67c8c49092602aa040c07503e6239410380d7001d00fe0f988e50102195401f849c810301d40f988e50102299c466855f0afa01cc4be86510eb2073a040c07504620204059800e83e701d40f988cd04330c8c0db817e83e708c443b821910aa0b540f98975122a08c42618955091e065423386c083e723ec160823110ee0d4416e875713da26b41cf8a91004a09e40708955091e13dc2af855d03bd0716115800e80e70c8414a80730ce901d64868075038a23944158aae838b08c443b80a5119a) (q (ReplayFast.packedGroup 6 0x1b6401740cf87c200ba063c69b005d02fe34c802e816f19bc01740b58ce200ba058c69d005d02be1ad816a814b039410a40198926006204bc92d052d02360d4827e81170b441494087855602d203cc00b011901b63a8825280d3002c53d4059858a08da02ac01f144100fe01f83d6808703e41eb40038006245200ac1ad005d000e00184c300a9000e0048b0f000602dc0218914800700bc001806900f2005400489eb06de19f426180a50b0202c2001c02f1a0a00bc00183d700f225a40a8806d1126259c0408059005e002c004822d071e19f42be81e5152a02bc3b080fd15fd01e607a800e80db000c1eb8151112605a402cc8f700b2073410281150f5a01b412e81c701f1000e0058097017e00bc4f58423098a130c4a880030c1e214c03c808709ae0e42001c8251242002c01787cd11ee022c4b4815111261a1c4a8848f11c219dc0ba80cb024a002416a896703ca16941d4808100060f643bd877d13da26e445281ef0bea0f3c2338b310d6d02fe04b8009016e25a43ad80430cfd02de348800e81630ea44ab4097922a130c262801506de029408581a512ad022e34b800e800700bc0ba80af0732002c0a887cd0d0e049400483cd04c20c940488093012e02c43f887fd03de17d45af85bd08a60f3c132862b0d6e169c07984e90116064400140b181961d8438587370b5e03fc098812d01d6137c51740af801600241ea80ad8f062a52043c0a500aa0b540568491093e1e2404380df017e0dbc10e8950810f0b5404387f4815b029402a82d500f20f5c6308285010f0aa42af40798f9a0dbc4a888e111ee123c33b82cb10a6033c66240558852021c15040438986010c15084c300f20152021c4c3008601e600a8957091e2eac05b4043808601e4043c1010206113a03cc4c300ab00244a8848f032a02dc11f881e808711142268429035a08fc2f5400f808601540078079122a131426181fb089101e602a829d0835003e0218055053a02941b78043001e01a6262822c801f00bc007804300aa0a740528079092201a451582050012285c0ac859701c501a603c849100160b544f584230986119c4708449043a12aa02ac29104b201a2021c009008601e414e87ba8087009c017873b010d003e0218055001e113c17686ab000e01a4043c8550abe162c2c28c23018e2142034c3d70a2a0ba4034802e801f015402183d7001e00bc01380698f9a100c17f89ea801f04d400482e900d2084c2fd8b0f000e0f342af857d10c209bc0588851001e20e2034c5150abe164441c855f0ec6162c428405585620a8c22781350d61010e034829080170d241ac835707ae002c02a869710ea010c034c1f303550156005835707ae0d2c13580a5020a0dbc47b4043839a021c06980d9089500ee0a6802e801705c41ab83d7079a0abc0e68359069205bc08a87df00da015416a825d0286010c05380af015a055c0e6816f022a1f7c005806d19d2048419d8337182e0524034803a82af0d5c1eb83cd055e07341ac834902de04543ef825d05aa01540b88043015a01b40bb8208808707340b781150fbe01b40a1825d02ae33a41e6808f0452071c0c98043060905de1ac835707ae0f3415781cd02de0d2408a848a82e30f34157835906ae0f5c1a481cd02de04543ef848f1a350456169811482df036406987de829308d41068d1280430c741618c0900420c5207dc05907ad02de1f0842104b5027e4f0867d0efa26e4583409b8d0e196c1ca802b0fe21ff417586a680570e543c187610ed628dc1ea899f14f6202452d809b016e00ac0a4825f032e027a05dc3950d0e196c51b8a7d0c221dea037cd05004d018e0b7802e806310a420881e50b3e28943c6801b056a0a0a016c0090d1a0aec1fd401580122c3c00a8915098602ea00ac35900120b5428a8915098600542de85c70b86170411c81e50cfa15f42c78581005a1fc43fe8047035e02040178687152a2d7c018839909922f92023c3a9111d00c60f281c30c5630cc017402d801219f42c0857d0a2a245426182d5002a170c11c802d0ade07942e085c70b7a0d643c187610b5e1a2c171852302ee03f41eb84c707b20a04315847300de113a016c99302e1005628a841b17560d6448a84c3002a1a14343868d005e018c25688f3070e0ef407d88dc802b2eac48a84c302e2183c1ac80090d4a19f43f8858f0f061d8418385af0d1600b40d787c9005e00c40de85f7087e0052018c3590d4a1fc43b0802d0b5e1a2c3f58a0f0e161e0c3f289ed0fde2eac00486b90d6e0e5c00a84cf0062011a0d7c081038505c61d4881c805b002431e8caa802b0d643c1817107aa0e1c3b085af1756002416a802d05b600540d78701091a011c01781b50d0a0dbc33f8239098a12b20dac6410d49011e00486870fb207b2016c3590f0605c41ec828107aa1d842d7870b0f921ea45d5800905aa18ec51a86a504721f943f587ef13da283c33f84c5038600bc1cc829909d6025c04986b70bee10e401640318f9216bc0048437087e0c3435c839707320a640b883d9012e024c016c047036a03340168030808f0ae415e83f9008e152416b80fe861b06f42fb4307922a130c0d2888e8177002448c8a35017624a2182c969119e22644ab858f09863142181c195005d05a6181835902d10c0e004838f005e19fc4298159098a0c0a0b4c3cd060a) (ReplayFast.packedGroup 6 0x44648c3d12ce07ec0f28139034618b407680a901c208ca03dc1390111002e005809a80a7000446480530a2a2142035c1570371014e00088c900a601ac484807d02720584428808b00f62382066c13706420fb203dc0011192259c221855f122a2e4c261807a811721444b3800111920bec429866b12a2123c1e584f713c606ba035c0011192014c00088c9121201f4099806b07e6068c09b80d880d7242400088c900fa01ac47083551126157c0398b9280d72424099806b082e259a035c001119200e44b489090266022c47b806b070e0d4c34682bb12422094307844310a219ac4a88083047a1af43ab84e9172626fc16d85af13ae033437940d992ce30f4449406b870e00e44b4800111920d4c34682bb00fa07cc03581bd028a041c062833117160b72045c909026601f400080fb01160eac1f981b9047e0b2c026408b80d606f40a28119022e036404587ac81f704cc07d86a10d3e151c0c081410672044c12740e1802a151a01cc03901af242404ac0011192014e0018850807300e409481a101a500e609d8155026a0bb4631854680431a54355400190a200044848021063a23840f58001121200841918053052e224c5c9816107522544261809513d600e204acb9307be27ac128405380022424010831d11c207ac000890900a6008418e88e10cc21a04000890900420c8c44984c3012a2542052c3f303ee18b2029c021000224241918893063a1d12010c001121206dc00089090042238460289f100a600f406b87ac80f7224c0428950804300044848021036e0a9c029402183d60084000890902c201ec09c4021800224240db8020812b2d1c1d4408981fa18bc688821102cd01ce2c4829e80732e4c2c4825101fa0832010c03900022424039802103d62382010c121016a0082039cd05007101660448183031206e40c240398002242402c8039037e0fdc4b38073026e07cc5b98892807300044848133086a063c0ad8151012a224c1538163011a01b401c845b00e102560008909168e046c03dc65b1682259a02cc3ef07e205cc21a405393e20be417880dd058e1eb200cc18f18bd00160a68312800300640d48001007e036c17b823510a1000600c81a900b223dc0008a5505860c7c46b80c505be21440f88175000a08840298991062e1e94070838701fe26ac5644005800a19f432c8cde8003016447b8019040e029449088250afa01d400088e080eb06a4161831f0456235c16f81f1042a08940bf8c4b19bd0006346835b002e00040bc858507161fc202cc0a506b600640d4807b012a0164136824304560ffc32e885111c205d402281270cfa0f542be82950f0602040f28a9500ea018c0c8849c824f0e1c0b24019814a224c00c813d06b6049c47b807b079a0b14177412791c22484412868d14aa2d1c1c581270fe22bc209ec3cd007e036c09e81df0f5a074460041df807e0f3400c82c905dd00660ef803f01b604f416182f703a200641ff41df90a202940228cb312a2077c129c65b0cba0816210820483bf2144659895111262d045a381df12cd094603182070afa0a5c0d3c1e501fa18ba052c1a712d2009c02b8967055a03a415182df10a20b1c139825704a2224c00980a511c2151c3308c63161e00ea128c85101d20a8c1e68207065202d432b85370a8e318c60a803a834f25a40d3846280af037c02b423f81f6044c1a0423782e205bc386801503ca18b407680a91775084e09080b502ed059e06780fd03e6059c1094165872a02c403d8164846b195411682c7059202641ff422d800608a60ee82a4842703f407581768393048409c83f4837702d409081b7004101de16581f508ca33aa037ca43192d009e013806f119e000c42b406f804e01bc07a8077001e232203bc10b048e08e2013c213004e01da0b2c1c904a1009e0378026816734140be4027855a08b4114810b003e03d40dd80c505be009c5218175063e23840598a6f11c102ce1ca816501662542116cbf901b606ee2318c5903760bda114c65b021628d400f40778426196c114806f02162e3c03b4229804e3414449865b02162a2a111c0db007e09c20e4c1c905bd084e10986bc842b06ec547421392d2162c2c080550cb619fc1098d0510ad084e1d488570986255a106c17102de1c3205bc303016e0652102c303016e27220fdcb4701f907ce0ab8151011d076e2d281e502c2282a0e7c063039d07661e481f90445073e05a8194832702d4090819282cf033c32580c7017e006c16c415f82ce057a0cbc2cd032e0e4208ec32b0239073619082ab0a09071e486810b121d070e05b830313b106f60358140836b03640e7419782ce065a0d7c42101c612d40ed813e835b03b414d41ab822a05da0c8c1e5082e1694119815d002a34c45828244824b04940c84071824a01c20a0c14107ad04fe09f83d68307060c1eb406b80d60f5a06cc0d907ad06260c483d6823304641eb411382260f5a08bc11707ad069635a8268832f1ad412a40f38d6a03ca017c6d3005d0656364802e83271b3401741778d9600ba0b8c6cf005d05be0ec802e827304e4017416b894e00ba0b4c3bf005d055e1db802e82a30ed4017414d878600ba0a4c3c5005d050e25c802e825b0eb40174121876600ba08ac601005d04162fd802e81fb0a3401740f98d8e00ba075c6dd005d037e36a802e81a7))) (q (q (ReplayFast.packedGroup 6 0xa401d807d003100ee002812106062d640f9818f0052055c3d88001027200ec51a801f00a6010c340403b87b604841818b5901f207cc0c78a350076007a01cc11503b500a60028139007e018401c8005027200fc0dd88cf001200a444c80010b1e013201fc02900722264000858f000a04e4031805102e202ac01f8143086a0122028c13900a207ca031c8e70cc201361818b5712ad010e2be858100f500e60028139008600e415b81a3009a018c0b88115020a10d40358193018e2f8c0c6824a80c7001409c81f3031e1032026c00500720adc016801502de04e421a81f7022a0a6c0d682be8073001409c8001061606ec01c40438052010c02680050272018c030c193017e031c09c818a809b001409c80290086018c0dd800100c210d402688cd022a01ca026c001000a00a4021806300c207dc21a8139024205bc0dc804d060606cc1ae80cb05c61d744d08d2f0986255408a811b17a20a6a030c13903760c0c310806080e704e4090823680c70004002813900c601cc0b88077086a08f203bcb47028501ce09c816f002a06e4035843503ee2e444728115053606b405487da80d70fd41f981b7064d018e00080050272055c0f9806311ca0144032c211002a03e405081ad0fb5018e0f9818f0272014433080618b1e0c0c34080538986105c4aa4043805200042c780050272010c0dd8c3d00e5010e000858f146a26d402140298052001409c8001107e04840dd883d06de21540298187086a045410981710c9a031c05f81f7093a189c22c829a80a700040028139037620f41b7802d10a90136099807d07e500a60148076809308f400a81e1182d00fe06780bf02d605da014c005000200a40db88390cc204e451a885503f6068c01d843502a205c4052801501da02a4313403b834604e41f98157007e07ca014c029107100b60028139082d00a6000803b000a1f2c01486f7027223340fd82368053163c3308139079a0e1c096815703e602440c7804d06ba0ae4143852b0eae1d74346802d135a1db438389a106620cbc0248a5b10120e6c084814b033201fc0f181d70e9a083c11780290111013646681fb042202840d6824b002a2eea01dc2fb007500fe10880a1035a092c00a862680770014099807d044604e4193804d00d60fda002c08f000a03a401d82c100ca003c1144005811e00140008079007e08b40298a350cba0ee403a8043840a2d6201fc08f000a08d4001807905c200ae06b803f0455001603c8001005620fc05a8043107a06a418f82c311ae001416f81f114e221ac66f8bd500c20802021c04306de014e00f80630175010e070801f00a616940f2808100c6010c08a862e8057023c33088570ffe21140008079040e00ac41e8b8d002e21044c9826c8057023c42b87ff108a01e41038001171a007c00b80631082157c2c080b103ca033c07e80b70056065439a841681af00fc06d823a819b025400f40b781fa0f24317409f971a20fa04dc231146902565ac8a34800b02d4002408f813601e40008843012a24345138063016e023c06b40958b1619f452580948137088c00088bd06de243403c8a270abe023e031857d0b02069a002c1f5000902262e0839c810703f4131407980f20004041806301120ada041c079010620e40008089056e02dc659888e81130c0451a40798002163c044807700f200ec04740798112020c04d800100f201dc2c782c1011f19f4659865d040a255a044c09b0106000404f808900c603fc42a40898002020c04d809f01ee02d407d81070112197407e808f010605dc0b880cd02de047c0508124820f000407fc58f0cfa32cc129895481f7000402fc58f00bd03de2c7833d016e2d6433e40d9972220fa04fc00101b203842c7835b013d03860088a3481b300045c6858f107e32cc33e825311b9033606380bf089d02ee0f280d90465023e0a68149011e08440668015017501e603c822d00ed01e62c780790472018c05b863880f301e417e40d9882e07940ae8125002a028c0668105089e0914054845c816f0c0c0e1848f068602dc22780c702be08f41738124816f02fc08280b681af110448240cd835a028422740bb839e05c406380bf02920a6c054844e8137022432e80958cbe08144824089971e0002041c083110a20e4001822310fd020e11180010b1e1bdc039883c80ef019442b407383ba1a0a029c063082d00e61b7887e80172e34000c001007225a4464805300161d6c428402b816205a40d5402581d60cac08e8d1102cd002e005802501ae01cc01280d710a200e44b4808900022324029835d024600ac4cc8267010d01ce19083a7033a033403b84348057259c00088c90016009406b88510012157c14a808502b1009600088c90112224c61e896701ae058403986bc80170224470800b0002232415c803912d21a1c029835d001200ac1038851097629ac55787571332130c4d6876d13da1fac4a8802503de23dc2de819d010e0a54041838703cd00ae04488e1001600044648893187a259c0b0807314d5002e01c896900022324029835d0012248441289090cfa00ac00580bb0fe2184c522408b8642022c09b81c88117048409c8321016a061c21a81f514a20c4c14582cf03260c0c07b4089812a242409c80890116076c08a830881170004464800912ce157c14a8851040a0562044c0d71126) (ReplayFast.packedGroup 6 0x2c10380250afa00a461e8013074a21545ab89548053004c61388cc801700a4009800b0056194424980bd005e00f443f80970abd007e5a38012800f06a401b801f0c8a192c329806705e90006000801312fe0e9433f4001800200c442b4001800e004c2478099140e0354000801f005a00c6009865d161d007e0d48030800f00a4003801f00261d6c016cb47107100a6004801d094a06d424e400f8c8a003a00fc9a30025003e3258653001e30aa003c007008a007c01f80290c8a192c32980331855006e0948040802f034c0204013801200d401680390026005c012803300350066122844f00260062000c53d0001007600e8000808b0904000404383a60002020c1c5000100fe0ea80008077012c00040398512000201bc19f000100d60888000806710a40004031844e0002017c28f000100b61a380008057117c000402984320002013c20b0001009601980008047261c000401f93de000200cc5570001005e0818000802b167c000401382020002008c5510001003e2978000801725f4000400988220002003c5a30001001601880018026002c00280070166002c0028001002213144bf8b2d0abe005441c4007801600140598013000a196c0008009001e04340a380071471002600580050cb60024000800f107e215c55082b90d0e0d742af884d03da15f42c0848f13da038c1f485fc8027005c002865b0002264c002865b00022e3c0058013000a0adc6828839107a058c30e8c7a8013002400bc005001e05f2004c009000a002c6828844801f003c0024009800a0024007cd05001500364bf8b688013007c00483af001a00241d7807d001600140128839026e0c840fc8059034a03440ec83c9039a00d407280e70ea60f943ee8317018206f2004c00901e2005a004c00b000a00940078857107e20e441e8009018a032401181c1138100260058aa1109a01f4005800500120ee40c1818907d220d407740178032005a005c00b004b00042c780168017002c009c001048e0012005c00b00020adc41c80170b0232cc023400b80260014005865b056e02040be81e50b4a00a40128027003e00ac136822311a60d6c0568460805708b40be4027804e001200fc01f000100a615b85a5000a002c0be8029000601d40ff89ea80530adc0058005004a05f4013c7131209009600083a9003f160400b400b856e058400280130d0e000432d800b010e076c1a285bd01da17bc27481fd01e61adc2c0827d0fee307c06189b903fe0d740f740178d7a0012009c2b70216001401381c71132042c42b810b003e239c00b88cf02c2068c00281e50016169404381db0196072c05480ed03fa087c11980f302da063c10e827b04ee255c09580370986004c218807107ce086c104401f82c20c840f285a5010e09340e587c5036208ca00bc1b7002d00562c08084802327ac002400b82c204cc20b4009832e002c1c84005800200140088c030011002e26c813e801300440058009000a005400c8adc802b131407581bb002a0922008c001003e2e3c3308010803f002c1e68009070206dc41c8163148631ea007c83901b6058a004c00903fe00ec005800903fe23b400740098012007c5878004803f007c2af883c804703144df80c8803f002c0008581001e006200bc32300de058a00ac1a9026e0c8c0db80c307ee04b40f9806d0146029c04685b3029d004e25e8c5d0692013a007c0fd03460092005c0150002005c005801f053a037c5d58082801700a400b8015000a0004005858b001e004c56e883e801f03a400782e0802f00540028029002e000c01188cf098a00ac00f81eb11ce29a413a402b802e00142628ad70001008e0148005002e08d40018015008a131401582a4802f215c0148015000a000401c8041003e160407e857d0102081c42287ff002e20f4004802d007e160407e857d005e16f42e085c70a8218ac034847113321fac01140178ffe2114103807504da20fc00b8840805b007c2c080fd001200b401fc83f03f215e402d402d8ffe211400f8207002e0324671884d07d200b2011c4e30cc219fc260835b1902008c10182170e621e9c01f87b7033613b40a98c57072627f201fc35b190226ec0bd84e30f061cdc5598c5707b20b940498131025e02e4087402f86b602bc01f87f10fde1e0c39b87b31566315c1c38261064a0d6c0bd84e3019e0274049819b026213a40628a81005d010600f855f107a169403a8988807f138c39f403980022e3451a8011802220fa014c015000a00044218039003e00a456e858104ea07ac46a40299086131401440398002001425988428053245445e4015802a22140028039000621fc262802900ae00ee00c8682807320e400ac0390052005402b88550052000404f80b5001900b607e805c80530014014802d110a2264001823510fe07a402082f3008a036a01cc00518060002016c0010052300c00240299072000402f80d90001005600086f71079001600a80e9000a04e40a340198002162c02a4015805200140458029002a007c002802d007210d200ac0150052001409c80010186026a00ac01500a2001200ac03f000a07cc09c8029007600641a480f9002a0c0c0ab8121070e00040db8043012a007c1088065014206b453b82791775010e0028121000203340ab81f30272084405081ad0c4d00fe00281f30272)) (q (ReplayFast.packedGroup 2 0x7401d82df180e0062000c001121a00140098001000e22142c48add1085001e00080271219000e262800305490006000801b0002005c00380230026003441340078012000400a80f50dc60a7420f80110042003a000c01f0002001c0f4827101ba035400e879e800f0c8c00340018026008c0958001000a) (ReplayFast.packedGroup 1 0x1c0098a4b0002001411c40018026292c009865d0472000401382b28003000c0098a4b0001001e02180090066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458078 : (runProg 6 (evenMask 217) (s2458078,get4 s2458078 0) p2458078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h76 h100 h106 h108 h110 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3896 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,Z964,(R u101 (R u65 Z1698 65) 101),Z2841⟩,⟨⟨(R u71 Z320 71),Z3982,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,Z2052,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R Z569 u28 28),Z4068,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1361,Z2430,Z3327⟩,⟨Z778,Z1545,(R u60 Z2649 60),Z3618⟩⟩,⟨⟨⟨Z35,Z3925,Z35,Z35⟩,Z1017,(R u100 Z1799 100),Z2894⟩,⟨⟨(R u71 Z361 71),(R Z4001 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1221,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3150 121)⟩,⟨⟨(R Z646 u69 69),Z4091,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1425,(R Z2485 u110 110),Z3427⟩,⟨(R u65 Z849 65),Z1568,Z2686,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3944 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1075 u69 69),(R u37 (R Z1888 u5 5) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z424 65),Z4023,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1248 57),(R u60 Z2229 60),Z3237⟩,⟨⟨(R Z702 u110 110),Z4123,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1496,Z2554,Z3505⟩,⟨Z897,Z1595,Z2758,Z3784⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3963,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z493,Z4044,Z493,Z493⟩,(R Z1313 u58 58),Z2343,Z3304⟩,⟨⟨(R u71 Z745 71),Z4151,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1528,Z2616,Z3570⟩,⟨Z917,Z1638,Z2795,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3900,(R u1 Z15 1),(R u1 Z15 1)⟩,Z977,(R (R Z1734 u36 36) u42 42),Z2855⟩,⟨⟨(R u71 Z328 71),Z3986,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1200,(R u100 Z2056 100),(R u57 Z3110 57)⟩,⟨⟨Z605,Z4073,Z605,Z605⟩,(R Z1365 u28 28),Z2439,Z3336⟩,⟨Z798,Z1554,(R u60 Z2656 60),Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,(R (R u100 Z1865 100) u108 108),Z2907⟩,⟨⟨(R u71 Z366 71),(R Z4007 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1225,Z2177,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z661,Z4095,Z661,Z661⟩,(R (R Z1445 u76 76) u124 124),(R u57 Z2490 57),Z3437⟩,⟨Z859,Z1581,(R u37 Z2703 37),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3949 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1117,(R u101 Z1896 101),(R u121 Z2938 121)⟩,⟨⟨Z446,Z4028,Z446,Z446⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3258⟩,⟨⟨(R u7 Z710 7),Z4129,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1500,(R Z2566 u58 58),Z3512⟩,⟨Z903,Z1603,(R Z2776 u22 22),Z3821⟩⟩,⟨⟨⟨Z285,Z3967,Z285,Z285⟩,(R u7 Z1148 7),(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z515,Z4049,Z515,Z515⟩,Z1325,Z2382,(R Z3311 u124 124)⟩,⟨⟨(R u71 Z751 71),Z4156,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1533,Z2632,Z3578⟩,⟨Z932,Z1645,Z2799,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,(R u106 (R u100 Z1752 100) 106),Z2860⟩,⟨⟨Z334,Z3992,Z334,Z334⟩,Z1209,(R u121 (R u106 Z2096 106) 121),(R u121 Z3132 121)⟩,⟨⟨Z626,Z4078,Z626,Z626⟩,Z1388,(R Z2459 u64 64),Z3382⟩,⟨(R Z805 u76 76),Z1558,(R u60 Z2665 60),Z3665⟩⟩,⟨⟨⟨Z61,Z3936,Z61,Z61⟩,Z1051,(R (R u100 Z1869 100) u108 108),Z2911⟩,⟨⟨(R u71 Z370 71),(R Z4012 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1231,Z2196,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z678,Z4102,Z678,Z678⟩,Z1470,(R u121 Z2523 121),Z3449⟩,⟨Z878,Z1585,(R u101 Z2732 101),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3954 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1123,(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨⟨Z472,Z4033,Z472,Z472⟩,(R u121 Z1279 121),(R u37 Z2291 37),Z3262⟩,⟨⟨(R u7 Z722 7),Z4141,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1506,(R Z2588 u122 122),Z3545⟩,⟨Z907,(R Z1627 u28 28),Z2784,Z3827⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3973,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1165 71),Z2011,(R u121 Z3038 121)⟩,⟨⟨Z535,Z4055,Z535,Z535⟩,(R Z1336 u122 122),Z2411,(R Z3316 u124 124)⟩,⟨⟨Z764,Z4161,Z764,Z764⟩,Z1537,Z2641,Z3593⟩,⟨Z945,Z1655,Z2808,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,(R u106 Z1756 106),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z341 7),Z3997,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1215,(R u121 Z2109 121),(R u121 Z3142 121)⟩,⟨⟨Z635,Z4087,Z635,Z635⟩,Z1392,Z2471,Z3388⟩,⟨(R u1 Z823 1),Z1563,(R u100 Z2679 100),Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3940 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1058,(R u37 Z1876 37),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z392 1),Z4017,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1239 57),(R Z2219 u108 108),(R Z3233 u64 64)⟩,⟨⟨Z689,Z4119,Z689,Z689⟩,Z1489,Z2537,Z3488⟩,⟨Z891,Z1590,(R u101 Z2745 101),Z3775⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3959 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1127,(R u101 Z1937 101),Z2999⟩,⟨⟨(R u106 Z484 106),Z4039,(R u106 Z484 106),(R u106 Z484 106)⟩,(R Z1309 u28 28),(R u101 Z2317 101),Z3294⟩,⟨⟨(R u71 Z736 71),Z4146,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1513,(R Z2593 u122 122),Z3564⟩,⟨Z911,(R (R Z1632 u28 28) u64 64),Z2791,Z3833⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3978,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),(R u100 Z2048 100),(R Z3050 u124 124)⟩,⟨⟨Z550,Z4060,Z550,Z550⟩,(R Z1340 u122 122),Z2418,Z3321⟩,⟨Z772,Z1541,Z2645,Z3613⟩,⟨Z952,(R u37 (R u1 Z1666 1) 37),Z2833,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3897,(R u1 Z5 1),(R u1 Z5 1)⟩,Z966,(R u101 (R u65 Z1703 65) 101),Z2843⟩,⟨⟨(R u71 Z321 71),Z3983,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1187,Z2053,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R Z571 u28 28),Z4069,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1362 u28 28),Z2432,Z3331⟩,⟨Z787,Z1546,Z2651,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3926,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1018,Z1817,Z2896⟩,⟨⟨(R u71 Z362 71),(R Z4002 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1222,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3158⟩,⟨⟨(R Z647 u69 69),Z4092,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1431,(R Z2486 u108 108),Z3432⟩,⟨(R u65 Z851 65),Z1569,(R u100 Z2689 100),Z3722⟩⟩,⟨⟨⟨Z87,(R Z3945 u76 76),Z87,Z87⟩,Z1104,(R u101 Z1889 101),(R u121 Z2935 121)⟩,⟨⟨Z436,Z4024,Z436,Z436⟩,(R u121 Z1265 121),(R u60 Z2233 60),Z3244⟩,⟨⟨(R Z703 u110 110),Z4124,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1497,(R Z2562 u58 58),Z3506⟩,⟨Z899,Z1597,Z2764,Z3787⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3964,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57)⟩,⟨⟨Z499,Z4045,Z499,Z499⟩,(R (R Z1314 u28 28) u58 58),Z2345,Z3305⟩,⟨⟨(R u71 Z746 71),Z4152,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1530,Z2618,Z3572⟩,⟨Z919,Z1639,Z2796,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3902 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z992 u28 28),(R u106 (R u100 Z1749 100) 106),Z2856⟩,⟨⟨(R u71 Z330 71),Z3988,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2057,(R u57 Z3111 57)⟩,⟨⟨(R Z620 u5 5),Z4074,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1366 u28 28),Z2440,Z3339⟩,⟨Z799,Z1555,(R u60 Z2658 60),Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3930,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1022,(R (R u100 Z1866 100) u108 108),Z2908⟩,⟨⟨(R u71 Z367 71),(R Z4009 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1226,Z2179,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z665,Z4096,Z665,Z665⟩,(R (R Z1446 u76 76) u124 124),(R u57 Z2493 57),Z3439⟩,⟨Z864,Z1582,(R u37 Z2710 37),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3950 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1119,(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨⟨Z452,Z4029,Z452,Z452⟩,(R u121 Z1274 121),(R u37 Z2281 37),Z3259⟩,⟨⟨(R u7 Z716 7),Z4130,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1501,(R Z2567 u58 58),Z3515⟩,⟨Z904,Z1604,Z2780,Z3823⟩⟩,⟨⟨⟨Z287,Z3969,Z287,Z287⟩,(R u7 Z1149 7),(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57)⟩,⟨⟨Z519,Z4050,Z519,Z519⟩,Z1326,Z2404,(R Z3312 u124 124)⟩,⟨⟨Z754,Z4157,Z754,Z754⟩,Z1534,Z2633,Z3579⟩,⟨Z938,Z1649,Z2800,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,(R u106 (R u100 Z1753 100) 106),Z2872⟩,⟨⟨(R u7 Z337 7),Z3993,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1210,(R u121 (R u106 Z2100 106) 121),(R u121 Z3136 121)⟩,⟨⟨Z628,Z4082,Z628,Z628⟩,Z1389,(R Z2460 u64 64),Z3384⟩,⟨(R Z806 u76 76),Z1559,Z2674,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3937,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1053,(R (R u100 Z1870 100) u108 108),(R u57 Z2919 57)⟩,⟨⟨Z386,(R Z4013 u22 22),Z386,Z386⟩,Z1232,Z2214,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z680,Z4116,Z680,Z680⟩,Z1472,(R u121 Z2525 121),Z3452⟩,⟨Z879,Z1586,(R u101 Z2736 101),Z3762⟩⟩,⟨⟨⟨Z141,(R Z3955 u76 76),Z141,Z141⟩,Z1124,(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z473 106),Z4034,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u121 Z1280 121),(R u37 Z2296 37),Z3263⟩,⟨⟨(R u7 Z723 7),Z4142,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1507,(R Z2589 u122 122),Z3546⟩,⟨Z908,(R (R Z1628 u28 28) u64 64),Z2786,Z3829⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3974,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),(R Z2032 u36 36),(R u121 Z3039 121)⟩,⟨⟨Z538,Z4057,Z538,Z538⟩,(R Z1337 u122 122),Z2412,Z3317⟩,⟨⟨Z768,Z4163,Z768,Z768⟩,Z1538,Z2642,Z3596⟩,⟨Z947,Z1656,Z2811,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1010,(R u106 Z1758 106),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z342 7),Z3998,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1217,(R u106 Z2152 106),(R u121 Z3143 121)⟩,⟨⟨Z637,Z4088,Z637,Z637⟩,Z1393,(R (R Z2482 u108 108) u110 110),Z3397⟩,⟨(R u65 Z840 65),Z1564,Z2680,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3941 u22 22) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1060,(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),Z4018,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1242 57),(R Z2220 u108 108),(R Z3234 u64 64)⟩,⟨⟨Z690,Z4120,Z690,Z690⟩,Z1490,Z2541,Z3500⟩,⟨Z892,Z1591,Z2748,Z3776⟩⟩,⟨⟨⟨Z179,Z3960,Z179,Z179⟩,Z1128,(R u101 Z1941 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u106 Z485 106),Z4040,(R u106 Z485 106),(R u106 Z485 106)⟩,(R (R Z1310 u28 28) u58 58),(R Z2325 u110 110),Z3298⟩,⟨⟨(R u71 Z739 71),Z4147,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1516,Z2594,Z3566⟩,⟨Z913,Z1633,Z2792,Z3837⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3979,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1174 71),(R u100 Z2049 100),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z553,Z4061,Z553,Z553⟩,Z1341,Z2420,Z3322⟩,⟨Z774,Z1542,Z2646,Z3614⟩,⟨Z954,(R u37 (R u1 Z1677 1) 37),Z2834,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3898,(R u1 Z6 1),(R u1 Z6 1)⟩,Z969,(R u101 (R u65 Z1704 65) 101),Z2847⟩,⟨⟨(R u71 Z322 71),Z3984,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1191,(R u100 Z2054 100),Z3105⟩,⟨⟨(R Z572 u28 28),Z4071,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1363 u28 28),Z2434,Z3333⟩,⟨Z788,Z1550,(R u60 Z2652 60),Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1019,(R u100 Z1845 100),Z2903⟩,⟨⟨(R u71 Z364 71),(R Z4004 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1223,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z652,Z4093,Z652,Z652⟩,(R (R Z1443 u76 76) u124 124),(R (R Z2487 u108 108) u110 110),Z3433⟩,⟨(R u65 Z853 65),Z1579,(R u100 Z2692 100),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3946 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1109,(R u101 Z1891 101),(R u121 Z2936 121)⟩,⟨⟨Z440,Z4026,Z440,Z440⟩,(R u121 Z1268 121),(R u60 Z2242 60),Z3251⟩,⟨⟨(R Z704 u110 110),Z4125,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1498,(R Z2563 u58 58),Z3508⟩,⟨Z901,Z1598,Z2767,Z3816⟩⟩,⟨⟨⟨Z247,Z3965,Z247,Z247⟩,(R u7 Z1141 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z3012 57)⟩,⟨⟨Z503,Z4046,Z503,Z503⟩,Z1317,Z2349,Z3306⟩,⟨⟨(R u71 Z748 71),Z4153,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1531,Z2621,Z3574⟩,⟨Z922,Z1642,Z2797,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,Z993,(R u100 Z1750 100),Z2858⟩,⟨⟨(R u71 Z332 71),Z3989,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1205 u22 22),(R Z2086 u42 42),(R u57 Z3112 57)⟩,⟨⟨(R Z621 u5 5),Z4075,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1372,Z2448,Z3341⟩,⟨Z800,Z1556,Z2660,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3931,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1023,(R u100 Z1867 100),Z2909⟩,⟨⟨(R u71 Z368 71),(R Z4010 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1227,Z2185,(R Z3206 u122 122)⟩,⟨⟨Z673,Z4100,Z673,Z673⟩,Z1447,(R u121 Z2516 121),Z3443⟩,⟨Z866,Z1583,(R u37 Z2716 37),Z3755⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3952 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1120,(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨⟨Z454,Z4030,Z454,Z454⟩,(R u121 Z1276 121),(R u37 Z2285 37),Z3260⟩,⟨⟨(R u7 Z719 7),Z4131,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1503,Z2577,Z3524⟩,⟨Z905,Z1606,Z2781,Z3825⟩⟩,⟨⟨⟨Z290,Z3970,Z290,Z290⟩,(R u71 Z1161 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z3036 121)⟩,⟨⟨Z531,Z4052,Z531,Z531⟩,Z1328,Z2408,(R Z3313 u124 124)⟩,⟨⟨Z758,Z4158,Z758,Z758⟩,Z1535,Z2637,Z3589⟩,⟨Z940,Z1653,Z2802,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u100 Z1754 100),Z2878⟩,⟨⟨(R u7 Z339 7),Z3994,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1212,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨Z629,Z4083,Z629,Z629⟩,Z1390,(R Z2461 u64 64),Z3385⟩,⟨(R Z809 u76 76),Z1560,(R u100 Z2676 100),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1054,(R u37 Z1873 37),(R u57 Z2920 57)⟩,⟨⟨Z387,(R Z4015 u22 22),Z387,Z387⟩,Z1233,(R Z2217 u108 108),Z3211⟩,⟨⟨Z681,Z4117,Z681,Z681⟩,Z1475,(R u121 Z2529 121),Z3454⟩,⟨Z884,Z1588,(R u101 Z2740 101),Z3763⟩⟩,⟨⟨⟨Z152,(R Z3956 u76 76),Z152,Z152⟩,Z1125,(R u101 Z1932 101),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z476 106),Z4035,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1288,(R u101 Z2313 101),Z3292⟩,⟨⟨(R u7 Z725 7),Z4143,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1510,(R Z2591 u122 122),Z3551⟩,⟨Z909,(R (R Z1629 u28 28) u64 64),Z2788,Z3830⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3975,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1169 71),(R Z2033 u36 36),(R u121 Z3040 121)⟩,⟨⟨(R Z540 u76 76),Z4058,(R Z540 u76 76),(R Z540 u76 76)⟩,(R Z1338 u122 122),Z2414,Z3319⟩,⟨⟨Z770,Z4164,Z770,Z770⟩,Z1539,Z2643,Z3610⟩,⟨Z948,Z1657,Z2815,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3923,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1011,Z1765,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z3999 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1219,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u121 Z3144 121)⟩,⟨⟨Z641,Z4089,Z641,Z641⟩,Z1421,(R (R Z2483 u108 108) u110 110),Z3424⟩,⟨(R u65 Z845 65),Z1565,(R u100 Z2683 100),Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3942 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1067,(R u37 Z1880 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),Z4019,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1244 57),(R Z2221 u108 108),(R Z3235 u64 64)⟩,⟨⟨(R Z700 u110 110),Z4121,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1494,Z2542,Z3501⟩,⟨Z894,Z1592,Z2753,Z3778⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z3961 u22 22),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u7 Z1132 7),(R Z1957 u110 110),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u106 Z486 106),Z4042,(R u106 Z486 106),(R u106 Z486 106)⟩,(R (R Z1311 u28 28) u58 58),Z2332,Z3299⟩,⟨⟨(R u71 Z740 71),Z4148,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1519,Z2601,Z3568⟩,⟨Z914,Z1636,Z2793,Z3854⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3980 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1175 71),(R u100 Z2050 100),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z559,Z4063,Z559,Z559⟩,Z1355,Z2424,Z3324⟩,⟨Z775,Z1543,Z2647,Z3615⟩,⟨Z958,(R u37 (R u1 Z1678 1) 37),Z2837,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3899,(R u1 Z7 1),(R u1 Z7 1)⟩,Z970,Z1712,Z2850⟩,⟨⟨(R u71 Z327 71),Z3985,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1199,(R u100 Z2055 100),(R u57 Z3106 57)⟩,⟨⟨Z599,Z4072,Z599,Z599⟩,(R Z1364 u28 28),Z2435,Z3335⟩,⟨Z794,Z1553,Z2654,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,(R u100 Z1848 100),Z2906⟩,⟨⟨(R u71 Z365 71),(R Z4006 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1224,Z2170,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z656,Z4094,Z656,Z656⟩,(R (R Z1444 u76 76) u124 124),Z2488,Z3434⟩,⟨(R u65 Z856 65),Z1580,Z2700,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3947 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1115,(R u101 Z1895 101),(R u121 Z2937 121)⟩,⟨⟨Z443,Z4027,Z443,Z443⟩,(R u121 Z1270 121),Z2276,Z3257⟩,⟨⟨(R u7 Z707 7),Z4128,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1499,(R Z2565 u58 58),Z3509⟩,⟨Z902,Z1600,Z2770,Z3820⟩⟩,⟨⟨⟨Z284,Z3966,Z284,Z284⟩,(R u7 Z1145 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57)⟩,⟨⟨Z514,Z4048,Z514,Z514⟩,Z1320,(R Z2351 u42 42),Z3310⟩,⟨⟨(R u71 Z749 71),Z4154,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1532,Z2624,Z3575⟩,⟨Z926,Z1644,Z2798,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3906,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z996 u28 28),(R u100 Z1751 100),Z2859⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3991,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1206 u22 22),(R u121 (R u106 Z2093 106) 121),(R u57 Z3118 57)⟩,⟨⟨(R Z625 u5 5),Z4077,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1384,(R Z2458 u64 64),Z3352⟩,⟨Z804,Z1557,(R u60 Z2662 60),Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3932,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1046 u5 5) u22 22),(R (R u100 Z1868 100) u108 108),Z2910⟩,⟨⟨(R u71 Z369 71),(R Z4011 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1228,Z2194,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z676,Z4101,Z676,Z676⟩,Z1469,(R u121 Z2519 121),Z3445⟩,⟨Z873,Z1584,(R u101 Z2729 101),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3953 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1121,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨⟨Z457,Z4032,Z457,Z457⟩,(R u121 Z1277 121),(R u37 Z2287 37),Z3261⟩,⟨⟨(R u7 Z720 7),Z4140,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1504,Z2586,Z3525⟩,⟨Z906,Z1608,Z2783,Z3826⟩⟩,⟨⟨⟨Z293,Z3972,Z293,Z293⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z3037 121)⟩,⟨⟨Z532,Z4054,Z532,Z532⟩,Z1331,Z2409,(R Z3315 u124 124)⟩,⟨⟨Z761,Z4160,Z761,Z761⟩,Z1536,Z2639,Z3591⟩,⟨Z944,Z1654,Z2806,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,(R u106 Z1755 106),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z340 7),Z3995,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1213,(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨Z631,Z4084,Z631,Z631⟩,Z1391,Z2470,Z3386⟩,⟨(R u1 Z814 1),Z1562,Z2677,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3939 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1056,(R u37 Z1875 37),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z389 1),(R Z4016 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1235,(R Z2218 u108 108),(R Z3232 u64 64)⟩,⟨⟨Z683,Z4118,Z683,Z683⟩,Z1487,(R u121 Z2532 121),Z3458⟩,⟨(R Z887 u22 22),Z1589,(R u101 Z2742 101),Z3764⟩⟩,⟨⟨⟨Z153,(R Z3958 u76 76),Z153,Z153⟩,Z1126,(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z483,Z4037,Z483,Z483⟩,Z1296,(R u101 Z2316 101),Z3293⟩,⟨⟨(R u71 Z733 71),Z4145,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1512,(R Z2592 u122 122),Z3563⟩,⟨Z910,(R (R Z1631 u28 28) u64 64),Z2790,Z3831⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3976,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),(R Z2034 u36 36),(R u121 Z3041 121)⟩,⟨⟨(R Z541 u76 76),Z4059,(R Z541 u76 76),(R Z541 u76 76)⟩,(R Z1339 u122 122),Z2415,Z3320⟩,⟨⟨Z771,Z4167,Z771,Z771⟩,Z1540,Z2644,Z3612⟩,⟨Z950,Z1658,Z2829,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1014,(R Z1787 u36 36),Z2892⟩,⟨⟨Z360,(R Z4000 u22 22),Z360,Z360⟩,Z1220,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R u121 Z3149 121)⟩,⟨⟨Z644,Z4090,Z644,Z644⟩,Z1422,(R (R Z2484 u108 108) u110 110),Z3425⟩,⟨(R u65 Z847 65),Z1566,(R u100 Z2685 100),Z3706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3943 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1073 u69 69),(R u37 Z1885 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),Z4021,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1245 57),Z2222,(R Z3236 u64 64)⟩,⟨⟨(R Z701 u110 110),Z4122,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1495,Z2545,Z3503⟩,⟨Z895,Z1594,Z2755,Z3780⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3962,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u7 Z1135 7),Z1958,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z487 u76 76),Z4043,(R Z487 u76 76),(R Z487 u76 76)⟩,(R (R Z1312 u28 28) u58 58),Z2339,Z3300⟩,⟨⟨(R u71 Z742 71),Z4149,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1527,Z2615,Z3569⟩,⟨Z915,Z1637,Z2794,Z3861⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3981,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1177,Z2051,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R Z567 u28 28),Z4064,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1358,Z2427,Z3325⟩,⟨Z777,Z1544,Z2648,Z3616⟩,⟨Z961,(R u101 (R u65 Z1692 65) 101),Z2839,(R Z3895 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458078 ok2458078)
