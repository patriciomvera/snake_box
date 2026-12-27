import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2213689 : Store4 := (node (node (node (node (node (lf 286725) (lf 12953460911) (lf 16040943787) (lf 102266661453876)) (node (lf 10805715081) (lf 139100905971869) (lf 140204511707326) (lf 819267)) (node (lf 10404369013426501148690) (lf 12175328519692063703106) (lf 3424597) (lf 10404369013426501148690)) (node (lf 55528894341157) (lf 53332555817045) (lf 819207) (lf 55528894341157))) (node (node (lf 4630618117) (lf 31339638464533) (lf 139104127393965) (lf 105565330604086)) (node (lf 46731190542357) (lf 140200686117047) (lf 3326217) (lf 835656)) (node (lf 4228112411) (lf 15906611405) (lf 3457381) (lf 4228112411)) (node (lf 1368229) (lf 139103322218709) (lf 10201096216) (lf 1368229))) (node (node (lf 1630343) (lf 104465887019158) (lf 1728691) (lf 12482838586)) (node (lf 117110136348821) (lf 1441187619047669792) (lf 3391773) (lf 16912449615)) (node (lf 53328528777241) (lf 8043744303020015894674) (lf 3219847) (lf 53328528777241)) (node (lf 59926672416781) (lf 105785658223678075989245982) (lf 102265050841116) (lf 59926672416781))) (node (node (lf 647199) (lf 9224218816401005428890) (lf 16846119099) (lf 123158187999296)) (node (lf 31338296188949) (lf 55531042054213) (lf 3440961) (lf 139652339056726)) (node (lf 106113677861009) (lf 1843415) (lf 12080701492) (lf 106113677861009)) (node (lf 16040468655) (lf 15101304993) (lf 102266124582956) (lf 16040468655)))) (node (node (node (lf 1335429) (lf 12953460881) (lf 68727060930667) (lf 12080185396)) (node (lf 1234000593027235859) (lf 1564735) (lf 3162371) (lf 917571)) (node (lf 120409073885339) (lf 1794243) (lf 3490139) (lf 120409073885339)) (node (lf 12148056227) (lf 53332555767885) (lf 917511) (lf 12148056227))) (node (node (lf 10000375941) (lf 169328347742228) (lf 62129856929839) (lf 12214460470)) (node (lf 46732801187861) (lf 140200551866543) (lf 3211535) (lf 14227767375)) (node (lf 10805829783) (lf 778319) (lf 3457387) (lf 10805829783)) (node (lf 1351817) (lf 139103322218653) (lf 13892780056) (lf 1351817))) (node (node (lf 9740205138888510980100) (lf 31339772813337) (lf 1040439) (lf 123157785346106)) (node (lf 30238247673875) (lf 106115624304816) (lf 3522861) (lf 117661971955796)) (node (lf 53330676293657) (lf 186922681532436) (lf 3441021) (lf 53330676293657)) (node (lf 11068532857727317475340) (lf 8265145767599913156766) (lf 10469629980) (lf 11068532857727317475340))) (node (node (lf 1302673) (lf 103916399665309) (lf 25502392412) (lf 138551351017536)) (node (lf 10330428900450345598984) (lf 97926681079912863791333380) (lf 3547567) (lf 138553498501216)) (node (lf 1335331) (lf 1843353) (lf 12886007872) (lf 1335331)) (node (lf 12819226791) (lf 128658095751330) (lf 11543314476) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 12148170899) (lf 62129722662989) (lf 117659824472116)) (node (lf 10403111059) (lf 69823350956091) (lf 3350935) (lf 17046683715)) (node (lf 1286173) (lf 1679437) (lf 3342687) (lf 1286173)) (node (lf 12148056197) (lf 53332555702301) (lf 17046683655) (lf 12148056197))) (node (node (lf 13221798021) (lf 99517749035156) (lf 131407344681134) (lf 123157516910646)) (node (lf 99516339626131) (lf 7084410014100092207262) (lf 3358995) (lf 15033172047)) (node (lf 12819095707) (lf 1827023) (lf 3441009) (lf 12819095707)) (node (lf 32438613270563) (lf 139103053652125) (lf 10201366552) (lf 32438613270563))) (node (node (lf 42334217805837) (lf 34638576050203) (lf 17114833147) (lf 138550948364346)) (node (lf 100615582834835) (lf 565315) (lf 3473717) (lf 14227996756)) (node (lf 123705863954589) (lf 990909030104334484) (lf 3383707) (lf 123705863954589)) (node (lf 8707709976289488486540) (lf 12986944728738600452128) (lf 123155772080156) (lf 8707709976289488486540))) (node (node (lf 1433759) (lf 106115557138605) (lf 139105067180253) (lf 1597519)) (node (lf 10805780631) (lf 56630687899719) (lf 3424585) (lf 16912449636)) (node (lf 15235063971) (lf 14967087323) (lf 1105999) (lf 15235063971)) (node (lf 62126769446959) (lf 1603340847750348836) (lf 117659287601196) (lf 62126769446959)))) (node (node (node (lf 872488965) (lf 12550824099) (lf 68726792429613) (lf 12080513076)) (node (lf 15944596496403) (lf 96114251522628260181950494) (lf 3514795) (lf 14227767368)) (node (lf 121508719763613) (lf 100344827939109294114897932) (lf 3514795) (lf 121508719763613)) (node (lf 12282355879) (lf 139103322218715) (lf 98966247473176) (lf 12282355879))) (node (node (lf 188423) (lf 105015642841255) (lf 1657386792661942320) (lf 138550679928886)) (node (lf 99516071190661) (lf 35738356162593) (lf 3490073) (lf 835663)) (node (lf 14966841503) (lf 62128917192777) (lf 3539313) (lf 14966841503)) (node (lf 102816082649251) (lf 53332690034775) (lf 139648178307096) (lf 102816082649251))) (node (node (lf 95118293082253) (lf 7010609527555859234970) (lf 17114816747) (lf 12885549120)) (node (lf 118209782210711) (lf 1728707) (lf 3277119) (lf 14362116182)) (node (lf 106113677893785) (lf 14967038163) (lf 10470088732) (lf 106113677893785)) (node (lf 7449485359) (lf 15101321437) (lf 138548935098396) (lf 7449485359))) (node (node (lf 3288473609) (lf 139101174472877) (lf 1139548160517701820) (lf 14362001475)) (node (lf 32437673631771) (lf 1477224663142137864) (lf 3244363) (lf 17046683750)) (node (lf 29140078338083) (lf 16846151899) (lf 14362001415) (lf 29140078338083)) (node (lf 62126769446929) (lf 15906726115) (lf 11543642156) (lf 62126769446929))))) (node (node (node (node (lf 9518817198302440767492) (lf 12953460909) (lf 15772442795) (lf 105565196386356)) (node (lf 11879587985) (lf 139100905906333) (lf 140204511576254) (lf 1597540)) (node (lf 87421711769747) (lf 1679555) (lf 3473749) (lf 87421711769747)) (node (lf 55528357404677) (lf 68725987057755) (lf 1106020) (lf 55528357404677))) (node (node (lf 4630814725) (lf 169328549208100) (lf 130307833036972) (lf 12214362166)) (node (lf 29138736029701) (lf 140200686117039) (lf 3178765) (lf 917576)) (node (lf 4228112407) (lf 14832738445) (lf 3506533) (lf 4228112407)) (node (lf 1450151) (lf 123709890928797) (lf 13087473688) (lf 1450151))) (node (node (lf 40133852209157) (lf 100617260679318) (lf 137454121795762) (lf 13893058618)) (node (lf 117110136283269) (lf 1441187619047604256) (lf 3490077) (lf 16913129596)) (node (lf 53330676293661) (lf 1744981) (lf 3375485) (lf 53330676293661)) (node (lf 11068262641749675245580) (lf 140202833862871) (lf 105563585773596) (lf 11068262641749675245580))) (node (node (lf 647215) (lf 106115557187765) (lf 2072701) (lf 12885721152)) (node (lf 31337759285257) (lf 55531042086981) (lf 3473729) (lf 15033204832)) (node (lf 123708011454617) (lf 1761433) (lf 12214255623) (lf 123708011454617)) (node (lf 11745452199) (lf 15101206689) (lf 105564659515436) (lf 11745452199)))) (node (node (node (lf 1597573) (lf 12282405043) (lf 59930565189677) (lf 12080242740)) (node (lf 10134659219) (lf 35738356244535) (lf 3195139) (lf 1597552)) (node (lf 981871590655615122) (lf 1925315) (lf 3539291) (lf 981871590655615122)) (node (lf 99517413499043) (lf 68725987057749) (lf 1106032) (lf 99517413499043))) (node (node (lf 13221601413) (lf 1387139475112755220) (lf 69826572574823) (lf 13893025846)) (node (lf 86321931657363) (lf 140200551866527) (lf 3244303) (lf 14228774996)) (node (lf 12819112095) (lf 909391) (lf 3285391) (lf 12819112095)) (node (lf 96768164659336) (lf 139103053717709) (lf 116558433779736) (lf 96768164659336))) (node (node (lf 10268778629) (lf 35737953558553) (lf 843863) (lf 12483067962)) (node (lf 30238650343447) (lf 106115624304800) (lf 3178801) (lf 123159530176596)) (node (lf 53330676293649) (lf 1531274456545656852) (lf 3473789) (lf 53330676293649)) (node (lf 6936768500368374268044) (lf 9371954918371161129118) (lf 13892812828) (lf 6936768500368374268044))) (node (node (lf 1433745) (lf 139100906021045) (lf 208915598770268) (lf 139650862661696)) (node (lf 10330428900450345582600) (lf 117111747289221) (lf 3178821) (lf 139653010145376)) (node (lf 2885984291) (lf 123159665344664) (lf 1597575) (lf 2885984291)) (node (lf 16040452263) (lf 195720318328900) (lf 11543371820) (lf 16040452263)))) (node (node (node (lf 1597603) (lf 12550856883) (lf 62129722662957) (lf 123157382692916)) (node (lf 14161207443) (lf 35738356211759) (lf 3416479) (lf 17047249022)) (node (lf 10478164982626875818004) (lf 5436448781) (lf 3408225) (lf 10478164982626875818004)) (node (lf 99517413499013) (lf 68725987057693) (lf 17046757502) (lf 99517413499013))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 1657386792662171728) (lf 12214632502)) (node (lf 117110136283283) (lf 9371810785588751483038) (lf 3277079) (lf 15034081376)) (node (lf 14966579355) (lf 1958095) (lf 3457393) (lf 14966579355)) (node (lf 58827831877675) (lf 8265136760400524181660) (lf 10201382936) (lf 58827831877675))) (node (node (lf 9887797112474236461060) (lf 172627486793770) (lf 16980599019) (lf 139650460008506)) (node (lf 100615985504407) (lf 581699) (lf 3506485) (lf 138552693194836)) (node (lf 106113677910169) (lf 1761367) (lf 10200743943) (lf 106113677910169)) (node (lf 8707709974640019669132) (lf 1585320401457348640) (lf 10469802012) (lf 8707709974640019669132))) (node (node (lf 927837191354318982) (lf 106115557138589) (lf 139105000063196) (lf 1695939)) (node (lf 88520954912905) (lf 113263053914246) (lf 3457353) (lf 17046683748)) (node (lf 11476983971) (lf 14832853203) (lf 1695879) (lf 11476983971)) (node (lf 35737416605713) (lf 7449927751) (lf 123156845821996) (lf 35737416605713)))) (node (node (node (lf 2483101701) (lf 12550824083) (lf 59930162339885) (lf 138550545711156)) (node (lf 29138736029715) (lf 140200686117051) (lf 3547567) (lf 14362001480)) (node (lf 8117288054694580748428) (lf 14027432133) (lf 3539297) (lf 8117288054694580748428)) (node (lf 819750800901554310) (lf 139103053766869) (lf 100065759117336) (lf 819750800901554310))) (node (node (lf 1122439) (lf 100617327796375) (lf 1657386792527724592) (lf 139650191573046)) (node (lf 117108257235077) (lf 35737953509409) (lf 3522841) (lf 1695846)) (node (lf 1318945) (lf 62128917192721) (lf 3252619) (lf 1318945)) (node (lf 1053937981860438178) (lf 69825498701911) (lf 94568469331996) (lf 1053937981860438178))) (node (node (lf 112711552868493) (lf 9224227824150620029098) (lf 17114816731) (lf 13893107776)) (node (lf 6715326495144419672198) (lf 1859779) (lf 3350935) (lf 14362132566)) (node (lf 106113677893777) (lf 14967038103) (lf 11543085063) (lf 106113677893777)) (node (lf 7449600047) (lf 123710025212065) (lf 139648446742556) (lf 7449600047))) (node (node (lf 5435957257) (lf 139101174472861) (lf 139104060407996) (lf 14362894422)) (node (lf 32437539397651) (lf 647245) (lf 3342667) (lf 16912449648)) (node (lf 55528357404707) (lf 14967070875) (lf 14362402902) (lf 55528357404707)) (node (lf 11216124826914795126800) (lf 15906726059) (lf 138550008840236) (lf 11216124826914795126800))))) (node (node (node (node (lf 1106053) (lf 11879686289) (lf 1941613) (lf 12080144436)) (node (lf 7674638256168252833928) (lf 9298023808194401632412) (lf 140203706269886) (lf 835651)) (node (lf 102815008792731) (lf 1794253) (lf 3490133) (lf 102815008792731)) (node (lf 55528894275589) (lf 53332555816989) (lf 835591) (lf 55528894275589))) (node (node (lf 10000343173) (lf 169328549208084) (lf 1957999) (lf 13087719478)) (node (lf 46730922074117) (lf 140200686117023) (lf 3195149) (lf 16912449608)) (node (lf 6375596055) (lf 663631) (lf 3539301) (lf 6375596055)) (node (lf 1368201) (lf 139103322218701) (lf 10201137176) (lf 1368201))) (node (node (lf 40133852274697) (lf 104465886920854) (lf 1040487) (lf 116560715481146)) (node (lf 7822122132367603810436) (lf 11806208975238511067168) (lf 3522845) (lf 17046683727)) (node (lf 35736342700049) (lf 186923151433796) (lf 3391869) (lf 35736342700049)) (node (lf 11068532859376786292772) (lf 140202833862815) (lf 13087506460) (lf 11068532859376786292772))) (node (node (lf 9961593105864873607174) (lf 139101174472891) (lf 208915598770268) (lf 12885737536)) (node (lf 31338296188937) (lf 46734412128261) (lf 3506497) (lf 15033221216)) (node (lf 123708011454609) (lf 1843413) (lf 12214919222) (lf 123708011454609)) (node (lf 12819226795) (lf 1013431976714698912) (lf 11543273516) (lf 12819226795)))) (node (node (node (lf 1335431) (lf 12550840499) (lf 68726792478765) (lf 13893009460)) (node (lf 10403094675) (lf 35738356244527) (lf 3227907) (lf 16912449603)) (node (lf 981886983952629915) (lf 1925339) (lf 3211615) (lf 981886983952629915)) (node (lf 12148121765) (lf 53332555767837) (lf 16912449543) (lf 12148121765))) (node (node (lf 11074183301) (lf 103366241173668) (lf 62129856897071) (lf 116560447045686)) (node (lf 99516071190675) (lf 140200551833775) (lf 3260687) (lf 14362001487)) (node (lf 14966595743) (lf 1712335) (lf 3342703) (lf 14966595743)) (node (lf 1400875) (lf 121510330736797) (lf 117657945423896) (lf 1400875))) (node (node (lf 10268844169) (lf 35737953542169) (lf 843831) (lf 12483084346)) (node (lf 47832447000599) (lf 106115624206496) (lf 3391797) (lf 14227898452)) (node (lf 88521357631641) (lf 14832804037) (lf 3506557) (lf 88521357631641)) (node (lf 8707709976289488486564) (lf 1843297) (lf 116558702215196) (lf 8707709976289488486564))) (node (node (lf 1302663) (lf 139100906021037) (lf 208915598770268) (lf 589891)) (node (lf 10268893333) (lf 112163408068740) (lf 3195205) (lf 835684)) (node (lf 11208532131) (lf 6376087579) (lf 589831) (lf 11208532131)) (node (lf 16040583343) (lf 195720318328868) (lf 13892943916) (lf 16040583343)))) (node (node (node (lf 873787397950718084) (lf 12282388643) (lf 68727060930637) (lf 12080414772)) (node (lf 7748434236364146507923) (lf 35738356211743) (lf 3449251) (lf 647240)) (node (lf 10478164982626875768844) (lf 5167947789) (lf 3440993) (lf 10478164982626875768844)) (node (lf 11745419427) (lf 68725718556749) (lf 85772107743256) (lf 11745419427))) (node (node (lf 1105927) (lf 103366241058964) (lf 1657386792662171696) (lf 12214648886)) (node (lf 86321931657349) (lf 9371806279240076607646) (lf 3408153) (lf 819279)) (node (lf 12819095703) (lf 53331750395977) (lf 3482023) (lf 12819095703)) (node (lf 58827831861283) (lf 9298154428528259072156) (lf 10201464856) (lf 58827831861283))) (node (node (lf 9887797121270329483268) (lf 172627486793754) (lf 16980599003) (lf 13087801408)) (node (lf 100615985488019) (lf 1614019) (lf 3522869) (lf 139652204838996)) (node (lf 123708011454623) (lf 6376054855) (lf 10201653272) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 1585320401457250336) (lf 10469818396) (lf 8707709976289488437388))) (node (node (lf 1187857) (lf 139101174472885) (lf 139105000063164) (lf 14227767363)) (node (lf 720660063086346376) (lf 44535120437257) (lf 3490121) (lf 917606)) (node (lf 15235113123) (lf 16846135515) (lf 14227767303) (lf 15235113123)) (node (lf 62126769446957) (lf 1630363545496281130) (lf 11543543852) (lf 62126769446957)))) (node (node (node (lf 4630585349) (lf 6863008549520194945170) (lf 68726792233005) (lf 139650057355316)) (node (lf 46730922074131) (lf 106115691372719) (lf 3178761) (lf 15033172040)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 3391845) (lf 8117414157133615890572)) (node (lf 11879637157) (lf 121510733455517) (lf 102264782405656) (lf 11879637157))) (node (node (lf 1237127) (lf 855784546461073558) (lf 2056403) (lf 105565599039546)) (node (lf 117110136316053) (lf 11806208975238511067168) (lf 3195163) (lf 917583)) (node (lf 35736342749209) (lf 114912791199888) (lf 3449251) (lf 35736342749209)) (node (lf 1053944579064422562) (lf 53332690001951) (lf 98966515908636) (lf 1053944579064422562))) (node (node (lf 918828892453707908) (lf 9224227824150620029082) (lf 17114816699) (lf 116561118134336)) (node (lf 7895918115861830975622) (lf 1613893) (lf 3375425) (lf 14362214486)) (node (lf 123705863938193) (lf 999917328870719638) (lf 11543830572) (lf 123705863938193)) (node (lf 11879702695) (lf 15101321425) (lf 98967589650476) (lf 11879702695))) (node (node (lf 5436219409) (lf 103915996946589) (lf 2089087) (lf 15033172035)) (node (lf 50031738724379) (lf 745551) (lf 3457357) (lf 17046683760)) (node (lf 55528894275619) (lf 14698569883) (lf 15033171975) (lf 55528894275619)) (node (lf 11879702701) (lf 16040943843) (lf 139649520484396) (lf 11879702701))))) (node (node (node (node (lf 1204357) (lf 106114751766673) (lf 62129722712165) (lf 13087703092)) (node (lf 1812127763) (lf 9298010295745849426076) (lf 1148555359906676926) (lf 1597542)) (node (lf 102814874558611) (lf 1925325) (lf 3539285) (lf 102814874558611)) (node (lf 11611185315) (lf 68725718605909) (lf 1106022) (lf 11611185315))) (node (node (lf 13221568645) (lf 1387139475112755220) (lf 62129856929895) (lf 12214403126)) (node (lf 46732801155093) (lf 140200551866551) (lf 3162383) (lf 17046683720)) (node (lf 6375858207) (lf 647239) (lf 3359083) (lf 6375858207)) (node (lf 1450149) (lf 123709890863261) (lf 10201194520) (lf 1450149))) (node (node (lf 9739988966106397196292) (lf 35737953558581) (lf 1040471) (lf 117660227125306)) (node (lf 1237015) (lf 1441187618644951072) (lf 3391789) (lf 17047347326)) (node (lf 53328528744465) (lf 186923151433748) (lf 3416479) (lf 53328528744465)) (node (lf 11068532859376786292748) (lf 140202699612375) (lf 10469572636) (lf 11068532859376786292748))) (node (node (lf 1187975) (lf 103916399665325) (lf 25502392428) (lf 12885819456)) (node (lf 10330428900450345598996) (lf 97926090784102505085681668) (lf 3522881) (lf 15033303136)) (node (lf 8264866511433774596240) (lf 1745049) (lf 12483354682) (lf 8264866511433774596240)) (node (lf 16040452267) (lf 15772442787) (lf 13087637548) (lf 16040452267)))) (node (node (node (lf 1335443) (lf 12148170915) (lf 68727060930661) (lf 116560312827956)) (node (lf 14161191059) (lf 35738356244511) (lf 3252619) (lf 16913031292)) (node (lf 981886983952621714) (lf 1053962173398220994) (lf 3277151) (lf 981886983952621714)) (node (lf 11611185285) (lf 68725987057741) (lf 16912539772) (lf 11611185285))) (node (node (lf 13221666949) (lf 103366241173652) (lf 110621361578709332299202606) (lf 117659958689846)) (node (lf 117108257235091) (lf 140200551833759) (lf 3326223) (lf 14362992726)) (node (lf 10671579287) (lf 1695943) (lf 3408241) (lf 10671579287)) (node (lf 58827026571307) (lf 139103053717661) (lf 123155503644696) (lf 58827026571307))) (node (node (lf 684626317392527492) (lf 1531963) (lf 712759) (lf 12483166266)) (node (lf 84023517546408279781031942) (lf 106115489988768) (lf 3424565) (lf 14227914836)) (node (lf 106113677910173) (lf 14832803989) (lf 3539325) (lf 106113677910173)) (node (lf 8707655931444491223180) (lf 1585320401457348688) (lf 117658213859356) (lf 8707655931444491223180))) (node (node (lf 1433735) (lf 139100906021021) (lf 208915598770268) (lf 1597512)) (node (lf 88520954929289) (lf 116561454579844) (lf 3408201) (lf 917604)) (node (lf 11476967587) (lf 1558297154291458074) (lf 1105992) (lf 11476967587)) (node (lf 1450033) (lf 195719848296484) (lf 116559775957036) (lf 1450033)))) (node (node (node (lf 1089541) (lf 12282388627) (lf 68727060930605) (lf 12080431156)) (node (lf 1220629) (lf 69823350956087) (lf 3482023) (lf 1695816)) (node (lf 121508719730843) (lf 7315628109) (lf 3490145) (lf 121508719730843)) (node (lf 12282290339) (lf 68725718556701) (lf 94568200896536) (lf 12282290339))) (node (node (lf 73735) (lf 1499191) (lf 13577312605488510795824) (lf 12214730806)) (node (lf 99516339658901) (lf 1581121) (lf 3424537) (lf 1695844)) (node (lf 14966579351) (lf 62128917192781) (lf 3506545) (lf 14966579351)) (node (lf 102815948431523) (lf 1826911) (lf 138548666662936) (lf 102815948431523))) (node (node (lf 95117487743109) (lf 172627285327898) (lf 16980598971) (lf 12885491776)) (node (lf 118209782145171) (lf 1630403) (lf 3359035) (lf 123159664394326)) (node (lf 88521223381137) (lf 6376054807) (lf 10469212167) (lf 88521223381137)) (node (lf 4228259887) (lf 1585320401323032608) (lf 10469900316) (lf 4228259887))) (node (node (lf 1140957193) (lf 106115557073053) (lf 139104999932092) (lf 14228676692)) (node (lf 1269787) (lf 1477224663142154308) (lf 3195211) (lf 16912449638)) (node (lf 1351717) (lf 14832853147) (lf 14228185172) (lf 1351717)) (node (lf 62125695672337) (lf 16040960235) (lf 11543560236) (lf 62125695672337)))) (node (node (node (lf 2483134469) (lf 1482805) (lf 139104127639725) (lf 102266795671606)) (node (lf 29139004497941) (lf 106115691372703) (lf 3211529) (lf 819272)) (node (lf 2080595991) (lf 13758931085) (lf 3424613) (lf 2080595991)) (node (lf 11208532105) (lf 139103053766813) (lf 105563317338136) (lf 11208532105))) (node (node (lf 1368199) (lf 104465887019174) (lf 2056371) (lf 13087752250)) (node (lf 99516339626117) (lf 1441187619047669808) (lf 3277083) (lf 1695856)) (node (lf 35736342732825) (lf 14295916691) (lf 3187075) (lf 35736342732825)) (node (lf 1417261) (lf 105785658228184424395685918) (lf 100066027552796) (lf 1417261))) (node (node (lf 647185) (lf 9224227824150619963546) (lf 16846250171) (lf 117660629778496)) (node (lf 1253401) (lf 55530505183301) (lf 3408193) (lf 138552827412566)) (node (lf 123708011454621) (lf 1761493) (lf 12080021511) (lf 123708011454621)) (node (lf 12819243183) (lf 15101321377) (lf 100067101294636) (lf 12819243183))) (node (node (lf 10805715085) (lf 139100905971885) (lf 140204511707358) (lf 15033983072)) (node (lf 10404368998033204142098) (lf 876623) (lf 3391829) (lf 139654889193596)) (node (lf 29140078338053) (lf 1810525) (lf 15033491552) (lf 29140078338053)) (node (lf 106114751783085) (lf 16846282987) (lf 100067638165556) (lf 106114751783085))))))
set_option maxRecDepth 524288 in
private def p2213689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21460de81ca89af154426b478981061e220dbc1b704b5213e22f825a81b30364120484d887e120a1bac37506e2120a425c3ff09060664424c43f047d211e1fb847e847b00f401f823c908b117c421c3f709010ad60358069056914ae215864c899f109421c44ad814e133a12fc52b0959096612f843f04b10dde1ba837704b90eee32486530776191a3d2c241047e034c3d2484181a203d241fc29f053a01ca41ec2090f050ffe242848306660ffc218483b855a0abc03943b5860e0ed241cc20900e520de20c84170ddd009e01381aa906b11bc280c5490a7a14041a247c3867210ea267c225099e1f0c2344833880206ea244c53f0912000a414c24d10511dee19c85458ef61512418c2030591013e040802501e6013a417c2250e820d1a27dc39308d10c0627d8300905b027c25c482b81d21c841634829814e12e607584b90a32134c1124787848609040f487868a0b0e2c282848e904f082c11848258a420fb2411c2e1069220863c783ea891f0e2c1a340cb81960324247481f85c20faa282c5050a321534234446d88da1eee3dd8346903b0ce440d4817902e1bf240dc46710331d4421d4817881e1bca40ac1970ec907fe10381ff00e5204e233852107d51e6e23285218f361482408c5150fe1203e2078466896f14f425b44bb88961be224dc49b09752036228832310171b54404c6f906be1f8a403c24d0cd512a62548064900b0304117432388a20c8c353480389ce0b0a400c6f9089a18ea3ffc27f02b90c8e22883230de51fde3ad83d68fe30ce41eb47ad87de1e7e3c783488eeb05dc11844f989f20c023a1c43f045913fe3ba87e8892f1d0c27f432385c20c8c228843f0f3e148424b85030fe2025c11782810bb602842dc83690dd60e341a2479f85c20c8c228843f0e0e05dc3cf85fd0dfa104c1f5470785c20fba24cc7e90e0e140a191c4510d261b1c3d6861d09321a9c3ff85b9049a029c33586f305c20c8c290849709a2140c11487e903020dfc2fe84210fc90c8e37987f707de108413c820302ee1f9419181d48fff114437c845106c61f8e22586e08933114430e86930d8e1eb424c840508421f8c37985fd09a2060424b852107d91ff617083f08ff70524073410f8122043a3fcc0a90fd51c1e24b852107dd126622884530d261b1c30e86f3093202a42ed870708f60a0c2fe81810446134424b85210d4e0b843fbc5fd03020fba3fac41307d91266228861d044a134c24c85050fe21bca3f9c38d068d1fc635387ef85c20d223f6c2e10d4d1fae1c687e985c20d2a3f3c14905811f9613c847a8fc7114434986c70f5a1084379873b0bf91f8605383488fbf09e42fe40ef81de06aa3eec42108f51f6e0cb823e821f04bc08747d98a3212e2390c721096d1f5e0fa84170516119c3eac72b057d1f4e0a4875f08cd13660b0820905990a660328299095a14ac26c47d1825a020c03947cf84ea1d823e6c27508ed1f2e09d82c08f93020c0f080728f8f07e43e2c33b08751f0e29e85488f83029c11247bf87de1c7638e82228f7b0a2c234872b05851eee2a487b98a7a14023dbc42b086513de27b83008f6b0a2c12a47b384ce0972261c49909850aae105822e85530aa415580728f630f0c24142a7854e09023d7c0b1045d1eb62298455061d1eae16587a985460a9403947a787160f5a3d2c19900e51e8e3a083488a8f062c3cf44c18a8e13023d0c2af04811e7e13f822c899b1144239422b8456124e24984cc8ea702b4118449389261d4a3cec41908cd1e6e29a854a8f33065c10a82428f2f149426a8226832b06540d5479587de1e163c285208f270a842404791841608b23c7c5210a6a140a3c6c199053a09123c5c75507a11e260ef8787825601ca3c2c229092e1342262c49b09891e0e10080728f0314bc28ec5470a391dfe0c4822c8efb1474249852f08751dee249851307ad12f62a084bc898f151c263477984ea08ba3bbc211015a08ba3bac3d70eab1d5427f472f8e5e14723b9c5f90406199a3b8c203031a06aa3b7c70d09bd1db639784c08cef19dc00a476b8aee1aac0394769867e025228fc53d0a3d18fe31f85670029125624a8501069504ce099810a8ecf019418084a90a8213da3b2c23f048604d406e4763875e11da3b0c45108e91d7e39582c68ebb0f4c3adc4e50a2f146428b475987a61d5e2a287558a8e144a3a9c4df058d1d46394852e8e9f0844059822e8e9b0e340a183d28e97082c120474988ae110a3a3c40508e9135624d84d48e8b13343a1c54709691d0639a84d28e7f0e5c234473d872e0d1a24ec0650092129c29f849c895f0304119449180ca1244257473b8302088a39cc15502ca01ca39bc70f0a911cd624c850483a307540e8816f03791cce0a4872c8e631cac160472f8a8e137a396c2c108d21cae26f87298a8e1512393c44b0d351c9622686268e47022c121417182e20fa2390c53d09c1123e001806509161504254448d8006123c246471f87da1c76268871b8a6a148238cc493099a089238bc507057a139e24d84e68e2b151c27f471380d201ac158453b80060c04246853b09f11c4613a8474876b0c341da470f892a133a386c547099905760c6822c82a305740a880728e17190432586450e130b841a2430b86160052383c39f07620c3a382c33707220f5a381c1f5057d1c06123824b0b31) (ReplayFast.packedGroup 6 0x1904326835f06721914170822711c2170447188cb080a0fac28f85310f6e194c3d587a90f05232e321847b08ea0e7c1d888ca91c30ce431fc0a111cd089e13a827b04f218042e085e1014e0e340c082270e821fa224cc64b0c820b8446d864911c218fc30088e904f609e42e085e1071a060424c48e991c2192c32088db0c92193c19c86430ace228c2e088e782820e3427f48e58ec2194a451c8e3114620fc3c1c14f0f060b22471c15b0e470824167463f84ea1e4410582ab03421c8c31f48e1812e029c30082750555237e0f683e891bb112c32348db86c22366323844b0c99125e09f8347092e039a46bc0a10691232e22980c890b30e3419c814310b119ce46b8673083e232a46bc47508f6114c46548d5841e2052465c6430736232a469c451088523462128480919f0fdc23a463f8322062431f485987ae216421d48cd8f760b1a465c3ab019120a60a48828919307d420b885785861f8621d87bb89fa138a3d1c0a1072e1eec39f41eb85821dbc3e041e390ae178a0ddc1e903d61202011c1e303750076051801d01d612d43868715044e008c3f0401d803600743d141b7843206da083c21b020e09720ddc173037521ce43986f708960d8436f40db826a036a463c18d041a099c11648c58e1a1f02461c02d01892306105823e8f471e8c1134121822604540908055094a12a2439c0a10dd205041c686fb0d4a21cc378475f8ebe11ba45fc2730b8122f623387518ea210d245dc20b04fa08bc3c8818b113522e638d854b08cd22de2338751086512560508397092a1cfa45ac273045d22ce105888f0be61e44117818b111922c61c385018a0211a244ec271113922be37283610db522b62dd86870a11227e2ea80bf113d22ae2df80bf0a8111961c5849508c922a6279850290af09f442b47578e7e1d5c453c33902821e9a452c38b0672119417c84f10a91215e1058791045e00b40c58856914720fc16548a18a3e0faa399c38b0e65125624a8548912b1ac444a489f8baa02c4294489d85960b3c10387a8913702fc0588534913302c405f832e910f08b411a8211041e221a44bc2110aa116262c486890ecd22562be867d0ecd224e0a282c69123175c13e85f8911f174413e85f2911b174405880bf0ad11a061ca841508c917ae10885408bcb0c9419584328ab717ac2ad85e50ecd160635a86810b021d9a445c14510cd21de15082ca90df0514255441190de21dc20884ec91131b0c009800b002215722b9c6ab0ae515ae2b585e2910f02fc31f4885807200dc074488384ea0a042e1488184fe0a042dd487f85b20b6c221487d864a0ca41ea487b827a0a3c1604879827a0494073487790de0fc417184ec90eb064c11a467182820e3419c867090e70ce427f4871845e05b401680b10ab921be20383ec83a30e041a3405b80b607422b9c00b0ae521b6140847683ff0b3c165829f03fd21ae2ef87f50c651a4e32d86928cdf002c3374869850619ca433c493044921963b782c090c7147427747af8c1a1eba430c3f707d1217e04580dc90bb052409f85d090b718ac009800b00221502338c6710871216628b853690af02c429f47f381421fca42ac1e107d11f461c08389060119c629b851707ad0326005867081130324044467b801619ea3d7c0130022002c29e469380260044005853e8ad711dc22a847b0842107c32d867f002615aa339c6430ce51a3e20987fc8d17083c0c5822c8ce719fc339468784221eba341c44f0c2119fe23b847b08a61154210800a8cf7004400985088cef101421d467388ee11ec2298455084219c600980110c7d19be00980110a4d15ce00985728cab0a24312c3b70905181e0fa843a8bcf07c420487668b8b124428845a388820d422b9c0110a6915ae008853e802b162c00a45698afe17122aec58f0b4515462aa85508a8315942a0453f8ad214fa29ec5610a7914d62bb86768a6715ec29a45298b0e14ca293c5590a5114662c185268a17164c28c45098aba142a26dc56f0a110c3e2b9830e865f15c426d42d7865e0b5a27bc57309ed0c3e2b5830e8027004c187400b80160c3a008c011061d005634580148b8b19fc00a45a38d1e00522a8c5a30029150631280148a7f195400a453d8c0e005229ac67b002914ce34380148a53171400a45278d06005228cc6930029142e2f380148a1319bc00a44f78ce6005226dc67100290c26184801485b30b6400a43038606005216ac2d500290b6e16d80148943136c25044ed8a8213da001c541000513a62a084ec894b150425240658a7e0192264c4e9099113c629e84f0894f146425344f58a3213d2258c53509610c6629a831889fb14d429944f38a6a13ca1fac55107e902262a8808887eb149c1fa44b18a520fd21b7c50b06dd129e284836e863313f418c408989620222032c4a700c912ae2558064819700e4065449d806e1272217c32b085d0ba616882e887830ca41e042e785a20b9a024c0370091011e01b8046877f0ca41df40cf8072033a3e4c3330f91151e19887d08863083c2a3433d865a0cf206ec03d01b9036e01e80da87d30ccc218419b807e066a1e5c33107950d0616c834085db0b5417642ef85aa0bba0b8c2db02e10f2616d83e885e70cc41e442d785ae0bca419c1e71065013e01d804e89170a84166425f84be0192001c48b0005214e053838b105d)) (q (ReplayFast.packedGroup 6 0xd7c179452584ea09ec13c85990b2a165c0c083ed0a4a1354114897511c925f6202841308ea09e42cb497b8b6a16c420785b30b4a25dc2d7891112f316ac4bac35f12e925de1b0897488830cfc4bb8441046125de0c4819105b115161c981430a89252e4a585ac92eb112c2d64973889624023cdc79b07d5240e481861a92e300f401f82428f8f0ce44b545e5881e119c2a4851f07d60b7c168881f0a9613f42f2854d0a2e0ce43e388b712d61784213842d0b9a155c443835f0b9d23a62078339049625ac2df896f11d208d43bf88aa91d309f4474878292df0844058823092db2094233496b82820e4c2a2490d831a05dc4b2890d12ce198a486c24b11d218c43198339081e1df448649698c72092c334496782ee243a4b2c6570496189a4b1c44b0dbd258619c81f50f050ab60cc82ad047d257e2c5835f0166030c46a801492bb112c37a477585c21ee428f87e907de025c3ba49119222207a4adc657049a182240ac21510291f6e10a87da92b3112c30b49578c26093433049558896253a4a9c41708cd242622286f6825f111c4844091812204ba48cc9190c1d254622286ce927724ec36f494f8c2e0934332494d8c2a0934331494b889616ca44bc235045e06240c88896929306240c8850a928f1a1c4a1877f0ad1251634389430a661dfe107877e928702fc498494186fe0e344418476927f111c317493d88961b3a49dc44b0ded2476050891c927305dc1f686e2916711a42338397082e22ca49bc5190162174a49ac457041a09ac12e49338b7e0a04497c687125e083c2a088ab1263064411a492f8b7e1a1c116822f031222aa496c37f071a21b42df492b8cbe07d42f849298cba07d42f74927888e1b62491c9230da9249633281f50bed248e22386c892431874223861091d3092c474491f8cd6092c31d4915922a1fca48ec39708d9246e31682490c1d2466126865c922f02841cb841908d924563dc854909f1244e227863892230e2c3cd490f881e22e4486c40f07d91c06380859a9217199c1268618900f201c30e4909888a1b6a483c4470db9241622385f09207093433449018cbe093430848ff888e14ca47ec62f0492184247dc449088a18d247cc60d049218aa47bc27d046923d604b850491d71834126865a88d723ac235862091d7093447548f38a7a093429f48f186660cc423f48ef8c6e092430c48ed82ce0b32235c6030492167a20ac1f9022611ac07e841491d71c042ff48e98bbe07d431b48e78e521cfa097c12f01b92396054809f0b55237612682c08f6708343d9466f8b9619ba295c52b079d1eb622385ce843b004c008800b061e087443f44af84fa12ba275c209040220fc03980d30489122617087ac85cf122427582e691b7056c0a7807290cb0a8416582c909461f22113c37106ea089c23f45458a8a11ba265c203113a0634138822d046a0b24107804f0546066c0d5438390ca08920fdc2e10f3d0196149829509220194265846907060e3c421830103f62366206846685eb0bd424e48cd82920b1a465c72909f1151e10482010f520b2c2a383fe891f1c5424745e783f2105620a85e691930a8c39c48c587160f4a45ac51d07d522a604e80a50005218e1f5886305ed13e61c58468862f11a42338317070613e2452c7150689221e1de83b90ecd20860a488c8903312a4001809b04490326064864506be2362385c793090a116c179464b88b2116c17983e90909128e094812d09450326064864a8c9320642374641882e11ba064c6410192194432788d906c21924170840f06860e2c410870a90d30d6c1204861841622d2426c40908cd210e2f384668eb31d6423447b78a0e13543e047a791520be2232c40f05c2119407188a48f07103c40d474387161e9c289872908d119ce41381770f360fb2251c84d04810f563ad83d480a7019425180528bc30ce41ea459d83f20b1a295c75506890eee05b822e8193193c32680c90e861672064c64b0c82032431e83bb03ea178446d86490a5618040c6827f110e19cc2e088e10c8914ae326852b0c8a0d7c46e452b819218f412688db0c9205243208339077607d42f088c50a260f5c1bf838d10d217021ddc6410a56180446d86490672032431e864b0f0616740a487b7087214bc29b851d0a2e0f541eb83b706fe210c23e83bb06be1914338881f0b82101414088ca9087194c406847f090611cc401c3f711bd1ede064863d11b619243c1859d029219043268339084a10ac329880d08fe12041db828907aa1eae401851a8a5714ac2ce87838c9a1d0e1b188dc8a57236c32486410672032431e8149049a1d0c16384e50a2e0f5c1bf8783080a11cc406852b08711e0e46d8649019218f432083390292093421d87438192233431e464388fe12041db828907aa1d6c1624499876e11fa21ac4130869032632680c911b9089e15183e8819303241b1859c8193089c1af86450192101432584990c9e187c20982490bc21804138818d0acf1d0c23a40c9844e19041af86450192192c46d86490932193c326861f0672207c124851f0c0214c413a87b711c90326320835f0c8a192c327864d0192147c40f40c98a62145432088db0c920ce43db8653064603242e08141071a0f441db848308fe0a8c43040c98c86159c13d8477073e0ec447180c90f52210a113c8db0c92190c2b3864b0c9e) (ReplayFast.packedGroup 6 0x242c125863709f6106448886d112be209c0bb896c89f7082c2fc818d0f22209c448895f09f60e4c36887750a9115be01d856e8af70b843cd456f839e149637a8521889a18da09bc03b06c2039637a80e388961b7201dc2270076039407186ed129a198c1258633026e0d8422586d887b3174c05f8936826f082c34f86e30672052409b836b07b2209c0d0818d047e17d4144882087b3160c05980c311aa146209bc35f0e861b32071c0e50076089c20780e306c20d7c09b83d912b61a7434c838b0ce6025c23643d9826e103c1ec89570d96207c29088b287b30ce4232865d0d9e24640a485e50f0622ec494413792ca0f64232858e81c7039411380e312e6253a071c03b01ca14941b28227026e24344b280e30b1e23a4278413786ca103c392820b026e030405980c3055e217c12181970a4e136c3e385688a4b00ec20780e5044e14942bd856f12b61a6448e85c7121e05dc413896f017e235426d457b807615ec39cc93d0d911c964b388268af70b842acc40f10251496071844b06b31994125863481cb00ec11381cf01ca0d641b28361107215642bd85250d761abe22586ae8af7161c225857a8aef185c12486348ab3103c13985590aee192e2e785cb889617522bbc40f08ce15242bb857f8c5a113436745778f720b8446b45598d3224742e3435981ca0d6439286a086b30d64318844d0dc913fe17083970f350d6620787c706b213fc2df844d0ba913fe207827304ee1194233891b0a920d7c28f88fd12b209242ef818110d50d6620787c706b223e42e5877f0d0e250c27b4359881e1f1c27f85bf0ab209242a383590b7a0b3c03580810efe066c4b381aa89ff238c1ac856504921584232890f0aee05dc060823486b31ea42a382c8834b0b3c16482a311b5039634f85830d6e18cc1248615099617d420b80e50a8e0b3c16482a30e72236c37187c70ba5039613985d30f8e1b8c1b280e1923a1b3201dc2270076160c35b86f101c2073c10e863304ea092430a40e180761bc4113894d0cc6092c319805d80ba0d841af8359035100ee113803b0afe0694235896501c2038c07284f188961992072c0e101c6092c43440e38cbe092c31740e188a20d841af81a9076e0f642c780e1125a092c4a040e18672038407180e50f161fa2070c33905c213fc17c80e109e214541e8458f8c62092c33044ff85c20ce43d387e887b318b4125865c83531144241847f03da0f620d2c451044e06940d4820b00ba0ab41b0835f06b211fc1ecc3e9060e0c341fb847308ea0a041d9435986be0d84105845106b60f1c1ac82430886065c0d083c90f220c1c1fc8281076611ca0d4c45112b624041b0835f12ae246419c82e103520be407180e507b210143cf881e87b30ce4228847306fe13fa0d4c2e1067213bc27887150a3a14541f5840508e60dfc3f480e107ad0696113835312aa017622888f104161ffc0d2822f04620a040d081a7031206440d4823f04860abc01e80dd1076024c22183c9060e0c341fe805d08fe163c17941a584160ab422888f1026e0abc42f8243007e065c0d281a310760f6443f80c300520dac2c7847f07d20c341fe83410885163e1ef83dd01090f6622880b3011e0dac22183c907fa0fe423f83d908e504de10582ad0e960ffc09b885e8aff00ec11386a50dee240c334896904160ab42bf874b07fe0d6c4b1457f8512112c36f836106be1ba436988730bb215fc3c8827d0bf607d420980668aff082c0d081890322090c06b855c80cf052419c88568077089c0e7858f05460a94467845111e2192c10e847708ea00ec01f80670ade15941bf8405064209242b0877108460c341fb847f076e0f64179857f06be0ce43b582e1103e2284291851509ea0f4407282f88c9709ec13c82750c96092422686168c9717fc2df85df013e104c0c0878507d9163e0e782270b1e080416482cd1192114413d848307be192a464c2010592089c31c82490c3609cc32585d906ca21cc369458f88fa163c40688ce8b1f163c241848107d20c1c18683f71192233e37b844d0c712326478821d08e609ec13a83d907660d7c41cc8fd10720924434c44b0c6920e630b844d0bfd163e03785650b1e09242288561090209d446783e8839f0a840e78803807a0a1e01f8244839f0a8441c83ff0662200c0e788db050e0b3241cc2a100e21e34156843f042e120c1ad80dc90070d8440180710f1a0ab410b80dc90070a841ff833107be0f1441c848a839f0a8432583ff0662073a325c06b00e2080447641cf85420ffc0e782878412068c03981370489073e15083ff059a128c039807f039e10fc434864a839f0a8416684a305920ffc3c983e9060e0c341fb840105e60d7c1ad83b30e9609041228473042606840e782868aab060411445258a8e0b2446482ce844f16cc2da85b10b4a25ec2db8451044e167c2aa847708ea101429285af07b2120c401847e8a4b114429245558b3e11442d885b50b4a25dc2d783390aaa101420984730b2e0dfc13f82830b3216540a183d70a261c543fc89788aab16942da85af0b3e11442d885258a4a207c4bc45258672148c28f85170a6210ec21982bb084a12642f0422788a216c42d985b50b5215544be8525043b11442a3876108ee0b3c164832107c204ac14d87a90542238c4ba82270846132c10e497586420c341fb83b308fe))) (q (q (ReplayFast.packedGroup 6 0x1c2c06f803b003a13c4331835f0cba1a5c1de47df8e16037c01d801d0cae1e3c39386a10d321134053882f0c4e0e3406c827b0b8d1ede13d864a8f1f0d7c393470b844e203400e866b0df2112c370835f0d4e1aac37e86f3080a104c3ef847481b30a8443b82c901060a1c21f8971047e077406c428785421e4c241886506b60a1a355c2270d551ae601d86a68d571bcc36a881f0f1e1192251c4a30e150076126801d043e1a142c283610e7212b625688d68b0b1b2c3db85848d0b1a741b087268b0b1b2c23286e2843f0d7c1b288e8824f1bac092c6f906c21f8a051c81f0dc5007612680df043e0f34051836b06a600742c2812511661bea092c149049a0ce409288530d5219d42ba81270d99049612686d30d821634092458581460074355824d08a20ef426988090e6a1bbc23286d0877b11443e0822504461b3404f81810b9a17bc1418475110e0e3e23b841f073e15ca00ec24d0d321a5400e86a281471aac0a4824d06be1c9c07288d7067220f449d840f10521e0c23385850d0a1ae436d81f903e2153449b838f0a2e028c11185e102fa0ef440c483d849a114440482250446027c0c0864b107a2272404c14909a61c3c28b84e10bc2195446e46ab844e1bcc35388090d561b5249ec37f125d24de11284d30fb2145c07383570bc120a619c844b0292235c2bc86ad0cf2049e207890f0f06119c0c2817d03f207c42a7854d09ce135428b88dd1032049c2f0438f86720524269870f0a2e13842a483d70bc22334198884d071e07c43d346af8fc61be2092c149014e089c4148225105e0114269870f07021f6428b84e10d5e17844668125078207c42e2492f880a133248fc1f5119900763e0870f09c2134c3ec80a7029220a43fd801d05820cc4163812303ae127248cc6ed12231134319489b91362342278c4f10cbd1c9e39386a0921b189c227869a91db18cc22786d891d31b94471c44b0dad235e36c844b0dd90f560a483d50581226e226889a91a318d422786da9147113c36e489d8be2112c2fb489b889618ba41fc28911a120f622882830ec504de09b88e2907704dc41e47cb826e226a0d2c137034913ae09b84ea8b1f04dc2c740d9826e03623d2c1371145132e09b84ca8a8f04dc2a341ff826e07fa3c4c1371139002e09b800a802304dc008467f826e19fa009c13700251d0609b883e8e3f04dc3c446c7826e20ea154c13705511b0e09b87a48cf704dc33d4073826e01ca0a8c13702a11afe38f82228d770e2c41a46b7889e1b7a359c13706ee0044005830f10fd1abe053824d0ff51aae232850709aa1fa234bc74108c912b63db8464844f111422386db06c21b941af86cf043e1bd425682270f6d196e39a84648c571b4c2ec83ad073a2222306c3af07360eac33745a98dbe0d7c369459d8426090a256c6db06be1bb435084650d9d04de256813689ef207c3c08432826f04dc36186c708a2235a199c43f0ffd0cc60a5859c865b064448541378d7604dc32d84450d8e23b431541378d7618ac35b86bf081e119c2a4851f026e0cb41f583310d560b8434b433186be02f405980c30f0e13da196c6bf0e4a04de35d86b70c1a1afc20784670a9e139c09b88e906620ccc2d486b3090a0cb414487ca8b531afc207869712221aac1af86ae826f0adc09b83630d5d12b622286ba865b0cb419883e506d20d941bf85a9095a1aaa485c0b9046920d6170840f1069240e14083ba905b0504416490181a2090a47ec26b045d23e60c6823490c3030443048f184ea230e3c888c3055523b6198833311d923be28e881e91db0a8424248eb84d608b2315c44d0c5523a622286c691c70ec41cf801291b7207c304477d86721df246bc333066211fc36348d58e861c760c0871c848f091c11148c98ffa147c2988339086522ce36888a18c3216d442986e68e8b1d14073489b8842107c00944af831612ba448c40f07e108ae04f813f0455221e228886b88ea0c8423b4857841a08ba1a3c0a7068d213e04e834690870444497483987520c8c23b4317891a0c5a418c1e9035517ae10785ea8af710642bd482188c2042412e44b387f6213a067c25f0966033a40ac6870efe250c2ae481385120a2c241845d01911fd6406839b08e5125e05084968f0f00343c347e9849a1f02044c09d01111ea60fc88428f4f0ca444342e785a20b9a3c3c00f11a9162635e85888cf725c43c3446b801a11aa251c2af09450d6606f83588bdb030444d42d78bda19ea020c04105ad1c06363800b0e011e7e1398576892f0e5c24b479b8172064411844ef914a13ba3c5c2690aed1e160a481f50ebd1dd620f84748ee30e4c23747018d8e004c008850a8aef1a1c3bf89430a15119605387ee844f111409782270aee253c1af86cf0dda1aec2c3833908ca18fc37b87010ba91dae20788b68ecb25c43b240d9907e0364039474383021fd2380c27b1145179613c88308aef11142bb458f85920b2c10088da86b300ec1ac891e8b1702843f545838f1e1ff22b7c26b0efd0d66222835889f70e2c23485490f721c22235c00f1029089e22286a0843b11142d941cf8322030c4134135848604d411f413791d616a202ec46b0e02167a01dc1370076089c2c586bf0df6017410e81cf04ea23ba02ec03b026e1bec11386671216092c02e8636826f00ec11381370ade1bbc33386e70d46) (ReplayFast.packedGroup 6 0xb941a5414b82960b1203bc8810ea500de01b8076828f0934115403d841600f203dc14700f501de03b870a8f7f082c3df40b5800a02d20c3c00d030d025610b809487630a0c1d8483f88a211da41ec273108520be1268852905b09d43bf44af84e223e218fc20f095d00ae18f802a8bd7082c2f544f384d613ca3b2c6870ec9204609f80a101cd1f560fa87d512a50fe61fc83c88fa304f43e8434990220d223bec4770efa11d2414c45308aa19ba3eec3a50fb91df620f83990cdd1cae09e886e874f1764058877c823b1cac39f410380160e9c08e409581aa040c04a43498462025c20782e108ce15243dc8348902305dc4084815886a104c477852e886b07d421a481185c2103c404c8b9112120060c4855c8ff3063434b47f7872a13b23f1c38708d10ace15987b7064e023c01682d88fbf103c40f47d98322149a102c26b04091f460a284a88f7f1e443a582ab047e00b4045816d0ad11c86050891f0e421fea384c14901420e34384477d8efa17623dbc20d11d51eae14b86388f2709a440a478f84fa08b41178687005a062c2ae4783841a09a4438822c819f00e4067477d817e15723b6c0c90416115c1358935007a096a3b1c20b0efe2234117475b8322062400a47538ea624ca01ec2ab011a1e4401e802d02de21fa03dc4e109ca12dc28b807b01d50b160fc833b0fee0b123a9c7490efe1e44361802d11591d263bf8235045e06440c682110a111cb604b822e8e1700640294709858e1db408946c384161ffa35fc75b05811ae62108692897b12f425446af872e1cb2355c47710d60ddc1d9438987120cdc1eb43b18762108423c4697816e23da342c77f0eee2524485850a8cef08443a9465b8efe0cb43bb8568825b04b41e5460788260ce4303462b8efe1ddc29a82f91215187e0fa860d8f561fc2277c75b0e990bde20981f50efa1a3a085c25b02160982098c2e109de0bda085c131021515060b785408b3b02e443a458585020a0c2ee457f832608ca03dc07b07ad00ae01582ec864f083447e42b3841a1d22037c5f505c217a2036c2970522187a01fc143064d00f601e803f00da01bc401859d056514ae225865e89eb0ce434c44f384da1772102c2670bf5061e0c381ab03fa08140394327871a0c9c3fc44d1833206aa250c189032215a221cc189032214fa17cc189032214d205ac04b016a0be207ac04d02ae03d217cc0f5029b053417c42bb88ae0aea1d5c3670d910d5617088a4864f1ee440840ab815602d429942d1888e1a6a0b0c0b3018621fa0a9c01d124103660058013064d011e0b0815300e5007602380d906d2011c06c836706c623a439c8727003a24ec46b86bb01c9007606c836311d200741d583670e721c9c22882d111ae0b8438485030e360fac1f7840503021d8413c889c85a30dfc1c687b708ed036600e894b06c200744a5835506be16ac1d585af01b216942da85b10d7616dc228827b05a10eae1d5840786c60ef21f9c9070df90f4648486fe873f1aec3164021804204821aac59b089a16ca193c0110aa10be60ab807285a7002c00880130a310aee1368474845317cc20f82868443114424041858672218a023c3d1008e0d8c023835f003a00ec2d885ab0b4a0d8417085af09f616dc22884d10f7e08940c088e50b2e16541418477110e11d41cf841f0f9600440058550808f00744a58369003a252c27888e906ce235c39c872705c213ec49d80e506720614023822107de148c28f82bb09ea1cd429886db05ee0d141f9837f125e10ca023c2e109f624ec268833908a20d2402385070a06052c0fc84e709fa0b0c41f8438830b0b8426884510f7e08940c080a9113a192c1418477110e11d41bf839f080a107c295886306aa0a9a023c33909f624ec170801d04520d240c081850a061ee444e84f30e36145417c82f707d6011c1698327080a101c25084750fa20a0c3f881430c95134626984d10e6a1c6c1a2893d07d514364b886c70d850aee17083390a46147c27a87350a2e14c417b870906aa0dfc2f084cd057619da261c2f3090d12b647d88008947112449f43d1877a0d8c00e83aa877b04bc35743ab843a16e21abc3430c1a18aa1a3c3ab07361c02153c00b0022004c29942878022002c0098568844f0044009800b0a51084e10982a6824f1b24021c44f0c59007611380df003a049c10f868500860d8401d85848087089c06f8287003a087c39c84ad0d09007606f801d0076037c113801d050e0d7c35c80430dfe205c355428780761aba00ec043003a0a1c1a3835f06ae0ef41e880d90946029c41787c10716134c32d86f089471b3436886d3081e1f1c48785cd030209dc2f743d1919e214c2bf43bd8cd2214c32e4357844e1bfc42986d4868f010c14383cd003a089c278893b0d5e226c15080e511ae0ce42078783116e07bc21284a305990a1e3c786a510a61a62021c3cd044e037c406870b00761f7c34b804306be0ef42698735050e09ec168857f08ca2462168c2a10f26120c1ad83c70f1a0fa418383f707661332143c227101a11dc143837f068e15fa021c3cd01be0dac07288d70672010c13c88d5113905f60c086be8087089c406847508ee1d8c202837f0c96027c0a0882d044a00dc02184d309a21f6426185170e36039c08983d107d60fb4043811f06ae0db4168817d000614341e046978fbe)) (q (ReplayFast.packedGroup 6 0x125c04481a10461022604b888d091e12d43fd4079851200e400f843f048208fc1b082ad01be01661ff81a1078a217c41340398002032400f828b087e18dc31983490c4d007e000828901920a2c00f806d0c76082c11f8039006b1bac2828097006900e60368124803f0004064828b051200e43a580c7003e016401e807501be00ec0c68497104e23d42e84059803e118c15b805900ea0a1418088f5055501d63a5820b0fb6006c04980d508860f2418683fd098501663a5846306860adc06f80d700b20a1446140598e96035c00dc111041608f43ed887f0036014e0c88826807b1d2c1ad848280730a24145801f001a18c200fc0df0f62120c1e2801f04161d2c42f823f006b0684413401f90d218ba006c149071618943ac400185120004194800d0d62052400f85c901421dba00fc00d0d6201b4362845d0ae20bfc17e82fb00c6018402f820d04d2041c01a855b036e007c43f4035829221f42898729071611bc20c86b4801b01b4362845d06861ec400687a30b91003622e8481041a09a40068571041a09a4410810704ba096c08281e7080201cc0a881b700b22264081832e80470dec099401f817e15fa00dc0bf115608f443f40038cf215e43b34001800604fc0008152801b117441081070902096c1a0883302ea110a000c1bf00060ae40a2813d027e093c144806d056e000401e8417001a0a6423381db082e1d42006c00d041a00d42ab856304d2041c3ed894310fd000600182b905120a4c227806d027e00340a48145027a164439580010fa1003622e878b0bb500062c8849104be143c1df801b082e0834090823304ba096c07b81ad001a00043f188d90d0213b2000c001082e153c26481c700a60e541898648803716440df820d0036072434486fd04ba096c0e880f7035a05a4006840d0fc6129c2a6400d801a1f8c46c87f708dd00362a1854f0112132424681c7003e0712001c0df00da0a2401c81bf0006092c1ac87a3041a08f4006807504ba096c42b823f011a05cc011830b005a1e4203ac2690076176a006c45d08be118418a85930c76176c38080b10fb602fc18140038006047401c81d700060e5c006822b0246125a006c3970142153c262811503822472001c03900060b1c26f872912a600e40df800d051201b415b844f0079003601c81bf051201b415b803d00060b1c26f88cb052a0a4c036803900060b1c26f872909c611a410682890036072412d81bf0dfa07440dc800d04ba032c03a8073020a17441b085ce800700e40df828900da0adc0fa8003007b006c10681c904ba096c01e877f00f100f601e863a86031efc31841d1841a006c0e4807904b5000e01c81d703e607d40368295060208ac227854d0a2e15243dc854f0936006c1068003110a2314248851107821cb40e8422b8fc60fcc20e846e803709a42eb40038a9a083414481c90b220484119849104ba144407b83bf094e103437e820d05120724090825b046616442a487b90a9e006c00180a50455000e2a1820d05120724090825d01ee022412d8591095208cc0df800302d201e64198480803706b4264849b0036025c052805300f10c0614a803903ae07cc0fa806d070e0e541f9854b089e032e1c581c90512164406541c988ba1bf2065c4910a5a0e541c3838b041a0a24090823304b60c0420681ad085d006e0d681bf01ce03ac01b81c90036032c0b4817b10661204379442f8962113421743f383e607d446c8588862b117431d87650bb508ce33e876d0d210486127826907e6176c3d885d080f307240bb8232807301b406f8039118e00ec2fe403982a6239c26f803903ae0b1a01cc153023a125c01c839701421cfc2a78549093613143dc80eb022a0d2c03c8019062a048208ec11d058d1dbe247851311891db63d88678894f0e1c253415382a6231c3bf88ad128616ea2c8c5910afa15e422e87b08ecb09a4155464788aa0042251c27f0c550fce32382690b9d091e0c08246823f047c08942d1803a184a148c20b0ec9087622786c882a709a413385ba80db0a441af815305220d7c036412f869e11da036c47d07e604bc148806d043a0b441b284a30d86249c482841303ea111403386e487ab0ce41ea429185222542280c28105cb250c343877f0a690a4617284450de901b6097806d05220d7c280414783ea06040a34501803a183c1728618852301b40a9c47d02a501b6231829100d9103620e840d06010d6615b83588707137c3f3424d849a04fc04f8382825f14041af812e8ea7030c05980148e07082c40245018e06111436784450dee0b9437782e5088a1b941c5850105c21a8a385c18d04fa17b611a822d041e17b2381c36108fa248c17283f28c1b00c416a42478e061dbc123406d80da1eaa2a0c0c301661542256c19110010b96172801d088a185a08fc11f010e033a203c241045a08bc3bf880301ae00b443f424588ae09ac106825b126a0914116822f0efe200c016808d06150916361802304890b9647d82e5043a11f42228291052e101c088828105561dfc44f440790ba1b942ea86c3071a17dc30f86a0852f0d841de429188fa0adc14482910ed901b6144829700da24d4106845704d61edc193825b005a02342a043d18016004c43f42e5803a111430b847d095a082c222847d07a21a841a486ec843b087423e8406858b0e340a1860c8457) (ReplayFast.packedGroup 6 0x171c0fa809d0ba500de44085bb110e1df2001c0370006033e00e861a800700dc00e86190006137c28e86150fbe1822001c6190c0a157c305800105820afc09e80030a921854304851f0fbd03361b0889a818f00742de40a5803a1842048c6a50c0e1bc201bc0370bb20244105878f0bf61bec0fa80010d4a1bc404ec413103e1cbc15f4091919e00de01b85cb0bae00042e785c706c2174442e838b0d7e1fc201bc03701220d4c06f809d000209f41a9895d0faa227204ec79105561a1c1488177017e05b428c890f0eb5024600080910e66027444787d50dcd027610583610dba1b641a4869a812300044a282ab06c2025c3b1848f070500de01b8001012209a413e80c90e6602741b0862f0be21f5c36e409d911e1b9c3eb863081232514000873306c2251a044c1710885021e398846680fb082c0ae401b841625c2001c6810fc61ea2000c00100da000c25d4001800601b4006800300da1b8403e823700021bfc19182890416021c375824101ae006c37e85db0d4e23843794087800601b41b086e080fb01b4001863b06860a2400086ff06460a2c3298089001a083449a826b00fa0424435808708e90226001806d0c760a2c32980010dfe0a24191800d041a09ac23b886b08ea0e64043c4b30e0101660c086e2808b178402280588007007406f803b000501662e283c0807b0f242214003807a000c02c895880fb09ac355407b861e01f202cc06d06460d4c144834301be021c01bc3531135008614088388007000430d86c10b1a00f41a9828900f61d2c063805908b611640018889051a0c4437d8089029200dc2ec80a110220e3425a84b709821c5427081150696247c1988020806f0524147828d05121d2c063820b00021a34360858d02221e3c2fd891f03ea137c27084e71056131c25b80370ff6025c04e80a5104e05dc0e181b304a206c429d838107720dba044c00105120d4c105823f01be1ba402ec74b0416022202cc0df00020a243a58091018e082c11f86c10b1a1bec02c8149019a1944146805d00020a2406f8059079a08dc03a40cd80020a243c187b30bb21c842fd4059841608fc3a580590dd101ee000891280bb17640508811071a12d425b84c10e2a138428a81150696247c1988705004100f602e828b051201b41a180df00f60c8c01e86110c5e021e105874b06d608fc02cc1bb00b100f6144806d00f60c8c3d8805d007a184c30c81490516182c1468221090610941db80cd0b7a02841c6874d0a36139c24d84c50662021a066c06d064618543048339102a13dc2c28746807b0a24145803c810f047c408407d80220f4201ec06d064601f401e806d06461ec431881490442120c49683b7078e0f4c28d84e7123e177c13f888708ea0fdc42d407d80da0c8c01e863680f70174000861b0dbe0004145863900020a243a580d70fb612b4413807990e60e9a02ec05d0002000c30880790c020a24000861b0f62184c24183b7078e01ec13784f30b7a13bc48f407b910e11d442287ae80bb032403c80010512037c03d805d0dbe24d4048824480bb0174106800100060a2403e826b080d01f600082890dd2052403e820504d2247c2ec84e1014212dc07380c70e9501f6106825b0e960aac3c880d7005a05bc2ae407b841a0004001828900f61b7c135825b0442221c23b840106ee0a9a03dc079041a0004001828900f609ac03e407b80ba0004001858d0d8218e43748293052a0524066820504d2247c0fa85d909c21394050838d0e1212dc28b87fb00f60f4c043836d097a0402066c0010dd20834144825d01ee1e4c46385d90bf607d4384405d8002000c14487b1041a1b7c135886b08ea11dc12d83fb00b901e61448001000601e437d86190dba193c135820d080d024e1c6811280fb096c241848110d611dc1e38401012501e6144800100f2000c1a186fb0c3218dc36e864f04d6083412d8221110e204c23b84010d660f1c03e409380261aca03ec137076501e600187b10db901761cc82a68007114422e8650800301b40008003001b007430e4003803a0004006845d08b2116c02e8003046e182c2af86050c2618043d7814907160a3414783110eb211a42a1854f0a92153426b84e709361ee428b884f07ae032c163809300fa14141dc825f09521e9c3d188a9097e01e2065c0df0075024e0a4806d058e01f412f80cf0a1e039c07483c1014a0bd4458400d803a017400082890019017600e800106c2007a01ac4df0e52203c30a401f92b21842001c00100060a34147828b0bfe1fa43878549014e158c3118629056e037c02e84690fc60e5431b884d0f52222c3b340038002000c01a829505260adc06f805d003e024c41787c10d6219f42be870f09c2152442686810fc61ea444988948127007c00080030c2605241c584690a9a145c046c7f10c1100d62ff882f0c61007e000800301be0adc02e88a0801b00343094003806a032400082b701be0174001801d0bfd000e000828905260a541e6845d0f62007c42686810fc6119c227806d0b2208cc30886ad0006179c3e081450925000e3568002807303343a240358192117414486370f62228a00fc54f09aa113c3e0861080030a240368001003e10fc01c8653051618ec036823f052e00d2044c2ad00b101e607f81b504ad00e600f843f051200e406f87db047e090406380790076)))) (q (q (q (ReplayFast.packedGroup 6 0x3a428c406580aa0d7c44d405987261fc202ac05900aa025c0008049012601760c6882680ab000409380010c5a1b4c024801d0002183c46386d100aa032202cc0010da6012400e800101be183c46386d10192016431688bb0b9a04fc03286d100ba024620786cc80cb04fc00086d10cea15d435483610d961a641c987f10a36144c27384c50e5221ec20a82c680b3000410e805585160d4c00083610d9a019440781490e6101160a482250972134c28b87f1070a0112024c0eb012203fc02480df06ca11ac02a845101ca039c44e885d03ea040c02c891f020a138c0a384fd02021a7a02cc6e30c26027c02c87970e85040e2e985d10206171a073c45106ca11f4105801b02c2209c22081a1088604d41fc81710fea0ff403ac2f308fd0156024809106ca03ac02a807501ce17ec2fa85f30bd203a620787c681cf087c0fa891f09c613f408386f10826039a03ac0750ba1015604880ff01be11ac02480010df601542eb85f90dde20dc1c980e90ea619ca075c35f01230004075873880bb082c1b5809100b9041e1c9808c81d700042f7800101d61b42080c339099e190a07fc525113600041af85ef01d7000434c83610d9a040c36540cf80021b42046c4170f0901d62ec85bb082e07d448f84e309fa1f0c2e340658d960d7c36b404980020124228806501d611440008075075e0d942398405011a07d407f891f019e137c271851d09fa10ec19c87430d3d03fe37188d50c250236377817d0c3101d636686d111aa183a024c0750bf6000402485f50bde17e404680ea81230a24043408d841603044b3823080eb01d441b86fb08261bc203ac08d00ea10fc07f8107018208c40bb8101123e137c271872909fa0242080c6ef104a040207fc3650dd21b8c233854f0a92135428f873b0c26030449c823080eb03fc03a8107803a041630486190c2a040e48f87bb0c0d01d6024808d01fe05241b2823706be01d414482c109be138c39484fd0202024623380908203119c37d40ff809202341b280010dd21b8c02a80ff02fa184a07fc365046e1f541af828900e903a600e80ce81cf1f0c35240cf8c12186404dc33903ea1f8448f408d80021b4c0248001056e037c3688929011a1f4c365408d8da21b3407383610da2183c10587d50512017602e823e80930004024845100ca03ac000804908a2019404685ff0c660604111870f09c203fc48f8636811b0124046801d00021144032835f0d050236000804908a2024c032c86d075e1402024c08d0092177c31c8637082e026a024c065011a01240754065811a0124067814900ca0b0400e84df0e521e7430a4093803a183a032c09306be019204dc1f50fa5019622786ad0cf218442bc80648127000435485750cea183c032c065012501260a480010092026c2fd82c10bf2137c394880f0be9026e000809b089e16a204dc0010092052416084df0e5220dc2334049851601240644093919a137c38687290446089446c817902fe026c18b4065852a0a4c0f980650e6e03a2046c0010126023406440938002024c07fc62d06ca18c2049c0010092024c075c01d0bb9024e000804908ba024c16840e9844605e4074409381d60d84227861101261b72075c00105121ec41b2812681d3088c0bf881881cf06044874093848e1b62046c055011a0d9437486310fae17ca046c0010c5a1b2c1b0821c80ab1b441b286e6809309a410686870bda201417c40398072089201bc371035100660bb82f680070d54289400180da0adc0018001100e0d6437e86a700321b0c07385fd0bb607d437c86f30826112c42c86e106c21baa00cc06d00061bfc379800300da000415b86a70dfa201c1ac820b069100060368003006e1bac0a486fd00020b0426f8729011a1bfc00c85db01ce003200cc14900020b0427285170712138425b84df0e2a130426e806d00061a4436280a1071a024c08a874d01d621e40a587f106960db400c8049093a127c25284e909da0154174840b035e10a41fa40e7850215da046c06d00061bac1c5881708dd00de14b800381be00ec01b80030686037c1b540038006039c074838d014204fc00082c109be139438c8517011a1862074c0e7006e184c001813f000207aa073c03700da000c09f800106861abc439832303520edc1e380e7071a1d7416040e78d3a1b8c37380e903ea039a074c5f304fe11d44358228806f03a401b801d12b103de050873c81d300dc001813f00020d840f58610806f03341b0800301d200dc43986c312ba1c9c050813f00020adc46b844b0fde249438b40e9819a0d84001813f00021b7434d86af10e60adc36186d90be224ac073c413057a1cbc40f40d584d615bc15983f908e9032e020835c806f000c09f80010d5d000e065801d000500860c087fc8007008401b8613029216f403680030646000406a82c109c6139427e851701ce0dfc04640e7829211dc2668585080a07d43048339086e109432140d58042186201bc0210b7a000c03688390b0a18640fa8001057e0ea4266840509be147446d86148043008401b806d0002217400183230bae0b0427184e509fa145c073888101aa1742073c5d70ba211dc1bf87f10b8d03562e386070ba500de0108036813b04ac158403780060a040008343128e1dfc4a186870352005426d83b707a9008603680030646000401085d7006e) (ReplayFast.packedGroup 6 0x7430986e904ea251a094c01d0c261ba413a822f046a08442504121816a034c039405384f2014c33f87e508ee15a4210864681070b2c0ee8129010601ca002c0050241022600280888293001430640d5800a03520a3c0050881011e0028046828b00140d2413f800a13aa09ec005099504de0028546826700140ff412f800a1e22093c00510fd048e00282d4823f0014184411d800a0c2a08cc0050e81045e002871e822b0014363410b800a0aa2083c0050f9101ce002807281b7001441d409181221b4201bc0db00da00dc28540db800a036c2ae82b705b20b6c12588f30bd601b4469850a81b7037c036850b0076118c03680350a1501161358044819f09d41674023803a14f2002c005089a006a002c1070aca00142f58970801f11742408483001e20cc12d82590436008a007c00f0432008c12e40cd84f21dd202cc14300b1022602380f10f19006e00d801d0c2d006e2c380cd0cca006c03686f902161b3c00085b30112036c37b408984d60c9c3db80890172033a00dc01b02170334085401b8d9e006c08a86ed019a199403686f9000216cc1b486e50dee114408c86a105c20d1428187b90e3614541f88177022e17540a1811e82330dfc1c6886d0ba9045636780cd0cca00042d980db86d2048c372401b880a006c37b86f5081e1bb200dc0cd0cca01b437c80010b660da4372801b0c6a19341458451099a11d41bf827f05021a842fb85d50286187c37a40cd803618d422786f5019a09d437b82730baa1b6c45780db06be16cc09786ce821f0e5c2bd40db86c61b6a066c6ed026603342fb80db0dca1bd420983650d9e1a8408c85d50142208a079c1fb0d1d036e37a80cd0bee104c08786f7079a04cc06f80f30036049c36781190baa036c11681770d42160c2c540db905a10fc06d836a821f1bd440785490a3e049c36787df0d41033608a86cf021e047437b81330036033437286a10b161ee428a88a70de904760998115021e044434580df01e6006c08e81370666036e3e6847510d60ecc1fc837106e6036a09bc01b11a1036e22180cb0422036a08ec7dd023a1f3423a8399083e089a08ec45508a6089a08ac74f022a1a2c08e8234826716cc3bb877f065a14a2079c0f30dd904be3ab86a081e7049c36782cb0b0e03cc2d982c91076163c37a81550baa1b9447086a081e70b2c2c38047040203cc0c881890eee14a2079c235017202b407981950a51043e08785d4824f1d3c3bf852903220496061823482331a1c4a1811882430b3c165829f107504760618528823702b4420401b8416006c11681210d9e04743328001023616ca08ec1210416006c116822f005a04740928111018a022c0d08242824b006c2c387a50ba90486105801b045a08bc016874f0231006e00d86e502420d94367412180361b941b485b3024200042ea82730cc9048600d86e506d216cc00080a10cca09d413886f70bee0e5c23684170de9006e00d86cf024209cc13a85d50dee0e3437a86a1106a1bb200dc01b04ea042e332806d0df20d9c085401b8036175437b86a106ce16cc37680e90de9006e00d82730df201b4332412182421bdc091c6ed07161a8441a86f48243082c33280010b66240c2ea838d02861a8437682e1068a1ee428a811f8fe21bd208ec20b045a046e1178777005a04663bf852881eb034410b80f50a19045e08886f7050208d4116820f113d04560c9818b0a51043e343868b113e21d4294410b80ea16ca084c3930c81041e00e8560820b000401b86d502070d7c3704101883e1ae207fc9150b85039e22380e681d709a42e140e786be197a06bc36309e1033e22e820d02de21fc0478443080605c2044c20d045a1ddc1dd845d04c2042c186837d0111025606f8075807600da032c06d0daa00042dc405388f611dc22a87ca80930c141868422808b115c23b403d803a180a015c197030d000e00187f080370304105803d12e2006c2208350803703041058231006208bc134803d00560bb4182831b0036011201ec20b007a03044b88440807b1c0c08b827d075a0e741d18861041603040888053001e0254008876908b2035c221803d07fa121c1a6804880a7082c032845908860f9c029820b12e20b6a032c37f06ae0a1c349800b00260b5c16984690a9613f400a860709b5012610580c1067e0d4402480d70ed2045c1554049875a0e74008833f0416116422183fd07460abc03a401b8182218410582ab055a006c118828104fa04640a68151088205dc1a882dd009100f61798379061a00f2024c03b00ca01242d285b70b5e165c2d889610b69019633486670bc6198c20b8808808b082c08d810f0482090c4b886c7033a067c0424037806a012400e8037008a0d7c00f405588961842022c451031a09fc0978234806f114423e800101be1aa42ba80550b9a04fc0678065019200dc30788e501ce1b2c1b58353044a219c34c870f03e20114270887a81cf00041b08738806f114413f888708ea11dc20f8573073200da032c00108a201542e6826d118e0aec44384770c1e107c2b983750512093202ac28307620e3c23a4035803a0154024800101be01941b2835f08d6039c30d86130c3205240758289006a0b02075c61906ca184c304833902921854407840f0a9a22dc28b84250bc20edc24240e780ba1c2c06180b30ea615742b4852709b6)) (q (ReplayFast.packedGroup 6 0x2ee05780bb0a65008e011850d05421362077c4450dc1008e011810b035603bc11c82cc8217068c09f40238416085c10a804b0045027623f8483022a042c0f6809c822f09d43bb882d0a4e1f6405c81ae81d7045c13180ea822f22fc31e41138bfe20f42df400d80760032081c2f10261024e335880d019a0d1c23b40778eee1674345850a8077024c2dc803b0002202a01dc66b0f3e00ec08986fe807719ac081820b0126046403b8275105a1b5447882ab0646023c08b844307f205c423c83070075045e13a8005800a016a089c5db0cd6024c2dc8117006a205c48e410382261b5431d844f0205045e08b86ff0233203413a87cd0e9e0d3c4a481ae822f1e7c2ed86fd0de6087c353809301d216e2089c6f30fda024c2dc80010cd6044c37f82750646045c281871b08ea101440f86a68227044c2ed8093092a16e208bc0930b72000433581170142046208bc1170dfe024c2dc80010cd60d2c1cb81198f3e176a08bc0930b72000433583230f3e176c050834b06fe1f32089c0930b7200043cf866a81270d9c36a86f30d4e1a1404985fd04fe1bfc37e86bb0295024e37983670daa1a9c170836300361b840a586fd05e2104c0c24087890602740164059812600d60e080870cba00d4369827505ca1b5402c81ad026e05cc1674035806a070436a4035806a17bc043865d0d9a1b44209869902260ce440d81ef0036112c36483630b5603a42e682730289044e0968738810f01b436a81bb0d9a021c03686d50da200d42f7814b0d32181c19c85390a5e14dc27387290a2e254c369880d022620fc23a886b06fe108c1e783f70931044e01a85ef0daa07d40898091856e04440a18285058617844068654810f00d42f786d10826021c13582690da6173404885ab029613d42a2409180da025436a408780da1b5404a81b4800b04640b28004802303ec07e801080b70b24165815501b5016636a80350da620340d687cf10d6108c01dc30d030d00d601a840500761b540ae8058807700d401d805981221b4a01dc06d0cba09c43458117006a1014463847508a6115421f8573045a064c22485350c5a022c099805b040e19ea01ac059006a021c32e806d0daa0574369806d0daa00ec36887f902961a642e683390a89021e02c8271031a03cc101807f80fe0b3a01ac0350daa01b432e8203010d045e3458235022e08ba043c0350daa01b432e827100b20b24167818d00fd00d601a865d00fb09c403e813c806b231c322805902ba1b4c097862d051600d42d587f9029606cc043412f8da201640ae86d3025e203c366415d84fe1d82097c54d0a2e06e203fc1d5039a01fc097405b860e0b2414e805b023104be09581b0822f064c108853480b30164369815d0b56108420f857304fe115423b83710862045c29a82110ffd045e218827f118e064c3c882350c5a00a422486d50906045c04a865c822f04bc151811710a1057625186d280b3016432e82710d16057429a81930f22070409e86d48383111400d415d80b21974138821102b9016602c806d0da9016636884670a9a145c23181b9032a06342d586970d32052c02c85cc837322ec2e681b9029606ee04a85aa8373016434c41b782aa059403941b58c5616aa0d9c1430b9906c60f2807282270a042e6406382ea0544031409981f6026408941af84ea08d20d6c4510f990046008853a8353004420841a5802212a20cec011095501de13a879080c701b434940618efe14fa02fc0b700c6017c05880bf00c214fa031c0b700be02dc00080bf01621544030c27d0d15017e2cb80010bc5004617f82fd05f6018c030805f0b021af400886c106560c943b540118022069432c40118036111403b801d0c1609d40ce86c5101a1f3c0a98847002101de0d485a700360074305819d06560c941af86bd0d2a1ad435484f70c7e113420980768353007430581a50cb220b413a8777065a0cba0d2c19d00da1b1404a83630b4d067635681978896006a008c47710d605d40084039849200e20cac359006900862098020831709243e04167879a059a0c3c3cd076505fe1e6836a82fb0f341e54179879a0bca016c3e5005905960b2802c82ab05540164175873200b20b9c3e10059058e0b1802c82df0f7c016416d87ba00b20b4c3e3005905861ed802c82bf0f140164153878600b20a8c3a5005905361d0802c82970da4016412d86c200b2009c15f00590046009801100160cba094c0db059903be023819901de1e32079c20304e20b22051c0d1042500b601682d080a7085c480402d80a600b400d4075881e2472016c6e300ea03cc36580010cc2037c01686e70d3a0dac20782e10146148c39a8129027a17cc09689470ba20e5c050834a825b03cc36580010cc200b4139810f0ba104a610582a104820d6c42540f380360d7c4714075888a1baa016c02d0cc201b437580f306ce01d42d740f3805a1984365800100a716bc1b188e8805b1ba400e861304ea196c0a585d10b5e014c36580a1005a0dfc00e86130dd209d434e86e305c20d2c281871b103e0fbc065c40502ee159a029c02d069e04a2016c14b003a184c3748275107e11dc21f843d08aa1de41168053005a1d3c250402d805a031404581a706d6033c09680ca80a71ba400e861304ea11dc21f822d0dc6114c37380530be605dc3bc809706ce1b2c079869c8297) (ReplayFast.packedGroup 6 0x1f402d8031069e0462018c0310016034c04980cf0e9e0d7c08a88fe8063038c027805b00de00c43a782350186142c22485ea80b7002c073866a809f002c012820f022e00c4334866700aa170c05280ba806301bc116400b80da00ec027820f04220d9c014803101a6048c41f8887073604340054031809e082c018404f86ce013c012806300fe016a031c74906ce030c059877f0051016e04a80150b6e16542d880cd0b49013e0698451024620fc443839b021a01ea018c01b06ce0654226859a805b237c23f4029806e1542012c21f009e00a402a8035004a01fc06986690cce01d420786628053052c012807f01a6013c01a80010b6e16541cb85a5006a00042db8015106a01e2012c04f043e048401a814b004a05dc0728079005200b42a88211045e025c05a402d8002199c32b86690a7e103c3fe86870a46170c39a80f68053016c0a5821f006a013c23e83230051009602d814b043e00d4027822d087e0094014c0d1000200c2012c05b045a10fc11a814b043e013c01a805f042203140148087004a08343c8806b0242018c042847f005a0ed40de885501e9021601a816d02be0ac40398481010a10940f78015117a103c03c4087810e12040f081e701e9021e0f281df01e900b6241847f005a1c4c0f6833d060e0c740de810080d7016c027817302de05a40718791045a10fc106809d00d6021a05ac4890b4901e605a866280eb000448e85c280c701e42db405b80b6013e027811880b7016c092866b0cce0154031866901de18840f1821f0b8601d401a40ef824a03ba02dc0bb00de0484027822f046a08440728518809f01bc071805b02060b3c0db804f1061049610f814b00c9018e069856b00c6114c086847481df1124335403181de00c2024c1bf009102460df80908127024c018412382ba00c203ec07d006101de03b803082431a2c018405d80ba00c208cc4af0061045e18f8030822b19fc018410d883e00c2085c1bf0845040e10180308203074c01840f384ce00c2072c1930061038e0c68030818f09dc018407f84fa00c2037c2710061005600a8667018e025408085b4802b00542da80230a490056377801b002a04b4071401580de1bec00e861901ca00542eb82b70d46162c281871b0e0e207c0bb8405106e00c43b980f304e201fa037c01d0c32039400a85d7020601bc3514103803a186413a801b000a1482072c6d106be039200ac2730d0e1dfc4a1801482030d8c07240f5839600c2077c27f02ba11dc0ba810081af00d4307404584d60834022886b08ea0ddc25982d281a709fc01840d1825a252a010c71d0041033e2188030819b0ce42078544819710ec0ec8432818f1bf4036866681771bcc0368662816b00042d840af8b5a000436440ab803a007a052c0e90cad015606b859e803f007c0e0861c803f007c2cc83670c1e186430a814b06c6182430886bb0672186c019801a803f0154096801e80ab182430a801b014a183c1af8054814b02ac30c86bb015e186c29187350b1616f413d80a4815f1aec40f861b08a2020a055c0950c0502a61c981430ebd003e14d85e5001d029609b81448113028c12780c701121764052835f0c9501a63bf8068814b174c2e686bb0b8d02262e982b7105a220c00d8069006a02243e7847b08ea176c21f882908561ffc1168151006205dc2e384131191022604480a3825a192a044c40500360adc44185d3011220fc3e685db087e10ac11681771192171a044c82d056e220c034832108e2061c02482b7110621ac3e6811704061b0c2f280cd00fa033c09582b50cde059c0ba4083880a104c23a8279006100ce17882e10066040a034c74f0fb20494293405784220472025c1f70f8900fe04182c8806317e42f485f5009600c42fd86bb0bde0d7c44e4031807e00c4025803f0bea00742ee827500ae16ec416874900d217bc2f4806f84ea162c281871b0e0e032c40f40698e9e030c2844057803a17740888275105a250c456404d8a0e13540c5404b825a2272018c0310bc5011e21388bc807f165c00d803f0bc6008c22685de807f01b42fe801b0bea17a41b385ef00de0d8c2fc85f102961aec17883390bf604c4019c93d10c500c603680950bf9009e0188026805f22042ec402b8f4e1d32003c363000d002600e8614800f00ac003800906ce0bba003c00700a600ac0a486dd024600bc01f86d90046197c34d88270c2200cc0a54007807e00ac36c8199000e048c023820b0476184405a81810b9e1b6401582dd075602a43ca40478056001c091879b0149001e015804b000e085c06880a301a61e840238305021a0bbc0578768808f001c176403f8be21b7401582dd0db2156436f86c3014900ae36c804b0046197c34d86dd005614341058217042a052c30880470a6600cc2f8818f011204842e7803f075500ce30387810e8500ae36e869b0db2008c32f802b0be2104c019851f0a62181c0a54033903e0eaa015c04d00d21b7434d86d90046197c01580f5031e015c01980b9017602ac30886c901de173a07ac6dd0d361b64011865f0a66014c0d080d30b9e0eac07786770c2103be01f814a81a7012c05580f48097008c32f806d0dc1011e025804d008e14ca044c1fd09a1011e10a850c80470d8c01180d30112036c24583bc8047008c3c68047077a069c24540238036008c0cb836301dd))) (q (q (ReplayFast.packedGroup 6 0x1fc032404380c600fc002807300da010c0138069843e01a401a891a80d3245c04a801f049200ec3134061821e1a6a021c03f00da001403180610043005410f8043122e113c08980210c4d018603f80db00d2005410f86c900c21a6a036c03f00e6018c0348005009b01340398015043e103c013805b123a010a026c62f043e002c36480270d36007c170804d00b501960b7812880c701a40a5894a80c3008400f810f00f501262d68163025100fe10f803e8083052c068403f807a052c00d812d089602ba014c0b1005100ce03c802302aa06dc0cc878d047e212410b80a100d20372004c07710a900160028008805f01e401f402782ca1c8a00bc20900e5001600580050de2005c3318027012a00bc1b385b1043e20dc37787c70d3d00be00286f1002e198c04a800b106e1b3448e80630b61009e00580050de220dc032877f0b62009c0528519046a030c07080b0804f01942d8800b000a1bc441b82110e9e08bc366891d0125001600b866304ea0014013802f00c207bc16482cf025602dc416808100660294108874f0ef20124047808b101a1154044804106ba05fa019c7910065018600b866304ea20b4030874f014a146406181ae80c3005c331801b005e16c401380050dde00d4024880d085619c434f404984ea002c3e6847510d6011602480b4805f005c331827500c9009e00b866304ea009c108820f07b224c428c4027802e198c13a8779045a024c0524005802e198c13a801b000a244200bc017005e009c2d8402f802e18cc00586ef03ea01b4030814b005e0d9c40680590d3e0b14144828b008a0322017c1430dde1bc41c9802f0211005e0cb86d9000e0adc1af801680c30adc0308017011a0214005809b002a20dc0fa869f103a087a030c2b7010a02340378060814b06440c4851880df08c43cd81890a32014c0cf806f0235026e378809f045d0236005820f0422146400685b1056e02140c88235013e1bc404680590296005441b838b0d3e07d419c8648811b00341b385b0810b024402f801680df03c4052867a80a30cd4028401180220952006c0ab00160034000821f00b1003603780ab001a0dfc105801506b2000402c808d0c72113c1af86de80df02ac105803900de009e1ac80270c6501be055800100b200340a6820b002a019e1ac891f09c613f430380270c4d0036055800d0015009e227806e801b02ac0008059041a082c0068027106e0d641af821f121a026c00a40278002016432886390de21a9437d828b082607d4033821e801b037c055820f042200a415b800100b200dc2d182eb0416083421f847308ee01b4069808502160fdc00681390562077c0f48026810b10fc04283f7021502e603c82cc80f7004c04a82ce80e701f403d8072814301e4043405188360e4402882df0631025e05182ce807b00f400d405582f2003201ec03d00b20d7c295403d807a006c32b800b0cce198c209881f0896148c32f87350fde015405080970cce04b435d8669110608d41178211087102de0888166816b04440c3400f829e003a058c0bf001d029e0ad800e814b055c00740a382b2003a04fc281001d027613d800e812b09cc00740938162003a048c0b7001d022623e817c801b11fc006408789060032042c4810019020e242800c80ff057c006407d854a003203dc2a3001901e6150800c80ef1164006405d83ea0172023c409008d01d622b80d480df01b4082403f8416230401f824080d709a40074033806606aa034c153001901961968065046a06243bb851880cb0cb4056877f0a31018e011806186c623b2018c0310cd1017e060800e80bb003429c853709ce145c048405b818e003a009c013001d013e1f683eb030605ec1734037817a02cc06180370a8100ce0f4819a801f006c00785c300da176c04a859506ce174c00785c3014601b42ed80950b2a17342e385d706721aec2ec83630066173a007c0a30bae02242e085d3009e176422b82650036020c02d800f0bb5016e2eb85c70672174c3d6842b06be13dc2e6404f856e175c04485c70ba61aec2e680ab01d601a2026c0a7072e01341a5403b814e119428384d50aa900e600580aa806316dc00086d2805b16940008698804b027c01c400b8382000e001807d0075000e0058035005a009433380550cc6000c02f85c311c2195a016c01500da002c01a800300be013c016803101a601dc00180ad0172002c01280d3019e221c41f811f030d00b6027800b006a000403285b70246034c4438451107e043406c8371005a0dd2027c025001600d447a80028063000c05b8097004a17641c681430de21a943f887550fd5000e08c8002802f01e436640038062005c3a48003002a01fc06980250ba61bc41c681430e7e00be3bd869e802f002c01a4003801600d43a480d30006009400a805d0c4e1aec31c4003806200943a4807f01e6034c00b802f071a050c00a80030d49005e0188001004a013c00a86bb0cda15b400b404f89f6169200bc03101920a2c01284f90a86135c12987b50a92147c1c5874900fe005435d85c7028603e407d80fd0f7a07e40f8819d034a005c07186770462083c26d4017802e12340b581a88063002c01280550cba1d24069807f01fe19a2005c03100de002c32b800b006201bc03f85c300aa199c0698669004a03a433140318e9202cc061800b00c2) (ReplayFast.packedGroup 5 0x2c009810b0e9e04741a78930801709d44358711021609d4416800b0ef224c402b400b812602c408e4007800a00240008007002a008c226800c800f02ac000800b000d0036313863906ce0e7a005c0010012203438887cd04ea20b4190832d00261d3c08e810a800f028c04e82cb002e025a000c03d0156000401c8009028600140058015082607d4003801900b200343b883930152153c2a584e709fa0b0c30382890b4a0d643ed80370ce500360fa8413003200a402c40078022006c1c681f508262164352856d0cda1dc402386490a96153419d833709fa145c21a842d089a189c0158006801702ac000803900120014406800b002a104c0fa801900b20d7c03a801f006e009c0a3801d0b4a00344868231088606840b88135061a0ff402a401f8f0e1dfc03385a5003b0174303401986862164016400b801600461b38058801700e400a81f5000a104c055880d0002002400d8075019221642b6866d0016189c105879b0022209c0c481a100a6049a008c20b015a03b43cc8126801707d40a1828b0586138c27e84df0a3a137426b841307da0fac0bd8183086a0b8c21380108003006401c8009007a02ac04f8015003a002c000805900be009a005c09f112e1dfc005401d813e00f4002809106ce1dfc11a805902ee064400e4019802a00f401c8009000a02ac00f80190042017c012802986be24ea012c41308ce152c27e86070049008602c802100610066055801f007a002401c800501220d9c02c80290c721a9400c882680531aec012c7250c4d007e055803d00720014004801f004a017c1af802700d6032435b82370826119c3eb854b06b213f430385a4804f225c006822e804b0d9c00fc03d000a002402c8001003e16dc010c6bb0059007e02c803d007200240028413003e1a941708607116a14ba00fc2370d760d8c486401d85ee1ddc26d401390d611d402284768017024c0144009807e002400582750155002e0138073101a0b2c005808302c211da004c009025a24ea004c03f000a010c004400b85960b240aa81068013002c03c80330142020c00482cc801704b400a840f043e002c041808700ee006c42a83e9059a01c409d8013003a007c48e862d004a035a00fc6c909fe1a6a00ec44b0091002e0398027003a010400f80690015007e00a840f043e246c034891d00b50076096821f003a007c01d802100c21b2201dc01d00e604b4026401f803a01cc013807d01b604b410f805b00f6008400f86c900761a6a00ec073004e01f406d821f00c6007400f80d70016052c1cb857b0b49018e00a805b00f6235400f4043807e01fc06d8043006602e2021c043007e)) (q (ReplayFast.packedGroup 2 0x147c04c87f3009d004631c88730da601e40e787db118215740d080b3104d003e20985a10aa616dc08483930a9615342d284fd0a2e0ce435d8051009610cc06583cf006a109c3d3835f0b59003604a800d0412036c039800f0595003604a82c9059e029c039400b901a0004055827510d61f343888009105a) (q (ReplayFast.packedGroup 1 0x1c0008009000a0054009802f001a003c226801101d2189a009c00d001e05042098263019211340088109072603a44b5854f0a9215b419b84c50f72) (ReplayFast.packedGroup 0 0x36111400080030155000600d800b0156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2213689 : (runProg 6 (evenMask 217) (s2213689,get4 s2213689 0) p2213689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h30 h44 h58 h59 h64 h84 h92 h122 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have good : Claims4 f s2213689 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u84 Z1213 84),(R u101 Z2742 101),Z4018⟩,⟨(R u71 Z365 71),Z1545,(R (R Z3259 u123 123) u128 128),(R Z4091 u114 114)⟩,⟨(R Z625 u5 5),(R u37 (R Z1888 u5 5) 37),Z3710,(R Z625 u5 5)⟩,⟨Z882,Z2330,(R Z3927 u114 114),Z882⟩⟩,⟨⟨(R u1 Z42 1),Z1302,Z2799,Z4035⟩,⟨Z453,Z1586,Z3359,(R (R Z4109 u100 100) u115 115)⟩,⟨(R u7 Z719 7),(R u101 Z1939 101),Z3780,(R u7 Z719 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2367,Z3946,(R u116 (R u84 Z1000 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1390 u92 92) u123 123),(R u121 Z2944 121),(R Z4053 u100 100)⟩,⟨Z485,(R (R Z1629 u30 30) u64 64),Z3452,Z4128⟩,⟨Z771,Z2112,Z3868,Z771⟩,⟨Z1092,Z2408,Z3964,Z1092⟩⟩,⟨⟨(R u7 Z315 7),Z1498,(R u121 Z3150 121),Z4072⟩,⟨Z558,Z1726,Z3616,Z4146⟩,⟨Z801,(R u124 (R u108 Z2255 108) 124),Z3904,Z801⟩,⟨(R u71 Z1165 71),(R u108 Z2474 108),Z4001,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u84 Z1225 84),Z2755,(R Z4022 u100 100)⟩,⟨(R (R Z410 u25 25) u41 41),Z1553,Z3317,(R Z4095 u120 120)⟩,⟨Z635,(R u101 Z1898 101),Z3739,Z635⟩,⟨(R u84 Z892 84),Z2340,(R Z3931 u120 120),(R u84 Z892 84)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1313 u25 25) u30 30) u58 58),Z2810,Z4039⟩,⟨Z459,Z1594,Z3384,Z4114⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1973 7) 37),Z3806,(R u71 Z736 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2371,Z3950,(R u116 (R u84 Z1012 84) 116)⟩⟩,⟨⟨(R Z164 u20 20),Z1397,(R u59 (R u57 Z3012 57) 59),Z4058⟩,⟨Z496,(R (R Z1654 u92 92) u128 128),Z3534,Z4132⟩,⟨Z777,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3876,Z777⟩,⟨(R Z1101 u30 30),Z2430,Z3969,(R Z1101 u30 30)⟩⟩,⟨⟨(R u71 Z320 71),Z1532,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z4077⟩,⟨(R Z571 u44 44),Z1735,Z3620,Z4151⟩,⟨Z811,(R u124 (R u108 Z2268 108) 124),Z3910,Z811⟩,⟨(R u71 Z1172 71),(R (R Z2537 u114 114) u115 115),(R Z4005 u100 100),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1271 121),Z2765,Z4026⟩,⟨(R u65 Z424 65),Z1557,Z3328,Z4101⟩,⟨Z652,Z1905,Z3757,Z652⟩,⟨(R u84 Z904 84),Z2344,Z3937,(R u84 Z904 84)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1338 u92 92) u122 122),(R (R Z2855 u115 115) u120 120),Z4043⟩,⟨Z472,Z1600,Z3401,Z4118⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1999 71) 101),Z3828,(R u71 Z745 71)⟩,⟨Z1028,Z2375,(R Z3954 u114 114),Z1028⟩⟩,⟨⟨Z267,Z1461,(R u121 Z3132 121),Z4063⟩,⟨Z522,(R u37 (R u1 Z1666 1) 37),Z3568,(R Z4136 u120 120)⟩,⟨Z788,(R Z2168 u122 122),Z3881,Z788⟩,⟨Z1126,(R Z2457 u44 44),Z3973,Z1126⟩⟩,⟨⟨(R u71 Z330 71),Z1537,Z3192,Z4083⟩,⟨(R u108 Z579 108),Z1773,Z3654,(R Z4156 u114 114)⟩,⟨(R u65 Z847 65),(R u101 Z2304 101),Z3919,(R u65 Z847 65)⟩,⟨Z1191,(R (R Z2567 u52 52) u58 58),Z4009,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1279 121),Z2771,(R Z4030 u120 120)⟩,⟨Z441,Z1579,Z3337,(R Z4105 u100 100)⟩,⟨Z694,Z1931,Z3763,Z694⟩,⟨(R u84 Z948 84),Z2358,Z3942,(R u84 Z948 84)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1378,(R (R Z2884 u52 52) u64 64),Z4048⟩,⟨Z480,Z1614,Z3437,(R Z4122 u115 115)⟩,⟨(R u71 Z751 71),Z2028,Z3832,(R u71 Z751 71)⟩,⟨Z1060,Z2383,Z3959,Z1060⟩⟩,⟨⟨Z287,Z1494,(R u121 Z3142 121),Z4068⟩,⟨Z538,(R u101 (R u65 Z1703 65) 101),Z3610,(R Z4141 u114 114)⟩,⟨Z796,(R u108 Z2197 108),Z3898,Z796⟩,⟨(R u7 Z1139 7),(R u108 Z2462 108),Z3978,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1541,(R Z3209 u122 122),Z4087⟩,⟨Z602,(R (R Z1844 u44 44) u52 52),Z3665,(R Z4161 u115 115)⟩,⟨Z869,(R u101 Z2316 101),Z3923,Z869⟩,⟨Z1202,(R u101 Z2732 101),(R Z4013 u120 120),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u84 Z1219 84),(R u101 Z2745 101),Z4019⟩,⟨(R u71 Z368 71),Z1546,(R (R Z3260 u123 123) u128 128),(R Z4092 u114 114)⟩,⟨Z626,(R u101 Z1890 101),Z3712,Z626⟩,⟨Z883,Z2332,(R Z3928 u114 114),Z883⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1310 u25 25) u30 30) u58 58),(R (R Z2802 u114 114) u120 120),Z4036⟩,⟨Z454,Z1588,Z3372,(R (R Z4110 u100 100) u120 120)⟩,⟨(R u7 Z722 7),(R u101 Z1940 101),Z3782,(R u7 Z722 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2368,Z3947,(R u116 (R u84 Z1003 84) 116)⟩⟩,⟨⟨Z156,(R (R Z1391 u92 92) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4055⟩,⟨Z486,(R (R Z1630 u30 30) u64 64),Z3456,Z4129⟩,⟨Z774,Z2117,Z3873,Z774⟩,⟨(R Z1097 u30 30),Z2414,Z3965,(R Z1097 u30 30)⟩⟩,⟨⟨(R u7 Z316 7),Z1527,Z3158,(R Z4073 u114 114)⟩,⟨Z560,Z1729,Z3617,(R Z4147 u114 114)⟩,⟨Z803,(R u124 (R u108 Z2259 108) 124),Z3905,Z803⟩,⟨(R u71 Z1167 71),(R u108 Z2479 108),Z4002,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1265 121),Z2760,Z4023⟩,⟨(R u65 Z415 65),Z1554,Z3319,(R Z4096 u120 120)⟩,⟨(R Z647 u69 69),(R u101 Z1899 101),Z3741,(R Z647 u69 69)⟩,⟨Z895,Z2341,(R Z3932 u120 120),Z895⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1314 u30 30) u58 58),Z2811,Z4040⟩,⟨Z467,Z1595,Z3385,Z4115⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1974 7) 37),Z3823,(R u71 Z739 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2372,Z3951,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u84 Z181 84),Z1400,(R u59 (R u57 Z3013 57) 59),(R Z4059 u114 114)⟩,⟨Z499,(R (R Z1655 u92 92) u128 128),Z3545,Z4133⟩,⟨Z778,(R (R Z2143 u44 44) u58 58),Z3877,Z778⟩,⟨Z1123,Z2432,Z3970,Z1123⟩⟩,⟨⟨(R u71 Z321 71),Z1533,(R (R (R Z3182 u30 30) u61 61) u64 64),Z4078⟩,⟨(R Z572 u44 44),Z1756,Z3632,Z4152⟩,⟨(R u1 Z817 1),(R u108 (R Z2271 u100 100) 108),Z3914,(R u1 Z817 1)⟩,⟨(R u71 Z1174 71),(R (R (R Z2562 u49 49) u52 52) u58 58),Z4006,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1274 121),Z2766,Z4027⟩,⟨(R u65 Z428 65),Z1558,Z3331,Z4102⟩,⟨(R Z675 u30 30),(R u37 Z1909 37),Z3759,(R Z675 u30 30)⟩,⟨Z907,Z2345,Z3938,Z907⟩⟩,⟨⟨Z87,(R Z1339 u122 122),(R (R Z2880 u52 52) u64 64),(R Z4044 u114 114)⟩,⟨Z476,Z1603,Z3427,Z4119⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z2000 71) 101),Z3829,(R u71 Z746 71)⟩,⟨Z1032,Z2377,(R Z3955 u115 115),Z1032⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1469 u25 25) u30 30) u61 61),(R u121 Z3136 121),Z4064⟩,⟨Z525,(R u37 (R u1 Z1672 1) 37),Z3569,Z4138⟩,⟨Z790,Z2170,Z3895,Z790⟩,⟨Z1127,(R (R Z2458 u44 44) u64 64),(R Z3974 u114 114),Z1127⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1538,(R (R Z3205 u122 122) u128 128),Z4084⟩,⟨Z583,(R (R Z1814 u100 100) u115 115),Z3656,(R Z4157 u114 114)⟩,⟨(R u65 Z849 65),(R u101 Z2307 101),Z3920,(R u65 Z849 65)⟩,⟨Z1196,(R u59 Z2611 59),Z4010,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1280 121),Z2772,Z4032⟩,⟨Z443,Z1583,Z3339,(R Z4106 u100 100)⟩,⟨Z700,(R u101 Z1932 101),Z3764,Z700⟩,⟨(R Z969 u115 115),Z2361,Z3943,(R Z969 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1381,(R (R Z2885 u52 52) u64 64),Z4049⟩,⟨Z481,Z1623,Z3439,(R Z4123 u115 115)⟩,⟨Z758,Z2031,Z3854,Z758⟩,⟨(R Z1072 u69 69),Z2388,Z3961,(R Z1072 u69 69)⟩⟩,⟨⟨Z289,Z1495,(R u121 Z3143 121),Z4069⟩,⟨Z540,(R u101 (R u65 Z1704 65) 101),Z3613,(R Z4142 u115 115)⟩,⟨Z798,(R u108 Z2203 108),Z3901,Z798⟩,⟨(R u7 Z1149 7),Z2465,Z3979,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1542,(R (R Z3210 u122 122) u128 128),Z4088⟩,⟨Z605,(R u37 Z1873 37),Z3670,(R Z4163 u120 120)⟩,⟨Z871,(R u101 Z2317 101),Z3924,Z871⟩,⟨(R Z1205 u20 20),(R u101 Z2736 101),Z4015,(R Z1205 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z1220 84),Z2753,Z4020⟩,⟨Z386,Z1550,(R (R Z3262 u123 123) u128 128),(R Z4093 u115 115)⟩,⟨Z628,(R u101 Z1891 101),Z3713,Z628⟩,⟨Z884,Z2333,(R Z3929 u115 115),Z884⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1311 u25 25) u30 30) u58 58),Z2806,Z4037⟩,⟨Z455,Z1589,Z3373,(R Z4112 u100 100)⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1962 7) 37),Z3783,(R u7 Z723 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2369,(R Z3948 u100 100),(R u116 (R u84 Z1006 84) 116)⟩⟩,⟨⟨Z159,(R (R Z1392 u92 92) u123 123),(R u59 (R u57 Z3010 57) 59),Z4056⟩,⟨Z488,(R Z1631 u64 64),Z3458,Z4130⟩,⟨Z775,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3874,Z775⟩,⟨(R Z1098 u30 30),Z2418,Z3967,(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1530,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4074 u115 115)⟩,⟨Z563,Z1730,Z3618,(R Z4148 u115 115)⟩,⟨Z804,(R u124 (R u108 Z2261 108) 124),Z3906,Z804⟩,⟨(R u71 Z1169 71),(R Z2485 u128 128),Z4003,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1268 121),Z2762,Z4024⟩,⟨(R u65 Z418 65),Z1555,Z3321,Z4099⟩,⟨(R Z649 u69 69),(R u101 Z1901 101),Z3752,(R Z649 u69 69)⟩,⟨(R u84 Z901 84),Z2342,Z3935,(R u84 Z901 84)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1336 u92 92) u122 122),Z2813,Z4041⟩,⟨Z469,Z1597,Z3386,Z4116⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1988 71) 101),Z3825,(R u71 Z740 71)⟩,⟨Z1023,Z2373,Z3952,Z1023⟩⟩,⟨⟨(R u84 Z184 84),Z1406,(R u59 (R u57 Z3014 57) 59),(R Z4060 u115 115)⟩,⟨Z503,(R (R Z1657 u92 92) u128 128),Z3564,(R Z4134 u114 114)⟩,⟨Z785,(R u108 Z2154 108),Z3878,Z785⟩,⟨Z1124,Z2435,Z3971,Z1124⟩⟩,⟨⟨(R u71 Z327 71),Z1535,(R (R (R Z3183 u30 30) u58 58) u61 61),(R Z4079 u100 100)⟩,⟨(R u108 Z576 108),(R (R Z1761 u100 100) u114 114),Z3633,(R (R Z4153 u114 114) u115 115)⟩,⟨(R u65 Z840 65),(R u37 Z2291 37),(R Z3915 u100 100),(R u65 Z840 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z2563 u49 49) u52 52) u58 58),Z4007,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1276 121),Z2767,(R Z4028 u114 114)⟩,⟨Z436,Z1559,Z3333,(R Z4103 u100 100)⟩,⟨(R Z678 u30 30),(R u37 Z1912 37),Z3760,(R Z678 u30 30)⟩,⟨(R u84 Z944 84),Z2346,Z3939,(R u84 Z944 84)⟩⟩,⟨⟨Z88,(R (R Z1340 u92 92) u122 122),(R (R Z2881 u52 52) u64 64),(R Z4045 u115 115)⟩,⟨Z477,Z1605,Z3433,(R Z4120 u114 114)⟩,⟨(R u71 Z748 71),Z2022,Z3830,(R u71 Z748 71)⟩,⟨Z1041,Z2380,(R Z3956 u120 120),Z1041⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1470 u25 25) u30 30) u61 61),(R u121 Z3137 121),Z4066⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),Z3570,Z4139⟩,⟨Z794,(R u59 Z2187 59),Z3896,Z794⟩,⟨Z1128,(R (R Z2460 u44 44) u64 64),(R Z3975 u115 115),Z1128⟩⟩,⟨⟨Z334,Z1539,(R (R Z3206 u122 122) u128 128),Z4085⟩,⟨(R Z593 u92 92),Z1831,Z3658,(R (R Z4158 u115 115) u120 120)⟩,⟨(R u65 Z856 65),(R u101 Z2310 101),Z3921,(R u65 Z856 65)⟩,⟨Z1197,(R (R Z2722 u49 49) u61 61),(R Z4011 u114 114),Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1282,Z2773,Z4033⟩,⟨Z444,Z1584,Z3351,(R Z4107 u100 100)⟩,⟨Z704,(R u101 Z1934 101),Z3776,Z704⟩,⟨(R u84 Z997 84),Z2362,Z3944,(R u84 Z997 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1388 u92 92),(R u121 Z2940 121),Z4050⟩,⟨Z482,(R Z1627 u30 30),Z3443,(R Z4124 u120 120)⟩,⟨Z764,(R (R Z2060 u100 100) u120 120),Z3861,Z764⟩,⟨(R Z1075 u69 69),Z2389,Z3962,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z298 u69 69),Z1496,(R u121 Z3144 121),Z4070⟩,⟨Z541,Z1712,Z3614,(R Z4143 u120 120)⟩,⟨Z799,(R Z2222 u123 123),Z3902,Z799⟩,⟨(R u71 Z1161 71),(R u108 Z2466 108),Z3999,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1543,Z3211,Z4089⟩,⟨Z609,(R u37 Z1879 37),Z3675,(R Z4164 u120 120)⟩,⟨Z873,(R u101 Z2320 101),Z3925,Z873⟩,⟨(R u84 Z1209 84),(R u101 Z2738 101),Z4016,(R u84 Z1209 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1222,Z2754,Z4021⟩,⟨(R u1 Z398 1),Z1551,(R Z3263 u123 123),(R Z4094 u115 115)⟩,⟨Z631,(R u101 Z1892 101),Z3715,Z631⟩,⟨(R u84 Z891 84),Z2335,(R Z3930 u115 115),(R u84 Z891 84)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1312 u25 25) u58 58),Z2807,(R Z4038 u100 100)⟩,⟨Z456,Z1592,Z3382,(R Z4113 u100 100)⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1971 7) 37),Z3801,(R u7 Z725 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2370,Z3949,(R u116 (R u84 Z1009 84) 116)⟩⟩,⟨⟨(R Z162 u20 20),Z1395,(R u59 (R u57 Z3011 57) 59),Z4057⟩,⟨Z493,(R (R Z1632 u30 30) u64 64),Z3528,Z4131⟩,⟨Z776,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3875,Z776⟩,⟨(R Z1100 u30 30),Z2420,(R Z3968 u100 100),(R Z1100 u30 30)⟩⟩,⟨⟨(R u71 Z319 71),Z1531,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R Z4075 u120 120)⟩,⟨(R Z569 u44 44),Z1734,Z3619,(R Z4149 u120 120)⟩,⟨Z806,(R u124 (R u108 Z2265 108) 124),Z3908,Z806⟩,⟨(R u71 Z1171 71),(R u121 Z2532 121),Z4004,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1270 121),Z2764,Z4025⟩,⟨(R u65 Z422 65),Z1556,Z3322,Z4100⟩,⟨(R Z651 u69 69),(R u101 (R Z1904 u69 69) 101),Z3754,(R Z651 u69 69)⟩,⟨(R u84 Z902 84),Z2343,Z3936,(R u84 Z902 84)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1337 u92 92) u122 122),Z2831,Z4042⟩,⟨Z470,Z1598,Z3390,Z4117⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1997 71) 101),Z3827,(R u71 Z742 71)⟩,⟨Z1027,Z2374,Z3953,Z1027⟩⟩,⟨⟨(R Z189 u100 100),Z1447,(R u59 (R u57 Z3015 57) 59),(R Z4061 u120 120)⟩,⟨Z519,(R (R Z1658 u92 92) u128 128),Z3566,(R Z4135 u115 115)⟩,⟨Z787,(R u108 Z2156 108),Z3879,Z787⟩,⟨Z1125,(R (R Z2456 u44 44) u64 64),Z3972,Z1125⟩⟩,⟨⟨(R u71 Z328 71),Z1536,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4080 u100 100)⟩,⟨Z577,(R (R Z1762 u100 100) u114 114),Z3653,(R (R Z4154 u114 114) u120 120)⟩,⟨(R u65 Z843 65),(R (R Z2299 u41 41) u61 61),(R Z3916 u100 100),(R u65 Z843 65)⟩,⟨Z1182,(R (R (R Z2565 u49 49) u52 52) u58 58),Z4008,Z1182⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1277 121),Z2768,(R Z4029 u115 115)⟩,⟨Z440,Z1560,Z3335,(R Z4104 u100 100)⟩,⟨Z688,(R u37 Z1913 37),Z3762,Z688⟩,⟨(R u84 Z945 84),Z2348,Z3941,(R u84 Z945 84)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1341,(R Z2883 u64 64),(R Z4046 u120 120)⟩,⟨Z478,Z1606,Z3434,(R Z4121 u114 114)⟩,⟨(R u71 Z749 71),Z2025,Z3831,(R u71 Z749 71)⟩,⟨Z1054,Z2382,Z3958,Z1054⟩⟩,⟨⟨Z285,(R (R (R Z1472 u25 25) u30 30) u61 61),(R u121 Z3138 121),(R Z4067 u100 100)⟩,⟨Z535,(R u101 (R u65 Z1698 65) 101),Z3589,Z4140⟩,⟨Z795,(R u59 Z2189 59),Z3897,Z795⟩,⟨(R u7 Z1137 7),(R (R Z2461 u44 44) u64 64),(R Z3976 u120 120),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z335 7),Z1540,(R (R Z3207 u122 122) u128 128),Z4086⟩,⟨Z599,(R (R Z1839 u44 44) u52 52),Z3663,(R Z4160 u115 115)⟩,⟨Z864,(R u101 Z2311 101),Z3922,Z864⟩,⟨Z1198,(R u101 Z2729 101),(R Z4012 u115 115),Z1198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1288,Z2788,Z4034⟩,⟨Z452,Z1585,Z3352,(R (R Z4108 u100 100) u114 114)⟩,⟨(R u7 Z716 7),(R u101 Z1938 101),Z3778,(R u7 Z716 7)⟩,⟨(R u84 Z999 84),Z2365,Z3945,(R u84 Z999 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1389 u92 92) u123 123),(R u121 Z2941 121),Z4052⟩,⟨Z483,(R (R Z1628 u30 30) u64 64),Z3446,(R Z4125 u120 120)⟩,⟨Z770,(R u121 Z2100 121),Z3866,Z770⟩,⟨Z1076,Z2407,Z3963,Z1076⟩⟩,⟨⟨(R u7 Z306 7),Z1497,(R u121 Z3149 121),Z4071⟩,⟨Z546,Z1724,Z3615,Z4145⟩,⟨Z800,(R u124 (R u108 Z2252 108) 124),Z3903,Z800⟩,⟨(R u71 Z1163 71),(R u108 Z2468 108),Z4000,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1544,(R (R Z3258 u123 123) u128 128),Z4090⟩,⟨(R Z621 u5 5),(R u37 Z1880 37),Z3708,Z4167⟩,⟨Z881,Z2329,Z3926,Z881⟩,⟨Z1210,(R u101 Z2740 101),Z4017,Z1210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2213689 ok2213689)
