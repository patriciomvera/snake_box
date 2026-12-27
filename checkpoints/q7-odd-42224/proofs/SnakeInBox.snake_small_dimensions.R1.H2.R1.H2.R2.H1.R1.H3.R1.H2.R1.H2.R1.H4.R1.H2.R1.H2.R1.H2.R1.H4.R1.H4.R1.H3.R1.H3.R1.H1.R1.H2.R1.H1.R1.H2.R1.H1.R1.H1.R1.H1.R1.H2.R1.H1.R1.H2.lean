import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 155653) (lf 468400752277372936) (lf 1810525) (lf 3211535)) (node (lf 385055) (lf 101717107974297) (lf 7181459491) (lf 3244383)) (node (lf 1252047977422454807) (lf 1630279) (lf 128108541542568) (lf 15436316774)) (node (lf 53328528744465) (lf 53331750395977) (lf 8523800663) (lf 1597524))) (node (node (lf 10000343173) (lf 1941645) (lf 139103053652125) (lf 3326241)) (node (lf 5436219409) (lf 173731159187508) (lf 1062977070778040516) (lf 10201653272)) (node (lf 18143619768329) (lf 468418346611163144) (lf 139104127590605) (lf 138549740404776)) (node (lf 123705863938193) (lf 6107603027) (lf 68727731888189) (lf 117661166649416))) (node (node (lf 22541666164741) (lf 4362477585) (lf 105785658223678075989245982) (lf 3309885)) (node (lf 1220755) (lf 140750441873584) (lf 9076870068535266394310) (lf 16912539772)) (node (lf 7969822186296669536392) (lf 1695949) (lf 16040902862) (lf 12886392896)) (node (lf 55528894308389) (lf 1761367) (lf 572024230805094494) (lf 16912449615))) (node (node (lf 110511187435657) (lf 29140413874196) (lf 53332622934096) (lf 3342663)) (node (lf 99516339626131) (lf 55530505183301) (lf 57731273269289) (lf 126454038577176)) (node (lf 2214846487) (lf 14832738501) (lf 1007715) (lf 12885549120)) (node (lf 1026919682362613892) (lf 119311441666201) (lf 141304291655872) (lf 126458870415456)))) (node (node (node (lf 1204357) (lf 128105521160359) (lf 53332555767885) (lf 3178773)) (node (lf 1187975) (lf 106115288703145) (lf 1876069) (lf 3228003)) (node (lf 118207768879251) (lf 12027736550504854511682) (lf 7315742819) (lf 12215189544)) (node (lf 10625756950164884619280) (lf 53331750363153) (lf 17114783927) (lf 15033983072))) (node (node (lf 11074117765) (lf 4228259887) (lf 1135030266232406172) (lf 3309861)) (node (lf 11879456905) (lf 1432213954964602910) (lf 1062975421309026468) (lf 1491079)) (node (lf 17593863946248) (lf 8560262142083443769540) (lf 138554371768524) (lf 12080144436)) (node (lf 123708011454617) (lf 14698602707) (lf 68727664771132) (lf 138551887888456))) (node (node (lf 40134926016521) (lf 12953460881) (lf 123710025162911) (lf 3277119)) (node (lf 1220629) (lf 1153027619828400288) (lf 9076870068535266164902) (lf 98966247473176)) (node (lf 1286291) (lf 1794243) (lf 7449976881) (lf 1491023)) (node (lf 10773348921001831055364) (lf 531476438915268630) (lf 572022031244836926) (lf 14362001492))) (node (node (lf 86321394720901) (lf 12349513892) (lf 141302345490641) (lf 3260747)) (node (lf 99516339626117) (lf 55531042086981) (lf 7047258185) (lf 12080873524)) (node (lf 6375596055) (lf 14832738445) (lf 811059) (lf 123158187999296)) (node (lf 56628003282983) (lf 119311374549144) (lf 3195139) (lf 138553766936676)))) (node (node (node (lf 106662426886276) (lf 8560081976655523119240) (lf 12839366271999406669900) (lf 3211543)) (node (lf 1695903) (lf 864792845495992488) (lf 57731139018789) (lf 3244397)) (node (lf 118209782145171) (lf 8486466157489704943750) (lf 7315742821) (lf 109962437656616)) (node (lf 123705863954589) (lf 123709085556937) (lf 1144050110474928310) (lf 15436636262))) (node (node (lf 13221798021) (lf 7449600047) (lf 53332690034719) (lf 3326247)) (node (lf 14027202705) (lf 35738356162593) (lf 4353927054535982596166) (lf 13422878792)) (node (lf 101715094462601) (lf 8560262142083443769480) (lf 7449960495) (lf 13893009460)) (node (lf 3422855203) (lf 51132995625029) (lf 17181941996) (lf 14362001487))) (node (node (lf 9740205152083120300036) (lf 3557187603) (lf 8265145767599913156766) (lf 3178821)) (node (lf 29138736029701) (lf 680003) (lf 7047274597) (lf 13087473688)) (node (lf 1794195) (lf 6241787981) (lf 60480388137008) (lf 15033876576)) (node (lf 15369314469) (lf 9076798002144061571270) (lf 140754603065566) (lf 16912449620))) (node (node (lf 13758505101) (lf 101167217803412) (lf 9445746397716005126304) (lf 3211601)) (node (lf 810733704834072708) (lf 97926681115943859833552900) (lf 860201) (lf 1597596)) (node (lf 14966595743) (lf 647239) (lf 2023635) (lf 139650862661696)) (node (lf 100066833784966) (lf 6241869907) (lf 3293443) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 1450125) (lf 139103053766813) (lf 3178785)) (node (lf 3288473609) (lf 864792845361676440) (lf 468429893160960036) (lf 3285391)) (node (lf 7896026205551422750854) (lf 57729796874309) (lf 7315693645) (lf 117659019165736)) (node (lf 88521223381137) (lf 941365585509941392) (lf 8523833451) (lf 17047249022))) (node (node (lf 1368199) (lf 4362477615) (lf 69825364451415) (lf 3178813)) (node (lf 3422724115) (lf 35738289045536) (lf 131407277777095) (lf 14362402902)) (node (lf 119309428007049) (lf 745551) (lf 69826438324327) (lf 125356405981236)) (node (lf 29139809902627) (lf 50583239802900) (lf 2089087) (lf 15301640271))) (node (node (lf 92919001325701) (lf 29140480991253) (lf 53332690051153) (lf 3211591)) (node (lf 10182836929063844724740) (lf 1728707) (lf 7047274569) (lf 10201235480)) (node (lf 14832345237) (lf 7315628109) (lf 1007735) (lf 17047142526)) (node (lf 12148056197) (lf 9076798002144061472918) (lf 141304358772929) (lf 126458199326806))) (node (node (lf 13758603405) (lf 1107986675685179542) (lf 7181475939) (lf 3244381)) (node (lf 47830433718291) (lf 125907840311429) (lf 128108608659625) (lf 1278036)) (node (lf 35736342749209) (lf 1695943) (lf 1040503) (lf 1695811)) (node (lf 26940786663433) (lf 1810651) (lf 3211529) (lf 26940786663433))))) (node (node (node (node (lf 286739) (lf 468400752277356552) (lf 53332555817045) (lf 3244303)) (node (lf 647199) (lf 106115288719529) (lf 106993846205060452603936802) (lf 3277151)) (node (lf 1252047977422446610) (lf 56630687899719) (lf 128108541313192) (lf 16912711804)) (node (lf 53330676293657) (lf 5436448841) (lf 7986798679) (lf 14362001475))) (node (node (lf 11074084997) (lf 15906250893) (lf 1135030266232520908) (lf 3178789)) (node (lf 9731940489) (lf 69823350956079) (lf 1062977070778040484) (lf 1278087)) (node (lf 18143619751945) (lf 468418346611146760) (lf 16980484325) (lf 139649252048936)) (node (lf 123708011454621) (lf 5704933395) (lf 68726792364093) (lf 123158724870216))) (node (node (lf 40134925950981) (lf 11215908654132681310224) (lf 123710025195735) (lf 3326269)) (node (lf 14161191059) (lf 140750441873568) (lf 9076870068535266394278) (lf 17046757502)) (node (lf 7969822190145161576584) (lf 1679555) (lf 17047609550) (lf 1491011)) (node (lf 55528088969221) (lf 531476438915366982) (lf 572024230805094462) (lf 16913129596))) (node (node (lf 110512261177481) (lf 270245118056103956) (lf 53332622934048) (lf 3162443)) (node (lf 86321931657349) (lf 55531042054213) (lf 860261) (lf 138548666662936)) (node (lf 4228128799) (lf 15906480325) (lf 1007699) (lf 13893107776)) (node (lf 1368103) (lf 123709622395033) (lf 141304157438144) (lf 138553498501216)))) (node (node (node (lf 1597573) (lf 128105521225897) (lf 68725987057749) (lf 3195157)) (node (lf 1302673) (lf 106115288703129) (lf 59930162520133) (lf 3342691)) (node (lf 100615985504407) (lf 127008023060679) (lf 7449960547) (lf 105564391079976)) (node (lf 10625756967207516225552) (lf 5436416017) (lf 16577781975) (lf 15301640259))) (node (node (lf 13221601413) (lf 7449485359) (lf 1826911) (lf 3211559)) (node (lf 14026940553) (lf 1581121) (lf 1062977070777794724) (lf 12886007872)) (node (lf 17593863929864) (lf 7969930299079227113608) (lf 1957999) (lf 13087703092)) (node (lf 123708011454609) (lf 14430134419) (lf 68726725247036) (lf 139651399532616))) (node (node (lf 40134926082057) (lf 106114751733905) (lf 140202833862815) (lf 3309887)) (node (lf 29138736029715) (lf 1597507) (lf 9076870067985174806694) (lf 12215058456)) (node (lf 1794205) (lf 119860593524930) (lf 7449747505) (lf 1695926)) (node (lf 10773348927598900822020) (lf 119311441748167) (lf 141304358953183) (lf 15033172052))) (node (node (lf 9731940485) (lf 12349513876) (lf 141302345474265) (lf 3293515)) (node (lf 702645114753925252) (lf 55531042021381) (lf 7047258153) (lf 1491100)) (node (lf 6375858207) (lf 8707854109071898083468) (lf 679987) (lf 125357211287616)) (node (lf 1324083581899038754) (lf 123159866572952) (lf 3227907) (lf 139653278580836)))) (node (node (node (lf 1089541) (lf 8560118005452542083208) (lf 12839492374438441861196) (lf 3227927)) (node (lf 113260302041222) (lf 864792845495992472) (lf 59930162274341) (lf 3309933)) (node (lf 118209782210711) (lf 1646665) (lf 8389501035) (lf 11274936360)) (node (lf 106113677910169) (lf 114912724066449) (lf 8523849851) (lf 16912449603))) (node (node (lf 7231862348606289805445) (lf 1450033) (lf 69825498701911) (lf 3178801)) (node (lf 7674638256168252833928) (lf 35738221944865) (lf 4353927054535982596134) (lf 1105999)) (node (lf 119307280507017) (lf 8560262142083443753096) (lf 8523735143) (lf 12080283700)) (node (lf 6644080675) (lf 46734814781461) (lf 17181941980) (lf 14362992726))) (node (node (lf 84122371432581) (lf 1378130076700524562) (lf 9371954918371161129118) (lf 3195205)) (node (lf 46730922074117) (lf 811075) (lf 57731273498697) (lf 109961363914776)) (node (lf 119857371906194) (lf 7315529805) (lf 60480387940400) (lf 15302312036)) (node (lf 99517145063557) (lf 8191327264458147414166) (lf 140204243271902) (lf 17046683732))) (node (node (lf 10537246853) (lf 101167352037526) (lf 9445746397715736690848) (lf 3244369)) (node (lf 810733705035423876) (lf 125907840344261) (lf 7047028777) (lf 13423050824)) (node (lf 1302679) (lf 778319) (lf 1859795) (lf 13422362691)) (node (lf 126455112851590) (lf 6376087635) (lf 3326211) (lf 126455112851590)))) (node (node (node (lf 2483200005) (lf 1941681) (lf 139103322218701) (lf 3211553)) (node (lf 5435957257) (lf 68723839311925) (lf 486445941139210276) (lf 3252619)) (node (lf 1253401) (lf 44535120437257) (lf 8389501005) (lf 123156577386536)) (node (lf 106113677893785) (lf 1008921229322190992) (lf 8523833435) (lf 13422420040))) (node (node (lf 1630343) (lf 35737416572945) (lf 69825364418591) (lf 3195197)) (node (lf 3422740499) (lf 35738154827808) (lf 131407277777063) (lf 15033491552)) (node (lf 6789122479188201341064) (lf 876623) (lf 69826438324271) (lf 126455917625396)) (node (lf 55528088969251) (lf 46734747664404) (lf 69827243663455) (lf 15302516836))) (node (node (lf 110511187370117) (lf 33538661720085) (lf 53332690051105) (lf 3227975)) (node (lf 10182981044251920580612) (lf 1859779) (lf 7047274537) (lf 117657945423896)) (node (lf 14832345229) (lf 14027432133) (lf 974947) (lf 12885450816)) (node (lf 15369412773) (lf 9076798001593970114710) (lf 141304224555201) (lf 138552827412566))) (node (node (lf 253969) (lf 135252212498582) (lf 6778806307) (lf 3277149)) (node (lf 47830836387863) (lf 1026932878649893058) (lf 128108608430249) (lf 14362574934)) (node (lf 53328528793625) (lf 1827023) (lf 974951) (lf 1597519)) (node (lf 26940786647049) (lf 14967070931) (lf 3227913) (lf 26940786647049))))) (node (node (node (node (lf 1161964990027153412) (lf 101716168335525) (lf 68725987057755) (lf 3260687)) (node (lf 647215) (lf 106115288719513) (lf 15504023779) (lf 3318163)) (node (lf 87421443301523) (lf 12027664488512367419458) (lf 128108407095464) (lf 17046929534)) (node (lf 53330676293649) (lf 6510223437) (lf 17114783975) (lf 14362894422))) (node (node (lf 13221568645) (lf 129754184581260) (lf 1135030266232520860) (lf 3195173)) (node (lf 11879456909) (lf 69823350956063) (lf 8707908163813707907236) (lf 11275395112)) (node (lf 17593863946260) (lf 128107668906181) (lf 15906676941) (lf 12215287860)) (node (lf 106113677861009) (lf 6107619411) (lf 68727664902236) (lf 125357748158536))) (node (node (lf 22541666230281) (lf 12953460905) (lf 140202833862875) (lf 3211583)) (node (lf 1237139) (lf 140750441808032) (lf 8781695141208057757862) (lf 10470227992)) (node (lf 7969822190145161560200) (lf 1794253) (lf 7449976937) (lf 1597622)) (node (lf 55528894275589) (lf 531476438915366934) (lf 572024230804963390) (lf 17046683727))) (node (node (lf 110512261243017) (lf 32988905898004) (lf 53332622835744) (lf 3195211)) (node (lf 99516339658901) (lf 46734143692805) (lf 7047258185) (lf 139648178307096)) (node (lf 6375612447) (lf 13758931085) (lf 1007667) (lf 12885590080)) (node (lf 25841275035683) (lf 123159866687688) (lf 3162371) (lf 139653010145376)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 68725987057741) (lf 3227925)) (node (lf 1695889) (lf 101716973658265) (lf 59930162520101) (lf 3178861)) (node (lf 118208171548823) (lf 7896134315035445444742) (lf 549499634927362146) (lf 11274838056)) (node (lf 88521357631641) (lf 6510223377) (lf 16577781943) (lf 15302418532))) (node (node (lf 11074183301) (lf 4228243495) (lf 53332690034775) (lf 3227943)) (node (lf 11879587985) (lf 35738356260913) (lf 1892455) (lf 1105987)) (node (lf 119307280507029) (lf 8560226109437932765320) (lf 7449960551) (lf 109963242962996)) (node (lf 8264866511433774596240) (lf 14698569875) (lf 141304224653533) (lf 688207))) (node (node (lf 9740061028098951421956) (lf 105564995911824) (lf 140202699612375) (lf 3326271)) (node (lf 46730922074131) (lf 565315) (lf 1908841) (lf 105563317338136)) (node (lf 1302675) (lf 1679437) (lf 7315529777) (lf 1491028)) (node (lf 12148088997) (lf 122610110881943) (lf 140754603131118) (lf 15301640276))) (node (node (lf 10537279629) (lf 101167217803412) (lf 8302034753247350751392) (lf 3342667)) (node (lf 810733705035423890) (lf 97926090784102505085681668) (lf 57731139051561) (lf 12886179904)) (node (lf 1319071) (lf 1695823) (lf 549504032302579762) (lf 126456722931776)) (node (lf 1324114368627269666) (lf 1794139) (lf 3252619) (lf 138553901154406)))) (node (node (node (lf 1409359877) (lf 8560118009301034107016) (lf 139103322218715) (lf 3277079)) (node (lf 1187857) (lf 833265998702641304) (lf 486445941139456068) (lf 3162479)) (node (lf 6715326495144419672198) (lf 44535120453701) (lf 68726792478821) (lf 13892911144)) (node (lf 123705863954585) (lf 123709085556881) (lf 8389615723) (lf 16913031292))) (node (node (lf 1122439) (lf 35737416622121) (lf 53332690001951) (lf 3211569)) (node (lf 1204243) (lf 35738289143856) (lf 4353900032388126785574) (lf 1695879)) (node (lf 119309428007061) (lf 647245) (lf 7449927727) (lf 117659824472116)) (node (lf 3422871587) (lf 51132995510293) (lf 16980476124) (lf 15033172047))) (node (node (lf 92918464454789) (lf 1482805) (lf 9371950412022486253726) (lf 3227973)) (node (lf 46732801155093) (lf 1614019) (lf 57731273498665) (lf 10201194520)) (node (lf 10805813397) (lf 6241755205) (lf 60480119504944) (lf 15436529766)) (node (lf 125906229469349) (lf 9076798002144061571222) (lf 141304359002337) (lf 123159664394326))) (node (node (lf 112710479093893) (lf 135252279746726) (lf 1859683) (lf 3260753)) (node (lf 1237015) (lf 112713432342661) (lf 7047028777) (lf 1278031)) (node (lf 1826975) (lf 909391) (lf 16510632146) (lf 13423370312)) (node (lf 1384489) (lf 549490837760467026) (lf 3350935) (lf 1384489)))) (node (node (node (lf 4630683653) (lf 1351821) (lf 123709890863261) (lf 3244321)) (node (lf 3288604689) (lf 173727132655668) (lf 130307497681093) (lf 3187075)) (node (lf 18143619768341) (lf 468418346611163204) (lf 68726792429645) (lf 125355600674856)) (node (lf 123705863938201) (lf 1728595) (lf 2072701) (lf 13893173320))) (node (node (lf 1122313) (lf 4362477609) (lf 105784551419033653416149022) (lf 3244349)) (node (lf 369322658711633939) (lf 141300197695665) (lf 131407143526567) (lf 15301927012)) (node (lf 7969714099905612644488) (lf 876635) (lf 69826438291503) (lf 138550545711156)) (node (lf 55528894275619) (lf 414377900465750036) (lf 69827243532351) (lf 15435874383))) (node (node (lf 110512261111941) (lf 32988906012708) (lf 53332689952801) (lf 3260743)) (node (lf 86321931657363) (lf 1613893) (lf 7047274569) (lf 123155503644696)) (node (lf 990879889489035404) (lf 14832771277) (lf 974931) (lf 13087801408)) (node (lf 15369281669) (lf 123709622509769) (lf 141304291885280) (lf 139652339056726))) (node (node (lf 385041) (lf 106115288719541) (lf 7181492323) (lf 3293533)) (node (lf 47830836371475) (lf 918844288368394372) (lf 128108474212521) (lf 15033663584)) (node (lf 53330676293663) (lf 1958095) (lf 974935) (lf 1695939)) (node (lf 468400752277372964) (lf 1827035) (lf 3326217) (lf 468400752277372964))))) (node (node (node (node (lf 1106053) (lf 101716705222823) (lf 68725718605909) (lf 3326223)) (node (lf 1216014783430770704) (lf 101717107875993) (lf 126459139875010) (lf 3342687)) (node (lf 100615582834835) (lf 12027736546106405347394) (lf 7449976939) (lf 98967321215016)) (node (lf 10625612834976808763408) (lf 6510223433) (lf 17114783959) (lf 15033172035))) (node (node (lf 10000375941) (lf 3288719399) (lf 1135028616763637916) (lf 3227941)) (node (lf 10805715081) (lf 1432179870104141854) (lf 1044961022799544484) (lf 12080701492)) (node (lf 13745371906056) (lf 128107668971721) (lf 16980484301) (lf 105565196386356)) (node (lf 123705863905425) (lf 5839151123) (lf 68727664902204) (lf 126457259802696))) (node (node (lf 40133852274697) (lf 11879653521) (lf 140202833862871) (lf 3244351)) (node (lf 1728659) (lf 1153027619828400288) (lf 9076843046387410583718) (lf 92369177608216)) (node (lf 1302685) (lf 1794255) (lf 7449976913) (lf 13423263816)) (node (lf 10773132748219717271556) (lf 531472590289027094) (lf 572024230268092478) (lf 17047347326))) (node (node (lf 7379382255801213173892) (lf 101716973625493) (lf 53332488618016) (lf 3244363)) (node (lf 99516071190661) (lf 55530236715013) (lf 7047258153) (lf 11275567144)) (node (lf 4228112407) (lf 15906611405) (lf 811091) (lf 117660629778496)) (node (lf 56627600613411) (lf 123159866687640) (lf 3187075) (lf 126459138850916)))) (node (node (node (lf 1597587) (lf 8560118009301034123428) (lf 68725718556749) (lf 3162391)) (node (lf 1302663) (lf 106115288604825) (lf 55531981545509) (lf 3195245)) (node (lf 118209782161559) (lf 8486430125394151096454) (lf 1941613) (lf 13087604776)) (node (lf 106113677910173) (lf 101553310987325458780586000) (lf 16577650871) (lf 15435874371))) (node (node (lf 13221666949) (lf 7449468967) (lf 69825498701915) (lf 3309863)) (node (lf 14027071633) (lf 35738356260897) (lf 61029808136231) (lf 1597575)) (node (lf 119307817394327) (lf 8560262138234951729288) (lf 8523735147) (lf 12080242740)) (node (lf 2617548835) (lf 981902380672499858) (lf 140754468831452) (lf 1695828))) (node (node (lf 9740205143287027277828) (lf 3557187619) (lf 140202699579551) (lf 3350935)) (node (lf 46732801122323) (lf 581699) (lf 7047274597) (lf 10201096216)) (node (lf 1794207) (lf 5436448837) (lf 60480388137040) (lf 14362787926)) (node (lf 11342749829) (lf 122609976533143) (lf 140754603131102) (lf 15435874388))) (node (node (lf 112710479126669) (lf 12148048020) (lf 9445746397716005191840) (lf 3178833)) (node (lf 810731505810817156) (lf 97926681079912863791333380) (lf 860233) (lf 1278019)) (node (lf 10805829783) (lf 663631) (lf 2023651) (lf 138551351017536)) (node (lf 127005875314855) (lf 6376104027) (lf 3285391) (lf 139653412798566)))) (node (node (node (lf 2483101701) (lf 1450149) (lf 123709890977949) (lf 3326231)) (node (lf 2214731785) (lf 864792845495894168) (lf 486445941139456036) (lf 3211631)) (node (lf 7895918115861830975622) (lf 40136939708425) (lf 8389501029) (lf 11274977320)) (node (lf 123708011454623) (lf 123709085524113) (lf 8389615707) (lf 17046683715))) (node (node (lf 1237127) (lf 3288719401) (lf 69825498701855) (lf 3227955)) (node (lf 1543675923) (lf 35738289143840) (lf 4353927054535982366758) (lf 1106004)) (node (lf 119309428072601) (lf 630851) (lf 8523735087) (lf 123157382692916)) (node (lf 1351717) (lf 50583239802948) (lf 140754468831452) (lf 15034081376))) (node (node (lf 110510650499205) (lf 33538661834789) (lf 1843297) (lf 3342661)) (node (lf 46732801122309) (lf 1630403) (lf 860263) (lf 13892780056)) (node (lf 14832378013) (lf 7315497029) (lf 59380607877168) (lf 16912924796)) (node (lf 125905424130181) (lf 9076770979996205891734) (lf 141304359002305) (lf 125358687682646))) (node (node (lf 13758472325) (lf 135252279746710) (lf 6913040483) (lf 3178845)) (node (lf 17044108140563) (lf 125907571875973) (lf 128108608659657) (lf 1695900)) (node (lf 1318945) (lf 1712335) (lf 2023543) (lf 647235)) (node (lf 26940786663461) (lf 14967087323) (lf 3178761) (lf 26940786663461)))) (node (node (node (lf 4630814725) (lf 1941669) (lf 139103322218653) (lf 3277089)) (node (lf 5436088337) (lf 173731159212093) (lf 130307766132933) (lf 3219847)) (node (lf 13745439023113) (lf 468414498119122952) (lf 13429788191944845590604) (lf 126455112319016)) (node (lf 106113677893777) (lf 5839167571) (lf 68727732019261) (lf 13422461000))) (node (node (lf 13745036271621) (lf 3288670225) (lf 105785658228184424664121374) (lf 3277117)) (node (lf 10134659219) (lf 106115221553312) (lf 131407143297191) (lf 15436144742)) (node (lf 7969822190145161576596) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 139650057355316)) (node (lf 29139809902597) (lf 50583239688212) (lf 69826438225983) (lf 15436734566))) (node (node (lf 92919001391241) (lf 32988906012692) (lf 53332555735073) (lf 3293511)) (node (lf 99516071190675) (lf 46734412161093) (lf 7047274537) (lf 125354526933016)) (node (lf 1302559) (lf 15906513101) (lf 974899) (lf 109964048269376)) (node (lf 125906229436549) (lf 123709622509721) (lf 141304291885248) (lf 125359358771296))) (node (node (lf 647185) (lf 101717107974313) (lf 6913024035) (lf 3211615)) (node (lf 1252017190694215698) (lf 1026932878448541828) (lf 128108541542600) (lf 15302099044)) (node (lf 35736342700049) (lf 1712209) (lf 8523800679) (lf 688195)) (node (lf 468396903785332744) (lf 1794259) (lf 3162383) (lf 468396903785332744))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac4b9894110ca0fe4456815702b2056c0a4842300220d841ae896f042e02a4019496f844a008c4b743d987b225ea4c2c9850405265648283b9037e06e41d183a10ffd264e21d8439105d21a643480929323257c1db498f860222da2fac33f0bea18824c4c19f12e9186630c8086862b118418a83c292f71d044bd86a9131126362c385d2931712142c584ca93131674124897492f725ec3a0859d12e626241f5898b006e00ec04786bb0d420354486839d073e1ae41e983d707ee161c229498b8b3a10944a0825512ea067c15f83f9052a108c0a483671186073c00849898e821aa42ce842512aa25044ba83f908460d740a4896f00a600424c3c087030e18662ff869d0c3122661128149113125ee1ec897a930324141dc83bf0b4a007c0dc83a30742146c3ff48a384922192434c5d9114621a22b8c37b06ee11ca1ecc9810dd50f4e1e9857107b126063a2874b103d1896315869f0c4925fe2c5830b07b125f61a08347084d25ee3a0898112fa1aa44bd497d8b3a109412a819f049201b44be897e930b00f409e498389ee12824c0c6a90e8216744c08974913f227c04346058d3218124c0c59d084a2554124806100da25fe059835d07f2108a4bec19f00c60a5415f497b8b3a25d24bcc5790eb125de1b3842292eb25cc432842492e70d041a3842292e315f43a7496f81660da4036842692db035436242ff85aa0bfa4b5c1c1111925a606a83b892cf03544794965890a128a082c0dd020a04fa4b1c1c104c125862b185a492bf159c1d9849892bb04241ea495b84b60ee24acc1d1090a129a252c1d1090a12924abc4011279225644a827692ab066c0d4842492a7135c27787a691a715e4469495186c20d74194494f8e1e207c373494d8d4a13d4358494b8496024a4a4c05f0165251e2d489458ac60eda4a1c39f078d25061a18349084510a61c38556884b10a41a284249137017444d493f8abe097a49ec5930b5124ee17184ef11bd24e6439825e926f0e9421683c2926b164c2e2493380da06640ae49318d3a179400246558d361952497c1c1092d24b61c3855492570b741db492989ee13022fdc69b0bf522ee2d585a504b622ea493c3d707b20ea422949039206097a492c28904e1248e14d87708cdb19b419f49218382139c101491f8802247628785b492370e241904919922a1f4a48bc0c90255245606a812a92270b8c1dd491180ca0cba487c47d08fe1ffa486c40b0771242e2b183b891cb0b8c4724909870e0c8a483c2dd0a1e12a2482c261120715ac1dc490183c6080247fc249012518ce1218633010d1806300808691fb0c0c47dc477096123e6064825e91ef021c337869d0bfd23d629388c291e70e7c1dc48f183aa0a2413448ef83b609ba476c38708cd23ae088827891d3199c19f48e7873e0eda472c4770929139617184e50935238e01e820291c3060c09248df8932159c1dd48dd85c620fa46dc2e3077d2366087827691af0b741df48d5809604aa469c57b0fdd234608788cf850e09da466c1b704c1232e03c815c919303541dd48c781aa0982462c233057d19a633d85ef867e17bc33448c380f20892460c04b024d22fe17b84a6917b03d409248bb8ac2125a45cc1d70426128c2538363004a0bf240dc195103522de2798387064122d60878278916712142c5830b09ee131a458c5810b26217a457c0d504c922b61b3834a91570304454c3f902a5229e0d2824b051e0b1a452c28b04d1228e2c281750a821742450c0870552227e30286990c91227628b85a69137075c1094609800a036c2f2869d0c1122660ee80108887110c44bc3a907a122560858092912705dc15b43cf827a0f3c1954663815a024a2f3c5e70cc60cfa448c10f06160f5a447c5330866171a446c477092d222e34f85e8911309041c68556910f0ff42e948858b26169a441c099012e0ae2440c5070a16125243fc17507fa114a43ec39f078921ee18f809b0639172612f856b0775171e2e485590b8d21e62af85650b8921de0cd819d0ed121d61ce83d490e715942d448718a66153a437c58f04ed21b62eb85b090d70c2c1ed46658cca0cfa434c44b0b9d219e2ea8639888e161c2e7460f8c1e179c31c82a090cb051c049486388160efa430c14b069517d62fa866c90bf10cc2e2485d8816119a42dc29b0dc5216624284a090af076c42ac5230945214e2878851880216ba427c58904ed21360f782128cbb185434c865c90970c2c2c583d69093158c2d444bf897e174a423c1cd04d121162c485cc908711dc26884989083004416a82d7065d20fe1cf83ba907b0c2c263483b81be09aa41cc5230b611e063c08010906f1adc3d78092906b17543b4483382ea054a418c5350a5a20be043833f0c0220b634f86648987121427c84c2905705cc0628114905308f4413c5330aa120962198462904707bc13a48218a1e16c240fc41d082e0d2a40ec1d504d1206e0d380929033021c02885ff0d3a17da40bc4010b4920563308607810e17d4303481385ba0eea408c1c104b9203e1cf856c901b060c15b480b81ca09aa404c06d0449201e1d68574900b001404385e90d3e18022f6c0050bda17aa401c0c904dd200617487ff800a0cfc2f5869b0ccd18ce2ff869d0c651ff60d0819101251fee0d182c48ff30b8c1db47f789ae1d523fac4e309ae1f9a3f9c4e30ea5) (ReplayFast.packedGroup 6 0x1abe01782fc86971ad41a5464f8d66193a16bc03b05ad0b2e35682ca86230de4188430d86f20c32187c379061d19f635a867c86130dc4184430786e20c1a182c37106090c261678308860f0b3c1834305859e0c121a5c6af0695002e005834a801f003c1a540118f120042387c79500211b4636880108de31d14008469f8eba004234ec72b00211a6e3c280108d331e4400846958de20042347c78d00211a2e3cc80108d131c3c00846858eea004233ec77d0021193e3bd801086930d2400842d785ae0042165c2cb00210b6616c801086870d0c00842d585aa004216dc2db002117ce32785f28c9b193c32646438c9e190a318c64f0c61188632786208c2f193c30b45fd8c9e17f219fc685067d001634280048ceb1a1433e465f8d0a197a335c6990ce9094e34d825289071a6c241462d8d3618b2313c69b0c4d184e34d86128c1b1a6c306465b8d36196a332c69f0cc917a634f85e88ca71a7c347463b8d3e194a31bc69f0c75182e34f860a810f1a7404346038d3a1a52241c689090517fe3458482867f19ac19f42538c6e094a043c5ff010d17c63018086800b17c400245f38be600124dbc27f1045268614388949173002c45c493b81aa24ea487c2d3121d04160c68104929f1c544a744a589f21292446c4d11119120e169848285df0b34177453f86ea14fa220c373088110f61b9843c887f0dcc21f42f1859a0bc2176c2cd05d90e3e1b7838e932f0df433142fd85aa0bf2033c03500cd0e661bb839887370ddc1cd4117806e045a08cc0370231045601b811483e700e40f9454186fa15020f8c03903e1114e1bd8452875f0b641d742fb85aa0bea2a1c37d0a85121e16d848688ab0dec22a445186f61142188c2d706210c3616b830c861f0b5c18748ab82b222aa43fc37b10fd20ae01b882a90c31ad4357886092ab14cc40fc4770965199e48585a8843b1764223846e815b199c05682bf05060b1440f821d0d8a1b9c06a89550e0a15e42c986c501aa1bd437789a092ab1bd437785d90bd61bf2488c58b0616130240fc0ad103e199a456c30b1221181630280869117001444586108ccf087437545eb8816265a10ec955043a1b5c06a877906da0dec1be89b7015a0afc141871513661f1c2c98579115a13c42f589810a26199a4d9c5890ba5268627885eb1302144c4d086678b4626cc12f82650cce26f6128824f037e17b24c0c5c30aa208dc4de45eb81aa164c29785370a6617ac34d8667130226ce20389b28bd703542f5862d138215ac128824f119200140f68041003e07fa4e0c6890bd609840df81b90382001424189bf874615b24dec5c10aa205ac11f889f913e0a9a434c0d5127d08764aa80f104aa0874007800b01de21a40ae49bb813e15524dbc74b136d26e62b784a8905b10f419f882d0cfd17a62f48004936f255407882550e8a08724dac055041925560568955103e1d2a4d9c40f067d26c6171831e92ab02b440f8954935f14cc2e1495581e21d144aa49ad8856174a4d5c40b0b4925d6171831c8433102c48240ad8dda25d410c80ad0d561d8c432421984321bb2451c40b0b5108663ae876301e21aac4ba821902960d2c0a4815d04aa228c077802f10ca02c410d836a91471aac4ba80f10eba086445149758dda26ac355876312ea102c3fe8768935315a424b497593521b3437689ab0d561d8c3ae8899036e25d4110814b029205541a5801106c600cc0538864935726a435587630eba03c412a821d0dd9268e0888276843b268c10e89aa934725d411089a293570574016814901dd179600281c90bca1a7431144bf897e09ea4d4c6ed0d561d8c3ae80f112a9269e24b89a58ad209824d1c86502ba052c0a480ef069600844bec35f016525d6112807302920042451c8a302b92556432893311470374071801090d301b443243d9885617120f0c39708d9056e2ca85130b4903c61ec815b01e20782213c58f022609da078c59d084a25f4451824901e209141fc8427069a25544ce88690e0925562ce897d084a100437786f5129e1b1406a897512cd03c64518249048a16744be825512aa0a14078809302160a14078827704e616340f943f787ee173a451c8a30b3a10041fc842706ce0da411281b711321b124cec03700721b0c4cac58904f5228e2ce8955103f0a1415f40f1801a00dc003803501e204ea0f0c6ed02b70f640f0899d0802068c0ad82450466207c1be8715114622b42ec8844914713c43bc836d08020a1416185d908d61f1c2c989670a36144c2d488a31329238e08783d29147032412d88e30289207e45186af103d228e451815a933f024c4c4c037007209ca0adc1a308021fec15f85d905060a140ad88ad86da1de43e386d70e2a03544c4896682b7105c200899f01aa24140db815b1159268628d8994915b1004112850f115a259c3cc499f8da2207a4cec1e10ec61d7440f497b821e04f24b9c0650289259e2c985a483c30f644bd81e1080225cc01b803904e609ec142858f0d42259c35c4973849216744b9886493371b1c0e086de83c325ec1ec859d03c200e401b827b0b1217740ab82c483c325ec0f083d89333035412f4997921a158c2d289898a3625d6289899492df035449c494181aa049244cc0d5120907862ce83f904aa262415f82831312108c1b4836711860d744a08975113225bc0f0497b8b3a)) (q (ReplayFast.packedGroup 6 0x109c4934b4b860612da59fc599167d2d261cf83c2968f0a8c5a2c2390571288e2888a22968702ec07f4b418a6626bc2e3859913c52cfe2cd882e967b00f41904b3b8f0a098259cca6f0c012cde2b384b0966b166c2e049d3871a274a599c2330aa913560e084d493ef100c20489f6966315ac12f4b2f860612c2596c38709e61552079c43308c103b6076800901e50b2612582c89657190414f49a581aa2692594c23d13bd2c9e24284c6964b05f415b4b23819205dc0a24b218cb20c1258fc01f11912c760e28260963705243784b1985ba0caa58aca8d092926960e089a516292c5e182865b11d12c560e08498902b12cc25881e910292c4e28c85110ffd205640a8304912b0a1444a4b11874a0e9c3ff480581f603e44024b0f8b0210cc2e04a078b020f0c50385c0961b0efc50a82df105d2c2e17184ed161312542b383b6960f101c2d44b058192243257ac70101d22bd2581c6eb01d21ada580c1110756212a57fc0e104dd2bf61c6818110b920c62ab8551071a0e144184afb88160e7c2c08433121a0f1408e846295f311c4193846e95ef1e1450182b495eb1c04070869895e7076c5554af184922022577c3a30775200653d880095db05840b484629573011455c812a95d703a407086a28caf195c1774ae9845e08ac0fe4ae783b612a2572c47909292b8e23e856c95c323040b088d4954324c45504531846e14c256fc1fd15bb078c13a4a9186ea0dc423a848515221ef256dc0e101d2193a56cc8e908f617b256bc6ef105d2b56205893c8a1b11e4297850c95a708d415182b495a323a432d882f08760c12567c231105d2b3617581c311bd2b2e0dc85e895930e841db4ac784762b160bf82ba958714bc2e14ac1857e109c47f46698cd2104255fc6fd01c203a40084abd80960c8255dc40f0a36169255cc23f013e155a55bc27d13f52ad61b7837308c12ace16882cd076d2ac652282ee955f19bc1c74aad86de0dd42a74a7b88f629ea46bc50f0b46235c2544aab890a13dc2514aa9947620ba409c0c910252a9e3dc878b105d2a961d4857490d7162c4354aa38a5a12c2550c62303952a7e0bf85f0953b28340944a9b8082070c1014a9980e600ca54bc203035e080254ac1ed04012a4e03c836a8a6314c42a84a0d941a0802548c57b0961289650b8a250a321992547c0cd01ee0492546c5190a22124c33685f3074603341dd48f791ee0e3a545c7c30016003c3784a898afa21f2543c50509812a1611982c4950708f40c182ba9503149c4ec4a7f8382269a53ec78511d129ee0dd849694f309f41344a7782f629d60b3812494e7093c12881bf0bda280a538c2bb14df18dc1504a5f808a297a4f6c55713da0e343004a6d94620ee4341ca3f0d0529ae0fe8017040129a607080e90da1299e2f485ed0c0214c44744a65809607fa531c40308c5298613e826a886310c42314a5f82fe04aa52ec5d70bb61f9241ac8350ee1296e1b783750aa929661a8834f077d295e32a82ee94ab060c5254a53808204aa528c2d905b615d2527c237045a08c40fe84930aa1293624981fc8c8300143204a4b86de0dcc2324a4985de20fa523c23700960e1c100822f0aa92916020801f0405290e3e285d70ec129061c2840908c128fe1dc835507751a0e2f7867b082519de51880870c0a19dc341843d073e20fc1dc8355082528f600f85e90c5528ee16882cd077528e63f58a378a4616d251ac23b02fe0ae2519c17902d20492518c3a107de0ee2517c43302050fd61d08403085e0fd2445c39f0746222c0814a2d810e180432885e907460ee41dd835505dd28ae0b181650b8928a630c818a944f0dd41b985c093db155c2a8838513d9289650b849b05d21992510c7151441288e28c88e89443002c0078688943f18b40f64a1d8a6615fc2e04a1b818203ba50cc4650a96171a50bc51108f2125a50ac3a108060ee2509c55508ba171a508c52f0a2215424c1c2f31305283e045824c941b078c505c0f504f5272e00589ca94130b741bf832c940f0c0429584c0940b10dc0814a0385460a942f844d588ee135424b4a018a42276639889d893ff060c37e49fd8e96002c00786b693f7076c13449f98a8613024fbc0cf01ae1ffa4fac2e3093127ce20184090cd927c61bf847093df0e241c089e293db14bc33249eb86020c7242fc58110bd26be2bf89ae93d31b1407086d093cf17c432d830693cb13b417188de93c710bc21b882e93c301140c0812a93bf012c279820293bb01040ff49db87460ee24ecc00f00161a724ebc0e902b92756070826a93a70e1441749d1836e09a24e7c57307a1273611e82b89397003c34a4875885621d24e4c04b116d271e1b888150611271625384a306c60bf24e1c7df09d61c6a4e0c2390a2620ba343c6070d0d26de123899e8f330a143c882bf11fe1e56085878c8f23091414782be8f1b09cc13b87898b1a07ca3c2c24f04a217b23c0c05501651df628b871c8ef71b9c0e086fe898b13142b784c882a305441a447758f5e002c00786a28ebb19f40494745926217b431188e90a3a0722395c76300161d8c007869e8e1f16344db40118d760042378c6c10e1d1b4635086d08d6f1aa4378469f8d561a7a34ec6a70d391a8e35b87808d371ae434d46998d7e1a6234ac6a30d291a3e35e868e8d171b0c34546898d4a1a22342c6b10d09) (ReplayFast.packedGroup 6 0x60c15a885b0d9132064d7873a899f133c27384db0fcd133e38e84cf0e3d31fe27384f30f4931f628b849a98f70abc1518805024931e62d883670b6531de2ac85a69237012448d430d81aa2c74186826098eb034c5664c73819a276a638c23f046e278a637c5470a6e119c230818113c531b62cd842f0b82151c2304c6b8c7e0a72634c5b50a4227f2173c4f10096277c0ff888d093629ec11b82e70bd2319e31581ec918b14cc462855098cb2d6c5ed849718c703240db827081ef03dc05e4c61883e16ca62fc4e905c62f5262ec0730449316e2e282310b8131663368c578c860a7262ac0f10e9925761d5895c98a7181430a810298a30a6c5c54c4f8aca0972626c51d189710342d54b898536099412e8b89182931260df81b90bd9311e2fe8660988b0a1413b446f888e0f7c23746198c320622536c5c30a5e29b2621c1d90de130a62b984a09847138c2aa4b5186de2d425d4c045175129b651d8a6c95a30b3c5684bcd859e2f32445c2d1111522462c7889096eb00e401d84c4969f10cc5a74981944e2602586c24116e928b651d8a2c877b0ef4586467786e619da418ca5b106129b61b98a6c95a30dcc5684a6786ea299a527c4e7149d27be1b989ee982716046094b7186ea2dc24e9c36f13a52e3e1b98b8e93270dcc4c94a4789e6291a4f1c37313c52cde2c18b369837075c614483d850620f25e6c373184505ce141817292d7136c4b54b79859a2f32588c59b16f12b5e1688b1091731bd456b489b913622e2448c3e111212f9e27c8be696c308dc5b048fd899e23f2583c597160d26d612389b491cb134c472424b89fa092a604c4fd18110fd62cd83f4930712144c148eb8b1e23aa534c58f183529760728a68906b297441a431180760c42187c03b061d31060ae8073187f05243454c318f8e002c6184c3d853630ee51c87f095470e841d185f30cc219b41828aa29873136c61bc23d03f927d623b84d313e930d607381d304d930ce17381c5093130c63e3800f0d15036e00d80da985f1e943c487d6985b102c14d896e985701ac00480310046085c10f80b306d6055c0a94b37966e0f1a614c4fd05ee092c60284aa984f07bc2c68b26984b148c11249b5839e26d25e9c58f018920f62c681ef09f62f4c41e4c23886610bc58b489b89fa226a5e9c56f10452c9e27c8b26861b06f45e9420f80760c32033c20f00ce084a610c0c504ed307e21085b68f1313642998788983b0b742534c1b875604441ed4c19871206142334c178712119260acbd71721304e219885f0ac60f0a608c6e30d920a6c3664c0f8b2617025fec6ff01d22ff2606c1110de1302e01b803904f12fe61238055039e08525f4c2471011092e02e82f7065903160628be882e709dc5fc824b02e6024a29ec57f054614f42e14c0980ba301e0eb8214980b0d7c1cd4c038b2626ba600c0e90d3d2ffe28b888497fb1a3c07086fe97f710042d94bf795ba2fda5fccbbb057d2fde299858117d52fd6185832e97e7145c4464bf1886e17125f7c57f12a92fb628b89aa97d711dc26784b2877b0b4416683bc97d305cc08b4445888a173a17fc13f0042050a012c02505fd269627689a4841f083c054821297cf12140eb82d7098d272e37b89ca97cb0a6c5f1c23d05691e261818581086612c42b085c083e31e240f8466382da198a264c58b09f60c2c2644be1881624345ed856311ae228a5efc58715492f76145883a822b0d2c00782d905ae1a6c223858707b60f441ef811497b7242c2d24bd983820944065826097af165428a85a6965715ac1d18b2b04bd2f561dd856709292f4e2498a8d07420eea5e8c38708c12b6623c8ad8979f14cc25948958b1a22525e6c9310ca20bb25e5c8bd04f52136143884c979302644504bc7850e042c0a1416f828a05bc0a04bc58c5a17c25e1c22b044e12ca5e0c1ef0b1a0a1c13a4bbf8ad220425dec1bd0bd92eee0cf818f01252ee60f888b2932f026404d855682e3162416182c102e2265a5dbc47509512ed600c82f0971b2e342d34bb38136025c2324bb186060f0a424c40b109224325d7c1bd04b92706120851b13812eb618183c8975719fc21f4ba9830204a25d3c1b7094d2e9622385ce9747060c5cf4ba1873a0eda5cfc40b08c52e7628a81bb0ffd2e6e18189429733145c2a84b97819a034c2f44b95880e20ba5c9c4050b2e16a25c8c5a90b4e0d6420288e8971f10d4216882e971b158424a4b8b84ca09745c4c0d10f092e1e30085f10bd21e14065825e970b26a412e496b8a2e25aa0b8c1710b9d2e0e5ad8494934b0b8c4d24b8184022b1c15d82b5045a05e44504b7f8382126a5bec23d16f7139c0e081fc96f310e42c085330b812dde15182a5105d2d8626d8b6096e7144c5b94b75847227044178b738b2a169a5b8c5370a5e20ba5b7c265137a097a5b6c39f16d703544864b69870e13644384b6783c612da5b2c1b716512d8e024838b16bd2d8629a8554816f02dc07f4b5f89b20c0c19048fb899e15fc29988fa92ab133c4aa48fd8b0214cc47e4b5d8576155c0bf838e943f080454b8a1e96b715842d24b5981ea05dc0a14b57836e09ba58ac3610b6924ee27782e3127606f4464856707422c525aac38708c92d4e4d7856109612d462a589d30b32170a5a7c2b90b8e217c0be81850a6e14bc2cd882f13da274c1ac8460969b))) (q (q (ReplayFast.packedGroup 6 0xd04398814906f60df44d987c701ee087c0fa86b5012202343b1824d1912143c28b87bb19b6335a07bc37d06f626cc3e3821f1972181c0a480f70b3a13c40fa877906da0aac0cd828505860afc2ee823308ae1e3408787b308d61efc29989af143a26042aa816b0872146c289833f0bce192c33782a700fa08b45a5838e88d713c42c6827503c6080433e803d00e6038c0a2846b02b9181e1bd837d0af20fce65a87c6868303dc07282e78292331413740f7843e13c436b8779068e0d045df873107e603dc0db8bd30f8e259c4e5814919b61eec5ec8c7d14f6269c1aa80d101aa0b9c5bc43f3843e181c1f9882d97a61f1a303c5170f7617fe1a3834107d2336a1f9c5b9177e17fc0fa87310a1e087c28b87bb105a1b5c30381f30b261efc4d78a1d02d614cc2bc892f07e6097c28185a309560b741df87ae925f1b5c27881f50ad212cc3a5822d044209ec14c80f50556049c0228cc6905b26f436b43f38626087c2c989af143a05ac28b87bb0a26146c2878347068209840dc81bf1396052433e82f7176e14cc10f85930af213c43bc836d096215b45e683f315ae20b2303c21f0a2e1eec287856f13720b743d780d51192235c59845ff8dae17fc2c6874a8bff087c28b87bb090a12b4289851b09e21f1c2c985790ef20de41be84cb13f2078c27b879d0096080411f82370a9215342e185c1064205ac4c989c681ef087c36b84f1177e1cc45e987c70b2615e42ce8379068e0d041be8c89110a272c0a4874b130214cc29b852f0cfa1efc00980730b1a24bc26589f903c631ec2b480f703fa07fc1308233007a03241128033093e14a207bc5670ad213c43bc836d0372070412d85ff157217cc07b860698f70de41be892f0996078c63d82570ada0e742ba4c7b89e207fc24b804b0f7613dc3ce492f89e211d4242892f0f752f4e1bd837d19692f161a0834713952efe1a3834113961ad4048808d02922f1210fc21f0e952d3e3e1834706ee0dec1a08cab13952a1e1bc837b1999088613a8bd304e5087e10f87630f860df41bd8ca90f8e15e4110873103ea1ad41a38091011a0ddc4f681530eba32ac00987b7150e1b5c142878d01ea043c3d987af165710cc43e4a87843e1de45438401194e1ebc44c80d503722caa543c21f0f8613c43bc85b5146e143c3dd8a7b03822f642f684970c7a0a7c5df49ed868e0d041f4c1491395088635a8091011a29e453080c1005a1d7210fc7c30e960fa411089ed068e33e43e38a87055e2d3c39887af0d6a0de4048808d06f6087c3d98a6902a62f163ae8cc501d209ba10fc347068233c4278877906da16d451b850f043e1eec1378c7514f6032452f8c7a969f046c15581f504aa33da4dec0d50f5d08863a58a87068e0d0467c87c713da08f43bc836d158e0aec50189cb02ee107c3d782210e6226644de8ca0844316d41108cb0950f27b436b83470682272c494c6b50122023420f819d029233bc3ae43e98f861d2c4f68457047a13c43bc836d068e0ddc1bd834106fa26cc3e38579150e1b5c4e6817702f205fc4e5841f08da1ebc1f487b307ba1e740258201152e24a42e185510aaa171c2cc859b06a620b2494c36d0a6614dc402cbc503d90fa61e0837b06ee1d2c3e18a87139a05dc4f68341068e272c20f846d09e20df44d987c7047a0de41f488050f7616d428785510a661efc2c68485125120163e1874b13da0d041a38a870dae27344e5841f02fe05e41be837b13661f1c48e874b09e231d42bc87c313da115c11e877906da154453d8537100a180443e8b970ced2a1e1be837b13661f1c4f684f103ea0de44e68a8707be0f8c3d787b30f3a33cc51b87bb0a0a23f417187bf0b1a130423a8ceb09292a1e0bb834706ee0dec1a08cf108d927b611e84f113da33d43db82ab03ea1de41bc836d06f60df44d987c70bc2284c5a785330f661efc087858f07a60f6c2d883e10ae6148c5434cfb819e097a4f6ccf90f8e0a9415182ab0bc213c43db823d0ef20db43d783f5104227b267cc37b06fa26ca67ac37b06fa26cc3db86d703060aac0fa85e119ea1cc467bc2990f1a03d44a087ae99eb02442d985b11156087c1374b6596ca09a2679c347068233c620f89ca99df01cc071815c99db158c50e4ceb8a1e145c2da87c299d329ec0f64ce7989223a2672c0f50791338e5cb860099c3041c13c4cdf8ac212ca66ec41f0b6d336e0ee867c99431de41b682af1942280a66bccd7044933660e0889899af01cc3ae4cd58f0a0972669c28104d533460c28606999f0a044054ccd821e0f6a62ec1cf18b9009e0e780270449332e0e68924999302b43d74cc786da227a662c1d90cf9330e09280f50f19330611381fe997f0a1465ec58f11b132ee0db8a788ae306a42b84cb986f60df42c989b30f8d32de13f8846996b26cc3a54cb386f60df42e84cb182ba32be0a480e90cf932b61a383410336272a655c5db0346107c2384ca98bae1742653c40112d21eba617c7e7185e1f7a652c723104e1c7a651c7cd01aa1b7a650c25d04ca035c3c24c9f8fce070439d4c9d8242080264dc4e703860bac63e4c9981e21d9264bc29b15a9325605687369927035410c4c919566033c2f44a1394260ae2349c33f0d26147a647c5e10b612abe2f38aae991b0a6c3a04c8b836e125a644c29b1109321e11e8706990b08f438d4c838572) (ReplayFast.packedGroup 6 0x1ad41bc836d068e0244046837706f603dc3d9820b06fa1f1c15182a50e96163c534821f0dae054c06a86f7055e2454092875d104600f407a80130f760f6c13b827b12760e74104879d07760b7419646f781aa1de41b6867d933222bc2b581b10776007c5c383f384822b121bec37b06fa263210fc58f11a1082e07b87b30f5e055c3b1837b06fa087c15a82b7048208e43a589b30b1e0fcc3dd820b01aa229436b86f7150e19f45d0420b89c60df41bd874b13661f1c0ab8763056a097c10585650ad2170c2a4849487e7208c37b421f82ae0dec1be86f7125203dc3d7877906da138c1f9821f077615ac2b383a10746098458e8495037a2c4a10fc7af01ee0fcc27187b30ef20db41bd837d05c60ba4175879d0f6e095c24781bd0f8615b410f87bf0e9626cc3e385990b362c5c47d421f8c960df410f47c38f3a1ecc325877906da0df455187bf043f087c26447b78f5e0bac17484e30ef20db41bd837d04c2285c3a585650f0a26cc47487c7146217121f9c7b30c960de41bb80d504b61b5c1f982dd05c61e741f0806506550fce27187b30c960de41be884309321efc23a858b0996087e0f7874a81ef087c3d781570ec61f0c3bc836d073e03dc1f980d7019e1bdc41683b7080228dc3dd84e30cfa096c50b84990936158423d850f06b217cc2f685b711d227cc1f787b70b8a17543e3467d8802032415b817713da0574039867c92531eec65a8822914b0b7406a86d7019e035c325877906f20db41bb82e30f3a019419583e30f6e05f430085f10bd21e145d7482d87e60b7437b80d50dae055c325837906ee0dec1be874b13661f1c41187bb05c61e74032832d065613ec1f187bf111e1eda411c21f0f8619ee51b8839083e17822b7c24105710fce1cf821f0f860dec1be83b90776100451b87bb05c60fcc1cf8a3f0772087c2b785c510be29b22b7c21f0ef20db42cc859b0cca17bc32c867b0826223c1838c128417055c3b1877906da0dec1be825f04ca0ad415b874b0aca06c4128801f048208e44d985ed0be228ac3e340f78f5e0e7c1e0821f02ae1d8c3e1820b07720eec200856f146e1eec07b89ed0cf903de1cf83bb05c61e7427187b705ba28fc32580f706f20db41bb837b06fa004c02e832d065613ec1f187bf0dae208c15782ad122a04940b3874b13661f1c15185331032026c2aa48238f6e1e741bb837905ba192c02e832b07c61b5c009877906da0dec1be825f04ca1d2c3c28493136619cc3e38b5d0482280a2b7c4570dee087c0a482dd0f5e1f0c325837906ee28dc33e87bb00e6073c171879d00ba0cac01980e307cd082e1cf821f0f86192c3bc836d0192035406b80cf0dae1bdc0a4820b04b619f402c8073039e00cc16e83b70802057451b819d0f761edc2718a17093227cc23d85f284171bdc06780d5041620b2262c18505cf090415d420b8dae087c0ab87630f86082c15d82e712521eda173c2a506da10cc0c28a891406184c05b420b843e0a9436b87c306da090450189290c261edc07f8b2a82af087c3e182e70ade055c2ed820b0f661d2c45287c70c960a0c2c689570f7d082e173858f0e9506b6321829e82af22943e3821f0f8616c42d9850f0416162c3df84d70a66154411982c50122023441181570359082e41187b7114a1f1c3d98433043e1f0c325837906fa16cc200846302ee0b0c16282830416081c262859092af14cc26b87b708662c3c2b0856309660f14497c1e301ea09ca452c21f0f860dec1be8ca88adf15bc3254823843e2d3a2b8c5f30cc10b9e173874a8adf32b43c842e799f21f1c325828305ce1efc29984d706f20ddc1bd856f03c62fac25984b70f7615842b38a1d0ae21b5c4118a690cfa23c413b824b0e6203d43ce87af01aa232418b81269047192c1418c208ae3192c14182e70f7e087c3e18cf90f8e17fc3d9843306061edc3ce85db07c615c22ffc10f188915be325846b850609d2173c8230c95087e3d7892f0f8e087c2b7892f0f8e11ac3b1864b012216242c387b3073e32cc2ec87b7121a032417386d7051e1bdc0cd8149023204fa173c92f0f8e161c3d9839f08d61d8c65985d90f6e24340648b6d0dee0b9c398456f925e1f1c23587630ade087c65985870bb20f9a2b7c92f0f8e15bc3df8585043d15be2b787bb0a2e11ac3b1864b051e2fcc47281b70f3a0f8c3db840b0b562f6c064825b04e21cc22b7c8a50f6e102c49787c70c96087c2b785870f660f942ff88e709fa3072452c92f0f8e11ac3b185d9114a255c0788730925f16e42ce892f0bba11ac3b1864b0d6a26f439886f7048a068c66449f9848a02b24dec46b0ec6192c14486f7137a32bc13849bd839a192a452c46b0ec6192c0ea88a492af0ddc1bd81a908e124be497846b0ec6192c12282c0925f11ac3b1864b05061d2a38ac0050c52071a235c64b0e9611ac14d8cb70e61192e07b871488d711ac32587bb01ee1c5413f881c8c9732e444e446b8e622f4c3e3892f054a0a8c3a587c70c961efc64487c70a36144c23585930ef20db450e82bb0b520fbc4e0446b8f8e0aac3bc836d02ee11ac3db8185105e101449e492f97a61f1c2c989af0f7e1d2c325c0f70e2a0de40f7858d164e2ffc3dd446b8f8e16741bb837b0bbe255c23844398a36312a1a0c51b0b550cfe0dc87fe81ef03dc5e2421f86f60df42e940f78e96)) (q (ReplayFast.packedGroup 6 0x2fd6123852710112fce27d8bf90f8d2f4e38081738506302c0b94bc58af615f43ec49238ab2157c12e89230b4d11ae0f7846a95af0a6c56b433d8afa15ec19e4bbf82962cc25ddc4ef09c61e9219ec57712e21f640f7833c927f0a6c49f433d818a09ea07bc00f0aee25e446981ef08d615e43b887e5030603dc3f5833d0fa515ce07a8606867b0354007857911a625e40f786c30aba157c3828261122a02443e381b7007a1eac12384fb042103de2bc800f11a613e424280f70fa5003e2bc800f067a1c8c2be87190ae62e9e2ec86388ae70cf438b833d0e362e9c2b94bb786120c722b9c33d001e15e439187210bae15f438c85770b9e113463c8a20867b003c19e85730afa17642bc85770c72173c4b886fb0896068c162899d10c901be037815c8ae70cf42b9800f0af21b0c15587d30e0a2ebe0d18ba1815a09243e34573867a003c2b98ba10bb218e42be855f0fae070446387c89743003c19e85730af2157c3f581c1118e1f4a2b9c5730bb215f45d085d90b5e18e42ec857d0aee11144de45af883616ba5d0c6390fb526f600583e90d3515ce2bc87f10bb620e219ec55d067a15cc4de8b6b0df92cc61f4800b002126f64de8573067a003c381855d0bae16cc20089688ae715cc19e80d5175e2cc22b9c00f067a15cc5dd80d5055615e412a8ba10ea21e8c46a8177133a2eda5ddc00f067a15cc155857d0af609545d787e10faa22cc01c88a5176f051c4328c94975f0cf42b98ba781aa2e862ae890c8ae715cc19e80d517420df43f44ba18ae626f400785d7067a03542be855d0aee0df43eb85cf089a25a420085b70a4e27261f4800b0d1d15ce4de800f0ae627243f14573937a0cf406a857d0af6003c5d38ba1139215cc3d44ba78af627243f64ba1937a0cf406a800f0aba157c27b89c904c223240db82dd09561494560c14b151527262eb8838937b0cf406a8579137a0df43f549bd867a15e43f280d50afa15ec4de85730f5526f656088d28ef31dec12e433d8ef21f2c37c800f09e2156c4e487cd03820cf424b87d10a1e175c2db8c1f13792726007857b0f9e13c42be87c90ab215dc2448ba10fa22e9c3cf804b070e15cc4e4832301a20c2432c863b05e20d5c20685a4974f13dc0a4814b0d461d2c3ba44a7916600e418584f7090a0ea41d582d90eea0bdc4c1835f094e008c1964ba18bae173c63c844d0ee9291e1f486988ae7291c2b989c890db143c4364b8987d2211600586988b5f14842d747798af21f4a2b9c9e111aa05ec4e3433d8ab61de2007c55f067a1c2c38b80d516ba0cf400788450afa1c644338720867b003c422811b04aa0a6419e876501aa15cc3af87410aee230445ec0f504ed15ce2be876707ba15dc223857b0eda0c2c1e885730eca03541be876b09ee03da19ec11b04aa0a640078457117a03542ae855f0aee08f4278837d04be0a6c52f8969119228fc200833d0096230410080f503c609e43d78a370ea50cf6558863b0caa19c433c8691071e104c2ab833d0a3d2df640887cc969b20443eb493b8afa1f2245ec57b0abe08f42788a5b117a0a6c5f282bb04be2b1c12e8163024606e4402c201045a201245ec00f108a046c12a82990aee2d343e885d51275003e2af88bd0f961da406a800f0fc62d7614d825e801f1f2c06a871b001e2cc61be87de801f15dc37e8a370842003a45ec55d117a1d9438580d516622d3e486876e96630354598837d0ed52cc62ae892992d2100451b48bd8236095414c8577030624a438b870901aa22f413b49299662060c494811b04aa0a6414d87af0fa203546614b3183062cc408d8255053215dc5a680d506fa330c3a94b4d8f9a1d345a5c27503c62df2598c55d146e10044b48b178df22c4e21089bc95af2e245de8c14908b046c12a82990af2157c3b88723108a1f4c06a8ad70d6a097a56bc4570af203542af837d04be29b461e4845823621141f5857911a61f4c06a837d0fd62b0627b8919890a03da422c5790ee21f940c188450f56012c48c48458af21dc43f281830afa1f7446989790aee0c2c46880f512821f4a0b8c17110892ae63f489a50fa12a8e4348764950f15743e580910fbd2a0e3e5841f0df129b63f2841f0e0927b62d989bd88321dd24dbc8690f3d268620c8a20933f059c094498d848e1f1a491c1b71245255e0f182729297156444e493b90721f42494ca830e4230b438b492793321f42491c50f094523fe11e82ba811b02344a54663811a198a08ac08d022905ce046817291a302345a648a5811a2eea44ac08d1129226e0468ac0801702340054865811a23fa416c08d136d1e660468798904702344d0481b811a267a3fec08d124d1fe6046881a8f8f02344324093811a024a3e1c08d0ff91efe3f6829b0ed91eee2ae87b788161fe23d9c05d05ea2fd23d7cc8d0ead1e7620c8c308ef3070428b84968ec721fc1ea474b8a4a1bda398c05705ea0e4c19946f783ba0be425546d78e060a6c37646b592461fc2007c08d07f2003c005834b14a1192e046800f00162942303c0d511c1019e27c848517ce226c033437d8abe258a1bdc4e7092d0de616e832e86ef00bc195436d8bc216da1a8ca370f990d1e29187d68417118c1a8846482af184c08140f78aba157c06a88c904c20b745d3409185c62322046c607011a2efc398408d8f5e055c3b1864b0ef2) (ReplayFast.packedGroup 6 0x2dea67cc7cd162e0df4064836c999b22441d48b170b6a149c4ce864a960b129c662857d0af2157c4b887d703820df406486fb04ba0a6c3ed899d02921a6c4c7c36d1257052c210800a894f1564253893b12561da4582898f11461dba4c7c4a7127624ac3b48979198a1d04398898f0ebd2c164bc8cc50e821cc43af85790aba263c3b786d701e22674582836c931f1d04087855d070e148c2da8401077223b423080c902ee10ac09e83d3007a263a495c4a7199a1d4467a892b19ef304c3ab492b890a15742af825d036e148c51b84a9080224aa67ac7af0dd633ce4668a36999b129c49d8cc5021e33346794731821e224458084f7116625fc1d48039089e0b640498731001533ce402878718cf15ec2af823d09e223fc12f8177019204f401e8be315962a5c100822d18cd2016087857b0abe08f427888ff04be05dc0be8185019204f401e8be314b62a5c4024ccd998a129c49d810f05363334678c6d70d822c6c675c7c719b7038c0298cd7833204f2666c10f0aba15dc11e84f1146e10041dc825b03fa33260f1827a998f05dc476493b8afa1d9c3ea88b71276304c3ed493b8afa1ec424485790abe23fc0be818517c6097445081b7068e08c4555893f0f4122de3b3829b0fb61bec51b83f9084226f2253c7650912331449d87cb06a21d34087857d0af6157c253879f047a097c15d80c902ee05f40c28be3165a04f4118803d138e22da253c4a711210d461498b1706a133160078cc516971b7c00786cb03ea095414c86cd0aee2d2a662c00f03ea095414c8caf0d99330e47f8be31596058c32c861b0612062404f8049064132e642d8cb58baa20e2657c00f0d9615f436d85790aee08f427886c504ee267413a84270222078c0fe820101261b440db803d00d2052c005852505f2230c01980b111560daa4bcc57912f21b0c00786e508d61c124bcccaf0af2003c372857d0fba25e40878577188932be2bc800f0dca15f43ee8979021e32cc3918caf07c20f7c3e987ab0bc21f9465a8839191a1faa65ac5790d6a304c3f84cb3850e07bc1394caf8af21dc411e8caf0fd615e400786e50afa1f744bc810f06fa032409e803d124132be2bc87710f8a1e5c2ac855f195e20e435a87f1174a1f4c658c25f019e31de6248c76995f15e42f085df08ae29b451b4cad8216213a654c44f0125329e22685d299430d842114c9583ba12a20c9c1a50326024a646c1c110d11eee3dd874c98f7038c54c485583a2215263bc5a9080e2f4a625c3e90da1307e0cc8092983b15742ad83bb04b6126208ac00b022926864d086e6982715644514bf38a5624fa411c28710452f4e2ac8b73157623a25d2c29b16d7157c12e4b3d81c629422fac5f50311208e605882295af075c03480329597157c12f825d0036033c5654aa381c6014c0a249cf80c2273a543c0610125273e0cc814491a7234c39049b788a2174a49fc23d1659249e3a987af12961d5a434c55b10d1246606e869e8f3b16cc63c879d0e09234e2ad87d10fd21ea40e0886985c613b424c485b90b61b32235c1990f8d0db649987c68227149c210836c80cf11342e7400f8aee019c08988690bb2003c5d28bc4801f044c0338869001e15dc23585d9174911ae2bb846b12e121a6089800f0aee25e423588d28227157c08988690af626643e748698226157c43489990e9921a6089855f127e21a448c89990ec9246600781ef00ce157c2bb8919088e131c49389cf001e07bc2bb8b270602003c27c855f136e13bc12f825d18ee06dc28784ab05ba0c7c18e81230a9a0aea4e7c94b0236328c12f49198afa24624c6c4ef063924fe49f8868898f0f7427d830b139e131a48cc55f123124fe2be80670baa044c2af8639123326643e448698af2044c2af89990fa5044e08987af022625e4033833d8baa3184375411380ce003c2bc8113133a1b5c14987c3067a0a6c4c680ac867b1b5c58d87c700e60154123814b01660e54545411380ce003c2bc811b0226175431c833c82271b0c38287c70342091c036814b02921a2c3c083951861019e00785770af6044c0338bd30ea908462eb817081ef0034003869880cf044c2be800f023615dc07b87d50ea207bc14188eb107a1e8c0338a8681ef044c007855d0aee11ac3a680f716d61d5a07bc577001e03dc089846b0bae1aa44b885770b9e113c0468093058a067c3754113801e15e42af81130f96035412f87510ed20a6c37e87e3029226745a78010822715ec48c811310d21f3a089cc13123215f400785590aee07bc0898aa3030621a43e887c90f5a1dfc60e879f127e03440658ad70f9a13e4593830117e60e1c15d81d104662cf41084c1d916622743e64c13923221a43a64bf38afa1f2427184ef0f9a22cc4db49198af6003c2bc89190eaa1efc3808149133a2f2e34c8b4f8f8e052c0e7824711ea002a48cc00f02261ebc0f7829301aa1ebc2ae8577169e035448c42938eca0a6c3e84113801e046c12a855d02260a4c354874d0dd6052435b88cd146e2fcc3a980910e8d233620c842113f9044e08d800f067a15e460988cd133a044a466c00f0aba2f2c3af8091119a1daa5e5c0d5001e07bc2bb891983062f2a466c4f91231044e00781ef0aee13ec18584c704f6044408982db0126015412380d5001e157c466821098271be40a4899d0d46052c3e381cf0eea)))) (q (q (q (ReplayFast.packedGroup 6 0x12fe0078577094e07bc10888a712f2111c26386d309de1b3c36a80670ab2157c65c8b27060212fc37186d904be035c2d483b5080e0c7c43d8bd30bf6013225fc4850baa16bc5ef837c894f084403389790afa003c2bb86c70e32043c22383df097d0846108800f0d96019c38484a70d52064c3c844a78422156c25387528ab708442ad87510aee25e44b8800f0d96019c38488970e8e1eec3ab44a78422156c3d780670e121d5c24284f912450846453855b0af2003c2ff81ef094e0a0c139810f0421129e2ff88a7094e22b60878cb2894f156c007885b0ab6003c25386e28bff229c2ad8067001e15dc36387210e3622b42ff870a91a70c7c43d804c915b019c14d8c130e2d229e007857d11b21b6a2adc8b70aee25e44b8800f0d96019c38486a90ab61d042eb88a71952173a2adc8b70aee25e44b880670e12003c36588970e8e1d442ad895b0ea5156e274855b1866003c2be857b070e1d341718c1d098a234a44bc3e10616019427d88ad06620d6c4fe844d112d256e24284f910a922de45b895b021e019c2bc8cb30dce05244ce868902961f1c071881114411cc61f0873092b722dc46cc57d00ce1c640f782870aee32cc083869b136a208a45bc00f00ce1b1c2bc88b691a70c741918309188e013245bc6c5029226745a786d08def149c1124351882a27f2033c0670dee22dc3ab835105561bac0cd81490d6e038c0398c5502b922de37b857d06a20a144c488b70aee236245bc6fb03361e6237bc00f0af20d4436580670423084437144a78dba156445186d884230aac362899d028e229443280ad0db1019e4bc83510bae156c033821110721d4c27581c10dd6125c28788cd0b6d0846142817193120842033c17112f20d442eb800f0aee019c63c837c80df1084037437d8016312a0b8c97906a2175c2be800f12e21b6c142898902e10d464bc800f0ab2157c253837d06a20f7c36a86cf0db2219c42d89850dc50d461be84a70af2003c2bb83510d9a1d040878765116e1dbc07886ed0dee09da45bc35106fa129c00786cd07c21d7c3b288b7191a1daa45bc3510ef3148c3b9c5b507d71bb41e6c41908421caa1a8c37d094e07d41a883cd0ee61de41f583e111a6304c5ba4773879a0d441be84a70ab2157c3b983e1116e256c3da87870fc6261612f80cf18ee09724adc4a706a20f343b9837d07c222dc2bc823d09e223fc0be818517c6304c52d87a9127724fc11888a0916f15643e587d10f5a1dfc3cf85a911231014206886991fe2f8c262893f16e605f4567477383ea095414c8cae8abb131441743cd86fa129c1e683eb0ee60f842ae4779801e1b743ef83e10f9632343d14773879a0d440fa85790abe0fac12f80c904ba07043bc8149133a263c34743eb801e2d2a1e6c48506a20df425383cd07c213c42af825d037206fc0db825f0afa15ec00788ff17c6058c43480cf07d61e1c3d18acb0a46196430d84a90612062416e887a87d708f452d84c507d61dcc49885e90bee1804027822d040121a63e5879f098a0fae2918387127e12a411882dd138e0c721e6c351094e157c12e81b70a462aac1f5435185360f341a886d709771b0458d87c7028e052c029807301c6002c499835d06c230ac019435186fa129c1e683e106a212ec2aec7530e9a32343a344bb86fa129c1e683510af215742bb810f186e12ec0e0825b0f9a0ee413b84010def267409a836c89770d441e6837d021e129c1f08c7f0aee335a1a8c37d079a15dc2ae848919ea13c41a8810f146e335c200895a879b15dc4bc837d094e07d4007825505321b2c42d86c504ee04441e682750da2052c4d9800b0976149c37b8b4a86fb129c4bc857d0af6003c3b386db0f060df422b83e30f921e8427a8cc30afa0a6c43487da86fb15f43b3855f06fa1f6c14d889086fb15f42af837d11232d342be893b0f910df6007857d0db625c42bc88b70df61f5c1be8149133a1a6c0a580c90f8e002c408c4211265129e4bc857d0aee331425388110ece2e943a04811998a157c4488985160a2ee44088985021e2dac0e0878b18ce1f325dcccc51122129c4c28b0503ea15f42bd82550ab2157c658874305221d5c5b581bf03722ee43a384f50e9a1bac12f819d0192033c0a285f30b5200f433083b506120c7a658c57712f226145d2c447021e12fe25f83d2960b1ebc0878ccc930b15f43ed857d0ab2157c3e4829b0f061ec46588ba49123129c4bc886710d317542be8577100b1bec66e84450a0b149c4de44a7894e14143b581c10abe097425385050ed607043b2880510d21d7a402c5050ed2129c3b581c109d633142be87670e82043c2ad897f08560df40648c1d092e0ed4231846102ee15344c245058a0a224440287510f5e33da402c891160a129c6628559021e333440287e3113a1f7a666c29b19e1224658284a7198a156c448875309d6070437584970a1e23342da4891821e15dc4488c3783ea1bfc3bd827b09d630da448c10f0af215dc4488c7f199a070466bc27b186f078c61b4ccd933a0524675868e9993038c66b4891821e25e42bc857711222c044bf83a9089e267404982d90c9601a417a8527072610841b54505894e14141498b74902320443a94b7d8802118a5bac55f16f9141658284a70f961d342bb8579198a33343cf810f03ea08f449f85050a562dd467c86ff1992) (ReplayFast.packedGroup 6 0x184c50146098dd21bbc37a86f90de61d8c37f455f800214ee2c78210898f077c34f43cb8df20e2637d82a788662a2205ec7db16561f42000c0bd00020876669813981be039c34a410181ea2a2205ecccf00032f0400040bb83de163413a400182721bb409c80010ec901262b583a704be09740df81b90c11000600081390ed21dc4393875b0ec212b408d80490ebe0f843b3843313222a2418386590cc2185c4f3816102ce25e4582404982721da400087710e161c9c56a876f0eb61d8418984f50ec60f9405d876a800304e437681390eca04e43b487710e161c9c3ad8761095a0004024831307c21d9c219899115120c1c32c8661160a19342cc885f18b6059c153404982721c9c38580010ed21d7c05e80490712119c200840b119e1dba05ec1390ed21c2c3af84f50e4e1dc43ad87610ec61dac1f2843708c6102c05d876e809304e43b4870b0ebe13d439387710eb61d843b1876b07ca000402486050c920a9c05d876f0b26102c4d589350b86119c28389ee81771634087821d090a15d41d583cb0f7600e416c80e30abd01262c687690ebe000408d80490ede102c47640498ed21d7c27a875b0ec21d8c3b5848507ca0f0459285750c7a0e743098101017608dc02440bb84b6095c05e8c48809313d426340018ed21dc4256811b00920c4c1f0876708660e7c4c88a89060e058432c86610c76185c05b80ff147e20fc00080bb12c60bba024c769095a0f943af83c109ea14ec03e809d0092246c54b865f040114ee3b4875f09ea1dc43ad87610ec61dac1f2853b086e058c49a85af0edd14ee27a875b0ec20f0425681870c3a186c30f86210cb618dc3028309164a1dbc2c989ab18b610bc22e8321063a010c16f87850cda14ec28485c30ada08a411683a3189207f2592c59d053d131e5748b2c827304e43e587e5098e1bf439b871b15a61ed4256811b16860f943ea8313164a0aec15b823b054a280c4c7861313ce250a592cad30d761ed408d8b25169b18645a5c0950f8d2d0e38d87b502360f041f087a311fe13d45698b250c3208ec024809f152e0804190865f83da0c2432f862e964b0a945f144c78e6e0a6c37e87e3098e129a4b8cc850571131e0068007002104e6256811b02720c4c1f089710e521cbc39f87070e6a1ccc219839f13222a2418386590cc2196c30b850b160a05f40c284c715a6263a582c4630416100c332450b8b322c3c42f850b054a2d0c2b6497182720f8418984ad023625c44c287050df219764fb865d0df5261636b86f90e0a1b9c37786f50df610cc4c88a89060e1964330865b0c2e131c231820b0802100c3328a370b321bfc3bd8b0f09d611e4283849692e304e41f08313095a046c4b88985159e1e5c3e287230fe21f4c20588a31272251c43985ab0b2a165c57bc0cf06ae339c12e4acf93ee2b3c3e487ad0efe1c5c3e8843315a624f46448c0f0abb101420685070ab92b3e56a865d0fb526162c684ad02361ad4149829b0f261f043ed846f086626440a48a89060e1bc407a86610cb601cc10e861702ba131c5be4971827226144b88acb828e0d44434465d8866264454483070cba279a4fbc2a51649279e05b80ff0176097a4c8c4331691263e1b889e6930b1b0c25349798b32217a4b8c3e10b1a044c2198a8901ea253613d8039094d044e0a581131379252e3e3800d000e1a6a263c39f02fa0abc05b885f142a28fc2cc88e8827304e426389278dd21b5c38289238df22b5438144c78272131c37448db8be2280c11a82b8898f131c37c48d98802233e2f085b2898f1bcc37386ef0dea13d43b185af0dfd04e609c8733098e04e43e9858d05260f943e8810f127a087420088b786a205240ae80730d45131e09c84c7028e04d4434c837162624ca09cc1390e7e1e5c3e287230f5613d43b187eb0b5e1ad43f888a30816251c2cb82df10d1225e06b8264827304e409a80dd01c61634165cc0b14a104e6263813702720b2c0a4889715aa1cf43c987c10d821bc43e38013012a01a40ae83f908460d841ae8033016606dc1198af704b9225e0a48897114f1c1c14d8720912f225c396869d0e7a13d4003840b0f8e01a449983f913b20d8401981b703ba17fc39c489785361ea436086f109ea1f1c039893308020fe42118361006606dc0ee85ff0fd121ee210807502b90b2e263813702920b2a3ddc54313150b2e2af858d0d3a294434286890596193c4a685af0d1e1d8e0e082e3093217fc4f2847908f627da2ffc2e31322236a2d7c5e11071157e00387c700d224ac0ae455b82fa118a263c3e5021e163413b44bf8b1a302c3e344a78b1a1f1c25380dd1679129e499841908420524239c00b14a111be06e80e30de10e6606e80e30d350d4606e80e30d450b2617c8032843b04dc13b4067875604443b1400f80ce2f142bd8755001e1b840878577119e019c2bd8bc50eaa003c370810f0aee08460f9827a80cf003c2bb897900ce084425389710d961c2422383df112e0d4414785d903520874239835d05920e621a8c4a712f225c400786cb04221aa41a889270baa1fe4375841f08dd0d46253897912e2003c36580670e120844354848509f233d43fc835112461d5a1a8c5d50b5e0d4423744a78aee129c0f788a7097e043c1438278897f15dc4bc8211114e111c25f85d90b9d12fe00784bf0dbe22dc371885b1295)) (q (ReplayFast.packedGroup 6 0x157e30881e70bd108ee152823b055a157c50140b9850202e45e281130df5252e0cc894a983310bc5314ba5895a0842486c47709a212d205cc4ad0269000600080b90fa50c960d784b4817300043f280b9043e1f741cf83e50e0a0c9406483b9121a100446787f09533091c049432580ca2e94083868b021601943618287064a2fe40494325864a073c54c4ba58d860a1c5d2462181c6037434c432788661882099c269025f074c0084001800202e460c810f020e04bc09983e5064e1bf2619c769050e046c008878703ea004c61982a30b7e16f461b87df08ee15b4259824f04a2304a61bc2f715ae306a619c7b5056e0ad4119809d181218643ef847717850c9e35d82870f8e01b4123801101660c9c5fc4c19843e306460ec6fd17bf038c5ef4c198d760a1c1f2806502761bf45b3c1590f4109ce2df8b6704e5305e02c8010982717a431581ea97bf03740084bad84e22c3e0e9869a8003000405c8957850e1576405821c800302e4000855d0866087c3b3455d8002157407a810f0eca2a243b3455d8002157437649238786159c4ab84b48abb000405c82870aba0f9403286ab161e1a7c06e8922961f0164071892382b204ec3d0c18d0125157610f80b8874f14e458740db81b61cec3968bad0e69036e4f780db0f7a1fb43df8593127a303c442810193ee316c2ae40db93de04041e283c90ad6158c1d38371060617043d4853905362e4412e825f0c1a036a080c7b10fb61e842c9829b127a303c29e89f7081a101429c882f030a305a000c1010002248c07a810f0f921f3c2198bd399da0f12595c6fb13420f22491c10101721be41438147106e0d440acc05f033204ea080c15916560f845dc8bc5086604044914bc58e6a325c3ed4bb98dd2325c3814923817201941438923001a03745d249238172248c032828716fa2e96235813a9247001c49186c096fb11bc0718923992e1a721c4c6e90dae248a0acc15901ea2cac1f083891656056401b810b00020f8407a85bb16fa10cc08945bb854e1f62106cb7d08660dcc0328313050e024c04a853309ae083450182750cb6078c18284b6841b14cc2198287135e284c2dd823303c608340e7869a96fb024c04a89ef15121ec42998a1d1482171c2cc859b16ed056605c8b2b00ca0f8414380010236056437d870108660e7c44782a516ea05dc0c282af02761ba437a80c91406097c309825101fe0f125bacb4f0df5056605c8b2b00ca0a1c0a3881b033204ec0ac88ce96d7024c00680070d362d3e21988d908c52d0e46c83b88b7715842dd84b2965702e410f83e4964b333c3824af7999e1bb2576ccd301be039c0084ae3999e1b9a493ccd301be039c35140b9817222c6667821c912f1084598462195aa102c576460b8fda1efc56a43db83e609d2096c0f510f902e6000812d01721c9c3b887690ede164c3b0811b0c161d9c21983db08161d92305c6ed0b261d8408d83e10eca0c3c20580f107b610ac534869f028e001c07184539266024a1edcc5b08c61184515809f130d02e6096800101721cdc3f186fd0fca1c6c3f0811b026a1f2c3ea87b50b2614f414d85a7127a0d6435d8787073e101c1ed843b08a616fc5a5853d08a6137c501882f0c3211f415d856d09661e140fb889688a70ad415b823b0c310f6e14d893d080e164c49a85c110fa0a9431040b9825a249c09680010236114c39f873d01721cd445887330816186a05cc73b0e7a164c29e872f0e52046c2c7810f07c21ccc187872d15aa102c60c8aed085610bc21b83db14d218041ce869d0c1624341db801301b20b7c05c8ae3105d2bb649a8a87855e118a229c12d08a61c8c453872115aa1c5a504cb910abf184c4f34453825a0004229855f0fa6000409684530abe258e08d89629123224449e49ef859e0b443c184330785258e3e787d10f921eb43bf82930b2624f4219804913ee2c3c2068405078a188629c86650c22279a2afc55f0f2e1f1435a87f10fba228c20589390aca16542cb88e715ee16aa2afc11b192e1fb43ed86c1111e186c200846f06d9114e0008135821e14ea096c12d0dda04b438580010eda137c08d81350ece1d941e5c7690ee210cc54488d9030f23cc231846115da02dc04f86130c3a061a09ac7690e161d6c3b0872707c21d943af87630ed60f840878147146e106422988cf08420c3c2c783db07521caa096c135006e041c09683cb0dfa1f1c499892b00210f2e2af8705026a043c2af80f50795157e09a812f025a041c2af8c4112561a2a2afc135021e03d42af871908662a2438b461f95121cca2afc135025a043c01b80f50002046c3e3893308021064210855f0226186c3ba455f8c3e10cc5448620826b000409a86fd0fca1cdc38d87e109be051c29d831107ca19242f08c85107214cc3ef85010aaa07045048842826f025c30c4135826e1c1409b86c30f8e1e340cc806d029604d40ae8421186104de09b855f0002046c4b149a18e0225e618186f292c70f9418986f912371bec42f873b130a197242fc88f11b2186a31bcb3f0c0a28fc30a80b6826f18dc09b878c8f7700340038688826f04d409b81490d1201cc0ae865f88422682324c035150d18de00081490296323c2878527001613c411e85510a661a62310c88f0f9d187e3ec84df0fb208f42998a128c372ad4152843311e62a2423180b7030a) (ReplayFast.packedGroup 6 0x83401d82870002046c05e803500be019406d80f5012604140c682cb027d02f6053820d129610cc18a80f50c3e10cc08089ef151202f43d682930a71036e4a5843301b616ec1d383af0e590c56053803b050e000418a43c9983e05121d7c7a9192e1e7a18ac60902820b2e5be8350841b087c01d40a780760a1c053812d817600ec000876d043e1d9c37684330eca04b41438433074e1d7c03281430332063440d411383de163427c8be71099029e01d8bc1014e1be4106858f014e00ec143811300ca1bec219800116ea2d6454440b78de6268426e80b682270c5437d40a7841a0f242c7803b014e0194143800102261f3c2dd80f50d7e0b2a089c113014f163c01d828700020ebc3e787d90f4e0b8c2dd883f01ea051c06480a7006a05021e4c20d0b1e0c4401d82870002142c03286090c36044e2c783c90225186e3f384fd065e0bdc34c43c9886600ec03283c901ea2f4a285c20d0b1e0ebc3e787d90a161e9a1d7c03b075e017c01a87c6875f163c0898433075e03d41e4c03b050e00040a1819902ee163c0a38b6a875f2a241e483030f3d0b2e0a38c1f0285083601d82870596083437d84330df222f4544420d80760a1c165810f000209e40f1820d01460c044868700859700ec1d782871816000414380650c12051c04989cf01c60b2a1d7c03b050e000418780a3075e00ec143800118160a1c0a3809300be06643048b3d0289083601d828718160004106861b043e0c4437f865d80ca0a1c27e832f05ee210431bc10704ed186e01d828700020c3c05183af8df60a1c21988bd1655083601d8287181600041d780650c12182c3f3821f028e024c0cc81430f9a03d4106460b850e019430484fd108232f40718311186d182608380dd02810ebe01d828700020c3c05185af0fae1f9c3d28433074f137418180b6862b1be44d08990816f339449140a3821e234201dc03b15da00ec3b4873701461f8c37e8bdf1021028e01d86fd17be186a024c167078900ee024876500921bb402486ab016e1db4000803b0ece10cc54480f50f8e336c48c8199151203d409e806101461d7c0ae8401062900ee0a3858d021e00ec3fe80e301ba0b5a07bc3ff075d012607b83a7009103de02480f7094f039409c40f7809203dc43f835101ba2df2080c60b0f9d03de07b80490192129c37c81010df5129e1a88399019204061cf8b4281ef02dc07b8701000218da07bc10f0b1e012400080e301ba051c16b87fc8093334c024870d0e261c1c2538719086603dc39088a70b26322449e8101181d03de02484a70e3210cc3868713016e000408d87170dce26441cf887d01ea051c2858711060e192432c8661027a185c0bb80f68a1710cc46c8315873e0c5447344a78092000401d86e681ef142c582404999a602dc08d84a7078210cc4f780490dd21bd407b8bb90dae21a438140f78dd20f0437c860901ee0c4c32e40f78dd2182418989848093129c05b800101ee012439e83270e65012608d83c113de10cc44880f515120f14149804891230f044f7811b112e27dc5698acf14121eb444887d0941310cc08d8991192e21f41b886c113ce18544a6cb4b0c09225e0a4889690d3164c6448c0f13ee01242838a09078903de05b83c101ee051c219894d01ea2a24434494d8b1a2532524c03904f503de00087cf0b7603d407b87c719b6258e0a48698894f02dc00084a70e021bec31b887f97721be231bc609021e21fc4bf46098de613d42d78608894f02dc00084a70e761cd42c6810f00ce1a740038cea894f02dc00084a70c6e252e5e287c88c6f00042c7810f00ce225c31b8c97127a100449986a3106e01cc0c6815c912f0a6c31bc6c119d61bc2253c03b0fb218dc01b84a68c6f18dc0a4869a8c6f002400387c70c6e332201dc1470b1e043c03387fd0076024c0cc813d00a60b5a05bc0b70ed2307444b8cd30e6d225e37e88110c361f8a408c6bb053624f4200836c8c371aec3e389330173106444b40b7816e14ec05b8001017232f43b384330eca32f43b386ab151203d43768147014d02de30d8811116202e465e861b016e246e0c386e8816f0e9c08d80b707321bea30dc0b90002186c1358733197a1cd4219887d01ea1ba40a0813f006a0634053461b800202e448d86f9028e20dc0cc861b0289246e00080b91235029e0a0813f014e024a48dccbd12361b9c38c814708662644544830301ea1c443248140923732f408d80b70df6252c09f8145006e041c31bc7c700a61a6a05cc0b90eca02e41408733017218dc38b45398b2610cc49e840d080a14f460789f70a7220bc0c282bb10bf02842324637817218dc408c3510df118de05c8637006e043c37c8811095a258a408c14b0eea20443e346378c6e02e437c465f82ee04f231bc0b9028e000441b8199027a186e0a480530d4514ee37683cb81c624621d3c6e70477038c06e8688830f038c06e869c817302e40c380f5021e0a9c3b34187817212b408d853b0ece10cc54483cb030e102c3b740b981720a0408d823b078212b45dc89910606246a11dc0b90502046c193823b10be1cf211dc327023602dc390865f119d02de4c8837108662a241e089ef073e223c15282a30c3608ec2048403016e2ecc31b83a7105d02de201840909be0c0c1b88433040608040e081bf095e17042cc89f311d2185c32a80b71491))) (q (q (ReplayFast.packedGroup 6 0x232417585e90bf21844028807b145e2eca0b7c16f1626233a0b7c55b079205bc0c189150c0e035444c896908ce005c47983bf11162964081831b037a184431d82ee82df00040b788ce903b05240ae80730da105be210841906f9045e00082d1022e1b1437c86f50306245402288d902dd20462e1850711d105be0c1855b18e6204208bc001022e23640b748119132312446d416f8ab605ba405cc730f43312444c416f8f4205bc3658cd90e99045e46c811685a30b44166877f11921b3a096c3550259045e11a8ab504da045a11ac59b085e2a1c2e241178002156c3d0816f038213ac08b880b0932126c2b38353076e08d2405c2e9069e08d636c818308cd045e27581c10ab6051c000825503ea0a643d282350b1e052408b878c846b302c3e38095046a166428385c30ffb0ab456f4235905e08d41518ae914251e9627581c1134e126c24b801d15b22f6406786d882df1b7c0b787cc8f430c540a486d10d4605be44c860712d206fc0dc888a800305bc00087588cbf039c0ef82708cbb019431bc2f50065187e2998b528c370a3441d8c350021185627488808ab710dc2ad460d8572119c1158b508c17061415c80a108cd182606b8b1c8b770a344234571819e2bba2afc37506e6171a29cc1cf0d6d142e392828d04d630d406f86b6898f1bac13489d5043b074c35b416f82de0872229c2f7095504ce29981328877077434f43d396e22cfc2e143c9819e276a1d7c05b00650e2608683d2862b24ac51b420d8d52051c466845282df05bc10641c3876a2b6424c40b7838602da0c6ca6b009d028e02d80a282df0004375814902de03940c6826e82df00040b78724859713dc242885684e705f4668426d95661dfa10ec0010ea108360008740831b076435b416f8e9a325c3ab88cd119d05062b88306827b164c55d8b70826b0d3c1db412d86b2126a082c09f0c3104060db849881b7027442f40d9876e23a400d83a30c1a036205ec1d904dd02de1758498814f01cc0ae803307f2328201ac4c704dd000601a80010fa5019e2fc804e8003019c01a87e5000216340f788ad014e00f403287ab041e2c9c3f584e905c62422000c0350fca1c1403382870d8600043f7821f0fba0e7c053803d00ca1eac26e83030786250c19080f508b20ee40648b67027d029e01a800100ce1c141438609014e038c34540a7850e05140cc810080cf00d40338b250e7d019e01a87e50e46000438280b700ce029c382810100a630fa053c7dd014e1c1436180bd09d6070408280db187d0416189839f095a1f143cb80f515120f1c2168307144a196206dc0e3027a33243d040bd873e1fac05e84f711ce0ee416e80c9065e0ccc180837f1286119c07a865e814f1f7438287c50f2e1eac27a87630fd602f447988e701920b7401d868b020e331c09e40678b1a1f940878067014e0c2c3fe818d0d16016c071813c814f1c8c3e287970f5613d43b180a70d161b0c02987c6814f1fac087858d017a1a2c071803b027a0b740bb80a7076d02de01a87e50e0a1c8c361800102361fbc082858f0fba036c05b87ab00c21f1a082c0350e461f943f780010236041465e87dd01b602dc3d5805b0422041c3454105806a1f94000813501b604c410841018d861f1a06dc11b0e461fbc3ee80b70f560e7c188870501b61fac0e0884305ba140419740db8912028c345810701ba04f40bb80bd08ce0edc1bf8b18817b10042058c3a816f0e7c3e284df0f2e0c0c3b189370786250c21a80b705be0b9405e8251019e097c1dc86b5080228e205ec90f01fe157c25a40b791ce116418e40a385ee00ee0ee8c7a806b00ec14380bb007602f401a8287014620ec2c7806500b200f4080812d050e036c05b869881b72c3c06d826c8203163c032828703aa09b40728c170df605bc38040a380760a1c31b800100760a1c05e8065061e028c01e803502020414096c7e10f961e8c3ea87df09a20c0c4d8410580ca0164082869908660a1c1d38684820b016434d40bd80762f0405e40db81ca1bea05ec00100760a1c01a80db020a163c61a8011050e30d405e828701b61a8c2198287151203d40a080e504390416096800100760a1c01a8c0b043e0c4432e81050fbe1f842998add17d5041605e810508660a1c3fa853304ea078c099c4b30ac22872096c00100760a1c01a80db025a04cc2c780bd020a05be14380b78866202c05b412d800200ec143830f014600d40808c2f017a2fdc082cccf0e010406143881c81b7037c0838140817b1bec14380e50c122eb201ac03b000200d405e81010dfa2f7c06d410183de0a1c02c8101020e0042080c58d04f1036e35d828702de0f2205ec0350e6e02f43f187cb0b261f843b4853d05361aec3da803b050e000437e821f0faa0c441cf80db087604043d181050c161f7a080c43b023613741818101128600f407a89e7064209cc30a82b7013e181205ec035017a1bf2080c3a70606137408080f5078e2cdc2b585bf04be2c8c15b410184e6224c0a140bd800200ec10f80350faa1f841438101017904162688bdf00ca0a1c3048c3282031aec3e38bdf139d02f6000803b006a1f2c1cf87a309ba0c0c1e380f5017a00f418f82e30b5e1f7a05ec2870179036e14383a710fa1e8c07a8065017b2f7c0a0403580760a1c01a812c814f21d4231403580762f040538389014e) (ReplayFast.packedGroup 6 0x60c0fa8129190e0ae2094c5b90556000c06c811700021b240c181f505321cbc00a82a3054a1e3407a8ba9064e04a209ac6551561045e2dc82ab0006036417e823507a6060c15b855f11b2045c09a8466846b0aac2dc8001002a06dc11a42fd855616e400a80d913a20bf41e6855b121a09fc3a4887e921b16e4155871310fd22b60a58a208ab71d5c13f8720879b16e400a80d905560bf40db800304de03240c18a4b03060a9415189e102560c9e30081fb14e10bf60db82ab000208d61e6826e81b30aac2dc80010006036436481830816164c49e89670ab608d423381170e520a8c48c402b80560bf206cc40b0b2603640c1811701b222b400a81b7064e2386137860504fe1bac57f8b02864f09bc06482a50546102c2c9832713c223846398a2718a5036620580150b720aac00180010d9e1b5449e89670d8a08d452e88ef0dbe124c28a851d01b20efa456c9d1002b16e41558014912709a413589d5005a1bc243ac0d314a50f563628a5d04d5055e1d5811107a90056000800305be22b40ab887511262344205859303ea289c00a48d18eae073413f870304e2233e07080e90de1224e36581cd04fe1b1452e827090eb21d40c183d30b26102c08bc5c5085e2acc08b43d383061e4c3e088930812100c1e941578002000c16f88ad119e23440c182a3054a2434390870d0e26164c20589ab0c0a23bc38e832718e63064233894b0a3a145404d88e902ae04a2486c9231219252e2058593183224b441789378a2a1692496c51d0b49248e205859303060a8c15289ab1566306423389198a26274a486c18305460a943e086c10e0623fc150894d0c7d2346371859313561b1452e88ef0a2e1b7a467c00105be21d40c188bd0e421c3438985931356171428d842f07a522f60c189cc90eb1b3c371859308162b544d582350b86182c2ad8874915b1b2439e87290e5e060c2c9840b15aa08d457d894b115a07d400a81178ab6045a456c6c903061c1c14c89cd0e4a163c27887fc90bf108442f489784fe2afc13546838d06242a16fc2df0c1f1bf405c88ce8c0b1b9c07080e90d110b7e46c82df112e1674001818308c610cc2338c73054a181404d80a102520aec30781028c0b060c52582a3054a181431f82a1030623fc00a489785be000c2f08bfb0b3a224e0c184670ab6182c15c855f056e04d42e1822b167104d65598563026a22462cc859b0542190c336488189da17fa43fc8d9002b0a940c18b4708c6119c63988ed08660e345018613020604a4092801510310f4e15c824107a51e363c68724879b297436242df800217842d98c7907f20df2001c00300021b343b48765079a220416f876f01aa06dc20585930eb61d844d5850f0a26146c28b8c6f0ed631b41df8afd10fe23a416e801f105e1954255822905de133449642df8ede102c16f488180021da43668c930edd21fe21b8163173d21d628d8b7090d708b425943cd80060f32434c5270e55217e29085b4879b1bb41e688ce877b18f414f42df81aa28543ad8761077223cc1ce85630ece17142e189af085610dc29b852f0eda274c2338181077a0b7c3af812701ea21aa42bc2eb0f0921360a58774908324e412f840714f90b7e00b80d507720efc2b183a10b8614dc5b887a505be2062408c2e9077d203e204838508cd0f4e5a382b907a610dc50c460d812205be21080db8a4e16d204cc5b50a4e02460a5837c80830c540a486d08007000406d80030db21f2c3bf87ad05261f440c182bb0df208cc4fb880d1912026428781b71012051c41b400381b6000400180410dba1ed43c387e301aa097c2c9896f0ad6093c1288407081e09944648c89003e124c3c2893111d2188c28381c90b862b1c5014041808230b406a879302de10244814041992e1b8a001c0db0002216c14d86d70fc6060c06a812b05361e4c3e08041002e095c50a88e10d82024415282a30c1a10243d2884d16960a8c1528a03167e184c31381c9000606cc40781028f4b005c06a81c1008a012c0dc8a2c8c1b005c06a8969077e119c445831b013606e440c409185361d5c06a8a15030604ac3c982551906220c0fd88a70122102442687e90f821e4c2a18b4716821fb418bc58d03de130a048c0d5142a060c4b4855b0ac6045a020c0d5142a060c09588e1113209842048565062e21043d2804500821e14501881080a315ac1278251012217a42fc80508b5f094467d41178c1a170a06dc0db0f96236400086dd01aa31cc44c896911e60efc2b183a1003e1bf435d87870f6a000436e87c7012a16bc3ef81bd0bda1a0450185c5146610f206dc8d9022d02660c1825d04ca2e2c127825101a2280c2f4809901b61844517812882df060c48a8999115e181c15d81fb10820c5a08bc001022e05bc37c896d1205045e00082d1022e215c36286f90306306442f8401081228dc42686fe90bf1be430380f501aa060c48a86f50ab622644b4846708c623cc1df8017073a158c04d831b08561bec379881910d614f4380485791b205ba18bc56b049e094446480190bd224c4308865105de0c6c18b846513222812426c1831496035430389151082182413081bd10ae0a9444588c9109a123c5d985bd0ad9215e06a8261037a18240c18a4b0c0e2454441884d0ac62fc4445484d81222324028848f0bf215b42cc8664908315ac12782510122)) (q (ReplayFast.packedGroup 6 0x36422b84f1110a289c289851b057624f409b8407020a18642aa80950a6626c431586650d5a1f1c37741cb899e072c39087930f8208f4278862510fe0ad445a85370aa2170c2aa8353112122d639087c110fe08f415c82b514de04a243fc73d0fda1f043ab858d10fe0a94151823d09e20abc54e8045167121fe11e80d90576210e0bb8703119e209e56087fd883a232a349ca7b0aae07b44af82008c4b072c39e86e30e06333c3ab43cd890a13c411e82b90f82036422b85c3145614dc08281370aae080c28781b709522aac16e83cc87ab0f5428c889087ab15842ab8495069e22421e6c3230f51072e0e581b50e0d072e1e68593099e16e415585df01b2115c11e83d509e2289c0e589cd0b86171415a8177085622d42d18ab30a6e05fc0bc823d025204f45188123152e2e5a0e5c4f1091208f415182a50d260abc43a87fd0402080c54b81cb0c4a07b23fec593157608f4022804b10fe236c2ab85550caa168c5588ab3076e0e8409e4693854a0a8c2c98abb11fe24f45b98ac702ee10042038aa911720324477894c87ab164c2dc82ab0bbe289c55d87fd07aa1a4c39c47fd8b262aec11e84f1144e03644e685c30b8a0ad40bb817902fe14bc29b842b116a145c2d185470f162a9c4e78993074228c432a89c7076e048c1908ab08d27164c55d897107ab13c411e8842879b0f3438386c715c61c221e6c0d9079a0f5436483d98dd206740c3814b104e25321eac3d513b50f3611e8593099e16e415585df01b213c45138abb079a1ff439c86c90dd2145c508819d0d260f6445a47fd8b262aec11e84f1144e16e415585df01b21ff42e282b9085605dc45a851712e122d64b38557080227c23fec23d0ffa210e50886928ffb1f9c36f87530b1a0a0413481b70ff91a4e151823d0a2e259c4b68a7b0aae101c336863103da080404d8922879b164c2d3893d0a2e1d4c20087390fce1b7c37f828101ca0f32267c0d908ae133c2448843116a1c843c987c10e7a136c11e85330aaa15441a9853d0b32166c349468d8d1a147a29ec53309b608f42a8855506a626bc50e853d054a21fc46c8a97036e24b41578917922e09ba496cac719c619da45ac8b50e0e076c4c248b58a66164c24480d908ae136c11e8a27135e0a8c15282fd157615542a8887f11b2144c54b88b5055e168c43a8c73154122d65638b951279210e26788430dc61cf445a87569087133c2dc82ab0bbe210c4ed87249087210c38386c7116b0a044fd48438a66164c06c84db047a28742aa842b06fe0f5436486e9033a052c2388827883a27621eac3d5050215763628a5d11dd133e413855d095a133c06c84570e421e4c3e087e9047a14cc63a8955142215542a881e903ce0d4c421859b11d2199454685ed02522a3c46c484386a626bc50e82a511b2124c54683a107de0eda414c40f1259157625684cf108615744b887388abb164c25685b90a2e20a42ae8ca49053145c41448438b262ffc38e85a717c624f447f85130a360a8c152840702fe2a9a413c8430eae12b426787530b2614cc5ff8827055a170a413c517104d210e25684cf0a02036452c87210fd21b8c39e823d0a660a044aa855503c60dfc42187db0b1e22d2421c8fb06020e7c47e87a907c60ca416e884318c60eea52cca59095a133c2c985330aba29ac5388b990e7129c614083d494d72e6436f455d855a26ba1eac55d07a929662c98a5914d6169c28b8ccf0dfd29ae44e86de94b3227439c4a538a4a276251cc4a3138a14940054a2f81c61a3a094c179025128b63c28b87139e0b9a50cc46f033a051402c8b1a9427106c29385b69413149c4fe4a058b6631e420a89d893ef014c05941b58dce26140a481b493b71bac30781d902921ada3c6c78d0e0127460b28618939f05e454f49b1952e2a52467c8cf0e0526462a482b4930b181413749718dfe2ff413781d902921a3a4b6c2cd05a612524afc12314b221fa4a6c15d00e6252e0a4869c924708f45088b769233012c100490d803e1e1247bcac7133229cc45748d989b608f461c820303d221fe022804b11ed1e3657a826f03b2258a307c6eb15fe2c0c137451596e6210226cc00b097f10740ae448b907606d21e9c38313250f3649984be8717164c2e1432787c61fe409f81450216192217ec2cf05a612c216fc39f1761030e2ba826904d6030c01682d884a70c0c29984d9162215542a884b106a60e2c23e882e836b07340ec868881b300542dc82ab00061cdc06c871b039a045a094c17f0c01036615585b9002a036430787e281b30aac2dc801501b2000c39b86fd03ea2afc0da84010252259a0e1c29704d506d60a4801100e605740bb8970825323bc28b87de81b30aac2dc801500061cdc06c81b7022f2afc13740d9802a16e415580030e6e036455f88ee81b30aac2dc8001002a0b7c3f186dd0b260a9415181f50f0e1ed44e187df01b2297c46f82e9022e101c41784790a2a125a08bc8f318e616a462982af0249036615585b90002005416f87e30dba1f7c0fa89c318ea1e1c3da80cd01b2103c20381c281b30aac2dc8001002a0b7c3f186dd03ea270c3ef895f019a164c3da80030b52259c1db82ad091607f4101856d008a06d41298a02802b045c2dc82ab000604a438380d90e7a00540db86e9046b1a9c0a587c717ea2762094c2ab0b72000400181170d92) (q (ReplayFast.packedGroup 6 0x19e0e08067059a0b4c24c4067847a0ae42af80d908ae07045bd89211106122c1308609019e221451585610b36126451282e300cd122e2b2856904a228ac05b888487ab22c40b0c6e9083e04160ce81871299010606c84570daa1b14363841f047a0ad415c8177020a010440e86df133603244908261110615942e18a2b0a6e1862082c6c50daa1b3c2ce85b50a1e15442ab85330a6e04143708a2b02ca05842c683d515121b7c36d885f090a2a941be43178502122a106c1cb062e0832312ccef0d6d083637581490d96083407186b6862f0c5c0e580d910821894143821f131202ec17f8149028e20b434242ff850e02ec4c4821f10821c0437d879511f626841f182fe8d0b067451b87c700be24cc03680b301c60e641cb86990d1e23f434246258d8a05240a581470da20df400381cf0a4e024c19bc24711850c5e0e583370c4a0364329831710821c5404a887f0f2a052451b87c71153001c347487f855a248404d891d0aad1c5606c8841055a296c501862d0e29210620f882788361fe620a89ca8e2b1c543ca814b146e05bc4e44795946e1bfa38ac2ad05462dec48e84d519d10c5e1568a5b0b3a16fc18b86a70dd2051c33e8095012519f615282a31671183650085b48b7f1834362433781b2072c32982a5054616fc2d783368ca713c427186e70e3a217c45643378b3a115c19b86258dce052c0b78a20866f08f452d82bb020a04dc2aa8557152e248410082030a6614bc0f681bf0c5617a432983370a3d185e128825e8b7f0a9415181cb01b2115c2df8317190e0aec39786e90d4e2d3218bcccf062d16fe22b86d50d8a1b1c20f823d09e216d428782bb020a155a2a2c4f104010c9e2a8855506a60e3a18bc28119a620ec4c480e706921e540a942ff80ca0a1c3fc8327178e03040a9809311520ff40f041cb81b2115c0e583170f261f0412982ff01aa15142b785bd91ee171451988da8a8b1b043e0879301b20a8c1528703079a0abc48a8ac1007a01e43e387c3048e0e5405943cd81aa19f200bc0d5024a049c157825f115e005c38a42ff862e1cf40e5831711a1094e18b81cb01b20aac3718253079a1cf417f86d70eae0a1c2a280bb0fd9151626b8a1907be0f8c3ed87a90606187a17fc7570f82094c27287ed0dc6036422b828703de0ad415b8241047205dc17f87db0c3205940b0887c85ff0f7c08788eb05fe1bc2272c0d908ae14cc2e382b5056e059412082390c310f360e583170dc60734146827101ce037c37842538dc61f043c981f501b20aac15182a50eae087c14387db01761fb426b89570e7a13941e686d7055a286412983e30f51139629985610b7a12cc4978bd2879b135c299839f054a0a8c06c845709ca035c06786250482280c3c285ed08fe15b218bc3cd05360f641e6829b0b260c5c08d80d504be25bc2b5840f144e22bc16883bb16e6007c4204317854a0a8c1e6829b03960c5c64488270a1e145c3aa875303a210f627c8964862f0a6c15182a5104e24f42038c8916e6164c55d80d908ae289c2df866d0cca0c5c30b86590cfe13bc2a289e7060e17044a1843c8b7f1b3c5e0878e862f164c14d8c890a2e0a8c1528827144e24f42038b73157619b45868b770c2e0aec04f89e70aaa14ac2df887d062e0a1c10f80bb0fb10c5e37083170dbd209e49e84070b262aec29984d705fa289c586887e8e2b093c51644e5873e097c1328569049e094425981eb147a0eea1e6c59303960f344138a27126a170c55d852b0a5e14dc2b78891019a034c4aa87291902264c39a84e503de1c92272c58b0e5207d426484c317761cb439c82e30a2e139424a847b0e2925560e581cd104e0f342c989351576170c29785370ade289c4018891946628c4554456f82fe15ba413c1cb104e135c27184ef11221c9439d87390e5a07bc2c68c27116609ec1808735124703d44a14891996e1fcc0ea860e904f072c1e685930b720aac2ef80d9104e1ca4374872511220ab4157814b13b2107435389230e7607bc2c6827b01ea0494064892d8f862532491c41d0a6628742aa842b06fe1f0c23848918b262aec51382a5127a2dcc4488407057605fc5bb4827996e142e0e6860e899f27f403984be87b3164c2e189910b4d0f360e580d9079a07d4267828707b2122e2458268899f32dc36443cd8a161b2a0e5c0d908ae072c26787210f261f0411e882705720f3406a817902fe236c47bc5990b361a0a46dc5c30b8a14dc33b43cd8e421f043c984f10e0603644138be30dc611bc11e82b902ee115c1e685990b361a0c06b80cf04b607f4101803d11061d5c442816502c221f43ed83df12f5221609b818903ca17b430e46838ac61a0a1e6c0d9104e08f415c87c108ae26bc2e18a2b0fda14dc09b8921079a1fa2413c7c10f260a8c152882701aa1e9647b8a5f055e280c43a89150f0a1e9413048278e061b8c0ce846f104d133e0e584cf17ca1c34389829b0b2624f455d8407056a0adc5158b0c899f0a6c267870d0e26221445ac0d50a2b097c4b7856b081e145458f88ae910b133c389870d054a0a6c44288918b26169c4e084071279221626786c705360aec49e81770dce10040a58a2100f208ec0ae487f81b2115c29984d70c4b0aec0828554899f0a94151829b0b26133c06a8885144e144c28d896f158e101c55444cf847a0a94151829b0b26) (ReplayFast.packedGroup 6 0x1d4458184cf0d6d14f60bb8183002e05fc08a89ff0dde1bac37d8447136615045838b7306821c3c33286e70ce213c45c0804b064d04562ce814b0292051c08a899d0f8e01b429e8abf002205740ec8977014e02a4404453d829605240a38115133a1f1c0368589097e16f42a885170cfa23bc29e815c8cfb03a452844bf8d3626f407484be8b7b111c4d985410e1e13c44a786050b7904563a8811516061ff233bc4f5123119be3c1882e8ca71f94382814b029230c43458553883a01e44eb431980fa08c42a9855106320e3a173c2e704520aea173c2e714ea0b9c15d8a3b0c4b2c1c1a08b0c85cf0b9c0b580d3019a0aec5cf8653019218942d5823d11de1df2312c0c9080223fc37386250e3606842de46538192194c337840f05d2251a337c0c90ca62c1c3378517076a16aa337c81d0a2e138c24a465391de32dc3a942e785ce005c4504341881e0d02312c6e70d4a1f1a307c90d115d18364a686e88beb289c2c987c08b7b1b9c0a5815d00f228822c8c81d093115be2c98a268abf001c03580770126053c4e5436584a6207424c8b9d092900ae1b2802a8abb0aac2ae8c1087b315e41ec453d883a2722272c73b06161cd21d2c0e704d5094e2038ac881b31adc0ec860e8123036422b8091002e1b6454186f9028e20dc1a88932820b013c101409181b20aac08284010a7a1f442c980910e660a4c2d440918a7a1d3453880d9020a1b1420e809081b315e42dc82ab0002036436c41058af213941558253074a157c082829b0dae0674560846f1195157e29e8bff0fa1094e2bc82530db1139612987cc820b041437443a589ca0e9429ec57904a5139636586eb033a03940a484e4874b249c36c4377839a0a5a17fca0d024d0a9623a8c8a81370a6c04d41f188fa12c204dcc511892032c5b7406995d623ba018c3ef074a0f0a013c03105a9005e09a8067008215e406c801705fe032406a86a70dd2107c49640178af2010406c806702360a94151806901aa0b4400b81f1055a0abc092891501ea026c37581490d6e01cc20f86a90296051c4fe87c30126149c0ae8247004d026e22b859d108208d451b87f514b620ec04d87010d7e05245e542358b1a07bc13d409b8a6628742aa809b0ced07c6020857902360b444cc853d0799005e020806901aa046c16882a3054a04d403382ab0532005c3a487a50e11005e06a811b05a2194c11081f104ee03d400b81250562296a034c067026a1ba4392814900d2058611a81cf0d3901a609a80670af20364374841f0e4a052c306873909c605240a3872f0d4e0a8c020811b05560a6464387070442078c0f981f104022fbc3e1881b0d3a09dc0b0803d00d20314396815d07ba0c2c1cb83768a7b159451344e582ba01cc35b42d3859a0b4c3c584e309310c5e18b826a85ff28ec02085790ade157c06c845700ce16742de413585fe04d40da870f13b5122e1ee897e85ff019c2bc80d9026a0bfa18bc27f13b50bfe2dc81b505fe276c106c27f041a163c134826b131204440168a5085ff03dc65b86eb0b22107c0a5857518d2121a106c27f10dd04d6020811b055607d409a8297039709a4135802d01821ada09ac57901b2115c2788135139a157c0e584ad041a143c03388410b6908360208179047a155c2a88537139e257c50f41df81ee15d20e5c0d900ce210411e84f100ce16d428785510a661e320b0c04b041904d60e5858d095a0a8c15280d908ae010411e816109e2296c106804b008a021c33783270a560bfc4b884850aea0e741d58135019209bc0db81df03fa0b5c0f1898a85ff08f452d8a030c5a019c15182a508ae010412a859d0cfa0aec420891d0d25083654e89b10c5a273a0b0c1cb0b1a12b415182a501b2115c020823d0236031413d81e3007213c40fe81b704de080452d80c90182012c0228a51010e03a433783270a5e058437d40f7818e03da0e5c1cb0f1904d652f83bb147e04d450141cb89e208f40208a5b05460a9406c845700ce167429982fd0aa2155429e835310fe2cfc0db880314bd05861cf8a5f147e22444c783c280cf15e40e540418af203640e580410dd61b2c0ce841f02921892020c0d9039608340338041050e058418b84e505fe090411c848b0bea2f04380448b8abe167422b853305fa1a0c24542ff81b2072c0338041041a139417f82b889cb138c24542ff850e115c27282ff0beb107c0a380bb0d7e024c310893289cb157c29989af0aaa154417e85c70b32166c1a9809f02ca17d218bc1cb041a058406c806700820a1c22b82b504720c5c17f841f028e02ec2af86bf110a024c43c88f912650c5e106855f09c9058606c81cb00ce01040fa831702c101060e586530081221615b82b5013a2742033c06703951a0e2998477135e187c2e385990b361a0c12d849713ea1464568487f86de23621a2c34510fd08d665b82349107035c64848238b12208a43fc08b185520ee2c988f68ec713b43b148279312226a099c57f0265187e2bf861e903b0b4c56c47bb80aa2b5a3d9c4fb0f651c56140883a85bf160c16f46858b1215d230cc4f912b10f5620c8a36830f03940c341578b1e055a04cc587194d019e36280d9083e0262020c1cb041a036402083d50916019c373841f04771eec3e3823b1265122e245841f146e170e2e187c71266037451745c3801a22a2245c8270f29)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95400b82ab0236097c4818569049e094445785c9147e007c30789310c8e19e432882a9046208b411482bb0306104c1f78a8901ea157c3f684b305be1244177412f8b121f04360800f04aa0aac08d82af16361f1c56080950cde049445080f5046208b413b855f132a0a643f682090e96122a081c0d90f8203ac06a801702061f8c0c18117857608a43378bc91229040e06c87db0b121e4c3e080eb01aa115c22385d304be14ac2b5824f04a2232451f88af0cde183c00f83cd0ce617a4498822906321844328849302060bbc09384ef06361552080c395048e1e02075c0eb0dd204bc075810107820aac08d8149018a1c942c4855f02c20842075c12f0202045c10e82af09021bbc52585bd0782005c15682ab0236031407b86eb0b1232dc34282110dce121427886ff01d60832240c6fd0baa16cc63c87f8878f14f432985890ea1047e1c684668203040408f86e88543155423282978a5626b208fc101023e04ba106c2af11420aa41c688890c9a119c28889f2823f052c0b789d88203087437d8677025e087408f8117055e292c0978017041a0ab406c82ab02361bbc37384f110ea0a5c150863d0c8603ac450816b151e29dc23185ed019210041da89f3090209bc080879481d71b9c118822d0aa207f428781b70b6a09bc06080eb1156283c1e3411f81b2047c37e4677843a1baa31cc4cd0fee13c43f9848510aa1c2210ec21d0b12194c09744c7829204540084297871a222448f8466843b0aac08d8149043a07d414b8b0304d50876384821d098d047e433811e8a2b1a1c220412f81b21c0c06c873d01b218e208bc017025e145408b872f0cee1cdc0c185bd057608a41f988a08cef145408b85d51409045e08b86770d0627fc47f8693996e1b9a341c5890baa0fde2d983f718f20d2a33bc11702431624329411d8242047417f41178c96175408b4653829605bc1a5464b8ca61baa1a5c34b0c95194e46685b28a2b04bc06c873d0c8a16243298a890e0614540c186768a2b10ac06c85890a2a1f8a33bc8ff0ab7156c449465381ea09dc13d855b03c608f447f84f11939191606c87568c73045458d453d8baa3182285c3a10771133e381841d0fc5122e5f587e8825f04bc06c873d0e6a219c39b818311fe1c1c15d82330dd2052434e8c5d0a4e070e0a589d8825f122c09781c30faa060c65b84ce8387122c00b81c3041a142c0bc817f03060ac44ff87b50e36051c45084f1046208b40fe8551036e143c13788ab0b69142e10688ff0369070e06c87e30306162415585e311fe1734390870f0a8104be24581178556046c285818313fe052408b812f157e070a285c2ab0236142c14b826b04d2030401688ff0d11087610e88e08917036408f85870c72111c24585d50a2b174c2a0870f0e42210c47f411f8fb6175463c811f0b65122e06c86390baa111c08d882b0b0e174c2a0848b0f520aac28a829716ca1c8228ac0d911a1047e20a89bc81b3005c08f80d90e7e005c06a859d05561ad43cb87c50a29047e322811f185a1e1c3da829b1169047e06c86450e6e14f42c4859d0556047a322c6530536035400b811b04be24e42b2824f04a2103c457866f05a217242d3801f092617a400289310c8a18a432882a905de08b41148677039112fe1b984be8abf08d42af467d82d60122337c16314e9194e06c86378d4e1ba43e3806d0292052c3e189d90d3a10741ca894d005e00841b5821b016516f60b3816b1511157e14c884e8aa72c1c3ff453d81b214f414d87248a7b036439287490e8622d226cc7b10cdd0dde389870d06ed133e47f8718897f0dc425ecb490f610dde1a08b0716e62c34562882e81b303641bb8a550f690dde37a86b3029605240a380930f8601b456d84d90c9d0bd62be8b4885cf0ff4419411581d202f206cc11508160b9c157801701b21b0c382814b0292051c3458c31012603a403981d911da0ddc3d540d985ce045422b82af0b3a0aac06c86eb0b120bd21e3c1d90abe089206cc11505ce0abc0a483c70b1203621e3c2ab078d047e2f1811f0b9d0f1e22b859d05eb2e7c21582f486ef015c31b436584d60ddc13742f58bc6173a08fc42b1745045600b81150d861f94382814b02921a2c61887c30aa5045617382af055a005c08d81150dde1bac37e899d0b12047c37d80c501ee213c4ca827f03e61b9c43a84bd1366221c338842b02ea272c05a80c11512024c1a688ef02ce025427886ff1142293c1b2411f8b12111c4d9852b0a821c3c37384f1153a1544025850f0a2e1bcc57986fe822b052c0a48147022a1aec3a880930b122afc0088b3100da23bc0ec827104fe1c6c4e18a9d007a012c01982f50f4504560a4814b002e046c267899d0b121f1c3e1806d022a0f041cf857d018a213c4ca827f0cfa078c0f988ef02ba12b4200841d129e2acc47388f318e627242758875153a07f4171811f037605041e34115933a1f0c0a584bf022a111c29589b2899f1aa43e184ce85cf005c17381770306194c00b82e702ee060c158817f02f2046c4508231045a14f41e080c501ee16f43758589109e265413f81f30dce12f44d9842b1512047409084f105fd12f625e86848ce316244d98887106516f60a58149099e26742c487c7109e01b413f867d11de057420085ab128e16f43ef89c3149a1c6a2dec41d129e27242758a4c899f) (ReplayFast.packedGroup 6 0x2db43b34315847e08dc41742ff8b2a24da156c6550ce50aa657586f88543005c36c42758b1209d213bc163026d07c629681f08473138c63e421181aa1d92106c517040d082629283e8840f313c2d342058b82171c1148b3e83c30b8c27488df019e035c08085fe82ff15f418184dd096905e60e082028253058c4cf40d982de27b202ac0c5109d00fe28b87cc807b23a42cb8b908033006401f88bd0032005c02a803d0556036439f86b5007e28d406a87970f8a29b461e81c1134a138c63a89cd047a09843c28673139e2ba4193403f802e00f402a82ab01b21cfc35a87230e0a1b0c3e382470e0a052c0a4868b007e3172091c1c51779047618a8c3e81b3015400b8705002e01540a481150d15015606c811d0b120154091812913fd048e08e85890ca6036202ac123002e036408e899d0b12006402a89cd02521ba437e86e70572181c11980f5109e265411a82050a8226cc33881750126221c1f480710ded04a62ea8a13088a173c1f482e680ab048c08e8589002e036400c82ab0236052c4e682a901ea250402a87068247036408e858907ee17540918183098e27fa091c0d9023a006409089cd0d25047637580d902de052c4fe40d9807a0aac06c86d70e06006437486eb196e1b9c08e89ff1399047600c8cb70dce28d437a86ef08ae2734278823d02f20474064812311de080454b86ff172e145c300822f0aa104762c48cb70dce00644e684f1047a047451a86f50dde0bfc46086f3025205fc37f851717b614c42ab840f080e2aba0bfc8ef03b60304338852b0a8215442878aaa825305e411e803d0252257c31d85570b46145c28d8ab1077d04062048403076a164206cc03d0556046c0bf82550536040414c80d90fc61ebc2b9884e81b305fc12a82ab0236040414c803d114e0a6c36080d5040e1f1c427814b16361f0c00580f5018a107422380d911821ea2080c03d02fe0a6c15581010fc6181c07a81e10b1208d42a085e30b9907860f0803c820300f40bf829b0d821f1c0a58b1b0f86002c0368100840f00f40bf81e185561eba0bfc03d003205fc0f087370306081c4e688a6840f05fc02a41e18c6e05fe08a814902fe0d2452883430b1227f20bfc037007226544ed40558d4e05240a5869d13b2051c0398093048e31741af83630f02055402a411796b6125a081c56106f5015602a81cf006500f600b803d02061cfc3cb87c5040d040e01e80170032040c5f18722820700f400b8705039a045457f868a81b30f740f0403d8032036401e81030baa203400c87870f6a05fa081c03d01aa03645fd8902808f1024408403d807a040c0238736820700f4374853d01b100f608b8019007a2f8c4068102822f03642ea8c610032045c5f18692822f0cf406cc11701b21cf43c987c1040f00640bfc2b504720adc0bc83cc81b3045c00c811b01b203544cc82b50aca093c12888af0b920b442d3801f092624c4311823d0391036600c872f0e5203620b0c0f5109d045e08b870300322f8c2ad411793b600645f18019056e05e415a8239196e0dda081c8970e35036615b82b502f2189201ec0190079011e00c880c807b20343a840198032005c06c87f1007a1c140a5803e807b00f41558019008e03ae22b85e0808f006400b80d90fe229b42da403f8a4e30c201ec017003203643ce87f08033005c08180eb01aa095406c82ab023600fc1cf801903060abc01e858904be240c16885c9147e183c33c841307de2a2407a827704f60a640f780468133135c25940478556046c04c85d5008e27fa04cc58900a315042e6403d80320ac4157818302fe03ac06a803f001e0e7c33e8103002e097c3a487430dd61d4445085d519ba172451f850f0c1e19cc18c401981d6035401f800f002e040c12a82ab022e245409288f3107e00f407a840105ba00642c483c10236157c4ca80990622078c02387010f2a23745f586f30a560cb419785d30b9a11a41f3401981d60354007883f003223cc200811b05a20ab41cf867d002e040c3a48a370ea618e42d985d50ea2083403e8231149e01441868550822f00fc0758117025f0dc41b982f4813309dc13d82090531011e2c4814b055100fe081803f0baa219c3a78589100900fe0818017007e0ac4157818302fe05e407580d50f0e1ed412f89030ad610044648a3f1142183c339891d063100fe08180eb01aa0954155811b007e1bec0a4869b024a03d43a785890542052c282403f802e040c07580d50556046c0978161055a24541688a15024a03d4337858704aa046c01f86eb0abe213c4ca8211133a15043808205040e174c04c84d71062113c4e5850f012601c4112403f8b0e052c08d8255024a03d40a48147007e08b415489fd008e217c5bd87528553051c0a4855f109e2654108899d040a081c04988090a4e11ca023c9fd0d521c2429380930a720cda01fca4b0cde22844f0803f008d0a862af8277132a08441038c5c808f051c0238819012a0e3423382a10802138c51b86bd0125058609780eb1496045a097c0170206219c07580d5001e0954155811b0f6a1aec09786fd02921f1c00880950cde049418a88a101ea1f7c118822d0abe2fac3f0411781aa005c08b412f8206219c3a8404796aa011c28a410381b21c0c06c864501d6035400b812f02c2040a10ec29904ed058607580d501b2003c1cf867d0f26)) (q (ReplayFast.packedGroup 6 0x1cec07687ed0e02068c07886bf0a0a0052076c6e1003203b43b640238dc21f3c00c876d0f1a1cec00187e10d7e008c3f68baf0e01008e37087cf00321db43c6873b01aa008c38f80030fc2176c41c8c9f17f624120cdc4eb120a214c4d340ed8006113a011c78d0e761b8400187e10d7e1f3c00c876d0046176c3f68701034627e2011c7cf0dc200643b682450dc20064160876c802b14c40ae40038f1a1cec00780030e3e066c3b68701004608f415d8be302c603b43708457000216e426280150fce1ef44b180a312761e9a0cdc75501da1b8435f8158802b03b437086bf0eaa00540acc1930f3100563c6873b0006008c0078755002a1fb407686e108ae1db41e280008007000c0cd81590fd9066e2ce800308ae066c212800306ce05020cdc19b0d7e1c042828147153208920cdc78d0e76008c0db81d1041a1f9a011c0ed0dc2000c3c6873b079a1efc380819b028e0fe40a4869900460d9c5c440238d7e2194282800308ae0894211802306ba02cc04943cd82b2000a199c59711d103b600180ed02b31c0420c8421171103b600180ed0f1a1cec3f682ab01e21f3a076c3d70ed9005628b84890f1a1cec38f8c9f040d000e3e7878d0e7603b43f387f502e6056400a83330e021fb43c6873b001e115c2dc8003036e03b464f871f048a23d40a04333942a237c174852c802b1e3439d870102b2003c22b85b90006005406a86e1033614140ae41738816145c45d828e82b305cc37081590e0105ce3f7878d0e7603b43f380d5051e05cc3f6428f88161202076c7cf0e0203b43b680190dc2056600a86bf06d903b6076871f0e021174155878d0e761ef43c786bf0bd60354370819b174103b6380878d0e761afc07686e100321db451b87ed114a27e2076c755051e1c0400a878d0e76003c22b800102b203b4143878d0e76003c22b80010d7e11ac22b813b028a1d540ac810f07ca13f41998698872b035c2e4801f04c90a3e380819b08ba0aac3c6873b0d7e27e2076c0590d3100563c6873b0f9e0054266839509e21fd44a9871f03a209141e680ed042b01941478214879b0054278871f0fea1f3c3c6873b072a0aac35f8a370fda05544fc4015802a1fbc38087cf0f1a1cec35f86210dc200643b681550a62051c2eb8865015a1fb20b9c019079a1db200ac7cf0f1a032439d800f142a115c2dc800308be10cc3ec8015101e116c380845d0fce14b464f87550e3e163c0b9452d8f1a1cec3de878f142e237c47482eb1675117651b87ec88b71e3439d800f08ae16e400186bf0b3a17742968530802b117c2ad878d0e76003c3e78457002a032450a878f0d7e05dc22e855f0302116c056813d1665116e3e7878d0e76003c064845f08b60ee42b5855f133222641e48457002a1e3c3f68a37053e1f9c091863c88bf156c3c6873b001e1f3c0648a150f7a1e3c520855308be06042afc52d0dc1117e5b885c1040a242c22f85548aa71f3c3c6873b001e156c0648a150f7a1e3c231846508160e343f6891d0aa5156e3c6873b001e115c2dc80030f9e00540648a150f7a1e3c35f815f086e219452087010c42055437080ad02f629dc3f68a8f0b8a21e451b859904c21f9c09188e88aa7290429ecb71040a154229cc2310aa914c60768155028e2194162452d8c421c0228ac059180d141603989628903145c5ed44698b2e10142d24453804602ca227c7e10bb6284c2d98415171110ee4588cb703e608821ebc0190f9d0f162c4871f09e208f438083c503fa078c0a3827b0296043c2a089b6878b1c7c64f816f07aa2e220acc287020e056441143958eda00643708701072a1fd41e289528667019417b80e303ae1eec1eb8c0518360ccc1f08310878b0f540b780a3148d0e5627784e30f7a1e3c3f687bf16e6102c4518341072a16aa17cc56904bd05060a4814b108904de15a81fd0406058c116813681f3048c6284055878a0f0c07c8140806b015439382f9006908663b0875b0b4a158c2ca8597076e16ac1748c58806b08643b787650816015439387610eb61b344d585630b2a165c5ed8c73076e032406980350ed613ac4004035829200d21cac40b0b3e165c2f389470ca2199c00e82ee85f30394669874084330154393876f0a2e1dac0ed8aff180209ba02ac76f00aa1da4240876b0ec21d6c3b280f108160f2417c80c9043228545ed83bf18920d5c28988e885f3114c0bb846706fe052434f807302960cb439582f906d50dde284856c80ab12043b5876f03ea3264234876501aa01543af88d502ee0ddc0a4869f00e607740a5832d0e5608941b5839504990dde229802f089d0156240876b00aa0bdc227405588d212043b581f504aa046c14c843b09ee14141bb80548a0b12043b584f70eda1dbc64c86ab0ee2177c2c98a1d08561f0c57c44ed87222a4a21dc14b065a052421d84aa80ab046c02a8740898f032c30b446988d21b32248c5af0aa511a622b887708d21dba1e5c3cb08a512060e084eb0ede120436687650917035445788990b46269a240c76f0d5611ac234c3cb1932114e0ae8073089f052434f421380ca13ec10943f187e215b2222c04b1229104e00783a907a2110c226800087af13f42294109875604241eb43cd8bae16ca1bbc587088e15042e9433d8b022f4a19bc53503d212da196c5250e550c6e2768c751102279406681008633) (ReplayFast.packedGroup 6 0x7241c0879b06e60dc400785e1144e1d242b1833d07861ec418583dd090a110c32784ed08e51866271854e8bc31eb41b983710bc2185e17a87b08beb074400145ed863a0b8c3d6438186e20dbc1c082dd131912fe2778aac87031eb41b8836f07021ee4274897487030e0438981c9079a05041ba836f0942143c277854e8703003c27a87ad097e0e0400885ed0bea183e3e0860788162ad22fac4f506e60dd41b7893f0a9e118452188528bdb13d4007836f06e20c8418e87ad097e0e04008837306ea289c2308565076a2cb40fd826087030dd41b783810bc2005c3b0854f0bb620822f0c8670f890e0600785f50f8a2e9c1c087608aef100455a451f89ea2af2269c37106de134c4ba4411881611820e4c7ad039200442bb84770f722ad4200840b146e1f020e4c4570bc21f142bb84770f7211fc2b0856906ea0dbc26b85ed0ec20ebc2a781c9053632d43e041c98eee0cec19c833504ba097c00d81c90c4618a431389310cea1a4406784110b52147a2f6c4d70bc21f141ba836f0bb2155411987fb0de917862bb856106e60dd400785c08aef003c26b833e875f137c1c0c37506de08f42aa433f86e20dd4258433387021034233421b8fe21ad405c420780321f42081c5170206169205cc5170382081a053cb6f1892035c66a40118f96086c3b480190dba004420085770df90046053871b09e21bf419f87df0172145c3e5821b0ed2006436e8bdf014e1c6c3da87870b4a15841bd8495036e0b7417182e90f460ccc05a801100e60eba19fc7cb04361da400c86dd0dfa2f7c053871b09e2321405c87b50f0e23bc39b829b127216bc1a08b73160e005406b833e8437086c37e43338a2e29ec64d82ff0b4a17b4199421b8c0e086c578852c84370524008855b0172167410d85e107f225da303c149002200b4039855b02ba0d145df45e180e6057401081470296024c4be8b308b8b154c160459b848e024a053c6fd014e1da42ad85c50b361cda2e2cabf1995166e05c8769048a1712028c58900a1029e3e585e10e6e166c36e80b905361ed43c385af16e62c1c1a088e90c0e1f7c0e880b90b3a1bf45ef81490022016423580a68c0f145c09182068bc3166c30d86dc8b930a1c083884e855b0d3c17682ad071d121e27e88be834b069424345c5815a1f2a2dec1410ae9167e0a385528173167c3f180b90df9167e2cf8b3102961bf22cfc7e30a4e16d43f14109861604222cdc0190f95157e160855f0585164619e85748b1b2144482458b848a0a0c1604585857e051c0464581850e02ea109c28703de084a2bbcbdf06d905662b880d710390006000815888d7000423540278002009a2b9c00113f111ce000847281870004061436d80020db20c9c00103250236000808c8abf0004331455b80022292243c001090d054600081508aa70004432454180021d7216ac00105a90b6e00082da869300041a442d980020b621a1c001068514c60008798815b0004056452d80021f1a049c0010125142e18884248a0b102c2d5434580020d741b38073028e219411283450125140e21b8a2b08c512b636880190d4510f6205851712c21eda21dc4ad0875000e21e800280a312b402842138426000a11ac235000502ee05d80028a03309c00144ff92b6000a1edc4ad07b5044e089800285970b2c00144fb8e62000a261c4c3000513e630c800289ef32cc00144ed8f66000a0f9c4ad03e5132e4bf8002899320f400144c58992000a260c911000512e642c8002894b281c0014487912a000a242cb01000512064c1800288bf2aac001445d894a000a22dc8b300051156425800286170c2c00141ef83de000a227c4b9000510962c2800287af162c00143cd89f2000a1e2c4fb00050cf62c68002863f13dc0014311895a1502187c4cb00050af62608002834712b43fa415b895a121a0a0c485000504de256831081f712b4280408f895a13fa044c4ad061d00e62568502806f0b1416182450529008e203850a801b102c0ad400781a22c72000c6a9000200dc5244001800e003434a86a91312023c0448001026e09f435382ab057a1b04011808f00021aa409b82bd0d82163c01b8039132a052c22a858d0006262414186a509be1ae407d857704fa1a9c36181410d62068c4b586bd05e6218215ec5db18c1068e35480370072023c4ca86c30b2615dc2c680030b1e1ae400080fb026e262414186a509be052c22a81410d620aac29989810a1e13b443041418d5a0c0c0258321063e0dfc1a78cab0d82164c50e8b63066e07c44c9413781f6023c0448007001a1a7c00c883681f7262401b8039132a1b0c003800d0d420a1434f80ed802e1a8a000c6a9131215dc01b8039132a03b43508285000103b6354858f0d7200dc01c808f011226543618007001a004407686c115f620da076c007001a004435489890b1e1ae42c68003006e00e44ca80fb05560a0c35284df01d903ee3618007001a004434f8183169d03b6354858f0d7200dc01c89950d8610cc2c680030d5a1acc19e8133111e03b407d822d0b32166c44f89d303021192076c039006e287435f858d04f5008e0788836802b04dc15d40038e02000c3f08015033a18840a4869900e6057420e8140802b1f3c07687ed0dc200643b6878d0e76008c00187e10d7e1c040d18015057a02b200ac6e100321db400187e10f1a))) (q (q (ReplayFast.packedGroup 6 0x84382434585fe29ec2d28561092a02dc174841282ab092403582248043167c1a281550042052c618402180f205240a3868b005a0084112835f0166024a1a2c3450ab631021a2c14b186205241a2868a89e71b9400c87d2899716542d385090a0e132a26ec4e30a2e2f5226cc30308ee0b8c25888e50a8e0c72269c0e301ba1a2a034c0690df10a4e14980b8855b126c1568556822713dc08381128997137459744c98342024a1d3c433074d130e0cb85c488eb125c44684750b2112fe13e855e897b173c28585d0822b045437c41ab832e06ac04944918d46052437c44858b3605d42e94131867a04c2239c2ed06e3195413441158292045435142bd8a560af201ec09706e100a6014803c82b300a40ac4455805217aa00ac029002911260148490888700a4511431580520c52102c029040909de0148276863700a418d410180520402209c0290ffd104601489ce87ff00a441d43fb805222121eec029167d0f5e014881c84e700a413943c58052261a186c02906190f0e0148632877b00a460a43af805227ca1c0c02916190dd60148b4086e700a440a4371805228a21b7c02914050d6e014882e867f00a4334433b8052289219cc0290bcd0cd601485ee865700a43324279805219b2138c0290c01021e014808684d300a447441d5805217c20e9c0290e89072601489c082af00a448741358f0a0ef2098c1ef098504ae27685b6821b1cac1f4800b01d904261cb832a81cf0114093812b01ea0274044c90104f102161fd857481070ffc2ba407f80521a0433f865b0cca0c140f840298f5a09c4073857b0f5a0dcc1b884bd01ce15ec014826901ce04243cd808900fe1c4c09a86d50e920f7c471407f867601fc04283350672020c3d680e709a62a9c0e4810c82131d241ee815701ce072439787ad0212039c0e4872f03b2193a073c0e702621ee2097c3dd07a1039e0a080e70f3604bc38984f507021cbc1b8836f063a2ab416e850f15cd04be073879b0702043639781d503a5039e07387130f5a043436a80190ec20cec19c8335010a020c03f812f09b213243a440e78052039c19d807f010a020c19a8339025e136418583d70f5a0c7c01487c106ea0dbc27886070a9e0f74223850f07a230a41d482f3088504363d6837306e2185c3d6831f0616043413883e10892024c3248397066109c6014860e821b0f8418580290f821eb41b9836f099604340498649066210441cb41d389de074a098c0290f820dd41b7813084d31f04223856f0f89074e1ba837106de2a4418e89070a9d04d61b8836f0a3d039e07387c48263145c30c40e78f820dcc1ba8593026100a6014826901ce1f142c385d5088e173a073c0e70bc61d840e481350e5d00a607381c90e5e0cfc014876105120cec19c8335010a020c03f81d30c9e275445c41d381ce072439780290ec20cfc19d8339066a0214041807f03a6249407488b880530cfc07381c90e5e15dc5258a5502ee1b5437a828d01ca27540ae82710052193a19fc713067e0ebc073433f8ec21c4c1ad833f01ce0dcc1ba836f143a153c43687c486b7137c073433f8ac2156419f80e684d31ec4073858306e60dc45a487ac826b04d43d6412f825e1eb2084c26914f20a043b080190da9039e08480e70f3613a41b8836f0bd9042619d807f010a0cd419c8083154e13fc38980e70f3613cc25f850f06b604243b0435b8b6216d42bb84ec826315e42e0410994b608f427f871281cf039c39785e30ec21eb400c86d5067601fc0428083066a0ce409784d907c20f5c185841302122a9c23984428213178c3b080e70e5e0f0c389837506de1212073c5e30ec20dd41b7810901ce0f1418f8130865f111c4714109867a1d22073c0e70f5a178c09a876081cf178c3b087ad00321b54073810907c20cba073c5e30ec21eb400c86d501be039c327432f825e1ec2098c713047a308c3dc41098f8a1eb430d85e30ec2006436a833b06720cd4042808300fe15d4135812f09b20c2c22a810907a204c416d844d06620cbc1ad800a8c37178c3b080190daa0cec19c8335010a020c03f812f09b20ea422184730f720dd41b784850b761c4a2f1c5e30b62143c30d8aac8bc7178c39784ed0aee188230dc5e30e5e0cec19c8335010a020c03f861a8c43247419d8339066a0214041807f155a186e27884e30e2623c455345e385561ddc19c8335010601fc1b9800f07861c4c2f18a4309da2ad42788401123a14f22f1c3c30e260cec19c8335010a020c03f837506de13c42a7850f0b6e100455a841f117114f6556853c874f15fc1d341e1870207822b9c2ab0ae517861c087628bbb160c5d8433789b60cda084c3e10211176e14182c288af115c2ee43e588ae0f921f3c45707cd108e22b842288db115c2f1439b88ae0e6a228c45708a10046236801088e311c400841a7834e00420d5c1ab002106460c88010832b06540084197832e004220bc4170021105620a8010835306a400843df87be00421eec3dd00210f8e1f18010872f0e5c008444988920042225c44b0021111e2238010883b1074008441b883600421c8c391002106760ce801083430684008441f883e00422eac5d5002117662ec801089db176c0084485847a308a239c52109010f0e0e484ff0785110e1f4800b0c9d0f0e1e180110f720dcc1ba836f09c6118448f854e8787) (ReplayFast.packedGroup 6 0x1fe06281f90e0615cc0c986c501aa05dc09286ef03560354011857b08162db423188ed09ae203c03f8440822316e422b40c583f21c0c06286eb02221b1465f853103521bec0bb840b104904460fc8703018a164c37384df05561bbc06a80230a6607ac2898abb094a09a2062c7050dd616240f98ba5018a0444188867083e70a140f9827483f307e437486eb04fa10ea0fcc1f910720dd437384df03f215ec37785d709da1c1429186eb0b6a100400083c908e21e8436241f98dfe07e427685d70e0a1bbc26a81290dd6000436241f983f21356373837581061baa0fcc6eb03f21b141a9c28503260b0a0fcc1f50dfe12fc374877b01aa0d4c26a412989a215ec2998bef0266176c0f48c2310e208fc0fc85110a320dd4094835a87af149c4e541b383660f5c2f241a5834a14c2220c1690881178e04187588b8f1f4c00c814281f3131c07c43bd8296136a07cc0f9077a313425a4591843e1d3a2c2c1dd0d45081e10386e289c3138459745638da600643cf40c5818a2e922a0c809029231740a385408ab7076c27ec523095103960728cd30d6d0396072869489331d043a680190d950ede1db87cc8203285c24d88df09321464080847b0745136e1f4800b09590ede1db876a854b06a429840df81be201c152826e899f0a2442343fb87f605ac28a44cd8e82087c38544b786721a32258c599158500862ce80210d69050e0108770817f050c05f8144868f1f6c3b3834709da16c223ec1150e6505460a8815288a30c4444384510ba511c6299813316c215542308467047e05940ea4433847e0f12213c0d7159909c62fc804f04e2330449040c394f2298413e80c303b2030416d437d86fa175427686e5080b0a84366437d8b66105420d837c87b30ba44a2882885470a8c1ec43ef9912146c2898a1d127a0fbc19f422b8aae08ac2a74373960e16a42d589470cce16541ab801d0999085627e81d1042904ce26d8533070e0e341c285db06e604cc2e385c103d215842b1859907ba12c4195804916410dce26d8533070e0e341c28433086e0dcc23e89e3179a0cda190c59f0ab602b218ec321176a0c721dcc41513910d1620b8344876f006436f43718db600643e4436986860d242114345868a106c26743459516107c4e5432389de10a2024c4350091081628c851109e215e41c3804b0646124c4ef854918e208fc5aa85c702c608120f3c40518da11a2069cc730a66176c0f884b10c3e12dc2b0856708fe08b428183b9076e274c069854f06ae104a0d1c47f03ce2f3a066c0d3019a0f5a0b8c42b06fe11c20b6c0190d91049e2058c7308d20d12041c16d00020a0c11081e302e213dc0d1812702b6020c2c285910e09020e14185850b1e109c4d1808302a505b651b824503a230941b482830b0a0fe415f816d07d2054a178c2cd06e20bc22edc42f166906160be818504e1174620183b687470edc1d183a1082508c6118886a8993107c51b419183221322026c99700991616141855b0b09172606a8c5e8b1b096c0658117092e10341eb454587fa11460ba8450893f145c2718b8c823f061408f418d831a151224ec01901210f0e2a7822b07850af6287849f093a0af42a744cd86e20bba25ac5950b2e09a21d9c3b30ad907de2a881f70a9d129606a8b6f0b46202a241c24f04ae1e140f689dc87cb003c13081b91892120c4df43998a2609a21a9c50f0b190a5e27a8a64811f13b42d94061873e0f8c030808f10260512125c35706a60c8a0fbc0a1078507ae2c9800f1301069e0f1881f03dd0656118822b056904fe25884b5045e07aa084c1f70aa103f61c38b2d052e1182058c39f08661292047c0930c92069c08481430602248a02fc43501fa2a22004c287027e0024058805f011e092a02fc0b1027e069c02f8009043e1ccc1cf8739050e0f8c396808f02760324489408f80be0a1c045859b034e041c1cc869d03de2fe4035808f016502c6004811b0122208c39f408f872e023a020c63104f1002639980b1043e010402c81130b0604fc39482870012133427e872d06061ccc1f2839f002e057c0ca813b01920b7c0f885c887cb002427e872d043e010402c8113060613342c1813f0e520a1c399839f002e0f9416f81f102d21724064813b034e206a2e4ca3f146214561958baa8013010400485150b36010402c8113027e1ccc00b83110e7e112c4d940418b92046c02087328b931cfc2e4869c8a2b0a1c28a869c8733041c14389b50d3904fe2e8811b027e1ccc10f80b101221cfc39c857d01ea0e6408382870d3a21f421585d30a5626d40f18beb03dd174609f810b012502c6085810701ea087c1e0828707ca019408981370d3a02c404943e58afa0f04107872d173614021ccc7330b120a9c39f413f843e0f0414386e908d6061c09f813b00ca0f92125c05f034e050a10fc21f0ba20a1c427810b0b921a6c411882d00d6073c37d82250732052c1b68367137902c660480b10495174600087670fba005c3e4432f87be0cba2e2c57b09ae14cc66f89ae8b2316445f787d68b2310cc0994577834e0654049456f8a2e156647786fe8a8f0f8c4b9450b98ae09e201ac0350dd9142632d8268890f102c39941d783ae121a0cbc19708c5128e0a084a2832f027c2304127850613b42ed8197011a0b0201ec125007a049a0e5c1cb0e4913de14180ba8043)) (q (ReplayFast.packedGroup 6 0x524028428182ba014213ac32100a1099e20c8050846b01e40284231868a014210ec14b00a1086e23f8324842b0bdc64a41f3840e1dba0f6c33d046a08720f5c1eb093a1c9c2e4875e83d71dac24e87cc833b158c3af417f86e21d9a0bac2d5036e070427e868e82b70aac2cf80ac82330f8408c4153859e0bd43c141518e4e32643b7407580ea0b220a7c5250ee90536390871d0e2e10f43884143806a1c2a09cc741002e1d3209ac70b00321c5a08ec84f004103de2d9841510d216c2069c0d3077216ca037c7a90f121f6a020c23102d607da018c181132e2452010c0f70e7e01bc391803100821fc401087d30a0a143c28b80510fd614b40e88be88083010401880eb0f39018633d8050808301bc2f1872280630104083803080831fac3e980310eb201bc39180830ee203dc39f800f00321b94143821f0aee010446e87ab07c601940304041819201445368c40806300c42e386e4806301bc3918759050e00c4028819d09a6151a018c11d01ee1cfc3ac806f0e4600043b8821f0fe2008400787970f562d7449c85650ad2093c2d383590b02135c18184cb027e00c4020411d81ee1cfc007875900de1c8c3f8821f023a1eac01087970b020c0c26587d305be250c1a08b0703e50476064875900de1c8c14385770a8d01be0a184f3028601bc3f58051023a03dc39f82ab0f2e19ec3f880a70fa5047615580f70e7e047435a406f828603dc39f82ab00a2086c29684d3029606640378c30821f209c61041078992014207bc1430fa600643728b250eb1034e20d80da818b08dc0f640a185ba27ac15e405180a21be2038c24504290146069807100a2019c37686e90e061bbc08380a10dfe2adc37540a18b262aec28b8bff17da169414e84070c7e19ac19a8ae50a5e2844171854f01420e3a028c0d30e0a01443768019018a1b12028c0d300a2109437480710e06041c07b840b06ea01c4381840b01a6041c374805105120a2c37386c5021e03241338849051e2f6c37f814111ad043e06986e900e21c0c37788ef0ade049c37f40f78bb206ac2e780f70589041e06986e909c613c437f88f10dcd034e0698071020e1c1403386ed00a213dc37540d380e21c0c08387050b26019c55d80510dde1b9c27880a701a61b1406a8023026a09a431684a514fe07ac0878537090504d6289852f03d5043e1f28268820f01c438180510dde034c36280d5020e102c22a8863051e2f6c37382dd0dfe143c22e410781a61b14038870300321bb402884250bb2173c22581ab0aa602b2069c0d30dda064c29886ea81ef112c2a940a78b5e2c1c1a08b73014e09a2069c11b00e21c0c377829b0b5e2c1c1a08b7304d209e40698be509e208f447f8c4902a207f4116827281a7014437385810dd501de06a88af14fe168c48240718dd6014403b86ed00e21ba419e80010d8a034c2de839d1251034e03886e90dd6014403b86ed09ee1b9c27880010d8a167437786ff0ef6025663a88c700ff04d4457407780e21ba43758051067a1bbc00c86c5002e1c1403b85810dfe1dec37384e3047a2dec0f1899501ea043c08581070df6024c17381530d2a19c454480950b9e0fb4009852b0baa0cec49f843504e101de02880190d8a1bac2c086e7002e1c1411e833d0b7a0fdc2ea80f7018e19c427d852b165a1bca038c0510dd60cf40bf80c30dd9014603f86ed02721c0c00b870504ea014406985890dd5014609c870300fe1bb402880170e0a01dc03885d50b961142038c2470b0e034c226814d0d2a0fa41d580710a4e15d411281d102b5053612381cf00d60f5c112407782ea01fc37680190d8a04e43818051002e1c1404980d30b0e1bec0a7814d0d2a272c02c81cf00ee036c200836111e60324019417582ea024a028c6eb00fe1bb400c86c502721c0c00b87050b1201445d285d5021e114213bc42d14c509d62d98c7907f2272a110c5d5107107e60dc824f04b901865e38061012504e603f86ed00321b142bd86ef027207e414d80170a0a1c142d785ab0b4e103c2b284b504ba312437386eb050e087c41185770442022c030422180fe1bb400b81390af61bbc379897905be250c2d585a7160e05a420785950a2907e6374807f0dda05fe00c86c514e21baa0a8c23d1892005209cc07f0dda0064362815105361ba409c849d0e0a031606286ea827304e4477415180fe1bb400c86c50dde05440fc86e9127216bc2d485170a36144c06b85650ac2165c12e8373096a104c62481af0dce05fc10f86ea83f3054433380c90add07ce0b4851482a301fc37680170e0a006436286eb018a01fc37680190d8a1bbc0a882870dce137c203857b0b5e103c1ca8157081600645f1851311fe08f4118844904ee2a5a0a8c07f0dda005c382858900321b144278cbd01ea1bec544842b01a70c442e940c58dd20a0438a83a5195a054203fc07f0dd2034c110827503f21c0c062859300fe1ba40f986ff09a226ac0d488c484431bac03f86e9018a2adc11086ff03c62fba13ac07f0dd207e413a870283e72f7432f8694818b07cc38280c503f21c0c205807f0dd2135c1bac27517b63194064855884eb145c4fd86fe83e701fc06986e8818b01fc37480c501a709f437540c58bb2130c161407f818a07e4381857b0dde15cc0bb81930d8a01fc2c981ab0816118c47689ab09ae203c06985131799) (ReplayFast.packedGroup 6 0x432024c29b009212ec02840498536081a01dc0a9049900a601d802700520164029403b804e00a4029803b00ea014400c85bf009201ec04880790802108420c819708c20f2448280d700be288400c838709e208f40fe8203009e17e42fb85e903ca021a03cc02700a200ec00c85bf01220124155807909c60784045805f0475026650a826111be215c134408b942e006411e81fd02f22ecc213804f04e217dc2fe833b010e0ebc50a81e5110501ee02980270052014403a80190b7e0aac03d808b005201d4029807b00a21064210892b07d22884040c2db02e901ee0138019007616fc02fc287043e05845444049804e00642df800f00a20aac040817d08c6082c232840108062d5403d809100f2022c0de81c1038a087c1cf8b4900be01242f48c1303660ae432c854b01320c1a045c079038208ea03dc17d004e003c155805108c610045aa8a37080601ec00c85bf05a601e4271833b0cb217e4045821f047608f40bc8427009d022e0be8b5508ca0e7c5a48049060e0ae42a6888c80a7004c01380190dc601d402882ab00ce11b40108149097a11bc378846b00e6051c0ae814b0a8a024c200842300a611841ae8361070e1ea41f083ce80eb009c155842b00ea022c0288027024200ea048ca3b15660324200836c8117009c0148059855601443a1849900b2052435b80e3029614b423581471412011402987090522178409d8aa302321d1a03cca370b860eda02cccf30ea50116045859b00d6073c11240298052014201dc017004100a64a580130e7a009c00c86c901c611ac43d81c28027009c00c80290536014436482bd0d3a01140a3800d0026094c23482dd0a2e1ce401d805301250116014829b004e102c1ec873900a2006436480a30e5a0ccc159851b0645004e0148051004e006414d86c908162acc13c8045057a1a740a3801300e609cc23382b906fe08cc23589f70125004e01480510536009c2058ab3008a0cac2fc805900261184215859d055601d600b846d00d312f4010401380520acc028802700320a6c364818708d62534205860b0b3a0dfc0a4869d002601cc0a380930296014c4fb8423048e0d84453803309e20e1c0db810480b3009c2058029053601445a28045804e00643648187055e052c23389d906fe01e40a3846b0292024c4a6834306c2014c4fb8217006500a6013840b156616a45c98505128e21cc2ca8357008a0cac014825d09260dcc20584ef11da0e1c1588539030900a6392802700321b2400b80210816199c2828ab30b120024383823d0a2e03f4014404588162e4c2828947059a0adc15a817d0391009e02280210e9a1624034802700b2074403a852506221214042c54100a101d6028805900ea0d441de40698e9a009c0348255008a00841558589010a0a641ed408580b201441a8807480d301a402c407580ea05242c24075829614b40a487750d46149403a80a91185009e0508059004e02140ee86a3041212043ba4085829e117a013c0450042109402c8141100e024438b84f1047a028418f808501b214ac2a8850f08be009c25c40d993661d32048c09101b21dd2048c0590122028206cc0450042109402c80a10282075c2ba83ad0d4502863cf80d9008a008402c80a10e2e03b41078447047a13bc21280510ba60524295844f0d4615440ee850f094503b6022802100b2036407682210fa103b606c80a10e2e03b402c877f032a01a2076c0450042016406c80ed028210940ef40ed8db20114010832f0e9902863cf8059008a008421284ef01421e7c02c83cd01b205043bf838303a213fc0018a390fa2143c1f680ed16e60cfc2d540d98f3e0114010842500b2036438b838709de02860e884f90142000a06cc2ab0f3e2fcc098846d01b2016402883d50ee904c60228021084a173206cc34d09ea01140108425047a04c406c85cc826313d402c8141008a0084212848903c60c3c1808387127e10a418e822f0a0e1944301853e81b301640a082ab03fa06dc2368521162a12a2048c525090101663e682ab0122016438b805101b21f44149847c81b32b2c36c4059857a024436c80d900a21a8c1a8807300b2073c0a3803305920d8c17d40d980a20d440a486a300e6073c32e884c8123024406c40f980420f1c02840d98fa2026e028816f1099024606c87cc808b011404d87cd0122036607c847c81371dfc02280ed01b211f404d871703a216e42c9874d03060fbc2a181308307046c0c1805105760ef411985251185026e1518ac7013610441b782b681db0a6c034c0690e65036615080450b2611f414d85a705461d342d4840101b20aec0bb88b700a10366022851b0a26164c2bc877f047a09042a487170b82264c10f404580a21f44022871701b2213447a81470b3503660e782bd01d9011608a804480c306dc0fd8916808b1ccc03085b909e201443e681c101221f44155823d1652248454d80d9008a03ac541891d055901862dc87d10556018207cc0190efe074c14d80f883a7046c16881d30536159444e41d38536003c5eb84c700320974003822d0b2e074c2d5833f06aa127a0e9c1bd0382074a116cbd70b52169c28e848d07e20cfa0cac29b07e608f42788be311fe026c3398411032a08b448c8326859f111c01042c98b363172014c40b128e2dcc21c8029003a295a0adc15b00a109d61558274857b)))) (q (q (q (ReplayFast.packedGroup 6 0x5d40bc40bf8096277c06281fe81770904034c55302ea07ea031c16f03560b140698068806f0324150401b82de00da004c0f9001100462958020801301d400880f70116006c031821f00120a1c05d80bf0f5102ee2718121017500262dd82570011018e3ab85bb0599006e00c82b90d9e07d428b801b0ac6017c028824700c502fe2bb828707c601940a280bf0de1094e27185170b5e25b412942cd8a2e138c0fa896d04ae006c39680938aee051c2cd809300da0e5c4a442578a2e138c4b680490b5e094e5c2889d0682048c25a40f784ae03da066c4e30a2e1374066849480370b8c2748b0904a6103c00d4257811600440c5805d0ebd066e0d08316826b003c12b85a10ad901de0e0819a802301dc00880a3826a1b1a03bc01100ea01dc051808a85730df437140a380320df40f980a30d92017c036805105720a04060c0c101d212b215cc1970332136a03bc0f900ed0ace4d488c680ef01dc3b7420d8afa13ac4468a7b00a901de00886cd00ea01dc04587270a2e1d6c27580b50802056603d80a18142017a05ac2b90b5501de03a84eb038201dc0454011802202d407c8720816b02d400880f90e7a129c2bb8231053504ce28c8132816b01d400880f709d6046c02481c1002b08f400a4011811602d403a80110efa15dc0ac82e7038f129c271805f092e01b42b0881705010566386859d114e1c1c10681bd038a16ac2d3840f0b2a112200dc2e309d2317c24d849515ca006c23d81590672188c0e3401180ea02d42bb82b307c60b34253801105cf06dc253826e8023145c11e84eb02061004140855700da0dfc008817501250b3605a80750146246c16642e181ba1a72166c075016a028c2bb82cd0c190b7e15e869c859b01d405a80a30593065c0cc89d8856701d415984a716ae0b2408142b380ea145c05184eb0e5a0b8c26e8b0901920b2205ac70b056615dc393808b094e01d428b80b50b560b26200829b8502051c14d40b589d6145c39384a70eb615dc15c8401050201cc5ab840f080e13ac28b8a7b19361d6c50b8413016a1a7a15ccb830b4a0bfc17485970a150ace385857700ea07042ce820d0206100408642a383560b1a03ac07512e200a4159406b80da0a0410e82bd084601ac1b440e381c603741b440758f9a1dac03a87e912e21ce407882b300ea1fa43e689710e721e2c1518ca308aa1c742b982b1832a063c04942a383260ac415142b385660ae2163c24505060afa15cc7cd0ed606ac03a87e912e21ce415ac2af01590ace03c86df0aee0ac4151819703322722158c0c101c61a3a151c281057a0a8a157c24900bd034e0ba855280eb0abc3b5897100520abc3b5802700ea034a157c21d028e0af402f85530d1e2724156c06d032a06340d1802d0501068e29381a2824b051c2a98093032a0b1201ec03d14560492151c0730d1d0a862008280853701b404942938a3e1184184842f0a110a461ef8175071109ce287822484e30064045426580f21d9a127c04b01f901ae035836706ba114c112415580da092415f82850dc60af410e86f11516015c3d48ab901670774292815480af015c1c980b2848305bc163422d80e6038c14041138e421ea43f48113045a1c820ebc3ab03ae0b6211dc4ef0f5213c439084e30fd2135c089822d8dc601e43b784f70ead044e03281130ead08860398217857a1bc2108c195057d083e1a780ec841725440124035806a1c2a104c0790541081e26d872a83f7052c0bc40258652009419841e5831a16da0e9c2e106b5062e3b582e30a2e13a43ad84dd0232094c572849504f20564321829d093d03de3b7883501ed02860d0806d050100d60e986cd006a02843b5403583ea074c244803504aa0a64366875b0116035427881f916de07943a0861d11aa2b8419e80e70315079626380d5115e26640df856b0be60eec51f865681430704050826483a71d6c0e980c9011600d42bb80a70ede067c0efc281057a01cc34f403583a6022c06780d709e21d6c01a81f90be619840ef81b703821dac51b85230282117c20084a90ebe0b741c388e7176d077e0e9808b09e200d40ef87790ed5077e06780d70eb6040450b82e903660fb4395818d01b5074e132875b03be074c3b741df83821dac51b84011206022a0e9c0a70115073e039803283930af41a141b384ca097406b824f0825051602d80e30289018e031839700da02ca02ec147057a166c34f805d0365070e0e7869e836701cc0498051072e02ca0d1c2350449068607480e10d3d01460d08050833f107c0284199883a01420cbc41700a1063e0c7805080db01b4028407380e60142071c0e300a103a60748050832b067c02841918332014206ec0dd00a103860708050831b10840284147828e0142075c5b901d5061e2dc85de830716e42a140218ba600820bcc5cf004105d6225802082df176401041618bae00820aec4250041053e2c3802082971624010414989e20632099cab3074504c62bf81328243160c26c4119881e0f62086c3cb0dad04162c184e081fb13bc48440ed859a11ca06cc57f034502e61d085d0815301245f140a3809202e2050c0790421009e24e80268123005c013408b804e1d9203dc19100a101e600c802680b3009c00c802906f90126028804902960aac02c825500a2012401483c680eb1754010405f8a5a014202cc02102de) (ReplayFast.packedGroup 6 0x24013804303820b4c02282b90a6203b2022c04500e9010e07681ab0462039413e82af057d00f62bc83ff0079007e004805d0172009c02187270e1601d4271818b0a2e007c129875f12ce101c2078741067a02ac202848b019a123c1d8813480bb010c00480270ede067c02e82b90aee034202ec0430012009c05c87270e161d6c03f805d03d501fe03a830d0ad62324175849300fd034629d81de8087002402181ab0172009c06882b50e0d034603a80430a2e138c0048967081e101c2c9889d0356009c2b980d0808703dc390819f0256087402140f7854603b63ab819f0eae04ac10e8a0881cb1cf4095821d150102e600480b9004e1c2c0048027033502e6004802704aa02e42c98075113a138c28b8967080e103c068c29d00ea25b4004863f017b143419a40b98172023e0cf808e817306ac390824505120afa05ac8f30ece060c26240618cde2a3c258841280831d6c5b889810aa208dc1ee403380ea13ac0048533111a04245f7402585020af403984ac803f01d4004857909c6145c2c984770a66300c0208a1c803b15dc0864009801201d40198025003a01842ce801e80c3032407080e9051e1a8a00fc0bd00bd0076004803301720074394807509c6145c00f81270e65007e03a8009004a00cc00e80b909c6145c39482ab090e007c1c3822b00c1007e28b84e3016a007a05cc01d00ea00cc0128009017203dc08d80d10296017c0ca810e81a305cc3a640b9801200cc00e8075017202660e08098817300941588009006601d401284e302e602e41418716817301d40048033003a009404c81b70236167414a824500be01b4112852906be1e040e440998a2e11a427189a701a2026200ec075006602e42758009004a0aac00e84870a2e1ca405a8732803b01d401980b909d600240e081730a2e08e4081896b142e0b4c24b8469081a15a4195826904c21a5c32a801d05da0c8c1c382370a7e153a05cc02501721b640c987910e2d02e603a8033004a0aac004840b01ee05cc28b8729016900ce0128009006602e402f88cf017b09240ca806a8173009404ac161024901de11a836a809f017c0ca815480670094004807500661cf43c987d100ee1b8c0278721011a1d5a03bc025006600043ab404589d6070404a4033804a01d40b080b903ea01dc022829503f60ff42df80bd006631e43ba40bd950207944ec404582c20b04022855280ef02e4012816106a61d34012816106a6064c03b80bd01bf099c0c689d8817b00940b085b280ef01d4012816100ee032405e80db84ce06344fe40bd82c216dc1408223058902e6012816101721c240fd80bd04ce063451040bd82c216dc1fe80428173020c0b0864a808b063c022408d8506051c02f808d042101160b082c2804b01140128009005207342dd80af818209ba02ac0f503d9011602a8025008a02ba05bc19b0e4d011608d821d00be21a40228206815f05d402a40a18c1216bc12e81bd0246104c2218409014102ae14381ef19c2070c109404d91ba035c02640a185d22c22026c4e305c607842b880b901fa06f40918931088617dc026405580aa09c400480a10dc6009402a85bb00a5028602a8009004a01d405084e30a2e022c029840b18ca09fc36540a189c6145c045805308160a34632405580aa1dba04ccb850b1a269a022c2bd008a0d0a00fc51708d2138c5c1811705fe007c0768149070a06040bd83c30aad01861c3851708d2138c2338b8305fe06040bd81d280ab0024045840b00ea138c0b9851704310096012870b001206d401440438a4e2882019c0d500ed00960218271006601d400480430eb6022c027872709d61d0401287730a1e21a41d4847503422d5a012c0750066010c004808b02361d6c027872709d60f9c3b3805501f6048409b875f004a10040c6820b11ce0e6c0558378804b002405080db004a02bc1cd40558eb6022c0278727010e01540bb80a10b5a1dca02ac39f0afa1d6c027872709d631d4407827707d616d42878a7b00aa08dc11f8061142e0c6c5c7820c80ab0e7c2a88557070e0e3402a8459086a31cc53340878b6616c41338868809f13ac0e0889901aa285c20480988087022c0198185008622c42df4043830a05e402180c106c9010e0c2803302f201d400484a7017a11dc06f85b508022acc0218b57023e13ac23b80b7047a07f410181e9009e17e42fb833b010e05f421840df894e13ac2878b57092d02f603a8033030a057405e85b504ce0634072404389d60b8c2ff8b0b127e03f430a8043037604ca05ec4a709d6143c29380e501be02f41a440e580160fa4072418582f200a40044179806605d6366816b8a760fac01dc14d053500ce019827100750526234846705fe083c5c14033806605240a686c6829300cc0a4814d03e5052601d807501160524004414d8322017a01dc143001100ce03a800902ea022c01d814d0e421df4363840b09c6071c25381b71612017c16e81470c9201b401982bd0d1100ee0a1808b029207cc253805f00da01ac140803b057a0874211836906c2310c0194149847a139c205843d0a2e046455982ff135611a408f8551096a0cac2fd8149045e0d6c0c2846302d627320bac009028b014c0a1410b94360a0207bc4e300e9034e2a9810b188902ee14281a90175018e0d582c48013018c00440c5835605bc0ae82c50aa6)) (q (ReplayFast.packedGroup 6 0xcf427b803100fe1cf437180998f521c8406a84f50096230407a827b03c60a5c10081b70466043c110822480ff09d42058ab30d921c1c3968afb016500c608b800309ee08742bc80070fa21e7c36c871709ea1dd41a682b102222a140f3824f0646291428980bc800f000c10e8117000e00c4019c10f00fe2a2a018c0870af20cf404c8593135602c42878275010e026439a84e5098214ac2e0842b14d21a7402180fd004d001e04380990eea007c01980308007000c0838006818303040d040e181c20022003c9db000d04360cc8a2081a3143c06840cd819a16641bb4007800e049c091875701161c243a187af014d00d601a8151021903c60cb8199046203c43ba4127824e000c3998129022604b62bb82c90257183411682e08253000c0624127824604e2092c1770aee111420241238e4a000c0d582ab0e9a0ad43ab412187560b62055c2ab00c30ad43a6402b806608743ba40078006001c01580fb00f602ac0308197033227f2030c099045a018208fc0ed0115046607d8565028e017c2d3859b00da09ca015c02b0931044e0b68726821301ec076c0ad0127051c2cd402b8006001c0d582ab048a00ac019821d018603b408740078006001c0498498819f057404c82cf06160424097400780060c4c0d582ab03ea033c1228033000e087406180ed815a1dd206dc099020203b406583610d5e0022001c9db000600a43a0400380060254089406783260ad2001c00301d2000c06d85b48007044c045800300ce1dba001c1170116164c4d5850f0006019c0a141178116014c3b781430b2626ac28780ce8227044c3ab4003839a000a089c0eb02260264072805701920022089c11501d500ae07d824500560342075c7250e9a09d43ab402b8056089205ac0eb0169043e0198a8a81670e1c4b3851b0a260a4a002c0b3000904260eb8004800f001c0894107820e0012081c215000904062ad800481fb077400240fb83a20012038c071000903de003834681db0b2c00240e98a460012072c1db0009034622e8004819f17d400240cd800e12da065ca370009030e5298004817f16f400240bd800e0bc205ac839000902ae1e680048143140400240038006001204cc1410009021e18f80048107116c002407f8902001203ac32d000901962ae800480c32714002405d8e96001202bcbe10009013655b8004808f26e4002404385ee001201fc00705dd00ce29280048063128400240278956001200fc2f3000900264778004800f1224002c01f0116007c3bf8031000a002403a803f0252010c013833d00ea00fc27580330b3a00c415580070155010e00f8033004e0cf403a803f0062046c0028009040a1e7c061821d0562017c3ba8b17055e01b402b810a807f007c013803301061c5a003c1c100ea26a45c289a7092e001c14f80cb08f61902019c01f0fa200c40028075003e00fc38b8099006500fe04680268067007c23e4031803e1b6400080278e9a007e03a80090af20014271803f003e046c021803300ba0134013870b196e1c9c06a804707ea01fc01882b303d62f540de81c5091e01845b8853d0a9e07dc0d3855108b22f0c05a405d8e1a0b4465b8728809b010c026806500ba0282032c04d00ea138c0048033008600fc00f802700fe0acc0db806480c301d40048579000a011c1fa803f02f60182032c083028e08742a981a3144101360198043003e001400481110b161c82019c009000a007c013804d0066010c01f811b05a201743944033808600cc02ec05d099e181202ecccb036900ce392804300ea00fc38482450012138c019801f004e01fc15981b700b9010e0048005003e009c021804d810e1dba021c065009a010c3948cbb05a501960268043001201d4002803f02520cf403280ab818602860a3821d00be0af42a9869d055a2762032c01f000a002408884bf0e7901364ed80430e4900fe026803f0012009c032840515ee1c9a032c04d007e02843648a7914c207644f4404d807e002403a8005004e010c055875b0e161014266804d054e1d7c07a8065050e14ec0a6813a8157010c01f801f01421b8c04186c68143000401fc0330012009c002803f010f03ac04340738516129c135403f807e1b2c022c7250516072a01fc0090272010c019803f008a06dc384824500bb068c10e89fc808b01d4002800909c628540238a3b003e009c50b88df04d209e417587850c860a7c131403f807e1d0c12c825b019e00242bc8075000a138c1fa81230142110c23c859907662b9201fc0d7019e00fa021c07509c60704213803f04a2033c130403f800a002403a84e305a60fd450b801f004e04041748279035a06ca019c757003f00242c9800517da01d2002c01f01160014152874c800b01d402284eb003e022c0d5877f00121b6404787d1007e259c0198a7b0802010c0e08bd916fe0dec0968569000e00145bc862f017d010e39982a90085011600f871701160a8c3a64043850201cc248401f801202ac00f857700860024013876f033e034200fc0430012009c00f875b008a01d400481190b26227428b805d12cd011600f800900861014013875b0ede01140cf81590e4d02e60ec80e904dd010e02180090157164c03a801f09d620a40138517113a259c4b6805d880e02ac02e8c6a815713ac5bf83b514fd017600480bd00e9010e0d58075003e) (ReplayFast.packedGroup 6 0x41c0a8805100da0e5c085821d008601d41b5872a803300640008cb703420d9200cc001001e1c9c045805f0002041c3b78051048e02b2007c001001e050c009c0010019003e00086cd011602dc00080d5000e00361f580ca800f000407d876f08162f6c287805f00da091c112400580020824002800f0e4d001600080030116001c0f984050b262aec26b853304121d6c2bf80d500460014051807f1301001e00080b5020d001600080fb0412087403a8207046a024c1124001808200040028007001a05bc05d400d800a00d2003c007000a000401b4007800206ac00d800580020014003808f0031001e0028001000e06a415280aa800f0a943924005800600140fa8001000e003401c8003000e0ae426f857b011e1ea40098003009614cc17e830316be00f45b181f1066e0f4a009c1f5011e1d5c15580f7043a000c2c78ba5009e3032006c001001a06ac0ad8032801b000401640058002023c00282ab035600340098720801b06ac047800d058e1d5a006c24503560aac056802b003d001600081ab0e0e0b1c3924001800202540228001008e00340024047811a01160008035812a03aa00fc24501f60212006c285003d0006006803502360aac0658401008e000402240478006135c299838717a215542338437013a0f14001822704521712022c0070e8d00d601a800d008e01142df40478006001c3968b690a1e037c2da400d8006011c003800d00de32fc3ab400d800600d42bf853309ae0bf400680470556019a006c0030afe14cc2ed84d7000e0aac39e872d0b26102c55d838b001a0e1c281832b0aaa217431a8229062a02741214047800600d407581110afe14cc26b82fd009a176c2c58047070e2da413a85550dc61c8411f823701aa012c12780d915c223040ea824b05ca222c3c280cc809b000c26b85330afe001c39e872d0d92157c2c98abb181e003457e83870506278c2aa82370e0d011e00382750f5100d604d8034807b000c2ee8567020900d6001874d000e1e7c01e8285074e32fc3e44007800e023c01a8007012a046c00382ab00e2032c001857b0a66135c17e8401031a099c510813116c2119c230855502ca10ca01ac007011e011c00380e901c200d4080810305a9011e0038095009a011c001857f000e27bc065808d0802099c0c6805501e604c451040558e6a1f2402286da809b011c2c780070196099c0c6834a808f1c943a686cb000e011606a80e901961004133818d11320efc0db82dd008e0d2a00fc00302960f6a003c007003d00660d585310ead001e0038019035614c400c800703560aac030804480330064020c04d13b5006600c801f800e007a01bc16f00d2018a00fc21d0442043c1188a8b0722007c1b54019800e06ac016815b055601da009c2b50e2d001e0038073000e006400987568033001c0c9828506a604440a580d3057d004e0c9801305560ad409580e305be010c02d80188027064c298874c800f001c0028013119e002201ac0e101720b6a009c0e101ca002405c80c905b6015a002c007043a004c0028a8a802709d410e800513b1001e08a803c800b0ac40a3805f057a154c035800501dd000e00380db000e000c0098107005205aa001c003034a004e0038003067a01642df801301161c9c05f839d12d210040654013800e000c27b85bf01961004133818d00260cf406380be80271dd4005869d0d12020444c40078006001c458800700060134007c0e5018209ba003c003000e1604007808b0236004c0a28577006a012401b823b0f261c8411e8015057606fc0dc80a90b5e058c62485e90c3a18ac0c4807d012e26c201bc0490b022dcc5838341009215dc02080a700be2acc51d806d006d0106024870d04d20e543c28b5d019200c610e810d0075004e39e8727002604b200cc0fd039d003e00381a50005001e018808b022607cc0038003001e067400c82d100820a64051805510b6029a02ac08b0226035446080f502390106045811303e6067416884ef03ea0284180807b0082216c1a08b730b5e2c1c1ca81b304d2104c0d885fb04be234c1da82dd01a216aa020c079023d0066018800f033a022c08981f30052102c0a18cc701d9003e018808b022607cc0038003010e010403d800f0146015400c80490d9e029a02ac08b022607cc0a880ad049a0294085821d009f0174005400f801e022c19e81ef0142033c180817f1416250a020c0310116044c0f980030052050c36681ef01060c62018c03100061cf427b804f0e4100c600380c5006209d401ec21d00be1dd40ca8249000a0af4077806a8063087402f89d9000a0b7a003c0070412000c19e803101161dbc393840501aa00f43af81090e160a6427a804b024a230405680f50466022201ec00304121c9c045840501aa15e401185930eb60cf402a870b053213c455d80e7007a19bc020807f894a0e6201ec57900460e2c49a8537027a05a401e40558006022c202857903de0284041830104ca01544a14031800e000c018833d09ee0874019802d00fe026415c407f8356082415a402d843a06ac06189d9033200b2019c2090e6608740d5802b0eea03c4016c235055e0a04112802d143500c6003820900fe00c410e8032806306ac10482b5043a030c4ec8199006101fe3998077843a00ac3ba80f10063007c1c88076800f087408b80070006))) (q (q (ReplayFast.packedGroup 4 0x32401d400d800a16440088005000200a42bb801707be0b3c0a7895d002606640cb800b0019004e002814f12ba08b4006c12105ae0f42003c005000200a409640018002003408340018002004400680070e161c9c3ad81510ede0074053400d800e004c00c400780020034000876f02a21c9c003801d004a000c0088001001e00140fa875b09ae15ec2d78b7306822c1c2bb801b04d20cac05683010c2619fc2cd815f052210fc3b380ff1511009600080070ede05443938187000a004400185930a66135c2bb80ad046628740b88554800f00040a880068047037401d4007802200040028007019205340ef401d80020074002401f8062001200cc00102890046000808a801f046c002c00f000a039405740058002000c007805900a601e415c808b02260194367857b000a135c05385af160e2dcc1a081b300360064181839502fe055c224814f059e06bc00884b28037000c58382690c5a16bc0d9821b0892035c17c813e8033000c15c800f06822c1c3678b7304d2196c32a85af0366135c2bd8005072a055c2248785007e086c0d78b5d128e0c1425980c9080214d41fd8a89004a05dc15d82b702ce0e02007c00f000203940d0826e801f000c0008019001e041c0a8805f00a201b400d81df0216087401c80fd005e01d4013401b8002) (ReplayFast.packedGroup 3 0x2440098015001a1f6a00ac03b00061e0c29582cf029e0082009c001005201ec00580910e32003601c82cf0025002e0fa8007000200a40068017080206640cb804104da002c10b80118002012400e802b006e00cc01a8b7304d2004432a8019007d004600d8010801f003c00a404191ce0042002c4a7000900f60a980108077029c008403987be001201bc395002100d6583801080670d0400840318b5e0042001c2fd000500be4a18010805b20fc008402b8af6000a013c00f0311009600780fe804712bc001401d89ae000a00cc3030005005e0028001005215dc003822d002e008c3784017800a0004024811916ba)) (q (ReplayFast.packedGroup 2 0x400e802b07820124048803b000600f429587430856052c010400b8002001c006802900161c843868011005a032400f400d80020074015800b000e01240188091005200340cc8197144208f4054800f11fe058c00a87930fb63124167814f0c3a0084013852b13750036000802900f6007401580070092) (q (ReplayFast.packedGroup 1 0xe006800b0002001c024801d005600dc0188029047a02a400788ff03f2058c0018793189217a430e8611004e027c04b855504020094011802e8007) (ReplayFast.packedGroup 0 0x20014004400180060004014809101f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h14 h22 h27 h28 h44 h56 h58 h60 h64 h86 h89 h93 h94 h95 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have u87 := (R u93 (R u86 (R u85 Z1051 85) 86) 93)
  have u81 := (R u93 (R u86 (R u85 Z1054 85) 86) 93)
  have u117 := (R u93 (R u86 (R u85 Z1058 85) 86) 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z995 u28 28) u148 148),Z2329,Z3384⟩,⟨(R u7 Z314 7),Z1423,(R u57 Z2506 57),Z3753⟩,⟨(R (R Z518 u3 3) u27 27),Z1765,(R (R Z2695 u120 120) u124 124),(R Z3975 u14 14)⟩,⟨Z776,Z2022,(R u57 Z3011 57),(R Z4086 u106 106)⟩⟩,⟨⟨(R u65 Z63 65),(R u86 (R u85 Z1112 85) 86),Z2375,Z3475⟩,⟨(R u7 Z344 7),(R (R (R Z1525 u14 14) u22 22) u29 29),(R Z2588 u122 122),Z3896⟩,⟨Z551,(R (R Z1843 u44 44) u164 164),Z2796,Z3997⟩,⟨Z799,(R u57 Z2070 57),Z3168,Z4106⟩⟩,⟨⟨Z155,(R u56 Z1202 56),Z2408,Z3603⟩,⟨(R u77 (R u65 Z418 65) 77),(R (R Z1654 u94 94) u95 95),Z2641,Z3936⟩,⟨Z596,(R u101 Z1889 101),(R (R (R Z2855 u87 87) u117 117) u120 120),(R Z4035 u27 27)⟩,⟨Z879,Z2170,(R (R Z3232 u64 64) u191 191),Z4128⟩⟩,⟨⟨Z185,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨Z472,Z1724,Z2657,Z3955⟩,⟨(R u7 Z710 7),(R u101 Z1936 101),(R u57 Z2923 57),Z4068⟩,⟨(R Z914 u81 81),Z2258,(R (R Z3315 u120 120) u124 124),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1005,Z2340,Z3412⟩,⟨(R u71 Z319 71),Z1431,Z2541,Z3769⟩,⟨Z523,(R Z1791 u3 3),(R u37 Z2706 37),(R Z3982 u27 27)⟩,⟨(R Z780 u14 14),Z2029,(R u121 Z3038 121),Z4090⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1137 7),(R Z2381 u106 106),Z3495⟩,⟨(R u71 Z366 71),(R (R Z1579 u27 27) u29 29),(R Z2592 u122 122),(R Z3906 u27 27)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1865,(R (R Z2800 u117 117) u120 120),Z4020⟩,⟨Z803,(R u121 Z2102 121),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4112⟩⟩,⟨⟨Z160,(R u86 Z1222 86),Z2415,Z3610⟩,⟨Z440,(R Z1658 u94 94),Z2645,Z3942⟩,⟨(R u93 (R u77 Z631 77) 93),(R u101 Z1898 101),(R u56 Z2863 56),(R Z4039 u27 27)⟩,⟨(R Z887 u22 22),(R (R Z2195 u44 44) u171 171),(R (R Z3236 u64 64) u191 191),(R Z4132 u106 106)⟩⟩,⟨⟨Z284,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2469,Z3666⟩,⟨Z483,Z1729,(R u60 Z2661 60),(R Z3962 u14 14)⟩,⟨(R u7 Z723 7),(R u101 Z1940 101),(R u57 Z2927 57),Z4072⟩,⟨Z924,(R (R Z2273 u106 106) u124 124),Z3319,Z4156⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1019,(R Z2351 u14 14),Z3424⟩,⟨(R u71 Z331 71),(R Z1442 u124 124),Z2557,Z3813⟩,⟨Z535,Z1817,(R u56 Z2754 56),Z3987⟩,⟨Z788,Z2048,(R Z3050 u124 124),Z4094⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1149 7),Z2386,Z3506⟩,⟨(R u71 Z370 71),Z1614,(R Z2615 u179 179),Z3916⟩,⟨Z580,Z1869,(R u56 Z2810 56),Z4024⟩,⟨(R u1 Z819 1),Z2122,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4116⟩⟩,⟨⟨(R Z164 u3 3),(R u57 Z1245 57),Z2430,Z3632⟩,⟨Z454,(R u37 (R u1 Z1677 1) 37),(R u60 Z2649 60),Z3947⟩,⟨(R u93 (R u77 Z644 77) 93),(R u37 Z1907 37),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4043 u27 27)⟩,⟨(R u86 Z903 86),Z2217,(R (R Z3261 u95 95) u125 125),(R Z4138 u106 106)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1340 u94 94) u122 122),Z2485,Z3690⟩,⟨(R Z491 u106 106),Z1737,(R u60 (R u56 Z2665 56) 60),(R Z3967 u14 14)⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z2937 121),Z4078⟩,⟨(R (R Z964 u81 81) u87 87),(R u37 Z2281 37),Z3325,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u86 (R u85 Z1105 85) 86),Z2365,Z3469⟩,⟨(R u7 Z340 7),(R Z1446 u124 124),(R (R Z2565 u58 58) u178 178),Z3823⟩,⟨Z545,Z1830,(R u56 Z2765 56),Z3991⟩,⟨Z795,(R Z2060 u120 120),(R u57 Z3116 57),Z4102⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z1191 56),Z2394,Z3598⟩,⟨(R u1 Z395 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2626,Z3924⟩,⟨Z592,(R u37 Z1879 37),Z2817,Z4028⟩,⟨Z866,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3211,Z4120⟩⟩,⟨⟨Z181,Z1296,Z2437,Z3644⟩,⟨(R Z461 u14 14),(R u101 (R u65 Z1703 65) 101),(R u56 Z2653 56),(R Z3951 u106 106)⟩,⟨(R u77 Z685 77),(R u37 Z1913 37),(R u57 Z2919 57),(R Z4049 u27 27)⟩,⟨(R u86 Z907 86),Z2221,Z3300,Z4142⟩⟩,⟨⟨(R u86 Z293 86),(R Z1391 u89 89),(R u57 Z2493 57),Z3745⟩,⟨Z497,Z1757,Z2677,(R (R Z3971 u14 14) u106 106)⟩,⟨Z764,(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3000 57) 60),Z4082⟩,⟨Z976,(R u101 (R u77 Z2311 77) 101),Z3352,Z976⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z996 u28 28) u148 148),Z2330,Z3385⟩,⟨(R u7 Z315 7),Z1425,Z2511,Z3754⟩,⟨(R (R Z519 u3 3) u27 27),Z1773,(R (R Z2698 u120 120) u124 124),(R Z3978 u14 14)⟩,⟨Z777,(R u56 Z2023 56),(R u57 Z3013 57),Z4087⟩⟩,⟨⟨(R u65 Z64 65),(R u86 Z1118 86),(R Z2376 u106 106),Z3488⟩,⟨(R u71 Z361 71),Z1562,(R Z2589 u122 122),(R Z3898 u14 14)⟩,⟨Z557,(R (R Z1844 u44 44) u164 164),(R u86 Z2797 86),Z3998⟩,⟨Z800,(R u57 Z2074 57),Z3178,Z4107⟩⟩,⟨⟨Z157,(R Z1203 u22 22),Z2409,Z3604⟩,⟨(R u65 Z422 65),(R (R Z1655 u94 94) u95 95),Z2642,Z3938⟩,⟨Z597,(R u101 Z1890 101),(R (R (R Z2856 u87 87) u117 117) u120 120),(R Z4036 u27 27)⟩,⟨Z880,(R (R Z2191 u44 44) u171 171),(R (R Z3233 u64 64) u191 191),Z4129⟩⟩,⟨⟨Z186,(R (R Z1313 u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨Z477,Z1726,(R u60 (R u56 Z2658 56) 60),Z3958⟩,⟨(R u7 Z713 7),(R u101 Z1937 101),(R u57 Z2924 57),Z4069⟩,⟨Z917,Z2267,(R (R Z3316 u120 120) u124 124),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1014,Z2341,Z3413⟩,⟨(R u71 Z320 71),Z1432,Z2547,Z3774⟩,⟨Z525,Z1799,(R u37 Z2712 37),Z3984⟩,⟨(R Z782 u14 14),(R u56 Z2030 56),(R u121 Z3039 121),Z4091⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1139 7),Z2382,Z3500⟩,⟨(R u71 Z367 71),Z1606,(R Z2593 u122 122),Z3910⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1866,Z2806,Z4021⟩,⟨Z804,(R u121 Z2106 121),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4113⟩⟩,⟨⟨Z161,Z1225,Z2418,Z3611⟩,⟨Z443,Z1659,Z2646,(R Z3943 u27 27)⟩,⟨(R u93 (R u77 Z635 77) 93),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u56 Z2869 56),(R Z4040 u27 27)⟩,⟨(R Z889 u22 22),Z2198,Z3243,(R Z4133 u106 106)⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2473,Z3668⟩,⟨(R Z488 u106 106),Z1732,(R u60 Z2662 60),(R (R Z3963 u14 14) u27 27)⟩,⟨(R u7 Z725 7),Z1957,(R u57 Z2928 57),Z4073⟩,⟨(R (R Z938 u3 3) u27 27),(R (R Z2275 u106 106) u124 124),Z3321,Z4157⟩⟩⟩,⟨⟨⟨Z35,Z1020,(R Z2353 u14 14),Z3425⟩,⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z1443 u124 124),Z2560,Z3816⟩,⟨Z538,Z1818,(R u56 Z2755 56),Z3988⟩,⟨Z790,Z2050,(R u57 Z3106 57),Z4099⟩⟩,⟨⟨Z87,Z1182,Z2388,Z3545⟩,⟨Z386,Z1620,(R Z2616 u179 179),Z3919⟩,⟨Z581,Z1870,(R u56 Z2811 56),(R Z4025 u106 106)⟩,⟨(R u1 Z821 1),Z2126,(R (R (R Z3207 u94 94) u122 122) u125 125),Z4117⟩⟩,⟨⟨Z178,(R (R Z1256 u27 27) u29 29),Z2432,Z3633⟩,⟨Z455,(R u37 (R u1 Z1678 1) 37),Z2650,Z3948⟩,⟨(R u77 (R Z647 u69 69) 77),(R u37 Z1908 37),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4044 u27 27)⟩,⟨Z904,Z2218,(R (R Z3263 u95 95) u125 125),(R Z4139 u106 106)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z1388 u89 89) u95 95),Z2486,Z3691⟩,⟨(R Z492 u106 106),Z1750,(R u56 Z2666 56),(R Z3968 u14 14)⟩,⟨(R u77 (R u71 Z742 71) 77),(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121),Z4079⟩,⟨(R (R Z966 u81 81) u87 87),(R u37 Z2287 37),Z3327,(R (R Z966 u81 81) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u86 (R u85 Z1106 85) 86),Z2369,Z3470⟩,⟨(R u7 Z341 7),Z1513,(R (R Z2567 u58 58) u178 178),Z3854⟩,⟨Z546,Z1831,(R u56 Z2767 56),Z3992⟩,⟨Z796,(R Z2061 u120 120),(R u57 Z3117 57),Z4103⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1199,Z2401,Z3599⟩,⟨(R u1 Z401 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2627,Z3926⟩,⟨Z593,(R u37 Z1880 37),Z2821,Z4029⟩,⟨Z868,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3225,Z4121⟩⟩,⟨⟨Z182,Z1305,Z2439,Z3645⟩,⟨(R Z462 u14 14),(R u101 (R u65 Z1704 65) 101),(R u56 Z2654 56),Z3952⟩,⟨(R u77 Z687 77),(R u101 Z1932 101),(R u57 Z2920 57),Z4065⟩,⟨(R u86 Z908 86),Z2222,Z3306,Z4145⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1393 u89 89) u95 95),(R u57 Z2497 57),Z3746⟩,⟨Z500,(R Z1759 u106 106),Z2683,(R Z3972 u14 14)⟩,⟨Z765,(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3001 57) 60),Z4083⟩,⟨Z982,(R u101 Z2313 101),Z3353,Z982⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z998,Z2332,Z3386⟩,⟨(R u7 Z316 7),Z1426,(R u121 Z2516 121),Z3756⟩,⟨Z520,(R Z1787 u3 3),(R (R Z2699 u120 120) u124 124),(R Z3979 u14 14)⟩,⟨Z778,(R u56 Z2025 56),(R u121 Z3036 121),Z4088⟩⟩,⟨⟨(R u65 Z65 65),(R (R u86 Z1128 86) u94 94),(R Z2378 u106 106),Z3489⟩,⟨(R u71 Z363 71),Z1563,Z2590,Z3900⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1858,(R u86 Z2798 86),(R Z4017 u27 27)⟩,⟨Z801,(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4108⟩⟩,⟨⟨Z158,(R u86 Z1219 86),Z2411,Z3608⟩,⟨(R u77 (R u65 Z424 65) 77),(R (R Z1656 u94 94) u95 95),Z2643,(R Z3939 u14 14)⟩,⟨Z598,(R u101 Z1891 101),(R u56 Z2860 56),(R Z4037 u27 27)⟩,⟨Z884,(R (R Z2193 u44 44) u171 171),(R (R Z3234 u64 64) u191 191),Z4130⟩⟩,⟨⟨Z187,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨Z478,Z1727,(R u56 Z2659 56),Z3959⟩,⟨(R u7 Z714 7),(R u101 Z1938 101),(R u57 Z2925 57),(R Z4070 u106 106)⟩,⟨Z918,(R (R Z2270 u106 106) u124 124),Z3317,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1017,Z2343,Z3415⟩,⟨(R u71 Z322 71),Z1434,Z2548,Z3810⟩,⟨Z526,Z1813,(R (R Z2722 u21 21) u181 181),Z3985⟩,⟨Z785,(R u56 Z2031 56),(R u121 Z3040 121),Z4092⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1146 7),Z2383,Z3501⟩,⟨(R u71 Z368 71),Z1608,Z2594,Z3913⟩,⟨Z576,Z1867,(R u56 Z2807 56),Z4022⟩,⟨Z806,(R u121 Z2109 121),Z3198,(R Z4114 u106 106)⟩⟩,⟨⟨(R Z162 u3 3),(R (R Z1233 u87 87) u120 120),Z2420,Z3612⟩,⟨Z444,(R u37 (R u1 Z1666 1) 37),Z2647,Z3945⟩,⟨(R u93 (R u77 Z637 77) 93),Z1905,(R u56 Z2875 56),(R (R Z4041 u27 27) u106 106)⟩,⟨(R u86 Z901 86),Z2203,(R (R Z3259 u95 95) u125 125),(R Z4134 u106 106)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1338 u89 89) u122 122),Z2483,Z3670⟩,⟨(R Z489 u106 106),Z1734,Z2663,(R Z3965 u14 14)⟩,⟨(R u77 (R u71 Z733 71) 77),Z1958,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4074⟩,⟨(R (R Z943 u3 3) u27 27),Z2276,Z3322,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1022,Z2358,Z3427⟩,⟨Z334,(R Z1444 u124 124),(R (R Z2562 u58 58) u178 178),Z3818⟩,⟨Z540,Z1819,Z2758,Z3989⟩,⟨Z791,Z2052,(R u57 Z3110 57),Z4100⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1187,Z2389,Z3546⟩,⟨Z387,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2618 u179 179),Z3920⟩,⟨Z588,(R u37 Z1873 37),(R u56 Z2813 56),Z4026⟩,⟨(R u1 Z825 1),Z2135,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4118⟩⟩,⟨⟨Z179,Z1288,Z2434,Z3635⟩,⟨Z456,(R u101 (R u65 Z1692 65) 101),Z2651,Z3949⟩,⟨(R u77 Z679 77),(R u37 Z1910 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4045 u27 27)⟩,⟨Z905,Z2219,Z3293,Z4140⟩⟩,⟨⟨Z291,(R (R Z1389 u89 89) u95 95),Z2488,Z3692⟩,⟨Z493,Z1751,(R u60 Z2667 60),(R Z3969 u14 14)⟩,⟨(R u77 (R u71 Z746 71) 77),(R u37 (R u7 Z1974 7) 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4080⟩,⟨Z970,(R (R Z2299 u13 13) u173 173),Z3328,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u86 (R u85 Z1108 85) 86),Z2370,Z3471⟩,⟨(R u7 Z342 7),(R (R (R Z1521 u14 14) u22 22) u29 29),Z2573,Z3866⟩,⟨Z547,(R (R Z1839 u44 44) u164 164),Z2770,Z3993⟩,⟨Z797,Z2064,Z3158,Z4104⟩⟩,⟨⟨Z141,(R u56 Z1200 56),Z2404,Z3601⟩,⟨(R (R Z410 u13 13) u137 137),Z1650,Z2633,Z3928⟩,⟨Z594,(R u37 Z1885 37),Z2824,Z4032⟩,⟨Z873,(R (R Z2142 u58 58) u170 170),Z3227,Z4122⟩⟩,⟨⟨Z183,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2444,Z3647⟩,⟨Z467,Z1712,(R u60 Z2655 60),Z3953⟩,⟨(R Z704 u94 94),(R u101 Z1933 101),(R u57 Z2921 57),Z4066⟩,⟨(R u86 Z909 86),Z2254,(R (R Z3311 u120 120) u124 124),Z4146⟩⟩,⟨⟨(R u7 Z305 7),Z1421,(R u57 Z2499 57),Z3747⟩,⟨Z506,(R Z1760 u106 106),Z2689,(R Z3973 u14 14)⟩,⟨Z768,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3002 57) 60),Z4084⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 (R u77 Z2317 77) 101),Z3359,(R (R Z992 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1001,Z2335,Z3390⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1428,(R (R Z2537 u81 81) u117 117),Z3757⟩,⟨Z522,(R Z1788 u3 3),(R u37 Z2703 37),Z3981⟩,⟨(R Z779 u14 14),(R u56 Z2028 56),(R u121 Z3037 121),Z4089⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1135 7),(R Z2380 u106 106),Z3491⟩,⟨(R u71 Z365 71),(R (R Z1574 u27 27) u29 29),(R Z2591 u122 122),Z3904⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1861,(R u86 Z2799 86),Z4019⟩,⟨Z802,(R u57 Z2080 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4109⟩⟩,⟨⟨Z159,(R u86 Z1220 86),Z2414,Z3609⟩,⟨(R u77 (R u65 Z431 65) 77),(R Z1657 u95 95),Z2644,Z3940⟩,⟨(R u93 (R u77 Z628 77) 93),(R u101 Z1895 101),(R u56 Z2862 56),(R Z4038 u27 27)⟩,⟨(R Z885 u22 22),(R (R Z2194 u44 44) u171 171),(R (R Z3235 u64 64) u191 191),Z4131⟩⟩,⟨⟨Z189,Z1328,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨Z480,Z1728,(R u56 Z2660 56),(R Z3960 u14 14)⟩,⟨(R u7 Z722 7),(R u101 Z1939 101),(R u57 Z2926 57),Z4071⟩,⟨Z921,(R (R Z2272 u106 106) u124 124),Z3318,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1018,Z2346,Z3422⟩,⟨(R u71 Z327 71),Z1437,Z2551,Z3811⟩,⟨Z529,Z1814,Z2753,Z3986⟩,⟨Z787,Z2033,(R u121 Z3041 121),Z4093⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1148 7),Z2385,Z3505⟩,⟨(R u71 Z369 71),Z1609,Z2613,Z3914⟩,⟨Z579,Z1868,(R u56 Z2808 56),Z4023⟩,⟨(R u1 Z814 1),(R Z2112 u106 106),(R (R Z3205 u122 122) u125 125),(R Z4115 u106 106)⟩⟩,⟨⟨(R Z163 u3 3),(R u57 Z1244 57),Z2427,Z3613⟩,⟨Z450,(R u37 (R u1 Z1672 1) 37),(R u56 Z2648 56),Z3946⟩,⟨(R u93 (R u77 Z641 77) 93),(R u37 Z1906 37),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4042 u27 27)⟩,⟨(R u86 Z902 86),Z2214,(R (R Z3260 u95 95) u125 125),(R Z4135 u106 106)⟩⟩,⟨⟨Z288,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2484,Z3689⟩,⟨(R Z490 u106 106),Z1735,(R u60 (R u56 Z2664 56) 60),(R Z3966 u14 14)⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z2936 121),Z4077⟩,⟨Z952,(R u37 Z2278 37),Z3324,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u86 (R u85 Z1103 85) 86),Z2359,Z3430⟩,⟨(R u7 Z339 7),(R Z1445 u124 124),(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨Z541,Z1822,(R u56 Z2764 56),(R Z3990 u106 106)⟩,⟨Z794,Z2055,(R u57 Z3111 57),Z4101⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1189 56),Z2392,Z3557⟩,⟨(R u1 Z389 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2619 u179 179),(R Z3922 u106 106)⟩,⟨Z591,(R u37 Z1874 37),(R u56 Z2815 56),Z4027⟩,⟨Z864,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3210 u94 94) u122 122),Z4119⟩⟩,⟨⟨Z180,Z1293,Z2435,Z3641⟩,⟨Z460,(R u101 (R u65 Z1698 65) 101),(R u60 (R u56 Z2652 56) 60),Z3950⟩,⟨(R u77 Z682 77),(R u37 Z1911 37),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4048 u27 27)⟩,⟨Z906,Z2220,Z3294,Z4141⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z1390 u89 89) u95 95),(R u57 Z2490 57),Z3742⟩,⟨Z494,Z1754,Z2676,(R Z3970 u14 14)⟩,⟨Z758,(R u101 (R u71 Z1988 71) 101),Z2999,Z4081⟩,⟨Z971,(R u101 Z2304 101),Z3351,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u86 (R u85 Z1109 85) 86),Z2371,Z3472⟩,⟨(R u7 Z343 7),(R (R (R Z1524 u14 14) u22 22) u29 29),Z2579,Z3868⟩,⟨Z548,(R (R Z1842 u44 44) u164 164),(R Z2778 u22 22),Z3994⟩,⟨Z798,(R u57 Z2067 57),Z3167,(R Z4105 u106 106)⟩⟩,⟨⟨Z152,(R u56 Z1201 56),Z2406,Z3602⟩,⟨(R u65 Z415 65),(R (R Z1653 u94 94) u95 95),Z2639,Z3930⟩,⟨Z595,(R u37 (R Z1888 u5 5) 37),Z2832,Z4033⟩,⟨Z878,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3231,Z4123⟩⟩,⟨⟨Z184,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2450,Z3649⟩,⟨Z469,Z1723,(R u60 Z2656 60),Z3954⟩,⟨Z705,(R u101 Z1934 101),(R u57 Z2922 57),Z4067⟩,⟨Z910,Z2256,(R (R Z3312 u120 120) u124 124),Z4147⟩⟩,⟨⟨(R u7 Z306 7),Z1422,(R u57 Z2503 57),Z3752⟩,⟨(R (R Z514 u3 3) u27 27),(R Z1763 u106 106),(R (R Z2694 u120 120) u124 124),(R Z3974 u14 14)⟩,⟨Z775,Z2011,(R u57 Z3010 57),(R Z4085 u106 106)⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 (R u77 Z2320 77) 101),Z3382,(R (R Z994 u28 28) u148 148)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
