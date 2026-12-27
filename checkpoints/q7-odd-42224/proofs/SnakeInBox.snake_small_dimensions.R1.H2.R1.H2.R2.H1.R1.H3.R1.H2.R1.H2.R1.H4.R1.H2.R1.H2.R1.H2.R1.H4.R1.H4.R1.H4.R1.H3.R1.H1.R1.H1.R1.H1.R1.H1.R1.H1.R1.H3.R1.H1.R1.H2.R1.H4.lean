import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659824472116) (lf 155653) (lf 155653)) (lf 55528357404707) (lf 15906480269) (lf 138555109933248)) (node (node (lf 1302673) (lf 14362001487) (lf 1302673) (lf 1302673)) (lf 130304812916909) (lf 122060556427418) (lf 3440941)) (node (lf 7822122132367603810436) (lf 1396149973036613654) (lf 13134568226422339960868) (lf 3342691)) (node (lf 51129237020685) (lf 1441187619047604256) (lf 7449960495) (lf 1835015))) (node (node (node (lf 1409392645) (lf 126456051843126) (lf 1409392645) (lf 1409392645)) (lf 12148056197) (lf 6107603027) (lf 3383707)) (node (node (lf 11879456909) (lf 126458065109076) (lf 11879456909) (lf 11879456909)) (lf 7449600047) (lf 139103053766813) (lf 3359035)) (node (lf 118208171548823) (lf 103916399665325) (lf 130857454854310) (lf 3375473)) (node (lf 4228112411) (lf 1613893) (lf 7449747505) (lf 10201096216))) (node (node (node (lf 188423) (lf 139650460008506) (lf 188423) (lf 188423)) (lf 15503646887) (lf 120960574849172) (lf 3211543)) (node (node (lf 29138736029715) (lf 16644866148) (lf 29138736029715) (lf 29138736029715)) (lf 3288702993) (lf 12913148743045081579550) (lf 3424585)) (node (lf 1261025489527668744) (lf 9298010295745849426076) (lf 7315742763) (lf 3391869)) (node (lf 35736342700049) (lf 1630279) (lf 8389615675) (lf 13087506460))) (node (node (node (lf 1155085) (lf 14228676692) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 136904298930391) (lf 3522845)) (node (lf 99516071190675) (lf 1532067) (lf 15101272225) (lf 3539285)) (node (lf 50031738707987) (lf 69823216672799) (lf 8389500973) (lf 11543085063)) (node (lf 106113677861009) (lf 1925325) (lf 1720444884832075838) (lf 13892943916)))) (node (node (node (node (lf 1204357) (lf 16644472884) (lf 1204357) (lf 1204357)) (lf 55528357404677) (lf 778319) (lf 3227907)) (node (node (lf 1695919) (lf 15302516836) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 68725718605853) (lf 3375413)) (node (lf 30238247673875) (lf 104465886920854) (lf 1062977070777794724) (lf 3457381)) (node (lf 88521223348365) (lf 1441187619047604256) (lf 69826438324327) (lf 15435874311))) (node (node (node (lf 9463472261) (lf 105565599039546) (lf 9463472261) (lf 9463472261)) (lf 125906229502117) (lf 1744981) (lf 3178765)) (node (node (lf 1204243) (lf 15034138710) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 123709890863261) (lf 3277119)) (node (lf 6715326495144419672198) (lf 139100906021037) (lf 1908841) (lf 3482023)) (node (lf 6375858207) (lf 5704818693) (lf 1657385143260282928) (lf 116558433779736))) (node (node (node (lf 1237127) (lf 13893107776) (lf 1237127) (lf 1237127)) (lf 15637815461) (lf 1540282755446358086) (lf 3375385)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 12953460911) (lf 140202833862871) (lf 3195211)) (node (lf 119307280507017) (lf 35738356244511) (lf 16040960235) (lf 3506557)) (node (lf 88521357631641) (lf 1035941177349128326) (lf 2072701) (lf 15033663516))) (node (node (node (lf 9887797112474236461060) (lf 15301640259) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167055019) (lf 123709622493337) (lf 3227941)) (node (lf 117110136283283) (lf 20669964308) (lf 6778806307) (lf 3473751)) (node (lf 102814874558611) (lf 106115691405471) (lf 139104127639781) (lf 12214255623)) (node (lf 8264866511433774596240) (lf 1053962173398220994) (lf 140203706269886) (lf 126455380754476)))) (node (node (node (node (lf 1335431) (lf 105565330604086) (lf 1335431) (lf 1335431)) (lf 11611185315) (lf 1827023) (lf 3318163)) (node (node (lf 2214731789) (lf 2031823) (lf 2214731789) (lf 2214731789)) (lf 8707709976289488437388) (lf 68725718491165) (lf 3506485)) (node (lf 47832447000599) (lf 1414197357163397146) (lf 1892455) (lf 3408231)) (node (lf 8117414157133615939724) (lf 12953559201) (lf 131407411994799) (lf 16912449543))) (node (node (node (lf 10000375941) (lf 13893058618) (lf 10000375941) (lf 10000375941)) (lf 56628540137507) (lf 1531270608053633044) (lf 3244303)) (node (node (lf 10109185061857406386195) (lf 138552827412566) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 16040452263) (lf 139103053717661) (lf 3440961)) (node (lf 18143619768341) (lf 139101174472885) (lf 860261) (lf 3473779)) (node (lf 10671579287) (lf 125908377247941) (lf 1007699) (lf 126454038577176))) (node (node (node (lf 1677795333) (lf 125357211287616) (lf 1677795333) (lf 1677795333)) (lf 1044931881714614408) (lf 122060287959238) (lf 3490073)) (node (node (lf 46730922074117) (lf 139654889193596) (lf 46730922074117) (lf 46730922074117)) (lf 864788446912544912) (lf 15101321437) (lf 3342667)) (node (lf 972865490711134356) (lf 69823350956087) (lf 7315742821) (lf 3408255)) (node (lf 123705863954585) (lf 12101532530699875680264) (lf 1711436586065690716) (lf 138548935098396))) (node (node (node (lf 95118293082253) (lf 2031683) (lf 95118293082253) (lf 95118293082253)) (lf 59926672416811) (lf 6376104027) (lf 3260711)) (node (lf 99516071190661) (lf 12685058213) (lf 1876069) (lf 3277149)) (node (lf 837756402579759250) (lf 140200686117039) (lf 139104127590573) (lf 12885426183)) (node (lf 6644080675) (lf 7315628109) (lf 17114800353) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 5436448785) (lf 3449251)) (node (node (lf 3288604689) (lf 17047347326) (lf 3288604689) (lf 3288604689)) (lf 4228243499) (lf 123709890978005) (lf 3424567)) (node (lf 84023517438318590189256710) (lf 855787295844155546) (lf 13208364209916567371814) (lf 3539303)) (node (lf 2214846487) (lf 680003) (lf 7449976937) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 125356808634426) (lf 13221666949) (lf 13221666949)) (lf 12282290339) (lf 121510330671253) (lf 3490065)) (node (node (lf 10403111059) (lf 2031840) (lf 10403111059) (lf 10403111059)) (lf 3288719405) (lf 9298167940976408625308) (lf 3547567)) (node (lf 10330320810210796666888) (lf 139100905971885) (lf 16712016101) (lf 3449251)) (node (lf 35736342749213) (lf 1026937276964839618) (lf 16712007896) (lf 94568469331996))) (node (node (node (lf 9731907717) (lf 139650862661696) (lf 9731907717) (lf 9731907717)) (lf 1400875) (lf 122060220711062) (lf 3244315)) (node (lf 46732801187861) (lf 1482899) (lf 123709890961569) (lf 3391829)) (node (lf 1269787) (lf 69823216705591) (lf 8389501029) (lf 3539327)) (node (lf 123705863938201) (lf 12175328519692063703106) (lf 16980353213) (lf 102266124582956))) (node (node (node (lf 918820095555379332) (lf 17046683715) (lf 918820095555379332) (lf 918820095555379332)) (lf 11068532857727317475340) (lf 6376087579) (lf 3244331)) (node (lf 117108525670533) (lf 170428463505446) (lf 13134568226422340206660) (lf 3293535)) (node (lf 18143888236565) (lf 7084410014100092207262) (lf 1135037413930401964) (lf 1695879)) (node (lf 11208532131) (lf 15906480325) (lf 16980582593) (lf 13087703092))))) (node (node (node (node (node (lf 286739) (lf 15033860148) (lf 286739) (lf 286739)) (lf 55528894275619) (lf 1695823) (lf 3162371)) (node (node (lf 1433745) (lf 1835087) (lf 1433745) (lf 1433745)) (lf 103915460010125) (lf 1810525) (lf 3457325)) (node (lf 7822230218758660702340) (lf 12819292327) (lf 130307766132933) (lf 3375461)) (node (lf 10478164982626875818004) (lf 175926223028272) (lf 8523735143) (lf 1835143))) (node (node (node (lf 4630618117) (lf 16644489270) (lf 4630618117) (lf 4630618117)) (lf 15369412773) (lf 5704933395) (lf 3178761)) (node (node (lf 11879456905) (lf 16644735060) (lf 11879456905) (lf 11879456905)) (lf 11879702699) (lf 123709890928845) (lf 3391803)) (node (lf 118209782161559) (lf 103916399665309) (lf 127558852591782) (lf 3408241)) (node (lf 6375596059) (lf 5704884293) (lf 1657385143260479568) (lf 13087473688))) (node (node (node (lf 319495) (lf 12885450816) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 990910679573102740) (lf 3227927)) (node (node (lf 46730922074131) (lf 138553766936676) (lf 46730922074131) (lf 46730922074131)) (lf 4362477585) (lf 12913288357382577569822) (lf 3457353)) (node (lf 119307280507029) (lf 1564735) (lf 7449960491) (lf 3416479)) (node (lf 10625473221738958618640) (lf 6912925767) (lf 8523833451) (lf 13892812828))) (node (node (node (lf 24740957921293) (lf 14362001475) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318601250) (lf 123709622509721) (lf 3178785)) (node (lf 117108257235091) (lf 1532051) (lf 8302034753247350751392) (lf 3359063)) (node (lf 10404368998033204142098) (lf 96114251522628260181950494) (lf 68726792429645) (lf 11543830572)) (node (lf 123705863905425) (lf 1794243) (lf 1720444884831944766) (lf 116559775957036)))) (node (node (node (node (lf 1335429) (lf 138550545711156) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 909391) (lf 3252619)) (node (node (lf 927837191354318982) (lf 15435874383) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707655931444491223180) (lf 68725718556749) (lf 3391797)) (node (lf 47830433718291) (lf 1531963) (lf 127558718357668) (lf 3506533)) (node (lf 6936696433977169445004) (lf 175926222913568) (lf 69826438291503) (lf 15436144742))) (node (node (node (lf 10000343173) (lf 12482797626) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 51132995624981) (lf 3195149)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 139103322218653) (lf 3350935)) (node (lf 7895918115861830975622) (lf 139100906021021) (lf 7047274597) (lf 3359091)) (node (lf 10805829787) (lf 6778560517) (lf 1657385142991847472) (lf 117657945423896))) (node (node (node (lf 1368199) (lf 116561118134336) (lf 1368199) (lf 1368199)) (lf 15637717129) (lf 1540282755446358038) (lf 3408153)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 123710025162911) (lf 3244363)) (node (lf 119307280490633) (lf 69823350956091) (lf 15906726059) (lf 3539325)) (node (lf 106113677910173) (lf 5436399625) (lf 1711436586065690716) (lf 125354795368476))) (node (node (node (lf 9887797121271134789636) (lf 15302418532) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1053944579064422562) (lf 136903762026649) (lf 3309861)) (node (lf 86321931657349) (lf 169328347742228) (lf 7181492323) (lf 3490135)) (node (lf 120407060603027) (lf 106115691372719) (lf 130307900350637) (lf 12214919222)) (node (lf 1335331) (lf 1679437) (lf 17114833145) (lf 16644407340)))) (node (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (lf 12148056227) (lf 1958095) (lf 3326211)) (node (node (lf 2214731785) (lf 16912449615) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 12839352759550854397980) (lf 3522869)) (node (lf 47832446984211) (lf 11585104751532957843482) (lf 61029942616103) (lf 3424615)) (node (lf 8117414155484147122316) (lf 869299194305052832) (lf 140203773452463) (lf 16912539772))) (node (node (node (lf 11074117765) (lf 116560715481146) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 12544200348022960848916) (lf 3260687)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 139103053652125) (lf 3473729)) (node (lf 18143619768329) (lf 106115557073053) (lf 136904835916005) (lf 3506547)) (node (lf 12819095707) (lf 117111747289221) (lf 811091) (lf 16644243480))) (node (node (node (lf 1677860873) (lf 126456722931776) (lf 1677860873) (lf 1677860873)) (lf 127554490237064) (lf 122060287959190) (lf 3522841)) (node (lf 46732801155093) (lf 1499317) (lf 123710025212065) (lf 3440973)) (node (lf 972861642219094152) (lf 69823350956079) (lf 8389501035) (lf 3441023)) (node (lf 123708011454623) (lf 1477237857080344584) (lf 1711436586065690716) (lf 139648446742556))) (node (node (node (lf 95118293049477) (lf 2031811) (lf 95118293049477) (lf 95118293049477)) (lf 11068262641749675245580) (lf 8255152219) (lf 3309863)) (node (lf 117108257235077) (lf 12685058197) (lf 59930162520101) (lf 3342685)) (node (lf 981871590655615122) (lf 140200686117023) (lf 130307497500845) (lf 12886007872)) (node (lf 2886000675) (lf 6241755149) (lf 17114800321) (lf 102266661453876)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 12148121765) (lf 663569) (lf 3482023)) (node (node (lf 5436088337) (lf 117661971955796) (lf 5436088337) (lf 5436088337)) (lf 7449468971) (lf 123709890977949) (lf 3473719)) (node (lf 100615582834835) (lf 106115557187765) (lf 13208337187768711561254) (lf 3457387)) (node (lf 4228128799) (lf 811075) (lf 7449976913) (lf 100065759117336))) (node (node (node (lf 13221798021) (lf 126456320278586) (lf 13221798021) (lf 13221798021)) (lf 15503515811) (lf 120960776315076) (lf 3358995)) (node (node (lf 1237139) (lf 16913268860) (lf 1237139) (lf 1237139)) (lf 4362477615) (lf 1826911) (lf 3227975)) (node (lf 1261025489527685140) (lf 139100905971869) (lf 136355080093924) (lf 3187075)) (node (lf 35736342749209) (lf 954875284410613892) (lf 8523849851) (lf 100066027552796))) (node (node (node (lf 10268778629) (lf 1695811) (lf 10268778629) (lf 10268778629)) (lf 32438747504683) (lf 123709622509781) (lf 3277083)) (node (lf 46732801122309) (lf 1532087) (lf 15101305041) (lf 3424597)) (node (lf 32437673631771) (lf 69823216705583) (lf 7315693645) (lf 10200743943)) (node (lf 106113677893777) (lf 1695949) (lf 139104060407996) (lf 105564659515436))) (node (node (node (lf 918828891648401540) (lf 17047249022) (lf 918828891648401540) (lf 918828891648401540)) (lf 11068532859376786243596) (lf 6107586587) (lf 3309867)) (node (lf 117110136348821) (lf 170428463505430) (lf 13134568226422340206628) (lf 3318163)) (node (lf 18143888236557) (lf 9371810785588751483038) (lf 1957999) (lf 14227767303)) (node (lf 11476983971) (lf 13758931085) (lf 16980385985) (lf 12080242740))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338053) (lf 663631) (lf 3187075)) (node (node (lf 1433759) (lf 1835215) (lf 1433759) (lf 1433759)) (lf 130304812884109) (lf 68725718605909) (lf 3522861)) (node (lf 7822230220957683957892) (lf 12819292311) (lf 129757943210180) (lf 3391845)) (node (lf 10478164982626875768844) (lf 175926223028256) (lf 7449927727) (lf 15301640199))) (node (node (node (lf 2483200005) (lf 138550679928886) (lf 2483200005) (lf 2483200005)) (lf 15369281669) (lf 6107619411) (lf 3211529)) (node (node (lf 11879587985) (lf 138552693194836) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 139103322218709) (lf 3440955)) (node (lf 118209782145171) (lf 139100906021045) (lf 1071984270166769830) (lf 3441009)) (node (lf 4228112407) (lf 6778626117) (lf 1657385143260479536) (lf 10201194520))) (node (node (node (lf 581639) (lf 13087801408) (lf 581639) (lf 581639)) (lf 11208532105) (lf 1761367) (lf 3277079)) (node (node (lf 29139004465171) (lf 139653278580836) (lf 29139004465171) (lf 29139004465171)) (lf 11215908654132681342992) (lf 123710025195735) (lf 3490121)) (node (lf 88520954929289) (lf 35738356244535) (lf 7181459499) (lf 3441021)) (node (lf 10625612834976808796176) (lf 98531217821735768159698950) (lf 8523833435) (lf 116558702215196))) (node (node (node (lf 24740957888517) (lf 1835075) (lf 24740957888517) (lf 24740957888517)) (lf 102816082665643) (lf 136903762043033) (lf 3277089)) (node (lf 99516339626131) (lf 1482805) (lf 6913040483) (lf 3408215)) (node (lf 10404369013426501156891) (lf 106115691405495) (lf 68726792429613) (lf 12080021511)) (node (lf 123708011454617) (lf 1925315) (lf 1720444884026638398) (lf 15033794604)))) (node (node (node (node (lf 1597573) (lf 139650057355316) (lf 1597573) (lf 1597573)) (lf 10773132750418740527108) (lf 1712335) (lf 3285391)) (node (node (lf 1187857) (lf 15436734566) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 51132995575837) (lf 3424565)) (node (lf 30238650343447) (lf 1414197357364863018) (lf 129757741613220) (lf 3539301)) (node (lf 8117288054694580748428) (lf 12953575613) (lf 110621361574202983892762670) (lf 2031623))) (node (node (node (lf 11074084997) (lf 13087752250) (lf 11074084997) (lf 11074084997)) (lf 8412526040113556504708) (lf 1531274456545771588) (lf 3162383)) (node (node (lf 1812111379) (lf 126458199326806) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 139103053717709) (lf 3375425)) (node (lf 7896026205551422750854) (lf 106115557138605) (lf 7047274597) (lf 3391859)) (node (lf 10805829783) (lf 55531042086981) (lf 1657384043480219696) (lf 15033630744))) (node (node (node (lf 1630343) (lf 117660629778496) (lf 1630343) (lf 1630343)) (lf 96768164659336) (lf 1540278906820018198) (lf 3424537)) (node (node (lf 46731190542357) (lf 16913465468) (lf 46731190542357) (lf 46731190542357)) (lf 11879686289) (lf 140202833862815) (lf 3260747)) (node (lf 119307817394313) (lf 35738356211759) (lf 130857723322538) (lf 3359103)) (node (lf 123705863954589) (lf 1477237857751449668) (lf 208915598884972) (lf 126454307012636))) (node (node (node (lf 86321394720901) (lf 15435874371) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 136904298930329) (lf 3211559)) (node (lf 99516339658901) (lf 169328347742228) (lf 6913024035) (lf 3539287)) (node (lf 120409073885339) (lf 106115691372703) (lf 139104127639725) (lf 12482723847)) (node (lf 2617548835) (lf 6241787981) (lf 17114833121) (lf 138550008840236)))) (node (node (node (node (lf 1597603) (lf 12214460470) (lf 1597603) (lf 1597603)) (lf 15369281699) (lf 1712209) (lf 3350935)) (node (node (lf 3288473609) (lf 16913129596) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 12839492372788973043740) (lf 3359031)) (node (lf 47832447049751) (lf 12819325099) (lf 61029808365607) (lf 3457383)) (node (lf 8117414157133615890572) (lf 565315) (lf 1076488969238724782) (lf 17046683655))) (node (node (node (lf 13221601413) (lf 117660227125306) (lf 13221601413) (lf 13221601413)) (lf 10846928735012479320070) (lf 1531274456545656852) (lf 3293455)) (node (node (lf 10403094675) (lf 15302656100) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 9298167940976811344076) (lf 3506497)) (node (lf 18143619751945) (lf 139101174472877) (lf 15638257893) (lf 3539315)) (node (lf 14966579351) (lf 125907840311429) (lf 203417839222866) (lf 138548666662936))) (node (node (node (lf 9739988966106397196292) (lf 16644571200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127555161342088) (lf 118761685827734) (lf 3162395)) (node (lf 29139004465157) (lf 1532085) (lf 15101321433) (lf 3490125)) (node (lf 972865490711134344) (lf 69823350956063) (lf 68726792478821) (lf 3473791)) (node (lf 88521223381137) (lf 1477237857751449608) (lf 208915598770268) (lf 98967589650476))) (node (node (node (lf 112710479093893) (lf 16912449603) (lf 112710479093893) (lf 112710479093893)) (lf 11068532859376786292772) (lf 6241869851) (lf 3326247)) (node (lf 117110136316053) (lf 103366241058964) (lf 55531981545509) (lf 3211615)) (node (lf 981886983952621714) (lf 140200551833775) (lf 139104127393965) (lf 1597575)) (node (lf 6644097059) (lf 100344827939109294114897932) (lf 17114603713) (lf 105565196386356)))) (node (node (node (node (lf 2483101701) (lf 15033876534) (lf 2483101701) (lf 2483101701)) (lf 11611185285) (lf 114912791199888) (lf 3514795)) (node (node (lf 5436219409) (lf 15034122324) (lf 5436219409) (lf 5436219409)) (lf 4228243495) (lf 139103053766869) (lf 3506487)) (node (lf 118207768879251) (lf 106115557187757) (lf 13208364209916567142438) (lf 3244399)) (node (lf 6375612447) (lf 1614019) (lf 7449976881) (lf 102264782405656))) (node (node (node (lf 7231862348606289805445) (lf 16644522042) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282355879) (lf 120960776315028) (lf 3522835)) (node (node (lf 1220629) (lf 17047486590) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 69825364451415) (lf 3375433)) (node (lf 1261021641035644936) (lf 139100905906333) (lf 1925227) (lf 3219847)) (node (lf 35736342732825) (lf 1026932878448541828) (lf 8389615723) (lf 102265050841116))) (node (node (node (lf 10268844169) (lf 1695939) (lf 10268844169) (lf 10268844169)) (lf 32438613270563) (lf 136903762043093) (lf 3326235)) (node (lf 83418980732527781374738436) (lf 1499299) (lf 15101304993) (lf 3473749)) (node (lf 32437539397651) (lf 69823216705567) (lf 7315693613) (lf 10201653272)) (node (lf 123705863938193) (lf 1679555) (lf 2089087) (lf 11543273516))) (node (node (node (lf 918828892453732493) (lf 14227767375) (lf 918828892453732493) (lf 918828892453732493)) (lf 130304812884139) (lf 14967087323) (lf 3326251)) (node (lf 117110136283269) (lf 170427993604118) (lf 13134550210374361710628) (lf 3342687)) (node (lf 51129505521691) (lf 1581121) (lf 7449960551) (lf 14228185172)) (node (lf 1351717) (lf 15906611405) (lf 16711950529) (lf 13893009460))))) (node (node (node (node (node (lf 1106053) (lf 126455917625396) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 647239) (lf 3195139)) (node (node (lf 1695903) (lf 15301640271) (lf 1695903) (lf 1695903)) (lf 6936768500368374268044) (lf 51133398294557) (lf 3178801)) (node (lf 1237015) (lf 12282290327) (lf 129757943210148) (lf 3424613)) (node (lf 88521223397517) (lf 1441187619047604256) (lf 8523735087) (lf 15301927012))) (node (node (node (lf 4630814725) (lf 139650191573046) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 5839151123) (lf 3227913)) (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 123709890928797) (lf 3522875)) (node (lf 118209782210711) (lf 103916399599773) (lf 130857387475110) (lf 3457393)) (node (lf 6375596055) (lf 6778691653) (lf 13577299093589848621104) (lf 13892780056))) (node (node (node (lf 1122439) (lf 12885549120) (lf 1122439) (lf 1122439)) (lf 15637815463) (lf 52232641372183) (lf 3293463)) (node (node (lf 46731190509587) (lf 16644882534) (lf 46731190509587) (lf 46731190509587)) (lf 11879702701) (lf 140202833862875) (lf 3162443)) (node (lf 119307817394327) (lf 35738356244527) (lf 109412288176133265261609002) (lf 3473789)) (node (lf 10625612834976808763408) (lf 963883583311200390) (lf 8523833403) (lf 117658213859356))) (node (node (node (lf 9887652997286160605188) (lf 1835203) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 129205167038635) (lf 136904298930389) (lf 3178789)) (node (lf 117108525670547) (lf 20669964324) (lf 7181475939) (lf 3424599)) (node (lf 102815008792731) (lf 106115691405487) (lf 68726792233005) (lf 12080701492)) (node (lf 123708011454609) (lf 1925339) (lf 17114718431) (lf 125355869110316)))) (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 10773348923200854310916) (lf 1695943) (lf 3293443)) (node (node (lf 1140957193) (lf 2031695) (lf 1140957193) (lf 1140957193)) (lf 8707709974640019669132) (lf 68725718556701) (lf 3473717)) (node (lf 47830836387863) (lf 1414197357364863002) (lf 1062977070777794724) (lf 3359079)) (node (lf 8117414157133615939732) (lf 12953575585) (lf 140203773485287) (lf 2031751))) (node (node (node (lf 13221568645) (lf 12482895930) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 1531274456545771540) (lf 3211535)) (node (node (lf 1812127763) (lf 16644751446) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 121510330736797) (lf 3408193)) (node (lf 1253401) (lf 106115557138589) (lf 860263) (lf 3424627)) (node (lf 12819112095) (lf 55531042021381) (lf 1007715) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 15033958464) (lf 1122313) (lf 1122313)) (lf 127555161342116) (lf 1540282755446259734) (lf 3473689)) (node (node (lf 29138736029701) (lf 17047683198) (lf 29138736029701) (lf 29138736029701)) (lf 12953460881) (lf 9371954918371161129118) (lf 3293515)) (node (lf 720660063086346376) (lf 35738356211743) (lf 1941613) (lf 3383707)) (node (lf 106113677910169) (lf 1477224662940811272) (lf 208915598884956) (lf 16644276252))) (node (node (node (lf 95117487743109) (lf 15436636262) (lf 95117487743109) (lf 95117487743109)) (lf 26941055131685) (lf 1794139) (lf 3227943)) (node (lf 117108525703317) (lf 169328347742228) (lf 106993846205060452603936802) (lf 3195229)) (node (lf 120409073868947) (lf 140200686117047) (lf 139104127590605) (lf 12483354682)) (node (lf 2885984291) (lf 6241755205) (lf 17114833089) (lf 139649520484396)))) (node (node (node (node (lf 873787397950718084) (lf 13893025846) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 663629) (lf 3416479)) (node (node (lf 5435957257) (lf 17046683727) (lf 5435957257) (lf 5435957257)) (lf 3154468903) (lf 12839492372788972978204) (lf 3408183)) (node (lf 84022336846697872777953286) (lf 105015911211163) (lf 13208364209916567371846) (lf 3506535)) (node (lf 2214846491) (lf 581699) (lf 1144045712696787118) (lf 17046757502))) (node (node (node (lf 11074183301) (lf 15033909306) (lf 11074183301) (lf 11074183301)) (lf 10847144907794593103878) (lf 121510599237829) (lf 3326223)) (node (node (lf 1220755) (lf 15436873830) (lf 1220755) (lf 1220755)) (lf 35737416622125) (lf 9298167940976811344028) (lf 3522881)) (node (lf 10330320810210796666888) (lf 103915996946589) (lf 16712016103) (lf 3252619)) (node (lf 1318945) (lf 125908377182341) (lf 16712016089) (lf 139648178307096))) (node (node (node (lf 84122371432581) (lf 138551351017536) (lf 84122371432581) (lf 84122371432581)) (lf 127555161325704) (lf 999917878962077846) (lf 3195163)) (node (lf 46731190509573) (lf 1482915) (lf 15101305049) (lf 3375445)) (node (lf 972865490711117960) (lf 34638576148511) (lf 68726792478765) (lf 3506559)) (node (lf 106113677893785) (lf 1477237857751433224) (lf 16980484285) (lf 100067101294636))) (node (node (node (lf 112711552966797) (lf 16913031292) (lf 112711552966797) (lf 112711552966797)) (lf 11068532859376786292748) (lf 6376087635) (lf 3195179)) (node (lf 99516339626117) (lf 1499191) (lf 59930162274341) (lf 3277151)) (node (lf 1286173) (lf 140200551833759) (lf 1135037413930598604) (lf 1695751)) (node (lf 6644129827) (lf 14832738501) (lf 16980582625) (lf 12080144436)))) (node (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (lf 15369347237) (lf 5839167571) (lf 3547567)) (node (node (lf 82209907429036952849055752) (lf 125358553464916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 121510733455517) (lf 3522871)) (node (lf 100615985504407) (lf 106115557187741) (lf 130857454854342) (lf 3285391)) (node (lf 2080595991) (lf 1630403) (lf 7449944113) (lf 105563317338136))) (node (node (node (lf 73735) (lf 138550948364346) (lf 73735) (lf 73735)) (lf 15503581351) (lf 118761551593620) (lf 3178773)) (node (node (lf 15944596496403) (lf 126459138850916) (lf 15944596496403) (lf 15944596496403)) (lf 4362477613) (lf 69825364418591) (lf 3408201)) (node (lf 1261025489527685128) (lf 9298023808194401632412) (lf 7449976939) (lf 3375485)) (node (lf 35736342732817) (lf 1026937276495052932) (lf 8389615707) (lf 105563585773596))) (node (node (node (lf 684626317392527492) (lf 14227767363) (lf 684626317392527492) (lf 684626317392527492)) (lf 58827831877675) (lf 119311441764505) (lf 3391773)) (node (lf 86321931657363) (lf 1499283) (lf 15101272273) (lf 3490133)) (node (lf 50031738724379) (lf 69823216672815) (lf 8389501005) (lf 10470088732)) (node (lf 123708011454621) (lf 1794253) (lf 1720444884832075870) (lf 13087637548))) (node (node (node (lf 9961593105864873607174) (lf 14228774996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125901) (lf 14832853147) (lf 3391789)) (node (lf 6641530511650192507012) (lf 1396149973036613654) (lf 13134568224772871192612) (lf 3514795)) (node (lf 51129237069845) (lf 35738356162593) (lf 8523735147) (lf 14362001415)) (node (lf 29140078338083) (lf 14832738445) (lf 139654889996480) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44417e494187b2250437a46078c0e00123a6c74d05d1290e02c824c94831a8c3a18750947f1d1418685cd04b2153c1444a3d89c6221251dc96f02b21d2c18786a78d721a9a51cc30f0d121a863a786a0835f02940d74603800a083c301873b0ccd243e3a7890e8c27001427786130d561c0233ec0db0c13058c00286090cb1185613083d90c2a19f233bc05b02a9195e25d845080071cf432b867702c6000c13043ff87fa0ffc1464991899217a2346c9910d1928de02e814e946b12fc25e8942946701fc316873b0cc528c62c1883a9433036450c4a2f81b20ba2516c33307251c7e08381508c671c7c3194991932225ba515c071031528a610e8256944f16ec2e74a25843e142a284c21f0a11288e20f842e942f104c207852492bb16ec50b447d8af617821b6c47d08a10dae1b6836b01150dde167895c86eb0dd41bb808a944302f41744a1f80ba029a50ec5610ba9286e20f844c897300bc12644b789720f7c25b4a1985d2285e34689910b9d285608384bb08a5284e1128506942305a40c74a0f8b76178a506c73b0c060012313c7370c4d282e479873e94130ba4503c917085d281635b83848da31b441ec4a03827e2806475838a93ff034c0a086518ca21bfc34882e893fb12c421e49fb81960ba24fcc49d090127de19782f493eb00bc02f49f3883e0e9c218896309f127c627584ed11c10e061a2838111df23bc4f349ef8b6210ba4e8c3a713a127b620f86df885e1b7c37f87490b9d27ae2e986db085d279629c89e493d3173449785ac93cf044417d49e58ab223124f1c5390a150b161e1851a83bb0b140ee807e93c317344b5c4f90e1325ac38446538ab21732326c7390c99187e30f86528c5f18bc03f49df868a1a56088893c8c431a5431086ad070927761e189db89ca145a4ecc1bd019a25124e0c5751381275e35888d293ab0fec28646cb8d960f624e9c1bd0709274627284f8939f048c22a49cd874e14c428049cb938e233a4dfc0b9137d27261d3895a938f17dc45e49c581a610c20a2c1450499270e1d8850c8d9b1bc4306c3d90c1a1b324e0c077052107ee15581fb04d526fe0d88174937b1bfc32849bb82760e04475c8eb0c9926e61948267051d26de4d3822504a6141c28583f9005e0eea488c1d1122126d615f85611361251e2e08359128e17324d9c535049d26c62e08345135f17344d6c8f7070526ae27d89a98b5e1732371c49d08811aa63a786e282e711fc0b9436380fe0d8c319871f0d5118fe29c822504a5037600280dd0c061cec31f49a7844a0edc28549a586a20e0a48cc9190d41268e47e89968e9b1d343a78688934323b439f499f8482148a4cec0f3087d266e11d85228d8f0e844ad46058c0a1b1c1ec49998e7a181a4cbc5bb0b992656176899391fa17324c8c7390e89025604a80930711025e1e980970799263e06982e8931b139428c498b8b8e0c32473c8e705cd26260eb81d9109d25b62e083450b9e23dc1c346db8e8a187639c86da8c331a3434886190c3a1d1436f896c930f0d6417d46c98d920f6236cc345061d185e30b86d9086126161ac88589307084412649818c421a8418746158c2a1b424b2c36712c909ce139827b0a82098a4a3c5e306e724a439f437186e20dcc04541f984aa07e412b470f928e1c3a4bfc917086125f610f825692f715c4283465f8e86197a4bcc95305dd25de120825292630bbc345c68b0c2e24c24bac5bb0aca17324b9c8f50a3525c6247896f8b82173a4b6c4330b62173a4afc27b12be17324b5c7290e8d186e30d870892d30bac47384fc92cf0a1c144840100f125961b4808a92c71c2439486dc92c308f41b58308835f0a9c0d7808a8c370bb430d868e8cc3187c330495f8e8e1a0e394868292bb0b2404547058e46191e3a187048c231844323495b883e10c24acc48f0ba9255e264845292ab1cf432b467f8e8619fa340c68d0e721a024a9c6870d5d254639e8676929f086c3f3486190c2005a383c7390e0d20b6416876f002d253611182f49297186436d84349293227445385f11145145628a85e08ce31c7c33849478e9e1c824a2c2fb02761a543a78648928701fc1ec862f12831cf4364493f8d6e0e2a49ec385127723bc17d4939894e10f249bc4a5087924d647b838a91e30d444788382926711ac2dc49318d5e0e2a497c7410e4524b64948720923b24743a647138e721c4a34fc61f0d3d24ae29c850692531d3c3a649278e261ce43a949258a6a1482491c1b1017204a2490c7530d331ce434c491f8ea61b9e39c86e6923b1d3c35646938c3e1a4a48dc68b0e86192a395c5b50b9e1cac48cc74f0e7d245e47d8690922b038c21e4913891e173a488c1e30115243e39585b4921b01c4148463780fe185431b490b845e0932484c20705cd241e0fd8242920b0c342e682710705240e1d084309203174c47fc2e911fb23743a248fb8c3a1b7a47cc38511ef1abc3a0c7430e8123d638188f38e9e1c3a478c2f911df1ab4476c74f0d2923ae39c86b091d3001403f86070e7a18ba305c0050c13182c30448e78d1e239639487088d6f187c35b48e38e861b62470c00507b2182439b86ca91bf1ac417388dd8c321a3246dc0050c2a184a46cc5c10b991a1e3a1868a83bb18b439d8686839b07740e6808a87cb0f9400b48d78222113246ac83d0fd60d14469c2bf0705) (q (ReplayFast.packedGroup 6 0x82c175401f803a007c57c499993ce2b544cc4aff81b20d443ae4afd86a20bea382c70509f12bee343898e95f325fc1754af788d22bd625380ef08792bce369869a95e310ec21e803907792bbe212842711c12bb616e82df0739042e087810b11d12bae2648450926b24d42ea4ae9865e1ef2573c99715cb24bc2d24ae391ca1d1c2e64ae18b9a24bc2d14adf8b9a2b7647e82e692970334247894b12e12b6e27c85b308592b6618780af15af0c3418785410cbb058c32e86d0959b10842428acd0b9d2b56375869c95a70b6437c47158f9a03dc38a4ad19296172a567c2d905ae1ca24a5c94b0e892b363a2861d08592ad64418ab48e2b1f3407287149597108c2184ac98976283a561c34915860e12563c0f701ca1cc2562c4230c712b0e0cb830e9583139c27c4357821a0d5a55fc5b30a352af636584e90c1529fe3648a9d14fe250a55dc073032920b617a82d905ae20b2486c90d07252ae61ac85e0956f10842164ab58f0221944a14ab383820e2a558c7c9066e1f92557c57f0bc11b363668492955b067c1874aab8f92039407b80169553122c2af85ca862706940cf8312954f29845488942921b24341b54aa58382183a1abc35705f529f65368a7d0ab61b22551c55b0aa213dc36888db0846030c2184aa18976178a54fc22f0a312a761b0835f0c5d20b607b882c951319e41314497951210bc37884968b03181c305862f0b021b2a54dc041007e04fa54cc33106761efa2f7c5ef0bf622f23dcc33906761ee254bc6c90de310bc1f78430892f18343788496952b181c3364a9395121302548c399072a10c2547c1bb06920e12546c5710bb52a2e0dd81a702752a262108471085d29a62e381a714d12a1e0cd819d0bc5071651981c4950b102c20485de95070e641cd890e9503171c1ad8a7f8b0e178253eca6d0a020eb43644a7b8af61482113c22705e919c62e38345070a1ab447686a11252261c17c898b061e29d42f185e10212043414f81f308f2058c11b86710cb529e60698a5c94ef156c3654a758696294a539ca0d06860e4a538c4bb14df160c2ef4a6d8aa2139c27d4a6b8afe15442d24a6986ba178a533c58314a624b649685a494cb15a42ed4a638696274a52ec2e906962972380c00d0e012986020803f0279297e34582e894bb254c1c24a5b86a60d5430745958a92165252cc1bd0f91295e35486488e0b1c142d24a558a66141a529c5c714190ac628f85230562165a528c5df123e1122527c57b0b4929362e3834b0706247648e8a0d8b061782422c00d1089265603f86330cf6196c13081630625241e21181090c6121ee211842e90ef24842f0487381ee0394394486f8aba2732327c6c30c9d21ae2a18867800a19ec1304701802a004c38048618dee130242ec4790c11211600a80130e511fe62fc87df8bee213a3e0c69d0dd611323d1c5330f2f142c28383f907751e2e4758140817306c405c812c8efb0c9c03882868ef322d4101877590ca220c3c088e88ecf0aec2a989428e3f08bc38f82fc8ec718dc37e475f85960e4a3aec2fb05d21a1c34b416f82de1314240474f87fa0fe4220474380b2029a39ec5d50b9a122424885bd0d951cee17082e307c51ce61708737873a110239ac03500f1199e506860b0cce1b2c2b1820e8e6717044ca40178f06005a397c7930e5d1cb63ae872c8e531e3c39447278ee61c9a38dc7670e351cc63be88608e2b1e2c38a47018ebe1c0237fc7870dfd1bee3cb86fa8df31d8c37c43e98ef20fa21cfc04d073d1aae0258906878f103c1e343c9881e0f221e2c7790d550e5e203839707890fa63ba83e8802b00541f4400d801a0fa2009c01307d1005e43380168e5f21dc00b472d8f46005a394c873002d1c9e42280168e371fe400b471590de005a380c7c1002d1bfe43580168df721ec00b46f98fbe005a355c85d002d0f8e1f18016873f0e7c00b43dd87ba005a1cec39d002d19d635586748cbb1aac32e43d98df60f6203fc6fb00fd001637d80048ddf1bec37c466f8e6e19ba334c7370cd1190e39b86428d771cdc35d46c98e7a1b22303c73d0c0d1ae639e86ee8c571cf4315462d8e7618b232ac73b0ca902c635c80b08d0b1ae4342463b8e7218ea360c7390d8118e63a186388d471d0c35146358dfe18d204fc6ff013d1bae37f86ea8d8b1bfc36245478e52151a36ac7290e4d1b4e39487148d871ca436146318e9e18c22dac7310b691b3e39985b48c7b1cd42da463b8e5e16d231cc72d0b69151e38d854689df1c0427743f58da60fd231ac6d507e90f6636783d8816318f405846318c7602c204fc639013d01fe31a807e8c5b18b403f460f8c6201fa002c60f000926de00689b693e30e6c4f849f58a6a14224dcc56d137108d60218234822f010408b4237808608da277c39b09dd1636205858c8983102426044c38812130a02ac03f00a90f1602283c48233010408c4047808e27d21ddc39d0775017e023805e883b103420e412b809204aa096c049025904a60248128920f0aac483459588261652121c04b0485133e20884ce87730e741dc43bd873a0ef21dfc39d077d165e2098596878f0e7c1e343c9873e0f22491c049124528f6208840d147926362c1898c949727bc2e74a498482093a4ccc41f0222112a319c63300fd190600289990c8128662478a18948f15ec2f44a45845e) (ReplayFast.packedGroup 6 0x25d23fcc7f911752e962ac8ba389ca14ac27d4ba1866e0bd25cfc3590601282e2ac858314162e76272852b0a3101d60758075031920f61928331107a0d2c42a4b9b819e01440a04b9988b624da5bfc2dd073d0f1e02683c696d3089410a839f0a452d5e52c8b0096ab09043e1c5370a451c063e1870096a716ec2ac8531125a15fc2c385cd16a21cfc20b841b125228d42f147178e261d4c38b86eb089216c42ef4b4d88b61294578456f912215a42b78844968f16c4550848093ab10044ea40b5816a120259cc9ef0b952cce2de85550b992a8e21885b309f113de27b8aa3084210c255ec4e715792c9616782c906d6022c08f83089627048c22f8454961b12245bf497d837e2c9241fc11f02a920ee0ab81ad02a520e6337860e905f0e9c21847bd8406082c30380c505d11e76101860a8edf0314303476d83b6072c0454133907a0256589883f169a16ec2ee8b0d101e025429b8539107620e45a988290bfe0d445ab8b38812b1dbc0278b13107e04cc04a88290ac215643ec8839059625f204ac133162620fc5a685bb0bba1dbc3ce8b0d101e1db4415882f06a21ef4356873f134a02541c285cf16d206ec1f88b468f7b2d34586880f06a204cc589883f0b761dbc027882b105e23b44948a0f0bc214fc5aa82b5134a1abc34387410b9e0fc4238860d0dee2e64117825303fa2ccc58987bd107d2e66586880f0f3a0bfc088810d09812d56586880f0ede013c12a822f05f11ef6111821b0f7904ce586880f169a2c4c41f85bb0ede013c3ce85cd0e7e23b45aa82b504aa08bc5a9882906a22cbc09982fe96ab2c4c41f8b4d0b7617343a586b7161a203c4d28b54963308bc12948358d262db2419c1ff16d920b622e843c8aaf16f42ab85cc8edf20dc3b78835163220b44194b198ede20d441b85f1163221023b7cb0d101e20dc5a988290ede1e742f8884106a223be4778382972f23b44f34b9588ba16e25a3c48516c52ce6589883f0be22104475c559132d1ef63ec856510711dbe3de876e905b2c4c41f84610b722cdc2f885290a6e2ce441c8841168e20ea3f9c709132d1ef65aa8b950f3a2c344078111057e1f645cb8b0f0fe6086c41687bd037a23aa5cbcb0d101e0d445a64b95906e17c45b4c841106620dc58c883508ce2da258cc467162620fc2dc853716722c645c9c73f132d2e462dd811113ce1d7434b869901961d043a989970b9e283c2f0847107e214fc3664b8f8106017a5c6c62f0e96181c349820305cd1d9e161855f0ecd2e2e1e1844e97131bd42614b7585d22dd42e74b8782220f0c5c3844d0b660bf4579851a970f1bb434f82fc970b178449082fe970704441e18a1a925b24b42f047058ab21c125c0c0c301a2181a59fc48512852cc607d8938946328342c1892c90ef148c28f822f0af621dc17c479d8f3a2cc4518482d866e20b2518cb0d101e2c4c41f88410b762e0459f89970e7e2d4c494882906a228c42f04b3f97022cfa518c5b90a6e28c25c0c46d106d2dfe2df85ce96fb157c2ea4b7b8a6616e25a5c58316952de636986dc96ef16bc4f94b75817a120c21e4b6d8c5e181c5b5c0c105d1281e06988ff140d2cf634982e8940f034c2e7898f0b62281a58cc92910762c4c41f85bb0b06177c58c8656961b1dbc41b85f110822c4c41f8b0d16d620cc59e879d05a61fcc5b68b73932e2dc63a58b6f8d26263a5b6cb13107e153c2b085590fb220e410f850696d720dc23385f110821dbc5b4c5b9161b14a4589883f0a6e2c325b3c425097a160c1e18a5096cb0d4c1aa89429683014c5a04b618aa62d825b1c2bb0ece250c5b0c5bd0b992d7e2c3857f128523ae1c288eb027d2d76015803704a52d6e017803b04a52d6629c821f049d2d5e39f89291419149629b85248edf1dbc41a4b5590522d4e2fe883696a3156429889e88edf1dbc41b8b4f88c216e23b7c76f169b2cc44204b3b8ab22d323b7c76f167616dc589883f0b76114425d85370a7220ec41c85830ab2177c5a6c373132d2d1e4cb870913a12cf641b846d0b722cf441b846d0b7214a4589883f0be221045a38b0d90762d245864b4b941a249c28e4b498ab22774505ca0b132d2d1e41b8b4588da2c9a5a1c0ab022d2d0629783c307a92cfe2dc8b3996262ce441f49db8a56160c4ed498d8a56263259ec835024611543b78b3b8a6e0f2259cc559161927762c189dc966f14e42dc4b358e121752599c2e70fe52cc62f88836965f265c1a888f8965b0eec2b783f70bb52cae28585070ade0eea594c45508a206d40598128940b28143ac4b17941a16bc28b462d94aa2c5c28240698c5a18a40344b278a6e16e2592c2c307152c8e2b88b229643170c5904b23843e295253bc35305760e222a8c55114ed2c862e28942963f16cc28b4b1d81e610fc01781529637127421e4b198ede0f2214cc29906c52c5e01d83ba8ca3194409d4b158aba1692589c5f7106d2c4620f842f0892238c3724b0f81a61d72586c53910712c2e487868894af112c52b813a8147093c12980a300bd2c263758716927f24fc3764b07842e08ac1f2492f887e0b6416b83b7073917462e8892f0b512c1631d8744922f245c1744b03857e15841c388f70b992c061c28af992a6263a3c5c45d08a112de26b84b6803b033c498838b003a1e2a00fc0cf003e0504325868711c60bac01389c495ab))) (q (ReplayFast.packedGroup 6 0x21c1b848e9810e244244cc08712c9022e043808a839b021c0e6489585760e0a448c5630d99221629a8884911b10ec01c843c9113239427c488596d2216e4db80a28d170afc345898e909314dc5ca483192ba0b9a40bc4c509362a423fec8cd117611844584701887a00e4576466b91be0e2a256c4b1093a12b4380454786960e12043c891010e22542fb8884882714dc49944118c8e2f8a207c3290bb5100e3378a5a878b15fc2a341d783ae1d7a1bcc2211895021e04388908487119459b420d82222c3a043c087109217f44424089800a19ac10640878486021c44488910a720b5c16c8c3d136e0f12043c7fd10621704043840301120df41bc8817081e104420985590b9a1cfc4768929112217a444c8a75111a14941178c0e8ffb0b5412147778b062b9a310c2bf0ac22b9a206c05f0499100e169824384862234201840d102d100e3fe86211062170450288890ab217343a586930d6e1cfc350885b0eee100c1a289b105d20b9c561830f05860aec0128203015a23a2502c243111a103c20985350a3d21fe1e184488fc311d43b342439122313412147a785762db2121c62110621ff444c834b14ea090c502462198b62264310835105b6205a310cc5b113216ec3d38a05141a22342068817165e18842ac822f0fc22222206c40d11211e9e3fe8c5b048510361208537142d090e1218817113216ec3d38559081a2224513873f1252283444682410fc314d450b47a78b76103c20989970e7e24a4506888d04821494448440d890606dc2ac8889113216ec2068411110a28f44488c271876119c3d3888d10fe28341edcafb0ea1090e0db88990b7602241ed82f7110a224462f85cd0b9e153c2ac8561090622243f08a3d043e14e461d892b08ce143c1218b5b0775317e2dd873f0e9623b449486b70d260be42f089a505ce0ba414f82c3004a216c3bb8403070a0bec17c80ab033231760f688e898b731344484c5983da0bf262bc36114fd31562af84910ba9314e0f7886698a315842e64c4f81ea11ac4974c4d8be22212625c0f105e931261d38559085a1b6c2e549f781da27da61dc5331875311e46d855b0da13116083844e980b08746024c43843a00c41484c418462181a61fc21b05e925ce27283c312e6274261ec40f0112104c16982d70a3e090a61dc40f0826147a61cc35105f10e060de8380986f269447b899691cf2f8c10388e6986b215c2fe88ba925708544954c33972a0f1a618c461078d30be0d2813a92a7254c1744c2d91c6191c55149ab8d1e23744728745135530ae3a885e087ff0ffc25a491b923604ea614c8ed020e2bf2613c46d09c5309650a85e29847034c3d94c2181b60324320c6411685307e46085591199270e25384e2842f085c2b989c2983b28344034c1b8ab21402498c0cb037a24c260cc8df1349305e23283c6982b21642f8884e9827209c608c5f11039303e1ac82f8981b1a1c17444f781a62b5427b82ea9817030c43d4c0986ce0c624bac8dd12e9301e0b681909347268c1774c0580e60a424c0c15913012f5e2b28bd697d3170417688fd0ba52d8e1328286965323141a8881e93db123c4f64a339466070a094c451165206d45e48009025129ee1178a7a952305b424044979522125a483c0c3120d2cb61618b6294ff2a1453f44978812125a2c0c40b0b010eae1ca83aa877f2cb41df4b5f88162d7a085c041021528d62048a349657002c5954b678b8a2d9a577c39915dd2da629a8b6893bb14ac4ee4acd8b7e2b3239cc2e30e712b1e1668be893a314b44e8484581f62b1a39ac89110890f261fd8734809b01341e44c03864e06540c7807302d21bea5fbc899001a2fda600c9e70d3e18f2387c70f0a392de6272841f07860e9c28d870b96f210c2362c3c3083e139429683a709fa1c0c38586a90d8a23ec22683d30862041c02780bd02a5193e02d863f054b095c1528242827f193c09f4bff8d120ba258ec05b163a04b641d812c97fb0d143ae46218c420be246bc5b111ad2fee47e85d497f3020402e812d02a92fde44c801500261bea58fc52f07862c7a5fac09b013216a2486c33312192c7e35488f3163e11325f9c5d511992fc616f872897df231c5f6c24117cd290e1678a4297d703e4394482f81a620ba5f4c21d14852f9e29a8522920716cc481850a89ef080c27b462d8a3e0ac41f085490c592f9616d809497c7081c2ae8ba28faf156440f854f0ac2295410f87d697c30a042a4857897bf00e42854bdd845e148a1b9c37314a52f6e11d852097b314b427282c487570e941d588e097af0e9c56d4bb18f9603dc5d84bbb86462eea5eac44d0dd61b3a5e9c41f091e03344f54bd18dd61c2a30dc55d040e186c5d14adb8ba61d1430e870715b52f3e10382ec979b17045714bbb977617321d9c3b300792f2e21f843d0742120c59a84f8979310fc21e83f707792f1e2ac8ae317492f16127802d04a92f0e166805914512afe55f844c97831c3c2d24bbf8ac2265a516c2cb1459162e1a9858b0bc12ef611282569777170404a4bb98426088437d4bb58b0614ac5da4bb7865e2ebe16c8baf05ae005a5d7c0f7175d2ed62ac8ae69767033424786de97631bfc07287ca975f088417a4bad90960afc3f14bab90a60afc3f44b3991f61d1459c47f38ab21fcc5d24ba986b2294a5d3c43d087603a41ce49758e8a) (q (ReplayFast.packedGroup 6 0x8bc17d82e7020e07f462f8253029a016c03d4c6b89061284259801311a61abc34388e305ce10b40fe8207074231ac45a497581b228ca267c9751211127663a878b08aa2cdc0da84cf07be127457847bd8c5e1ef41734cdd820e2e7a66dcca310112706404821b05ea03b43e744b581d612d40a389c099a701541eb4a31857e157451841d5843a0752115c5390ae2087c11583bf877e143a4e0c0eb138125fe29884f88ad315a428343af81b60ebc4bf8ad4997f16c466944b580b6087425a4ad581b62b52398c2d705b21cc465f8c4a99470b5c0708ca299b30cec0768ca385b2322656c82f49383087402d8073007a001c4e084b49597032456549c199120ee416389c09077102c20485e4901f0cac40741d5867a2cdc02d80eb00e620ec0ab803d03aa022c1638ca307712d8e1638b6299af07fc1734cd58c860462669c8ed1252309417d4cd190ea16ec5414a1591da24a417d8a15141d16ae2c185aa999f1a5c17d810708a533365af8b210bc1332e20f8423023121ee064887a844f03c4113422b86562a3425084b300e608ac4dc800c9973036463ec953070931de47c8a2697bb010402182fe877b00d41de48898b762aa45af480f82da32e235fcbdd181d026e04d8a3288031b742d7888880f706542ed840100f512d60398c7c88ff01cc0ca818b007a11fc25a464186a20d2c4074105820a22f22dac5c11979041616981048b5723cc49485190b5e29ba082c84f020a22e45938b3705ee21943c08803116a22dc63b88a90b56013c32085b5113919061e1852d025e107c1d386c507a6080c10586bd0d7e1aa44718a1b089210c40d380ab0c8116ae08288b9164e31dc45488b70b5616d649985b50e261d4c53a8b688b5722745938c77115222dc2dc85b50b561c6405e86b702ae06dc2a38b6985b620da4bbc2410a6a2da44bb4a1394260eec28249fd81de27f265dc0f30e5131161c580911465285e3548c45142d32b619487d496bb059c65d470b89620cf42ed463f96fe273a30bc8df0a8d041608288bc8b17109c055844c8393084412682c7059a022a082c2d3117232b445b82dd08ca22a4235889d0786200c0e480bd0296330c2d5852f0b0618fc45a858b05be04122c5cb5d006e00e411782570a1e147415a854f1781072645c846b113a32b445b884f0b160b7423288a903921f2406c863f116a185c373c2df002d185e02d8617029d18fe20f83a70e16277230bc63f044a08f466545ab883e14e42da88b50e220e9c30b458b88ca22a41e1846b113a1e0443281070236052450d86e90dce1b4c36a87530b6a333415a852f0b06145c2d585af09d6106c20b858b146a29ba666c1f904aa095c00b822f044a2f6445a45b58a72277445a41c985be22e416e846b113a1194454841f195a22dc00b82db00b620dc0e485c70a7222d4153c4e513ba1b4c2da41c9829e317c0e482a70095332e29c8257014a17fc4bd82d0999308f412642138426088400b4cc7870a0e0c04c82b71465330e0758cc29913317c6444cc58c0e19b411a4a179252285a661c0df002d330610982210e4d32fe10982210e61285e35488f3089216c42d985e3142e146a615c05b01d630aa644c1c90115317e02e81d5029d30ae0a7837b83923222025c04b18be0c22153c2db06060dec15382548b1313ac2c48639185532f658582e6997707240c54a2b801e05a4515808a997312840c74cb782f20c3a06ec0ab01b932d60dc81bf0c1d32ce1948a8c996301040228a1b0efd32be267845881c303840788728995b22e43e1c241182e1f0a655c5bb13d918b6299862c9953037c075872e994f16ec50c4ca582b206dc0c54c7d832a00f425983b895b3084c1108728955b2ab456c409787a6025c02a4c63848231f46314ca38aea0a42630c415079906be12081af18c126761db899c99430c7c0994c9f8482244264ec2411222095264dc05b1791326602d815687ef0eec03b83f7032912d61fb84b4992f0edc115850c992b09041844c9383c2073c0454c91805e2f22647c225042a1ca24bdc21f12f532362b9856b0e6925ae2ac896a824305440ab812100ba022a645c34d112932260ea808a990f07540a78c8581d6037c3944c838f1e0c2463d8b249903164c6384983958e0b344c18728948f291c2d4406d844a01b401e4c7f88ca273a02bc05702ad2b9657285cc92d714c44b541af80b609041848c6916ba06bc0a74c7d8a6a26da63dc05b0cee054c0d78037049931e62368c778246115463ac5b918e714dc026488584820b7c4424c71878e149a5f5c0e717d531be2c7852698db15b439a4c6b8ad21432634c2410a462f145bf4c678a9e1584283821f0fd5319629a89a718c70904630cb7f17cd317e11e808a98b707f41734b7f85be2dfa626c4a508b61c06380843a802b123c50440138026003400a8016987b0e7428543e9876e0ec41f48013002a0e7261dc48312dd309e1d885730a1d30564d582e6964b0b745f8404b8092012c1844aa7947a305252dc8c50be222d251ec5fd0be622f250bc22f06860c224e3ca17138e234250bc5eb140b17c445d4129825211524b2c2e3002d25762a7856114aa087c3f2437796c22a9a043c08706ed2436043890c9223021c592476d810e1db2006c0870019004e0438012802b021c00a436b810e0daa0d7c087035d0dd6043837486e3) (ReplayFast.packedGroup 6 0x244a1bcc34b06f1100e2018234974300ac1264ae38a622b8a5c2c559074e17343a2861d0e0e2a8a5adc24d00b62b3a496c5c7125a1ab435986a112521b5418785e30b5a057c0d1841b082e2d7a063c5310ab20e9c489848f0e8a2b8c30e870709f216cc274843301ae031c044860b196a2c0a152c2a516b5088619b822096f301740ab4b15857e2c525abc4e5121d2d1e2368b3695c70e9c2ac8ae31835299e2ae8a6693830cdc4e04b2b8f961f9c58ec21b11e12c2620f887e9603090429b8b271862148a569c4850b9d1a2e2968b78870332ac3e742bd8786286c584851c84e317741be8429070209c4595881c84e317741be84290026200c58e807b0f5a2c043458323106e05dc2dd8865110609c435686af11da1a843a0898706ae0c3c2e785cd021211d42458ad684e317741be84290026200c58e807b0f5a2c043458323106e16ec56987e50f02220c1c18385151e0adc15e86370dfa09c434b875113ce283c54384c108ee121436f42718b761a8c3a0898b04e21732595c5dd06fa10a40098b2185a6200a569c32115a60d2c41b4b1d8bba0df42148b1d07030e0445d4b1d963a17741be84290026200c03d87ad175e1a2a58ec5dd06fa10a40098b0110052c5e0e0862e95a70ce419b868b117529ee4768929181e29ec2f049958a8611e44ca42198432141a4ebc2d905ea0b5c4eb87d0877700d41dd42958bba0df42ff429385260a545c24a7785aa04ca4ebc0f70e5d0e0603d89d714ee22e45698b01162e0afc169881d037a0e1435689290d4223b416a88370b8e303c1ab898b070229d4540830f0bc609740af82370ddf13043778672962f0b4c40e81770fca0ce416a821b044220dc16c85c7020200ac53186ad11da24a417c8a0d045e22dc29b825296030d44169881c95a729dc3e4833b175d1d8e3b184c0950f04c417d422185ae0bd4110821b15a527be47189ee94ef004c4014a398a7215c428444a189422a424ebc07b0f59004e009884e9373157c5af495b853a14622b4c5390ad11a2e3e48a590967123c63b446f8846243a009c5ff113a22e403d87ad002611bc194833d106e0d2c5ab446f8fca007c04a832b14b21a2a00fc98f069623744eb40139172004c1a8834b17ca2072009c07b0f5a034c3c08865110622e45ab8013106e263c58085c70d121a4446e81c103761a8449488fb0d620c3c5298a810bc6234c23c88b70c6e1f946668b230dfa22d426083ad12b5004e0bb801f0fca2bec009401f95f2234a009c6af0d2e1d443e484b30f060b6c40e8afd0212043400f81b7002628e4518401f81a61e04432888314ee0e24161801308de12840b68b47199a2a34378801f0ef21b8434982ea80270b843c1801305c626e410e83e493730b843c1801305c626e403983e4949315b41338288947301cc39d4a318942301a504c537149127f659387b0896712cc2ba85da9337090449244978b62170c24b497591b61bf248bc399072a217c4e287a091e303b45d04877921215945fd4515804a0bec055851480f701ec45e46bf85ae0b645dc8c4b0df5193e06489171595162629b899a8a2b0e0c1c282f901320a4c62e414d8016053203dc07b0bfd04162dd8a1906a2162428a86890d5a1cfc17382e9020a265c513802501921214245866713e207b431e869f187114561a888ed1252243c28a8c38820b0d441c28cc703322a1c4908afc80f7041403d864f100622e4235849d01ea0b6416b8b1d002d193e03d884f020a20741a8878110ca220c45c846b0826127445b88a90a5e0f0c15386890d5a2cdc45a84b513fa1f2225ac383070a322c04c83bf83721ef2153c58311e624a458b41d5842208ec128407b909e041440e835100f622e463a8b27116e14bc0ea880305aa052c1538837067222d42e38a310fc90756082807b11722c9c45b889d109e20741a88781110604bc0ea883706f3171c53a8a4d0eb20b0c15d86b70d261a9c1c282e9158625d20eac105103a213c44e807b11722c9c45b858306a21e04432888303aa1f2406c8cb905d206fc0dc86890d22237449488fb0d621784645822b8b621bc459041d5964e22dc0ea87e511ce2cdc45a41d585c21e0c17181d5002d01ee4278105103a22e42328c17115201ec40182d5106e052c19c822b0fc90a9e29c82230c5a2cac0a681148457171c44e841f045622d41bc85c706a20afc1538383116e1ab447686be86f314dc15388b682970b5c1bc811585b2005a03dc105103a213c44e88b908ca22a41a88115106e01ec05e814b05d21a2434888dd11da23ec3588c3913920e0c11788b5056a14e412a4115903a227423288a9083e0d442e381150f92036465c8a0905d205f451c41158b8e207444e84651152107c60b835102ee04543f2833d096a0efc45a82a7116e14dc43b43bf8a7215c410f83be896b0cf460b800b096a0874316814c822b171c40e83510f02220c097811505ce081c45a822b8c5a22dc15f8a4c829b14e432741158d12237435086b11586331a03dc105103a213c44e88b908ca22a420f83510f022194441807b0f92036457f8cb914120ba40898115037e1234344869111ba23b447d86b1187210c41c1829307521dd459081f5121d01ee08288b9113a213c40e832b00f60b8c170822b096a005a03dc4651152107c1a887e518d616dc46982bf0d5a1abc47888ed0d0e)))) (q (q (ReplayFast.packedGroup 6 0x2d9c15386490d5a1b5c3908a6111a6271448b86f10742034444987ed043e143c481854f0a2e1694389871705860aec3a984bf199903462dd840b01a11cbe2a9835109fa125c41288150ed2204c068458991621dfc440886301a1154e2a9852f0b0609c40638539169e13f45a387b50eb61e843d287ab194e16ec20f83c316ce2cfc52882a7132e12fc35687670705154e1a880c704e2125c2a944fd84e217dc27e4573924229d22a9cb470f3513f6063827109fa118459b45258a0e1e5c2b9856b001913f627e812f018e14942a985890e5e198c11786548e5f144440587f10b762e0c48f8c1c8cc714e4111885a8cab14bc1e18b87169616ec412458986a2190416a87f08aa722c43bf888110c6206c2dd8351141a1d643a886b70e821c52292c4fd0a4a125c1e1852f16ce0a9c39f86ad018e0e141c181bb056a154c3fb87650ff6202c3b389968aa714e411182db049e025411785c716951496169880089fb031c29c8271169e031c29c827109fa14941e18b470f6a1e643cd85bb044614bc1a88b4b054e08bc356824f056a2692292cb470f5513f60638271168e0b4c3cc449786962f921d7c1bd019a26ea063c2710bee031a17fc8ed12520bfc2f0822f0af61492068c553105d030e1d38531154613e406180d11579070e2dd8559132e1cfc4948a850e961e244368821033b0d441df8b3e818f031c13883af012a171c1a5819d11861e144348805038629e44c781bb03821a2446e86a112521d1418785e1141e11e444441c3910e1e143d7837909f906761a585c704e20674397880b131e1a244948a7511922c0424b8824833b09c40ce879111261ed4405846d06f22c9c464419d8696171c13885590806173439f874b0d4224a435b8693141e0e0c1c2819d0586115c17480c901b20c3c0e1847902c6195433144578f322d1440343af818e09c41d788c30f0a21a4443880508ae034c2c4882f117e2c0440f89d785d2237435887450e2920be06987e78b761d345064589910e21a43c285dd1652154c58088be88af16ec443878504e21ebc2368b27117e115c50687590ea21d5c35b869f0e821bac1c1838512260b0c15d8a33033a066457e881f18f22e2c45544578bba0b6c59443af84e216243f3879110ea224c40587cb08ae23245808825092e16bc2d885c30b8a034c1d38531105e0ebc36b86e10dba23b434988e505f60bac27c81090406311a24bc53704e2034c44988750f220e9c29889d70bc2178c2bd84bb092e2c5458b8697199e279c4584b178d0e238c27b4b159862147a24bc51f18620f1c6168cce88af1f2c44988750f22160c29582db104a2c5422b89d70bc9115e2d885110976125c3fe88b1009a20bc22b8c290dad125e069811113ce2bfc34b88e3092d2c56295889310ea1e4450689d7874e034c3ac87510d26238c32384f7154527360dd8b1687af0e9c4e683d709f22a8c02884e9018602223f3c5890e5f100c2ac85bb04e2265c39f874b0e8a24a435b86930d82275c1a8872f1602263c3f8472f931e201a2c4c2710b121e4443a88930f6a202c2368b2711921f2c39787e70fa11cbe1708ca903b2055c02d82e30e5d1f9e06c83bf0dc21d6450685b10b86171417488dd0d620e0c1c282c3057606e44a183ad091a10ca1dfc6b70d260e0c1c282c305760efa3e5c35105b620922c4c4030ab216ec13889970e7e1aa44948a850b122c9c236846119621e645808ca70f360d4459f45898b7615644cb873f12522a143c4880714322cfc1a882db1041100e29585830ab216ec4cb87f3176a2b8439f82c3057610144798929131a178402181ed06a2100a23ec66f0469031e063827105aa02541a5847d118612cc3e58b15117e0b4c593881f186226d42c487e71762088258ac88710d21e1453a87590ea21adc3a082d30e2a207a23ec0950696171c1388407162a232429b82d3164e209461887fd08fa279a58ac0950696171c329873f0e961d1449486b70d82275e2f08383070a167c2d083a7170a04d41eb4407812a171c2c18a750a561d643a887550d6e1d0436a8a63162a194c3f687d104360cdc4eb40c785aa02541388407018e1ebc27ecb45117d031e203834b0b8e0b9413884fd08da2c9c464888b0f1221b4169855918d6265c15d80c7167d13f61a585c705ca1ed43ad87a10f4a32ac39f8b3f12522a04063440794ea1d443a0840711861ebc5df89711655101e53a87550da61d442c185c704e213945ce8ac50086171c53a87510e8232ac3aa86d313b6101c36a85830a562c5427286470eb21a7c35b834b074e249c4e884fd0ab207f43f688b111e231e43e88a4d070a209415d81b9130e335465a4cab8ca61ed2635c8c9186e208262fc69f13cd249e506892713b92dbe5b786e08817220420f840708161024528447d8d321d4c23e851e924324844c34c5d833a28ca552c1bb1549312e1868c0783e608da5fdc395073613e25b2cb7b186218b259fc5bb0e7e1d2c49486b70bc2283c1c183850b0e06741618a32955306ec5b245538b760d542a98aa9167e2d965b88b2c8aa7154c59fc48b140d154e06985530382297a2a9c5830b762aa45b285530a5e2b9a554c48516e2173a38ac5bb15520d444d28c8b070a173c5b082c303762cfa28ac1990a2908a63e68229066e0bd416b8714977307040298a02896706f425948f791ee) (q (ReplayFast.packedGroup 6 0x35c0668357091a254c06b81bd0e560e12246c0c71011111e41585c715050ebe46987b886af0f6c0638357075d0e2655288ed0d4219bc0c24357871214441eb844505a6031c411835101ae0b5409985c713a61ab447686a112520d5c1878a810bc6057c377818487130f6c0638389075f1f3c19d837887130b4c06383d7088a208c06b80cd037a231c1a8888f10e21e341c482c305760ebc3ac861f0d3e111c0a0810d021218bc46388710f1a014462082f8875f160c1a880d7141a17942e289d9021a1d8a1c4c0d7019a06f42c18351075e0e2408686ad0d5e24a44718a0d0bca16c42e185c515261bc44a043d785a6031c411835101ae21c43c682e507b622bc088848d05aa04cc4c389990d2e1a6c4768699097a12fc47186470d861ab43a984fd11aa2a0413683ad111223042ad84170a620f5a246c2d3018e208c06b88af0222231c16a857302650de616b82d910e632220bec2d50c81030e2ac8c490916030a0bdc7c3164d035e1ed872f01ae0de40bd86ad0d5e1a844948687018e1ecc3e78cd902fa20220bdc37901ae05ec39780c701310896494883b11da2f741c183850586167c5194099904604cc2a3838319160264112437981ae1cbc1ed80c704e21ecc3e781d909560cac1bc848d0fd6234c357868706560b9c1748207017a23044078798891b0cac246459f83320bea246c2e305c208a664282288233171c4c38a81030a29a43398611061e02bc08c422b91da1a844948bdd107632d43378a75030b171c6258c0e81af167c0bd872f018e208c099878d10e2223c2e3822b0d5a1abc47686a11252197c6078987061a0c3c5408a750bc207cc057854302be08dc336866f12a2181c3648cb504c2019424680d7030908ae2cf80c702f6208c39783db11aa0e0c1c2826d0456202419c83788b3f167c3578687145e031c1ed8809064a0de20cfc8ed033e0bea2cfc72f0f4a234c1c18385045706e415d82c301b205ec39783db018e208c3c68871111e1fac57f82e9196a18bc31b86890d221a3c34986430cde1bf4476892911f623946658c39123e167c11585e0923f24a444788710856231c11b83ad03da07d44608a7d0b8a18f248bc1a705f51e9639783db018e0e0c15f87a506f110ae4768583085628321bcccdb0f6505ee397817b05b60de435686af0d4224a4343891702fb1e6c06381330f1a21c42e382e905ce178c186830f01b607bc0be4917818e21761698808875b14d44bd43798e5e0b6c0bd80c707060b0c15d8225870a04cc3c6888f146608942e385e314822b0a0bec1a310b905ee063817b0d5e1a1c1698a2f101105ee16d872f07060e140dc8099018e04cc3c68871111e171c169880901b20de417488c70d121a4412086a112520c3c2f0817d02be05ec2bd859d0b422d7c4928635075a2302112c3850706026462e414d844a0532489c20d1721222641d8ccc880b14bc5a4409b880a026a24ec45d0939216e1cd8abc905f0c9c51547fd800e31ea0d7c535035d14b629689728ff70b8460147f7844a2f7a3f6c0071855072600881c880db016403647e9865628c23f3c32914911f5e29a8a248f63078451b47ab865a30fa1dec3fb07791e961928cac8f43254c469479b81920ba2024c049024e022a2c4c58902651e662b785da8eb706fc1c54105820a2332259ca870709111e0de80cd02750f6e08283da8857179415385c505f6111c26043db818e2332082c4b3018e21c43c6888f020a034c1ed89d710450f6e063872f0966041441788c70b7609045b88997183e24942bd83db0bc1041639780c7111e1e3425985bb0f32208c50c8b3f132e289c60f81050eb6231a082c0c7111e1e3443881050856102a3ccc0c70e5e223c3c684b30f32265c60f82db02660de463188c68f33223c3c688710b761cfc3a58b3f12520efc50685e11182231c2bd899a8ecb14d4283475b8a6a319a397c34b02661cae063871586a2162616d882289fb070416183888967162427e84b30e42031c438878d111e2024395813305a6208c33881bb03821c5447686a10e5e303c0f9898a8e2b1ab439f87148e5f16ec47686a11252261c187898b141e1784540810913291cae06382d510111c5e53b88088b13031c27e85890e2d1c8615f89ad177d1c5e3c6888f0f662cfc38b8bbf0fd51c5e3e789c1101116262dd80c7091e244c63b873f0e9606fc0dc88ed12521adc5428a0d0bc20e0c2c382bf0f1a20243d987eb0c1e190c33782d3104616240998987181e332c11b81f50e55162610d832105c2038417a44fd86a2031c404849785a6208a114c19501a301cc39440c784e217dc24b85dd04e2031c27e80d111922c0441283510452034c29c842905d2083431683c70d121a4446e87fd197e23ec35889c511a60e8451287ec892f13f411480d301a216ec24b858906a20ba43ae868911ba01044948cd10d621d1454287148b1320843eb8b72892f08a42dd84fd01a209c4580878910da2bec50386af0ea2122c24284970a1f0e142f081bb03822d7a114c271018e034427e84290bba154c287835106fa2d944648807096608a43f48bab0ac231aa2a9cb0105a6201a27ec4290bba09c406380d109f9143e5b2882089fb2d1c5b287b081a309c42fb80d088170d443f340d18aa6031c29c8271169e1cbc27e80d3025e031c29c84290b0614bc2c4841f0786) (ReplayFast.packedGroup 6 0x8962ac8c37165e0aec55241f58d121a1c4948ac9199d06162ee837d1602004a08cc21b066e0bd416b88448227026406387ff0ef621f4452889f0b761564169881906a20b5409984070ca630dc597873f05760e22071c0e3197502660e18357101209c40c281f5044a04cc1a585c701320eb42b888c70e1629d43e787590d6e1a4c3538385061e05e4174409983860d5c1388809030a07d43d985dd06fa01ec23484a5033a089416e882302660d2c0f580990f1a21c43f588d5040a0afc3568a4d11da1a844948119130e2a040894225838606143d982710bba0df403d846903ea129420741f584e2061404c81fd038617741be87b300f623340fa8133069608ac2418499144e1cfc4948a75044908ae0fa813306960d5c0e18809119a09c40c287b30bba0df403d8469111e1e340ce82dd104610ac46385350ab6319c4948997165e2a041158b3e8857070c1ab8809119a1ecc13885dd06fa01ec2348185033a0b74411840b017a10f20fac1c3119a16ec1388185013207f42ee837d0f6601ec0fa842b09061264513873f12522834112c8c70a6a141c6468224885706140e187b30bba0df403d827108d2103e170819c844b1c843f541f583861c520cec29f122a1ca20c2c09903fa070c3d98357101217741be807b04e211a4447878d10e22304103820b04061fac0ce84a5037e1c2c3e7840f02660d2c0fa8823077e1d6453a8a81044a23b435089870232044e0c281131529089634486ad096907d609985c70f1e16244578927118e0904641811f164a016c563824d01160aa463841bf8aea2bc20cec1c306ae202446085310f6617741be807b04e211a4447878d10e2233460f89970e7e1d1449486c10e0e0674411858905b622bc099834b0c2106760ce874a813302641ab81c31012115c41183510f6609c42ee837d00f606fc25281f50fd60eb42b88cb3118e1c2c0998a750f9e171c3ac86b70d261a9c1c28cb705dd07d60e183571012115c41182bf183102660e188c106ae070c404845710460d4429881f502660b9c30b868911ba24a43588a81045602620fac1bf06ae070c404845710460d4413885dd06fa1ecc03d84a5111e1e3417386890d1e2374476892911ca1ac417c89a51916234c1c2822505861fac0dc8cb50c6e0ca433786fd0bb610ac2a7823703ea13ea22bc1bf03861ecc13885dd06fa01ec23484a5111a2c9214fc3b70a2906fe0e182710bba0df43d981bf0f9e2bdc03d41bf88ae070c46685bb06ae2024447878d10e2171441182e710621a2446e8489092223b449486b10e8a0be457e8a0f0bc20e144cb829f034e14fc0df45c584e2070c46685bb06ae20243d985dd15ba173c241837d00f611a448a843d01e60b7439441bf837e250a2c4cb13024601341208c828a2b03cc221445783860d2c1a8858887b7160c2978516807700ec1ce42718386073600188a2838717741be81cd04e22cdc0e141f38b0618842dd834b14ea0a9c5a587590e7e1a9c4cb8b61144e0c3c186855f08ea07cc14b861483870df42ee81cd00f6070c1ed85f711850f6e0e18357039a0f6c22b85dd06fa01ec13884130bee232428a88250bba0df403d8af50b060d443c8887511261f441df87190eb2276c2f283c109761e2c4ee88b08a2b17741be807b082631e42fb88b111922774389875314ea189a23ec8df11a5070e1ab81cd07b6115c2ee837d04e216ec20981c30f0a21a444388bf08fa207c2e2840b141a1d6435b86930d3e0e14173851505f511f620988bf0bba0df403d8583110e21a42dd82f718f216e445585290786190c50682a716961d643aa873f0d4e1b4c4cb8a2716c2145c2af84ed05b604cc187830d08ea0a5c23e86ca83870d5c0e683db08ae104c20181c307b6073420985dd06fa01ec2ac89970e8a1c1c360873f125221b4445878904e231e42dc88ad0a521844321c34b0c4f0b6c09946118b76283c2f08b53097e12f42c385a10586222430783a50c4e306c1058cd280af03cc02b445786fa1774402807b08ae17dc40544578806115a1edc1cd018e17741be807b07b62d1c44f43db8bba0df403d8b45018e0df42ee807b0bee229420188a084e311b403d41cd87b60734138455b8b761a2439f8b74839b031c0e687a886af000c2ee837d06ae156c45180f500f611a43088937119918461ab80030ab6228c2ee837d05a6208c03d846906a203d43c7892f0bba0df403d846901ea1e3c21e84830b76230464d81570b9e06dc474874b0d6e0e1c15a85bb08062c0c46387eb047e086c5ad455b86ae156c2ee837d00f611ac07a8b37087a326c26e81568b8b17741a88b290806104c410455b80060d5c16985dd06fa20641a8807b08da1cc45a38b27113e22842958403114a0c9419c81330fc62eb4533448d845e0f0c2978b4a86af000c3d487b306ae0f6e3da85f70f590d5e0e68271966e1ebc20189fc839b119c3d640d787e22b5a00fc56309f1000e13880c70e5e073406b81330f1a223c4c78a790b8e007c34481bd03761a84494898b061e2a042f085e308f227342bf800284e30d5c24641cd8e56156c1ab83db01ae09c406388090f9e034c0e684ab8f421faa0e6c4ab06561e3c17082e30e5201cc2e282cd058e022c0e6816703211716195878f043a01cc3f38287052209942ba81cd0fd21cd22b9c169062e040c01b877c8ab7))) (q (ReplayFast.packedGroup 6 0x1274011803f013217dc16988a9103a2e5c35689d30f920ebc5d74355837a032c4a240c782fa031c44e417d8bee008a09bc9291542114a084cb7b009900fe011834b007e04ca082c2e3073d035e2fb849c80d70afc1038930807f0d442fb82db1039008e04c803f119a035c41183510212008c404804500061f3c45188b908b624e450a80bd17fd008e01f80d710460d4446685bb013204241aa8105114611140be86ad1252178450786b10d821934357874111da1ad4447878d10e2265c513853f07e211c430286cb0d92161c48b8a0d0b3a26e42cc859b0c521aec4e68053013e0e5c09b83d1004601aa1aac03f01ae208c1a88721119905f604c8385117206f43e7845b1661042601f80d710460d4404c88cd111e21c445788b90212202408288a302fa1fac5cb86ad070a06dc0de87cf094e0a5607d833715762b3a115c3c3118d035e01f878f01ae000c45182950f9e22e422d822a852b00fc1698809013207cc313421981fa03a439440d7807e22bc06b83c717da231c1e180990c8623342dd888f0f1a21c410c8385070606ec50687510eae1d043758997144e0fc40c28b2c843316ec48e4137813206f406b803f119a1e3c4cb8a271172153c241845b0876101c21e83a1043202f42948137020e115422983c109760f442cd85e481a30b84193819505c60342149c48508421b7a06bc03f117200fc46088cd111e1e344388099052604cc1a580031146035c404835510460d5c4f388af08b610ac14a4357869616ec34b88ed0d321a8c3a086ad0ea60c3c5998997144e298c507847911210d5601f809910e21e3444788cd11820a4c099885d01af0d2c06b8547151e0e0c0e085590b120aec4cb820b040620d43a5429596621ab453187ce852700fc46688c10b76223c3c6887101320b6c411835105aa202408488af0006228c22d8a150d121ab417382e9070a0e0c1058203026206ec0e0829316d905f61a8872082270e9c20f8b6f138900fe08988bb022600fc063817d1149044e089829481af07cc2dd86ad1506035a112c4eb0a2d07ce0de80cb14b9035e1a585bb0d5a1abc35089290d0e1d041878a0f05d2265c4b781a308f2030406b41138226119c59b803e82fb119c59b4113852a00fc04c811302660d2c0be80c710fa217c0f988191226226c23089b506aa1f8c450821f14aa153c50a8b9283e714e4063885f10fa2c045a788a1113614bc1e181f282fb04bc0be41138226031c43e885f0a72089416d88191226011444d87c50e421f8c10f88170a490d562dd8a0d08161d6435b869f09650896063835105b620620bec17d0a7204bc2ee80c70ffe198c1178b65169e228432a889a82fb14e42dd8b01169e031c3ff889b114212343314113818e0b543ff403f807e22ec01f817d1186044c04c83550416080c11281330b8e0d2c233879110ea224c593835711921d6435b8693149a13f454787a6844b00fc0be811308ce02643e58225008a1f421aac09906aa04cc1a585c705ce1a24494835788ce2c9c50688c886ab119c3c982db104a0d541c487d086ab0d44138435386ae10f2112c793071100fe0be81130bba0df42dd803f08ba089459385ff117e01343c58583097613442ef882d0eb202f459e4225822605f401f822508ba16ec59d85e3097631d43c54225813211742c482030416184201fc17d022602642ee803f10d2221c4558553116a22ac443886908ce2c042dc88bf0a520f0c0f98626807f05f40898099097e00fc2dd888306a622a4112851486a70d4440e410986a2244a01fc5890416080c1a9803f021108961cc839b1802204a084c5890416080c1a983c70b76206c44088630efe15642018225132e22b4305873f02120bfa1a9c4670b760d441aa83530c82205440987690ed60e243dd85590b9e265c47e87bc897f05f425f80990b12082c1018643007e22a225fc17d0226171404c85890416080c30b803e808b06f40658c7c807f16ec2ac85310b9e265c39f874b0e8a24a435b86930d821c1c41d85e10bc60e0c5fd85870b4212fc5b68045007e0f5230bc2030416026423386108c2b0d4c08586508c230d4c1aa85bb0ab2100c29889970e7e1d2c3a289290d261c1c5428bfb0b9e2db459387888b9f0b0c20d8b508b8b119c5938403115916262ac855b8a6230522a9c81f1652244a28ac913103912d62af86cc88af039c07c801684e306f40658979070905f60898099025e09c4405817d08ba0b4c63a81f4885724a447685c7184a261a0bec2711186202c0898099116210ac412817d1176119c59388c90786276c62f8718885709c445d8271101622c44618b0111920f0c4ed87130ea629d453b440f877a110a138c113013204bc2ee837d04e220143c3840f08ba17fc5ca8c730f1607d426882dd080d103e04c8113116a22ac2dd85dd08ce2c9c45f82d3103e2ca45068c5f0eb10e261708388880f22345d34389894e24e41abc43b111a039c1ce4271822602641ab8271025e07d4424804c84e30d5c0898099078e100c14a85bb04e220043f8880706a2044417f873f0ca509c62338b271042156459781bd04e10d5e2018553164109c659887cc8457129c38041f588ba04a20c2c471084a1122089c0990bba0df40898013018e1dec43e885f114a227c20188a1030a20641a88913113611840fa82e905ce030406782030c16) (q (ReplayFast.packedGroup 6 0x281c24282ff10e21e34447834b033506960d481a4837f2bec3728b08833706fc46e898e826f17c41a18113115e000c09b819a837f1ac43a281be854f1d14596419b8992223c3c6832b01a62bec50383290d5e192c241848f0f9e066c153833d0b1e1cd454881330b820d1c5b882ee867b223c17f804d06962bec325832906790a9e19580d30336281c24282ff07be0f84153834b868e189a153c2a716e22d820cdc19b185d0cf6503848b090a034c22c898f020e1a4446e813b11f61d140dd83768657050419542ff85fe20741a7834d067a263c44188650f022374358874516c2031c04f8b2d15662ad219ec14105fe200a0b7c5bf0b7a05ba195c5f110110bfe00182ff1826208a0d2c19b034a295a194c0d303820b0c52f42ff82820d341a785f110e21e344478809039b263c46e86b10e8a0732177cb6101a6281c149848b02dd0a9e438878d111e1cd41f5894284e3044448d41f3991a1faa0e6c09f037f2d84063816f92862cb4559414185aa04cc1a2814100060586169882682830b540998345092e0b4c1a28c108217122c085413790e221942f88878822722e44c888ae8217159c2ea40ff813e2ccc4a1848b0ac6175206bc09f165a031e2458b7c813f16fc569409984ba262a033c3fb0775018e58582e880a7011406d820505dd011666b860a807f121455b402385f623b435684fd0d2e1a1c1c2875d05ce322c0dd80c1019e1de200ec03f1172008c0638053007e129403387eb151a00fc01180c700a600745cc80bd094a116c21d80451012018c09985c7069602641de81f305d229743e78689036e26040c84067807e031c00e845b008a202403181330696234c0e682bf0d5a2304526806680c700fc0228099025e008c00e8053018e22e4252845b1732176c21d888d07f22d342b784c502de128407f4053807e22e402981330b8e0d2c00e80c70046026401f8045025e129422d8b99111a018c3f5833d0f9e03fc53180b3026e1ab2031c03f00c6031c00e845b00a604cc1a582bf11a629343568067918e10ac632882280c700fc022880900a604cc0df88c080a700fc45c809900460cac00e80c7008a04bc252845b1732223417180fe808b00fc45c8023003a00fc3c78099025e011400188a3094a116c21d805314ca0fa462684c513f2248c2294053807e007401180450006228c22d84a508762d341fc85da808b00fc011833b0f9e0c94099883d003a1e3c04c89d30d5a000c451845b189a10ac411401d807e008c02288b9003a000c03388a30fd61294546401d807e018c404801d0266008c457888f10e2026403387eb067a1f3c06581bd0b8e0d2c13889d30d5a1ac435089290c9a0c342f08b9b028204ec14d81ef00a6042a033c01d026600fc1a58045078e22bc04c88d3057e293435688c7172e2fb44114063807e22e40118045007e018c1eb88a3094a019c54687ea80cf00fc00e8133069622bc04c82bf07061ab45cb849680c7026401f802306761f3c0de801d0266171c1a58045078e22bc1c286ad12522e5c4118bed00c5007601f88b9007e008c02282d51012007400188a3094a32cc2ed87eb0ade027c03388d30f9e1abc548868709aa288458d409f807e1c5200ec03f05aa008c194832b0f9e0074033c03f1012026406584aa80c72834463401d807e0b54404809900460cac3e783290fd622bc4478871019606f415f8931071600740ff86b50c2a014c20d8063013d011601f88b9007e230406b8809013222bc447878d10e2008c2e4804502660d2c2e381cd00ce1ab435786a112521a1c1868a810bc20ba4173857f0182033c101886680cf07340f981130b8e0d2c27e8a8f07060aec31786370c561ae4153820b04062db4085860700ce1a2434888dd0182109c31881610d5224a44de813d121e1134287849509e613d41e583f4854f14c42e3834b05ce1a24347892911ca17842f18a6d0b3a12f436883a50a0107361a5806a837f0d2c04c803f004607cc3e7833d0fd601ae103847c808b00fc46080d71012026445780230006228c252806b0bb60b6c4118351008a279c3e788ed0d5a234c3f581bf05c213840becbeb01a101ae0118099007e0ca419587eb00d61f3a06bc03f1172008c06384a505aa04cc1a5803f115e026406b82d31046279c47686ad13a61f3c07d8b3109c22b3c22080350329035e01f834b118214c4011878d10e2026419c833b0fd61f3c15f855d037a24b41c340c7839a00fe01185dd018e035c1ab80c7007e008c04c82ff02fa0d5409982a7115220744f388ed0d321ab43a988d314ea1f9459188b6854f14e41e38bed0b7222a41cc87e5147210dc546833d14b20a9c2a34355872e200c29c83c70bba0d541d682b10ad207f423e87e486ab22a440e839902221f941aa821f196615a425643978a720f1c5f685b9072e1f94454839991a60a9e35688b7078614bc1534397947210dc65942ff86ae031c01f8023013205f41cc8133075e0f1c401839f02ee171c45488b5103a0444338875d072e0bfc0dd81c10182033c34486ad05ce322c3bc43af8b8e0f1c45488b5124e2d5445b439f903a0e7c08883550f910e7e40080450f8d0e661e3839905b614dc45485dd100620745cb80450d5a1f2446984b106561f942ed856d05610e6645a82db103a22a40888397916e0bec57989dc86af031c01185dd0bee) (ReplayFast.packedGroup 6 0x175435686a90be22194441878103022e54454811100a10606097853918e614dc45a81f5116e194c45483c311ad050644e845d115102fe00d87eb0f9e23342b087eb037a208c0018871111e1e3415f838b0d5e1d042ea88b902c2014649e834d069e06f41c586b10c9a1abc33f86ad11da280c09d8bb900a202fc0c0862f0c0e316413d401b828217ac00d82730281006e0a0801b04c609dc2b0855d118509de2a78539125617c40cd89a70dcd098e00d814104c609dc2f888bb116a14c41698803040e26ac48442778be214e44d382dd0dcd098e0a080030be222720a0c2ef0036098c46087eb119a0b4c40482070aca050409985c115bd0506466830b0fd60b4c40482070aca223c3c682f70bba0504484868f11ba1a0c358827507160a641c1426380361fac46682d3101221c4447878d0282158413181330b820e5a131c8cd0ac2000c45188b906ae0b4c4048871111e1e340bb85dd06160a741c186af0d6619fc34387410daa17342ea8b610b7e0ba417386cd019e03040ff83ed07e6182c2d482770cf20a6c131429d861615844048871111e1e3417b8177075e06ec0e0836305420a7445783c717da231c29783c30e1e16921d7c561000624d41c5834b0d5e0a8433f86870e8217345b085bf05d20b9c36680cf018207fc1f9860b151209da1cbc5cd0e7e1d2c35086b70d262b0c1c588d305d20b9c0e08347019e20ca1abc45b099231940268450869724d41c586af0d661d0436a85cd16c216a42df83ed0d99006e00d85eb05de006a138c2e901820112106c1ed0c0506fe2e08c508037006c0df85dd04e204cc60985f1041a22ea138c5dd138e1774609827104e717c43f2427185aa0c2c2f8880304e609c4469813112a509ce3c0888310ca07040dd834d06fe18bc4a882310d1e237434186b10e8a05be2ab85610baa17340b783f304ee09ec0f7826284630b9c0ff8272837f208c45c88cd0fd606fc09983450006058417d85c10d2e23b435187410d5a24120dfc003104622e40b088cd0fd6223c3c6801b05aa20240a0856104e20d34552866f037e2304473820712121a2434788ed0d060bf46038274837f000c45188b9094e04bc0df88c70a6a269c11882150476028a118c78f17d61ce20dfc34d0006228c45c82d5101205840e081bb0a2208c42888003114622e40b085dd037e0d2a118c8b90bba08c41a5c04d115e0cf622d8aea8463223c3c686370dfa21c42948535118e2e1c1e1823104e61a2446e86a90e8a113c2ea8471098509ce173820516d909c649d88d2837f0f0c0db8003114622e4253888f0f1a07040dd812f069a0dfc4e6863712a21bf40df82fd0d3a1bac226844f08ee130a0dfc9a705aa2024185878f045e08c405181fd042a0b9c5f587370d1e05a4341818d00c209ca00dc01b026606fc09985f111762074106c9b50fc906fe001882311720d140b0893c8037006c2ee82d5182617740cd85f11176200c43288830f021f942b082bf126a0e2c24186ad0d5e1acc47686870e821b5417382e916c217340ff8205017a03042df882d0c162384454871d07da0e5c08885ad0b520d3417e85130b19066e2ee80031291023e13882e88037000c41188b902c21fac4668871111e1e34185819b057e15841c58a030d5e006c33f86870e820b5440480c1127a0b9c0228b61069a0d3c0ff86790c1e098c04782768337000c45c81610fd604ec15f8a0082c3228c0838111115e116c4ab413784161e7202cc059043a00f206bc55906ad000e001819b117a000c0cd8137067a22cc0b0880d041a209c06988cf10f2225c3ca8b011196271c0df8afb0d5e192c1c18a8b01ad05860cd8003119e271c0cd8003067a22cc0b0819b026e000c1a583ad85aa210219ec19b0006233c43c88970f2a271c19e8461169e2cdc59389e5118a274446543998ab214c44f985af17090d5e1d38531159a13e42d785b30ca61b6c061433d826e1c3438386b70e8a0cf20cdc3ad0732066c06681bd026e17ac1ab88ba875b17c41cc4357891e0e141ab89ef0d5d0e660cd839911710e7e0f7830c8733033409b81bd070a1abc3a085ed119a25c4606871686af23dc1c2419b834a066c1ab839f10062be43c0888310ca04dc1cc40638b82018a1cfc3570be2202409b888f10e21e3457c8399940e0e141c1848509162aa206bcb7101ad0dde30686f709850d5e1bb8a0506ad04fe09f83d286f317c43e4434b8b820d2a1bbc37906ee1f221bcc2d306f10d2e20f844502220bec4cc8c010d2e1a74204839b0d46238c375830d061e32c41a54397857e23ba1bcc379064604cc1bb8ab1136a20721bccbaf06ef17c41abc351119a04dc3e783230266170419b87eb057e15844d7435591f217321a8c3790f9d0d2e23c81a30a8a07dc26186f517022a5a19ec385070606ec06b4141857e1faa09bc003026e271c0a08003119d0cae103886e865320dc1a2881c85ff1c942d342ef8bda22e20e6c421085d06962f685eb1171066e45d85f1119905060cd85eb028222e20cdc141026e22ea0a0c1370be217b446641378006050409b8795112e203443c82ef000604dc0cd82db1081066e00181370282203443c88970f2a209c1a6834f039904de09b819b110621943c081a505df0d1c1a481cc853306ec0e08298834b189c17f419b8282200c09bc5f10656034c09b841f034a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac0f6886a867b2d845868c5512862cb43ad42ef8b8226c4329873f0e961a8435b83bf15860a641c242c38b4a160c55342bb86b210aa15bc5c71571004e2fb85eb00262162153c3230f7d0a862358b36825b00bc09641c98542212c07a846b0392215c49985290ee6313c4288559179613942098852839317ac0e442a185422d1c42742a5876a2f8412b42a1909e0a842fb88568543214442785f110b211b42ac88eb0e8a1c1c4e88b2710a50a76471874114950a6e1ae830f0346178a14cc2c3057628ca14ac5a50b5a161404d42258afa089213bcb0d07060e140dc8b2c84e30c9c3b682651811098e01187b2846314e4284422b803a229c00187b684431f7c42a41f586b60c3414d85e0839317dc03d41c188ba10ea0ddc963139106b611c81c8833700bc152417d90a2215c3ed88290aca2362096c12d02a505be11f8c8082c706b409541318e121402094c4170836222208cc34306fe291a03fc34d056e0e0a028c9b51916234c1c589cd069e07044a882310d0205ba011c0510bd6006e028819b00fe008c2f8812911760b7402885f10266170400d878310ca220c3c08119116a15642e786530a6230543a5820b04061adc3498a8f16da0d1c44a41198a720b7c08c412985b6008e03f801b04da04a4011813303ea20741a288bb0b8205f40b181bb0382033c060813110ca220c3c088a905f609c434b88ed061a1a1c3a086ad05ce2d846458c5283eb17c4028417d868a24f402081111102218c0fa4163868a2ff40208111021a22c4440886304c5008e03f8023025201442f887c90196296440e808f1151008e03f819b00a2006c170816308ce115c23383270006050445d881d10ca220c3c0811102fa22d40b0801900e6008c2ac8531182a0d341a7820304421de45b680c1084e1a243288ca50c6108861618bb882fb14e44d3816082c7066c03f812900a2058c2f882e11176207443288830f0222a422b88b502221564011834d069e0b8c00b843d0032120c2ea85310e9630545e58693040616bc2e78b6c82c714e44d385f102c30b844b241358ad6141a094c051025e044c0cd4119843e269c61e407f80a201fc2f88b2080ff01440cd801b000601fc09485f11006046452c881d06521a544544129825e044e22e8b95166e31cc09440d184da088203fc05105aa17c4401405185de0142031c57518d901461be860100c6233400d816105a6202400188a310e2223c3c6807f036e06f40dd81c10f9e034409985c104c602f4098813500a2044c45740518f1a223c438800311461f3c068813304c6030406780bd0b8209c4187805112de2d842e68475096901463e780d10266170418688710f1a1cfc3a586a90d260144173865903de182a089c4a7067a116c26483570782110c4e188c10742105432987450d820f3a03fc063119a006c0b082d3101221c4447878d04da07d43134063919a006c0b082d31012000c4518871111e1e3403181b7037a06ec0e0837f0f9e22e406881330b820d1c55289cd12aa1ae408980cf0182182c0be88cd0b8221c4447878d115e058c4b785cd183e157c03f83c717dd058e39f874b0d421a4c0b182e682fb116c26483571386230420a8b50822723342e088b911460ba446e87450b9a307c2af83570455018e1be8601003605843c6888f10e22334169880900c6032c31382e9069202fc52f88dd092212241534063919a0b4c4048003114621c4447878d00c6033c0608113115e0b6c09985c1068e0d240be85cd183e1e344478871115e17040be896f00062d842e6855f0d9a11c421283c717da231c03f83c3058624fc224417d8e7e1d2c35086b70d260e2c17382c30c5e2db44aa816383e207bc4878311084a058a089c343119a228c438888f0f1a11141ab811305b6230460f857b02660d2c2e0834706920b0c5c6865280c721c4447878d04da05f445782db00c604ca0bec35705b6230409985c105d223f43294161919a006c411817d0006228c438888f0f1a06dc0de81bb0f9e22e4253816101a204cc2e08345052a202413182fb019e030434b86870d461d04173830f061a25bc0f784750c1105f6411800306fa05f449e81610c0109ce4f388ae82fb0df4300801b0006228c411817d10120d14099878f02c2194406587cf01a213841c4427184c6033c2e086a50d422374356873f05ce0e0c2e682bb0ece2db421281f10c75098e2e082e9017e1a2446e86a10d621d1418783830fc21732115c0bf045611c4249422b915e170417480bf0d12237435487450ca61734460855f09260f1c2128bed04561122031c3470692018a03fc5c10c6e18bc3798607092613b421284750b6a18f40f786a70621018e2e082e9017e297c34488dd05861a843a2807f16c2173433d8767084a11d4031831103ee09820fac5c1070a1ab435786a10d0e1d04186830f05d20b9c4b785cd03de15040568475019e199a0bec34514ed034625382e102f901463e784a701a204cc2e0830f02c611ec23c844a8037006c0fa85f114b2177402887c90fca0afc1c586af0d621a1c3a0864d1536271c4328883100615845cd826280a30b4c028426384e21cf20fac01b00a21f3c0de87eb057e0e2c357868705a627ec40440bf91fe25ba028c0510bd60bbc028c01b00a202fa0c0c3fd0af101461bc8a05182209cc0cd8561037a0afc1c586af0e82) (q (ReplayFast.packedGroup 6 0x220c3c085391266227403d82e707121a3c46e86830d62311413d407b966e14e4499889d182e0df403d81fd0232193c1d089e2823307fc10282bf0a66158444188650f02182c3ba810b08361d2c3a386b70daa0e2c08c85ad0bce14bc1f641158a661f942b080ab11061e044278115116a28f429c82430bba16ec4cb836106be22a439f874b0e8a24a4349814d0b0629bc25e82e705d208140ff8933113a107c064863b13e21dd424582c1083217420a6c4130892305c256414b8d8e227208ac2070a66213c08a87f3147904564278413113a14cc2f988bd0b762b8a055c11505f20bec3f280ab11ba1ac446987e5022a213c45c82fb05f202ac46e8745147a2efc29940ab917214cc432878112120b9c17488b5040a07fc0558005008a19cc0a5884f147a16ec2b089970e7e24a42f08a0d0b0e08da0a5c8b90a7214cc44188650a4e1eb449988d3113a1abc3a0810a822b23b435687e5022a234c42741158fca1a5c3a085330ac2265c51e88b8800f1f2427e81db06d20d9c18f82e100e2001c0c5882f062e005c10e877c800f001c3e482e10a6613f418f85c908ae0c543be83ff006e1422003c7c909fa01c417081db063e06540038aab1986115c2b940d7817a14cc07980eb007222743e4848f01ae278c45a40d78a660e9c2ac8531012a119456d8b771151025606b845880cb01943d68095029500ee16c80f508d60bd416b803b087d025616b809481af2cd44e8409580ca1eb417882d9002e0b4c29985c9012a22d4121814d0a72016c4f183c709e60a941f6409580ca1eb416c801701e2035c04a83911931025603282d9002e0b4c16a809501ae04543e485330b82194c3a287070e7e1a842ac801905ca17243c08865109e0cfc194826d06fe0c340ae8459174a07bc04441158a661704329873f0d4215643c0888302ee0cbc558884f0652173c581837f061a065c12d8a3281af14c4299855900ca1eb416c801705aa02542e082d300321e04432846b113a0e9c56d8485091e122c3e48ab1065e213c15f83290b9e2b8c5728b8516060dfc1008197015a1602032c0d7116a0b4c109889d0006213c08a832d0fca14cc5db87c905aa02542f988bd0b761e044328883103a01942b08bd2822b14e44a687f70229035e1f980d6881323941b140d7842622f444e80d70a650fce109889d000617cc42743978a4e28f4427421387e6102445a8397117a160c2998559003a213c2dd87811106084c18d832d176a265c5e380950fca0b0415c873f040223cc494898d141a0adc5378235035220e2109c2d704250fce22c845d078e10a40a082d305aa207404a81110806207420488b50a660fcc1178527154e23ac4d08b9e8813150c20489a70229150e2148b3702820f0c097853305a6198c40e822f0a4e2a9c16a85bb0a5e02541ac8b4a8a4f007401188bc872f17cc293411585ae0452109c2d9002e084c1cb44b9807612e229fc5d9072514ce29988b88a771fb429bc11f011514d62c2895a8a67271c00e87f88823104438845278046213a292c23f0115035e3c0888310ca035c38488ea8a470f0c50d8bd113a10de635488f3157d0b3e1678a1e800f001c1bc4271800e09c21bdc00706f500ee003803a86a7001c1a944ab800e12aa290c00719250486003812088f7001c23d41af800e06ba28fc0071219145e00389108a2b001c3b64513800e2bb2288c007160d143e003892e873b001c1ce43e3800e0f8a1f2c00707c91426003873a87bb001c1ee436b800e0daa1bac00706e90dc6003837089fb001c44c408b800e022a043c007010d13d64e7812308c632ba1c4c48f01b20bb434888dd167105be0b7838889e71d941c4419b8a22066a26ac5110b2913164cf8388898729ec1c444bf97b60e220bdc17b071112d65f68388896728241c441d583aa0e220a6c511029912c64bb8388895b18b41c444ab993e0e22250c925071112766318388892f22141c4449592ba0e22249cc690711123664a8388891331bc1c4447d8fae0e2223dcc9d071106be0d7838888e331c41c4441388260e2222ccb270711113e5f3838888971e8c1c442b185620e22224cb7b071110ee52a8388887327d41c4443793660e2211fc23f071108ee11d8388884f164c1c444258b1e0e22205c591071109061208388881314cc1c444078a6a0e22201c5370711100628886aa87f7149c1c443f58a420e221f9c52307110fb628f8388839b144429d404d8a220132008c4010859003e24281cc800f0fb43b9878f0022001c00785fd002d0fb60088007001e00743c783eb8df617c400b43e1844a28d21ebc20703750d2635089290d260ba41a482e687a716cc1b143d18b8e0d1a1e7c5c706910f2e21b843902ad0f16103855a852708745b142838b7e0a4a116c283006608b21ddc05b177901961ac85610b82265c4a3837f0e7e1d2c3a4815b02ba057c35089290d0a13044c5809903ea1bd437b86fd04be236c364863300ca124416084190c6a009c13d43af891e2f5a0ddc1bb10dd0e5e07e82f48713231c45b85fd0be2232c00e885286ff0c3c48c85cc86f30c9c138819086c715644bf410b8aae042c04f86ca86af171c12f83c4825b2f2421f80090259007e213842515de0eac00f434b97b223d45d1434983ea00944c5830f0bc2150c0f780ad10cd0d1e0fa802506b2261c607898b0bc2) (ReplayFast.packedGroup 6 0x31545b088eb0a9e22d410f84f3003e0d741ad8ab5011a22e4118853916b20f2409a81fa803f170452987590d261a9c174817f061d005e2e0873f06921d2a003c00705aa200a003c2db002e00143e48015103a22e400f87ad01960ba446e874500ca023429982e911ba1d14344892910ca1e045538b0d18aa2d8400385bb18ad019600a884f001e0c7400282cb0a6613f40f481ab154e0c644758997116a2d642008494803f14cc00a884f001e0c7416581cf0a4207841c78aa704ca16ec18c801f11ba1d143298997116a153c012c21f0511007e0078265002a213c18e80050f920b2c51782e905ce227405e81fd16c6259c1e4800902e6110200bc8b9002a213c007831d000a1f24165853310ca1e041c98aa706860d9427e85bb103a023450c889d000e02f406587ad08d601ea003c5bb05d21d7434488dd12521d142f185e1161a17340d389b8800b003c00a884f059605dc1998005106e005c0038392802f003c17083330a2a09c40b481870526005a002c00f002a213c0bb800510061eac16b8aaa800b00943d6800f002a213c1658533000a1a9435088dd0e7e263c17482e711b2227405e81fd003e035c0a388b4800b003c00a884f05960194002801f871e007a002c533004a1eb443287810282236439f874b11da23cc4948693131e2dac17482e7113a033c0fe8147116a080c00286731172080c0fe800f002a213c165826d10ca1e045538a8107a208d440e898d0965051e012800f002a213c19982cb117214e41c989a704ae076c02f4141801e0054427833305960e4c0078015109e0ccc165854f180a009428a81db0282035c45a4141843e0a24155840c81af156429940658a66170401287ad001e0054427833302ee0b2c4418865017a0ba405f88dd0e8a23642a783f1180a019406b818905220a34108821f04b2005c45a830d062202a42aa81a108ea197206bc00f002a28b4427406587e2153c29985c1001e0ccc0bb888310ca0d0c186830f04b2150423a828d0d9a2ab40388b0f06d62072012c00f002a213c1998177059614cc4c48b1d03ae200c1a18007106e170400f80bd19860ba4108868911ba1a8451f401f8a6617041a1800f066609b44328781003e01c41b8836b117a20740128483031e05640d9837f061e022c2a786a5055a237462d8288804b17044b780bf10621cfc47686a112520d1a00fc5c1032a062c2418a3a802b22e400a80ab1006149c3d68533003e104c49985290a7222d42ac84e5182a07f4235853302c2035c5e540158156200c299889d002a00943e480d911fe2562012c5270f5a007c00785330b920b841938cc305c6005c10e8064802b02ac40185270f5a22e444e8533003e003c2e4854f0ab222d410f8243166e24ac11888a9002a1f241938cc3004a05240a3847f07ed005620f801480cb016c039847f16c60dea012c00f064e0b8417180170fda01cc5b1401f803e0ca440e88371172019440185330a4e1eb40a085c1110621943c08025116a2cdc29c846b113a286407f81198a9e141a07fc5c113620dfc1aa8197053100962ac82ee803f007c00785270f5a22e42998065100620dc2e082e90d22237447d87450b9a04642a788b501fe2cdc11888a908d6052a00fc8b90a4e1eb40bd82f7106e019440185330b82220c3c082130a5214e463988b518fe04645e384e511521cfc3a2802504060f0c479890f0e0e089400f421380ca200c29985c10f5a220c4328781126616e444e846511520f0c20f82130e7e1d2c35086a9121e1adc50d84ed15863082109c41f01b603242e08b61013e031c4f8860d11c218f45ea8cbd0c8a07bc3538313168507ee0fd828a84030ba417380c5026d050629988370b82003c10f88b5043607f440182e711ba1d1408cc6530a650456133856b051d04261d0894a801f003c40180ab80ca22e203dc1e116f1003e45c80ab00f6207429987e510ca1e0408a88b5001e177459b8c1708ca11ac25680a31151003e03d881d0156045445a80ff001e0a8444e40ff88ca042463f400f822a22d429987e50ac202ac03d881d025e220c432878111520f1c20f80ff0b9a1cfc3a286a911e6187425a852f07862c24112844d034e243c2768c21001e1bc41bb40ff81fe14ca08ac5330fca02ac03d881d040e045444e80ff15c504562998413178e03fe2e08b68815714cc3f28561015603fc1e288b481ff22e429c85b9117102ae45c85b70fca02ac45a8531040e14cc2b08c14815722e43f2807b0f5a207405580ff088a0f1c25a40ff8a661584454814108ba034c0018aa7132e1d2c34982ed03fa112c12089b6815722e429987e500f615843d6881d10ca1e0429780ab03fa0e5c4cb85830eee028c39f8745056a0504479861d049e034c4818a9e815722e429985610f5a02ac0a080d30e662da2055c8b90f5a14cc4328781072e028e1e1852f0ac216ec4cb85830eee1cfc57082b9058223cc50b841707c1005606c801480f714cc3f2856100f61eb445c80a3116a02ac48440a38f5a14cc2b080a305ce02ae46e8745132e0e5a051c7ad0a6615840fe85270a72213c51e89970e7e1d2c4768693131e22745ca89a711522914051407b917214cc3f285610156220c4328781022a0afc1a7834d00f622d4103890911ce1a3c46e84130d061ac43a2889d04f60e2c04880fe80f70afc299812f0ac2))) (q (ReplayFast.packedGroup 6 0x19dc11b81e30095091e29584e50ab217044f041f9915e056400a884d003a22ca0f0c2c71991052617383cf05d100b602d8a28802b0054091896104e214841234015802a0784182811b023e021c01681490496323c1928729039a07e2192c24b060a046c00a8c8f118222bc08f808703fa078410e87eb039a15745e2822f0695092e06b802d805a0794192402d802a00b412585b916490c96182801502ae00dc08d81fd03c2052c0bf8187119a233c39487f3042a2302182c9610a4209c40aa801512c21484138814f006e035c5924271802a091402e836b0611091e1478154802b0b741388247049a095c00a830706060e4c0aa814f0b6e0cc4182850d064a0e0607188a2864b175c05e828f02fe233c64288cd070222ba14ec48f05390c162db81cd03c1091e13882d303c2021c28b81cf023e091c0a783050be60cc42858324866300e42894325817a202416588c10c361faa182c087039e09c408f814f017a20fc28b824705960b4c0f0830501e600e42858325101a231430d87ee864b0b4c28b822f05960ad40f08325100a1f542c1852b131a15745e043258a2e08bc165832501ae2302192c1e10b060b6c5ce84e50e321c44349864717c61d843ee87d90fc6171c562863905da108409b841913a10c1628b8247045e0b2c16e82df05a60784289871b0df2118428585830dfe10445ce427180b6061c59241e1848212ac0f084b3049a016c59241e189560784125849283c30b4c0f0422d901204cc4668c1f0e6506ee40488c1115e228c3f587cf01b206ea0f0c32503c2020416f82dd045a048c246814f06de00dc5bf83e309e908b616e82df064a0784041824108e208b41b783050b2e053c01b83e4845b090423882df05ba0c940f08083035e12ac1c9822d143e09c40ab803707ca05fc2cb432588f6100c0d781fd05b60dac246811f0246022c0b781e5119e2c9409988c1006e171c0ab814b119a2b8c153c1a11145042e0f181d10115014e3a08053021504f609e831b054d04f6574882882770c941988828812704ec049813c837b0e3c43040fb8722188a04ac9c7119d00ee169809500761edc07d8467114e209c46781131166277c1d640fb88ce229c0de87d301f607644678173087906f601d87b7037a0252233c03b0f6e04b6001809590b2061c467403b919e04b44538469118a1afc01d87ef163a0ce43e988d1091e156404a403b88ce00ec42c446788ce1afc0968469114e23144fb8331065a1f4c46887ef091e159404ac0d70129119e35f812d08d2229c462821b0fde11ac42c833106360cbc46888410fa61704233446b84361fbc01dc469007504b60968413119d04b623480f505b20b5c37d805b05a601340d0843d025a055c121845088d3119446744678a620eba232c0d7166d014e3cd805288c703ac06f86fa88c30b7422ec2df0df506be0d7811b0961116e0ae815f0819115e1ef83e70aed074e0e981e70115112e2e0890080d30b9c34788dd11ca1d144d484fe804317042ae82070e662d444af8021082e106c034443382f60f1a0e2c0f502ae324421f403b918a09b41be8145138e0714453803b01ea0eb406b830b067e076421e41c5838a07f416a8ae30b8221020e2c1c50fa60b5442080ed025e0bd4169833b104e0d1446885650b820c445dd873f0d420c3412d88d10f2a2c0c2e7819707ed07162ae89c701ae123c04a40ff803a2522049c093038902ae05580fe853302ac14c410b8156042a20cc0ab0aa10cf6055833c84ef02ac13b405181560142206c0ab11c10efe05583be818702ac061440981561ef2200c0ab10b50ffe0558cb487ef02ac51943f3815613da0eec0ab03b90eae05583aa80d302ac03443e181562ab21ecc0ab15dd071605581c487a702ac54e43c98156250a1e2c0ab0d990e5e05583d8872302ac302438f815618321c4c0ab0d910dfe055863286f702ac317437781561b2a1b8c0ab0c1d0da6055876686bf02ac39e4355815627c21a9cc231145004e2fc8012868f0d1c07280f706930b5c393434781da000c07b80e505ae1cb2194c213051e114218bc223129d0c560b98458862714c45c243118b820dfa161c52f058507d62e381f48537171c14d42f180863312167c1e1059d0016271800483c7078c00241e783ce00120e8c1d10009074e0e9800485df126c00242ad89ba0012155c49900090a9626c800483cb079400242a188b60012149c4e100090a3e2318004851b136c002427189be0012121c4d3000908de2658004846b13340024231898e0012109c4c9000907ee268800483d3128c00241df895200120ecc4a70009075e0ec80048367135c00241a188d200120c4c4a50009061e2fe800482ff17d4002417b88c200120b9c467000905860ef800482b317c4002414b8bf600120a3c21f09e505162fb8004815702ac0024141880616e406bc46d000902ae44785f10bfa225c00e884680f70b841a9406586b2130a00fc54f0875005e16682c701150056290823d028a2582007c6dd0b5e1022003c3a707a610ca002c0050bba005455388b8800b22f400287c90a66001c41b85c1001e09b443287810156200c50c889d003e1cfc3a5801711e61a4c1ac835b05d20b9c06580d5018a1eb403288b5040633144c684131171019615088b8803f14cc00287c9000e20dc0078015109e0b2c4b788d9161a) (q (ReplayFast.packedGroup 6 0x8601c804b119a0b7c16e8b2509720624010405585be2c946478a4280970b4c0048039000e0004025402586de233c2dd836502660d0c2e4838d00aa1d643a886a70e820c342e682590a9e009460f404b80961fac592821d049a00ac0178021036610fa025c2db0266012c1a1836f119e01661b981be8097012c4608059061222bc3c6887105be2c94647812b076e02140da850d014613542f488ce80b309b42e482df05b6323c099824d0ac2236439f892900aa0c24592812700560edc521808b0a1a11040c0854b0a920aca02ac34306de294c467404b9012081c0bf87f3119d011e0a588cc8073001c00482cb0fd60ad40a5852f119a15843bb80388013215400080090f65001e00087b3000e00de004885480432c9422080371741001e00082d3000e1fac24b82db0f66052c010803982fe233a010c8cd10122304103855d172624a435085dd0266202446085310aba1e34466803913562f3c0fa829b0582032c01040399182202409988cf0f1a21c44668039132e08b4274873f019e030435089290c1607d414d837080671a4434788fb11ca2a8a003c2db026609043d982cb0066101c1698809164a08741268029000e0a4419a8333119a307c02c400780960dac59282cb048208741268029005600cc023840711820b4c404830905b604cc3d9854f00aa233422b89bf000e0ccc02cc7cf0196015e47f88d8800f153c143854b11b200343a283fd0e9e1874383819311460d4c003848f0f9d015659282cb0482087412680290056013c184810705ba00cc20388c10a520b6c19a856d00c60e4c14386e3036e09ac15788a307f60e9c1e0813e809709045638b24807323044668c1f179a13ea019c2cb0925002600e8023119d000616d800903fa00043f5801510aa0afc00e88cf02460bdc438813305a60b7c5928303191e0064460855d006601545f1861b0e061c34354868504ea096c12e834b0786162c178403385be323c460855d164a00dc019805b002a21541698303057e048c22281e3029e055c1e38107060e06842988039098a228c2388249065615ec3a18707082a0bfa01cc55d0a460a9a004cb250002005442a801d119e016c00480550072228c0258307058d012e02d8253039a06844ce4039802a215400e88cf00aa048c1ba805b0fd600e402b804b076a0164129824d0a060b4415482a30bd21534118873480b30c1c0a98293029d015e46081cd0aba2c64296404b80b600e401e801510aa0074467812305b604cc02a83c306ea1fac4ea807d0a760214025810714361b943a081bf00dd00e600a8855003a233c1698123083e0c0c02a852f0786002c3f582bf017a321401c861b0f9e2304286854f014e10bc58886dd09761b5452782708013048c2228001078e016c3f5801510aa016412084b5049a230405280a100120f7c02b842907720b4c01e8303017a0f5a004c05b00b2090412680a1002a215400e88cf024611141e384890016003400488a307020eca004c0090102005442a801d119e016412082db02ea048c2228001078e122400687eb096a230402d824d014a10a41698303040e06ec0ef807480b3078c02c80579146068402b4059802a2154169830303c6020c000805b00161fac00e88cf024601b402c8157017a321405887ce80db0b4c091841f002a2154181805b0fd6007446787ed029e1f3c05e8331014e186c21788c10c3a14343a2854f034a2fca02cc52f078604bc083814314361b9437486eb11c6191c36186d3044a107c29783c300321e344388be3118201643e7806d074210b456583cd012e105c31283890c0e11cc27686ce80b3036402c40b1878608dc0838a1b0dca238c02cc0a71445000616e82df0e520b4c00a885500b600040f181d10116078410e81ad003a0164025837508b900060918001003a01640aa814f01ae068405e88a3119e0dd402a8b2506620c240258037045e08f411a868b04e2092c46040598236047c04581ad03c208741f5872880ab0904091844506ea0c240b7853680030c0c02a80d70002090416f89828003035c04081ad00020c145f8400181ae048c1e181a111461e3404081ad059a0234136812f05ee13c410f824d0a5e08bc02c8107029e321c05e87cf01622c4451181a70dae1b8447986930a36147417684ed0b0a0dfc1b886450cd2045c000820e8163007446780a7891e01be0d288cc80b30b3410f824d045e14bc09183c3083e1e344388081035a286c15e83790dda1ba42be86bd0dae1b4c28d84ed00b2053c16d8c87017a04cc3e7843114461bc41d4848706aa116c0584059810206b4166811b02861ca40378059014e0e846304055810206b4166808d024604bc11b8157020e046c05e80f3043e06bc1268257045e14a429c887101c6228c3948c85083e0af400c806f0f9e0f0c2be80a706f2105435e86d707aa288c3788055090e03ea079c237023602040d682cd01e60904563825507ca0f741f184030e6903ce11b811b010206b407983050e5103ce00e8a5b024608dc0ab801d017a046c04081ad059a0c941f580f312910c96362868b03fa242a182c1cd17850c0e00e880d02b22022163c1a101e6054a138c3750bd1092e26a850c82b7057c0ad83c883f30074406412383f20a3c091863e846f01740f18154824707e4147823702460c0c3fe423783f2048c147863f08a6) (ReplayFast.packedGroup 6 0x21e43ca809f0d5e047c645820b03720d3c65c409f919e00ec40688790f2a1a1c3a082e905ce1e6c063809f16c2036c206820308ca231208fc0e90f6e00943578697023e074c1a7859e823f075c1be88cf01ae00941c2811f10820b84231815700b60b8c37d41d3804a1abc64587230f6e03a40eb837d0f2a0a6404d83830b5a047c2ac856110822314170816308c6074c0ef82ef05c62fdc0e786fb00e60452105ca2f11fa0cf20e0cb37118900964678145004a233a0a0c1d901d100964688827004a1edc0918465118a050416d88410b822f1c01d880d0f2a082c10183c309ca14ac2ac88d90b82091c39f83a511e6243c11283d8804b2344097818710b208ac0b984590b722cdc4f288c5004a04bc468818710b208ac0b985b90a522cdc46289e508b2139405e8bca804b13940b985b90a5200ec4068879034e083c2de82e90d121a3c46e86a911ca1d1427c85d507420e942418025038222ca107c5cd16ae1cfa0d3c5b113260ba20b0c16101d103c60788c9881d303a43e7410384b2069a07ec15902e610cc25640e9830e1efc00e81590fa503462dd80f2805b0b846428a11041d007e0ac8a770436061c00f82d31021007e0a2818710ae072400f80d1020600b407480fd0691040e4b883470f7d03460c3811f10b202c439f88ed1252279c529884d02f6116200fc187028a0b4c10d885910ae20441ac817501a21efc081884b12e2123c39f801f02f610aa081c2d302e610f40fd8483030e170400f878b08a6041c10e86530baa040c2a7804d087508760c3873f11da086c42c89871021007e2e0818705a6086c42c80b1109a20441ac89e70d2e1a643a087530ca61754529801f0205086e00e803a805b08ac4254021805a008208ac115004108661138020802f005c0104147828e008210bc47d0041084621c802083ab0754010417d84da05f209ac135004103460688020841f08a401041f991e200820f1cc27004107863d5802083bb310c01041d38ff600820e8c2170041073e2888020839b1d7c010407180e200820e3c27f004107161338020837709b42bc41b5850a00820d8c281004101ce0398020835f0b2c01041ad8516008203bc0770041069e144802083270a44010418d84da0cfa0c4c3210041061610e8020830308440104175843600820b7c3330041058e193802082ab0cdc0104153865a00820a1c4fd07250326064867c810b02140e78120827f099401041398406082c433412b8352245a093c287004104962e18aae823f0d144c240b382aa02cc0ab407b83b201ea08dc3390041018e1608062822f0dfc33281c6821f07940e24103918a007442840fb883e04443e089e681e7158456f40cf8d1a0b9a060c21f004102c60e4879e814f025c40440a586b2262a051c3a70b76156462485cb0b6625aa050c31d0041003e20f83a7085a003c6244097830e05640fc87f4809f322c02786ac81072e041bd407d873a142a02cc35900b101d615082ba806300c4081406f800e208a032c5c700c901b60a5822080c7106c2d64055854210f2027c8ed04660d3417c404b8d261adc1df897d19160d3c204404987a20b9a015c5a50056168a01cc31709e500ae04e81dc804b0f0c0c2844d10fe0e240878b8880431fac0ac81870fde00743ed400985b20b5c56c821905e9001e169800902fe0004003803900120084117823d0472009402388cf00560d94024831d0fd616ec2b085cd0e7e228c3c688710a5e013405188af0542195c2d5404983a60e4a015c8090f6604cc02487cf019623fc46785bb0b9a06fc5b08c55161a153c3f5887107121bd44678a0b118216ec2c188a30f1a14bc026802b0d7a012c38c87130d4e1d4c0fa829b14de0f24260841b1681012e026851d0786325c4578729024a0a8422a4049919e282c46085bb0a2a0134015873f0b9a06fc2a787eb043e147a015c52f119e160c45188f30b56147425d83c3115e00a61508450804b202411e822f0f66052c466817f119e074c01280d30f1a21c414180290f9e0ccc3f58ca10ac216ec2c180d300b206fc1ad835d0e661cfc3a28747040a07fc494861d0daa29bc015848b00920f24160852f0b49012627583568057288c6058975152500a62dd858301a60a745d987110b6614bc28c402587260d0c1b2813300b200943f5402185a60084404800106a6228c0048039000e1ecc16f82db05ba2c945e284b90a5201541b5830900960734647824d0a1a013c0158029009209b403185d7072606dc4ff40638a9e041c09988cd11b21d2c30f8139036e0e4c1a0818d036205d41ef83e70af1012601c800905be0b7459284b9000e0b4c4048021114600041a982db02662f143d9852900aa0dac02581cd191e14342a7824d005200ac02784f10612041c00c878d10e21fac2b888cd0b82018c5f485d313d61d2439f85b3083e108c4de88f3115e180c09c804903da06dc28c83930af609f41594063891e1f3c0b083330329015602a8b248097120c3d988a306a6013416f82dd164a12e45e2801905b604cc3c688710612041c02588cd0b820734647824d0a1a013c2a78be90ba627ac3a58745083e1084211861f0c3a22bc09c8435036e0e8c1c980630fd606040ff853d0819018e6468333096e0db2025c30905be14fc025816280ab015452188c103fa13941d3896880970a94121804d08a1)))) (q (q (ReplayFast.packedGroup 6 0xfe1b080928027020c01f87f500a221442148aa70026034c42b85bb0625010e39f874b0d26010a02ac0650d11014602880b1154e015429c8119132d02c6553803f0fea00ac3cf80d300aa03f429c873f0e8a23cc30e85b902f6240c0c5884c80ab03040fe803f0fea051442b802b0f3e034c02a8aa6810700ac3cf403f807e020c07e403f90a20394058801f10861dc407b8a99027a022442b85c102fa1d1430e8707074e0d8c01f85b3018503de42880e5016203dc09d8aa710ae123c05140fd81fa1122072c0b10352020c0e4842908060b5c07282d905aa040441487f710a203de1d3894b00a1039607b80e50e4d020e0418aa683530bd416c8cc08107007c04188510aba27443838745028a265c42b4083803e051442b8561132e02c400f81c90e8e1b543a2861d0e7e24a447988430ee22a9c2dd8583141a29bc0d485390446198c29782c3045e168c28c809d0572240c2768082831b0614045418b87860f6a0bbc177031904060bb810080f305dc03c417182ee05c2074c18b01d106460c880e8831f063c07441b983be03a20dac2ef01d106c60e580e880e301c4074407380e603a2075c0eb01d103e607c80e881ef03dc07441a583b603a20cfc31f01d1066e19d80e883330cbc07440df81be03a2073c0e701d1039607280e881db03b4074407780ee03a20cac4af01d105b60b680e882cf059c074416b82d603a20b4c16901d106262ee8596804b17a40124185846a00920bfc17f004905e6212802482eb109c012409394c2024a064c0d9019104e6103813882df0e6c309416386c2067a096c297180d000600f800081ff03fc42540dd804607fc46986ad0d5e23b4343805305f60374174403580460d142e0812d0d5a00d41c28ac303321a9434c82fa825b17041a288ed0d4204b417d80af0db1024617388dd0d62322c347868300460afc469827b0cd60d3c04883f6819f0b9c46e87450d121a8447683450b82033c36c88d905f611d42af83e0825b04b44da820c82b7123c06c8a2f11ba18641ca811e82b307b40f882c482af008c0e1815582b2009201cc03912dd0536118802482930694012402f84ae00bc56741218a42117c0718120808724a435081488083010402182fd0ed104b61a282f88237058c07440f391ba047a044c32301d1008e00e8023004901ae0e2854c80b72c142e6403d8426009201cc8d907e20f1201ac6ad070a0a641c1402785d2029a00cc1a1024d000600088230f1a21c4172806b119a006401c815502a60624074885502660d1401388c1007a016c451897100d6233401c81890266000441185c102a621541a2873f0d420c3412c830f02aa03a400c817505ca21c43c68027118200f402d88a3091e035c01282d7159e066c01a804d0a0606b419482b5115e25b40bc89ec80b70edc567403d81120b94438878d00d6233400c803902aa03a40a98855031204cc0008823068a009c4608175159e143402d81b5007902261798038804f17042ac8247178e194c18880270e7e0574350839f011101ae08d803984322b3a00cc2d701c2078442a817505ae0384000882303f20b6417a82d501d21ca409983450b8200643c6887105ca00e42ac86530a620c4439f874502be05743508707061a01ac27481ef09f501ae29880890a0229b41d540399182101c01c81b1077501a60ca80e880ab15844d1404b893e03a2024c04905d100b617482bb0d11006e05e80cb0282015200bc5c90f1a21c427880d710aa009460f801b005a04cc00b820705ce01ac15f887701e601a4347834f069a19ac2df85bd07de1a0c1e4809104f500b61a288d901560efc3a5401790aa035c01282630b9213c460f878d10e2005c3a585d5090600b4074811f06be2374100402d82c6075c01640178f1a21c4349804b05d203a405e816305c2075c171802d0e520bbc0ef8073001a2d740e28016813f0c34187826102be027a093c2ab0879042e085828f02410436186830f04b6056a029c68700a500ae0ac802a81df0b241c94017802e061409340d7803a215204fc3970cf500ae0a28025003a30d4012809f11d61d142ac80d7013e00ac38389d108b102ce0eb80e8813f035c012801d166e02560c3885080f701740598bf8805700ac012801d030e01460a288568057035c012801d030e212c012801d0b762cdc428855911d61cfc3a2874711e624a438386d5003a07243fa87710826160c272852b14de28345f18535035200aa01dc0ef01d1009603d803b004a14c4462403b8a5e01ea012c025114e233c096814d0f6d009601d880d1396234403d88cf004a21e43ca85310a5e231420987b7012a07f406082e711ba01440c38858812b01ec4678531118a14a4297843b012a152461983ec812b233c03d852f0a5230cc158407b813e229c467803b101a009443c879502e60254553807b01d2047c46e82e905ce031408686af0e822d845868c5506ee2cdc09b88c4821b1e5443c8025119e00ec406810d0e96012c0e0411f8d621d14086cc8b18aa0cf41a7827680f7233c04f88a702e6043403d884080a30afc358874500a1043604f88a703b2233c553803b101a02540b9802510f21e542e08345087a02f407780bf05d21d743db868911ba043435086b10e8a1b641c188d908ea0da204fc8cf138e233c04f8aa6818f05bc074409f8076203409687b7004a) (q (ReplayFast.packedGroup 6 0x8ec071408b878e0fb203ac057019a025202fc69f0169002e466800b003a017c0fe80d080bf002c41187b30ac2265c39f80f100d2039402b80330376152425f839d00be0b8c099404b833e05b40c8400b919a030400e87b3001627ec46e8745132e153c089400b8016012a02fc35900e9002e00580f1035e033402f404b81e201a4025872880bf03c425f81d5171e0622025c0e7021a03c40668095035e01a4063804b02d6063c0d881a500be022c11f8250806b022c0c28024802b005401a4001893a0002093c01502dd048e287800081830304000411d839e000208cc1f30001045610880008227051c000410f83c60002086c2170001041e64780008203005430140fd822a000207bc3bb000103c6203800081d7128400040e589e6000206fc44f0001034e21b8000819b04d400040c394260002058c19d0001028e14f8000813b1e5c0004097933a000204ac3e9000101f60e8800080f71fdc0004071929a0002037c01509dd01a64d3800080af142c0004043842a0002019c3b1000100ae2828000803f088c000401d814e000420389a704460b6416b807c802b13c4000400f85c202b40324001801e005400e80130002061c451400983ca031c0e6800705c20d9c27e80ad021601c407b87b08003007c0158009003e0004053800f003a004c01980a103ca052c0e688cd09fa16ec50c807105c20b3c056828d00c900ce099878d10e2002400f8001014e003c00e801300de0d640a588cd183e010c46c401f801e0074009818700de003c00a801f00ae0b5405387b301a60c2c04e85c9183e1e3443885bb012a030c1d380f1014600cc242848b019a2b5403486d70e062a8a034c0950406003c03484e7158211bc383872500f501a620680e502c6241a02bc09d0b92307c3d9813300d2029c069805680d3003c00e8013003e03e2032c069031e01cc0b4804185c21ca200fc00f013a16ec03280090082007c50c80968083010416a80a6808301043d940658266025404e848f00ca029c06c85590895019600785c7012a002400880650ab2025204ec00f003a02c203dc0950406003c09b8607081a10642bf812514d6168c04e83d280eb23b403a827280930074009403b81420b84024803a8083025400789fb11fa23aa01dc0690886063c03981690739005602080150056035c0074015808200ac06181a1001e025401d810f0296307c438878d00de233405385bb11d61cfc3a286a112521c1c00a813306b202945408311024a05740af8139045a03ac27d80d50801005600481e50056005405081cd06ce13f403d82e102410106007801d008202c600980ab830e011a020c0090026010400bc01f002d01de1708049031e01a40b480aa8093039c06f4041814e0404004800f012a23ac39f874b11e61a4c020818701421ecc17489fb017a05040b0806900ee02c40c78071115e05b40b384fd0116277407e87348083029c476804112521a8400780090266111c024818700dd04060c380068077002406380b3007503c606987590ea21a4c471864707e62a8a036c08b027e0c6201ec01d030e004a004c00f003a004c0c3800f00da16ec04a803d01861e34438801d0026157403780f1001203e418d899702661cfc3a283590d4224a43838311061a0264092829b03ea05740af812907562d441378c1a81e303c403640fd859208fc134840b056500f604a88a300da003c2dd80c3075e01b404a88a3001e16ec01e80a7003a03e4009406d919a003c00e806c81f306641a840f1801e025426780a681d712441d281310ba50386070828f02a203c408e872881cb0e3c206865b02ca241a06fc0f90e51033e51e85ef11990336053835305d502d6083822f060102b607580df0e5102ae039872880d705e4035400f82fe003a03dc1e7034201ea044c2ab024e02d40b8848080cb033424783a715a100f61038ae2802f054c0044011803e00043d9400f8292003c0098023017d003e0078095034200ac0038065014e03d421e843f19360ab41e5400f8292004c07f80cf01fe005c0078445024600ac0098095119a0194053803d074e159401582bf0a6202ac044801081570d0c15f828f015a123c50e874b0d6e0e1c0db80aa815b0a3c05980ab81e22b3a008cae50b5e1c12007c0ab001e00ac466400f8026025407280a7005622bc4118011091e003a044c57b0049004620f802b0f1a02542b280b301da030c1d3801107322b34241848b011204cc2e0834506222b8c02d80ad04121002044c08905ea063c0b48ad881cb055403240cf800602fe0aa87b2802f025400980ff000605543d980070002208c4668017014d02ae015800680cb233400b88228023107c2b283a700222f5a009c01310a900ee0a081a10076019201ac3450046170406780ab006a157c06d82e917fa02fc34484850d420f82041c16d0106064427e81c7063101de0ca807700d1025646080e5012903de05c80e881cb055c46040c38a622302058c14105420584207806880cb01941de806881270d640864029807a00a2041c071032101460d0803b028210f2009c01300a21162032c03b0282110a009c01310a2014459b4013828a215c2ac84e50a56014400980ff179601943fa814510ae02f455385bb034e016a032c2d300a2072459b8851002603fc089884d08b2051442b8405154d0146009817301fd) (ReplayFast.packedGroup 6 0x29c0018855119a21c43c6811f0036237406a80c502020b9a004c0090031006e07982e88033002c00b80be8023004400bc02300270014009400b809200160c380070009002607a81a1024500160bf80ab000200242dd800505aa061c09988230f1a21c400c852f0eb21d443aa86a70e821b54052897118aa228c00b856104be018c0494009800a061c07c4005830e05fc003837d0016079441180a70012006c0238001014e14bc2c1812f0f1a16ec5df8561003a1cfc3a28ae70836105c494861d057228342ef8361022e0dfc37b8005114603644f68a92800b00043c685bb177e1cfc4948a0d07a60d842c185df0e9619843a288710342001424181e905561cd429e8a7f08ee11e431d818309da03543b7401b8012208c0a588cd0b76007c451848f01b227b451388af0e7e0a3c494801b003204ca00fc001018206bc0a588cd0b76160c43881a1003604cc1ac82b70eb21d4434f86a70e8202945b089971876315412c854f014602c40d681eb00fa027c03c823319ba08da00dc001018206bc0f280a1039a0d0c27e8a0d00ba08dc3ac805f04990026000882303ca052c46685bb0b0614bc0048bbf00b2158439f813315ce24a40cf82b514e50026000814b119a16ec41181e5018e06bc06081cd00120d0c0998a0d0eb21d443538741014a007c4cb400b800e011c41187b3014e21c400581b702c2032c0478020801700042978583014e208c3d9837d001622bc1e18b87022208cc58f8b670c921a2439f89fb177e031c00d88a306a600fc07d401b90e210a40a0807702662d8401c400b90461ecc0538871088a008400d8353004a04cc0058bbf0e961a4c013400b8002013400581fb03661142012c74d0031002e06381af05c20194005811903ba0b8c394401b90e21114010801b054200940168132804300042dd89fb0d12237447689290e8a29bc0958020804b00042978141000a00ea010cb0d16c231540de40058002160c2dd8561003a265c20a873f000a24a4538401f8a9e040a00ec56115c1002e05b800a80332ea4000400b82da067c0258031031d00060008003807a0552000c0070016052441180011146233400c885500061ecc00e80370022007c0bb8ca2803f233400c88550002228c00e882305aa00da00ec0011146006442a80030f66002c01080ed01e2007c0198ca3003a042c02b802f078e0fe403440218002228c00c885500061ecc0598021119a002c41188710f1a029c00a8133004a1cd40dc800f0ac20afc02980910d5e1c8c10280dd00fe0e2c1a1834f07ee0074046803517e9003e08d800e804b002c00c8855119a208c00088a30f1a21c405380150266008400181790056158415f805301221abc10280dd00fe0e2c1a1834f07ee009400e808d031900ae005811900d50086466801910aa0004451800310460f7c1f38021005600de3c6815b014d00861f383df0002228c00c885500060084015c011037600ca010c1b50016053400088a300322154466882310e21e340538015026605b4240401982fe002e06b814b0016035c078801f0066015c1fc803702a606ec2a482d700321ecc0f280e10115006600580d705aa04cc078801f00ae03e400088a302122332005c0a7119a16ec06b88230002228c438878d01e20064005813300aa00844b888fd00e900861ac85bb004215840df894706221cfc3a58479034623b435089290d26029404c812501920bb41028609015e11bc5cf806f0cea04b2005c0f1014e16ec00088a301ae1e3403681e5001615842e6874b0e8a1a4c342861d00ea067c0218067090606e439a853d00e2042c457841f1446016c43d80db024e07ac0ff81f704f209d403082b501d203dc015407581e2000445180d913da0bb445781fd051e01d4042807b013901d6078808704ae034c02e85248087035c021807185c202b2021c1e5033e019c08580428017028408c800a80db029c00088a30f6601b42b08b710b9901b608c81128033233407885bb0002035c1ef83e700e20064099805500da008406b40559046029c00088a30f6601544c74071814e00044518a19036900661f383df01e20004466801900db06ec0614019814e000445180a10016286400c406997c20fb2010c0f1000206bc06080210139019e1b380ee8087067c0c781670172021c3d88142806b15ec01a403780e20b5c16c807b073900760ba801c8067007c072402b82d20f92005c001018206bc0058114803305b404181a5036213f4036400b80ce064a000c019082600040a4803700030004005401d847e03aa005c033119a208c0158133001626d442a400b8032002c034801d02ea010c08385210242038c1e380df048a02ec0a7406981e200641f683f5097e0f1c11f8120805700cc00580f100d201d400e817900861424171809507ba06ec015407587da01a425f81048067002c00c81a101e20304019810f00ea01440a682ab0112120404081ab083a0012019c0f100d2043417082e30739002e000800a80330c540038033016a033c00c40b5801600de0a580d680671724005817f003300dc3d9400b8092233400580191045007607880e500ae152401981ba803307940d0801d00321584068899703fa1cfc3a580f101ca23b4349805705d200cc05e81bb0e3e15240754019834200640fe81811062120c058401981e206bc03a824f0032))) (q (ReplayFast.packedGroup 3 0xb8400781b503721cd4171811d001a1ca2007c00f0031002600a8008800b00140bb402581660062011c15b0011005e02980088003005c14a80008043005c04d401f9946006200ec5850001006e2978000801b046c03980fd00190026004800501fd002600e80090035007600280490291006e0018007000a000400c800310aa233405388710f1a0684411801d057e1584027801f015224540288483023e006c49a88dd01aa01141ff401f800a000c42a88cd104600744da81330032068400180970081007600280190002029c0018855119a21c43c6804900a2047c02688dd0e260074014852f05ce0564457401d800a) (q (ReplayFast.packedGroup 2 0x7c00781490009003e16a8000801b000400180090026003415f8823003e0b540cd8133119a0d142e0801b0ac22c0c572831113d200740cb8020801b000c3c640098022000600180070016052400980031046029c438878d119a008c0048133001a0afc2b080170d5e1c8c469838b069e006c000400d804a) (ReplayFast.packedGroup 0 0x2000c003400180020024001800b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h64 h84 h89 h92 h100 h122 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4026,(R u1 Z5 1),(R u1 Z5 1)⟩,Z871,(R u101 Z1941 101),(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R u71 Z320 71),Z4116,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1117,(R (R Z2325 u105 105) u125 125),Z3530⟩,⟨Z488,(R (R Z1367 u25 25) u59 59),(R Z2567 u58 58),Z3774⟩,⟨Z670,(R (R Z1627 u28 28) u30 30),(R u56 Z2810 56),(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4045,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z904 84),(R u57 Z2070 57),Z3341⟩,⟨⟨(R u71 Z363 71),Z4135,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1149 7),Z2365,Z3589⟩,⟨Z526,Z1531,(R (R Z2642 u113 113) u123 123),Z3826⟩,⟨(R u7 Z719 7),Z1712,(R u56 Z2869 56),Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4064,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z952 84),(R (R Z2168 u105 105) u122 122),Z3424⟩,⟨⟨Z443,(R Z4155 u60 60),Z443,Z443⟩,(R u56 Z1198 56),(R Z2404 u48 48),Z3654⟩,⟨(R (R Z572 u28 28) u44 44),Z1551,(R u37 Z2710 37),Z3874⟩,⟨Z775,Z1765,(R u57 Z3112 57),Z3967⟩⟩,⟨⟨⟨Z247,Z4086,Z247,Z247⟩,(R Z1046 u5 5),Z2255,Z3458⟩,⟨Z469,(R u121 (R u89 Z1279 89) 121),(R u128 Z2480 128),Z3715⟩,⟨Z618,Z1572,(R u56 Z2768 56),Z3901⟩,⟨Z801,(R u101 Z1892 101),(R (R Z3233 u59 59) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4031 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R u37 (R u7 Z1973 7) 37),Z3321⟩,⟨⟨(R u71 Z332 71),Z4121,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1124,Z2339,Z3563⟩,⟨Z496,(R (R Z1392 u92 92) u123 123),(R Z2590 u113 113),Z3780⟩,⟨Z689,(R (R Z1631 u28 28) u64 64),Z2817,Z3929⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4050,(R u65 Z62 65),(R u65 Z62 65)⟩,Z908,Z2117,Z3372⟩,⟨⟨Z387,(R Z4140 u48 48),Z387,Z387⟩,(R u71 Z1165 71),Z2370,Z3610⟩,⟨Z540,Z1535,Z2647,Z3830⟩,⟨(R u7 Z725 7),(R u36 Z1727 36),(R (R u56 Z2883 56) u64 64),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1009 84),(R (R Z2191 u44 44) u59 59),Z3432⟩,⟨⟨Z450,Z4160,Z450,Z450⟩,(R u84 Z1213 84),Z2414,Z3663⟩,⟨Z581,Z1556,(R u101 Z2729 101),Z3878⟩,⟨Z785,(R Z1814 u100 100),Z3158,(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4091,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1064,Z2262,Z3491⟩,⟨Z476,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u57 Z2497 57),Z3721⟩,⟨Z631,Z1582,Z2784,Z3905⟩,⟨Z806,(R u101 (R Z1904 u69 69) 101),(R (R Z3263 u123 123) u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z891 84),(R u101 (R u71 Z1999 71) 101),Z3326⟩,⟨⟨(R u7 Z336 7),(R Z4127 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1128,Z2349,Z3569⟩,⟨Z503,(R (R Z1472 u25 25) u30 30),Z2594,Z3786⟩,⟨Z702,(R u128 Z1648 128),Z2845,Z3935⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,(R u65 Z66 65),(R u65 Z66 65)⟩,Z932,(R (R Z2141 u44 44) u58 58),Z3385⟩,⟨⟨(R Z410 u25 25),Z4145,(R Z410 u25 25),(R Z410 u25 25)⟩,(R u71 Z1174 71),Z2374,Z3616⟩,⟨Z547,Z1539,(R u56 (R u36 Z2659 36) 56),Z3839⟩,⟨(R u71 Z742 71),Z1755,(R u57 Z2924 57),Z3955⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4073,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u84 Z1019 84),(R (R Z2217 u105 105) u123 123),Z3437⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,(R Z1232 u120 120),(R u128 Z2464 128),Z3670⟩,⟨(R Z595 u92 92),Z1560,(R u56 Z2754 56),Z3882⟩,⟨Z791,(R u36 Z1841 36),(R (R Z3182 u30 30) u64 64),Z3978⟩⟩,⟨⟨⟨Z287,(R Z4097 u60 60),Z287,Z287⟩,Z1080,(R u37 Z2278 37),Z3503⟩,⟨Z480,(R u89 Z1319 89),Z2541,Z3746⟩,⟨(R Z646 u69 69),Z1588,Z2797,Z3909⟩,⟨(R u1 Z821 1),(R u37 Z1913 37),(R u128 Z3296 128),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,Z899,(R u56 Z2027 56),Z3333⟩,⟨⟨(R u7 Z342 7),Z4131,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1143 7),Z2356,Z3575⟩,⟨Z515,(R Z1497 u125 125),(R Z2616 u59 59),Z3792⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),(R u56 Z2860 56),Z3942⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4059,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z945 84),Z2161,Z3397⟩,⟨⟨(R u65 Z424 65),(R (R Z4150 u48 48) u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 Z1186 56),Z2381,Z3620⟩,⟨(R Z568 u44 44),Z1544,(R u84 Z2688 84),Z3861⟩,⟨Z761,(R Z1759 u100 100),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3961⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4078,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1023,(R (R Z2222 u105 105) u123 123),Z3445⟩,⟨Z459,(R u121 (R u89 Z1271 89) 121),Z2474,Z3708⟩,⟨Z599,Z1566,(R u56 Z2764 56),Z3886⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),(R u128 Z3200 128),Z4001⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4101,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1101 u30 30),(R u37 Z2291 37),Z3521⟩,⟨Z484,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2562 u58 58),Z3755⟩,⟨Z653,Z1600,(R Z2803 u120 120),Z3920⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),(R u128 Z3303 128),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4027 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,Z873,Z1958,Z3317⟩,⟨⟨(R u71 Z321 71),(R Z4118 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1119,Z2329,Z3531⟩,⟨Z490,(R u89 Z1378 89),Z2579,Z3775⟩,⟨(R Z675 u30 30),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2811 56),(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4047 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z905 84),(R u57 Z2074 57),Z3351⟩,⟨⟨(R u71 Z366 71),(R Z4137 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1158 71),Z2366,Z3591⟩,⟨Z529,Z1532,(R (R Z2644 u113 113) u123 123),Z3827⟩,⟨(R u7 Z720 7),(R u36 Z1723 36),(R (R u56 Z2880 56) u64 64),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4065,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,(R Z2169 u122 122),Z3425⟩,⟨⟨Z444,Z4156,Z444,Z444⟩,(R u56 Z1202 56),(R Z2406 u48 48),Z3656⟩,⟨Z576,Z1553,(R u37 Z2716 37),Z3875⟩,⟨(R Z780 u48 48),(R u36 Z1773 36),(R u57 Z3116 57),Z3970⟩⟩,⟨⟨⟨Z261,Z4087,Z261,Z261⟩,(R Z1049 u5 5),Z2256,Z3469⟩,⟨Z470,(R u121 (R u89 Z1280 89) 121),Z2483,Z3716⟩,⟨(R Z621 u5 5),Z1579,Z2770,Z3902⟩,⟨Z802,(R u101 Z1898 101),(R (R Z3234 u59 59) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,Z884,(R u37 (R u7 Z1974 7) 37),Z3322⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4122,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1125,Z2346,Z3564⟩,⟨Z497,Z1447,(R (R Z2591 u113 113) u122 122),Z3782⟩,⟨Z699,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2824,Z3930⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4051,(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,Z2124,Z3373⟩,⟨⟨(R u1 Z389 1),Z4141,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),Z2371,Z3613⟩,⟨Z541,Z1536,(R u56 Z2648 56),Z3833⟩,⟨(R u71 Z733 71),(R u36 Z1728 36),(R (R u56 Z2884 56) u64 64),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4070,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1012 84),(R (R Z2193 u44 44) u59 59),Z3433⟩,⟨⟨Z452,Z4161,Z452,Z452⟩,(R u84 Z1219 84),Z2415,Z3665⟩,⟨Z587,Z1557,(R u101 Z2736 101),Z3879⟩,⟨Z787,(R u36 Z1825 36),(R (R Z3179 u58 58) u64 64),Z3974⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4092,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1075 u69 69),Z2265,Z3495⟩,⟨Z477,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u57 Z2499 57),Z3722⟩,⟨Z632,Z1584,Z2786,Z3906⟩,⟨Z811,Z1905,(R u128 Z3291 128),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z892 84),(R u101 (R u71 Z2000 71) 101),Z3327⟩,⟨⟨(R u7 Z339 7),Z4128,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),(R Z2351 u48 48),Z3570⟩,⟨Z509,(R Z1473 u25 25),Z2601,Z3787⟩,⟨Z703,(R Z1653 u92 92),Z2850,Z3936⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,Z935,(R Z2142 u58 58),Z3386⟩,⟨⟨(R u65 Z415 65),Z4146,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1177,Z2375,Z3617⟩,⟨Z551,Z1540,Z2675,Z3840⟩,⟨(R u71 Z745 71),Z1756,(R u57 Z2926 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4074,(R u36 Z159 36),(R u36 Z159 36)⟩,(R (R u84 Z1020 84) u92 92),(R (R Z2219 u105 105) u123 123),Z3439⟩,⟨Z456,(R u121 (R u89 Z1265 89) 121),Z2465,Z3674⟩,⟨(R Z596 u92 92),Z1562,(R u56 Z2755 56),Z3883⟩,⟨Z794,(R (R u36 Z1842 36) u44 44),(R (R Z3183 u30 30) u58 58),Z3979⟩⟩,⟨⟨⟨Z290,(R Z4098 u60 60),Z290,Z290⟩,(R Z1097 u30 30),(R u37 Z2284 37),Z3505⟩,⟨Z481,(R u89 Z1320 89),Z2548,Z3749⟩,⟨(R Z647 u69 69),Z1589,Z2798,Z3910⟩,⟨(R u1 Z823 1),(R u37 Z1914 37),(R u128 Z3297 128),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z901 84),(R u56 (R u36 Z2030 36) 56),Z3335⟩,⟨⟨(R u7 Z343 7),Z4132,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1145 7),Z2359,Z3577⟩,⟨Z522,Z1527,(R Z2618 u59 59),Z3806⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),(R u56 Z2862 56),Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z947 84),(R (R Z2164 u105 105) u122 122),Z3401⟩,⟨⟨(R u89 (R u65 Z427 65) 89),(R Z4151 u48 48),(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,(R u56 Z1191 56),Z2382,Z3645⟩,⟨(R (R Z569 u28 28) u44 44),Z1545,(R (R Z2694 u100 100) u120 120),Z3866⟩,⟨Z764,(R Z1760 u100 100),(R u57 Z3106 57),Z3963⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4082,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1025,Z2250,Z3446⟩,⟨Z460,(R u121 (R u89 Z1274 89) 121),(R u128 Z2475 128),Z3710⟩,⟨Z602,Z1568,(R u56 Z2765 56),Z3895⟩,⟨Z798,(R u101 Z1889 101),(R (R Z3209 u122 122) u125 125),Z4002⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4102,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1102 u30 30),(R u37 Z2294 37),Z3524⟩,⟨Z485,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2563 u58 58),Z3756⟩,⟨Z654,Z1603,Z2806,Z3921⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),(R u128 Z3306 128),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z881,(R u37 (R u7 Z1962 7) 37),Z3318⟩,⟨⟨(R u71 Z330 71),(R Z4119 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1122,Z2335,Z3534⟩,⟨Z491,(R u89 Z1379 89),(R (R Z2588 u113 113) u122 122),Z3776⟩,⟨(R Z678 u30 30),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2813 56),Z3927⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4048,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z906 84),(R u57 Z2076 57),Z3352⟩,⟨⟨(R u71 Z368 71),Z4138,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),Z2367,Z3593⟩,⟨Z535,Z1533,(R Z2645 u123 123),Z3828⟩,⟨(R u7 Z722 7),(R u36 Z1724 36),(R (R u56 Z2881 56) u64 64),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4066,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z999 84),Z2170,Z3427⟩,⟨⟨Z446,Z4157,Z446,Z446⟩,(R Z1203 u20 20),Z2409,Z3658⟩,⟨Z577,Z1554,(R u37 Z2719 37),Z3876⟩,⟨(R Z782 u48 48),Z1791,(R u57 Z3117 57),Z3971⟩⟩,⟨⟨⟨Z264,(R Z4089 u48 48),Z264,Z264⟩,Z1051,Z2259,Z3472⟩,⟨Z472,Z1288,(R u57 Z2490 57),Z3718⟩,⟨(R Z623 u5 5),Z1580,Z2771,Z3903⟩,⟨Z803,(R u101 Z1899 101),(R (R Z3236 u59 59) u64 64),(R Z4010 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4033,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z885 u20 20),(R u101 (R u71 Z1988 71) 101),Z3324⟩,⟨⟨Z334,Z4123,Z334,Z334⟩,Z1126,Z2347,Z3566⟩,⟨Z499,(R (R Z1469 u25 25) u30 30),(R (R Z2592 u113 113) u122 122),Z3783⟩,⟨Z700,(R u128 Z1636 128),Z2832,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4052,(R u65 Z64 65),(R u65 Z64 65)⟩,Z915,(R (R Z2138 u44 44) u58 58),Z3382⟩,⟨⟨(R u1 Z392 1),Z4142,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),Z2372,Z3614⟩,⟨Z545,Z1537,(R u36 Z2650 36),Z3835⟩,⟨(R u71 Z736 71),Z1729,(R (R u56 Z2885 56) u64 64),(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u84 Z1017 84) u92 92),(R (R Z2194 u44 44) u59 59),Z3434⟩,⟨⟨Z453,(R Z4165 u60 60),Z453,Z453⟩,(R u84 Z1220 84),Z2418,Z3666⟩,⟨Z590,Z1558,(R (R Z2748 u113 113) u125 125),Z3880⟩,⟨Z788,(R (R u36 Z1839 36) u44 44),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3975⟩⟩,⟨⟨⟨Z284,Z4093,Z284,Z284⟩,Z1076,Z2268,Z3500⟩,⟨Z478,(R (R (R Z1313 u25 25) u30 30) u58 58),(R u57 Z2503 57),Z3724⟩,⟨Z635,Z1585,Z2788,Z3907⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),(R u128 Z3293 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4039,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z894 84),Z2011,Z3328⟩,⟨⟨(R u7 Z340 7),Z4129,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),(R Z2352 u48 48),Z3572⟩,⟨Z512,(R u89 Z1484 89),Z2607,Z3789⟩,⟨Z704,(R u37 (R u1 Z1666 1) 37),(R Z2855 u120 120),Z3937⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4057,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z938 u20 20),(R (R Z2143 u44 44) u58 58),Z3388⟩,⟨⟨(R u65 Z418 65),(R Z4147 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1182,Z2376,Z3618⟩,⟨Z557,Z1541,(R u84 Z2677 84),Z3841⟩,⟨(R u71 Z749 71),Z1757,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z3958⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4076 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R u84 Z1021 84) u92 92),(R (R Z2220 u105 105) u123 123),Z3441⟩,⟨Z457,(R u121 (R u89 Z1268 89) 121),(R u128 Z2467 128),Z3677⟩,⟨(R Z597 u92 92),Z1563,Z2758,Z3884⟩,⟨Z795,(R (R u36 Z1843 36) u44 44),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3999⟩⟩,⟨⟨⟨Z291,Z4099,Z291,Z291⟩,(R Z1098 u30 30),(R u37 Z2285 37),Z3506⟩,⟨Z482,(R (R Z1340 u92 92) u122 122),Z2551,Z3752⟩,⟨(R Z651 u69 69),Z1597,Z2799,Z3914⟩,⟨(R u1 Z827 1),Z1931,(R u128 Z3300 128),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4043 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z902 84),(R (R Z2060 u100 100) u120 120),Z3337⟩,⟨⟨(R u7 Z344 7),(R Z4133 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1146 7),Z2361,Z3578⟩,⟨Z523,Z1528,(R Z2619 u59 59),Z3821⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),(R u56 Z2863 56),Z3944⟩⟩,⟨⟨⟨Z87,(R Z4062 u60 60),Z87,Z87⟩,(R u84 Z948 84),(R (R Z2166 u105 105) u122 122),Z3410⟩,⟨⟨Z440,(R Z4152 u48 48),Z440,Z440⟩,Z1196,Z2394,Z3652⟩,⟨(R (R Z570 u28 28) u44 44),Z1546,Z2700,Z3868⟩,⟨Z770,(R Z1761 u100 100),(R u57 Z3110 57),Z3964⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4084,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1028,Z2252,Z3449⟩,⟨Z462,(R u121 (R u89 Z1276 89) 121),(R u128 Z2477 128),Z3712⟩,⟨Z605,Z1569,(R u56 Z2766 56),Z3896⟩,⟨Z799,(R u101 Z1890 101),Z3211,Z4003⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4114,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1111,(R u101 Z2304 101),Z3525⟩,⟨Z486,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2565 u58 58),Z3757⟩,⟨Z656,Z1606,(R u56 Z2807 56),Z3922⟩,⟨Z864,(R u101 Z1939 101),(R u128 Z3309 128),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,Z882,(R u37 (R u7 Z1971 7) 37),Z3319⟩,⟨⟨(R u71 Z331 71),Z4120,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1123,Z2336,Z3545⟩,⟨Z493,(R u89 Z1381 89),(R (R Z2589 u113 113) u122 122),Z3778⟩,⟨Z680,(R (R Z1630 u30 30) u64 64),(R u56 Z2815 56),Z3928⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,(R u57 Z2080 57),Z3353⟩,⟨⟨Z386,Z4139,Z386,Z386⟩,(R u71 Z1163 71),Z2368,Z3596⟩,⟨Z538,Z1534,(R (R Z2646 u113 113) u123 123),Z3829⟩,⟨(R u7 Z723 7),(R u36 Z1726 36),(R u56 Z2882 56),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1003 84),Z2188,Z3428⟩,⟨⟨Z447,(R Z4159 u60 60),Z447,Z447⟩,(R u84 Z1209 84),Z2411,Z3661⟩,⟨Z579,Z1555,Z2722,Z3877⟩,⟨(R Z783 u48 48),(R Z1813 u100 100),(R u57 Z3118 57),Z3972⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z4090 u48 48),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1058,Z2261,Z3488⟩,⟨Z473,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u57 Z2493 57),Z3719⟩,⟨Z628,Z1581,Z2773,Z3904⟩,⟨Z804,(R u101 Z1901 101),(R u128 Z3245 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z887 u20 20),(R u101 (R u71 Z1997 71) 101),Z3325⟩,⟨⟨(R u7 Z335 7),(R Z4126 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1127,Z2348,Z3568⟩,⟨Z500,(R (R Z1470 u25 25) u30 30),(R Z2593 u122 122),Z3784⟩,⟨Z701,(R u128 Z1642 128),Z2843,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4054,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R (R Z2140 u44 44) u58 58),Z3384⟩,⟨⟨(R u1 Z398 1),(R Z4144 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1171 71),Z2373,Z3615⟩,⟨Z546,Z1538,(R u56 (R u36 Z2653 36) 56),Z3837⟩,⟨(R u71 Z739 71),Z1732,(R u57 Z2923 57),Z3954⟩⟩,⟨⟨⟨Z141,(R Z4072 u48 48),Z141,Z141⟩,(R (R u84 Z1018 84) u92 92),(R (R Z2195 u44 44) u59 59),Z3436⟩,⟨⟨Z454,(R Z4166 u60 60),Z454,Z454⟩,(R u84 Z1225 84),Z2432,Z3668⟩,⟨(R Z593 u92 92),Z1559,Z2753,Z3881⟩,⟨Z790,(R (R u36 Z1840 36) u44 44),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z285,Z4094,Z285,Z285⟩,Z1077,Z2276,Z3501⟩,⟨Z479,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2511,Z3743⟩,⟨Z644,Z1586,Z2796,Z3908⟩,⟨(R u1 Z817 1),(R u37 Z1910 37),(R u128 Z3294 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,(R u56 (R u36 Z2023 36) 56),Z3331⟩,⟨⟨(R u7 Z341 7),Z4130,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1141 7),(R Z2353 u48 48),Z3574⟩,⟨Z514,Z1487,(R Z2615 u59 59),Z3791⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1672 1) 37),(R Z2856 u120 120),Z3938⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4058 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z940 u20 20),Z2154,Z3390⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R Z4148 u48 48),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,Z1184,Z2378,Z3619⟩,⟨(R Z567 u28 28),Z1543,(R u84 Z2682 84),Z3854⟩,⟨Z758,Z1758,(R u128 Z3095 128),Z3959⟩⟩,⟨⟨⟨Z178,Z4077,Z178,Z178⟩,(R (R u84 Z1022 84) u92 92),(R Z2221 u123 123),Z3443⟩,⟨Z458,(R u121 (R u89 Z1270 89) 121),(R u128 Z2473 128),Z3707⟩,⟨(R Z598 u92 92),Z1565,Z2762,Z3885⟩,⟨Z796,(R (R u36 Z1844 36) u44 44),(R u128 Z3199 128),Z4000⟩⟩,⟨⟨⟨Z293,Z4100,Z293,Z293⟩,(R Z1100 u30 30),(R u37 Z2287 37),Z3519⟩,⟨Z483,Z1341,Z2560,Z3754⟩,⟨Z652,Z1598,(R Z2800 u120 120),Z3918⟩,⟨(R u1 Z830 1),(R u101 Z1936 101),(R u128 Z3302 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z903 84),(R u57 Z2067 57),Z3339⟩,⟨⟨Z360,Z4134,Z360,Z360⟩,(R u7 Z1148 7),Z2362,Z3579⟩,⟨Z525,Z1529,(R (R Z2641 u113 113) u123 123),Z3823⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),(R u56 Z2866 56),Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4063,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z950 84),(R (R Z2167 u105 105) u122 122),Z3412⟩,⟨⟨Z441,Z4153,Z441,Z441⟩,(R u56 Z1197 56),Z2401,Z3653⟩,⟨(R (R Z571 u28 28) u44 44),Z1550,(R u37 Z2703 37),Z3873⟩,⟨Z772,(R Z1762 u100 100),(R u57 Z3111 57),Z3965⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4085,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1032,Z2253,Z3452⟩,⟨Z467,(R u121 (R u89 Z1277 89) 121),(R u128 Z2478 128),Z3713⟩,⟨Z609,Z1571,(R u56 Z2767 56),Z3898⟩,⟨Z800,(R u101 Z1891 101),(R (R Z3232 u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4115,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1112,(R u101 Z2311 101),Z3528⟩,⟨Z487,(R (R Z1366 u28 28) u59 59),(R Z2566 u58 58),Z3763⟩,⟨Z659,Z1614,(R u56 Z2808 56),Z3923⟩,⟨Z869,(R u101 Z1940 101),(R u128 (R Z3314 u120 120) 128),Z4025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
