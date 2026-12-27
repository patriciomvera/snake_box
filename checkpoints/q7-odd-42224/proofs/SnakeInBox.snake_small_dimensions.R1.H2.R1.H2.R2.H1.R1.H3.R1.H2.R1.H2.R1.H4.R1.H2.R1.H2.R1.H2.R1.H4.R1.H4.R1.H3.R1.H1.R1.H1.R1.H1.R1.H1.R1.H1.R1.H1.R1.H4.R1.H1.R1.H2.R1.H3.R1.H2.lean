import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 116560715481146) (lf 286739) (lf 286739)) (lf 99517413499043) (lf 6510223437) (lf 7449862207)) (node (lf 1695903) (lf 1062944631225090188) (lf 14698569883) (lf 3506485)) (node (lf 30238650343447) (lf 11437260579116744491030) (lf 15638225093) (lf 3482023)) (node (lf 6375612447) (lf 1614019) (lf 7449927727) (lf 138548666662936))) (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 14698569875) (lf 3260675)) (node (lf 1812111379) (lf 16040452263) (lf 68725718556701) (lf 3440961)) (node (lf 18143619751945) (lf 94905178124557991190806554) (lf 128108608413863) (lf 3359103)) (node (lf 14966841503) (lf 4765294601) (lf 811059) (lf 98967321215016))) (node (node (node (lf 1237127) (lf 126458870415456) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 14564352199) (lf 3211543)) (node (lf 29139004497941) (lf 1466419) (lf 9298167940976811344076) (lf 3342667)) (node (lf 32437673631771) (lf 4362592303) (lf 7315742763) (lf 12080701492)) (node (lf 87046200935750735069642768) (lf 1794243) (lf 2097368) (lf 11543273516))) (node (node (lf 24740957888517) (lf 58827831861283) (lf 15101272217) (lf 3522845)) (node (lf 99516339658901) (lf 12282388627) (lf 12986944728738600517664) (lf 3490145)) (node (lf 85837127537679366701088780) (lf 864796144299262110) (lf 13429788191944845393964) (lf 16912449543)) (node (lf 2886000675) (lf 14832738501) (lf 16846119099) (lf 123157382692916)))) (node (node (node (node (lf 1335429) (lf 12885450816) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 6510223377) (lf 1720442135247568958)) (node (lf 5435957261) (lf 1433647) (lf 68725987057755) (lf 3424567)) (node (lf 10268893331) (lf 11437512784544503480342) (lf 129757943185604) (lf 3391859)) (node (lf 6375596055) (lf 1613893) (lf 131407076245678) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 12544200349672429731908) (lf 3350935)) (node (lf 10134659219) (lf 385069) (lf 139103053766869) (lf 3227975)) (node (lf 10330573015638421454856) (lf 138001528610971) (lf 1071984270166769830) (lf 3473791)) (node (lf 53328528793625) (lf 12101532530699875680264) (lf 2056403) (lf 11274838056))) (node (node (lf 22541666164741) (lf 92919941079177) (lf 118761350283414) (lf 3408153)) (node (lf 46732801155093) (lf 3557187603) (lf 9298167940976408625308) (lf 3424597)) (node (lf 10404368998033204142098) (lf 4228341807) (lf 16846266603) (lf 12483354682)) (node (lf 106113677893785) (lf 1679437) (lf 1024123) (lf 116559775957036))) (node (node (lf 112711552868493) (lf 129204227498147) (lf 15101272217) (lf 3260711)) (node (lf 117110136316053) (lf 1482805) (lf 123709890961569) (lf 3408231)) (node (lf 88521223397517) (lf 4362592289) (lf 16980484301) (lf 94568200896536)) (node (lf 12013838499) (lf 14832738445) (lf 208915598884972) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (lf 11342749829) (lf 1728595) (lf 17249050817)) (node (lf 5436088337) (lf 909359) (lf 53332555767885) (lf 3359035)) (node (lf 100615985488019) (lf 104465887019158) (lf 129757942939812) (lf 3219847)) (node (lf 10805829783) (lf 13758931077) (lf 1657385143260479568) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 15033172047) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 12544200349672429617172) (lf 3547567)) (node (lf 12013723795) (lf 4362444841) (lf 139103322218709) (lf 3424585)) (node (lf 88520954929289) (lf 1126004372998013082) (lf 7047274537) (lf 10201653272)) (node (lf 53328528777241) (lf 745549) (lf 1728691) (lf 116559507521576))) (node (node (lf 2751668233) (lf 127554691580068) (lf 6510288981) (lf 3522841)) (node (lf 83417800140907063963435012) (lf 3959840803) (lf 12913153249393756454942) (lf 3277149)) (node (lf 102814874558611) (lf 96111964126363120197550110) (lf 16846250155) (lf 1695751)) (node (lf 106113677861009) (lf 6241755205) (lf 1007723) (lf 100067638165556))) (node (node (lf 647185) (lf 1053937981860438178) (lf 6376087579) (lf 3457321)) (node (lf 117110136283269) (lf 1387137825643986964) (lf 7181492323) (lf 3539303)) (node (lf 720662262378037388) (lf 17181450430) (lf 1135037413930401964) (lf 105563317338136)) (node (lf 1351717) (lf 647239) (lf 141304224768237) (lf 123157516910646)))) (node (node (node (node (lf 1089541) (lf 1695811) (lf 1089541) (lf 1089541)) (lf 12148056197) (lf 14698586323) (lf 3187075)) (node (lf 10805715081) (lf 11745452199) (lf 53332555702301) (lf 3277119)) (node (lf 1253401) (lf 1531963) (lf 108203214782563847118798886) (lf 3441021)) (node (lf 12819095707) (lf 12027736546106338197510) (lf 1007715) (lf 123155772080156))) (node (node (node (lf 188423) (lf 16913129596) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 990910679573217428) (lf 3260687)) (node (lf 29138736029715) (lf 532521) (lf 139103053717709) (lf 3162443)) (node (lf 972861642219094152) (lf 35738356244535) (lf 15638257833) (lf 11275395112)) (node (lf 53328528744465) (lf 1794253) (lf 7986798647) (lf 98967589650476))) (node (node (lf 684626317392527492) (lf 1400875) (lf 15101272277) (lf 3326235)) (node (lf 99516339626131) (lf 12148170915) (lf 1843297) (lf 3375457)) (node (lf 1286173) (lf 106115691372719) (lf 7315742765) (lf 15033171975)) (node (lf 8265006124671624741008) (lf 6241755149) (lf 16980599019) (lf 13087703092))) (node (node (lf 1433745) (lf 130303739125901) (lf 14832853147) (lf 3375413)) (node (lf 7822230218758660702340) (lf 99517749035156) (lf 1859747) (lf 3375473)) (node (lf 990879889489035404) (lf 565315) (lf 909415) (lf 13892780056)) (node (lf 29139809902597) (lf 1695943) (lf 140754468946140) (lf 12482797626))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157785346106) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185315) (lf 663629) (lf 1720442135784570974)) (node (lf 1695919) (lf 129753983303820) (lf 9224371956933029675162) (lf 3522869)) (node (lf 10256524826167014998022) (lf 11437512784544503578662) (lf 15906660517) (lf 3506545)) (node (lf 2080595991) (lf 1630403) (lf 131407411994799) (lf 92369446043676))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 1744981) (lf 3285391)) (node (lf 3422724115) (lf 16040583343) (lf 68725718491165) (lf 3506497)) (node (lf 10330320810210796666888) (lf 105015911276715) (lf 1071984270166999238) (lf 3383707)) (node (lf 1318945) (lf 5436383241) (lf 679987) (lf 100066832859176))) (node (node (node (lf 1368199) (lf 138553498501216) (lf 1368199) (lf 1368199)) (lf 2751782949) (lf 14564253847) (lf 3227927)) (node (lf 46731190542357) (lf 3691421747) (lf 8265136760400524181660) (lf 3490125)) (node (lf 32437539397651) (lf 4362592287) (lf 7449960491) (lf 12214255623)) (node (lf 87046201075363972919820304) (lf 1925315) (lf 1900760) (lf 13087637548))) (node (node (lf 95117487743109) (lf 10994736874783114616866) (lf 1777817) (lf 3440927)) (node (lf 117108525703317) (lf 12550824099) (lf 12986944728738332016672) (lf 3514795)) (node (lf 10478164982626875818004) (lf 864796144030826654) (lf 16980484331) (lf 16912539772)) (node (lf 6644097059) (lf 15906480325) (lf 1135045110511911098) (lf 126455917625396)))) (node (node (node (node (lf 1597573) (lf 13087801408) (lf 1597573) (lf 1597573)) (lf 11611218085) (lf 663569) (lf 1720439936224313406)) (node (lf 139273) (lf 385067) (lf 68725718605909) (lf 3473719)) (node (lf 100615985504407) (lf 93696104730988573316399126) (lf 129757943185572) (lf 3252619)) (node (lf 6375858207) (lf 5704884293) (lf 909421) (lf 102265050841116))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 96218610196643) (lf 12544200349672429731860) (lf 3449251)) (node (lf 10403094675) (lf 4362461225) (lf 121510733455517) (lf 3342663)) (node (lf 10330573015638421438472) (lf 855786745484361882) (lf 1071983720075411622) (lf 3506559)) (node (lf 53330676293663) (lf 12101532535097922191368) (lf 2056371) (lf 13087604776))) (node (node (lf 22541666230281) (lf 128104447402149) (lf 122060287819926) (lf 3424537)) (node (lf 29139004465157) (lf 3959873587) (lf 1826911) (lf 3473749)) (node (lf 10404369013426366930962) (lf 4228341791) (lf 15906726059) (lf 12885426183)) (node (lf 123705863938201) (lf 5436448837) (lf 8389615723) (lf 123156845821996))) (node (node (lf 95118293049477) (lf 129205167038635) (lf 1794139) (lf 3309863)) (node (lf 99516339626117) (lf 169328347856932) (lf 9445746397716005191840) (lf 3424615)) (node (lf 121506572230805) (lf 175926223028256) (lf 16980484269) (lf 98966247473176)) (node (lf 15235063971) (lf 15906480269) (lf 208915598884956) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 6107603027) (lf 141304224555201)) (node (lf 663569) (lf 7449468971) (lf 68725987057749) (lf 3391803)) (node (lf 12282159251) (lf 100617260679318) (lf 1892455) (lf 3375485)) (node (lf 12819112095) (lf 14295801989) (lf 1007735) (lf 10469629980))) (node (node (node (lf 13221798021) (lf 15034081376) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 117112149942421) (lf 3162383)) (node (lf 12013756563) (lf 368681) (lf 123709890928797) (lf 3457353)) (node (lf 720660063086346376) (lf 1126002723126591642) (lf 7047274537) (lf 10469212167)) (node (lf 53328528777233) (lf 12175328519692063703106) (lf 137454121795762) (lf 123156577386536))) (node (node (lf 92918464454789) (lf 1044928033423917192) (lf 53332287332377) (lf 3195163)) (node (lf 86321931657363) (lf 3959840787) (lf 15101321435) (lf 3293535)) (node (lf 120409073885339) (lf 106115691405495) (lf 9224444023324234498218) (lf 1695879)) (node (lf 123708011454617) (lf 7315497029) (lf 1007707) (lf 102266661453876))) (node (node (lf 9961593105864873607174) (lf 1053944579064422562) (lf 14967087323) (lf 3522857)) (node (lf 6641530511650192507012) (lf 169328347742228) (lf 6913024035) (lf 3391851)) (node (lf 990879889489084564) (lf 140750441922720) (lf 1957999) (lf 10201096216)) (node (lf 24741763391523) (lf 778319) (lf 141304224768221) (lf 126456051843126)))) (node (node (node (node (lf 2483134469) (lf 1695939) (lf 2483134469) (lf 2483134469)) (lf 6641602578041397330052) (lf 14295916691) (lf 3195139)) (node (lf 936836693155217544) (lf 12819226795) (lf 68725987057693) (lf 3350935)) (node (lf 18143619768341) (lf 11585104751532957909034) (lf 108203214755541699262988326) (lf 3473789)) (node (lf 14966579355) (lf 1035941177349128326) (lf 1007699) (lf 126454307012636))) (node (node (node (lf 319495) (lf 123159530176596) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 972894631594852500) (lf 3293455)) (node (lf 46730922074131) (lf 335889) (lf 121510330736797) (lf 3195211)) (node (lf 972865490711134344) (lf 35738356244511) (lf 15638257833) (lf 11543085063)) (node (lf 53330676293657) (lf 1925325) (lf 17248887001) (lf 100067101294636))) (node (node (lf 756683911430455428) (lf 32438747504683) (lf 1777877) (lf 3375389)) (node (lf 117108525670547) (lf 12148170899) (lf 53332690051105) (lf 3408225)) (node (lf 51129237069845) (lf 106115691372703) (lf 8389501005) (lf 15033491552)) (node (lf 8265006124671490523280) (lf 100344827939109294114897932) (lf 16980599003) (lf 12080242740))) (node (node (lf 1695889) (lf 130303739076749) (lf 14967070931) (lf 3391797)) (node (lf 7822230220957885309060) (lf 99517749035156) (lf 15772475619) (lf 3408241)) (node (lf 2214846491) (lf 581699) (lf 7449927727) (lf 116558433779736)) (node (lf 95119098552483) (lf 1827023) (lf 139105000063196) (lf 13087752250))))) (node (node (node (node (node (lf 1106053) (lf 126456320278586) (lf 1106053) (lf 1106053)) (lf 12148056227) (lf 6510223437) (lf 1720442135784570942)) (node (lf 927837191354318982) (lf 1062944631225090188) (lf 1810525) (lf 3359031)) (node (lf 10256632915856606773254) (lf 11437512784544503578646) (lf 15906709669) (lf 3539313)) (node (lf 6375596059) (lf 1728707) (lf 131407344877774) (lf 94568469331996))) (node (node (node (lf 10000343173) (lf 15435874371) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 51132995624981) (lf 3293443)) (node (lf 5570207763) (lf 1071961176664260774) (lf 105180088500219139439820828) (lf 3522881)) (node (lf 10330573015638421454868) (lf 105015911211163) (lf 1071984270166999206) (lf 3408255)) (node (lf 18144022470681) (lf 12101532535098593296452) (lf 13651140118577370775602) (lf 102265856147496))) (node (node (node (lf 1630343) (lf 138553901154406) (lf 1630343) (lf 1630343)) (lf 2751766537) (lf 122060287918278) (lf 3277079)) (node (lf 29138736029701) (lf 3959857203) (lf 9298167940976811344028) (lf 3375445)) (node (lf 50031738724379) (lf 34638576148511) (lf 109412288176133265261609002) (lf 12214919222)) (node (lf 106113677910173) (lf 1925339) (lf 17181769944) (lf 11543371820))) (node (node (lf 95118293082253) (lf 102816082665643) (lf 15101272277) (lf 3522847)) (node (lf 99516071190661) (lf 12550824083) (lf 12986944727638820388896) (lf 3539297)) (node (lf 10478164980977407000588) (lf 860289795624386718) (lf 15906726061) (lf 85772107743256)) (node (lf 11208532131) (lf 13758931085) (lf 2072701) (lf 138550545711156)))) (node (node (node (node (lf 1204359) (lf 12885549120) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 6510223377) (lf 14093861976347205419070)) (node (lf 5435957257) (lf 385063) (lf 51133398294557) (lf 3506487)) (node (lf 10671562903) (lf 100617327796375) (lf 127558517031076) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 5704818693) (lf 909417) (lf 105563585773596))) (node (node (node (lf 13221601413) (lf 14227767375) (lf 13221601413) (lf 13221601413)) (lf 100616656707747) (lf 12544182333624451366932) (lf 3482023)) (node (lf 14161191059) (lf 385065) (lf 139103053766813) (lf 3375433)) (node (lf 88520954929301) (lf 1126004372998078634) (lf 1908841) (lf 3539327)) (node (lf 18143888220177) (lf 12101532535098593296392) (lf 1859795) (lf 11274936360))) (node (node (lf 1677860873) (lf 128104447402121) (lf 122059885166742) (lf 3473689)) (node (lf 46732801187861) (lf 3691405347) (lf 6510338139) (lf 3490133)) (node (lf 10404369013426501148690) (lf 4228309039) (lf 16040943787) (lf 12886007872)) (node (lf 106113677893777) (lf 6241787981) (lf 8389615707) (lf 126455380754476))) (node (node (lf 112711552966797) (lf 102816082649251) (lf 6376104027) (lf 3375401)) (node (lf 117108525670533) (lf 169328347856916) (lf 9445746396616225063072) (lf 3457383)) (node (lf 88521223348365) (lf 141300197744801) (lf 15906480301) (lf 100065759117336)) (node (lf 11476983971) (lf 1695823) (lf 1711436586065690716) (lf 13893025846)))) (node (node (node (node (lf 1597603) (lf 126456722931776) (lf 1597603) (lf 1597603)) (lf 12148121765) (lf 5704933395) (lf 17248821441)) (node (lf 9731940489) (lf 7449468967) (lf 53332555767837) (lf 3440955)) (node (lf 12282224791) (lf 104465886920854) (lf 61029808365639) (lf 3391869)) (node (lf 14966595743) (lf 954875284410613892) (lf 974931) (lf 13892812828))) (node (node (node (lf 1105927) (lf 15436734566) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 121510599237781) (lf 3211535)) (node (lf 7748434236364146507923) (lf 532525) (lf 139103322218701) (lf 3490121)) (node (lf 7969714099905612644488) (lf 9224227823600260169882) (lf 860201) (lf 10470088732)) (node (lf 53330676293661) (lf 1695949) (lf 974951) (lf 126455112319016))) (node (node (lf 92919001325701) (lf 127554691580040) (lf 5973385241) (lf 3244315)) (node (lf 99516071190675) (lf 12282405043) (lf 15101321375) (lf 3318163)) (node (lf 120409073868947) (lf 106115691405487) (lf 1941613) (lf 14227767303)) (node (lf 8264866511433774596240) (lf 5167947789) (lf 1007675) (lf 105565196386356))) (node (node (lf 1187975) (lf 1417261) (lf 14832853203) (lf 3309867)) (node (lf 7822122132367603810436) (lf 12148162724) (lf 1892579) (lf 3178861)) (node (lf 990879889489084556) (lf 140750441922720) (lf 7449960551) (lf 13087473688)) (node (lf 29139809902627) (lf 909391) (lf 141304224653533) (lf 138550679928886)))) (node (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 1794259) (lf 3227907)) (node (lf 1204243) (lf 16040452267) (lf 68725718556749) (lf 3375425)) (node (lf 13745439023113) (lf 11585104751532957909018) (lf 108203214782563847118569510) (lf 3506557)) (node (lf 12819095703) (lf 5436399685) (lf 1007667) (lf 138548935098396))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (lf 8486322021408760414342) (lf 990909030104334484) (lf 3326223)) (node (lf 29139004465171) (lf 532497) (lf 139103053717661) (lf 3244363)) (node (lf 972865490711117960) (lf 4362592315) (lf 1908905) (lf 11543830572)) (node (lf 53330676293649) (lf 1794255) (lf 17181769944) (lf 102266124582956))) (node (node (lf 1155085) (lf 32438613270563) (lf 14564368537) (lf 3391773)) (node (lf 117110136283283) (lf 12550856883) (lf 53332690018337) (lf 3440993)) (node (lf 51129505521685) (lf 105015911309487) (lf 8389500973) (lf 15435874311)) (node (lf 2617548835) (lf 14832771277) (lf 16980598971) (lf 13893009460))) (node (node (lf 1302663) (lf 95119165653132) (lf 16846151899) (lf 3424565)) (node (lf 1237015) (lf 12148048020) (lf 15504007331) (lf 3441009)) (node (lf 2214846487) (lf 680003) (lf 909359) (lf 123155503644696)) (node (lf 99517145063587) (lf 1958095) (lf 140754468831452) (lf 12482895930))))) (node (node (node (node (node (lf 1204357) (lf 138550948364346) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 794705) (lf 1720442135784439870)) (node (lf 1187857) (lf 129753983254668) (lf 53332555817045) (lf 3408183)) (node (lf 100615582834835) (lf 11437512780695877238806) (lf 15637979301) (lf 3359091)) (node (lf 4228112407) (lf 1859779) (lf 131407344681134) (lf 98966515908636))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 51132995510293) (lf 3326211)) (node (lf 1812127763) (lf 3154485289) (lf 139103322218715) (lf 3547567)) (node (lf 10330573011789929414664) (lf 138001528610987) (lf 1044962122311188646) (lf 3441023)) (node (lf 35736342749209) (lf 12101460473105837752328) (lf 2056419) (lf 105564391079976))) (node (node (lf 1122313) (lf 10920940888539839889416) (lf 122060287918230) (lf 3375385)) (node (lf 46730922074117) (lf 3557187619) (lf 9298167940976811278492) (lf 3391829)) (node (lf 10404224882845128286226) (lf 4228341815) (lf 16040960235) (lf 12482723847)) (node (lf 106113677910169) (lf 1053962173398220994) (lf 2056315) (lf 13892943916))) (node (node (lf 112710479126669) (lf 102815948431523) (lf 14564368537) (lf 3178785)) (node (lf 117108257235077) (lf 6863008549520194945170) (lf 141302345490593) (lf 3359079)) (node (lf 10478164982626875768844) (lf 1581121) (lf 139104127639725) (lf 92369177608216)) (node (lf 11476967587) (lf 15906611405) (lf 1711436586065690716) (lf 102266795671606)))) (node (node (node (node (lf 1335431) (lf 13893107776) (lf 1335431) (lf 1335431)) (lf 12148088997) (lf 123159329751244) (lf 17249050849)) (node (lf 270353) (lf 516143) (lf 68725718605853) (lf 3522871)) (node (lf 12282175639) (lf 104465887019174) (lf 129757540286628) (lf 3187075)) (node (lf 10805829787) (lf 14295867589) (lf 893009) (lf 10469531676))) (node (node (node (lf 11074183301) (lf 14228774996) (lf 11074183301) (lf 11074183301)) (lf 127004935774371) (lf 12544200348022960848916) (lf 3514795)) (node (lf 10403111059) (lf 532527) (lf 123709890928845) (lf 3408201)) (node (lf 119307280507029) (lf 1126004372998078618) (lf 860263) (lf 10200743943)) (node (lf 35736342732825) (lf 12101532535098593280008) (lf 1859763) (lf 13892911144))) (node (node (lf 2751602697) (lf 92919873962120) (lf 1777753) (lf 3490073)) (node (lf 46732801122309) (lf 3691405331) (lf 6510338079) (lf 3539285)) (node (lf 102815008792731) (lf 4228309023) (lf 15772442795) (lf 1597575)) (node (lf 123708011454621) (lf 7315529805) (lf 8389615675) (lf 138550008840236))) (node (node (lf 918820095555379332) (lf 129205167022243) (lf 6241869851) (lf 3408169)) (node (lf 117110136348821) (lf 1387137825643986964) (lf 1859683) (lf 3506535)) (node (lf 121506840682645) (lf 12953567392) (lf 139104127393965) (lf 102264782405656)) (node (lf 8338730055520019054755) (lf 663631) (lf 208915598770268) (lf 116560447045686)))) (node (node (node (node (lf 873787397950718084) (lf 138551351017536) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185285) (lf 1745107) (lf 141304157438144)) (node (lf 10805715085) (lf 7449600047) (lf 68725987057741) (lf 3522875)) (node (lf 6715326495144419672198) (lf 855784546461073558) (lf 108203214782563847118798918) (lf 3416479)) (node (lf 10671579287) (lf 1630279) (lf 974899) (lf 116558702215196))) (node (node (node (lf 73735) (lf 16912449615) (lf 73735) (lf 73735)) (lf 127005875298467) (lf 990910679573217476) (lf 3244303)) (node (lf 1220629) (lf 368657) (lf 123709890863261) (lf 3539273)) (node (lf 972865490711134356) (lf 1564735) (lf 1908967) (lf 11274616839)) (node (lf 35736342700049) (lf 1679555) (lf 974903) (lf 138549740404776))) (node (node (lf 92919001391241) (lf 127554691563656) (lf 6510288921) (lf 3277083)) (node (lf 117108257235091) (lf 12550840499) (lf 1008928926708908190) (lf 3342687)) (node (lf 981871590655615122) (lf 106115691405471) (lf 8389501035) (lf 14228185172)) (node (lf 8265006124671624773784) (lf 7315628109) (lf 8255266875) (lf 12080144436))) (node (node (lf 1302673) (lf 130303739125925) (lf 16846135515) (lf 3178801)) (node (lf 7822230220957885309074) (lf 12148162708) (lf 1925347) (lf 3285391)) (node (lf 990878240020267148) (lf 17181450400) (lf 909419) (lf 10201194520)) (node (lf 29140078370853) (lf 1712335) (lf 140754468946156) (lf 105565599039546)))) (node (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 1728659) (lf 3252619)) (node (lf 1543675923) (lf 12819226791) (lf 51132995575837) (lf 3408193)) (node (lf 18143619768329) (lf 11585104749883086422042) (lf 128108608643239) (lf 3539325)) (node (lf 14966579351) (lf 5973270597) (lf 811091) (lf 94569274638376))) (node (node (node (lf 1122439) (lf 138552693194836) (lf 1122439) (lf 1122439)) (lf 8486322024707295297670) (lf 990910679573102740) (lf 3195157)) (node (lf 46732801122323) (lf 11215908652483279650832) (lf 139103053652125) (lf 3260747)) (node (lf 1269787) (lf 4362592311) (lf 1925227) (lf 12080021511)) (node (lf 87045020344130017658339344) (lf 1925327) (lf 2097384) (lf 105564659515436))) (node (node (lf 24740957921293) (lf 58827831877675) (lf 1843417) (lf 3473693)) (node (lf 86321931657349) (lf 12282388643) (lf 12986944728738600517712) (lf 3473761)) (node (lf 10477894764999764770828) (lf 105015911309471) (lf 7315497005) (lf 15436144742)) (node (lf 2885984291) (lf 15906513101) (lf 16846250171) (lf 116560312827956))) (node (node (lf 1433735) (lf 129753983303844) (lf 14967070875) (lf 3473717)) (node (lf 30238247673875) (lf 1499191) (lf 15772442787) (lf 3457393)) (node (lf 4228128799) (lf 811075) (lf 7449960551) (lf 126454038577176)) (node (lf 11342749859) (lf 1712209) (lf 8255299679) (lf 13893058618))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc49549ed85ba1c3e2ef826b0659199e10582868c6718cc03941bf80e606fc319c6330e1e199a4f5c20b0a210d9603c807706c927a62bc8804938f03344e349e7844a27962bc851c8c7317242f543318dee18e2195c3310b560caa4f1c3e709812786161894893bf01940b848938e46224a4eec3890a21276e0848446920b0ff41fc852882170c44187810b12092766087813693af08c4187467d8b9219f20e9c1c903a613124eac5730c09274e23a847308890d6e1ad8359010927461618870939f015c04d49cd8b3610a24e5c5950855132627a8522898b13241dc84c49393165c2ca887c938f19f417649c581fa111a495c749010919f633e892b0bd5270e07e84cb088d15362a682709383084428549bf858a0bc24dec5c90c0d26ee07f812693731124225841d09ad21f617686c190fa10aa1d9c6c1076526de22980c9136b04ac33d82ec936715542fd49b185860c1a4d7c409075923961898311053e2392364c9a30d9217aa4d6c5b105f526ae2d6852a93530be42d8843a934f1b7427249a5805201624d1c493085526862cd842a933f0b0c175499d820203fc30f46c78d8e0eac38b86ae93370874189499980a2101c1d7499785de26562d1842a8bdb17b44c9c6c90855264630a898f88be170233bc53d0a190afe15f867700e526360d884e48c97192c38686dd1317115c4bf498988ca25c630a85c091cf115c4b8464f91ce193a328c70d0c9518c631886508c6b18d403949878cf604aa338c0e905ed18b6316867087bf0f7c1ee85fc930b16ac17a4983841e0bd24c0c0c312e125fe20384e492fb044c18946bd8d7a0eca4bdc1af06d5220644086c692f3043c224497788a606ec092497588c6170a4b9c4630b8125c60d8896c92df11544b6c051025525ae23485c092d318442fe4967821e0c424b2c5390a15258e064842c92c30cdc1b741318262093a4afc5690a152576116830e8da30e3c28746bf8da2188e1d986230d7d256e036828692b30a640f6827292af1b8c327495584d60a124a9c2c510e1253e49c8211129d254616a8312929f094c285850d07c600a41ca494d8a6a101c1d6494b821e0c4a4a4c5b9044a0c0a4a3c32d065617840cb8156928b0894299824692870324179494185ba0d4c197493f88f2055a49ec53d0422094a49dc38f086d24e610883930a19134e269841d088921fe43f8690926f21a4497493581ce10ea35cc2350a49186630c86b9076524ce16282ea92631c4430d492f8b9217a2496c2c505e221a42f4492b8e1a1c62494c5470b0e0a8c14e832c83b716dc19f85790a62211a0ebc1d700ee076a493c19b08fe135a305c0c908aa0bb42d1842c8c13182c2c98608924b175418d48f38b2e167430346cd8392072c40946c98e3218be38686c88c5719f4340862b0c5e1c6436688f2924716dc1a38304924316742f5435f923602140a7835f065d246e132891a923f104c245842e923b15e42c846bb8d760eca48dc35d0659246616a82f6922f099c199491581c612f4489c41708712446136832c91d70d54475490f85860bc2486c909116e1e02485c25503ca095a484c49309c922de30885be8dcf22dc373490786a60c42482c2310109240e1058256920315e428c48ff89ea142247ec56b0a1523ee10082f48cbb1c5c32e48f989ea143219ac5e1066923de25088f58b9e17aa479c42f11e3166c2f548ef845a0b7c18948ed83a611a409d43eb84fa09fc1f5806e91d70d5c04248e984620d6418a48e78dc61c72472c1930109238e11882548cc318c433048e183fa0bd246fc2d905e9237620c8438919716b427c88cb0875236e25085ec91b31904329c7110ca5235e27288a7914e1b1a46ac2db01aa0bda469c56b0bed2346424869e919f0b5c17a481f903e005a466c757105e0212465c0d7002d1fee3fd8749002d232610782fc918f1f5430887e48cd31bdc33448c58a6e16f2461c6031183226c36c48bf8a0a0bd245ec2db05ed22ee2d7850c9173116c2e048b78e461be245ac3470c0d1a1634287230c8d22ce03983b30c6a1c4435d48b1896610e2457c4bd0bf122b629b85be8dc31b8c37048ab88ce170a454c4e10e2b1c54453c7170db5229620b84489147217437d48a191361be2443c2db01ba0bda390c8870e411a3e318868e913f14f4285489d8a5a170a44dc7230e41226607882fc8dd71bac3868726912f0b5418848958bba16ca449c6e70a3122462658602911f1c9c344c70d0d11223622d85c2911710642d94889844a1462443c7230d39221617686838c621a0a441c417088919ee33d88818e2e192243fc7230e2521f6433868090f7035c20d843890f312842f547078e0e169243bc0ef05f521d62dc85190b420c1a439c065050d18f6355862980e618a431e487183ee0baa437c1ed047d21b61c4842c90d70b142f682ed10d3213c38c48678c5e1b32432c2c505d9218e143828303ce09ca430c1bb10c1217e42f836a90c30dac2f5885f8d3e217638b871490b7119c2e04421884216ca42cc7230dcd215e39186848c3f000c039861b0e2218d230ec0030c3e187242ac2c305d91a9631886a490a71c5c363485180060ecc30e870b0d79213e315867c909b173c2f4484b82a60cca424c7170cf519de319870f0ced0f0e1e18016908f089428c85a1060515ee113857b0a311266202849909c9) (q (ReplayFast.packedGroup 6 0x255c024872714e6181c2678073066219d432b80008e1b0ae43868a2e9483002c520432180a2049a131c073066219d432b826302920c8253ac4cd099e22ca539c04b037204aa024c495036229a422985b70c8e1b1436c8049093213842728689099a1c9c3028577099e103445949ab93561132518c12b024a012c4ce470d85721c345184a39905e294451c404988a613640d88048949f002c5274a71882a10aa386ca1b0e1929be00a801300161b8a386c70d14b129b600a801300161bb252cc2b30f7d292620384530dbe193439484e512de18142438491018e15dc428470d868e09d4386861114922042386c3770bf2176c2fe856f0ace203c52880150e1929263088a2d08a629bc51382cb0baa29a440688090e9629644a482bb00a2248c0808453149218f40638a6c94d729740954a598baa16dc22982cb0d0e1a343448a6b0d26255c3938657063a181c0c2847114b129be16585d514d216dc406874b036206a40dc833100e618a432b86750d5600044a48923073203fc08f894d0d5a1a4444d831d0c0e11c40a440018baa1a1c34486930e4e0c7449286070c0a11c42a1800094db04ac52e894c94d71a3434486e10e4e181c30284cf099a15dc1988623081a12442724a698b6e088c2be8303111e1812523c779148d299e22f85bc94871ffc5214a6581920bb247cc3890a6e085447c4a6382e60bdc05982d90dfd29861b38a5f89b2185a52ec63b0c99290e5288a42948f29445234a5b85b6036417b4a598292028407f812494af10144594a558ad617f2529c5430007000c33a826294a317e42fe85d90bb615bc0054a4f8026005435d48d9829223640814a4d88a6014429a840712de109e1d7842709c9292e15887c8944b06c424a8453144a2602524c3470b6e0b2c4918a2b0605291e2fc85fd0bb2176c2b78a45802a004c37b4a438bf217f42ec85db0ade290600a80130ff528fe028894c9397005400986d28093030c09581250092012c51f849509ca10c41f783791456272c1814a3f904220c45158a14947b0e5c51dc05108ae253251cc5f90bfa17642ed856f0e6b005439a4a3794361e9a51ac7670186113c19c81af12f61a7c35086a310a61944370812b08be1ecc24a84e5074610c2519ca1b0fd128c650d87709457088c5154a2f8fee286c4034a2d8c22183c409425b84b6187a515c21f133928a61c68430944f030c308860f102612540d888e7144b101c4d3c651134d0a9e153899c83e7087c0f982468c7b0fc431e8398944714dc27a8a218a1a142c1f18394943f09744924a1d85621da250dc61106ed286630885c0942f0bd428285fc942b16dc1814a1380ca09f2508c5a90871283e41088310eb2187a496c2af0aae22ca437c35306dd20ae13389fb0029209e172870f0025208e161879105da2124343481f8bc2120a40dc4f70b65202e17282e307811fae0a985e112811f6616382c90c391d3e2f0874f065d1f0e029809a8eaf11e42f087570f570b8c199479185860c123bac2c306051d5e2f083c10e9e0b94199474f82aa0f0239ac0130e111c5e13282670d360212037c02d00dd1c46407826b0016203c133826b0e1b004c376470b8b9e24b200bc75b002d1bfe3b186fe8def1cc437b46f38e8a1bca376c74d0dd91b8e3a086e28e131d5c40f46d58ebe1b52369c7350da51b0e39c86c28d771cf435d43c78ea60f1a1c1c04507051c06021886e87370fe41cd469b8ea61a6a1ccc3f106f60e621e3c74f078d005600a83c68017002c1e3401380260f1a00bc823002d1bfe41580168def1dd400b46f38fd6005a376c80b002d1b8e3ec80168dab209c00b46d38f22005a361c7ab002d1aee3e180168d37206c00b43c18782005a1c1c383002d0e161c28016876f0edc00b43818702005a1c3c387002d189e34d86268cb31a6c32c40738daa01ca001c6d500051ad636a86d28c431bdc31046438e16190a354c70b0d511a9e38886ba8c371c4430d463f8e2218fa0c6c6a7031919ce35386728d631c3435845a58e2e16922a2c7170a891a4e38b869287b71b8c1ed46b38dc61ad2332c7010dfd198e38086ec8c771c0435945a58e1216922a2c6f30a890f6e36183da831b19940c646378cc60632039c63b00e5189631b80728007189400146218c42000a313c6270005267601c899c929f002c4a7435f85ba0d7a4c0c451130124a61fe892891970e1c46549a585ba0c422bdc5b90af525562b3895492370b7448d49238596248a114c03b045113461f984d0873300f41cc410580720412081c039020523ee01f89a4881f0b6447d439587020e5202dc03f00b5016601f805887ef0fdc20741178082045a437c29910dd08ee021823a8473010c11c423f808608fa26bc3fb09ad16161fe85848b0f0ff42c3458987fa162211ec04304790e6e1c1839a8a9b0a742a6492787f6249a506c9a10bd50cc619880729417040c498c003126219024e3c4a1138d282616482c703f2187230dc61b0005281e12c855504fd28161128246940716442bb82bb11651c8e38f831d0d2f1a9c34b46918e461a42500c175015605e24ffc11306211c1e3918706863f052418f49fd84ce0cb24fdc5df065927e613481ee93ef180c4fac4cb088900060a4800104c527ce08a8310932b265417643e987ce0fa414149f190d20bca4c9c9930bd527be087844a9257) (ReplayFast.packedGroup 6 0xdee22a837b06fa0de43eb86c712c52bf631d86ca95f723dc38a8af495f3114c20681b91211293622a80510926179c38f87190e3a18c435886e1149a253415d81a9055a18f257bc141034a058a57ac455080e06c44844a39880e14d42f387190e361c7435886650dc225342c884df055a0aec2bc8a3895e7179c1d78af18d621c62531c2d5142e0bdc017820114c52bbe22989a290c3124c4304aed85960d1c4a4888f145d2bae38c862f08612ba638c862f08512b664188ad895cf1e6c06c86d4823b04741834ae5882a10b2571c4cb13792b7e0be818909c10cee19d8adf06d52b8607580d90e110b4e16984150b492b7e0bd831c95bb05f40934345859604041a2431f8b46105418f43398d4e2ad419c88b2955f0bd417e82db05b22aba56dc2db0ded2b663ac882111651afe0d481010251129635f84a495af060c18e4ad58f320364075801695a71274568c55b0bcd2b3e16a891905ea086410a82050d7603643c24acd87de0fcc26f4acb85b61bca564c37d06f210a2541c3ef07ea164251bca83146e22ca563c04d025528ae1818a2b06092b1627c850e868b0d141824ac39072005400580130dfd2b062658606957f06ec1b54735905e1cd2522c5db0bb21de40058a449337091c07e899a8097012c0d6812a957b087428c4abb8bb2176c5374ab981fa0c4255bc2b305721efa31bcab5133a18d426781a90c6d2ad61a7834d0c692ace3ec86bc95630364557c0eb0ff529163bc85d90bb62912556c1b506d526ce2d489b29557036407586f6955308543e54aa7890e13821e6c039006e04a21e5c3cd079610c21c3c385070e16ca552c3ef07e6138a551c4050922137a547c93109a128de1be8379085928d62b585fa9263104c236842a8e0f1054276c931020906060bf81810c0d070e31981c289d70fd41f9860286ff0df41bf8706893317542678a8e87bf17541a483398afa1812015c0010f4a1ec43db802b146e1e8c19c84990ece16dc2ea83df03c228d44bd869d0d3e215c44d88531246181c07e84cb09d50f7e0dd87b30bf217642ed8a1b07be13b250dc7af14352a864c787b289d7111c275841114b21eca24cc7670f521cdc3d686110c1e1e9c3d981bb0932078254fc5730a4912662ea85b70376114c19c82cb018612544bd869d0d3e1a8c42b8691113619743708303124a181c30281670932139414a8543011229d2386c0eb0cd3084c17e41e18baa16dc19c82cb06d61a7442b86911136248c1818925063a19d4303860501fe040414a81e108e2052411486690cad00ae3d2802b0f421c3430887a715330b5415a89530f3d29de15a879e9473133c31e402b8f6200ac3b34a1b8016005400986c28057286c01587a68ceb0cf4517402b819219d42e08a39005519d63078a770f6500ae22f87b28003000433a802a9473032453b402b8fea00ac1598a390f9d0dd617b81e5005e036437f402b900e20fc3f28a9915361e0454e867911360dd419b8a2f00552a761628a6495332a6454dc2b9102d2a6640387e5058a1e0441f861510860ab415d8a6508a6175406487610cf21a0444d89570d6601444b7894d035218f44b08048952f132c54ac5790b6a180a549c0ab01f12a46209848708552a3e1a5860694730b544a9406980d2218a500c5d90ac617ea33ac675140228e452ac2b30f911cd6005873494670cf44bd4a018c220ae44084675800228cc33a82b9140229542df853705661efc3de87cd058a29941ba8679066e226c5174a8d81fa0c5a536c80f14d929565008a549517117c409467b928619ec4b74a8981922a1e43288490d3e2a1619e836a9397002c4e54a83807200dc0934a77867a21940dd88d106d5280630882b90fd20acc3df8a010b7618443a6860f0a6e15ac1cd85fb0b52176c513ca770891280630882b30f7e28b422986111402289c3c64a01901e15ac2fd85a70bb2176c284850b0066080c376801300da2802524c34106861892519ca49000228cc2fe85f90bb62a02519c2b90e1a28ca540c5690ac629be3ee8a6e94ff06ec0d7879889db117c2764a7d8fda005400580130de529ee14f81e5047529e615c87f69493184400082b90fd229244634a77822a135c2224a6381b21bb252cc453018612542154a498c22285c10a8a58948f0a7c11d4a3189ea14dc2854a2f8baa012250bc2d505e9254e10a82f4928b148c29382a10b0d19d633a8a4705661da247ec48709220eca47cc4f50a6e23f2386c5bf05aa285a33ac61104c70ae43b840498b6a15e4302400185721c3441f8781100e0004024407381920bbc33f862d00a2251406482ef0d0219fc4ab86b30c5a114c53980510a6a25bc123894d0352088c31e404986ee205a015c8ad1089000640b86151086000441b88290ec20124343802b1092254a024c453068e17542db82cb12920c0c422821d00a213d429b85250a4e15cc1cb8605129a1ac4393402b81920b2c1a385d514d2114c2db86870d1a215c34488490d26214c4ab80490e4e0bbc53986070c0a07d40fc84cf099a15dc518826309b629c2000c8c7000202dc06182fd0f3a298c015817880030acc40b86151086114c1a385d50b6e0b2c41b88290ec21f3c000894912460c0c42280ff043e014447c8535080e0ebc35686af0c76226c4298a490c0e136c218400185960d1c2ea8a6908a616dc34688570d12))) (q (ReplayFast.packedGroup 6 0x20142cb823514ca0e8412849c98afa0aa41478acf0c0a1f4c06489c8976302cc40385c90e8e1fe43fe85550ab6155c2ae8a750f7a0a3c1058049146220125cdc615100602cc403871d0dc22be438c86b1092617243a387f90ffa101c29a805109be0ebc51c838b0aae0ab453a49dd973627745d6880293bb2e6c26a876f14c2170c0dd80b3100e116c400840709260ae448487a50db6214c42e85ef0bd615542ae859b0f7a10a410589dc975f1c542f74bad88be170a5ccc393086d13565cc861508d213525ccc4630ffe1d242e1810f0a6e2e625d4c5e70e2a137a5cfc485093610e4071878a94c329844018b9f06ce2ea43b7844f09ab170c0878bad0892112c2d884d506220c4c14f8360975b1d2429b839a975703a410a89a894c302cc5308b9f8fee2ea43b7844f021e170c29b8b9e9753113c2e1853d0f4a115c4018a798c2a29e24fbc9f710012e9e24285ea9747126c31c4ba1925e0cfc42f4b9f88c61ffc3a4899117330e6c5b84b91872a15a41f08b858bf6169c2854b83889211140cf80a9022d2dee5bd8abe970312445ca4b71889611244dc85b1034227ca5a7c20705e92cc65188aa3970a1422520c40709c502ce0598a410fee14bc29a88050f4a240c15a87bc920715ac5d043a1841e1f4a059cb8116e216ec5988b6914821fdc40180b3074206ec5c148a789220e2c55188a708510e8620383a0884f17445c843a189c61b6442b889b074215cc2bc88051206109c5cc490389ea1492213c21d046a1f9c2db833f11e60c0a1d0c4e30dbe199436e86b105720ad43d287bd1206011c1d782b90f4a0e245d340b397022dc42dd8b3116d229043fb88030e8e1fe43fe84cb08c6116c3b788010376101c15e8b9f17460e241d0880509ea14242868555169e17d42f88591083a120c21385b300a202cc0f487a504221fea1d0c38b07121ff43fc874716d2200c52087f703760af45cf84070b6a0ae43d28ba70df2109c42c83a1055e145c2788a74974f164415a855513d61ef25d1c7fd0ff21d1c5b4880317022cc45b8845b100229043fb84630ede06ec2dd82bd173e101c26684cf17460ae43d28ba70c762ea25d3c7a50b6a101c0dd87470ff21ff436f82af09ca18d424886a7174e2ea61d78047056a2e965d28256974f13c435688590a32087415a8251174b082c3de4ba38ffa1fe43a38b9f080e133c40282af0c7a0e9435886fd0b220ae415a85550f4a1ef45d0c20b14612e7e20384cf0af215f42bb863d14ea12441c584e5173b2d641d244278e0a1bf438186310d621b84213812a973714f45ccc2b90f492dc62e18b7101f52e5e20b8436972b15e402486090ba229d25c8c5d311652e2e07082f696ff0e644a64b3196d229043fb8803089e170c5c88b310fce2e5440285791716115c228876f100216dc5b48417114a2d2407e810d0996135c30484a90e5a10e434780e916fd2e562278b938a6e170a5c7c4fb0b652e26073843b005204e2598cb69089e170c4018b8f1712115c2288b310ede2004290810f082e0c4c22382e105be06841c184d701ce12a421c4b9190060cdc19f87e717122e3e3a4839b16612e362e986029663113c22b84510ede2cc44004b8b8e920e6a5c4c44f08ae11443b78801021e2cc4290831494af103452b467b819219ea5c3c0c111cd28ae2d1859514552e1601983949707118c3b74b8196e22d7c3d24b7f8f221f4a5bec53b0b7d2dee46882ec96f31b845bbc40716ed290e52187bc96ef11442724b758a5a16fa5b9c85308552dc653c8a418c2229044b9876e948322dc52080fb8a7a1e9207bc0f7000e03ea5b7c1cd06ed290630885c108b620043088b6f0f1629042fc85fd0bb62d3a520c7ff095a12fc5a78a410bb217da558c20515612dbe5b48a2510052db61838685024d2dae064882296d3183c4c74b358a6208942bc8307166a14625b3c60f14cd15ee2bd899c93ef105c4fb4b6587c214425b1ca47112d2d86447804896bf14f42df4b5d8962183c2fc4b5b841a07f43fd4b598c761b7a5abc203042e0f0a5a7c7ff0ac615a452049a985f226a416d82d9169d2d5627a852696a716c421c4b5180a20eba5a7c39307012d3618383030c42061c322810296970dac4688a9c94c7298c3df4b4988b6220a5a2c299168927f617189fc968f0b940a8832e968b07b41384b4385860cfc1824a9b95362d0629e87b6967b081c4674b39840e285a305c84910a6182a54dcb39167a185454d4b3f805e03d2483c2dd120d2cf64c78b38967721644804b39908612540d88453018614f43db897f0dca18c44b74b0d961a2cde0c88116966b198c3454b338b3a1812598c10f11492cbe16f82e107012cb616682cf0c352cae2d6843a965326444014b2792a6085417e85af05b60b6428780310ff52c963018b2391421642590c6510db92c7e3fd8ab111792c762f488a30b212c6e2f4886905d52c66228843115220e2c4594b17953a2c5643488f49627149c2918b11854208e2440c881024d2c3e18e80a706360c742a081490cb20eca586c44d088a2c2e08b85bb033a0dca461c8c309bd22ee10a88bb12a52c2610a8219040a2c02583c2f705fa0b6c16c821504321aea582c99110812c0e4c887ca96031e1452d86ba95cf1e6c0758ae695ff1e2407586f2949b144c518855514992bae229849315d6179a363c2d505f1) (q (ReplayFast.packedGroup 6 0x170a4f4c05108ae04aa4f2c5dd0bc22b0a403c29b053e07ba3c5c20511bd1d264d085e68b17101c26f448f821e1174452442d891e2f121a8c0bd05d903ee0e681c5010902ce21687a50a7a162c023842d0f4a02cc40380fb0aba2e9207dc3510fce16dc05988070b92162c023842d0f4a29e42f4871310ae095410e80fb0fee0cfc5d0811f061103ee21687a50b16011c12b81f10166201c07d85c90bd21c74370871f0d0629e408c83510e9218544018ab11002101c4f28a790166201c4a189090f161f4a3fcc41708b610e23dec85d092618e207dc0fb0b7d1d1e1288255004e01622e2c615039e0dda2c5ca61155e10b43d28a7906a21f9c05988070e8e1fe43fe87bd0fa60b0c5328679109e226c38c89e91006117c29e85c50fee2c7c2e485b7067e162c3024b1f857a17bc24e848b125927a65308a790f7a1f4c059880711e3124c22986c08f7b2c7c3de40fb885a03ea3deca7914c210b43d2845506a21f9c059880711e21fdc3de86490e4a04ac1b481bb1006117c2e185c90b6e27a430247bd885a1e9453c80b3100e1ef44018b2988be2f1a3dec85d10a6124c3de48f194f2298422a80b3100e264440184930f1604ac324885310ba1ef64788aee8f1729e40d887bd0f152c7e21687a5016e0bf417b82db16b529864008b1f1002200c2328a609563116c5584b1f89b2116c58f4aaf955e200c530844f08b620041a887e714f204040d481290ca21b740598807099e2f4a58fc42d0f4a29e408c83510e922ac62e1853b07362f42557c45f14c310b45e387a48b8b18542e24a4d8446087c30f4a39833e045a4fbc61514cd15ee1768bbb0bd510b62bd842d100a0ae43fb8a7906a21f9c05988070e8e264440189e500a227dc22d88010926172451c8a61149a1f4c0f8807293ef10b45da49e588ae29e22bdc2b90fee29e44c8880308ae10b4402857b100219be22d8b928af70d443f382c30fa60ae43fb842d100a264440188ad14c2167453c80b3100e124c5cd85e68a2b07c4286442d86a21f9c53c82250a6601442dc80b3100e1d1c3fc87fd0a2a10b4227845b08be20044018a250f1619bc3de87d300e603240fa81f916da15ec57c82ad133915ee36c86e510b218c4539857a8f7b2abc1028219163d19be1a887e705820b0c3e982f715620bd2216c3510fce29e4112853300a2144c3a4839b0cde19b4362824705760acc15681f10f7a10b45ea89e4885b03f422485b1082210b40fa89530fa527961a887e70a2a26b62dc8b348cdf14541a887e7044a14cc2dc8b3a8a2b0d443f385130e920e6c11285a10b32279428a866f1652214c279859f0b720aec156842d060e1a2439389f706a21f9c2d0822514f216e418386890e4e13cc2cc80510e8e1fe43fe845516da26b455a8048885b29e41a887e70ff21ff407e899d114a200422a80c7071a10b2594c2250b721a1c392830701fa2244225466f89e616841a887e714f2089429980510b7202cc40387f90ffa113c22d845f1002200c2038b290d0e19bc35786db060e252412383af15f20a3c010899c965302cc40384930b3e166453c885310ba2bbc2f380c9177927961a887e7044a14cc2dc89e506a21f9c53c82250a6601443788673048e07c45948bd585820b0c17a87d2965314cc53c83510fce089437886ef0d661a3c2898749073616e418380fd1652113c22a88a510012ca653c805105721fdc59483ac8ff70b6416d87fa97a7114c24984e0911f089444780489183181c46084e097a3105c22d8b49114a2e0c0cf8439179f11cc26b488f911e0c224d6c0bb018e186a458c0ef135a22c25e6cb2d060d2f2e29d897494f31dbc53c87a51793118c5e3c53d0b8527a629d89e8891312245e2c5cd0bd52f0e2f585e907ae122435e4bbf84860baa5cfc555146129e63b780b3100e118c53c8803173e170c29683510fce1d1c3fc87fd0a6e2efc4024bc18b92179c451891c977f15e42e484070b7217ac58e87130aae156c44d80490c060d3415d8a74973f124c4008417173d29e653c8972976b2e4c402435186a21e945da87d3177e085415987bc977f2ed450b87d29653101c5944bbd94c21f4a1a8c35116bd261e4c382f2977702dc2428438977318d4312861b0fb202e41764bb5976a20041a888b8976b02cc4038bb5089e118c22f876f10062ede24986c0934f269c09546c181921b0438f87190d0618bc4ca46c1819224842f58a650b361b02306c5730c192ed61a885c08b97155c2e5492d855e24b445985cb8b9617a25d9c57d0aee22ca504c2f314120bb2364c4930d9122a645485ea8e2b1c542f54bb18a7a082c1284b73880e2c9e297891c94c302cc40385550aba2c9c3de49dd8a7614a24e4c2a306c113560958129017604121a8c4d506a2200247dcafd075d1ae62bc8b1c89ab116c2e1853d13ba1fdc30a880308b6170c203852d082e02cc40385c909aa1dbc53087490f4a014429b8805073615e42da8883144e132c2398603086e1cac1c486b3075d1a665b986da8b1b14f4105825710e623ec28843a189ea1ae21a8ca6109aa1dbc4ee87f70166201c30a8803092617242f58b9b0f4a1c743708af90e36199438c86b10e3e1a0c389889b05fe1d1c3fc87fd0a7a101c57a84e509be06a42668bb113920cc434c8351074201242bb858d0c7a22cc2c8c38b07490e862c8852f0c0a) (ReplayFast.packedGroup 6 0x16163a9808100f61a6c38b81fb04fd160e1658c34899303bc48c4441942e2cfc48c43dd969220ba1b1c09f060d0a8e1fc83fd099109be161833f142909b618980a90d3508be4b9877883db0b3c07f830680cf08bc033826d03da203c115c61116bd07b62ee826f045607b2137c5dd05c613fc137832d0546158c2a9426d80ce09b4152c4f90b0509b613685dd010602041b382a506c627f4194c2b50f8d0a9611682a485470a8c2c4426d84da158c0f6426d8bba08ae25f85690bf507b62ee82e3002a054c19981ed0549019e27c822b00ce205a115c367001207fc29e8b5f178e142c286861707c61d3a033c839050a1f3c2e2822f108a003c5f188e10fea16e43d58615108615e429782a904560cdc475836d00ce09b422086050df2166442c8519043a0a960ff853d04a109b63948665080e2472033c00900222794194806702ea05c425d83dd139e03e2115c2e3001e2f54115826d065a0a942ef85848f572dbc47583708b8b15542c1c1ff113d110641c82850f9e0b8c00782b70b8a210c220891117a9110641488370ec20cdc48e84051729053e27e82e30bba16cc2ee82e31252053a117c4fd045e14ec293852505c6170c23184410b66311403c8746829f13f417185a90bf611d425f801504de1eac2a98583065a053c1b14187830e0492184c8d110a90c0618485970601311e1fb809a90171c94302435f87d21302142c00f0012202c133835f050931162ef85869887215c44d8b3b1057270c303435f801e0024405806d06be20aa142c203100e0a12620c89b0b92012261fc2b90f411b46101856d0da130ee15c87b2900f159461d435f84ce003c004880b05c601b4032801511d613fc3d585df03320d7c1b18807054609ec2a94c3d8ade159c00a4c3b8ada005261cc0490fc530de2fb83e70bf1013e02789ae986b0d1c50a49219092217449082ec98670b5c17b40cb81961f62618c4d700ee065402d8134922f15ac2ed85fa9017054c2f0880b122d30be064842a985b02ec5384c2b85760ab453a4c2986aa0caa613ca5b184e0bdc3c58afe984f056452d8c2704322b2a613c2fd05ea0b6457f4b1789262c5a612c26f0f55308e2498430984301ac1434acb85b22b2a14bc607052e180a60fc44f0b81307642989968f57177c3d54c1b84ca09f24fdc5e102a60cba2a5c54b13f5276e20f89da98330cc43228104982f185c2e0419d833a0c3c0f7829b06c1178e1c383c30782178a319c1f903ea18720e0c6330381305652d88e117ba1bfa5a1c8f312912cee2db8b42953f087454f481f82a6207a541c5ad0a11104e02b8132867316dc19c431f88260c7a383c37d0e0d0e8629d83a082ab00340aa492d857a24b219cc4eb0671280e5418a0296332cec58c4073858601ca18fc59b063d2ece1fa8bb294af0fbc52b4a4d80762932515c37d1455211e2dc8846914f11444534a7587e629d2088c00d02211c1e01c870690570b8c41548e597da23920aac5e102a90c2e2db830a8c7b00f431e4ae181de2b82555c0e11555293e3e38a4e9563010c55849e58bbe27923fdc2d70ff501be1f2806e873701141cd4c1383da08ea608c0e5041a0be2607c26b06653036203852f07492e6e43485ee8e9f11941ca415582aa0b940088007078a1d3c5cd833298170d4c16e830e96472c8c3044c098a722d52603cb49180e11cc5134c07911a116c20b8b49144e10dc23e850107263016597888a80571794015835306e521b62ec859f8ac617da277c4ef0b3e21b42864c0391261b62186c5b1061a1132471c8e30462300c0138250915306c44544b3189ea148c4a283bb0a8e2cc2601c07900b2238a575c3890aaa2baa600c35b13e602121aec2dd04620d7418748fb91f610a25ffc4bf0bf92ff62d8844497f71ef43924bf9804a095a5fbc19906c12fd620f81130899102620481bd09c92fce0a88176833b0c4c0ce830e97e317243014bef847e0024485c05912152ebe22b8407175d2fae49c839317d613dc25d84ab00152fb6020804306252ebe0d8849b175e13924aec2df12b92fae49c80ed0b5a10f2425c27110952fa640888b7107d2f9e2aa850897a72f4c4c94bbd88a60b145de4be58aba24ba5dec0c909262ef24e4c2350a4a0c3c189819d13912f8e16e8353061e08c45ea48a39146179a2c0c5b5068216043024be18ad609c234cc1b5092a1a6256dc2fd05ee07f41068ada97bf296c5ee801711c30b644704bdd81d62f724e5c5dd13952f6e3c48a5b17b60b643798aff17bb083417e4bdb8f12296c17a82f703fa2bfa5ecc81117af0ad43e4474990ce1c643a44bd581f60dba5e9c5a317792f1616f82e10dd92ef655782f097772044308883e976b0d1c5174ba5887210dc06e8380974328b44214b9b853609c25adc4cf0c0d1a6634c84e082230b841ad811101090c2e165834706150446088831096770df41bc842e851706f41b4831b03be0a2c30f45d78662195c45981490bae0c7211bc2df046e0c4a59ac05b02752c7e09b802502752ac6290839a955f1a0442788670e32283253cc2df0705277606680c10ef522a624d88a8920b08d4482897d85c225f2482c53b046a095429d85c3046a241422183130b5e0b7c4a78382920b00fc11a853b120a277429385a70b5e13f4189830f070e067415180530109272e16b832e8f2b1e544e54a618a76)))) (q (q (ReplayFast.packedGroup 6 0xd6e011835a8217008c08547a5804623923bcc02313711d4e01188ea810b008c04246c9804627b4413800b070d1a6e064897680f716dc34d86c900f61fd2364c5b70d361d4c22d87ef0192117c3f8844f0d9101ee34d85b70b6a1fcc03d87a30a7622dc3bc469b8ea6113c2da87a508b6117c41e884101921b2434d88448d9316542c986c88d3716d43d2875300f61ed434d85bb16bd1a6e2da87a50ea6117c420845b107a22dc40a81bb15120ad434d80b30f9a1e5624287948f4b1d4c22f89050f4a1d4c227807b0b2a164c3d987b708b61ec406486c88f4b241403d87b300f61d4c22d87b10f4a1e9c29b88b68f4b01ec0dd869b15120ad424287a50f3e1e562ee8a348ef31fa415a89030f7505de018802d02ed1d4e03d85b5172616123a3c8f110891a6e2298595185e18bc36e81bb12fd165e49b82ec8b0b2f1c3da451588fa16ca205c59707f319f417543bd86da0c421d5c95711cd01ee03d82b90b6a0eac3378814876b18b412343ab80f6108c2da859307560ed44c4866f1082105c22d888d0736115c4528b49144e0104265847d08e622a411f84370f3603b42808c04876b16d42db807b0cde1fca1d5c66f108a0a8e30888b880f716dc2da807b07561fcc41e80c9160a114c028853505460fe424288450c2217e42fe85ab0ad60ef40fb87cc875701ec1d583b5132220ea1dac3ab08ae0ae42cb853716622fa41cb8a3f0d6e1abc341885d05d624bc0f88b9e875714dc1d58b31072e114c064859700a2253444286b6875714dc03d89f70b6e01ec29b8b31072e13d406482b90fe216fc02884550a6a2e4c5d08443120e02cc4328681109e1acc38c83b507550a8e0288453019216d42ca8c2f05461b3c365862f0c6218ec36e8a73129a2b7c156863c87f301442498b1707f101ee15c85b5102a2044064874b101a164c2cb853700f6204c5338a2d1662205c02884550a6a0e5c4e385150d02255c359896f024e0eb40be840b055a070a28ac59705d90fee20e881e80f714dc27a8811019216542cb8453166201441cb894d0d6e1abc341885300f50fe615180b301fa241a1dec59705de1a0433f89570c5a266c09343b5925e0e245f343298a6e2cc2151c595019211544408c2e847f1fe441e41178bba17ea041c4bd095212e43ca408185ba0c4a03dc96305de0e2428a402b8a7622aa011c02b17922cfc011880f054620e42b583288047285459f880f113e144c040832907f60fe45fa802b054620e43bc860f16920ef403d8083144e16ec011890b0d35008e015820904ae008c1434083906606ec41782a3107200ac1de83b50b6216a45a787dd15121ffc2fd85850b8a130a040c02b010601ec04087530b762fbc3a3408180560fe4041808100f60fec2268445022e16ec003801100b208fc12a4b3f854620e43088a1596be00aa41ac6110bed1fb630785c08f8f02e406286268f5f101c297849317810a8e01582a317921de2151c02b142a203c15187dd07f20fec5e38b5f089e18544198b49176e20ba151c02b0a7a0a8c10788350b921ebc024872510ba17a42aa855d0a161f1c2d789528f5f233c3ff8347142e1fb2015c02b0f5d2bbe02c824e942b0d9c2f2802b0f5e24465af8bc71033117c30b47518e5a1be6352836a8c3f118c225452b83ba187a1f6c55b0bdd0efe1a7833884db156c25185ee847315742f440cb81960bca117c6330fb202fc176402b805608bc1368838845f227c29587ed045e1f742e4823916c2278211cc9110df20ae411787dd0a561fb42e482250b7214c411c8833058620643a8834d069e0efc18389ad0d1213c43938a95099a295c48e855b18550efe19b880f047220cc11787dd0a560fe41fd80fd077e1de41f6844a877f0efc4e7c1c906dd244629587ed044a16e411c8833045e1f7416183f907f6215c620830701fa112c23183ed0ef108e611c802a8a5700ac29588330473185411c452b845e1f7401582b9101e184441c852b0ef20fe41fd8b4911e220ba295c3f907f60ff623189ee877f08bc3ee83fd107200ac15c880f076a0ef41df87950c2a20cc24d86390e3e1a0c38988590b920fe41fd82a3106a14c42bc85b5169220bc06689c710aa21942d087ed0166146410e8c0a87fb00ac136c61104730ae4407422f845e1fb412082d50106285c48c802f05461e2c11d826c845f0bfc12083f901060ff411785af05ae0b643ff82390a562bb441a43dd81ca0bf2117c2b312a61f1a015c98f106625cc3bc822f00561f741fc83bd01020efc1fd83b5169220bc512879514b6045c22685b105ea0bdc0178910845f08bc1da83bd077e00ac3ee89cf0f2a263c41983f907f628941ee49cf94b6246407589118f161a6a468c0e105f90fb63f6834d00a21fb42db82c3089e20643a883f907da0fec5a4882f019201cc0fc81f5054620d41128b6d05762672015c02b066e0ae41b8880e8ea70fe404083fb0ea500ae2e083f907f62d2441782b9101e25cc3bc80c90482113c22f883300a20a8c41a8911024e04ac07e81a3089a1044468872d0e4a1a3c42989e115de10ac3f68839090a00aa468c579080e14d440c87510c12012426d85d111a223ea488c579080e14d440c87510c8e193444d863b0c1201241d785d111a30e2c615489f906a0a8e29b82a28ea7112c20f81168e9f07dc1794717844a0c022e2c2091841) (q (ReplayFast.packedGroup 6 0x53c396872501661a0c34b88530baa24cc538842900420a2a3a8c33f0e6e1ea43d687b50736112c22280fd08221e44343868910a61c9c2148049055e31ca14ec4cb13b61e8c3d8833f0996133c26687370f521eb414e87510d1a1a24370872716ee0abc24882bd13672ecc21386048ea31e8c19f87510f462cec07e84470b5a112c137821d067e1be63d18537029e14944ea80b2853b132c19f87370f521eb43da839b089603f415e82af0f221a3434486e10e4e2e045bb41ab85721e0c0d587a101c20bf452d82f705b21b0c1098a7683570ae45c787a30f6226cc37c81ab037a114414e87b4914f182430385d317650a7619f87370f521eb4453872d0e561b8415a858b0f3e1214347829d043a09ba14ec53709ea15ac50089170a4a142450d858707ca0a72453c6090c0e15f42cd88a7084d1be615c87b1171e11443d1833f14821be437249b385721ec45c787a3067e118c2bc86090e5a1a3c59d80fd1365105620a810294e302fc53849b38af2182439586e10a261144203852f0736162c5918449090a26ca63ac36b0d3e21745d141eb8bba0b5c62582f503d6079c2d9832d066610744a4c19902ad211e0f386f28cd3039433446eb8bfe1bac2ce89488dd715e429880490bfe1bac423442185ca10824e2cb9307350a7614e82828bff1a24393868b0cc6089429885ff009124a614282ab0705053e29b84f50bba1dd44e2821d0a4a053c49483830a1200cc51841db867e15e4304872d0e521a3c33181da98e70e2c213499785ca0544607801284ef09dc4f042ab8bba28d425684bf00d6085c4aa800a84ef15e434487270c1108be2e484930bd61c7c15586830c4a08bc051426b8bba09ac13b8b6f0bf521f620a887c82c3217431c4089892a03344cb842b0caa189420a81b3029a1394044816098e308942c14b3396660c0a637c0d501ca1b0a184c0cd06120daa4e2c2c10b6227141824c6d840a086436a408d811a1392625c2d70bba312c17b4c6b84021bb2634c2d70bba0bdc17a832d01aa03940f386ec932f03344cb842b082a18ca34cc5d50d3202cc633c0b718653196066885490bf217c31c49cd939a1812631c03900760c02501c4071405002629b800898c30e5c02781be9623149c29181e51621317e28285f6801313d45898527001207945114c5b8ad62c3a5a1c08f18b5240e42b889b16851f9e10c82050d85146619f833d0fcd0d8642c889b0a32166454a40818082010c03e807f120602041b04c5d80160e52290c52118b92e7e30b8972971f118c5c98b9e9153043c3ff47a5971e10e425488a886a30b5408780990ffe08dc06a80e5070507be12c81ee8197032c16483508273126c4904099821e04e409b80990f493176087839b1149316e04984e298b32e8c3e74c5789ba0daa553c4cd154d31562d88a3f12f1314e24a897f132a1b6a069c0df01a6005a628c1fd041a1c22560c0e505f129ee560844c8b0318142c0857f14e917fe2cc85ff0a31254644b8a7b12a1202e278857f0b4a202a523c2dd0102291c18849959092214c4ca4c4f85ba0cb41878c138532304a4efc00d02a2277c04249d58baa2752626c213002d312e06a80e5070d032e31980cb05d531260d584e0961f17742fb40a38b92124c2f5871f0d061c4c44d82eb05e6028c16380cf0c36187431a8a49099e26f256bcad7161d2e3e2ec8b8e988b01ec61f4c4181ba03c41c34a798b5e08d46048a78987b12e45984bd580621432598c00b002a30f24bac56b156d1b261e386c8926b0e4c49a440b816e264a131c393042e143a122c1d1038e021203dc07b048a22b44b98b70848b098c03d8615048a2dc45ea8c2e848b098c03d86110c2a14dc5c9844f08c622345f4878116621dec1cb89050ece1df424989750c762534122840a987b004c37b49758b2a164c38d86cb12ea179a61ac4ab071d2d5629b8b54851706ac14549758852155451c426384c625d4617c5b50b6e1fca610c5b70fd125d629b807b12ea2fa62db876c84c72fa41314c098a72253a5f4cc0917d209362348a61021e170c2e0839b12f2112c2d884e71296093409d4c0997d2118c08787ff180b170c600c53b07352fa603d890516e12f8e5cb85d90bb60e3a543c1b5150d098e1318be308d22fa42da8bef972620525f4c5b517d22fae15c87b497d3098c5f18be788d22e4a290c10f0a4222325f1c07b16e22e2622f8b9295d32ba431c4521882e123c5c48521147e252a131c07b17c62e4c231807b04c61d9a5f1cb7117ab118c5cfc10f07361ffa5b8c5b50efd2dbe25684bf14f920be417804318152d862b1850e967f2e0c21d4a79846a28fc6044a6783e224ca528c41f0b6528fe1708a7888b311641c78b9694730e2447f4a158026002c00a801693ef002c10d438f87260e3c1e38013002a0e024dcc013002a002c36a499b89f216ca4c4c0a901e5242e02080450891240e0208043062923ae2fc8567095a1cd2472c4f504161432454c4b914d915ee42e857a913f03f4452412182420e9a442c2e5002d22062aa855d1462082c3e547ab947211122a8c55103dd008e01187aa829f008c0a74839804630f2403c023100d0a1601182849067008c5ea482f80462f8a088c0230221209e0118c00901f008c5f547ff80462dc207dc02301f5002e011800a8027008c00947dd8046294200ac0230029) (ReplayFast.packedGroup 6 0x19644bb84cf004213b2202c491080a13920b1c4cf1765029e02d80a7067e1db419e80b305ba177419b832f027e23644f686270eca27740da849502c6197436d8b768c4f177441581531661029e481805b0c4e1dbc49480a70ec924a64ee8a86814f056405381f10f4a15ac29e850b170a13dc48ac4bf095a2cc23d2c2b90ecd029e2ea8933057219e43b3889b014e24543b6462780b61cbc3b987770f4a1d944ee81b5092a2ab434e869f11361974424885302ce0bcc176801b0b3a168c16382c911e618142178627099a15dc1ea83b28f4b016c3d28902922b0124302877f0ae60e82481c05b11b30ad43b4487d89ee142a415c4bf0ade17ea3d2c5dd050a28d415584bf095a265c37b475190923072395c10505cf0b2417346eb8c4e1b5a34dc7d905d50df61be8379103a258c3b9465980721d5434d872e829b19540a6428d803a1e4404f828c8a57039419dc21905f90a361b58775011e0a3429541c18baa19d439682bd055e1a94341869706d60bb419d81c080b72f2402d40d585b6035417c43dd8a7a15ac10583dc8c8313dc5b0463f89ee158c4e041c1819a07022c8c5390a1915ee341857a8853065426b433188ce2f1a0a4c1490cb223f2148c7130e3e226c3528c571379034624986390e3a1b8419887190c5e2b2419f85c90e26226c30281db10ae318c204829101a218d42d18b2d1346007c21444158a7a15ac10582ab07bb2e4428840d18606034418240a78baa0b0c19f88570d22226c59d831d0932181c053847111b10cc62678c4885cf02fc43e410391c223543848c5107b903460ed80d10856166c20a86050c8a0a5419840d183b6027c08186410c8a18fc19880d1052a007c4e6426f817e2b920edc3f507e618220a7c33f029d06ce3cc8ad514b6313417e405b80b6204c3d98b8f0fe20cfc2318b931082053e37581da80b7016c5cf41358ff20e6c5a48449033e2f3a02dc14f00b62e3c3f48463082e04d41a387f70366035c073826f0dd906ce20b87f9095212e45368591082e24d439586ec826b016c3d38b8f08c6053c34587d5082e1fa409a80b701ae039c37682e70fee175426e867905e607c40fb87bf0ad606ca173c41704df13e4137413580b61e9c5c78463029e1a2c3ea84170fd21fe425484b914da176409a89351036158c39582e703d206ce51881b310291cae0848c3113b5137642b889b10561e4209ac7f9095212e45368b8f0d161f5420b87e9026a19e42c882c310e213743df459189fe09ba26ec43b036620543d282e509ba1bb209ac41708762e3c3f488570b221e4440a80fd0f4a0a2c22382e509ae1bb40ca802902691c0e38985ea8dfb15742f7405b88c6016c60b46f98a260e6a02dcb8f05721e8c0a78463122a1a2c3c1805b0f411a66196894906651a2e20b890b01d210ec17e888705ee00cc16c83808cbf175441589228bff2ab43c3459190ae240c4e1871689fb0cfc621405b867e105c0da836b0d3a1a7c42b88491676215407e80b7088e1fe421d847309ae01dc0ca81350052016a26ec02d00662552145c4fd04df0b8c44a41eb836a31d20d5c0e518d5053e5cf81ab029e0cdc5c787e9068e1fdc63487d5069a0d3c23181eb0996276c26684cb10221fdc3d387e90e9620244068451080e0a2c40a853700120e5c13786df0cbe19fc36580890f1a24a455b428b88a20b0c3fb874b1012203428982250736112c07e83070d0e1a3432e884910a61b840448ab70f1a0a1415586ec83d706ac408814f171e1fa41a387f70f4e0d341a7874b1012203408c81eb102a114429a828b090a12542488487022e155450186fd0e061ac43708a4118c20022145c8110f4e114420384dd051507ae11281ea86c315e41b041eb8a6207ac242827792ea045a0f5c40708a215e4461828b0b32300a0a7c14f173d06ce3758276829f06ac408874d0f4e2e3c3f48463029e05640d987d50b22170c0f5852d0fee2fbc26582250af217fc517830b0e5203f4331844b072e14722c8c49502b21d340f587f70baa181c39586e1051711442c541eb83d6004462541b3835620440a784950f4e2e3c3f48809101a033414584cf0dd6205422884070b2206cc29b8009072e09bc345867f0d961dd44878a7103f229322c8c81510221e9c228840709ca137636f853700120e5c137428b83562e3c145414f83561e340a787d501c20bf452d8b8b05b20864376414f971e118c0d5814f0517204422887a70fd209dc20388150a6e13d4004839704de1a2c3948775153e18220a7c4cb13b6204422884cb0f4e1fa43758407102a14dc004839704de1a2c394814e84df14d431d83a512ea28e20a7c4f50a6e1fa43ba814f043a1fdc4ea85248357118c5c782b90f461ec419f81ab036a0c243d08c170f6212540da81590e6e1ea413784cb099a133c4ed85c30a5a0a2c05985d505960cfc228840716ee1b6436e869111361ac449280490c0a0f7c2a182bd067218f42c8428b85ae0a2a14ecaad0e4228ba145c2f703d6039400786c284df1ec419f8451037b12540da88c10b361a620d5c463182e0ae43c18b8f08c606ac26589db037a1e8407087e705f906f626589db099e0a7426e84db037a1e8c3d8875104de1a1c42482b50f3e0ca429b84f5125215ac0598a670a1509be3d1833f05861cdc3d487ad167609bc07e821d0896111c2d684110df2))) (q (ReplayFast.packedGroup 6 0x29e40987711022114c06480a702bf1e34082c1b118a5029e2ee8337168e029c0af87a6814f1d340fb81770f7e08bc14280a680a7026c19b805b0036204c408877108a6032408284950f1a250c33c86811136255c02987a702be1fdc1a387e9034f25743fb82c50baa14f40d3881507362a5426584db136a04945fa804701fa1bb449e830d0621069e27a8a791391014e02d801b0ee220444098105092a1e34242809b0bca014c00081a30cf5014e5008813066e016c3b8874b0bba045c2b48a6d02a60cbc16e8052820b006c409809b00b620443b8845301921d4436d8725128619e4340869110ce04143d38271066e05640b1815f0fed058e2298c2d086210ac3a58809101a0f7c1a58407071a13940dc86351632194c30d8261063d041602d87710192204c4a1868110ce114c61687510e4a192419b874b101a29cc1d5878d02c61fdc1a383df06961894321810482bf14f42f285dd168e019c376863f042208bc0af4105820a0c820b1c5dd168e10c41c48163045e28d455b41638e9a19045ab8ab68137016c00d881303b21dc440884530192026c24284950922121c3c6817702c61fdc54e86790d02226c4ab81b682c71e9c04d84950f1a12140f885e50bba019c0afc1630bf5026e22980c90e96202440689950c921b6c39281a70d9e1a0c53288550b3a0b1c47987e90c0a133c0af857d0f4e07e404d417783e207dc3df856b1402245c4ad8a6c82c7177429e8563146a15a4536815302aa1bb40b185af02ee14320b1c5630ad229b40a985dd146a0ccc0b1829b065d09c63c681b112fd08be25f84ad14d9076600d81d9102107862ee85f883b307843d3881300b61dc406489430d021b8433c889b10ce069c24a878d092212142298a9112ae06dc3fb8117045e09c43f48b6b02020762138c5e500ce0b741ae8162845f204c02d87710192250c34086e10cf2226c4338795034d0786409805b0ee203244a186810dc219e444d8867034e124424284531522255c3a5880914e6028c2ea82770fed07662ee874b101228042b48a6d02a6107424184cb114e06e452041b78e9620242ea86070146136c56341a788a62a443a58809101a10ac2cd86070c0a133c2be857714ae13940dc8b1882c717745008569109629b20afc605009215cc1d08814814718140b1860680a701cc3f4401b80a6006c30b82b916be1ec2031c79914fe128442f40538036014c031407190922484176848b1565014e00d805306860d04038861711e20ae45af87b6813729cc5dc40718c2e016c3bb87730e5e1df43c08b5f0ece0af405181f9045d014e00d805b00a613b4031c61705722d7c3d940538eee1dcc397877d0f02172424986390e261c7c42b889b0d4a1a0c302860700920ae42b984cf0efe1d9c1d0876d10aa0a344cf401b803620ec02d815f0f2e014c49480b280a7075c41d877b0bba01c419b833f0fde0b741978bd713fa246c15c87b10622044c08a8709119a055c029806301360ee41fb40718f2e0304556869f10920ae43d881a70f2e2ab434f88490d3a226c482807105d9069e42a87ee82bf006c0af81a7066e0cfc19e87ef0d9202ca0d3c159003620ec02d877b0376069c05985d5150a1a7444d86750c0a20f42b982b90f6207841d087ee834f069c20a815e834f006c15c87b082bf006c5ec40718b3a012441e401b80b601c43be81a7066e0cfc19e87f101660b742ee832f065a04fc12c81b70d921e6453f845501921d6441088310036192455c81248037032432e8849132a057c5328943090a123424f801b0b3a168416382c90bf618742aa81d8836f0ad43e541a780b601c43be875910620aac1388803153a2d2c2ea82c50cf206dc0d3869111360c741ef860708e218a436b84d085571e6453f830906d61fc434e869f1136212453289430b3a07c40248841120a1ecc0fb88f90f9509c60ac82b50f961e642ee882b0bba30ec13884ad146909c62ee82850eb628544cb827104120f0a138c5dd050a1d6c50a899712aa01ac1e140a785560f0a038c62706860cfc19b80a703762a2405984530192016c038837d0c921b6c15e865912ee2a9452480fd0c8609c424a872a86fb177422980c91092214c4ca8a6512860df45488485092a1244160859d0b42168c2fd87330f260cb44b1855504b200843ec81d98a8a1af2038c627067e0cdc05381bb151202cc2ee80c9168e01c432482b512ee03f43b781d880e30ad40384271934a1e220ecc9a50f7501c6313833f066e029c0dd8a89016601c43a186c90e7501c605381bb151202cc31383370bba2d1c02d845310a60df419f80c904e201c4043840d0a960a1441586c90de60064035854f03e225545b78a7d02a60cbc0ba85b103b2065440f454f90a62a4442485dd0ea20bbc2428491058216742d087d90bf60cb435e855504b215162bb85448a97214c2ee80c90f760b74196854b0376114c21584e508221b942d986310a9e25dc5a28a8c8a9712142fd854b168a0c3a138c1bb151202cc19b85dd168e0d041a1833f04e21dbe14286c905561bca364c5dd10560a1416e89ed065e054c364427183762a2405985dd10a603242f287c50f7618a416e832d05721e7c033835d04e214fc47e8b188c4f029c02d84ed8376114c064836b16f61a7434f86a10b3a168c16182c70592226c42488530ca2181c4b1894306fa) (q (ReplayFast.packedGroup 6 0x5862348bc6829311844f740a3840e2342046c48b0bd5022e10787e680c7043c44b405380a6081c0fe820d0d75014e3cf821304021b0a012c05306ce108c03180251085018e0458053011a1ecc1b3842300361f8402d877d17be018a049c8571136160c54f8604811b014c1208c3a81170d9c211801b00a61f8419e880305ae0cfc3f88337142e225c48c830f005e02a40f2801680cf019c3ce402d805a0e5202ec61716bd014e1b38423004a014c02d87810036022c15c87b700ba0b6c16b82d901661bfc0468bdd0f3901761b38423004a014c15c87b700b6006c045878108a606ec41b882900ba02cc2ea808d067a1e740b187cf157e1a7435086a310ae1a4444d86510dc2126455380930922028c165892306360c7407f825f0291028e30285730c0e114c0dd883710521d843fa83a1108a15fc2c08623009a191426a4093867a175455f869d113618142b981bb08a61a8c3708aa70c0e12643488857011a20dc414876109ca102420080930b0202ec42283a10fea0b2c2c182950bad01761b38423004a014c15c87b700b6006c0458781182a1e74051849500a60d9c211802505721edc00d808b00b61e0422981bb0ec60cdc19f87f506ba0c44187895d01fa05840eb879d018625dc32486510cba1b740b384e513e6044c02e83ff010a1f0c37f416385ea0bdc52d802f04021bfa0b0c2d706ea0bd20a2c2d517da0be410c82050bc6044c4be841f02c6225a068c0391831014e24985c906ce108c00d80250116016c0298337067a0cfc05982d701a21db418781450bd61d9438e81b516f1034606884530376124c4bf40d18926058436d405386ce108c029801b004a022c02d80d1066e0cfc3b682d5112e0c3c0898441028b246450b81e51555034602d80250f02006c04581eb0eca124c0a2876d0c720a44068414585aa0bd448c82051555022e02d81450c2e2d7c3b5833d01660cfc3e882dd066e0c4407e87a10fca124c0dd84530c721c7c318808a828b1f942e4805b10c21daa045c0510251019e07586fe80a71724430402580b6014c033808b02ee065c61d802503661fc40d7836b0d3a226c3488857048206dc40185d50596160c1a289250cea0f7c18e860704ba051411484d10d6a19aa0dbc2d7130500960d987f102b21f2c59e8b4f040e02bc40182c105b6175407a802514661a7442b889b0606012410e88410a76094a0d9c20f142d065e19b833f067a1fc4040c0b305aa17744e58081065905de04580670f322f7c045806702ee0ac43d941778f96103c0d9408d892a030c19e808c82c702d414f8bf681471254061808d8376114c046408b856a022a040c91901560202046caad011a024e35186e1037605da045c06700b6022c19b833f067a02cc2ee82d713960cb40498159186602ac04080f50f76084c17a409385ae177419689cb012602ac04087bb13fa2bfa040ca17010200bc0f3838681270b5c48c816305f5022e15e805300ce022c24384910146024c2ea8453157e1a7434f86a11136214c32881db093218141ef8577146d024e05982d7092a065c15c81b711c22cf404982f4836f1e0c3cf828501b2069e07586c28147014c033808b016e02bc48c8425018e121c24881970baa0abc15c87ad0e6e1e8c3d482cb01461cb4392868f0b4a248c18181e31339065e0578495090a02cc2ee82d70bf60bec15c87830f3e0a1413d821317e61b0a045c2bd0115023635086a30ca21b84046812a812700bc580408b8376022c0598abf08a61a7434f86a10d46226c42986510dc20f3404940af91c20bf417b820d040e0b6c35d40938baa230426684051592028a045c1bb08a6319c05780930116269a057c0af18ce06ec55f817788a61394553869d0d3e1a8444d88530ca2114c1e6843113420f2c1bc80a282c71eec1358788822f17e42ee8a42815f1b943528abe80cf006c0b187a102ee0cdc19f833d0fa202cc16e85dd065a0c441ae895d065e065c057892700ce055c49f83c517c2045a0bbc01b0fc2014c0bb8787036e069c37241b7892a06f20bbc01b02c607643d040678a7a17940338177036d076615a87b907ba15ac2e241bd8376114c4bf41b78bba2a042fd84bf14de13dc31f86e305ca29420d3c6a50bfd05de25683fa82c7006c1208c3e814f02a45b1897c80a7016c3be801b0ed605dc05384950eca058c029876682c7058c56d405380b6006c3b5877d02ee029c24a876500a61e2c5554177866e0cfc3b682d5112e0c3c17b82f50152079401786f6814f016c3be8451014d057e0a7877e814f006c02d877d0ed61cbc3b98777014e02dc0af876702c61d940da81bd099a133c4bf86d90db6226c42982af08620af41c589b282c72384555415f814e016c00d876b02be285c3b6814f0efe14dc27a850d00622e420afc05b042a2362053c01b00b61dac02988c90ecd014e00d805b0ed6014c50b876d029e1dfc518856b1439014e10c8205117a1bda00dc05b00361dc4409881108a6014c5db88168137156c5d9405380a6026c02d801b102620443b884530192029c0af81770f4e1dc440881590fee0d1c3f4833708a6032454e86790d021a4444d895710ce1b840d3816282ef1fdc16288110ee2114c06481770f1a06c402889b482ef07c40fb87bf0ad628c440a85310ee2204422980c902ee12141178641071210c4365863b1331) (ReplayFast.packedGroup 6 0x4a12ec2950c0907062ef8c0e829f068c4b7402d87ca00b2055caa30a15029e14286d480cf1a5c18d405d8022029a00dc06704ee01740558067003601740e0820f119e02cc126883b029e20f412e8a2300620bf20a7c14f053a1e5a0a7cbdd14b62384384406780ba019c08c82b9049a1ec422d830d029e0a2e22d8342829f27141be40818182261a00dc05d00ce046419e80b3003614f404080ab16ce105c0a78bd1073613d41458939112a0b941c1401b80ce017419e80b30232020400d845b029e2da41a1cb93063f0e6c5e8414f882e116c2ee82dd112a13d41cd831f09620de200dc01b00f6053a00dc02506ce1ec43ef801b0c1e316c52540ab86ce053c03d8b690035020604080aa81c3177c40d405d80ba093441f8277068a0176070805d06850df620b890b180d0d0e1b38c16863f105c48582dd073604d44528b49144e02a423985e1172e2e642d984f90701017622d805c835f17841c740e180ba11945e380e100ba11940d780b317262fac16285c90cea1cb439284170af506be02e846501c206bc15c831e835f11945c9839b05ba019c232834306fa2fac2e482b9009206bc3c1434387360b74232806706860df6259833f06f3105c269881b08b10d0e1cd8beb0686172415c87ad0e6e1ea43c180c11692132c54a872510ba248421684a31259038602e8465178e017403380e101660de461f833d08ca172415c87a307421ed429b84f501261a7451982b50f060df43cf43a1867a012439682b50d4a1e7c519821511621e0a1bec2151161024e2db809286f330fc15c8a9886eb0cfc2d940e1987e06cc070436b89962d22188c07b003501761b5836700ba0c421b5cb2906230ae412687b0807b0c4421c4037807a00dc1d6436981b603b400b43619136215c32f432d97322e92188c4371732036c1c042af85fa0bd416c8ae082c31cb434781ea82070e4c073843e806700cc1c040678622118c5e382af02060c44196836106ce30fc03d805b061a30fc231807b06ce016c0b0807b06ce016c0338be70fe50d8661f807b06ce016c5f38320865b040c18882af187e01ec1b3805b065a0d46307885a865b0cb41a2c2b90f6d0cb60818311055e30fc23182b9065a0c7a1a0c4370a0216ca19fc5a90bbe17841c78436865b144c190c39b091d0c7e03387a2855f0c4423182af00f6009415c8bc70f610abe081814f849a1f7a033c5c9082e019c15784850e05019e2e4807b082e1fe405b80668207053c081830f88ce1a2a0b0cbe71089040e126814f0572040c3d8414f82c209343bd845b029e2f1c3b3414f861e2fa4289814e82c30b541268311057219c41b387b1179620f42da816100b50c4615c824d0ef609dc3b3430f8cde1dfa186c4650fd90c2e087878081f3054419280f9005e284a126c24d01320c2c03d8024861700942da85b706131f4448287e2849b0264622802481330c2404c41af8e4225ea04cc2b9049a026401285950b6e30bc3d1853b17b62d9c2e181af0fe2113c18543098572093404c80250b2a16d45b4830914b6022c50b430994fe0c2448287b30f061154185c40714b2125446b43098f6a2ce415a87cc81030d9c19b833d010102ae19b833f0a32272c16b85dd119e30cc196802f0156211a164cbd514410b1e6138788849b0d9c12688ad1712185a126c2b9004a16d41b389110f690266012807b0b6a0b1c04c824d0fc502661638025013230bc126c4631725026616382fb058e00942da80990572093204cc2c7004a0d9c04c82c9185d026616380250b6a0d9c15c8098858f00942db876d058e2dc217dc163021e118c3ff83510735093603d87a117961f8a04cc24d120a02645cf424d8f6a09345cf42c9915a2f9c30b42c7920a1e9215ec17d0302167418242b19136215c2be82231665060e44d8857030a060c47983048523174414841db83b626ca157c07b09f9067616f819c855716d444742918b6a202a146c34d14d109ee2da836084ef116c5e3427184222fe2135c07b1045098627a8c0884bf01ec5b5425d89ea1642129c53911c908de0e88412845313e4368420d80f61e420f5c07b0ee9079e2ee883483c70b5456540bf817e076616482ec83af2cb418241c18c1e2d7a0dec56d0aca29ba0d3c50b144215b42b2800a80a714f41078250804b014c29e8bad0049019e19f806710a9057e2b48a4e829f057c3b64053804a2da4029406789ba19e2031c79d01b2019a029c05317120092029c06300a61edc422814f0fe9014e03185c905721e8c39b87a90f5a1ed419f80490e5a1c9435286830d1e21745f288790f06014c3d0899f0f220dac42a817d0519014e52d805305ea0bf416c81a683770bf40dac78b15cd06ce16b895280c7018c15c87370f521eb43db87b50b922a643d080c908aa1b0424e848b00e21c9433a804901660cdc16e831101fa06ca038c4550d821274064860b071a01c20d9c34306d224b4327812480e321742e58070832f285c48c820515cd018e01284d900c60ae43b387a10e6e1eb43db87b507360ad43cf81b30166065c3c18285021e291a0cbc0cd032d06ce162833d0381065e2e484a112421c9454b814880c7018c363821501c30ae453b406385721d9c3db87b501c21e0c2e488790e26226c024833700c505de18587d2827b015c09e41638c1e25aa04cc2d508c2043c04c823718dd))))) (q (q (q (ReplayFast.packedGroup 6 0x4461048c1a80ab1d7c087823711de23a412281110266015436a40a78036205405381971089029e053883d05f61dfc04c88f10fc50bee4b980a7107a0bec04c87e300f613641498845016e17242498451080e137436d84df09960e6c4c9841108c6111217dc099014e20f43f1877f056b006c40a86110e8d029e05382b508ae1dfa149c61100b5029e04c87e3014e201416280b7056a0bb433c86810d22226c4ab86b30efe116c04c87e3058a01ec2ea829309321614539863d14750ad605388050036205405b80990fc6038c42d879b0c22211424d83e4832f18440cb85f8814f0bec3f980a70f9a0ad440a890701520dd418c86d486eb0d4c4ae8c4f08b60cfa17dc0990fc6029c3e68375108a157405b82fa86eb134c08bc5dd0c2217e2053c0a701320c6408b80f308ce1b54171875f040604bc27c8374863300c422c411789a6029c3cd80a904ea0c6405b83dd108a184408b43dd81321f8c5d1871f0d06215448387f2814f03b406d80a6845b08b41ee42b180ca01ac03687530daa0a9c5a3423d81f613441328169050507f620b845d0871026604c84d283b30d3415841bb8baa22d20cbc5fd0ad2092a04cc099042a083c3e682b30f6902663c582fd05ea16bc16d86d50062143429e878b032e141c420883d0376076404c823d03f9065e3c5888718da065a283c4d916090b2617e82f50b5e0b22125c5db0bb226e20d6c1ad02cd065e0cb82fc83b31dfc46a81d883fb014c51287b483771e6c0dd8a5b18d90766636878b0a0d06d624a898c832f03c436a412f883210cc0ec409989a614e441e812f013206d4420412f8a720b5417a82f7005e16fc2e0812f032e056407a80a90626092c4a841b585aa0bdc0da82d505ea14ec46a81fd021e254229dc1590c22211429c883d05aa0bd417b802f0efe03d4054890715f6201229cc2d505ea0bdc01788870f161b5204cc6150132205228cc55d175d07f660881fd0da904be16a82f505ee2354017812f0daa23844a8450785fa039436a4503863a21fc2f444d380362052245c4d102e90a9e2f085df137107ce0f982a6868b201c56241d98b5a106c1a28384810306c404040b98172076220ac4f512c9096e03d84d300b5042620f81090891077e1bb837103a21d4a0a1c5d5063a24940a0814304b5077658f8b3481430a4c00e8925063a18142a181df0142000a04fc293003a0d1c4918583124a181404f81dd14a504b609680a9166d0f1e1e380150016004c1c08385086d0c7e00e8bb88517118c4a585b112f1058e0b184b10c1e2f8c24541638b8614dc20a828b02c60c7a20ac39b06f90d861a383608517058c20a82ff0515105622d84170fd2231427a853706fa105430b85b3147e2e641c985f50a1114062b6856514d910560b18415118a0e6c276c37d17a1105630b85f317c5102e30b88b9062104a602681b9025110260638a288747117c22d8310873b01ec02d42fb926e21520d7c855109e13b20d5c3a30f19058e06a84148293177c0d740d581aa2044233874d17562f1c3df814585661e9a06ac0d5102e0bec0a28c2100b5051606a8163102d03562058469178e1e9c06a84a10f1a2adc10a88d081ab102c5f3839b102a15e42348bc70f4e170c29685c90b6a18e4389871910b2226c3178603099603543a6814913b611145fe87e90822102417c8225016e14741ce842e81ab102c5f388150af217242da86390e26226c301860503161c643178469178e1e9c2e1852d0bca1d2c4068809156e2c740d582150aaa156c2ab87f701aa13f41a38389123e1fa405b81448817204c249845108c62f245c987a70736101c55b81ab042a23443fb878d0b9e23dc38e86e109be132c2228bfd0822102c17c40d581aa2b1428786ed0b5e2b0227ec2bb055a22ca0d5c2d705ee0bd446a81aa87470e8c31784ed8e322e8a1d1c0c308a6128421884dd03621b6c25086490186114c27283a302551376429885d1419136e570879689ab177c2d941ef85961a5c3478303063608740f7418586960c740c28606895312a461e44d181f60994614449f8a7a27aa24ec60f06211236302818b0c0511c603d847085270d2418d82930c09122e2fc85f7186e12a42b18a6c882717f42fc85db107107a613b848d091607c405b846116ba1f5401782f30d06104c5008a350bf6086c2b4850303d2222c5364413897a104c3c6448d88c21f5401781f1102e123437682030f7e15742e480b713e217a2246c81708c21f5405b81f1015a0bcc42787190b921232245c48b102e171c2d484610faa02dc0f889f1091b00bc2f585e9093a15743c6848d0f7d1276242849b102611942e18507086d123606d82030dd9122e2d385d90bb60e3c53684b90ad22f8c28484838b7617f2238c16300b5118601780dd040a1bb222cc45b172d110642c88570af214c41128874884f0b0c4e344258c0618241478426882710942098770884b03a420ac05b00f61f52209c4850dca204c0d8898a881b006c30887be8813086410283848803062410643ff905623ac2fb43fb887630d421c43f78aca21f21f6c2e113fd0f9647a886910c90f760ff8250879b116c41d43cb897612ac50a43ab8d7a17345e143a1895a29ba1bcc0eb16010d16403850e86870e6c226418782fe061a19ec49d07d902362e6808c85a313ac2e48836853b0b4450f42958bb6) (q (ReplayFast.packedGroup 6 0x5c2b782948a4b108c1e685c08a472d7c28fc2b30f65144e17e82f505b22b52283c7d513221f8227dc98b16b228ea268c04d135d097622d888d1802229209ac45b082e0df409a830f170508f60088267050a1a620d7c0c1035d07ae12e81ea800b001411e412f800a04ba245c00509150f0e00284d08067001401941df800a077a01ec00500790cb6002832c848b001412243c1800a3102011c00500450ede00285e2873b00144194395800a209a07dc00501f50e1e0028b2e870b00145ab4381800a26a21adc005070d0956002838083e700141e041d3800a0f0a0cbc005070904de0028756821700141db4107800a0d6a042c005021501fe002875280fb00144654075800a021202acc55021e2c7a022c209056a1432021c05103e6049a020c4cf0302138201fc5bb073900d622d800f8f561122006c4a1019a00341788681109e1d22006c59d0b4617b2002c0050a7a0014021803f04a9001609b8005001e003401a807f00fa01d446681d3072a029c0078005001a184437f85c9032e005c24981070b6e101c228807d008a010402a857911861de426585bb089a2a0c2aa84f591462dca0e9c00f000a00340e989730ded074e03a807f00fa2334002800f001a1b0c08380530b7208940e986e30192041c161800f001a001400d86ed06ee0dc40d1833712de1a1418141d3800a003c00686c3032e01d403f807d119a005c22981d305661aea0e9c00f000a00340cb8017080e00d41ca807500fe01f44668045008208544a985af0b5616c43fd850f11a611342aa86ff0996124c2e78ba880ab074c02a44d38a26254220ac41500a90d0e289834280bb144c02e40938126015209ac513026912f6588805486530ca402a40098012015225dc88100a9094e129805484c3098402a402b8056015224cc51318251176530805487fb144c61c43dd944601521dcc90500a90e764a28054873723fc02a437596fa0152190cb9300a90c665898054862f28c402a42b9918a0152119c23300a908d611a8054856b14dc02a42b18a261c0211dc51304750a9e29280548527149c02a424b8a46015211fc5130b1108e628f8054846f13ec02a420989ea0152029c8ad00a900d601a845f001e001400680a712e200d601a83e307ce01fc03e807500a6116446641d3808a010c5aa4053801e0014006801703a6115c01a80430ad215b43b1873d09261b043a0805305661ce20e9c73108c60ee403e80450082135c2254035806a1ce40cb807d008a010c01f80410ef2074c2dd825483a700d45af8738832f006c4c8874c806b003c002800d014e0eec1dc807f0b0e074c01a89910ebe01f426b8196806b00d41048730806b041c03f807d00ea011401a800f000a01040068051046e113c22d845f0e12005c26b8407089a2bb451285ad082224ac0f38763092623ec1c4850f03e201cc3a082b3161108de03e8045008226443bc420980fa011401f804111da135c30f41d3808a010c29685310a521d7a0cbc045008601044d5413380a22812083c197020e0a8c0e941078e8a041c3988043008a0a2a083c7450082010c0998741020e003c00680050e120c5419b83130b62175403d8045153a19e444d8a7a83a7003c0068005014d065e3b18745008a010c0cb828b0e61065e007800d000a04dc384810702661d0403d8745008a010c0208a9d0cf2226c18983150b620cdc571844c826f0114020845b114904ce3a2800503c62fb2083c74500fe01f403a8043001e0014020800d12560b7418b8353014f006c37640a18d22226c341886501420baa02dc42d0b9609b4424805a8133173c11c405b81961af202ac4d3160a136404c87e300f6029c3bf8197026e01543f9810700b50156053877f09b202643f1807b00b6029c3bf80990fc60b0c0998055090a211433e819701321f8c3da80a70efe136443882eb05da1f340f880b703a6119c09ac4170269074e09b80a70efe015426c84c503a608240b8847913c60a1a09bc1970f6a015424280990fc601ec412875d100a0b1409b884511ea173c1f287130e3e215c348889b0d0621c4175809f014e1dfc3f98321014e1dfc04c87e3026e211440281970f6a015424283e5016e0ae440a81d308c62762106c5d5013d065e0538bc90efd04de053877f01321f8c099c07b09b204ca053c4d308ae065c41e8055090a029c09b88450c721c743708055090a0e6c1b5858a814f065c41e80a700aa121404c87e30c22211449083e50c721924402871f0d0621543f98353120e03f409281b10f3612ec41782a7189d065e0538099056a1f8a09bc0990fc60304064820c814f029c09b879b036202643f180c100aa12142298995032d04de09b884500aa12b425f824b0b3e26e2106c83d097a1e6a0cbc6db131504de04c87e311e2029e45c883c80ab029c02a877f026e211404c81970fc50826142875f0561065e478823e826f006c0cb881480ab0154053823e80ab136404c87e300f601544228133852625ca02ac055026e1fcc18c849302660e6c2038107100a082438e86e109be132c1fe41079816241c1a982dd10de304c08381c9128d015609b87f3014e015418c413781321f8c24983190266029c11b879b0f7a1a1c0e48463026e03f404c87e312c2083218cc0990fc613641ce42fb955e215211bc0cd155e3192104c49311e904ce0538451047d) (ReplayFast.packedGroup 6 0x20c4410875908aa014409a87e100f60b144e380c900e226d4392818107be0aec0e1409b926602fc319406f848a08c409888e880b301643cc80430136200c2e781350fc20b144e3883b00de1c7c341886501820cc43be406f808601643cc809b1006003447a884d085a09b42e5855504161054051834b06922b64043849f0a7a2ec403783f70279028e16285cf145e1cb4341869710ca056c18e40a1858a01ec2e7871301421c7a04dc1370036204c02c80a301360d4c16e80d301f202140ea40f983222692069c01b102601643cc81d1012e1df4060801b10260d4c1b882dd03460ef407e80d30e3e18c4092844f178d034e0068043125e1554333409b814601643cc87f101a61df40608855109e1c6407c80870086215442787190cf2226c4108759085a09b42e5809b0b920efa07cc01b1026003402c804300fe07540c7832b125e2ec415884ba81a7010c00d8813001a077c0e3824503a20db4132832b01a6213c38c892f0aaa082c13f40d3801a099416180590f32319442a82eb107602dc0f88c1b07d601bc0038157127e120421e40a38036204c02c8799008620843ac836f066e0d4c03f85c90fe2021c213883b013602dc060877d08ce03e204dc5c900f621541358679109e226c38c86070c0a10b42f4818901350166006801b1026056402c88030146009c1b740a3801a0a1407d83c302a205a4088801680b3006c409805906e2003410580d30036204c0068059014609f4035806506ee03ec14f8aee81a7006c4098059053603ec1bb4059826e028c3be801b10260b140698695109e29944328933107602dc0f8817100b1034e00d881301a605b40b8c36d027d05b6162804301461df40b6884d0e3e1a0c5328933107607c402cc0a30036204c29e836f101e095c0e6805882db006c409836f001a006c40985550b8a028c07d81cd041609fc14c8aee81a7010c051877d001a006c40980b710ca0f944278719109a1554069817102da199a0b8c01b06de204a069c3d70aaa0b1402185cf001a05644188821066e0c6c18e82590a8211bc14184a515ae019412f81070fe1028e006801b1026056402186cd0146273c3f08337004e200c2e782c5027e02dc069886503f619e442786910e320c6c503884c827f0b1402185cf066e003413a88210eb205c403281070fe2027c2428173027e0664281831d00ea155434a829b109e299c13f409f858a173c03d88f507ca0fe438988570d22226c04f4171858a173c0bc8171090a04fc39188f4827b2564140400d801a04de09a87e081f3074409e400d801a1f2c23180f8801b1f2c00680f981f2170a006c7cb001a03e629e851e801b1f2c07c877d0fe2003410480430aba0f3422d80c90036204c49783290e3e110c3418907100626fc0f881f707ba1ecc11a894e801b113c02187cb01f215743be87f100f614bc00681f103ee1ecc49785790e261c641e688590c5e094406484ef1579003622780430aba1df41e680c90036003438588130f32200c417851e81f31f2c07c80430aba0b0c09b893705d504de3be80430aba0b0c0fb87b30a7a24bc38f868314ca223441d40f980861f2c2ae8bc90f6624dc4e840ad88c60c82013c79900fe07341ab8355050a019407c80ad02e2277c192801714260fa40138c46815b03e42428799050a010c2e4807f010e0d4c3f883370bca2b541b487e1107604dc1918327015a21cc2aa89e30bce11d4389889b009208242d940ad858602dc02185c90b6e20843ac81f1005e0bbc00b86790d02213c05480ad10ae226c4338719060a26f430285e70312132c04d8447089e24c209bca1306be00bc09b40f98f3201fc0328285039a05e42458ad501a60da407c42fb86422f1c3d980b705f620ec07380d7002e0dcc3f882b30f9604bc37c897886e70c8402181350fc210a442a80b30cf2213c42b871913c20acc19b87cb13fa171c5d3833e85f72f1c3d983210a6202dc02181350fc201ec37c84790f32128445487f10586089442a89c705f624841b98599073e1ba428d44798df21ecc069847911521fc223cc42901660a1415987ca88532bb419043738c56010a09ac429056a04d4164847906e510a61b984290fe22bb405988cf08f30acc55444298f160dcc1208919142e134c01780a9002d0dce3d9853d130623241388372826b108c1e683210df204d21b9c2d905b6005a021c0430036204a021c8430c2225cc42186110b82210c30880430fc2116c2df84bf08f20dcc17a8a170b5616c416d8c37098611cc02986f9161a0d0a1b9c45b108618442df851308f212fc01780f5015202b43088053068611cc21484d703420dca289c0430fc2210c30882f705fa16ac62f44bf80861f8442186110bf217f42d588bf116d11e602187e1108618440ac851308f217f428288b688f3210c25f84ad142a1844436407d81ce01f2209c29d02850cbe02b813a852b01fc197404b85c62212021c07b1086104c41d8043004a28b2021c413107601ec01284131086204c41d8295090a148c05985dd03ce316c61b85630f96285425684790f32250429287f1019a20844188c650d0219fc4ab88670c5a2d7c22a87b30812012c29a80428a4720ec4b9877d1026115406482c516be1ecc02889b503460dda14ac5f91026176414a85230f9514964b9877c8827006c5d08524852b104c3ee89690bf2))) (q (ReplayFast.packedGroup 6 0x176c2ec85a70a1214342b4856b014300544fb409b81b203ac033801b081e1bb2049c47b0a29019e00d87be804b024c4168025106e072c04d80a109261144033409b983e026c2968093105a009441b83f107de2d7c3d680a309262b3436e86b1075a25cc02887768397072c05080a28397164c0128837012620b424984510e2a2b3204dc025106e024c41685bf0142124c2288acd0db6217404d85930bd5026e2df8025106e1724049882d004a20dc1f983f507de028424984511185024e04987db0396026c22b830f0eed026e22d841701261f6c0e583f107de026c07488ab03fa10ec296848507122e74566409b88b61ddc04d8bc70f59026e22d81d100a22274012883707e20fbc04d83ac83a316d400641cb8396028608880a0839f11cc23d8436839703e42e040258142009405e80a381f6170202dc13d0bf9009605187ad00b600941f8801b101a18444b9877714761ab444d81cb07e62a5202dc533039500960e585990b26016c37488530b36171c0e580250fb6006c2ea880d0ffa18442fc8c331172170424280b7105a113c21541cb803620340e4c61100a506ee2db820c830b17540c2419982fe0af2099c533026506462db81d8830716dc0c1418f88ae1342094c457025106262db81ba830f13640ea418189b2131a0b9c4d9098105c626c84d682db13642624003894e000a0aec4e90005056e273800282af12bc001413f896e000a09ec4b5000504de2598002826b072c00141318962000a092c4690005044630a800281f7117c00140f988ca000a069c1cf0005033e3078002817b184c00140a587ce2d9204dc3f307ea034a049c025056a01ec05e877701f2024c04d8837019e024c052800281f3009402940bd804a02b2025c8b70b7e183c02540a588a6024c00185e50926019e56686d911360b42012c0a5004a2f243d64025804a14cc03d80bd0e5a1ca4341866300cd02f62f282d0814b02940018777004a0fcc1fa83f107de01ec05e87ad08ae14cc02883ad01a71ab444d8bf0817b000c29e80cf07e60fd41f7807b08a602f2067c88d105902f624985c9118502964c780938c2a0282012c837012600943bb845716d2000a012c0a5106e0d4441689910049029604988370006026c22888b91059028600d880c812720dc049882d01421eb4051c01b04562032050c3f107de01ec29980250c2225cc3bb8051075a1ab435b88590d06016c2d08a64804b01ec012880c812720dc049830d0005024e41b807b09b2028436c889b0126028436c8859090a20dc26c809b07e60fd41f7807b118616645ba805a814320dc26c809b07e60fbc26f84850146028416281e10165028e1f983ef09be121433c889b106e136403d8093809613ac08b809281430fcc1f784df154a136404d848507e60fd41f7807b01421e4c45785fd0b8e15542978b2481430574176409b8c22012a049c5d50ff9019e1fa83f100f6016c28e85a1177d016e1f883f50a2d012e00d804b0815016622d816280970c441d1816280871b844c54027830e2d6a00ec34703dd005e1a38092800704dc0018027001b0ad44464003801a1df400d88130006200c00b80590f6614c4021807b0b9215e400e851d0de21ba4377867310ba1acc2f585e9090a016a00ec02708460e5c1e684ec801b006c40980270af2010c2e480031006005c02c87b30a6201ec00684850c721c4c42c889b152a132c28e83971691005e02c87b3043a089460587f0801b009c233800d10f60cfc08180170096080c11e82fb11b9000e021807b00b21ecc41888210eb2173c16280030cf21a0433f884f0d22226c359862d0e32172c2f585e90ab6007454a818508da13f202dc01d0df204640138423079a105c3fc837d1705007602c87b30a6a15540138209062e0ad40f8839b11560e243be8051048e163c10e83a9072e0a4a001c93303e2009c0018865016e003415a83f711561df4060879907961fe2001c0590f66010c49981f510ca007403d883110421d64001805b017a1c941ef8a2f06960aec507400380b21ecc156804310ca01643d985cf058a24cc0fa801d001a09d4410875900ce029404d834b0092028439685cb0d2e000c492406780ce026e43280b700b21ecc49987990036204c41888210eb2028c3be81c90135028e0fa82bb063d019e0218865016e01643d985cf058a24cc3cc81f5003a01ec00d800d04ea20843ac809b0d9a1df405c857906960a44302800300ce1cb204dc01b10261e6409f836e80b7217402d4071941218cc067869a804f01c4401883b001a0934409809b01461e64013800506dd028e09a87e100f620ec126881300861724038880300b21ecc25089c7019a109c2d085a3014618e204dc1350fc201ec41d824d1026010c2e48071100601643d9855501361e6425089c7019a109c46d85a10b46028e49087f10e3e1c643748c0b0d0618bc10e82f3085e07c41c480450a62240204dc0711006026c006804b00d620ec126881302b2009c1ce8265042e09f204dc071100620ec126881302b20034013870f13f615b450a4027804e0032038c0710efa20ec12688130086173c006827510421d6409a87e1058a271c3cc81c901362584050409b904220c441d8043026a1f8404680590f66173c56985cb0eb201ec16286bd013619e4348889b030a13f2038c83b049a010c2e780590f66) (q (ReplayFast.packedGroup 6 0x18618f8061063e077c07487c90ed22f243cf80ad0b92124c3e0873b0b6a15e40fd855b0aae11442038c2b118507ee2e484f483cb1c6c3328b7281d31da44b9876903be03a400d87bf03ca044423386f9110622940fe819f13a605c20f2c4670641077e20687ce81d3038c3c280e90f7202dc233801b0f7e04445d1871f0d06215429087ba80c30444033405f80c2017c165831a83af03e445241d5985a1bac54741d189962ea20d0cb99131210e20c0c4ff0aa216ca042c5690ac6004a037c5c917a5008608788e900420914231813a80af074c0f9810b03020f1a02ac1110b810086010824900ae041c18a4021804201bc1bb4021834202141188055048a043c1978020810b093c02b810700aa02120d0c1a1020e015c2dd8256834301544b3419580620e1a02ac06f08c601520c9c41b032d061e319821a8123138404884de82fb0b1c3e8408184b602020a0c1f9018a243a09ecb2d03ae0c0c07f821f0c3504c629e820b04fe09441588316824b0ad410482a681ef01ec4d840ab8b620b6c0074021820e275c1ca401f8042007c17940978f162354295870880072d7c3d8800314a901a648e88a1145d000e0018555081e01a40798ae1042a254c2d782db0a1e00c407a4069881e0bf407b82f68007006c408840f01e61dec00181b310020dc41bb80970346084c10387090f620b6c17b80b7015620fc2fe85f7090a11dc2ec85c10e6a057403481310fdd02ae497871f0c621704227896c812f0a1c13f8097015501a61dd837106b201a408340ab832602aa07bc21305b61c22001c0f7107e04942df877b0ade159c39a85db0bf211d400183ff0366103c09e870905b60bd45a782f70152006c408837706e2064c0c3807906ca0c4c2d980bd047104f61ff8797036217e424281b31002084c50b82fd0fde02dc2e08131889e0d1c4c586d90dca226c3188a2f12da0dd43d840f781ee1dec092c78b01e503de10a82af0f2e17045d780fa81e719a446a8708819b03ec2de40b58b9e21aa055c29b00e9028600d8810810304340b8405b88fe05c2019c2bb05a1001e2f281310036001c107853d0096072a003c01b03a204c42ed85d90b5216ac0038219040a016c3d38a1b0c220bdc02986f90065016e0988007042a2adc0988007040a085410c81d10bb617642d485ab0c220bdc02986f903f600ce085805b015211340b881a1032a0dba003c01b0102001c3ef81d51021001e00d80070faa02040f781d10bfa17642ed80f3003608bc09e878d020a11c43b8400783a2176c2ec861112d200cc0038a1b17fe04f43c1810512e61d9a003c1d112d202042d380070a120f8405540078066177405982c5000e07444b486110262085c10181f10102176c2ec85c70b5216ac29682b50df2028406689730dee2454397877301ee1d9405a81410ed90336308813d148a04942e040a18bba02cc162848501920bbc33c86810cfe215c4ab88670c5a31c405040b582262fd405a819b02e10286028845512de049c123842b081205f41108706806707444b4861115761e845ff813d0f0e25cc512876a800f001c3dc82b30f41001e2ec85db0262028400381d10b4e033401985090a5a02040f785dd0166074409881f10b562ffc0ef81e505660c7a0f2c0c9058a0bbc33f862d0d02255c33c885700a2091c10e82b30639033604081ef0bb2176c09880a103a203345ff81de819b04c40f2808103de177405982c50bb2176c05081d103e216ac1598bff0f0a033417886790d02215c4ab831c863f25cc3b4431d8f0a03344b9876900a21154473812701fa0c4c3dd8c71057303ec15c4025804a0eaa18dc02508250c4601284fc861b00942124143804a050a17dc02510a1034601280d0837f00940df4089804a022215fc025057d0b9e0128b9485a3009452642bd804a28aa0e1c02503850a7e01286368533009455a4291804a22ca135c0250949097e012861884b30094353424d804a0eca11dc0250c5108d601286bc84370094312420d804a26720a0c34708a224cc06684950cf21a0413582e710ae1a444ab88670b060c745c38431043e05041c68a0a817b079411d4007800e004410d405b817a016a0e8c5d90bb604c428285690026002c00a80810e6a093445b86ec8263176c2ec81d1026215a42b58a1b03f70acc5274131810204c40f785db0bb2169c28785fd07c231720f7c6110939077e3c189730ece041455041d184560742082c455019a04120e8c01b0bb617642d38a6d0a7a257a0e5c8c716bd04c600d85db0bb2169c4c28a8114de1f5428783e112d102062ed85d90b56169c1c781310a1e15a400d8a6d01020bd45404131826212e45f181cb0a0a120a098c5d90bb60e3c09881cb0a0a16ac009801500361bb40408a6f0c2217f417b84350b81072e2ec85db071e169c28485f10b7d04c62ed85d90b5200bc00584b9087903ce00d8a6c8107056407940818bb2176c1c782e9010602040e540838bb2176c1c785a7010214242f88b5e810317642ed838f0a7a0ad40e88081143612e422c4081826217642ed838f0b4e020404184588103115c0288b87010219340f886650a1e07662aa8b72826304c407c8be283ab07542ed85d90b4e1cd43d885690c222ffc3cb805112d20f8409e850f08ae07c404041d583a21dec308897283a3176c2ec838f0c22216c25484588397) (ReplayFast.packedGroup 6 0x101c0638ba90f5e179c26780290e3a010c370890d011e0aa40df40a79802223202dc0d50ee1015e44380a6807b103c02d8111007a0854443842305fa0abc02b403d881e05b452d870d0079016e1bb88b900b605b40ae85c080b7103c0698a5b02de0bf4109803c80af03c421a8056807b042c0f981728047125c568401789e607f2002c1c7000a1dac2318bc7000a1dac01184630df2042400b85c900361f543d0803d0fbe2d2420b848f114a132c03b89350fa203f454a81710dc60894396847d0d1e073c0bb403d804615e42da80170b92101c3eb873f08a2124c46187af0ab6155c6154023800a02b43b54017803600143b588c712e50016203801b0faa016c3c3800500461e8400b87e5118e0dd41b8852f066e01a42aa85f717fe2aea00bc0230f4200142ea805b0f0e00f43ef81190926031c2f3885d007a1f7c24980050baa046402d878700461e8406385e70e2614f437d8b730412005c18440c78aaa15742c68042804700142ea803d0fbe115c20387d70e7e014429a80230926031c1cb83290b6a15e446180e9075e0e2c08b86db0df62be45b982ad0229045e249840708ae16d42bc88c3099a133c42e85e70aae0c42074c4930baa1ab435786b11136217436e83df15a6179c57c8114818f124c22b8a3b09f61abc35881a910ba1b7456985e70b16155c26683108047016c3c3801b0fca231c436800701d230dc1d0400580b61e1c00d87d5016600143f288c7161e045c2568a80800b00f43ef8493016600143e880230f4214d422b87d70e7e0aec156811f018e040410d86a90c721c4c38c86b10c5e28ec20483990af209fa08fc4930b921a1c346885d0dc22b4c2f3858b022b155c53a400580461e8400d87d500b61e1c1a987eb05660dbc02181bd0009008e00d87d500b61e1c01188c7105e00f43ef84930b92006c3ea8457080e1f5c39f87d1027a16dc09485e71752040438987190e361c74266889b0d6219943708b7315f2242419481a3023e0e5c0a583a680b700f43ef8457080e006c24a80c3144a06d43d086db09ba072a01ec4570232101c22d8417022a016c3e985d503c21f4419086f90b6a15e45a488a50996067c4618171090a11f40d08091007907862ea8923068e1a2439383fd0641045622d80fd138a229202dc45b00361f540f087d106a6241c60582dd111a0c845e38115156212645a4805b066a05c20f0c1e10d5a116c1908bc708821e820f0c45702320bfc0f68a3b0f4208ec37c81e1181907b61cb81ed04ee1e8211dc45b08b9088e2a3824a83db101c22b811905fe014429a83af03c30e2422d8417167d031e17f801b0faa1f5c39f8423038e031c46381290f420944323864d088218ec51e80088253101c24985c908aa108c2db82ff027a179c5d487130e3e1c6438d871d099e133444d86310d6218bc33286e102522dcc4c5832903460e5c090814b87162ecc4b08604824311540908c22805314f4129820b04ae00a41ee413d8aaa1574098c1310085031e0638b5f0f41031e39f87d7038e094432886dd0c9a18ec323885908aa108c063853504820bfc0c7839700121c5c11288750c022d0a063c73f0fae071c128864910a6191c44d80b308aa031c09e838d0812308c24281e10fc904f639f87d7038e0944323889b018e193431d864910a6194402884550b6e04f41a6834f050e08ec0f686ab044a2dfa09ec5b7060a0c0415e813d059e0b34111829f14b22a4430e86550295031e2db80c701760a1c18283010e2e167410e82d1024a133c30642878b6e0d3c14c82d11799094602884550b6e04a409386bf018e02ec168830104a20c1a13fc2250b72215c42c888910ea13cc10641c78036141a03bc077038e067c0ee4251965a0a62127c049066e0dc2124c1110145091607c8882846f08dc2724239899a2e3211bc46d09c500762ea801c84630d1c034422f8baa005a0cdc1a9069e066a102c49b1319066e0808183099e063202dc19b00b5073e27c82e30b6506ee0dd8932835f0b3c1b140e9800e17e2065c3d3079e0eba048c2df1335019e136842d0196172c11a4041899a174c5538297012201040df4061846e1352021c0430f0a06bc583878b06f1010e0e7806101d206c403387cf0936010c38e41cf81d2019c62c41af839e1eec03387cf01d201843dc8205035e1e1210fc53113cd08163dc82050f3e087c13b87c8843f03a403387cf11e20182102c7b9039e1eec161806100ce1f3c2e4828d040a1f24074845700a2116c20b821f064202dc37c83fb114a2d241e28221833e05c210fc2c300f6116c19082250df2227c5b64205839e1eec03080670f9e03a43e0873b08a6032403981f503f208141068a7316422be2102c051058601ec1218b6c839f08143e4821f01d2003437c845b082e22344528b49022a05c41e2847d039e274c1fd81950681087e10287c900ce1f3c07480610f0a126c0d88457080e262c5d786d90dba155444d86b1043e0ee415a839b0f3e0e2429a8b50843f019c3e785c90df2081e1b58a94840b019c3e785c901d2124c2f5871d0dc2081403387cf01d2018457a8ace840b019c3e780e900c223c43dc41fd844224020efc22501ed057e15a839a80cf019c115879f0bca077c0af878501d2018445c8a250f91057e00385f70bf212b40af41fb800e317c50b415f8ac6057a074cb0300cd)))) (q (q (ReplayFast.packedGroup 6 0x1fe207ac0e3014503ce389871f10ae1a0c0c140bf90ba01c2033c84900cd0236131819280e302fc046833d0b9601c411a40ab8c7a28ec0df40a381e61e7405580a302ee1e0a055c0f30f3a184405540f381e6001400780a305661e0a079c0a30f061e3c39980f301ea006c3c6846312e61be408880f901fa045c0878788822f15e42e4807b058611040ef89ad05561c4c34484f1069e0aec011872718560c3207cc4490896107403b817081eb02ac12485c901e603d43cb85790eca01ec17486f9080e115c22d8883082e229426581a1090a230a07ac8f10ec903ce056876501560ad4079888d0f2d03ce02988f1022103c60fa820c81cb044415c40dd8dce2dca051c0ab017a028c115879c817b04445af40a384ee028c3cb40af84120c84029803f04460c5a051c0ab06ce028c12087330846124c31c8bc90e261c6438e8765080e226c358862f0dc2262c57c81a9015e0ca4022839707120482057c5c90f5e01242ae828f057d02ae00d878c8147083c002853d0146012c3ce40a3814602cc2ea820f000a0b1406981f1022d028e0ff82110da6034c00d878d010a1e74051878906a60fb2042c1e702aa0212051c20f000a0b0c06981f10137172408b409388ae192c095405d8b92224202dc015035d010e0608138807b02f410a403189fe094c2a9401d86fe1b14564400f80ba016c0a5803d001e000c583801d04f216bc2d585b105b60b5c16a85c10b7e02cc227809b02de010c37b80930f02014c01885cf02ba101c0e883428137003c4b94093890a124c2fc809280bb007408c803d001e016c2e085bf0006052c583815904f203a40d98053142e16c416d80930166010c2e7834309962fec54a405b8036007402e881700b600f40078003160e026c057405d81d2003e007805d01ba028a02ec03d001e017406e87ee80bb184402e800f003a0ba406e87f502fa056446780aa80bb0174007876d01bb0b5413c40a380361fa202ec00f160e03940f18278801f017400780a30036016a051c0dd001e2c1c01e861102962aac05180f311aa1bfc1c181970da623dc389889b08c627d40c440a38296028c37b40dd801e2c1c01e8031040603ac07287650ef605b43c088f70e26226c1a38a2f008902be00d81aa81572bec059400f960e028c00782030062046417f8279008a16bc28685bb0df202aa051c2db04f1003e08c82ff029609541c18197001e16ec13e405793162c844f4403d807a052c02b80f104060bf201ec2a302b2233c46f80a3007a0bd42d8845b0659028e05988df0036007406a805b01461e3407780af14c621dc3d38c210fd216c422d80ab08ae01441b083970d5a2532051c05b102e035424d81b101460b5422d80ab04ee0e5c27d87a681470be407880dd076d024e3c08a9b00c5007600e80a281232bb4059401d803a01760d980b2803b006c0a480b70222033c06a805b10121d2c40b85c9003a1fa4531878d0122108c47b84a10e261c7c38c8859113619843178af701f6170c2968321178e01742da8a950f4e03d400b845500320752048c2d50222028404980dd01e204b4048835a803b033c0888817029216dc1a38125033a028406e80f108c21bb416c84f9003a1cb451780f8833b23dc04d878c824b04441a382cb0b6e033c40b85c90e26215c44d83030c0a28bc10e85730249052600d82fd0406080408888bd0dd904b62d8812d0292064c10182f8829316c410082f8825b10642d883c1086608040d74123850e142a049c11100361e34408809301f303e4190409381f2044400d85a9178e1e9c0498549024629b423e86f91691048e1f183e7086d024e298801b0e96202402d85ab0b4e0564287826302921be4059838100a202dc06e86ed15da1fa40ce821d114a2d2407e84cb012609ec1c786470e2614fc091826d034a10b41884043825a2c2a01ec03d008500a6014804284c7098c02140f381e6010a11ec23d008504be0978042857b127c02142af8a02010a0f9c1f300850a6e60d8042852f0fdc02141c18382010a0d3c1a7008506ce0d98042850b0a140214287900e010a13ac9fd008508a6114804282ab09d40aa42839762010a140c275168909fe1c2804284fb22ec021427992a6010a135c275156d09a6388804284cf09d42a6426593da010a032c0650085097e13c804284a709a4021425184ea15c2125c565008501ae03580428477099c021421790c6010a10ac2810085084e141804280db01b4021420b8ada010a100c2010085080e109804283fb085c02140bb817626ea0f9c4ff13f107b624983e481d303a402141e184ca010a0e5c18b0801071e13e8042837b097c37a856083070b0c0c181f505d5060e16182eb10aa07e40c141af868a010a0cfc2bb185606360df840480cf21740334183835e2d320b7c16f02db18440b6416f82de1d9c0bbc0e90566010a0b7c01b04561dc20b6c01b0ee105762aa855d0a1e056610a80428297103c021412988da09aa08fc89b10ae133c1a78adf030606640c641178aba2c6a00ac2030085002e00a800b00260e0a08acb15126503a600388d281a7082c021408f86ce023c3b580c78846083c29e82c8811f108c063808f0ec9031e24985c90bd61c6c33287190c5e108c4ee853d178e113c203806f086207c41c48511008a1554593408f8b921dec24987710e5e056429e8bc7089e) (q (ReplayFast.packedGroup 6 0x1c43f48bc50302038410e87f710ca19e413d812907c901c637c805301420bfc01a4031802213dc02980a103d200c41c9802b00a602840f4810f052e14f437c80b7023e020c05a80a900a6075c05040318a1e19dc0a282ae8023014c05081e9016e03f4536838f0062004415780a70a1e0af4038807d016b016440b849b0f4e031c3b840118062014c05081e9002202d40738770816b016440b855d01fa014c05082b3175e1e9c03885ad0ced004602c88170aba00c407e8053014200440c986ed00e2035c5d78770802300c408f80110056020a018c053014207a406d80ed0dda13e411486770289007e07e8bc70806016440b855b0f4e14c400f83d91781007e201801f00b2205c2ad80c10f4e14c40878403016a016440b855b079203f402980a1090a128c21f8439142223745a98393032629b415780d500621fdc2b985cf1639043e05c814481830f6c38e810e816b02e405a87a70a6216742018059102e156c35c40b981fa2f1a05ac0b700b2205c2ad811f0b2e1f5203cc059102e171c2e781cf0fed007e09083d507a2016440b855b0762047c3ea88090e9601e406080b5003e1c7c092401f81821a0c33080b9003e0bb40b281670fb205ec0a6412580b2205c087c55b125d01e61e88059102e156c5cd838900f2047c3ea80fd00a6028421f8437016e07a407685ad0cee04bc3a787a680f30e241e480fd00a6028403c8a6d021e105c21d410f823e1f5402980a1016e036c076810f10ca1bb461287f681ab08ec06a81090665047e07e811f0249048e5f780fd80a6116c050405980a6016405040c78362015a02ec2210891014e09187a704d6108c06387d500a607bc074405382461e9c06387d5102e20243a580ad027200ac3b881230f4e014422a80c70faa0324324812701fa1c9440b80530df201ec07d844b0af2017209cc817018e1f54249845100561b043b84137826a191c44d848c826b11540288add12dd04b607c81c080a70ad406387d50096014c40c8320824704b429e8122825b031c3ea802b0ee204b44788816825b14f4063804b0fa9048e54585c2824300ac3b840c7818e1e9c08fc26b001d028e0ba80a282330714051406580ca028a035c06b0145043e0b580a281db03b405140eb81d6028a086c1cd0145036e06d80a281b30364051406d80da028a084c1530145040e0b480a281f3054405140ab8156070a07bc5b7023d02be15a80ae802f16d400b40f3802a048a077c5b91111038e22981b481bf178421040d585c608f2010c02111c5033e00d8bba819b034c33b40bf80f603ca056c849017d029e2d684330a1d026601c803b01ee1d0a04bc9fb014502460bc80a28113044406640858992028a040c4ad014501e625580a280ef0b0c0dd886480e3055c49d405f83ee026a017c0ef01450066038878b00be1edc30880190b7e001c62f401980be1edc17a8a1705fa0b0416d87a3116e1b0c00c80eb014600bc059800f068e18442ea87370f5201dc18d86930e4a093c15a4077856e003a02fc02f016600ac3b380790f62003c39b87a901321c4c38f86910cc201dc17a8a1705fa0b0416d87a3016e1b0c1a3801901d60a7405184a10286017c0d64077843201e43d8800f005e02cc04c871d0dc200ac3b386c314b60204051402f80561d9c03c87b1001e01dc61988cf005e1e2c3618a5b010a028c3db84a10bde1c74370808195ea092203cc8870f16022c44c86c280ef15542ae87b7000e17dc308807180361e9a033c07b03960664520402b88c600aa02ac55d0f5d00f633c871300e100ae056806700ee1be4015801b00aa03543ea8bc70f4e0acc03c85c1007a056c4f740798f4e172404087e8807b2f1c06a87d50df2096c087828b055e04ec0ee849900f2025401e4081884e2bb405187f7050a04d412d8109055e1bb406f81fd00d608540bc813f04d101de056802b00ce1be42bc81090b6a124c2e484510f5e101c2aa855d1186132c2228bfd0b5a10442d4841d09262ba41c4850f00b607f41ad406780ce2864033802b0846006c06a87d503de1702033c01b102e025c00d8817005602b42bc86f90b6a20a43b0811908a22f2407c87b701fa0c2c3fa822500ce00141618aed088203dc4d6865b0cf21b1436c86890b3213c4156872700922a5411c834f0112067a033c2b3001d00ae04084670056029c50c808108ce019c01580a700ee0c8437c8417169222940848979021a24d40b8847d0dfe1fd40e78090814f006c0b18816810300ac00d808080cf00ac00d806701032eec4b940678056006c233806701c6205c3d38c05019e097404080a6819f033c42d40e381c6119c50c40e380562f243db4067861e0012015c463003600ac090881100ce04dc071887b087210fc46e8b531422040c1c78bc703261e9c15982af04fe07cc0188317054208fa033c01b00ce04965e387a680cf006c06a87d501461d2c40485c900ce1ba43928321152a132c00d80d50faa01ec20b8245088e0e5c087821f0fd104860158097822225ca03bc11110b500ae4b9802b00ee025c002407797920c8401587b1103a1d542f28a5f0df203e407e810f022e1fba015c5e514be00ac2e483210df22d242658077152a05c439289d310ba04845d180a28243038c489402b8042048409e802a814f029c5a4402b8b92179c0f2802a8243121424d80a301c6) (ReplayFast.packedGroup 6 0x113c07d800d001e002c00a8495003e1e0406181b113161b6c429843107120114107801a803f003c2ae8baf011e006e1598018802b20fc28c877a80130ad42e18463056a00242e1844f01f60ee4002800b001a277400a801b0f022894025401b892a2e8c037871903e218bc022838918450056002800b001a277441f877b0f62126c063400981ca00140158009002a002c00d81050f01006e0158032802b002c006883f0ef60acc2ae87b1175e04441ba40098056003400582b5005200241cb8089002a006c3c087b7147629744c0401b856a00340148089005600141b3801b0eda1d9c3b9872f0079006e4788004802b002c006883f0ef61ec424d81b109f5002e0058015056a16fc2e18209142e24643c58013043201ac0124015856a170c231801100160ad42df81110772001400a801b003e0acc025401f91e2007615987668037003415987b0802b004400582b50b7e04442e1844f0772001400d82ff003e00fc05982c5003a17543c0804b019214d4028802703e200540fe82ef0dfe19fc05c897c804f101c0288535019201ec0228389011a0ebc35686b70d5e0ab444d863110a6009c093826f01a1007615a85bf0222170c01f80b3058a113c03d84930b9201240f8801503fa23d45de801d0e261c7439786f70d22226c37083df07da06140208058807f0ad42e185bf04120d4c1328907088600fa024c2b50b7e172408884930b86113c1dc8045062e0e242aa85e70e3218bc61180c90ece101c29a8048803f004400582b50b7e044400683b9000a20fc3d884070a6a01240f8801503fa1c24170811307da0ef4483810701660194060801e80930ad42e1844f001a08240228317015e069c1c48555072e025c1d280b30d5e2174426400b80160ad400682090f160b24009820f043202aa012c383007d004e16d80d905ed002e008802b01ca0014005801300661e040648453004a00b615987b6804b1fd400882b5001a0094108827104c2011418b8233005a0e441288035078a02940484025802220a43b0800d000a01ec15a820907ba07c40ff890f0dfe19e4340841f10ae226c11788670dc2019c0598a9105ca03e42d980610b8e279401283c906560cdc0f580868067004400d8005056a23c43b687730e5e023c01e876680270034002807b056a08243f7883f0ef60b0c2ae840708ae017c04d892f0f6207c4389871f0e3201140578a2110ae1a0c3588389072e098442a83a7043a0472005c00d000a00440148009072e004c01987810eda1dcc39787670a6a124c2e48451080e027c059800b03fa011418b83890aaa02b41d24033801a00a40048397000a0324019876110521fd43db85351476028435686b7032218c402d40338022001406485c903da02cc00581fd008a2bac18b400b856a002c027820b00da042c0af807101f20f840514013801a00440148009072e001415a8209103a1fbc41f877b0f62172429a840708ae014451d86ad0d6e215c348889b03361a0c03b8141002607f418b81a7017e12140244013801a28ec35b867300a214d440e82b507ba013c0f88709048e0274019400b856a082400582e505c609541c180cc80170824005812d01be004a005c2b50412014c2ef85e101e6002c12a80cd819a0c62029c05306b5025e16e8353012d013e0068209009d02fe286850b0712155457940ad95e2179a027c015144100f6203853508a2172421384930c7200f405680bf0e3e1abc36d821d01ee013c48440a5814a05ca055c383097902664c188c90f160b6c1388254809f08241498397009e0ab40554087866e021c03f407781321fbc03b8800809304240248083821a046403f80828183121408a40bb8416092c56140b9843a0ed204ac095038d02de15d829080f3041c032821680eb0d4c03c836e80e30464086807f00ea07840388212810f021c0ed40b5801e0012018c06d006102c603281068063279401840a996a606545cb40a793a6017602e84448143115c02681b914d6063a046c04d037204ac52e83ae810701d40f0832a80fb033c001404b80961eda03cc35d006901c6081832a806b046401a406b81b203ac0e9401f803e2a4c04840118036004202dc45300a204d403980bb030d01661b38337020e021c0c681da80a70b8c06a40498212007c051807f04be0caa01ac10d00e900c6032806b00fe09d437f82e501f20a52012c28104ce0a9a00fc065014500460918059102e03f402980a10022009400f85c71422121431c86f90e26226c1034025802203f402980a1004a10fc21d8b2b083229b41f385090a7a1e9c15982290119009600880fd00a602841c786f911ba11cc5a4401f8df200ac00880fd00a6028420b84490876206c0588393178a00d2008c0b90f4e14bc008846b016e007c02c8817023e1f54404874b004a19e4427889b0e32172c2e48a950092062c188402580f60bcc1768a090b4208d42e585750e26090c449401180a602840f480b7003e047c3ea8059102e20243a580110a7e13dc01880f501b603b43b886ed00e2016c1c4843300f214bc203807d004a1e9a03ec059102e0a942aa86b8804b115c02883af0d6e1abc341885d14120092038c053014200c407680db0dda004427b81e900e2016e33b814500b501c62978053014200c407680db0dda03d4008853f03d202dc00f811f0faa016440b88090866))) (q (q (ReplayFast.packedGroup 5 0x1c30885f910da30dc040822b0566286a00bc00908ae101c297800d105220fc3fa802501920b0c42482ec801b00242bc85c90035000600484070af200a4002807b007a00043b9872f0f021dec2e4802308a2124c3d7808f1186155c6158766800300f40148005002e20fc0828009000a00a401e8017107e03244148761001a14bc203801f0f6e0084059800116e601a438283370c62053c1b740018012014406484570a5e000424883d301962bf421840018012155403d85790192175409b8457080e000402b88c3034630ac29f836f06b201e2000c009058a032403d8485090e00040de81a3006a13c44b782890576192410d884905a618cc1774021801200f460580970062126405d8212802f0024014800d08ae001429784070046009c00f802100a2005c0648493162e015c05981a310dd005e0048005004e17242bc807b103a1d5401980b3058a2c742ab804110b2226c00b82390c060f7c126804314e900ce1a9809704ca0dbc02287348043001447887b0803f14f403a80d3004208b414b803504e60dbc05881c6801b001401e801f107e032400681b1092a289454d80930f6e011c0698256801b002400280c9007a1fd416188290ec2115c297840700f600343db805115da08940398b6d03f207d408080ff0c36188432b814710aa26dc33c884f0372064414f400d801204c40068555046202ca00fc00908ae001429784070af201ec2e48023003e01240288033006e0dec24987af1186155c615803900761d0c1618b6c806f002401180330b92115c297881d0eaa1fbc08b82c3051a00dc323866d0cf229cc099814101e100ce00485c908ae14bc2038579019220743aa87ef022e0b0c1468101006613c42ab80dd01dd012600485c908ae101c2bc807b0f461cdc3d487b10192124c3d788c30aae133c2668259009229d419c8299044e0582024c1b9009a024a00fc01f0261011610580708053002437c803f0051010633c8713126607d4020404383721f1c4da404190ca12242e587c7049900fe5a4841708b6223402e80a708fa02a41a0402980121be4014403d8c2203a201bc009044a15e442c803709e203ba011c0090b92008c2ad81e4806f0024615827a801b002429e80d3001a0a0c1b782570562025403f403381fe01ec062811b00661b6411b80b6806700242bc88591136005c11c82fa8053105c22d80a7170610e2013c0430db60812012c0090a5e1abc36d86fb0e4a00242da85790472101c5b980370552157c2ac82b705ce0a4453a817f1481007e2aa8b1c8037157458e400d81a600d404181030535002e5da80098022072400882b50b86118c15a80090b86) (ReplayFast.packedGroup 3 0xb5413c808512321e2c2ae87af09b5001e3c580130dfe018c19d4005800a000400387f5001e18445af82b30f45001e00082e9000e0acc05a40078002006405e8009000200640db80b300161ca43328b730aaa00340038834801b0024002800100322dcc2aa820f16820264288400584920014159800c800b0024002849b001a1bf42ae81e4801b003c00040058002004c3c5808b05fa00bc07582c90a7a1b0a000c02b04920024203852f00020034002878104560072002c0010052001400b81050566005411587b0802f002422b8005080e14bc006801b105220fc00b80251092007c03a802c803f001454e80b28037)) (q (ReplayFast.packedGroup 2 0xac0008005001600242df81fb0f02001c45c8a9b00050026004800b0002001416a82790df218443c08829080e115c012803f10a601f40038a9b092a030c07182b308621b7c00c83890cca083c0ec8510800f001c000400b8012001437c803f0012002c2f28001000a0b5413c80550029002e0048001000a) (ReplayFast.packedGroup 0 0x110492))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h24 h28 h30 h36 h43 h50 h56 h58 h60 h63 h64 h92 h94 h100 h107 h114 h122 h123 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4056,(R u1 Z15 1),(R u1 Z15 1)⟩,Z895,(R u36 Z2022 36),(R u63 Z3231 63)⟩,⟨(R u71 Z331 71),(R Z1125 u88 88),(R u101 Z2320 101),Z3569⟩,⟨Z499,(R Z1362 u28 28),(R u114 Z2570 114),Z3830⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),(R u63 Z2824 63),Z3958⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,(R u121 Z2109 121),Z3323⟩,⟨(R u1 Z392 1),(R u71 Z1174 71),Z2348,Z3616⟩,⟨Z557,Z1473,Z2630,Z3880⟩,⟨(R u71 Z751 71),(R u36 Z1822 36),(R u57 Z2927 57),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,(R u107 Z2198 107),Z3424⟩,⟨Z452,Z1235,Z2376,Z3670⟩,⟨Z602,(R u63 Z1562 63),(R u37 Z2710 37),Z3904⟩,⟨Z780,(R u101 Z1898 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4003⟩⟩,⟨⟨Z264,Z1041,(R u107 Z2256 107),Z3458⟩,⟨Z478,(R u121 Z1277 121),(R Z2458 u64 64),Z3762⟩,⟨Z674,(R Z1603 u127 127),(R Z2778 u50 50),Z3935⟩,⟨(R u1 Z823 1),(R u101 Z1936 101),(R u121 Z3150 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4065,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R u36 Z2029 36),(R (R u63 Z3235 63) u64 64)⟩,⟨(R u7 Z338 7),Z1129,Z2332,Z3575⟩,⟨(R u107 Z523 107),(R Z1366 u28 28),(R (R u114 Z2588 114) u122 122),Z3835⟩,⟨(R u7 Z723 7),Z1712,(R (R Z2857 u120 120) u127 127),Z3963⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,Z940,(R Z2138 u58 58),Z3328⟩,⟨(R u65 Z415 65),(R u56 (R u24 Z1186 24) 56),Z2361,Z3645⟩,⟨(R Z571 u28 28),Z1489,(R Z2645 u123 123),Z3884⟩,⟨Z765,(R u36 Z1841 36),(R u121 Z2940 121),Z3985⟩⟩,⟨⟨Z155,Z999,(R (R u107 Z2220 107) u123 123),Z3433⟩,⟨Z456,(R u57 Z1245 57),Z2381,Z3710⟩,⟨(R Z621 u5 5),(R u63 Z1568 63),(R u101 Z2734 101),Z3908⟩,⟨Z796,Z1905,(R u63 (R u57 Z3106 57) 63),Z4008⟩⟩,⟨⟨Z289,Z1056,(R u124 Z2268 124),Z3503⟩,⟨Z482,Z1288,Z2474,Z3786⟩,⟨Z680,(R u24 Z1614 24),(R u114 Z2796 114),Z3941⟩,⟨(R u65 Z845 65),(R u101 Z1940 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u114 Z906 114),Z2064,(R u124 Z3303 124)⟩,⟨(R u7 Z343 7),(R u24 (R u7 Z1139 7) 24),Z2340,Z3589⟩,⟨Z531,(R (R Z1390 u92 92) u123 123),(R (R u114 Z2593 114) u122 122),Z3868⟩,⟨(R u71 Z736 71),(R u114 Z1757 114),(R (R u56 Z2880 56) u64 64),Z3967⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,Z948,(R Z2143 u58 58),Z3339⟩,⟨(R u65 Z427 65),(R u24 Z1193 24),Z2367,Z3654⟩,⟨Z577,(R Z1497 u94 94),(R u56 Z2654 56),Z3896⟩,⟨Z771,(R u37 Z1875 37),(R u121 Z2944 121),Z3990⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1018 u88 88) u92 92),(R u36 Z2234 36),Z3439⟩,⟨Z461,(R u57 Z1253 57),(R Z2404 u43 43),Z3746⟩,⟨Z631,Z1574,(R u101 Z2746 101),Z3918⟩,⟨Z801,(R u37 Z1910 37),(R u63 (R u57 Z3116 57) 63),Z4017⟩⟩,⟨⟨(R u7 Z306 7),(R Z1072 u69 69),(R u37 Z2291 37),Z3512⟩,⟨Z486,(R (R Z1313 u30 30) u58 58),(R u57 Z2499 57),Z3792⟩,⟨(R Z699 u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94),(R Z2803 u120 120),Z3945⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),Z3186,Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4082,Z35,Z35⟩,(R u114 Z910 114),(R u121 Z2096 121),Z3318⟩,⟨(R u71 Z365 71),(R u71 Z1167 71),Z2344,Z3610⟩,⟨Z546,Z1447,Z2616,Z3876⟩,⟨(R u71 Z745 71),(R Z1791 u43 43),(R u57 Z2923 57),Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4129,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,(R Z2166 u122 122),Z3386⟩,⟨Z443,(R u56 (R u24 Z1200 24) 56),Z2372,Z3661⟩,⟨(R Z596 u92 92),Z1554,(R u114 Z2677 114),Z3900⟩,⟨Z776,(R u101 Z1891 101),(R u57 Z3014 57),Z3999⟩⟩,⟨⟨(R Z189 u100 100),Z1023,(R u107 Z2250 107),Z3449⟩,⟨Z472,(R u121 Z1270 121),Z2435,Z3758⟩,⟨Z652,Z1584,(R u56 Z2757 56),Z3925⟩,⟨Z809,(R u37 Z1914 37),(R u121 Z3136 121),Z4021⟩⟩,⟨⟨(R u71 Z321 71),Z1112,(R u101 Z2311 101),Z3563⟩,⟨Z490,(R (R Z1338 u92 92) u122 122),(R u121 (R u114 Z2523 114) 121),Z3826⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1666 1) 37),(R u63 (R u56 Z2811 56) 63),Z3950⟩,⟨Z878,(R u101 (R u71 Z1997 71) 101),(R (R Z3207 u94 94) u122 122),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z897 114),(R u56 (R u36 Z2023 36) 56),(R (R u63 Z3232 63) u64 64)⟩,⟨(R u71 Z332 71),(R (R Z1126 u88 88) u94 94),Z2325,Z3570⟩,⟨(R Z515 u43 43),(R Z1363 u28 28),(R u114 Z2574 114),Z3831⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),Z2845,Z3960⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4090,(R u65 Z62 65),(R u65 Z62 65)⟩,Z922,Z2117,Z3324⟩,⟨(R u1 Z395 1),(R u71 Z1175 71),Z2349,Z3618⟩,⟨(R Z567 u28 28),Z1484,(R Z2641 u123 123),Z3881⟩,⟨Z758,(R u36 Z1831 36),(R u57 Z2928 57),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4151,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u24 Z971 24),(R u107 Z2205 107),Z3425⟩,⟨Z453,(R u57 Z1239 57),Z2377,Z3677⟩,⟨Z605,(R u63 Z1563 63),(R u37 Z2716 37),Z3905⟩,⟨Z782,(R u101 Z1899 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4004⟩⟩,⟨⟨Z285,(R Z1046 u5 5),(R u124 (R u107 Z2259 107) 124),Z3463⟩,⟨Z479,(R u121 Z1279 121),(R Z2460 u64 64),Z3763⟩,⟨(R Z675 u30 30),(R Z1604 u127 127),(R u114 Z2784 114),Z3936⟩,⟨(R u1 Z827 1),(R u101 Z1937 101),(R Z3155 u127 127),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4066,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z903 114),(R u56 (R u36 Z2030 36) 56),(R (R u63 Z3236 63) u64 64)⟩,⟨(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z1132 7) 24),Z2335,Z3577⟩,⟨Z525,Z1367,(R (R u114 Z2589 114) u122 122),Z3854⟩,⟨(R u7 Z725 7),(R u36 Z1723 36),(R u56 (R u24 Z2863 24) 56),Z3964⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,(R Z2140 u58 58),Z3333⟩,⟨(R u65 Z418 65),(R u24 Z1187 24),Z2362,Z3651⟩,⟨(R Z572 u28 28),(R Z1494 u94 94),(R Z2646 u123 123),Z3885⟩,⟨Z768,(R u36 Z1842 36),(R u121 Z2941 121),Z3986⟩⟩,⟨⟨Z158,Z1000,(R (R u107 Z2221 107) u123 123),Z3434⟩,⟨Z457,(R u57 Z1248 57),Z2382,Z3712⟩,⟨(R Z624 u5 5),(R u63 Z1569 63),(R u101 Z2736 101),Z3909⟩,⟨Z797,(R u37 Z1906 37),(R u57 Z3110 57),Z4010⟩⟩,⟨⟨Z290,Z1058,Z2276,Z3505⟩,⟨Z483,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2484,Z3787⟩,⟨Z685,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u114 Z2797 114),Z3942⟩,⟨(R u65 Z847 65),(R u101 Z1941 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,Z907,(R u57 Z2070 57),Z3306⟩,⟨(R u24 (R u7 Z344 7) 24),(R u7 Z1145 7),Z2341,Z3591⟩,⟨(R u107 Z535 107),(R (R Z1391 u92 92) u123 123),Z2594,Z3873⟩,⟨(R u71 Z739 71),(R u114 Z1758 114),(R u57 Z2919 57),Z3969⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,Z950,Z2152,Z3382⟩,⟨(R u65 Z430 65),(R u56 (R u24 Z1195 24) 56),Z2368,Z3656⟩,⟨(R Z593 u92 92),(R Z1498 u94 94),(R u36 Z2657 36),Z3897⟩,⟨Z773,(R u37 (R Z1888 u5 5) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3992⟩⟩,⟨⟨Z179,(R Z1020 u92 92),Z2236,Z3443⟩,⟨Z467,(R u57 Z1254 57),(R u107 Z2409 107),Z3755⟩,⟨Z635,Z1580,Z2748,Z3920⟩,⟨Z803,(R u37 Z1911 37),(R u63 (R u57 Z3117 57) 63),Z4018⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1075 u69 69),(R u101 Z2304 101),Z3515⟩,⟨Z487,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2503 57),Z3803⟩,⟨(R Z701 u94 94),(R (R Z1655 u92 92) u94 94),Z2806,Z3946⟩,⟨Z865,(R u37 (R u7 Z1973 7) 37),Z3187,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,Z911,(R u121 Z2100 121),Z3319⟩,⟨(R Z386 u88 88),(R u71 Z1169 71),Z2345,Z3613⟩,⟨Z547,(R Z1469 u30 30),Z2618,Z3877⟩,⟨(R u71 Z746 71),(R Z1814 u100 100),(R u57 Z2924 57),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4133,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,(R Z2167 u122 122),Z3388⟩,⟨Z444,(R u56 (R u24 Z1201 24) 56),Z2373,Z3663⟩,⟨(R Z597 u92 92),Z1556,(R u124 Z2682 124),Z3901⟩,⟨Z777,(R u101 Z1892 101),(R u124 Z3095 124),Z4000⟩⟩,⟨⟨(R Z190 u100 100),Z1025,(R u124 (R u107 Z2252 107) 124),Z3451⟩,⟨Z473,(R u121 Z1271 121),Z2439,Z3759⟩,⟨Z659,Z1585,(R u56 Z2767 56),Z3926⟩,⟨Z810,Z1931,(R u121 Z3137 121),Z4023⟩⟩,⟨⟨(R u71 Z322 71),Z1121,(R u101 Z2313 101),Z3564⟩,⟨Z492,(R (R Z1339 u94 94) u122 122),(R u121 Z2525 121),Z3827⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1672 1) 37),(R u56 Z2813 56),Z3951⟩,⟨Z891,(R u101 (R u71 Z1999 71) 101),(R (R Z3209 u94 94) u122 122),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4060,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z899 114),(R u56 Z2025 56),(R (R u63 Z3233 63) u64 64)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1127 u94 94),Z2329,Z3572⟩,⟨(R Z519 u43 43),(R Z1364 u28 28),(R u114 Z2580 114),Z3832⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1703 65) 101),(R (R Z2853 u120 120) u127 127),Z3961⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4093,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,Z2124,Z3325⟩,⟨(R u1 Z396 1),(R Z1177 u88 88),Z2351,Z3619⟩,⟨(R Z569 u28 28),Z1487,(R Z2642 u123 123),Z3882⟩,⟨Z759,(R u36 Z1839 36),(R (R u57 Z2929 57) u58 58),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4160,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u24 Z982 24),(R (R u107 Z2217 107) u123 123),Z3427⟩,⟨Z454,(R u57 Z1242 57),Z2378,Z3707⟩,⟨Z609,Z1565,Z2722,Z3906⟩,⟨Z787,(R u101 Z1901 101),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4006⟩⟩,⟨⟨Z287,Z1051,(R u124 Z2261 124),Z3467⟩,⟨Z480,(R u121 Z1280 121),(R Z2461 u64 64),Z3764⟩,⟨(R Z677 u30 30),(R Z1605 u127 127),(R u114 Z2786 114),Z3939⟩,⟨(R u65 Z840 65),(R u101 Z1938 101),Z3158,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,Z904,(R u56 Z2031 56),(R u63 Z3237 63)⟩,⟨(R u7 Z341 7),(R u24 (R u7 Z1135 7) 24),Z2336,Z3578⟩,⟨(R u107 Z526 107),Z1381,(R (R u114 Z2591 114) u122 122),Z3861⟩,⟨Z728,(R u36 Z1727 36),(R u56 (R u24 Z2866 24) 56),Z3965⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R Z2141 u58 58),Z3335⟩,⟨(R u65 Z422 65),(R u56 (R u24 Z1189 24) 56),Z2365,Z3652⟩,⟨Z573,(R Z1495 u94 94),Z2647,Z3886⟩,⟨Z769,(R u36 Z1843 36),(R u121 Z2942 121),Z3988⟩⟩,⟨⟨(R u36 Z159 36),Z1006,(R (R u107 Z2222 107) u123 123),Z3436⟩,⟨Z459,(R u57 Z1250 57),(R u63 Z2385 63),Z3713⟩,⟨(R Z625 u5 5),(R u63 Z1571 63),(R u101 Z2742 101),Z3910⟩,⟨Z798,(R u37 Z1907 37),(R u57 Z3111 57),Z4012⟩⟩,⟨⟨Z293,Z1060,(R u37 Z2278 37),Z3508⟩,⟨Z484,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2487,Z3789⟩,⟨Z689,Z1642,(R u114 Z2798 114),Z3943⟩,⟨(R u65 Z849 65),Z1958,(R (R Z3183 u30 30) u58 58),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4074,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u114 Z908 114),(R u57 Z2074 57),(R u124 Z3309 124)⟩,⟨(R u71 Z361 71),(R u7 Z1148 7),Z2342,Z3593⟩,⟨(R u107 Z538 107),(R (R Z1392 u92 92) u123 123),Z2606,Z3874⟩,⟨(R u71 Z740 71),(R Z1760 u100 100),(R u57 Z2921 57),Z3970⟩⟩,⟨⟨⟨Z88,Z4123,Z88,Z88⟩,Z952,Z2156,Z3384⟩,⟨Z436,(R u56 (R u24 Z1197 24) 56),Z2369,Z3658⟩,⟨Z594,Z1499,(R u56 (R u36 Z2666 36) 56),Z3898⟩,⟨Z774,(R u101 Z1889 101),(R u63 (R u57 Z3010 57) 63),Z3994⟩⟩,⟨⟨Z181,(R (R Z1021 u88 88) u92 92),(R u36 Z2238 36),Z3445⟩,⟨Z469,(R u121 Z1265 121),(R u107 Z2415 107),Z3756⟩,⟨Z644,Z1581,Z2753,Z3921⟩,⟨Z806,(R u37 Z1912 37),(R u63 (R u57 Z3118 57) 63),Z4019⟩⟩,⟨⟨(R u71 Z319 71),Z1076,(R u101 Z2307 101),Z3524⟩,⟨Z488,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 (R u114 Z2516 114) 121),Z3810⟩,⟨(R Z702 u94 94),(R (R Z1657 u88 88) u92 92),(R u56 Z2807 56),Z3947⟩,⟨Z866,(R u37 (R u7 Z1974 7) 37),Z3198,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4085,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R u121 (R u107 Z2102 107) 121),Z3321⟩,⟨Z387,(R u71 Z1171 71),Z2346,Z3614⟩,⟨Z548,(R Z1470 u30 30),Z2619,Z3878⟩,⟨(R u71 Z748 71),(R u36 Z1819 36),(R u57 Z2925 57),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4135,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z967,(R Z2168 u122 122),Z3390⟩,⟨Z446,(R u56 (R u24 Z1202 24) 56),Z2374,Z3665⟩,⟨(R Z598 u92 92),(R u63 Z1557 63),(R u124 (R u114 Z2688 114) 124),Z3902⟩,⟨Z778,(R u101 Z1895 101),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4001⟩⟩,⟨⟨Z247,Z1028,(R u107 Z2253 107),Z3452⟩,⟨Z476,(R u121 Z1274 121),Z2442,Z3760⟩,⟨Z665,Z1590,(R u56 Z2768 56),Z3929⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),(R u121 Z3138 121),Z4024⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1123 u88 88) u94 94),(R u101 Z2316 101),Z3566⟩,⟨Z493,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z2529 121),Z3828⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),(R u63 (R u56 Z2815 56) 63),Z3953⟩,⟨Z892,(R u101 (R u71 Z2000 71) 101),(R (R Z3210 u94 94) u122 122),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R u56 (R u36 Z2028 36) 56),(R (R u63 Z3234 63) u64 64)⟩,⟨Z334,(R (R Z1128 u88 88) u94 94),Z2330,Z3574⟩,⟨Z522,(R Z1365 u28 28),(R u114 Z2583 114),Z3833⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1704 65) 101),(R (R Z2856 u120 120) u127 127),Z3962⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,Z2135,Z3327⟩,⟨(R u1 Z398 1),(R u24 Z1183 24),Z2358,Z3620⟩,⟨(R Z570 u28 28),Z1488,(R Z2644 u123 123),Z3883⟩,⟨Z764,(R u36 Z1840 36),(R u121 Z2939 121),Z3984⟩⟩,⟨⟨Z141,(R Z994 u28 28),(R (R u107 Z2219 107) u123 123),Z3432⟩,⟨Z455,(R u57 Z1244 57),Z2379,Z3708⟩,⟨(R Z620 u5 5),(R u63 Z1566 63),(R u101 Z2729 101),Z3907⟩,⟨Z790,(R u101 (R Z1904 u69 69) 101),Z3105,Z4007⟩⟩,⟨⟨Z288,Z1054,(R u124 Z2265 124),Z3469⟩,⟨Z481,Z1282,Z2471,Z3784⟩,⟨(R Z678 u30 30),Z1606,Z2788,Z3940⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z905 114),(R (R Z2058 u100 100) u120 120),(R u124 Z3302 124)⟩,⟨(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z1137 7) 24),Z2339,Z3579⟩,⟨(R u107 Z529 107),(R (R Z1389 u92 92) u123 123),(R (R u114 Z2592 114) u122 122),Z3866⟩,⟨(R u71 Z733 71),(R u114 Z1755 114),(R u56 (R u24 Z2875 24) 56),Z3966⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,Z947,(R Z2142 u58 58),Z3337⟩,⟨(R u65 Z424 65),(R u56 (R u24 Z1191 24) 56),Z2366,Z3653⟩,⟨Z576,(R Z1496 u94 94),(R u56 (R u36 Z2653 36) 56),Z3895⟩,⟨Z770,(R u36 Z1844 36),(R u121 Z2943 121),Z3989⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1017 u88 88) u92 92),Z2223,Z3437⟩,⟨Z460,(R u57 Z1251 57),(R u63 Z2392 63),Z3715⟩,⟨Z628,(R u63 Z1572 63),(R u101 Z2745 101),Z3914⟩,⟨Z800,(R u37 Z1908 37),(R u57 Z3112 57),Z4015⟩⟩,⟨⟨(R Z295 u69 69),Z1067,(R u37 Z2285 37),Z3509⟩,⟨Z485,(R (R Z1312 u28 28) u58 58),Z2488,Z3791⟩,⟨Z691,(R (R (R Z1653 u88 88) u92 92) u94 94),Z2799,Z3944⟩,⟨Z859,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4077,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u114 Z909 114),(R u121 (R u107 Z2093 107) 121),(R (R Z3314 u120 120) u127 127)⟩,⟨(R u71 Z362 71),(R u7 Z1149 7),Z2343,Z3596⟩,⟨Z540,(R Z1393 u123 123),Z2615,Z3875⟩,⟨(R u71 Z742 71),Z1765,(R u57 Z2922 57),Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4128,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z958,(R Z2164 u122 122),Z3385⟩,⟨Z440,(R u56 (R u24 Z1198 24) 56),Z2370,Z3660⟩,⟨(R Z595 u92 92),Z1553,(R u124 (R u114 Z2675 114) 124),Z3899⟩,⟨Z775,(R u101 Z1890 101),(R u63 (R u57 Z3012 57) 63),Z3997⟩⟩,⟨⟨Z184,(R (R Z1022 u88 88) u92 92),(R u36 Z2241 36),Z3446⟩,⟨Z470,(R u121 Z1268 121),(R Z2432 u127 127),Z3757⟩,⟨(R Z647 u69 69),Z1582,(R u56 Z2755 56),Z3922⟩,⟨Z807,(R u37 Z1913 37),(R u57 Z3123 57),Z4020⟩⟩,⟨⟨(R u71 Z320 71),Z1109,(R u101 Z2310 101),Z3545⟩,⟨Z489,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 (R u114 Z2519 114) 121),Z3823⟩,⟨(R Z703 u94 94),(R (R (R Z1658 u88 88) u92 92) u94 94),(R u63 (R u56 Z2808 56) 63),Z3949⟩,⟨Z875,(R u101 (R u71 Z1988 71) 101),(R (R Z3206 u94 94) u122 122),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,(R u121 (R u107 Z2106 107) 121),Z3322⟩,⟨(R u1 Z389 1),(R u71 Z1172 71),Z2347,Z3615⟩,⟨Z551,(R Z1472 u30 30),Z2624,Z3879⟩,⟨(R u71 Z749 71),(R u36 Z1820 36),(R u57 Z2926 57),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4138,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z969,(R Z2169 u122 122),Z3413⟩,⟨Z450,(R u24 Z1203 24),Z2375,Z3666⟩,⟨Z599,(R u63 Z1560 63),Z2700,Z3903⟩,⟨Z779,(R u101 Z1896 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4002⟩⟩,⟨⟨Z261,Z1032,(R u124 (R u107 Z2255 107) 124),Z3455⟩,⟨Z477,(R u121 Z1276 121),(R Z2456 u64 64),Z3761⟩,⟨(R Z673 u30 30),Z1591,(R u56 Z2769 56),Z3930⟩,⟨(R u1 Z817 1),(R u101 Z1934 101),(R u121 Z3149 121),Z4025⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1124 u88 88) u94 94),(R u101 Z2317 101),Z3568⟩,⟨Z496,Z1341,(R u121 Z2532 121),Z3829⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),(R u63 Z2817 63),Z3955⟩,⟨(R u114 Z894 114),Z2011,(R u63 Z3225 63),Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
