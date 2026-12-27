import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 155653) (lf 11879686309) (lf 139103053652125) (lf 3326269)) (node (lf 918828891648401540) (lf 173731159187508) (lf 59930162520133) (lf 16912539772)) (node (lf 972878685320454280) (lf 7969930299079227113608) (lf 139104127590573) (lf 13893009460)) (node (lf 55528894275619) (lf 6107603027) (lf 8523833439) (lf 126458870415456))) (node (node (lf 4630585349) (lf 16040452263) (lf 105785658228184424664121374) (lf 3260747)) (node (lf 2214731785) (lf 106115221553312) (lf 1892455) (lf 138548666662936)) (node (lf 253975) (lf 1925327) (lf 1076488969238724782) (lf 126456722931776)) (node (lf 125905692598437) (lf 52232641372183) (lf 141304157438144) (lf 125905692598437))) (node (node (lf 22541666164741) (lf 797232803100295312) (lf 53332622934096) (lf 3228003)) (node (lf 5704458259) (lf 11953940565911115702276) (lf 128108608659657) (lf 17046929534)) (node (lf 53330676293649) (lf 14832738501) (lf 679987) (lf 117661166649416)) (node (lf 6912598055) (lf 123709622395033) (lf 3326217) (lf 6912598055))) (node (node (lf 92919001391241) (lf 12349513892) (lf 9445746397715736690848) (lf 3277179)) (node (lf 118207768879251) (lf 1646665) (lf 1941739) (lf 12886310976)) (node (lf 106113677861009) (lf 1712209) (lf 68727732019293) (lf 16912449615)) (node (lf 128104984289417) (lf 1794259) (lf 3211553) (lf 128104984289417)))) (node (node (node (lf 1106053) (lf 97318390243469) (lf 1135028616763637916) (lf 3350935)) (node (lf 647215) (lf 1040449) (lf 59380406698052) (lf 11543969816)) (node (lf 1794205) (lf 8560262142083443753096) (lf 1135037413930401964) (lf 125356405981236)) (node (lf 55528894275589) (lf 6107586579) (lf 1153061708850118878) (lf 138553766936676))) (node (node (lf 4630814725) (lf 35737416572945) (lf 140202833862871) (lf 3260753)) (node (lf 5436088337) (lf 1153027619828400288) (lf 60480052543558) (lf 12080873524)) (node (lf 10805829783) (lf 1053962173398220994) (lf 7449747505) (lf 1597519)) (node (lf 99517413499013) (lf 51682885550102) (lf 3219847) (lf 99517413499013))) (node (node (lf 40133852274697) (lf 3557187603) (lf 141302345490653) (lf 3195245)) (node (lf 5704687641) (lf 125907840311429) (lf 128108541542600) (lf 13087604776)) (node (lf 10625756967207516225552) (lf 14832738445) (lf 1859795) (lf 138551887888456)) (node (lf 783718705347707014) (lf 123159866572952) (lf 3244303) (lf 783718705347707014))) (node (node (lf 7379454313395251101828) (lf 3355754518) (lf 7181475939) (lf 1409159)) (node (lf 1253401) (lf 43985364631620) (lf 7315742821) (lf 1695916)) (node (lf 1335331) (lf 6510223433) (lf 68727664902236) (lf 14362001492)) (node (lf 8560081976655523119240) (lf 68725718605909) (lf 3178789) (lf 8560081976655523119240)))) (node (node (node (lf 1335431) (lf 401455) (lf 69825498701915) (lf 3342661)) (node (lf 1695889) (lf 1581121) (lf 130307497681093) (lf 109961363914776)) (node (lf 119857371906194) (lf 876623) (lf 7449960495) (lf 13087801408)) (node (lf 95119098552483) (lf 981902380672499858) (lf 140204243271902) (lf 139654889193596))) (node (node (lf 13221798021) (lf 11215908654132681310224) (lf 140202699579551) (lf 3293533)) (node (lf 11879587985) (lf 1859779) (lf 131407277777095) (lf 1278031)) (node (lf 14966579351) (lf 7315529805) (lf 60480387940400) (lf 15033983072)) (node (lf 8412490009117514285188) (lf 8191327264458147414166) (lf 3285391) (lf 8412490009117514285188))) (node (node (lf 9740205143287027277828) (lf 4094074931) (lf 141302345474257) (lf 3244399)) (node (lf 1237015) (lf 56630687899719) (lf 7449976939) (lf 11274977320)) (node (lf 106113677910169) (lf 663631) (lf 16577781975) (lf 14362001487)) (node (lf 22542605918217) (lf 8255152219) (lf 3178773) (lf 22542605918217))) (node (node (lf 95118293082253) (lf 106115288604825) (lf 7181459491) (lf 13422878792)) (node (lf 17593863946248) (lf 43985364615176) (lf 7315693645) (lf 15302230116)) (node (lf 441380253823434787) (lf 101553310987325458780586000) (lf 68726725247036) (lf 16912449620)) (node (lf 1433773) (lf 68725718556749) (lf 3326247) (lf 1433773)))) (node (node (node (lf 873787397950718084) (lf 909359) (lf 69825498701855) (lf 3342663)) (node (lf 1695903) (lf 35738154827808) (lf 8707908163813707907236) (lf 117657945423896)) (node (lf 1302559) (lf 1679555) (lf 69826438324327) (lf 12885590080)) (node (lf 125905692565667) (lf 6241820741) (lf 141304224555201) (lf 125905692565667))) (node (node (lf 1368199) (lf 106114751766697) (lf 1843297) (lf 3277151)) (node (lf 679955) (lf 46734143692805) (lf 8781695141208057757862) (lf 15033663584)) (node (lf 53330676293663) (lf 14027432133) (lf 1007699) (lf 17047249022)) (node (lf 56628003282983) (lf 9076798001593970114710) (lf 3178761) (lf 56628003282983))) (node (node (lf 110510650499205) (lf 12349513892) (lf 9445746397716005191888) (lf 3252619)) (node (lf 5838659603) (lf 127008023060679) (lf 8255299691) (lf 126455112319016)) (node (lf 123705863938201) (lf 1712335) (lf 8523833451) (lf 15301640271)) (node (lf 22542538801160) (lf 14967087323) (lf 3227927) (lf 22542538801160))) (node (node (lf 112710479093893) (lf 105565532782744) (lf 15369789603) (lf 14362402902)) (node (lf 972865490711134344) (lf 119311039013061) (lf 139104127639781) (lf 105565196386356)) (node (lf 1859747) (lf 941365585509941392) (lf 16980476124) (lf 126458199326806)) (node (lf 1433763) (lf 139103053766813) (lf 3195197) (lf 1433763))))) (node (node (node (node (lf 286725) (lf 15906250925) (lf 1135030266232520908) (lf 3211583)) (node (lf 385041) (lf 1423205656265465908) (lf 59930162520101) (lf 17046757502)) (node (lf 1302685) (lf 8560226109437932765320) (lf 130307497500845) (lf 12080283700)) (node (lf 29139809902597) (lf 5704933395) (lf 8523735135) (lf 138553498501216))) (node (node (lf 106501) (lf 1450033) (lf 105785658223678075989245982) (lf 3293515)) (node (lf 3288473609) (lf 140750441873584) (lf 61029808365639) (lf 139648178307096)) (node (lf 6375596055) (lf 1794243) (lf 1144045712696787118) (lf 138551351017536)) (node (lf 99517145063557) (lf 51682885648454) (lf 3162371) (lf 99517145063557))) (node (node (lf 40133852209157) (lf 864788446912512144) (lf 53332622934048) (lf 3309923)) (node (lf 5704687635) (lf 125907840344261) (lf 128108608659625) (lf 11544100904)) (node (lf 10625612834976808763408) (lf 15906480325) (lf 67076786634802) (lf 123158724870216)) (node (lf 10847144907794660253730) (lf 123159866687688) (lf 3244301) (lf 10847144907794660253730))) (node (node (lf 110511187435657) (lf 417831) (lf 9445746396616225063072) (lf 10201653272)) (node (lf 118208171548823) (lf 44535120453701) (lf 1958123) (lf 1597612)) (node (lf 123708011454617) (lf 53331750395977) (lf 68727732019261) (lf 16913129596)) (node (lf 128105521160329) (lf 1810525) (lf 3244321) (lf 128105521160329)))) (node (node (node (lf 1204357) (lf 130304007577741) (lf 1135030266232406172) (lf 3178821)) (node (lf 1216014783430770704) (lf 1040431) (lf 59380406698020) (lf 98966247473176)) (node (lf 1302675) (lf 647245) (lf 1957999) (lf 126455917625396)) (node (lf 10773132748219717271556) (lf 14698602707) (lf 140754603131118) (lf 139653278580836))) (node (node (lf 11074084997) (lf 4362477609) (lf 123710025162911) (lf 3342673)) (node (lf 5436219409) (lf 1614019) (lf 60480052543526) (lf 12886179904)) (node (lf 14966595743) (lf 1679437) (lf 7315529777) (lf 1695939)) (node (lf 125906229502117) (lf 122610110882003) (lf 3227907) (lf 125906229502117))) (node (node (lf 40134926016521) (lf 417827) (lf 123710025212065) (lf 3244397)) (node (lf 5704687621) (lf 1026932878649893058) (lf 128108541313192) (lf 109962437656616)) (node (lf 88521357631641) (lf 15906480269) (lf 16510632146) (lf 139651399532616)) (node (lf 1035923583015338118) (lf 1794139) (lf 3260687) (lf 1035923583015338118))) (node (node (lf 147339658502148) (lf 106115288703145) (lf 6778806307) (lf 12080701492)) (node (lf 2214797335) (lf 360328107062231048) (lf 8389501035) (lf 1409108)) (node (lf 2617548835) (lf 53331750363153) (lf 68727664902204) (lf 15033172052)) (node (lf 8560118005452542083208) (lf 53332555767885) (lf 3227941) (lf 8560118005452542083208)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 53332690034719) (lf 3211591)) (node (lf 1302663) (lf 4362575921) (lf 130307766132933) (lf 10201194520)) (node (lf 14832378013) (lf 876635) (lf 8523735143) (lf 109964048269376)) (node (lf 99517145063587) (lf 51132995625029) (lf 141304359002337) (lf 99517145063587))) (node (node (lf 882795696314450053) (lf 97318524526761) (lf 8265145767599913156766) (lf 3162463)) (node (lf 7674638256168252833928) (lf 1613893) (lf 131407143526567) (lf 1695900)) (node (lf 1318945) (lf 6241755205) (lf 7382630448) (lf 15302418532)) (node (lf 1368103) (lf 9076798002144061571222) (lf 3293443) (lf 1368103))) (node (node (lf 9740205152083120300036) (lf 3557187621) (lf 141302345474209) (lf 3285391)) (node (lf 1677910035) (lf 1468220762757857351) (lf 7315742819) (lf 117659019165736)) (node (lf 123708011454623) (lf 647239) (lf 8523849851) (lf 14362992726)) (node (lf 26940786647049) (lf 6376087635) (lf 3227925) (lf 26940786647049))) (node (node (lf 112710479126669) (lf 105565532881064) (lf 13060772241828668530722) (lf 1105999)) (node (lf 101715631349911) (lf 114912455614661) (lf 8389501005) (lf 15436447846)) (node (lf 11208532131) (lf 123709085556937) (lf 140754468831452) (lf 17046683732)) (node (lf 15772016813) (lf 12839366271999406669900) (lf 3178801) (lf 15772016813)))) (node (node (node (lf 1089541) (lf 11879702695) (lf 69825364451415) (lf 3162443)) (node (lf 1695919) (lf 141300197695665) (lf 1044961022799544484) (lf 123155503644696)) (node (lf 2214846487) (lf 1794253) (lf 110621361574202983892762670) (lf 117660629778496)) (node (lf 125906229436579) (lf 50583239802948) (lf 141304291885280) (lf 125906229436579))) (node (node (lf 1630343) (lf 97318390276241) (lf 53332690051153) (lf 3318163)) (node (lf 1237139) (lf 55531042086981) (lf 9076843046387410583718) (lf 15302099044)) (node (lf 35736342700049) (lf 14832771277) (lf 1007667) (lf 13422420040)) (node (lf 6912548903) (lf 123709622509769) (lf 3211529) (lf 6912548903))) (node (node (lf 92919001325701) (lf 1507509) (lf 8302034753247350751392) (lf 3187075)) (node (lf 5838725143) (lf 7896134315035445444742) (lf 549499634927362146) (lf 138549740404776)) (node (lf 106113677893777) (lf 1695943) (lf 8523833435) (lf 15302516836)) (node (lf 26391030841352) (lf 14832853203) (lf 3277079) (lf 26391030841352))) (node (node (lf 112711552835717) (lf 68723839311925) (lf 15772475619) (lf 15033491552)) (node (lf 972878685320454294) (lf 128107132035269) (lf 130307900350637) (lf 13087703092)) (node (lf 1351717) (lf 1008921229322190992) (lf 140754468831452) (lf 138552827412566)) (node (lf 1925295) (lf 139103322218701) (lf 3244349) (lf 1925295))))) (node (node (node (node (lf 286739) (lf 15906218149) (lf 1008927827197264028) (lf 3244351)) (node (lf 647185) (lf 532527) (lf 55531981545509) (lf 10470227992)) (node (lf 14698143901) (lf 8560262138234951729288) (lf 139104127393965) (lf 117659824472116)) (node (lf 55528894308389) (lf 6107619411) (lf 69827176546398) (lf 139653010145376))) (node (node (lf 303109) (lf 3288719401) (lf 123710025195735) (lf 3342667)) (node (lf 5435957257) (lf 140750441873568) (lf 56631493189671) (lf 11275567144)) (node (lf 778271) (lf 1925315) (lf 7449976913) (lf 139650862661696)) (node (lf 125906229469349) (lf 51682885648406) (lf 3187075) (lf 125906229469349))) (node (node (lf 40134925950981) (lf 434227) (lf 53332622835744) (lf 3342691)) (node (lf 3556974597) (lf 112713432342661) (lf 128108608430249) (lf 98967321215016)) (node (lf 10625756950164884619280) (lf 13758931085) (lf 2023651) (lf 125357748158536)) (node (lf 127004935774371) (lf 123159866687640) (lf 3162383) (lf 127004935774371))) (node (node (lf 110512261177481) (lf 417815) (lf 1859683) (lf 1278087)) (node (lf 711652314142883974) (lf 40136939708425) (lf 1925347) (lf 13423181896)) (node (lf 123708011454609) (lf 5436448841) (lf 68727731888189) (lf 17046683727)) (node (lf 6789194545579406164104) (lf 53332555817045) (lf 3277089) (lf 6789194545579406164104)))) (node (node (node (lf 1597573) (lf 1062946280693858444) (lf 1826911) (lf 3195205)) (node (lf 1187975) (lf 1040415) (lf 55531914428452) (lf 105563317338136)) (node (lf 1794207) (lf 876621) (lf 7449960551) (lf 138550545711156)) (node (lf 10773348921001831055364) (lf 14430134419) (lf 140754603131102) (lf 138553901154406))) (node (node (lf 13221568645) (lf 3288670225) (lf 140202833862815) (lf 3195229)) (node (lf 2951695242168969035784) (lf 1630403) (lf 56631426072614) (lf 1597596)) (node (lf 1302679) (lf 5436448837) (lf 7382859856) (lf 1597524)) (node (lf 125905692565637) (lf 122609976533143) (lf 3252619) (lf 125905692565637))) (node (node (lf 40134926082057) (lf 417811) (lf 123709890961617) (lf 3342701)) (node (lf 1243022086067339268) (lf 918844288368394372) (lf 128108407095464) (lf 11274936360)) (node (lf 106113677910173) (lf 8707854109071898083468) (lf 17114783975) (lf 688207)) (node (lf 1384489) (lf 6376104027) (lf 3293455) (lf 1384489))) (node (node (lf 86321394720901) (lf 106115288703129) (lf 7181492323) (lf 12886007872)) (node (lf 1677910025) (lf 40136872591368) (lf 68726792478821) (lf 14362706006)) (node (lf 6644080675) (lf 5436416017) (lf 68727664771132) (lf 15301640276)) (node (lf 8560118009301034123400) (lf 68725987057749) (lf 3309861) (lf 8560118009301034123400)))) (node (node (node (lf 1597587) (lf 385063) (lf 69825498701911) (lf 3227975)) (node (lf 1433735) (lf 4362575905) (lf 1062977070778040516) (lf 13892780056)) (node (lf 14832345229) (lf 1486246157188972620) (lf 7449927727) (lf 12885549120)) (node (lf 125905424130211) (lf 6241820755) (lf 141304359002305) (lf 125905424130211))) (node (node (lf 1122439) (lf 106114751783085) (lf 9371954918371161129118) (lf 3211615)) (node (lf 1204243) (lf 46734412161093) (lf 9076870068535266394310) (lf 1278036)) (node (lf 35736342749209) (lf 7315497029) (lf 7248412720) (lf 15436636262)) (node (lf 2751782947) (lf 9076770979996205891734) (lf 3326211) (lf 2751782947))) (node (node (lf 84122371432581) (lf 4094074917) (lf 141302345441489) (lf 3309935)) (node (lf 2080579607) (lf 1468229558850879559) (lf 8255283307) (lf 123156577386536)) (node (lf 88521223381137) (lf 778319) (lf 8389615723) (lf 15033172047)) (node (lf 216195324652584968) (lf 8255168603) (lf 3277077) (lf 216195324652584968))) (node (node (lf 112711552868493) (lf 105565532881048) (lf 15504023779) (lf 1695879)) (node (lf 101715094462601) (lf 110514274869385) (lf 68726792429645) (lf 16912842876)) (node (lf 1351843) (lf 123709085524113) (lf 17181941996) (lf 123159664394326)) (node (lf 1417379) (lf 139103322218715) (lf 3211569) (lf 1417379)))) (node (node (node (lf 73733) (lf 1433767) (lf 69825364418591) (lf 3195211)) (node (lf 927837191354318982) (lf 141300197695649) (lf 1062975421309026468) (lf 125354526933016)) (node (lf 270367) (lf 1925325) (lf 140203773485287) (lf 123158187999296)) (node (lf 99517413531813) (lf 1761367) (lf 141304291885248) (lf 99517413531813))) (node (node (lf 1122313) (lf 106114751766673) (lf 53332689952801) (lf 3342687)) (node (lf 1728659) (lf 55531042021381) (lf 9076870068535266164902) (lf 15436316774)) (node (lf 53328528744465) (lf 15906513101) (lf 811091) (lf 13893173320)) (node (lf 3154436131) (lf 123709622509721) (lf 3227913) (lf 3154436131))) (node (node (lf 110511187370117) (lf 12349513892) (lf 9445746397716005191840) (lf 3219847)) (node (lf 10256777031044749778962) (lf 8486430125394151096454) (lf 16040960235) (lf 139649252048936)) (node (lf 123705863938193) (lf 1827023) (lf 13946306041455445885018) (lf 15435874383)) (node (lf 26391030824968) (lf 1810651) (lf 3326231) (lf 26391030824968))) (node (node (lf 112711552966797) (lf 173727132655668) (lf 15504007331) (lf 15301927012)) (node (lf 972878684850667656) (lf 128107668971721) (lf 139104127639725) (lf 109963242962996)) (node (lf 29139809902627) (lf 1728595) (lf 2089087) (lf 139652339056726)) (node (lf 1925283) (lf 123709890863261) (lf 3277117) (lf 1925283))))) (node (node (node (node (lf 141839281831940) (lf 15906218125) (lf 1135030266232520860) (lf 3277119)) (node (lf 647199) (lf 532511) (lf 59930162274341) (lf 92369177608216)) (node (lf 1286291) (lf 8560262142083443769480) (lf 1067481769849749676) (lf 123157382692916)) (node (lf 55528088969221) (lf 5839151123) (lf 141304358887647) (lf 126459138850916))) (node (node (lf 565253) (lf 4362477615) (lf 140202833862875) (lf 3211601)) (node (lf 3288604689) (lf 140750441808032) (lf 61029808136231) (lf 1409180)) (node (lf 1319071) (lf 1925339) (lf 7449976881) (lf 13423370312)) (node (lf 125905424130181) (lf 47834259308566) (lf 3195139) (lf 125905424130181))) (node (node (lf 22541666230281) (lf 3557187619) (lf 53332488618016) (lf 3178861)) (node (lf 5704458245) (lf 125907571875973) (lf 128108474212521) (lf 105564391079976)) (node (lf 10625756967207516225560) (lf 15906611405) (lf 2023635) (lf 126457259802696)) (node (lf 127005338443943) (lf 119311374549144) (lf 3211535) (lf 127005338443943))) (node (node (lf 110512261243017) (lf 319511) (lf 6913040483) (lf 11275395112)) (node (lf 963857191810515078) (lf 44535120453641) (lf 1941613) (lf 1409103)) (node (lf 8265006124671624741008) (lf 6510223437) (lf 68726792364093) (lf 17047347326)) (node (lf 8560118009301034123428) (lf 68725987057755) (lf 3326241) (lf 8560118009301034123428)))) (node (node (node (lf 1204359) (lf 1433647) (lf 53332690034775) (lf 3227973)) (node (lf 1302673) (lf 1432213955031711774) (lf 59380406452260) (lf 13087473688)) (node (lf 1794195) (lf 745551) (lf 8523735147) (lf 139650057355316)) (node (lf 10773348927598900822020) (lf 14698569875) (lf 140754603065566) (lf 139653412798566))) (node (node (lf 13221601413) (lf 4362477585) (lf 140202699612375) (lf 3277149)) (node (lf 11879456905) (lf 1728707) (lf 60480052314150) (lf 13423050824)) (node (lf 1826975) (lf 6241787981) (lf 7382859824) (lf 14362894422)) (node (lf 125906229436549) (lf 9076798002144061571270) (lf 3260675) (lf 125906229436549))) (node (node (lf 9740061028098951421956) (lf 1482805) (lf 141302345474265) (lf 3211631)) (node (lf 1243039678253383684) (lf 1630279) (lf 1925227) (lf 13892911144)) (node (lf 123705863954589) (lf 1695823) (lf 17114783959) (lf 1695828)) (node (lf 26940786663461) (lf 6241869907) (lf 3326223) (lf 26940786663461))) (node (node (lf 95117487743109) (lf 101716973658265) (lf 6913024035) (lf 1597575)) (node (lf 2214797321) (lf 43985364631560) (lf 8389501029) (lf 15033794656)) (node (lf 6644097059) (lf 6510223377) (lf 563017030879117372) (lf 15435874388)) (node (lf 8560118009301034107016) (lf 68725987057741) (lf 3227943) (lf 8560118009301034107016)))) (node (node (node (lf 1597603) (lf 7449468967) (lf 53332690001951) (lf 3260743)) (node (lf 1433759) (lf 4362477601) (lf 1062977070778040484) (lf 10201235480)) (node (lf 120957017759884) (lf 1695949) (lf 8523735087) (lf 13893107776)) (node (lf 99517413499043) (lf 5704933445) (lf 141304358772929) (lf 99517413499043))) (node (node (lf 1237127) (lf 106114751783081) (lf 9371950412022486253726) (lf 3244383)) (node (lf 188435) (lf 55531042054213) (lf 9076870068535266394278) (lf 14362574934)) (node (lf 53328528793625) (lf 7315628109) (lf 1007715) (lf 16913031292)) (node (lf 3154452519) (lf 9076798002144061472918) (lf 3350935) (lf 3154452519))) (node (node (lf 92918464454789) (lf 32988906012708) (lf 141302345441441) (lf 3342703)) (node (lf 5838675991) (lf 1468229559387799623) (lf 7449960547) (lf 125355600674856)) (node (lf 106113677893785) (lf 909391) (lf 8389615707) (lf 15034081376)) (node (lf 26391030841380) (lf 549490837760467026) (lf 3211543) (lf 26391030841380))) (node (node (lf 95118293049477) (lf 101716906541208) (lf 15772459235) (lf 1106004)) (node (lf 828750302635278472) (lf 128106595147913) (lf 13429788191944845590604) (lf 17047060606)) (node (lf 1368227) (lf 1008921229322191048) (lf 17181941980) (lf 125358687682646)) (node (lf 1925293) (lf 123709890977949) (lf 3178813) (lf 1925293)))) (node (node (node (lf 2483101701) (lf 1958063) (lf 105784551419033653416149022) (lf 3244363)) (node (lf 1187857) (lf 141300197630113) (lf 1062977070777794724) (lf 126454038577176)) (node (lf 6375612447) (lf 1794255) (lf 140203773452463) (lf 125357211287616)) (node (lf 95119098552453) (lf 47834326425623) (lf 141304291655872) (lf 95119098552453))) (node (node (lf 22541129293829) (lf 106114751733905) (lf 53332555735073) (lf 3195235)) (node (lf 3556974611) (lf 11953940561512800755716) (lf 9076870067985174806694) (lf 16912711804)) (node (lf 53330676293657) (lf 14027432077) (lf 811059) (lf 13422461000)) (node (lf 6912532515) (lf 119311441666201) (lf 3293449) (lf 6912532515))) (node (node (lf 110512261111941) (lf 1482916) (lf 9445746397716005126304) (lf 3244411)) (node (lf 87421443301523) (lf 8486466157489704943750) (lf 15906726115) (lf 12081004596)) (node (lf 123708011454621) (lf 1958095) (lf 2072701) (lf 15436734566)) (node (lf 97318121808009) (lf 1827035) (lf 3178785) (lf 97318121808009))) (node (node (lf 918820095555379332) (lf 173731159212093) (lf 1876069) (lf 15436144742)) (node (lf 7969822190145161576584) (lf 8560262142083443769540) (lf 139104127590605) (lf 12080242740)) (node (lf 55528088969251) (lf 5839167571) (lf 8523833455) (lf 125359358771296)) (node (lf 128654538801314) (lf 139103322218653) (lf 3309885) (lf 128654538801314))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ec41c86f291cb2394379847511cf130424a48e5837609a40ec80db11cd23762af861b115223744728239046a157c467840711da00d43fb48ed844603a417083e311da00dc339867b0cce23a433c83bf01f123b62af88eb919e1fdc20348e9910223a446081dc91d3220442888850042030c46088c291cb186c2af88cf11ba238445480e905c20f8c15382a10b3609c42be88e5006e00d401d867b0cce091444080f90cfa0efc33c88510566032c4608303098219fc0dd826903b2075c06d80a3044a239e14780510b7a1812472c61b0abe237446848e3844a08b4415c28f1056022a2e5c6530b95230612a88c10ae1238619d837a91bf0dbc116853291bb157c20388a9047a018c03888db81660cec45a48d982b6019446bc277054123562af88d091a7061437848d1919e201420348cf862e0c7c20148cd81660d2403884089197032434248c9806e00d433288090cc51eae12287aa907f027411a82a68c3720fc363824f04e6186a463c475092d231606882688c371b8438b871107c61aac30d888111721c7230dc6ab0dc21c5c388861b11730ff445c461b8e2a0b841f1855f118a186c19588b4918b1c7c064868d0186032c12282e107c62304461839b06fe1c6c1df88c5036606ec41c8720918b09a40ec80d1007a03f2461c335057e1834305865d0cb616ec2d18007036a075c0ec822d00a1230606180cb04aa05f44508007066a16d415f86090c2120fe1f1883f098a131c390871f09de15c412a881e907f1b8441f88bf8d560ff438b87110d5622e61fb81f7065120fe1f1883f0dc2157c38e888111721c7a45dc0c90d1922061228881117522f629c8568917715c4450848704ad22e60d0849f116f0d0445ac3dd0805220612a88b311020e6c2b184810a8522ce29e8397091922c607083b2907f1b8438b87150e220b841f1855f09ce0d1c41f871f09f60ca41ec85690a72154c355872507ee168430d839b065a22be296850b0b1d20fe27383e3107d22b60d08475093522ae0d08475093122a60ab8163080d0f6e1ed83d9075d229e36487b90d49229615582ad05fd228e1af835d0b1d1f6611f87d88f3f0184059431d863a1e7a450c56d113f14e41cd489d86fe0e9a44dc3190646100a284c3470a120c9c201489986d214d2205c1c70a3e12da0eac03d03a9101e205831b080d225e2a9856c912b138c0ff41918322067c449c107003122461c2840f0745223e0388155022d22362ab85550629222e32d85a3000d183e32c860e911303240a141ed80ce07b2443c3690a6522161f6853506d20cb430d48838602206c18445bd8cb216f2440c3ed107f15c42b48255107d20c615785770aea0f6c418487f876a0edc1c5843490fb08e4151487b84f61c9243cc625062921de1f1887589ce15e2439c24504d121c61b582ee90df152425f486d80ce0c12435c46d08de1e92434c0d501a61ea2427c2b7109d219e1b482f090cb0acc273849c90c70b442564861847a08d404e45f3846217cc04545a98b52171e2e3808a90bf119c254424184820a9a42ec1a510b709ac12c48598356097a42bc345093921561b4844690a7187c18a485186fe0e6a427c4670911213615b848e909701f408b484984460a82423c1570af621161a581168c5f141437b46218c5e16c618a85b10c41210e03e820c90830b1c24d483f8a6e122a41ec53305d2142c16784be90770da4177483988ea154416c84c1097520de24585370ad520d60dd81d6906706ec0ec4831868e1384194482f84da0962416c54d03ee04bc290858e9057172c3298606905313bc2b54827825602c6058809c904b001c06785a30cb61742411c1ad03320062410c42507160eba1d6c0f9075a0c0230dc5690a72155c2aa839b062a032c15f861b0cb6182a2d2c5a50c360c5240fc46709152076117836f0a69206e16f84c505b520661ef8590902f154c2b5481589ba087c291481385b21f942a484ba9023134426b8488901f04bc1ef8434901b0dfc1d2480b85da029417447e182c61f82404c3c10fe9201e29d856c900b07c43fb47df84d61f7a401c5130a5920062ca85748fff187418a47fd885a16323fdc5930ff310a42a7858c8fef040c04e47f582b203e22dbc3150b6e18923f9c59505491fc61f684468fdf09ec35047ed84f61bd23f5c47509291fa60cb825e8fcf140424b457389ce0f8c2b946178ca6185a3f2c2d90aa20ed23f1c19d04b11f862cc82a88fbf08e40ce81ee8fbb006415582ad06091f6e1ac835b060d1f6611b809c8faf058c07c47d58a0215d23e9c1a1098e07a23e8c26f04e21be2396c72d00311f3e33b874f01391f362c9871c8f970f040b180fe8f9309b413786c68f8f131c13781a503d51f1628a850d0f87022c18a85c70cba18723e0c475098612da3dfc12d017603923dec4e70ae91eee0dd84aa8f730ff41fb832880a7022c02985c50cb616e23dbc4ab0a7e09a23dac3e30ad11ece13782608f6318643d7c08b0b6e173a3d6c15302ca02723d5c18504ad0e3e13582a283630e3c2a540138016004c0d847a9800e022c2d3865d0b8d16b600385ad0b551e9e1c583b88f4b001c3d1c3150f4316ac32c861e8f3f0c9c20445f38b8a196c2f9479d82ba053c04e479b82be0a9a3ccc2b707350c9619280188f2f171c2d485a7036a001a3cac0d7074d1e4e0e085150955) (ReplayFast.packedGroup 6 0x19bc33a88b90cc903d62af88a90a12235407a86c10b2e0a9c11a823d0f9503d61f186b10abe23544548553112e15a427584f301ea088c11c8235047a1a9404e87fd0d6e09541de80e3069323c40ee40f587c6157c46a86b10aa615a427584f309de1aec27388970d5a22a415382a108a2113c22482710d4a1ff435b825501ea0d2410681f11046042c04e40f581ea0d261a483dd081103d6356820d0166208c01e80f5071a20cc1d985510d791ff63cd8225045a149c2c287a3883a106c3e145098abe22a42848235047a1e8c2cb88a30f97165c3fe883e8f47142411c8223048a0f8c3e5835f06ba0d3c1ad87670d9e154c44b856909de1d6c3cd8753077a0ec40688269036606ec468875e8f370dfc42882b9018609540ee81d700960b940db83a701b61e5e3cb808a8a13157c454882d07c61e6c39587670aa615a427384ef0eb60454284479b87ee157c45483e311121e6c1508451089e112413888b90d921ce42a98569022a13cc27585530e520ab42af820d020607c40bd809d119a032c061803d01ea07640ee83b1036a149c39780070b0a106c3d1488987c6139c2b485390aa60e6c39c82b70f7213ec3c54843917e0bda3fbc2b70c3b22cc1cd42f783c60bdc46c855f080e1b8437783e3048a1b9433486e7119e03a4421888904461fdc361836910aa1104299840d0a1616dc2c882570a9e187437647f7846e08fc3fb488987c61b842af88a901d2091437382a104e21b0c1b488550882047c20685b704ae1874376854f0b22142c2998225045a186a30ec0cb023e0da4428840f056a20242b1888d0a6a1874116865d0bc2050a421c6ef07c61b9437b884304460da422085830a65210e2af86e11152166c15345df8bbe022a2dbc0c3019605f412a80070ada22842da85570aaa0ad42db4809818615a42b684eb04aa0c5430f861d0cb219742d585e1000e22240da804b03b10b8e22082e307450bde0f182f70abe233c2038809108623743e5484384460f8c2af88a9108600e401d867b0ce222041b4867d088214cc206850b1136234433f85130d06235e2a7859091a311d42a884be913700d401b83c301f1210e2af823d046a23aa404c2f7101223742af84071136093c468815b05420f7413b8403020e07d41a38843033e0062404c2f703c6202245ac007114b06d40b84809914a0f8c40482710cf6157c4548037006a03e41e186670ce219cc1b488550882047c20682a70b36153c2c8850b0a66089411688a78116177c44448a58abe101c454889b11a20f74201833b020e233402a81f5003120262af88a905410bde0f187130e3a0f8c2af85a106d22204220871f081a0bdc11185330a16163c2c187248c37022c0a185df8b8a196c2ef42f78abe101c336889b10120bdc30d48098abe0d1c45a461b880e04541064509841a0bde083882283c7186c28482f711b2232c0f188dd05fe1f2e11e82350fed078e0af824f11ae078c17fc0c90d29078e0af82ff0f360a8422888b905560ab445281e306010bfe0af844f054d0bde17f86a7048a1ba437183c10abe22a407483e30f720bdc11187cb0d8623d40dd86f31012154c37b85971107153428e858a90130b842b4856d09de1bc447688088f971ba433486e307820f8c11b823f04e2019c04e87cb054a038c22886ed076e220a17bc55f11520bdc2a986f7105b165c15342f787c6157c4548245063a1b0c07482e10ad215b427384ef0de20bdc404c8e50dd90bde37486e30f7211dc1e088ed04d20344153844905ee03e218ec27105410bfe41683e301d2157c45483c105fe08e418e823d046a0b8433286a5013a1ff43608553112e15a427788e50d6e038c2158809076120b61f180e90abe22a41e082ff047220b418ec2e10d9e0c7412285970ece154c2b6856909de1d6c45388e50ea5229e1ad835d0762034413481b3037620e43af482d85fe08d411e80e911921fda3fec597105a1ff218ec35d06b2118217fc2ff0abe22a415082a704e2165c22884490abe235418e83c101d20b841f188a70d8209142a988970ad213bc35d88e50d6e20241d880d101ea09a418381bb09821af2404c2cf05b21af43edc1bb0a2612ba17bc3b105ee0bd424a43b78566214217fc55f11521e6c22882a104e211242cb82fe87630ec42a383b685ff0f0417083e3048a23a41ad86cf0ece154c2b484ef0eb61f6c01e80f510120acc17f84c10ebe06ec46081d890130d6c428839b0ea60df41d847db878220243ed80d1098209a40dd875e91d30f0407482e107c622e415582af055a1ce436483010aa6225c07a8569076213bc39788e590a2032c06182551185236e2a882d9076d235618b831f0811142630d850911aa2366064868891ab236446e88d491b3157c203824f02b608f403888d911b5237606486628a13157c46784070c360b841f180e91152237437386690dde0914284822311ca23bc36188e911021bb437883bf11da23d613481db11e70344478c03d01f123be11b87f691cb088c1f186ef048a157c37388a901d20b84031823f0d8623a444086ed0de20efc476826901a203e2284c3e30dde09142af85090dce22a407482a70542166c138857d0d86220437888e5077e23b413480d1024203e401e88e303b523961f186ef11021bc42be82450dce0b84376885111d20acc06588c1044a08b447248ed8366)) (q (ReplayFast.packedGroup 6 0x225241dc00d10752396167850b0969226e380889a91c71374290425983560962470c2d908ea20e425a82210a46072426e8173092d237606180cb0f49235615b848c919f0f941f58878919b143c32048c388ea14d429984e70a16125425a82b311830b3c17448bf8b6622ee30a82d4917306ec23384ac916b104420c87c290df21bc1dc48ab80820762444c00d111122a611681dc9137005c00a800d0cc1225600b8015001a19da2c3c3b1076a161c2a484b491270d9c3e1488d881a0b3c1d84889802a005c321488582f60962440c549075d21b60bd825e9077005c00a865a9037013441d46e3802e1b8a3ffc40d08851ea62388739881a163239bc3530f620b5a39ac49b092e0d0c16647338a9a147425a412d825a02ec0734731844e13ac3e1472f8c121ea218ec23906391cb60fb8014840f081c10280328493091c12485ac8e5713bc36b47298d4a061435d44b98972151425e4711821e0c8a37dc74f03ea07dc00686e3802a1992364c1f103ea18ec04e407f805e01fa33dc88b0b5a17a442984f50319006633d80188d5b1a04364468f8cc61a3a33bc66d0d59198633586608ccb19dc396465f8cf2197a32ec67f0cb9196e332865a8cb319f432c46538d06194a324c6670c91190e33486428cdf0d6c40d43298cea0ca2304c6730c110ab601d82ac85bf0d6c16f42db86b60b6a16ec35b05b918ee33a863a85af0d4c16b42d586a60b52169c35305a50ca63378328802f005c194400d801a0ca200ac0150651006639880188d931cdc00c468f8d1e0062356c7110031198637d80188cbf1cbc00c465d8e6a006232dc6ad0031196639980188ca71ce400c46498d920062321c6e3003118ee39580188c131ca400c432386460062156c2ad00310abe157801886330c6400c42ab85560062158c2b1003116d630485b48c03182430045f18c1217c22f3c6090bcd177630485dc8b8318242e043158c760c52045c63b0115001e31d80068c6318ec31845bf8c7616fa2d7c6530b5d18a632986288b9b19642e645ef8cb217ba2f5c6590bd5176632c85d88ba719642e946158cb218522e4c65d0b91190632e87fe85ef197417b463f8cba1922316c65d0c59183632e860c8bf319742fc45c58cb61712319c65b0c651576330855c8c47197c2ae44738c8611ca2e6c64108e5172631f8472862b188c18a408b8b9a022a2e2c5c5011516ce2e4808a800f16cc00345af8b5e001a2dac5b5000d211e11588e2902b0d7c40a48138aa2204a421c401108d102e2a6840a904f130c455481b855a206a3e3c0670f8d146e1ab851a88470d54211441f86aa107a210c35508410dc61a88370901f0d6447047fd86ba209a166c2ab059901a601a806886f30d641bc437b86b20dea1bbc35906ed039e01b80e681cb00dc072452186be14820e4c0390391072e01c81ca886b0d7421a4391855e0e42165c2ab0595148e1af8522886f0d7421b443386ba10ca16fc2ad05bd0b6e15682da85bb0ab416e47bf843e22523d0c35d101d189601b87be8c3f0d741ac86248b9f144c1d9c467095506460c883b3119516de2a882d9096911c61bf80d707490ece0c883b308e216da2d5c2d910d911c62a980e90d620914146831d0d4a032c0618471112e077c12a84f309d613bc2d5828b0a860e6c46187fd0c3e06ec0da844888e3030c06582450d6211c412b881702fa13ac00387a10b9d11c606180cb048a09542388225036e075a30fc26903ae076406e80a30bb6172e2e5808a8b6f06441d980e90d621b0412282a70b2e0a8435c827107da1a9441f861f1086158c12b85b71181210e1f685390736221447181250f730474221461f8d62030c065883f07da0914360856d0ad2095427984eb0b560e6c461836910aa110408e87b9081a103c35b88e30a9e14cc28585908b5714f41c083150c3e19642d588b48b9f0fa42e746458706150a2d4c0a90a65169e06b82688a13151424e42f78b4e001a0c8c2f7076603d412782a104ee14240c8864485ef03d42d482f68c4b116c3ab45cf87e20c522d4c72b0b52045a238c55307d20fc42b383951086150c238808b045a02940ee44718b9e172430486590c4a16ac18a8471000d210e29685350a1e08b43e1483f87da2202411c40d0b2120261f68568900b0adc17447b9819620223cdc3ed0ad91c9e29f848a8c8b1c9c32245a3800e06342d1865b0bd11c9e103811687671aac1d988ba8c8b08342d4c1f500ee224a24cc0d1036609a2224c00708e616d43048644876719b438b82f7900a03d444741e38aaa13ac2b441e187b216320efc5530ad103d607a86a703c603d437286e90dc61b8417b83e307fa057c3dc84cf0b52165c22784490dee154c44b856909ce13bc27986f108ee0ecc1508223019209543448101007a077436181e103be016c16684988767091437380cb0186032412a868904e21b0c3fe86ed0766034413481b50376001c2da86090c4a191418a84730702150a2d4c6e70e4e1bdc44b82a7054a088c06580c30192095434482710d86075c0ee81b5036e012c00385a7051a16a2393c2450dce0a9c15282230ff21bb4064868904e21b0c2db879b04ad03d607a82f70e4e232a3e5c0c90d211c9e17f88b90a13032434740f585ee078c07a86af0e7a1c9c45c40f5908603d417b43b381f20ec401e82cf03ba14ac17740f581ea) (q (ReplayFast.packedGroup 6 0x29de17b862706e129d60bd848a94e709ec40b4a7184561b52537c4ef091d29b62ba83470aed21c6025887094d708b411288b494d3156c20885850a4a1102424c513109214ba533c9b3110a122a532c3ff0aed298e03b820c94c308642c24a5f90f22976300827c94b7056c036811691630e344584a5985121e2a4e3c27b138d295e29d825694ab13d4529c3ef0ae129460c1817d0b59177e2ef8144949f065c0d486ac949b09140dd82689497152424a49eb808e27aa524c04910e1291e1ad835f09711cc611787308f8b245c3e2492186ae2482503c385140d280e4848a0293770d5c4dd489386a2224a4e5c35513951e8e1aa87a2916b0d5445a498b86aa262a2c3c54d0b0d29163b287c294471ac43e14a178986285a4dbc225136d27f626089fc92fb155c4be4919898e288a480c55b1201239e23a88e68f9b24643e6473388f61cca444c6e9111101fe1a2807e8cdf00ec33742df80760b7a16ec03b05b9290e08b80771483041c3294a3f8ac2150c0b6886b09a6112251ec5711142139c159850882271d9c006811293c708ac0eb4041808e01044f148d587c60e6a1a6c46711a908160dd89e082271d9c00b80150ca5044627e857a801701bc00580310056080410280b3069a044c08849a785a2269c1d34a3b8a0208324c5c4150822262a51cc4c5096d28de26384949333130c4cc4a3589f215d216dc03b05b508fe11f805703dd28ce15182a5046e27fa518c2b3093528be1b58141088d28b61b584449457119c4314a299422274a513c6a10d1609ec3464a258aa61612511c05f058e0c0a510c4ef102d287e277881e943b149c2b44a1b89de202250cc1e7015e07aa50bc475034e065415684ba90771acc41d40b1824e02c225ec551098a0b6425e4a158a02200249fc54f127d215e1a58856942709b412d47a78646197c15680370a9e1e9a508c55509da15aa507c2450f5609fc06180cb0bf616b4506c1b5141711ac0b84a0986d211024b3c46912cd1f8613882390fc1281e20782e2940b040409480fc940708442238443015604942d94a01830216b24ffc15b13fd037e06f80f693ff053404e49fd88ea20e44c185b693f7028c0528534939327242b549f981b20b442d6816d095927de05280a1088925ae4b583a293eb06ec25749f385a20e8a4f8c24504ad27be31a842093db035c08e80f093d704f40784797836e1e5a4f4c13101c9278606b82d113c1161e16c858693cf0df41cd49e587da110a4f1c9890b8d27861348541074d277e276817f0f49277606b82d11139276e277852e93b3030406382f693af13cc3e149d587ce155c2b649d38ada15ac19b89d187ce214a4e7c299050e0a140a087c2939b08a40a082989397105c20787c2939314dc24449c784ae031412449c58b8e02fc17b47278e4e095a4e1c9b3091127060c2848e937f06140eb49bd89d626f2398c2270e621f0c4dec5550ad526ee28b850f0f8526e61b48802936f145429949b585a20bba42fc51310bd26ce29b856893630da422249af85a212ba4d0c9a1092926ae2ac89aa935b0dfc1d148f589d223d24d5c55b0f85248e49185c6935303441d849a78a7a12a24d2c47b0a95268e2ad858491270dbc44948dd87ca0fac46e49a180620b324cfc53913092676485827e93370d0424f499988ea12ea4cbc2690b5e04844cac5db01b9264e17b89918c260b4a4c6c21d1319263e08381f50d5926360bb81fe93170b4c30a88528f6312ac25481b90f620b4a4c4c24b049a0bda4c3c1bb03b5261620a858491cb0e8c4728584930708840e44981856e25fe244853d073525f61f4856c92f706bc321497986de04f43f8497789ae150a3e2c5350a5e0dbc1b387c492eb117c17e845c92e7020408b411b8236048c2214971835612724b7c51b0a6525b6234848892d714f42564939911624e24b4c35706a6119423a84a90eb9259e429846b0b5925961f6889692c716b42fd827c89b711a428784da92c301dc08b495f87020e6a4aec13b0531256e09b80d501e1256620684e30b21255e0b685428c4318841f94955809a0bba4a9c3f112a313cc2b4494f815214d24a6c35106aa11024a5c269129303b40ec494786a20d5c296492588d624924a2c4750982125a4a1c6e70f8525063ac87c2927f0e2c2a5493d836a075a49dc88b03ba24e62f4818e926f11e424e493580ee00ca499c17b03b923e647688f909e21902498c64f0a3524be27884e910f203042da492d8ec6005c00680150d591b8e3a786e29257088c15349298dbe141427e889a924f0a3414585c6924b05fc24549238bf20a02466c535119a0dbc2e3401f83ae007c0ed492185ee16b42e3851110a5247e1f28442923b11bc256491b8826110a48cc5950b321e123e6c7cd0e49245e1a883570a65245632a851a9227183c15f4911827e2422487c2af0562152a486c225042a08640eb84870a5d242e00385fe92130d441aa8444920f1d942ca8714920b0d9c1f5844091c3154426088e0920714042bc48fb827a23ea480c38107ca10441eb48ff8bbe052247ec35706aa161247dc047045a0dbc05648cd8a6a14bc1b388cc91f323b424782bb0c8123c636788f091ef06ac24f48f589e2214a478c00d002e005432448ef8a261612476c4e908d2122a475c50f09d214ba473c2c311cd23a627c85788dc7003437148958e2e) (ReplayFast.packedGroup 6 0x1fc3ce46b38f1a09ec390469587da1e6233ac3f909fa044a31dc4ef091518963f686e08c3f140c0d682c9093d0f0e35f827b0d550d7e43d879086bb01fc1ee8015001a0ca4487435b843e148a1a7c02f10ae0b32197c2c705550bfe2cf857a822b1ddc28086ec8133110c197844480ff189404c871700fe1d4c17f8114864308bc4ae42ff86ba0d7c46b407f80fe1d3a048c0a50a6501fe1bf80910ec601fc1a780c90196030c34a86b3020e0bfc12a86e903ea18ec02d8077033e00cc159839b07c6045c48181590eb61d5c476848d119e11ac2da42ff81221acc08380c30196026438b8763069e0d741af82ff0ece163c2c885930a9a0a1414387570ebe0d644f885c706420bda1acc141045e0a62190c07f06b60d640b4816b08de060431d84ad0eb60b4448c873c85ff0264144871685531ef4297417584d6096a04cc07f01321c0413587e30dd1026e300827e8133283c04d832102ea026403f4175951207fa073c5b50c310266548831c81231d3c0488767156a0aa4048876702ea1c5c03f80990a9e0bfc34a82710d66055c08380e701f50bfe0648624855302443b381750e2e0aa455a88a30a9e165c1e242a981221d9c1548abb0ebd0aa6154875b09de05d438b807f04e2287c427817b0e7a0f043ab83ed0ae20954130870085530aa43ab83ed01221d9c03f8ab50a8a153c3a983c312c221442638a30855302443b381750e2e165c17f887d01ea1c02048c74f0afa157c154859b0c3e115c04881750e2e01fc33a86e9047206444b9461f8afa157c154859b02ea1c5c51e874f012215f42af82a90b3610e40ba871700fe187c07a897390ba1c02048c57d0abe0aa42cd81750e2e01fc33a80910e021ba4359823902be2a6a18bc239032102463ad81750e2e01fc13584ef0afa157c154859b0aa615a41f186b302be098403f8091062e06740d1897285ff05d438b807f034a20ba154c1750e2e01fc17f87010e9e0aa43ab89c510ba1d6a4e2c55314350aa617f870102ea1c5c359807f04d6057c4e282a8947b057c359487d86b20d740b1845e85ff1d3c17f81750e2e01fc43e86e885ff05d438b807f04e20bfa4e2c2390dd1258603f81a10dd1253e00385ed031505d64b081750eb613bc1a7856b0a6e15542ab84890ae20ccc14282870e621f0c4a7829892c309ec312c6250e011b3e0ce825e82eb05d413d8a8b0e0101fe03f86ce82eb2a2c380811502ea1ba4113822f044609141a789f1004a0a1c55a85c70b6615342a7875312c209a40b58ab305ed25863af802500fe1b3c04d8267016e035c4fc82f70d2a1cf40b4818100ce072c3e9875a8d9313cc5294175848a0a442af834f06ba0d7c14c8285050e2ad42c7854f0b421d4c21c89f102f600940ba8ac3015214d427984ef0e9e1d6c061837f147a0fa451f431f89e615c20bac025048a0d3c09d80eb138a05ac134412d82fa1e9203fc31f02ea1c04374807f020e291c2af81cd06ba0d7c54687170d9209cc115827b05321d9c099812d0b1e07d407d85a10c76113c4b04a8d8dd205d43808107148e2a340fa863a951b055c148807f00ee045c07a874e8d9301fc0e68675013602640488717048629cc27384ef0eb61ba455786c8825b0d741af88d70259291e3128701141f2b1434a431f862e0c7c190883a82eb041c12f809b064205d454c81fe8c4b0c7c19083170dd220ec0838ab080ff283c380807f0e2e189450986948c4b2a843b180e90c4a026c0e6817700fe1c5c1af835d151a1d9c145828d151e1d5c1a781bb04ce1d7c4f58a470b661d4c30a8415074a0ea416a838706d2013417880270f2d2a8650787010ec603a4312809b039a05dc03f871706be0d745468767151e1d5c55080d70ea6291c3af8ac90eb62a2e42c86e8948f0d6c1ae835f10dd283e3b18a0f0dd2240c1f1807f0e2e2a2c2cc875706be0d745468767148e1d7c0dd8513051a0a2c25585370a7a11b447784111126200c2998a6b066a0e6c3a74a478ec6283c374890307c6140403f8717151616643ab835f06ba2a343b381cd06b6026c523873d06d2110420a875311a207d40e44a478136251426081990392291a564c1bb0b9d2a2e3b18a8b141f1d3c03f875b030a283a545ca8b0ae92a3e03f87170ec60c7c190835906ba0c5c547883a958f055c1504ac581921d3a561c34f0bbd01fe03f811495830a440e68abf84f2096a03fc07f0e0208ac55a854d0ebe06ec55ec86d03ad01fe03f811585121d9a03fc763157a1d6c04881cd01360a44121822b156a15142a6875f0376075c0bd86e90a0215e4106849d022a01fa55ec22b030a20d43af82890ece2aee2a68ab4957314e44774ab794a2214a0bbc17703912ad61ae835f0b212ace061874e95632a6412f4aaf835a066431d46c9841a01dc3644aad82ea097a555c0510b7a16ca554c24904ad2a9e0a087ae954b05ec42d4a63833e298a551c19d10b52a861a7826913d60a2c14689270082262454fc02503b12a761cf84ac953706443a74a99832e06a431d4a97830a076254ac0b704d12a4e12680d304d121be2a8886e95230c7c190831702ae20ea547c59902be0ffc22f4a8d8b2a163a545c5010dd12a260fa86e8950f0da42964a858eda032434e49e38376278a541c187057a29ba540c0f50e3129fe13d896494fb030c17b4a7b911616e253cc59f0ae9)))) (q (q (ReplayFast.packedGroup 6 0x16ae26285aa926f066449b433d86760cf42bd400b811e002a558c9091561177e1a885de948707d4521414b8012052a2d5c3bf0b5522b626188ac94670fe448149618a9e28ca10ec54d12c105de10e817696d711d42c34b6990ea14d2474c8e916621bc25b3c6bb16cb240c3534b638a5e14cc198837096bb0acc5ae4b6184660272463c4c3118d2d7e068889c90970ff44254b5d87c621425adc64709ed2ce61f88b3896b3140c27d889a96af03bc1784b5589c2141a5a9c4ff11112d2635e8b490de52d460fa811700ee2d3e0838660969b01340ed4b4b821224b25a4c1f504be06a45a3c1070cb92d1600683fd022d2d0e1b083008327064c3564b4185760e6a59fc37f13e52cf604f85ca96172c2c59dc19d0326068c3214b0b96161b0a017c02f059913b62768568967313d42b44b3188022cc259bc04b03b92cd612f81ab0d112cce2828894966313fc2bc462b8b8218aa597c367124127de4fb80f0965b00f40f44b2b87d60d9c2234b2988ee125a58fc401163714142bc4aa183ea2acc083868e953703243f7498381921ad23f4c0c90dd50bfe1998982816302c43c282ff0ee62a6c37b870f0fd21b0254dc7250f220fb43b2835f0f36228414385710aaa155c19a8641139e0a1414b8b270b8d1fa63f4825f03522902469c8d311392a2e025879685ff02c417f86c094f3019c502c2c500650bfe37b81f702120bfc08948d38c260b52058c0b11535083e23b88d2816302c458f406380c6281404e40b1841e29e414487d10e46154c3558809016213bc38f4a3f809e0bc2107c28914f21b840fa86ab020e2a2c33b8aa1033e016c3558077006607dc58d8713147e016c0cf820e964f02ac22347d18fa22c22592c26f0fc52c8e36f8b2184de096a58fc2890e312c7608486e29637042416288949633067c0f44b1783e2027253cca79153525ae168896a962b105450448e9911223a43784b13858e127a573c51315cd2c461bf838301b92b3e02e80329567240c1fc840114ff07dc00649a9837612bc3db82cf135129e614487190d8e1c5453f80e9051a0a2c53c871f15662b3c2068411082a160c2c0871b16222c0c38983b30e42154416c83af1626286c3914b138b3e1c5a1d9c1bb07652c4612281850186032c459839b0a860aec4b34a7985121aac38c810714f202c455a86f895df061c5774b0f803e0142586c25f12f7066c4bd4ae980ba2ba2583c1bb145529fe53f8af385121aaa553c139154d29fe53f8a9b85121c7253fcaf3160e1b1c3688a9b0db629fc36286c304c2041c585c1f50352192254dcb070d862a6c20083f903ee23c2583caf305122c1c584c25b0df12c1e145828d0e321c540748b07077e1c6c20a8ab3159f110c5678440960f1c6438a8713151a1c7c58380b18e46154c07a89651012189427381f50cda041c33b81ad00ee083408b81f101612c1e38a87190e262a3438f8a79953610041fc8a78960b039c16a4b03856e1fdc1cd817f030e0e0c580c5af0baa033257fc3e313012bf6196839a95f7041c00c4af9857621444c1c337091d05ce25d84b502e6260a2efc0a90bbd2bde2a58af584be11940bd848c95e709cc1448af295bb029c56e4af3820e2bcc33b81f50dc12bce3708af18352097a544c8590dd5083e03b8a888393083c0e44aef857a123245bc077022e22dc0194aed8de20adc3724aeb8a8615fc2554ab5956a097a574c2c7126b06b449a4ae7895614dc4774ae5806a03f242bc57714da215c2ba4ae382420e92570c9f703b50f861f0839095bf0dfc171885095bb02ac2224adb8822247a56cc387016e0e9a56bc16b09592b5611d809c95a70afc1cd4ad18326068c00c414b80b62b4407b814b01392ae655c83a495a301840aa80f6943f052c50f4acf8152186a566c29508852b2e4c284a30a8529e653c8894948f0fe45234ac98142177a562c40102252b0e35e8abb85a21aba507c035141d24de2808936956b066c0d7867695670f8c1f68a9b0e452ac6221809907ca1902557c415135922fe1a988be95430f8c54dc59f0aed2a6603b86648fdb1fb436f4a918d8a09ec36d4a8f880201e408b4a8d830a237615b848d0fee11a423588dc9517167c3ea4a7989f229e22e8c88b0ba1235646a85789513045c01984010595294e176880b009d01ce20080729463003400b8a30948f10040064a3f8266215251ec5930fa928ce21785908fcf0b3403e8341022d05860d6849c82a305840a8809c8b0f06843f3432f89860efc16c80671072161c18281c501c20cba518c0150d1d287e0aa809c93ff003400a80170cb1018e03189fe941f018c04e49ff82aa04024f4c22b110d27162bb8a6d0aea1b0433ac6750ded1fbe3f7868c85ff141420082fe92e703a4542466f897e19bc25b49618a3a11ec25f49198e3209ec3b8488d81a22232469c4f90939228e1fc857690ff0e342a5487d8b2e1fe243dc2d705d101ce039811690c3003400a80170cbd215e27c83f9111120c600a8017001a19723ecc03d06011eb601b803b07691e763c283ff0d811e6646986c28ecf27a41d74763888e0f34211475f89ce125a3adc22b053101fe03f87d8816301fc058475780fe28ca3a9c07f13fd003603f800c802b01fc00a472d80fe1cb23a7c07f10c1005e03f80168e7b01fc43f471780fe20c2380c07f0f59027603f809c8dd3) (q (ReplayFast.packedGroup 6 0x19ac13d868096672ccc3704b7f8a2a06e42574b6180962d1611681da966713f45994b4381ae0dfc1d38269036a06ec16a89d90c252cf62bf85429677073c1344b29845a08943e144ed8aaa13b2582c11d159128e62a68a3894af13bc28345278a4e20d2283ca570ad50c9e18d83270a0d2b961bf8ad10836214c3d2861501b20b541d34ad186fe20341d180d916092b061d283a301b622fa446c51303762864573888d095d286628981bb0f6d28062c282111355274e2a689d293bf00dc57249d3899a12ea4acc54d02e5250e14a861a817302e42a1491789f62ca2488c4ef0ed9079e50c8b6103cd22ee429855713a521160c48a008fb3032435446cf87d60f941cc8b888ceb0ff41fb83288c5f040c04e459f801e00240088642884326cc24542c58d9e1bda0bcc8bb10a504d6064870c809329b433a857480370124144801b0f2204d4360810909c218bc0894135826a0a440248179043f10e42cf417980920a2400d87910f3a15e209ac2890092006c4e2879080a70d4c1aa89ac809303244a186a900a61f64422810900920e74081843312861c1c162829505260a1406b80c708e2103c1ce80bd02121bfc1bf8b2b026a153438587c50696171c4e584d5122104d609a85910a9615e4271821f02f210840ff4845957e1f62411c36f088d1dd629984450503142c411413587c6100422189591135012602486a900a6012414382850dfe19ac00d81030dbe0a040f885fd167a0272024c0530fb2006c024813505260a5448b8285050e277c35c4751908a15e209ac01b00a61f640248295026a153c3a88775050a0a1c4efc92306970dbc40e816790ee111a09ac01b0fb201243ec8053052a006c1488285050e04d4560810713be04240b384e3121e2c7c55687be82cf040c08480e90b22103422183e30af21384487834b1246027c0b3811693bf1b54568825e80931fec02445218f2e075a210c4dd0a0a226a029c9df00a61f62190ca6d0aea137448740538a42164c19082c506fe0a2414280d7026a11c42e387af0c7a108409f8b2b0eb603c44e580c71222014c26a84d9150d108606b837f0842031c1ea89108f532c7c48745218f52153406b8575101a10342c784dd0a412b0e2718521843e1482487c329121d1f6600d870d003603a435f810704be064c3ec4abf8b262992487c015121d281635f83fd0f05277e4a1801b0e1a1c143fd8707027e1d6c36282990446257636f81f50d52041c3308a6303ee1414084889a92870a4407487ed957e06760e6825f033a2c2c08386a680931dec2c98a6d0aea15dc27080488fb30a4413c8261949e0982024c3f510c1006e14480490036032438746e986aa07e2162c121024a203209dc97d0f49012600d855f0522012414a827b058a1c1c1f689e5088e10341b0813b01d2153c2a68705078a0b7c38580d710a2277407882b30fb21bf2162c01b009209ec354855f0fda07d408386610cd604240fb81f1001a1ba4162404980360a1414380c90dfe0122488c9d9109726243c2cb970a85197e3a887c2858b0ff45c741f986a6068e4d6875080930c7c4be89bd0e6225743e1401b8036012409ac9110ea90126144876506a60d544d687510a9e0c44187830b0112021c04284290b22250c35886730212041c081821f09c6027437481f500e22d14304401b80360fb409a82950512012434186f70d8207d40fb81f10212041c08186530226027403b81a910aa068c3a540498092006c1f68439026a0a5407481f90a9e153435b83c505be0dfc06b885105660e9c0788447158600f45a141f9826a006c21c82950abe0a444f2840d0275068e02c8a048093012414880e904b62dfc12f413b8b421632024c103020e0a440748285050e068c09d80488347041c14880e903f20126321825b04be068c13c401b8512006c34187850dee1b040fb81f10212044c374884a803704d414a829305120a141438b3b0d4e1ae40f8865f0d6e0dfc06b801b001e02d4085809d013e172c31c880d08422e145c8802101e1006e09a8b3b05261a9c35c81f703e2197c35b80d706fe07d41438285052a0a2432d8009003606a44ef880d01822e44078809f007a012404e80330d5e0434162883a8cbf153c21485910a1614bc27788590d75115e37480090076197c21487f908ae0ec25c8c5cb0b66171c31c85ad131210845cb85570a852cee08380e90522096c12f8b3b04f104ee0088169013a027c4ec85c6826b2e44142897d027604d45ca498d89c626325cbc16f04d12dc62ab83e916e12e564de831f0f852e4e585825e97230a1c14c897d0e620c7e1f8831e971f03245c6c6a916a32d4436f4b8b91fa154c3b04b8992ce12325c3c55311f92cd61cc8543090215a24efc00900de01ec04e810d10750d165c28967091a277c244402f868a00ba4d0c9a1092d0b26164883a944f0a4459a8a2695331bac0fa8117020e2a625c2c3e912bd2e0e12a884c9703003c004868e96ff067413c4b7d8de62d1e0fa8b4696f713f45aa42058d6e081435e4a7588ca29d2527ca4f0de92de61c283a4806300c41554a7b809e060453d4a8b808a2a2a0c9c1a303252dde05081dc96eb13d42444ac181d22b021f0c89d01e2013402388be817b02f41f0490f801a005c4874b738bbe14d25b8c38107ad2dae2618b6a96df177c299400b8636002a5b6c0cb14f9) (ReplayFast.packedGroup 6 0x249a25ec67307da233c3678681099e19f40848b31065103ae0088b810012003c33280eb019219aa075c0110012003c00c8b810cca006c33680eb0ce612f434083ed13ca0304063825f04b605ec13586671752049432e43218cf20044004800f0ca6153c2ca87a70642162225ec0110012003c00c8b810cca006c33682fb079203ac1e286790ce6148434f83e307d60f942bc8b950d06205425e844506de0a3448244bd807210ec29685351006143c535867f097a199a34fc0110012003c00c8b810cca006c33680eb078a19e42218447081a1acc341836f0d3d1ace2a785950b191a7e060801b0cda19cc20c80c704be096c0bd826b0cce19763cb894a8a43006c33684e70af220041f186830886111c060841906de14ac00d866d0ce6031c12f825b02f609ac2908666827f013441940eb80222e0407582690ce60044004800f00322e0409e8137042a04fc33686650cba19ac06080c704b61e5c13586668cbb19cc45343c585f60e741e24377827a27da1a5c81f0052122217dc01105f62e041bb8679069619ac0088009001e0324332434b8012003c008801905f62e041a5803b006e0ec42068443027e19b409b813d0ce61e842a783b50cca0df4060825b04be0e6c135817b004e03bc333879703b10dde04a8093011a0ddc3e74547807600e410e802b04b6097c135817b0cce06ec13481d70f6e14ec50e437780220bec5c080d7069600240078019011a00ec01a801b08e2214432d866d082a105c159865306ee151c340880108020fe419484f9101e19f418082b70ce1151e064801b0182031c339840704d208544bc882a880f092c4b1880686ef006c33680110012003c23884150ca62e54340841712f2006c33680c90cd60304063867304b6097c135817b0cce1e5c42381d686970044004800f00320bec5c0834b0cf20f8c332801b07da11c43368681082a15dc2ca8652869700ec01b83b107c60044004800f0032199400d83ed0cda1a041a587ad0a9e1e821a5c093007600dc2a38b950e790bee01a803701f2004400780090cca006401d8035006e04cc17d8443088e10341b083b10cf22144159830110aa19c217dc2fb0cd6004400780090cca00641f183eb07da0f9432d868102ae19dc1cc834b120619a21a5c011001e002433280cb018619cc33e8b890196030c0088009001e09540c08287050a0d6439742fb8022003c0048035006e0bec13680ff02ae196a17dc035006e03e40088009001e006433281330cd20bec42c867c85f7004412789df04de199c00780090cee19cc17d868106961d6c142828712450bee12789df04de199c01d8035006e0fb45d68443088e19c4206836106020ec415988510cf1081e2cc8a6480af015c58c406984e20a92030cba3053100ae37986bd00561e04030815903ea041c32e8077022e0ff41fb8a7e80c32ef434f402b80561c8435e86f3177a1a7c1038787168e2acc57487470f1900ae5a4870b162e0a445e382070f0e2d24385802b048a095c379817b0a021f54034829b00c101a61068bb50d790186103878700562d2438580610db209143798a150f1e140412b817d02f600945de869f0cfe0bec150874f047a101c07d80f706ee1de41df84cb00d200b424f4377962e0f8c1bb4407962e0f8c071877906ef2c5420a8ad10edd0bee0ab86bc840f2d2438580610db200ac3d54061962e01845e5878c80c31bcc2af8bbd0d3e2c5c21c86b30eba101c58b8347087219fc0fa8bb703e2040c0e58a1f013a08ec030879f16fa07a41bb82fb040d1d76359867f0d7a2edc0f8810315aa08323a3c74700562c5c1f1875d10aa15b40a081390aae155414289d70ae11ace5a4870b005605ec0d08a570f0d00ae5de869f162e2d243858bcd0d661af4379815703ea040c1ee81070cba00ac1a38830805719fc3a78bb5162e10e4106840303e200ac19d80b301392f3658b8bcb8de61af41fc8401106307dc4184bc98aae214a5e3c78d01ea1dba5e2c36f045a14d25decb49177a1c2a5e1c15704e2019c1df8100977f16cc5df87c2962f1dbc5a4870b162e032434f4b178d7a19fc379888f02062c5a5e0c06704e207ba5dfc84511d924164828a01937628042974bbd81921dba5ddc27105452ee60f88752976f1bcc5dac07716f92ece2e08656976321b421049318aae0f9c2b445e1805602ca0a4c471176209a41258931010608940a4801f131217825d8c215036a24c647f822d015214d429989d909d6160c498458b8a9e162a4f3c2b313ce152a5d7c5990af52eae1b584409747075c0ee811d042a2b224e3c845138d2ad65d186f917562ad438f4bab8e461c641f68bab17461c542b485390aaa155c1cd85710576297a5d5cbab0dc12ad60838ab4975b0fb40748b0297572e8c37c872309de216438f4ba9827a011c22380ab03b92e5e59c82b7068925ae0dd82d112d6218c44884af082e14fc237846d04d2086406c8b96934b15344d2413b818604ea5d3c3950a852e865d0862497472e8c5d2c68d01921c625d1c7230dc219b45d181f1143d2e8e5408ba183ea045c03b81070ced2e7e03384c503d50f3e1e7854290430e2c1d78821085e02c2589c4c716252e76112822d0b952e6e0dd84ac97330e3407083b4972f21c43e185c706c60bdc02282ee8047008c05b85ac972b16542bb4b9184d2048406e4b8f8cda))) (q (ReplayFast.packedGroup 6 0x12840e540b1897e00aa04ac4b70055024e25d802a811b12d40154081896600aa01dc47b005500e623a802a806f128416f403589421322008c4a105b9003e25084ca801302c40bc803b0cea07fc0088009001e020433580bd016205e404682890ca6091412b817b0522025401c8035006e04cc0ac8299170209d4111845703ca035c59d8666811b0a445c78abf027d00ee05e813f010219ac058803b0022002401b800f011a19e42148665076203241de8662811b00ec01c821d005605e405e8291010202c40468abf171d023604a8093011a081c3e780810cd602f405884390ce603244648671167e0b4408f8285160a177c1774207810219ac1228257004a02f40588673002200240078299050a0a1c33280c9119219c4168889d04ce27e411785b282f30044004800f0cb502f60088009001e196c0468095012602f43e740eb854e0a9411c8276817b020433580c90cd202c4336815f0cc603ac05e844f097905261b68532817b02c446486710cda198c05e867902be00d401b80f704e2199c0a4867d00121f9c040866b0126023401d8039054e1f5434080f5022e042403e811104160824194845f093e10dc10e84ca8293052433680810cd602c45c18185056e29bc27388510d020f8c5d741498cda02043358245016200d40088009006e003c12b817b0cb6057c33280c90186198c46480f704e2199c3d58a510cfa190c008800f0012199433983c50d0225f44de831f10a503ae01a80370fe90206046809501261f3c058803b006e020433c80eb0036198c1de83b1085204fe144868281d702c404086790cda0044004800f0cb60524103825f0d02154c075840d0b0a142c09f88ef005504fe0bd803b0072154446884bf0cfa119431d40eb8cda002400780110cb602c4040867901d62e040a4825b04d6199c10386810aa6097c0bd80c7018200ec339803707620eec338813f172e19fc33e817910b21efa0bcc03b007200dc43741498cf20044004800f10fa194a07fc36d0a5903ae01a8037077a058c13680fe817b00d401b83bd0fad0206008800f0012020433b839d051202f40088009001e194c04086770036198c32d8035006e02c40ac80f704de199c0758671007600e40a4867d056e2c1c33f8af513a50526008800f001219dc00d86630cb600d401b80b102b203dc137866701d619c40a484a113c60b44265817b1736119439a41498022003c00486530cfe153423a854a82230cfc1bc40eb80362322040c37f073a093c05880110012003c32d815f07562e0406b8471074e103420382070d0203ac329859708ba117c1e382fd05c2044404040eb8162002400780110cb6093c1d58b81080e11c4206815f073a023407582e1078e116c1bc833f022d03ae0588009001e004432d824f07562e0406b8407040e1a042a9895308e2106c1bf83a701020524075411188e20f34206867106fe0044004800f07e203ac329859708ba117c1b082f9115e0044004800f09ce13bc32188f70cf903ae06b8095007600e4339857d0aa603ac088867f05aa12e43098523099e19020a4c471079a1034004800f0022196c0af867106fe035c1d38291087219cc4ba85990b2e1a0434183f10aa61074075828b022219fc262866702920f82088c7b704c612942a140eb8ce6143c2898178810302c42038011049e0024007865b07562e04238840d02be19c41488673022e02044ba85990b2e1a043418553112e077c20d895309d6297a040c011049e0024007865b07562e0442882b3018e030433880b10522023401d803506060c141b9845501021f7c3338109065204440758680880f00441278009001e196c1d58b81016200ec01a83e30cea0ff442882b3080e13943388303089a0c12272c03b00720b844ee82b70cfe19f423d84b909ba2682203c0b1049e0a440088009001e196c1d58b8107c621441ff868106fe035c1d38471087219cc20389dd056e0b9433f867d01e2130c08f81490ccd101e058824f00220024007865b07562e041f1867507fe1a0406b8671080e19f442e84c10cce00ac50c85470ca5101e058824f05220044004800f0cb60eac5c083e301820ffc34080c701d613bc3338aa5084103ae2038b428163003c008800901d6196c05883ab09ca1a043218665052203d40ab84bd822e042403e84bc85f70fb40f140b18022002400780190cca139434083ed01d619cc33b80b1050a0a1c29082fb0f3625f42b88555066a273c3e18297164d0bee008800f0012199427286810cee03ac00c8287050a0fb407482fb171e09ec2cf8295164a216422384430cce19f42768b030ce20efc33c840f112514860088009001e006433283ed007600dc428839b114219e41be82950a9e1ffc1dc44e580220024007865b0cd22c7c0fb8109065112f60fb8328878b1f9c280849f093a11d426543ab82ae00d401b866b04da03da190c1d7014607620ffc11702120ca403e866881d703ac0088009001e12f432983c50cf2153c122824d049614ec5c082fb0032199400d80c70cda196c2d681090bf607fc1d583210a4107fe126824b018e16b42fd801b048a14ec004800f0022196c04a854b09ca0ca40ff8b1f0a4309f43cd8680897b024c04680950f9e0044004800f003203ac122866b049a092c5c08673003619b432d80c713b2097c12d85b502f609ac33384bd1752) (q (ReplayFast.packedGroup 6 0x1a4c1e080530cbe10a401586ff0a3e005a015c71503f2182439d85ed0b3a0c440428089010e0c2c187874d00a6197c214801b0d260f04388894106ae0d4c00b89a9095e1b340d987c6802f153c16c832f027e00e41f083af0056113424b849b07160d0c00b46098c961bfc3a68311061e0c2c0448087010a1acc4a0871d0c1117b60fc85ed0ec11c460fc876106ae0d44388469f88ce1a7a390c76108522e1c3b2471d83561b9a304c35706a60d444b482e910ca14b20cdc19b0c111c46277852c8e17153c383cb8b0ec91ae6029874c8d670d4c1a8880483f31c1c38a86b30dfe07e435c86cc8d671d34383871500361a4c1ab83510d661b3459286e68e0f0a44187830b010e02141aa8707120e16644a683e310ea1c02383c311061e0c2c0448087010a0d5c1a8852d09ce15ec1f1894d07fe288a380c94714011bce08e89428ceb192c46e431785220c5a2d0c64b1519166e1df8674887310e42cd43c988720f22202c4390809100e21c840288c310e42d0437b88720dea21ac439086910ce21c84328033118400c445b88b6006222ec45d0031116622c801888c7118c00c416582ca00620a7c14f0031054e0a98018884b109400c43f787ee00621fac3f50031114e229801882c7058c00c43bd877a00621ddc3bb00310f061e0801888a3114400c437586ea0062225c44b003110ae2158018885b10b400c4427884e0062214c42900310ff61fe801887f70fec00c415982b200620aec15d00310ffe1ff8018889f113c00c45938b2600622cbc5970031057e0af80188b33166400c46e9868e266a205c4ff0815151e00b8015001a18220fcc1f900320d541ab8351088221dc29641f983f2151c14487148a8f1ba42a38599049e03ac37345478a8e07c437346ef83ca0b6404941f98e9a1d942c983550ff207e2374c7e10dcd1b660d084c08c970d4c1a8864b05660ba2325c74d06a60d4432588050eb1192e32586cd0a3e072c01c835706a21254273852c8d7b1d84358c3ed1299192e1a8835305d21d34374864b00320d541cc84408c970d5c1a8864b0d620a2438a852d0b321ef2358c7fb0ec9192e5c5876510fa1ae438a463181ae0ea22f6c35506a211041f6874c8a3f1d3428f80190d3e119c3ac894d07c60fb43b089030dcd147e21c86bd0eca1a7c233875908de14dc29f835706a2147c38a86b90a5a1b9c2f6827b147a1d822f6c311061e0c2c12b8025031a17a42f685eb111618c432580c307e615b427b451f86a60d5c25786bd0eca06ec37386cd0472147c35846d584ae00940c646bd8d3e14dc47e46b986ae0d44359c22b0a651a7e1a9835709511a6e4848a0307de274234ac36307de111a339c01b0ee119be2c2828b0f4519ae27784208a0f13bc0c285068cd309ec06189f112fa0c7c4de8ab6825b29440658aa880331dac334871d00361a6c377801907c619bc35c40198d7204b43bf866b09de1dac334871d00361a6c37781f50ce61b543aa85690a6e122c244817b05660adc15d87430d2a02d400c8077159d04b63b586690e3a006c37786730daa29c4335875510b21c1c13d80c3063e26f44be8061019604b2334c6690d711a562778925150613b42b485ad179119a637781f5020e006437780770cc6045c26586688cff167c15146698cd21bba119c23b046602721c7c239071d19ce35c86730e3a1a5434f867f0e0d1a7e55186ee8d2b198c377467f8cd61bbc38e82390cfd19ce3b586950e0e19cc34d866b04f61bbc3aa80c3137a25f418f88530d3e1dfc0d086ef0cd6157c35c81f5020e006402d88b703e2197234fc4ef108a141a34ac67316421a6a341c4c710810c261a0833b06111a0623c82b083db09c40f6467f83221daa33ec0390a9519e6081859e8ceb0b645cc467380361daa040c1ff0a96206404082dd021a080c02b809c8ce30a84081807e8cdf223c336c10303e20272335c6ef0f061ae458f866983ea2bec0848a7e8ccf030c06589668c5f06ec1228269024220d454b821101462aaa004c0090c5d198e0048bb88cbb002450f4031801200c218bc009062d079e00481e680c70024031432f80120cba0a8c00902a101fe004807e8c7700243ab45b780121d4a2d5c0090e21167e004874e8557002415542b180120ac2191c0090645154600487dc864b002419242af80120aba18cc0090631064600481908a9b00243fe454780121c0204ec0090139148625081fe8a3f057c416451d87da15c2272c2d31239132e004833b068e01dc081874f041a07c4005809c899310643dc44c58d1e006c33243b58ece0ed2261c3ed09de22f434a44a189422b0a015c95900551306463802a897f269401544bd947200aa25dcb9f005512e625088e2840b128410244b796d600aa0b9c17300550cbe197802a896b1f0401544b3910600aa10ec21d005512c6456802a894b16ac015447d8cde00aa23dc8db005511d64cc802a88bf285c01544578b6e00aa22ac7eb005511364fe802a886f2394015440b91ce00aa203c94500550f86399802a879b230c01543c791c200aa1e2c40b00550eae413802a86e720f40154329902600aa17cc83900550b7e3f2802a838f071c01541c5838a00aa16cc2d900550b7628f802a84171474015420988fa00aa103c4b1005507fe2a6802a83cb154401541cb898600aa0bcc4c5005504fe260802a817b) (ReplayFast.packedGroup 6 0x64c144836307c60fb438c86b502ae2a620c9c28d082a064c51281d50d2e035c1bb83a9074a0d8c1c283ef137507560c98541082a1d8456f874c81330a2c1468289082a1d5404c41938a82105435084710ee100a620a802908e21d641448541135a203413280d104ce1c8c35f86a1020e20bc0ab82a304da064c0bd80f70446075436d40298eb2096c20a82890a821d640148771144a0ea41cf826d0d2d0e7e55a86aa84cb105451282650aa61d6401482890eaa0dac1f783e7094e0e7c3a3c5430e8e135c16a861503dd129e13484a705aa184c2fc875d061d0ea620a80d706ee0ea43aac41504ca0a2c14688bf0eaa129c3a9476188e20fb435042a384da2b1a014c57d0a8210e458a82890ec21aac01482a30d491d8620a89b10266150414487610e460a9c33c86f48ec30fb40cb47598a821c343ac86fd0aa626141b183ed0e051d76268827d0ad50d8e145828d051210540ef844306d6110426885a506c6035c5bc8350846f08dc0a847598a821c3417087030e9b154c145828d082a0dfc1f68265155e2b2c3a1c9ad06d622fa171c36b06fe0e6c1718ac08a830a2420a828d0516172c2a0874d06d60f8c1b7874316d1026644880988d07069c341436b86d6110a3abc443088202a42d2474f8072125a3a6c4150e9a22fc5608891133e02664dd85a501311d3620a874c8a83172c145828d082a035c1d283a906ee14e41c288bf130a1504026874e8a83105406b83a90b960e9429c898505160a341bb88bf070a0a2458a89bb066e15341dd42658a8209941d247538ea609a23aac4150a7a1d1c1d14753953a2baa3a3c537094626122e5c4151572099c573436b81521102014c415051a1d1c1d285410a720e1c1c28269130a06d42e5875306d61d0c5d582f103ba0ccc014850f0bd91d4e2e5874f86d228244dd833305e11d1e144828b051a105406b82670e8e1d362d289b08e8f10545708743882a2b7239ec229130d132e37b84cb0d81139606b80d5034a03cc30a84e48e77042c04e473389da1cbc27a81ef0e6316b42d9817f04962292397c4ed124a15a429b848915de1c8615d85ec899707dc26586631485132e084811303ea041c265865287c3061c45540ed818e03b40eb817f152616b420981a507c20e041f2890d07350f861f08535165e14ba076c721018e08940e980c1008303b407785f304d2110c09280408e43104c063895b0e3a076c0bf822513b2086a209c047168907460da80c708260c4c18688ed09d2073c0e8852f12b603044904413836a030423c85b5026e147c2218b2b082617b238ec95b03ba076411680c108f11c561228a9711e609a2388c1590782118a385c3f915891c1e351801b0ee51bfe27789c28673290c37b4305860e0ce418246f39232141a01fc22d007e0772373c15d01391b3e1fe86e28cff117419d8018832f065c37542a384d6049e15182a5024e01fa1a7c039080e0d3c24e415382a619fa290c2d9099906a62c685210b1d05960a981650139065e12f819703521b3633281070d691af60af82a68d73153c214858c8d6701940f440b9862a17b423980b88d630f7c21a46178c2e18e21d3c60f03dd010e1688369136a0e9c1d48043070e105c2d681a48d3f142c0464017802e22ea334c0170cd1199e00b86668c5f005c3174693802e2efa030c01700c119ee00b896a8cbf005c572413b802e04ea325c0171739190600b88f48c43005c594461b802e1bca304c017160917ce00b86ce868b005c1a245ed802e1e922e5c0171515171e00b8ac88b8b005c4d545b3802e259a2d8c017154d169600b861a8083005c020454d802e17ca2a3c0171451147e00b88ce8973005c3984479802e1e5a22cc0171055102600b87b087c3005c49743bb802e23321c7c01711fd0d5e00b892686ab005c3104353802e23e21a8c0170f850c5600b8314865f005c2d24311802e16c2187c0170c810c2e00b887885e7005c3d7425d802e172a10dc0170b8d022e00b808a83f3005c2e241ef802e214a0d2c0170b65068e00b867a8337005c4234129802e21aa079c01710d102261b482e905e2012c39b40878b3215ea042c36906e5018e144889480a71a2400d86e0805709ac2ca880105460a9411b854d0972163a00bc74d00561d341aa8353034607e439080170c121cea00bc05306220c3c1858089010e02141ab83530e2225044fa81290e2a0a243b280530a3e1bfc3a6801b0d261b34137806701e60eec00b81f9034a131c3e381ef043602f40318479127e126c16182f308121162094c19b02521b320cdc05306ae0d4c4fa4129802e014c28f86ff071e1b9a079c3bb01e6014c28f86ff03f22e2c3b2854f075e0e340cd869f0eb103ce1dd81f901e61c2c1d740f387760ec4029851f0dfe005c2a4837d071a03cc22e83e300a61d34188830f06160224043808506ae1c444a089a90736251c36682b309ce28da079c12901e60392029c0530e221d62079c0f304b906be1dd83ae80a700e4029873b0c961bfc1a9835105d2251c15986e709ce25c20cdc1af0335014e0fc870706220214044808706160c3c35c865f05b207943a6813f03f21d841ab835107c21ac429683bb0852139c1d78a4b07160b0c2a3402b83f21af200bc1f90bda005c2cb8706802f0c44042808906160c3c04385ed0e222504304873b0e9a07e438a859d0036))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc5b68657037e146a26bc01b13e2032c142817b03f2069410785b914a20acc51f44d38dd60adc26984890a7a2352269c6eb056e0a2437b84f109a61b0c2bc857507c6164c1cd87f7145e21544f483830702061c0bf81391241134e27884e90dd60adc14486f70522014c59086df0196030c269857b0b2619d40c085b50bda147c4af44d3856e030c1f1839b0fee0e04422864089271a9c248c3ff0945121637580070dea16642ca85a10dee1bc404c86ed11d215e41c584e7137200e40f2854a878b24944ce433f84161642114c12f0d61084e29682130a99052e273849309221a7c296411183fe023207fc40d13e501e6375800784521b7c35380c90d12030c0658245000e1bdc14485530dc203d44a98157022e052c12b810900f216b417b8111072a0fb41f485670a8607bc26b84cf0b0a22242068357067e116c1e080ff0dc9044611486df0186032c03c85b50c220bdc06486890d4e001c37b82890dc2055c07a81170aa6254c2b484ef09d617b45c2850916e20afc206841b05c21bb41de835708b6027c088407984521b7c35380c90d12001c37b82890dc2055c07a8103020e042408b81690c86296c03c809d03f622220a5c55312a6030c065825512fa26f444b85ed072a255a003c2290dbe032c0a586c3000e09540be831f137a04ea003c2290dbe052c361857d078a06ec11486df0186032c0a586c30afa0f140da85ad0ca206dc0648485000e1dac1a24485861a0fc44a984f30a3614e457e852c800f16b430286690dc215f41228783000e0a3c092880d09a5001e2d6878305ee175c00384850246036c269cb710dda17b427588090cbd12160d28b11045a150c0ee847309a627ea1e2c87303ae04840cd414b84521b7c35380c90d120914242814b0c4a095a0a5c6a701921a2406180cb04aa25f418f89bd0bda05a40c0816b0de221cc0e58039024203441e281070c86052c13886e1050a0d4404f8008890b073411486df0d4e032434482450aca189412b857109de1212312c55f0c4a055c1388670890b08a436f80cb04aa1214450897d063e26f42b7c3a7057d159635380c90d12030c0658245072a0fc41f683e902b204a42a185550aca1e0c2f682570bb2041c0b4816b1722190c439886300b6034437283c101f1121611486df0186032c064824504aa168c18f856d02d61e0c1d185d9172108a61148752872f284c344422984520a443b086c3049e1dbc0bd802502fe1e041cc839705761214243877f0b5a1e0c2a187590add1e0e2aa855703dd1e063b7802502f61d8436182290ef20e6c1f883450eff030441786888ef314f41c187668edf29bc3b5c3990cd51d9e5ba8344803b007454f4733849a2a52114c7610d86093c370873307320fc43aa86f1051208a4233848915de1584322834484530fa41f883990ece159c4b682288ecf2844114c31506161954142828705e6146c11489da8e671ccc3a9c7530de11cce3b086c30dc21d9c5c2839b0a7a0e0c57787328ecf1d9400d824f176217461cb80270902158c3228543019a092c2e8476589de15c23b0c1751642014a3aec3970a851d6612589628cdf14bc337852c8eab1b7c3a9c6a7020e2c323a8c5d7045a073c10d8b9101b609a2322c24d0c891d362c2828d083d1d1e2cc85768e530cd419882f08cdf02ac2a6465f8b2e1ae22e5c17904111426208855b15b629841b584c90b4913e605f8478826304c421a44a789f22d4a140c369110e0a0422044a38b2615da21bc30f13dd0f6614486c087530f9448d43a390c628ac23785a2870b0f642194377921e10043a842098412071437742ff91021bbc23d81b301a221ca164c2010d0a0b244c186a88593080434282c900361ad2164c6a704021a1416486bf0aa6093c1b1856b03be09f42fe88590d76035c436848b05fe14f4234831108360e921b1c4ef05c71aec42c86a68593026414486ab0b3229b42ba82a98aee0fd441d84fd09f22d52100caf30402284c354420394ba0c2a100c09904021a945798163063a1a9a100c2030d7e080404c82890d56058c2cc82a70446166415442038d6a0dfc10082450132154c2a1858505121a9c20686ab01ea058c0c8822312a614cc297836109a6116c33783c106da1aba100c245040206ec2c187530a7a128c1d14201839a091404c82010d761ca457986b506fe032c06182030d7e1664164836305c60bfc5a0436388d62cf2171c2a30cbd0b262ac897685470adc426857310a1080e2a98b39166a0d12100caf301321ad428582a30d7e1a9c17182030aa60dfc01c829102c60644111859f0516046410082c9027e160c21b42038d7e15f42738a730b3a058c101819085c7026415186bf0d6a1a9c2a9837f05121aac07a81630322088c2cf811905c6080c10042e3851600e416483c1027e1174206843685930e7416d86af016206cc4398b6103ae036452881a4840308f42cf823503ea1cec086820103ee196c164850885470a2435582658b322d941fd83f5146a20ea0eac38701b20e9204cc193005209142a0828b051a0a2420a80990e461dc440686bf04ce055c2e582e306fe099420a89ad0afa0fac1f281d506a22d8421c80690db509962ac8977130907560ea82d5130a184c2ac830e83ab15fc3a34099832603a41448415144a07543a680990e321ad41b5815707c62a620eac415144a) (q (ReplayFast.packedGroup 6 0x4c37080070dea165437b8041050617e436f885f03ca004c37085950dee0d5c04f825b0012042414e81fb06ed023e03686eb077e2362036c6eb00b201b43534069977608dc034406d80da228c098868900da023c3f486de8263004c370806d10862224072c4e10ae9023e00986e1070a0e5a036c0130dc201b437b859500a501b62be806d011e039436181310dbe04bc34486eb111a0a341e386f101da06cc0e8832901a227aa098c0e50d86023c036888d03ca0b6417f857d04510396047857d00da03940fe82d903ca0e3408782df02620eba0fec06d03fa0b640f283b50a921bbc4c6845683fb082416c81e500261b84252859b00ce09c43218031060a0c1c11f837a81cb144c2be806d08720734047855f073a0b840208013051a0a2c07286f103fa12a416986130bf209fa0fec5130a7a1194009866f09ce15e41f1849505660e6c37540e58a26039442f408f80da0e741708013011e073426381790de207ae28984670f26217c14680e585a619bc30a84e909e219044c5855b11dd023e361857d00da023c11480e507620b3c3ed40e581a22862047c06d05b208a404784e306b5023e0f283af0a9201e60bb80b080db004c370859900a5010602980410dbe023c3d586c308fe01e412286eb00261b8412b817b0312060406180c90b6a0bdc35386890c3216ec2eb815704e201a42cc80990dda2e4403681b30dca2bb41b482f114a600f416b803503d5023e03c80410dbe091437580130dc21bc412b80c90d4e05ec42b8b310b320264376810911d2129c44483e308ee083c24b82b3073614f4264808f0dca21541b482f10142035614585a4811f15f426383c7064e1b0a03cc6f700261b8403c86f50b2a035404786c281ab010436f87ab0de2215c353408f8dd6004c37080410dbe0324353868902ae09c43f9406d80821b7c37580130dc203243538bc30d110106375804100b3001c37a40418dd6004c3708241075212cc2ca86f700820fac1f2805900da0a344dd8701087614b2036c13d06de01b4222405980b221d2036c36f0b0614b2020c0d50dd609041d484b300261b842ca86f70d4e041c020813d1045010606080c70081016606a86eb04820ea425986a707f20f8c23f80130dc2165437b80990dda03a4200888903f6002404f808f086a016403683b302ea1b0a036c0c103ca00ec2a5887f06fa0e6c15e804184be05ec585871d05160744020405980261b840fd8009011e16dc2ca86f70a16144c0f2803b0a9621fc1be81fd01ca0e6c12d864315da0a6c02c806d08ae11ec17e80b281ab090425980130dc2165437b86f10d4e2cc4269857907c60fe4444847700261b841d480990dda1bac0fd885d00121b0c04f828b01aa079443f89e712f6083a06aca190a2603543dd821b08de2762269c6a70de2042425344b3848210ce353838587521bac42b857707c60fe4200888901820e143728aed10aa0da45ab438580261b8442b86f10aea137c26e84e705c20e1421984d30d86031c49289eb05ee0d5c25986f689a709ac31d438580261b8442b86f1070a207c55286c28867035c37680d503ca0b6422b80b102f206cc07686c28753004c37085990ace15da1c2c0c7076604ac2858471081a160c2c786f684831a24097c01314261b82095c1bb076622e454982d30c260bdc4c4821902fe09a419084e4812f0f7c097843280572e5404b858b0056163c1c2808f0256090204bc0970b160e142c743278a261eea14bc2f706ad089e27789c88027004c029c0790de9004e0098053094e042435340538dd6168400984e70512006c378881d00a621344278899056e0da4012822b044e25b4178852d0a362ecc0274053864e0cac2d0801309ce1bc440e86eb0522014c14b831308d225b415e83a90a5e0a1c26c8511034a1914398869316461b0a1d4c6f10dd6004c273829712da0af4476829100a608ac3618b210dbe060453e822700261684273881d0ac90a5e00983270656168427386f1103a1bac1488053075208ac11386c316421b7c065829709a61596143821a89a709141878ab107020f540618b6d0a8605bc1c843a98b42004c27386f1103a1bac144852f07521b7c0658287050a086c17985650c32195c269851a8acb085c14385648753004c273852f064e0cac2d0881d0dd60a24148805316421b0c55e81bb042e146c3278657061e0bcc2d883a8864f004c19386251111197e4e58ac08c4b138400945a18512124e24986f680270a2437b80130b2615ec2b3c3ff0d4d004e009857889a7119c43984ad05a612fe06c8390897b08bc0a0836f0ee9004e37580130d4e134c17082890dee0f8c1fc8401018608744448287097e00ec1058567019612f22b3c28700360a1412e85db0acd12f60d98479097a1b0a2b3c1ff018609145c88743081a0cfa25fc013048a1bac1f182870d4e087406184d3050a086c0838b6d02d2000c0df846f02e2190c1c8817b02fa1bc458986c28723091443981210436069417b88451415004e26986eb0522014c36f8b210af21b0c3aa801310da278a10ec1411045004e375829100a62c84361822b157a0a44375805316420a2437b81b30d4e100412f801307f2222410e84bf05b20e4226bcb0f03b5134e37582890dee1b9426986f10aea15e42c983e30d4e2cc41fc88890eaa215409c8a2f06d2030c14a84d68acb) (ReplayFast.packedGroup 6 0x1c0a19ac5bd03490cc63b1844483a71eec29f81bb0f6e048401580e903a605ec0eb864b0bb612a409080990335074e05b87bb08de11940dd87b7024212bc1d9802b01d20cc404c80d90336075c00f81d312710cc60e68335042208b4179861905a60b841b4800f0ebe14b20e9c7bb08da14dc0dd87b7024212bc1d9802b01d20cc406c8335042208b40e982f3066e186432682d306d214b439484f6866f028c0cd820f0c410cd6443853305a60dbc30c85c109ad0cc60c187bb08da11bc29e85370a7e06ec3db84af076600ac07482f70bae0cc45c880a3074204a41f383d686630cc41088750816f0ecc05b871f074e1e240dd802b039a0cd419b809f064205ec41787090f3219b435d43358e3e08440eb817b066a20bc38443358e3e07343cc83350d750cde05b83b3074e1e243dd846d03761edc09084af005603a4179825d0c32181c14785a50132083c169869506a102de1d983a70f121eec236846f0a6e06ec3db8121050a02dc19b82930d76001c0eb801f03e2040c0c7809d0bd2027c0fc43378ad627542b689cd066e0d4205bc02b01d209ec05b44b796da086a1d3c3a70afa0ecc2af81bb0f7611b43db8121005603a40cd8331910e076c2978533014a0cc426b84f70c7e16ea1d3c3b30f7611b429b81bb0f6e048401580e90f1629642a0858505161ddc20689a9077e1db43a2888716c229ac2d28b2a805700ac0dd8a930f761edc257841308de035c1d38225003a03ca1d3cb4d003e264a19ac3a70ed900ae25b802b066a134c350868b016f06ec52680b70f7600744de853708de20942b683f10275134e34581cd04ee1fbc003868502be19e415044b7866a00ac34587bb0a6e1a5c350879b0d0a1fbc13d8485874e001a19ac3b3090a1a72015c1cd005609e41d9869d04b30964003402b837600ac35083b30f7612bc34b853f037609a4090846d08de12dc19a8690896f06ec168801d09671ccc4cb44a9816e2e4219ac53f04d20b8419a83e907e20c3c30982d301b217b4310801e866b0b8429e839b003a1ccc2da8611057e0cd44d944a790b2001a015c4a700561a7428986a31002139c436881e8057142c01585130d4500ae2108595142a00aa253c3b30d3a129c1bd86a2894f06ec25783b30d3a1eec29b846d094e1edc0908421041e0a2c25484e705f912a62bc83dd038228c2253c421065613fc40086a30b0a0a2c4c58b6111690e5e1b48871045a0e5c29a4485890a001a249c4470b4a0284454448595421a1223dc22d0b49118e1f183b4884310842c985990d4610d6144868c884315dc0728420886713f4003442187ea0fec51844158fc6001a204c2bb113e2ce2202c3ed0ec90f362828006876b240c00343b1896e001a1d4c97d0ada15c44508555066a009c2b741a1898e06845e042c18a260da41b78367041e0ea45738585037214dc29c85590b8a12a418782c113210ea6289836906de0d9c20a8419081211b445a898b16fd0e9e33c866303210e5e16b87370c26012c394830e870b00ec0f284dd0162148404a438387ea27fa0d5c1ab000d0df606b89d911a50dee50a800686ef0fdc17f435b9466001a0ccc199000d0ca600d869c864f0684003430986320c8c201420786820c24103830085ff0bfc1fd8a0485ff24b41ff883a85fb224c29642c1882e2b8a15ec2b307c6270a066c851004e03320fbc3e714d224c2051c3ef12a100861b4830f06a2184c16b880b05de028c01080a1057a1fc411441c183ee001a0b0c161000d010e1688a4913c2035c0df81c100850af62778898853b006c345428382661fc2120c5690aae1cba11fc3ed018224c4397423990aa1d0211bc239000d08a61d382c0841f10444d141418272050410d420987ca0e6a0fec39b07060e042f6419387fe240a097c14f0dcd023e2eb8b9080db1404003404f93f6013a029c1930d31010604c8768805300a4382401386da14d2003c6eb00a61a9c00380130dc2166404780c9070a1b7a003c0070dca023c07480530abe1a9c02080130dc204bc36f82830bf618541e4838500da165437686f706d2096c13586c312aa223416b412f8dd60324047c0530d4e001c37280130dc21a240ab808f0b2a166409786f70dbe07f411182a104e21b0c1458485045a0f8c42a811d0b4907f602980130dc21a2404785990b2a1bdc04c86ed000e1b941b4812f0dbe010429a853309ce145c28981e503fa0f342bc81cb07c61b0c42a811d0b4a095459b41fd80261b84029808f000e1b943758599025e1b7c02086f104aa19d2047c00700a61a9c375812f0dbe1b9402088570de22e0c273857b07c609543fb4007800e1baa02cc255017e108424583ef0b65001e02c80070dda07f404c8567011e1b7c00386ed0dd607f404c80130dc216642bd84e711b20f040b1846306c224ac29a41fd8926004c37086f70b2a1bac00386ed011e1b7c1708041100215dc53684e707c604c442b86f10196214412a80c30576122c40f85b308d607ee2078ad082630f74202408f800e1bb400986e104b609b4344806d80261b841d480990dee1654219400785c2010400986e1073a01b41df86eb0d12001c37a808f0dbe1a9c1c282830bf6185416981310de2217403686eb077e1a2404786a7000e1bd436f838505c20e740098041050617ec30a82d302621bc437085950dee1b0c3ed83c68263))) (q (ReplayFast.packedGroup 6 0xfd417f8a3516f502de0be824704ad00de09480350d5609ec05b856b0a76095c061857107e21e0c42285eb14a2032c0c6816b0d4a1aec2ec897d0a3a006c34288731722036c1ce8123006e0f0403384c7060e0d8425c8534825300d4355801b0d0a1aa4094826f0d4a0b8c0dd8001016e119c244834b124a0aec09585570aaa1682095c0b70ad219141f4850d0bd904a605b86a904b21aec442881e824700d43558289016e1abc55d8b3f113a15c42b5897d02460fc42aa8436822b10a41ec40e18002142c14488d70d8102de01a86ab00361a1405b827b0d522c8435284a70d76158c2338aef0c8a17443b340b7806a1aac00d80b706c61aa4061856d09de13cc27580cb0a7614dc2ab825707521e0c2f685d902d6218c5c840b78ac20fa41f880350d56006c34280b70d4a038459086a881c3032c12280c302522e9a05bc3ed003606ec142875b04560a1c2e381da806b02dc3548115006a09ac07040358256054c01a86bf022a154c4048163109104ae0a980350d7e04542a980b70d521a1416481df031e119c40f884f091219141a5812b0726253c125854282a702dc354803503d61afa08ac1150d82054c01a86bf07da02dc354820583d6299c17141eb89de063e12c86ba822b1b040a980350d7e0fb405b86a904d609b435286850002142c0e089790a1a145408a854f12c2164441d840d0656110c5b8813706a104560008685040a04541d94153816e1aa42cb815304d609b435286850002142c2c5818f040a0eca0a9c59702a60a9205bc0b7006a1afc18b88cb032b07c40a840fd8afa10e205bc0b701c30e9c35240b78d4a02dc0dd8a4d0242066c12a81d6816f030c06486a50522091405b825714a2181205bc0010376293410c802b01b60a3a01ac035003a02dc3528595074e1b0205bc03510ba1aa401a847f016e16542cc86c103d60b2435786b701c2149c5b340e1832a069c064865b0d0a03841388067077e03f2293c4c70dd204c20f5c51306d226e429984e7044615e41f1885502660a8413888ca816f007401ac5270b3216543608513016e1aec29385950d8216642e781b305221a942a081eb05c20adc1a68369006a05ec17882371659149e35d85270b621ef440f45b18d4a01a4342817b10b61f62293c6bb08ce06ec000850d15de149c0bf857509ce0f34219848910760aec1e585a18e6617b2293c0010a4e207a1f0c41301e50e964e589ad074a046c45f412b825606ec1f0459f8ee6006c00f4547817e271c2a38a550f05152e33986a085631a4400d873e83e707cc04e406386460c9418c859f04be096c0bd8319064a0c8c15782b104da19dc03186530a96278c0ff459f91e22c2c3d941a183421db2194c8ed091e123427885f308d607f20d0c3290e3d001e0d080068b0f2d64003456f9476001a0c9c193000d054e0a980068acf2c6c00345658cf2001a2adcaf1000d02060408006846708cc003453f8db2001a258c4b1000d015e02b800681d703ac00341e783ce001a29cc917000d14863d480068a2f298c0034511963e001a282cab3000d140e49b80068a0324d400344ff8b0e001a27ec61f000d002e005800689f7263c00344e58df6001a269c72d000d0c7618e80068967167c00341918322001a254c88f000d11b63e9800680df01bc00341f383e6001a11ac235000d114627d800680ef01dc00341f583ea001a03ec07d000d01ee03d800680eb01d400343d78a06001a106c20d000d06b60d68006847708ec003423d847a001a1dbc3ed0c3906c60d88a7504bd0ece0dd82690496276410c86030c26006c29f84ad05a611c42c18125051d0d1615b834487570eac003407180e2001a1bcc125086d0c5e18b80068033006422e833b06f107c60f88006833f067c00343a78a2600021afc32f16b50cd62af84cb06bd0c062778a111442089c4148571106e1c3c01383330aae060409d835485cf143444941d98b4a028405381da831f001c2cb858f085210b42cf86bd022b1a1406b86b681b30e0458885dd06150246003859f054d00ae12283a702fa095a000c02b01d206ec0008287066a12ba000c02b03a600041de888d135210a400fc4cb0e4900763ea80068003074c00083b30376007c0ed822b022a08940ec802b01d21eec3db853f08de03643a8801d05ed007e0e9802b01d206ec04884af003e14cc17384d70c562d8a048c03d0766000401b81d3005608ac00381150122063c391871f0e2614041e085750af20f8c2288719076e0c020c7c02b03a6058c00083b30456045411181bb054e0a842cc859704da1e4438687db149a0e8457341158ef61c6c08a85990ae902460dd89ae8003074c01580e903761eec25787b70a7e048400080910c96176c0c782d10951063e0dd87b70242007c257802b01d2074c048822503f216e400e80508123007c297853309e60b9c1b8862b09ad007e1168090800300ac0e9801f02c606ec07484af0f6e048419a87bb08de14fc1d981d903b6088c116864b044a001c0d285db0bd60f5c5c88001031e06443b443d78376076c11287b7024208b40d287bb08de036400e85ac803f06ec01580e9095e1edc09083350f7611bc29b81d30e3626bc06c83a10b0a007c052c19b03b5007e0cd852f0a66007c27980a514ed0cd6142822b0a66076c05282e7066a135a1d3c24504ae060c2594337832e) (q (ReplayFast.packedGroup 6 0x23ac15b852d01560dc201ac0230d7e1b0404086ab01b61aec2778035126220741f682fb08120c2c143828505e5036e01b84a70d5100d636080810d56006c34280370d52036c13786a5045600d40ff80230d7e13bc297850b01f61644206811503aa1ada07dc0230d7e08ac277852f0a162a0c492803503fe09041f8834501f5036e01b80810d561aa412c86bb01b6105435240db806e1aa401186bf09de036c01a81ff04562494541852f0a1603ee2c88035081a045456886b6810300dc01a81ff0d52008c35f81f101020fb410280370d5209ac13686a50d0a00dc35480230d7e129c1b1823f0d7502062cb81650b1a020415340db910a2132045c17900ce172c2cd8550806f232c01186bf011600dc360828901ea1aac0b18191059212cc35b842b01c60ef422e80b9853603ea045c0230d7e00dc360855312a600d41f681f70f36286c40480c3099213ac0f7808b0d4a188452880cb04a224f405c408b804600dc36082890d5610e411b8bbb119500de465857d006e1aac04586a500461afc0ca8316811715f401b86ab006a07fc01186bf00ae091404582fb018620fc12a80cb021a036c1c085571262150c224816f03ae088c2958283032104362798b2b06ce04cc29a82230321036e2be80370d56008c35f803503fe022c06182fb03de294401186bf006a07fc2be80370d56022c17d80c30afa00dc35580cb00461afc01a81ff011603a4188830b0bca16d406d840d0b220b740a88191044624f206dc3ed08860dac099814303220464259408b82c6165c0c8858d010310b42594057818625f418f89bd025a07ba01bc0230d7e09ec4be89bd063e0c5432a8035050a146c14384b906a216a414c4023806a008c0ff81e50d820b2435b402380461aa401b805701921a140c280cb006a022c35b82010d82020406d82a30e722b4206dc185048a2832058c1fb0bd9020601186a9006e015c064868504021b040618185019602042ca85f30d5608ac10e828708f226fa045c0230d5200dc02b80c90d0a06140e6803501b6020433a808b0d5e15241c5838d05b20efc0bb80b109c620ec0fa856706760c6402e820681b7008c354803700ae03243428185116611fc0e680350e2e022c06d86af056e21342b9839a81b70ef438b855f05b20b7c1d780d1084a21cc0d985750aee0e1417f408b81921a14061818501961eac01a86750be61abc16c83bf05be0ebc068840d10e6110c1b581b70c35008e2af80230aee29b409880da804700dc02b80350102022c17080230d56087c00d822b03fe1a1425e810d0d6e0dfc12f817b11da075c57c81b70cbd04362cd855b03ea018a011c081006e015c2ca86c114261a1414680ed036a074409e88fb045a0dbc4f58adb0046190429a408b810200dc02b847f039a00d435784cd056e0da417882e9009a0b3c342808b14261aaa045c29113d2087c28581ff0222152457b40818b32164c1ec86aa80af1aec02b8037039a00d436082c90d6e0f1c35782890d560994231828b05122404146885500f608b41cb850f110d01ee39b881b0b49015e35d8035007200dc2be81ff00da00745b3837b0b260f8c355821d050e015c357813f13ce115202bc22b13d2226410c84d10116245201bc0350d4a00dc1d886ba806f00dc00d86a50d0a2c84354803505121b040e081ff0196048c35b81530b2612f402b81b302cd015e01b801b0d4a1a1459086a9006a0a2436081c100ae20ec19581ff02a6164c25e80cb02561abc033817902461adc1bf81f500f6196c05a810b046607a40bd88ed0be60a141d2407b833e01ec53c4057806e0a24360803503fe054c2c984bd00361a143528b210d52032c09586af02f2070409186b703ea059c0d98081059e26b4206859105ba04342d5823300ae0272040c1ff0102024a0b3c873050a12fa040c31b038207fc0fa854906ba15e404085aa82a700dc00d86850d4a2c8435480cb02561abc033803502f20a2436081c102461adc0ff8153097a059c41d81e10aed059e143832b067a0f342bd834101860c0c1678891050a1a4a0a9c03503fe0f042c6840d084e26b441d82cf060904ae01a82890d82070409186b703fe006c352868516421aa415b80c310a204ac1f184a2824700d414486c103fe006c352868516421aa414881230d5e030c09585930d7104ae15b801b097a0da433a8a7b05e1048e0bc8067077e0b644108305107500de35580370d4a03860ca831c806f1aac01b88cb0d5100de0ba86a4806b00dc04f80350d56048c00d868501c22c843548245050a0a1c10d8b6d04aa11bc0df8170806f07c401a86ab00361a1401b86bf01c207d404e810d0216070432d883b00b6067c03d856702530d0401940e18d4a000401a86ab024600dc35f828905260a1414382950d8204a42c98153006e1afc01a86ab05121b0409181290b260a541f2812b08861adc20680e082a70b9c0b387c48257103c48f41298aee15d453683dd09c220ea091c12302521a92091c0350d56048c143828506b206942de82f305121b0400d8001037608ac28684d70a3e19ec140854f0d6d04a601a86ab02460a1c1428359034a176401b86bf00361a1459086a9048a030c4f880cb02f621142d686bb08de06fc1da8b91095a149c55d4123806a1aac01b86bf05121b042c98575006e1afc1e682a881b71afc2bb857514da) (ReplayFast.packedGroup 6 0x2db4142814081bb04b406e8106821304b4083807313e22b3406ec03700460a441f1839902960372083c10f006e006c350807300460a441448461003e07d408381a903e21ab432e80770206045c0848097013a0f8c201805508820cec1a083690e920efc1d6407385221034039828908c203660d4801e80e704b40b8810f00e60362004c1f10011036601b812500460a4406c80dd07c608745b68285043503760f881a081b304940a58285096e0e6410e4073848e00dc2be807302d605bc09281bd02da150c06e830d09b2135400180d9103a14b40d2843b06d2183c569416d87020dfc1ca8423043a01d206ec3d50aba097418883eb0439036612380050006052c47685f311660aec10e854307aa0d42039c0730afa091c0028037081a008c00d8291024a21cc14a8293050a2cac0f581ff08de05b4256850d0742036406e85430bb20f5431141eb8b22142c0b6833f05ba07ac0d083f90a4106861da81a083d70014001853306de0e420d0c1a1001312a4004416d88de12aa039c037048e095c0b58873024a05b40be8181000a008c00d8359050a09744ca857d081a0dfc20785430aba133c26c84ab03fe164416e81eb150a002432e810900e627fa0f5c35b07622cc4478412d825a008a0b8c289003d04b609681f5169d04b6087870d006e006c34581f10cba2d440e08a46821f00dc00d812d04f6008c34581f50402198408182fb021e2e1449882b309de1c2428081f100aa0272087c12d006e0fb414a844708860494087412d825a00de01b8a8902e100de0b88703004600dc0fa8505020e199201bc1eb050a0a443b889190d9226f44ea8287006d07ae01181f1038204bc0f58a98840f139c3a741a38a162dba0b8c76d0522068c0b886d10046081c3b886f3066d081e34b810703ea199408481f10cba2a3c27241718402068c34b820703ea008c332807700b6067c081803302e20d0c1654207804607d4083866500ee067c53c82068347068c12042598512094600f8491004509063b881c10046144458e41a38eda068c19b423f9532008a103c10909c9068e0d1827b0a8d068e0d1827b0a7620a20d1c27b142202fc00d8257018a081c2ab81a30ae20d541998226834706040c281a2840f28442b6856b09ea120c1e78354840b10a400f41718466145a00bc3ed114226f43648017004e244a0abc69d01c2055c1b484470882047c36b82910b4a0da41458225136e007c0ff828082af1a741f680230f1207d40ab81c1020e042432c8a8f13fd057e011815f02e1075614881d48403041c01141fb822e008a0f5c3f70d9d078604c877a83ab121401141d387f2008a0e8c07d004506fe1bb802283270424011418f88de2b5a0b0c2c702c106362a5872282f3035c3b44171852215940c8412d880a04b20a9c28d03a6160c0a94167877a116a0a9c75714c214dc3c941318df22a04391412b8db61b5c36884c30d950466363801b0da1044e04c86d2821b15dc1fa8b330ae903ee092811d1361034607280fb070615da024c17d036a2524439401f8256007c02484cb043d02a632881a50a36237a024c0a902321e4200fc0a90f22039401180a90f220074385878b0af6139c1e681130796012436e801f0e1e06143b980cb018623b44928721138102a600f870f00921b7419a810c8093007c38781310f220cd402480a906021e2a054c1310f2211fc05480d100b61dcc00f870f066a091412b8025039a030c01185a302d22902054c1cd02a611fc0988791003e1c3c19a804907820ef43a587730efa0c5c06580c313e21c942d18287137a25f418f828502d60c5425c83510746195414c80a912dd03460e6815308fe04c43c8801f0e1e0cd412280f904ae0344012887302d6168c061877282b30b1c25241538092048a098c0490233008c3ce811881170efc0f2808a809304c43c8802301c2087c024414b8196030c1948181108a16d40a5881d01560a1c0d2414b89d213c428f81fc8263157c21c813100d21c92098c01f0e1e0cd44ea8359050a0a1c4de86c9148904b61f6851d09e613ac4ea830f07520a140a08854809301242bb412b8b3e1a8a091c1590045043602b8772803f129c00f410b8326008a00fc2c50dba1e2c00f874b021a042c3928773056e284c351804d138a0456433859882171c1c16286dd021a007c3a5878b0ee608ac08a81230256139c2bc844f021504ae15b886d091d048e3de8aff0aed04561488899043e1ef2086c773058a1b743c5879109961c9400f874b00360adc351810d022a0f8c011811982b20ce208ac78b0f22007c3a582b70dfd04361f683b70736061c3bc401f821a007a088c15f0045043616286dd0f160a443b9801b0d4608ac011810d0f221674277853503ea04441f1866b138609040bd82b3016a194c03b8ace82230d84277801b0d461c4417d82871262043e1428892821b144408685790aee139c219821f0a6a044c1e0815906c20f7c22d410d87fe1c2c10f80e4821703ec2ad82c50dba0fd40fa81130ca6039412f80bb08a605ec1a440fb87f6159a06dc29104e21f2436240ab843208442974081856623040a5407585e618f201bc35906a100d60f8810f02160274269823300ea0832011c0230d69001e11b8006804700dc011803505121aa435f82e30aa6254c2778a21143615a413e83e90bfa18a4188896d0a1e)))) (q (q (ReplayFast.packedGroup 6 0xa1c42281a5045e01542438641090609cc428415d9642097a097c03700cb006c10181cd09de04bc15882e702ba08ec032427387a2150a0c5c4ef0315097e27781cd02ce04bc37e82278246040c0f88233013a01c41ba879e82cf13bc004818a821b059c086412f856e25fc5c283f1025d059e01b80bb044e0a4c38940f9886623c205dc0f90176046434340f9817600ac07c8167006d080e21086a082cf0b9c038815d03f6006c210818d09de0f8c0b382e104e5059e4c0869081f3094439180bb0d1a00ac164803709de03e41f181ed0203008c0ae815681f3080c2b840bb820202ec12886da817700dc1748101021a09443868167078221b405d403b80760b6403c40bb8456048c0ee803d01f202ec527825e82cf08ac0158123099a1d240b3818702fe07b43a4802b056e0f8c0df82dd099e07f627881fc82cf0adc1a681d7091a06a445981b308ca0e6c049837307c60b6c1b0820502cd0ba60158101021a03a4004818500c308ac0304101806e0ba401581010e56048c17f886d060b0b9c24580710a6e1ed40fd42ff8abe2a44362818b94ae06040c485710ad60fc42aa813a825f0adc247848912da00942358667065e17a40c5410180560ba409182ff07820404436812e84e708ac27785350a5e270c27685690576155c142830f0c4e193c1b8851b13f61cf2097c4ef045619ac1f181fb0a6a01c41b0845b0482055a080c12305d20bfc1e0802b05d204bc091827302020c0e0fa82010cc10bfe01582ff10da0c0c33542ff805613bc09786fd056e0c0c4bf42e98d8e0ba40918037005613bc17f857106070f8c0f6c1fb03e2040c0f642ff89de1be4091820307c607ec03b886d07e20fa42778925150623b42f680b5155a19da101c9c30ad213b415d855704050ba63638123005606142af8a570cd60f8c0b642358222082c152402b80560bfc039823485cf040c0abc1f1013901be03881fb03260804201806f02ad0a8609682a082af07d4184402b8eda1c7c015878905fe1c2407a82ff0e122a140fa819502ad08d611a876d0e3e0444015878905fe1c24131c12d032108d6005869d024607d40ab827b0502098a0abc1fb04020c12096c23d046a0c0a068c24109650156004800b05320a141438b72805700ac38f82ff00e600ac38f828900aa0342073c4df09ba115a015c2ff0e1225cc34e819502ae07d417f870905d206f42cc80990eda0b9c06180cb005604b40da80e685cf1db417f87090192157c34e8195052207d413f85fb0c2a04b40abc31d0dad04b61748599037a026434e876d032a1ddc1d382d702ae1d14096865900ee07ec13782e682af21c40ab432d82a20da442a82b5088204f44e5807a81a70d442f680d313d50c6e0f88103096602740ad82a6863306d42f64307882608b40da893a860b01dc32c430382060272180c15b01390bfe2ad81f504021962174c5750aee29b421981d313fd0b9e0c98263838227fa0f6c07101390716102825c82b3006c01b4151809a219a03cc1a9041201e2037c06f068e0cec2f0820c80ff01dc0fd40678db61d243c484c700720564377877b02a2019c3b8807f0782001c39182890352048c23a82cf16be03e203fc4c700fd054601c86db0e92131c377877b0d421dc41bf80d702a211c444e82cf05aa024c30c81a90be20a2c2c081c304c61e120acc6db02b21d220a8c151031905660e2878882a321cc17440df871a1a0c157408b82b2022a03fc0390dde1dec03387c700e60b9c04c8723035209c40a881ed097601fc06f845e85d3217438641c5838a00e410086830d590b9e01c81c70dde1dec04c81a903d612d2171c07703ea0b7e10086ac816f02dc36342dd8e921e244c0877084cb08140d382648597000436d42278e3e0adc277816f170a25b4244830b0cce180413e8226821b1c8c3e6810c816f02dc5d242c9819200da05bc037016e048c02b82c58e460a0c154c1fb040207d403b8676816f00dc06180cb073e02dc2da861913e205ec0c2871f076a01b401c840707c6127438982b306d2214443d42a3840219da14ac0770065053e137814e848f047c0ec41a184ae032c12385ec8203017408040b38df2032c0d0406580ca0dd403880b28527040c100823303ea19dc02f807703e202740ae83750165053e0e988948047053c011415d82ba008a141c3ff00450a061fe802284f70fdc011414d829a008a038c071004501de03b802282b7056c011415582aa008a137c4010045041608280228207040c011421f8afa087a135c57d0a45007e2c8801e84cb162400f425d8b1a007a121c58f003d0906216801e8417165c00f42098416007a103c42f003d07fe218801e83d70b7400f41bd8b2a007a0d4c1ff003d069e2a7801e80f701ec1c741a1830a18ba0b8c2450da905be1f8840882db2e841e1414b87020822097c0090a0d04b60f2859a8253069c5894037806e1c6208bc00913e1043e1ce82da8213095c2b8817b040d037609780228017006c01b4009849e002c004807d806e006c03984208013002c011824f001201cc1ff40558b26007a005c02304f603740e08b4b020601f40f884fb0cba027408b80550676002c09440dd84f6152a057c0af048501ce0848037025a01cc06e84430272030c220836b00360914065810f050a05040d2860d0bb221145c88adf10a20cb415f410f82d6) (q (ReplayFast.packedGroup 6 0x8940ed403b88fe0052019c35101a606d4209402b808a0bb200ac03b006e01bc01980150056016407680bf030a02bc4f582670641016600a802b00de00cc02c803b0da205d4381809b01560a4414681a3018a157c07c814d030204f409b409b89ce016401d809b0af201620a6c01500de01642af829101f20a340d1802b0312060400a8033051a02ac09b866f06de160c22240f980561c9c24580c504fe02fc235890a80b301bc01d8771006600542a9802b09de20a40fb8337018a0162076c03b066d036e0a6815b02ad01be01d806f0d2e065401d81f5037a026e0e0814080df00ec34b806f007600cc00a86d101fa01a2037c03b0ee200ec19b802b030a00542a98033005613bc47680a303ee2f140cf406384fe17ec028c5d901f216b201dc01500660144144803b01b6018c04d806f01b61b1411b895c80df036c03780510db603240ba870c807700ec39140db802a00ac019806f018e240414680ed018206d4019802b08f216b43208bc480df0054144809b00de036c36387d10869036e037809b01b61a1c0ba868a81b701bc04d80db032a096c18e86c48077087c01d40f9836a092c5c8406f80de026c07c8015005600cc145817f030e24045808733039e0a344758893077614cc241857f0c8903e601588b301f20e6c43b848e81f3005401580330516240447682bb07320c2c14682f3112618845bb84468137026c12982550186005401580331202211407c864108d215643ae896c8137032c0618033002a00ac48088ed00a20a2419482bb0616026c0d0406f80a2005414487230d42070c0288033002a03f4144872300d21b6c0ca802b030a23b40374051802a154c0198a1b005500ce01980370222005402887711222077c0f6c3e3047d06fe0098356837b07ec03b86cc80a306e401b4033802a06f40198123037e005414482c48067014400a81bf086a07341448032837f06fc00a81bd8aa600ac0288b39051213bc41481df07d206f41cc89c083871c34136820104c106fe0dc818b831606760e081be8317044407ac2e303f50146015819d002a0a2402886f903da062c07a855f038605b20f6c01505120144391828303860aa20e2c0c90df1070e00a819d0512014437c81b18246021e064843480a300540288111033a0a2404382630d89021e015805109de00540ef83f107d2154c414811105120c5c0de405183621b6c1418087032601420d8c0e1033a080c09a828301921c3404381931251067600a81b10512067436341b1802a0a2412781b10aa600ac41484ef03be0fa41f881bd84fa00ac00a85fd09b60c420d8c1b103730a0c3a341b182ea1b6a0d1c0150056119c28987930cdd067e187835682df0db41784013845a004a0b3c1fb040201dc262415d824605b20a0c26f028104de10d81a505ee17bc0e18a9281cf115c07386ef044209aa057c049018a0a5a037c01501321dec074802b051219d406580c3116617cc3a4850907360efc15d83190e29016e09b813d087e02ba00ac01500b60574173823d02b601ba0aec01502b306f418d415581921a820a5c6a101921dc20a0c1d30dc504e60a68300809f08041924015809e005402d819d00e504ae0d4838b040e0b641dc404f806e005402780c9033a1be2027c05b005600543468b21009e1be208dc11b082e203207cc0cb0186095c0c088450bda19041f580f8809f1a340e680cb009e1c4c0fa82010cee01dc0cf8a790382064c44a40f9857625fa027c2b70cea030c0a588670302211444586410b72013a059c12b00de0b9a057c2130a69005600a86c700b601cc031c201172501461e680f8802b00540ac8015006600da01dc5770aea074c599403381d209e40648b08802b00dc05787ed015e00cc01d802b00b6005423380630af20f8c059886d043a119c577822b03ae07740dc80510b7616e41a981f90272246a031c4e710da122a00ac02b006602bc55681a900c615e40e9826f03820052059c2b70fee26044f48867102201140bf81fc80c72ab427383cd086600540d8855b06450056006801500c502be01d807300b500ee019805b005600ec556855b054500ee01b86f90196061433a855f0166091406188b30be60e6c15d80af09ce12042a184d50af200ec0a740b1825607b201dc71300761c6c50680b0815f1be406580c3078a1eaa019c03302b202ba019c033028204ac343414180660504095818c828302bc01580370282016a095c15505cd02be1cf805a806700ac02d815d006e02bc09586db0e561a1c1f6830502f625fc0f882e703ea0acc0818a0f00e200cc0b2c2010c9102be1cf8037028207c417381f500e201bc0fd80af0402064c20183090682293c019414184560fb426184ef02de13b44048931043a14bc3c1830f0b7a135c10b835102820494221415d80b604be083839e8123082c120844b0121049e1058126821b069c0e240eb846e036608882a680b702ec02d40d18222082c0d482a70966090412e40bb841607c40b282a701a20362032c20b01d5016e128805b021a00ac09780ba80b700ac05d810d00ca08140d3803700b6006c590870d0012030c08b8285108a0a1c0d2822f003e068c14c405b80ca08140d383bd116200dc27781231642059c0fa866100ee016c0cf8033057a07ea032c03700ca05743bd823b16421c3211dc37f001209144f880c3050a) (ReplayFast.packedGroup 6 0x93a031c12f002f026c00b4041830a053415984e707da227c4044017803a056400b402d80da05ca010ca6d01ca15dc0e9889a802f008400e8017005a01ea019c03300c6010418982d70c2e108a03dc77101921a8409680b280df034c07c402d803a008400b8291005a0fb403780c900f60a4402c869081070a441f686cb00f72154099826280df0fb4148813f019201bc02c80390d3207d442882b304021a3c0d6818480df030c122839d045e08840b481b316da023a02cc19504c500b600e8021002e0a440d486d1005a1cfc1b4805900de1a5c0ca81ed10aa110408e840d003e142c443822508f501be1ce8245018a01340bc85a713da27ac27c405986d20a440198697032a07b442a8441023e078c031403386d2013440d895b00b201ba016c021003a005c09f86d1035200a40168697006607d41ee82010806073c3324033832a07ec04b81d100e200cc10481eb0dc6041404e40338352007a016c769048a00e406281790b4e27ac0d98093059e18c43ca8125070e11e200bc70d0e061b141f68291005a0bec38288510236005c37e8a07056a0c3c310864f110e086428d40178e060fb442882e1002e1c0c36283ed05c201ec013811b05f600cc28580830eae02a4207860f05fa13cc0ba4083810606dc112827d09ae16fc2ff40338e061b14170807b027e046c0d48039011a0254167803311222b6459583110baa033203dc37d04962d0a016c7030d8a0fb4148839d00521bf442a836905f6110408f802d01d2018e02082d70c3218542f380a90106050a020c87100f6089410c888680671b140d981d903ea0722016c6fd0d8a1c0c0a882b10d160b9402c832c805307d41174021803a00840148053006600b40204053835207ac12940338e1a1c141f68851056609b2014c029006600f4020c0e102a900f61f683170266065406488550d2100ce0e581cd00720b8422b81eb00ce00b609c831680530a5c0d4870d0052094437e4029844206cc13f84e704d62024095853b118900863818245003a00840e581a9007200a439f82db05460234273850b150d00a611b8769039a0a440d48039000e1a5c0bc8269036608540c4823b08fa00f416782f50a1627b40788631050604f421e84e70a9a14c2010c245035209fc273815b030e1b8c10380210e7e0da4296850b003d0086110849902550076014801d004100a6010802900da00b2017c0ef022900b62ba81ab04ba098414d825a805300840368021005203a41498041052200e404c802d02260a2c480857907c60a3401787410472022403d82b3009608b44998136805f0f8c12a823f02f6074c43084cf1126124a016c2930082022c019809901d20a442af802d02f6030c4f880cb00c606b40cc81e5015e1922016c5750af200e409b802f06820b34130802d05360a7c05184b280671bf4362828b03ca026401c828d01120acc09b81fd035a02bc33040298042010401980290192014a019c021052601040f28173079200cc0b981e5010a06640d680c90d1e02be1c6825e810b00e409b82b3005e0984064822302ee021434840338d161bf415886c502a2240414682cf05160ae415a857907b600cc13784cf11350106036809900820a44057808b0e7e0da407d82930da20a2c2bc83e310aa1104208855f028201ec267804b178a1ca413c40af813201041488697051a15e41f182930da205cc145873f10aa04f403d402180420a241cf40a381c603da045c08b02e5008604d82b70586078415f839d056e0af401087490ee2065407e890101f60a2c051832b1256221c1dd84d104f1028e201892d00fe013e0fa804e8043154c15d81d50e7e07dc05180fb06d20a2c057802085770a8c14882ba857f0adc15f82c389ce056c0c382a503be0fb437142bf857a087c151c297046e0a8c14142bd84fe05ca15bc2b703c300a402081d503c10aee381870d0dfa1b144b2827d0bf617e430a82d710e20d5a15bc38b03ca097a073c03903960a5c073821285631a2c37e881b0d890a8e017820c843f09dc07e82a282e7079401c813f05b205cc11f401d843e0072129c1c704a50a960ad8187125909461b48081839600e404041518d8a1a2c0a886fc8103094404081848547036c152403b80760c1a00ac6810029037e06f80148117022c00a40678076019a085c10b002905860b08014802f00ec00b410982120052040c081002906b60d68014852f0c9c00a4007800e0052036c06d002906ae0d5801485270ec400a42838756005213fc53f002909e601d835e8333066400a4273876a0052136c4b1002909ae2c3801484c315bc00a425f8cfa0052114c03b045109761a78014803b007400a42578d0600520b8c03b02e1095620580148397072c00a4253896a0052128c4c1002900e601c8014849f115400a423f880e005211dc475002904fe09f8014845f113400a422185f20052094c1290029087629c80148437268400a4217944e0052109c735002907f6281801483f313fc00a41cf89fa00520e1c03b0b91068e01d85cc833f00ec239418988da00520c3c4510029061624d801483030b1c00a417f807613da0bac03b057d056e1eb801482af125400a414d892e005209bc49d002903e624f801481db11dc00a40d38586005205fc4c7002902be28784eb0a59026e253801480df0b5c39b8615027a18dc1984059836e))) (q (ReplayFast.packedGroup 6 0xd4200cc21f002708dc06d80fd054d001e00981b90032004c0ac80e900260a4400382730006144c1f1806d04de074c00d82c1136e111c2208533023e11ea00dc8f101da058402740198136004c0ac80030036006401280c9074e1a1a012c003074e1b4200dc017003302fc00981f904e600942a281d30031005e00183a70d89004e00b8a130036000c0098017000e00ac165850b0416044401c80f48057000c00b8007074e1b6a00dc013002e00ac00d80ba80730244121402b82220a4400380270d89005e04d801680370e9c0014017802e004c015800300361b6a00bc013002e000c0e6801b84ee0e9c11a40178026006c00b402784c61b4200dc1110522098c00d40178026000c362829100f20a5c289828b051a19bc273812903ea00d43304013804e284c001802700720a4400380170e1a1b6c1658a4d043204841d3828f0336180c0098b6c802f065401c829104c60c0c0c0805d002d00e600180070da21c0c1488a4d00020e9c10c803382421164016c09f05cd009e04d80268053048422c40278052009c09a86a08057000c05f8237052e07d40f880bd03d21acc02f873b0d59009e014802704ee036c1504027852e009405f8027008100a60cb87030ee21a5c148801d00371b44012801b004f15140c98018804b0a5c05f815b00dd007600180c5009206ec0008a4d1526086409080f305ee16b4023813d0c06076c34d8519051d006e14b80bf043a06140698038803303b44874017835a0a52001c0170216026c00b801d0006009400c8037004e00a439187490db6006c004822b022e032c14c805502fa0a1414380c30c12177c44585330e52191c268817e805300a401b86c70d962a440474027804e1c8c36d822b022e01540bd84e7047d009e0138029806e00a40918669016e04c40b64029806e2a6c02b402785c200dc08c86c71522022a00cc0030031009600180170e060064042802382462e3413d82810382226a00cc01701a1000e00e8017000600dc0318289016e04c40d8816c8007005c012800302be062a009c1b502fa075a002c3bd0856038c05c80188007009400b8111052200a400e87710da21cfc0118003000a0c4c18684eb03be004c1f9862d06ad001601380e90516091414680330ba600ac00280ce804f154c022818303ba00fc01382f106ca14a4295858503be0d5c20d862d07e5000e074828b0aa609140168003051a00cc015800500a100ae2a981a30b5a150c05a8389005608a41a8804b02dd00ce2e185e3034a051c025836d045a004c05684f300d5000e1458245000601140c181dd007e009c14683570e6e0bcc0e182eb0c7a150c294858507a6107a018c38d03ea0aba016c553062613ac28780130e9a0a3403a402b89e6077c0fa83e300fe1992012c029003a005c38686fd0d8a00b407487030522154c015837f007609f42fd85fd0bf200cc01280310a86068c27581be804b00940df403b8aa6254c2b589bd12fa0c3c18a830b004a00cc2da819f0c8900ce0da8b6106ad009615c804505e2009429581dc8057154c019827d0bf617dc30a863305ae00ac02880050c8a068c18980668067154c4a9856b137a25f40f7830f0c2a18d416b874d0a4a0bbc02583568063092c12685ae80570ae4015402d803a1c3401486fd002e1b143458703009a0304148828b005a035c23880f1083a031c01d838e805b00b413e85fb0bf2185416b895506da0d5a016c55312a615ac4de897d03de0c4430a863905ae1d3429289548053007400b82e1005a00dc03182890e4602dc098855300521c6c019815d086900b600e8017005a062c088829104c600c413d828109c900c60298111006208fa029c15b030e00e60c986e2806306640de402d8e1a154c362870305220b84014870512a600b413e85fb0bfa180430a82d5135a106c20e830b0c9613ac287852e805b04fc01c881709ce08fc0ab8199040200c2011c27702220a8200ec017005a008c00e808900a603740e5829700f60674049407b8102014c06e807b001200dc046808f863e25f40474093807201fc109408f850a26f418782870c9e12e41a8851b029101ee03d8036811b03a401b87130117091408b80c3063e25f44de8379004a07bc09d86150bb205ac16a89ad1721020602980dd03521bf414b810305ce08cc038879f06c20202044c01d0046005c01b8085031a014c06e81cb03ea0224004807a8113091401b80c90d1a059c1f18108810b0a7437c4023802e00740118123006e0a24391807b0df1008e00e80370396005c144818d04ea1be414b807b004603740e381e680f706440818232803b005c016801c80cf143c3a6401d82220a4411b82a302b6061c0c9826b003a0a92016c01700ce00b4113803703ea021403d818d00a6037417082c90d1a085c34c897d0196059c18f89bd07c60cbc428860b02e902160d48039040a0b6406f81ae80f700dc37c801b044e1a2a03cc20b01d5019e00b802d051204c403381230551019e01b82e100720a2421a818d0aa600cc38d825701ce09fa031c2890df100b600b82e1005900ce1bf80d7113a0b5430980c710960df2016c1110522073413f823702b6061c033819304d600760c886e2802f026c00b801d00c601cc149802d0e260da4363803904e60f8c0a78855088201e4092810f006500b601b813f005a1c6c036827316ba) (q (ReplayFast.packedGroup 5 0x401b868d013600040e2400580020a24002809b0df100160008087006d000604d8003002600540b180050416001c00880010032003c00b8205034e0ef41d7867f0a920e2c487821b09ba099200bc20b000e0564001874905961b6c3bd850b0376005a00cc013000a006400a400180260054002801b01c2000c10580d909660904121850b0002007200dc0030416001c37e80190d8a06ec000850b021a005c382401984e2049a00bc00310c614f407f8242802b004c0888065000b000c1d38013000a00540b180030a26001c18e86cb05a2269c13384ae800b004c00b8015000a038436940058372058c002831d0db500160b1800705220c743688191047a00142594015802606e400b82910222005401386da802b06e40a5823702220a440c880530029005e00981b90e1a154c00186c50a260a444778125051619bc27380148027004c0ac80130522005c00c80e10036008400182cb0db6145400f4021803a000c1b489b70522007e00f8002803b065414880268037000c00382910d96000452685150065006600b80130522006400d8369003a000c34389b7003f06ec5268b61005100760018019003a0b2c36d851503762934062804907c100760038291003a020c368401b800e0a443a48691003a1b2a00cc01900361a84003803d0d2d006e0e68291002a139c44c80ab00360494016854c80370da44d8805b088100560fa8237052e083401a8077002a0aac09b4019800e1d24003829101b6098c39f40178006001c37e8369002e038436289b7037603a41488195171a0f8c22382470881005e00180070dfa004c34580430e0a005c362804d0376256c05240178006004c0d380070022005c135838b040e0f241d74017800608dc14b81a7041a01c40e884a1003e081c0ff81f31135004e00c801301d20a4413983e3002e000c2898369141214cc2238419014e035200bc003000e0e9c07086ca8027000c00c827307c6004c00b8513052200841b488550a66029c00d80028043001c3e540178006144c10780070dfa26e4010868b000e1bf41b4827307c6111c099831d002d008627380070dfa0da42af80210af20f8c13781d3088e226c01784cf056a09e200cc0030a2603f400c802500d20b2a012c013004a00641488058804b000c289820f000e0a4438686fd0aa60fb44a982fb06d2132418785330fe217d41088621014e08c200dc3a701f60a2c2a64013802603840124013804a073400185130026001c148873f0d2e0da44dc80fb0a66139c145857907c6215409e854c8027000c00c80e90026001c14887710e7e1b440dd800102a6160c146828b0a320f9c1f781d9145a) (ReplayFast.packedGroup 4 0x9b00060004039825880070014009801100061b6c006800b07c6008a001c0010026002400c8073000e1d6c08e8a510bc6005c0508002801b00040098009004201cc08080050db6006c4de801f02d201fc0b24005839a004c0008073002207d400283e3050209ec011800d05be002e00080090042006c00e89bd03de002c307801502e9002e007800a800f001c030402390a2002a001c73d00050086065800a803f04ec005401d92fa002a00dc31f00150066061800a802f001c0a2401585a2000a002c0b10009004600580070002004c00480c3002a1dec1228117063e25f44de81ef0196176400885ac802b0014000807302460a241de8205034e22c40fa8017050209ec00a800d8382003200bc005034e22c40fa807f002b00c415683ae80270014000807300450006000801300da15e40e0814e8027000400281310161002e0008036800f03a4002c09b0002000c003807d020e002c1018037010a085c02b80c312fa26f418f81ef03421764007800505a2032c09d8249002305ac5c8400f800625f40f785eb018606840c78170800b000c1018007063e25f44de81ef0c2a183c06181a1000a032c09d817502d2063c45082d307c60de4406816702660a6409084b8800f))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h3 h10 h14 h22 h27 h28 h31 h33 h44 h52 h56 h58 h60 h64 h89 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1103 85),Z2375,Z3604⟩,⟨(R Z296 u69 69),(R (R (R Z1525 u14 14) u22 22) u29 29),Z2547,Z3936⟩,⟨(R Z598 u74 74),Z1866,Z2797,Z4024⟩,⟨Z873,(R u57 Z2070 57),(R u31 Z3227 31),Z4148⟩⟩,⟨⟨(R u1 Z39 1),(R u71 Z1174 71),Z2406,Z3666⟩,⟨(R u7 Z339 7),(R (R Z1653 u94 94) u95 95),Z2594,Z3958⟩,⟨(R u31 (R u7 Z722 7) 31),(R u101 Z1896 101),(R Z2855 u120 120),Z4074⟩,⟨Z903,Z2188,(R (R Z3316 u120 120) u124 124),Z903⟩⟩,⟨⟨Z155,(R Z1231 u120 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3769⟩,⟨(R u10 Z444 10),(R Z1737 u33 33),Z2676,(R Z3979 u14 14)⟩,⟨Z778,(R u101 Z1936 101),(R u57 Z2928 57),Z4106⟩,⟨(R u27 Z935 27),Z2267,Z3359,(R u27 Z935 27)⟩⟩,⟨⟨Z184,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2486,Z3870⟩,⟨Z523,Z1818,(R u101 (R u85 Z2736 85) 101),(R Z4002 u22 22)⟩,⟨Z801,Z2011,Z3166,Z4128⟩,⟨Z1015,(R u101 (R u77 Z2320 77) 101),Z3470,Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1114,(R Z2380 u106 106),Z3613⟩,⟨(R u7 Z316 7),(R u31 (R u27 Z1560 27) 31),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3941 u22 22)⟩,⟨(R u93 (R u77 Z635 77) 93),Z1870,(R Z2803 u120 120),Z4028⟩,⟨Z884,(R u57 Z2083 57),(R Z3258 u125 125),Z4156⟩⟩,⟨⟨(R u1 Z45 1),Z1199,Z2414,Z3692⟩,⟨(R u7 Z343 7),(R Z1658 u94 94),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3962 u14 14)⟩,⟨(R u71 Z736 71),(R u101 (R Z1904 u69 69) 101),(R u56 Z2869 56),Z4083⟩,⟨Z907,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3320,Z907⟩⟩,⟨⟨Z159,(R u57 Z1245 57),Z2464,Z3811⟩,⟨(R u10 Z456 10),Z1757,(R (R Z2694 u120 120) u124 124),Z3986⟩,⟨(R Z782 u14 14),(R u101 Z1940 101),(R u121 Z2942 121),Z4112⟩,⟨(R Z964 u91 91),(R (R Z2275 u106 106) u124 124),Z3385,(R Z964 u91 91)⟩⟩,⟨⟨Z190,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u57 Z2493 57),(R Z3902 u22 22)⟩,⟨Z546,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2754 56),(R Z4007 u22 22)⟩,⟨Z811,(R u56 Z2028 56),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4132 u106 106)⟩,⟨Z1019,Z2335,Z3488,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u31 (R u7 Z1137 7) 31),Z2385,Z3641⟩,⟨(R u71 Z322 71),Z1606,Z2573,Z3948⟩,⟨(R u77 (R Z647 u69 69) 77),(R u37 Z1880 37),(R u56 Z2810 56),Z4066⟩,⟨Z891,(R Z2112 u106 106),(R (R Z3263 u95 95) u125 125),Z4167⟩⟩,⟨⟨(R u65 Z71 65),(R Z1203 u22 22),Z2427,Z3747⟩,⟨(R u71 Z368 71),(R u101 (R u65 Z1704 65) 101),Z2626,(R Z3969 u14 14)⟩,⟨(R u71 Z749 71),(R u37 Z1908 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4090⟩,⟨Z913,Z2218,Z3324,Z913⟩⟩,⟨⟨(R Z163 u3 3),(R u10 Z1294 10),Z2475,Z3821⟩,⟨Z493,Z1773,(R u37 Z2703 37),(R Z3990 u106 106)⟩,⟨Z790,(R u37 (R u7 Z1962 7) 37),(R u121 Z3039 121),Z4116⟩,⟨Z973,(R u37 Z2284 37),Z3412,Z973⟩⟩,⟨⟨Z287,Z1437,(R u57 Z2506 57),Z3916⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2765 56),(R Z4011 u22 22)⟩,⟨(R (R Z833 u21 21) u145 145),Z2033,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4138 u106 106)⟩,⟨(R u93 (R u85 Z1051 85) 93),Z2346,Z3506,(R u93 (R u85 Z1051 85) 93)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u31 (R u7 Z1149 7) 31),Z2392,Z3651⟩,⟨(R u71 Z331 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2590,Z3952⟩,⟨Z705,(R u101 Z1890 101),Z2817,(R Z4070 u106 106)⟩,⟨Z897,(R u10 Z2135 10),Z3306,Z897⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1219,Z2435,Z3754⟩,⟨(R u10 (R u1 Z396 1) 10),Z1727,Z2643,(R Z3973 u14 14)⟩,⟨Z768,(R u101 Z1932 101),(R u57 Z2924 57),Z4102⟩,⟨Z924,Z2222,Z3351,Z924⟩⟩,⟨⟨Z180,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2482,Z3854⟩,⟨(R u27 Z509 27),Z1799,(R u37 Z2714 37),Z3994⟩,⟨Z797,(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57),Z4120⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z2304 101),Z3425,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z291,(R (R Z1445 u91 91) u124 124),(R u121 Z2523 121),Z3924⟩,⟨(R Z594 u74 74),Z1855,Z2784,Z4019⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z2060 u120 120),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4142⟩,⟨(R u93 (R u85 Z1060 85) 93),Z2365,Z3599,(R u93 (R u85 Z1060 85) 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1106 85),(R Z2376 u106 106),Z3608⟩,⟨(R u7 Z305 7),(R (R Z1526 u14 14) u22 22),Z2548,Z3938⟩,⟨(R u93 (R u77 Z628 77) 93),Z1867,Z2798,(R Z4025 u106 106)⟩,⟨Z878,(R u57 Z2074 57),(R u31 Z3231 31),Z4151⟩⟩,⟨⟨(R u10 (R u1 Z40 1) 10),Z1182,Z2408,Z3668⟩,⟨(R u7 Z340 7),(R (R Z1654 u94 94) u95 95),Z2606,Z3959⟩,⟨(R u7 Z723 7),(R u101 Z1898 101),(R Z2856 u120 120),Z4077⟩,⟨Z904,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317,Z904⟩⟩,⟨⟨Z156,(R Z1233 u120 120),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3773⟩,⟨(R u10 Z450 10),Z1750,Z2677,(R Z3980 u22 22)⟩,⟨(R Z779 u14 14),(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4107⟩,⟨(R Z940 u3 3),(R (R Z2270 u106 106) u124 124),Z3375,(R Z940 u3 3)⟩⟩,⟨⟨Z185,(R u31 (R u27 Z1352 27) 31),Z2487,Z3896⟩,⟨Z526,Z1819,(R u101 (R u85 Z2742 85) 101),(R Z4004 u22 22)⟩,⟨Z803,Z2022,Z3167,Z4129⟩,⟨Z1016,Z2329,Z3471,Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1118,(R Z2381 u106 106),Z3632⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u31 (R u27 Z1571 27) 31),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3942⟩,⟨(R u93 (R u77 Z637 77) 93),(R u37 Z1873 37),Z2806,Z4029⟩,⟨(R Z885 u22 22),(R u121 Z2102 121),(R (R Z3259 u95 95) u125 125),Z4157⟩⟩,⟨⟨(R u65 Z64 65),(R u56 Z1200 56),Z2415,Z3696⟩,⟨(R u7 Z344 7),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3965 u14 14)⟩,⟨(R u71 Z740 71),Z1905,(R u56 Z2875 56),Z4084⟩,⟨Z908,Z2197,Z3321,Z908⟩⟩,⟨⟨Z160,(R u57 (R u27 Z1250 27) 57),Z2465,Z3813⟩,⟨(R u10 Z460 10),(R Z1759 u106 106),(R (R Z2698 u120 120) u124 124),Z3987⟩,⟨Z785,(R u101 Z1941 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4113⟩,⟨(R Z969 u91 91),Z2276,Z3386,(R Z969 u91 91)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z1431,(R u57 Z2497 57),Z3904⟩,⟨(R u10 Z547 10),(R (R Z1841 u52 52) u164 164),(R u56 Z2755 56),(R (R Z4008 u22 22) u106 106)⟩,⟨(R u1 Z814 1),Z2029,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4133 u106 106)⟩,⟨Z1020,Z2340,Z3491,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1139 7),Z2386,Z3644⟩,⟨(R u71 Z327 71),(R u31 Z1608 31),Z2579,Z3949⟩,⟨(R u77 Z682 77),(R u37 Z1885 37),(R u56 Z2811 56),Z4067⟩,⟨Z892,Z2122,Z3293,Z892⟩⟩,⟨⟨(R Z87 u74 74),Z1209,Z2430,Z3750⟩,⟨Z386,Z1712,Z2633,(R Z3970 u14 14)⟩,⟨Z758,(R u37 Z1910 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4092⟩,⟨Z917,Z2219,Z3325,Z917⟩⟩,⟨⟨(R Z164 u3 3),(R u10 Z1296 10),Z2477,Z3823⟩,⟨(R u27 Z496 27),(R (R Z1787 u3 3) u33 33),(R u37 Z2706 37),Z3991⟩,⟨Z794,(R u37 (R u7 Z1971 7) 37),(R u57 Z3106 57),Z4117⟩,⟨Z982,(R u37 Z2287 37),Z3415,Z982⟩⟩,⟨⟨Z288,(R (R Z1442 u91 91) u124 124),(R Z2511 u33 33),Z3919⟩,⟨Z578,Z1845,(R u56 Z2767 56),(R Z4012 u22 22)⟩,⟨(R u65 Z840 65),Z2048,(R (R Z3205 u122 122) u125 125),(R Z4139 u106 106)⟩,⟨(R u85 Z1053 85),(R Z2351 u14 14),Z3545,(R u85 Z1053 85)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1161 71),Z2394,Z3661⟩,⟨(R u71 Z332 71),Z1650,(R Z2591 u122 122),Z3953⟩,⟨(R u7 Z710 7),(R u101 Z1891 101),Z2832,Z4071⟩,⟨Z899,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3311 u120 120) u124 124),Z899⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1220,Z2437,Z3756⟩,⟨(R u77 (R u65 Z424 65) 77),Z1729,Z2644,(R Z3974 u14 14)⟩,⟨Z775,(R u101 Z1933 101),(R u57 Z2925 57),Z4103⟩,⟨(R u27 Z926 27),Z2254,Z3352,(R u27 Z926 27)⟩⟩,⟨⟨Z181,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),Z2483,Z3866⟩,⟨(R u27 Z512 27),Z1813,(R (R Z2722 u21 21) u181 181),Z3997⟩,⟨Z798,(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57),Z4121⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z2307 101),Z3427,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z292,Z1513,(R u121 Z2525 121),Z3926⟩,⟨(R Z595 u74 74),Z1856,Z2786,Z4021⟩,⟨Z864,(R Z2061 u120 120),(R (R Z3210 u94 94) u122 122),Z4145⟩,⟨(R u93 (R u85 Z1064 85) 93),Z2369,Z3601,(R u93 (R u85 Z1064 85) 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u85 Z1109 85),(R Z2377 u106 106),Z3609⟩,⟨(R u7 Z306 7),(R u31 (R u27 Z1558 27) 31),Z2551,(R Z3939 u14 14)⟩,⟨(R u77 Z629 77),Z1868,Z2799,Z4026⟩,⟨Z879,(R u57 Z2076 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4152⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u56 Z1189 56),Z2409,Z3670⟩,⟨(R u7 Z341 7),(R (R Z1655 u94 94) u95 95),Z2610,(R Z3960 u14 14)⟩,⟨(R u31 (R u7 Z725 7) 31),(R u101 Z1899 101),(R u56 Z2862 56),Z4078⟩,⟨Z905,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318,Z905⟩⟩,⟨⟨Z157,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3774⟩,⟨(R u10 Z454 10),Z1751,Z2683,Z3981⟩,⟨(R Z780 u14 14),(R u101 Z1938 101),(R u121 Z2936 121),Z4108⟩,⟨Z947,(R (R Z2272 u106 106) u124 124),Z3382,Z947⟩⟩,⟨⟨Z186,(R u31 (R u27 Z1353 27) 31),Z2488,(R Z3898 u14 14)⟩,⟨(R Z540 u91 91),Z1822,(R u101 (R u85 Z2745 85) 101),(R Z4005 u22 22)⟩,⟨Z804,(R u56 Z2023 56),Z3168,Z4130⟩,⟨Z1017,Z2330,Z3472,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1128 u94 94),Z2382,Z3633⟩,⟨(R u71 Z319 71),(R u31 (R u27 Z1572 27) 31),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3945⟩,⟨(R u93 (R u77 Z641 77) 93),(R u37 Z1876 37),(R u56 Z2807 56),Z4032⟩,⟨(R Z887 u22 22),(R u121 Z2106 121),(R (R Z3260 u95 95) u125 125),Z4160⟩⟩,⟨⟨(R u65 Z65 65),(R u56 Z1201 56),Z2418,Z3743⟩,⟨(R Z360 u136 136),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3967 u14 14)⟩,⟨(R u77 (R u71 Z742 71) 77),(R u37 Z1906 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4086 u106 106)⟩,⟨Z909,Z2214,Z3322,Z909⟩⟩,⟨⟨Z161,(R u57 (R u27 Z1251 27) 57),Z2472,Z3817⟩,⟨(R (R u10 Z461 10) u14 14),(R Z1760 u106 106),(R (R Z2699 u120 120) u124 124),Z3988⟩,⟨Z787,Z1957,(R u121 Z3036 121),(R Z4114 u106 106)⟩,⟨Z970,(R u37 Z2278 37),Z3388,Z970⟩⟩,⟨⟨Z284,Z1432,(R u57 Z2499 57),Z3910⟩,⟨(R u10 Z548 10),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2758,(R Z4009 u22 22)⟩,⟨(R u1 Z821 1),(R u56 Z2030 56),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4134 u106 106)⟩,⟨Z1021,Z2341,Z3495,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u31 (R u7 Z1146 7) 31),Z2388,Z3645⟩,⟨(R u71 Z328 71),(R u31 Z1609 31),(R Z2588 u122 122),Z3950⟩,⟨(R u77 Z687 77),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2813 56),Z4068⟩,⟨Z894,(R u10 Z2124 10),Z3294,Z894⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1210,Z2432,Z3752⟩,⟨Z387,Z1723,Z2641,(R (R Z3971 u14 14) u106 106)⟩,⟨Z764,(R u37 Z1911 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4094⟩,⟨(R u27 Z919 27),Z2220,Z3327,(R u27 Z919 27)⟩⟩,⟨⟨Z178,(R u10 Z1305 10),Z2478,Z3824⟩,⟨(R u27 Z499 27),(R (R Z1788 u3 3) u33 33),(R u37 Z2708 37),Z3992⟩,⟨Z795,(R u37 (R u7 Z1973 7) 37),(R u57 Z3110 57),Z4118⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 Z2290 37),Z3417,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨Z289,(R (R Z1443 u91 91) u124 124),(R u121 Z2516 121),Z3920⟩,⟨Z580,Z1848,Z2770,(R Z4015 u22 22)⟩,⟨(R u85 (R u65 Z843 65) 85),Z2055,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4140⟩,⟨(R u93 (R u85 Z1054 85) 93),Z2358,Z3546,(R u93 (R u85 Z1054 85) 93)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 (R u71 Z1167 71) 85),Z2401,Z3663⟩,⟨(R u71 (R Z333 u69 69) 71),Z1651,(R Z2592 u122 122),Z3954⟩,⟨(R u31 (R u7 Z713 7) 31),(R u101 Z1892 101),Z2843,Z4072⟩,⟨Z901,Z2170,(R (R Z3312 u120 120) u124 124),Z901⟩⟩,⟨⟨Z141,Z1222,Z2444,Z3757⟩,⟨(R u77 (R u65 Z431 65) 77),Z1732,Z2645,(R Z3975 u14 14)⟩,⟨Z776,(R u101 Z1934 101),(R u57 Z2926 57),Z4104⟩,⟨(R u27 Z928 27),Z2256,Z3353,(R u27 Z928 27)⟩⟩,⟨⟨Z182,(R (R (R Z1338 u74 74) u89 89) u122 122),Z2484,Z3868⟩,⟨(R Z515 u3 3),Z1814,(R u101 Z2729 101),Z3998⟩,⟨Z799,(R u101 (R u71 Z1999 71) 101),(R Z3129 u29 29),Z4122⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u77 Z2311 77) 101),Z3430,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z293,(R (R (R Z1521 u14 14) u22 22) u29 29),(R u121 Z2529 121),Z3928⟩,⟨(R Z596 u74 74),Z1861,Z2788,Z4022⟩,⟨Z866,Z2064,Z3211,Z4146⟩,⟨(R u93 (R u85 Z1067 85) 93),Z2370,Z3602,(R u93 (R u85 Z1067 85) 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u85 Z1112 85),(R Z2378 u106 106),Z3610⟩,⟨(R u7 Z315 7),(R u31 (R u27 Z1559 27) 31),Z2560,Z3940⟩,⟨(R u93 (R u77 Z631 77) 93),Z1869,(R Z2802 u120 120),Z4027⟩,⟨Z880,(R u57 Z2080 57),Z3245,Z4153⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R u56 Z1191 56),Z2411,Z3690⟩,⟨(R u7 Z342 7),(R (R Z1656 u94 94) u95 95),Z2613,(R (R Z3961 u14 14) u22 22)⟩,⟨(R u77 (R u71 Z733 71) 77),(R u101 Z1901 101),(R u56 Z2863 56),Z4080⟩,⟨Z906,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319,Z906⟩⟩,⟨⟨Z158,(R u57 Z1244 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u10 Z455 10),Z1754,Z2689,Z3984⟩,⟨(R Z781 u14 14),(R u101 Z1939 101),(R u121 Z2937 121),Z4109⟩,⟨Z950,(R (R Z2273 u106 106) u124 124),Z3384,Z950⟩⟩,⟨⟨Z187,(R u31 (R u27 Z1358 27) 31),(R u57 Z2490 57),Z3900⟩,⟨(R Z545 u91 91),Z1825,Z2753,(R Z4006 u22 22)⟩,⟨Z809,(R u56 Z2025 56),Z3178,Z4131⟩,⟨Z1018,Z2332,Z3475,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,Z2383,Z3635⟩,⟨(R u71 Z320 71),(R u31 (R Z1577 u29 29) 31),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3947⟩,⟨(R u93 (R u77 Z644 77) 93),(R u37 Z1879 37),(R u56 Z2808 56),Z4033⟩,⟨(R Z889 u22 22),(R u121 Z2109 121),(R (R Z3261 u95 95) u125 125),Z4161⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z1202 56),Z2420,Z3746⟩,⟨(R u71 Z366 71),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3968 u14 14)⟩,⟨(R u77 (R u71 Z746 71) 77),(R u37 Z1907 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4088⟩,⟨Z910,Z2217,Z3323,Z910⟩⟩,⟨⟨(R Z162 u3 3),Z1288,Z2473,Z3820⟩,⟨(R (R u10 Z462 10) u14 14),Z1765,Z2700,Z3989⟩,⟨Z788,Z1958,(R u121 Z3037 121),(R Z4115 u106 106)⟩,⟨Z971,(R u37 Z2281 37),Z3390,Z971⟩⟩,⟨⟨Z285,Z1434,(R u57 Z2503 57),Z3914⟩,⟨(R u10 Z557 10),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2764 56),(R Z4010 u22 22)⟩,⟨(R u1 Z827 1),(R u56 Z2031 56),(R (R Z3183 u58 58) u190 190),(R Z4135 u106 106)⟩,⟨Z1022,Z2343,Z3501,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1148 7),Z2389,Z3647⟩,⟨(R u71 Z330 71),(R u31 Z1614 31),(R Z2589 u122 122),(R Z3951 u106 106)⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 Z1889 101),(R u56 Z2815 56),Z4069⟩,⟨Z895,(R u10 Z2126 10),Z3300,Z895⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1213,Z2434,Z3753⟩,⟨(R u10 (R u1 Z389 1) 10),Z1726,Z2642,(R Z3972 u14 14)⟩,⟨Z765,(R u37 Z1913 37),(R u57 Z2923 57),Z4100⟩,⟨(R u27 Z922 27),Z2221,Z3328,(R u27 Z922 27)⟩⟩,⟨⟨Z179,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2480,Z3825⟩,⟨(R u27 Z503 27),(R (R Z1791 u3 3) u33 33),(R u37 Z2712 37),Z3993⟩,⟨Z796,(R u37 (R u7 Z1974 7) 37),(R u57 Z3111 57),Z4119⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R (R Z2299 u13 13) u173 173),Z3424,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z290,(R (R Z1444 u91 91) u124 124),(R u121 Z2519 121),(R Z3922 u106 106)⟩,⟨(R Z593 u74 74),Z1854,(R Z2778 u22 22),(R Z4016 u22 22)⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z2058 u120 120),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4141⟩,⟨(R u93 (R u85 Z1058 85) 93),Z2359,Z3598,(R u93 (R u85 Z1058 85) 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 (R u71 Z1171 71) 85),Z2404,Z3665⟩,⟨Z334,Z1652,(R Z2593 u122 122),Z3955⟩,⟨(R u7 Z714 7),(R u101 Z1895 101),Z2850,Z4073⟩,⟨Z902,Z2185,(R (R Z3315 u120 120) u124 124),Z902⟩⟩,⟨⟨Z153,Z1225,Z2450,Z3767⟩,⟨(R u10 Z443 10),(R Z1735 u33 33),Z2646,(R Z3978 u14 14)⟩,⟨Z777,(R u101 Z1935 101),(R u57 Z2927 57),(R Z4105 u106 106)⟩,⟨(R u27 Z932 27),Z2258,Z3357,(R u27 Z932 27)⟩⟩,⟨⟨Z183,(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),Z2485,Z3869⟩,⟨Z520,Z1817,(R u101 Z2732 101),(R Z3999 u22 22)⟩,⟨Z800,(R u101 (R u71 Z2000 71) 101),Z3158,Z4123⟩,⟨Z1008,(R u101 (R u77 Z2317 77) 101),Z3469,Z1008⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1524 u14 14) u22 22) u29 29),Z2541,Z3930⟩,⟨Z597,Z1865,Z2796,Z4023⟩,⟨Z868,(R u57 Z2067 57),(R u31 Z3226 31),Z4147⟩,⟨(R u85 (R Z1072 u69 69) 85),Z2371,Z3603,(R u85 (R Z1072 u69 69) 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
