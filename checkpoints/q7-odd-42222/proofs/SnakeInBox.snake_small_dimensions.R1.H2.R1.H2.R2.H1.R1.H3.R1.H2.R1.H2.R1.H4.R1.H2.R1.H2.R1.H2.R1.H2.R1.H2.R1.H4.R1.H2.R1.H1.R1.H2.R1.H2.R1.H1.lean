import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3244363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (lf 14027432077) (lf 1126030764565946538)) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (lf 132503030800529) (lf 103367511405016791359471638) (lf 132507124760752)) (node (node (lf 10330573015638421454856) (lf 94568469331996) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 68723570810909) (lf 1810525) (lf 17114816699)) (node (node (lf 10625756950164884619280) (lf 123157516910646) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 55531042054213) (lf 1013431976714698912) (lf 3358995))) (node (node (node (lf 1237127) (lf 3490135) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 126459138850916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 53331750395977) (lf 132507057873125)) (node (node (lf 29138736029715) (lf 12080021511) (lf 29138736029715) (lf 29138736029715)) (lf 102266796671155) (lf 66526963769431) (lf 2056371)) (node (node (lf 50031738724379) (lf 98967321215016) (lf 50031738724379) (lf 50031738724379)) (lf 16980091037) (lf 123709890928845) (lf 8523735103)) (node (node (lf 87650737709102135901454371) (lf 131953878499386) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 56630687899719) (lf 13134568226422339960868) (lf 3359011))) (node (node (node (lf 110512261177481) (lf 3359079) (lf 110512261177481) (lf 110512261177481)) (lf 4228243499) (lf 1728595) (lf 9298226494919463764140)) (node (node (lf 117108525703317) (lf 15033171975) (lf 117108525703317) (lf 117108525703317)) (lf 34638307581975) (lf 119311441764553) (lf 16712130775)) (node (node (lf 121508719730829) (lf 100067101294636) (lf 121508719730829) (lf 121508719730829)) (lf 12819325087) (lf 53332690034775) (lf 8523751521)) (node (node (lf 25841275035683) (lf 16107044931) (lf 25841275035683) (lf 25841275035683)) (lf 99135754527527676485861384) (lf 1108016365720617126) (lf 3522861))) (node (node (node (lf 112161730035853) (lf 3391859) (lf 112161730035853) (lf 112161730035853)) (lf 62125695688745) (lf 12544182333624451366932) (lf 140203773452463)) (node (node (lf 84023517438318590189256710) (lf 100065759117336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94905178124558541550665754) (lf 123709622395033) (lf 2056315)) (node (node (lf 10805829783) (lf 13087703092) (lf 10805829783) (lf 10805829783)) (lf 12685025441) (lf 1843297) (lf 3482023)) (node (node (lf 1035923583082487942) (lf 138551887888456) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1794243) (lf 66527500738601) (lf 3359035)))) (node (node (node (node (lf 2483101701) (lf 3539277) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783114616866) (lf 123159664394326) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15906611405) (lf 68726792478821)) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (lf 3691421747) (lf 9076798002144061571270) (lf 974899)) (node (node (lf 88520954912905) (lf 10469531676) (lf 88520954912905) (lf 88520954912905)) (lf 12685107357) (lf 53332555767885) (lf 8389615677)) (node (node (lf 15100813471) (lf 136351656640566) (lf 15100813471) (lf 15100813471)) (lf 46734412128261) (lf 7181475939) (lf 3277079))) (node (node (node (lf 40133315338245) (lf 3244383) (lf 40133315338245) (lf 40133315338245)) (node (lf 97318390292621) (lf 139653278580836) (lf 97318390292621) (lf 97318390292621)) (lf 53331750363153) (lf 139104127639725)) (node (node (lf 46732801122323) (lf 12483354682) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136125460) (lf 66526426882073) (lf 8523817079)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 139100905906333) (lf 123709890863261) (lf 140204310257855)) (node (node (lf 55528357404707) (lf 13423370312) (lf 55528357404707) (lf 55528357404707)) (lf 7896134315035445444742) (lf 15839568068) (lf 3227943))) (node (node (node (lf 900812294115631238) (lf 3539303) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702695) (lf 6107619411) (lf 69826572574823)) (node (node (lf 116558702772373) (lf 15436144742) (lf 116558702772373) (lf 116558702772373)) (lf 11437512780695877238806) (lf 136904298930391) (lf 17114783927)) (node (node (lf 8117414157133615939724) (lf 13892943916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 17114325175) (lf 105785658228184424664121374) (lf 8121098337)) (node (node (lf 56628003282983) (lf 16912449603) (lf 56628003282983) (lf 56628003282983)) (lf 972891882211819716) (lf 57731273498697) (lf 3375413))) (node (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 121510599237781) (lf 1974385)) (node (node (lf 118209782161559) (lf 109961363914776) (lf 118209782161559) (lf 118209782161559)) (lf 9224227824150620029082) (lf 1794139) (lf 8389615675)) (node (node (lf 14966579355) (lf 125356405981236) (lf 14966579355) (lf 14966579355)) (lf 12752126112) (lf 106389051217826615441096736) (lf 3547567)) (node (node (lf 57727649128487) (lf 14362992726) (lf 57727649128487) (lf 57727649128487)) (lf 1679437) (lf 62129453998121) (lf 3277119)))) (node (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 102266259734699) (lf 136353804124246) (lf 102266259734699) (lf 102266259734699)) (lf 647239) (lf 62129722662957)) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (lf 3959873587) (lf 9076798002144061472918) (lf 811091)) (node (node (lf 7969714099905612644488) (lf 117658213859356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399599773) (lf 51132995575837) (lf 14020088513050138345532)) (node (node (lf 10805780625) (lf 13087752250) (lf 10805780625) (lf 10805780625)) (lf 117111747322053) (lf 1876069) (lf 3490073))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062952877965025450) (lf 136355548954736) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 29138736029701) (lf 13422362631) (lf 29138736029701) (lf 29138736029701)) (lf 12617949362) (lf 66526426865737) (lf 8523800679)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 139103053717661) (lf 1148555360443547838)) (node (node (lf 55528357437477) (lf 14228676692) (lf 55528357437477) (lf 55528357437477)) (lf 40136939708425) (lf 108203214782563847118798886) (lf 3408169))) (node (node (node (lf 42333143932933) (lf 3244399) (lf 42333143932933) (lf 42333143932933)) (lf 12819226795) (lf 14698586323) (lf 110621361574202983892762670)) (node (node (lf 17044108140563) (lf 16644104312) (lf 17044108140563) (lf 17044108140563)) (lf 855784546461073558) (lf 136903762043033) (lf 2039929)) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (lf 140200551866551) (lf 140202833862871) (lf 3252619)) (node (node (lf 88858040197222780681601030) (lf 13893173320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 972891882211819656) (lf 62129454243881) (lf 3506485))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 972894631594852500) (lf 7584194609)) (node (node (lf 7896026205551489900678) (lf 123155503644696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 33539064504365) (lf 6376087579) (lf 8255266875)) (node (node (lf 8191210140627843104918) (lf 139650057355316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 581699) (lf 123710025179297) (lf 3178765)) (node (node (lf 10920940892388331929608) (lf 15436734566) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7315497029) (lf 7315742763) (lf 3211591)))) (node (node (node (node (lf 188423) (lf 3539285) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 126458870415456) (lf 59926672416811) (lf 59926672416811)) (lf 1695943) (lf 68726792429613)) (node (node (lf 1543675923) (lf 10470088732) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 48934106603593) (lf 2056439)) (node (node (lf 972865490711117960) (lf 131951865233436) (lf 972865490711117960) (lf 972865490711117960)) (lf 12685058205) (lf 139103322218715) (lf 139104999932092)) (node (node (lf 8264866511433774596240) (lf 117660227125306) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 954875284611965122) (lf 13134568226422340206660) (lf 3522845))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 139654620758136) (lf 3288719399) (lf 3288719399)) (lf 132505178546321) (lf 139104127590573)) (node (node (lf 46731190509573) (lf 14227767303) (lf 46731190509573) (lf 46731190509573)) (lf 12617949332) (lf 53332287234073) (lf 7986798647)) (node (node (lf 85837127663780156267462668) (lf 136350717116456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 69823216672799) (lf 9298167940976811344028) (lf 8523849841)) (node (node (lf 55528894341157) (lf 15301640259) (lf 55528894341157) (lf 55528894341157)) (lf 57729259970569) (lf 135255904018630) (lf 3244331))) (node (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 51133264076869) (lf 140203907735783)) (node (node (lf 47832447000599) (lf 17046757502) (lf 47832447000599) (lf 47832447000599)) (lf 1107989974220062870) (lf 136903762026697) (lf 2040054)) (node (node (lf 6375596055) (lf 139649520484396) (lf 6375596055) (lf 6375596055)) (lf 140200551833759) (lf 140202699579551) (lf 3391749)) (node (node (lf 127005338443943) (lf 125357748158536) (lf 127005338443943) (lf 127005338443943)) (lf 1679555) (lf 66528037642341) (lf 3424567))) (node (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (lf 16174686381) (lf 48934106587159) (lf 132507191877809)) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (lf 68723570860077) (lf 16846135515) (lf 16980599003)) (node (node (lf 18143888220177) (lf 109963377180726) (lf 18143888220177) (lf 18143888220177)) (lf 1630403) (lf 123709890896033) (lf 3244303)) (node (node (lf 11812544678) (lf 117661971955796) (lf 11812544678) (lf 11812544678)) (lf 100344827939109294114897932) (lf 16846266603) (lf 3408201))))) (node (node (node (node (node (lf 1589382) (lf 3293515) (lf 1589382) (lf 1589382)) (node (lf 32438747504683) (lf 136353669906516) (lf 32438747504683) (lf 32438747504683)) (lf 14832738501) (lf 1941613)) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (lf 16174686353) (lf 103367511432038939215052822) (lf 132506990543024)) (node (node (lf 10330573015638421438472) (lf 98966515908636) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 68723570745373) (lf 53332555817045) (lf 16846250171)) (node (node (lf 10805829789) (lf 125356540198966) (lf 10805829789) (lf 10805829789)) (lf 46734143692805) (lf 1013431976446263456) (lf 3391763))) (node (node (node (lf 1368199) (lf 3539287) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 131956697071716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 62127843418185) (lf 139104396091627)) (node (node (lf 46730922074131) (lf 12080701492) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 53332287348761) (lf 1728691)) (node (node (lf 50029859659795) (lf 100066832859176) (lf 50029859659795) (lf 50029859659795)) (lf 103915996946589) (lf 139103322218709) (lf 69826438225983)) (node (node (lf 24741763391523) (lf 138550948364346) (lf 24741763391523) (lf 24741763391523)) (lf 98530627489893313900199942) (lf 15839568068) (lf 3391779))) (node (node (node (lf 110512261243017) (lf 3408231) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 5839167571) (lf 9298240007367613317292)) (node (node (lf 117110136316053) (lf 15033491552) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579116744491030) (lf 136903762043093) (lf 16712130743)) (node (node (lf 6936696433977169445004) (lf 102266124582956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 17114325179) (lf 69825498701911) (lf 8389599345)) (node (node (lf 30239321546787) (lf 16107724912) (lf 30239321546787) (lf 30239321546787)) (lf 110514274869385) (lf 1108016365720617126) (lf 3244337))) (node (node (node (lf 385041) (lf 3424627) (lf 385041) (lf 385041)) (lf 26941055115281) (lf 12544200348022960848916) (lf 8855513644349823500462)) (node (node (lf 84023517546408279781031942) (lf 102264782405656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 94905178115550791936065562) (lf 136904298930329) (lf 8523849851)) (node (node (lf 12819112095) (lf 109963242962996) (lf 12819112095) (lf 12819112095)) (lf 12752224432) (lf 53332690051153) (lf 3490053)) (node (node (lf 1035927981531652230) (lf 139651399532616) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1925315) (lf 57731139051561) (lf 3391803)))) (node (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380318601250) (lf 125358687682646) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 14832738445) (lf 59930565189677)) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (lf 3959857203) (lf 8191327264458147414166) (lf 1007715)) (node (node (lf 119307817394325) (lf 13087506460) (lf 119307817394325) (lf 119307817394325)) (lf 16980091067) (lf 68725987057749) (lf 68727732019261)) (node (node (lf 10805813401) (lf 138550679928886) (lf 10805813401) (lf 10805813401)) (lf 55530505150469) (lf 6778806307) (lf 3326231))) (node (node (node (lf 22541666164741) (lf 3277151) (lf 22541666164741) (lf 22541666164741)) (node (lf 130304007577741) (lf 131956831289446) (lf 130304007577741) (lf 130304007577741)) (lf 62127843385361) (lf 139104396091621)) (node (node (lf 15944596496389) (lf 1597447) (lf 15944596496389) (lf 15944596496389)) (lf 1387137825643986964) (lf 53332287332425) (lf 8121147495)) (node (node (lf 102265185861787) (lf 13892911144) (lf 102265185861787) (lf 102265185861787)) (lf 9298010295745849426076) (lf 139103322218653) (lf 140203773386943)) (node (node (lf 55528894275619) (lf 1597519) (lf 55528894275619) (lf 55528894275619)) (lf 8486430125394151096454) (lf 1892455) (lf 3309863))) (node (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 5839151123) (lf 62129856897071)) (node (node (lf 116560313385109) (lf 16107044871) (lf 116560313385109) (lf 116560313385109)) (lf 11437512784544503480342) (lf 123709622509721) (lf 16577781975)) (node (node (lf 8117414157133615890572) (lf 116559775957036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 17114325167) (lf 105785658223678075989245982) (lf 3162371)) (node (node (lf 56628540153895) (lf 16913031292) (lf 56628540153895) (lf 56628540153895)) (lf 7969930299079227113608) (lf 57731273498665) (lf 3391797))) (node (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (lf 11879702701) (lf 119311307415701) (lf 62129856946257)) (node (node (lf 819742003801809030) (lf 13892780056) (lf 819742003801809030) (lf 819742003801809030)) (lf 9224227824150619963546) (lf 6376104027) (lf 8523833451)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (lf 12617908384) (lf 123710025212121) (lf 3178761)) (node (node (lf 10920940892388331929636) (lf 15033172047) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 5436448837) (lf 66527500509225) (lf 3350935)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3424597) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 128654538801323) (lf 138552827412566) (lf 128654538801323) (lf 128654538801323)) (lf 778319) (lf 68727060930605)) (node (node (lf 14027071633) (lf 10200743943) (lf 14027071633) (lf 14027071633)) (lf 3691405347) (lf 9076798001593970114710) (lf 811059)) (node (node (lf 972865490711134356) (lf 123155772080156) (lf 972865490711134356) (lf 972865490711134356)) (lf 139100906021037) (lf 68725718556701) (lf 139104127525053)) (node (node (lf 123705863905425) (lf 109963645616186) (lf 123705863905425) (lf 123705863905425)) (lf 125907840344261) (lf 57731139264549) (lf 3522841))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488486540) (lf 138554572243056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 46730922074117) (lf 13422878792) (lf 46730922074117) (lf 46730922074117)) (lf 103366241173652) (lf 48933972287513) (lf 8523800663)) (node (node (lf 15944730714125) (lf 125355600674856) (lf 15944730714125) (lf 15944730714125)) (lf 69823216705591) (lf 139103053652125) (lf 1148555359906676926)) (node (node (lf 29139809902597) (lf 14362001475) (lf 29139809902597) (lf 29139809902597)) (lf 48933166964745) (lf 108203214755541699262988326) (lf 3457321))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (lf 16040452267) (lf 14698602707) (lf 132507192090855)) (node (node (lf 30238247673875) (lf 16912449543) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220161190) (lf 123709622493385) (lf 8121147497)) (node (node (lf 2080595991) (lf 126455380754476) (lf 2080595991) (lf 2080595991)) (lf 140200551866543) (lf 123710025162911) (lf 3293443)) (node (node (lf 88859811084653856798556166) (lf 116561655005256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 972891882211803272) (lf 66527500755017) (lf 3522869))) (node (node (node (lf 927837191354318982) (lf 3473785) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686383) (lf 990909030104334484) (lf 111225344864161882050265136)) (node (node (lf 963870386419851398) (lf 125354526933016) (lf 963870386419851398) (lf 963870386419851398)) (lf 33539064504349) (lf 104576584825608357357961242) (lf 8255135803)) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (lf 680003) (lf 123710025113761) (lf 3244301)) (node (node (lf 10920940892388331913224) (lf 16107044943) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 5167947789) (lf 7181459499) (lf 3227975)))) (node (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 59926403964965) (lf 131956428636256) (lf 59926403964965) (lf 59926403964965)) (lf 1827023) (lf 59930162339885)) (node (node (lf 1812127763) (lf 11274616839) (lf 1812127763) (lf 1812127763)) (lf 12282405043) (lf 66526426882133) (lf 2023635)) (node (node (lf 1269787) (lf 138548935098396) (lf 1269787) (lf 1269787)) (lf 16980091061) (lf 123709890977949) (lf 1139548160517701820)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (lf 1026932878649893058) (lf 13134568226422340206628) (lf 3440927))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 139654889193596) (lf 4228259887) (lf 4228259887)) (lf 132506252353681) (lf 139104127393965)) (node (node (lf 46732801187861) (lf 14228185172) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 66526963769369) (lf 7986667575)) (node (node (lf 85837127663781805736230924) (lf 138549740404776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11732696719070832476190) (lf 9298154428528259072156) (lf 8523849825)) (node (node (lf 55528357404677) (lf 15302418532) (lf 55528357404677) (lf 55528357404677)) (lf 99135754527527676485877828) (lf 135255904018598) (lf 3309867))) (node (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (lf 8781505959783715651750) (lf 51132995510293) (lf 132507192058031)) (node (node (lf 30238650327059) (lf 85772107743256) (lf 30238650327059) (lf 30238650327059)) (lf 9076653868811560468630) (lf 119311307448473) (lf 16712122584)) (node (node (lf 6375858207) (lf 100067638165556) (lf 6375858207) (lf 6375858207)) (lf 9371806279240076607646) (lf 8265145767599913156766) (lf 3416479)) (node (node (lf 127005875314855) (lf 126457259802696) (lf 127005875314855) (lf 127005875314855)) (lf 1794253) (lf 62129454227529) (lf 3473719))) (node (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (lf 132503030833297) (lf 48934106488855) (lf 132507124990160)) (node (node (lf 10330320810210796666888) (lf 138548666662936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570860061) (lf 14832853147) (lf 16980598971)) (node (node (lf 53328528777241) (lf 13893025846) (lf 53328528777241) (lf 53328528777241)) (lf 1728707) (lf 123709622460577) (lf 3260687)) (node (node (lf 11342758024) (lf 123159530176596) (lf 11342758024) (lf 11342758024)) (lf 14027432133) (lf 15906726059) (lf 3457353))))) (node (node (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 32438613270563) (lf 138552693194836) (lf 32438613270563) (lf 32438613270563)) (lf 15906480325) (lf 62129722712165)) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (lf 8855234388183685070992) (lf 122610110881943) (lf 974947)) (node (node (lf 88520954929301) (lf 100066027552796) (lf 88520954929301) (lf 88520954929301)) (lf 12685107381) (lf 51133398294557) (lf 2072701)) (node (node (lf 10805829785) (lf 126456051843126) (lf 10805829785) (lf 10805829785)) (lf 55530236715013) (lf 1013430876934635680) (lf 3490067))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 136354743648356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 44535388905489) (lf 132507057873069)) (node (node (lf 29139004465171) (lf 12214255623) (lf 29139004465171) (lf 29139004465171)) (lf 11363464594523139899412) (lf 66526426882121) (lf 137455463973042)) (node (node (lf 10404368998033204142098) (lf 102265856147496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971885) (lf 123709890928797) (lf 115457101795695841518534718)) (node (node (lf 29139809902627) (lf 139650460008506) (lf 29139809902627) (lf 29139809902627)) (lf 98531217785703672605851654) (lf 1933541) (lf 3522851))) (node (node (node (lf 756688309946753158) (lf 3457383) (lf 756688309946753158) (lf 756688309946753158)) (lf 7449468967) (lf 6107603027) (lf 1957999)) (node (node (lf 117110136348821) (lf 15301640199) (lf 117110136348821) (lf 117110136348821)) (lf 11437512784544503578662) (lf 119311441764505) (lf 17114783975)) (node (node (lf 8117288054694580748428) (lf 13087637548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819292335) (lf 69825364451415) (lf 8389599329)) (node (node (lf 56627600613411) (lf 16643981379) (lf 56627600613411) (lf 56627600613411)) (lf 114912455598217) (lf 62129454243941) (lf 3309873))) (node (node (node (lf 9961593105864873607174) (lf 3506547) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672361) (lf 12544200349672429617172) (lf 9372026984762365821102)) (node (node (lf 100615985504407) (lf 10201096216) (lf 100615985504407) (lf 100615985504407)) (lf 7010609527555859234970) (lf 136903761928345) (lf 8389615723)) (node (node (lf 14966595743) (lf 116560312827956) (lf 14966595743) (lf 14966595743)) (lf 12752224416) (lf 53332690051105) (lf 3514795)) (node (node (lf 1384489) (lf 14227767375) (lf 1384489) (lf 1384489)) (lf 1925339) (lf 66528037642313) (lf 3440955)))) (node (node (node (node (lf 2483200005) (lf 3227987) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 126458199326806) (lf 102816082665643) (lf 102816082665643)) (lf 15906480269) (lf 68727060930661)) (node (node (lf 11879456905) (lf 3441023) (lf 11879456905) (lf 11879456905)) (lf 3557187619) (lf 9076798002144061571222) (lf 1007699)) (node (node (lf 119307817394313) (lf 109961632350236) (lf 119307817394313) (lf 119307817394313)) (lf 103916399665325) (lf 53332555767837) (lf 8389501021)) (node (node (lf 10805813393) (lf 139650191573046) (lf 10805813393) (lf 10805813393)) (lf 55531042021381) (lf 7181492323) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3318163) (lf 40133852209157) (lf 40133852209157)) (node (lf 130304812884109) (lf 138553901154406) (lf 130304812884109) (lf 130304812884109)) (lf 101553310987325458780586000) (lf 132507057823949)) (node (node (lf 29139004497941) (lf 1105987) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 66526963769429) (lf 8121147479)) (node (node (lf 119857371906203) (lf 116559507521576) (lf 119857371906203) (lf 119857371906203)) (lf 1564735) (lf 139103053717709) (lf 1148555360443678942)) (node (node (lf 29140078370853) (lf 1695939) (lf 29140078370853) (lf 29140078370853)) (lf 8486466157489704943750) (lf 57731273252903) (lf 3326247))) (node (node (node (lf 24740957921293) (lf 3195245) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 102157552558725185994768402) (lf 69826438291503)) (node (node (lf 116560313417877) (lf 16107233392) (lf 116560313417877) (lf 116560313417877)) (lf 93696104730988573316399126) (lf 136903762043081) (lf 16577781943)) (node (node (lf 1302559) (lf 117659287601196) (lf 1302559) (lf 1302559)) (lf 17114325151) (lf 123710025195735) (lf 3195139)) (node (node (lf 56628540137507) (lf 17046683715) (lf 56628540137507) (lf 56628540137507)) (lf 936859236700815496) (lf 66528037642343) (lf 3424565))) (node (node (node (lf 1302663) (lf 3408249) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 990910679573217476) (lf 62129856946225)) (node (node (lf 963857191877664902) (lf 116558433779736) (lf 963857191877664902) (lf 963857191877664902)) (lf 9224227823600260169882) (lf 6241869907) (lf 8523833435)) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (lf 1597507) (lf 123710025212113) (lf 3211529)) (node (node (lf 89464347790445215167578120) (lf 15034081376) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7315529805) (lf 1925227) (lf 3547567)))) (node (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 128655344124075) (lf 139652339056726) (lf 128655344124075) (lf 128655344124075)) (lf 909391) (lf 62129722466349)) (node (node (lf 14027202705) (lf 10201653272) (lf 14027202705) (lf 14027202705)) (lf 3691405331) (lf 1777753) (lf 679987)) (node (node (lf 972861642219094152) (lf 125354795368476) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100906021021) (lf 68725718491165) (lf 139105000063196)) (node (node (lf 15100813465) (lf 13893058618) (lf 15100813465) (lf 15100813465)) (lf 125908377215173) (lf 59930162520101) (lf 3277083))) (node (node (node (lf 40134926016521) (lf 3375461) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877965025420) (lf 139654083887216) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 132506252353737) (lf 132507057627309)) (node (node (lf 46732801155093) (lf 1105999) (lf 46732801155093) (lf 46732801155093)) (lf 12148162708) (lf 66526426865689) (lf 8523800631)) (node (node (lf 51129237069845) (lf 126455112319016) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705567) (lf 9298167940976811344076) (lf 1148553160883421374)) (node (node (lf 55528894308389) (lf 14362894422) (lf 55528894308389) (lf 55528894308389)) (lf 57729259986953) (lf 108203214782563847118569510) (lf 3522857))) (node (node (node (lf 9887797112474236461060) (lf 3309935) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819226791) (lf 1744981) (lf 140203907735787)) (node (node (lf 47830433718291) (lf 16912539772) (lf 47830433718291) (lf 47830433718291)) (lf 1107989974220161174) (lf 136904298930389) (lf 1693419988264484952)) (node (node (lf 6375596059) (lf 131952938975276) (lf 6375596059) (lf 6375596059)) (lf 140200551866527) (lf 140202833862815) (lf 3326211)) (node (node (lf 88859811120685952352403462) (lf 117661166649416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12175328519692063703106) (lf 66527500754985) (lf 3359031))) (node (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (lf 11879686313) (lf 990910679573102740) (lf 132507192107217)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 14967087323) (lf 17114833147)) (node (node (lf 18144022470681) (lf 12214362166) (lf 18144022470681) (lf 18144022470681)) (lf 811075) (lf 123709890961617) (lf 3162383)) (node (node (lf 97318121824393) (lf 16107823216) (lf 97318121824393) (lf 97318121824393)) (lf 7315628109) (lf 109412288176133265261609002) (lf 3260743)))) (node (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (node (lf 59927477755949) (lf 138553498501216) (lf 59927477755949) (lf 59927477755949)) (lf 1958095) (lf 68726792233005)) (node (node (lf 82814444134824463330082835) (lf 11275395112) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 48934106603545) (lf 2023603)) (node (node (lf 32437673631771) (lf 139648446742556) (lf 32437673631771) (lf 32437673631771)) (lf 12684992669) (lf 139103053766869) (lf 139104060407996)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 1026937276964839618) (lf 13134550210374361710628) (lf 3178785))) (node (node (node (lf 92919001391241) (lf 3506533) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 8265082710607389065360) (lf 9298240007368016167084)) (node (node (lf 46732801122309) (lf 14362001415) (lf 46732801122309) (lf 46732801122309)) (lf 34638307680279) (lf 66526426767385) (lf 17114800375)) (node (node (lf 121508719730843) (lf 139649252048936) (lf 121508719730843) (lf 121508719730843)) (lf 12819325111) (lf 9298167940976408625308) (lf 8523817073)) (node (node (lf 55528894275589) (lf 15435874371) (lf 55528894275589) (lf 55528894275589)) (lf 99135754527523827993837576) (lf 130857387475110) (lf 3440941))) (node (node (node (lf 112160656195725) (lf 3482023) (lf 112160656195725) (lf 112160656195725)) (lf 1450033) (lf 12544200349672429731908) (lf 140203907735727)) (node (node (lf 47832446984211) (lf 92369177608216) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 136903762026649) (lf 16712122584)) (node (node (lf 86441664369572614550798358) (lf 102266661453876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819341489) (lf 9371954918371161129118) (lf 3449251)) (node (node (lf 127005875364007) (lf 131954818023496) (lf 127005875364007) (lf 127005875364007)) (lf 1925325) (lf 62129454227497) (lf 3506487))) (node (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (lf 11879653521) (lf 103367511432038939215151174) (lf 132507124990128)) (node (node (lf 10330573015638421454868) (lf 139648178307096) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 33538661785629) (lf 14967070875) (lf 17114816747)) (node (node (lf 53328528744465) (lf 116560447045686) (lf 53328528744465) (lf 53328528744465)) (lf 1613893) (lf 1013431976714764496) (lf 3293455)) (node (node (lf 96768366002312) (lf 125358553464916) (lf 96768366002312) (lf 96768366002312)) (lf 14832771277) (lf 16846282987) (lf 3490121))))) (node (node (node (node (node (lf 1409359877) (lf 3440973) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 139652204838996) (lf 58827831877675) (lf 58827831877675)) (lf 13758931085) (lf 62129722712109)) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (lf 1466419) (lf 122609976533143) (lf 974931)) (node (node (lf 88520954929289) (lf 102265050841116) (lf 88520954929289) (lf 88520954929289)) (lf 12685107373) (lf 68725718605853) (lf 8389615709)) (node (node (lf 123705863954585) (lf 131953610063926) (lf 123705863954585) (lf 123705863954585)) (lf 55531042086981) (lf 6913040483) (lf 3211543))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 138553766936676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 62128917192777) (lf 139104127639781)) (node (node (lf 46731190509587) (lf 12214919222) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674136125476) (lf 48934106505241) (lf 2023543)) (node (node (lf 102815008792731) (lf 13087604776) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971869) (lf 139103322218701) (lf 140204578693311)) (node (node (lf 55528088969251) (lf 13422362691) (lf 55528088969251) (lf 55528088969251)) (lf 127008023060679) (lf 1876164) (lf 3211559))) (node (node (node (lf 900803498022609030) (lf 3506535) (lf 900803498022609030) (lf 900803498022609030)) (lf 7449600047) (lf 5704933395) (lf 62129856929895)) (node (node (lf 98966516727957) (lf 15301927012) (lf 98966516727957) (lf 98966516727957)) (lf 11437512784544503578646) (lf 123709622509769) (lf 17114783959)) (node (node (lf 8117414157133615939732) (lf 109962706092076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819292319) (lf 105784551419033653416149022) (lf 8389533793)) (node (node (lf 30239724216359) (lf 16644595832) (lf 30239724216359) (lf 30239724216359)) (lf 119311039013001) (lf 66527500755045) (lf 3326257))) (node (node (node (lf 1187975) (lf 3539315) (lf 1187975) (lf 1187975)) (lf 62125695639569) (lf 121510599237829) (lf 9372022478413690945710)) (node (node (lf 118208171548823) (lf 13087473688) (lf 118208171548823) (lf 118208171548823)) (lf 9224227824150620029098) (lf 8265118743802991411352) (lf 8389615707)) (node (node (lf 10671579287) (lf 117659824472116) (lf 10671579287) (lf 10671579287)) (lf 104466222547104) (lf 6510288977) (lf 3522821)) (node (node (lf 22542605918217) (lf 14228774996) (lf 22542605918217) (lf 22542605918217)) (lf 1053962173398220994) (lf 66528037642281) (lf 3211583)))) (node (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 131955757547606) (lf 129205167038635) (lf 129205167038635)) (lf 663631) (lf 62129722662989)) (node (node (lf 14026940553) (lf 3473791) (lf 14026940553) (lf 14026940553)) (lf 3557187603) (lf 9076770979996205891734) (lf 1007667)) (node (node (lf 720660063086346376) (lf 116558702215196) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021045) (lf 68725987057693) (lf 8389500989)) (node (node (lf 15100813469) (lf 12482797626) (lf 15100813469) (lf 15100813469)) (lf 97926090784102505085681668) (lf 6913024035) (lf 3408153))) (node (node (node (lf 40134925950981) (lf 3408225) (lf 40134925950981) (lf 40134925950981)) (node (lf 846773498580123788) (lf 139653412798566) (lf 846773498580123788) (lf 846773498580123788)) (lf 123709085556937) (lf 132507057823917)) (node (node (lf 46731190542357) (lf 1597575) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136010772) (lf 53332287332377) (lf 8121147447)) (node (node (lf 119859250970779) (lf 117659019165736) (lf 119859250970779) (lf 119859250970779)) (lf 34638576148527) (lf 121510330736797) (lf 1148555360443678910)) (node (node (lf 24741763391493) (lf 14227767363) (lf 24741763391493) (lf 24741763391493)) (lf 1646665) (lf 108203214782563847118798918) (lf 3375401))) (node (node (node (lf 24740957888517) (lf 3211631) (lf 24740957888517) (lf 24740957888517)) (lf 11745452199) (lf 14430150867) (lf 110621361578709332567638062)) (node (node (lf 1237015) (lf 16643981319) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 119311441666201) (lf 16577650871)) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (lf 105015911309487) (lf 140202833862875) (lf 3227907)) (node (node (lf 56628540203047) (lf 17047249022) (lf 56628540203047) (lf 56628540203047)) (lf 972888033719779464) (lf 62129454243913) (lf 3473717))) (node (node (node (lf 1433735) (lf 3424633) (lf 1433735) (lf 1433735)) (lf 11879702697) (lf 990910679573217428) (lf 7584211025)) (node (node (lf 963870386017198214) (lf 117657945423896) (lf 963870386017198214) (lf 963870386017198214)) (lf 1548349) (lf 6241869851) (lf 8523833403)) (node (node (lf 14966841503) (lf 138550545711156) (lf 14966841503) (lf 14966841503)) (lf 565315) (lf 123710025212065) (lf 3227913)) (node (node (lf 10920940888539839889416) (lf 15302516836) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 6241755205) (lf 7449976939) (lf 3178821)))) (node (node (node (node (lf 73735) (lf 3490133) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 125359358771296) (lf 1417261) (lf 1417261)) (lf 1712335) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 10469212167) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 53332287348821) (lf 13651140118577370775602)) (node (node (lf 972865490711134344) (lf 126454307012636) (lf 972865490711134344) (lf 972865490711134344)) (lf 12685058221) (lf 123709890978005) (lf 139105000063164)) (node (node (lf 15100813457) (lf 116560715481146) (lf 15100813457) (lf 15100813457)) (lf 125908377247941) (lf 59930430971973) (lf 3490077))) (node (node (node (lf 40134926082057) (lf 3391845) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (lf 123709085524113) (lf 139104127590605)) (node (node (lf 29139004465157) (lf 1695879) (lf 29139004465157) (lf 29139004465157)) (lf 103366241173652) (lf 66526963769417) (lf 7986798679)) (node (node (lf 85837127663781805736280084) (lf 131952670539816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216672815) (lf 8265136760400524181660) (lf 8523849849)) (node (node (lf 55528088969221) (lf 15033983072) (lf 55528088969221) (lf 55528088969221)) (lf 48933166948361) (lf 108203214782563297027211302) (lf 3195179))) (node (node (node (lf 9887797121270329483268) (lf 3375473) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 30238650343447) (lf 17046683655) (lf 30238650343447) (lf 30238650343447)) (lf 1107986125593821334) (lf 123709622493337) (lf 16712122584)) (node (node (lf 4228112407) (lf 138550008840236) (lf 4228112407) (lf 4228112407)) (lf 140200551833775) (lf 140202699612375) (lf 3350935)) (node (node (lf 100617059377319) (lf 123158724870216) (lf 100617059377319) (lf 100617059377319)) (lf 1695949) (lf 57731273269289) (lf 3408183))) (node (node (node (lf 1140957193) (lf 3539321) (lf 1140957193) (lf 1140957193)) (lf 11879686289) (lf 1761367) (lf 132507192107185)) (node (node (lf 18143619768341) (lf 131951596797976) (lf 18143619768341) (lf 18143619768341)) (lf 33539064438813) (lf 14832853203) (lf 16980599019)) (node (node (lf 53328528793629) (lf 13087719478) (lf 53328528793629) (lf 53328528793629)) (lf 1614019) (lf 123709890961569) (lf 3211535)) (node (node (lf 96768366002312) (lf 17047347326) (lf 96768366002312) (lf 96768366002312)) (lf 7315496973) (lf 16040960235) (lf 3342663)))) (node (node (node (node (lf 1122439) (lf 3473751) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 139653010145376) (lf 59926403915789) (lf 59926403915789)) (lf 1712209) (lf 110016824881924623630434348)) (node (node (lf 1220629) (lf 11543830572) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 53332287348809) (lf 2056403)) (node (node (lf 32437539397651) (lf 94569274638376) (lf 32437539397651) (lf 32437539397651)) (lf 16980091053) (lf 139103053766813) (lf 2089087)) (node (node (lf 6644129827) (lf 126456320278586) (lf 6644129827) (lf 6644129827)) (lf 1630279) (lf 13134568224772871192612) (lf 3277089))) (node (node (node (lf 110511187435657) (lf 3539301) (lf 110511187435657) (lf 110511187435657)) (lf 3154468903) (lf 8855378520966094717072) (lf 8855504637150434525356)) (node (node (lf 99516339658901) (lf 14362402902) (lf 99516339658901) (lf 99516339658901)) (lf 30239992635415) (lf 123709622509781) (lf 16712130791)) (node (node (lf 121508719730837) (lf 98967589650476) (lf 121508719730837) (lf 121508719730837)) (lf 12819325103) (lf 1826911) (lf 8523817057)) (node (node (lf 1368103) (lf 15436636262) (lf 1368103) (lf 1368103)) (lf 99135754527527676485877768) (lf 135255433986214) (lf 3457325))) (node (node (node (lf 112161729937549) (lf 3359091) (lf 112161729937549) (lf 112161729937549)) (lf 26941189365801) (lf 12544200349672429731860) (lf 140203773485287)) (node (node (lf 47832447049751) (lf 98966247473176) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124558541550665770) (lf 136904298930377) (lf 2040024)) (node (node (lf 10805829787) (lf 12080144436) (lf 10805829787) (lf 10805829787)) (lf 12819341473) (lf 9371950412022486253726) (lf 3457285)) (node (node (lf 819750800968704134) (lf 136352864600136) (lf 819750800968704134) (lf 819750800968704134)) (lf 1794255) (lf 66527500738633) (lf 3522871))) (node (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (lf 16174686377) (lf 103367511432038939215151126) (lf 1085498367919390896)) (node (node (lf 10330573011789929414664) (lf 92369446043676) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 68723570810925) (lf 9224371956933029675162) (lf 17114816731)) (node (node (lf 10625756950164884652048) (lf 117659958689846) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 55530505183301) (lf 1013431976714764448) (lf 3326223)) (node (node (lf 11812544648) (lf 126458065109076) (lf 11812544648) (lf 11812544648)) (lf 15906513101) (lf 16040943787) (lf 3195211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28f623f8695058d 0x28fe0e7864b0b61 0x26744cb838108b9 0x63c1b34a419326) (w 0x1bfc1f34a43863a 0x10ec3414a458dfa 0x292618b82b0948f 0x21b4525c8810f95)) (q (w 0x293e440886c949b 0x1d5c3aa4a5190fe 0x1d743e647558002 0x29561f2853a94a7) (w 0x1c5252bc31b0e2d 0x21a44004a598a46 0x296e00083d50e9e 0x18ac2d24a5d870e))) (q (q (w 0x2986440881094bf 0xb1a531c4030b45 0xa241544a65819e 0x114e229849294cf) (w 0x20ea534c2ef0e2d 0x29b63e78a6b90ba 0x1d443a74a6f8b36 0x47c3b9874f8002)) (q (w 0x15e09d813700ae 0x1943a6887b0eed 0x23c34147518002 0xa538c28103fe) (w 0x1f52539c8b31352 0x222c4204a759116 0x16c453cc83514ef 0x161c0d881cb0b36)))) (q (q (q (w 0xf40ff4a7b8d72 0x29fe53a886a94fb 0x1b6a540c43b0b01 0x220443f4a8389ba) (w 0x2a1614582a890ff 0x220a543c765102d 0x1c441548a8994a6 0x110c34b4a8b8516)) (q (w 0x2a3e0da82a6951b 0x1b62548c09f0565 0x18bc2d24a938d7a 0x9fc53e8072952b) (w 0x1da443b4a97869a 0x7e254cc7d30daa 0x180c38841f9837e 0x6240cb80729537))) (q (q (w 0x2a7e0c68072953b 0xbfc550c1b9054d 0x2a960d682a69547 0x1d5e03287570efd) (w 0x1a4c164477f8fee 0x1daa553c6b90b62 0x19401d877510f2 0x2aa633b85a48ed7)) (q (w 0x2752555c85f0d2d 0x2a1c3e84aad8936 0x1f2c440878e955f 0x1222559c0ff1563) (w 0x1da43e94ab5889e 0x2ae625489d4956f 0x2aee294851b07cd 0x1c5a55ec1cb0b61))))) (q (q (q (q (w 0x76c2df4abf8c06 0x2b0e43887d89583 0x21aa562c44f0919 0x21c44374ac794ee) (w 0x2b2e14d82d49593 0x2222566c29b0561 0x1da43ef48899116 0x2b3e36086dc8fbf)) (q (w 0xc6c15c4ad189a2 0x1b7256ac0c315a7 0xc3c1584ad78d86 0x2b6e227848e95b3) (w 0x1b62418c8331061 0x1bd438b4add8d7e 0x2b86298871895bf 0x1b62571c6bf0dad))) (q (q (w 0x2b9e15a8ae58d3a 0xf543bb887b0ffd 0x222c3c64ae980ca 0x130c36d4aeb8faa) (w 0x1a741594aed8d82 0x29d43d74aef8186 0x2bce13f868095e3 0x29cc27284cf1421)) (q (w 0x30c26d811495eb 0x2be613f81fc95ef 0x161257dc1951261 0x65408b4afd832a) (w 0x285a580c4e115ff 0x22a40014b03832a 0x21c441c4b059322 0x2c1e21a85849073)))) (q (q (q (w 0x279e45d89e700e5 0xac2584c4e50dbd 0x22740014b0b853a 0x29844364b0d924e) (w 0x7da588c461161f 0xe542d34b1384ea 0x1ede43d87b6962b 0x255258bc86d0da9)) (q (w 0x1b5258cc27504fe 0x271c0014b1b961e 0x270c00149c791a2 0x2c7e13f8b1d919a) (w 0x1192590c31b0565 0x16fa591c50d095a 0x144c3884b25874e 0x1b1c2464b278602))) (q (q (w 0x2cae21a86829653 0x1182596c62f04f2 0x6540884b2f8886 0x2cc631987168223) (w 0x169a599c31b0561 0xd0c1744b3586ee 0x12b458d8b22966f 0x2c8e44088369637)) (q (w 0x2ce644f89450005 0x20da59dc26f00e5 0x21743df4a4f949e 0x1e663b487988f7f) (w 0x7f259ec7610f9d 0x43a59fc26f03ae 0x8c0fd4b41819a 0x2d0e1a282d083f7)))))) (q (q (q (q (q (w 0x1ca5a2c6bf0b75 0x2d261258b4782c6 0xd145a5c69d05b1 0x2d360eb8b439686) (w 0x2d3e41d885d1029 0x16721a0c34100e5 0x1b243974b5194da 0x9c0ff4b538692)) (q (w 0x654271811696ab 0x161c2e3859c96af 0x2d6e14482aa96b3 0x20fc5aecab70555) (w 0x2254473800296bf 0x221642e888496c3 0xb545b1c69905d1 0x2cd659a800296cb))) (q (q (w 0xa5b3ca790b65 0x1b2c247496192c2 0x1d844394b69874e 0x1fd642987f496d7) (w 0x1c525b6c6c50e61 0x19643974b6f8dea 0x2dce27186de96e3 0xac25bac65d00e5)) (q (w 0x100c38a4b77864a 0xd6416a4b79880a 0x140438a4b7b8d92 0x2dfe319871c96fb) (w 0xe545c0c62b0b51 0x2e162a884909707 0x7f25c3caaf0559 0x22ec0014b8984e2)))) (q (q (q (w 0x2e2e55784609177 0xb525c6c1d700e5 0xd340394b8f867a 0x2e4e1b28b918696) (w 0xa5cac8c30005 0x13842c24b979132 0x228c4b04b99886a 0x2e5e4858b9692c3)) (q (w 0x1c6245dc9b11175 0x2e6e29889b18642 0x1bdc5cec6f907cd 0x230c4db8002973f) (w 0x2e8e37a87189743 0x1c625d2c18b021d 0xcfc1a04ba7862a 0x14c4227846e8683))) (q (q (w 0x25dc0014ba98182 0x2eb634f848c9757 0x1cc25d7c12700e5 0xa5d8c5510d8e) (w 0x1d943cb49ad935a 0x1e5e2aa87308ecb 0xf521a7c34f05cd 0x180c2d147ff8ffe)) (q (w 0x2ed612a81fc9767 0x248a1a7c20d069d 0xccc1634bb78512 0x21c44094bb98d6a) (w 0x7f25ddc8831027 0x1a025dec257049a 0xa9a5dfc65d04e2 0x1bbc16f4bc194da))))) (q (q (q (q (w 0x2f16221847e9787 0x1c6431186311739 0x21ec3a64b9d8e3a 0x73c0e68750978f) (w 0x2f2616382c501ba 0x1ca5e5c5870b35 0x1ca5e6c091049a 0x9cc0394bcf8872)) (q (w 0x2f4e3418bd18506 0x1bd45b84bd58aa6 0x2f5e02181fe96e3 0x18842d14bd984fe) (w 0x9c6138807297b7 0x1ca5eec54f0e59 0x188c33d4bdf81ca 0xd342aa873497c3))) (q (q (w 0x1964362868117a2 0x1b24077817097c7 0xd342c0873109f6 0xea2077c54f0312) (w 0x29142dc872d0aa2 0x1c625f2c6590d8a 0xc6c56f4be78636 0x2fae228847297d3)) (q (w 0x5945f6c09100e5 0x1dec42987e897df 0x5a433187328fd3 0x1b1417382e9041e) (w 0x2c2a5f8c7010d3a 0x9f41b44bf3860a 0x13ec0964bf58322 0x2fe617f82a697ef)))) (q (q (q (w 0x2fee14f833d05d1 0xaba5fec88b1035 0x14745f54bff816a 0x300652682a697d7) (w 0x2e7438b8403173d 0x72c2eb81ee973b 0x300e0e581ea973f 0x6c1644c058b96)) (q (w 0xd3454f4c078032 0x2a7e18e836306d6 0x302635c81cb0589 0x2c92605c6bf1649) (w 0xa2c5524b258d96 0x1d1451c4c0d85e2 0x303e26584d1143e 0x3046388868b0b35))) (q (q (w 0x1d743b088831076 0x1e423aec7cd0f9e 0x304e43a87919066 0xa60ac167025d) (w 0xb1260bc9cf11b2 0x8d260cc1c7065e 0x6bc0f94c1b80b6 0x307e31d871c983b)) (q (w 0x7da610c27f0d05 0x1bd460b4107820e 0x30962e986d49847 0x1182613c6ab0962) (w 0xc7c38e4c29816a 0x30b601b81029857 0x3a416a4c2f82f6 0x30ce1c084649863))))))) (q (q (q (q (q (q (w 0x1b5a61ac381165d 0x12ac6194c37899a 0x167434884609873 0x161c308859a9877) (w 0x30fe2868c38987b 0x176c2d04c418176 0x159407e4c438702 0x311627286dc8acb)) (q (w 0x217a623c0e9091d 0x1184546880f1116 0x2a362c384430d6e 0x1ec2624c5870b31) (w 0x20dc61d4c4b9646 0x20041ea48379022 0x16745a784609003 0x21b436a86850d0e))) (q (q (w 0x30ba3adc8370eb6 0x2c3c22f4837815e 0x1ab42218b0f8daa 0xffc1fe871c989b) (w 0x314634c86d8989f 0x1b52629c1db05a5 0x1d843d94c5594fe 0x2dae5b587b28ec3)) (q (w 0x1b5262bc169025d 0x29b41564c019802 0xc6c06182b298b3 0x31762c385ae98b7) (w 0x1a0c51a4c5f8742 0x318e558810298c3 0xa9614581b5054a 0x1e4a3bbc77700c9)))) (q (q (q (w 0x12e461747698ed2 0x20ee442883a8f27 0x221613b826b00e5 0xb1a617c3a10b65) (w 0x1b6a632c0d90d76 0x2eec22f4c678992 0x2cf43d94bbb8e22 0x2cf634a845e8f67)) (q (w 0x1f2c4088c698556 0x2ece1be8bb298d7 0xb5a624c3811891 0xbd45424c6d837e) (w 0x31be0da8b5a950b 0x31c606b80d30ea1 0x117a639c28917f1 0x142c22f4c758d1a))) (q (q (w 0x16342c78a5a98ef 0xf3e02183ce98f3 0xe042308b4f0b31 0x166a63dc4430932) (w 0x1a3c34987111076 0x31fe34c82d298fb 0xae2640c0b50205 0x1a8c2384c838632)) (q (w 0x1a8c15b4c85856a 0xb5412a8b46990f 0x10a41df4b4785ae 0x322e28e84fe9913) (w 0xb22646c69b08d9 0x2ac41544c8f8512 0x312c2cd4c918206 0x324e2c385cb180a))))) (q (q (q (q (w 0x7ca64ac21305d9 0x3ea64bc1b50bba 0xf5264cc2a91562 0x2b46484805900a) (w 0x176205805c9923 0xaa464dcaaf08bd 0x327e53b87ae993b 0x1b62650c27506c5)) (q (w 0x1aec4c64ca38d86 0x4240224ca5942a 0x180c63040458116 0x42637487110e86) (w 0x1a64630c6310e29 0x1b1432c85b8994f 0x1dbe434876e9953 0x3fa655c0cf0901))) (q (q (w 0x3cc08b4cad81b2 0x21e43a58000995f 0x11242a0847c8e97 0xa0402081fc9963) (w 0x32ce2ff82128083 0x1194013837d07a5 0x20cc3c788171902 0x2d43e587d11102)) (q (w 0x1e5a1e9c58302e6 0x1cc1a087010d92 0x2274492893d1246 0x9fc1418273083a) (w 0x2912640c6830cf6 0x260a65ac7011322 0x1ca65bc6c90b4a 0xd0c1a688a99152)))) (q (q (q (w 0x32dc39687310cba 0x9fc1b44cb5996a 0x23644d2893d0682 0x15e4219856d196a) (w 0x320664084170876 0x15440678bc5141d 0x1b2439882d50a7e 0x261c51a833d0e02)) (q (w 0x206c39b8c811342 0x180c309880f1116 0x6e40d68bbb08be 0x1a2434786950512) (w 0xaa41578a85050e 0x283a640c2ff0a02 0x15442aa88bf17a6 0x24ba5e9c41b0ada))) (q (q (w 0x2f8c13f8a0d0baa 0x32d64f488bf0d06 0x27542e98ca91419 0x27a465a84350752) (w 0x1cb24f4c9b5117e 0xde41d58a450cb2 0x15d424684890042 0x1b1c20b84350866)) (q (w 0x27642eb8a20996b 0x160c26385a31266 0x942494cb7953a 0x107432c8cb70042) (w 0x1a0c33d827f04e6 0x27a64f486c7196a 0xf4e25a84c707a5 0x288c65ac37d0b45)))))) (q (q (q (q (q (w 0x27a61be8bd313d2 0x12325e9c43507a5 0x1b2c06786830aea 0x24f451780ff04fe) (w 0x278c2f585d30772 0x1104232878f17a6 0x220443686870daa 0x117c2218a150f96)) (q (w 0x2d43e88833102e 0x2f52517c4b50a02 0x28d450a8a2f0ada 0x18644f489f711b2) (w 0x1c443a187370c06 0x1a1c34684430daa 0x205c232845f0882 0x21c4419886d1106))) (q (q (w 0x1f2c3e687d11102 0x12d417f85011902 0x1a1c64e49e9816a 0xff43414a2f8d12) (w 0x155c2ac853517a2 0x24c42ea8a1897a7 0x1a0c33d827f0cb2 0x10e461389d697ab)) (q (w 0xd3432c80731432 0x2914398872d0696 0x1b1c5e98bd507fa 0x110c3888a090c06) (w 0x205c36a845f0d1a 0x21c4419886d1106 0x1f2c3e687d11102 0x230c4db84550e0a)))) (q (q (q (w 0x140439b8a1f13da 0xc240b68198936f 0x1cc453882d506d2 0x180c364827f06c6) (w 0x2604498833d0e02 0xa240d6899b1776 0x2a14143868f0d2a 0x287c4db82a9055e)) (q (w 0x1d143a18a1b0e6e 0x27a428082ff145e 0x26de07a84b5016a 0x14e629e83db0a71) (w 0x14f6039865d0cf9 0x14d24f4c9b50005 0x288a1ecc3d907c2 0x1202309c6190c26))) (q (q (w 0x1d145d04a718886 0x107420b868097a7 0xda41a58a9697ab 0x32de13f8a9797aa) (w 0x32e6010801f021d 0x9fc1b5813f196e 0x32ee31085a4996f 0x32e252ac3dd14a9)) (q (w 0xd341958073027e 0xda41b583430696 0x2ec2588c4c9973 0x23bc2e9851b11b6) (w 0x195436388f507ce 0x2e4439987310cb2 0x239c44a88e9148a 0x15e4219856d1972))))) (q (q (q (q (w 0xa8c20b843b086a 0x32f613f85010e0a 0x1a0c20480ef07cd 0x3be13f87310d8e) (w 0x1c0452285290655 0x1cc1b380ef197f 0x9fc32e8655153a 0x1cd434c873281df)) (q (w 0x1ca077c0ef0e67 0x3be0778555177e 0x1a04204865507cd 0x239c39ac4f50d06) (w 0x32541954bbf91d6 0x1cc428d84fb0d3a 0x1a0c2048a4507ce 0x65c1b387330caa))) (q (q (w 0x85c15180ef00d6 0x23ac44a88e704fe 0x1f4c05d8c8081df 0x221c28d87ed11b6) (w 0x102432a871107ce 0x125434186810c06 0x238c54e86e90b06 0x2efc07783430696)) (q (w 0x1c14473889511d6 0x32f413f82ff0a02 0xf404b40ef842e 0xd0c65b832a910f) (w 0x3bc0ca836906d6 0x85c38282a304fe 0x27d2077cbd3136e 0x221c65c8bbf8e86)))) (q (q (q (w 0xdac1a1832b0282 0x1c14151819506d2 0x155445f8072992b 0x126c2c1841b0aa2) (w 0x7c08b4cb7892a 0x15540398cbd8042 0x2332660c5830836 0x2db43314cc38e86)) (q (w 0x1ccc1958a550e02 0x2db63a189c294ab 0x3316399865f07ce 0x1204663cbfd10d5) (w 0x28ac22183a1184e 0x33263a189dd141e 0x5c2665c743130d 0x1cc43538cc9019e))) (q (q (w 0x4f466286630bfa 0x1ccc52a85290a36 0xa8c5c8807306ca 0x2efc10b84550e0a) (w 0x13842b584cb1986 0x9f41378cb71982 0x2f4c10b8195192a 0x1d0c47b413d81de)) (q (w 0x3bc4db813d02e3 0x32565c88730827b 0x2c0401080e700e5 0x32e421f826f0086) (w 0x2c061fe8579082e 0x4641a1813f0655 0x9f401e8bf506d6 0x2c062ba85791602)))))))) (q (q (q (q (q (q (q (w 0x283a52ac13f14a9 0x295408c4cc38e86 0x2e44137804306ca 0xff420b8cb9087e) (w 0x1a401e8cae94ab 0x1c141518cbd14aa 0x1c141518b01042e 0x15b42ba8579042e)) (q (w 0x26dc22a813d02e2 0x45a077c0ef17a6 0xd64039413d81d2 0x76c331417186ae) (w 0x107435085fd05a6 0xd5e36487330e62 0xd5c2b6856b1981 0x2fd41b4827f04de))) (q (q (w 0x2cea1abc1950692 0x15541b485fd84fa 0x2a741b24a558ade 0xb4c29481d70656) (w 0x1cc43508701148a 0x2254475834914aa 0x3bc364835711ce 0x26dc10b87050546)) (q (w 0x2ec46d40ef97a6 0xf9c2ea8529189a 0x1cbc32c865511ea 0x23dc5e88367197e) (w 0x1554477849b0e86 0xa8c2b7855109ea 0x239c10b85010e0a 0x23ca1abc8eb112a)))) (q (q (q (w 0x220c38886190b46 0x102460687cd10e2 0x1c0452288e30806 0xd241ab87310dc2) (w 0x140447388dd11d6 0x3bc5e989b705fe 0x4fc06643578d92 0x934660808d0232)) (q (w 0x1cc4397856d0ad6 0x6541b283690d92 0x2f445b648e78692 0x1c141518cbf115e) (w 0x106c3994a55842e 0xb540728a55083a 0xda41b288e70d42 0x115415181950692))) (q (q (w 0xd5e5e983570d92 0x239e00f802507a1 0x13842c1855517a2 0x17ac4594a55832a) (w 0x15543994b01913a 0x2c0459dcbd11722 0x2db6340828314aa 0x160c2f584e113a1)) (q (w 0x6545b6841b1256 0x32be5c8873296db 0x10ec21a856d1602 0x276a5b6cb6d082e) (w 0x24d265cc9290baa 0x32fe2f58cbd984e 0x33061bb83790791 0x1a0c27a840907ce))))) (q (q (q (q (w 0x10d42708a550b06 0x195432c8cbf1972 0x32fe0ca8b6d083a 0x23a447a843517c5) (w 0x225447585eb0baa 0x1ba44c848eb91ba 0xf9c1b387110612 0x1cac30184090a76)) (q (w 0x29542c1868309ea 0x1404382843509c2 0x264632a841d032a 0x32e42f585d31269) (w 0x21bc43888831322 0x23ac5b68cbf0cb2 0x2aec47f48eb88aa 0x14a41f34b6d924e))) (q (q (w 0x1c0418482e90252 0xa1c4bb89050686 0x30345528c7312e6 0x32e617f8b6d035a) (w 0xabc15481ad176d 0x2ede17f8cb90176 0x261265cccbd1251 0x12c461386d50d5e)) (q (w 0x27543638b84997b 0xb2424a849b019e 0xa240e583ab0daa 0x25e44ed89a90d5e) (w 0x21b465c8cbd1166 0x1f2c44588810faa 0x107432a8bb70f92 0x122434f872c970b)))) (q (q (q (w 0x126c4ea86c70aa2 0x1abc1d586d5092a 0x274445989791352 0xa2455249d1997a) (w 0x32e64948979176f 0x32be21d856d195d 0x24cc3108cbd8cf6 0x2a8c495889d16da)) (q (w 0x1cca551c2ff154a 0x180c1a1867b0ada 0xa24145871112e6 0xbfc2808aa30d1e) (w 0x32e42588c810176 0x21c43f688830fa6 0x2e144e8886f10ee 0x2f924e8c2ff11d6))) (q (q (w 0xde420c8be30866 0x1b142dd8ca90046 0x32bc5f14aa38cb2 0x942e04b6d8cb2) (w 0x6b44994b858046 0x1d741534be58372 0x2a8c4e84c8198fa 0x2db420c8ca893a3)) (q (w 0x2e163628659170a 0x1ccc657c32d1811 0x106c4bd892b13e2 0x300c47a49f1883a) (w 0x97452a88dd11c2 0x32bc1b44c03886a 0x225447088f5153a 0x1a0432e899111ba)))))) (q (q (q (q (q (w 0x23d64f884351806 0x55c03e825f0efd 0x7bc1b884110746 0x30242da82c903d6) (w 0x1b5424d8c070396 0x220c47a49918d5e 0x220443887d50f62 0x1f243e587cd1116)) (q (w 0xbfc4758455054e 0x3bc1ab89d1170a 0x160a47acbd3136e 0x2bec2708a550e6a) (w 0x6b449588dd124e 0x241239ac4350ac2 0x31341b380bb0612 0x15544bf8bd10936))) (q (q (w 0x13841a185830aa2 0x25ec4538973032a 0x23d4144828b11c2 0x23ac4e884350e6a) (w 0x3bc4db82ff0a02 0xf2239acbd306ae 0x11f422e839f06fa 0x14fc2a88a0f0936)) (q (w 0x17544c848eb8b06 0x1cc432286c51456 0x1384475856d0e66 0x6b43578501075e) (w 0x222c420881b0faa 0x220443687b10f92 0x1f4441988170f96 0x30023eac289154a)))) (q (q (q (w 0x3252420c5eb0962 0x160c1fe8437148a 0x1f5247ac6c70aa2 0xff421b8a451722) (w 0x23d4507844311d6 0x65442089dd09c2 0x23dc4fa89c3119a 0x20cc40d88170e86)) (q (w 0x2a943e487d11116 0x1abc17f8501035a 0x1d0c49b47d58512 0xd5c39a8ccb0faa) (w 0x3be4db8bd301de 0xd5e1a3834500e5 0x1cd620183fd0791 0x13de27b84f50911))) (q (q (w 0x2c723eac16b00e5 0x65429c481b8e86 0xf645ca48eb8316 0x10242fb83e687b3) (w 0xaba493c6810d06 0x110c24d809f1936 0x5b40d68a150226 0x9fc5e8893d0aa6)) (q (w 0x249c0ca88d913ee 0x138421a858309ea 0x27dc4e788fd032a 0x14043a28737143e) (w 0x3a4089492b85fe 0x28544c6809f181e 0x65435686af145e 0x264639b8745143e))))) (q (q (q (q (w 0xd9405d83091239 0x2694440833d18d6 0xa24145886d131a 0x17ac4c888410daa) (w 0x287c0ca82ff035a 0x210625887370e8a 0x1cc0a0843b110d 0xcf41a283470656)) (q (w 0x2a6a0a0c27f032a 0x964438867d1106 0x5ac163835b0fb2 0x15d43748113019e) (w 0xc2409f8927134a 0x273c4fb85010a36 0x6541b4832d06d6 0x29f41a0413f931a))) (q (q (w 0xda40a0813f0656 0x23640ca827f06d6 0x1abc144870513ee 0xdac1b48141131a) (w 0x654420893d04fe 0x27dc46c88fd13c6 0xa8c3a28737143e 0xbfc10b85010e0a)) (q (w 0x3945c6413f9256 0xa0a0c2d505a6 0x229c5d547d9937e 0x24ae28d89269083) (w 0x169a4c8c44308bd 0x4fc40d49bf86fa 0x1672077c0ef136e 0x7aa09fc69108ae)))) (q (q (q (w 0x26de15584578f66 0xd9a4e8c32d14c9 0x2e4429e831d0306 0x10e429c88c3143e) (w 0x18bc3418bd5165a 0x2eb4398453d84f2 0x1b1c2a884c713e3 0x23dc47588f494ab)) (q (w 0x125424d84b5141e 0x23344e189f508aa 0xf4c18082a894cb 0x63c47b8919016a) (w 0x154426388f5032a 0x1cdc51a82890a02 0x270c4fa87451436 0xd9a1e9c743119a))) (q (q (w 0x2a6e5c8807304d6 0x1d1439b853d1035 0x1a5a57dc70508aa 0xaac15485930e12) (w 0x222c419885f0fa2 0x313422f880f102e 0x164e22182890d5e 0xbac1358277175d)) (q (w 0xc741a1820f1486 0x17840da8c00841f 0x217e14486af0e13 0x217c49b8b1906d5) (w 0xf9c10789a105ea 0x146c18e818f148a 0x3bc05d89190a52 0x1d1450d8737146a))))))) (q (q (q (q (q (q (w 0x1d0c46689c313ea 0x23d42bc83d2841f 0x83c2c98a0f098e 0x270c4668a2314ca) (w 0x1c1451a8a1b13ea 0x1cdc3a187450a02 0x1974399420f95f6 0x15bc0cb8a9d1722)) (q (w 0x1a342cb871087a7 0x205c36a845f08ca 0x21c4419886d1106 0x1f2c3e687d11102) (w 0x15e614486af0552 0x15e22cbc4c711e9 0x24422bcc3010176 0x19fa47ac4351256))) (q (q (w 0x249a495c6550c4a 0x138446d4a65886a 0x299427a851b0b06 0x165c47a8593016a) (w 0xf4c2808579086a 0x85402c822e8b27 0x290c1a1834b1722 0x24ac2c9890b063a)) (q (w 0x14042bc8279086a 0x164e13c8bd4842b 0x8544578abb1131 0x24ac28085790b26) (w 0x327210ac279086a 0x245447ac3010176 0x165c50584431576 0x26ec46389ef07a6)))) (q (q (q (w 0x2bec1448501042a 0x85613c84351256 0xf4c2c184f5124d 0x32da485c279086a) (w 0x19c037889511d6 0x26d24f7c4b508aa 0xf4c48585830aa2 0x4c429d490b886a)) (q (w 0x126c4f7890a936b 0x164c21a8215092a 0x12d447e42158e0a 0x160c48e81950af2) (w 0x1cdc28084f50a36 0x10d413c89269217 0x12542bc49cf939e 0x273c28d890b123a))) (q (q (w 0x10d42c982151452 0x85657d87370a02 0x230c340865d153d 0x1cdc50f827913da) (w 0x1c1422a85390e8a 0x1ccc0c18b749217 0x14d45c884f506ce 0xc7448583fd0872)) (q (w 0x14e446189ed143e 0x1c141078279042a 0x83e39b874508aa 0x8564a48945124d) (w 0x195410a82831675 0x227c4a2851b1576 0x240210ac4351292 0x110c24d821511ea))))) (q (q (q (q (w 0x25541e98597129a 0x251444f8949129e 0x1404144820f12b2 0x1cdc3a1874501de) (w 0x26142e386d4841f 0x2044440886d17c6 0x110c24d80bb08be 0x2aec4bf89050d5a)) (q (w 0x10d449589830b2e 0x260413c853d07a6 0x26344bb88a712f6 0x1cdc1078941130e) (w 0x115438287450e86 0x1a02107c0ef0a02 0xd0c1b342158cb2 0xa2cbc3070a6b))) (q (q (w 0xddc1ce43e187c2 0x102c02c853a873b 0x330449348f5812e 0x1ab4357897e9217) (w 0x13e427d82e8924f 0x273e1448c0892f7 0x25424f6ccb508c9 0x1a8417249ef836a)) (q (w 0xe9c65442e585d6 0x1dee429877a85d7 0x1fa619d87e900c9 0x160a429c26104ce) (w 0x10dc01f88f509ea 0x14ea47ac4e111d6 0x12421ebc3d707be 0x1e5a1efc48b0d36)))) (q (q (q (w 0xd6a245c70117e2 0x1e72248c06b00d2 0x1e76032877510f2 0xf6250fc6590cf9) (w 0xf6622a87050e8a 0xba434e8cb30e5d 0x9cc5e8812705ca 0x299638083430612)) (q (w 0x19fa54fc13f08b9 0x122c54d4afb8c06 0x2c661a183070917 0x18bc419881713d9) (w 0xd0c60b49ed8fa2 0x28d259dca43165b 0x9ac13b88cd1632 0x2cee0c78b3b04f2))) (q (q (w 0x106c4fb83430e65 0xdaa4fbcb3b083a 0x169259dc31d031e 0x217c3998a230bee) (w 0xbd455d8b910aaa 0x270c51a89371536 0x9d413b89a1119a 0xc740c78b3b04f2)) (q (w 0x2e424fbc4b113ee 0x9e44958a430876 0x261c4c68a439576 0x278a4bbc977114e) (w 0x22cc4d489dd1486 0x1c424bbc97713ee 0x164c4fa49a994a2 0x27b4514459392ee)))))) (q (q (q (q (q (w 0xc0405d85790552 0x25de2588289123a 0x1a744bd812d05d1 0xd9c2b781890e62) (w 0x14044bb83430e02 0x1a7417342e9860e 0x15bc54e8731041a 0x28d41a1870106ce)) (q (w 0x14d24f6c307119a 0xba445989e307a6 0x1c1422a83d713da 0x2a7458c42e9860e) (w 0x9ac13b88cd146a 0x11541eb82e904f2 0xbd448342e98e0a 0x1ba452049078602))) (q (q (w 0x220c40887110d1a 0x21bc43688711102 0x177c5b68a2090df 0x18bc43786d5184e) (w 0x12c428084550c06 0x27d65238b9093db 0xda24fbc86d184d 0x1abc1e989ed13ea)) (q (w 0x11541eb890704f2 0x27dc46449ed8e0a 0xaa43e58aa31102 0x25dc4f688990176) (w 0x29cc48382890a02 0x2ecc232489985d2 0x20cc44188170e22 0x288c3e687d110e2)))) (q (q (q (w 0x12c405d85790552 0x26844ee89190dd2 0xa2417489071132 0x2db44c242e98a02) (w 0x1f2c440886d184e 0x25cc14588a70552 0x9e418080bb0b2e 0x261c4c6890507a6)) (q (w 0xf5c1748979114e 0x1c143a187370b26 0xba61ec820f08aa 0xf4e1848a650a69) (w 0x227c1e9873712b1 0xf644aa8949031e 0x1b521e9c0ef05d2 0x254443785358bbe))) (q (q (w 0x32f44a386030c42 0xbd439b89590caa 0x11544aa83d31286 0x2504357889f0a02) (w 0x2aec10789470962 0x3bc1748949128a 0x254a1e9c74307b2 0x1f2c551888113ee)) (q (w 0x1d0c154895912aa 0x240418080bb0e6e 0x25044a3828907a6 0x3bc10783d905d2) (w 0xba60da8a22841f 0x17021e9c2791835 0x1cdc51a45798cb2 0x17064ca88a88b27))))) (q (q (q (q (w 0xd5a40bc73711b1 0x21be1a48817177e 0xa7c010802305a1 0x1e5a44cc5c100e6) (w 0x1cba3cbc6c9148a 0x1e5c51a48a98e02 0x233403989c30e6e 0x2efc29487978e86)) (q (w 0x9e4135827710de 0xf6610783d91676 0x164a480c65d0cfd 0x7c5a045938e86) (w 0x28bc54c49418042 0x2ec25885eb150a 0x24f44d2891d13c6 0x29f439b8943920e))) (q (q (w 0xd2419e835711ea 0x25041eb85390a02 0xa8c22a870511d6 0x1c1422a88eb06d2) (w 0x21c4441810891eb 0x2d421d8a850f9a 0x236447e89a506ae 0xcf41a487370b26)) (q (w 0x14e4280833d120e 0x426382845507ae 0x8c46c86c905b5 0x102c11947cd8042) (w 0x2a7429d820d0812 0xa7c1b3897b0f9a 0x8ce1eb8539060e 0x14f451787091451)))) (q (q (q (w 0x250c25a80b50516 0x23f42c989a5127a 0x115429c85610a02 0x102e48387370e0a) (w 0x204429ecb3d0551 0x1fb444087d30e13 0x1c223e9c87710da 0x13d439847098f96)) (q (w 0x1f4c36a47cb89f2 0x23d408483689023 0x22043c780fc9287 0x2d45a68709019e) (w 0x236447e8a9d096a 0x75c54e470982e6 0x1cc435087cd05a6 0xb4a384c7090d92))) (q (q (w 0x1a843e68a9d04ae 0x102c36487330e62 0x241c4a1856f0e12 0x23d408487370466) (w 0x11541eb85390a02 0x1a8439841098e0a 0x1b242aa8b7b0467 0x250403980e50b26)) (q (w 0x9e413b886f07ae 0x14e4084826b11d6 0x102e15184550e0a 0x1d0c2c988cd0915) (w 0x9ac13b886f07ae 0x115429c810904f2 0x2262245c3070e0a 0xf5c16e848b0312))))))))) (q (q (q (q (q (q (q (q (w 0x9e4135827710de 0x42438284550a72 0x17842d18a228917 0x102451787d30daa) (w 0x1e5c25a80b50806 0x241c3a188f7126e 0x9dc205886f0916 0x42413c827504d6)) (q (w 0x1c141ec853907ae 0x2ce4107850108aa 0x1c0c17340ef81de 0x9ec13680728213) (w 0x9b64458aaa841f 0x1b5213dc6790e65 0x1a4c2cd43d78bd6 0x102e0488b4887b3))) (q (q (w 0x1682245c88b0fc1 0x288a29cc87314d6 0x7ba2f3c5e10bce 0x1d3400047038396) (w 0x1d3606c89988e13 0x1e5e0008bc70f0d 0x1e243bdc77b00c9 0x110c06c847e8fc3)) (q (w 0x22662a8857e90df 0x16c2475c9bb0005 0x23f632488f58b0e 0x1124a1c34906d1) (w 0x94c6594045803e 0xeae1bc83aa928b 0xea2333c41d0ccd 0xde41d643a986f2)))) (q (q (q (w 0x156e20d855a875b 0x19922afc41b0abd 0xddc1cd4665883a 0x157620d855c8737) (w 0x77a0f1c02303c5 0x107433141df8046 0x78601181e08cc7 0x3aa078c02101e1)) (q (w 0x8407940eb8042 0x3b601080ec81e7 0x10fa21ec4170879 0x7c0234417882e) (w 0x12600f8048808f 0x2fba1ccc3770731 0x10745e6441b8836 0x10fe3618aca883b))) (q (q (w 0x38a070c01901c1 0x103c21640e38032 0xe8e00e83a2881f 0xe21d2c01d0749) (w 0x5c01d4039802e 0xe3e1b7838e8077 0x151a216c4130a91 0x104c2a545478826)) (q (w 0x152e20a86508a93 0x1132327c4150c9d 0x6c0e9444d86e6 0x74600d81d083a7) (w 0x2ee20eac01b03a9 0xa7c1a746518522 0x251e2e38bca869f 0x2e624a4c4511915))))) (q (q (q (q (w 0x1ae451f4953832a 0x25ee14f8b6492ef 0x1daa437c49d10dd 0x172c53d476b802e) (w 0x26361bb8b9c930b 0x20da4cac49b1899 0xdd463c48378956 0x270e00c8c709377)) (q (w 0x2f22485cbd51215 0x1d4c00049ed8d6e 0x1d4e3ac80128003 0x4a3acc7630025) (w 0x1d9c009475f8ebe 0x1d8e3bc80648027 0x1923b3c77500c9 0x1e0c04e40658efa))) (q (q (w 0x1de63c2809c8eeb 0x57204ec7810139 0x1e8c0d0415d8f36 0x1e063d081a08efb) (w 0xf520d0c7a50341 0x20241fc43d59006 0xfe640383f88f07 0x13ca226c80d0899)) (q (w 0x212c2fa44f3904a 0x1e1643086968beb 0x1a5a3cdc8630d2d 0x219434b47a190ce) (w 0x276445809c8d2f 0x13ca3c0c88b0f01 0x21743fd44f39116 0x1e9642e88448f47)))) (q (q (q (w 0x1d7a3fdc85d10b5 0x20cc3fe475f90ba 0x200e41988208ffb 0x1de23acc8330eb1) (w 0x22043f147799066 0x1d4e44087528fc7 0x1df23bac8810ee9 0x22043c2477d9102)) (q (w 0x1e6e438879a8f0b 0x1ed23e0c7ed0f81 0x1fb400947b58fda 0x6863f681a08027) (w 0x21323b3c8790ecd 0x21ec38447ed90f6 0x1ffe43d87fe8e13 0x1ea23f9c8690fe5))) (q (q (w 0x21a422647a990d2 0x64168000889b 0xf52032c82d00c9 0x1fac3c543d5905a) (w 0x1eb63f587ac8f17 0xa3e3c7eb0f8d 0xdec001437786ee 0xf8e1f1800286f7)) (q (w 0xa1b6c36d0005 0x22ac001437986f2 0x201e4d580028fd7 0xf9a001c9cb0005) (w 0xdc41d143e7915e 0xe961b883a48747 0xe921d1c4110745 0x22dc4d643a58822)))))) (q (q (q (q (q (w 0xeae20c83aa9013 0xeb21d4c4190751 0x22b41b643ad8832 0xde6012837886db) (w 0x201a20cc0150fd5 0x22dc1f347eb916a 0x201e37c894887cf 0x1f62406c8c711d5)) (q (w 0x22fc4f447d99192 0xe46a80029043 0x2b02412c6bb10dd 0x2024039482d8d9a) (w 0x21161bb84729067 0xb1a425c2890589 0x1a8c239484d8512 0x217634f847090b7))) (q (q (w 0xd04039812705c9 0x218e34e8b6290c3 0xc1c135827710c1 0x21963808b3690c3) (w 0x219e146828f0e9d 0x10e601f8439012d 0xf7c24686cb0755 0x12ec25b88e890d3)) (q (w 0x23c425e89d690df 0x12f4477486f90de 0x2ae44744871894a 0x292c3eb487190e2) (w 0xa2442682a910f3 0x2e8425d8b6090f7 0x222e25488209103 0x9e41b348ab96c2)))) (q (q (q (w 0x22de34f846e915f 0x23ae50b85e11261 0x7ca498c6b50589 0x1a414249498362) (w 0x26b620283989357 0x30f24e5c5a70b4a 0x68c0f749e98362 0x200c24049f58386)) (q (w 0x2bac32849f78fba 0x6c46494a2f81fe 0x29060e189c2947f 0x2902521c2030ea1) (w 0x6bc3a94a41838e 0x2e40278383005e 0x29163dd82088ea7 0x16045d040018002))) (q (q (w 0x29463088c42948f 0x27fa532c0b50551 0x27c15c4a7b95ba 0x2a6e223845e8573) (w 0x89a551c6c10db1 0x272555c263009a 0x7ba04ec44701a6 0xc44e14ab98056)) (q (w 0x7ca55dc10301fa 0x40a565c0370bd2 0xaaa575c03102fa 0xc7c5bf4b1990f2) (w 0x2cee3608c66966f 0x30ea59ecaa31425 0x117a5a0c5e30702 0x16ca2b2c8250aca))))) (q (q (q (q (w 0x2a1c2b24b498b0e 0x1f243e88bfd0f22 0x159606c8443095e 0x1ae40e585cb1691) (w 0x1d8c3f983a496c7 0x2db61bd86a496cb 0x20125bac5ab03c1 0x16725bdc5030a12)) (q (w 0x9343314b7f8702 0x16e412b81de970b 0x282c0d8894c971b 0x2bc286845e929b) (w 0x2ff43c64b95895e 0x2e765308b948f1b 0x3b25d5c6c1186d 0x2eb616982d702d6))) (q (q (w 0x3fa5d7c5f70cc5 0x6c42cd4bb3819e 0x30e25dfc6031773 0x16725e3c78f14c2) (w 0x29ac2ce4bc9907e 0x2c8c3fc4bcd902a 0x2f561de859d17a7 0x2bc2868bc7106d)) (q (w 0x161c2e5859a906f 0x2f8e3d287ce978f 0x219c1d182ab0b5e 0x2abc5ca4bef8fe6) (w 0x6400b80fe972b 0x27be0d689ee97e3 0x2d02601c6331639 0x3443bc4c0f8966)))) (q (q (q (w 0x1d3c3ab8447023e 0x80c1038801100a 0x34605a828b040a 0x22123bcc0cf05b5) (w 0x306e1b58365068e 0x884029804f01a1 0x1efc3e88aab044e 0x3460d68bff0f9e)) (q (w 0x30a23dfc11f05c5 0x2adc54382ab0d2a 0x2ffe2ce883f107a 0x117a193c3270e31) (w 0x166a61bc4450a06 0x31363028c3d8b12 0x7b2633c7a903a9 0xd1c5e84c6b9896))) (q (q (w 0x31e618f8c1a98e3 0x322e44787a50b5d 0x31342d083870ffd 0xdcc1ba826c992b) (w 0x5fe3ce817e9937 0x110c223879701c5 0x1114275845e8f2f 0xdcc1b7846089d7)) (q (w 0x141427584f28f3b 0x2cca275c4450242 0x1c243d344f38536 0x117c1f784609967) (w 0x288a65bc7ff196b 0x163c2d94cb98c72 0x326c1488974997b 0x32fe01b81ee92eb))))))) (q (q (q (q (q (q (w 0x33060f5800903e1 0x1dda662c1a70b35 0x1cba664c339066e 0x1abc4ad4ccd865a) (w 0x33466118718999f 0xb52669c28b14c9 0x254266ac47f019e 0x16024a8c9550c56)) (q (w 0x18cc65c4cd7886a 0x33663158b1c9973 0x336e01881790205 0x7ca66ec4330b01) (w 0x33644064cdf84c6 0x1c52670c71d19b3 0xfac2074ce38c56 0x325430787fe881f))) (q (q (w 0xcc41634c95989a 0xac0db81f299cb 0xb1452082c699cf 0x68c0e181ea9483) (w 0x30760158c1c99d3 0xd92675cce90e9e 0x16ba638c36b18e2 0x26fc6144ced8c8e)) (q (w 0x33be263857e937f 0x1e765f8879d15d1 0x2292662c58b1989 0xdbc22e4cf1980e) (w 0x12f44e94cf386e6 0x1f163e2826899eb 0xa446044cf780ca 0xb84120820899f3)))) (q (q (q (w 0x33ee10482de8483 0x29841c681b71875 0xb040f84c3b9646 0x33be2a88cee99fb) (w 0x1d3a3cec7eb0f39 0x1cb267fc8010b16 0x16ca680c6550dfa 0x35c6724d038d22)) (q (w 0xa4460c4ce58522 0x34162c485989833 0x341e122823d03d5 0xd941b582771721) (w 0x342e2c48bb89a13 0x19ea686c6590cf5 0xcbc3b14d0f8e56 0x12bc63b4d118662))) (q (q (w 0x4740ba813698ef 0x345624e89909a27 0x2cba68bc7a31029 0x200c3ee4b2f893a) (w 0x342618b8d089a33 0x346e2cc869108b9 0x2e3635f8b8d0b7d 0xdaa68ec6191771)) (q (w 0x139a68fc279062e 0xc741b34d218d82 0x1d845cf4d2384f2 0x349655281ad0f9e) (w 0x16c43228ccd0589 0x1222666c6b90396 0xa543844d278d3e 0x18446494d298526))))) (q (q (q (q (w 0x296a695c1b104ca 0x342a696c4490896 0x7745ef4d0b8c16 0x2f7e1ab82d305aa) (w 0x34be05682f30551 0x34c601580ab0205 0x1f6a699c39b08d9 0x30242da8d358f4a)) (q (w 0x5840754d378396 0x7243bf83a29a73 0x2ffa3bfc5b10b5e 0x2e2c1554bff836a) (w 0x2ffc34986911a77 0xa7c5c74bff836a 0x16bc33583ba971f 0x203c40a8a770f46))) (q (q (w 0x1adc1d08c7b165e 0x19ae1c085870966 0x2092138c28104e1 0x31ee63282819a32) (w 0x3466004800b1a75 0x84a69dc1bd0555 0x2d3c2d04213849e 0xe042f18c391a7b)) (q (w 0x1c243f883a29a7f 0xb9c184812c9a83 0xddc6424d4385da 0x2de65bc839a990b) (w 0x351623784030735 0x168a6a3c803108d 0x3f26a4c62b131a 0x2d45ff4d4b82f6)))) (q (q (q (w 0x20fc3da8aca97ff 0x353e3d98aca9a9b 0x16646a8cb4f08b9 0x355605a887a9aa7) (w 0x355e05a856518dd 0x11f46acca611039 0x14346adc44308be 0x357e37b87169abb)) (q (w 0x6346b0c27d06d5 0xef40f385b29ac7 0x2c8c3d187a50b3a 0x1b5a40ec81d103e) (w 0x359e35f8d6589b2 0x35a637c851d0e31 0x2992547c289151d 0x35ae14480b50aca))) (q (q (w 0x20762e485871039 0x199a5e3c1b5178d 0x35b6341867b049a 0x16ba6b7c5a307f6) (w 0x1a442cf4d7194ee 0x35d628e846e9ae7 0xf7a6bbc6910b5d 0x1bb45744d79819e)) (q (w 0x35ee227846c8ddb 0x26726bec44308f9 0x1bb26bfc95d036a 0xa1c63646eb8dd6) (w 0x31b607981168ddb 0x1d9e3b3877100a9 0x3aa3b8c1ad03e5 0x3606247848902da)))))) (q (q (q (q (q (w 0x120a6c1c88506c5 0x1b142bc4d479a8e 0x8ce11982d49b0b 0x317a6c3c3171599) (w 0x321262fc6b30c92 0x171447e4c858186 0x1ac43248c5c91fb 0x345c1e04d898b8a)) (q (w 0x17740da81ea9a2f 0x36361c08bfe9b17 0x6340c183571b05 0x5840b282329b07) (w 0x18340da8bca8467 0xf661ec82a69797 0x1b6a6c7c7a51029 0xec42d94d918d7a))) (q (q (w 0x364e35c81cb173e 0x11c26caca6108b9 0x2f4c1dd4d978d36 0x13241ef4bd38b32) (w 0x33f40804d998aa2 0x1c2267ec7690f6a 0x3fc6cdc0a30166 0x367e35f85be9b3b)) (q (w 0x1ae406c83a114e1 0x130c3608d809b43 0x1a542404d81889e 0x369669487769b47) (w 0x1a7c075816b0e61 0x369e2a8848907be 0x1e9416486930b65 0x1ae4411881f0fbe)))) (q (q (q (w 0xb2469a85b29b53 0x36a424086950d22 0x1ae406c84a70742 0x36b618c82b09b57) (w 0x16cc067839f091d 0x36be53a8a770592 0x1d426d8c1e701fd 0x10b26d9c1c70386)) (q (w 0x2acc5324db5904e 0x127406c8289016a 0x36de56385b49567 0x309a6dcc3a1184e) (w 0x293c36a4dbb90d6 0x16c26dfc9471b7b 0x370660481cb0d26 0x1cba6e1cd0308f9))) (q (q (w 0x1964362872d02de 0x371e2a8872c9b8b 0xd941b182330839 0xdaa119c3490d92) (w 0x188c6af4dc98316 0x334639e8cd09abf 0x85610a8dc5179d 0x16ea5e7c18300e5)) (q (w 0x6345e74dcb8ca6 0x37360da85a0979f 0x1d3a6e7c1b91801 0x1a4c2ce4dd18356) (w 0x2941544dd3854e 0x2dc63628b709bab 0x375e11e82390b61 0x3766330834b0e5d))))) (q (q (q (q (w 0xe3a6edca4f0b35 0x1d6a1c7c74b0fde 0x2f7a3f7c3810962 0x2dac36a4bdf8d9a) (w 0x1c726efc1eb1bbb 0x37626f0c6030a02 0x131456d4dd98d8a 0xb626f1c0e90d9e)) (q (w 0x9bc1ab807301ca 0x162467f407384fa 0xa2417e8dce85b3 0x376c36a4cff8d5e) (w 0x16626e7c6890d26 0x37962308ddb8d22 0x2c1a6d8cdb10591 0x2ec4ca4b0789a6))) (q (q (w 0xf9c1508b6c9bcf 0xa243578c008543 0x37ae0d689229bd3 0xde401086c708a5) (w 0xb82229c3e11042 0x18e456f4ded85ee 0x37c637d80029bdf 0xb425f6c15f17d9)) (q (w 0xde456042d19696 0x2ec05688ec9583 0x12cc2f18d8c9697 0x37ce2898d149b1b) (w 0x1cc2024c049022d 0x40a6fac54f0dfe 0x3b2058c0b1005a 0x1bc4170416782ce)))) (q (q (q (w 0x1dec3ca8ae9024a 0x161c2e285b0824b 0xa4419982cc8f2b 0xc8e1918b38859b) (w 0x166a47ec6b111f9 0x1cba6fbc5870b8a 0xd8a6fcc34b0cba 0x8c0fe4dfb867a)) (q (w 0xddc2364dfd803e 0x38065498c169bff 0xf32701c16101d9 0x1b7a20fc41f004e) (w 0x340c2404e0589b2 0x59e0b382d49c0f 0x3826010802305ad 0x16ba6a2cd4508e1))) (q (q (w 0x20d45e98a770cde 0x19be1c085871892 0x1cbc396816f0ab5 0xbfc0dc82ac9c17) (w 0x204c41c8d1a9c1b 0x16ba707c7111106 0x1ae41d080d91a8e 0x6e462c8df69a8f)) (q (w 0x200c41e4c598c22 0x109c68b8c389c23 0x2bc5dd4d178702 0x17d2709c4430a26) (w 0x1a5a2fac647040e 0x1df44214e159006 0x73410281a90b66 0x1df614885870d72)))))))) (q (q (q (q (q (q (q (w 0x10f270bc25503c5 0x19f434083ff0126 0x3684708859c8127 0x38662c385c90702) (w 0x30ba214c4290781 0x11ca617c5c90b0e 0x17245a44e1b8736 0x387614e8b049693)) (q (w 0x169c2d2846b1359 0x2f3a235c6df15ce 0x26b61b1836504de 0x3282573c5a513b1) (w 0x18446fb4ca1863e 0x1a8c2444e1f8372 0x388e3778b049c43 0x1c7249fc31f127d))) (q (q (w 0x2fea712c3210a66 0x59e185829f02ce 0x2cfe0358047167d 0x59a1d4c0250751) (w 0x25ba0b3c33d0df6 0x24fe3068611127e 0x389e19e829f05a5 0x1202714c38108c1)) (q (w 0x35de5fe8a771aee 0x31ea715c5cf0742 0x12141e54e2d8a86 0x18a438e4485890e) (w 0x17242cd44878652 0x1af460b4e2f8b0e 0x36ae2eb8daa9c63 0x38ce1c281bd0b39)))) (q (q (q (w 0x38d6034803d18d9 0x36aa3a8c02f0ea1 0x20ec3884dab8396 0x12043d28d029077) (w 0x340e1648da90fb6 0x36a606c84a31a95 0x1b7a71bc6290e2d 0xe542384e3989ba)) (q (w 0xeec2118d2c9c77 0x38ac3fe84810c8e 0xe8441a883d17fa 0x36566ca87f88847) (w 0x452715c7b503d5 0x11840678027013e 0x1ff45438481077a 0x167441a883d17fa))) (q (q (w 0x110c2c385c90702 0x118271ec4990742 0x12641c085b31b1e 0x11862c384430742) (w 0x180c2808d511891 0xe0434c87170e32 0x38fe3d982a69b1f 0x1e82720c4f50abd)) (q (w 0x390e63287a18fbe 0xa2405a8b190591 0xc40158da49633 0x20141d18cec9b4b) (w 0x111422387550fee 0xeae01283aa99db 0x25421d6c0250759 0x300c59c49519972))))) (q (q (q (q (w 0x311e3678c469807 0xb3265cc6c71b8d 0x172462442cd8d6a 0x27614a809c9893) (w 0x3682697c28b1a5d 0x171462f4da18932 0x2d1e7048b4698bf 0x19aa3cbc0190f2d)) (q (w 0xdcc696466b8b9e 0xe3e1b7838e9a5b 0x38625e5c5d11795 0x1adc6bb4dc7894e) (w 0x13ae37984ea9aef 0x34da68cc0bd1a31 0x1ae46e04d378d72 0x36ce00d8db29b83))) (q (q (w 0x360a51ec6bb1479 0x176c68b4d83863a 0x351e2538d469a2f 0x369270cc6b71c79) (w 0xa246924da5802e 0x364e2eb8d929a4b 0x340a337c5cf0cdd 0xbf40684d038d76)) (q (w 0x108e2e7842281a3 0x18f631e83dd0c85 0x190e01180250b79 0x27271ec7011609) (w 0xdcc3cb409d8146 0x345e2558d168f2f 0x21026b7c62d1add 0x1adc2114e458536)))) (q (q (q (w 0x391e71886d68847 0x2ec22184971939 0x5a40a14e498a1a 0x31bc5f185b29c97) (w 0x172c2c386b90396 0x1e946c9859c9c9b 0x1f5c3ed8b230ec2 0xa2435c81cb0592)) (q (w 0x25226c9c1b50b0e 0x132c2bf49498bc6 0x36f45dc4e4f8aa2 0x6943a74e518b0e) (w 0x1e2407141b38366 0x2343ea40e38ef6 0x7c1b583650496 0x4262fd81088f13))) (q (q (w 0xdaa3eacbab12fd 0x29846344e5384fe 0x21dc4368ab718d3 0x395e1c08e0e9cab) (w 0xa0c5c84e598c32 0x215272dc36b06ca 0xc4080485580ca 0x19543994e5d82fa)) (q (w 0xade42d82b69cbf 0x21da730c6230e39 0x12c46f24b5d96ba 0x29ac4a34de58702) (w 0x39962278d329cc7 0x19f2733c3ab0925 0xb92734c68107fe 0x28c54d42e5867e)))))) (q (q (q (q (q (w 0x30ee0598c3a9cd7 0x219a736c0b508bd 0xccc4984e6f816e 0x322601a8c889263) (w 0x39c638b84090e31 0x39ce51185e313b9 0x39cc2ee85e913b1 0x24dc2e289348bd3)) (q (w 0x17745154e739266 0x17445114e758b96 0x39ce7398e751442 0x25b273bc28918c9) (w 0x2d62174c93705d2 0x2a43844e79949e 0x2abc6374e7b99e6 0x1a4c34282c49cfb))) (q (q (w 0x3a065918bc69cff 0x3f2741c6c31c4d 0x36344bc4e859562 0xb2c34482c29d0f) (w 0x28840da896a8587 0x25ae0ab80fc8597 0xc246b183411359 0x358e26a8e46935b)) (q (w 0x3a2670f81b91781 0x3a2e0da8bc1178d 0x3a3614a80d30591 0x1f3a747c14b172d) (w 0xe541e44e639cc6 0x3a4e04c82c89d23 0x31220f1c5ab03c5 0x2d9e2c383a116ce)))) (q (q (q (w 0x369a74ac1b503dd 0x14e436a4da78d8e 0x1c7229cc4b10702 0x3a5e157850105de) (w 0x1c22498c2911261 0x72c1614e99839a 0xe43b787629d37 0x14ac18a871c9d3b)) (q (w 0x30c63678c309d3f 0x2e5a750c1ad055d 0x1a7c2494ea38182 0x32460bd8c909d4b) (w 0x31ba753c1671609 0x320a754c0ff1562 0x320c5cb4eab817e 0x3abe62581ee9d5b))) (q (q (w 0x4b2737ce6f055d 0x36cc164412d8262 0x3ace26883de9d63 0x355275ac3a108f9) (w 0x1d543fb4d5581b2 0x3ae63f983a29d6f 0x30a275dc30b0e2d 0x14c45cb4ebd8702)) (q (w 0x3b0655882aa9d7f 0x18bc5194ec38206 0x7ca762c95112ae 0x280271fc6891c7e) (w 0x13245094ec79b1a 0x1672764ca37143a 0x2cec5d04ecb9896 0x3b361bb8d7a9677))))) (q (q (q (q (w 0x3b3e30885dd1771 0x3b3a768c5dd0b35 0x3b1c4ee4ecf8d0a 0x36345054ec79446) (w 0x31da769c9d513f2 0x27844eb87d1150e 0x1a2405a8d8d0556 0x2e3a63bc1b50d0e)) (q (w 0x31dc5134ed5819e 0x183453782aa9daf 0x1a1434481b50bba 0x3b6e0c780c69db3) (w 0x1e4a615c6031855 0x20467b4ec19d82 0x33de07f8103029e 0x3b76047809503f9))) (q (q (w 0x1b62544ca8914c9 0x29ac2cc4edf8d4e 0x3b8e65188409dc3 0x2de42364ee58d6a) (w 0x1aa477289c696f3 0x2db2773cc171dcb 0x197c3ec4ee987ce 0x262c35d8a129dd7)) (q (w 0x25f405a8ed89ddb 0x3bbe49189871306 0x3bc60da860d0b35 0x305a779cb8d0fb1) (w 0x13ec0974ef58e02 0xa9a27dc1430296 0x20241a04a6f94de 0x2e4e4048b928683)))) (q (q (q (w 0x263254ec8091539 0x20245e8498d9012 0x2d1e4048b4697a3 0x502107c809041d) (w 0x20245c841419012 0x5c640481709723 0xd5a205c8090815 0x202443043579012)) (q (w 0x2216404888490c3 0x31c263cc80918f1 0x20241384c719012 0x2f7e4048bde84e3) (w 0x34226a4c8091a91 0x202460d4d099012 0x2f3e4048bce9837 0x360a10ac8090429))) (q (q (w 0x20240394d839012 0x2fb64048bec80e7 0x17f272dc8091cb5 0x20243c445fd9012) (w 0x202640489ac8f13 0x247a2d4c4670b51 0x276a48fcbe513de 0x24d24d6c5e30b96)) (q (w 0x24d64d689290b92 0x28744a7831f15bd 0x3af62598ebc935b 0x26fa3b9cc670ee5) (w 0x2dba4dfc7d1150e 0x55c0804c678c06 0x27ec295890e9def 0x2b866118ae0921f))))))) (q (q (q (q (q (q (w 0xb426c1cd831835 0x1a246484ef98046 0x3be60108ef89923 0x3bee5138d8d1409) (w 0x2782119c23316a5 0x271a77ec93b1df6 0x32a42f34eff9dbe 0x3c0606384708bcf)) (q (w 0xea45068ca9141d 0x3c1635688209e07 0x77a783c2eb1465 0x37e432c85bb16a6) (w 0x3bc63428ef09e13 0xa527ca4f0b39 0x18dc5b74f0b9736 0x26841798c909e1b))) (q (q (w 0x261c48c829f006e 0x1a9c78486a513ba 0x32441778ade9e1f 0x28ac48b80370c56) (w 0x3c0c2278f0f13b6 0x1abc35686ab0e92 0x3bfc5d084bb162a 0x3c0e3a48a329457)) (q (w 0x28ac50e8a2d1e12 0x3bfc35586a71e16 0x1d245074a2b9dce 0x1ab4493834916e2) (w 0x5ec74282aa9e13 0x1d241748919015a 0x13041758b69019e 0xa8c3448f09089e)))) (q (q (q (w 0x1aac3ec84bb1736 0x24141a48b709e17 0xba47604f0f9232 0x2b4151868913ba) (w 0xdc17982a49e23 0xd0c4c1897912e6 0x3c4432c8b7116a6 0x3c4678780ad02f6)) (q (w 0xdc056817b1d85 0x3c444ed82cb122e 0x1a2425d8f0b0e92 0x2e6c35786ab0546) (w 0x166c30189ac9d87 0x286c3e78a6b1d9e 0x2b40da8b710556 0x244c50b88eb0692))) (q (q (w 0x2e6c7618a191302 0x1abc35586850d12 0x19645a949ad9dfe 0x28ac4d680029d87) (w 0x26b677f87451dce 0xe5c515c3e706ed 0x26b64d68ba0872f 0x1ab44938ec3141d)) (q (w 0x3c4e3a18a1a9e17 0x3c5650c89811d86 0x22ea78bc7451431 0xe5c2d349ad935a) (w 0x26b437e86ff1e33 0x1bd40014f1b9dce 0x3c7e77389ad1e3b 0x3c862f585e113b1))))) (q (q (q (q (w 0xdc08081dd0ef1 0x21bc4eb8173179e 0x286c4a782eb1a46 0x1e445358ef11a3a) (w 0x1f3415387d10f9e 0x266c1a481b505ea 0x28244c08a1711d6 0x1a243538f1f0e8a)) (q (w 0x1ab477280f50d0a 0x1c043508eff0d5e 0x3bc678d8ee7135a 0x3bc478bcf171459) (w 0x26b437a8eff0d56 0x3c1c4f04ef19dce 0xbcc64880370e92 0x284c4d1891b0976))) (q (q (w 0x3c5c38086ad143a 0x3b9c4d686f51de2 0x33da648ceff0d56 0x347471f81ef0472) (w 0x1e443b08a6b006e 0x1f443e7886f13ae 0x286c54281b505d6 0x282450b88eb1336)) (q (w 0x1d1405689eb1182 0x32443a18907172e 0x1a147788f171e36 0x3bfc35686ab01ea) (w 0x3b9c4d687010dea 0xf9c59a486f9176 0x1c6473886270a3e 0x3b9c001832115be)))) (q (q (q (w 0x166a460cee71e3a 0x2a1c5358e6d1bc2 0x241e15587d10f9e 0x3c2c1758a2305d2) (w 0x1a2419087490da6 0x2d415186870d0a 0x3b9c77f886f096a 0x3b0c78149ad9182)) (q (w 0x1abc4d689d79316 0x241a4d6cee71dfe 0x288416583210da6 0x1a1c3428689145a) (w 0x12d405a86ab0546 0xc840da890693d7 0x1a2450e8a1711d6 0x12d405a86870d0a))) (q (q (w 0x241e4608eff10de 0x1d247638ec31081 0x27ac22a86af135a 0x3bfc4378ee71182) (w 0xbac78149ad920e 0x26b437a8ed71426 0x3b9c46089eb120e 0x230677f886f0d5a)) (q (w 0x3c4a483ceff0e8a 0x241c50c8a0905d6 0x230477386ad0d56 0x1d1478a49079dfe) (w 0x26b677386af0d56 0x1d144cd89bf1509 0x2d434389ad0e02 0x21bc4608ee7096a)))))) (q (q (q (q (q (w 0x1d1450b499b9dfe 0x1c144cd890718ee 0x23064378eff1182 0xbf43a48ec50b49) (w 0x1a245cb850d193a 0x21bc25a80b50d0e 0x241e2c888c11dfe 0x268c28682f31939)) (q (w 0x266e37a8701172e 0xaaa483c9071741 0xba478789ad972a 0x1a2478482eb0e92) (w 0x3bfc35782a30d0e 0x3b9c460886f016a 0x3bfc35789d7120e 0x26b448b42eb9dce))) (q (q (w 0xa8c34386890596 0x1d2478842cb816a 0x115435782eb1dfa 0x241c1658ee7096a) (w 0x3bfc355886f1182 0x2d434386891336 0x230477f886f096a 0x30ac4a742cb9dce)) (q (w 0x39b4767859b0a02 0x1f443e78a8714d6 0x6d45b882ab1436 0x287450b88eb0692) (w 0x241c1658a191302 0x1a1c34286891dce 0x12d405a86af0d56 0x3272165ceff10de)))) (q (q (q (w 0x244c175c5130602 0x12d446082cb0e8a 0x1a2477f886f016a 0x14ac4d842cb8d0e) (w 0x23062938f0c90df 0x2ec4475c3491081 0x3c74483c6af1e0a 0x244e1658eff1dce)) (q (w 0xbae343868905d5 0x52c0a28309025d 0xd241a680ea929f 0x12fc2a88b291762) (w 0xdc5d984929337 0x26c624a8c9c935b 0x266a4dfcbb11e09 0xd24493897d089e))) (q (q (w 0x1d0c785499b937e 0x1ab43558bb1141a 0x244c1658ee71dfe 0x20cc5408cca937f) (w 0x249c4538551153a 0x26fc1a4834d0696 0x1abc1658ee71226 0x3bc4cd49bf9dfe)) (q (w 0x3b9c48980f5137e 0x266e77f86af0596 0x35ea4dfcf051dfd 0x275e45d84bf072e) (w 0x154439986591035 0x276c3c889ac93d7 0x2a1467787d10756 0x154448b899f031e))))) (q (q (q (q (w 0x12d417589eb133f 0x244c35389d7016a 0x1c0434f8eff0d56 0x26fc4cd86ff0dfa) (w 0x3c024d6c2cb1dce 0x22ec29284bf072e 0xa8c4df89ad01de 0x3bfc48982cb01ea)) (q (w 0x266c37f86fd0d3e 0x3bfc35788eb1dce 0x3b6c45b48eb9dce 0x3c145d884bf1132) (w 0x288a45bc0f50546 0x266e51086590e86 0x3b1c3e68a9d19dd 0x3b9433086591dde))) (q (q (w 0x1a842a887330d5e 0x3bfc45b8f051762 0xb2c773891311d6 0x12d4175899e8f9b) (w 0x1a9c76c87cd13fe 0x2ec4380899b0d3e 0x22dc78285510e66 0x23ac7738eff0d56)) (q (w 0x1f32175c2cb1226 0xbac05a89ff0e86 0x244c77f86ab116e 0x280a175c2cb1dce) (w 0x33bc25f89df1b1a 0x2a7435d8a111132 0x3b7c51288d11312 0x2a0425f8eee8f9b)))) (q (q (q (w 0x154454e8b910afe 0x1f343578927114e 0x244c17583490696 0xbae1658ee711d6) (w 0x1f3625f83791569 0x27fc32c87431401 0x3c142a887330f9a 0x3bfc07786ab0d4e)) (q (w 0x25f42a887cc916f 0x3bc45b8349124e 0x3b9c1758eff0d5e 0x2c3435382cb1226) (w 0xbae6978b048597 0xb6a45bcac11081 0x22da475c351053e 0x3bfc35782cb0d4e))) (q (q (w 0x22de3538ac08597 0x1f62489ca6d0b3d 0xbd44cc499b8d56 0x1bd4119499f9426) (w 0x170e32f85c28467 0x226232fc4b519e9 0x26b625f818f0a4a 0x1f62483c6f5120d)) (q (w 0xb2e77f86ab0596 0x25fa1cbc3970b45 0x275e65286b50d66 0x274a4edc03f1065) (w 0x27524f5c9f9093e 0x27ae4f584970956 0xcb4322853f0e65 0x38240b88140941b)))))))))) (q (q (q (q (w 0x5c604a867c8283 0x1a7c16a87270919 0x1bd4397448d8d42 0x285e52c8ba08e4f) (w 0x20ca189c3130e2d 0x44c08c80e7007a 0x28762628ba89433 0x262a510c0e9171d)) (q (w 0x20ca516ca3b0d6a 0x7f252cc191030a 0x1a0a540c1db00e6 0x14c1134a9d8506) (w 0x156441946158c2a 0xda4398808d172b 0x29640ee8b429753 0xd2477c82329687))) (q (q (w 0x3b0c3a488f68467 0x28225d9c8e111e2 0x30ae3568f0b0e92 0x43c08b84c50199) (w 0xda4142808d01d2 0x3be418f832114b2 0xa8c1a48ec30466 0x3b9c37a8dd903ca)) (q (w 0x1bd45d98c2b1082 0x3bfc77386af0596 0x255c18e891a9767 0x23c43a288fa92af) (w 0x28243a28a1291e3 0x26dc0d68b389413 0x43c2ac809f110a 0xda45d4873104ba)))) (q (q (w 0x2d0c35081bf03ba 0x3be407482d505a2 0x3b9c34486a70692 0x282416588f10da6) (w 0x77677f86ad1766 0x2604344c7451315 0x3bfc3578bb303ba 0x3bfc4838ee683bb)) (q (w 0x132c24646d383ba 0x2d844df80e91762 0x77416586a70692 0x1f344be448d9dce) (w 0x132c0ca889901de 0x249c470898b0aa2 0x3bfc35782cb0d4e 0x7763698ee703ba)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(1,2064508),(9,130868728892618215167950853),(28,9740205143287027277828),(29,9740205152083120300036),(32,1085478022457639057),(34,92369782481033),(35,109961364504713),(36,65289373713512167852130448),(43,212522434562944746281378621978594027842483066687766532),(46,121506505031821),(50,14942214005766452543494),(57,74355690211860725858771078),(73,8892402623398043582625),(78,15237393441090730926099),(88,84628054328772927114387461),(104,9866139701226494640779349021149481066978768789510),(112,10256777031044749778962),(113,1744480360882367976155257424183302),(117,100066162573463),(118,117658348617879),(119,995364245246484533),(120,963870386419859607),(121,117659959279767),(131,6494015113553058668695),(132,8744815141316982169778),(136,8302007694811517321352),(146,1924881752448672614255098183005977527084704378400391954438),(150,119857371897885),(158,7969961814378463568008),(159,107598235323379625314517013),(160,77078097622773474673238160),(174,126940679326662691903455254),(179,9335160504465661288600),(184,1085498367919399057),(191,237708063293524588113074192390),(208,130869835760325128897200163),(217,119988322805682997972582406),(232,10846928735012546469922),(233,10847144907794660253730),(234,10847144912193109418018),(238,1040431577467101225),(239,100067236446375),(240,126455515512999),(241,100067236438119),(252,11812544551),(253,11342512263),(263,1085464828586475654),(265,128654404575399),(266,631424986791640940076630130822),(281,140204712624311),(288,427444169070258131296160701311448445632538),(310,15237560108916392214578),(312,1085464828318040198),(317,9408924967161885606065),(320,11474298200046774444057),(336,619044377214654560521313239220),(338,16783288447400322568032357254172934152),(347,8117526766917590098068),(348,12617949205),(353,1396149973036613654),(358,11437553315291882373142),(360,104465886920854),(364,2048768509300306193827614299308036),(370,846779546028294298),(372,8855464075062946955301),(373,1387210943368503321),(393,1139548160517431469),(401,103915996815404),(403,1139548159443640477),(416,105015910989958),(423,9224218816401341014189),(427,105015642554502),(438,67),(443,1613958),(444,199),(445,1728646),(455,207996898847158477818741964804),(459,1062978170289602773),(460,116561924391109),(461,125358017413317),(462,125358554316997),(465,179226167279687),(466,179227241021511),(468,14362935495),(469,15436677319),(470,15436792007),(487,7969898772232433639577),(489,8892393605752623046813),(490,14942340130748496445506),(491,13872496543861586862121),(492,881506399244266231986502672420),(495,999917878962077846),(496,1794182),(497,1925254),(499,128657491853447),(508,126941195970631135958433804),(517,105015240040582),(519,12396644407632099581968),(523,1080978823225868432),(524,7),(525,1004400035360940166),(526,1076457628526428294),(527,905332389906620425),(529,32611015415260446786770271848805858271620312907780),(532,812120101421584147895967424520),(534,12913288357932669026334),(540,72845197015620544632070284),(542,1008921229187940496),(543,1121500773102297238),(550,14647120165776485146642),(553,140202632503382),(555,11400556238304780271652),(560,2393581855892634958362446972370964),(565,136904567226549),(578,67405547480326508163293320),(579,1139539913106366621),(581,3383611),(582,1040432127222915113),(584,1144019321196298385),(629,1022641234502095135462077472788),(633,16980041909),(635,9076793500193768792262),(637,56826376431345803499569292),(666,13872496543862459400265),(668,299617156803705807899793629220),(670,841892317396766186440894095380),(675,12913153249393756520478),(676,12913288357382577635358),(677,13503584176538450182190),(685,1008928926708973726),(686,1144037465621479582),(687,1144036915530088606),(690,93393098625440303915671572),(700,9408947495606859382950),(713,139654083879033),(715,1148520721129250976),(724,1062975420973654229),(736,837765198806908986),(737,9408947492308324499622),(755,77077544423124238513020969),(756,1080989268317118505),(762,8518914125059426593619907929661485),(766,97318121750662),(777,1080989263283986477),(778,742798178566701107933872422941),(798,1135039063399366828),(801,15973802119),(807,13503584177088541573166),(808,1396185707433091094),(815,954873080286224409),(817,1080995317913796782),(818,1144046262788374702),(819,1144045712696983726),(821,279805582444985181619504750612),(823,2393604140324573219754021319417926),(836,1135007169776459830),(843,15790962431127678763058),(885,2576170576490284032236265043787782),(886,1107986123713830951),(897,89464348038150891455676424),(900,14499438098204019703812),(915,1148557009711120574),(921,140203706269886),(922,995414278663643334),(933,14351864145614343290884),(934,7896044164967907401751),(935,14647012050793696116740),(936,106180229023547274675281792488792834252806),(937,126033652970105136648265733),(938,15089733908562725355524),(939,15089787958356128956422),(940,129659803073003585993244677),(941,299612925305010673274476331028),(942,765084727195193116863389728804),(943,128450877253388956818538501),(944,3481897),(945,14610172612439680614406),(946,3514653),(947,1582216129874555527191914881269764),(948,3547417),(949,193140408490553001469529890820),(951,3252489),(952,89464347812967062064930824),(953,9924807708507631837218),(954,126033542186047456325828627),(955,14462598659850004201478),(956,9076653868811560468503),(957,14794640053176776130566),(958,257522661737771761182796259363),(959,32702415028987189600061777988242621852080230498310),(960,124825206662251983023669283),(961,130567973429475023482552332),(962,15385134061506068627506),(964,103364831666313),(965,3350807),(966,2810137),(968,3514649),(969,84628386370159656615223316),(970,108203214796077944535818278),(971,25692736069540179337207812),(972,3547421),(973,15532708014095745040434),(974,3791507817615253964057754444230164371015368720),(976,11474424317879643684914),(977,3481929),(978,3481959),(980,3252519),(982,3350823),(985,2531625),(986,3547433),(987,3219755),(991,777463219122592087540249108499),(992,3547437),(994,14905473641656705450000),(995,3350833),(997,1148553159742546110),(1001,113944653095951862753304596),(1002,1121506820348362806),(1004,1884262),(1007,3547447),(1008,10293634499191645536262),(1009,3416379),(1012,311984466277949301900057903110),(1013,79),(1014,3219821),(1015,36573843421020160629440532),(1017,3252551),(1018,3285319),(1021,3481969),(1022,3514697),(1023,14499618272979467206722),(1024,14610298737421724516418),(1025,3514711),(1026,15053020595190753755202),(1027,1139532766214004890),(1028,102815679881350),(1030,1867876),(1032,2454463747326589378295915178532884),(1033,3449173),(1035,139647037448313),(1037,16107151481),(1038,6957158679035360798895278043725865),(1040,1753174),(1042,12617996332616766644249),(1046,127006882062505),(1048,3514721),(1049,95668115996806),(1051,30528955996465789566951449),(1052,3449189),(1053,13171538285659498971196),(1056,1490998),(1058,990909030103941254),(1061,11437512784544503603238),(1062,11437512784544503603222),(1065,2555863408085367002833756348465158),(1066,13540261456164526620678),(1069,990909029164671124),(1070,1130522268021588116),(1071,36573732681995178113146921),(1072,6899879515820582477958),(1073,1112493574183149722),(1074,1148521271623303322),(1075,14647012061241271173124),(1076,67103352950441143751065734),(1079,139104999973021),(1080,963880281621602393),(1084,2548021),(1085,35665599345142918407176212),(1087,3416445),(1088,123155503849561),(1090,97318390186118),(1091,62870636635070971071570060),(1092,3383679),(1093,117655865073689),(1108,1148553160883159227),(1109,117657945710681),(1111,1085471976418812064),(1115,127005875314807),(1117,1736788),(1120,1148557008570163405),(1139,118761216090247),(1141,9408947465916823945366),(1146,108203214782563847118823462),(1150,13208440776058035019814),(1152,9408924974858399776943),(1157,72845935074565467380719792),(1159,9335047913369357680668),(1161,11400574281844173340708),(1167,1026915284315185189),(1171,117659958976631),(1173,9408924974308643963053),(1176,1396185707433091110),(1178,1035937876733141093),(1183,6973679969924859863092),(1184,7822230223157177032839),(1185,140200014905504),(1186,16040427691),(1187,13134626775416653520932),(1188,89464237222574612355031048),(1190,8412679162495584509989),(1191,66498963579883554308522124),(1192,1139541005369638956),(1193,1085491220020011161),(1195,1135011018268049436),(1200,1474612),(1205,84628054283725385901482004),(1210,15237830327094399754299),(1211,108203030288100962167349295),(1213,7010609527556194648214),(1218,33249445000048514215288873),(1222,1139543212715188412),(1224,12544200349672563974164),(1226,4464580490782332067860),(1229,15436030071),(1231,9298122885730224545845),(1236,13909408048607881035836),(1237,8855234388183685071007),(1238,1148541614467752093),(1240,537293785480021996466212323348),(1242,9298154428528259072029),(1243,257507548283359593711190442004),(1245,255045572327589054522597621764),(1249,1582191373794443236556237485244420),(1251,2031736),(1253,15369666760),(1255,11437445230550093045801),(1256,11437841596249796960306),(1259,139652339515511),(1261,7416374830838089588870),(1267,954858789118541908),(1268,107598567378293647781240873),(1269,963886881912397913),(1270,3456755716564354659121853755961995210138894340),(1271,1026915276597567525),(1272,77078097798434753948926102),(1274,89464347821972611783745544),(1275,93998336303003415255498774),(1286,140195182403647),(1291,1139548160517644384),(1292,534855083154316699033710788742),(1294,1139528917520195737),(1295,1148550411970207920),(1296,1108003718383984793),(1301,128657491853509),(1302,1144052856032034935),(1303,314463368523481624088825462792),(1310,846844682090604492249562013718),(1311,32644797613767974040477737),(1312,421969742677092898114105378711087295365124),(1313,106179065807071620372715647736749119029252),(1314,14905446618409539559458),(1315,999920077515260000),(1316,12148162733),(1317,3416373),(1318,3088693),(1319,13909313461470162878500),(1320,107598567364772951415431204),(1321,3449141),(1322,9408852905719020109974),(1323,139105000063157),(1324,95668317397126),(1325,2150158270771006118228631549427716),(1326,144296506903552030783294527340900364894212),(1327,16980517093),(1328,3416405),(1329,129757741818061),(1330,11363577188362316300313),(1331,1387141674270367764),(1332,139105000063037),(1333,3481957),(1334,2924853),(1335,267426484283635808378470940708),(1336,103367511405016791560798230),(1337,1638472),(1338,3383607),(1339,3383655),(1340,2941285),(1341,136903425572948),(1342,96768365895825),(1343,3088695),(1344,74357461126313398867394694),(1345,136905708183705),(1346,1387177408666705940),(1347,3514709),(1348,14056801823123910836249),(1349,309521886043754398990899519508),(1350,2474709017822220544144454808125460),(1351,11363649245956488470569),(1352,103366241173525),(1353,2089209),(1354,16175112365),(1355,77077913123802591779823750),(1356,1391678813230661720),(1357,12544200349672429223955),(1358,132506990542993),(1359,59157542089216054855065195877165727765),(1360,11363649245956354228269),(1361,2040023),(1362,11363464594523139973161),(1363,886458763938104537794700689430),(1364,132507192041649),(1365,742796666782169733297973993489),(1366,7896107249999589056584),(1367,2793781),(1368,2531609),(1369,26297272793356932942602248),(1370,9076798002144061595846),(1371,3547445),(1372,89464347758918368374235141),(1373,3122224120148755144278218918196238449356472324),(1374,886400735498763035597200613417),(1375,139104999669869),(1376,135255433863337),(1377,3449143),(1378,9076798002144061595798),(1379,3088743),(1380,3449209),(1381,89464679944432381115793433),(1382,12617965749),(1383,16711876823),(1384,16711868569),(1385,16980025492),(1386,139102516584601),(1387,16711876791),(1388,139100771754162),(1389,9076770979996407218326),(1390,2040039),(1391,140204713017532),(1392,1139527816330846334),(1393,16711999704),(1394,2039987),(1395,129755794669640),(1396,2150158270771006118235229424582662),(1397,84628386437713650757304337),(1398,16711868629),(1399,1112506218566819993),(1400,2548009),(1401,132507124760745),(1402,977365239832690760),(1403,7859218298441441656968),(1404,132502493905032),(1405,1085498366040080493),(1406,1013430876934635673),(1407,1013428673683046536),(1408,900812293511520361),(1409,1026909235994984544),(1410,1523770),(1411,8892344074404737130656),(1412,16711753881),(1413,12617998517),(1414,1376296),(1415,299617156656077804967763263508),(1416,13909241395078958186516),(1417,95119098560648),(1418,15369674953),(1419,1873563973359304792),(1420,292179540974397115527594188822),(1421,299617156656100321315491389460),(1422,1966192),(1423,11879653488),(1424,139100369076372),(1425,3416421),(1426,127008023060646),(1427,114852565098906732856778781),(1428,9408839395470833500310),(1429,1085497267669508272),(1430,12819325054),(1431,12544177830023884120084),(1432,1139548160852983981),(1433,16980025522),(1434,1876102),(1435,139104395952301),(1436,1409068),(1437,16711868512),(1438,138555176222806),(1439,900820542533476504),(1440,7221379648655332684584615657373716),(1442,136905171460262),(1443,9076622340864248823952),(1444,108203214751036998446268454),(1445,954846687443263509),(1446,100617059377302),(1447,2924885),(1448,11400556267445663858724),(1449,140204511707319),(1450,11812544521),(1451,1121520012542263432),(1452,13134626772667739963428),(1453,1387138925356941332),(1454,1697886199932551188),(1455,1607814207385141268),(1456,1245208),(1457,13208332683067693391913),(1458,252563344724350988826827685894),(1459,2393591759715254546336093397655590),(1460,8523368657784919367830),(1461,3088681),(1462,137455463710854),(1463,140204713017564),(1464,1148557009375518910),(1465,16711950489),(1466,95668787273831),(1467,139100369076397),(1468,626473226154834541713504747720),(1469,123314344747336099095494722),(1470,139105000063069),(1471,107598235323386772274618404),(1472,139104396026052),(1473,1139543212245557449),(1474,1080995317913796785),(1475,12580949703387970306068),(1476,1085463728806477960),(1477,11400484201054459166740),(1478,1121523314097307816),(1479,135252481073302),(1480,140200551514246),(1481,1148521269811085446),(1482,9408843898517953052806),(1483,1277980),(1484,8892344074403931488409),(1485,139104999874717),(1486,15385021453372368330777),(1487,89464311009554755215458312),(1488,1835104),(1489,140204712886460),(1490,707149264204234888),(1491,1139548159443689629),(1493,16711868617),(1494,9076761955202617360536),(1495,1080995318115123374),(1496,1148555359034204350),(1498,860284297596444808),(1499,11363464595622852927529),(1500,107598382910851810972770345),(1501,2535603290470436162648534027829268),(1502,131403384955016),(1503,107603142170822828037087273),(1504,1607818055877279780),(1505,94905362591999278646181930),(1506,103367511432038939215175702),(1507,13134568225872584024105),(1508,15938455309578213556260),(1509,107599010140683813456879657),(1510,12581147888163075162148),(1511,95668317429894),(1512,132503030710406),(1513,2190757759251544668352068463411268),(1514,2109620692289638907222691686940680),(1515,110512731136153),(1516,132504641413273),(1517,132506923606212),(1518,9408965512754617917659),(1519,8523220018652425355398),(1520,1139543212849717456),(1521,2941237),(1522,1026913077574344741),(1523,139104999932085),(1524,140204713017525),(1525,1139531116543770772),(1526,797232802361991302),(1527,297081448611686526674397264017548687512426575315386372),(1528,1261056275853246471),(1529,1532085),(1530,104464947290257),(1531,121506639347867),(1532,11363757328498919055396),(1533,1126003273486491802),(1534,3383639),(1535,257522056795314166893839196185),(1536,299617156656059775173943246884),(1537,139104126631980),(1538,89464311135655545251635236),(1539,1396180759362289671),(1540,11437445230550093021225),(1541,1121523315238314150),(1542,1387141124380270633),(1543,7221379648655221950059385349939220),(1544,7708197100478522779962659396091940),(1545,3088665),(1546,119859250946199),(1547,2080894),(1548,11437512782895236112425),(1549,846777346870739078),(1550,89464347790447414392070149),(1551,1139531665762648237),(1552,132506990543017),(1553,16980598910),(1554,13872496543862593617993),(1555,1693419987257696329),(1556,102761941677051505598177305),(1558,84628054328766330044620820),(1559,108203214751036999385817126),(1560,968378385771675801),(1561,102762421323925919114010644),(1562,102762421305910970848714772),(1563,12544222869320035377172),(1564,102762421346446116274118676),(1565,1032473428561955796012945842181),(1566,13134568228071808999460),(1567,102762421346442267177754644),(1568,102762421346442267177951261),(1569,107598567396306945705582628),(1570,136905708085401),(1571,7969961829224420925593),(1572,13134568225872584286281),(1573,2924841),(1574,13134590746069945851940),(1575,139102248345788),(1576,2056441),(1577,9076838520244908998825),(1578,1400686012485402712),(1579,122610177753243),(1580,279805582444863566835836362772),(1581,1139527815861256345),(1582,108203214782563847118823494),(1583,108203546837467422882717769),(1584,1139548160853246157),(1585,11400484171913575432200),(1586,11437373172956055093273),(1587,140204712886381),(1588,1032535083446714748774889324564),(1589,107900466539568310081847304),(1590,65289890285396626838331528),(1591,11363649243207575085076),(1592,1085470876571533446),(1593,11363757329598632009764),(1594,12544339963460102823956),(1596,1139511322649821318),(1597,28412966877252667945926681),(1598,309517654655852345188011106340),(1599,1130507972357013670),(1600,309517654655852345188011122724),(1601,12147990676),(1602,972894629648343174),(1603,116011094679700),(1604,812120101421584147896101838865),(1605,115759001155155279460712518),(1606,1112510068736827588),(1607,11437512780696078565398),(1609,32644797613767974040444964),(1610,65305546110558776927524043133746167844),(1611,89464680070535919931039752),(1612,148568824826174063128862687240),(1613,1860053724232704050),(1614,227807566732857313112256561172),(1615,2941225),(1616,139100973015209),(1617,2039991),(1619,1139546511585804493),(1620,140203907670214),(1621,103368729025234195102449734),(1622,84628054391824420939399176),(1623,11437841569857289994281),(1624,103367511445551387431854150),(1625,10883876259756947587076),(1626,12544182333624451440660),(1627,65305221574669726230795419363173744660),(1628,1148555359906701527),(1629,16175161573),(1630,108203214755541697383677987),(1631,89464347903035205851840537),(1632,10920940892388331929605),(1633,1080981566702690390),(1634,13134568226422339739683),(1635,3088727),(1636,118479416146543790589607942),(1637,1080963974516645942),(1638,487335862188254038473221401601543793688617),(1639,819754096349077556),(1640,1139531664621248625),(1641,11363577188362718978073),(1642,56829486763040181729826283276793995346),(1643,8892344075504718520480),(1644,139104126632036),(1645,84628054184644544429195281),(1646,8892344075504718553248),(1647,89464347776934416151093256),(1648,1139531664621174884),(1649,1139548160853319900),(1650,11437512782895235981337),(1651,89464348029139843910148101),(1652,89464347821974261319671843),(1653,540417582215828345356596821566431277760518),(1654,17978342792608882045847998855509549887244278937122912692387844),(1656,1396215947962236935),(1657,1531274456747122755),(1660,11437445230550361497641),(1661,427444169070258131900660545142605834715170),(1662,71946574860353840919886549875855400968),(1663,299612925305010656780795355165),(1664,1148553161084854494),(1665,2109625641027444592700024500305942),(1666,13134568228071808999492),(1667,10920972448372451778596),(1668,1148517422392934534),(1669,13134563722822712401961),(1670,1148550411970207952),(1671,9408924974859406672063),(1672,119686534117683002794442758),(1673,703177749821822150881258446868),(1674,12544200349122673451028),(1675,279804977834523939713377796104),(1676,26599504347338682325344261),(1677,7221379650771543236788617971671108),(1678,107599010100150317097525289),(1679,132503299268768),(1680,75264745971508706415280280),(1681,1085471975412072605),(1682,255037713202853319576387919880),(1683,9261373532570816012486),(1684,14499438109751106387972),(1685,4169428086949006385193),(1686,262469585527588075253608267780),(1687,1387141124380139545),(1688,84628054184646193965113349),(1689,68916889258320926755881160),(1690,2941239),(1691,272378244514438206082985115689),(1692,100066363900055),(1693,11363649242107861958661),(1694,12581165904211053412388),(1695,2190750330402161762012256058769428),(1696,212947450041573385342862540804),(1697,75565907362117206268002462),(1698,8412688192243150422164),(1699,2231322579063310946032723608133657),(1700,139104396026044),(1701,84628386437707053687554068),(1702,107900798693555476030062617),(1703,93393688858179925933588505),(1704,13171389648178554486852),(1705,2190757759251544686370865824809028),(1706,292180146544152111757304176665),(1707,250093207596888775321025060889),(1708,2810197),(1709,292182262422707962826025648148),(1710,2393564522011522253559766091800596),(1711,139104396075196),(1712,103365435719825),(1713,136904298897534),(1714,136905708183753),(1715,136904701550793),(1716,139102919499964),(1717,29319661241962540315353113),(1718,9372031486712725946576),(1719,9372031485612945875149),(1720,124825944802264998271008838),(1721,13134568224771864559652),(1722,9335038908376978964628),(1723,1022571721747150195846537592854),(1724,999917878962077719),(1725,990910679707459780),(1726,103367511432038939215175750),(1727,8412553066102185599013),(1728,9187446939738518765720),(1729,846777346870714502),(1730,1148550411634393254),(1731,12282405037),(1732,13208440776058035019846),(1733,89464680070535919931039782),(1734,3726625148993387438105),(1735,42041845587366957086274768103795212361),(1736,17114800344),(1737,257522661737785269782520864790),(1738,12138371980050819596356),(1739,1112507869512106132),(1740,9408960997608574730390),(1741,118780098020886115820675078),(1742,65304004585526153747135320181203599366),(1743,136904701427878),(1744,103366957998189880329822233),(1745,103367511405016790554009622),(1746,1582191373794627758048966672064521),(1747,77077323008161509486805144),(1748,84628386433217747979804692),(1749,3800421132487614603289),(1750,12148162717),(1751,4605438757239141006403171110384577788753887270),(1752,421996660355358394052522362193109764456468),(1753,1582191373794258791636246970105860),(1754,14462814860124271362078),(1755,113945612425733335698423846),(1756,2454463749140420897130723569901606),(1757,1855549573843034185),(1758,1607851595344445528),(1759,299617156803705809000379121700),(1760,886458763938104537795170590761),(1761,59489889687644719326842747075712040998),(1762,1148555360108077215),(1763,255046176679849920945535090713),(1764,103365905457305),(1765,1108018015256764582),(1766,107598382910851808959569961),(1767,36573991008492346287743012),(1768,982954919004746136508650536964),(1769,881506399096678750456002289700),(1770,11363464594523139842067),(1771,108203214755541699262816303),(1773,13134568226422340083780),(1774,1337635617702215768),(1775,299617156656059768576068075556),(1777,968391031162069145),(1778,7221379654700699738004498948890644),(1779,36573843380488864300179485),(1780,36573843362459620370456612),(1781,6715371477258046119973),(1782,777463219196379063835288641562),(1783,1148557008569860269),(1784,16845856892),(1785,102763306745121806009704468),(1786,1148553160010981566),(1787,13134590746619634556964),(1788,1148555360443703471),(1789,103366643867824),(1790,11812544647),(1791,990910679573217414),(1792,2039934),(1793,117658549944471),(1794,16711852233),(1795,59489889687644719326815724927050891286),(1796,135252212596871),(1797,77078245480485829914345686),(1798,93091900251237576618647572),(1799,20771662155537440301522509057554415676),(1800,2924887),(1801,2535603290470288584192343247396889),(1802,12655015938597054988338),(1803,126456656478375),(1804,534836342184368728903346888740),(1805,68916889244808478203642004),(1806,12148170810),(1807,13134590743870720876589),(1808,9076798002144061472947),(1809,12483289211),(1810,139104060285085),(1811,135252481073318),(1812,102762421305909871135760404),(1813,15975348768584749072420),(1814,314466089639728553464204509209),(1815,13134568225872584187940),(1816,16712130686),(1817,107598235323386771469148165),(1818,65289890285401574774874257),(1819,1139548160450330797),(1820,16711852185),(1821,8449581680390569533588),(1822,17114816570),(1824,1144036915731415198),(1825,2474746155116667824822939088732185),(1826,12148170806),(1827,16711876734),(1828,29319661241962540181110813),(1829,67404551139950653372268684),(1830,31133566412661804620914708),(1831,9408852908468738457753),(1832,2454463748535957987331105765040169),(1833,132503768998048),(1834,113944653095951862283403284),(1835,20771662155537440301522509057554456636),(1836,20771662145633012960815346511126167597),(1837,1148550408748400774),(1838,84628386437713650757320721),(1839,1148550411903025342),(1840,1139543212648267964),(1841,11400632832487955669028),(1842,68916889258322026468835528),(1843,74357424408490929508909206),(1844,132507124736176),(1845,12544200349672429264915),(1846,102762089264516544363667481),(1847,8052879203663402824205443363217414),(1848,139104999809212),(1849,1080990369708310633),(1850,1080990361453371433),(1851,11437373172956055117849),(1852,13909390023763541131300),(1853,65305221540006800557070358328972984324),(1854,12581134352072405491732),(1855,1396170314471628838),(1856,15385071002865149321257),(1857,136901748514982),(1858,11400484171913575448596),(1859,495231025565569714135125794841),(1860,34155954888289009623515181),(1861,32644797613770723155132457),(1862,11437512780695071825939),(1863,8117414157133011845148),(1864,8449581680390435315910),(1865,93696104699460626340290579),(1866,89464348029142592689324040),(1867,93096623225728386392686612),(1868,973052003153381909922811265028),(1869,11437445230550092947478),(1870,1582206226354241226135316910358532),(1871,1139540463197839517),(1872,11363464594522804396052),(1873,117108257234972),(1874,9261373532570748764310),(1875,9335160504465392599098),(1876,2048741264040418498981349084528648),(1877,12147990681),(1878,12147916828),(1879,13171443665532405186568),(1880,3456776132010745004018079223040450416768843780),(1881,9187478466035421749398),(1882,846786653983331405525146026057),(1883,12064467880474358890500),(1884,218258830065735),(1885,139105000063163),(1886,102762421292397422382063641),(1887,139103053717532),(1888,1967574486820059665611604044750868),(1892,9298136362446528184406),(1893,10957834409676634619940),(1894,990910679707459718),(1896,107598567396306946577735716),(1897,564565343267803042475728511001),(1898,135252481073175),(1902,114910307860625),(1904,15680218908594258329668),(1905,2039862),(1908,9224480051020600803506),(1909,140203773485158),(1910,1135024766056366199),(1913,1121505171081592934),(1914,16845856894),(1915,84628054283725385901481992),(1916,12752183431),(1917,623990696393527666154492207129),(1919,983159),(1932,128658230165717),(1936,1026930674324283433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x772165ccc31425 0x1cc20eecb0d091a 0x22dc0ee448d972a 0x266c77f86af1082) (w 0x13444e341dd9dfe 0x1f361cc8b808da7 0x2c8c5308a9f1871 0x19a460148998702)) (q (w 0x23c606088ba916f 0xa9a483c4070735 0x29c445e49819cde 0x2d924cdc019003a) (w 0x150c6be44118822 0x6ce0d98980937f 0x260628680bb1321 0x120a4c8c01f13b5))) (q (q (w 0x14f24edc019003a 0xc4a29eca4b14c2 0xe0440e43138df6 0xe046a8859c903b) (w 0xdec4224a098b0e 0x2a7e05d8d5c908b 0x12025a1c4d11041 0x311a04cc44b0132)) (q (w 0xe3a5b2c6a306f2 0x172c68e4b9587e2 0xa3c6ea4ba98b0e 0x327c2da41b38366) (w 0x1a3c3458a6e9767 0x30ae00f811494df 0x2d6261cc1b9055d 0xe0473c4c778702)))) (q (q (q (w 0xe342ce4c91984e 0x330e206805e994b 0x3b8231cc6390625 0x1682677c8150d16) (w 0x3adc1d243f587ea 0x6400d82c299eb 0x354605d8a6699ef 0x30ba56cc29d15b1)) (q (w 0x1a747104d5d8396 0x32960db8ca49afb 0x23d26eac1cb1261 0xe7c6bc48f58396) (w 0x72c2ea85b5154e 0x376660187169af3 0xeea54dc0a91535 0x36562ed83811b2a))) (q (q (w 0x370a6f0c4050c7d 0x370e24f85d70742 0x34ea34bca870d2d 0x2abc2324d3b817a) (w 0x388605e838d1a76 0x2f41c68b8b1a75 0x34ee0cd81d29717 0x244262ec5c718b9)) (q (w 0x2e5a71fc90d1756 0x11446ba4e6f817e 0x39e606681129aeb 0x23921fac3ef07e9) (w 0xdcc1b789af1852 0x30a65258c6886e7 0x2e9a634c63b0e35 0x6ac52e4ba78df6))))) (q (q (q (q (w 0x3ade12185b094bb 0x2262761ca951671 0x167c4dc4ec58bc6 0x1d9a763c37506de) (w 0x302c4de4005800a 0x1f623b3c9b3134e 0x1e3407f41db83b6 0x17ac0f9478d94e2)) (q (w 0x2a5450549bd806e 0x38e00c80e29817 0x314a767c01108c9 0x126c22f4c538d9a) (w 0x172c5dc4ed78886 0x17242304ed98b0e 0x20cc12c868088c3 0x110c24c8eb49db7))) (q (q (w 0xdc41ba85ae9dbf 0x20b641687d89dc3 0x161c5a486ed04d9 0x376c23146ed94ee) (w 0x376e29387149693 0x6ec01680131791 0x188c3334013809e 0x7c2016c6810d06)) (q (w 0x7400b801b1766 0x2f2641485469767 0x1662772c03703e1 0x74a773c36f06ea) (w 0x260a777c2df033a 0xf746b74ef19b56 0x2e9e2958ba69adf 0x3bf629583290e39)))) (q (q (q (w 0x1c7260fc527183d 0x297c4064eff9806 0x3c0e3018bc69e03 0x2992782c4991869) (w 0x32ac3764a658512 0x30d2376c3a117fa 0x30d624c8a67155e 0x118a189c6330625)) (q (w 0x93c0ef4cab8d22 0x3c1e3158002849f 0x3aea784c6330005 0x1b142e14ebb8df6) (w 0x23ae36488ea8b87 0x2e82393c6bd0e4d 0x2fc4b04f0b8a46 0x212e0ee884a9e1b))) (q (q (w 0x37ba426c1dd1099 0x1a745604def863e 0x30be35b8c2e9583 0x3b7a208c01d0821) (w 0x77458c4edf8d6e 0x118635b84609633 0x324a6c9c5d71b25 0x1aec6aa4f0f836a)) (q (w 0x357635d8d5c9aab 0x23d24dfc6b3137d 0x77460048f58b96 0x21ee0ee887a9803) (w 0x2d9a2fac6f10be9 0x125c54f46f18b92 0xb661ba82d8953f 0x3942002c0770009)))))) (q (q (q (q (q (w 0x1adc6e140778b96 0x4e1c2801296cf 0x27b26e1c6bb1c85 0x7745f749ed99ee) (w 0x33b63438cec97df 0x2882721c6f51735 0x1b240a04a218d9e 0x26fe24b89be8283)) (q (w 0x23d24c0c4971301 0x181c2fa48f58d72 0x181e35b86f08beb 0x12378c1dd153d) (w 0x1aac03b4005802e 0x1de2ef8538802f 0x282229cc6cd1501 0x12ac44c4a098b92))) (q (q (w 0x2a0605e8e7a9133 0x363a009c0ab0025 0x1ae46bc40ab8b92 0x33b62218cec953f) (w 0x2d261c3860f1691 0x24c21c4c38908c9 0x35e614886ef1dde 0x25d26c7ced71041)) (q (w 0x16ca4c7c98f0dde 0x2762728c01d0036 0x302273dc5d30b8e 0x273a3d0c5870f42) (w 0x3bf2777ca8f10f2 0x1bdc38a4efd8c66 0x3c4e1458b049e23 0x319278ac0c5172d)))) (q (q (q (w 0x2b443d4da39b46 0x29d45fe8da29e2f 0x1b0456d4da381b2 0x3c762c685ae9e37) (w 0x11ca78fc3791b01 0x1ee41044f23920e 0x318e63182ae9e4b 0x1b7a793cca312f9)) (q (w 0x16a63158ce30b52 0x318a794c3ab1b01 0x36ac48b4f2b815a 0x319248bc911120a) (w 0x34d462f4f2d8522 0x954076843e9e5f 0x1b0c14d8bad00e2 0x3cc61bd8dfe887f))) (q (q (w 0x28aa799c0790275 0x2eb21c8c46d0722 0x1c62515c6c30536 0xe7c1e54f359e16) (w 0x3ce6349859e9e6f 0xb1c0e781cd1385 0x35c44354f3b858a 0x3cf614d8c309ae3)) (q (w 0x293a79fc5e11619 0x177c5394a4f8d26 0x1be428c8ce29e83 0xa5c1028bc29e87) (w 0xb6616c859c9e8b 0x27127a3c7011761 0x35cc23147678ece 0xe26059838888c7))))) (q (q (q (q (w 0x2db2109c5ff0425 0x27c6c74d738d92 0x1a7c52a8e669b1f 0x20fa52ac5510d32) (w 0x172c5d481b11c56 0x1f245fe88249c57 0x3b4e769892e9ccf 0x1274742c0d91d09)) (q (w 0x3b7a7a4c0b514ca 0x25aa6accf051ab2 0x1c044d1496b82a2 0x143409b4f4b8dea) (w 0x17740d881ea826f 0x3d3e5d88ba09e9b 0x198a7a8c44508bd 0x3ba22ffc5ff04a6))) (q (q (w 0x3d4e73887170bee 0x1f2e39787190f96 0x3d56318853316dd 0x30024a2c2171289) (w 0x3d660dc8f579b9e 0x33727adc2891081 0x366c65b4cdd8a52 0x17cc0cf842d104e)) (q (w 0x19ea0aac4f102aa 0x266c0aa419f8c5a 0x298440182df05c2 0x1f7420983750fc6) (w 0xb1c63d8dc30fae 0x110c23b80d90522 0x2d8a0aac6e9093a 0x5521bacc091a6a)))) (q (q (q (w 0x10fc0f041558d76 0x104e2e889e883c3 0x2762216cca90fb1 0x1aec6d1443f952a) (w 0x17461d0866e89e3 0x17ce144828b12e5 0xa82337c1b91885 0x10b24cdc8c10c4e)) (q (w 0x18c46ed442d8b8e 0x4ec1fb871093d3 0x2a560578df287ef 0x2b1c36a4cb794c2) (w 0x14a428d83e6958f 0x1b5453f8c649b37 0x140c22d82d89b47 0x6f46e842d98a12))) (q (q (w 0x140e7428a6688b7 0x1864284c1b91c5d 0x376e37a8ce29ba3 0x37ce2618ae31e51) (w 0x193a742c4d51741 0x30ba20ac41510aa 0x215625286ab158e 0x7ca0a8c1511ded)) (q (w 0xa6c1694ef7836a 0xe842e985b29e53 0x5644264f5d8d5a 0x30c26b81189ebf) (w 0x271c30c80169ec3 0x20340018b0d1672 0x171c3ec4f638fb2 0x7c0fd4f65901a))))))) (q (q (q (q (q (q (w 0x30ae0108c2a83f7 0x2f459182d91131 0x1b543ad886d0152 0x7741c084ab0bbe) (w 0x177c25e8c008eb7 0x3d361328f4c9133 0x3c127b3c52308d9 0xf943204b4f969e)) (q (w 0x130c6bd4f6987b6 0x3db637d87189ed7 0x3dbe1ed83e50c7d 0x3b427b8c7b51809) (w 0x3dce15688390d26 0x30127baca7918bd 0x14d27bbc8f50cda 0x12ec36a4535897a))) (q (q (w 0x36a60578da89ef3 0xa6c36181e11759 0x2f3c10682e483c3 0xbc4153420d8622) (w 0x2f72172c28b0372 0x191c78e4bad8dfe 0x3c762d58d6e97bb 0xa240e5845717f1)) (q (w 0x150c2414457835a 0x3df60e584609ef7 0x3dfe133826115d1 0x16725a8cb510559) (w 0x161c7268b9f0762 0x29ac3b085e3036a 0x120a7c0cc6f0f9e 0x2ff42788d77141a)))) (q (q (q (w 0x348436f44f181b2 0x2f347824d218db2 0x35de03d817e979b 0x35b2772c5d71dc9) (w 0x2e743c74f838862 0x26ea5cec4431b52 0x21fc38887850c3a 0x2d0405182d88c3b)) (q (w 0x30ec5918a611d8a 0x339475840a38bc6 0x28c3d842d98522 0x28e01b84af173e) (w 0x31ba4ddc5e10da9 0x2d0635785e11532 0xe940188d9d0fe1 0x72c0e3815b0822))) (q (q (w 0x29d41648c650386 0x120441288770ed2 0x364221886b17fa 0xcc0be81008823) (w 0x5f6374826c8203 0xe042f18ecb173d 0xe846814c3b8b0e 0x3ac60d681ea9a07)) (q (w 0x34ea762c26703e1 0xfcc2d041e783ce 0x3ba21f9c61b044e 0xf9c7984d3b8d36) (w 0x3cc61928b389d97 0x259a7acc5d91eb1 0x3c5a7c2c1dd0d5a 0x17cc1534f8781b2))))) (q (q (q (q (w 0x4160828d389f13 0xb24162815701c1 0x3e2e18f8b309a73 0xdac52c82590125) (w 0x322c3924f8d86c6 0xda4248843c9917 0x24e73480930d02 0x11f434881f90b6d)) (q (w 0x224444788030f4a 0x1bbc04986450e4a 0xe847c6830b132e 0x37f44fd89f90a86) (w 0x1ae450386c1092a 0x1b6436f827f16e6 0x274c4ff82bb1526 0x2b7471c8f271402))) (q (q (w 0x1cec50340939612 0x296454b45b7940a 0x37f462886bd1bf2 0x2dcc4fd85b704fe) (w 0x30bc53c8e2e8b6f 0x38e42db8a00911f 0x200c5b340938126 0x16de3ed87dd0f4a)) (q (w 0x38e450047dd8a86 0x20ee30c883a9123 0xdd253cc19106d5 0x27e453d8a978742) (w 0x2c244e986df09a2 0x24b4651897d0512 0x252c5d48a0494f7 0x2d9e1b58d1f0636)))) (q (q (q (w 0x1ff40f68c890ea1 0x211c06e864d0f6a 0xb34645877d1092 0x1f742a183a11aba) (w 0x138c26889fb13f2 0x22e44d789e5092a 0x161c35881b10bc6 0x265c02486ef0396)) (q (w 0xd944be834102d6 0x281c58489d318e2 0x252c12e892d1526 0x6140a6806d04f2) (w 0x536141827313ce 0x281439d8b7313f5 0x2a4c503814d0636 0x2c820a6ca7b12ca))) (q (q (w 0x1cec5b38a050216 0x27e46ae88431646 0x27ec268897d0d3a 0x2dcc36f8ca30db2) (w 0x2a4c5038b0913a6 0x27fc0a68add13fe 0x24b453d896515ba 0x18ac39d8a04829b)) (q (w 0x2dcc71889fb0b4a 0x38e40a689fd0db2 0x290a049c0931122 0xb845e1811d023e) (w 0x6441a0414d8dde 0x2ea23a8c36b06c6 0xbc1df477d9076 0x2ba43bb84210e12)))))) (q (q (q (q (q (w 0x2b0462943bf9912 0xa2c377826c9077 0x1eac0f3489183ba 0x1ec3b580650742) (w 0x25ac1218db10012 0x29c415580ff01fa 0x2adc3b48e770592 0x203c40c8a7517fa)) (q (w 0x36405a828903ba 0x79e27e8c568013 0x3042121c6530cf9 0x13c23d5cb2310fe) (w 0x13c635585d30742 0x11fc23e80d519e9 0xc44106814881ab 0x252e2898ed6841b))) (q (q (w 0xdac1b283470bf9 0x2796139836292d7 0x27ee034808d18d9 0x29424ffcae50561) (w 0x12fc6d34a43969e 0x2b061a18f4694f7 0x2b9606b817501f9 0x1b1c2a88a550e61)) (q (w 0x10d42698e9094ab 0x27608f809c969f 0x3de25b3c1e70291 0x99460e4b738bc2) (w 0x12e401b8f2a9823 0x314e18f8d48983b 0x37ea62bc28b05c5 0x6e444c4c8b8616)))) (q (q (q (w 0xc846e44cf58516 0x1b1c5c8848c9b63 0x22c1e38eda891b 0x385c0fe43c782c6) (w 0x9fc1b1836b078e 0xdac1418340878f 0xd044f24dc986ca 0xc246e4818d179e)) (q (w 0xa2c17a82a693cb 0x1bec1858718979f 0x385e39d8e009bfb 0xdac1b282770681) (w 0x4f6267813c9db7 0xb9a267c31f1c6d 0x1cc271bc33d053e 0x3c9e36486f50692))) (q (q (w 0x3d4454d81bd14b9 0x29765308c2908ca 0x2a92795c2590ccd 0x3d1e30c875d18fa) (w 0x1d441b2827d0681 0x12c41eb4f8d8616 0x3e46196887a9f1f 0x319445f89ad102d)) (q (w 0x1cfc468481794ea 0x23ac46c8ba10d86 0x1b4033806f0b82 0x26b645380210046) (w 0x2e9c7c9c73711a9 0x8401188eb11b2 0x17044d686c311a2 0x229c036806700de))))) (q (q (q (q (w 0x1c645fb8862935b 0x26b439b88d50616 0x1bc2e088eb11b2 0x84011806d00ce) (w 0x229c36188d10d32 0x19c03785c1067a 0xb6a475c8a700da 0x170414f88eb067a)) (q (w 0x1b403380230042 0x2e8216dc8a700de 0x391470448eb8e82 0x169446349ad914e) (w 0x45c0ca88c29f2b 0x7c01084950942 0x3be61a48ef89f2f 0x234439b8f99982e))) (q (q (w 0x3e6e45388d51946 0x6e444c84d71129 0x2c1c46388b316f2 0x1cf444f88cd19c6) (w 0x2364177831f06be 0x1a8435183490e32 0x228c14582d705a2 0x229c0118021135a)) (q (w 0xb5e7cd852305b6 0xb5c5d0873f1f31 0x1b6446842d7914e 0x3be445342d785ae) (w 0x328c4684899982e 0x229c44c873d160f 0x338e6978b969133 0x17840da8b5d0da9)))) (q (q (q (w 0x2d41458a5f118e 0x3be645d84b51146 0x3be47cecaf91139 0x1aa416d8023003e) (w 0x233465188d1135a 0x229c7cd82d71132 0x65443789409df3 0x3e6c4d68ef9112a)) (q (w 0x27a41f342d785ae 0x2d4c1a486551bea 0x226446682d7182e 0x382216bcf9b114e) (w 0xb5e45382d70d42 0x2e84453873f160d 0x2cc459c42d785ae 0x229c16b8f9890df))) (q (q (w 0x226629683e685af 0x43c4d6c18b172d 0x2e5a4f4c09f0176 0xd740fe4b078642) (w 0x17547b28d49113a 0x1cdc43688d50daa 0x34bc39e8a4b119a 0x1a9c00f8b611156)) (q (w 0x236436687d90d9e 0x8401182d10d92 0xb5c36188d105b6 0x17547ce4b31914e) (w 0x1b343ec8023003e 0x229c16b86c311a2 0x1b3435386d48d9b 0x22fc7cb873d119a)))))))) (q (q (q (q (q (q (q (w 0x236436188d10d9e 0x2d4e45382d70d92 0x233457cc01f15f1 0x236436188d10e7a) (w 0x229c01182d70d92 0x235462988c69c13 0x300459c8737036a 0x2adc704889d181a)) (q (w 0x23343668b5310ee 0xa2c5988f970e7a 0x1b3c45f86c311a2 0xb6c16b86c911b2) (w 0xc6c7c946cd914e 0x234436488d9159a 0x228c45382d70d86 0x22aa366cb970d9a))) (q (q (w 0x361c4514acd9f2e 0x1b3417b82f31672 0xb6e45382db172e 0x1cfc38c852b1185) (w 0x236436188d10d32 0xc8445382d70d92 0x1b0c4688f9305b6 0x229c16b86c911b2)) (q (w 0xb6e52f88c685af 0x51c366c31d1671 0x2cc6643846e914f 0x1c0a57cc02315f1) (w 0x1b1c2494703806e 0x321e6118be696a7 0x124c39686a31ea5 0x305c61186c708a6)))) (q (q (q (w 0x361e45f80250042 0x51c02d812907cd 0x1f40f741298296 0x3c340874e099bbe) (w 0x3be60c5801f0042 0x11042218b53117d 0x16d25a9c0250042 0x3b7c60481cb141a)) (q (w 0x9465487d90742 0x100420b4a0d85ae 0x8426581109e1b 0x15446c34f53803e) (w 0x2bfa6c3c8bf182e 0x3e5e00f80210996 0x3d827cccf6d11a9 0xbcc6a84f61832a))) (q (q (w 0x225426b81109f37 0x8405d80ad13ce 0x1bc0368067003e 0x35dc07f4111813e) (w 0x35de45a801501fa 0x3e7e4598dab1139 0xf9a094c3110251 0x168c7b143118c62)) (q (w 0x1d0c4668d8504fe 0xd0c1b38ba711aa 0xc2436880250046 0x3a7c7c988d8974f) (w 0x101c2c28495174e 0x52c02f840d0802 0x37a2200c0670612 0x2272203c1ad0baa))))) (q (q (q (q (w 0x32a43ec84071842 0x103445182d7004a 0x51c0a284950632 0xf6c219812f0b0a) (w 0x305c58282f900da 0x2e9e3a188cd0e6e 0x3a7e36286591759 0x1f6457c84071139)) (q (w 0xc6424a88a31d3e 0x17c2a784fb0afe 0x305c4668ba707ce 0x19c39b82f90e86) (w 0x2c1444f82d700da 0x330c27d4ba78802 0x2e9c46a83210e3a 0x1006200806d00ce))) (q (q (w 0x13ec38e822b06d5 0x100418e806d0252 0x8ae13c836a8253 0x2e9e46a8743119a) (w 0x4a6200831d0252 0x22bc0a38343025d 0x253a200c06d063a 0x305c466840100be)) (q (w 0x1b403387370e86 0x100609483e507ba 0x52c0a28315025d 0x100446a848700be) (w 0x19c09483dd07ca 0x32a4464412980da 0x23c45cc88b3184e 0x5160c78129004a)))) (q (q (q (w 0x22ac19780d91aed 0x339453d8817117e 0x21b40a28b610196 0x1f445258a750f22) (w 0xc644518a670f92 0x1cdc3a18c17119a 0x2c14148832111aa 0xb5c35782bb004a)) (q (w 0x4a404f85610262 0x51618482ef031e 0x1cdc60b834306c9 0x5147cc8145031e) (w 0xc560a28cd08297 0x335c0dc80771165 0x2e6c0f388a31176 0x231c37c8149064e))) (q (q (w 0x18c431583e700be 0x19c18a88cd1cc2 0x227c0c782d70d5e 0x51438e86030296) (w 0x63c0a28364862b 0x33740a4840d1a1e 0x1b41f3812f0866 0x305c0a58145031e)) (q (w 0x23543a188cd0e6e 0x2b2436a4401862a 0xa4435782e10fca 0x9ec1b3481785ae) (w 0x46c2e98817065a 0x1f640a484951166 0x17c2bf858119ae 0x19c1ed854f1d3e)))))) (q (q (q (q (q (w 0xbe43748145031e 0x305c44f814b160a 0x23543a188cd0e6e 0xf7402f427b862a) (w 0x9ec09784010292 0x63c03680670296 0x121c5d3414b828a 0x9ee0a58145031e)) (q (w 0x305c4668343115d 0x52439b8743025e 0xf9c60f805b11aa 0x52c0a2818f00da) (w 0x3bf446a412f84f6 0x9ee39e8737119a 0x52c0c781450455 0x235419380ca828b))) (q (q (w 0x105c3a184d309c2 0x15fc2c08145119a 0x9ec60b86ff0a9e 0x4a40a5812f07b6) (w 0x3e7a065c067031e 0x9e44958b13086a 0x170c3ec82d7003e 0x32e445f80250046)) (q (w 0x36ea094c6fd0caa 0x397a097c4b509e2 0x363c29f84fb0686 0x21b45fe8a61104a) (w 0x140416b806d10d6 0x32e445f8319031e 0x4a402f86fd0caa 0x3bc4518ef916c2)))) (q (q (q (w 0x1d0c46685251176 0x14ac46a8737182e 0x32c29480671b36 0x3d94310867a8253) (w 0x22cc21a81290daa 0x32e425a88bf025e 0x170c32a8b610fb2 0x305c4668ef90dfa)) (q (w 0x22ec39b874301de 0x366c295852511aa 0x1abc01280230196 0x196432140cb85ae) (w 0x35240a2cf650253 0x1cfc60b8749119a 0x2e843a288d50642 0x14cc1f3414b8196))) (q (q (w 0x6e45ad422b8a3e 0x227c46388a3016a 0xb5c59b8ddb064e 0x2b7a13dce431176) (w 0x9ec11583158c46 0x1abc36a8877156e 0x308c3a488cd05ae 0x390c45d84ad0642)) (q (w 0x1cfc60b874511aa 0x9ee0a580cb1742 0x231c30181b9128d 0x2cdc6ed871d113e) (w 0x21b459183150456 0x9ec44a8ef90daa 0x12b40a581290fb2 0x305c72183211176))))) (q (q (q (q (w 0x1d2439f88d5119a 0x1abc0658ba10e8a 0x361446440cb85ae 0xa2401280231d16) (w 0x2e5c17e8c6705ae 0x231c59b889f0196 0x1bd45f388a31bb6 0x52c57c889c8297)) (q (w 0x153c46083e68297 0x198c70f8733118e 0x9ee466806f0fb2 0x3d6424a8afd1155) (w 0xf9c4cd83ff118e 0x2ec413d86c51bea 0x2dbc301830b0576 0x1f3c535831f113e))) (q (q (w 0xb5c38c82ef14ce 0x230c0658b970222 0x23345f388a30e92 0x3d6213dc6f50296) (w 0xffc4638585092a 0x230c15d83e71336 0xb5c5f388a30e92 0x2dbc301830b05de)) (q (w 0x9ec1af831f113e 0x52c46686f50e32 0x3e1c4a08894862b 0xb5c2a78453100e) (w 0xc9e45180cb172e 0xc541ff87290b01 0xcb41af832707ce 0xbbc185812b04f6)))) (q (q (q (w 0x32c036871916de 0x23345f387491186 0x3e720a5c6f50296 0x9ee011801f0bc2) (w 0xc4438e42db85b6 0xc465f3831b0df2 0x12d445f8f531129 0x2adc43b86d50936)) (q (w 0x22ec16d80cd14ce 0xbf408882d70d5e 0x2e5c59b889f1146 0x15341f343158196) (w 0x8456d83df194e 0x254c4594327804a 0xc9c45f88ab094a 0x230c1888315092a))) (q (q (w 0x236439e88cd0e7e 0x3d0c1cb43278296 0x1b5413d88c70c56 0x299c525886d064e) (w 0x228c08882fd062a 0x230c59b889f0622 0x236439e873f119a 0x2e5c16b86af0296)) (q (w 0x147444c414b8196 0x1a0c13f8b00862b 0xc9e012801f079a 0x377c18d81ad1145) (w 0x227c44e81cb15be 0x97413c827f0fb2 0x1abc33d86830cb2 0x12b460b832705ae))))))) (q (q (q (q (q (q (w 0x10242938ba10e7e 0xc5445d83fd0806 0x29a464e43978296 0x2fa445182890176) (w 0x32c2808b9705ae 0x305c5a984ad09f2 0x13d428c8ba10e7e 0x10060a583151176)) (q (w 0x2e5c451827b1bcd 0xae44ca427b8196 0x231c13d8145090f 0x114c20087130c56) (w 0x13d45d0873f182e 0x14041cb83e70a32 0x9ee0a583151176 0xc5628c852707cd))) (q (q (w 0x2e843a4827b1199 0x18020a5c14b062a 0x19542678ebb0422 0x1cfc4668c170c46) (w 0x52c37b806f0e92 0x231c6298b3884f7 0x21b43e98a5d05fa 0x3d4c5b084b50daa)) (q (w 0x44416d8de7117e 0x22d400a88a3019a 0x2e5c16b86af115a 0x14040a585ed0196) (w 0x9ec46185231176 0x52c37b862314ae 0xc56136886a85b7 0x140418d84871b0d)))) (q (q (q (w 0x9ec46185231176 0x305c2e187d90b9a 0x52c01280230e7a 0x26c21cbc2db119a) (w 0x2c145a983df05e6 0x379c45f8ac10aa2 0xe5c45182890222 0x305c2e187d90b9a)) (q (w 0x8416d88cd0e7a 0x2e5c16b80250046 0x22ec280814b0196 0x9ee13d88c30a46) (w 0x1bdc16dc6230e29 0x100613d814b072f 0x121e13d8f110295 0x227c46382fd1d11))) (q (q (w 0x1f6424386290c4e 0x233439e8c170b86 0x2f9c45182890802 0x8c0a586f704f6) (w 0x32c5cb82d7004a 0x2a840dc8e628297 0x2b3436a427b8512 0xb5c3578b2310da)) (q (w 0x3b647ce4401917e 0x1d0c4668023003e 0x1004243c14b11aa 0x1f6465c88c7028a) (w 0x8c2e186550c42 0x230c39b8c17004a 0x180c3a188cd0e8a 0x2652278c14b11aa))))) (q (q (q (q (w 0xad445d809f0a26 0x4ac27f86a308a2 0x1b42a7845317e6 0x1cdc60b80cb172e) (w 0x52c46a87451186 0x100457e8da68257 0x231c7b18ba9092a 0x4ac1f384330c5a)) (q (w 0xaec01285ab0baa 0x1cdc60b86d105ae 0x1d0c46687451186 0x227c278814b11aa) (w 0x4a460b412b83ca 0x23543a188cd0e6e 0x4ac3ec41298296 0x8c00f8f9d0252))) (q (q (w 0x52c46a8743119a 0x12546d388aa8257 0x305c16b82bb004a 0x23543a288c30e6e) (w 0x129445f42b58296 0x114657c88cc8803 0x13ee0a588d50e86 0x101c24a8aff0569)) (q (w 0x13ec44e81290fb2 0x227c181812b1146 0x2e5c16b801f0042 0x23543a288c30196) (w 0x32dc45d412b8296 0x15f436a84d310da 0x254c21a8b61056a 0x22740e588551166)))) (q (q (q (w 0x3a7c22987d91626 0xf9c46381450a9e 0x7c31286350c5e 0x2e5c16b86af0046) (w 0x230c39b8c170196 0x23543a188cd0e8a 0x2bf415a44ff8296 0x23543a288c3092a)) (q (w 0x8c2bc451d8296 0x233439b8c17004a 0x1a640a588d50e86 0x121e6de84868a53) (w 0x51428e85290fb2 0xf9c219862d118e 0x227c09586ff0dfa 0xb5c357860309fe))) (q (q (w 0x1d144618737182e 0x52c46a8743119a 0x51430c84868257 0x305c16b86af118e) (w 0x23543a188cd0e6e 0x9fc59544878296 0x17542e9889d1166 0x1d0c46687451186)) (q (w 0x33e227fc14b11aa 0x2b0452a8b05065a 0x1cdc60b82d70042 0x52c46a87451186) (w 0x283445d451d8fb2 0x3d7444a86931ec2 0x305c357801f1b56 0x23343a288c30e6e)))))) (q (q (q (q (q (w 0x72c0a588d50e86 0x2a5445d452985ae 0x22cc4a98b4f16c2 0x228c28e88bf0a52) (w 0x298427d889d080e 0x21b453a8bfd14ee 0x9424386d510d6 0x1d1446182d70d5e)) (q (w 0x23541818743119a 0x13fc0658b970296 0x1002243c12b0fb2 0x254c0ca88b31c9e) (w 0x230c39b8c17056a 0x23543a188cd0e8a 0x361424344018296 0x1cdc60b80250046))) (q (q (w 0x52c46a8743119a 0x287c46444878802 0x4ac39b8c1709fe 0x23342438b3904f2) (w 0x13ee0a588d50e86 0xa2418081110551 0x230c0658b9705ae 0x4460a588d50e8a)) (q (w 0x3024294c32d06c5 0xc5c3a188cd04f2 0x228c589889d0fb2 0x2ce443b8ab70222) (w 0x29d400f8023090e 0x1abc27d86d510d6 0x52c46a840105ae 0x22cc21a867e8223)))) (q (q (q (w 0x1a4c2d88f5d0c8a 0x72c28e88bf0222 0x4ac3a288c30fb2 0x29d43a188cd04f2) (w 0x2c4c44e886b14ee 0xb5c35784fb0daa 0x2ce40a588d50802 0x44600f8023090e)) (q (w 0x3a7c33f843307cd 0x9e408885c30cb2 0x8c09584871672 0x230c39b8c17004a) (w 0x23543a188cd0e8a 0xff40cf41118296 0x72c71588c70222 0x227c09487d905ae))) (q (q (w 0x9fc44e825d04f2 0x52c46a8743119a 0x26541ae8a908257 0x22ec22987330d3a) (w 0x305c28b84f5175a 0x14043a288c30e6e 0xb5c22b88a30222 0x22742ea8279113e)) (q (w 0x1f643a188cd04fe 0x9740a588d50252 0xa741828864833f 0x1bf431086008803) (w 0x231c095819f07ce 0x100410881cb1c56 0x227c16b84571146 0x1f6413f889d0baa))))) (q (q (q (q (w 0x4445fb825d0252 0x1cdc60b806d0196 0x1d0c466827900de 0x442095c14b11aa) (w 0x72c71588c714c6 0x227c09487d905ae 0x9fc44e825d04f2 0x1d0c466812b0cee)) (q (w 0x21b20cfc14b11aa 0x1b5405380b90c3a 0x114c5a9849b132a 0x13a428b84f51176) (w 0x4ac32a819f07ce 0x100458282910dd2 0xc0c2ea84571146 0x9e413f889f113a))) (q (q (w 0x1abc45a801504ba 0x1cdc60b8b9705ae 0x1d0c46687451186 0x2fdc280814b11aa) (w 0x1f6403680cb0222 0x654087412b8252 0x8404f80af112a 0x230c0658b97003e)) (q (w 0x67e0a588d50e8a 0x26545dd860309fd 0x2c1437482fb033e 0x3bc24d88a30802) (w 0x13d445d845316a6 0x1cdc60b8b970a2e 0x52c46a87451186 0x32c0888bf70a02)))) (q (q (q (w 0x84609487d900da 0x305c0a2862109fd 0x23543a188cd0e6e 0x4a609487d90296) (w 0x233431284f1113d 0x1cdc60b86fd0e86 0xb7a0a2c14b11aa 0xbec100886b0916)) (q (w 0x180436a82910dd2 0xcb41a184a5160a 0x15b421a8e5f1166 0x22fc09481450cfe) (w 0x1abc37e86551972 0x305c0658b9705ae 0x23343a288c30e6e 0x4440a588d50e86))) (q (q (w 0x2d4c58740cb8256 0x22fc7cb8551056a 0x22ec193819f132a 0x14841fe84030812) (w 0x140410880cb07ce 0x305c46188cd0222 0x235439b87450e86 0x32e16b86af0296)) (q (w 0x234401280211b31 0x36ac45f41118196 0xaec0128b611b02 0x4a606588d105ae) (w 0x38ac5cb8f5511a9 0x22fc44f88c7173a 0x133412e82790726 0x2d8445d8683079a))))))))) (q (q (q (q (q (q (q (q (w 0x2c246b2843111ce 0x1f640e586bd003e 0x9406588d11952 0x4ae57c889d05ae) (w 0x6c418c83d31671 0x36340518b971146 0xb5c45a8015106e 0x227c0d689b68147)) (q (w 0xb5c144825d04f2 0x32c54988d0828b 0x67e6b788c68297 0x22fc1d089bf103a) (w 0x30ac5d0849509a2 0x1ad400f802116ae 0x227416b85ab11a2 0x84606588d915f2))) (q (q (w 0x8445b080af1d59 0xf747c142b5813e 0x16ac1ee8d6c864f 0x3acc44a43d38296) (w 0x8423080a3117e 0x72c06588d1004a 0x67c57c889d05ae 0xf4c2198ba10aba)) (q (w 0x22cc1ed806d056a 0x28e0a585ab064e 0xb5c0e581450cf9 0x22520cfcaf9113a) (w 0x67c04f80b50422 0xc9c45980a31146 0xf7403785ab0cce 0x367c46440a38296)))) (q (q (q (w 0x9401180a3033f 0x367a051c0cb11a2 0x32c46880250046 0x227409487d88423) (w 0x32c4688e3915f2 0x279c10883271166 0x1b4033814b0146 0x175c0cf40a380de)) (q (w 0x32c46880250046 0x1cec18888d48253 0x4ac6ab88d91146 0xe4c45d8ba1118e) (w 0x137c45f8b610806 0x133427283cd09b2 0x4a4459843111ce 0x7c0518af9113a))) (q (q (w 0x32c46882d7004a 0x387415840a387ba 0x23545e588a30257 0x2ce42e08ebb060e) (w 0x1b40338f4d1262 0x21243da87df00de 0x72c47e88431646 0x2d5c475419f85ae)) (q (w 0x32c468801f0042 0x67c7ca42b591b2 0x9401185bd0fb2 0x1bc1ee866511b2) (w 0x2322051c0a3119a 0x44445f8dab15c6 0x44606588d105ae 0x23520cfca491671))))) (q (q (q (q (w 0x52c05143118e8e 0x382c61183108147 0x2b7436d866309a2 0x23341ee83db00de) (w 0x2d5c5d086bd0e3e 0x32c4688021003e 0xc9e0c580cc8297 0xe4e0658d9111a1)) (q (w 0xf4e06586df11a1 0x6ec0d484231891 0x227c6e383810c22 0x11ac58987d9118e) (w 0x22b445a801515ba 0x32c4688023003e 0x8e16b80d91166 0x28c1f3c1fb1139))) (q (q (w 0x100639d88d48147 0x32340658a8311a1 0x102406588d109ba 0xf2a211c0a3080a) (w 0x2344012801f09ca 0x28c1ff84050196 0x114e1c982b48863 0x114c46686310801)) (q (w 0x2e84051839311b2 0x34f422e4393912a 0x227c28583810362 0x18b431a88d5118e) (w 0x4a405186030c62 0x33bc22e44018956 0x23340a582b488a7 0x134445f84430802)))) (q (q (q (w 0x22ec21888b30726 0x22540fd889d0846 0x52e5d080cb11a2 0x7946d58b8d1191) (w 0x234416b82bb004a 0x18dc18842b58196 0x19ba188cba10146 0x321c45182e514da)) (q (w 0x37f444f8b050e82 0x231c3a388d50c76 0x28c20486030622 0x27c64143119742) (w 0x20dc4518d3f172e 0x227c0d88d8d0a16 0x18d444e88d5118e 0x233457c86310c5a))) (q (q (w 0x2e8405186030622 0x36ac1f343118296 0x22fc16b82110fb2 0x28c20484051ed6) (w 0x1bc036831113ce 0x52c06588d100ce 0x52c1e688b28297 0xffc2028025003e)) (q (w 0x137c1e5414b8146 0x32c4688025003e 0x52c05183ff080a 0x444567855e8623) (w 0x2d842be83111166 0x2344010801f16ae 0x28c1ff84090196 0x44603683db0296)))))) (q (q (q (q (q (w 0x22ca1c9c2b51139 0x132445f8311056a 0x32c46884e316c2 0x1ce471842b58296) (w 0x231c31b86d911aa 0x228c05a80091e0a 0x22fc15a889d0046 0x13542648b611176)) (q (w 0x23341e9849509c6 0x234416b88b5002a 0x22cc0a580a30196 0xad408840a38622) (w 0x28e0518af9113a 0xeaa088cadd0fb1 0x16ac333414b8b56 0xc462d583ac856b))) (q (q (w 0x1f621d5c6590fb1 0x16fc3ec43ad8b72 0x10062dd87d887cf 0x198a211c5bd0fb1) (w 0x1afc3ec44318b56 0x133636587d8890f 0x1f6226ec6c50fb1 0x19843ec44e58ca6)) (q (w 0x13c632d87d889d3 0x1f621d3c3a70fb1 0x2b8c3ec41d983b2 0x13fe5b487d889f7) (w 0x1f6228ecb250fb1 0x2d143ec452197be 0x15766e287d88a67 0x1f622bccb710fb1)))) (q (q (q (w 0x372c3ec45819ace 0x85610a87d88b73 0x39d22ddc5ab1ce5 0x179c3ec45bd8b56) (w 0x14e629c87d88b7f 0x24d22e0cd0d0fb1 0x16ac01645c38b56 0x17362d58916805b)) (q (w 0x1f622f3c5ab175d 0x16ac0f0461d9076 0x90e12187d883c3 0x2e122ffc5ab0bfd) (w 0x16ac1e346258b56 0x16ae2d58f2a878f 0x2342108c2110fb1 0xc3458540cb8196))) (q (q (w 0x18b66d58820861b 0x2475e89cb1019 0x54228802312c2 0x110c24a82d7116a) (w 0x137c53984c91042 0x1bc03684d513ce 0xf4c2718b6100ce 0x29cc5b083930196)) (q (w 0x132426f84e31042 0xa011c0cb07a6 0x1a74718873b1666 0x20346ab89610db2) (w 0x2c340118ba10196 0x1bc03689e705ae 0x189c11543d380ce 0xc19087170e32))))) (q (q (q (q (w 0x38c45ce873b172e 0x32c1e986d90d32 0x1b44f380231742 0x8ae16b806700de) (w 0x8c0658bab1a41 0x8ae115882101ea 0x250428583210005 0x8c5d082a3193a)) (q (w 0x110c087809f05de 0x8408b84d11042 0x1b44f380cb003e 0xa1e9c06700de) (w 0xf4c4b0831b1c2e 0x1b44f384ab0196 0x8c5d0806700de 0x1af431082b487a7))) (q (q (w 0x1bc36c86830d02 0xad6108880d0196 0x396415a87471639 0x2c140018b390dd2) (w 0xbbc182831b062e 0x10f45d084ab0252 0x8c03380a3075e 0x39245a181148147)) (q (w 0x14340518961019a 0xf4c0c58361172e 0x2e84065801f0042 0x1bc03689e70046) (w 0x2c12051c2ef00ce 0xa241488961060a 0x28c58642b585ae 0x28e15a822b16c2)))) (q (q (q (w 0x208215acb090195 0x1b6c36084871efa 0x7c0108115013e 0x1b44f380cb05ae) (w 0xad4539806700de 0x27a473e8f0487a7 0x114616b801f0042 0x208422889ff12c1)) (q (w 0x29cc06583d309a2 0x1bc03689e7056a 0x27c6ad43d380ce 0x1a7471882b30a86) (w 0x8c5d084ab0db2 0xe8416b86b90196 0xa8c77c8b970a1a 0x452228c0231742))) (q (q (w 0x7c0108117064e 0x1e8c2a083be822b 0x1f6c2db864b0c8e 0x2c744258d37034a) (w 0x9740a2832d136e 0x27c085836b06ca 0x2e8445688b5002a 0x37406f83a10046)) (q (w 0x4a414481cb1a06 0x18e459c401585ae 0xbcc17e8003160a 0x62c5cb8e490602) (w 0xa2408a8015021e 0x2b44410845112c2 0x28c1e9880d0422 0x32c16b801f0042))))))) (q (q (q (q (q (q (w 0xad453984ab161a 0x1b44f3822b16c2 0x8c5d0806700de 0x842618f1a802b) (w 0x208200fc0cb004a 0x7e00a801f0726 0x32c00f8e3916c1 0x3814539401f802a)) (q (w 0x7ec00a80cb003e 0x1a3c34a8bba802b 0x8663a8710803f 0x1f445298a871106) (w 0x2ec180801f055a 0xd2c39940238a26 0x3d9c45d40258cba 0xdec24a84b51102))) (q (q (w 0x19e00a8b6106ee 0x299a036c31b06d5 0x3db2037c0ad0602 0x39146b940a3861e) (w 0x2584065c0151082 0x42e37a81dd0d5e 0x11c208ac0ad1a95 0xbc467a412989b2)) (q (w 0xc842988ce0828b 0x7ee17e8ea0834b 0x1b52108c3a31979 0x6c403b422b896a) (w 0x53617b814c856b 0x20ca16bc4a51849 0x541a0430f802a 0xd0600a8b92864f)))) (q (q (q (w 0x2f421c9c0150835 0x5420e43bf802a 0x83e00a820e87a7 0x2e421f0c01507c1) (w 0x54205441b802a 0xd5e00a83568817 0x218220ec01510d1 0x541bd4451802a)) (q (w 0xf8e00a83e286f7 0x22121bbc01506ed 0x5463c44d5802a 0x16de00a8c708a83) (w 0x9c2310c01516d9 0x542904271802a 0x189e00a8d088a43 0x321231ac0151835))) (q (q (w 0x5410a4637802a 0x18e600a8dfe842b 0x2fb2039c01500e5 0x5472d4643802a) (w 0x17f600a85fc8c8f 0x14e2329c0151011 0x5450c4539802a 0x196600a8a588cab)) (q (w 0x2cd232dc0151089 0x543a84661802a 0x199600a8ecc8cc7 0x1232106c0150419) (w 0x541e3448d802a 0x199e00a8dc8878f 0x360a35ec01513c9 0x5476d46bf802a))))) (q (q (q (q (w 0x1b2e00a8f8c8d8b 0x3db200ac01512d5 0x1a92291ca1b0a46 0x18f23a8c44f099a) (w 0x9f4443463d842e 0x198c0c284d48fb3 0xc43ab48078d8a 0x1d843fb8dd71d2a)) (q (w 0x1f243e783a314ee 0x39344db80d901ae 0x77405a8b1916b6 0x20260e585870512) (w 0xfc413686eb0829 0x167409f807d0bde 0x29ac6028e95178e 0x27cc46589c10ec2))) (q (q (w 0x161c151859105d2 0x77416481570b7a 0x23d412381cb0512 0x24dc53a89cf14ee) (w 0x8ec03e8e9c8dd7 0x273c0ab8c051d2a 0x72c14481dd0592 0x1c2c38b8a32902f)) (q (w 0x4fc301826d0dc2 0x1ebc3d88b23178e 0x27cc46587db102e 0xa8c2c882e903ba) (w 0x24dc2de85870512 0x187a419c2ef017a 0xe4385876d0fda 0x1f5c2f783f10f0a)))) (q (q (q (w 0x4fc47a821d00fa 0x3a5440b8bc70b3a 0x1d8453587a5180a 0x7744f988cb1066) (w 0xa24151859105d2 0x24dc0e585bd0b0e 0x1f8469c40bd817a 0x357460281570476)) (q (w 0x29d453b87b5139e 0x167401a8835107e 0x7746c983811876 0xd60e585870512) (w 0x2a3c3e486eb0f9d 0x232c0548035017a 0xa8c2c882e913e6 0x205a01ac9370b7a))) (q (q (w 0x29d43b08a6b194a 0x2d6c7c087c90f9e 0xba44f988cb006a 0x16f42c382a30b22) (w 0x36344044035926e 0x27cc46585bd006a 0xa8c2c882e9126e 0x584048830e806b)) (q (w 0x381a048c3650492 0x3122054cbfd14ee 0xe8435b8a711c22 0x92617982ac817b) (w 0x3ac2174c0e505a1 0x6fc1f343f184ca 0x14760df851c87cf 0x30e22dec6031d75)))))) (q (q (q (q (q (w 0xd5c1b445ef85fa 0x187401e83568c3f 0xc2c33145398a72 0xd8c1a286588dd7) (w 0x75c083470b8b6e 0x30a2083c659169a 0x21dc55b886d1d2e 0x1c6e785871a8fc3)) (q (w 0xa9a3f6c5df1ead 0x2cda419c28b05e6 0x29f41ab48379e16 0x74c0698cb29077) (w 0x90a0e9c9310ca2 0x3aea121c27f0c46 0x3c2c7b6484599b2 0x1bdc272860090c3))) (q (q (w 0xe4678583908c03 0x2fec1b2826f0c85 0x1bec1858c8b067a 0x13fe26084fe8c87) (w 0xefa432cb110da9 0x1c2e3858869830a 0xd92440cd4d1885 0x6c4528488582de)) (q (w 0x22562898e58910f 0x1223aec75d0559 0x49c106489981ca 0x83622884d50452) (w 0x8a617f861904f5 0x114605d85131939 0x187244ec18b06d1 0x1060ed804106ae)))) (q (q (q (w 0x8520edc6a105a9 0x8566fc855d077e 0x5f22aec3050cc5 0xc43b1417d8522) (w 0x8230ecceb03e2 0x21fc53083030a26 0x6fc100825a8043 0x29d414882c505be)) (q (w 0x57c4bd42018916 0x37e4246415f82c2 0xb1663e875c84b7 0x31a246c3a71de5) (w 0xec45b1475d8262 0x1f0c134489f973e 0xc1c40347c38102 0x228e1bd8638900f))) (q (q (w 0x3092456c4a51d69 0x1ecc1f848af897a 0x22b466382d68f67 0x16d469a82c8915b) (w 0x194e3298b049167 0x22d65478be311e9 0x2e8226fc4df1741 0x1be41c848bf9ac6)) (q (w 0x198a460c69f0dee 0x2f82461c30b04fe 0x134c5d048c789ca 0x63e0c78ba089a7) (w 0x2e82264c4c91741 0x135c5d044e389c6 0x15ae2b58ba089af 0x2e82295c52b1741))))) (q (q (q (q (w 0x10bc5d045258a4a 0x149e2938ba0885f 0x2e82219c4331741 0x153c5d045518aa2) (w 0x15562aa8ba08a9f 0x2e822a9c5531741 0x15bc5d0456d8ada 0x10d621a8ba08adf)) (q (w 0x2e8221bc4371741 0x10ec5d045738ae6 0x15ee2bd8ba08877 0x2e822bac5751741) (w 0x131c5d044e189c2 0x132e2658ba0898f 0x2e8225fc4bf1741 0x6545d045718ae2))) (q (q (w 0x15de2bb8ba0832b 0x2e8228bc5171741 0x146c5d045198a32 0x15362a68ba08a37) (w 0x2e820c4c1891741 0x65c5d04187830e 0x64e0c98ba0832f 0x2e822c2c5851741)) (q (w 0x15fc5d0457d8afa 0x160e2c18ba08aff 0x10f22adc5610ab5 0x1584273443d8ac2) (w 0x14de2b0853689cf 0x243a0ccc5610331 0x1ac32c45619e16 0x230626988c09193)))) (q (q (q (w 0x57a3ecc1910fb1 0x1844337415f82c6 0x40625c810082c7 0x2152337c6b31ef5) (w 0x1adc16b46b38b92 0xe46269839085af 0x1c0a42ac6111eb1 0xc0422847038bae)) (q (w 0x22b635b88ac88a3 0x3d1a3adc7eb0eb5 0x1ae43d048cd835a 0x23461998d788f43) (w 0x202246ac6b91e75 0x1adc37648098b96 0x13840ca85848ddb 0xefc278868091b3))) (q (q (w 0x5940cb88e7861e 0x3cd2475c57d0b0a 0x93c21148f19182 0x245e21a8682921f) (w 0x14642b788850abd 0x24ae27186de910b 0x1c7249ac50117cd 0x132436d49418a4e)) (q (w 0xe4446082da929f 0x1b1c2a88d0085b7 0x254e21d841a8723 0xf224b5c03f0835) (w 0x10d426983a706ee 0x266e26f86de92f7 0x26c62c18555077d 0xe9c26384350791)))))))) (q (q (q (q (q (q (q (w 0xe9c26383c893cb 0x27a62aa873293cf 0x27ce21b81970b05 0x12224ffc189061d) (w 0x283636385510996 0x7ea385c70b0b6d 0x286613281ad1a9e 0x286e37b86f91e31)) (q (w 0x238a4d5c0711355 0x1d3649882c90e9a 0x241450fc0bb12f9 0x294624a85849493) (w 0x29563548c551ba9 0xd5a52ccaf10e05 0x10cc2c24a5d832e 0x29a625886d494c7))) (q (q (w 0x29ee05a8b5d0455 0x27b23b5c7eb0ed5 0x1fac4e149ed8fd6 0x214e3f588529387) (w 0x1d8a53ec7eb1575 0x1fac40047638fd6 0x1963f580649003 0x1dea3bbc7eb0eed)) (q (w 0x1fac3ab477b8fd6 0x20163f588048eaf 0xf523ffc7eb0ffd 0x1fac64a43d58fd6) (w 0x2a863f58ae89523 0x3322068c7eb01a1 0x1fac5204abb8fd6 0x5fe3f5817e9483)))) (q (q (q (w 0x1dfa560c7eb1a21 0x1fac3f4477f8fd6 0x2b363f58d2c8fd3 0x49256ec7eb1b65) (w 0x1fac5bd41258fd6 0x2b8e3f58da495bf 0x12574c7eb19d9 0x1fac07140058fd6)) (q (w 0x23563f588d481c7 0x53252dc7eb14b5 0x1fac16c414d8fd6 0x2bc63f58f7e85b3) (w 0x2022004c7eb0011 0x1fac40b48098fd6 0x18763f5861c902f 0x2acc197807b02fd))) (q (q (w 0x33942b28c651e92 0xa2c15487c914ea 0x1bd45f3407b83ba 0x1fae3fa882a8acb) (w 0x1b7228dc51b172d 0x1fd671886dd89c6 0x28a250cc0ad1431 0x1cdc60b4af98cc2)) (q (w 0x2bfe65d8f1895fb 0x239e0cb818911cd 0x279c2c287350739 0x10d426383a711ce) (w 0xc640c785b6873b 0x2c2e21a88e69603 0x44a587c6e90ef9 0xd5c6184b118186))))) (q (q (q (q (w 0x45c5b28b13807e 0x226258cc0e9032a 0x158438c489980d2 0x2c9625489f88ac3) (w 0x1b141b18197064d 0x9c43404b2b860e 0x2a2e3748a8a84e3 0x1afa52cca59139d)) (q (w 0x15ec30f431d863a 0x63c1b3457b8876 0x97c13189c28d7f 0x1c0c77289f5035e) (w 0x160a59ac1cb006e 0x10d41e84b438876 0x2d3e2a6857c968b 0x2d4e0c48197061d))) (q (q (w 0x1222107c20f0cfd 0x15543984b578aa2 0x100c29d435986b2 0x18fc1f285368807) (w 0xd940c485fc87cb 0x48452d453b86c6 0x65c00a4b5d823e 0x65c1b54b6986ae)) (q (w 0x2db61a6841b0bfa 0x11fa5b8c5fd06d1 0x1bec2b04b7b959a 0x7ac64f8c2e8ac3) (w 0x2e360e586b2970b 0x16725c8c0dd0901 0x160a5c9c1bb070a 0x23525ccc57f07fa)))) (q (q (q (w 0x9fc48548d580ea 0x944ff8582973f 0x2e8621a855113e6 0x2e9e0c485530b05) (w 0x27a61df835d13d1 0x16dc6fd815f077d 0x2aa44f4415f860a 0x2aa62638ba093d3)) (q (w 0x174c16b83a11ae1 0x2eb60dc8de89743 0x231a5d7c1bf0801 0x3c1574bb1886a) (w 0x135c6a2400f8022 0x29845918d1a8023 0x2f460d48a5a9797 0x111422380b9027e))) (q (q (w 0x2984591845d08ca 0x14142888804827f 0x34053845d0eaa 0x168468286910b16) (w 0x177c1c085991bca 0x182c5e84bdf8962 0x7645c44bd18c36 0x3a44648b469713)) (q (w 0x111c52d413d827a 0x199625f86649193 0x12d45a3c7d30455 0x2b418081dd0a26) (w 0x2f8e0188ec497c3 0x6c44b8830d12b1 0x774647430d836a 0x25645f9897092b3)))))) (q (q (q (q (q (w 0x35c1618331134a 0x2ae60db8ab897db 0x32925fbc6590231 0x306e05c838d1956) (w 0x1d8c4e187f30421 0x19ca108c0d901ae 0x312c381454b8a96 0x365260fc1b11752)) (q (w 0xd8a612c4430742 0x545b481890bfa 0x30ae0ca836896d3 0x237c49088c312d9) (w 0x1a5415e847e9873 0xa7462d88ba9887 0xeb61bc83ac9897 0xc2c6a48313123d))) (q (q (w 0x314e1378658923f 0x315622580dd08fd 0x24644aa820d1341 0x255621a867a841b) (w 0x3042bf81e7028d 0x157a060c52509ae 0xf6c2198a4702de 0x319e21a858487b7)) (q (w 0x17ac6004c7189a6 0x29d44e74c75835a 0x320e21b858498f3 0x32160c98187061d) (w 0x12fc22786c716ad 0x148e185852296af 0x321e083803d0c3d 0x1d0451c41f783ee)))) (q (q (q (w 0x1cf45144a398e92 0x2ec5214c8b944a 0x321c0fa80729487 0xbc462c40738d3a) (w 0x2c1459c880d18b3 0x9d413f8b1d12c2 0x43c1bb85a7013e 0x14e42fe818501ca)) (q (w 0x1cc14f829b050e 0x323e620891a990f 0x1ce0398c8703fd 0x282a643c4f50ab5) (w 0x32565078a1511fa 0x2fd264ec4e3138d 0x1ce03981410692 0x28e2083cc53020d))) (q (q (w 0xda20a0cca300e6 0x2fd4187483b9076 0xba2167c0e5059e 0x540fb85fd06ba) (w 0x2c7c41d41f7820e 0x75c167483b820e 0x50441d42cf83ee 0x10c27081168283)) (q (w 0xf40fa861e9077 0x288a0fac1f7020e 0x187e4ee8a0108c2 0x11844ef873d13c5) (w 0x187c645861f1176 0x6fc1b4827f1396 0x3d140a64461813e 0x11841ae81fe829b))))) (q (q (q (q (w 0x50441d84e309ae 0x7dc00a80730a72 0xb3c0fa810f022e 0x1cc60b4015820e) (w 0x45c39f84ca80e7 0x1cc08382cf03ea 0x1b4c039c0151042 0xb3c08381f5022e)) (q (w 0x41c6518a10820f 0x289a00ac01500e6 0x17245bf40738e76 0xa2c12441078b0e) (w 0x65426b81188283 0xdfc30d8bd283eb 0x30ac5a1835683ef 0xa2c62c41ff832a))) (q (q (w 0xb3e1a382e88493 0x13d41ab843b0b09 0x1b2436e42e98abe 0x11865b28c30868f) (w 0x14e601e8193022d 0x187e349868b05c1 0x1b4e090811d1541 0x10e02184e11689)) (q (w 0x201236ec7ff1b69 0x6c463547ad8f5a 0x682209c5cb0826 0x2644028755040a) (w 0x38cc156861b0c16 0x161c0dc828b0a12 0x212455b85c90742 0x211c40188431646)))) (q (q (q (w 0x2ec5c34099985e 0x12cc44a45099302 0x1a0c2fb85aa9007 0x65c1b448058d02) (w 0x211c4ff8368908f 0x113c70182d4908f 0x5324ffc6a30d36 0x13c026814d8522)) (q (w 0x106c3958b429473 0x2c7e32e8b53108e 0x13ea5a2c73d182d 0x3c2c5bc4b7f89be) (w 0x10840178a5a96f3 0xeec1de858f0b1a 0x1e8c65885b301ba 0x20545fe8a770152))) (q (q (w 0x1aec221845d101e 0xbe2eb83a10396 0x37f475d840907c9 0xf9674286d68153) (w 0x3af25c3c3fb0b09 0x72c4ac4bf58012 0xa3c0078b949863 0xa9c6e983d9051a)) (q (w 0xa3625f8d7a801f 0xa3e0128b53148d 0xefa153c30b0f95 0x2441b147cb8312) (w 0xd943e583628123 0x17ae2f58cbe8f97 0x2af25cac18f06d5 0x2b1c62cc6af0baa))))))) (q (q (q (q (q (q (w 0x7c2563c6af0baa 0xa547494c6b84ba 0x1c00681ee852b 0x1bdc6f0846c800f) (w 0x3679a871d0d3e 0x327e2e38dbd16b1 0x1a7c46086611e45 0x32ae21a85829953)) (q (w 0x1c245408ecf16b5 0x12fc2374a819536 0x2c2c638446f889e 0x1a02658cf0b1537) (w 0x5a42ad4cb38876 0xfc5fb416989fa 0x34c453e44fd8186 0xefc2a6890a94fb))) (q (q (w 0x3d3c4f9841a97ef 0x354265bc4c70aa2 0x314c3654cb9949a 0x10345b38a468d97) (w 0x2d9e298871d189e 0x20345b0814512c1 0x3a144e3865b018a 0x1be45b38b051d96)) (q (w 0x19842b080c10dee 0x14c4098818f1e6a 0x1cfc4e340c19672 0x390c0608c17018b) (w 0x14c66288b9a8183 0x30645d83210182 0x14c64e385311175 0x22ec570873f11e1)))) (q (q (q (w 0xc840608a730a62 0x5c60b8843c8ac3 0x4e232dc1dd1f1d 0x6a430d821f16ba) (w 0x29ac63b8c490376 0x119440c88150f32 0x117209cc3810962 0x2d7210fc4450a0a)) (q (w 0xbdc3778ded1e8a 0x1e662ea8a548df3 0x177c1c08cf3027d 0x4fe30d860b14c2) (w 0x296a52ac2471d6d 0x24b2570c447088a 0x24bc46e88ff143a 0x177c5c94b679276))) (q (q (w 0x182c30d87fe9727 0x113c061801098a7 0x2de65bc80028023 0x245265dc4bf1569) (w 0x6964fe8a27034a 0x30e64b78c3912b9 0x32f6183831f1345 0x305a65fc0ad0bdd)) (q (w 0x3afc38c42338466 0xdac1a685fc9987 0xe1c5744cc786ca 0x2ce2574c5870702) (w 0x184438b8cc9863e 0x3a2459c4cd18c06 0xd9266bc2ef063e 0x279a66ec31b032a))))) (q (q (q (q (w 0x10d42d0894706fa 0xd2c1378362928f 0x2ce24f3ccc70cb2 0x3ae43b14cc7930a) (w 0x2aec5718d9c99c3 0x3a6c14983370672 0xa4e0e586b90592 0x397455c8d291575)) (q (w 0x310c41187690f6a 0x3640e582c91d36 0x2b8e2e585430946 0x1da43ef8e5d0525) (w 0x310e5d48b388527 0xb045f18ab91385 0x33b61838b3899d7 0x30ea630c52d18c1))) (q (q (w 0x9e459c4cef806e 0x2a9c2c789c299eb 0x1ae453a8a77157a 0x150459c4abd8396) (w 0xe8440e89be8a83 0x26fe18588f0903b 0xb6e21a8b4f05b5 0x2d3e14883331785)) (q (w 0x17d267ccc850b05 0x15542c145f58b1a 0x26c621a89b09a03 0xc681c52b172d) (w 0x343674286de9a13 0x10f476e806b03c5 0x34463408e691a1f 0x194c48d4d1b8c8a)))) (q (q (q (w 0x1da43ef8da90ca2 0x38042a18bc51046 0x125426c80d9140a 0x262c58486df11f6) (w 0x194e23b8ca31dda 0x3d4690c4e70dbd 0x34b622a865308ee 0x227269ac1f9185d)) (q (w 0x246c5ed86810b56 0x3c7437883991a1e 0x34d4513846b12c2 0xe8476f881f0f4a) (w 0x27842a1871f1946 0x34b447d84550ca6 0x36ac088439984fe 0x227670289e08de3))) (q (q (w 0x284a5edcad71315 0x3d41d78df30de2 0x328c49d889d1316 0x227635c8dae8de3) (w 0x3c3c74582f510a5 0x1ae42ee85871ca2 0x34d630681cb11fa 0x34f612e831706c5)) (q (w 0x1b5c6248e851175 0x1ec41d18b230e8e 0x69c3aa8ceb0fee 0x258469e8c93036e) (w 0x29d474682bd1a6a 0x16cc1b889771ca2 0x38c42ee85870d72 0x18340e58a7711fa)))))) (w 0x36406b8d2b1672 0x57b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(1,2064508),(2,2804112281281264459785),(3,10920940888539839766533),(4,844301706370777174356961468422),(6,5132043909859618858111531434213472),(7,59156893052108737706391653046831841286),(8,68916704777362242006098016),(9,257522057164194992526507319301),(10,12282306713),(11,36573991003988746660323369),(15,309517654213071936775535353876),(16,1032479775680763189848315240468),(17,37782916756040582982565917),(18,140203907596463),(22,76776124683512120845123687),(23,1148620422570599434911826368634057221202059270),(26,594261997873940945180517916725),(28,9740205143287027277828),(29,9740205152083120300036),(32,1085478023397187686),(33,8892235975916099149920),(34,92369782481033),(35,109961364504713),(36,65289373713512167852130448),(43,212522434562944746281378621978594027842483066687766532),(46,121506505031821),(50,1823983139865886726),(51,139098422452313),(54,139100369060000),(55,11363757329598631878681),(57,1135032458946576481),(59,36574359961388218787110948),(61,14457078607547908909280440348271869958),(72,104466222473367),(73,1121480427371659326),(76,88307492464084297194890469597685676447842502030180358),(78,124824727087445609443172371),(81,139102986395829),(84,626470203840249460397878509665),(85,5132061228926593601193156702519369),(88,84628054328772927114387461),(94,267426182052135883570458206230),(96,1139505274261504073),(98,16644038753),(101,140204511240246),(104,1204362756497131427831292435307499367887478790),(106,31240913380765589101129951235070679341565734862852),(112,10256777031044749778962),(113,25993897577256564964868112),(117,100066162573463),(118,117658348617879),(119,995364245246484533),(120,963870386419859607),(121,117659959279767),(128,10330613570575056158737),(130,100066363891861),(131,13134545706773861965860),(132,8744815141316982169778),(133,140204712075383),(136,2039910),(138,84628386437720248095547414),(146,234970917024642749074449764047382063738605271225860102),(148,9187437930890198024340),(149,12617949242),(150,119857371897885),(151,631385993842008421816980660249),(155,703179261901438377002587602964),(156,90552633032897281908797070198822761335526795728027654),(158,74356870911575531713667208),(159,567611094808594342403995099243303550558214),(160,11363460090922572947476),(162,36573732614440633812492313),(165,13423403111),(166,3501389870579092293152167917558535875079487492),(168,10330573032681254363144),(170,20937876472523666272633334267837341721),(174,126940679326662691903455254),(175,132503702003893),(177,107598567364772951415496749),(179,9335160504465661288600),(180,122609909063777),(184,72846562344924918239002721),(190,124826203092707527279206455),(191,29015916919841163728519174),(195,88521357598816),(196,10805829728),(199,10805813344),(201,88520954880096),(202,10805780576),(203,10805715040),(204,5940563246247708852321),(207,12148162604),(208,130869835760325128897200163),(210,8412273805544712208412),(217,983017480915942727563469889542),(232,10846928735012546469922),(233,3456788386163638155062543179307782957835534340),(234,10847144912193109418018),(236,96218610196582),(237,1130538759152394390),(238,974901),(239,100067236446375),(240,75263528301732462700200039),(241,100067236438119),(243,14966800539),(250,959350843202666592),(251,2109620692289638938751737705054253),(252,11812544551),(253,11363433064927097757716),(255,72845971959028271455346784),(256,562186018540358575371365719296923102830647),(262,72543666541468893273489436),(263,8892402629995650195614),(264,267898183850559455327238934565401592238895234302394372),(265,131403183644839),(266,9408965512754819047526),(271,12544195846072802246685),(276,37783396438949290068844589),(277,13872496543862660702233),(281,139100838879358),(288,427444169070258131296160701311448445632538),(289,1139543212647850086),(292,34155954888288459867660308),(295,100067035119783),(301,9408965512754819162256),(310,15237560108916392214578),(312,1085498366040023198),(317,299614134304675797248877436973),(320,11474298200046774444057),(326,990910129817288800),(327,9408924967162623950944),(329,4828284216040053804247407499108261891821191174),(330,11437512780695071793171),(336,619044377214654560521313239220),(338,16783288447400322568032357254172934152),(339,77078356178969066445693106),(346,299617156803692288304012959785),(347,8117526766917590098068),(348,12617949205),(350,4605442836305727414334526229556378513818460183),(353,1396149973036613654),(354,2535568626940742411780187117355028),(357,1135039061854986326),(358,11437553315291882373142),(359,100616455315609),(360,104465886920854),(363,1693419987257712713),(364,421969742433686649593598532539770254524420),(365,5132046383321698211186635055898720),(370,1387164214527172653),(372,42207877479072106428873589724472918112),(373,1387210943368503321),(390,9371788231850781384741),(391,11678236816),(392,14362927207),(393,139104395681965),(394,13909394535609304498226),(398,12282339485),(401,103915996815404),(403,12819325072),(416,140200350318736),(419,1148554806459310176),(423,9224218816401341014189),(427,12819292304),(428,9408965512750926389344),(438,67),(441,12544740816812287483957),(442,31133566412665653045903401),(443,197),(444,199),(445,211),(452,102762089264516544027893765),(455,207996898847158477818741964804),(456,1148550411902967904),(457,122607426191521),(459,139104396075228),(460,41875732783954339999868993555789439061),(461,125358017413317),(462,72846193315469500938502240),(465,179226167279687),(466,179227241021511),(467,118210990497894),(468,14362935495),(469,140203907735654),(470,16510730342),(479,16174686366),(483,72845787424036289131126887),(487,7969898772232433639577),(489,131403519107230),(490,1824016129241743426),(491,13872496543861586862121),(492,881506399244266231986502672420),(493,628946385855136236521752100960),(495,999917878962077846),(496,219),(497,235),(498,136905708183648),(499,135253218607143),(504,89464680084046718611824678),(505,7221280614359363798183568682098724),(506,13134550210374026240036),(507,63144090313632826490722271018652770324),(508,126941195970631135958433804),(512,135255903486054),(513,9298154428528259014812),(515,299612622593814306417486962729),(517,12819243169),(519,12396644407632099581968),(520,4203851097823481878875399682963338270123171846),(521,279805582444809519241657368584),(522,311994743918519630106273644550),(523,1080978823225868432),(524,7),(525,17114325136),(526,8191327264458147430550),(527,905332389906620425),(529,130855172620390),(532,812120101421584147895967424520),(534,9408924953961839796325),(535,114912724066400),(536,1080995317913337959),(537,132505178579040),(538,132505178546272),(539,114912455172192),(540,72845197015620544632070284),(541,132505178087520),(542,941364485729419361),(543,1085477472969719880),(550,14647120165776485146642),(552,37782178872765186451062813),(553,2495003807733439070947687925432388),(555,309516445692932055387276156969),(557,119989614136321549866778630),(560,972895729764196505),(561,7221379650771432515787929434750996),(565,136904567226549),(567,990910129816895584),(578,67405547480326508163293320),(579,16712130662),(581,3383611),(582,9187446933140375142502),(584,1144019321196298385),(607,119311441764448),(611,119311441666144),(612,136903762042976),(613,119311441272928),(614,16577650790),(615,139105000054957),(617,119311307448416),(618,11879686302),(619,119311307055200),(622,17114783846),(623,136903761928288),(624,119310501748832),(625,136903761535072),(626,132507192090726),(627,8006850814871858249825),(628,140203772993638),(629,1022641234502095135462077472788),(632,132507191599206),(633,16980041909),(635,9076793500193768792262),(637,16711876710),(638,65289853477488418285101201),(639,7933059333877948137574),(641,217903743264660562530653118484),(644,240186664894157129163659837469),(651,121510733455456),(652,139103053766752),(653,121510732496924),(654,118210989703207),(656,824256598612508774),(657,9335133482318140670048),(658,121510330343520),(659,139103053652064),(660,12617908287),(661,139103053258848),(664,139098757988436),(665,136905170927718),(666,13872496543862459277337),(667,8154442781860312612961),(668,7969754632302258954336),(669,104466222489696),(670,126033911292098154500366356),(672,139100503146540),(675,12913153249393756520478),(676,12913288357382577635358),(677,500956458844291995273170048441107347800110),(678,122610245099616),(679,140202699612256),(680,140202699579488),(681,122609976205408),(682,140202699120736),(685,1004422578033639521),(686,102816485343385),(687,1144036915530088606),(688,139099764924500),(690,140204712886453),(693,122610379333728),(694,122610379268192),(695,122610378874976),(696,122610110439520),(697,122609573568608),(698,121510599204960),(699,121510598811744),(700,1148557009375182950),(701,8892308039558390743136),(702,999920078052524128),(703,999920078052130912),(704,136903493492838),(705,999917878492004448),(706,990910679237263456),(713,139654083879033),(715,1148520721129250976),(724,9335178538109248512213),(725,1144045712696664167),(731,132503769112736),(732,1108018015256232038),(733,1080989266169634919),(734,16980074605),(735,77077433607509475163160617),(736,1148550411970019430),(737,900812291498106981),(742,529893348694783285178199670809),(744,2393604140324573219754021453733961),(755,1080995318114664551),(756,1080989268317118505),(757,89464975092333711976595481),(759,11363649242107526488084),(761,102266795630643),(762,15495773987504701005869),(766,11879653534),(767,131957435752551),(768,9335137998565373460582),(771,32644797613785568709779494),(777,1080989263283986477),(778,742798178566701107933872422941),(782,27038940019215711862439869974381233780620670418950),(783,11585001168741595570202),(784,16779231410),(786,1080995317913362535),(787,140199880663200),(790,7895670374445172989977),(794,103366375350432),(795,118761551470745),(796,120960776315090),(798,1135039063399366701),(801,139100771770537),(803,140203907317920),(807,13503584177088541573166),(808,1396185707433091094),(809,76171514019586787519504471),(810,65289927142860925175013524),(812,11678261401),(813,13872496525718638207017),(815,954873080286224409),(816,229),(817,103366643810457),(818,120960709206112),(819,132503769145504),(821,279805582444985181619504750612),(823,103367843486943064869093398),(836,1135007169776459830),(843,12581228962302216781874),(857,4464575992130506924070),(862,16174768285),(863,855787295105851488),(866,103366643785888),(869,1139513521941586073),(870,12684861484),(873,2150123604822501389363800002658310),(878,311992929976338370547667189790),(885,139100771713177),(886,68626385208281710666014948444579971145),(888,9298280526566092931097),(892,3501389877225516240667385718849260093448437764),(897,89464311009554755215458329),(900,14499438098204019703812),(901,132503769112729),(909,9335178530960543547488),(915,1148557009912447166),(921,140203706269886),(922,995414278663643334),(933,14351864145614343290884),(934,6288076871689490968481996604850214),(935,14647012050793696116740),(936,1126018118638256230),(937,126033652970105136648265733),(939,1841997538375368710),(940,129659803073003585993244677),(941,299612018463058492315960377350),(942,98966248267805),(943,128450877253388956818538501),(944,3481897),(945,1783450743219552262),(946,3514653),(947,6124859520507720564803),(948,3547417),(949,21762362033678585266511876),(951,3252489),(952,89464347812967062064930824),(953,9924807708507631837218),(954,126033542186047456325828627),(955,1765436344710070278),(956,9076653868811560468503),(957,1805968741356404742),(958,309521885859327508242703425577),(959,3991994022093162792976291258303359534369996806),(960,124825206662251983023669283),(961,130567973429475023482552332),(962,15385134061506068627506),(964,103364831666313),(965,3350807),(966,2393542236975084175330592359088136),(968,3514649),(969,84628386370159656615223316),(970,108203214796077944535818278),(971,25692736069540179337207812),(972,38387859348749458099068969),(973,15532708014095745040434),(974,3791507817615253964057754444230164371015368720),(976,302088503152099495923960660009),(977,3481929),(978,3481959),(980,3252519),(981,1032479775680835256241600561188),(982,1328620170230988866),(985,93393688997794263429619750),(986,3547433),(987,3219755),(991,777463219122592087540249108499),(992,3547437),(993,14610325736477352624161),(994,14905473641656705450000),(995,3350833),(997,132503903371360),(998,9335137994715539538120),(1001,113944653095951862753304596),(1002,1121506820348362806),(1004,936841641494454412),(1006,770037091630745471645229850662),(1007,3547447),(1008,933483262886526918860158042132),(1009,3416379),(1012,38083487868848175575072774),(1013,2875719),(1014,299614134230830281306044538916),(1015,36573843421020160629440532),(1017,3252551),(1018,136899466346592),(1021,3481969),(1022,3514697),(1023,1769972933713297474),(1024,1783483732595408962),(1025,20771662145633012702493361739007238169),(1026,9372031471316677034087),(1027,12550774937),(1028,17115859179572330054997606062190960646),(1030,1867876),(1032,2454463747326589378295915178532884),(1033,3449173),(1035,28319894875150207070679122471971175489453024133124),(1037,16107151481),(1038,21103888012464947428256283774805418025),(1040,1753174),(1042,12617996332616766644249),(1046,108863933456486),(1048,3514721),(1049,1387141124380196893),(1051,1139543211171487840),(1052,3449189),(1053,7416352313939464470624),(1056,1490998),(1058,139100771188836),(1059,104465417224288),(1061,1396149973036736550),(1062,1396149973036736534),(1065,311995044378870931555342336006),(1066,36574175462415135796535341),(1069,990909029164671124),(1070,1130522268021588116),(1071,36573732681995178113146921),(1072,1139527816331092064),(1073,1112493574183149722),(1074,299617156656059788919784898580),(1075,14647012061241271173124),(1076,132503030735001),(1079,1139548160852983852),(1080,963880281621602393),(1084,2548021),(1085,2287666511357753344020),(1087,3416445),(1088,2292179710789637620596498720129049),(1090,76776124602454476928286816),(1091,107598567364772951415431209),(1092,3383679),(1093,117655865073689),(1095,32644797613785567904186404),(1096,15237582615918338859061),(1098,20771662145633012813227876524625338397),(1100,65289373781070560779034777),(1102,562187348295793579882683085095202246246438),(1103,7261835529744121383076156460572708),(1105,14765719765),(1107,8117288054694580748332),(1108,1148553160883159227),(1109,117657945710681),(1110,4464575988282216300617),(1111,13872496543862593495065),(1113,2393596711475411548228010010525718),(1114,33249260523578037876727849),(1115,139104396091436),(1117,1736788),(1119,136903492878432),(1120,1139548708729856096),(1121,1139543209426624665),(1123,1139543212648169574),(1124,2150158272886884602024854072377348),(1126,309516445619311716127276900393),(1128,52178487109482210287288256334559297576),(1130,6287906010875685696251216376569860),(1132,990906280720932960),(1139,1085481870210941024),(1141,8892321554207240667232),(1144,1139527817203515488),(1146,13208364209366676987945),(1150,13208440776058035019814),(1152,9408924974858399776943),(1155,125357748953229),(1157,72845935074565467380719792),(1159,8781541991879001047142),(1161,11400574281844173340708),(1163,1085497266058690656),(1167,9335137971622841327653),(1171,117659958976631),(1173,16711360608),(1176,1396185707433091110),(1178,139104999612509),(1183,6973679969924859863092),(1184,1139540461855670368),(1185,140200014905504),(1186,16040419373),(1187,59155534405518206276539250571538595876),(1188,89464237222574612355031048),(1189,102763306898245296610058260),(1190,8412679162495584509989),(1191,136905708200032),(1192,1139541005369638956),(1193,1148550410157940832),(1194,1085498367919333472),(1195,1135011018268049436),(1196,1396146124611698710),(1200,1474612),(1205,1148528418717114505),(1210,15237830327094399754299),(1211,108203030288100962167349295),(1213,8892299034559366611040),(1216,12544222867120810532893),(1218,33249445000048514215288873),(1222,1139543212715188412),(1223,15237848374478862467139),(1224,905319193217540233),(1226,4464580490782332067860),(1229,16711753824),(1231,9298122885730224545845),(1236,13909408048607881035836),(1237,1080961228892078239),(1238,10805780508),(1240,77077913303964170201596000),(1242,9298154428528259072029),(1243,257507548283359593711190442004),(1245,13872496543862459400233),(1246,89464975092337560468619289),(1247,1139527817203507296),(1249,163424709612943488351884935172),(1251,2031736),(1253,15369666760),(1255,11437445230550093045801),(1256,11437841596249796960306),(1259,139652339515511),(1261,12618104422856315822087),(1266,8892299027961961300064),(1267,140200350392473),(1268,9408924971008834019424),(1269,963886881912397913),(1270,51509674140276182596399989975869947908),(1271,1026915276597567525),(1272,77078097798434753948926102),(1273,999917878022119520),(1274,89464347821972611783745544),(1275,93998336303003415255498774),(1277,65289890285405972821385361),(1279,7859263339387531042968),(1284,255046176864330879080394727460),(1286,9408807866973765705824),(1291,1139548160517644384),(1292,34154847867463557793947673),(1293,139105067114709),(1294,1139528917520195737),(1295,7822239172075402272789),(1296,118210050842777),(1301,9187442419645075996824),(1302,1144052856032034935),(1303,314463368523481624088825462792),(1308,427415755685924352191426747748844711288838),(1310,846844682090604492249562013718),(1311,32644797613767974040477737),(1312,51509978324425546537373823031492870148),(1313,2292162375397847256624197068423197),(1314,14905446618409539559458),(1315,999920077515260000),(1316,7822239228150562594837),(1317,3416373),(1318,3088693),(1319,13909313461468149473316),(1320,990906277969002585),(1321,3449141),(1322,108203214755541699262930991),(1323,139105000063157),(1324,255037713276640295870957649945),(1325,262470491963644302907209203716),(1326,105015642693728),(1327,16980517093),(1328,3416405),(1329,8892321554207039815776),(1330,11363577188362450542617),(1331,1387141674270367764),(1332,13872496543862660702281),(1333,3481957),(1334,2924853),(1335,37178453918299658996064292),(1336,103367511405016791560798230),(1337,1638472),(1338,3383607),(1339,3383655),(1340,103365905424529),(1341,299617156656046260526568996889),(1342,381130873798179934303072853734262124519444),(1343,3088695),(1344,534980379236746088980470570511324378578950),(1345,136905708183705),(1346,1387177408666705940),(1347,3514709),(1348,14056801823123910836249),(1349,37782916774041237999493140),(1350,2474709017822220544144454808125460),(1351,11363649245956488470569),(1352,7971868421699069449160649796501540),(1353,2089209),(1354,12544348967910376710169),(1355,255046176679795871702692806697),(1356,1391678813230661720),(1357,8892321552557503463520),(1358,132506990542993),(1359,59489240908062784699889769356160589865),(1360,262470491963644309505084358662),(1361,2040023),(1362,11363464594523139973161),(1363,886458763938104537794700689430),(1364,1148550410560675936),(1365,742796666782169733297973993489),(1366,7896107249999589056584),(1367,2793781),(1368,2531609),(1369,26297272793356932942602248),(1370,9076798002144061595846),(1371,3547445),(1372,89464348029135995418124293),(1373,14462819345579271913478),(1374,562164749147958018611919163929117251993604),(1375,139104999669869),(1376,14610105065593773359110),(1377,3449143),(1378,9076798002144061595798),(1379,36574064790963392231170089),(1380,3449209),(1381,89464679944432381115793433),(1382,32039744327097051387052036),(1383,16711876823),(1384,16711868569),(1385,16980025492),(1386,139102516584601),(1387,16711876791),(1388,16980074677),(1389,9076770979996407218326),(1390,163424709428498568361369796612),(1391,15053020599040051159106),(1392,262468981064669255242208034820),(1393,3456788388822844699787368570749099004995510278),(1394,84628054247696038992486420),(1395,129755794669640),(1396,3991987215448883090003042157713701515154210820),(1397,84628386437713650757304337),(1398,16711868629),(1399,1112506218566819993),(1400,2292174755704602402217194485432326),(1401,132507124760745),(1402,977365239832690760),(1403,7859218298441441656968),(1404,17046683748),(1405,1085498366040080493),(1406,17046675577),(1407,132506520862933),(1408,1085468127658221664),(1409,1026909235994984544),(1410,1523770),(1411,16980090908),(1412,16711753881),(1413,1085478021920243808),(1414,1376296),(1415,309516143387856812470385877033),(1416,7969952806079697199254),(1417,7933005275837469237385),(1418,15369674953),(1419,1873563973359304792),(1420,7969961824275611721824),(1421,299617156656100321315491389460),(1422,1966192),(1423,9408924976508204089440),(1424,139100369076372),(1425,3416421),(1426,7896161293195117494297),(1427,114852565098906732856778781),(1428,9408839395470833500310),(1429,102816149774432),(1430,12819325054),(1431,12544177830023884120084),(1432,8117540287062321045652),(1433,16980025522),(1434,49183545469678380495379195807093956631),(1435,139104395952301),(1436,1409068),(1437,16711868512),(1438,138555176222806),(1439,900820542533476504),(1440,36573732681992429199761428),(1441,8892330561403274535008),(1442,17046642801),(1443,20106967018099420187000137142541426708),(1444,7221379652282700511306904238661652),(1445,954846687443263509),(1446,100617059377302),(1447,11585127268431583174698),(1448,2109620692288900978903601092263956),(1449,11678261344),(1450,11812544521),(1451,1148536116775272544),(1452,13134626772667739963428),(1453,1387138925356941332),(1454,2150123604822501335320604474130436),(1455,1607814207385141268),(1456,1245208),(1457,13208332683067693391913),(1458,972895729294401689),(1459,50779459603700455433273368),(1460,103366375317600),(1461,3088681),(1462,1148522920957780064),(1463,140204713017564),(1464,104464947347614),(1465,113643491687321268010688537),(1466,95668787273831),(1467,139100369076397),(1468,619038936384360993337820282976),(1469,465525886210949822841062617833819879817220),(1470,139105000063069),(1471,136902687375456),(1472,139104396026052),(1473,1139543212245557449),(1474,2109625644956453519954519305535524),(1475,8117540282664878342240),(1476,1085463728806232166),(1477,30528623955077411402825733),(1478,36573806527533112722120745),(1479,135252481073302),(1480,846786653429897554816791928851),(1481,107598862512685277593837573),(1482,103365905457248),(1483,1277980),(1484,999917878290677856),(1485,139104999874717),(1486,3579060210200169652249),(1487,72845935074565467380719785),(1488,36574359970396518426009673),(1489,140204712886460),(1490,707149264204234888),(1491,972895730971959392),(1492,13134644787066249257001),(1493,16711868617),(1494,299612925305010659529708707885),(1495,135255902961703),(1496,9335137998013335388256),(1497,35667370430758766072111111),(1498,860284297596444808),(1499,11363464595622852927529),(1500,107598382910851810972770345),(1501,2535603290470436162648534027829268),(1502,131403384955016),(1503,107603142170822828037087273),(1504,1607818055877279780),(1505,94905362591999278646181930),(1506,103367511432038939215175702),(1507,13134568225872584024105),(1508,14610253704175035269150),(1509,1032474637598514425730978979908),(1510,2109620692289602067779389063725076),(1511,1387177408666705956),(1512,2211032737889233837254991509766148),(1513,2190757759251544668352068463411268),(1514,2109620692289638907222691686940680),(1515,110512731136153),(1516,132504641413273),(1517,1135044009791553590),(1518,108203214796076295335501894),(1519,59157542131308132142980326755477463046),(1520,37783396443444093468778521),(1521,89464680084040121072164881),(1522,1026913077574344741),(1523,139104999932085),(1524,140204713017525),(1525,1139531116543770772),(1526,93701122533606997660786713),(1527,36264736058833528279646934576625990238353223630852),(1528,1261056275853246471),(1529,1532085),(1530,16783288514256943777325671297853890566),(1531,4888612902538695347310279582269536),(1532,11363757328498919055396),(1533,1126003273486491802),(1534,3383639),(1535,257522056795314166893839196185),(1536,36573843362459620236214308),(1537,139104126631980),(1538,89464311135655545251635236),(1539,1396180759362289671),(1540,11437445230550093021225),(1541,1085485169551114326),(1542,1387141124380270633),(1543,7221379648655221950059385349939220),(1544,89464680084042320296747013),(1545,3088665),(1546,119859250946199),(1547,2080894),(1548,11437512782895236112425),(1549,7221379649562506696173298448048133),(1550,1967574488935790530401647559155737),(1551,309516143387771241327747211289),(1552,132506990543017),(1553,16980598910),(1554,2292167331389503088786219503059017),(1555,1693419987257696329),(1556,126033911292098154030465044),(1557,104465417052256),(1558,84628054328766330044620820),(1559,13208332683068834390054),(1560,11437445226701668032534),(1561,102762421323925919114010644),(1562,250090185208498722006635028500),(1563,12544222869320035377172),(1564,54406237179623640423268376),(1565,255046176606008891558624264200),(1566,13134568228071808999460),(1567,102762421346442267177754644),(1568,102762421346442267177951261),(1569,13134856468343498252329),(1570,136905708085401),(1571,7969961829224420925593),(1572,13134568225872584286281),(1573,1139513522209890388),(1574,13134590746069945851940),(1575,139102248345788),(1576,2056441),(1577,14499631789826468495405),(1578,103367511432038939214929939),(1579,94905178115550792137392154),(1580,108203325463027739284398121),(1581,1139527815861256345),(1582,108203325499060384929980486),(1583,108203546837467422882717769),(1584,1139548160853188813),(1585,217895582757038166813528195080),(1586,11437373172956055093273),(1587,8892321554206771380320),(1588,9335178522163913654445),(1589,10921269685947455553544),(1590,65289890285396626838331528),(1591,11363649243207575085076),(1592,8892321552557503938656),(1593,11363757329598632009764),(1594,299608088568588428247082311721),(1595,107598862521694126921556004),(1596,15237474509734260678697),(1597,28412966877252667945926681),(1598,309517654655852345188011106340),(1599,1130507972357013670),(1600,309517654655852345188011122724),(1601,8117540280463371935840),(1602,95668317397088),(1603,1004424227301081185),(1604,812120101421584147896101838865),(1605,1144050660095696996),(1606,1112510068736827588),(1607,6896643234174049988218326761414709),(1608,4464575992130372706340),(1609,32644797613767974040444964),(1610,886441843773341899530649124902),(1611,89464680070535919931039752),(1612,148568824826174063128862687240),(1613,1860053724232704050),(1614,119307280253024),(1615,36574359938870220851544100),(1616,139100973015209),(1617,2039991),(1618,107598235323386772274356229),(1619,1139546511585804493),(1620,76473819347059323438211168),(1621,8892330561406026121312),(1622,84628054391824420939399176),(1623,11437841569857289994281),(1624,9335137985918707482720),(1625,1085498363892342880),(1626,12544182333624451440660),(1627,1148555358363000928),(1628,13909227870534368665629),(1629,9076798001594171441248),(1630,103915459674170),(1631,11363649242107526488089),(1632,10920940892388331929605),(1633,1139548158973935644),(1634,13134568226422339739683),(1635,51987869013570661997010985),(1636,16980090924),(1637,1080963974516645942),(1638,487335862188254038473221401601543793688617),(1639,819754096349077556),(1640,1139548152262402149),(1641,11363577188362718978073),(1642,56829486763040181729826283276793995346),(1643,76471531468848547030802482),(1644,139104126632036),(1645,84628054184644544429195281),(1646,1139515171477332064),(1647,89464347776934416151093256),(1648,25994561772642005755756550),(1649,1387194451096936473),(1650,11437512782895235981337),(1651,89464348029139843910148101),(1652,89464347821974261319671843),(1654,12685107244),(1655,255046176606008891558624264217),(1656,1396215947962236935),(1657,1531274456747122755),(1658,16174686252),(1659,170428463505415),(1660,8191327260607440429152),(1661,427444169070258131900660545142605834715170),(1662,71946574860353840919886549875855400968),(1663,299612925305010656780795355165),(1664,9408812369471331360864),(1665,139103052759068),(1666,13134568228071808999492),(1667,10920972448372451778596),(1668,121504357154844),(1669,13134563722822712401961),(1670,16711852128),(1671,63173901247266440249925729),(1672,596759037401337744321640456289),(1673,703177749821822150881258446868),(1674,12544200349122673451028),(1675,279804977834523939713377796104),(1676,26599504347338682325344261),(1677,596747551941941593240989655137),(1678,107599010100150317097525289),(1679,132503299268768),(1680,9187442435589269553249),(1681,1085471975412072605),(1682,255037713202853319576387919880),(1683,9261373532570816012486),(1684,14499438109751106387972),(1685,4169428086949006385193),(1686,623997041667660665815059570713),(1687,1387141124380139545),(1688,84628054184646193965113349),(1689,68916889258320926755881160),(1691,272378244514438206082985115689),(1692,6288235307460345269194200354848786),(1693,9224425999028509573298),(1695,2190750330402161762012256058769428),(1696,212947450041573385342862540804),(1697,75565907362117206268002462),(1699,2231322579063310946032723608133657),(1700,139104396026044),(1704,11363577188362450542621),(1705,2190757759251544686370865824809028),(1706,26297272802366881110859801),(1707,250093207596888775321025060889),(1708,31133566520765790011596820),(1710,108202661339699891323461673),(1711,139104396075196),(1712,103365435719825),(1716,139102919499964),(1717,29319661241962540315353113),(1722,1139531116745236628),(1726,999917878962077875),(1727,8412553066102185599013),(1732,13208440776058035019846),(1733,89464680070535919931039782),(1734,3726625148993387438105),(1737,31133566426172603503026198),(1739,1112507869512106132),(1744,103366957998189880329822233),(1745,2454463747326441799827081155461145),(1749,3800421132487614603289),(1750,12148162717),(1752,139100033360025),(1755,113945612425733335698423846),(1756,2454463749140420897130723569901606),(1759,299617156803705809000379121700),(1760,886458763938104537795170590761),(1761,302086991478316143573624832025),(1766,107598382910851808959569961),(1767,36573991008492346287743012),(1768,107599010095646715792498733),(1770,11437553339481406758953),(1772,1139548157295591468),(1774,1337635617702215768),(1775,299617156656059768576068075556),(1777,968391031162069145),(1779,36573843380488864300179485),(1781,6715371477258046119973),(1782,777463219196379063835288641562),(1783,140204712960173),(1784,16845856892),(1787,13134590746619634556964),(1788,1148555360443703471),(1790,16980345019),(1792,2039934),(1794,16711852233),(1796,6003892859837550505253113956696081),(1798,93091900251237576618647572),(1799,20771662155537440301522509057554415676),(1801,2535603290470288584192343247396889),(1802,12655015938597054988338),(1803,16711131233),(1804,534836342184368728903346888740),(1805,68916889244808478203642004),(1807,13134590743870720876589),(1808,30528771542542449228791813),(1809,12483289211),(1810,139104060285085),(1811,135252481073318),(1812,102762421305909871135760404),(1814,314466089639728553464204509209),(1815,13134568225872584187940),(1816,16712130686),(1817,107598235323386771469148165),(1818,65289890285401574774874257),(1819,1126003273486491818),(1820,16711852185),(1821,8449581680390569533588),(1822,17114816570),(1823,1121482074894172188),(1824,1144036915731415198),(1827,16711876734),(1828,29319661241962540181110813),(1829,67404551139950653372268684),(1830,31133566412661804620914708),(1832,13208400238713586335751),(1833,132503768998048),(1834,113944653095951862283403284),(1835,20771662155537440301522509057554456636),(1836,20771662145633012960815346511126167597),(1840,1139543212648267964),(1842,68916889258322026468835528),(1843,11400511223751936237593),(1844,132507124736176),(1845,12544200349672429264915),(1846,102762089264516544363667481),(1847,99516071190556),(1848,139104999809212),(1851,11437373172956055117849),(1852,65289816489413132611166358),(1853,1026930674324283495),(1855,1396170314471628838),(1856,15385071002865149321257),(1857,136901748514982),(1858,136903762026592),(1859,495231025565569714135125794841),(1860,34155954888289009623515181),(1861,32644797613770723155132457),(1862,11437512780695071825939),(1863,8117414157133011845148),(1864,8449581680390435315910),(1866,89464348029142592689324040),(1868,973052003153381909922811265028),(1869,11437445230550092947478),(1873,117108257234972),(1874,9261373532570748764310),(1875,9335160504465392599098),(1876,2048741264040418498981349084528648),(1877,12147990681),(1879,13171443665532405186568),(1884,218258830065735),(1885,16980476091),(1886,102762421292397422382063641),(1888,1967574486820059665611604044750868),(1889,16175112236),(1891,1603406818917769252),(1892,9298136362446528184406),(1893,8634067138275356352716),(1896,107598567396306946577735716),(1897,564565343267803087557919940633),(1898,135252481073175),(1899,12544330956260780974100),(1900,13134568225872583958569),(1903,12618036868861838139465),(1904,13208400242012188368963),(1905,2039862),(1906,89464311009550906924777497),(1907,1603340847951945795),(1908,9224480051020600803506),(1909,140203773485158),(1911,31133566376635756515336233),(1912,564555667839405557962009550873),(1914,16845856894),(1915,89464348029142593159110664),(1917,623990696393527666154492207129),(1919,1139531664621174828),(1920,16980516964),(1921,13135149190224514818089),(1922,12544240881519320178708),(1923,132507057823868),(1924,132507057365116),(1925,139103053717600),(1926,1080978822956974221),(1929,12482682931),(1930,117110136283164),(1931,18740564061042715864014870),(1934,1144046811872862311),(1935,1121514519010918552),(1936,1026930674324283433),(1938,14610298713230186733602),(1939,140204712902839),(1940,1107989974220185766),(1942,11437373172956323569689),(1943,93998668456995530079920201),(1944,139100905971756),(1945,703177749821777115434740514833),(1946,1139548158973935712),(1947,7969930299079092404295),(1948,13134568224770857787428),(1950,968378385771700377),(1951,92367097765989),(1952,109959283810405),(1954,94905362591999278646140963),(1957,140204577882170),(1958,10920981453922304860198),(1959,1148555358362910816),(1960,12544200351321898524692),(1963,299614134341569300789794873380),(1965,12214247475),(1967,11437409201753074081823),(1972,1135037413527871660),(1975,1080994217999425708),(1976,130870020457456594485321764),(1977,69956870540146216128191507422349918228),(1978,107901315382563765589041225),(1979,7261835532766731215143489757323300),(1980,13872496543862660800537),(1984,31133566426172603503026196),(1986,117659824758903),(1987,26296424243129542303260697),(1988,11364032118995359801380),(1989,139105000104109),(1992,7046926482374817660948),(1997,11363577187812694728733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4458287010d49 0x29d415e8c09050e 0x72c53b88fd1c62 0xa441a18b04857b) (w 0xaf41968c090d4b 0x22a458242bd94ea 0xb2474d8291065a 0x38c453a86b9057a)) (q (w 0x23d432281cb11fa 0xc3464942bd94ee 0x3a6c1488b0510a6 0x28545f680d90592) (w 0x23f47288a75057a 0x161c35c81cb14ee 0x333215ec60d0bba 0x29d437a87270d4a))) (q (q (w 0x164464a85dd0b0e 0x72c47e8e310cd2 0x1a9653b88f50c8a 0x1a94509837b0579) (w 0x1d1c20742bd81b2 0x192c4058ee50ce6 0x16644e1874b04c2 0x34c00c860d198a)) (q (w 0x177455c8be30b0e 0x3064095440f8396 0x21244b387df064a 0x177413089771b16) (w 0x3d3459c85870d72 0x215c2078a130396 0x26cc15e87af106a 0x14a41ba412b81b2)))) (q (q (q (w 0x1c0c12e83a3063e 0x34a43f981a7180a 0x4ac3bb87631386 0x2ae459c840f1426) (w 0x20d442b8be31e9a 0x640e582bd0f5e 0x177406c89b301ae 0x2d424e878c8257)) (q (w 0xbf472441a781b2 0x38ec3518620857b 0x14a621a88d8881f 0x364632849d13ed) (w 0x217420746218886 0x72c24383e6881f 0x3fa1f3c379138e 0x282a325c0d9093a))) (q (q (w 0x13d42c146a38cc2 0x10d427088e70a52 0x9e418383668d4b 0x85626e8214860f) (w 0x178436bc6611019 0x211451343e787ce 0x1dec3cf81808e03 0x1c9e2968b6e8303)) (q (w 0x31723a5c43519f1 0x13844f947558d56 0x30dc1c4879c8f3f 0x386a059c0b315be) (w 0x28421c4c4d31e16 0x1a6434e84870ea2 0x25fc42f892e890f 0x1d4650589671422))))) (q (q (q (q (w 0x1a0c3cec62f1671 0x10cc73288709017 0x211624a858518e2 0x3a22429c3bf0d05) (w 0x29b4172485785e2 0x1794534485d82c6 0x22a6148826c8bcb 0x14ea473c35706c5)) (q (w 0x14044ca453b96da 0x1ac038819891fb 0x2b340e280988333 0x385423e40998892) (w 0x7de21081f68893 0x11f653b88f51019 0x2aa450549f790d6 0x1b5445784a913b2))) (q (q (w 0x33f411d89c294d3 0x1ed407c80f7000e 0x3b946608d4081ef 0x1b1c2a88ea494db) (w 0x3641cf8a0b1e9e 0xb242da832d019e 0x21ac53a8a771cfe 0x161c5118a2914d2)) (q (w 0x72c2ea86af0d26 0x29a65348a22959b 0x2d5c0a58aa91639 0x12d457e88bb1156) (w 0x2d842c38ac70976 0x2bf47bc8a689157 0x1cdc5664a698baa 0x29a44358a7718b2)))) (q (q (q (w 0x2d8445587450d5e 0x304c69848ab8e86 0x24540b984bd115e 0x1fcc35f83670746) (w 0x2ce43b189c3063e 0x974132826104ce 0xcb42c788c51372 0xb2406b80d91cfe)) (q (w 0x98635781cb0d26 0x8ac4fe8b571915 0x984536876110e6 0x3a3416480d91416) (w 0x72c2ea86af0da2 0x163c34988c51372 0x2d5c5054261873e 0x1b544fe8c8b0952))) (q (q (w 0x98453a886b0456 0x175435786d1073e 0xb2406c8a0a84c3 0x212419687df1e9e) (w 0x16d469b8a291846 0x1abc34982610e7a 0x1b52130c1cb0baa 0x29dc43586af0952)) (q (w 0x99c3328a0a84cf 0x21ac11589fd1e16 0x289c1308c5914ee 0x197a130c5d50d5e) (w 0x3cd44fc8a07196e 0x199661184b5063e 0x3d2c59480cf05b1 0x2d142278cb70aa2)))))) (q (q (q (q (q (w 0x27244f08a051426 0x2ae45f1873d0cca 0x12d43ef87b51d1a 0x99c59c8495097a) (w 0x23d46958ac71092 0x175435782610b0e 0x692130c7490396 0x2af43ab87930166)) (q (w 0x23d46e0876901ee 0x29d455380d70032 0x2baa059ca770396 0x1fdc3848757000e) (w 0x313c21e40f78fe2 0x254403a8683063e 0xebc59a80b31672 0x97411d80f70746))) (q (q (w 0x16345118a2714da 0x6406c80d70b1e 0x3b8462c88f50b6a 0x29847468dc1154e) (w 0x29d453b87690f6a 0x1abc435887710da 0x12ec13081cb0baa 0x2ce2ea86af1ef2)) (q (w 0x3de2ea86af0da9 0x24c411dc7011339 0x72c53a8c59159a 0x2cc53b88f504c2) (w 0xb6a133cb611156 0x282c16ccf0b089e 0x288c51389fd13b2 0x2ce4192871c85b7)))) (q (q (q (w 0x31bc0d8860312c2 0xdf404f8b590b32 0x1754785828d08de 0x331a146c0030b0e) (w 0x230450b86030c66 0xa344388a0f1426 0x12a416d88350f92 0x8ac07b8495097a)) (q (w 0x22ac5b082610166 0x1754357826710d6 0x99c435822b1176 0x2ce5b085d50d5e) (w 0x9862ea86af1bb9 0x240a059c6610165 0x39b422f80af0636 0xa3603287c484cf))) (q (q (w 0x3da192c65906d1 0x2a9459c40f793ee 0x2e8a332c2ef063e 0x19640c28025190e) (w 0x61618d8960804b 0x31aa35fcf071465 0x198407b4701804e 0x1e4e3638c1681ef)) (q (w 0xa2463782951a71 0x21244b88ab70fbe 0x28a451d88f518b6 0x1fdc34e86c70f16) (w 0x72c1cf83a3091e 0x205a14ac44f01ea 0x39340da8007800e 0x2b544b8478b8396))))) (q (q (q (q (w 0x28a446b8a3b0f16 0xf0c57b47c581ea 0xf0e0a580c308e2 0xaec1448cf10f15) (w 0x175435783c312c2 0xc7c03043c381ea 0x1c9c38b81910872 0x308c50e825b077e)) (q (w 0xf0c5138a2319b2 0x2ca42ac848f0296 0x1f7c3da87c50d8e 0x1abc14a85b51092) (w 0x125405981cb0baa 0x3dc3a284a1096e 0xa56227873f0e92 0xf0e4d18c5b12b9))) (q (q (w 0x27844b784fd04b5 0x350c15385ff04a6 0x1cc42ab872f0786 0xa441968f4b0d8e) (w 0xb0c4ac87c5050e 0x21243ef87b50592 0x2d62129c1cb0b6a 0x2c8c0db81ef0016)) (q (w 0x2124421823b0f6a 0xb2455382911a52 0x1d140e585d50d5e 0x19944c641b78e92) (w 0x13f4242896919b2 0x64421c80850112 0x96c6fc83bf156a 0x289c51186c71846)))) (q (q (q (w 0x23d434989d91452 0x1f6c52587a518b2 0xe8c3f881b70fae 0x94c00e8371073e) (w 0x1abc14a80cf01ce 0x12dc24a80b30baa 0x1d2407b87450942 0x3dc25688bb0e7e)) (q (w 0x9432340858cc2 0x261450540258636 0x1c5c6a48dd90c06 0x2e0c50541b7941e) (w 0x259c0db82ef116a 0x283c50a8c23004a 0x2144fc89d51426 0x12843a287490e7e))) (q (q (w 0x2cc07b84ad096e 0x18cc6638a0a804b 0x22ea042c6030c56 0x3de2c38ac70936) (w 0x6de1d08db705ad 0x308c50b80f70dad 0x261466c40f7804a 0x3dc3198b390c06)) (q (w 0x61c2af40f79042 0x30c638857d1aea 0x61e21a84e11e16 0x16142c1831b1109) (w 0x276427084351606 0x1c7c5058969036e 0x259c0db896284a7 0x1abc330825284b7))))))) (q (q (q (q (q (q (w 0x9405981cb0baa 0x126c625899284a7 0x3aec4cc4295836e 0x96c14a8085810a) (w 0x2cc0e585d50d5e 0x22ec24d8084852b 0xa5401280b3030e 0x126c4df88ba830f)) (q (w 0xa540c3896712ba 0x2b1c42487df1262 0x72c129858711ea 0x61e07b871f004a) (w 0x14ac5cb8de71175 0x175429485011e16 0x94e41080250166 0x1a8c0db866113b1))) (q (q (w 0x1abc3ed87a511ea 0x377a14ac1cb0baa 0xd9c4e9825d0936 0x1bec185891f1e6a) (w 0x7940db8993032a 0x24c419680850baa 0x61c1298295139e 0x2cc0e586af01ee)) (q (w 0x19845114085804a 0x148c500803501ef 0x2160428b1c806b 0x31ba0c3c4d70c6d) (w 0x2adc3ef87b5000e 0x72c47a81b51092 0x2160428002800f 0x2432129c2ff080d)))) (q (q (q (w 0x3bc0ca85291a46 0x6dc01280b308a2 0x2b1c34882890396 0x21ac53a89cf065a) (w 0x2ce435785d50daa 0x1c04341429584a6 0x274c270843507a2 0x94c59c862f052a)) (q (w 0x72c0db80250166 0x202a129c6af0baa 0x7bc0f881ad04ba 0x274c21a83d1004e) (w 0x9412984950936 0x1abc2ea81cb036e 0x27f424d829484a7 0x11ec2da425384a6))) (q (q (w 0xa5653a8a7712b2 0x94a153caa50f92 0x2c741308ac70b0e 0x94c14a87ae8787) (w 0xf0c24d88b9000e 0x72c0db80b301ea 0x94e58e86af0baa 0x203445a870f178d)) (q (w 0x10d4748847d106a 0xf0e01280b309c2 0x3d44588007087d 0x6dc1e180b30baa) (w 0x2c7435785d50396 0xa9c203425384a6 0x1abc1298b3905fe 0x94e14481cb0baa))))) (q (q (q (q (w 0x1fa456083b31d71 0x16d40f7873702ae 0x29dc3b08959139e 0x98c3e487cf14ea) (w 0x6b42038aa504be 0x175435782ff08ae 0x302a153c2890396 0x9e42cb899f116a)) (q (w 0x2ce439b8c17032a 0x94c45e8a0f054e 0x1c1418880250166 0x347c59c4253810a) (w 0x7d2153c19504f3 0x22ec1b480c312d6 0x276424a849b1362 0x2ea436a8737182e))) (q (q (w 0x210c53b8b2310d6 0x1abc2ea81cb036e 0x2cc0ca8d1f1672 0x2bec38840c3804a) (w 0x191c4d882ef163e 0x1cdc51443c3886a 0x11ec36a43c38786 0x220c53a8ac9154e)) (q (w 0x14a428083c310fa 0x16d434589d909c2 0x6dc0618c5911ea 0x17540e580851042) (w 0x9405981950d5e 0x310a061c25312c2 0x210c2c98b230c4e 0x30c4b68a2311ea)))) (q (q (q (w 0x940ca8253010a 0x252c48c40c38166 0x33c089809f017e 0x1a4c53a8a610592) (w 0x1b54563886b10da 0x138431b8a010936 0x72c0db89dd12da 0x940ca86af0baa)) (q (w 0x2fc72543c38166 0x100c1df805f0632 0x13d44858735007e 0x2c542c183d10792) (w 0x65468f84350a52 0x1240468c2a807f 0x3024067832d022e 0x21ac3498a750592))) (q (q (w 0x79435786d5158e 0x940ca81cb0baa 0x18dc45d405f8166 0xc4401f805f0936) (w 0x94c41083c30e0a 0x30c0598025010a 0x27a439b89e2807f 0x30241968c2b0f96)) (q (w 0x2b1c435869314ea 0xfc24a84e10daa 0x17540e581b70166 0x208406183c30d5e) (w 0xfe012808504a6 0x242c39b89b112e1 0x10d4294858309ea 0xf0c01f825b09c2)))))) (q (q (q (q (q (w 0x72c2ea86af032a 0x94c04280250166 0x17e3a1803f9042 0x299c04f8d97081d) (w 0xa5458b4085872a 0x175435787c91496 0x21450240bf8396 0x1c51380bf1aa2)) (q (w 0x27844ab896f09c2 0xc7c18b88d31426 0x2cc07a85d505de 0xdac59c805f004a) (w 0x97401280b3032a 0xdaa042c03f04ca 0x2fe59c8195063e 0x21405f81b71425))) (q (q (w 0x1754357825d04ca 0x17c01280b30396 0x9dc20d4085807e 0xa05fc36b06ca) (w 0x26ac423405f80be 0x2a9a061c071069a 0x29d453b85b508f6 0x175435787af04c2)) (q (w 0x37bc4ec42538396 0xfc400389e31672 0x72c270825b036e 0x1cf401280b301ea) (w 0x1abc0428bb3007e 0x6de129805f0baa 0x33741b2866512cd 0x31646e08693065a)))) (q (q (q (w 0x1ec453a8a771496 0x65402f85d50f5e 0x1a8a12dc0b3004a 0xd02130cac70b0e) (w 0x30e03480c3063e 0x3cc08b849504c1 0x96c0f880270186 0x17540f282bb142a)) (q (w 0x19a401280b30396 0x17c042803f0e7a 0x22ec47e856484b7 0x43c26b81b7013e) (w 0xaec06180f3022e 0x19a401280b303ca 0x7c4013805f007e 0x17540e5825b04a6))) (q (q (w 0x36e44f140c3810a 0x1abc26b84e11176 0x9405981cb0baa 0x26aa0dbc03f0e7a) (w 0x5ac1b48365063e 0x30c0db811701e6 0x19a405981e50576 0x7c4013805f007e)) (q (w 0x17540e5825b04a6 0x940598195010a 0x19943d98b38807f 0x154460b405f863e) (w 0x29dc39e8a9f010b 0xfc26587af14ea 0x28a2061c0b3004a 0xc02f8661017e))))) (q (q (q (q (w 0xa2401280b3032a 0x175406183f11672 0x17e3a1873d0396 0x362c42186711d01) (w 0x30c0e5805f11ea 0x277432d8a0080bf 0x1a7c7748cb70722 0x2d5c6be848909ee)) (q (w 0x1e9443585b5073e 0x1b1c2ea87db14ea 0xcb44f840bf8aa2 0x2fc1648c09019e) (w 0x15442bf858307fa 0x132c0e586af0d8e 0x65402f8289007e 0x268205fc0b3004a))) (q (q (w 0x338201aca33006a 0x7ac0f7807d0766 0x1f3c53b87610b6a 0x6b45db84070f92) (w 0x1abc1778cbd1672 0xfc23b81cb0baa 0x1d2c0a583de8187 0xd9c1df82730aa6)) (q (w 0xcb419b80350186 0x30246ea80cf02ae 0x1abc15d8cf10592 0xfc26581cb03ca) (w 0x940ca805f0512 0xd9a0dbc7370166 0xcb419b83390186 0x14fc2a98725077e)))) (q (q (q (w 0x22340598195007e 0x7462c868b1586 0x6dc3ed87a50b6a 0xd435785d50396) (w 0x794012805f0e6e 0x32f45db8b388187 0xcfc582425385de 0xc3c1df825306ce)) (q (w 0x160c1ef843b01ce 0x132c0f280350186 0x940ca805f007e 0x1f5c52587370166) (w 0x1f6c3d285b5073e 0x1abc2ea81cb036e 0x1cdc7848230806b 0x14fc1ef80e709aa))) (q (q (w 0x316434583330e4a 0x16d41cf8ac3111a 0x17540e587db0f4a 0x2cc01284cb0d5e) (w 0xd46068b39007e 0x2be40db87d71496 0x17e02f80f7017e 0x255c5e181b31e49)) (q (w 0x94402f82ef0cca 0xa2415d835b046e 0x163c77087e30e6e 0x303416e801d0b1a) (w 0xf7c07387d71496 0xd419987250a7e 0x2b0c4468c590d16 0x1f6c3d285b5073e)))))))) (q (q (q (q (q (q (q (w 0x72c05f8af9036e 0x9426586af0baa 0x2f2202fc03f0166 0xb840d98121023a) (w 0xd9c177866512ae 0xf7c07384d500be 0x30343928b390a7e 0x741cf80350666)) (q (w 0x3b8462c85b50d16 0x292c3f187a5111a 0x6dc3eb87db1586 0x65405f8af90e6e) (w 0x11dc0e585d50d5e 0x2cc012803f0996 0xedc00340358512 0x2c8c6788e9516b2))) (q (q (w 0x212442187df0f6a 0x161c47a81b5158e 0x72c2ea86af0576 0xd414480b301ea) (w 0x2e9c5fb403592c2 0x132c21a85290b06 0x33c024405f832a 0x157419684911d36)) (q (w 0x6540f282bb1856 0xefc0738048817f 0x79402f80bf0506 0x2c7202fc1950996) (w 0x94059805f168a 0x269202fc035007e 0x1dd439e811f17e6 0x1fc41df8709163a)))) (q (q (q (w 0x2e5c06780e7013e 0x3aac08b81190746 0x7c466080270766 0x2fe00e847704ba) (w 0x1d3c3bd82631981 0x305a061c8291056 0x80c06185470e4a 0xb7c090811f023a)) (q (w 0x2ce45cb8b050c3e 0xcb417783170632 0x2fc1b4836b0aba 0x1a2c348858f003a) (w 0x31642da86d50d26 0x1e94435888d1dc2 0x29d456187e30ec2 0x65402f87d70fb6))) (q (q (w 0x11dc0e585d50d5e 0x2cc012803f0996 0x1d0c4d0405f806a 0x3d3c20d83430876) (w 0x132c0ca85831c7a 0xfc02f85510166 0x8640f540bf804a 0x1d8416f87110436)) (q (w 0x1f5c3ed87e310fe 0x1ba414881cb1812 0x19e431240c385f2 0x3d3c61587330dfa) (w 0x2ce428080c3065a 0x65431385830afe 0x22ca061c5510996 0x2ca424480cf073e))))) (q (q (q (q (w 0x30c05f41b38d8e 0x17c01a80b30baa 0x2b9a05fc025007e 0x12c418785f7086e) (w 0x13dc45d80e71dd2 0xe7c5ab83df1afa 0x1e9443585b50daa 0x175435787db14ea)) (q (w 0x15fc2c183fd0396 0x1b1c3968259190a 0x132c02f85511e9e 0x30e01280b3007e) (w 0x33c1ef8cb70295 0xcb406181b79d36 0x2cc2658f4b1e9e 0x9401f805f0aa2))) (q (q (w 0x30c65741f1817e 0xa440d9869f1e9e 0x72c2ea86af03e2 0x17c2a880b30996) (w 0x3d3a061c025007e 0x6cc604869f065a 0x6da0d9c5510396 0xa447a58f4f065a)) (q (w 0x23d442487df0366 0x17c2a880bf0186 0xfc26585d50d5e 0x1052012c0b3004a) (w 0x249201fc26504c6 0x17e00a892f1442 0x3d7a059c22f1671 0x1b2c37540bf82b6)))) (q (q (q (w 0x6ce00a88408187 0x2b820dbc0371a49 0x2c9c13686090c2e 0x6f40ee86e90516) (w 0x204c441880f0356 0x310462289dc83e3 0x24ac51842198d86 0x28cc3098022845f)) (q (w 0x283c59c80a9092e 0x5045828a21100e 0x4c410c8819156e 0x8bc51880bb08aa) (w 0x5449b81b50b22 0x165459340a981ee 0x2c1437480f783e2 0x2ce418f88071466))) (q (q (w 0x279c17782ad0372 0x206455b8c6f126e 0xa2405d89c11196 0x7c63308a23146a) (w 0x26046208af50dbd 0x1984511822f1462 0x204c44181f08433 0x3b7c4ee41f18432)) (q (w 0x2b445078b090222 0x2ff45688a0f0a86 0x2b445074219901e 0x28c40f882191302) (w 0x2a60548987045e 0x2adc44180f70281 0x144c23288191026 0x293411540f78dd2)))))) (q (q (q (q (q (w 0x26520f8c1dd1a5e 0x34643b54219815e 0x2acc0bc8175065e 0xa4417985031f0e) (w 0x14ea117c443015e 0x96421842318636 0x96e265857e84a7 0x131c1d38d27196d)) (q (w 0x1d8a130c4dd0aa2 0x98c12f874f02a2 0x3b944fa81af1d36 0x72c01b8703166a) (w 0x1c8c0ad833a82a3 0xa442d983a3104a 0x91c3f387f10d26 0x270c131861c82b7))) (q (q (w 0x91c0ad82c901ae 0x72c74681af0e12 0x3641d140d78346 0x35c73f82c30b66) (w 0x6bc0d187090fe2 0x56a06bc1cb1d1a 0x84474d82c91a52 0x7bc7048d070056)) (q (w 0x9425a815101ae 0x1ed43b48a7717fa 0x21ac53a8e8d10ee 0x1abc0e585d50456) (w 0xc60188cde8057 0x2c8c22f86911771 0x122c37c40d794c2 0x6be18b8b3882b7)))) (q (q (q (w 0xcaa108c2771671 0x8d459c4247842e 0x97e31d8b38846b 0xa1202dc05b1671) (w 0x9d459c4277842e 0xa161948b3884eb 0x190214ac2170c7d 0x18a459c42c3842e)) (q (w 0x8b61168b38862f 0x2ce2030c21700c1 0x16459c426b84d6 0xc7e1a78b3880b3) (w 0x2ce2194cb771671 0x135459c432b966e 0xcee10b89ee865f 0x2ce219fc2171299))) (q (q (w 0x37bc59c43418c6a 0xd3e6508b388687 0x84a1adcf091671 0x3e2c59c4213842e) (w 0xe5610b8f688723 0x2ce21d3c6c51671 0x20dc59c43b3899e 0xf0e4038b38876f)) (q (w 0x2ce21e8c2171355 0xc7459c43138626 0xf7e5958b38863b 0x2ce21f8cc691671) (w 0x32f459c420f841e 0x30610b80c087fb 0x3dba201c2170ac1 0x85c006440f842e))))) (q (q (q (q (w 0x85e1838b38801b 0xc1e202840908d9 0x28ba202c3811799 0x1bdc1d9441581b2) (w 0x284c6d589e08767 0x30bc15f88e0887f 0x29dc376826d14e2 0x161c22e880f17fa)) (q (w 0x9b61d084430702 0xafe48685cd11b5 0x10fe4c5843f11f5 0x331222bc38d15d1) (w 0x1a740cf445d8c06 0x1d2458e419f8db2 0x11f63a2800288e3 0x121664d880f19e5))) (q (q (w 0xda2247c6af1b45 0x6d44044491900a 0x125e05a8e4d003a 0x2fd2267c0bb01ed) (w 0x7f226ac4a70886 0xbbc54741e383c6 0xcb412e8ab706c6 0x357454b8b851092)) (q (w 0x72c14485e3036a 0x9c5d2891089ef 0x158c50445038176 0x110c76f84e30776) (w 0xe041d08e190932 0x20f43fe883517fa 0x148e0d883bb820e 0x14ee5058ef111e5)))) (q (q (q (w 0x1a2abc1b50775 0x14ec4ec40078b96 0x15760cf89608ab3 0x284a2b0ca831175) (w 0x1cc514456395a2 0x127e24f881c8acb 0x164e1b288690cc5 0xefc61582e903fd)) (q (w 0x20820ffc1951132 0x67c56881110a46 0x3562174c8bb14e6 0x24f449485430572) (w 0x2a4c18d82e9125e 0x4442e188bb15a2 0x33c04f85028573 0x155c6c98f811876))) (q (q (w 0x1bbc3d042e9836a 0xaf448645038666 0x140c58286bd0786 0xba44f189d50886) (w 0xae44b08289161a 0x24ac7718a930b86 0xae645d8ad10222 0xba11dc7050475)) (q (w 0x1d5c3848adf0706 0xb3406f80dd0eee 0x163c2c6864d0476 0x1e9464485b30b6a) (w 0x1f7476f881f0f46 0x175c0e585430742 0x23144dc89331416 0x27ac15c8a2913b2))))))) (q (q (q (q (q (q (w 0x24ac54986691176 0x3b8c08886b915a2 0x323c4f0402f9c72 0x2a3c3e88a870e76) (w 0x12ac30c80228477 0x24a449d88ff0047 0x25845f280730476 0xc9a039c2ef060a)) (q (w 0x8ee2c986630506 0x28ec18680231239 0x258451489e3127a 0x22ec11d830500e6) (w 0x2a4c35e83c31c72 0x8e017892b1dc6 0x12ac2f1850b1c1d 0x278c49e85610702))) (q (q (w 0x1ba439d8a931c62 0x13dc08840738c32 0xae64f085631276 0xaf61c084ab099d) (w 0x27344f1891d0ac2 0x1b3439d8e3111ae 0x3b8c54982b900e6 0x8c582802f1256)) (q (w 0xccc04942b985de 0x158c49d8a3b0a46 0x4442e1807313c2 0x19a415c8961033e) (w 0xbc4958ee31526 0x15941778023160a 0xae6017892b1526 0xb3617a82f90ab9)))) (q (q (q (w 0xba61668073033d 0x27344f182bd1239 0xcb439d809311ae 0x33d41b583630316) (w 0xb34174896100e6 0x442039ca930cd2 0x28ec1998093093e 0x28b44f085631276)) (q (w 0x2c1415c856500e6 0x19a4495802f0046 0x2c2477182bb1526 0x96468881108047) (w 0x9fc5848ee30576 0xbe01186df09c6 0x4345c48bbd1a21 0x3b8c15d802f06d2))) (q (q (w 0x1b7c271827f1612 0x16ac734402f8046 0x124401e843d07ba 0xc9432c827f03c6) (w 0x9fc017811109c6 0xaec0118b090dbe 0x8ea011ca931dc6 0x385c271402f860a)) (q (w 0x8c52f80030dbe 0x5ec17e8c1c8047 0x1124305809880e7 0xa2c37782f11d16) (w 0x24e1d0858703ba 0xe1404986c31d4d 0x150c1d081f717aa 0xafc44b89091222))))) (q (q (q (q (w 0x1b44378853100e6 0xdc25c83af03ca 0x2bb46c681b50bc6 0xccc52c40938b0e) (w 0x1af418e8b051082 0xcf4189843e8133 0xbbc1798363160a 0x2645cb817b183a)) (q (w 0x2bb4088809319ea 0x8c0da8d8d1176 0x2102049c3af1c02 0x78204cc1110c5a) (w 0x2584011809903ca 0x24e55180930222 0x1bc42988e051219 0x2660f286d108aa))) (q (q (w 0x244457185430501 0x43635888971212 0x11145dc8c530fe1 0x1e1459183710746) (w 0xa443eb83751c5a 0x2c143778dd50666 0x172c2c3810d0d7a 0x26445d8ee30d62)) (q (w 0x4440cf80931c02 0x1c5c5358bbe8133 0xc6c68a8c51102a 0x161c0cf898b12fe) (w 0x35a086c1110b96 0x375438b87d70c06 0xc6c56c8b0518a2 0x328c0868b9d1426)))) (q (q (q (w 0x22ec25780af0a1a 0x4442e5819f1c02 0x11a45f340998132 0x1a6426c89e11642) (w 0x26436c86df0d3a 0x24c53940998126 0x22ec24b884081af 0x35c36f8ca309b2)) (q (w 0x2644b080930222 0x2645d58a728133 0x8c5b040938126 0x8c0498b608133) (w 0x9fc11b81e28127 0x13c026892f0ed6 0x4dc09d898102a6 0x1e3c3b28a87022a))) (q (q (w 0x318c29e87d1004e 0x5ec28685ef05fa 0x1360dc80b5095e 0x24bc71f8321078d) (w 0x2eac36f83af0222 0x35ac48240d79946 0x2c32086c2ef0642 0x13406b810d078e)) (q (w 0xebc36f8bab1946 0x8c690404d8222 0x1360268aa308aa 0x1360268c510721) (w 0x139a06bc0931619 0x1b6465183c70d82 0x258418d80d70dbe 0x24c0118111009a)))))) (q (q (q (q (q (w 0x2cf2026c4550132 0x24c026893b1a5a 0x346c6a3404d8132 0x150c4c589e10b92) (w 0x284c13f8ca30ca6 0x2640498e011276 0x22ec088858715da 0x66401640d7809a)) (q (w 0x2e6c6308d0f0922 0x9fc6288ca309b2 0x4440118a930dbe 0x35c45d8b0d005b) (w 0x16a2026c093009a 0x1562049c9331436 0x1ca06bc6c30b46 0x35c36c4073835a))) (q (q (w 0x444011846719b2 0xb4049866915da 0x276206bc4d9009a 0x2d844b081a500e6) (w 0x336438e831b0cc2 0x8c26c80d70656 0xb4049866908aa 0x3a62016c6df009a)) (q (w 0x256455d80b10142 0x21340b9810101fa 0x258424887690fbe 0x11ac13f8d0f1046) (w 0x10fc1d0893b0cde 0x136478e80d913c2 0x328c25186df1316 0x289c46989c91426)))) (q (q (q (w 0x2a4c576802d11f6 0x1340888e010046 0x24ec1498822805b 0x3642a18399178a) (w 0x328c551898b1426 0x23ec46989c9095e 0x380408886b10046 0x260a016c02d1176)) (q (w 0x3c0401640739946 0x9541b4402d809a 0x3f40fe81e302e6 0x208c3c68769004e) (w 0x3646d083a1015e 0x260c4ec8a0b1176 0x266c59d84951d0a 0x24cc36f827f1946))) (q (q (w 0x28a4358802311e6 0x5fa026c1111526 0xcc19c833705fa 0x69c4268a6501fa) (w 0x2adc3b487df016a 0x364235882312c2 0x262c5098da10742 0x297c47d88d313c2)) (q (w 0x12547428ec31176 0x2a8c36f86a71c62 0x44440686d91946 0x24e016899b0046) (w 0x2584050c3191ca5 0x246c49d84d5031e 0x23ec469898b1426 0x3a1445d84c90046))))) (q (q (q (q (w 0x241444b84d48163 0x2ac18d832112c2 0xc845ca40ab8886 0x9fc36c80ab1222) (w 0x22ec26484950126 0x8c0168b611d0a 0xb404980b1161a 0x2582055c1111946)) (q (w 0x23ec48d8d8d1602 0x13cc4b040b18046 0x8c0588b611b1a 0x67c0d88cee8163) (w 0x4446c689611082 0x24c058802316c2 0x3a1445d80ab005a 0x368408840ab805a))) (q (q (w 0x2bc782880f17fa 0x2c647d8a131316 0x35e0dc8b3312c1 0x17bc232893512c1) (w 0x20fc41e8ab7150e 0xe4434e80d7020e 0x4441c08c510db2 0x328c0588b61015e)) (q (w 0x3a1426488bb0156 0x24c0168023092a 0x15dc5f340938dbe 0x266c0498a728157) (w 0x3c4c4b0402d805a 0x24e0cf8cf507be 0x2e52058c57b0d05 0x266a06bccf50d9a)))) (q (q (q (w 0x38040168a730e76 0x406181880281fb 0x43619381970ccd 0xbbc16687cb160a) (w 0x5444bf4137805a 0x1f5c3c787b1117a 0x847098485088e 0x1694301801f1776)) (q (w 0x380437180230a76 0x275c08880fd0966 0xb42898a931946 0x84235804c8043) (w 0x132407e8137075e 0x63c05040218dbe 0x11ac48a89330143 0xafa0a8c0fd075e))) (q (q (w 0xebc01181511b5a 0x328c36f84c901fa 0x258436c869d0222 0x544057802082a3) (w 0x7c544402192c2 0x1b8c2d28603164e 0x2d407e84b31c02 0x24ca0bfc02d0a26)) (q (w 0x260c058827f03f6 0x20640048603156e 0x23145058a951c26 0x4dc70086e302fe) (w 0x132407e84b3005a 0x1ea0bfc0b50dbe 0x1af45828073016a 0x6dc4974073922a))))))))) (q (q (q (q (q (q (q (q (w 0x29943e48bfd1b42 0x7e43a6407b9082 0x2ff46d089110d7a 0x299414487c914ea) (w 0x4dc70080fd0046 0x9fc0ee86df0992 0x44403d818b9082 0x3f4010817f1946)) (q (w 0x8636f84c9026e 0x1ee651818b0221 0x2455983b9165d 0x1ec491889b125e) (w 0x12cc09b80b502fe 0x175c65186df0992 0x8607e80210222 0xebc010846b12c1))) (q (q (w 0x14ec026402181fa 0x8c0a88ca30222 0x8e36f84c901fa 0x282c011817f00e5) (w 0x132409b8021118a 0x110c22840218dbe 0xb450589150047 0x1b7c26480fd0966)) (q (w 0x67c4b080d70126 0x860108ec30042 0x22f44d980f71221 0x206455b8cd2809b) (w 0x2d4582804d1e0a 0x33d406b896107be 0x12cc0168137033e 0x841c086df0992)))) (q (q (q (w 0x3ce4706404d81fa 0x206440a8ab714d6 0x3832039c1b90c32 0x3af434a86911226) (w 0xe0405a81b900e6 0x28448840738c32 0x2ff460f8da1125e 0x312408088351082)) (q (w 0x258465181110b92 0x84026861900e6 0x1b8c07e86df0992 0x22ea010c02d1c02) (w 0xb439d80211a1a 0x2992010c0991c02 0x144c1808465155e 0xdc754402d816a))) (q (q (w 0x3bba026c0ad01b2 0x399c532407b8666 0x186418187aa8127 0x33d433e40998362) (w 0x745b188c48143 0x3de1488a4081af 0x3cc438b86a10651 0x844e340fd916e)) (q (w 0x54613a83de826f 0x32120bfc45b0ec5 0x9ac1b1418b84b2 0x33242a08659068a) (w 0x5660ac86dc8333 0x362a0d2c6c906b1 0x113c27f41a795ba 0x5660ac8480836f))))) (q (q (q (q (w 0x1f2a0f0c06b09f9 0x2d4c10b410d821a 0x2c140da883283ef 0x284c79689a283fb) (w 0x3aac5cb425591f6 0xa4e0c78b968503 0xae613281ad0c29 0xaf625680bb186d)) (q (w 0xc0428980bb0589 0xb162928b96857f 0x212a174c6d9138d 0x100c5cb41f983f2) (w 0x177c5d6430d85fa 0xc763668b968627 0x160a192c0211639 0xdaa194c5851c82))) (q (q (w 0x31b219bc2751992 0x1e240894339811e 0x2a3c04f82ef0232 0x17c4000434598de) (w 0x4f6589813c86b3 0xdc660b87411255 0x2c721bac3d50f75 0x26ea1b8c02106e2)) (q (w 0x2e7c586438383ba 0x14a421a858309ea 0xe162568195092a 0x28e4384838d0ebd) (w 0x36c40708b970f0e 0x3d144f0809b02a6 0x264c377873705c2 0x14e408b8327004e)))) (q (q (q (w 0x1f3c43d848b019e 0x2d6c19682ef0f92 0x25e4615836b0512 0x22c4494801504fe) (w 0x12c40ca8385134e 0x3d424a84ad0936 0xcb40fc409b8372 0x1cfc3e48c2b14ea)) (q (w 0x38613f81b916b6 0x1f443488a871c51 0x7e61c082ad16a2 0x17cc44a88c31315) (w 0x25e42ef81f90d1e 0xbf40dc801501c2 0xa2c202805e81c3 0xc4c0fc89230d26))) (q (q (w 0xbf407089290bbe 0x1cfc270405f8372 0x2e7c76b875081c3 0x10d41ce86a50a02) (w 0x171c070873f0a52 0x1b442c882a31802 0xab43e88a8708aa 0x140476b892e81c3)) (q (w 0x5427085291632 0x1f4454380e10e7e 0xbf40dc82ad00be 0x38609f8bde80bf) (w 0x4f209fc3bf1855 0x24e209ec29b0d9e 0x1d1c49d41f9864a 0xe160ee8cce855b)))))) (q (q (q (q (q (w 0x24ea1c8c89d0f5d 0x11c21ccc96f0ee2 0x379c4b043b990de 0x1ccc33a8b6e878f) (w 0x17241c08bd2880b 0x1aac6df443d8b0e 0x22ea224c5c7087f 0x119e53984518962)) (q (w 0x2a721e3c3c7138d 0x2d4c6804469886a 0x9cc480446b861e 0x1204234846a8903) (w 0x101c6644469886a 0x271c4b0884105de 0x106c18781a50f96 0x125454e86f50042))) (q (q (w 0x12042e08be908d2 0x363436b41a5886a 0x285c45d896114e6 0x6945b08be90dea) (w 0x22ec1e38820834b 0xf1e38285011a12 0x271c539812f1081 0x15b445d88211e4e)) (q (w 0x106c2bc8f4f16de 0x285c010843b086a 0x3084586412f8dea 0x4be5b0812f034a) (w 0x214a0d2c1f11249 0x16fa203c28f0aaa 0x7ec36a83430baa 0x29845868ab710da)))) (q (q (q (w 0x126c76b8c211032 0xde405d8a0d1042 0x271c4b0810b06f6 0x101c2808d091176) (w 0x285c0108be90e0a 0x2082097c12f0dea 0x271c4b085d31bce 0x22ec2bc8f4f14e6)) (q (w 0x2dbc20d85011a12 0x2fa4097843b086a 0x1bd43828021142e 0x1c4c0ca8646825f) (w 0xbf45a34343825e 0x9845394407815e 0x86415a802b1042 0x258411880cb161a))) (q (q (w 0x342428086f5080e 0x42c78588bb0e0a 0x19c216841906da 0x33641bc834316c2) (w 0x180c0108669138e 0x29ca015c12f116e 0x33642ef85c7042a 0x1012065c6f50cd2)) (q (w 0x42e015828f12a6 0x373c10aca7b0619 0x6e435684a91eae 0xc4c03b830c8463) (w 0x250c5398841094a 0x8c45b081950a52 0x258406586ad0372 0x20841df89c719b2))))) (q (q (q (q (w 0x2f9c08585510aaa 0x4bc30188b70056 0xae01086690dea 0x32e78584d71d95) (w 0x29cc21a84e10791 0x305c35481b900ee 0x336445b86030056 0x22ec1bb83790cd2)) (q (w 0x108a085c6310196 0x2c1458681df0f32 0x210433b824b04fe 0xc6c2db836b0476) (w 0x305c085896119ba 0x42e0ca83790056 0x2ee40d881cb1d5d 0x21042c38b0d004e))) (q (q (w 0x279421a80430796 0x12c44108a73188e 0x22ec08584950936 0x336445b86030196) (w 0xddc1bc837b0cd2 0x3cd4064410b8c62 0x2b4c03686a1031e 0x258413f831b0562)) (q (w 0x10fc00b81b9161a 0x19a466c88b70c06 0x3002097c10b00ce 0x13cc6e78961042a) (w 0x180c4168b0d0362 0xde43348cd9116e 0x77e10a8bac831f 0x27c58280370829)))) (q (q (q (w 0xe240518a731042 0x3c2c31c84d3097e 0xe7441040a386f6 0x22ec03b841114e6) (w 0x373c0ef89610146 0x22dc31586030362 0x336436a841906da 0x4bc0c788410cd2)) (q (w 0x42c5b0863100ce 0x28e0158c170d52 0x2d4c0cb80471711 0x11e13f806d1616) (w 0x25840dc828903bd 0x21040518b0d008e 0x2d84033812f031e 0x19a445b8cd90216))) (q (q (w 0x28e0158c170d52 0x77c53d83b71175 0x305c5b082890d52 0x8d2085c0670056) (w 0xcac664852b00ba 0x33fc664405d8372 0x22ec1b58b970962 0x17408580cb1b62)) (q (w 0x210421d84f116a6 0x20b440686830cfa 0x29cc1bb83791702 0x17613f80a3122e) (w 0x2e5c61382ef1971 0x36c445d884106d6 0x42e0ca80cb002a 0x22ec40680af1865))))))) (q (q (q (q (q (q (w 0x35242808d091e16 0x245c53987050e3a 0x338c582412f84fe 0x2984097830b0642) (w 0x22bc43b886d156e 0x1740858b6100ce 0x29cc0158c170d52 0x258413f80a3122e)) (q (w 0xb64496405d961a 0x2d840a281f11252 0x15f40ca81890abe 0xcac219802b14c6) (w 0x42e29386611266 0xa2c08584951801 0x10cc610892517ca 0x250418582ef0656))) (q (q (w 0x19840518e25172e 0x1c52085c05d0a4e 0x3084490412f8d42 0x28c02e84330216) (w 0xacc0ca80c880bb 0x3c2c586827f00da 0x1c5c38e86a10a56 0x176051805d0636)) (q (w 0x7c408686611afd 0x2c844b086651852 0x2adc530845f0d2a 0x2bc36a887710da) (w 0x1aa45b080670192 0x140402e802b182e 0x22ec3828d090a56 0xbbc7c840c99e16)))) (q (q (q (w 0x33c0738789027e 0x311c08981191082 0x33405d83c70996 0xde41bd802112c2) (w 0x22ec3828d090a56 0x2ccc066c1951e16 0x7c45b040c98192 0x2c1418d8961019a)) (q (w 0x3243508ebb0e2e 0x1c146848f0b1176 0x14a423340c98146 0xa2c60080670196) (w 0xc6c0d88b0512c2 0x1c7440682ef0616 0x28c06486610656 0x17cc600406780ba))) (q (q (w 0x56c43540c98676 0x182c43286d50172 0xe0422182910666 0x258c45d895b056a) (w 0x25a44af88a112ba 0x5b416a87510192 0x132c26b855f07b6 0x14a45318a47092a)) (q (w 0xac60b86a9032a 0x329c21983e903ca 0x8429386610656 0x37b410186d2819b) (w 0xcd43bf410b85be 0x1c942c382d3114a 0x19142788257116a 0x14fc582867f0dde))))) (q (q (q (q (w 0xb6c5a9835f06c2 0x12a425e8a630afa 0xc436a822b092a 0x29dc444876110da) (w 0xbac3e487cf1496 0x3345b081850676 0xbbc185831b172e 0x329c330832b025e)) (q (w 0x149c21989411c4a 0x1aa4382866900ce 0x174051802b182e 0x8ac05a87e080bb) (w 0x2bc2754067896a 0x8402e89c68147 0x33613f891680bb 0x44e3e4848b169d))) (q (q (w 0x3982097c6230b49 0xdaa0a2c52b0642 0x126c600415b832a 0x25f44bf85f31bd6) (w 0x63e0f2816d92b6 0x7ec3e4872118f1 0x126c3cc41df8176 0xd40ef895d12ce)) (q (w 0x2edc43c8dd4806b 0x63c01a8965132e 0x27f42528312806b 0x27e4066812f13a6) (w 0x295c50b8965125a 0x27520c7c6230dee 0x309c24d892f019a 0xaa4525886d0daa)))) (q (q (q (w 0x1b520efc0bb0be6 0x4bc4b48587062a 0x1bbc148849b0886 0x63c0ef8c3912ce) (w 0xd435487050cd2 0x357c177830b1992 0x285c52b8145172e 0xac60b86230dee)) (q (w 0x4bc02f8982831f 0x2ec2f9849b00bf 0x63c4ad897d12fe 0x295c0158c17006a) (w 0x2e5c31186f7142e 0x332418582ef028a 0xb3a01ac0f51abe 0x77e038818f96ea))) (q (q (w 0xac21a84e10652 0x77a0f8c015032a 0xefc05841df802a 0x7c401581ff03be) (w 0x188c09b8035002a 0x3a473c403580ba 0x29ac71986f88163 0x186c3e487cf0916)) (q (w 0x27f42c3827b05ca 0xa2c4be8333025e 0x22e44d7899713a6 0x1bdc52b85ed12ca) (w 0x293461341df8c46 0x23220f8c0bb14ce 0x1f94409879b043e 0x6a410d861b169e)))))) (q (q (q (q (q (w 0x1aa463b8b931892 0x161c14886ef0962 0xa43ac42158702 0x186c37c810b0172) (w 0x86e1c086ef0436 0x4e401485110215 0xa61c080b90eb2 0x20c115c51107f1)) (q (w 0x89c014814d0df2 0x28e410d83810dde 0xa61488333169e 0x53437c84250455) (w 0x28e410d80290376 0x20e424587c1169e 0x85441a883f107a 0xa4419989690702))) (q (q (w 0x1c143348c39025e 0x7c4450895f0bda 0xa43cc895c8053 0x2762014c4b103e2) (w 0x273c36a809b025e 0x1f245258a7510da 0x264c05d833314ce 0x1bdc52b802912c6)) (q (w 0xa607a86a90c46 0x1bdc52b805f12b5 0x31d44bc84b10c46 0x25e452485f30962) (w 0x2c40ef802912b6 0x2e5c31186f714ae 0xc3c03084388053 0x2e9c1df867f0cae)))) (q (q (q (w 0xd42658029086a 0x285c1ee802b182e 0xc2c17786230dee 0x51409b8d5f1992) (w 0x243a014c19500ba 0x188c30084e50486 0x15d40ff8bb10752 0x2ec4121802b072e)) (q (w 0x2d942904035918e 0x17cc2588c7480bf 0x256c4be89791246 0x17c12785b880c3) (w 0x10ec01a84cb099a 0xa43008243118e 0x303a014c05d0c46 0x258c4b480af0362))) (q (q (w 0x2c8c17589211176 0x21dc4368ab714c2 0x2ec43e6865f0daa 0x285c52b83dd0486) (w 0x5145cb86230dee 0xc2c0158c170d52 0x324201acd5f1992 0x7040d0405f8362)) (q (w 0x1e5c07181a3040a 0x345473586950d22 0x5d438a850104ce 0xdc6168cdb01fe) (w 0x258c3cc8753015e 0x2e5c49088bb12ba 0x20e53087690cbe 0x2d2c69781fb1249))))) (q (q (q (q (w 0x21dc4368ab70106 0x1aa45cb865f0daa 0x26e0d2892c8107 0x27e45d383bf122d) (w 0x21b436a84950952 0x6b40fd80671496 0x2d843548b4b0136 0x258421a802b182e)) (q (w 0x1bdc50b8a570106 0xc2c0a28b970c46 0x2d8401a8d5f1992 0x4e2041c02b182e) (w 0x258c4b480af16fa 0x22ec4af88a112ba 0x26e50b80cd14ae 0x197c04d8a9905d5))) (q (q (w 0xd404180cd025e 0xc2c664802916c2 0x4dc3548d5f05de 0x1bdc50b8145172e) (w 0x305c02e85ed0c46 0x33453940298056 0x19a42e985c719b2 0x3d04406402b8052)) (q (w 0xd601480cd0cc2 0x2d41558ab10c95 0x258202ec1b90512 0x2d84013805d008e) (w 0x10c4108841079a 0x29cc4f2882d086a 0xddc1bc88b70bbe 0xac01a8cd91176)))) (q (q (q (w 0x3362015c0290cd2 0xe2201ac6691e82 0xc6c76580cb018e 0x285c38e84330d3e) (w 0x90c65880350d06 0x1154201827f0052 0xac7858661076e 0x336406689d88057)) (q (w 0x198401585d30b8e 0xa2015c0290cd2 0x1984406802b1e7e 0x1952014c021138e) (w 0x2f42015cc850996 0x2c8c07040358376 0x3c2021c4b114c2 0x11e0b0810508de))) (q (q (w 0x296a014c3e10051 0x259202ec205040e 0x2c92041c0af015a 0x153412d409b896a) (w 0xbd40898bce8163 0x8240908374818f 0x22ea065c2df05c2 0x3362be842f1d96)) (q (w 0x2eda070c4bd14e5 0xc1408640e385fe 0x3fe01489e081e3 0x1afa082c51f172d) (w 0x178c512411399b2 0x4be2f4802113be 0x24c2084c3050211 0x25820a2ca8f10f2)))))))) (q (q (q (q (q (w 0x29743e54161997e 0x15342c141a38b6e 0x229c5cb41a5898e 0x24c443c8f9a835b) (w 0x1aec148879a8383 0x1ba4145879a83bf 0x5c433d41f183ba 0x81c14c87be82e3)) (q (w 0x7fe3b18aa10e9e 0x33143c081e90441 0x6c42c58205052e 0x7ee05681fa83d3) (w 0x2b405a80c1172d 0x8163508c7e8183 0x326a0adc27f02b5 0x8560ee86e90516))) (q (q (w 0x86e1f583ed0b41 0x2292115c07d0851 0x6600c801b12b2 0xa6c794809105a9) (w 0x8ee29683f08123 0x90e4e280211381 0x92e47c802111ed 0x28c2127c54f182d)) (q (w 0x84465425b826e 0x14541fb4261919e 0x277c01089dc84cf 0xa5e52b8966851f) (w 0xf1a14cc0291639 0x22478642a99e16 0x4be790812e8113 0xdc2159c19f138d)))) (q (q (q (w 0x164408942d9868e 0xb6e00a8b3e8227 0x3152182cced074d 0x126405e43158d76) (w 0xc8625e8c2c817b 0x3c5a106ccf50419 0x332466143298602 0xcd6270874a8657)) (q (w 0xae219dcd8d092d 0x25ec1ce42b985fa 0xd1e14588568687 0x384a004c49d0011) (w 0x1abc15a4361893a 0xdc617f88cc856b 0x2e821bac4991849 0x230c48f43898d6e))) (q (q (w 0xe7617a8a8a872f 0x18821d3c2650825 0x8f401f43a98d76 0x136253804c807f) (w 0x225211ec4a9091d 0x198400643b78606 0xeee2e483ba801b 0x532033c1dd00cd)) (q (w 0x276c06a414d85ee 0xf1e0da881681ab 0x42a117c49d045d 0xbdc09c410b85ee) (w 0x9b635b826c8273 0x305a1edc4c11589 0x1bf460b43dd8d92 0xfa637f8c1687c3))))) (q (q (q (q (w 0x305a1f5c4dd182d 0x1cac60b435186a2 0xeae1d58c1687db 0x305a1f8c65d182d) (w 0xd2460b43f78e52 0x100e2748c168693 0x305a1a5c34b182d 0xd5460b434d869a)) (q (w 0xd4e1a98c1686ab 0x305a202ceeb182d 0x1ccc60b44078aaa 0x104e3978c168823) (w 0x305a20ac731182d 0x1c7c2af44198e5a 0x49e0938b968837 0x2e5a211c52f172d))) (q (q (w 0xc645cb405b80b6 0xc261848b968633 0x2e5a0c6c18d172d 0x60c5cb405980b2) (w 0xa161428b968307 0x2e5a191c323172d 0x5245cb4147828e 0x50e0a18b968293)) (q (w 0x14da123c131048d 0xfc420941318262 0x10a630880bc884b 0x19ac21480f90779) (w 0xe042e784b30742 0x1844624883d0ffa 0x10a6718894e877b 0x94e20c82530829)))) (q (q (w 0x37c0e7842b02fd 0x2f4303843d01ba 0x2f624c83bb0742 0x11d206ec4a71959) (w 0x104a0bfcea3058a 0x2f046e641cf86a2 0x144c6f343bb836a 0x2adc591800e8857)) (q (w 0x1072216c87710da 0x12fc3c9808507b6 0x2c1c38e43db889e 0xa401080c4883b) (w 0x10be4d6836a818b 0xbc44b0443384fe 0x439960a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(1,2064508),(2,2804112281281264459785),(3,2231320102577810059113947012988934),(4,103064136238452171058913286),(6,626470203545119583911759577133),(7,59156893052108737706391653046831841286),(8,68916704777362242006098016),(9,257522057164194992526507319301),(10,12282306713),(11,36573991003988746660323369),(12,170436516552711),(15,309517654213071936775535353876),(16,2040049),(17,37782178881774034973245469),(18,544996034964021289),(20,16980516960),(21,7932883670949271076960),(22,309511609325629358112036331545),(23,132503701987481),(24,89464347776934416151158801),(26,269901457261869364899290955782),(28,9740205143287027277828),(29,9740205152083120300036),(31,311994441502340579984106831878),(32,1085478023397187686),(33,69288463701942478093005484225485578246),(34,92369782481033),(35,66498779211523657947078752),(36,65289373713512167852130448),(38,250090184765695795595082702873),(43,212522434562944746281378621978594027842483066687766532),(44,79724055724060),(45,112709404557340),(46,1825605051164074658084740332044292),(47,36573806527532013210411049),(48,35228598830789708346574142234926956589),(50,1823983139865886726),(51,626468990966340169152023789593),(54,139100369060000),(55,11363757329598631878681),(57,37782658488106155097038873),(59,36574359961388218787110948),(61,314467903544854217831882334249),(65,954862078995406869),(66,122609975935072),(68,131955422724237),(72,1107989974555746485),(73,28412966877251568434323481),(76,1032479775533247787902085439517),(77,963886876610732057),(78,124824727087445609443172371),(80,132507124989996),(81,1022641234502095135462077472793),(84,72541194421057839245467677),(85,9335178520513035378784),(88,8117553798958835507296),(89,846773498378551340),(94,22746325391795440772760733902655088439395726303238),(95,1396168114978594847),(96,9334381293209909403669),(97,139100771655833),(98,16980516991),(99,38388006724525521826562084),(100,37886770858703129731698235090246410281),(101,28683330122368432716989370272080975888956438888477),(102,579423041886095876483701276756),(104,1204362756497131427831292435307499367887478790),(106,3813588059175486950821527250374838786812223492),(107,13208895634119619584007),(110,84628017435285878737109000),(112,109959283679257),(113,11363757329598632009769),(117,100066162573463),(118,117658348617879),(119,995364245246484533),(120,132503701987424),(121,117659959279767),(123,51509978324425546684970293619306135556),(126,139104395632684),(127,1085477469681352776),(128,2535603289261842370909833189892121),(130,139103053766684),(131,13134545706773861965860),(132,8744815141316915011762),(133,3501383071578177821898116451357111458084290566),(134,132503769145440),(136,2039910),(137,130307496837232),(138,84628386437720248095547414),(146,234970917024642749074449764047382063738605271225860102),(147,102815008776220),(148,9187437930890198024340),(149,5050849863802034966606782434320407),(150,119857371897885),(151,125357748199465),(152,8154442781860312129565),(155,1974392),(156,11053788212023593983007454858254727097043390726150),(158,968384433085653145),(159,1085471974405382240),(160,11363460090922572947476),(161,6936696432327499284508),(162,314467297569306890674326806566),(163,8117414157133414563868),(164,8117414157133414498332),(165,13423403111),(166,427415755685924351889047673847804501999620),(168,102815679381548),(170,20937876472523666272633334267837341721),(172,31241002605526448710835342701693059638812673097794),(173,1085470875631951968),(174,126940679326662691903455254),(175,132503702003893),(176,11364005052866367823897),(177,107598567364772951415496749),(179,9335160504465661288600),(180,122609909063777),(182,291316934399190475856651725782755853123629),(184,8892402629995381981281),(190,124826203092707527279206455),(191,7969952814325564178460),(192,29015916919841163460083718),(193,10805829660),(194,16980090932),(195,117110136316000),(196,10805829728),(197,1076465325107781728),(198,10805714972),(199,6752292049682506653799),(201,88520954880096),(202,10805780576),(203,10805715040),(204,139100503089196),(207,16711589932),(208,130869835760325128897200163),(209,132503769112672),(210,8080642292567367745632),(211,3300664113795222711140600014906880546931081220),(214,8117288053044909801500),(215,12685058092),(217,11342651446),(219,968391031363125350),(224,38386530984999625062400029),(231,9224480053217543512190),(232,10846928735012546469922),(233,3456788386163638155062543179307782957835534340),(234,10847144912193109418018),(236,96218610196582),(237,1130538759152394390),(238,974901),(239,127243943961394303509946423),(240,7969952817076222763153),(241,6715407572033548124263),(243,14966800539),(244,68628616563011850228200275941207121955),(248,15532721513898436943925),(250,959350843202666592),(251,8892186430273219199020),(252,92367030714408),(253,11363433064927097757721),(254,11364032074464669016093),(255,1924905698787624871766354893517496589961598047575550771204),(256,562186018540358575371365719296923102830647),(258,138001461469350),(262,8117364591142791118876),(263,8892402629995650072620),(264,11879456812),(265,131403116503085),(266,1860055370077528117),(267,1085471976351596588),(268,36573843380488864299982873),(269,13134550210373220933668),(271,12544195846072802246685),(276,37783396438949290068844589),(277,812120101421584147895967686673),(278,130304812621868),(279,1764780107087215558121285832908825),(280,5131749243858214186558894144593945),(281,139100838879358),(282,1062952877964754988),(285,9335178518315622957100),(286,36573843357957120254689305),(288,427444169070258131296160701311448445632538),(289,8053981251),(291,9298010295745848385565),(292,34155954888288459867660308),(293,83570937692184),(295,122610244370528),(297,75566940604991156847100007),(298,767598994579615708725048229943),(301,16643981424),(303,139104127393836),(304,8053981191),(307,7708018837113382072417403835490324),(309,11879702572),(310,334863106856832379271913908648750011195416),(312,1085498366040023198),(314,11879653420),(315,8855234388183416438829),(316,132503299162156),(317,299614134304675797248877436973),(320,12147957788),(322,139100904849436),(326,33851730937318614556082182),(327,109959216758856),(329,10805313564),(330,8855504637150434525229),(331,9335178530960609820724),(332,16979460192),(336,619044377214654560521313239220),(338,16783288447400322568032357254172934152),(339,1085467026267045932),(340,76473708671099032711266400),(342,1134999472658194472),(345,12147687468),(346,299614134230816770506826817577),(347,8117526766917590098068),(348,90673605782064157847527453),(350,102763159216208514900205597),(351,309517654655852341339250524189),(353,9298226494919463764013),(354,121510329843740),(357,1135039061854986326),(358,136897586765883),(359,100616455315609),(360,104465886920854),(363,1693419987257712713),(364,136901479833696),(365,109963445133481),(370,1387164214527172653),(372,2015352),(373,1387210943368503321),(386,12550668332),(387,1067471873238515917),(388,12685107228),(390,1139456889307177005),(391,11678236816),(392,14362927207),(393,299612018130963048646968778797),(394,12617996333166656675859),(395,139104127639596),(396,12685058076),(398,12683935772),(399,9224218816401341014060),(400,84629271813875194875027476),(401,103915995889692),(402,2039920),(403,12819325072),(404,37781219506949420203843606),(405,1139548158972755996),(407,11879563308),(410,8892330553157876916320),(411,139099563622444),(412,534854782214192427331577127057),(413,31133566480215799031472153),(415,8412679115213833052197),(416,103366375243820),(417,8892357582454034055264),(418,762636352097700649172367482921),(419,4169428086949274886189),(420,12819292286),(421,12819226750),(422,12819095678),(423,139100972982316),(424,105015911309438),(425,105015911243902),(426,105015911112830),(427,12819292304),(428,2210946068787488179126735906848772),(429,132507056963628),(432,309521886043731894736724926489),(438,67),(440,37782769240638636752740393),(441,12544740816812287483957),(442,279805582445007700717958987849),(443,197),(444,199),(445,211),(449,13872496534515737862185),(450,100067638714487),(452,4464607518428148457545),(455,207996898847158477818741964804),(456,404296330044478132835677267246861796130854),(457,122607426191521),(458,1135037413527871533),(459,9335137971621834694693),(460,6004217218868554824317546430570504),(461,125358017413317),(462,4612172457768638652436),(465,179226167279687),(466,179227241021511),(467,34155954888280762480902152),(468,26297272838396777641426969),(469,132507191197798),(470,16510730342),(473,16980467756),(475,2535603289261842384427231020949533),(476,9335178504566089719852),(477,267426484283500700389649825833),(478,279805582444985181619504914457),(479,16174686366),(481,12550610988),(483,3457018417376734261557510067379293882184417284),(487,7969898772232433639577),(488,1080961228623568941),(489,131403519107230),(490,1824016129241743426),(491,13872496543861586862121),(492,881506399244266231986502672420),(493,968391027940376672),(494,16577388670),(495,102816149143596),(496,16846250110),(497,235),(498,136905708183648),(499,57728051781671),(500,16846119038),(501,16576921702),(502,131406606360702),(504,132507191599230),(505,7221280614359363798183568682098724),(506,13134550210374026240036),(507,135804652871806),(508,126941195970631135958433804),(510,103912170799148),(512,135255903486054),(513,131403384602726),(514,131407411134566),(515,122606217838688),(517,12819243169),(519,1080994217999425581),(520,130856783429758),(521,1126035162746306686),(522,1126035161672564862),(523,1080978823225868432),(524,1126035162746568830),(525,1004422578033639551),(526,139104060407836),(527,905332389906620425),(529,121510330736668),(530,9224480054867012214910),(532,136903627096160),(533,37783396443445195128086557),(534,7646725942633327431491224695242758),(535,103365905424412),(536,1080995317913337959),(537,1085470875631951900),(538,132505178546272),(539,114912455172192),(540,102266661478445),(541,132505178087520),(548,4464598511229095051300),(550,14647120165776485146642),(552,116556353445961),(553,2495003807733439070947687925432388),(555,487303126885849986572636982142785829486598),(557,119989614136321549866778630),(558,13135149190774270533667),(560,972895729764196505),(561,7221379650771432515787929434750996),(568,16107118689),(574,16912425057),(579,1112506214002770006),(581,3383611),(582,9187446933140375142502),(607,119311441764448),(611,119311441666144),(613,119311441272928),(615,20771236175412418429783007280524140550),(617,119311307448416),(618,250090185208498719257721511942),(619,119311307055200),(623,136903761928288),(624,119310501748832),(625,136903761535072),(633,16980041909),(637,16711876710),(644,240186664894157129163659837469),(651,121510733455456),(652,139103053766752),(653,121510732496924),(654,118210989703207),(656,824256598612508774),(659,139103053652064),(660,1085488469965480032),(665,136905170927718),(666,13872496543862459277337),(675,12913153249393756520478),(676,12913288357382577635358),(677,500956458844291995273170048441107347800110),(681,122609976205408),(685,1004422578033639521),(686,16710533164),(693,122610379333728),(694,122610379268192),(695,122610378874976),(696,122610110439520),(697,122609573568608),(703,999920078052130912),(704,136903493492838),(705,999917878492004448),(706,990910679237263456),(733,1080989266169634919),(734,16980074605),(744,2393604140324573219754021453733961),(754,13872496543863264682057),(755,1080995318114664551),(757,89464975092333711976595481),(761,102266795630643),(762,15495773987504701005869),(766,11879653534),(786,1080995317913362535),(798,1135039063399366701),(801,139100771770537),(807,13503584177088541573166),(808,1396185707433091094),(812,11678261401),(813,13872496525718638207017),(816,229),(836,1135007169776459830),(843,12581228962302216781874),(857,4464575992130506924070),(892,3501389877225516240667385718849260093448437764),(900,14499438098204019703812),(901,132503769112729),(909,9335178530960543547488),(935,14647012050793696116740),(936,5030602147047775173510061252853820),(938,13208413752811003355206),(941,299612018463058492315960377350),(942,98966248267805),(944,3481897),(946,3514653),(947,6124859520507720564803),(948,3547417),(951,3252489),(953,9924807708507631837218),(955,1765436344710070278),(956,9076653868811560468503),(958,309521885859327508242703425577),(961,130567973429475023482552332),(968,3514649),(969,16577650814),(970,108203214796077944535818278),(974,132507057823788),(975,999909628463685728),(978,3481959),(980,3252519),(981,1032479775680835256241600561188),(982,1328620170230988866),(986,3547433),(987,3219755),(992,3547437),(993,14610325736477352624161),(995,3350833),(997,132503903371360),(1001,113944653095951862753304596),(1002,1121506820348362806),(1004,936841641494454412),(1009,3416379),(1013,2875719),(1014,299614134230830281306044538916),(1015,36573843421020160629440532),(1018,136899466346592),(1021,3481969),(1022,3514697),(1023,1769972933713297474),(1024,1783483732595408962),(1030,1867876),(1032,2454463747326589378295915178532884),(1037,16107151481),(1040,1753174),(1048,3514721),(1049,1387141124380196893),(1052,3449189),(1053,7416352313939464470624),(1056,1490998),(1058,4888625281636745818016157822353497),(1059,104465417224288),(1061,1396149973036736550),(1062,1396149973036736534),(1066,36574175462415135796535341),(1069,990909029164671124),(1070,34155881029262267975639085),(1071,36573732681995178113146921),(1072,1139527816331092064),(1073,1112493574183149722),(1075,14647012061241271173124),(1076,132503030735001),(1080,963880281621602393),(1085,2287666511357753344020),(1087,3416445),(1088,2292179710789637620596498720129049),(1091,107598567364772951415431209),(1092,3383679),(1093,117655865073689),(1095,32644797613785567904186404),(1096,15237582615918338859061),(1102,562187348295793579882683085095202246246438),(1103,7261835529744121383076156460572708),(1105,14765719765),(1108,124826092412243085021896759),(1110,4464575988282216300617),(1115,139104396091436),(1117,1736788),(1119,136903492878432),(1128,52178487109482210287288256334559297576),(1130,6287906010875685696251216376569860),(1132,990906280720932960),(1139,103366375374992),(1141,8892321554207240667232),(1144,1139527817203515488),(1146,13208364209366676987945),(1150,8154005873314977456148),(1155,125357748953229),(1157,72845935074565467380719792),(1171,117659958976631),(1173,16711360608),(1176,1396185707433091110),(1183,6973679969924859863092),(1186,16040419373),(1187,59155534405518206276539250571538595876),(1188,89464237222574612355031048),(1194,1085498367919333472),(1200,1474612),(1210,15237830327094399754299),(1211,108203030288100962167349295),(1216,12544222867120810532893),(1223,15237848374478862467139),(1224,905319193217540233),(1229,16711753824),(1236,13909408048607881035836),(1238,10805780508),(1242,9298154428528259072029),(1243,257507548283359593711190442004),(1246,89464975092337560468619289),(1247,1139527817203507296),(1251,2031736),(1253,15369666760),(1256,11437841596249796960306),(1270,51509674140276182596399989975869947908),(1273,999917878022119520),(1277,65289890285405972821385361),(1279,7859263339387531042968),(1291,1139548160517644384),(1292,34154847867463557793947673),(1295,7822239172075402272789),(1301,9187442419645075996824),(1310,846844682090604492249562013718),(1311,32644797613767974040477737),(1312,51509978324425546537373823031492870148),(1313,2292162375397847256624197068423197),(1314,14905446618409539559458),(1315,999920077515260000),(1317,3416373),(1319,13909313461468149473316),(1320,990906277969002585),(1321,3449141),(1322,108203214755541699262930991),(1323,139105000063157),(1325,262470491963644302907209203716),(1326,105015642693728),(1328,3416405),(1333,3481957),(1335,37178453918299658996064292),(1336,103367511405016791560798230),(1337,1638472),(1338,3383607),(1339,3383655),(1340,103365905424529),(1341,299617156656046260526568996889),(1342,381130873798179934303072853734262124519444),(1343,3088695),(1344,534980379236746088980470570511324378578950),(1346,1387177408666705940),(1347,3514709),(1350,2474709017822220544144454808125460),(1351,11363649245956488470569),(1352,7971868421699069449160649796501540),(1354,12544348967910376710169),(1357,8892321552557503463520),(1360,262470491963644309505084358662),(1365,742796666782169733297973993489),(1366,7896107249999589056584),(1371,3547445),(1373,14462819345579271913478),(1375,139104999669869),(1376,14610105065593773359110),(1381,89464679944432381115793433),(1383,16711876823),(1384,16711868569),(1387,16711876791),(1388,16980074677),(1389,9076770979996407218326),(1390,163424709428498568361369796612),(1394,84628054247696038992486420),(1398,16711868629),(1399,1112506218566819993),(1400,2292174755704602402217194485432326),(1401,132507124760745),(1407,132506520862933),(1410,1523770),(1411,16980090908),(1412,16711753881),(1413,1085478021920243808),(1414,1376296),(1415,309516143387856812470385877033),(1416,7969952806079697199254),(1421,299617156656100321315491389460),(1422,1966192),(1425,3416421),(1430,12819325054),(1432,8117540287062321045652),(1437,16711868512),(1440,36573732681992429199761428),(1441,8892330561403274535008),(1444,7221379652282700511306904238661652),(1445,954846687443263509),(1446,100617059377302),(1447,11585127268431583174698),(1448,2109620692288900978903601092263956),(1449,11678261344),(1450,11812544521),(1452,13134626772667739963428),(1453,1387138925356941332),(1454,2150123604822501335320604474130436),(1455,1607814207385141268),(1456,1245208),(1459,50779459603700455433273368),(1460,103366375317600),(1461,3088681),(1464,104464947347614),(1465,113643491687321268010688537),(1468,619038936384360993337820282976),(1469,465525886210949822841062617833819879817220),(1471,136902687375456),(1475,8117540282664878342240),(1477,30528623955077411402825733),(1478,36573806527533112722120745),(1479,135252481073302),(1480,846786653429897554816791928851),(1484,999917878290677856),(1492,13134644787066249257001),(1495,135255902961703),(1498,860284297596444808),(1499,11363464595622852927529),(1500,107598382910851810972770345),(1507,13134568225872584024105),(1509,1032474637598514425730978979908),(1511,1387177408666705956),(1515,110512731136153),(1516,132504641413273),(1517,1135044009791553590),(1518,108203214796076295335501894),(1519,59157542131308132142980326755477463046),(1520,37783396443444093468778521),(1523,139104999932085),(1525,1139531116543770772),(1527,36264736058833528279646934576625990238353223630852),(1528,1261056275853246471),(1529,1532085),(1532,11363757328498919055396),(1533,1126003273486491802),(1534,3383639),(1535,257522056795314166893839196185),(1536,36573843362459620236214308),(1537,139104126631980),(1538,89464311135655545251635236),(1539,1396180759362289671),(1540,11437445230550093021225),(1542,1387141124380270633),(1544,89464680084042320296747013),(1546,119859250946199),(1548,11437512782895236112425),(1549,7221379649562506696173298448048133),(1553,16980598910),(1556,126033911292098154030465044),(1557,104465417052256),(1559,13208332683068834390054),(1560,11437445226701668032534),(1562,250090185208498722006635028500),(1563,12544222869320035377172),(1566,13134568228071808999460),(1567,102762421346442267177754644),(1568,102762421346442267177951261),(1570,136905708085401),(1572,13134568225872584286281),(1574,13134590746069945851940),(1575,139102248345788),(1579,94905178115550792137392154),(1583,108203546837467422882717769),(1584,1139548160853188813),(1586,11437373172956055093273),(1587,8892321554206771380320),(1591,11363649243207575085076),(1592,8892321552557503938656),(1593,11363757329598632009764),(1594,299608088568588428247082311721),(1597,28412966877252667945926681),(1598,309517654655852345188011106340),(1600,309517654655852345188011122724),(1601,8117540280463371935840),(1606,1112510068736827588),(1609,32644797613767974040444964),(1611,89464680070535919931039752),(1612,148568824826174063128862687240),(1613,1860053724232704050),(1614,119307280253024),(1615,36574359938870220851544100),(1618,107598235323386772274356229),(1620,76473819347059323438211168),(1621,8892330561406026121312),(1625,1085498363892342880),(1626,12544182333624451440660),(1629,9076798001594171441248),(1631,11363649242107526488089),(1634,13134568226422339739683),(1636,16980090924),(1637,1080963974516645942),(1640,1139548152262402149),(1641,11363577188362718978073),(1642,56829486763040181729826283276793995346),(1643,76471531468848547030802482),(1645,84628054184644544429195281),(1650,11437512782895235981337),(1651,89464348029139843910148101),(1652,89464347821974261319671843),(1654,12685107244),(1656,1396215947962236935),(1657,1531274456747122755),(1658,16174686252),(1659,170428463505415),(1661,427444169070258131900660545142605834715170),(1663,299612925305010656780795355165),(1665,139103052759068),(1666,13134568228071808999492),(1669,13134563722822712401961),(1673,703177749821822150881258446868),(1674,12544200349122673451028),(1675,279804977834523939713377796104),(1678,107599010100150317097525289),(1685,4169428086949006385193),(1687,1387141124380139545),(1689,68916889258320926755881160),(1693,9224425999028509573298),(1695,2190750330402161762012256058769428),(1705,2190757759251544686370865824809028),(1706,26297272802366881110859801),(1707,250093207596888775321025060889),(1710,108202661339699891323461673),(1712,103365435719825),(1716,139102919499964),(1732,13208440776058035019846),(1734,3726625148993387438105),(1761,302086991478316143573624832025),(1767,36573991008492346287743012),(1768,107599010095646715792498733),(1772,1139548157295591468),(1777,968391031162069145),(1779,36573843380488864300179485),(1784,16845856892),(1787,13134590746619634556964),(1790,16980345019),(1792,2039934),(1803,16711131233),(1807,13134590743870720876589),(1808,30528771542542449228791813),(1809,12483289211),(1811,135252481073318),(1812,102762421305909871135760404),(1815,13134568225872584187940),(1816,16712130686),(1817,107598235323386771469148165),(1818,65289890285401574774874257),(1819,1126003273486491818),(1820,16711852185),(1827,16711876734),(1830,31133566412661804620914708),(1832,13208400238713586335751),(1834,113944653095951862283403284),(1835,20771662155537440301522509057554456636),(1836,20771662145633012960815346511126167597),(1845,12544200349672429264915),(1846,102762089264516544363667481),(1847,99516071190556),(1848,139104999809212),(1851,11437373172956055117849),(1853,1026930674324283495),(1857,136901748514982),(1858,136903762026592),(1859,495231025565569714135125794841),(1860,34155954888289009623515181),(1861,32644797613770723155132457),(1862,11437512780695071825939),(1863,8117414157133011845148),(1866,89464348029142592689324040),(1873,117108257234972),(1885,16980476091),(1888,1967574486820059665611604044750868),(1891,1603406818917769252),(1892,9298136362446528184406),(1896,107598567396306946577735716),(1897,564565343267803087557919940633),(1898,135252481073175),(1900,13134568225872583958569),(1907,1603340847951945795),(1908,9224480051020600803506),(1911,31133566376635756515336233),(1914,16845856894),(1915,89464348029142593159110664),(1917,623990696393527666154492207129),(1919,1139531664621174828),(1921,13135149190224514818089),(1922,12544240881519320178708),(1925,139103053717600),(1930,117110136283164),(1931,18740564061042715864014870),(1935,1121514519010918552),(1936,1026930674324283433),(1943,93998668456995530079920201),(1945,703177749821777115434740514833),(1946,1139548158973935712),(1947,7969930299079092404295),(1950,968378385771700377),(1958,10920981453922304860198),(1960,12544200351321898524692),(1963,299614134341569300789794873380),(1965,12214247475),(1976,130870020457456594485321764),(1977,69956870540146216128191507422349918228),(1978,107901315382563765589041225),(1979,7261835532766731215143489757323300),(1980,13872496543862660800537),(1984,31133566426172603503026196),(1986,117659824758903),(1988,11364032118995359801380),(1997,11363577187812694728733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac1d6c3eb0759 0xa062c0c5087b 0x8421fc9c70e6e 0xd2420a44678052) (w 0xfc4208446987ba 0x15b40b7827088d7 0x5be1f584190826 0xc3a138c43515e5)) (q (w 0xdaa237c34d0696 0xb0a240c2930632 0x8b43ec44858cc2 0x2cb423782470876) (w 0x133a0adc15b0052 0x2d4c13c422d8702 0x2f5c0c389ca84f3 0x24ec012898a891f))) (q (q (w 0x9640d787ca8923 0x6bc0d1427984f2 0x125e28b88ba8347 0x17dc014848504f1) (w 0xa400142798812 0x8421f83ac890b 0x1b5221fc2790052 0xfac209449f90e2)) (q (w 0xa424783948947 0xe540c389b4872b 0x1024014827f0902 0xa4411e4187854e) (w 0x101c1df8368847b 0xc39b84110ade 0x11ac5a942a78052 0xacc4b043958ade)))) (q (q (q (w 0xa74596810888d7 0x73e1ee81ce8213 0xfac49780850831 0x1e4c65d429d82de) (w 0x112c5c8448f810a 0x21443d4874f03a2 0x91432781bb17fa 0xe24224819b10d6)) (q (w 0x129435982d70742 0x161c355848f1426 0x278449d816f0296 0xa433488d31392) (w 0x22b20cdc1370c06 0x12941d0837f02b2 0x4244b141598d5a 0x1b9c58281590377))) (q (q (w 0x1c440dc868d0dd2 0x21fc3d585991dce 0x21ac4368bfd1646 0x7462c385ed0c06) (w 0x65413f815b06d1 0xb5c24f8929030e 0xb0c2808e7b03a2 0x11dc18180290812)) (q (w 0x248a0adc1370d5a 0x10fc1a489210626 0xfac4948413094a 0x66c181815b02de) (w 0xb0c2f685f90bee 0xb1409b80290812 0x7460dc8c8082b7 0x266424f86e91351))))) (q (q (q (q (w 0x7444b38109030e 0x1aac73d848f125e 0xc0c0ad829d0296 0x4dc30185010336) (w 0x17dc2fc85ed058a 0x56e01484090586 0x2c1429f8b2d0821 0x1a3437488ad030f)) (q (w 0xb5c436887f0e22 0x5bc0a5848f1416 0x289c49989d90606 0xb0c2fc85f702b6) (w 0xa420486030a02 0x2c120adc2c5026e 0xc0417d896101e2 0x5641d5816e81e3))) (q (q (w 0x1a3437286e70b32 0x3c438886e10d16 0x21b45fe8b2310fe 0x1ab425286d510d6) (w 0x123c1b688210bbe 0x20341bc8a73161a 0x180c280815b06b6 0x10fa078c2c5026e)) (q (w 0x1b9c4b0859902b2 0x6d4345868d0dca 0x180c28087ab0e22 0x2c8c4358bfd06da) (w 0x129436a886d10fe 0xde424788210d5a 0x35744204159826e 0xc044b081a3087e)))) (q (q (q (w 0x1b544358a7702b2 0x123c41086ad094a 0xb14406837914e6 0x56609b80f11e42) (w 0x1ba425281bb1609 0x180c1b8877d002e 0x2c14084896882b7 0x1c4434786e918ea)) (q (w 0x129416b886d10fe 0x3c84301815b13b2 0x2cb4064896882b7 0x2764252843f0692) (w 0x56c1f584131e42 0x4dc07882c50606 0xb0c2fb85f90a02 0x5be014840902b2))) (q (q (w 0x1b54252843f12c5 0x5bc1b8809910da 0x3c8428086ad02b6 0xb14181813701e2) (w 0xa420481590586 0x320421f896682b7 0x1064042833f1416 0x17e4301850107d6)) (q (w 0xa420482c30bee 0x1ba40848b0482df 0x282c640877d12ce 0x5bc0a5848f067e) (w 0x564161830302b6 0xa420486030a02 0x4dc0788f21058a 0x2143c9841881e3)))))) (q (q (q (q (q (w 0xa4078800282b3 0x22ec1c08d5281e3 0x22ea0adc6850d0e 0x5be30185011796) (w 0x21b40b783811175 0x180c280815b0daa 0x4dc0788451026e 0x39ec21e40f194e6)) (q (w 0x3c6406813701e2 0x9e409b80ef12c1 0x125c57f88ba82b7 0x3c4334811302b6) (w 0x1ba45968b0482b7 0x21b443f8711054e 0x56c301850105ae 0x20841d6816f826e))) (q (q (w 0xde4162848f0606 0x29cc0ad879d1176 0x3c4334811301e2 0x22b417c81868227) (w 0x56c3ce844302de 0xa400181370226 0x3aa078c0f114e6 0x132c208816b0692)) (q (w 0x2143c984890926 0x3c41d640eb86f2 0x56c1bd80eb1042 0x234237841081d7) (w 0xddc1e483cd0ad6 0x3ac21a83790d02 0x2d4c1a58394811b 0x104420383be81e3)))) (q (q (q (w 0x134c07788ba8227 0xa4001890b12c2 0x19dc0758435026e 0xb220adc08d04f2) (w 0x29c418185ad003e 0x25a453a8bfd0f3a 0x86454a85c7101e 0x256c46f80d9015e)) (q (w 0x180c28080ef12ce 0x24736401f8d56 0x262c4b788fb0886 0x140400f88d31426) (w 0x6942c184951176 0xeac21a80f108d2 0x13e409b802904f2 0x13d419a851b0a2e))) (q (q (w 0x2341f880eb02b6 0xf6200fc1370e6e 0xa046ca531072 0x42a075c029003e) (w 0x536199814d0716 0x160a0adc2cf027d 0x1c84777416b810a 0x5be49d898b0922)) (q (w 0x19fc27a841b07d9 0x1a0a0c3c0eb0b06 0x241c747419b81d6 0xc8c1628b308347) (w 0x176458e41a59e2a 0x1bdc18b871a8377 0x45476a89a28433 0x45600a88fb1a5e))))) (q (q (q (q (w 0xda2122c1dd0da9 0xeac20942798692 0xda42018276853b 0x281213bc29d0826) (w 0xa0c1b442a79c72 0x14d45b589488507 0x21420a42cf806e 0x3ae075863c85af)) (q (w 0x25ca191c4070bf9 0xeaa19fc98b05f2 0x10441cf86450eaa 0x104a1adc085091e) (w 0x160a1b6c34907ba 0x132c0b54379832a 0x84e10982d282d7 0x847858e850019))) (q (q (w 0x10642b586da801b 0x79c0a442d39c62 0x2ac36d41e7948e 0xd94158869d0d42) (w 0x103c09840ab8636 0x9f613e846e86ff 0x2d4a1cac1971ac1 0xeb61b1836504d6)) (q (w 0x239a1e4c18d061d 0xd040c1818d065e 0xd241ee80908307 0x1b5453f82c88123) (w 0xb2635784a901b2 0xf36211805b1d1d 0x1044209879302d1 0x134c0d141699dea)))) (q (q (q (w 0x3c540d282c5056e 0x191401283aa8347 0xd9c2b9867e834b 0x291c00f867e87b3) (w 0x1044203813e8833 0xdac1a683be8837 0x108e18c89ad06ca 0x154c07383350091)) (q (w 0x136c0f040498996 0x61e0c3858483c3 0x305221fc3bf14f1 0x3a3c0878143020a) (w 0x29741d64105935a 0x93c234410f8682 0x1076681841c8287 0x2c2004c0091a29))) (q (q (w 0xdb2058c519032a 0x22225c6730c8a 0xe4c1b14009816a 0x11463798aa08727) (w 0xd9423bc34d065d 0xc744d6848986d6 0x60e18e8182891f 0xcd2248c46f0825)) (q (w 0x7c4754335880e 0x2e3a00fc43512aa 0x1c2c09f824701ca 0x11a404280ec8927) (w 0x2d4c0eb8b4d040a 0x75e1a480150312 0x1092102c5171215 0xc3a1a9cef506a6))))))) (q (q (q (q (q (q (w 0x73a12cc25906aa 0x2dfc51841cf9dea 0x20342dd812f0bba 0x196c5278c0086ab) (w 0x6d42f083810962 0x125e04f8e8e884b 0x17842248cc501a9 0x138463340d58d5a)) (q (w 0x15fc0c58414894b 0x62e611808502b2 0x152a19ac0710669 0x213c01c806300fe) (w 0x29c7a840638eda 0x18c54887090a0a 0x342c2d08cc50016 0x298459187fb03e6))) (q (q (w 0x21dc43688730f6a 0x126c36a8077002e 0x18440d885e10d5a 0xe042298e5880c7) (w 0x84c17640778c32 0xf7477a81cf06a2 0x7ce1548584839f 0x2042109c2990005)) (q (w 0xa660ee85df0962 0x2f7a176c6091a09 0x17944368a611646 0xedc346807686a3) (w 0x105203bc5130606 0x1e4c77a815904b2 0x6e45214259810a 0x114e25885d0876f)))) (q (q (q (w 0x2d0a258c92b138d 0x3cc41d41938326 0x12f619289c68973 0xd6a258c4b116c1) (w 0xd6e35783db13a2 0x274a161c3070585 0x2a3a183c49d094e 0x35543eb892d1496)) (q (w 0x33d41b544c19cee 0x133674389228993 0x7a23bc47706d5 0xf141cd44cf8756) (w 0x5fc2c281f507f6 0xb1414984d71d46 0xade48382b683eb 0x3a3c15b84d31661))) (q (q (w 0xafa15bc3191e2a 0xafe0da85dd0c1a 0x15fa1cdce01138d 0x11e04283db008e) (w 0x11a203ec07d0519 0xcbc20380e503b6 0x12fc02341db84f2 0x3641ed8a10808f)) (q (w 0x6bc04843db819e 0xfac237827687f7 0x78400880f284ef 0x65426b8b1100d2) (w 0x73c0a1812c8023 0x91c1e88ef5053e 0xda41b283dd0926 0x2c72034c1950692))))) (q (q (q (q (w 0xa4c23b412d99ea 0x33d440d4143863a 0xc74149814306ce 0x10dc46c41438736) (w 0x3bc14c8a73039f 0x11de28980bb0602 0x23bc474834311ed 0x2ec215829908ee)) (q (w 0xc0440685e10a26 0x64c042818688ef 0x280424a81938876 0x3bbc23b8c0111da) (w 0x25840da83010512 0x11bc19781970e86 0x20342f0832d069a 0x104404288ee88ef))) (q (q (w 0x237c47b83f10856 0x10ae0ca8b5311da 0x10ac249c12d06d1 0x20342f084770e86) (w 0x24a2215c39b0286 0x1d0c14c8b1d0a52 0x144c05d830101de 0x10ac496892111ba)) (q (w 0x3be1cd8143101a 0x3bdc104800b05d9 0x19456e828d0f76 0x306408f8153033a) (w 0xb7c67b884b109a 0x122c3b08a6b05c2 0x1f3c374821514ea 0xa240fe8b050f92)))) (q (q (q (w 0x11bc03a89610602 0x1784357832d165a 0x7bc198807c8017 0xaec00c884b03d6) (w 0x1d0c005836880fb 0x1f40e58b0a8017 0xf7c1ad8b05093e 0x6545a988f7046e)) (q (w 0xa240da86af0016 0x1d843e48a7714ea 0x2a3c525886d0f9e 0x17843a189610602) (w 0x20340a1839b01de 0x2e1cd8743025a 0x6541a6819308dd 0x2e0058b0c81df))) (q (q (w 0x47e0d781950911 0x104a005c00b16c2 0x50e1f583e1080a 0x2a82005c00b0005) (w 0x2134685815309de 0xb841f780191832 0x29d42458a6b1936 0x1f3c3838b050776)) (q (w 0x31cc1b882ff0f92 0x6c430c82bb0512 0x22ec15a896282a7 0xefc07784d709c2) (w 0x1864140874312da 0x11bc03a8153069a 0x1abc2f0832d165a 0x13bc0924193901a)))))) (q (q (q (q (q (w 0xb8418a83f501be 0x2c8c3d58c19058e 0x21b453a848b17fa 0x61c24a86d510d6) (w 0x106429f808511de 0x23dc0d2843b077e 0x1d0c14882f90dd2 0x64c472889311c6)) (q (w 0x2cb41a6846f00ea 0x178430c86af065a 0x496149880d0362 0x217c1dd84591175) (w 0x1864144837105fe 0x3ac33f41938bc2 0xcd421a83bf094a 0x258c3a1896d034a))) (q (q (w 0x18640c988bb056a 0x38c4b041eb901a 0xdf42d0883f156e 0xa040f584d702fe) (w 0x6c41cd85e10c32 0x44a0bfc293101a 0xd9c3a188f7034a 0xa4c0c988df0632)) (q (w 0x217c42288f68227 0x64e40682ff0e86 0xb140c982b711bd 0xa4c092817f0226) (w 0x44e406800b0736 0x30241f6801f1639 0x29cc3eb84e10f3e 0xad404c874318fa)))) (q (q (q (w 0x6c430c88bb0a26 0x1784196846f0606 0xd341df80ee8133 0x3bc008896c81df) (w 0xaec04c84d70e86 0x2cb4237807502a6 0xe6c35785e1065a 0x5c21e4011901a)) (q (w 0x3ac2c284950133 0x6941df843b0cfe 0x65c008874311ee 0xe6c30c834d08de) (w 0x2e089880d0016 0x106a008c13f1639 0xe6c3a18b1d034a 0x2e586800b16c2))) (q (q (w 0xb7c15c82070215 0x23453787e50f7a 0xa075c6110362 0xd24420400b8016) (w 0x3ba085c31d075a 0x3004089c987092a 0xbcc1458743036a 0x2cb41a4897312b6)) (q (w 0xcbc1b441258bc2 0x14820a9c195080e 0x8441358cf50862 0x11a413c86a107c2) (w 0x6540a984111082 0x203408f810b024a 0xc741b3410b8736 0x42c5b0411f8526))))) (q (q (q (q (w 0x6540ed410b8016 0x248c46e83dd0692 0x4940858002824b 0x1d0c089410b8016) (w 0x44e1a4895b1eae 0x138445d807712f1 0x332a092c49509ae 0x44c140812501de)) (q (w 0x2c5968349067e 0x6c41cd85e10c32 0x256a077c80d0216 0x1d0c1cd41138502) (w 0x280424d82ca82a7 0x101c04281f5027e 0x3d5c28084950afe 0x65430c82ff1902))) (q (q (w 0x5fe40681b10bc2 0xeac4b1888f12cd 0x9cc0df83350092 0x56c09f82830836) (w 0xd941b4831912da 0xe6c0a9817f0226 0x6c40ca86190016 0x126077880d0216)) (q (w 0x106c203867906f1 0x261c0928c2b027e 0xb5407280108227 0x44c1ee80690536) (w 0x178407780490e86 0x42c005839b101a 0x214438400b961a 0x12542c2857f086a)))) (q (q (q (w 0xc0058b608023 0x12a406c8a3c8017 0x12629f80851332 0x1a624a89f301c1) (w 0x3845078435030d 0x2902072c4950952 0x30641468ce712ea 0x12414886e919ca)) (q (w 0x29d45fe87b519ee 0x39436a886b10ee 0x1abc19685e1010a 0x69421d84188093) (w 0x339c4e08a4081df 0xa446728c19051a 0x1ed467b80ef1342 0x1b54435887714ea))) (q (q (w 0x1784357804900d2 0xd341978b2d065a 0x126237819700ea 0x2102077c19b148d) (w 0x1f2024c80d0092 0x283c5858c190396 0x3845828a750ec2 0x1f3c1b483df0952)) (q (w 0x1bc1448c010f92 0x249c2f081b50602 0x228c04d406f823e 0x117453e407d810a) (w 0x2bc0d283d919e6 0x178445d8b1d0a26 0x1da45308b231146 0x1f436a887710da)))))))) (q (q (q (q (q (q (q (w 0x17840378961035e 0x5cc08f8085124e 0x2d4c11b85710ade 0x2104203832f06d2) (w 0x100c012898680df 0x124a03ec64507e2 0x1bc208807d16a6 0x222a024c80d0092)) (q (w 0x7f44b0406f810a 0x1bc36a8877156e 0x3e142f0836719da 0xcbc08f83fb010a) (w 0x83a037c349080e 0x283c1f88b0b1e06 0x21b41c1849f0952 0xabc3e78a4b14d6))) (q (q (w 0x3d40da8301015a 0xfec0428f850bc2 0xd24203832f023e 0x124037857316a6) (w 0x20341cd800b02a6 0x54c02483fb12c2 0x2c72037c39b0016 0x3c458e410b886a)) (q (w 0x384066810b0b06 0x2c141458c01092a 0x17840da830117c2 0x25841f083e91dea) (w 0xd241fd880d023e 0x1bc096804908d2 0x126005839b02a6 0x3ba037c4c713e5)))) (q (q (q (w 0x12458640cd8876 0x261c6328a0e8093 0x373c4358a75087a 0x186407280170daa) (w 0xcb43a181b10bc2 0x249c2378197069a 0x283a072c349010a 0xefc4d08987047a)) (q (w 0x1d0c2f0808501ca 0xd341a48b2d065a 0xeac1df841881cb 0x1a400b8b1d0876) (w 0xd34237819701ca 0x3472072c7430c32 0x2ff4591847f0d22 0x36436a886b10da))) (q (q (w 0x17844c38a0f0952 0x222c00b40ef924e 0x18640d2841307d6 0x3bd4042880d01ca) (w 0x5c1f5829c8227 0x3bd4089897f0952 0x21407780e50c32 0x44e40687430a7e)) (q (w 0x3a34276844d1581 0x98c53a817d1812 0x72c649877d106a 0xbe437485871752) (w 0x266445e801f0522 0x125425484b501c2 0x69404c81b10c32 0x12a404c401f8c32))))) (q (q (q (q (w 0x3bc089801f12fe 0x186429f8085124e 0x38200fc80d0e86 0xeac00b84951956) (w 0x104403e8b531036 0x3943a18619003e 0xa6c66a401f901a 0x2fe468e896d0d22)) (q (w 0x21b45fe8ab71646 0x373c36a886b10ee 0x186450784a90d5a 0x4203ec1b10bc2) (w 0x5c17f81d10a02 0xd4c14e896116a6 0x178430c8ef502be 0xb0a077c3dd101a))) (q (q (w 0xdb433f89ff07c2 0x14040088b5307e2 0xbe437484cf0efa 0x38404d8999086a) (w 0x101c1df84950952 0x14fc042807d01de 0x39400f874307ba 0x2c07a8049101a)) (q (w 0x21403e80990736 0x3943a186190a7e 0x12400f83dd101a 0x160a008c39b0016) (w 0x5c24a80e10216 0x206c1f883ab16a6 0x1d0c07280110822 0x12430c800b0736)))) (q (q (q (w 0x171c21e400b901a 0xc0058b0c8023 0x3b4434880d48017 0x9943088c11059e) (w 0x1ed44358bfd0362 0x1b544368b2310ee 0x7e35685e10952 0x126477892b1421)) (q (w 0x46c09a85010359 0x2a141708711013e 0x1ba452587e310fe 0x2ebc425407d85ea) (w 0x262449588e08133 0x33ea04cc09901ab 0x2f740f887b70fca 0x37c23d84790eee))) (q (q (w 0x212c4268977039a 0x35417a86e903ba 0x210c67880990b0e 0x65c024807d0fae) (w 0xfb458285f300ea 0xcb4596846f07ee 0xacc4b081dd010a 0x6545b840e58c1a)) (q (w 0x126447440ef91de 0x23e445f899b11da 0x3bc5b881950217 0x396042840701ca) (w 0xf62fe803d03c5 0x27b447684431715 0xf447c88e5117e 0x21340df80df0802)))))) (q (q (q (q (q (w 0x17cc203880d1096 0x35403a82b312c2 0x65c024807d0fae 0xfdc1f68b050be6) (w 0xcb4596846f0696 0x18341598961010a 0x23b201ec80d163a 0x238445f82890046)) (q (w 0x3bc5b8819511f2 0x2c74072803d023e 0x101c2fe8085101a 0x262011c2b312c2) (w 0x17cc0cb807d0fae 0x2cb423783ed160a 0x18341598961065a 0x2c7401185c507d6))) (q (q (w 0x14ca01ec80d026e 0x2d4c47c81d90806 0x171401e8b71032a 0x2c74203880d0046) (w 0x38d40854023826e 0x277a01ec197092a 0x280c4e288cf045a 0x12e471a84d709c6)) (q (w 0xd240eb8b708093 0x38d401e88ee8133 0x38d201ec197092a 0x120206ac197193a) (w 0x21742ed896100ee 0x266c47688e900ef 0x35447c824b117e 0x2c1401185fd101a)))) (q (q (q (w 0x264237803d165a 0x8e0058085080e 0x6542b88e4711f1 0x101c005802316e2) (w 0x27e425989d48047 0x26650888bf1336 0x271c45f899b060d 0x35601180850132)) (q (w 0x25841c0802d0639 0x67c4fc839513aa 0x28444bf88bf1336 0x1f5c632897c805b) (w 0xc742f9807d06c2 0xb34306839512c2 0xcb419288bf033e 0x2c14374846f032e))) (q (q (w 0xb44e3807d965a 0x214005880d01aa 0x275206fc46f0046 0x22fc4cd89f900ee) (w 0x17f40428a11064a 0x5544204077880e 0xcb445f88bb05f2 0x271c072cb2d160a)) (q (w 0x8c00580d500ee 0x2cb458280df101a 0x2dc42b886de8047 0x116c2ce4077880e) (w 0xed41d886911582 0xc5423f84830066 0x1aec06c84a701ba 0x3561f882708067))))) (q (q (q (q (w 0x2c0118077138d 0x8c0eb82788047 0x8e00584070bfa 0x24ac476885d11d1) (w 0xc9418e848112c2 0x30d447040779336 0x2d2c47788ed11d2 0x171472c40498092)) (q (w 0x24ac088851311d2 0x1244b088bb033e 0x22fc192803d00ee 0xd342fe84291336) (w 0x1ba42378395032e 0xf65968b05059a 0x25844fc807313a9 0x22fc18e848101ca))) (q (q (w 0xd342fe84291336 0x12601e846f072a 0x10a403e80990059 0x402016c03d08de) (w 0x27e44ea81110b92 0xf4024802d01ca 0x1ba4214899b117e 0x9b2016cb2d160a)) (q (w 0x3bc47688e90a26 0x27542898e56807b 0xd8445d404993f2 0x1c4149803d0092) (w 0x10c424a82cd06d2 0x1b6c58286250b8a 0x3bd41f081111256 0xb420884150dc2)))) (q (q (q (w 0x266c45f8e310042 0xb621483250c1a 0x10441b483e10c49 0xd240eb84690222) (w 0x8c4e38021005a 0xf4a011c80d0016 0xb61b283630312 0x17f43a18cb31639)) (q (w 0x8c1f6846f069a 0x12543f6403d8016 0x12e471a81b913aa 0x1ce0cb88ef12ce) (w 0x1de4b081b90891 0x1f624a8c8301c1 0x33404cc81b0045 0x65c005834d0bfa))) (q (q (w 0x8a01ec03d08de 0x186403b40cd8e86 0x1ac06a825910e2 0x2fcc0a888471856) (w 0x120a035c27f087a 0x8041d08c2f0582 0x2ff447788e111d2 0x1de47186e914ee)) (q (w 0x1ba4220846d0091 0x21ac4bf899902fa 0x21b4591859906fa 0x11b434f84128093) (w 0x12454a88bb191a 0x2c8c2cc837d00ee 0x127c435886d14c2 0x14fc40685870d56))))))) (q (q (q (q (q (q (w 0x19fc30188710822 0x104404285710ae6 0xfc406a829301e2 0x211c615836905de) (w 0x10f4008806b0f96 0x20340668b1d04fe 0x8e01e80230016 0x75c13c827f0131)) (q (w 0x2e001800b0046 0xb5a011c0111639 0x1764011403d8f26 0x1263fa89c68047) (w 0x140409d814f0301 0x10dc04b85850096 0x12544ea8c191322 0x1fbc43d8a750eca))) (q (q (w 0x2ec3e487d11802 0x259c0fe81b505e6 0x3d403a892f117a 0x1ae5828291070a) (w 0xa8203bc1bb1019 0xbc44ad40978766 0xa5204cc16d12e6 0xa52066cebb1ce2)) (q (w 0x92458e40d58bee 0xcc4e940dd815a 0x3b4c7638c650126 0x149c38a83e50c06) (w 0x3745bf81430542 0x93c29f803d0052 0x6e405682ef1846 0x29ac3e8879117fa)))) (q (q (q (w 0x1f2453a8cf10f9e 0x20345838b0505ca 0x25840ee830b0be6 0x352019c00b0636) (w 0xaa2049c7171ce2 0xf401489c700ee 0x3560058c230692 0x1f440688a870145)) (q (w 0x994308849d0f92 0x28444b08a0302c2 0x24e44e288cf1462 0x25b400f896681bb) (w 0xb94490895f003f 0x26c36a8877156e 0x203406e80771f0a 0x258450c89de81bf))) (q (q (w 0x2482072c9391462 0x259a00fcee7003e 0x2154077c95b047a 0x406124840481e3) (w 0x2662085c09302b1 0x2572089c2e50462 0x21dc55b811301de 0x8c1c2809b0daa)) (q (w 0x8e0148b1d0c22 0x262450184391aa9 0x8e0118a1112c2 0x262450184d5045d) (w 0x3be4678a1112c2 0x125415083ff0b09 0xd1c42a83eb0286 0x1c6404982d28227))))) (q (q (q (q (w 0x49600580291846 0x3aa096cd0303cd 0x28c44b083550be6 0xbdc49c89c5119e) (w 0x25b2075c80d160a 0x24844af88a100c6 0x125467f87511176 0x9740cb809913f6)) (q (w 0x8444068b0505ee 0x2c5b0802900ee 0x2540cb8b6102d6 0x26411e8750826b) (w 0x4d4085813f8136 0x3cd401480eb00ee 0x1d41a4832d1846 0x84458282f7024a))) (q (q (w 0xdac04a8087025a 0x2c596846f032e 0x10442b787188217 0xb66118365005a) (w 0x844092c3e30529 0x65c52b836b1ce2 0x308c016846f0216 0x25f2085c00b0052)) (q (w 0x3b4c2608143899a 0x1fd436d8b6109be 0x203471883e51676 0xd24196810b05de) (w 0xc6c014896101d6 0x42c1858b071992 0x1d41a4832d0016 0x99403140eb88de)))) (q (q (q (w 0x379c4af88a112da 0xa428088bb00d6 0x2ab2031c09916c2 0x258a035cc01084a) (w 0x22844b6893f06a2 0x73c45d806b12be 0xbbc01481b100c6 0x2641488b61070a)) (q (w 0xc6c5838b051992 0x126c42a40638616 0x2c74490892d125e 0x3324177802900c6) (w 0xce42c240638636 0x2d8403184d71e16 0x21ec012892080c7 0xa84067809f080a))) (q (q (w 0x3c2c08b811900c2 0x2e640c58645011e 0x132c0ac879f0b06 0x18c0588793010a) (w 0x33241778c2316c2 0x256a030c31b0616 0x1f43a8823d0462 0x4fc50b8f0b0c06)) (q (w 0xa403b880d0da2 0x25b460880f680c7 0x34bc490895f12b6 0x21dc53a8ab70f6a) (w 0x21403486d510d6 0x1dc1c2806100c6 0xd7c1ae807501d6 0xd241a6846f0696)))))) (q (q (q (q (q (w 0xbbc0148c23065a 0xc6c5838b051992 0x2034005810b0616 0x137c019814280c3) (w 0x37471886db082a 0x2c1c5828cc90052 0x308c030803d0616 0x1245b0880d12c2)) (q (w 0xce005810b0636 0x18e2698e8501c9 0x20342c385bb0b35 0xfac36d89c680d7) (w 0x285c301806300d6 0xb943e78a6b0066 0x25840dc804916c2 0x2c1466480291846))) (q (q (w 0x42c185831b160e 0x2c72019c80d0016 0xc2c582829119ae 0x25b449f8a3e80c7) (w 0x26413b80631242 0xc2c5838cc9026a 0x20343688c23007a 0xc6c019802900ee)) (q (w 0x6541b4825d0216 0x18e030800b16c2 0x9341e28c8d0825 0xc3c1ff8417022e) (w 0x3c2c4fd858501e6 0xf4403184d7142e 0xa45b0819506d2 0x18401e810b1992)))) (q (q (q (w 0xfaa031c00b1846 0x105416489210396 0xa4429f875119fe 0xbbc04c80df0136) (w 0xc2c5838b051992 0x1b446118061007a 0xcc0148077101a 0x18c005810b0636)) (q (w 0x44c1188a0e80d7 0x180c611803d0052 0x2c0c2810a811f 0x26e20184a28133) (w 0x23c5078b53068e 0x180c20780990462 0x18c0358a171e16 0xbbc014803300ee))) (q (q (w 0xc2c18d8b051992 0x18401e880d0216 0xb42019c00b1846 0xd544db406381da) (w 0x211c12e86d91272 0x2b403181bf04ae 0x6e4145804916c2 0x2c14664802912c2)) (q (w 0x42c185831b160e 0xf74030803d101a 0xcc234840706da 0x7ca024c00b1846) (w 0xf41778c01092a 0x12403b86d100c2 0x93418780950052 0x308c234840706da))))) (q (q (q (q (w 0x33240dc803304f2 0xc2c18d8b050516 0x2584406800b0216 0x654005810b0636) (w 0x2c8c697801e80d7 0x1b5443b886d156e 0x2d4c187807d0c06 0x37c12b80d5142e)) (q (w 0x3e140358b6100c6 0x101c02486d100ee 0xcc234836d0a7e 0xc2c5828061007a) (w 0x42c18d8cc9160e 0x2c0148c23101a 0xe54237802c803f 0x25f41db8978805b))) (q (q (w 0x12e4039849519fe 0x18440ca80151c6a 0x27c08082a08067 0x132c01581591732) (w 0xcc0588793010a 0xbbc0148b1d1846 0x2c140ca8337002a 0x30c016831b160e)) (q (w 0x11bc1a684b116c2 0x614016402b8696 0xa425880770056 0xae406800b003e) (w 0x184413d8a1f0491 0xdf427083ce8067 0x110c2298d5312c6 0xcc45d89670936)))) (q (q (q (w 0xc442f387150a02 0x104420a83eb0b0e 0xda42fe826f080e 0xbbc611802b007a) (w 0x2c740ca83370c22 0x1dc0618b07160a 0x203425883850052 0x2d8400a802d0636)) (q (w 0x105a015c01f0016 0x101c04284b91c6a 0x3c2c2c283ff0afe 0x65401584d7142e) (w 0xa46118b61002a 0xba2015c01f0016 0x2584124803387d6 0x2c146648029163a))) (q (q (w 0xc6c58380830616 0x1bc4b14049805a 0x257c45088bb06a2 0x8c042806910aa) (w 0x11bc02486d1070a 0x2c1c18d82ef065a 0xb466486110616 0x22ea011c029163a)) (q (w 0x3bc38a829711fa 0xfac2e285e70492 0x101c20884151c62 0xf41b485fd04de) (w 0x2c740f28c230046 0xc2c5828cc90052 0xb418d8b070106 0x11a419182788047))))))))) (q (q (q (q (q (q (q (q (w 0xac011880c807b 0x2c611801f007a 0x26241ed8f168047 0x1f4078404992c2) (w 0xcb4237804900ee 0x33241778029163a 0x20341858b07160a 0x11c016831b117e)) (q (w 0x3c2c611801f007a 0x2c011802b01ea 0x10542f383ea8057 0x17f413784070822) (w 0x8c50b802b06d2 0x7c00580291846 0x26c1a389608047 0x2c140118b5306be))) (q (q (w 0xb418d8cc90616 0x308c014801f163a 0x261a005c80d0016 0x91200fc9890042) (w 0x12b405d850d1caa 0x308c1428dd88047 0x1c5c1bf87188057 0x1d1c005402d9ce2)) (q (w 0x11e6118716807b 0x2fac42d8d3b08e5 0x112430180668093 0x2ed40f140618b8e) (w 0x19e3a4800a80c7 0xec2a4807f0ad1 0xb8a01dc76d104e 0xfe2034c2250266)))) (q (q (q (w 0x7fa029c0530842 0x29540d482230456 0xb7c0348133023a 0x2e4029805d05c6) (w 0x122c3e08a87187e 0x20e43468445088e 0x354c41a883f107a 0xe0428685871892)) (q (w 0x87c379869680a7 0x9f42174069888a 0x1ae4d68b0706ca 0x271a037c747146d) (w 0x2c74039c7491612 0x49203ec00b17b2 0x308c52b8be70812 0xefc139818e80ff))) (q (q (w 0x2624041c34906d2 0x21641f8ab701c6 0x2c1c6118abf0891 0x2afc745408f8372) (w 0x12b4250830d16ce 0x2c4068f5b011e 0x23e5838c230e0a 0x3dc44c5409592c2)) (q (w 0x186443b821d1276 0x171c22486d51802 0x2ee204cc1b90d56 0x20d46028a8f043a) (w 0x113c44e87af0f92 0x281450981cb0f26 0x128442082291276 0x3d6c04c8495095a))))) (q (q (q (q (w 0x2662e385870372 0x264058c74512dd 0x20c005880d012a 0x1f425e89ad01ea) (w 0x38c46224083963a 0x20a06ac989012b 0xfa039c00b00e6 0x182c6188c0502ae)) (q (w 0x1f3c7458a750ec2 0x2a3c0038eef0f92 0xc3a003c1b90512 0xd2432c8283031e) (w 0xdb46118246807f 0x1c2c01f83f106a6 0xf745848a310107 0x9840fc8007003e))) (q (q (w 0x258417e83af01ea 0x25604a893881bb 0x3a42fa8b7b1421 0x389c1688b05019e) (w 0x19cc0df81c50ace 0x11a4322853f0f2a 0x2c2451b8c2306da 0x13c06a83dd0692)) (q (w 0x99469582b9044e 0x21647288747012a 0x20e45fe8a770f82 0x171470f8835107e) (w 0x6e417e80dd0c22 0x2562c3896103ba 0x2c32041c3dd0105 0x29dc06b40d580fa)))) (q (q (q (w 0x203454780070f92 0x2584003c2fd1082 0xfc401f40d7875e 0x12842308a0e81bb) (w 0x280421684db0706 0x308c1b680dd1196 0x37e1a485c7075e 0xfc3858353048d)) (q (w 0x1d1451940e387ba 0x8c06f80e301cb 0x6c404a85c705fa 0x37c041896c81bf) (w 0x1cc07a80d501ae 0x1d24406800b00fa 0x2c4068073012a 0x10fc237407380fa))) (q (q (w 0x143c5874083869a 0x2c2412d409585ee 0xd8c0f0846e81af 0x324c256825d1176) (w 0x295c301831b0892 0xc6c04888411846 0x3a6227889c81bf 0x22ec50982910f26)) (q (w 0x12b42508745160a 0x3b642248835092a 0x72c0d885c70b0e 0x3ac30c800281d7) (w 0x262c04a897281d7 0x1c41f4855a81db 0x37420980718822 0xf741a4813d007e)))))) (q (q (q (q (q (w 0x39401780eb01da 0x35c06a81b101be 0x1f4005880d0502 0x9c08240d580e6) (w 0xdac1d3846f010e 0x72c4d68e6f06ca 0x21e18d80911312 0xb40f08aef0921)) (q (w 0x24c14a8109010e 0x308c52b831b1ce2 0x354334800b101a 0x1f40398b091272) (w 0x354584800b00de 0xb600580d50e92 0x1ac039ce011271 0x17f4177842e80fb))) (q (q (w 0x45c04f80e716a2 0x284c01384d10232 0xe0425580bd0782 0x278451b89c9084e) (w 0x1ff430881b90e8e 0x20d453b8e51107a 0x17140ee85871c3e 0x2812043c289135a)) (q (w 0x21c0378e390e8e 0x21c3a3898a810f 0x2c03e82ad002a 0x3e2203ec80d005a) (w 0x2adc0dc80150186 0xbf44068e1f107e 0x1cc4b084bd00fa 0x28dc62082a680e7)))) (q (q (q (w 0x1f43a3807313c2 0x12f470f883d150e 0x2584016800b101a 0x1f606e836c80e7) (w 0x20e44c488590895 0x387c1328d2b084e 0x380412d89df0c22 0x2584016800b1846)) (q (w 0x21e40680730b96 0x28c451b80851ba1 0x385c519408583ca 0x143c0e840938042) (w 0x21430c82ff135a 0x25841478093146e 0x380403740858b96 0x1cc043808500df))) (q (q (w 0x1ce016800b101a 0x6e43ad830d1801 0x226c4908f5b096e 0x2c1c035870b1252) (w 0x33fc0d9406b963a 0x171c0358a73096e 0x2034005802d00e6 0x21403e8922810b)) (q (w 0x29cc25b8c2319fe 0xb458e85c700d6 0x1ae0058073101a 0x41c0e681a1107d) (w 0x2e401a8a5b00ba 0x186c3058139014e 0x1a442187f900a6 0x161c28683810086))))) (q (q (q (q (w 0xbdc25b86ab0b8e 0x1ac4b040358522 0x3d4385808e8087 0x14e58e8b0703ca) (w 0x322034cc2300f9 0x1c25b80170b7a 0x2c40685c705fa 0xe246f18a0e800f)) (q (w 0x1a432289dd1402 0x14c011800706da 0x52c07a85870016 0x79461185c7005a) (w 0x5c2003c80d0362 0x6944b2860318c2 0x1a44ad805f002e 0x1c4b1896d096e))) (q (q (w 0x2c406804303ca 0x1d246118073005a 0x1a22003c0730016 0x5421982ef0626) (w 0x33fc3444017896e 0x171c53984b7002e 0x24ea00ac0b1002a 0x5658e80150e8a)) (q (w 0x28cc07183090e15 0x227c606898b1346 0x21dc53b8ab70f6a 0x12dc1c18c9f10d6) (w 0x794355874513c2 0x1d2405880150362 0x2c4068073000e 0x21a41b24007805a)))) (q (q (q (w 0xc6c03f808306c6 0x9f41b54015800e 0x5e4d6831906ca 0x22ec509850d06e9) (w 0x109c51b8e3915a2 0x2c7453980170e8e 0xb40038015026e 0x5e586880d0016)) (q (w 0x54021c47d0015 0x2545824017802e 0x1d1c5188423005e 0x1d144f04053946e) (w 0x104c79e807080bf 0xf741a4803f01ba 0x1e4c26280e8807f 0xf5c50988bb10d6))) (q (q (w 0x72c5c680350522 0xbc4d1803f01da 0x234c4e48a330846 0x17c25b87490e8a) (w 0x172c70080530d56 0x1c00a801703ca 0x20342c3800b005a 0x561248b04800f)) (q (w 0xd9c20a81650791 0x3bd4596830906a6 0x3944060800e802f 0x29dc55b8b23055e) (w 0x21ac43b886d061a 0x2d8425d8f7900c2 0x1aac2e385870372 0x2c003839b12c2))))))) (q (q (q (q (q (q (w 0x25140b4400f901a 0x5c34e886305ce 0x5e5968ef50612 0xefc04c812717f5) (w 0x28cc184801704fe 0xb944d18ef5197e 0x23ec7bc8877156e 0x1aac2e387490e8a)) (q (w 0x20341cd800f12c2 0x492007c0070016 0xc6c7388a57026e 0x11bc0458062802f) (w 0x24413f806d06c6 0x308c00b402d8636 0x6342374017801e 0xb60168b0c805f))) (q (q (w 0x2c8c4368b7316c1 0x295c301802d1db2 0x5c09286ab1846 0x295c406800b000e) (w 0x308c007831b1ce2 0xd8c017836a800f 0x5e7008a36801f 0x1c09b806f1639)) (q (w 0x1c021402d8016 0xb60198007805a 0x1dca003c0070879 0x80c002805519ca) (w 0xe647a68c110062 0x7a4113822107e6 0x1ef453a876114d6 0xb9404687c90f9e)))) (q (q (q (w 0x7940dc81dd11f6 0x1774132861105e2 0xbe0628470800b 0x2c3a480071639) (w 0x10f42384007805a 0x28dc0108a32805b 0x2c3413a800e8063 0x2fbc400400f863a)) (q (w 0x3e003800e806b 0x22ea01fc007091d 0x60c4208b610676 0x10e4068007007e) (w 0x3634539848d1041 0x21045b088bb1aae 0x10c01f89c70306 0x2584003800b101a))) (q (q (w 0xaa007c00f03ca 0xae00580070e92 0x11ba01fcb2d012d 0xa021c32d11aa) (w 0x11ba007c00f0056 0xae19b834f0322 0xf1a029c007161a 0x2a1c3b08a6b1836)) (q (w 0x1f443e7801d14ea 0x31bc7c08e4d0f92 0x262200ec0bb0b96 0x15600381991c02) (w 0x280a00ec50d0039 0x203402a801d1c02 0x7602980f50016 0x15c065817708a1))))) (q (q (q (q (w 0x70c0e382f30ece 0x212c5828075037e 0x2ec1968b2d08de 0xd9202ac2890a1a) (w 0x313402a809b0cb2 0x31044c08c1b1692 0x1d945438a6b0032 0x1f443e78a750916)) (q (w 0x33246118c6f0f92 0x143405d81b50332 0x15606280a90bba 0x31146688d3f12f1) (w 0x143405480551312 0x6d40cc8c230176 0x7445d80c507d6 0x2c406896100a6))) (q (q (w 0x2c7200ec007001e 0x6ac5828457072e 0x30a4179801908be 0xdbc53a8a7714c2) (w 0x2c6c435886d0fa6 0x2ec2e383850daa 0x24b4017850d095a 0x664005880d1242)) (q (w 0x22ea015c0070056 0x20342f081b50046 0x282017c02b0016 0x19c3228b1d116e) (w 0x25b2012c007004a 0x256c01280c50e92 0x66400e802b005e 0x76003800f0016)))) (q (q (q (w 0x1f3c5358cd11bed 0x23e2012cc2316b6 0xdcc021402b9c02 0x29d4543802b095e) (w 0x2c147cd87c90fa2 0x6f41a78289165a 0x964b08b4b004a 0x12f2015c4f504a5)) (q (w 0x965868841004a 0x92015c02b0261 0x9666488bb0466 0xd04234809b0725) (w 0x94019402f8692 0x262419d88f8804b 0xc5c01587188067 0x84718804704be))) (q (q (w 0xe7c20f402b9846 0x20bc2d781030ad2 0x191429f88430f1e 0x11a461489df06fa) (w 0x12bc6c68bff06da 0xac47c803302f6 0x332461185870b96 0x6d45a581dd000e)) (q (w 0xae005850d101a 0x30dc6268af1034d 0x29ac5728cdb1cd6 0x1e3c3d88387150e) (w 0x2ffc71087d10f9e 0x17741448c6f1852 0x23e45188989095e 0x14340da89c5119e)))))) (q (q (q (q (q (w 0xe1c2c480ca8067 0x70c1dd859b14de 0x7744258c1907ce 0x1332021c2f3036a) (w 0x3b1c02188e10faa 0x1f3c53a848b14d6 0xbcc0a085090f92 0xcb45968b050be6)) (q (w 0x1c6409884f5082a 0xcc023860304be 0x1c6648c230016 0x20340da81e51696) (w 0xbc01580c507d6 0x1c6648c230056 0x20344b080251176 0x74003800f0016))) (q (q (w 0x332461183b8803b 0x7600e800b000e 0x2c244f08b551a2d 0x9628680bb04ea) (w 0x2a1c6208b0913c1 0x24ec0da81410fa2 0xc41e18b05004a 0x2782012c0bb146e)) (q (w 0x171c58d838117ae 0xb449d80bb03ba 0x25bc012893b04ea 0x17840da80228057) (w 0x25bc012802b0047 0x2b9415e803a804b 0x29844188a810206 0xe040d58ab70ed2)))) (q (q (q (w 0x29ec43b886d10ea 0x2ec0ee86d51636 0xa24710800902f6 0x2c7400884af0a1a) (w 0x264e488d30e92 0x4655b87690229 0x27842e3804100ed 0x206443b8c411ef2)) (q (w 0x244c583dd0022 0x12bc0ee880d1276 0x23ec00b80230016 0x744b78a05004a) (w 0x1c005880d001e 0x3e3a489c68013 0x1c5c601800b1c72 0x460038cc91846))) (q (q (w 0x308c119803f069d 0x3b0200bce311992 0xa1c00b8b0d036a 0x38c40948ee914e6) (w 0x2584056837706f6 0xecc6648d690476 0x1d740078c230656 0x1c5c601801116c2)) (q (w 0x20346118cc90656 0x3b42007c0070016 0x29dc53588f50cda 0x31bc4db87c90f9e) (w 0x161c14485dd036a 0x3ddc76840118396 0x1f6c59187610f4a 0xe4200bc5870fae))))) (q (q (q (q (w 0x4ac74a844f0986 0x4400b8c3101f2 0x17740da85870396 0x3c00140118512) (w 0x3f423840098012 0xc003800b0566 0x12f401e80078012 0x1e00580070e8a)) (q (w 0x26003807b1019 0x121425e873f000d 0x1c25e8737163a 0x1c0a6880c8017) (w 0xbdc02e8b4e801f 0x8e37788a8803b 0x9614982c518e1 0xae00387410015))) (q (q (w 0x271a016c40d0259 0x702017c02b1336 0x1fac2a340338a3a 0x1c94222811d0746) (w 0x222401182e11b12 0x1bbc35a848b14ee 0x161c00386490522 0xe1c37c4023901a)) (q (w 0x32d43ff403b871a 0xe942c48a610fe2 0xea46e187d70a8a 0x1c4068c6518f6) (w 0x3dca01ec49d0886 0x2fc0ae403f94a6 0xe406d812302ea 0x1d3c03283d51576)))) (q (q (q (w 0x1ee43dd87b70ede 0x325c685800f0416 0x70c53a876114d6 0xeec3e487cf038e) (w 0x2edc14489b714de 0xae43f285dd000e 0x89c02782211556 0xbf4132803f0f7a)) (q (w 0x203400586110362 0xae4674838e801f 0x2dc05287bd0ec2 0x3c04683bb0f9e) (w 0x6c43088bb70512 0x203400585dd04ca 0x313c016403985fa 0x20342e28110805b))) (q (q (w 0x37dc05a8b5e807f 0x274c495811116c2 0xb414a40418512 0x10746fe87190dee) (w 0x19a41498d03160e 0x3a24088402d8016 0x271c144802d05fa 0x284a021c80d0016)) (q (w 0x2c62f8ec9159e 0x11e00389c7101a 0x1b7c5b084d51d91 0x2814027c8d31256) (w 0x184401580410086 0x6e44e3802f0016 0x52020c80d12c2 0x25e408880bb0c86)))))))) (q (q (q (q (w 0x25fa00ac92913a6 0x33462f85fb1c6e 0x29dc37d8ebb0616 0x37dc1248835160a) (w 0x1c00586110cd2 0x2d2c088880d0372 0xb459d892b002a 0x271c017800b101a)) (q (w 0x20d453b8046802b 0x28144f081630222 0x2034020802b002a 0x2c01789c712c2) (w 0x37dc7ba8a12802b 0x18444f084fb15da 0x6e401780070016 0x442020c9c7101a))) (q (q (w 0xc2c0568b050492 0x2d84020800d005a 0x5471c802b1d0a 0x25844e3800b101a) (w 0x36003800b0e72 0x2a343f285f50075 0x2c14377829103be 0x2da41968ad912f2)) (q (w 0xc1c22180ab015e 0x269c4ea802d0636 0xbc00589e11162 0x161c4958b611676) (w 0x2c34003802b0222 0x271c00688bb101a 0x111c288801c802b 0x38a4232897f160a)))) (q (q (q (w 0x2bc0098b6915b2 0x2a1c016831b043e 0x284c45e89b30916 0x12cc1de8835107a) (w 0x22ec00a83811892 0x24ac5b08b3b0c22 0xac08885c50b0e 0x271c0068b0d000e)) (q (w 0x2de2006c80d0016 0x3a141f2869b0d32 0x271c017802b001a 0x36003800b0e72) (w 0x274c01680bb001d 0xbc4f088b1134e 0x2d82007c02b001a 0xb450c80139256))) (w 0xac00689c70016 0x2b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(1,2064508),(2,2810138923576888810036728737780107605931532316),(3,1867902),(4,68912572017561464052555817),(5,1867888),(6,125352378998824),(7,564564735557905982521623355437),(8,41377211368964617545515569142913376281),(9,16710893592),(10,9335079387987670638637),(11,93998151903124367339757604),(12,170436516552711),(15,100063612108854),(16,2040049),(17,37727553452381309673204939423328819753009897988125),(18,1085484621674315804),(20,16980516960),(21,1867873),(22,1139536056493121564),(23,15302467704),(24,138546787582064),(25,4361215755068060155413089130815517),(26,674377366098761584875086130180990265379179194470054805508),(28,37884701780560124080573077384019025926),(30,2542451027376970182470006863257944548484259860),(31,136904499404905),(34,92369782481033),(36,626473226376195468948147830932),(38,250090184765695795595082702873),(39,41875732494261560506442927502325637173),(44,79724055724060),(45,112709404557340),(68,131955422724237),(78,124824727087445609443172371),(81,1022641234502095135462077472793),(85,1139547607674560608),(89,846773498378551340),(99,38388006724525521826562084),(101,28683330122368432716989370272080975888956438888477),(104,1204362756497131427831292435307499367887478790),(112,109959283679257),(119,337595669134779702809811351840060915032089),(127,1085477469681352776),(134,132503769145440),(135,103366374719532),(136,2039910),(143,855780692666449948),(149,5050849863802034966606782434320407),(151,125357748199465),(162,314467297569306890674326806566),(163,8117414157133414563868),(164,8117414157133414498332),(168,102815679381548),(179,9335160504465661288600),(183,41874373681758955770485140107475517493),(193,12281282588),(196,10805829728),(202,10805780576),(209,564565040150818895572272250908),(215,12685058092),(219,968391031363125350),(224,38386530984999625062400029),(233,3456788386163638155062543179307782957835534340),(234,10847144912193109418018),(238,974901),(251,8892186430273219199020),(253,11363433064927097757721),(254,11364032074464669016093),(258,596753900057039821689136218208),(262,8117364591142791118876),(265,8322416736),(267,1085471976351596588),(268,9335110964320070795308),(269,13134550210373220933668),(282,1062952877964754988),(288,427444169070258131296160701311448445632538),(289,8053981251),(290,1693419987324829749),(293,83570937692184),(298,767598994579615708725048229943),(304,8053981191),(307,7708018837113382072417403835490324),(314,11879653420),(322,139100904849436),(326,33851730937318614556082182),(327,109959216758856),(329,10805313564),(338,16783288447400322568032357254172934152),(345,12147687468),(351,37783101282028115233939485),(354,121510329843740),(358,136897586765883),(364,136901479833696),(365,109963445133481),(373,1387210943368503321),(386,12550668332),(388,12685107228),(398,12683935772),(399,9224218816401341014060),(400,84629271813875194875027476),(402,2039920),(403,12819325072),(404,37781219506949420203843606),(407,11879563308),(411,139099563622444),(413,31133566480215799031472153),(416,103366375243820),(417,8892357582454034055264),(418,762636352097700649172367482921),(426,72543961648846077181034537),(427,12819292304),(428,2210946068787488179126735906848772),(443,197),(445,211),(462,4612172457768638652436),(465,179226167279687),(470,104466221891628),(477,267426484283500700389649825833),(486,64382863906313925277614108),(490,1824016129241743426),(495,102816149143596),(498,136905708183648),(506,13134550210374026240036),(510,103912170799148),(517,12819243169),(523,1080978823225868432),(538,132505178546272),(539,114912455172192),(561,7221379650771432515787929434750996),(563,16174276704),(565,8053489708),(578,16174252128),(579,1112506214002770006),(581,3383611),(587,8117414157132474056725),(606,983152),(612,132503768924204),(617,119311307448416),(623,136903761928288),(625,136903761535072),(633,16980041909),(637,16711876710),(686,16710533164),(704,136903493492838),(706,990910679237263456),(757,89464975092333711976595481),(808,1396185707433091094),(938,13208413752811003355206),(944,3481897),(946,3514653),(948,3547417),(956,9076653868811560468503),(961,130567973429475023482552332),(968,3514649),(982,1328620170230988866),(986,3547433),(987,3219755),(993,14610325736477352624161),(995,3350833),(1030,1867876),(1049,1387141124380196893),(1056,1490998),(1072,1139527816331092064),(1075,14647012061241271173124),(1088,2292179710789637620596498720129049),(1091,107598567364772951415431209),(1096,15237582615918338859061),(1117,1736788),(1128,52178487109482210287288256334559297576),(1144,1139527817203515488),(1155,125357748953229),(1173,16711360608),(1176,1396185707433091110),(1187,59155534405518206276539250571538595876),(1200,1474612),(1223,15237848374478862467139),(1229,16711753824),(1246,89464975092337560468619289),(1247,1139527817203507296),(1251,2031736),(1292,34154847867463557793947673),(1301,9187442419645075996824),(1314,14905446618409539559458),(1317,3416373),(1320,990906277969002585),(1321,3449141),(1333,3481957),(1337,1638472),(1338,3383607),(1339,3383655),(1347,3514709),(1352,7971868421699069449160649796501540),(1354,12544348967910376710169),(1357,8892321552557503463520),(1371,3547445),(1381,89464679944432381115793433),(1387,16711876791),(1388,16980074677),(1389,9076770979996407218326),(1398,16711868629),(1410,1523770),(1414,1376296),(1422,1966192),(1425,3416421),(1437,16711868512),(1440,36573732681992429199761428),(1447,11585127268431583174698),(1449,11678261344),(1452,13134626772667739963428),(1454,2150123604822501335320604474130436),(1456,1245208),(1471,136902687375456),(1475,8117540282664878342240),(1507,13134568225872584024105),(1511,1387177408666705956),(1517,1135044009791553590),(1528,1261056275853246471),(1536,36573843362459620236214308),(1539,1396180759362289671),(1548,11437512782895236112425),(1549,7221379649562506696173298448048133),(1560,11437445226701668032534),(1566,13134568228071808999460),(1572,13134568225872584286281),(1574,13134590746069945851940),(1579,94905178115550792137392154),(1591,11363649243207575085076),(1592,8892321552557503938656),(1612,148568824826174063128862687240),(1613,1860053724232704050),(1618,107598235323386772274356229),(1620,76473819347059323438211168),(1634,13134568226422339739683),(1636,16980090924),(1641,11363577188362718978073),(1650,11437512782895235981337),(1654,12685107244),(1658,16174686252),(1673,703177749821822150881258446868),(1674,12544200349122673451028),(1685,4169428086949006385193),(1689,68916889258320926755881160),(1706,26297272802366881110859801),(1734,3726625148993387438105),(1784,16845856892),(1809,12483289211),(1815,13134568225872584187940),(1817,107598235323386771469148165),(1820,16711852185),(1846,102762089264516544363667481),(1857,136901748514982),(1858,136903762026592),(1863,8117414157133011845148),(1892,9298136362446528184406),(1915,89464348029142593159110664),(1917,623990696393527666154492207129),(1919,1139531664621174828),(1922,12544240881519320178708),(1925,139103053717600),(1935,1121514519010918552),(1943,93998668456995530079920201),(1945,703177749821777115434740514833),(1946,1139548158973935712),(1947,7969930299079092404295),(1965,12214247475),(1984,31133566426172603503026196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2320383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x138c41f8ab70689 0x28145b08887032a 0x203400780151df6 0x271c015800d0016) (w 0x269c01c802c801f 0x3401789e11162 0x7600784550056 0x224184849718dd)) (q (w 0x1ec42c28b051496 0x2b2c14982c5000a 0x2d8400e80151432 0x34ac0078e391d0a) (w 0x6c4017866912c2 0x2c0068265101a 0xf2002c9c70056 0xcb456c82871c46))) (q (q (w 0xc6c05580af0562 0x27844d389d5005a 0x3a1445d8d2b1102 0x2cec49586df16c2) (w 0x6c40178611000a 0x2c0068265101a 0x1600389c70056 0x2a1c58280a301a1)) (q (w 0x12543e487d102ce 0x2d8456b81fb1676 0x25e401686c305b2 0x278445889a713a6) (w 0x34132802f0c22 0x144e3802b0016 0x3bec009400f901a 0xac006800f002a)))) (q (q (q (w 0x544c5400f938e 0x3c7428ad712f2 0x144e3802b005e 0x27842798978801f) (w 0xbc0078961000a 0x3c1414d897e8027 0xb418d80af0562 0x24ac5b08b3b000a)) (q (w 0x4c443883d150e 0x3a1445d800b101a 0x2584015800d0dbe 0x262a00ac9c7001e) (w 0x7b40df80151456 0xdc443883f0f6a 0x2d8474288bb0026 0x258459d892b0dbe))) (q (q (w 0x271c0158005001e 0x342ee82650362 0x1c39c800b101a 0x1c005873d0016) (w 0x2e01f89de800b 0x3600387410979 0x271c00387370425 0x1b0c1f2400f864a)) (q (w 0x1a00ac9c70027 0xae007801d8e72 0xb61628ca91d1d 0xbe003873d001d) (w 0xf3401689070091 0xa1410c8f0b1d1e 0x3cbc12a402d800a 0x4441998aed1426))))) (q (q (q (q (w 0x203451b89e11316 0x140a88b05000e 0x1a641f289c68073 0x5401c8cc91e6a) (w 0x3c002802b005e 0x5639e8006801f 0x24ac015c02f138d 0xaa007c00f0073)) (q (w 0x3e586800f1336 0x203404f8b411081 0xec01680028077 0x4344c340038526) (w 0x20cc1758b4107fa 0x2adc0da8005015a 0x20342f0824510ee 0x38400a8003005b))) (q (q (w 0x1f0a001c00f16c2 0xc84719823910ce 0x1da400289bd0bd6 0x16741b788770f6a) (w 0x21b459181b50d26 0x277201dc80d0bc2 0xec155403d81fe 0x1ed42f5801b156e)) (q (w 0x6e40681b510ee 0x3a3c02c8357023d 0x2b4162831d0526 0x26f412e801b013e) (w 0x21dc3da8003007a 0x178400280e1048a 0x2d84406800f036a 0x4345194003802a)))) (q (q (q (w 0xd0a00dcced137e 0x20345198a1302de 0x3324478403b800e 0x2c14179803a807b) (w 0x794016801b0952 0xc01e8015001e 0xc7a00dcb61000a 0x33b419e81f71be2)) (q (w 0x3bdc0bc8268805b 0x33c01387c71932 0xe8c56d83cb0fee 0x16c43aa81c9073e) (w 0x180c1be867f0c8a 0x1b3c4a3858716b2 0x30042548a130686 0xbcc53b876114d6))) (q (q (w 0x2c143e487cf0516 0x2b400d802d03fa 0x6d42f080070d52 0xebc5b0880d001e) (w 0x28cc21a8cf509a6 0xc00a8005007a 0xc01e8a33004a 0x1c39b8005002a)) (q (w 0x6bc14981a28007 0x119c519401b800a 0x3bfa013c015000e 0x54013802d9e16) (w 0xc0028961035e 0x11b45c38d328007 0x1c39b8002804f 0x86c02887828007)))))) (q (q (q (q (q (w 0x32c307838b07ea 0x306406981c30002 0xccc3288931169e 0x1c37781dd000a) (w 0x20340da8c4d05e6 0x13478f8a128003 0x33b44308a3713c2 0x3c00280031082)) (q (w 0x201dc80d16c2 0x6401d8b05131e 0x2adc53a848b14d6 0x31bc14487c90f9e) (w 0x20340ee80071082 0x2d84056800f025e 0x28cc664802c8033 0xa4c1bd8026805b))) (q (q (w 0x4c7428019058a 0xc4e38021005a 0x1b040954019800a 0x2dfc00b8c310022) (w 0x3c40681b50032 0xb4009884116c2 0x1400189c70042 0xc00289c70aba)) (q (w 0x28c200bc01d0023 0x33b41f28019821a 0x760018487000a 0x4ec065870d1879) (w 0xa340bc807904ce 0x74582833319ca 0xa247c0804d0386 0x1c3718005003e)))) (q (q (q (w 0x29d4130824303ba 0x1f443b287c90916 0x8e4529888314d6 0x1f3c3b08ef703de) (w 0xdc05681b5055e 0xc0400b824b051e 0x203409780030022 0x1a643bc401d801e)) (q (w 0x7dc0b9831f01f6 0xa7c7418a31042e 0x3cca010cced067a 0x9e689828d02f2) (w 0x33142c487ad03a9 0x20340da870d0b36 0x315a01dc5070a2a 0x18245ae83d5148a))) (q (q (w 0x161c71781c51c66 0x9c28a85070076 0x7415d8021160a 0x3bdc0f781bf0472) (w 0x1e443b2876114d6 0x1f243e887cf0916 0xa3c0568037055e 0x5c12182610496)) (q (w 0x1b8c00180050602 0x6d409780070022 0x6200ec80d001e 0x1418e8019864a) (w 0x860018017003a 0x132420b8a510549 0x5240a3805b013e 0xa3408d80750102))))) (q (q (q (q (w 0x1d8467282e11dee 0x1f3c11f8a750916 0xccc06381450f92 0x8458282f5179e) (w 0x44371801f1eb6 0x6d40ee812f000e 0x1418e82c5101a 0xdc130801d0526)) (q (w 0xc00b824b051e 0x1400e8183001e 0x8600282b2803b 0xc002801d08d5) (w 0xc00b8018803b 0x284200cc00519da 0x160406780d9036e 0xccc17d80090652))) (q (q (w 0x64582846b000e 0x1400b824b003e 0x740088003001e 0x11479b85ae8033) (w 0xdf433f84750c8a 0x172c5e3859d0c06 0x79454d8c710b0e 0x10d40da81dd09a6)) (q (w 0x134c67a8435040a 0x1f3c53587c914ee 0x20340da80ad055e 0x44180800f0496) (w 0x741598961002e 0x28c2013c003000a 0x6400b80270026 0x8341b340138006)))) (q (q (q (w 0x6618e82dd064e 0x6458282cd0011 0xd042c08437003e 0x258400b8a310b0a) (w 0xb1418e82930036 0x742698013004a 0x3c00280030022 0x14242802c8007)) (q (w 0x260038737002a 0x271a007c19d0195 0xe0018e390012 0x262a004c10f1081) (w 0x266c4f0804f05b6 0x8a008c93b146e 0x1c199880d1892 0x1e9c0de8a908027))) (q (q (w 0x48400988d103a6 0x355460382e1033a 0x29d419981c1169e 0x20343e48c9b0916) (w 0x77414580070dde 0xbcc66987cf14d6 0x266648008802b 0x2c5bf803301dd)) (q (w 0x355400a80130bb6 0x180c00482bb0666 0x29ac3e482a30e3a 0x8dc1798cd30f9e) (w 0x440148b1d1992 0x1c001800508d6 0xeb2005c80d005e 0x2cc0028cc904a2))))))) (q (q (q (q (q (w 0x2c280813b0096 0x2d4c19780111992 0x2bc40681730312 0xbcc66987d10eca) (w 0x2e002802f08d6 0x1b7c4f08f051d91 0x460578a371336 0x1edc2cf85890411)) (q (w 0x74c3d381bd071a 0x4c11f819d11a2 0x7045a78d55180e 0x1c7400486030666) (w 0x1f2464d848b14ea 0x77414586ef101a 0xbcc66987cf14d6 0x2c7400280071992))) (q (q (w 0x8fc00740098052 0x1419981c1169e 0xa2c17980070dde 0xd0419b8922801f) (w 0x181400740159992 0x118a007c80d0c1e 0x4c0e981bd071a 0x301c11f819d001e)) (q (w 0x345400a81c1169e 0xa458e80090a02 0x2a1c535800b0022 0x1f3c53a848b1936) (w 0xa2c66987c90fa2 0x2bc23581dd05e6 0x2034017800516c2 0x82004c0070dde)))) (q (q (q (w 0x183425e400b805e 0x2c4b080bb073a 0x203401780090a26 0x4626f8bda8013) (w 0xc451b89e1001e 0x3e002802f08d6 0x30645a781c306b1 0x140e08c07013a)) (q (w 0x326c2458a7505e6 0x77414580070dde 0xcbc02582348027 0x140b981890276) (w 0x33241a08840802b 0x140460d8013002a 0x3324014871d06aa 0x2bc0f28603001e))) (q (q (w 0x326c2458d8d05e6 0x77414586ef101a 0x14017800708d6 0x17740008010801f) (w 0xc451b88d313c2 0x11ac145880d1b1a 0x315a000c005005e 0x2fc43dd8b5d0482)) (q (w 0x2bc282845907aa 0x271a008c28b05e6 0x44736849509f6 0xe1c1c686910b12) (w 0xd541dd859b198a 0x3c5e380010052 0x1e443b28a8714d6 0x2adc53a848b1936))))) (q (q (q (w 0xa2c3e487d10f9e 0x7740da81fd05e6 0x20340028b6108d6 0x240f280070dde) (w 0xd2000c02f160a 0x32944488645088a 0x10d42c385cb0cfe 0x28c45088cf50686)) (q (w 0x90c40681b5000a 0xbc147800704c2 0x29ac1478a951336 0x182430b8d8d150e) (w 0x1f243e887cf0c06 0xafc0fe839d0496 0x144c00589610176 0xbc58280090002))) (q (q (w 0x102c1824001901a 0x2667683df075a 0x2005cb7f14e5 0xdaa000c0050012) (w 0xcec005400984ea 0xac0048b0d1b1a 0x4149831d101a 0x2d84002802f08d6)) (q (w 0x240c188408013 0x22ec01c80050002 0xe00680018006 0x1c001873f0001) (w 0x3770b4e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h64 h66 h73 h81 h82 h92 h96 h113 h116 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3665,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1023,Z4136,Z1023,Z1023⟩,(R u101 Z1935 101),(R Z2748 u113 113)⟩,⟨⟨(R u7 Z342 7),Z3875,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1227,Z2194,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R Z571 u28 28),Z3961,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1519,Z2329,(R u121 Z3144 121)⟩,⟨⟨(R Z783 u32 32),Z4043,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1726,(R Z2485 u128 128),Z3401⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,Z4153,Z1098,Z1098⟩,Z2022,Z2780⟩,⟨⟨Z443,Z3903,Z443,Z443⟩,(R (R Z1282 u73 73) u81 81),Z2229,(R u121 Z2941 121)⟩,⟨⟨Z609,Z3981,Z609,Z609⟩,(R u96 Z1542 96),Z2366,(R u64 Z3220 64)⟩,⟨⟨Z833,Z4061,Z833,Z833⟩,Z1773,(R Z2567 u58 58),Z3477⟩⟩,⟨⟨⟨Z186,Z3784,Z186,Z186⟩,(R u7 Z1143 7),Z2064,Z2804⟩,⟨⟨Z479,Z3925,Z479,Z479⟩,Z1358,Z2251,(R u121 Z3028 121)⟩,⟨⟨Z698,Z4000,Z698,Z698⟩,(R u96 Z1582 96),Z2383,(R u64 Z3272 64)⟩,⟨⟨Z918,Z4095,Z918,Z918⟩,Z1844,(R Z2645 u116 116),Z3534⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3835,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1189,(R Z2141 u58 58),Z2850⟩,⟨⟨Z515,Z3943,Z515,Z515⟩,Z1470,Z2267,Z3105⟩,⟨⟨(R u71 Z736 71),Z4021,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u96 Z1646 96),Z2435,Z3335⟩,⟨⟨(R Z966 u81 81),Z4112,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u101 Z1898 101),Z2662,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3679,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u5 5),Z4140,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1939 101),Z2758⟩,⟨⟨(R u71 Z364 71),Z3880,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1239 57),Z2217,(R u57 Z2922 57)⟩,⟨⟨Z583,Z3966,Z583,Z583⟩,(R u96 Z1529 96),Z2340,(R u64 Z3162 64)⟩,⟨⟨(R u96 Z794 96),Z4047,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1730,(R u57 Z2493 57),Z3427⟩⟩,⟨⟨⟨Z154,Z3753,Z154,Z154⟩,⟨Z1105,Z4157,Z1105,Z1105⟩,Z2029,Z2788⟩,⟨⟨Z450,Z3908,Z450,Z450⟩,(R (R Z1311 u28 28) u58 58),Z2233,(R u57 Z3000 57)⟩,⟨⟨Z635,Z3987,Z635,Z635⟩,Z1546,Z2370,Z3256⟩,⟨⟨Z871,Z4080,Z871,Z871⟩,Z1813,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3501⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3792,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1161 71),(R u57 Z2076 57),Z2811⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3930,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R Z1365 u28 28),Z2255,(R u121 Z3038 121)⟩,⟨⟨Z702,Z4007,Z702,Z702⟩,(R u96 Z1586 96),Z2406,(R u64 Z3281 64)⟩,⟨⟨Z924,Z4099,Z924,Z924⟩,(R Z1865 u116 116),Z2650,Z3563⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3854,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1206 u32 32),Z2156,Z2859⟩,⟨⟨Z529,Z3948,Z529,Z529⟩,Z1496,Z2276,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z746 71),Z4028,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2457,Z3339⟩,⟨⟨Z977,Z4117,Z977,Z977⟩,Z1905,Z2666,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1070 u69 69) u81 81),Z4144,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R u37 (R u7 Z1971 7) 37),Z2766⟩,⟨⟨(R u71 Z368 71),Z3885,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1248 57),Z2221,(R u57 Z2926 57)⟩,⟨⟨Z594,Z3972,Z594,Z594⟩,Z1534,Z2347,(R Z3183 u58 58)⟩,⟨⟨(R u96 Z801 96),Z4052,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1749,Z2541,Z3437⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨(R Z1124 u82 82),Z4162,(R Z1124 u82 82),(R Z1124 u82 82)⟩,Z2049,Z2793⟩,⟨⟨Z454,Z3915,Z454,Z454⟩,(R (R (R Z1336 u82 82) u92 92) u122 122),Z2237,(R u57 Z3010 57)⟩,⟨⟨Z652,Z3992,Z652,Z652⟩,Z1565,Z2374,(R Z3260 u128 128)⟩,⟨⟨Z877,Z4086,Z877,Z877⟩,Z1822,Z2616,Z3509⟩⟩,⟨⟨⟨Z265,Z3821,Z265,Z265⟩,(R u71 Z1169 71),(R u121 Z2096 121),Z2832⟩,⟨⟨Z494,Z3934,Z494,Z494⟩,(R Z1388 u92 92),Z2259,Z3052⟩,⟨⟨(R u7 Z713 7),Z4011,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1592,Z2414,Z3322⟩,⟨⟨Z938,Z4104,Z938,Z938⟩,(R Z1869 u116 116),Z2654,Z3569⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1215,(R Z2167 u122 122),(R u64 Z2874 64)⟩,⟨⟨Z544,Z3953,Z544,Z544⟩,Z1505,(R u37 Z2291 37),(R u57 Z3123 57)⟩,⟨⟨Z754,Z4033,Z754,Z754⟩,(R u37 (R u1 Z1672 1) 37),Z2468,Z3372⟩,⟨⟨(R Z995 u28 28),Z4123,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1911 37),(R u37 Z2710 37),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,Z4148,Z1080,Z1080⟩,(R u101 (R u71 Z1997 71) 101),Z2771⟩,⟨⟨(R u1 Z389 1),Z3898,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1254 57),Z2225,(R u121 Z2935 121)⟩,⟨⟨(R Z598 u92 92),Z3976,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u96 Z1538 96),Z2358,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z806,Z4057,Z806,Z806⟩,(R Z1760 u66 66),(R Z2562 u58 58),Z3458⟩⟩,⟨⟨⟨Z163,Z3778,Z163,Z163⟩,⟨(R u7 Z1135 7),Z4166,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2056,Z2797⟩,⟨⟨Z458,Z3921,Z458,Z458⟩,(R (R (R Z1340 u82 82) u92 92) u122 122),Z2241,(R u57 Z3014 57)⟩,⟨⟨Z677,Z3996,Z677,Z677⟩,Z1572,Z2378,(R u64 Z3266 64)⟩,⟨⟨Z882,Z4091,Z882,Z882⟩,Z1834,(R (R Z2641 u113 113) u116 116),Z3521⟩⟩,⟨⟨⟨Z287,Z3828,Z287,Z287⟩,(R u71 Z1175 71),Z2128,Z2837⟩,⟨⟨Z503,Z3938,Z503,Z503⟩,(R Z1392 u92 92),Z2263,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4016,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1598,Z2427,Z3330⟩,⟨⟨Z950,Z4108,Z950,Z950⟩,(R u101 Z1890 101),Z2658,Z3575⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3866,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u96 Z1223 96),Z2174,Z2895⟩,⟨⟨Z548,Z3957,Z548,Z548⟩,Z1509,(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨Z769,Z4038,Z769,Z769⟩,(R u101 (R u65 Z1698 65) 101),Z2476,Z3385⟩,⟨⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z4132,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,Z1931,(R u101 Z2734 101),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3668,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z1025,Z4137,Z1025,Z1025⟩,(R u101 Z1936 101),Z2753⟩,⟨⟨(R u7 Z344 7),Z3876,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u96 Z1228 96),Z2195,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R Z572 u28 28),Z3962,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1520,Z2330,(R u121 Z3149 121)⟩,⟨⟨(R u96 Z787 96),Z4044,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1727,(R Z2486 u128 128),Z3403⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1100,Z4154,Z1100,Z1100⟩,Z2023,Z2781⟩,⟨⟨Z444,Z3904,Z444,Z444⟩,Z1288,Z2230,(R u121 Z2944 121)⟩,⟨⟨Z612,Z3982,Z612,Z612⟩,Z1543,Z2367,Z3231⟩,⟨⟨Z865,Z4063,Z865,Z865⟩,Z1787,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3479⟩⟩,⟨⟨⟨Z187,Z3786,Z187,Z187⟩,(R u7 Z1146 7),(R u57 Z2067 57),Z2805⟩,⟨⟨Z482,Z3926,Z482,Z482⟩,(R Z1362 u28 28),Z2252,(R u121 Z3029 121)⟩,⟨⟨Z699,Z4001,Z699,Z699⟩,(R u96 Z1583 96),Z2388,(R u64 Z3275 64)⟩,⟨⟨Z919,Z4096,Z919,Z919⟩,Z1848,(R Z2646 u113 113),Z3547⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3837,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1194,(R Z2142 u58 58),Z2855⟩,⟨⟨Z519,Z3944,Z519,Z519⟩,Z1472,Z2268,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z739 71),Z4022,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2437,Z3336⟩,⟨⟨(R Z969 u81 81),Z4113,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u101 Z1899 101),Z2663,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u5 5),Z4141,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 Z1940 101),Z2760⟩,⟨⟨(R u71 Z365 71),Z3881,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1242 57),Z2218,(R u57 Z2923 57)⟩,⟨⟨Z585,Z3967,Z585,Z585⟩,(R u96 Z1530 96),Z2341,Z3167⟩,⟨⟨(R u96 Z796 96),Z4048,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1731,(R u57 Z2497 57),Z3430⟩⟩,⟨⟨⟨Z155,Z3754,Z155,Z155⟩,⟨Z1118,Z4158,Z1118,Z1118⟩,Z2030,Z2790⟩,⟨⟨Z451,Z3912,Z451,Z451⟩,(R (R Z1312 u28 28) u58 58),Z2234,(R u57 Z3001 57)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z3989,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1551,Z2371,Z3257⟩,⟨⟨Z873,Z4083,Z873,Z873⟩,Z1814,Z2594,Z3505⟩⟩,⟨⟨⟨Z247,Z3805,Z247,Z247⟩,(R u71 Z1163 71),(R u57 Z2080 57),Z2813⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3931,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R Z1366 u28 28),Z2256,(R u121 Z3039 121)⟩,⟨⟨Z704,Z4008,Z704,Z704⟩,(R u96 Z1588 96),Z2408,Z3317⟩,⟨⟨Z926,Z4100,Z926,Z926⟩,Z1866,Z2651,Z3564⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3858,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1210 96),Z2158,Z2862⟩,⟨⟨(R Z540 u73 73),Z3950,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1497,(R u37 Z2278 37),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z748 71),Z4029,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2462,Z3351⟩,⟨⟨(R Z992 u28 28),Z4118,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1906 37),Z2667,Z3613⟩⟩⟩,⟨⟨⟨⟨Z61,Z3710,Z61,Z61⟩,⟨(R (R Z1072 u69 69) u81 81),Z4145,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u37 (R u7 Z1973 7) 37),Z2768⟩,⟨⟨(R u71 Z369 71),Z3895,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1250 57),Z2222,(R u57 Z2927 57)⟩,⟨⟨(R Z595 u92 92),Z3973,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1535,Z2348,Z3204⟩,⟨⟨Z802,Z4053,Z802,Z802⟩,Z1750,Z2545,Z3439⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨Z1126,Z4163,Z1126,Z1126⟩,Z2051,Z2794⟩,⟨⟨Z455,Z3916,Z455,Z455⟩,(R (R Z1337 u92 92) u122 122),Z2238,(R u57 Z3011 57)⟩,⟨⟨Z657,Z3993,Z657,Z657⟩,Z1566,Z2375,(R Z3261 u128 128)⟩,⟨⟨Z878,Z4087,Z878,Z878⟩,Z1827,Z2618,Z3512⟩⟩,⟨⟨⟨Z267,Z3823,Z267,Z267⟩,(R u71 Z1171 71),(R u121 Z2102 121),Z2833⟩,⟨⟨Z496,Z3935,Z496,Z496⟩,(R Z1389 u92 92),Z2260,(R u64 Z3057 64)⟩,⟨⟨(R u7 Z716 7),Z4012,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1594,Z2415,Z3325⟩,⟨⟨Z940,Z4105,Z940,Z940⟩,(R Z1870 u116 116),Z2655,Z3570⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3862,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u96 Z1217 96),(R Z2168 u122 122),Z2882⟩,⟨⟨(R Z545 u73 73),Z3954,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1506,Z2299,(R u57 Z3124 57)⟩,⟨⟨Z758,Z4034,Z758,Z758⟩,(R u37 (R u1 Z1677 1) 37),Z2470,Z3375⟩,⟨⟨(R Z996 u28 28),Z4124,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 Z1912 37),(R u37 Z2719 37),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1083,Z4149,Z1083,Z1083⟩,(R u101 (R u71 Z1999 71) 101),Z2772⟩,⟨⟨(R u1 Z398 1),Z3899,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1265 121),Z2226,(R u121 Z2937 121)⟩,⟨⟨Z599,Z3978,Z599,Z599⟩,(R u96 Z1539 96),Z2359,(R Z3209 u122 122)⟩,⟨⟨(R u1 Z814 1),Z4058,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1761 u66 66),(R Z2563 u58 58),Z3463⟩⟩,⟨⟨⟨Z164,Z3780,Z164,Z164⟩,⟨(R u7 Z1137 7),Z4167,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2057,Z2799⟩,⟨⟨Z459,Z3922,Z459,Z459⟩,Z1341,Z2242,(R u57 Z3015 57)⟩,⟨⟨Z678,Z3997,Z678,Z678⟩,(R Z1577 u32 32),Z2380,(R u64 Z3267 64)⟩,⟨⟨Z883,Z4092,Z883,Z883⟩,Z1839,(R (R Z2642 u113 113) u116 116),Z3524⟩⟩,⟨⟨⟨Z293,Z3829,Z293,Z293⟩,Z1177,Z2135,Z2839⟩,⟨⟨Z505,Z3939,Z505,Z505⟩,Z1393,Z2264,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z725 7),Z4017,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1605,Z2430,Z3331⟩,⟨⟨Z952,Z4109,Z952,Z952⟩,(R u101 Z1891 101),Z2659,Z3577⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1224,Z2179,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R Z567 u28 28),Z3958,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1510,(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨⟨Z771,Z4040,Z771,Z771⟩,(R u101 (R u65 Z1703 65) 101),Z2479,Z3386⟩,⟨⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z4133,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,(R u101 Z1932 101),(R u101 Z2736 101),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,Z4138,Z1028,Z1028⟩,(R u101 Z1937 101),Z2754⟩,⟨⟨(R u71 Z361 71),Z3877,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1231,Z2203,(R u57 Z2920 57)⟩,⟨⟨Z573,Z3963,Z573,Z573⟩,(R u96 Z1527 96),Z2336,Z3158⟩,⟨⟨(R u96 Z790 96),Z4045,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1728,(R Z2487 u128 128),Z3408⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1101,Z4155,Z1101,Z1101⟩,Z2024,Z2783⟩,⟨⟨Z446,Z3905,Z446,Z446⟩,(R Z1309 u28 28),Z2231,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R Z621 u5 5),Z3983,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1544,Z2368,Z3237⟩,⟨⟨Z866,Z4064,Z866,Z866⟩,Z1788,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3486⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3789,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u7 Z1148 7),(R u57 Z2070 57),Z2806⟩,⟨⟨Z485,Z3927,Z485,Z485⟩,(R Z1363 u28 28),Z2253,(R u121 Z3036 121)⟩,⟨⟨Z700,Z4004,Z700,Z700⟩,(R u96 Z1584 96),Z2394,(R u64 Z3276 64)⟩,⟨⟨Z921,Z4097,Z921,Z921⟩,Z1857,Z2648,Z3550⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3840,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1195,(R Z2143 u58 58),Z2856⟩,⟨⟨Z525,Z3946,Z525,Z525⟩,Z1494,Z2269,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z740 71),Z4025,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2439,Z3337⟩,⟨⟨Z970,Z4114,Z970,Z970⟩,(R u101 Z1901 101),Z2664,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3701,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,Z4142,Z1051,Z1051⟩,(R u101 Z1941 101),Z2764⟩,⟨⟨(R u71 Z366 71),Z3883,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1244 57),Z2219,(R u57 Z2924 57)⟩,⟨⟨Z590,Z3968,Z590,Z590⟩,Z1531,Z2342,(R u64 Z3172 64)⟩,⟨⟨(R u96 Z798 96),Z4049,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1732,(R u57 Z2499 57),Z3432⟩⟩,⟨⟨⟨Z156,Z3756,Z156,Z156⟩,⟨Z1122,Z4160,Z1122,Z1122⟩,Z2033,Z2791⟩,⟨⟨Z452,Z3913,Z452,Z452⟩,(R Z1313 u58 58),Z2235,(R u57 Z3002 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3990,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1553,Z2372,(R Z3258 u128 128)⟩,⟨⟨Z875,Z4084,Z875,Z875⟩,Z1817,Z2604,Z3506⟩⟩,⟨⟨⟨Z261,Z3811,Z261,Z261⟩,(R u71 Z1165 71),Z2086,Z2824⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3932,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1367,Z2257,(R u121 Z3040 121)⟩,⟨⟨Z705,Z4009,Z705,Z705⟩,(R u96 Z1589 96),Z2409,Z3319⟩,⟨⟨Z932,Z4101,Z932,Z932⟩,(R Z1867 u116 116),Z2652,Z3566⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3859,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1212,(R Z2164 u122 122),Z2863⟩,⟨⟨(R Z541 u73 73),Z3951,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1499,(R u37 Z2281 37),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z749 71),Z4030,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1659,Z2463,Z3352⟩,⟨⟨Z993,Z4119,Z993,Z993⟩,(R u37 Z1908 37),Z2700,Z3620⟩⟩⟩,⟨⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R (R Z1075 u69 69) u81 81),Z4146,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u37 (R u7 Z1974 7) 37),Z2769⟩,⟨⟨(R u71 Z370 71),Z3896,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1251 57),Z2223,(R u57 Z2928 57)⟩,⟨⟨(R Z596 u92 92),Z3974,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1536,Z2349,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u96 Z803 96),Z4055,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1752,Z2548,Z3446⟩⟩,⟨⟨⟨Z160,Z3775,Z160,Z160⟩,⟨(R Z1128 u82 82),Z4164,(R Z1128 u82 82),(R Z1128 u82 82)⟩,Z2054,Z2795⟩,⟨⟨Z456,Z3919,Z456,Z456⟩,(R (R (R Z1338 u82 82) u92 92) u122 122),Z2239,(R u57 Z3012 57)⟩,⟨⟨Z659,Z3994,Z659,Z659⟩,Z1569,Z2376,(R Z3262 u128 128)⟩,⟨⟨Z879,Z4088,Z879,Z879⟩,Z1828,Z2619,Z3515⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3824,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1172 71),Z2117,Z2834⟩,⟨⟨Z497,Z3936,Z497,Z497⟩,(R Z1390 u92 92),Z2261,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R u7 Z720 7),Z4013,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1595,Z2418,Z3327⟩,⟨⟨Z943,Z4106,Z943,Z943⟩,(R u37 (R Z1888 u5 5) 37),Z2656,Z3572⟩⟩,⟨⟨⟨Z334,Z3863,Z334,Z334⟩,(R u96 Z1219 96),(R Z2169 u122 122),Z2888⟩,⟨⟨Z546,Z3955,Z546,Z546⟩,Z1507,(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨⟨Z759,Z4036,Z759,Z759⟩,(R u37 (R u1 Z1678 1) 37),Z2472,Z3382⟩,⟨⟨Z1002,Z4125,Z1002,Z1002⟩,(R u37 Z1913 37),Z2722,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1091,Z4151,Z1091,Z1091⟩,(R u101 (R u71 Z2000 71) 101),Z2773⟩,⟨⟨Z410,Z3900,Z410,Z410⟩,(R u121 Z1268 121),Z2227,(R u121 Z2938 121)⟩,⟨⟨Z602,Z3979,Z602,Z602⟩,(R u96 Z1540 96),Z2361,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u1 Z823 1),Z4059,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1763 u66 66),(R Z2565 u58 58),Z3469⟩⟩,⟨⟨⟨Z184,Z3782,Z184,Z184⟩,(R u7 Z1139 7),Z2059,Z2801⟩,⟨⟨Z460,Z3923,Z460,Z460⟩,Z1353,Z2243,(R u121 Z3026 121)⟩,⟨⟨Z688,Z3998,Z688,Z688⟩,(R u96 Z1580 96),Z2381,(R u64 Z3269 64)⟩,⟨⟨Z884,Z4093,Z884,Z884⟩,Z1842,(R (R Z2643 u113 113) u116 116),Z3530⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3830,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1182,(R Z2138 u58 58),Z2841⟩,⟨⟨Z509,Z3940,Z509,Z509⟩,Z1447,Z2265,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z728,Z4018,Z728,Z728⟩,(R u96 Z1634 96),Z2432,Z3333⟩,⟨⟨Z961,Z4110,Z961,Z961⟩,(R u101 Z1892 101),Z2660,Z3578⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3873,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 Z1225 96),Z2191,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R Z569 u28 28),Z3959,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1517,(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨⟨Z776,Z4041,Z776,Z776⟩,Z1712,(R Z2482 u128 128),Z3388⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z4134,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u101 Z1933 101),(R u101 Z2740 101),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,Z4139,Z1032,Z1032⟩,(R u101 Z1938 101),Z2757⟩,⟨⟨(R u71 Z363 71),Z3879,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1235,Z2214,(R u57 Z2921 57)⟩,⟨⟨Z577,Z3964,Z577,Z577⟩,(R u96 Z1528 96),Z2339,(R u64 Z3161 64)⟩,⟨⟨Z791,Z4046,Z791,Z791⟩,Z1729,(R u57 Z2490 57),Z3424⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,⟨Z1102,Z4156,Z1102,Z1102⟩,Z2028,Z2784⟩,⟨⟨Z447,Z3906,Z447,Z447⟩,(R (R Z1310 u28 28) u58 58),Z2232,Z2999⟩,⟨⟨Z628,Z3986,Z628,Z628⟩,Z1545,Z2369,Z3253⟩,⟨⟨Z868,Z4079,Z868,Z868⟩,Z1799,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3500⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3791,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1149 7),(R u57 Z2074 57),Z2807⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3928,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R Z1364 u28 28),Z2254,(R u121 Z3037 121)⟩,⟨⟨Z701,Z4005,Z701,Z701⟩,(R u96 Z1585 96),Z2404,(R u64 Z3278 64)⟩,⟨⟨Z922,Z4098,Z922,Z922⟩,Z1862,Z2649,Z3551⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3841,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1201,Z2154,Z2858⟩,⟨⟨Z526,Z3947,Z526,Z526⟩,Z1495,Z2271,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z742 71),Z4026,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R u96 Z1656 96) u128 128),(R u64 Z2452 64),Z3338⟩,⟨⟨Z973,Z4115,Z973,Z973⟩,(R u101 (R Z1904 u69 69) 101),Z2665,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z4143,Z1058,Z1058⟩,(R u37 (R u7 Z1962 7) 37),Z2765⟩,⟨⟨(R u71 Z367 71),Z3884,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1245 57),Z2220,(R u57 Z2925 57)⟩,⟨⟨(R Z593 u92 92),Z3971,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1533,Z2345,(R u64 Z3173 64)⟩,⟨⟨(R u96 Z800 96),Z4051,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1734,(R u57 Z2503 57),Z3433⟩⟩,⟨⟨⟨Z157,Z3759,Z157,Z157⟩,⟨(R Z1123 u82 82),Z4161,(R Z1123 u82 82),(R Z1123 u82 82)⟩,Z2048,Z2792⟩,⟨⟨Z453,Z3914,Z453,Z453⟩,(R (R Z1314 u28 28) u58 58),Z2236,(R u57 Z3003 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3991,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1564,Z2373,(R Z3259 u128 128)⟩,⟨⟨Z876,Z4085,Z876,Z876⟩,Z1818,Z2615,Z3508⟩⟩,⟨⟨⟨Z264,Z3820,Z264,Z264⟩,(R u71 Z1167 71),(R u121 Z2093 121),Z2830⟩,⟨⟨Z493,Z3933,Z493,Z493⟩,Z1384,Z2258,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z710 7),Z4010,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1590,Z2411,Z3321⟩,⟨⟨Z935,Z4102,Z935,Z935⟩,(R Z1868 u116 116),Z2653,Z3568⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3860,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u96 Z1213 96),(R Z2166 u122 122),(R u64 Z2867 64)⟩,⟨⟨(R Z543 u73 73),Z3952,(R Z543 u73 73),(R Z543 u73 73)⟩,Z1500,(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z751 71),Z4032,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2465,Z3353⟩,⟨⟨(R Z994 u28 28),Z4121,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1910 37),(R u37 Z2703 37),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z4147,Z1076,Z1076⟩,(R u101 (R u71 Z1988 71) 101),Z2770⟩,⟨⟨Z386,Z3897,Z386,Z386⟩,(R u57 Z1253 57),Z2224,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z597 u92 92),Z3975,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 Z1537 96),Z2356,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u96 Z804 96),Z4056,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1755,Z2553,Z3456⟩⟩,⟨⟨⟨Z161,Z3776,Z161,Z161⟩,⟨Z1129,Z4165,Z1129,Z1129⟩,Z2055,Z2796⟩,⟨⟨Z457,Z3920,Z457,Z457⟩,(R (R Z1339 u82 82) u122 122),Z2240,(R u57 Z3013 57)⟩,⟨⟨Z675,Z3995,Z675,Z675⟩,Z1571,Z2377,(R u64 Z3265 64)⟩,⟨⟨Z880,Z4090,Z880,Z880⟩,Z1833,Z2620,Z3519⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3826,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1174 71),Z2126,Z2836⟩,⟨⟨Z499,Z3937,Z499,Z499⟩,(R Z1391 u92 92),Z2262,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4015,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1597,Z2420,Z3328⟩,⟨⟨Z948,Z4107,Z948,Z948⟩,(R u101 Z1889 101),Z2657,Z3574⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3864,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 Z1222 96),Z2170,Z2889⟩,⟨⟨Z547,Z3956,Z547,Z547⟩,Z1508,(R u101 Z2307 101),(R u121 Z3136 121)⟩,⟨⟨Z762,Z4037,Z762,Z762⟩,(R u101 (R u65 Z1692 65) 101),Z2474,Z3384⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z4131,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u37 Z1915 37),(R u101 Z2729 101),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3721,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1095,Z4152,Z1095,Z1095⟩,Z2011,Z2777⟩,⟨⟨Z440,Z3902,Z440,Z440⟩,(R u121 Z1274 121),Z2228,(R u121 Z2940 121)⟩,⟨⟨Z605,Z3980,Z605,Z605⟩,(R u96 Z1541 96),Z2365,Z3211⟩,⟨⟨(R u1 Z830 1),Z4060,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1765,(R Z2566 u58 58),Z3472⟩⟩,⟨⟨⟨Z185,Z3783,Z185,Z185⟩,(R u7 Z1141 7),Z2060,Z2802⟩,⟨⟨Z478,Z3924,Z478,Z478⟩,Z1355,Z2250,(R u121 Z3027 121)⟩,⟨⟨Z697,Z3999,Z697,Z697⟩,(R u96 Z1581 96),Z2382,(R u64 Z3270 64)⟩,⟨⟨Z917,Z4094,Z917,Z917⟩,Z1843,(R (R Z2644 u113 113) u116 116),Z3531⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3833,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1183,(R Z2140 u58 58),Z2843⟩,⟨⟨Z512,Z3942,Z512,Z512⟩,Z1469,Z2266,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z733 71),Z4020,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u96 Z1635 96),Z2434,Z3334⟩,⟨⟨(R Z964 u81 81),Z4111,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u101 Z1895 101),Z2661,Z3579⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3874,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1226 96),Z2193,(R Z2909 u128 128)⟩,⟨⟨(R Z570 u28 28),Z3960,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1518,Z2325,(R u121 Z3143 121)⟩,⟨⟨(R Z782 u32 32),Z4042,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1724,(R Z2484 u128 128),Z3390⟩,⟨⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z4135,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,(R u101 Z1934 101),(R u101 Z2742 101),Z3663⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
