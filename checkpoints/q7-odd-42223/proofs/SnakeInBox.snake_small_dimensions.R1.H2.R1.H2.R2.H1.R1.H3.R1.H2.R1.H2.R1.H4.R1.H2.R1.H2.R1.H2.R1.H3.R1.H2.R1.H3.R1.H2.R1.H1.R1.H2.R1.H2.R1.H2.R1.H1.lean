import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2445022 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 647175) (lf 155653) (lf 155653)) (lf 29140078370853) (lf 127008023060679) (lf 7047258185)) (node (node (lf 918828891648401540) (lf 125355600674856) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318121824393) (lf 44535388905489) (lf 9372022478413690945710)) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (lf 1466419) (lf 5973401673) (lf 8389615675)) (node (lf 981871590655615122) (lf 4501284810151336230938) (lf 123710025113761) (lf 3227927))) (node (node (node (lf 4630683653) (lf 17046757502) (lf 4630683653) (lf 4630683653)) (lf 99517413499043) (lf 128107668906181) (lf 7449976939)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (lf 129204361732267) (lf 6107603027) (lf 974931)) (node (node (lf 47830836387863) (lf 126457259802696) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 123709622509721) (lf 8389615725)) (node (lf 6375596055) (lf 69823216672815) (lf 15772475619) (lf 3244351))) (node (node (node (lf 1122439) (lf 126454038577176) (lf 1122439) (lf 1122439)) (lf 30239321546787) (lf 1794253) (lf 59930162339885)) (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (lf 130303739125901) (lf 396363501956268052) (lf 2023603)) (node (node (lf 7895918115861830975622) (lf 123159530176596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9002839869819446395028) (lf 14698569883) (lf 140204511772910)) (node (lf 123705863954585) (lf 1630403) (lf 130307766132901) (lf 3211601))) (node (node (node (lf 92919001325701) (lf 15302099044) (lf 92919001325701) (lf 92919001325701)) (lf 127005338427555) (lf 15906513101) (lf 130307497500845)) (node (node (lf 46732801122323) (lf 12482895930) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 4353854988144777674774) (lf 974951)) (node (node (lf 7969822186296669536392) (lf 139653278580836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076626847213796245654) (lf 140202833862875) (lf 3293443)) (node (lf 2886000675) (lf 125907840344261) (lf 131407143526599) (lf 1277959)))) (node (node (node (node (lf 1335429) (lf 14228185172) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 1646665) (lf 15638257893)) (node (node (lf 647199) (lf 98967589650476) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 14027432137) (lf 16040927441)) (node (node (lf 117108525670533) (lf 15302418532) (lf 117108525670533) (lf 117108525670533)) (lf 3557187603) (lf 6510288981) (lf 8255266875)) (node (lf 88521223348365) (lf 137451504287898) (lf 123709957996704) (lf 3277083))) (node (node (node (lf 13221568645) (lf 98966247473176) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 8560262138234951729288) (lf 4501501009324950700074)) (node (node (lf 5436088337) (lf 102266661453876) (lf 5436088337) (lf 5436088337)) (lf 102816082649251) (lf 14430150867) (lf 811091)) (node (node (lf 84023517438318590189256710) (lf 14228774996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661720085) (lf 119311307448473) (lf 563017030879117372)) (node (lf 14966595743) (lf 12349472928) (lf 1876069) (lf 3342661))) (node (node (node (lf 1122313) (lf 11544002604) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 1794243) (lf 16980484331)) (node (node (lf 3025491222364862709779) (lf 12214460470) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1062946280693858444) (lf 119311307415701) (lf 1859795)) (node (node (lf 18143619768341) (lf 139652204838996) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680295) (lf 68725718605909) (lf 1148555360443678942)) (node (lf 123705863938201) (lf 46734412161093) (lf 9003074085041039229092) (lf 3342687))) (node (node (node (lf 110512261177481) (lf 94569274638376) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 15906480269) (lf 69826438324327)) (node (node (lf 46732801122309) (lf 123157785346106) (lf 46732801122309) (lf 46732801122309)) (lf 97318524526761) (lf 9076798002144061571270) (lf 7986798679)) (node (lf 1270064574955216914) (lf 101717107974313) (lf 140202833862815) (lf 3211529)) (node (lf 11476983971) (lf 125907571875973) (lf 9076870068535266394278) (lf 11543085063)))) (node (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (lf 55528357404677) (lf 3837319124235667931144) (lf 15638257833)) (node (node (lf 1302673) (lf 13087637548) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 14027432081) (lf 15906513073)) (node (node (lf 7822122132367603810436) (lf 16913031292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 5973385241) (lf 16980599003)) (node (lf 86321998758028) (lf 68723570860085) (lf 6913040483) (lf 3211559))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 745549) (lf 15772442795)) (node (node (lf 14026940557) (lf 12080242740) (lf 14026940557) (lf 14026940557)) (lf 1053944579064430763) (lf 14430134419) (lf 2023669)) (node (node (lf 100615985504407) (lf 15301640271) (lf 100615985504407) (lf 100615985504407)) (lf 270245118056103956) (lf 1008925627905540248) (lf 16980590828)) (node (lf 999887088878043286) (lf 12349472928) (lf 59930162274341) (lf 3342663))) (node (node (node (lf 22541666230281) (lf 1278019) (lf 22541666230281) (lf 22541666230281)) (lf 88859811084653856798556166) (lf 1679437) (lf 16980484325)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 9002984002601856041108) (lf 16980549861)) (node (node (lf 396330512580509704) (lf 138552827412566) (lf 396330512580509704) (lf 396330512580509704)) (lf 279253416822489110) (lf 12839366271999406669900) (lf 1024097)) (node (lf 10805780625) (lf 55531042086981) (lf 9003074085041038983332) (lf 3244399))) (node (node (node (lf 7379454313395251101828) (lf 11274838056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1384489) (lf 778319) (lf 17114718443)) (node (node (lf 99516071190675) (lf 139650460008506) (lf 99516071190675) (lf 99516071190675)) (lf 1450159) (lf 9076798002144061472918) (lf 17114783959)) (node (lf 120407194837147) (lf 101717107875993) (lf 8265145767599913156766) (lf 3211535)) (node (lf 8338730055520019054755) (lf 7822338331541218279556) (lf 9076870067985174806694) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 88255274414894044026257412) (lf 119311039013063) (lf 128108474212521)) (node (node (lf 1433759) (lf 116559775957036) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 15101206673) (lf 130857454665904)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 123709622509781) (lf 17114816699)) (node (lf 4228128799) (lf 1423205656064114732) (lf 6913024035) (lf 3309873))) (node (node (node (lf 73735) (lf 116558433779736) (lf 73735) (lf 73735)) (lf 125906229436549) (lf 876611) (lf 59930565189677)) (node (node (lf 11879587985) (lf 123157382692916) (lf 11879587985) (lf 11879587985)) (lf 59927477755949) (lf 46734814781461) (lf 2007219)) (node (node (lf 118208171532435) (lf 16913129596) (lf 118208171532435) (lf 118208171532435)) (lf 134702591025301) (lf 6376087579) (lf 69826438225983)) (node (lf 1297089471455674384) (lf 581699) (lf 486444291670442020) (lf 3260747))) (node (node (node (lf 79790579942186610048679940) (lf 1695900) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100617059377319) (lf 6241755205) (lf 16980484269)) (node (node (lf 7748434236364146507923) (lf 139650191573046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 47834326425623) (lf 16443547829)) (node (node (lf 119309428007061) (lf 138553498501216) (lf 119309428007061) (lf 119309428007061)) (lf 531458844581478422) (lf 53332690001951) (lf 3227907)) (node (lf 8264866511433774596240) (lf 97926681079912863791333380) (lf 4353927054535982596134) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 13892911144) (lf 112710479126669) (lf 112710479126669)) (lf 468396903785332744) (lf 1827023) (lf 17114718383)) (node (node (lf 117110136283283) (lf 1597519) (lf 117110136283283) (lf 117110136283283)) (lf 1450157) (lf 5973401685) (lf 16577650871)) (node (lf 102815008776339) (lf 12416524441) (lf 53332690051105) (lf 3326223)) (node (lf 55528088969251) (lf 56630687899719) (lf 57731273498665) (lf 1597447))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1105999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391493) (lf 7896134315035445444742) (lf 7047258153)) (node (node (lf 918828892453707908) (lf 126455112319016) (lf 918828892453707908) (lf 918828892453707908)) (lf 128105521160359) (lf 53331750363153) (lf 16040960233)) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (lf 3691421747) (lf 48934106505241) (lf 8523833451)) (node (lf 981886983952621714) (lf 4501275802401721630746) (lf 123709958062288) (lf 3277079))) (node (node (node (lf 4630814725) (lf 10470227992) (lf 4630814725) (lf 4630814725)) (lf 125905692565667) (lf 128107668971721) (lf 7315742819)) (node (node (lf 3288473609) (lf 138550008840236) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 5704933395) (lf 974899)) (node (node (lf 47832447000599) (lf 138551887888456) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 119311441666201) (lf 68727732019293)) (node (lf 6375858207) (lf 69823216672799) (lf 15504007331) (lf 3277119))) (node (node (node (lf 1237127) (lf 138548666662936) (lf 1237127) (lf 1237127)) (lf 56627600613411) (lf 1925325) (lf 68726792233005)) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (lf 792728653582860428) (lf 414379549934518292) (lf 2056419)) (node (node (lf 7896026205551489900678) (lf 125358553464916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1098977826827436180) (lf 16846119067) (lf 140204511772894)) (node (lf 15100813471) (lf 1728707) (lf 128108474179749) (lf 3277149))) (node (node (node (lf 110512261111941) (lf 15436316774) (lf 110512261111941) (lf 110512261111941)) (lf 127005875298467) (lf 14027432077) (lf 139104127393965)) (node (node (lf 29138736029701) (lf 13893058618) (lf 29138736029701) (lf 29138736029701)) (lf 26941189365801) (lf 4353854987594686316566) (lf 974935)) (node (node (lf 7969822190145161576584) (lf 138553901154406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1107986675685179542) (lf 123710025195679) (lf 3326211)) (node (lf 3615787041520735256611) (lf 112713432342661) (lf 135805726941383) (lf 1278087)))) (node (node (node (node (lf 1597573) (lf 14362001415) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 40136939708425) (lf 128108608659657)) (node (node (lf 647215) (lf 100067101294636) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 114912724066449) (lf 16040927409)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 53332287332377) (lf 8255135803)) (node (lf 720662262378037388) (lf 137451504222362) (lf 1013431976446263456) (lf 3178785))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 8560262142083443769480) (lf 16846266603)) (node (node (lf 5436219409) (lf 12080144436) (lf 5436219409) (lf 5436219409)) (lf 129205167055019) (lf 14698586323) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 14362001487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 32988906012708) (lf 123709622395033) (lf 139105000128748)) (node (lf 10671579287) (lf 1507504) (lf 59930162520133) (lf 3211591))) (node (node (node (lf 22541666164741) (lf 12080873524) (lf 22541666164741) (lf 22541666164741)) (lf 56628540137507) (lf 1925315) (lf 15906726061)) (node (node (lf 10134659219) (lf 13893025846) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 1098997070630109380) (lf 1859763)) (node (node (lf 13745439023113) (lf 123159664394326) (lf 13745439023113) (lf 13745439023113)) (lf 34638307680279) (lf 53332555767885) (lf 1040509)) (node (lf 10805813393) (lf 55530505183301) (lf 8707908163813707907236) (lf 3178861))) (node (node (node (lf 110512261243017) (lf 98967321215016) (lf 110512261243017) (lf 110512261243017)) (lf 8486322021408760414342) (lf 1062963875027648652) (lf 13503516619794991923246)) (node (node (lf 10182836929063844724740) (lf 125356808634426) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 11879702701) (lf 8191327264458147414166) (lf 7986798647)) (node (lf 1270064576834289691) (lf 101717107974297) (lf 140202699612375) (lf 3227913)) (node (lf 12013854883) (lf 125908377247941) (lf 8781695141208057757862) (lf 11543830572)))) (node (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 3837319128084159971336) (lf 128108608430249)) (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 15101206729) (lf 130857723298000)) (node (node (lf 7822230220957885309074) (lf 17046683715) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12282405043) (lf 6510288969) (lf 16980598971)) (node (lf 87971467526284) (lf 68723570860077) (lf 7181475939) (lf 3244331))) (node (node (node (lf 13221666949) (lf 109961363914776) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 876621) (lf 9224444023324234498218)) (node (node (lf 10805715081) (lf 13893009460) (lf 10805715081) (lf 10805715081)) (lf 1417261) (lf 14698569875) (lf 2056437)) (node (node (lf 118208171548823) (lf 15302516836) (lf 118208171548823) (lf 118208171548823)) (lf 32988905898004) (lf 1008925627771322520) (lf 139105000128748)) (node (lf 1318945) (lf 12349472928) (lf 486445941139456068) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 1597596) (lf 40133852274697) (lf 40133852274697)) (lf 88859811120685952352403462) (lf 5436448837) (lf 15906676941)) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 1098995421161226388) (lf 16980549845)) (node (node (lf 396334361072549896) (lf 139652339056726) (lf 396334361072549896) (lf 396334361072549896)) (lf 531458844581576742) (lf 12839492374438441861196) (lf 3162371)) (node (lf 123705863905425) (lf 46734412128261) (lf 1892455) (lf 3285391))) (node (node (node (lf 7379454317793297612932) (lf 13087604776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 22542605918217) (lf 909391) (lf 16040943791)) (node (node (lf 117108257235091) (lf 13422362691) (lf 117108257235091) (lf 117108257235091)) (lf 11879686313) (lf 9076798001593970114710) (lf 17114783927)) (node (lf 102814874558611) (lf 12416622761) (lf 9371954918371161129118) (lf 3244303)) (node (lf 1351717) (lf 8412634141899923931268) (lf 1908841) (lf 12214919222)))) (node (node (node (node (lf 1409359877) (lf 16912449543) (lf 1409359877) (lf 1409359877)) (lf 95119098552483) (lf 128107668906183) (lf 15638012073)) (node (node (lf 927837191354318982) (lf 117659287601196) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736881380318601250) (lf 8265082710607389065360) (lf 129757943038128)) (node (node (lf 30238247673875) (lf 117661166649416) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 119311441764553) (lf 16846250171)) (node (lf 6375612447) (lf 34638576148527) (lf 15504023779) (lf 3178813))) (node (node (node (lf 188423) (lf 117657945423896) (lf 188423) (lf 188423)) (lf 6641602578041397330052) (lf 876635) (lf 68726792478765)) (node (node (lf 14027071633) (lf 125356405981236) (lf 14027071633) (lf 14027071633)) (lf 59927477723173) (lf 51132995510293) (lf 2056439)) (node (node (lf 118209782145171) (lf 17046683727) (lf 118209782145171) (lf 118209782145171)) (lf 828761849185206420) (lf 14967070931) (lf 4686022498755334094910)) (node (lf 10805829789) (lf 680003) (lf 486445941139210276) (lf 3293515))) (node (node (node (lf 79791760533807327459983364) (lf 14228357204) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005338443943) (lf 7315497029) (lf 15906480301)) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 4353854988144777773126) (lf 16443416757)) (node (node (lf 6789122479188201341064) (lf 139653010145376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828762948696850582) (lf 69825364451415) (lf 3252619)) (node (lf 1335331) (lf 97926681115941660810297348) (lf 4353900032388126785574) (lf 3219847))) (node (node (node (lf 95118293049477) (lf 116559507521576) (lf 95118293049477) (lf 95118293049477)) (lf 468400752277372936) (lf 1958095) (lf 140203773485287)) (node (node (lf 86321931657349) (lf 14227767363) (lf 86321931657349) (lf 86321931657349)) (lf 11879653521) (lf 48934106603545) (lf 8523849851)) (node (lf 120409073901723) (lf 833265998702641304) (lf 3579091739248066953248) (lf 3178773)) (node (lf 29140078338083) (lf 98530627489893313900199942) (lf 7047274569) (lf 1105987))))) (node (node (node (node (node (lf 1106053) (lf 1695879) (lf 1106053) (lf 1106053)) (lf 55528357437477) (lf 8486430125394151096454) (lf 57731139051561)) (node (node (lf 253969) (lf 138549740404776) (lf 253969) (lf 253969)) (lf 128105521160357) (lf 12396644407632502292496) (lf 16040960209)) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 5973401625) (lf 8523833435)) (node (lf 88521223397525) (lf 102816283967642) (lf 1013431976446263456) (lf 3162395))) (node (node (node (lf 10000343173) (lf 92369177608216) (lf 10000343173) (lf 10000343173)) (lf 125906229436579) (lf 8560262142083443769540) (lf 7449960547)) (node (node (lf 5435957257) (lf 139649520484396) (lf 5435957257) (lf 5435957257)) (lf 129204227498147) (lf 6107619411) (lf 1007715)) (node (node (lf 47832446984211) (lf 139651399532616) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 123709622493385) (lf 8389369917)) (node (lf 10805829787) (lf 11732696719070832476190) (lf 15772442787) (lf 3350935))) (node (node (node (lf 1368199) (lf 139648178307096) (lf 1368199) (lf 1368199)) (lf 30239724216359) (lf 1794255) (lf 13429720636300764741676)) (node (node (lf 1812111379) (lf 13087719478) (lf 1812111379) (lf 1812111379)) (lf 1062946280693907620) (lf 119311307530437) (lf 2056403)) (node (node (lf 7896026205551422750854) (lf 126458065109076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1098979476296204436) (lf 1126021967331868826) (lf 140204511707358)) (node (lf 88521223381137) (lf 1859779) (lf 130307497435301) (lf 3244383))) (node (node (node (lf 92919001391241) (lf 16912711804) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 46730922074117) (lf 116560715481146) (lf 46730922074117) (lf 46730922074117)) (lf 26941055115281) (lf 119311441748167) (lf 974903)) (node (node (lf 7969822190145161560200) (lf 139653412798566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1107986125593821334) (lf 140202833862871) (lf 3350935)) (node (lf 11208532131) (lf 125908377215173) (lf 135805726941351) (lf 11274616839)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 3837319128084159971396) (lf 128108608659625)) (node (node (lf 9961593105864873607174) (lf 102266124582956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 15101206733) (lf 16040730801)) (node (node (lf 117110136283269) (lf 15436636262) (lf 117110136283269) (lf 117110136283269)) (lf 3691405347) (lf 5973385289) (lf 17114833147)) (node (lf 87971467575444) (lf 1126002723126591642) (lf 123709555343520) (lf 3178789))) (node (node (node (lf 11074117765) (lf 102264782405656) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 9731940489) (lf 13087703092) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 14295916691) (lf 679987)) (node (node (lf 100615582834835) (lf 15033172047) (lf 100615582834835) (lf 100615582834835)) (lf 32988906012692) (lf 1008925627905638552) (lf 139105000128748)) (node (lf 14966579355) (lf 1507488) (lf 59930162520101) (lf 3227975))) (node (node (node (lf 40133852209157) (lf 12215091254) (lf 40133852209157) (lf 40133852209157)) (lf 56628540203047) (lf 1925339) (lf 139104127639781)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 972894631594852500) (lf 1728691)) (node (node (lf 18143619751945) (lf 125358687682646) (lf 18143619751945) (lf 18143619751945)) (lf 30239992635415) (lf 68725987057749) (lf 8523849825)) (node (lf 123705863938193) (lf 55531042054213) (lf 9003056068993060733092) (lf 3162479))) (node (node (node (lf 6198790635083801870468) (lf 100066832859176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707362447494) (lf 663631) (lf 13503584176538449985582)) (node (node (lf 10182981044251920580612) (lf 126456320278586) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11879702697) (lf 9076798002144061571222) (lf 7986667575)) (node (lf 87421711769747) (lf 12416639145) (lf 140202699612319) (lf 3326217)) (node (lf 15235080355) (lf 125908377182341) (lf 9076843046387410583718) (lf 12080021511)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (lf 88253503491431971867082756) (lf 3837319128084159954952) (lf 15638241481)) (node (node (lf 1302663) (lf 11543371820) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 123709085524113) (lf 130857723297968)) (node (node (lf 7822230218758660702340) (lf 17047249022) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550840499) (lf 6510288921) (lf 17114816747)) (node (lf 1302559) (lf 68723570810925) (lf 6778806307) (lf 3309867))) (node (node (node (lf 13221798021) (lf 10201194520) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 745551) (lf 1941613)) (node (node (lf 11879456905) (lf 116560312827956) (lf 11879456905) (lf 11879456905)) (lf 59926403964965) (lf 1744981) (lf 2007267)) (node (node (lf 118209782161559) (lf 15435874383) (lf 118209782161559) (lf 118209782161559)) (lf 101716973740181) (lf 1794139) (lf 16980541676)) (node (lf 53328528793625) (lf 1597507) (lf 486445941139456036) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 13423050824) (lf 40134926016521) (lf 40134926016521)) (lf 96218610196643) (lf 6241787981) (lf 15906676909)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 1098997070629994644) (lf 16980549813)) (node (node (lf 396334361072533512) (lf 125359358771296) (lf 396334361072533512) (lf 396334361072533512)) (lf 531458844581576726) (lf 1826911) (lf 3187075)) (node (lf 15100813465) (lf 55531042021381) (lf 61029808365639) (lf 3309935))) (node (node (node (lf 95117487743109) (lf 109962437656616) (lf 95117487743109) (lf 95117487743109)) (lf 26940786647049) (lf 1712335) (lf 17114718439)) (node (node (lf 99516339626131) (lf 13423370312) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 1777753) (lf 16577781975)) (node (lf 120407060603027) (lf 12416622745) (lf 9371950412022486253726) (lf 3260687)) (node (lf 24741763391523) (lf 8412670172895966150788) (lf 7047274597) (lf 12482723847)))) (node (node (node (node (lf 2483101701) (lf 16912539772) (lf 2483101701) (lf 2483101701)) (lf 99517145063587) (lf 119310502125705) (lf 1049465172316979368)) (node (node (lf 1187857) (lf 123156845821996) (lf 1187857) (lf 1187857)) (lf 96218878664867) (lf 1728595) (lf 1007735)) (node (node (lf 47830433718291) (lf 123158724870216) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 119311441764505) (lf 16846119099)) (node (lf 4228112411) (lf 34638576148511) (lf 15772459235) (lf 3244349))) (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 14027202705) (lf 126455917625396) (lf 14027202705) (lf 14027202705)) (lf 3984712917445207425036) (lf 414379549934633028) (lf 2023651)) (node (node (lf 118209782210711) (lf 17047347326) (lf 118209782210711) (lf 118209782210711)) (lf 1098979476296319140) (lf 16846151899) (lf 140204578824415)) (node (lf 123705863954589) (lf 811075) (lf 128108474425541) (lf 3342667))) (node (node (node (lf 79791760605864921497911300) (lf 14362574934) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875314855) (lf 7315628109) (lf 139104127590605)) (node (node (lf 29138736029715) (lf 13087752250) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 4353854988144777773078) (lf 2023543)) (node (node (lf 7969714099905612644488) (lf 126459138850916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1107986675685277862) (lf 105785658228184424664121374) (lf 3260675)) (node (lf 2617548835) (lf 97926681115943859833552900) (lf 4353927054535982366758) (lf 10200743943))) (node (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (lf 468400752277356552) (lf 1712209) (lf 140203773485231)) (node (node (lf 99516339658901) (lf 14228676692) (lf 99516339658901) (lf 99516339658901)) (lf 1450153) (lf 53332287348809) (lf 8389615723)) (node (lf 120409073868947) (lf 1531963) (lf 123710025179345) (lf 3277077)) (node (lf 55528357404707) (lf 98531217785703672605851654) (lf 7047274537) (lf 1597575))))) (node (node (node (node (node (lf 1204357) (lf 14227767303) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 8486466157489704943750) (lf 7047028777)) (node (node (lf 647185) (lf 139649252048936) (lf 647185) (lf 647185)) (lf 8560118009301034123428) (lf 123709085556937) (lf 16040960177)) (node (node (lf 99516339626117) (lf 15301640259) (lf 99516339626117) (lf 99516339626117)) (lf 3557187619) (lf 53332287332425) (lf 8523833403)) (node (lf 88521223397517) (lf 137451504287914) (lf 123709958062240) (lf 3244315))) (node (node (node (lf 11074084997) (lf 94568200896536) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 8560226109437932765320) (lf 7449960491)) (node (node (lf 3288604689) (lf 100067638165556) (lf 3288604689) (lf 3288604689)) (lf 129205167038635) (lf 5839151123) (lf 1007699)) (node (node (lf 47832447049751) (lf 14227767375) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834773) (lf 123709622493337) (lf 68726792364093)) (node (lf 10805829783) (lf 12416589985) (lf 8634112179769926238370) (lf 3178821))) (node (node (node (lf 1630343) (lf 11275567144) (lf 1630343) (lf 1630343)) (lf 56628003282983) (lf 1925327) (lf 15906726117)) (node (node (lf 5570224147) (lf 109963377180726) (lf 5570224147) (lf 5570224147)) (lf 1062946280693907596) (lf 117112149942421) (lf 2056371)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 53332555817045) (lf 140204243271902)) (node (lf 10805813401) (lf 1613893) (lf 9003074085041039229124) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 17046929534) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 13758931085) (lf 1957999)) (node (node (lf 46732801155093) (lf 117660227125306) (lf 46732801155093) (lf 46732801155093)) (lf 1369121227842879504) (lf 122610110881991) (lf 8523800631)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (lf 12416639157) (lf 123710025162911) (lf 3178761)) (node (lf 11476967587) (lf 117111478853765) (lf 9076870068535266394310) (lf 11275395112)))) (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 3246987285079943315464) (lf 15638257865)) (node (node (lf 1187975) (lf 11543273516) (lf 1187975) (lf 1187975)) (lf 8560118009301034107016) (lf 123709085556881) (lf 15906709681)) (node (node (lf 6641530511650192507012) (lf 16912449603) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405331) (lf 48933972287513) (lf 16980599019)) (node (lf 87971467575436) (lf 33539064504365) (lf 1859683) (lf 3227941))) (node (node (node (lf 13221601413) (lf 10201096216) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 647245) (lf 16040943787)) (node (node (lf 10805715085) (lf 109963242962996) (lf 10805715085) (lf 10805715085)) (lf 1053937981860438178) (lf 14698602707) (lf 549504032302579762)) (node (node (lf 118207768879251) (lf 15034081376) (lf 118207768879251) (lf 118207768879251)) (lf 29140413874196) (lf 977398781112287384) (lf 16980590836)) (node (lf 14966579351) (lf 1441952) (lf 55531981545509) (lf 3260743))) (node (node (node (lf 40134925950981) (lf 12483526714) (lf 40134925950981) (lf 40134925950981)) (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 130307900350637)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 1098997070630109332) (lf 9224480056518695862450)) (node (node (lf 396334361072549908) (lf 126458199326806) (lf 396334361072549908) (lf 396334361072549908)) (lf 34638307581975) (lf 68725718556749) (lf 1040481)) (node (lf 15100813469) (lf 55530236715013) (lf 9003074083391570215076) (lf 3211631))) (node (node (node (lf 7379382255801213173892) (lf 102265856147496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707295297670) (lf 647239) (lf 16040943847)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 9076770979996205891734) (lf 17114783975)) (node (lf 102815008792731) (lf 12416639129) (lf 140202699579551) (lf 3162383)) (node (lf 15235113123) (lf 8412670172896167502018) (lf 9076870068535266164902) (lf 12080701492)))) (node (node (node (node (lf 873787397950718084) (lf 15435874311) (lf 873787397950718084) (lf 873787397950718084)) (lf 88255274378863047984037892) (lf 114912455614661) (lf 15638241449)) (node (node (lf 1433735) (lf 13892943916) (lf 1433735) (lf 1433735)) (lf 58827831877675) (lf 14027399313) (lf 130857723101360)) (node (node (lf 7822230220957885309060) (lf 13422420040) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170915) (lf 5973286937) (lf 17114816731)) (node (lf 2214846487) (lf 1423171021246464044) (lf 7181492323) (lf 3211569))) (node (node (node (lf 1105927) (lf 13892780056) (lf 1105927) (lf 1105927)) (lf 125905692565637) (lf 876623) (lf 68726792478821)) (node (node (lf 14026940553) (lf 117659824472116) (lf 14026940553) (lf 14026940553)) (lf 33538393350181) (lf 51132995624981) (lf 2007251)) (node (node (lf 100615985488019) (lf 16912449615) (lf 100615985488019) (lf 100615985488019)) (lf 101716973625493) (lf 6376104027) (lf 69827243663423)) (node (lf 53328528744465) (lf 565315) (lf 468429893160960036) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 1278031) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774371) (lf 7315529805) (lf 16980484301)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 1761367) (lf 16443547861)) (node (node (lf 88520954929301) (lf 126458870415456) (lf 88520954929301) (lf 88520954929301)) (lf 531454995955236886) (lf 53332690034775) (lf 3195139)) (node (lf 15100813457) (lf 97926090784102505085681668) (lf 4353927054535982596166) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 11274936360) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277372964) (lf 1695943) (lf 16040911023)) (node (node (lf 117108525670547) (lf 647235) (lf 117108525670547) (lf 117108525670547)) (lf 11879686289) (lf 48934106603593) (lf 16577781943)) (node (lf 120409073885339) (lf 101716973658265) (lf 1843297) (lf 3293455)) (node (lf 29139809902627) (lf 1630279) (lf 57731273498697) (lf 12483354682)))) (node (node (node (node (lf 2483200005) (lf 17046683655) (lf 2483200005) (lf 2483200005)) (lf 125905424130211) (lf 114912455598217) (lf 1925227)) (node (node (lf 1140957193) (lf 125355869110316) (lf 1140957193) (lf 1140957193)) (lf 102816082665643) (lf 5839167571) (lf 974947)) (node (node (lf 30238650343447) (lf 125357748158536) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 123709622509769) (lf 2072701)) (node (lf 4228112407) (lf 69823216705591) (lf 15369789603) (lf 3211583))) (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (lf 1368103) (lf 1695949) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292621) (lf 414379549934632980) (lf 2023635)) (node (node (lf 6715326495144419672198) (lf 117661971955796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1098979476296319124) (lf 14967070875) (lf 1148555360443678942)) (node (lf 10805829785) (lf 1614019) (lf 130307766132933) (lf 3178833))) (node (node (node (lf 110510650499205) (lf 15033663584) (lf 110510650499205) (lf 110510650499205)) (lf 100617059360931) (lf 14027432133) (lf 139104127590573)) (node (node (lf 46730922074131) (lf 109963645616186) (lf 46730922074131) (lf 46730922074131)) (lf 1071953480082866342) (lf 4353827965996922093590) (lf 1040503)) (node (node (lf 7969822190145161576596) (lf 138553766936676) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1107986675685277846) (lf 123710025195735) (lf 3285391)) (node (lf 6644080675) (lf 117111747322053) (lf 131407277777063) (lf 10201653272))) (node (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 101716168335525) (lf 53331750395977) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 14362001475) (lf 117108525703317) (lf 117108525703317)) (lf 1450129) (lf 6510288983) (lf 8389615707)) (node (lf 837756402579759250) (lf 4501284810151336230954) (lf 123710025179297) (lf 3211543)) (node (lf 55528894275619) (lf 98531217821735768159698950) (lf 57731273269289) (lf 13422878792))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25024b4c3e50995 0x20ea4b5c93f09fe 0x24724b6c4ff0a2a 0x246a4b7c94b0a02) (w 0x25be4b784ff0a26 0x25c626e86ad06a9 0x9242ec86ab06a5 0x112e225801692e7)) (q (w 0xeba4bac1e7055e 0x6f404d4977839e 0x1c5c22741bd839a 0x1d4449149798e2a) (w 0x25f61bc83b292f7 0x1d8e00187650ec5 0x10f43ac87d70f6d 0x1ac4397497f8006))) (q (q (w 0x260e328872a9303 0x1d624c2c3030659 0x1d6e00187598eb6 0x2343ab87db0ee1) (w 0x4411e49878006 0x8142da4989800e 0x16224c6c5911317 0xc14196498f8932)) (q (w 0x264e104832a9323 0x25ca4cac6550b91 0x8d42e449738dd6 0x9241a949978caa) (w 0x266e31a87289333 0x26760e181d70135 0x9ba4cfc2f9075d 0x83c19549a183d2)))) (q (q (q (w 0xcaa4d2c3951347 0x1d943bc49a78402 0x1de63d88765811a 0xd5a059c0b30765) (w 0x26a637585d90d56 0xe224d5c10b0685 0x1f643b349ad82de 0x1d9e046805d0ede)) (q (w 0x26be17e81bf0761 0x26c613b81f30b91 0x26ce170868b0d0e 0x133a4dac5fd1241) (w 0x26e607989b7895a 0x246a4ddc4a909d1 0x9242ec49bd8a0a 0x6ac069813e937f))) (q (q (w 0x270e38986ce9383 0x271618c80f9067d 0x1cb24e3c4a909dd 0x13142e649c98e1a) (w 0x1f6c3da44c58d92 0x272e046843d0ee2 0x251a4e6c1ad0301 0x22ea4e7c6d50db6)) (q (w 0xbf434a49d18c2a 0x23743fb801693a7 0x275e25680d893ab 0x26a4ecc0f3002d) (w 0x132a4edc8091252 0x124c21549dd8d92 0x23f647e801693bf 0xcfa4f0c227113d))))) (q (q (q (q (w 0x279618c89e381e2 0x17b24f3c6d5067d 0x1bc427649e98802 0x27b6249869a93d7) (w 0x13024f7c65505f2 0x27ce27c89f1893e 0x1b242cf89d909a1 0x7540ae49d98dae)) (q (w 0x27de25584ce93eb 0xcf24fcc3170679 0xbb404d49fb843a 0xbb412c828c93fb) (w 0xd6c360836293ff 0xcba500c25906c7 0xf042144a038606 0x1d02502c017077e))) (q (q (w 0x17d42db4a078de6 0x9541444a098b22 0x283610d82e91417 0x283e36b83e50b99) (w 0x13ba508c6bb0711 0x1eba509c4010dea 0x19d43a047af8fa6 0x285e33c809a942b)) (q (w 0x1caa50cc6d50679 0x1bcc1af4a1b88ca 0x287e31a872a943b 0xcf2510c6510b91) (w 0x166c2e34a238442 0x289e177828c944b 0xa3a514c2a30589 0x1632515c28d03ca)))) (q (q (q (w 0x724516c4930a56 0x28c6369872e945f 0x1632519c711089d 0x1b242674a35890e) (w 0x28e60d28388946f 0x28ee389871912cd 0x3fc36984a9099d 0x28fe151838c947b)) (q (w 0x13b2520c54d0985 0x1bc43a14a438d8a 0xbf41d44a458aca 0x230c1c7888a948f) (w 0x1ed63da843c9493 0xd7a525c59f0b91 0xf942e34a4d8df2 0x29460e783b0949f))) (q (q (w 0x26a529c29f070d 0x1cd24d6ca53135a 0xd52398c7310d66 0x1a6252ac6e7073e) (w 0xdfa52bc67905de 0x1ab426047078e0e 0x39c287832d14b3 0x1044052840c94b7)) (q (w 0x297624f84dc814b 0x297e0d6853f0ae5 0x298631086250b65 0x28ce32486571465) (w 0xcc2531c7310e5e 0x1d5a198c3050722 0x16442da4a658fb6 0x1d543d9843c94cf)))))) (q (q (q (q (q (w 0x2e416b809a8eab 0xbfc178809a85af 0x28563868a1494d3 0x179c535c6c30e81) (w 0x29be08184d094db 0x29c6323859d0b8d 0x1a4a539c1d50b19 0x75c50b4a758c92)) (q (w 0x1b444c14a178386 0x29a42b487469307 0x29de33a86ef0d32 0x29e62b3813309d9) (w 0x1b5c11883ed0b99 0xf9430585cc94f7 0xfac2654a7d8b36 0x1d4c3ec877a94ff))) (q (q (w 0x26a076c00301da 0x1f4c3d1477b8172 0xbec4be47a38eea 0xe541954a8183a2) (w 0x2a1618d83889507 0x29a2543c0e70665 0x1c643a183b10ad2 0x217c0ea836f0de6)) (q (w 0x1f8c3a5875110ce 0x17fc13c4a8990b2 0x92413b4a8b8492 0x131c1f84a8d8bf2) (w 0xec01e8356898f 0xcec35c8344951f 0xd1630682868677 0x17b24ccc6eb1331)))) (q (q (q (w 0x166c37a84010c16 0xe3c18289a69523 0x2a561f485cc9527 0x2a5e36886c30e55) (w 0x2a6602b851702a1 0x2a6e1ef851b0995 0xd4a54ec6c50d66 0xb2254fc2450736)) (q (w 0x1d7c3dc4aa180fe 0x1ee63e1875f887a 0x173a551c20304f9 0x11a40c94aa587d6) (w 0x28ca553c1c70e62 0x1cd43868915127a 0x39c19747358d66 0x2aa607384c09467))) (q (q (w 0x1722555c07f0325 0x60c0c64aad8c1a 0x2ac63708964955f 0x143c559c05702a9) (w 0x2ade09a835e956b 0x27c255cc3cd0985 0x141c55c4abb879a 0x16dc35484c09573)) (q (w 0x15e62bc814e957b 0x16ca55fc13509dd 0x127c25e4ac18b22 0x1ede3db843c9587) (w 0x1722562c6e511b1 0x8d41a14ac78c12 0x8bc1b9833c9593 0xf8430a85c69597))))) (q (q (q (q (w 0x2b3e24f84be959b 0x60a568c25d06b9 0x117c2654ad3835a 0x1acc2938ad58b1a) (w 0x1acc56a4ad78d8a 0x42c19f4ad58d8a 0x2b6e06d832c95b3 0x175a56bc1d515ad)) (q (w 0x1dc40464add8b22 0xbdc175809a8ee3 0x2b861fc85da95bf 0x2b8e09186ed06a9) (w 0x2b9619786ad097d 0x2642560c3cd1581 0x8245014ae78722 0x47c08d898695d3))) (q (q (w 0x2bb61818a8295d7 0x12fa565c6d91595 0x153425f4aef8d4e 0x165c2cc897e95e3) (w 0x2bd635d835c95e7 0x133626686b709a9 0x1b6c1a086cd09a1 0x1344366834289ab)) (q (w 0x1c6c5424af78db6 0x13b420e84f295f3 0x2bee2418412883b 0xd5a57ec6bf0995) (w 0xc541a14aff8606 0x1ef63de843c9603 0x14c2581c3730675 0x2c1626984cd0952)))) (q (q (q (w 0x13bc27884af0ae5 0x28061b68a008ae7 0x2c1e36286b70e5d 0x1b3a584c6c70e81) (w 0x179a585c6ef0b46 0x1daa586c6ef0cea 0x46c0a8476b8fae 0x2c461e384bc961f)) (q (w 0xa589c12302a1 0x136a58ac7d90ea6 0x17a258bc4a50aae 0x1ac435a825b0cee) (w 0x2c6e0b9818c9633 0x86e10d82a30585 0x1b3a317c62f055d 0x23744bc4b1d8df2))) (q (q (w 0x1fdc04d48dd8e32 0x2c7e1b68a4692f3 0x137a590c59b1619 0x1ad42e54b23893e) (w 0xde452345cb8ba2 0x1d1c35d87448ba3 0x1d1e17d89fc8e8b 0x8044fec3030655)) (q (w 0x2c9e2b48744964b 0x26d443a4b2994d2 0x181c2fd8882936b 0x80444049b5936a) (w 0x11e43a24b2b841e 0x1b7c5584b2d88f6 0x2cbe1b783ac9563 0x13b2598c6170b95))))))) (q (q (q (q (q (q (w 0x12e42db4b33825e 0x8241974b358d52 0xa961528632966f 0x13a259cc11906ad) (w 0x290c3a14b3b8802 0x290e37885650a3e 0x1a5a4c9c3031325 0xeba59ec6710c96)) (q (w 0x19d434c4b3f8366 0xefc1fa4b418c1e 0x2d0e17c83b287eb 0x233a5a2c30306a5) (w 0x252a467c6e30dca 0x26625a3c50909f2 0x82444f4b498606 0x1424288883c9697))) (q (q (w 0x2b1636f8ac4969b 0xe161c586c70709 0x1dd21c5c67514d9 0x1e8c04647758fa6) (w 0x1afc27847a3874a 0x19ec3a044eb89d6 0x195411585ca89e3 0x1dbc3ec878a94db)) (q (w 0x1434284891c8f17 0x1e2e3c5808c969f 0x172a5a8c6750d29 0x2b9c4744b538caa) (w 0xc84317874096ab 0x5bc1c283890d82 0x2d5e38c82f114d2 0xeca5accb350979)))) (q (q (q (w 0x39c4c24b5b86f6 0x2d7e1c8884e96bb 0x22925abcb57075d 0xa9c1c34b618e96) (w 0x2d9618d8b638e36 0x13aa4bcc8e312f1 0x19e434b4b67826a 0x2dae3a5886696d3)) (q (w 0x11441086f306c9 0x1b1c3a14b6d8086 0x1be409e835e96df 0x13e4288883a96e3) (w 0xc3ac878696e7 0x1c6c1c3416982d2 0x1e1e15183868eb3 0x16245bac68d0e89))) (q (q (w 0x147c2c14b778ad2 0xcba5bcc5650926 0x2df62da8b7b8d56 0x1ecc3ec87cb0c89) (w 0x1f643c64645887a 0x85e00182170ea6 0xb1a3a9c6ab0b69 0x1b0c2f447b38cb6)) (q (w 0x2dfe2cf81f08f97 0x16ea5c0c0e70659 0xf342064b83879a 0x2e1e1248278970b) (w 0xa5c4c3cd0821 0x96c16f47578eae 0x1af435885ce9717 0x2e3e0918356971b))))) (q (q (q (q (w 0x29960018a650efd 0x13723bac7750119 0x2e4e24f8b918246 0x2e5637a84010bcd) (w 0x237a5cbc5650b0d 0x17625ccc8ed0bf6 0x10c4e04b9b8b22 0x297e23c8a5e9383)) (q (w 0x1ca317c2db0c5d 0xf0420240738082 0x9ae022826a880b 0x100a340c47b0d01) (w 0xf0420344038782 0x15c623c8570880f 0x169a2bac4790ae9 0xefc1f945a7878a))) (q (q (w 0xfbe1df83ee87e7 0x9ba4b5cb4712d5 0x114133426f808a 0x9a6022826884cf) (w 0x2682136c04504d9 0x10c0a149a185b2 0x4fe021813e8287 0x5020a2c0430289)) (q (w 0x11d424d41418086 0x1be020806e8937 0x1c2036c04100d9 0xefc1f840718082) (w 0x271636d89c487e3 0xb5a53ec6d714f9 0x184458c42d788f6 0x265e36c899688f7)))) (q (q (q (w 0x4aa094c03b0251 0x11b4242412b8076 0xfee01f83fa890b 0xffa1fec03f07f9) (w 0xe402c43ff807e 0x16e01c805a80b3 0xf6a02ec03900b9 0xedc1eb43db876e)) (q (w 0xf761db83dc87af 0x19aa2aec4710ab9 0xedc1ec466b88e6 0x19b6239866c87b3) (w 0x93a128c03d04a1 0xf4129424f807a 0x27be30a89ee84a7 0x29524ffc36d13fd))) (q (q (w 0xc6c5294a558616 0x299e2fa8a669633 0x2c22263c3bf098d 0x7545164b098d82) (w 0x26be1bc89ae945b 0x1d9a5a3c4fb1725 0x17e44c647678072 0x27661e289d8931b)) (q (w 0x2b3a531c3bf14c5 0xef45794acf89f2 0x26b618d89ac95e7 0x2d5a575c03b15d5) (w 0x1d740014b57933e 0xe3b080028ebb 0x2323b0c7730119 0x1ddc046476f8ede)))))) (q (q (q (q (q (w 0x10f63dd843c811b 0x1f323b9c7d90f09 0x1f643b747778fb2 0x1d5e3ed87568edf) (w 0x1eb23c2c7db0f69 0x1f5c3c047ad8fae 0x1e3e3eb878e8f03 0xa3aec7d30eb9)) (q (w 0x1f1c04640038f8e 0x10f63e3843c811b 0x5a3b6c7a50ed9 0xefc00b43c5878a) (w 0xf0e1e18016877f 0x5a1dac3b5002d 0x112400b43c18782 0x1e963fc80168893))) (q (q (w 0x5a3dac8f9002d 0x224400b47bb91ea 0x1f3643980168f8f 0x5a3e9c915002d) (w 0x214c00b47d79212 0x1f6e48680168fb3 0x5a3fcc901002d 0x231400b4853915a)) (q (w 0x20c6418801690e7 0x5a448c911002d 0x4c2274017920a 0x2e005844e8027) (w 0x113a00ac015089d 0xee41fd444f8ffa 0xff61dc83fc87f7 0xfea1ffc3b907fd)))) (q (q (q (w 0x11bc1fe43fb88de 0xffe23783fe87fb 0x100a202c4770809 0x11dc203440388ee) (w 0x11de02289a0880f 0xf021dac7fb0769 0xdc3d243c1808e 0x1ed640187b48f4b)) (q (w 0x131a227c805089d 0x1ffc3dd44c78066 0x1f1e3f587c68f77 0x1f4a3e6c7e70f99) (w 0x20543eb47d39042 0x1f663f187d88faf 0x1fe23edc8190fb5 0x202447e47e3901a))) (q (q (w 0x1ff63f788528ff3 0x20c2402c7f310e5 0x207444848098fbe 0x5e40880169063) (w 0x134a429c6ed168d 0x1b341908873877e 0x4c3fc48918d72 0x5f60be8448915b)) (q (w 0x17ae2f586bd0bdd 0x2182462c30306a9 0x134a47ac8470412 0x134247cc6b90d9a) (w 0xe3247ec6b30d8a 0x5bc1c249018642 0x1b5c2e749058136 0x24363608a109213))))) (q (q (q (q (w 0x244617582f71209 0xe2248ac719070d 0x1f4a4d0c71d02fa 0x284636f8ab104c6) (w 0x134a5a3c46509a5 0x2d1c1638b9388ce 0xc1c184875a973b 0x5dc38e8a84973f)) (q (w 0x25a636b89689743 0x2e8e19183210891 0x2e9636b859d0d9d 0x13ac27686f50809) (w 0x14542898832974f 0x20f428b891c9753 0x145c41d4bab9752 0x26f44194bad8a02))) (q (q (w 0x145c49249bd975a 0x141441e4bad908a 0xe224b6c96d1296 0x2d8c0094baf8d66) (w 0x1d6400a4b638646 0xa8c1344bb18546 0xd7c35d86f7070e 0x25f21adc31b06b6)) (q (w 0x4c41ad4bb385e6 0x2ecc1d482eb15be 0x1ad451b4bb386de 0x2ed624c869a946f) (w 0x240c496880f130d 0x1acc36284ce976f 0x6ac06981449773 0x2554301887e9777)))) (q (q (q (w 0x1bbc33d85e6977b 0xd4c34e837e977f 0x1a7618582450526 0x9f25e0c6e706a5) (w 0x11941f84bc3840a 0xffa5e2c5cd0b92 0x9e23bcc46f0ef2 0x2baa5e3c24103ea)) (q (w 0xe6c34e4bc98482 0x214c2aa87428d3b 0x2f261228bc89797 0x1f62456c0151159) (w 0x27525e6c0150026 0x198c5e7c0150026 0x1cbc398870f0e22 0x54009880897a3))) (q (q (w 0x4c00a87c697a7 0x1c44331800a97ab 0x2f5e39787310e1e 0xe00187950531) (w 0xcfa14cc6051711 0x2f423cac31901ea 0xc5c4184b8997ae 0x288e18b8a2297a3)) (q (w 0x1ff25c4c8e31711 0x2f5e00a80130016 0x1cbc32486570e22 0x1f5a5ecc8b30e62) (w 0x2c5ea4bdb8026 0x2f7644b865717ab 0x326251811b0191 0x5525efc04b04f1)))))))) (q (q (q (q (q (q (q (w 0x1cc25f0c051036e 0x19643984be38c6a 0x2f3e0058bce97cb 0x2f9e30283cd1579) (w 0x9242fc85910bb5 0x1eb41fe4be98dd6 0x152c3de4beb8ec2 0xf342db4bed8a8e)) (q (w 0x2fc61e385b697df 0x201254ac2391529 0x232c00a800b0026 0x2fd61e6841497e7) (w 0x262a459c8b317ad 0x1c445f94bd78c6a 0x17e42da4bf78cae 0xe40a84bf98b22))) (q (q (w 0x123434d4bfb8076 0x2d2e1008b4a97fb 0xd925e6c00b1799 0x22b25ffc23f0232) (w 0x8fc2f448ad8016 0x30062da82770b1e 0x300e1f0860b0b8d 0x30162508547097d)) (q (w 0x1f32603c0090229 0x302600580150026 0x3022605c70f0e65 0xf543ab487990f2) (w 0x1e2c0dc4c098982 0x1e2e532812a8373 0x1302532c2e104ed 0x1e42606c3bb076e)))) (q (q (q (w 0x1f0c2a94c0f8eae 0x116426045538ebe 0x116c26147c3897e 0xf0c1e286ce9823) (w 0x305602581549827 0x305e1898367067d 0x54a135c26b05bd 0x176a60cc03b0072)) (q (w 0x15c13c4c1b8b32 0x227411a8954983b 0x9dc00e827a983f 0x154e3e185529843) (w 0x20dc387871117a5 0x308e0cf814e97a7 0x309618983670679 0x2df2613c1f90b69))) (q (q (w 0xe843b84c298412 0xc145c04c2b8746 0x30be17083ae985b 0x227a618c6d50e5d) (w 0x124c2c44c338ca2 0x30de3718a5c986b 0x2f6a61cc6511175 0x24cc32b80150016)) (q (w 0x2f6e24685889267 0x24ca61dc2e504f9 0x1c3c38889338ca2 0x30fe32b8730987b) (w 0x1c3c41b800b17a5 0x2f4e32b88378e22 0x20c2456c9291159 0x24e400a800b0026))))) (q (q (q (q (w 0xc4c1b3835c9253 0xd52620c6f31273 0x1fc2354c43873a 0x311e36c895e988b) (w 0x173a5fac05717e9 0x15942c44c498b3e 0x31361b383ac9897 0x313e0fa824104ed)) (q (w 0x31461d78b7714d1 0x313c3ad804b1545 0x313e25786ce9547 0x24c448388131395) (w 0x2fec60689ca98a7 0x30362ca8c2697f7 0x2012613ca8f0fe1 0x15c2094c558632))) (q (q (w 0x3d4083801698af 0x1ee42a84c5990be 0x1ee628b89188aa3 0x12f262dc0570821) (w 0x29c0aa4c5d8942 0x1e663cc82e698bf 0x31861ea820b1579 0x318e19d81f30b75)) (q (w 0x31963db85950eb5 0x319e33887150e7d 0x310a634c6a90bb5 0x2a7a621c30b023e) (w 0xb3c13b4a9f8616 0x128c3574c6b85a2 0x41c07a87f898db 0x31c6339869698df)))) (q (q (q (w 0x1302639c5931315 0x11f45fa4c758946 0x265e2cd899697eb 0x31de249851f0b19) (w 0x31e64ad892512a6 0x64a63dc0db13e5 0x105c3494c7d8102 0x3206233819298ff)) (q (w 0x2f3a641c6b70b8d 0x1d82642c6530c8e 0x2bc21cdc39d0736 0x1894357439d8a16) (w 0x27c627d89f0990f 0x322642a81070f75 0x322e42681071009 0x8d4646c2390f8d))) (q (q (w 0xcfc19d8319062e 0x32462738744991f 0x99a649c23516a5 0x18fc4c54c9585ba) (w 0x80c1728aea992f 0x2a2c5e3835704f6 0x15c2ff86eb0492 0x2c8433a8c909933)) (q (w 0x19f633e87409923 0x326e35a86c909a1 0x173264ec5651375 0x327e36b83e51936) (w 0x1d5a650c12306b1 0x261a651c30d061e 0xefa08ec121023a 0x7c2652c31d063e)))))) (q (q (q (q (q (w 0x129c4bf4ca7855a 0x18e46394ca9894a 0x32ae2b0858698e7 0xfca656c48d0b19) (w 0x32c62678caf8066 0x29e636686c114f1 0x4fa659c4930859 0x8242db4cb5834e)) (q (w 0x4425bdc20916f6 0x7a41574cb78062 0x32ee0b983889973 0xc843c34cbd8646) (w 0x32fe109832e8f0f 0x11aa65cc2d91971 0x1eac1fd446b8912 0xb743a04cc18eae))) (q (q (w 0x67c3c181289987 0x33161ab83530eba 0x1342663c3ed077d 0x8bc5814cc98a52) (w 0x333639a89829997 0x331a667c59b0bd9 0xd0426a8319062e 0x298c36185c6998f)) (q (w 0x1cba668c6510e5a 0xc42e64cd38e22 0x2dee0738b7a99ab 0x45a66bc249171d) (w 0x2f3a089c113000e 0x1cc4324865719a6 0x2e24446411791c6 0x334e3b187a89713)))) (q (q (q (w 0xfc266cc3f90bad 0x8245fc4cdb806a 0x33761f38a6e97f3 0x175a66fc5a10d9d) (w 0x12a42654ce18d52 0x339624f84da99c7 0x171a673c3c70b8d 0x89c50c4cdb99b6)) (q (w 0x15cc3668b7099d3 0x80413e457389de 0x6bc065813e99d7 0x17c2676c4ef09d2) (w 0x29ae377867514d6 0xc7437b826306c9 0x33c65b7835e99df 0xa2a679c23f0bb9))) (q (q (w 0xcfa67ac0250062 0x36c07388a90626 0x33e61e68b7a99ef 0x33c60d381a919e1) (w 0x1d1436381af1439 0x6be534868b0e82 0xcb267dc7530655 0x1d843ab8b9f01ba)) (q (w 0x31ac3364cfd8ee2 0x15642ab89ca99ff 0x340635f84d08aaf 0x340e2cd859f04dd) (w 0x2f3a682cca306ad 0x3943ab4d078cb6 0x342e0a88d0981be 0x2c8a686c0db02a9))))) (q (q (q (q (w 0x343e375812307f2 0x344631b81f912fd 0x1dc2689c6ad09bd 0x1ab42714d159946) (w 0xd5a271c12315c6 0x140c1fc84df0d5a 0x173268bc6eb0246 0x9cc0a84d1983e6)) (q (w 0x91412089869a37 0x54c0cc8ae2930f 0xfe42704d1d8246 0x348617a86949a3f) (w 0x18444758ac111d9 0x552691c5f30c2e 0x33dc0d783b10366 0x33de47187f70de6))) (q (q (w 0x285e1d88a170e89 0x239c13d856505c2 0x33dc4618d0f0492 0x1fdc476861d0db2) (w 0x143420485f311c6 0x23c4691886f00ae 0x33de3a888e90e96 0x1d444748a51109d)) (q (w 0x1fdc67b86751652 0x23a43a588f111c6 0x6bc1d84b298ea2 0xc0c0d988c30de6) (w 0x22a40738b81156a 0x1fdc691886f1652 0x2ad63a588f111c6 0x23a44bbc977109d)))) (q (q (q (w 0xf3452d4b298ea2 0x2ca41d38c5094b7 0x23a447187f7156a 0x2ad63a588f10ea2) (w 0x80444682f912ed 0x22a443783030656 0xdbc1ba83791186 0x25dc0ea83b292ef)) (q (w 0x1d444748ab5105a 0x29a43458b26956b 0x19e44ce8c349653 0x238c3fb874519ef) (w 0x91c105811c9a47 0x30dc2ec8c0d14ce 0xec404e8977105a 0x199c33c899d0136))) (q (q (w 0x17cc3fa88db11c2 0x1b843fb88e31652 0x341a08ec4f90b22 0x22324bbc8e3167a) (w 0x47434b8977192e 0x15a42b0856511ce 0x21bc2f98d230aaa 0x2d0447685910c36)) (q (w 0x237c30a88eb0926 0x1d2c4788b29156a 0x1fdc471875111d2 0x124c67b8698823b) (w 0x1d4447488e30fee 0x2ad608e874b11e2 0x1a6433c899d0b11 0x1d4447488e30fee))))))) (q (q (q (q (q (q (w 0x21ba67bc74b11e2 0x1774416824906f2 0x2e6446183f91a1e 0x1b7437988e711da) (w 0x1d0c52286670cea 0x123446e8a170e8a 0x2ad446f850d19ee 0x1d4447488e30fee)) (q (w 0x2ad608e874b11e2 0x23ac4768b991581 0x1a543a086470dde 0x26c46e8bcf0cf2) (w 0x238c3fb8499091a 0xfe426d4cf791be 0x33dc53b88ed1a0f 0x155447187f711be))) (q (q (w 0x13e437185610ad2 0x33de2b288e7093e 0x17d42c88c9710dd 0x194c21388eb00d2) (w 0x2f3c04d888d08ca 0x101c338867912ee 0x2d0434c869b11da 0x15842b28cf70926)) (q (w 0x238c3fb8ab50ad2 0x1d2c478875111d2 0x70c5bb411d823a 0x238c3fb811d14d2) (w 0x1d2c478875111d2 0x10142498582823b 0x1bc42b285191376 0x23ac4c6888c956b)))) (q (q (q (w 0x186c30a897710de 0x29a433c86990d2e 0x16342b48561133a 0x239429284930b06) (w 0x23a43a588f1023a 0x2dde3fb88e30ea2 0x104c17c847d0d31 0x325c2ed8273111a)) (q (w 0x16a42c88a670c3a 0x174c5cc88df0dc2 0x15843a24cf784e2 0x32164718c849a1f) (w 0x32143498b290d2d 0x321647187f71a1e 0x1d143a0857d15f9 0x123420688dd078e))) (q (q (w 0x23ac36b8c8508fa 0xfe42808b9919ee 0x174c55a88e711be 0x1d44474874b11e2) (w 0xd9267bc7f711c6 0x155408c86f316de 0x92426d84df1186 0x175c2ee86a9047e)) (q (w 0x2e643708cf70cce 0x239c46f83f90a02 0x1d2c47885d3156a 0x2dbe3fb875111d2) (w 0x11f43428ce70819 0x155436b86170b12 0x1aa42c884db11d6 0x19e42eb899d0b1e))))) (q (q (q (q (w 0x14045cc86e10cce 0x2ad447388df07f2 0x23a43a588f10ba6 0x21bc3fb88e30ea2) (w 0x4744728b7716de 0x1d2c3a288f099cf 0x138c082882c99ef 0x1b6c12784d3069e)) (q (w 0x83c3ab88a90f22 0x22341e383cf03ba 0x23ac4bb85b314ce 0x1fd446d8c850d2e) (w 0x1274270886f05fa 0x175c2ed82d1094e 0x1b841fc84db0d52 0x174c55a88e70a02))) (q (q (w 0x1ac426544e38fee 0x103446e83c70e82 0x138c23e848d0afa 0x15542b084db093a) (w 0x1b845b78ce719ee 0x237c1fc85011732 0x174c55a88e716ee 0x1d2c478811d11ca)) (q (w 0x1fdc471875111d2 0x15f611f827889c7 0x22345358057040a 0x25dc46f840310de) (w 0x2d042f9861111d6 0x20b453b8c850d2e 0x237456b8a69091a 0x1d042b485610aca)))) (q (q (q (w 0x19d447187f70e8a 0x239427188ed0dde 0x23c43a888e9023a 0x16045b4411d8e96) (w 0x138e1d88a17133a 0x19e434b85810e89 0xa844464977933a 0x23ac16f8bcf0c7e)) (q (w 0x123430b82830ac2 0x19e434b86950e8a 0x26a141c63511c6 0x1a5c3a284990ad2) (w 0x18dc65486ae942f 0x23ac2d6821303fe 0x2ed422886170656 0x159404d8bcf11ce))) (q (q (w 0x236c47085690ac2 0xc0c37287210fea 0xdb446183731152 0x138c1418a170ce2) (w 0x23a408e863505fa 0x23c43fb88e30ea2 0x25dc4c745ad8e96 0x1c863fb88e305fa)) (q (w 0x1512344c6890b11 0x213c35f88db82e2 0x123446e8bcf0e86 0x1c8404d86890d36) (w 0xa0c50b86710b5a 0x1fdc17e84e312ee 0x23c408e863511c6 0xa0e3a888e90e96)))))) (q (q (q (q (q (w 0x230c271c2490bb9 0x1d0c47386f307f2 0x123446f88dd148a 0x1b8433388e30926) (w 0x1d1433a88ed0bfa 0x238c4bb83ae8b5b 0x31a426d46898fee 0x1a2631a86888e43)) (q (w 0x70c2b485ad0b11 0xa0c437868914d2 0x23c408e88e30fee 0x4763a888e90e96) (w 0xa0e33a86ef0e81 0x1cfa2d6c6d7149d 0x182459046898aca 0xeac67882d68fef))) (q (q (w 0x25f246ec6f3075a 0x1ac43a04977838e 0x263e3688cd092fb 0x166c5488c951729) (w 0x29de0dd809a949f 0x2a8208bc6d3022d 0x16842f44aa185ea 0xdcc1434ab58cde)) (q (w 0x72c53b4ad785fa 0x265e304899694ef 0x18242cd86d10b8d 0x7fe0ff875a9643) (w 0x2da619586ab0b6d 0x1caa50ac6ef1429 0x69c0b0472b8da6 0x19fc3a04b6f82ca)))) (q (q (q (w 0x2c543d383d696ef 0x2ed63388a069733 0x271a5bbc6ef16ed 0x31a609a86f90a3a) (w 0x16ca632c59318c9 0x2a0a642c4c10d52 0x334631f820f0ea6 0x82418480dd065d)) (q (w 0x26ae36d89aa99cf 0x21b2678cd1b06ad 0x2c0874cf78402 0x3342a2410f8026) (w 0xdd44f14d0f8966 0x8944fc49e38632 0x1bc462749f98db2 0x197c4e44c4f8e2e))) (q (q (w 0x1c4c38e89289a37 0x184c20085ee9a47 0x6943bd45ef8dea 0x216642c8bcc8ef7) (w 0x17b25e6c3150711 0x166c118821f0782 0xa1c05a828a9a4b 0x33e63028cf8816b)) (q (w 0xfd2693c31d0781 0x940b143f58052 0x19bc2f84d2982be 0x1c5c3a14d2b8b42) (w 0x14642674d2d8ac2 0x38c02681549a5f 0x6ae0d581409a63 0x298c39686c30b9d))))) (q (q (q (q (w 0x1d02531c6d10ca2 0x3e41df4d338cf2 0x10a269ac4cf0996 0x8bc5104d378802) (w 0x2f363898bcc9443 0x34e63eb80f510c1 0x27ea3a4c62f0e91 0x8b43e949fb862e)) (q (w 0x34c0d54d3b843a 0xe441c9888881a7 0x22fc1c788a28357 0x9741b041ab8356) (w 0x42436484d29a7b 0x9c1464d3f94f6 0x9641ae4d41850e 0x10c02283609a87))) (q (q (w 0x34fe1f68d3e9a8b 0x351e10e822d0785 0x12b46a386cd0681 0x21840838d389a93) (w 0x118405d849a9a73 0x25fa6a5c6950d32 0x10521e5c3cb079e 0x16445704d4d8906)) (q (w 0xf1c2e64ae18bee 0x18a614b86289a9f 0x173416a859b04dd 0x9467a8033051e) (w 0xbb453b4d518012 0x350a6a9c3ab075a 0x1bc1454d558636 0x2dc404d40b5816a)))) (q (q (q (w 0x24c03789fe9aaf 0x100e02384029ab3 0xbb46ac8027050d 0x10324ffc9ff04b2) (w 0x18346674d59878e 0x1b2c35e8ad0999f 0x27a612e861313d2 0x106e279841b09d9)) (q (w 0x34a4f4c6f713d1 0xc6c1ae4d5b8df2 0x357e1e684c09abb 0x2682670cce109bd) (w 0x26861918011000e 0x24f400a80130fa5 0xf3c10985b69ac3 0x35961248d169ac7))) (q (q (w 0x1b26b3c3e509a1 0xa9c1c64d69816e 0x5165b781449ad7 0x35b6080822d0681) (w 0x2fbe2c885f717dd 0x3456028804b1a29 0x35826b7c1e904d1 0x1f4a6b0c93d0016)) (q (w 0x64c0c6807b02e6 0x101602384049ae3 0x348a203c047080d 0x238c5e74d238e36) (w 0x225e44b8bd491c7 0x30ca5dfc5a1177d 0x42c6374bcf8cb2 0x29e62908a7897ab))))))))) (q (q (q (q (q (q (q (q (w 0x2b12590c6511641 0x19645ee4a119422 0x1de601f87789867 0x2b3261bc4f9186d) (w 0x166c6014acd8ca6 0x31be1908ca69807 0x2b1a647c6d9191d 0x1be455f4ac78b36)) (q (w 0x1a263788688957f 0x34ba653c6f31a85 0x17dc5604d2f8da6 0x224619188909583) (w 0x293a064c30f0191 0x1bbc1c54a4f8c16 0x2a8632d8aa08717 0x34fa4ffc36d13fd))) (q (q (w 0x18346924d3f8dae 0x2ec61908bb09a4b 0x32a2663c6d7198d 0x182464843bb8776) (w 0x2e661db8b989923 0x34d2654c36d1aa5 0xdb44f44d358db6 0x33863748ce093d3)) (q (w 0x261a650c6ed1941 0x1bb44b84987807a 0x155e238855692e3 0x34521e5c3b70795) (w 0x16946374d158072 0x31be2548d2e8b4b 0x3224d0c00d1341 0x1bcc0d740c981be)))) (q (q (q (w 0x1b5c64d85c6835f 0x320e3648c829a5f 0xa9c325866f0c65 0x35ce0bb81909a87) (w 0x35d632d864b1251 0xc0c375824906ad 0x2f0e3028bc29aef 0x35e611082331061)) (q (w 0x35ee2b285210b0d 0x24a26bec36f06bd 0x99a6bfc6530c8e 0x1b0c2d18a0716ee) (w 0x360637785eb0bce 0x360e10381f70eb5 0x4aa6c2c5f9192d 0x2cca095c7750f06))) (q (q (w 0x19245f94b338962 0x36263888c309b0f 0x1d626c5c75111a1 0x5dc1c4462d8c5a) (w 0xa7c16147598e3a 0x363e14286949b1b 0x17226c8c75111ad 0x1c6c4804d938c8e)) (q (w 0xcc606d83309203 0x365646b874b11b1 0x1d0a6cbc1cf1b15 0x1d3446c4d998d86) (w 0x367615583869b37 0x54a6cfc08d0fa9 0x31526d0c1b700a2 0x19d43a24c55862e))))) (q (q (q (q (w 0x2c9e3388b269b47 0x1cc26d2c6710e89 0x36946ca8da78c92 0x6340d6817117e6) (w 0x369653483ae9b2b 0x36563f988cb1b2a 0x36963f988cb1b49 0x362a6d4c2250685)) (q (w 0x6346d281ad0b12 0x235c0c98d9508c6 0x36540c984690e62 0x36966c588d69b2b) (w 0x36ae07780f506f5 0x201464580fb06f5 0xbf46ca83ad1b56 0x2040b8818e900b))) (q (q (w 0x1cc46d3865717e6 0x234462888d89917 0x1fcc465874b0ea2 0x36ae07f837a9b2b) (w 0x246458d9511ad 0x232c1d78a69100a 0x36c57348058fe6 0x36563018b7c9917)) (q (w 0x20146d6c2ff075d 0xf342868c84900b 0x26aa6d8c6011b5f 0x267c4024db3846a) (w 0x235c6998d9a900b 0x1c6c31686490d82 0x2fcc32b8d909b37 0x29dc0e788d11b36)))) (q (q (q (w 0x20140bb87f31196 0x2c1430a8c829197 0x13ca5f9c6d709a6 0x365c46b4c83880a) (w 0x232e46588050e62 0x365e34c84610d29 0x36426cdc7191a65 0x36d61c486b90e5e)) (q (w 0x23446da87131b21 0x232e40288cb039e 0x34ca6dac3ed11f1 0x2fdc6184db78d8e) (w 0x23446c887311b4e 0x36425fbc805039e 0x20140e788d117ca 0x36463988d909b73))) (q (q (w 0x235c32889a311a5 0xc144688d911b16 0x222c52488c3114e 0x73c5fb88a71b72) (w 0x1cba402c8051196 0x7cc19d48c38e6a 0x94e3c882529197 0x12fa524c0e518c1)) (q (w 0x2e8c51f4bf781ce 0x2f0251fc1770e3a 0x2bc0404bc1873e 0x136a630c18d0322) (w 0x176c2ee86a90e72 0xfe437685011332 0x2bea6c5c5ff0492 0xc0c5714afb80aa)))))) (q (q (q (q (q (w 0x2a963308aa49b23 0x1c4c5184db98446 0x18d40f985b49b77 0x2ec26dec2c70586) (w 0x3c0048a3f00fe 0x1aac34f83529763 0x37062b284029b7f 0x370e43d86031285)) (q (w 0xd461ac86a306a1 0xd664ae82091179 0x526e2c0fd0675 0x3c0048a3f0c96) (w 0x371c56f82c69b8f 0x2ec400a890102de 0x3c0048a3f0546 0xa8c5d887b29203))) (q (q (w 0xa8c00789111202 0x1ece56f87b29203 0x28fe1b986d513f5 0x2f025d8c1cf0b11) (w 0x46c1ab4bc18616 0x83c5334dc7861e 0x2ec65d888589b93 0x2b5a6e5c1f314cd)) (q (w 0xcaa6e6c617045e 0x83c6e7c305071e 0x374e06183569ba3 0x2f026eac20904f1) (w 0x15c5e14dd78492 0x24f6596893c9787 0x24f2596c6db182d 0x305a497c92f0e9e)))) (q (q (q (w 0x24f636a8c25196e 0x111c23c843f1761 0x2cb221fc475088a 0x10fc49744458216) (w 0x111e26c85da887f 0x2c0a23ac63f14cd 0x7cc5814479844e 0x9241a8492f81b6)) (q (w 0xd421083f29763 0x376626984cf0b86 0x376e36c82351601 0x16e02d876b0ec1) (w 0xcfa3b5c6f9156d 0xcca55bc31306d6 0x1b142794ddd8402 0x2b6636d8ad89bbf))) (q (q (w 0x78a6f0c1e904cd 0x40419d41e38b2a 0x379618a8ad89bc7 0x8e46f3c4ad0785) (w 0x1c4c3994de9844a 0x1b5407e8ab69bd7 0xd746ad83629bdb 0x37be4c383569ab7)) (q (w 0x16ea564c6d91591 0x38c3b14df1878e 0x1d8c3d84df381ba 0xcbc1e38d189beb) (w 0x1a8435180e71552 0x37de1f284cc9a33 0x1e2e60c878b02a5 0x30665e786551145))))) (q (q (q (q (w 0x37e630784930849 0x37ee10486a31465 0xf1c20a4dfd92be 0x146c4b44dff8b8e) (w 0x380e06d832e9c03 0x350e2d0871b1a85 0x380e3518e03099d 0xa32702c53d0d9d)) (q (w 0x32ba703c0b7017a 0x286e26584cf1436 0x32be2658033099d 0x64a1a2cd250689) (w 0xb0e03f82c30062 0x3496452839512cd 0xf8e03183e31a6d 0x26a0dec43f0379))) (q (q (w 0x10fc4d6409b887e 0x267621f899c935b 0x2b7a534c43f14d1 0x10fc5ab4adf887e) (w 0x2ece21f8bb296af 0x241200ac43f0029 0x10fc4884905887e 0x2d8e21f8b629223)) (q (w 0x2a009c43f0025 0x10fc628400b887e 0x1d1e21f874698a3 0x29da4c7c43f131d) (w 0x10fc50b4a77887e 0x2ca621f8b28942f 0x15ca0d7c43f035d 0x10fc6544573887e)))) (q (q (q (w 0x34de21f8d569953 0x298a087c43f021d 0x10fc6a94a63887e 0x1dee21f877a9aa7) (w 0x24023d9c43f0f65 0x12a4700443f887e 0x8ac2cd89949203 0x355e1918016932b)) (q (w 0x38065958b4b10d1 0x17a2704c70d0e5d 0x79413345e98cea 0x38360cf81529c17) (w 0x383e4aa8ac112ad 0x221c4b08cf91291 0x10c02283629c23 0x257c67c89469c27))) (q (q (w 0x237646e8a0699f3 0x248a708ce111249 0x13a270ac88519f2 0x19e404d4e17880a) (w 0x38663a187410ade 0x386e021804709dd 0x1eea70ec6a3166d 0x37ec4ae4e1f802a)) (q (w 0x1a4a710c6e1128a 0x253a711c6750c1e 0x3822712c4030fee 0x1b4c7044e278da2) (w 0x2cee28f8b3a9c53 0x3602715c6750d11 0x360620086750c1e 0x259a716c59f0d9d))))))) (q (q (q (q (q (q (w 0x256c5188e2f8ea2 0x1b7c7174e318dbe 0x256c4a48e310e6a 0x19ec5034e318dbe) (w 0x3604371885c9c67 0x5400587da9c6b 0x19d45034e378026 0x28c446b89631c73)) (q (w 0x38ee71886e50dc2 0x38f60098015077d 0xfb41f58e3f889e 0x38ee3a88e3a9c83) (w 0x390e4ab8e3911a1 0x38c437286e11c76 0x391671c88ce9c77 0x38ec4a28e391199))) (q (q (w 0x38ee71886e50dc2 0x20c46dc8a931145 0x24a4269810901ee 0x8ea723ce4111de) (w 0x7cc1984e498016 0x182464885cd11fa 0x391c3a8894b11d2 0x1b1435986c30dc6)) (q (w 0x1c5c72087190e1a 0xcc67188e3b0e2a 0x258c47ec75112ad 0x38ec38686e10662) (w 0x15f42f843319c62 0x19d402b874509ce 0x82430189231c06 0x2544494895f153a)))) (q (q (q (w 0x1acc36186e30dba 0x1c5c38a870d0d8a 0x15f61988e311c76 0x82454ec3910655) (w 0x392e23e86969c8f 0x16dc06d83c709a5 0x1acc34f82091c3a 0x391c4744e4d8d8a)) (q (w 0x1a8c2be875112aa 0xcc47188e3b0e32 0x25743018e4c8afb 0x38ec37083310afa) (w 0x21943a8885e8663 0x38c471d83310e1a 0x15f63a889468663 0x38ec38683311282))) (q (q (w 0x1b7c66643319c62 0x38c470e89609c63 0xcc407386df12ce 0x38ee71c88d69c63) (w 0x391e3708e2712c5 0x1b9472389831c75 0x182468c4e3b9c62 0x1c3437089630a22)) (q (w 0xcc471d86c30d66 0x12d47104d199c62 0x1b9471c88049c43 0xcc47188d191c42) (w 0x38843868dfc9c43 0x37f61988e311a32 0x1b7c350839d12b5 0x1a841ce4e2181ce))))) (q (q (q (q (w 0x252a71dc0e71c63 0x390a723c9571b02 0x39c37286e11c62 0x38ec5aa4e319c42) (w 0x38840738e310e32 0x219a5aac3311bfa 0x5a6fecb550dbe 0x3886009800b002a)) (q (w 0x38c66fe8b551c69 0x12d47188a151c29 0x2d5468c88631bfa 0xe7268cc6e10662) (w 0x2d5468c885f01ce 0x259a198c6a10662 0x1f8a1cec6df199a 0x1a860058013002a))) (q (q (w 0x1b8c4c18a4512a1 0x4f42ef83648fc7 0x118422f809b144a 0x2674625813d891e) (w 0x24a42b287450cfe 0x235c4b18951103a 0x1acc38687150e2e 0x1b941ce87e30d8e)) (q (w 0xe7636e86e10dc6 0x1b4c25485191c05 0x147c1e38df88bbf 0x39c2888abd0802) (w 0x177c3f1c9491c22 0x1b8c104860312a6 0x1b7c558896712c2 0x253a2efc331073a)))) (q (q (q (w 0x1b8c3708b559c8a 0x147c2c54d198e1a 0x1c345228d188b17 0x37e628c8ad49a33) (w 0x26746fc8b3b1c29 0x1b1438a867f1252 0x15945228d2d0e8a 0x34644b18951103a)) (q (w 0xe742ef86e10dc6 0x26b21cec3310dba 0x335426845df85ee 0xc7430487d307da) (w 0x12a428c86cf063e 0x166c56286dd0dae 0x1b7c37189531562 0x3356132809a9677))) (q (q (w 0x37fa68cca91092a 0x181c02b86090c8e 0x157c6b08d19124a 0x16342c3847d0ace) (w 0x2ac42cd8ac51042 0x346636f86e312a6 0x34941d785df11e1 0x2e04410871f0722)) (q (w 0x252456286a3039e 0x1b7c198839d1676 0x34622efc6df10ce 0x73c4808df9175a) (w 0x254c28c86b3028e 0x1b7c43386df0dc6 0x267c6928b809677 0x2cec4a48867039e)))))) (q (q (q (q (q (w 0xcc436f86a30bbe 0x28d22efc39d0e3e 0x33542f84b3b8a4a 0x15a439e848f0806) (w 0x1b0c2c3858d146a 0x160c2438404891f 0x29145aa4a3589d2 0xcc42ef86e30dc2)) (q (w 0x132c2928e2496ab 0x2b342974cd59c82 0x335442e81cf091e 0x1b0c19881470dba) (w 0x253c46786c50d66 0x1c5c38a86a10dc2 0x2db437185df16aa 0x2d5436386df119e))) (q (q (w 0x14647208ce2891f 0x4f44ce858899ab 0x2334456867f16da 0x33542b28745128a) (w 0x335657388ec827b 0x1b7409e80e70cea 0x1b94370839d0dbe 0x1c5438c86b30d8e)) (q (w 0x15943a28b550e2e 0x4f619885df091e 0x1a7c06d8bf10999 0x180c10486a3065e) (w 0x1b7c37189530a32 0x2ac43f18330891f 0x4f44b086030412 0x123c36f86e312a6)))) (q (q (q (w 0x4f419886df12c2 0x177e38a8e32891f 0x37e451a867f1339 0x1f8e36285650a32) (w 0x2d1c5948265142d 0x19d41c58a6b16da 0x391436386b30d8a 0x21740e78b3b0806)) (q (w 0x177c3508e1d01b6 0x1b7c467894f129a 0x1b8c37086dd1a5a 0x73c3f1810e942f) (w 0x1c545cb8e1b1772 0x291425485190e8a 0x51c1928a170aca 0x24fa087c6dd1a5a))) (q (q (w 0x1f8e371894d1bf6 0x1f8c50bc5651b45 0xcc4247813d021e 0x291438c8cd5146b) (w 0x123c370810f0fc6 0xe76198839d027a 0xe740738a351289 0x123c09e86e1021e)) (q (w 0x2854442410f8662 0x1b7c44386e11106 0x43c43f8751021e 0x1b8c441887d142e) (w 0x1b7c08788870dc2 0x4f618f8d26821f 0x2a6a18fc4b10d9d 0x2cc03743318952))))) (q (q (q (q (w 0x184417e828d1a82 0x27a41b6825d028e 0x254c5588ac5021e 0x1732059c6df0dc6) (w 0x123e38b839d9c82 0x1f8e12e813d199d 0x10324f4c31b06c9 0x5dc7104a3588b2)) (q (w 0x29ec3f186ce9537 0x2e923f1c60d0b36 0x1b1c7224b298e2a 0x350409e4b3b86ba) (w 0x2d56365825d0bda 0xdb41ae86c71c71 0x2e5e08786dd04ba 0x2e5c402c8051099))) (q (q (w 0x253a059c6e50166 0x173a5cbc6e10dc6 0xbf41d5464d8c9a 0x23545f8c36d174b) (w 0x43c05986e10dca 0x43e38688dc8167 0x168633d85a10be1 0x17aa344c7cb0d11)) (q (w 0x1a223e5c6110cea 0x14443dc46898c22 0x1a2633a86888f73 0x33564108ca910cd) (w 0x16da68cc56b0e85 0x349e34f83cd0c0a 0x71603381c502c9 0x350633385550e89)))) (q (q (q (w 0x39026d1c2630bd9 0x2f434a4df98e2e 0x1f5a6fdc693017b 0x37f60058013002a) (w 0x59409980650135 0x4c404406582be 0x28f628e8a3c9bff 0x380e38b856b0e7d)) (q (w 0x1052690c6111a41 0x8246934e1188fa 0x7440df809a9a4f 0xfb411b890883a3) (w 0x2aae55583f09c2b 0x26a70dc7191979 0x2a445ca806705ba 0x26a5cac59b0c16))) (q (q (w 0x1c542784e258ade 0x346638b8d1889e3 0x29a436381311439 0xfb45374a1d9c72) (w 0xdc412e836294df 0x349e69389609c63 0xd43e98ca5063d 0x2c843688735158e)) (q (w 0xc7e2cd88210ca2 0x98c36784e50bd9 0x1824368831f063a 0x3bc433431f8b36) (w 0x15cc09e83611422 0x2b1409a86dd06de 0x2cc42286e312a6 0x29e45b844e58dbe)))))))) (q (q (q (q (q (q (q (w 0x2dc539457386de 0x58c4108b9500e2 0x57c272857304e2 0x254c09a836f1a52) (w 0x1b7c05988450dc6 0x2cdc4b044e5958a 0x57c06d86a309ca 0xdbc3718953026a)) (q (w 0x1b7c0598845158a 0x15ce718888689cb 0x1b8c4a9813509ca 0x2b1436f80b3108a) (w 0x259c39a831e89cb 0x1394290895b0ea2 0x1b8c4a98ac50dba 0x349c36f80b3108a))) (q (q (w 0x148c492851d1292 0x2114371895309ca 0x4d42b986df0166 0x21143718953158a) (w 0xd8a18fc6df0166 0x13961b781d104ca 0x1b8c4a98135063e 0x2b1405988451042)) (q (w 0x1b5c537431f8dbe 0x27ac3628e2a8ae7 0x1c5438b80148d47 0xc7c3868e449423) (w 0x2c00a8dfe94df 0x29dc03c819294e7 0x26c70e80db1046 0x1ae43688b6d107e)))) (q (q (q (w 0x34642b78a730e5e 0x1b7441585df0e86 0x2ddc37286df0166 0x177e537831f0e1a) (w 0xdbc537ce13021d 0x8245f185b494f3 0x29e44c188d30c06 0x1c34372869f0bbe)) (q (w 0xcc2e645df863e 0x2dc6372880494f3 0x20f45cac7511085 0x252c3a889509a33) (w 0x4d427283ac9a4f 0x2cc68c836f1c26 0x369437185df1a4e 0xec2272c6e50bbe))) (q (q (w 0xdbc70981d5143a 0x177c50b883a8bbf 0x1b8c05984e516e2 0x285418f44e5863e) (w 0x287671287428bbf 0x97459d4b719502 0x1b7441d887d06e2 0x139418f86e30166)) (q (w 0x22143a8887e86e3 0xdc468c81351c62 0x2cee2ef84e50166 0x1b9459d85df1b49) (w 0x159429086a28bbf 0x2cc412887d026a 0x177c272831f0dc6 0xdc412e868889cb))))) (q (q (q (q (w 0x1b7418f85df09ca 0xdc450b88ce86e3 0x9a218fc31f0bbe 0xc7436383631a66) (w 0x1b745588d7d06de 0x2cc4208b97026a 0x1b8418f86e511aa 0xdc45008b7086e3)) (q (w 0xdbc6be8e130d8e 0x210409a8ab10dba 0x1b8437288d50166 0x368a059c31f172e) (w 0x1b6c267431f8b46 0x1bdc132836486e3 0x177e3a5886489cb 0x1a261e68b591571))) (q (q (w 0x30ca351c23f14c9 0x11bc5f54a018c92 0x2ac636988c2942f 0x9a259dc0fb0ff9) (w 0x2d661b2838705b2 0xe1a5b8cadf0591 0x22ca0f4c36503d2 0xfe442a4b978cae)) (q (w 0x7a60f48b5897d7 0x258a5acc2d91add 0x19545b84c338e96 0x34663a5888496e3) (w 0x349e11c8225002d 0x20726b7c7131305 0xf0c4394da38e96 0x87411687f890e7)))) (q (q (q (w 0x3ec07780169b4b 0x87411680169bff 0x186c3a38a2a9c3b 0x129c06184de9c4b) (w 0x1b3409e8abe9c63 0x7a618d81e8827b 0x359a55fc74b117d 0x1b4c3674d678dae)) (q (w 0x116c5cc4e338e26 0xf9430a84249c6b 0x36162c88d849c73 0x10aa71dc0550829) (w 0x127426d4497892e 0x125e30d84969c87 0x10a2722c0ff099d 0x393603583e50c32))) (q (q (w 0x1342722c6d31c89 0x10c10e8d47077e 0x1b6c0b083411ada 0x379c2674d6d820a) (w 0x41436d8341043a 0x1f32030c0610082 0x17626f3c239044a 0x224a727c6af0e6e)) (q (w 0x16da728c89f079a 0xc544e14e5387aa 0x39560f985b69387 0x17b42f381e51929) (w 0x395e0bb818c992b 0x3aa22ec45d0b75 0xff2075c75d0efa 0xc544f3477d9bea)))))) (q (q (q (q (q (w 0x396601783f29beb 0xd4272dce4109a5 0x2b8272ec03b007a 0x82c7294e5f8492) (w 0x398604880809ca7 0x2e6a514c2211451 0x35ac0094e638492 0x22b26b5c32302e6)) (q (w 0x4cc2754e658c92 0x39a623380809ccf 0x13f42ff83f90e41 0x1c863248e2089fb) (w 0x31d2174c2e91b19 0x3a465f4c7581c2 0x2b762fa8adc9cd7 0x3712510c59b1441))) (q (q (w 0x338a736c377044e 0x18445104cb19962 0x35b425683709443 0x3522030c10500c2) (w 0x180453043718db6 0x352636989f694c3 0xcea326c59d0c99 0x1eac1fe4d6d9c3a)) (q (w 0x15602a89869cdf 0x2762738ce6f1645 0x4043e94e738206 0x37a42684e7581e2) (w 0x2bde1f28af71bd3 0x37a61f28de914f9 0x279469d8de30fa5 0xcea6f1c37713f6)))) (q (q (q (w 0x39e60808e778472 0x1b1438e871b1cb5 0x117622c845c9cb7 0xe6273dc7130e5d) (w 0x18143444e7d8f3a 0xc4c1b48ce89cff 0x1cbc3898b8899d3 0x3a0618c87c69713)) (q (w 0x9f22a9c55315dd 0x2212577c0570c0e 0x41c4184e838ea2 0x4ec2764e8581ea) (w 0x8dc5b84e878962 0x30560728c1496e3 0xfc2095c03b0255 0xc5450c43f1805e))) (q (q (w 0x3a2630d82889433 0xd7a525c2251495 0xc4c09689e50d62 0x8cc11087cc825b) (w 0x8b43e3422190d2 0x8861108227043a 0x379a568c6f715a1 0x8b43ec4de7845e)) (q (w 0xc41e14e8b908e 0x270c50c8df501a2 0x127c27b8d0681a3 0xee41de85d69d1b) (w 0x277e30d89de9d1f 0x299a748c3d10979 0x1ac4ef4e938c6a 0x3bc59d49df8a56))))) (q (q (q (q (w 0x194454b85c69677 0x2d274ac6d10c2e 0x1c6c00940b599ea 0x15c13d4cf59ad6) (w 0x7860f082509ad7 0x2c02742ce8510c9 0xb8434a4e978466 0x1c3c38888589d33)) (q (w 0x4c0058e1e9d37 0x13de27b8aba9c3f 0x37aa55dc6350d25 0x2ffc0a94e9d8cb2) (w 0x154e353855297ff 0x25d2353cca306a9 0x60404c813106b6 0x286408081e70892))) (q (q (w 0x2adc1c3812d1c26 0x1c4c36a8bcd06d6 0xcb21adcded0636 0x2ade07089758612) (w 0x378262ac31318a9 0x119c72c42d985b2 0x35fe3288d7e9bc3 0x37126bac6591ae9)) (q (w 0x16a460c4dc586ea 0xc7e37b831e9833 0x13c22d0c6ef0b41 0x1bcc4f444f18dde) (w 0x380e3788e0293d3 0x1932272c31b09c9 0x1b64525464d8da2 0x396637c8e869497)))) (q (q (q (w 0x2d1259dc0fd1675 0x2cc4624b458166 0x36e62cf8db8918b 0x13124cac6091329) (w 0x1c4c1c444c58dae 0x270e36a89c29d0f 0x125a570c6e915c1 0x14a466e449780d2)) (q (w 0xfe01f8a1699bb 0x3a3250bc6d11441 0xdac0964a218dd2 0x3a360598afe825b) (w 0x2d521f1c61307c5 0x1bb472f4b558d82 0x398e2fc8e629cbf 0x35425b8c00516e1))) (q (q (w 0x10fc6b84d518462 0x38663798e189ae3 0x31923f1c6f70fc5 0xddc0304c65877a) (w 0x37a636b8de880c3 0x286a068c6d501a1 0x1ba427e4a1b8da6 0x3a7e230873089fb)) (q (w 0x36e268dc6d11a35 0x1bac7314db98dae 0x1f8e36b87e29cc7 0x1a225c1c6011705) (w 0xf4c26146898a0e 0x1b4436a88ba87a7 0x29e653c8bc49d43 0x546094ea38686))))))) (q (q (q (q (q (q (w 0x32e41b14ea58016 0x2932674cce906d2 0x3342254a4d86d2 0xcfc4fd8e130062) (w 0x1b541b48ce9067a 0x1c4c18a8387179a 0x18c40f785a68897 0x4ec0188c1283df)) (q (w 0xcf419f89fb1c26 0x169e1b48a4d0df2 0xda61b486f71a79 0x9b2318c63d0b65) (w 0xab42d2863305ba 0xb7632b8d8684db 0x132a02ac04f00a9 0xd41df45a59c82))) (q (q (w 0x2b1c2e3831f149b 0x1332609c59b0c12 0xd8a674c3ed0206 0x39cc64f4d3d84be) (w 0x361e1f28619141e 0x2f526c9c59d1b25 0x39ce19d833d062e 0x136a753c3cf0821)) (q (w 0xefa29bc537094a 0x3aa62658caf01ee 0x2b8a755ccaf1a69 0x35e44514d139a26) (w 0x3dc08480169af3 0x3abe08481929d5b 0x376a754cea9099d 0x344a6edc43f17aa)))) (q (q (q (w 0x1c747204d138246 0x23446b289569d63 0x1b3a759c91d1296 0x3e400b4eb58e3a) (w 0x194c2e34eb7821a 0x3aee12182789d73 0x1dbe3b787bf0909 0x18ee321863b0f79)) (q (w 0x26aa321c3131b65 0x194c2e547bd862a 0x13cc4e085449b67 0x21346b288629d7b) (w 0x1c442d24ebf90ba 0x64a2d2c6c50e1e 0x9464f4ec1805e 0x109405b806d004e))) (q (q (w 0x38fa013c3e50852 0x38fe65784cb07be 0xd54126824b15d5 0x4c40c04ec386a6) (w 0x27ec080817d0896 0x37d45e6835b025a 0xdac7098ded0daa 0xd6e6d38b96825b)) (q (w 0x20221b5c3cd16d1 0x32125cbc00d000a 0x14343008b830652 0x30c45e98730990b) (w 0x31762a48c5c97a7 0x37b64278e8b1431 0x2a0a6d9c3e11b65 0x2a0e3ad8b9f03f6))))) (q (q (q (q (w 0x3a2e074820d0665 0xe1a762c7111305 0x10fc3ed42ad855a 0x3b2630a898e9d8f) (w 0x2ff466dccdb0b91 0xfc623383f097fb 0x3b2e3618acd1a45 0xf346d787270985)) (q (w 0x34442d94ecd8c02 0x344662e8c650b6e 0x39ea0f8c25503e1 0xa543834ecf8daa) (w 0x31942db42958622 0x3b4638c8a448623 0xf4a769c55510a5 0x202c4e543d381ca))) (q (q (w 0x8e41a1480b91fe 0x3b5637f86ae91ff 0x273276bc1e70c5d 0x1b8c67249cd8a7e) (w 0x11bc672892a9db3 0x1b145218c8299cb 0x6f2521c5650d76 0x12343a285890cf2)) (q (w 0x19d40218a42837b 0x6f62b28745037a 0x308a405c92b1015 0x11c46724c238332) (w 0x6b429f85709907 0x3b7636a8e089db7 0x230a752c0131d49 0x128425f4edf8daa)))) (q (q (q (w 0x3a962278ea48943 0x2162770c6b90e5d 0x4744774ee38cae 0x194c30a86929dcb) (w 0x30266848c089dcf 0x23b440c89ad1141 0x124c2b2858a935b 0x3ba62b687428b17)) (q (w 0x287e3008a1f1b5d 0x24ca689c6ed1a25 0x15ac75e4eeb8c92 0x1c2c2a94ebd895e) (w 0x106c20245538e12 0x2f9444e441b89e6 0x311c45f470b841e 0x1b5445e4c479d42))) (q (q (w 0x14cc70b4ea192c6 0x3bb629d85749c2f 0xd0a777c53d0ae9 0x15ac2764e559caa) (w 0x12ec1884ef1895e 0x112a2a3c54b0a8e 0xc6c1c485a701a6 0x15b446d444b8daa)) (q (w 0x41c07a87d28b4f 0x7fe10981fe820f 0x3902109c5191939 0x1b0c24748db8ad6) (w 0x9743e5448f8dae 0x32767208eb88f97 0x1a6a75cc9c50441 0x367c3364ef38ca6)))))) (q (q (q (q (q (w 0x6647064d9f88e6 0x3bd6104827c9c1b 0x1b8c1fc85fb0bb5 0x3be60d088c49def) (w 0x8bc77dc617051d 0x12b425581829dfb 0x1f346c287c69dff 0x1f363ed87d71062)) (q (w 0x133a66fc71519bd 0x69c0a04f018a62 0x89411c83c09e07 0x1b6c1a14f0594fa) (w 0x3c260d281829e0f 0x1b3a785c2250785 0x2ca62698b291bf2 0x64c77f802d1cc1))) (q (q (w 0x8e47854df9831a 0x3c2e3778c949cc3 0x3c3644f8a091141 0x582787c6750be1) (w 0x1bbc7874145828a 0x3c3e3088b0c82c3 0x38407485470d11 0xf342838601157a)) (q (w 0x136c092877c8a0f 0x1a2627c849f186e 0x1eb409283fd09bd 0x1a242ad87b712fe) (w 0x338a2adc4f9093e 0x1bbc2f4477d8a32 0x29dc14f83848bd3 0xa9c48882c69e23)))) (q (q (q (w 0x3c4e0f98a62854f 0x21cc448875916c5 0x21ce21f807f00f6 0x224635986b914a5) (w 0x2bb2529c10b0325 0x1bcc1ae4b638402 0x3c5e6ad890c9e2b 0x24fa78cc60119f5)) (q (w 0x1c6c7584f1b9aca 0x3c7606d84ce9d63 0x3341c44f1f930a 0x33846a084e09e43) (w 0x1cdc3574d418246 0x35ae2ff8d6a8e6f 0x39fc5f380df0a8d 0x37ba2a3c6051492))) (q (q (w 0x1eaa6f7c30b1886 0xfc1fe80511a16 0x90412482450346 0x137c429835715c6) (w 0x280a01fc123093e 0x139c2014d0b81ce 0x39fe2aa8d1e89cf 0xfca791c54f0979)) (q (w 0x1c3c2698b470016 0x132a792c6c50e22 0x2c00983bf0786 0x1974793c44f002a) (w 0x2cc37188b68cbb 0x212c5af88649e53 0x29ec10f83c096bf 0x3cae6c386191c9a))))) (q (q (q (q (w 0x38f233ec7150cf9 0x32d271ec3e707be 0x2bf20abc1570196 0x67c0944afd8d62) (w 0x18c265ac35706a6 0x129c25283bb0796 0x1d5c02784128777 0x2bec4e5877108fe)) (q (w 0x12c409784ee88ff 0x18445aa8ad09e5b 0x2b4e29f8ad295a3 0x2d560fa820312fd) (w 0xa2a556c59b1559 0x33ea145c06b0c26 0x13e476c46138c7e 0x25d606e89749e5f))) (q (q (w 0x337a72dc6d71cb5 0x49423f4cdf8dde 0x165c6df835705a6 0x17742ac86ab0b32) (w 0xfe427e8ef7162e 0x11fe30386e30492 0x2bba27ec6150b59 0x35022acc2b90576)) (q (w 0x2c5e37085fb07f2 0x350632386530015 0x312432684ab0cb9 0x2a72326c6d70996) (w 0x1c64476865d860a 0xc941ac874b12ca 0x1c6c71b4f3192c6 0x1c5471b4f338e3a)))) (q (q (q (w 0x1d2c4b24f358e2e 0x3ce6788818e9e6f 0x2c6a757c07b1d5d 0x10fc75787db01ee) (w 0x218c47681cf1e77 0x258c1ca83911142 0xeb4178899c9e7b 0x1d4479fc9570756)) (q (w 0x3cfa7a0c3671032 0x258c08789650e9e 0x43e1b388191e82 0xe1c2258b591ab5) (w 0xc4c0968713179a 0x29a40dd88628897 0x356e086833a979b 0x1d0279fc2f10755))) (q (q (w 0x29dc4314f418de2 0x20645e683aa9e87 0x73c4314bcd875a 0x3d1e18a8aca9e8b) (w 0x1c443878e9f1c6d 0x38da7a4cc310b12 0x1cc4388870f0cae 0x38da7a6cc311e97)) (q (w 0x38da7a7c7110e1e 0xb2c3bc4f518c92 0xcf43658a788ef3 0x1af46cc4a798676) (w 0x308c0cd89709b33 0x1372611c11f029e 0x290c3a14f538346 0xd5408c86f10aca)))))))))) (q (q (q (q (q (q (w 0xc2c372874b12ca 0x290e08788d511da 0x291479a81bd10c5 0x23b4521839f12ca) (w 0xeba0dec10f11aa 0x3b4479b4a439e8a 0x149471c41bd837a 0x73c6284a458926)) (q (w 0x2594628c8631032 0x26ac61b89449e6f 0xabc5ed81e70aaa 0x5bc1c4871b1e66) (w 0xbc417f8a69120a 0x20640e7899f075e 0x48c52a88ed062a 0xdd442081bd129e))) (q (q (w 0x2f3479b810f11aa 0x3d4569410f90c6 0x3d3c2348193031e 0x39ec7a48c310e62) (w 0x258c7508863039e 0x2452087c325021e 0x43c47e41bd862a 0x762087cf4d12c6)) (q (w 0x258a0ecc0930132 0x16944c148fd8ea2 0x277c4904bdb8a4e 0x3a8630186011106) (w 0x318279bc63f1705 0x11046b98177005a 0x3d2618189a49ae7 0xe0a7a6c6510e61)))) (q (q (q (w 0x14742674f55860a 0x3d3447e4f578952 0x61c1634f5992ba 0x3d6e53b8f11053e) (w 0x1fc3ed8f331979 0x20646544cbd80f6 0x5dc71b4f3390c6 0x3d6c788865b0c96)) (q (w 0x3cee17e88191e76 0x218c7aec2fd12ed 0x2ac45ae89449ebf 0x3ccc46a810f117a) (w 0x21043a889630e9e 0x1bc450e4f339ebe 0x3d0e40c8f42943b 0x367416d8d971c6d))) (q (q (w 0x39ea7b0c759070e 0x23f43898f610d72 0x2f9445048fd85fa 0xe441c789631ec3) (w 0x76447e8f6391da 0x15dc08788bd1e86 0x7661bc861b1e66 0x228247ec3790755)) (q (w 0x36ec79d8963072a 0x39f279dc10f117a 0x31d415d81ff0a9a 0xf342838ab91b5e) (w 0x218c79d894501ce 0x205c1be88fd1082 0x144c17e89351216 0x22f47998f590c02))))) (q (q (q (q (w 0x43c45e8f63021e 0x7641d742bb9e66 0xbf415d89211aa6 0x3a1a0ecc8631032) (w 0x38da15dc09b02de 0x36c5538e571b4e 0xeb41b788d515d2 0x2d5c4b2874d12c6)) (q (w 0x43c45e8819038e 0x218c0ec88831eb2 0xbfc0e583ae8e9b 0x43c57c837a902f) (w 0x26c0b78a77075a 0x20640ec874d102e 0x3cc41c4490b90c6 0x242c15783210576))) (q (q (w 0x26c482899f02de 0x16a408788bd14ee 0x218c40b88831eb2 0x26b2482c81903b2) (w 0x22f44b18f3119a2 0x3d6430185a9021e 0x38dc61f81d91106 0x764087837b1742)) (q (w 0xbc41d5886306fa 0x218c3a68817120a 0xc6c190826a8e9b 0x1c6c6ce86730556) (w 0x76448282f10e9a 0xeb479f8a7684d7 0x1d367a58a308557 0x2104482c1c7133d)))) (q (q (q (w 0xe3c450832f01ce 0x8243a689450656 0x22f413588ed060a 0x7644418f59021e) (w 0x1d3454e89628e9b 0x3d640ec88830412 0x22f413588ed060a 0x3b1a0ecc863021e)) (q (w 0x2282077c0ef01f6 0x3d3c4768663071e 0x22f43978e7b0e62 0x61478840fb821e) (w 0x5bc56f83ae830b 0x258a089c113030a 0x43c45e83951ade 0x198e0ff879c84d7))) (q (q (w 0xa3e0358379051d 0x39323a6c17718c1 0x148c0b2490b8a52 0x24d60e3837900d6) (w 0x26b65538f4f0e5d 0xe1a54ec43f1979 0x31d61bd8ab98636 0x32f6379870d0e85)) (q (w 0x8041ac865f1141 0x3cd21acc10f117a 0x2b560ec895715aa 0x44e0c981131e71) (w 0x33466168d6f11d9 0x194454b89ed17f9 0x39ec4764a978da2 0x3d8408788bd1526)))))) (q (q (q (q (q (w 0x2df25fec8830da6 0x3a1e3018e4d97c6 0x1cc444186351b29 0x83c50188d506da) (w 0x2f344ae8be51142 0x210408788bd01ce 0x1b4407d8cd09b2b 0x210408788bd1b2a)) (q (w 0x39c7668a5a99a3 0x2a740894a5b8a22 0x2b9c47684b51032 0x33444b18863039e) (w 0x255c08788bd01ce 0x220a089c84103b2 0x2a1c46a820106da 0x43c45e839516ba))) (q (q (w 0x33444b18841179a 0x210408988a09083 0x76462889568227 0x159c53483ae9083) (w 0x25945fe8c32979b 0x44e08989451082 0x44c420c2fd075d 0x44e0ec89571e8a)) (q (w 0x1f6a5fec4ab1c6d 0x149c36b8ce91372 0x1f6e08981d912ae 0x4419089cd0711) (w 0xe1419189cc9867 0x1d0c619862f070e 0x101a619c7190e82 0x180475089210b16)))) (q (q (q (w 0x162e08981d912ae 0x7540778a9d0325 0x3be0ec89570226 0x23b254ecf5f0225) (w 0xe44450886301de 0x3be08788bd072a 0x18d41ac8b8312b9 0x258c07d87310da2)) (q (w 0x269c44140ef81de 0x43c45e82fd06b3 0x33464c888ec98a3 0x220c10080ef0665) (w 0x3be54e810f117a 0x7644ab89df0225 0xccc13588ec93bf 0x277c44182011526))) (q (q (w 0x135c20380ef1242 0x1932077c10f117a 0x1cac3ed85bf0b82 0x7644ab85270b4a) (w 0x2352135c6d70226 0x19c41008a0713fa 0x32b430b8e371106 0x1d2c4b28ad51956)) (q (w 0x22f413589631e7a 0x255c29381d5021e 0x29a2135c11303b2 0x191c3388695164e) (w 0x25946558cad1c6e 0x149c0ea88190e96 0x169608981d912ae 0x44c0ec8bdb12ad))))) (q (q (q (w 0x9ac2d245bf8dae 0x25142df896304d7 0x35ec4b240ef81de 0x255c08981d50e96) (w 0x37ac66845a583b2 0x3ec08788bd0ca2 0x253c2d289630da2 0x20645e640ef81de)) (q (w 0x7644ab811303aa 0x255c29081d50b0e 0x235207dc11303b2 0x38dc3388a0715da) (w 0x259456a8cab195a 0x83c0ea89630e96 0x255c293810f117a 0x2ff22e0c11303b2))) (q (q (w 0x3d3c3958a1b0c92 0x149c0ea8cad145a 0x17040ec89570226 0x13dc49045c192ba) (w 0x44c0ec8957145a 0x253c2e0894512ba 0x33ea077c0ef01f6 0x3ee3a589650b16)) (q (w 0x1702135c26b0b81 0x9ae13589630b7e 0x26c71b867d0ae9 0x161c058853f035a) (w 0x44c0ea88190b1a 0x27bc1d912ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098839976533167854894152990724),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(19,574473397201542202150809305240),(31,160627900459416695916788569122126245863430),(42,1582208708279871308746537518120969),(44,9740061028098951421956),(45,1582206226354241226135316910358532),(46,9740205152083120300036),(48,7969952806080905289881),(50,4381532844222661455497714086346886),(54,756688309946753156),(55,900803498022609028),(56,900812294115631236),(57,900812294652502148),(70,14942214005766452543494),(77,95668115996806),(82,3837319124235667931153),(89,974901),(90,574464631308560197744541761685),(94,1071986469257224337),(100,382836206641291283),(104,626472017155079314407454687366),(105,117658147291287),(117,163423802475811881415342080004),(118,207993875130454222513822023684),(119,126450682667028),(125,4665350387435372338295609844211748),(131,9371761230047985442942),(135,15436521574),(137,15436284006),(139,139102516625466),(142,102262970482746),(148,10256777031044749778962),(149,212949262803023434589264822288),(150,1139513522344337561),(158,7969961814379738636420),(159,819742003801809042),(160,963857191877664914),(161,963870386419859607),(162,534854781291855219797137703048),(171,100066363891861),(176,1148544913740710054),(180,222849155601905810708910620676),(190,8080516166485946712196),(194,6899861494824130748550),(213,1135006073687089211),(215,9408888917472400777350),(220,29017097570010325697298438),(222,140200283381930),(226,65289410679056260041703569),(232,95668317397126),(236,15435874401),(240,10847144907794861588519),(241,3726467505962992566307),(244,75566940559929319433240726),(247,126459139874987),(248,68310876637340193592213667),(255,119989614136321549866778630),(265,9408947486809692741830),(267,2028404381750012634529708617285636),(269,6899875012220888047756),(272,815242252061605928),(295,10846928735012546469922),(296,10847144907794660253730),(297,14462706750640181534754),(307,819750800968704162),(308,1035923583082487970),(309,126458132217901),(310,41543162098846422859991187079067631779),(311,1035927981531652258),(321,17114808551),(325,69822882502617717389164697),(327,8560194570494699405465),(330,4685752250888431706147),(332,30528623955072464741277704),(338,75566645439072129009426595),(339,71335294169246013408247942),(341,12349317254),(342,1126029112009703587),(349,76471457974645264393306246),(353,61963942288379895728021637),(363,1076457628526428294),(364,100067035119783),(366,1139541012483850294),(372,6899870508621260685452),(392,17282012691426659095524608977703845892),(399,1044962120432017571),(408,1098996520874254537),(413,101167217803412),(418,609136323243927384943985213586),(424,34088551759894),(428,69519433193250094852751405),(429,1139541012483833908),(433,101167352037526),(436,8523220020303370723478),(437,31435797935129352399659044),(440,64383085249239957564981382),(450,12550750362),(453,140203303690438),(461,119686534117683002794442758),(462,604185469892033728732838142116),(474,89070240825411),(477,1393940871913751135490910928358373325824638980),(479,887298196832829572),(480,109412279795844),(481,950348591616016516),(482,1022406185653944452),(485,2150185509078721673959301611405318),(489,3394597273064177868805),(491,11953868503918762827780),(492,11953940561512800755716),(493,11953940565910847266820),(494,11953940565911115702276),(497,69823436044571310682349701),(503,1026937276964864197),(504,116561655931021),(505,1026932878649892996),(506,1026937276964839561),(509,179226167279687),(510,179227241021511),(511,179227241136199),(513,14362935495),(514,15436677319),(515,15436792007),(525,74357535124988017411506326),(526,74357129229057803381031049),(542,14942340130748496445506),(543,102815948365981),(546,117110270763165),(547,292185285143130405016711774231),(548,986377388634980484),(549,9335088432028015059125),(551,128657491853447),(558,468429892825489444),(565,1062962225491771532),(570,563006585048506404),(571,126456052408487),(572,99517413531796),(573,134705677983913),(575,17115778057366090004492059910343041030),(578,1513262256791060496),(583,77078282319927483605622948),(587,972888033719558289),(589,1008921229187940496),(592,414381199403425812),(610,8560320693827207323812),(611,950371684984594581),(614,118761551593620),(618,65289853454972069885542548),(625,35667370430758767548620841),(626,1040434330542137494),(627,122610110759111),(629,999917878962077846),(632,17114685671),(635,609136020532992258751287369830),(638,1062975421309165769),(643,250093207523070283724399869958),(667,4353850486194484994118),(675,16783471058419256573356287085515055110),(680,262472305979671137239970709570),(681,2515323353119938016674011127701524),(683,2150175607069896720337866078683142),(684,4021719004379605180441),(685,95043462222458291947203576251559880482925205348466692),(686,12913288357932669026334),(696,1008928926708973726),(697,8449581680390569140357),(698,1144036915530088606),(700,29319956425911907836411924),(702,138552692973652),(720,1148547113099509926),(722,126458266624102),(723,9408965497909331353757),(726,8707908163813708046537),(741,1062977070777794724),(744,11342708889),(751,16912711807),(756,1148545463832297638),(757,1071984270166769830),(759,8781690628810659405990),(777,37782769240621044566695972),(788,36876296268389996135145517),(790,130307900006578),(791,131403183644834),(792,4612154448320548937796),(797,123315045777652445849600045),(801,8449568153097066619037),(802,269902968788186869195566759980),(814,68723436593188),(817,95811097744028966372655110),(821,1648378493627318318),(822,1648386740300103726),(830,140204243247279),(832,1144045712696983726),(836,160630226750391142434515309491985634607108),(846,2213875031462885302313),(848,1053962173935091798),(849,797228950245154852),(851,973056536625236998775969464324),(899,4685752250888431747114),(901,9335061363145344196645),(912,9335119977568653639776),(917,139105000063189),(920,2072812),(922,16980598910),(923,38387748704319311962431538),(930,17114710238),(931,97318121750662),(932,77078245480477030331277474),(934,66196215737750719667798148),(937,486445941139071012),(938,14352044320389790793794),(939,14499438098204019703812),(940,120409074057373),(941,14647012050793696116740),(942,14794586003383372529668),(943,14794766178158820032578),(944,14610172612439680614406),(945,15089733908562725355524),(946,15089787958356128956422),(947,193140408490553001469529890820),(949,968375087236792473),(950,3350793),(951,237708971168674583382570696710),(952,14462598659850004201478),(953,3186971),(954,14794640053176776130566),(955,3187055),(956,30830781559936236193562640),(957,797232802361991302),(958,1099002018566676676),(960,3252503),(962,14499618272979467206722),(963,137451504246947),(965,119793683695897768627044840258887435223044),(967,3252517),(970,1098979476296147091),(972,1819481190579929104),(977,311984466277949301900057903110),(978,89070240825351),(982,3252551),(983,3285319),(985,7563944286425543966854),(986,89070240825423),(987,14610298737421724516418),(988,116561655046169),(989,900808995714924616),(990,959369537115160733),(993,396363501956341780),(995,774708206148550700),(997,1148544911861538985),(998,623991301446949508844017041540),(1001,1144003375592931454),(1003,1026909785281298532),(1004,89070912028804),(1009,75566387153117803982545065),(1019,140203236565190),(1020,954852191243370580),(1022,810737003167514676),(1026,1490998),(1028,729666712316706840),(1029,529870376669163829950157144080),(1035,1286289),(1048,1134996176338190460),(1051,1139548708125474840),(1056,1384608),(1065,423386199433338905),(1068,128657491853468),(1081,604179121371021545778829172870),(1084,1053962173263708200),(1096,134702725193901),(1099,1053962173263740972),(1110,1053962173800874068),(1113,1053962173263806516),(1121,16980541566),(1122,34088551882774),(1125,101167217672229),(1127,14362787959),(1133,77077655108106030602166469),(1134,1148555356282478726),(1137,1053962173263855674),(1146,1026913084486623269),(1148,117111143162004),(1150,11812544665),(1151,9003042531802677936261),(1152,125908511531209),(1154,11611119769),(1156,8707894651364685938852),(1157,8449568162993812086937),(1158,16577421466),(1160,6899879515820582477958),(1162,140200283357354),(1172,1135035763589218428),(1175,99517144014869),(1177,1139541013557887076),(1178,7933005268139478556820),(1180,135252212621478),(1182,76472380334370796231393426),(1204,1031443076219551945),(1205,123159665344601),(1206,123159664853081),(1207,123159665246297),(1208,3468384250457521315862),(1209,4058752127206357917737),(1210,32988905807891),(1211,96768365928601),(1212,837765198806908986),(1213,138551887667272),(1214,140204511764718),(1215,2150158270771006118228631549427716),(1216,16980590839),(1217,16980590821),(1218,32989040254996),(1219,1582191373794258791636246970105860),(1220,1026915284316102803),(1221,3984965149814423920681),(1222,486445391383207977),(1223,16980443365),(1224,32989308690452),(1225,454896551404675113),(1226,1099005318040756393),(1227,127008962420909),(1228,463904850171019305),(1229,1067421839351578684),(1230,123706736386182),(1231,1417376),(1232,14698373267),(1233,454896551270432813),(1234,563005482315694125),(1235,270245118056177705),(1236,4058752127205888016406),(1237,959366238378950813),(1238,76473561137647501788217446),(1239,11342700697),(1240,4949492321115697447237826419957798),(1241,604186980938614244832480403494),(1242,126457260343401),(1243,1098997070629601427),(1244,1098997070629642387),(1245,9076798002144061595846),(1246,117661167190105),(1247,35667370430758769427669033),(1248,100065961246871),(1249,9335160511064274591925),(1250,117110337872019),(1251,9076770979996407218326),(1252,140204713083116),(1253,2150158270771006118235229424582662),(1254,122606016749714),(1255,134702322122836),(1256,1049449226176331828),(1257,130857723297961),(1258,837758600931737658),(1259,7859114700806403817619),(1260,567045152502920110435027959940),(1261,954858789118541908),(1262,1099003118145413316),(1264,8412530542063915925548),(1265,134152566546579),(1266,1098979476296114323),(1267,1139511872942653588),(1268,1148520721598955670),(1269,9408839395470833500310),(1270,1062977070509400240),(1271,125909182521517),(1272,391859901389021204),(1273,47834460618772),(1274,8302007694811517321352),(1275,1098998720098902164),(1276,125906430894243),(1277,1098979476296245411),(1278,32989040255012),(1279,8560190070743765426328),(1280,139104127500332),(1281,30240126828564),(1282,574469467638996418572978274436),(1283,140204511707319),(1284,56631627382820),(1285,70124191579785292424700040),(1286,8560077475255120322696),(1287,8560320698775009566884),(1288,140204578537635),(1289,8523368657784919367830),(1290,17114833127),(1291,1139537714687156393),(1292,1139513522411446436),(1293,76473782489601626668155080),(1294,9408965495707892056198),(1295,76473782561595990196428820),(1296,463922444504834121),(1297,1098979476296278179),(1298,9003074085041173471428),(1299,8560118008751278309512),(1300,8707705475438841536675),(1301,8560118009301034098824),(1302,15101141145),(1303,123708548292761),(1304,16980590805),(1305,382835108740366361),(1306,31435502800738821360656454),(1307,124809067012244),(1308,1126002723126517919),(1309,138001259675772),(1310,1139528917520195737),(1311,139100369002659),(1312,4612122915975459274772),(1313,126458938130534),(1314,1031448024021803206),(1315,12349415584),(1316,31435797948646747076239365),(1317,1062977070777671843),(1318,887299847174111366),(1319,69823915659915026832359586),(1320,123707407597725),(1321,959366237170933900),(1322,69822948237334),(1323,1148545462288375977),(1324,396363501016604692),(1325,4612140928723895885849),(1326,4353854988144777797654),(1327,139653010940059),(1328,499958389288804420),(1329,16980418724),(1330,797194311400996900),(1331,59380540940324),(1332,11879563398),(1333,140203236311206),(1334,1044961020786090153),(1335,140204712591543),(1336,1099007517265797316),(1337,1053962173263577112),(1338,1139541563380924624),(1339,95668317429894),(1340,604184865318366881486395056292),(1341,8560320698775009304709),(1342,1040457422299799716),(1343,9003042551046480740557),(1344,11342651537),(1345,982962172559663828681745285124),(1346,137451504328858),(1347,382838957232390169),(1348,842273746102460541),(1349,3800358072196287201288),(1350,3800484172986323378212),(1351,64874877435911),(1352,1040457422434017446),(1353,32439150157865),(1354,73753035317191153861173381),(1355,9335097462319765684400),(1356,328785314464317460),(1357,70730425507637967457575008),(1359,531457195314110505),(1360,923333042709495965),(1361,65965048824849939653355528919397318662),(1362,73752924623208766164541604),(1363,1139523416203927700),(1364,3247009808025748152345),(1365,524947030216778343764529938564),(1366,9003074084491282948260),(1367,65893320078455522309865618),(1368,16980287614),(1369,3246955742287815188500),(1370,1108014716520554662),(1371,46733271146515),(1372,137451504328874),(1373,130857454665837),(1374,31435797948646748888268820),(1375,138550545735732),(1376,486445391383535689),(1377,414379550068875332),(1378,17047142519),(1379,1099008066954502308),(1380,1031423832416952468),(1381,125906229543081),(1382,1099004218328064201),(1383,50583374045204),(1384,1040432681274704041),(1385,122608030015634),(1387,1044934630695026852),(1388,959367887847833757),(1389,81917643235378),(1390,531485236082286662),(1391,97318390186118),(1392,463926292795432998),(1393,391847256133091353),(1394,3394597273062567346196),(1395,68723436593172),(1396,454893802491289620),(1397,1582191373794443236556237485244420),(1398,562980193548214308),(1399,328789163828871193),(1400,4612122915975459389460),(1401,255045572327589054522597621764),(1402,1130504673822130342),(1403,604183958144391328747247272070),(1404,129205167120538),(1405,31435650374687562276347921),(1406,135804183290052),(1407,531454996156563478),(1408,1098981125563646100),(1409,99517145055380),(1410,73752740097214086483476628),(1411,2072787),(1412,17114710195),(1413,77078245471474781429055651),(1414,1148545463832297670),(1415,3246874668697624141832),(1416,887259710033141842),(1417,3247018800378709966856),(1418,14351864145614343290884),(1419,77072821426076394918961177),(1420,1126002723462176941),(1421,842261101785809043),(1422,75566866754954021060403378),(1423,12282306720),(1424,139103724937412),(1425,4353827965997123420182),(1426,270246217769132073),(1428,5172623589183428988410565947179156),(1429,1026913077574344741),(1430,117110270763156),(1431,12282232985),(1432,1062975419295539364),(1433,9076798002144061104275),(1434,3837377677628765667349),(1435,454892702778335252),(1436,680108418610380838),(1437,729669461565677620),(1438,1148547111555825837),(1439,1441825),(1440,1148544912532775088),(1441,12349448352),(1442,34088551882790),(1443,9003078578194030895252),(1444,463904850171043881),(1445,1026915276597567525),(1446,123155503587413),(1447,123158724812885),(1448,1148547662922703024),(1449,1044961020786090148),(1450,17614096554156082120578501895277133830),(1451,1148520720055378054),(1452,126455314186407),(1453,6715425587531502321816),(1454,382838957366747161),(1455,1135009372759621693),(1456,139649520476204),(1457,562980193548214313),(1458,129205167120557),(1459,8191327264457341984921),(1460,3837377668281373466660),(1461,17046929533),(1462,100617260425342),(1463,7969822189595405746312),(1464,1031419433027993733),(1465,117657945448533),(1466,140202632421553),(1467,140204511649967),(1468,140202833797321),(1469,31435797935126603150729241),(1470,3984965149811403948052),(1471,8449410519962276364451),(1472,382838957232504857),(1473,486444290798067748),(1474,31435797948646749693878342),(1475,3837386668332527419400),(1476,139104595951660),(1477,8781690607368437842089),(1478,1112518865702125732),(1479,4353823444802960932889),(1480,35666780062882019517325337),(1481,9002970490153370550413),(1482,138548666441752),(1483,89070643503128),(1484,207996898847158477818741964804),(1485,4353927054535982620710),(1486,604179122219715898804582826132),(1487,14647012061241271173124),(1488,120409074098333),(1489,986391134744920196),(1490,1507497),(1491,67103352950441143751065734),(1492,109961364119641),(1493,123158725328985),(1494,1144024266716463193),(1495,134702725218458),(1496,463904850170945558),(1497,6899906537417675579526),(1498,140204511682743),(1499,554626153516774707917492453380),(1500,138003206545556),(1501,117659959255191),(1502,1026943871617933408),(1503,1148547113166889158),(1504,69822948237350),(1505,3726571092053426774041),(1506,604184865318429938479321612420),(1507,3837170490052855488520),(1508,1582191373794258791633498526580740),(1509,77078245480402807456981017),(1511,139104126533676),(1512,9297974263098257735804),(1513,139100368863256),(1514,815240603533221972),(1515,8744225120831488237609),(1516,139104596951092),(1518,9335119983066211516460),(1519,3837107435809445978117),(1520,3579064689608527872017),(1521,2072685),(1522,2072749),(1523,30528623955072462795079700),(1524,463926291654434857),(1525,900805694293991495),(1526,123314344747336099095494722),(1527,463926292661215268),(1528,1499305),(1529,71335072974972307956236436),(1530,517490372219237601657057779737),(1531,3394597273064513642521),(1532,486445391383273513),(1533,144294679174493007316924108101138809782288),(1535,609121814252091692985545334792),(1536,40878588658345829868817308748528033828),(1537,9003074084491283243209),(1538,436899197540278292),(1539,7822230224806176006290),(1540,65300374034207100688569364118008643590),(1541,139104597410027),(1542,486445941138989091),(1543,10883876259756947587076),(1544,4021804587618616844308),(1545,604186074318050032504494243974),(1546,3247009785483343634437),(1547,134152700993684),(1548,130307496837164),(1549,4353900032386247475235),(1550,3837251552646923583513),(1551,8264956587270854148140),(1552,468400752277372933),(1553,3247018800379112661012),(1554,134152700993700),(1555,100063477383175),(1556,3984965149811403989012),(1557,118479416146543790589607942),(1558,382838957635182617),(1559,1310769),(1560,16980590773),(1561,1148553157460459676),(1562,123709957939360),(1563,51682885672982),(1564,1139541009933041716),(1565,3837125451857222836232),(1566,139105067180132),(1567,2072781),(1568,140200014946470),(1569,531457195313979417),(1570,8707800064226498027677),(1571,134698496720948),(1572,9003074083389556687011),(1573,1148541614467711136),(1574,12282405024),(1575,9408938480160462266546),(1576,8486299467119558279213),(1577,564532698138107373520033136656),(1578,99517815881782),(1579,31435318297265438485454873),(1580,1008905833206161504),(1581,31435318265738591692202009),(1582,562999987106652228),(1583,3246847647099859902472),(1584,7527046287531403542660),(1585,55617266090219750353051716),(1586,250093812170447533423001124868),(1587,140204243247326),(1588,968391031162069145),(1589,499956736397221924),(1590,4501537032622934736915),(1591,1139534415213011092),(1592,1062978718635786415),(1593,481942341511651369),(1594,75564763641462789311365272),(1595,123709488177312),(1596,9371666634660507205704),(1597,81919455436868),(1598,61661563200969705971122308),(1599,8781713156154645340357),(1600,923346236244992148),(1601,963835197349601359),(1602,32644723754743982111301685),(1603,4501537039771236974642),(1604,7379512870086816972872),(1605,81922005360693),(1606,69217681669002059599462444),(1607,1031425481885515820),(1608,1148544913942192343),(1609,1044961020786155693),(1610,609136625549358428175966994597),(1611,4612154448320548675625),(1612,17115392654439071734985798684571410457),(1613,1022435876964696212),(1614,604185469892033728732838142157),(1615,70126147119328882098208916),(1616,391847256132993049),(1617,14499438109751106387972),(1618,887309743919513732),(1619,9408668240540568248489),(1620,100616656625798),(1623,1098997070630109317),(1624,604183655912945438888224719048),(1625,8560302678878136598664),(1626,688330328327437770552456183826),(1627,7822162666963474751634),(1628,128654404575399),(1629,1126002723126485139),(1630,140204712902839),(1631,454892702778163205),(1632,212947450041573385342862540804),(1633,1148555360443162791),(1634,160627567726412864958653021312499385942020),(1635,567041827846105093127747567750),(1636,73752334255334215747051668),(1637,125906229469332),(1638,16980418686),(1639,9076838541686392299686),(1641,11990680904179520684036),(1642,139650259034238),(1643,35667112099754152328241177),(1644,35667370430758769427931209),(1645,604186074354943536047022768328),(1646,9002970490153102155909),(1647,9408938485109069856946),(1648,33249297426088779860983830),(1649,1098997070764351684),(1650,7895737939986670592079),(1651,454892702174224403),(1652,1031443076219084933),(1653,3837161484503136673800),(1654,609131789255712101706524459157),(1655,127005875265686),(1656,2393542227302386215730607370190868),(1657,6161744005855139651654),(1658,8043699253277296402579),(1659,6715371477258046119973),(1660,623990696393527666154492207129),(1661,3984965149811873849380),(1662,106179065827373837923690248959914928029700),(1663,110621361574202984026677284),(1664,9113790569483148492948),(1665,1031449121452834983),(1666,973056536625205464232729034756),(1667,35667112131297494145056841),(1668,118780098020886115820675078),(1669,382836208453320729),(1670,671084725137514504),(1671,1126021967331369107),(1672,11419141317886702109080378855371554576453769150468),(1673,3247018808627530489881),(1674,1582191373794627758048966672064521),(1675,3800421132487614578713),(1676,138549740429352),(1677,140204712960173),(1678,26599578012716136682168328),(1679,35667112131297494144983062),(1680,1071986469189820585),(1681,138002401026172),(1682,9372080991117005791285),(1683,8449617691592382103648),(1684,7969822190145161576581),(1685,1108014716453175462),(1686,140204243165403),(1687,71335183677956398759051412),(1688,3246955748884884955141),(1689,140204511772847),(1690,65289853518020814125973636),(1691,64986552030362043277246598),(1692,1026920231715643492),(1693,9371761233896812986494),(1694,828762948495499414),(1695,8560320691625230835845),(1696,130307497607301),(1697,129208119943341),(1698,1107986675685277831),(1699,7785341243557791547526),(1700,1139531116745236628),(1701,8781695137358022049953),(1702,31435650374687562141933576),(1703,9003056068993060470853),(1704,604184865318240770800217137285),(1705,101166412439686),(1706,9076640358562769789097),(1707,8264983616569360810080),(1708,7268485587786690797638),(1709,959367887847719045),(1710,1107988325019869350),(1711,3726638666391285735444),(1712,1144042962843959422),(1713,3837377684774920298501),(1714,3800421132487614603289),(1715,8449581680390569533588),(1716,941344691298836612),(1717,3800358068347996520473),(1718,67706635115482810118455392),(1719,16980418747),(1720,76773689407023226968768638),(1721,8080516171984176128148),(1722,130306759041148),(1723,463901001746030614),(1724,9297974255401676275756),(1726,1107986125593714838),(1727,130307497607292),(1728,1148544913002537128),(1729,119988322805682997972582406),(1730,563006585048506409),(1731,567041827846181647724343140486),(1732,16980336821),(1733,38387195193896963911598121),(1734,6899875013320668119180),(1735,8781713130314444120229),(1736,391847256133115929),(1737,1099007517265797284),(1739,130857454641328),(1740,17114620126),(1741,140204242854063),(1742,1126029112009703599),(1743,38085258972452033805811718),(1744,3579064689608527888401),(1745,16912539775),(1746,7822234731705210650708),(1747,2072811),(1748,9003042531802678059156),(1749,64382126009540375590707349),(1750,1310865),(1751,3984965149813551734804),(1752,486444290798067732),(1753,1044961021390299300),(1754,1031441424669900933),(1755,140204242788527),(1756,1031441426414936227),(1757,16980287675),(1758,53199119402182096639008866),(1759,54429986775078),(1760,1148541615004516551),(1761,1026937274548166740),(1762,99516809453721),(1763,531454995149824019),(1764,486445391383273517),(1765,90716957892709),(1766,125906229469350),(1767,32439150157860),(1768,55529297059885),(1769,4353679326865300561939),(1770,3837377660033761067016),(1771,572013781484757033),(1772,73753072138612911350522004),(1773,8449451058406706356308),(1774,270245117720600596),(1775,9261373532570748764310),(1776,125357748953229),(1777,9372044967270675587198),(1778,959369537316626589),(1779,1031423831544315944),(1780,571997517122971441599870042246),(1781,139104597409979),(1782,626453277144555715635190382632),(1783,160626238498426985074362314996870866403332),(1784,887268507200036900),(1785,123615100264523036400721926),(1786,1139513522411446420),(1787,1031443076219478164),(1788,4320675717936463994628136173281428),(1789,130857723297937),(1790,1053967671761666148),(1791,8264871014483444801632),(1792,1026915284315185189),(1793,140203706245335),(1794,74357940935343790536409266),(1795,8560230603689764896913),(1796,17114833140),(1797,819750800968704165),(1798,396351403905458184),(1799,69521647352004485703180361),(1800,7711207445555250233352),(1801,12349530247),(1802,8707894651364685750405),(1803,4990042282624419420395920449667224),(1804,9408965495708496035974),(1805,140200283185299),(1806,8264956589474239889504),(1807,1053962173263970376),(1808,1053965472738410592),(1809,1148547662855405769),(1810,60755311598652198971572358),(1811,17114833125),(1812,17114833109),(1813,1148555359436939479),(1814,75566940623002805772632227),(1815,139654889193569),(1816,4353827965996116385811),(1817,76473634906640188268044466),(1818,269896318663066720822047588356),(1820,8449581680390435315910),(1821,31435318297265438351237137),(1822,8634058128326315778182),(1823,73753109054622356045709513),(1824,1053968221517553861),(1825,7785057475544413298758),(1826,9335025395928627650713),(1827,77077286047093522690736214),(1828,579421832369809290518511001762),(1829,130857722839121),(1830,9334520931187173916692),(1831,2576158204948905274243567503949862),(1832,8412616112100734443564),(1833,3837377684775725506565),(1834,604169449632310616287762726980),(1835,986391133470040212),(1836,999917878961954963),(1837,1130529414847094932),(1838,4161200135),(1839,3800484190580187258921),(1840,8449559144797226287238),(1841,495452590638030889),(1842,9335119974269716103252),(1843,8191327264457341788313),(1844,887303694256808068),(1845,454910295165779973),(1846,815246651652546713),(1847,215511124738119),(1848,970580657874948922719985008662),(1849,9002839869818506813524),(1850,9371761230047717007486),(1851,1031425481885515909),(1852,1031425481885556869),(1853,16980541627),(1854,1783493626253754412),(1855,67401968339036117913903126),(1856,6678527593585029709868),(1857,138549740183592),(1858,1135006622772535420),(1859,9334507393999207432212),(1860,7416383844085530919048),(1861,382838957232463877),(1862,30240126844950),(1863,531485236149411907),(1864,3726656682439264059469),(1865,130299040931876),(1866,139103590449321),(1867,9002853380617992831109),(1868,130857723297841),(1869,139105066909852),(1870,139104597008557),(1871,16980254925),(1873,4949482416688578056022603790172324),(1874,75566940623005555088785586),(1875,31435797948640151952490501),(1876,73752444949314402407129222),(1877,73752444949314403682238598),(1878,8265100700813488201824),(1879,959361839124422789),(1880,1130529414847176891),(1881,569520125813280629222543794201),(1882,74357940935341590908985522),(1883,8265100711259184210016),(1884,7859141737248580796456),(1885,3837386660635610472456),(1886,631424986976054345316255056024),(1887,69521130654045624221376537),(1888,887297098059513989),(1889,19608202219155280939571775580621897732),(1890,16980418779),(1892,16980418761),(1893,9261364529218845106300),(1895,16980074677),(1896,140202833797307),(1897,1004350551364132889),(1898,4612217497065594961970),(1899,131403183644837),(1900,423386749323616326),(1901,123160269340827),(1902,17114833077),(1903,16980025470),(1904,16980590771),(1905,1139541013557887132),(1906,138550947840058),(1907,1071982619355881673),(1908,1148555360443523231),(1909,139104127500388),(1910,1144036915261628574),(1911,1144052309028421790),(1912,9408947483511224983702),(1913,1044961021591658672),(1914,3837377660034230853640),(1915,463924643527991334),(1916,427876053152079903),(1917,8449437544858776797320),(1918,8449437547608025669768),(1919,959382731590189211),(1920,604182446913329839115018109076),(1921,963858841145106578),(1922,69823915650907828718575762),(1923,959366238378950804),(1924,981886984153948306),(1925,631419546256495273124151230629),(1926,8486529189183997968420),(1927,1148544913740710057),(1928,6899861494824130789510),(1929,16980418597),(1930,1148519072331612326),(1931,74658069272249867607261336),(1932,3984951623619828949028),(1933,529902413682989954691817087001),(1934,1098997070630109205),(1935,73752444949314395561189429),(1936,1126002723126419603),(1937,4612082381929344245828),(1938,626473528976661823520239059092),(1939,9003065070144330571980),(1940,14362771575),(1941,4645231413423842996449994754637958),(1942,9076770979995400216723),(1943,51682885673030),(1947,4612140928723895820324),(1948,6899861492624906092678),(1952,140204511707351),(1955,125906632220841),(1956,563005482449936429),(1958,2072805),(1960,9335119980867188523110),(1961,35666558697446785321000982),(1962,4501275802401922957338),(1963,1098996520873828500),(1965,71333523232275341658792070),(1966,11342684313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2445022,get4 s2445022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2445022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13dc2958b831241 0x64c4d686350d62 0x7545538731031a 0x36c0ec89570226) (w 0x3bc135894510c6 0x9ae08788bd041e 0x75408780fb1179 0x18fc0ec89570226)) (q (w 0x83c1358963072a 0x3ee08788bd12ba 0x157c7a8426b8b4a 0x258c55387310b0e) (w 0x75407d852104d6 0x36c0ec89570226 0x26b207dc0ef10c6 0x218c06d81130da2))) (q (q (w 0xd62077c0fb01de 0x2d5c4768305072a 0x7644ab811303aa 0x3bc4b1874b12ca) (w 0x43c45e88631032 0x3ec1bc8a5081f7 0x2d5c476830518a2 0x75440c874b12ca)) (q (w 0x218c0ec89570226 0x22f40778963072a 0xbe452140ef821e 0x7644ab80ef1142) (w 0x3ee0668ad281df 0x14006874f002d 0x25e44f48821001e 0x11404a808f012e)))) (q (q (q (w 0x1f7a087c7f30086 0x1622089ce1306de 0xfe402b841308fa 0x30d43ff41d9839e) (w 0x2034089850503b2 0x384c1b687e70bfa 0x15d40e786f701de 0x10c02289e91742)) (q (w 0x25e408787f30df2 0x1f6404a808f012e 0xd940078005001a 0x11402189790636) (w 0x1fcc04b8095011e 0x44e1b78362821f 0x1462a83671a89 0x2e045cb41d98fe6))) (q (q (w 0x10c089426b801e 0x2a943e34113808a 0x7cc1048201102a 0x1f9c338844f0656) (w 0xdb458486cb0d72 0x1f4c7098b6d1a5a 0x276c3a8874b1022 0xc141c8811304d6)) (q (w 0x3440e81d90fde 0x254047800f000a 0x44e08787f3012e 0x1f9c5f28a930fd5) (w 0x44c08787f306da 0x1cba135c1d90fde 0x10c13583610d8e 0x44c36987f3008a))))) (q (q (q (q (w 0x260c59b881484d7 0x1fe43f780e7060a 0xd66007800d000a 0x1ae440a8a1f0ffd) (w 0xa341b086170c36 0xd643f3836d05fa 0x114020804301ce 0x3400287f9021e)) (q (w 0x9ac0ec87ef001e 0xd82087c7f30226 0x43c3ef836f1dc2 0x44c3f980450086) (w 0x1c3c61f844e821f 0x43e089810f0e22 0x368c08786bb1301 0x1fcc08786f31042))) (q (q (w 0x214c0918578821f 0x7663ce83968227 0x9e2135c0e3197d 0x15c5778a8b0ef2) (w 0xd8602b8b8686b3 0xe5e13b80a304f1 0x1fbc59d837502b5 0x71c020800f0086)) (q (w 0x10e3ad81d88083 0xdcc5cb8cd70fcd 0x766087800f06ea 0x128227bcad30319) (w 0xbcc1bd44a18a92 0x1f322bcc3af075a 0x29ac17e868b0b8e 0x1ae436087411cf6)))) (q (q (q (w 0x1c6448a83af0d96 0x1140078005001a 0x368c410458b808e 0x11a4233858b0e62) (w 0x23c00281930102 0x119e04b800f055e 0x3404a8441155d 0x14233808f18fa)) (q (w 0x267c63e4467933e 0x119c221808f000a 0x187c1878b5488cf 0x9dc0ec854f0a92) (w 0x2f540de8acf055e 0x9242fe8b630fde 0xb8417e80ef0fce 0x20341d683af14d6))) (q (q (w 0x343a587d31da2 0x200c01b800f000a 0x25c02380450ff6 0x119c06d810f0dca) (w 0x1ffa04bc7eb039e 0x20541078b83145e 0x1fe408a86d10fde 0x36ec73d8c310c6a)) (q (w 0x25c40e87130e62 0x119c0078005001a 0x1ffa04bc7eb039e 0x1fe461a820f1706) (w 0x30c45188ad30fde 0x20440a8711031e 0x369c32b8651089e 0x23c0078005001a)))))) (q (q (q (q (q (w 0x18d404b87eb039e 0xfc5ea41d98e62 0x2e5c3f3837b1aca 0x29ac0ac82fd01de) (w 0x1fec01b83ad075e 0x1b941a38047008a 0x25c4ea830b08ce 0x1f4c625880d021e)) (q (w 0x3c002800d0e96 0x163427a81d9103a 0xde227848d039e 0x15842c48b75075d) (w 0x343a587d3039e 0x76440e800f000a 0x63c221808083b3 0x25c0ec8183006e))) (q (q (w 0x2540478005001a 0x73c4cf4037839e 0x191c3494037806e 0x17c435a8e08811f) (w 0x11c02286ef0cea 0x39c1078a02808b 0x1fac40a87ef008f 0x43c5f28e271862)) (q (w 0x340028e290ff2 0x1d4440e8735001e 0xdc00b874f0fa6 0x2560078005001a) (w 0x1fac40a86351b91 0x1045f28e270e62 0x11407780950fbe 0x1d443a7881d0fa6)))) (q (q (q (w 0x140068037002e 0x3400787d9001e 0x1c647a04005800a 0x3e30480ee801b) (w 0x1a0201bc5d30809 0x174c20340418ba6 0x2562cd80ee808b 0x3ba04bc5e301dd)) (q (w 0x19d4077410f8bca 0x7662f380ee8307 0x3ba202c5ed01dd 0x17c407744078bd6) (w 0x9be2e9826e889f 0x11da134c5d304d1 0x183c07744678ba6 0x162e30580ee88ef))) (q (q (w 0x18722cdc6f701dd 0x183407745a58ba6 0x170630880ee8b7f 0x3ba2f1c6f501dd) (w 0x97407745e58dde 0x168e2d180ee84bb 0x3ba2f0c5e101dd 0x19ec07745e78cde)) (q (w 0x17b633f80ee8bd7 0x3ba2f8c67701dd 0x98c07744018802 0x95e12b80ee84c7) (w 0x3ba12dc25b01dd 0x984077426584ca 0x182650980ee84c3 0x3ba305ca9101dd))))) (q (q (q (q (w 0x2c34077460d94fa 0x184658580ee8c1f 0x26d230ecb4101dd 0x2e2c077464d8ba6) (w 0x11ee23d80ee8cdf 0x3ba33acbbf01dd 0x2d4407746779802 0x19fe60180ee8cf7)) (q (w 0x3ba340c7f701dd 0x285407746b59922 0xa0e14180ee8ddf 0x3ba37acb2101dd) (w 0x2ad407746f7958e 0x1f3652780ee8ef3 0x3ba3edccef01dd 0x265c077438b8716))) (q (q (w 0x1f9e5bb80ee8fbf 0x3ba3f5cd2b01dd 0x17bc07747ef999e 0x1fce6a180ee8bdf) (w 0x2d621a2c34501dd 0xf8c07747f78ba6 0xc7e18f80ee87c7 0x3ba3fdce2b01dd)) (q (w 0x1f8c07747ff9b02 0x16862d080ee8fc7 0x3ba401ce2301dd 0x13c4077480d944a) (w 0x20464ca80ee89e3 0x383a40acd2101dd 0x139407748198ba6 0x207664a80ee89cb)))) (q (q (q (w 0x3ba0f4c5d303d1 0x37a40774821942e 0xda61b480ee90c7 0x9b2441cc1301dd) (w 0x174c75f426d8ba6 0x22f62e98eb29143 0x385a3e5c7cb01dd 0x174c20d48d58ba6)) (q (w 0x17a62f480ee8837 0x3ba476c5d31e19 0x2b4407749219e0a 0xa2e14580ee928b) (w 0x3ba0b0c16101dd 0x2ab4077494f99be 0x257678580ee92af 0x7ba077cf0f01dd))) (q (q (w 0x174c22541ef8ba6 0x174e33c87448897 0x14443fc86d30995 0x20241df83c309ea) (w 0xdcc1d94809800a 0x166c12e840492c7 0x30f439849658b82 0xfec60d49799462)) (q (w 0xfc3d68aeb132b 0xb8c68a876106ae 0x17f4124827704f2 0x1b4c3be49978dd6) (w 0x4d41b78d288efb 0x8145c1413d827a 0x26e002809a935b 0x26724dac00513b1))))))) (q (q (q (q (q (q (w 0x14534499d800a 0xb5e00282d693ab 0x2d5a4ecc00515bd 0x145d949db800a) (w 0x284e0028ba693bf 0xf0a488c0051221 0x1450243c3800a 0x11260028448940b)) (q (w 0xefa1e2c0050789 0x145d143bf800a 0x5f6002817c942b 0x1d1a50bc005198d) (w 0x146524747800a 0x28960028a76943f 0x32a20d7c005035d 0x1469b4a2f800a))) (q (q (w 0x293e0028d349487 0x354a528c0051a8d 0x143bd4a69800a 0x1ece00287b28ef7) (w 0x2372535c0051c31 0x1403248dd800a 0x74600281d080cb 0x2bda1b8c00506e1)) (q (w 0x144314a77800a 0x34600280d090c7 0x220a53ec0051d55 0x147124883800a) (w 0x2a760028d869523 0x3caa552c0051d51 0x145264aad800a 0x2abe0028e3c949b)))) (q (q (q (w 0x3c42439c00510e5 0x147304ab5800a 0xa9e00282a6958f 0x3d6a568c0051e71) (w 0x1450e4ad5800a 0xaee00282ba943b 0x612155c0050555 0x178c3674005800a)) (q (w 0xadc13d41858952 0xaa40f842b784f2 0x28c02d41f18642 0x67c5468dd5059a) (w 0xc0c05983571692 0x2e404d405b8492 0x2e61d682d5034e 0x1cc256fc12314a9))) (q (q (w 0x197e1c7889d0cbe 0xd8a57bc3211aad 0x298c4aa43638262 0xcaa584c1f30412) (w 0x37ac47483050cbe 0x197e58486d10ca2 0x164c070853512fd 0x2df4710802107a2)) (q (w 0x195c60685bb0b6a 0x24b439886350c92 0x2504584880f1206 0x9c432f8bbd12aa) (w 0x197e1b783b08b27 0x217a2c9c59312b1 0x164c43f82fd12ee 0x17d433d4593907a))))) (q (q (q (q (w 0x1c2c4aa4b0b8be6 0x1c2e50181f314c6 0x69e09f81a7075d 0x217a385c0e70e15) (w 0x1c2c586c8d1145e 0x1c2e2c9894112b2 0x23a432b87590e41 0xcbc18083050e62)) (q (w 0x25040738b0910be 0x1c2c2c9895910fe 0x1c2e21f8eac8b27 0x2c2657b817d0711) (w 0x1a52556c5291559 0x2c8617e86490bce 0x2c82593c6730135 0x7b41ae4b218b82))) (q (q (w 0x1b4c71f41ed8d7a 0xeb4176877a8d7b 0xdb438983ab150a 0x1c3c61f8e2085db) (w 0x1dee4ac85931462 0x26a59bc7111461 0x2cdc3bd4b3b9dd2 0x356a2c9c9590b26)) (q (w 0x1dee4e280171c3a 0x101a4e2c51b0c11 0x1e546b64b418b82 0x23fe08088fe96a3) (w 0x217a5aac4011e59 0x1c825abc8b90216 0x30fc39787310e22 0x25642c988b90daa)))) (q (q (q (w 0x1c86007898e8b27 0x25661d581bf13a9 0x248649080f910c5 0x2d6618b8319002d) (w 0x3262511ca231d6d 0x2b4234ec30b0d3a 0x24444ec82bf02de 0x2db604a86ce9223)) (q (w 0x2dd633d8d970cc9 0xf9464f84c509a5 0x194c5f944c58dae 0x1d325bbce211c82) (w 0x364c69f8b770882 0x25023a6c6170dae 0x20f442f874d01ce 0x2542f4474d81b6))) (q (q (w 0x2c9443f4b87801e 0x2e2e2c9889d072a 0x2e1c4d2c9a512a9 0x256a5cbc3030b26) (w 0x164c5cb8ba38e96 0x365c7104b97847e 0x2ece33e8679174f 0x22725dfc6791c06)) (q (w 0x23525e6c59315da 0x1c54247856f083a 0x1bc450e809b0d8a 0x2745d186f1177e) (w 0x20f46c88ec31296 0x185c143828906f2 0x464496890305fa 0x2e5c7a48955047e)))))) (q (q (q (q (q (w 0x2cc1818355168a 0x2f340f9820d0b26 0xf12143c89d1716 0x2d8c2c943558b3e) (w 0x26942c9441d913a 0x2e9a46ac89d0606 0xa0c278871705fa 0x313c72049a58306)) (q (w 0x2e8c30b89a49717 0x107443f88d50b26 0x12a407984d0934b 0x87c1188045140a) (w 0x1b5c0358a9d1216 0x36c4c24a0587ca 0x28144b684a909a2 0x22742c9839507ca))) (q (q (w 0x269420e887f0c2e 0x281646a86d709ea 0x2a7636b8adb1ead 0x1b5c2c983951e3d) (w 0x2274502896f0952 0x37fa502c4f511aa 0xbf41bc89351456 0x2d345a7885f00d6)) (q (w 0x185c502894112d6 0x24d620e887f11aa 0x217c4bb8b811079 0x164c18182fd072a) (w 0x28161818a9c92d7 0x3b254ec2d30cd9 0x7ec1968adb9c62 0x24741fc89fd041a)))) (q (q (q (w 0x28144a580451216 0x2cc481880f028e 0x25041818593072a 0x1312485c87f12d6) (w 0x2bb419681f301b6 0x164c1ca8b17123a 0x185c4ad883d0606 0x242c43f896b1282)) (q (w 0x107446a89a5126a 0x7cc5764a05913a 0xe7c474832d0e9a 0x21fc1818593072a) (w 0x23544d289351216 0xa1e44e8287083a 0x123c3a1856b16ed 0xcb40f980db1b26))) (q (q (w 0xc0c2c9839515da 0x28144a586f10dae 0x2504485828712b6 0x185c4d2893512d6) (w 0x227420e887f11aa 0x251220ecb0d050f 0x276a247c36d05fa 0x366c42f874d944a)) (q (w 0x256c3798a9311d2 0x227420e887f0e96 0xa1e14388d10b26 0x372220ec31b1e29) (w 0x2e8c2c948d58c7e 0x24d63a585929217 0x25161ba81c70759 0x382a4b5c2871172))))) (q (q (q (q (w 0x25433d85c905aa 0x1c5c14149a5970e 0x2545668e21140b 0x2d3e7018402961b) (w 0x191c58686531c42 0x2540c1860f134a 0x25ac42f460f801e 0x1b6c75b834092d7)) (q (w 0x2b661b98ad8961b 0x24745bbc3e509a5 0x7cc6938361095a 0x17f436d896b107a) (w 0x22e25cbc2871172 0x17325d3c2871e0e 0x1d041f685cf0d06 0x1b2c36086c716b2))) (q (q (w 0x21fc3078b97174e 0x234414388b90db6 0x1b2c53d8b58972f 0x8bc30b8373161a) (w 0x2e5a586c2871172 0x22e475b86db182e 0x60a586cb0d050e 0x2e5e2748745006e)) (q (w 0xc5c10e83730681 0x2efe3628740974f 0x2f3644e82051be1 0x87412b85c115ad) (w 0x2fce30a8a0e97b7 0xfdc40e85e31e01 0x3c04a83c70822 0x2eac3038057160a)))) (q (q (q (w 0x1b6c4b5883d123a 0x349c256887f0216 0x12b45bb82871172 0x22e408586db1a4e) (w 0xfb45ac4b77850e 0x3c5bb89ab0b9a 0xa1c45c86db012a 0x2f04586895a96ef)) (q (w 0x26ac3de831711d2 0x11144028b770492 0x217c0858ccb10fe 0x2472586c2871172) (w 0x1b6c2694bfd86c2 0x300614388b90216 0x12b460083e517f9 0x17f458681f31a4e))) (q (q (w 0x42c665887f16ee 0x22e442f8445100a 0x2c364b5883d050e 0x164c44e863f1b95) (w 0x21fa5bbcb0d12aa 0x42c5bb8b03131a 0x18fc14388b910be 0x164c44e8b0d12aa)) (q (w 0x2ff652684d296ef 0x60c5df8bcd09a5 0x21fc5bb86db0bca 0x164c44e863f177a) (w 0x217c0858b0d12aa 0x164c5d182871172 0xdcc5d3877a961b 0x1b6c42f810b161a)))))))) (q (q (q (q (q (q (q (w 0x2d423bdc2871172 0xa1c45c885f06e6 0xc4c1b38340961b 0x247401f8e468683) (w 0x18fc1028753135a 0x203c3078955177a 0x14442c9889d1206 0x20f443f877b1282)) (q (w 0x183e46886e512d6 0x22e460b8b0d1216 0x344ad4b51850e 0x2ec44d483a30cce) (w 0x924621811f11d2 0x1b944b5883d0bfa 0x366c3a68c3296ef 0x9ec02887608e9b))) (q (q (w 0x1a744cb4aa39546 0x6cc60a8bb703ea 0x2a8c17082e5075e 0xc2c54f83570236) (w 0x1bc43a688e90726 0x22744968903101e 0x14442c985fd0492 0x25ac41e877b1282)) (q (w 0x1a765d18b770dca 0x2c3443f859316a2 0xa1c45c8c1711a2 0x1ce43a2895a932f) (w 0x2ec44d4866716ef 0x252c42981230aaa 0x2d442fe8249132e 0x2c3443f8c1711a2)))) (q (q (q (w 0xa1c45c877b1282 0x299a4cbc96b107a 0x263443f83731196 0x265c36c89550c7e) (w 0xa1c45c8593113a 0x1acc1418ba29197 0x232e4658593132e 0x22f44f986151a9d)) (q (w 0x894612859f1296 0x1b6446580db18b2 0x1dec4a08d8512aa 0x22742c9896b107a) (w 0x234434e82871172 0x232c62c8225184a 0x164c6c289550db2 0x21fc14388b9113a))) (q (q (w 0x22f611f8ad68d3b 0x316412a8a250759 0x1a741b988cb10be 0x247212ac2871172) (w 0x250456b861b1032 0x227431f869d0ef6 0xa1c45c89550b26 0x1dec10e8c588ef7)) (q (w 0x232c14388b904aa 0x945ac421d8d3a 0xbf44658efd1596 0xa1c45c869d06e6) (w 0x2f6c62c421d843a 0x1a762cd8d5c84ab 0xa1c45c826318b1 0xa0a131c21d1196))))) (q (q (q (q (w 0x1dee10e860f0d66 0x98c3a5895b04aa 0x232c14388b90b26 0x1de45ba4255843a) (w 0x2e1c3bd82fd0b82 0x1d2c4ad81830bca 0x95410e85930e3e 0xc4c2cd835c84c7)) (q (w 0xa1c45c825504c6 0x183c5d14255843a 0xd9c19c821d06e6 0xa1c45c88cb04aa) (w 0x32ec00b421d8b26 0x95610e843f15ee 0x98e10e82f312ed 0x185c16282db0d29))) (q (q (w 0x3882143c22b0caa 0x1364325894b0ad6 0x176c1ab8aa1058a 0x164411f827f0d5e) (w 0x1c0433782df0bea 0x29a437285930616 0x19e42e98a2f11a2 0xa1c4aa893512b6)) (q (w 0x87417983af144a 0x2ecc1428aa0850f 0x874378856b1c42 0x1f9c125816885b7) (w 0x1c5c1ab80e301ba 0x15c409189850a6a 0xa847aa82db1296 0x203c62182870522)))) (q (q (q (w 0x1c04131883d1206 0x234437281bb0616 0xdcc45c8391145e 0x28942e9859314d2) (w 0x256c10e82f3075e 0x192c54d4263926a 0x87456a8ab50cb6 0xa1c4ed8ba2850f)) (q (w 0x87417982918b26 0x33b2131c26311d2 0x2cea16dc5e30802 0x118c24d43398e2e) (w 0x98e131885e89b3 0xeaa26cc0b109b1 0x173a307c2f906ea 0xf1c36c82350caa))) (q (q (w 0x2fdc25e89551172 0x8742c786a90b22 0x108432d8c448cdf 0x2ecc71085330846) (w 0x1bc470184ef0cfa 0xd5c4a5849d0232 0x1c0418588530d5e 0x199c2e988e90aaa)) (q (w 0x1764512828707ee 0x164c124899f0bb6 0x1b8410e82f910be 0x20f4131887f0bfa) (w 0xa1c47444219282 0x22e44cf80e715ce 0x87417c859306ce 0x305408d8af28847)))))) (q (q (q (q (q (w 0x6cc1ab854f0a92 0x10844cf86ab0cde 0xeac21188d10492 0x217c2c9892d101e) (w 0x1b845a6821d05f2 0x250441e826310fe 0x217a210c5931746 0xa4610e82f90522)) (q (w 0x2552211c99f0439 0x3c34b891d17ea 0x2ecc32d85f308ee 0x1f9c33e87171c42) (w 0xbe4131887f0bca 0x28945d185f1043a 0x217c2c98b4d0846 0x10862108941107a))) (q (q (w 0x108e10e81c713bd 0x87232fc2f90cbd 0x1086210885f120a 0x6ec51289d91b19) (w 0x396c0c98255046e 0x10fc75686d710e6 0x3a5a337c421043a 0x217a33ec6db021a)) (q (w 0x98c192837b0556 0xcfc1198b588ef7 0x108436d821d0676 0x13742aa8b769033) (w 0xd5c4d486ad0cce 0x252c4b681231762 0x21fc12486e10bf2 0x3952439c83d04c6)))) (q (q (q (w 0x13441e383e716b2 0x98c43f85f90db6 0x21cc28d84a90b22 0x2276210895511a2) (w 0x1dee44e877b1171 0x2824501802100b5 0x340244ec2090bf2 0x197447448cb8d62)) (q (w 0x24b4407889c920b 0x51c131887f0812 0x22e41ba8818913b 0x2554468877b113a) (w 0xbe41b783aa8ef7 0x82432e4819843a 0x23a4131887f0b26 0x1dec59688b90522))) (q (q (w 0x23a2148c9550842 0x164c1c8885f0e16 0x1c2e1998421043a 0x21fc45c877b8412) (w 0xa4406d895504c6 0x1b6c1b38a22913b 0xa4444e8421043a 0x21fc06d8ae8913b)) (q (w 0x1bc45d1493584c6 0x2fa41fb8ced1283 0x414131887f0b26 0x12a446889351172) (w 0x414439851b0842 0x227446889351172 0xa4614889550842 0x98c3bdc77b10fd))))) (q (q (q (q (w 0x10845ab80db12aa 0xb846a583ae90e7 0x9247318d6b0cce 0x98c43f895511a2) (w 0x20f45968291123a 0xa4413185a510e6 0x3d5c4a5489d8842 0x227440c88d11cbe)) (q (w 0x24744aa826310fe 0x108436d88730522 0x2a2c2058be890e7 0x15c40c883c913b) (w 0x16442db889d11a2 0x21cc45c82090bf2 0x21fc4aa8291123a 0x1244710481984c6))) (q (q (w 0x2e8c38c867114d6 0x20f4673897f0a6a 0x175c1fc894b18d2 0x90c34a869b0cce) (w 0x206413e827905c2 0x18f431b889d11a2 0x358c2db88e90c6a 0x22e4104865d17f2)) (q (w 0x203c37085a510e6 0x164c210892d1206 0x1644131887f0bf2 0xa4401b891d12aa) (w 0xf9429489b48523 0x12245848e208923 0x197447482f90d36 0x167c45c81f3046e)))) (q (q (q (w 0x324c5a98a710d86 0x195430a83e509fa 0x164c21086d7043a 0x199c0908ce08bf3) (w 0xb2c05586970ede 0x17f4577827905c2 0x48623e805707f2 0x326c40ccead10bd)) (q (w 0x4840f989091892 0x104c2088453078e 0x203c41e853100ae 0x1b5c10e8655125a) (w 0x24741fc896f0842 0x98c43f85fd0bf2 0x1a5a090c29109ae 0xf1c206847d05f2))) (q (q (w 0x17742c786671212 0x87432a84211dee 0x17e448e83f912de 0x135c131887f0bfa) (w 0x872439c6e90522 0x1d2c2ae493585f2 0x1dbc3b284310f92 0x33843548d070342)) (q (w 0x68637483f90bae 0x68433389350d2d 0x164c496880f08fa 0x24744b7821d0caa) (w 0xa4426b85fd0bf2 0x686131887f048e 0x199c34b84d90591 0x242449a858f0bae))))))) (q (q (q (q (q (q (w 0xfe4210821d0caa 0xa442fe85f9123a 0x1366131887f0dd2 0xf1c20680a50341) (w 0xfe44b7887309b2 0x21fc2fe85f9123a 0x68614884d704c6 0x924468842310bd)) (q (w 0xcba211c26310fe 0x1aac2cc804f01da 0x23a42118ef704f2 0x22e400b865d0182) (w 0x7cc60f82370446 0x247409081470342 0x240c40785fd0bf2 0x21fc10e82b30b26))) (q (q (w 0x16a421084b504c6 0x297c50941218522 0x3cc36086f113ae 0x14742548f2d025e) (w 0xa8c75883868343 0x256c5e088e915ee 0x195421086d71892 0x3902151c21d0446)) (q (w 0x31247018a11054a 0xa966dc82230dae 0xa944dd867111b5 0x195436b8c490de2) (w 0x5c151859f0446 0x147446885730342 0x12a4148821d18d2 0xdc21081211296)))) (q (q (q (w 0x199c1708e4a802f 0x2eac2ee8d6b0826 0x15c10e82910caa 0x21fc2048017107a) (w 0x163c2ed41a184c6 0x10840d0891d09fa 0xa44370821d0caa 0x34bc01284908343)) (q (w 0xf9427e8429004e 0x25044e342a38c2a 0x542152c4210b26 0xa94211c1191e3a) (w 0x5c41e8bab00ae 0x87432a82a3123a 0x10844a584a90dae 0x4842fe81a107ee))) (q (q (w 0x5e131887f0522 0x11f420a83c71609 0x1b5c10e86550d2e 0x21fc41e80570842) (w 0x2e8a0d0c91d04c6 0xfb450f82a39652 0x26a42c788d11212 0x36c0d086670bb2)) (q (w 0x1b5c10e865502a2 0x9e40f98d6b05c2 0x15c370859309ea 0x146c48e851d107a) (w 0x21fc14885fd002e 0x4844a584a904c6 0x115439442a58842 0x864242832908ae))))) (q (q (q (q (w 0x7c58a878d0f7e 0x2d641a144578186 0x23a4337885e89b3 0x115c26c88b915ce) (w 0xfb426484150156 0x1a942cc8909078e 0xacc481880f0b1e 0x1b5c10e86550b52)) (q (w 0x13d413c81f31ad6 0x15c14885fd0b26 0x146c48e851d107a 0x4844a58421002e) (w 0x206222bc26310fe 0x199c0d084c91892 0x195415284570bb2 0x35ac17086d7043a))) (q (q (w 0x1b8427a827903e6 0x20f402b82910bfa 0x5c28d891d0a3a 0x21fc090894b0842) (w 0x95442f41a184c6 0x23441f68bc111d2 0x1bc437c8b8d12b6 0x9e40f981a10d76)) (q (w 0x147448e883d00ae 0x87432a80170a36 0x4842fe894b0842 0x5e131887f0522) (w 0x5540a881970255 0x1a6c2de82a28257 0x38c67e819513b2 0x24b4481880f0256)))) (q (q (q (w 0x12a436b821d0caa 0xfb450f894b0df2 0x25d423e88d10842 0x34c43c5412b8b26) (w 0x25d409580850152 0x132428e883d1206 0x146c48e83c7082a 0x23a2095c94b0842)) (q (w 0x6862c983910cde 0x1b5c57380db1609 0x2c12151c5930842 0xa8c474843f1d5a) (w 0x147442f81a10256 0x108436b821d0a36 0x54441e412b9296 0x256c4f48119026a))) (q (q (w 0x36c573874b11d2 0x164c21084a909a2 0x271c211883c8343 0x1b5c1f2803718d2) (w 0x234437c84210952 0x90c124812b1296 0x21fc2fe8017048e 0x684148812104c6)) (q (w 0x10844a586d70256 0x23441218247047e 0x4842fe80170492 0x4ae131887f0522) (w 0x4ac45c864310bd 0x9244688421043a 0x98c43f8291002e 0x247402b883c8257)))))) (q (q (q (q (q (w 0x98c43f851b0a3a 0x1c2c45c41a18842 0xf946978c9301b6 0x87432a84210c2a) (w 0x15c634883c848f 0x684123891d006e 0x252c210812b04e6 0x92446882910242)) (q (w 0x4ae131887f002e 0x240401b8c691755 0x5c12488d10256 0x21fc14881211296) (w 0x282200bc42104c6 0x7cc4824121913a 0x1bdc2c987df1172 0x87436b80170caa))) (q (q (w 0x3ac412a412b8842 0x8dc007880d0256 0x1b5c00b86550dee 0x4ae42f821d0842) (w 0x874325865b1c41 0x36c3bd89548343 0x10845ab82630256 0x1a5c22f8dd8848f)) (q (w 0x380c5d142918592 0x133c29882910342 0x2c146f081911dfe 0xa1c0dd85f11a96) (w 0x10842c981c7144a 0xbe40958247002e 0x217c10e899f043a 0x106420b84d08343)))) (q (q (q (w 0x17945df838b0c3a 0x11dc17c890b0306 0x5c210821d0342 0x27641434017848e) (w 0x23a412a8eaf1472 0x164c10e885f0cba 0x22e410486b30d72 0x255421080170db6)) (q (w 0x5e131887f0256 0x4ae23784730bad 0x315a0d0c5011a0d 0x12442d6421d8a2e) (w 0x17f409542478c2a 0x240402242558166 0x17141474263948a 0x1ac65982fd13da))) (q (q (w 0x24da143c6170a56 0x24ec00b87511c4e 0x14445bc8c828523 0xa1c41a8263124e) (w 0x98e059893b0522 0x263c148c74b126d 0x4ac2fd891704c6 0x95443b86170166)) (q (w 0x24c42fa812a84ab 0x263a12ac0b304aa 0x9542c889310c2e 0x2a4c5f2889484c7) (w 0x98c43b8deb11c2 0x24c414886d10ca2 0x2382131c2550b22 0xe541c789371ade))))) (q (q (q (q (w 0x23840e789da8547 0x215c5f289370722 0x162151c2a3112a 0x7c3ab82730ed2) (w 0xcb45c08ab70826 0x249c286832b0bba 0x68449586f10426 0x2cc01b89170bf6)) (q (w 0x11c4239846f08da 0x1aac47b80871002 0x24ec15185990d52 0x9542c8893104c6) (w 0xa1c4d3887680b3 0xa8c3558b81106a 0x24ec02c89ef112a 0x9542c8893104c6))) (q (q (w 0x29145bc80448427 0x24c402c8213124e 0x98c49d82550b22 0x84e3a8893680b3) (w 0x24dc38689831261 0x164402c80170ea2 0x166131893b04aa 0x136c12ac6a90255)) (q (w 0x11b42fb8b8484c7 0x48c270428788de 0xa9666983dc8547 0x215a10ec6070439) (w 0x106614884179c8a 0x12a42f18565172d 0x24ea210c0591256 0x249c25484210832)))) (q (q (q (w 0x140428680171256 0x20d420484f50a26 0x1066236846f043a 0x1df44958e430995) (w 0x1b4c238846f0a4e 0x108c3a780168847 0x24da211c0b30522 0x108c49d87511c52)) (q (w 0xcbc06d89f488af 0x8240fb82a489b3 0x1ab4253811909b2 0x149c21084db09c2) (w 0x108c49d8457002e 0x2004238846f096a 0x2cc1e388f7085e 0x108636287fa854b))) (q (q (w 0x46409a8aff1191 0x2cc13984211426 0x4d62b2852100b2 0x197447087190ff5) (w 0x24dc148893b026a 0x4d602c86f500b2 0x4d400b86f50425 0x249c1e68c831262)) (q (w 0x12402783c7054a 0x20d420c8413081a 0x11b40598607043a 0x13e204805908de) (w 0x24da09ac6011709 0x24ec02c87510dde 0x3b1472042738e9e 0xa9617e8a971d2a))))))))) (q (q (q (q (q (q (q (q (w 0x83c356814b065d 0x24ac44a84db09c2 0x108c3be8be5106a 0x10341e383cd124e) (w 0xa9449886010826 0x11c4237846d1642 0x9cc00b82910b82 0x2cc02c804f10ee)) (q (w 0xa442548416854b 0x143441a892b124e 0xa9427a85170a02 0xe2c6e08744854b) (w 0x1704152893b0306 0x13c43b840900b2 0x1012027c273002e 0x1af2139c5e30802))) (q (q (w 0xa96362870f0e22 0xb6c065831f0f69 0x12a463789c7195e 0x24ac36985e30802) (w 0x20d42888505124e 0x1d3c49d42db89ea 0xbf447e431f8dde 0x4c00587b4880b)) (q (w 0xa943974417802a 0xc7c152c0170a4a 0x245c02c89270da6 0x179c53a4419809e) (w 0x105c2b18c348843 0x1a4c4ea86570386 0x320a211c4930d32 0xb6e5168c7705b6)))) (q (q (q (w 0xb6a22bcc3f082d 0x108421185f1133a 0x5c20c80b30926 0x1640278917063e) (w 0x13c48b805908ee 0x19e40068eda85b7 0x1c6469986c10712 0x276c0e78a250ba6)) (q (w 0x10662928016801b 0x5a0e7c1cf002d 0x73400b44238a4e 0x7260e48016839b) (w 0x5a243c487002d 0x159400b448d891a 0x14962b0801689b3 0x5a293c563002d))) (q (q (w 0x159c00b45618ad2 0x124e24980168ac7 0x5a24ac495002d 0x126400b45658b02) (w 0x14ae29580168933 0x5a28fc51f002d 0x146400b45218a42 0x159e2bf80168a33)) (q (w 0x5a0eac1d5002d 0x70c00b455f8abe 0x7060e080168387 0x5a0ebc1d7002d) (w 0x163400b41d383a6 0x15fe2c180168ad3 0x5a2c0c587002d 0x161400b45838b12))))) (q (q (q (q (w 0x15c62bb8570802f 0x14c224dc5770935 0x15dc29645318aee 0x14ce2bb85328a5b) (w 0x2d7a2bbc61714d9 0x24c0e8458586fa 0x16262448ee68b0f 0x341a2c6c52316a9)) (q (w 0xdbc4ac45938dd2 0x16f62208c9c8b5b 0x6821b0c5ff06c1 0x13c28341a18dd2) (w 0x140e2818b168a0f 0x154a2fbc00f1349 0x1bac76145538e02 0x190e37686888bf3))) (q (q (w 0x19be29581d50ad1 0x147c344ced91255 0x27542f886988d7b 0x6a40eb86f58136) (w 0x115a37cc57f0ad2 0x1c2e39784578e22 0xc7c23b84930842 0xb6e16d88b10daa)) (q (w 0xc7e238846f1e5d 0x22c436a8da70e15 0xb6e16d8917009e 0x1c2e237846d0269) (w 0x136440547698a1a 0x11c412a85928edf 0x24ac28082558dd2 0x124c34d477b8bf6)))) (q (q (q (w 0x11c423782628efb 0xc7c49342638dd2 0x9562fd8254863f 0x1e2e24f84f909b5) (w 0xb6c02c8c311161 0xb6c387845685b7 0x115e26c8c6685b7 0x2ec2bf47bf8de2)) (q (w 0x4146b440bb8b02 0x10a4212822f0472 0x24841f2860d10c6 0x132a214c58b0832) (w 0x1d2c49d47c9878e 0xb6c49b86810ff7 0x1804131425584aa 0x23243e588769003))) (q (q (w 0x104c091893b00ae 0x180440084e10522 0x100c37182551262 0x10644958835122e) (w 0x11b427a85190846 0x104e16d847108de 0x136c206849d0f91 0x1b6c238846f08da)) (q (w 0x1f26280804f1162 0x15fa407c4130c02 0x12a46584819891a 0x215e148893a907b) (w 0x21c407883d1015 0x10d4217808b0112 0x22c436d8819086e 0x245c4988413009e)))))) (q (q (q (q (q (w 0x60c7018416901f 0x1b8c49d880b18ce 0x21c40786dd0dbe 0x10d4217808b0112) (w 0x203e2098819086e 0x203c42fc4930afd 0x1b84095480f8826 0x203c439c5f50b22)) (q (w 0xb6c148480f9262 0x217e209885e90ff 0x5fc04d82a91229 0x4418b810b034a) (w 0x29f426780bb0a8a 0x2ee38b84ab0b02 0x319c2f286f10ef5 0x21fc49d80bb082e))) (q (q (w 0x104c40786d71032 0x1ed205dc85f122e 0x2ec458417f844a 0x2ee42f8917009e) (w 0x95c37085fb0bb9 0x3e405a87b5047e 0x11bc50b810d020a 0x22c4117840908e6)) (q (w 0xdcc45840b5809e 0x9544954413809e 0x102427a851909ce 0x185c20980b484ab) (w 0x24ea05ac0bb04aa 0x21c36f86e30ede 0x10d4217808b0112 0x11b410e4255886e)))) (q (q (q (w 0x98c340441388de 0x136449584030a02 0x181c204887f1276 0x2d605d80b510ee) (w 0x2b32131c53b0995 0x29c4131841713ba 0x1b5c20c83e50c2a 0x1dbc05a89168edf)) (q (w 0x164409540b58176 0x225410286768257 0x1d1c4ec863510ee 0x200c2f2818305c2) (w 0x158409584770c3a 0x24c4249887f1276 0x1dbe05d8255016a 0x9543b787c9122d))) (q (q (w 0x23223b7c92b0176 0xa44091893b0f96 0x2004209887709c2 0x10642738835122e) (w 0x24ac3b784f50846 0x24c416d847108de 0x95605d8255016a 0x1364148c87f1275)) (q (w 0x101a12ac0bb04aa 0x105a140c6990502 0x17c42f3809b0a4e 0x109421583df0502) (w 0x124c20c80bb092e 0x26c0d485688503 0x125e20c80bb00d2 0x1b3c53e83351521))))) (q (q (q (q (w 0x14f429d852713ee 0x178424b842d155e 0x1b6c05d80970be2 0x25e14084930832) (w 0x149c24b8aaf0859 0x25c34c874705de 0x25e24984190176 0x1a643a3856110ad)) (q (w 0x245c24980970bce 0x180c30085f510ee 0x24c416d82550be6 0x187204bc0bb016a) (w 0x21fc49d856113aa 0x13c48b849300b2 0x25e05d80971162 0x12a44a780951715))) (q (q (w 0x24dc3a88096816b 0x17d4095409785b6 0x4ae16d82128177 0x1ffa109c097063d) (w 0x10d4109880b04e2 0x21c0458089085e 0x95616d8857086e 0x12c41e183e3082d)) (q (w 0x19d426c84e9095e 0x4ac28f887f1276 0x178c200860b04ae 0x22404382131016) (w 0x10dc21a842f0116 0x84e12a88770b16 0x60c3408b4f1a81 0x2f142e4887f1276)))) (q (q (q (w 0x25c04a85bf045e 0x245c02788b10db2 0x8e40bf42558426 0xa0600785cc82ff) (w 0x13641e38b3302fe 0x1794641840d0a42 0x104c095893b106a 0x11bc23686e510fe)) (q (w 0x25c493850d012a 0x181c02788b10db2 0x84c48b825510ee 0x2f14019834085df) (w 0x22c436c80970b9a 0x356218fc917009e 0x249c286846f08da 0x95443b8607012e))) (q (q (w 0xa4212ac213122e 0x105c25986cf0e2e 0x95453885c70ca6 0xc4c007831f02fe) (w 0x1b6417788c90b36 0x84c48b804f1162 0x1da4493404f812a 0x124c2124213812e)) (q (w 0x109212ac4010a3e 0x1d12148c4010a3e 0xa4467242ef8ac2 0x11dc04b892708e2) (w 0x202a148c12b0926 0x21c27c850904aa 0x10d4217808b0112 0x11dc04b8927086e))))))) (q (q (q (q (q (q (w 0x202c200838a84ab 0x21c36f86e31276 0x10d4217808b0112 0x1fea18fc477086e) (w 0x24dc23286930306 0x1004344434185b6 0x249c238846f0856 0xfbc1fa86bd012e)) (q (w 0x249c238846f0682 0x245a1a0c04f012e 0x4ac1a084770426 0x245a109c04f1262) (w 0x11b42f98477170a 0x24c404b892708de 0x2aec2d94341809e 0x245c0c18601079a))) (q (q (w 0x1a7c36f831f1276 0x13c4988097124e 0x1c2c493431f8682 0xd060278931012e) (w 0xc7c1a08291122d 0x1d4424942138426 0x84c16d89370523 0x84c09a89168427)) (q (w 0x25c493846f08da 0xb5a09ac04f1262 0x15a4349869b0ac6 0x10ac1fa84650afe) (w 0x100423b849304aa 0x1424286880b122e 0x21c09a84f509f2 0x10d4217808b0112)))) (q (q (q (w 0x13c04b8927086e 0x4d62498016809f 0x1b840bf80bb1261 0x2ee02780591162) (w 0x30920bfc873009d 0x2ec0bf8c530db2 0x10bc0458089010e 0x1644588437086a)) (q (w 0x2ee28f8e59009e 0x5fe24a81d7002d 0x4fc24381c3002d 0x1c5438b84ed082e) (w 0x21fc49d87430d8a 0x1d1a09fc0bb0a3e 0x7540b183b10266 0x26a099c51f00d6))) (q (q (w 0x13b409c82138cf2 0x1d0c3a2813f0d8a 0x4cc43f893b0de2 0x13c02c88b106e6) (w 0x138a099c51f02fe 0x1b84239846f0bfa 0x4cc43b413f809e 0x2ee05d88c9027e)) (q (w 0x11cc2378cf31b99 0x314c2fd80591162 0x13c370850d050e 0x10d40448097124e) (w 0x10dc043808b085e 0x23242908b6680b3 0x21dc209813f106a 0x2ec48b803700b2))))) (q (q (q (q (w 0x136442b4059809e 0x26a02cc2db00b2 0x1e2c49540878386 0x249c238846f00b2) (w 0x4ac02786e1012e 0x1661b98ba4809f 0x154a044c22f13c1 0x13042d586af0226)) (q (w 0x1b8c24f8511159e 0x1b3a045c04f0616 0x381204bc5410a86 0x1a1c17740bb8a76) (w 0x2cba095c3af13aa 0x5472441338b5a 0x216c5c08822827f 0x1c008823a84ab))) (q (q (w 0xb6e0278766850f 0x2bca177c04f15d5 0x13c3b0431f809e 0xf8e02787b68683) (w 0x2321f7c04f1791 0x13c3b8408d809e 0x1036027877487eb 0x1e12209c04f0ec9)) (q (w 0x13c3af4417809e 0x10d60278754885f 0x2fea21bc04f0879 0x13c2a8443d809e) (w 0x11be027864488db 0x30aa238c04f1395 0x13c0dc4473809e 0xe6e027839a8373)))) (q (q (q (w 0x33f2243c04f0f45 0x13c4c34497809e 0x138e0278bec8967 0x34521e5c04f0795) (w 0x13c632453b809e 0x15602780548a7b 0xc422a0c04f0bf1 0x13c4bf4311809e)) (q (w 0x1546027863a8a87 0x151a2a9c04f1a21 0x13c6f74547809e 0x156e027855a8b5b) (w 0x11fa1ddc04f0775 0x13c02d447f809e 0x13e0278aa280b7 0xd022f0c0a10371))) (q (q (w 0x26e40a245f98eb6 0x28242f241459eae 0x2b1422b88ce8c17 0x380c00944578dba) (w 0x60c32386530806 0x187604a85f712ba 0x6466308b930321 0x23a31dc1d71b59)) (q (w 0x3c406408f8bce 0x180c4c189608c8b 0x262c4b046758e6a 0x1cc435586350ca2) (w 0x19d633a82011466 0x1cd433a8c311181 0x19d45f288a48ceb 0x1a2625589688ceb)))))) (q (q (q (q (q (w 0xe7636b8d930739 0x1a7e0eb81c30de9 0x124c23b851f0df1 0x1b760e78c4c8d7b) (w 0x57a37ac4930d3d 0x1daa385c10506ea 0x4f61b781d5027a 0xa1c3aac1e71499)) (q (w 0x191c38d86330fe6 0x2542f38d9314e2 0x1d7e282893e850f 0x1d8632386531159) (w 0x1d0a034c0690511 0x1df23b2c6f109b2 0x1a143a247678c36 0xc0b38f548ed3))) (q (q (w 0x176408c85970362 0x199c0c1824906ae 0x2a7c18285610e8a 0x1a5c32d88ac8007) (w 0x174c2928565167a 0xbe40e1809b0cf2 0x196c32588ac82cf 0x1dae0b3899e8363)) (q (w 0x216c3b7c1cf0b05 0x1dd60e783ae8ee3 0x267c3bdc1c710b5 0x1df41bd83aa8efb) (w 0xc941a3827105f2 0x239473d89468efb 0x22641008a9315da 0x27e43fc47858efa)))) (q (q (q (w 0xc541ba89e511fe 0xb8c17282ee8f17 0xd846b58bc70406 0xec23d1c24900ae) (w 0x28723dac3750ef6 0xbfc178856f1bbe 0x252437887b513aa 0x1ed63c588e51bae)) (q (w 0xebc05787510ed5 0x216a057cdd71292 0xb2405788e51bb6 0x22645318655128e) (w 0x35ac3d181f305c2 0x23ec3da883906c2 0xdc48c82490bfa 0x2be3c288b50232))) (q (q (w 0xd0c3b5c1f306c1 0x1e2c41c8a9901b6 0xc0c18588b511ca 0x1b8405783570602) (w 0x2262057c9190492 0x22d44a3877d16c6 0x2be05786d90da2 0xd5a3bec499002d)) (q (w 0xf2c18786af018e 0x380c4a486fb0cd2 0x6c460685b30a6a 0x226417c86950c6a) (w 0x201c7318c970cce 0x246412485fd0dc2 0x250c2c882710b4a 0x2262063c947015e))))) (q (q (q (q (w 0x19a631a8659131a 0xbe413b82051131 0x199c334869505c2 0x250c2d280c71cc6) (w 0x9242fe8271015e 0x31e249842a815f 0x399237dc74b1291 0x289442d47858cae)) (q (w 0x70c0eb809a8f17 0x1ede4ec86968f6b 0x1dc23e4c6b30685 0x1d440d885250ed2) (w 0x251a0d8c74b1292 0x6c639881b10cb2 0xbe41d7863b02cd 0x251c3a8874b1292))) (q (q (w 0x136427441678362 0xeb40e187468363 0x36923b8c3730756 0x164a3e5ce730f2a) (w 0xeee2c883bb0aae 0x13ca2abc7850e61 0xcec67681570ace 0x124c33741578766)) (q (w 0x1fee29585688fe7 0x21ea400c61b14ad 0x21ec1b983ab05fa 0x17640f988bc9007) (w 0x17d42c886e114ce 0x18fc39889469017 0x59c44c898d0c6a 0x5a401c8031286)))) (q (q (q (w 0x13640bf85d3010e 0x155c4a340878926 0xeb20bfc9471b12 0x19923bdc3750ef6) (w 0x19960c18d9709e2 0x325c11f858f089d 0x100c102805704f2 0x170423b887b1232)) (q (w 0x203e0c185e50be6 0x1d12332c6650cf5 0x1994407883589b2 0x1c7c4a188990ea2) (w 0x1582407c1831072 0x203c4ea87450ea2 0x5fc40181670306 0x59e0bf86fb0ef6))) (q (q (w 0x1a040078c7f1019 0x2814456417f8306 0x1b64566817f0c8e 0x290a0bfc167012a) (w 0x37ec178831306ce 0x380c3b0867b0bee 0x1a040c1817f0806 0x59c00786d90df6)) (q (w 0x1bec4c789468df7 0x251a37dc167001e 0x1bec410877b8e96 0x5fc201480382ce) (w 0x252434081831c06 0x8bc4ab87611006 0x5fe0b386d90df6 0x292a37dc1c902c9)))))))) (q (q (q (q (q (q (w 0x2f541a147618ec2 0x59c7a6877a9007 0x9a419c8760901f 0xbf417882ff035e) (w 0x24e41b3817f02ce 0xeac40789490de6 0xbc43c541af86ce 0x36644d847618756)) (q (w 0x1d863b083ac8f17 0xb842b0812b0f15 0x36644d9412b93aa 0x1224215478b8e8a) (w 0x15b4022852d115a 0x12448c878b0ade 0x7cc6c9827b1ad6 0x252436c812b04ee))) (q (q (w 0xdd441c8167101e 0xdcc43d82490bfa 0xb840d788cd02fe 0x3c6a095c76113aa) (w 0x21a057c919015e 0x14b63a880878a3e 0x2bc30a812b075d 0xdcc43d83751072)) (q (w 0x5fc0d788cd0ec2 0x14b44a4412b82ce 0x59c7a68947101e 0x21ec1ba8839015e) (w 0x5fc0d788cd06e6 0x3d4c29d40af8ec2 0x26a40a986ad05a6 0x1414091835706a2)))) (q (q (q (w 0x4ac0d980af127e 0x21ec41c85fd0492 0x23343b0837306ea 0x5fc47d86e1035e) (w 0x171c22f8692815f 0x305c4fc8bd48257 0x39e43fc41678db2 0x5fe4fc86d913ca)) (q (w 0x33620b3c36702cd 0x1c344c041af8bf6 0x8c01083328a5b 0x1d8636c8de28adb) (w 0x30923fcc6db1bc5 0x39b4433480f8daa 0x36bc49785ba9043 0xf3441088a50c7e))) (q (q (w 0x25243b089610c02 0x1b546f148218ff2 0x208442fc96710af 0x229431f885e9043) (w 0x219c3b089611cda 0x25841bb8c6290e7 0x21cc43380fd0ec2 0x1534561895290e7)) (q (w 0x289a43bc52b0a46 0x3c45b7487f84b6 0xa2c1468d3b0e8e 0x17d42f9806b06ee) (w 0x26a078c76112c2 0x39d45b781650b0e 0x17d443f80f104ae 0x1ac2f9876112c2))))) (q (q (q (q (w 0x21dc42f40f186ee 0x1fe44a4887301e2 0x38ba078c821124a 0x2494295816590ae) (w 0x124c216428b9042 0x3f437d428d8c36 0xa2c0b2828c885b 0x249403580f1078e)) (q (w 0x10b443340f19042 0x13d43fc89490a12 0x2084492806b01e2 0x41c19d40f186ee) (w 0xdcc3ca89fb1a76 0x22940e78b4282cb 0x36bc261863f0a9a 0x3cdc452428b8c02))) (q (q (w 0x36c19d847903e6 0x59436a89670516 0x31e2145c86706e6 0x130c4f9854d039e) (w 0x1aa4791853c851b 0x7cc452863f0b72 0x39406f833b08f2 0x259c62e828d01b6)) (q (w 0xdcc40f81650daa 0xa2c43380f1108a 0xa360b288668517 0x119c12b442d8daa) (w 0x11e430d8ad7020e 0x229417e8227058a 0x1a62113c6350c7e 0xbf440586670522)))) (q (q (q (w 0xa4411388668523 0x249421689670c36 0x2892113c28b079a 0xdcc0b283b308f6) (w 0x596113886705fa 0x5944b086d90519 0x3c607888450a22 0x3c44a486db0519)) (q (w 0x10641f940f199aa 0xfe456d416589a6 0xa2e30c8a0e844f 0x3582146c64b054d) (w 0x1cc435c86570eb2 0x373c47842919cf6 0x33344b0820f0522 0x30c44608be5114a))) (q (q (w 0x7243fd42918e6a 0x369c14842a78926 0x82e1058bde8523 0x5dc14f87b31ac1) (w 0x2ad40d28a25030e 0x2fc04d41a59ae2 0xb2414f846107e7 0x1f4c01882c3004a)) (q (w 0x1fc0c7817302de 0x28541c44025887e 0x1c740bb8ad100f6 0x69400280251ac2) (w 0x1ec14640059222 0x110c2268cf50fa6 0xb22002c43f000a 0x26a012c2f700ea)))))) (q (q (q (q (q (w 0x1d6191838902f2 0xd4c08d82410ead 0x1f4a0bccca30d4e 0x27e43ca81071cee) (w 0xbbc3d68994820f 0x696091811f0682 0xa3610380e31405 0x3494478800510cd)) (q (w 0x1a72161c71f0722 0x3c6212ec36d04ba 0x542216c20f0c7e 0xec221fc14f0bc2) (w 0x111c727447983aa 0xd2c26e444786ae 0x1884335434b8d5a 0x161e0678f208a7b))) (q (q (w 0x3a7444881d1075d 0x7cc5318e0105f2 0x634015818e8b73 0x17863a588ee8057) (w 0x1a76253812509b9 0xe12353cf4d0bbd 0x2ee4397417b82f6 0x36c21185df0da6)) (q (w 0x321a37dc86115d2 0x1f4429e47038e06 0x1b942ad875b1706 0x165439b83528a7b) (w 0x117474843538482 0x38438183530a7a 0x216c27c849f1cd6 0x180c5748c6b0df6)))) (q (q (q (w 0x1b94353886111ea 0xc0c3f088510e9e 0x38e442d435384e2 0x2184295849309f2) (w 0x17542c8885509b6 0x1ce42238d8b0d52 0x1142fe82491332 0x1d3c26b86e506a6)) (q (w 0x398c33b43538606 0x18d4343868f0c06 0x39ec39888610d62 0x213c1d782e11ade) (w 0x218447a88491ba2 0x9c40ea8f4d17ca 0x1d2c43283530e9e 0x111e0ea85d086a7))) (q (q (w 0xd4e1a988470e9e 0x11761ba81d50759 0xd4e1a9884b0e9e 0x48c52a8ecf109d) (w 0x54a26dc3531046 0x15c17182e50372 0x1a7c2c1453d95de 0x9e30a80268ab7)) (q (w 0xb6a26dc4db0bbd 0x8c678840b0142 0x2c8c5018151029e 0x1b9424f8aa901ce) (w 0x8e18185050246 0x216c5f584190999 0x17d41ed40a1878e 0x1ce43548ce1035e))))) (q (q (q (w 0x28605084e109be 0x17cc2fa8c9f10c1 0x1ce442a8ce10832 0x327a16dc4e1081e) (w 0x15e442443db8c32 0x10641ed88611346 0x53405482db17d6 0x216c18183470366)) (q (w 0x284423849703e6 0x3743ab879104a2 0x21440ee8df30f52 0x10fc06d80e30652) (w 0xe8c1d080230fc2 0x136c42588c51d1a 0xd4c41181230a0a 0x3a22050c6e50e9e))) (q (q (w 0x21844d1884905e6 0x14c42a841907b6 0x211c05081530092 0x8c42d823f0606) (w 0xca424b81f301b6 0x1d3c282843f01c6 0x23141d188510742 0x212c74681dd0fc2)) (w 0xd4c411812309b6 0x143 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,859414128182940845240081542180151661317736415844034233158191657566212),(2,1144017121300422782),(5,128657491853445),(6,17114292381),(7,15638241382),(9,128657491853459),(10,128657491853475),(11,999917878492004448),(17,26297272770837834824400921),(18,1062944630822281349),(19,69218973125754597615665304),(21,87971467575429),(27,13423403111),(31,160627900459416695916788569122126245863430),(32,1144045712696524903),(33,1338790080057146108346921614622724),(34,14362927207),(35,3726625139097782820889),(39,1159728594007875671700569129997916985918373894),(42,180759195041015678651917811721),(44,1482921),(45,141574580498257781551788840026116446011396),(46,9740205152083120300036),(48,7969952806080905289881),(50,534855083523274103454310801556),(52,70125113921492577663877265),(54,756688309946753156),(55,900803498022609028),(56,900812294115631236),(57,900812294652502148),(58,1126002722857967760),(67,140202162593888),(68,815244452360388652),(69,2211032736983240543406509877567508),(70,1823983139865886726),(71,1058473471150522470),(74,15369789542),(75,9076897086833690034331),(77,11678236816),(80,5755956155982503280677),(82,3837319124235667931153),(87,14228562004),(89,974901),(90,631423172960117609368279990374),(92,101166949392535),(93,9076897086833958805682),(94,1071986469257224337),(99,8560262138234951237728),(100,382836206641291283),(104,76473634906625892872003746),(105,117658147291287),(117,163423802475811881415342080004),(118,207993875130454222513822023684),(119,1148542163082354790),(120,139650124816510),(125,122608030015637),(131,76775792588062404740620414),(135,135805726416998),(137,240188478393688630332139708436),(139,139102516625466),(142,102262970482746),(144,3800484182882397790244),(148,10256777031044749778962),(149,73753256709648536181686477),(150,1139513522344337561),(153,1499289),(154,999917878022242400),(158,972895729294188640),(159,70730204146705235658997925),(160,963857191877664914),(161,963870386419859607),(162,604180029024666501923738910856),(171,334873576312386464301755835509460675264608),(176,1148542163082330214),(178,4949472509541006689785598178263136),(179,1031424932129775700),(180,222849155601905810708910620676),(188,7971279148033941493983188487290884),(189,120409073991839),(190,986391133604241540),(191,8449563650047194898516),(193,17114718310),(194,75566866754954021261688934),(200,604179122219567269570243887236),(208,463922444504809545),(210,10779734354274032176319467837779868041422905065476),(211,819751899406459026),(213,1135006073687089211),(215,4353927053985891147849),(216,77078097771412606093410400),(220,3541982045879048208390),(222,140200283381930),(224,88521357598816),(225,10805829728),(226,65289410679056260041703569),(228,88521223381088),(230,88521223315552),(231,10805813344),(232,11678261401),(233,88520954880096),(234,10805780576),(235,10805715040),(236,9076870068534930620518),(240,10847144907794861588519),(241,3726467505962992566307),(244,75566940366272335426273383),(246,1022418282765238435),(247,125359560679527),(248,8338770590665645785251),(255,119989614136321549866778630),(261,3837377653436489867269),(265,140203772854416),(267,2028404381750012634529708617285636),(269,6899875012220888047756),(270,360328107062009881),(272,815242252061605928),(275,1315884177671750923263138516968482769333174276),(291,8707894644217054699652),(295,10846928735012546469922),(297,14462706750640181534754),(298,7822122132361630359602),(299,92919941062758),(301,96218610196582),(302,102816619503718),(304,96218475946086),(305,9003015531098185310404),(306,100617059360870),(307,819750800968704162),(308,783718705347706983),(309,454892702778204165),(310,41543162098845212495303009005561208935),(311,819750800901554279),(313,8560307181928007909478),(320,9003042556542897651814),(321,17114808422),(323,604185772123488610947104571494),(325,8449626716386238996644),(326,247727119315181573),(327,8560194570494699405465),(328,139654956556414),(330,4685752250888431706147),(332,30528623955072464741277704),(337,35666780062882018712018969),(338,1139544860439158880),(339,110511455936608),(341,1507485),(342,1126029112009703587),(347,3837197511650619736072),(349,9334894772295564501136),(353,1143983582973763637),(363,131403519107230),(364,100067035119783),(366,1139541012483850294),(372,6899870508621260685452),(374,139100771770537),(375,163424709612943488351884935172),(392,2109620689871344523598971118075908),(399,31133492715769044853112836),(408,1098996520874254537),(412,1148553159607959696),(413,101167217803412),(416,1783450743219552262),(418,609135717120774578350027063398),(421,35666780062882018242256947),(424,34088551759894),(425,702645663032860727),(426,125909316288644),(428,17281708413190526589696146536373886992),(429,1139541012483833908),(432,3800358072196287201305),(433,828762947891486873),(436,6752323580378127450214),(437,31435797935129352399659044),(440,7859263336088862007444),(450,12550750362),(453,140203303420006),(459,468396903785332753),(461,14610105065593773359110),(462,8560320698775345209508),(474,89070240825411),(477,6277751591327456628417646345827428570704621240787599934668804),(479,108312768168068),(480,109412279795844),(481,116009349562500),(482,124805442584708),(485,262473817026188621641226010630),(489,3394597273064177868805),(491,11953868503918762827780),(492,11953940561512800755716),(494,11953940565911115702276),(497,1783483732595408962),(503,163424709428498565612926271492),(504,116561655931021),(505,62870636657588969543925896),(506,1765436344710070278),(509,179226167279687),(510,179227241021511),(511,179227241136199),(512,118210990497894),(513,14362935495),(514,1384601),(515,1071984267951915110),(518,1805968741356404742),(521,1841997538375368710),(523,1769972933713297474),(524,119311307448416),(525,74357535088955371765809255),(526,1148520721666203814),(528,1139539913911959654),(529,119311307055200),(532,8449568162992670687328),(534,4612140922125953703981),(535,1806001730732261442),(538,1751958535203815490),(539,1824016129241743426),(542,17614096578917603358319619334601867280),(543,237711085608060111137947156486),(546,117110270763165),(547,11342651488),(548,120407396073604),(549,9334894775594703560807),(551,9076870065234516426854),(555,129204831051872),(558,12147957856),(563,100067035111527),(565,1062962225491771532),(566,32040076413534074370097218),(567,32947139744651717296799788),(568,262470491963644309505084358662),(569,14462819345579271913478),(570,563006585048506404),(571,15638012006),(572,101166882168928),(573,134701919838310),(575,2089328376143321511229624991162374),(578,1513262256791060496),(579,38083487868848175575072774),(582,14027432032),(583,12282306662),(584,8449631219985866236036),(585,14027399264),(586,114912455172192),(588,14026940512),(589,941364485729419361),(592,562999987106652180),(601,163424709428498568361369796612),(610,8560320691627378376852),(611,950371684984594581),(614,118761551593620),(618,65289853454972069885542548),(620,140202699579488),(621,815237302984564791),(625,15053020599040051159106),(626,842273747377504358),(627,122610110759111),(629,999917878962077846),(632,17114685542),(635,8228085614376618459282),(638,1062975421309165769),(641,9408303396187145691161),(643,30528955996465790372315142),(652,119311441764448),(655,119311441666144),(656,119311441272928),(658,140202699612256),(659,122610244640864),(661,119310501748832),(662,17114833143),(664,977398780306587745),(665,977397680794959969),(667,4353850486194484994118),(669,163424709797464981081071755273),(670,15952520982216959485774336920085774342),(672,255035597656455968619560566788),(673,262470491963644302907209203716),(675,2048763556935944383391690479837190),(680,15053106174029839482925),(681,1393938149156091566049246176426864532124647428),(683,139102852382804),(684,4021719004379605180441),(685,1044957173300117600),(686,12913288357932669026334),(687,122610245099616),(688,140202699120736),(689,122609976205408),(690,122609573568608),(691,122610110439520),(692,118761215754336),(694,37937178124293),(696,1004422578033639521),(697,8449581680390569140357),(698,1144036915530088606),(699,125907236135081),(700,819754099839074456),(702,138552692973652),(703,122060287901792),(704,122060287508576),(705,122059750637664),(706,1135006072613347387),(707,137451504050323),(708,130857253314761),(709,128108474212454),(710,9076766468696171503718),(713,3800452665933491224649),(717,16577388646),(720,1148547110884655206),(721,15235047526),(722,1049464070926041191),(723,9408965497909331353757),(726,19607451722954899014019324377672318980),(732,9334894766796596224037),(734,73753109117679898526916813),(735,128108473950310),(736,15637749862),(741,1062977070777794724),(744,11342708889),(745,17114579119),(751,16912711807),(752,138550948388922),(753,16577650790),(754,17114783846),(755,16040943718),(756,1148545463496261734),(757,140203773485158),(758,140203772993638),(759,8781618563517892575334),(760,16040452198),(763,77078024074515998504714342),(764,163421989087109479419942584324),(772,7969961829224621981798),(773,1148553701444059172),(774,1031441426146426982),(775,12148121753),(776,77078245471463234409357414),(777,37782769240621044566695972),(782,42374091848060881067499055235248316518),(788,36876296268389996135145517),(790,130307900006578),(791,131403183644834),(792,4612154448320548937796),(797,1187936),(801,16949563708187679802494784191038799876),(802,1099008066820014182),(806,109962437927015),(814,68723436593188),(815,100616925085849),(817,95811097744028966372655110),(818,77078319204406229189623910),(820,76473302802135986257690665),(821,1648378493627318318),(822,1648386740300103726),(823,114362699423840),(826,9372085469425114095641),(827,40878588658308655252281199112474664996),(829,1148547662922252390),(830,959369537115234437),(831,9003074083390160969830),(832,140203102093414),(836,1031444725688344777),(846,4353854988144777551891),(847,1044949473564606560),(848,1053962173935091798),(849,797228950245154852),(851,15369207935),(858,1148543813625241702),(862,118210989703264),(878,100617461932128),(887,17114832998),(890,1044945625273909344),(891,1099008066819752038),(892,1044953874765234272),(899,4685752250888431747114),(901,7969952806079697199254),(912,16980418662),(917,139105000063189),(920,2072812),(922,16980598910),(930,17114710238),(931,11879653534),(932,77078245480477030331277474),(934,140204242854060),(937,486445941139071012),(938,108313372303506),(939,14499438098204019703812),(940,120409074057373),(941,14647012050793696116740),(942,14794586003383372529668),(943,963886874463207449),(945,15089733908562725355524),(946,140204511518816),(947,1062960024790573152),(948,140203639161041),(949,6087889455221636931609),(950,3350793),(951,122059750613088),(952,12148088928),(953,3186971),(954,11812446304),(955,3187055),(956,1108014716520022118),(957,138552693219412),(958,999917875270656096),(960,3252503),(962,1139541012484096084),(963,137451504246947),(965,631423172960149114768220037158),(967,3252517),(970,1098979476296147091),(972,1819481190579929104),(977,2109625636493197938334576721207319),(978,89070240825351),(982,3252551),(983,3285319),(986,11678261344),(987,1071986467646316702),(988,116561655046169),(989,900808995714924616),(990,959369537115160733),(991,140203504885856),(993,396363501956341780),(995,774708206148550700),(996,1130503024219029652),(997,73752297244741481088131156),(998,69218936178212807294337126),(1001,1144003375592931454),(1003,1026909785281298532),(1004,89070912028804),(1005,100616253915238),(1007,125906229502054),(1009,75566313294082264026914918),(1011,140204511191142),(1013,1108014714238320742),(1015,9076829517442761146470),(1017,13490135136),(1019,94019519832167),(1022,810737003167514676),(1023,1148536115969720422),(1024,1148532267679080617),(1025,73751153519577967013109844),(1026,1490998),(1028,9334782168009349824601),(1030,9003074085041038983270),(1031,139100503318692),(1032,1099004214770999398),(1034,1071986465297473638),(1035,1286289),(1036,122060287877216),(1038,609136625364764877852272533606),(1048,1134996176338190460),(1050,140203706212448),(1051,1139548708125474840),(1054,73752887684685722520486088),(1056,1384608),(1065,423386199433338905),(1068,128657491853468),(1073,69218973125754596474650726),(1084,1053962173263708200),(1087,8560118008751278063718),(1089,73753182891128349166551142),(1096,134702725193901),(1099,1053962173263740972),(1104,64684246666843662741479449),(1110,1053962173800874068),(1113,1053962173263806516),(1121,16980541566),(1122,34088551882774),(1125,1112507869512106132),(1130,563006585048571949),(1134,140204511264951),(1137,1053962173263855674),(1142,8412489973376875855908),(1146,1026913084486623269),(1148,117111143162004),(1150,11812544665),(1152,125908511531209),(1156,8707894651364685938852),(1158,16577421466),(1172,1135035763589218428),(1177,1139541013557887076),(1180,135252212621478),(1182,76472380334370796231393426),(1186,12147990681),(1196,12349350041),(1201,99517614858400),(1202,1017922379719188582),(1208,3468384250457521315862),(1209,4058752127206357917737),(1210,32988905807891),(1211,96768365928601),(1212,16980287588),(1213,138551887667272),(1214,140204511764718),(1218,32989040254996),(1220,1026915284316102803),(1221,3984965149814423920681),(1222,486445391383207977),(1224,32989308690452),(1225,454896551404675113),(1228,463904850171019305),(1229,1067421839351578684),(1231,1417376),(1232,14698373267),(1235,270245118056177705),(1236,4058752127205888016406),(1237,959366238378950813),(1238,3984951630217771065385),(1239,11342700697),(1243,1098997070629601427),(1244,1098997070629642387),(1245,9076798002144061595846),(1246,117661167190105),(1247,35667370430758769427669033),(1248,100065961246871),(1249,9335160511064274591925),(1250,7933059333877948137574),(1251,9076770979996407218326),(1252,140204713083116),(1254,122606016749714),(1255,134702322122836),(1256,1049449226176331828),(1257,130857723297961),(1258,1450142),(1259,7859114700806403817619),(1260,11879686302),(1265,134152566546579),(1267,1139511872942653588),(1269,9408839395470833500310),(1272,391859901389021204),(1275,1098998720098902164),(1276,125906430894243),(1277,1098979476296245411),(1278,32989040255012),(1279,8560190070743765426328),(1280,139104127500332),(1281,30240126828564),(1283,140204511707319),(1284,56631627382820),(1285,70124191579785292424700040),(1286,8560077475255120322696),(1290,120409074065540),(1292,1139513522411446436),(1293,76473782489601626668155080),(1295,108314177724548),(1296,463922444504834121),(1298,11678261405),(1300,8707705475438841536675),(1301,8560118009301034098824),(1303,12282306717),(1304,16980590805),(1305,382835108740366361),(1306,31435502800738821360656454),(1307,124809067012244),(1309,138001259675772),(1310,1139528917520195737),(1311,139100369002659),(1312,4612122915975459274772),(1315,12349415584),(1316,31435797948646747076239365),(1317,1062977070777671843),(1318,108312969625746),(1319,7969952822024025161860),(1320,950359038520238226),(1321,959366237170933900),(1322,69822948237334),(1324,396363501016604692),(1325,4612140928723895885849),(1326,4353854988144777797654),(1328,499958389288804420),(1329,16980418724),(1330,797194311400996900),(1331,59380540940324),(1335,140204712591543),(1336,1099007517265797316),(1337,1053962173263577112),(1339,73752924578172769622466708),(1340,604184865318366881486395056292),(1341,8560320698775009304709),(1342,9002984002601855918242),(1343,9003042551046480740557),(1344,11342651537),(1345,982962172559663828681745285124),(1346,137451504328858),(1347,382838957232390169),(1348,842273746102460541),(1349,3800358072196287201288),(1350,3800484172986323378212),(1351,64874877435911),(1353,32439150157865),(1354,73753035317191153861173381),(1358,1648386740300103743),(1359,531457195314110505),(1362,9002984002601855762589),(1363,1139523416203927700),(1365,524947030216778343764529938564),(1366,69219342060636069860417682),(1367,1053962173867958469),(1368,16980287614),(1369,3246955742287815188500),(1371,46733271146515),(1372,137451504328874),(1374,31435797948646748888268820),(1375,138550545735732),(1376,486445391383535689),(1378,17047142519),(1379,1031440325292630162),(1380,1031423832416952468),(1381,125906229543081),(1382,1099004218328064201),(1383,50583374045204),(1385,122608030015634),(1388,959366238378991773),(1390,531485236082286662),(1391,572004985391734809),(1392,463926292795432998),(1393,391847256133091353),(1394,3394597273062567346196),(1395,68723436593172),(1396,454893802491289620),(1399,328789163828871193),(1400,4612122915975459389460),(1402,1130504673822130342),(1404,129205167120538),(1405,31435650374687562276347921),(1406,135804183290052),(1408,1098981125563646100),(1409,99517145055380),(1411,2072787),(1413,1148547659163574373),(1415,3246874668697624141832),(1416,887259710033141842),(1417,3247018800378709966856),(1418,14351864145614343290884),(1420,1126002723462176941),(1421,842261101785809043),(1422,75566866754954021060403378),(1423,12282306720),(1424,139103992881254),(1425,4353827965997123420182),(1426,270246217769132073),(1427,131407411396752),(1428,5172623589183428988410565947179156),(1429,1026913077574344741),(1431,12282232985),(1432,1062975419295539364),(1434,3837377677628765667349),(1435,16980336853),(1436,680108418610380838),(1439,1441825),(1440,1071965574308085862),(1442,34088551882790),(1443,9003078578194030895252),(1444,463904850171043881),(1445,1026915276597567525),(1449,1044961020786090148),(1453,6715425587531502321816),(1454,382838957366747161),(1456,139649520476204),(1457,562980193548214313),(1458,129205167120557),(1460,3837377668281373466660),(1461,17046929533),(1462,75566940623002805772632166),(1464,1031419433027993733),(1465,117657945448533),(1469,31435797935126603150729241),(1470,3984965149811403948052),(1471,8449410519962276364451),(1472,382838957232504857),(1473,486444290798067748),(1475,140203101831270),(1476,139104595951660),(1478,1112518865702125732),(1479,4353823444802960932889),(1480,35666780062882019517325337),(1482,138548666441752),(1484,207996898847158477818741964804),(1485,4353927054535982620710),(1486,604179122219715898804582826132),(1487,14647012061241271173124),(1488,120409074098333),(1491,1098977826223448212),(1492,109961364119641),(1494,1144024266716463193),(1495,134702725218458),(1496,463904850170945558),(1498,140204511682743),(1500,138003206545556),(1501,117659959255191),(1504,69822948237350),(1505,3726571092053426774041),(1506,604184865318429938479321612420),(1507,3837170490052855488520),(1509,77078245480402807456981017),(1511,139104126533676),(1512,9297974263098257735804),(1513,139100368863256),(1515,8744225120831488237609),(1516,139104596951092),(1518,9335119983066211516460),(1520,3579064689608527872017),(1521,2072685),(1522,2072749),(1523,30528623955072462795079700),(1524,463926291654434857),(1525,900805694293991495),(1527,463926292661215268),(1528,1499305),(1529,1031448573777617060),(1531,3394597273064513642521),(1534,73752334255314422256009362),(1535,609121814252091692985545334792),(1538,436899197540278292),(1539,7822230224806176006290),(1540,65300374034207100688569364118008643590),(1541,139104597410027),(1542,486445941138989091),(1543,10883876259756947587076),(1544,4021804587618616844308),(1546,3247009785483343634437),(1547,134152700993684),(1548,130307496837164),(1550,3837251552646923583513),(1552,468400752277372933),(1553,3247018800379112661012),(1554,134152700993700),(1555,100063477383175),(1556,3984965149811403989012),(1558,382838957635182617),(1559,1310769),(1560,16980590773),(1561,1148553157460459676),(1563,51682885672982),(1564,1139541009933041716),(1565,3837125451857222836232),(1567,2072781),(1568,140200014946470),(1569,531457195313979417),(1571,134698496720948),(1581,31435318265738591692202009),(1582,562999987106652228),(1583,3246847647099859902472),(1584,7527046287531403542660),(1587,140204243247326),(1589,499956736397221924),(1590,4501537032622934736915),(1592,1062978718635786415),(1593,481942341511651369),(1594,75564763641462789311365272),(1596,9371666634660507205704),(1597,81919455436868),(1598,61661563200969705971122308),(1600,923346236244992148),(1602,32644723754743982111301685),(1604,7379512870086816972872),(1605,81922005360693),(1606,69217681669002059599462444),(1607,1031425481885515820),(1616,391847256132993049),(1617,14499438109751106387972),(1619,9408668240540568248489),(1626,688330328327437770552456183826),(1627,7822162666963474751634),(1628,128654404575399),(1630,140204712902839),(1632,212947450041573385342862540804),(1633,1148555360443162791),(1634,160627567726412864958653021312499385942020),(1636,73752334255334215747051668),(1637,125906229469332),(1644,35667370430758769427931209),(1645,604186074354943536047022768328),(1646,9002970490153102155909),(1648,33249297426088779860983830),(1649,1098997070764351684),(1651,454892702174224403),(1652,1031443076219084933),(1653,3837161484503136673800),(1654,609131789255712101706524459157),(1659,6715371477258046119973),(1660,623990696393527666154492207129),(1661,3984965149811873849380),(1663,110621361574202984026677284),(1665,1031449121452834983),(1666,973056536625205464232729034756),(1668,118780098020886115820675078),(1669,382836208453320729),(1670,671084725137514504),(1671,1126021967331369107),(1673,3247018808627530489881),(1675,3800421132487614578713),(1676,138549740429352),(1677,140204712960173),(1678,26599578012716136682168328),(1679,35667112131297494144983062),(1681,138002401026172),(1689,140204511772847),(1692,1026920231715643492),(1694,828762948495499414),(1695,8560320691625230835845),(1696,130307497607301),(1700,1139531116745236628),(1702,31435650374687562141933576),(1704,604184865318240770800217137285),(1706,9076640358562769789097),(1708,7268485587786690797638),(1711,3726638666391285735444),(1712,1144042962843959422),(1714,3800421132487614603289),(1715,8449581680390569533588),(1717,3800358068347996520473),(1719,16980418747),(1721,8080516171984176128148),(1722,130306759041148),(1723,463901001746030614),(1724,9297974255401676275756),(1726,1107986125593714838),(1727,130307497607292),(1729,119988322805682997972582406),(1730,563006585048506409),(1735,8781713130314444120229),(1737,1099007517265797284),(1739,130857454641328),(1741,140204242854063),(1742,1126029112009703599),(1743,38085258972452033805811718),(1744,3579064689608527888401),(1747,2072811),(1748,9003042531802678059156),(1749,64382126009540375590707349),(1752,486444290798067732),(1753,1044961021390299300),(1754,1031441424669900933),(1755,140204242788527),(1757,16980287675),(1758,53199119402182096639008866),(1759,54429986775078),(1761,1026937274548166740),(1762,99516809453721),(1763,531454995149824019),(1764,486445391383273517),(1766,125906229469350),(1768,55529297059885),(1769,4353679326865300561939),(1770,3837377660033761067016),(1771,572013781484757033),(1774,270245117720600596),(1775,9261373532570748764310),(1776,125357748953229),(1778,959369537316626589),(1779,1031423831544315944),(1781,139104597409979),(1782,626453277144555715635190382632),(1786,1139513522411446420),(1787,1031443076219478164),(1788,4320675717936463994628136173281428),(1789,130857723297937),(1790,1053967671761666148),(1792,1026915284315185189),(1793,140203706245335),(1795,8560230603689764896913),(1796,17114833140),(1798,396351403905458184),(1800,7711207445555250233352),(1802,8707894651364685750405),(1805,140200283185299),(1807,1053962173263970376),(1811,17114833125),(1812,17114833109),(1814,75566940623002805772632227),(1816,4353827965996116385811),(1817,76473634906640188268044466),(1818,269896318663066720822047588356),(1820,8449581680390435315910),(1821,31435318297265438351237137),(1824,1053968221517553861),(1830,9334520931187173916692),(1832,8412616112100734443564),(1833,3837377684775725506565),(1835,986391133470040212),(1837,1130529414847094932),(1838,4161200135),(1839,3800484190580187258921),(1841,495452590638030889),(1843,8191327264457341788313),(1844,887303694256808068),(1845,454910295165779973),(1847,215511124738119),(1848,970580657874948922719985008662),(1852,1031425481885556869),(1853,16980541627),(1854,1783493626253754412),(1855,67401968339036117913903126),(1856,6678527593585029709868),(1857,138549740183592),(1858,1135006622772535420),(1859,9334507393999207432212),(1861,382838957232463877),(1862,30240126844950),(1863,531485236149411907),(1865,130299040931876),(1868,130857723297841),(1869,139105066909852),(1870,139104597008557),(1871,16980254925),(1873,4949482416688578056022603790172324),(1874,75566940623005555088785586),(1875,31435797948640151952490501),(1880,1130529414847176891),(1882,74357940935341590908985522),(1884,7859141737248580796456),(1885,3837386660635610472456),(1886,631424986976054345316255056024),(1888,887297098059513989),(1892,16980418761),(1893,9261364529218845106300),(1895,16980074677),(1897,1004350551364132889),(1898,4612217497065594961970),(1899,131403183644837),(1902,17114833077),(1903,16980025470),(1905,1139541013557887132),(1906,138550947840058),(1909,139104127500388),(1910,1144036915261628574),(1911,1144052309028421790),(1912,9408947483511224983702),(1913,1044961021591658672),(1914,3837377660034230853640),(1915,463924643527991334),(1916,427876053152079903),(1917,8449437544858776797320),(1919,959382731590189211),(1921,963858841145106578),(1924,981886984153948306),(1929,16980418597),(1931,74658069272249867607261336),(1938,626473528976661823520239059092),(1939,9003065070144330571980),(1940,14362771575),(1952,140204511707351),(1955,125906632220841),(1956,563005482449936429),(1958,2072805),(1962,4501275802401922957338),(1963,1098996520873828500),(1966,11342684313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2445022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2844c986a710c1 0xe8c1d0843f0652 0x1f840918505118a 0x212c1a988230e9e) (w 0x6cc1d640a189b6 0x12cc1bd805102a6 0x3a34428834704e2 0x2102128c84b1046)) (q (w 0x94442382db8366 0xe8421f80dd01c6 0x212c46283a30fc2 0x208c091850509b6) (w 0x2162179c74f06a6 0x1f640be80d7173a 0xa7c1448a0d0452 0x1a0c14282c482fb))) (q (q (w 0xe1416f867302fa 0xe544248891053e 0x70c04d8dbb10ca 0xbf4420863b0756) (w 0x211c17981530092 0x38c050832b04a2 0x216c21f80db01ba 0xe8c1d0823f0046)) (q (w 0x212c18188c51d1a 0x141452a884f09b6 0x1f841a988230246 0x42c6d540238e9e) (w 0x1dd44ea816f031a 0x73c42082ab039e 0x26e427b85808143 0x17820bec42301fe)))) (q (q (q (w 0xd1c3a780a1022e 0xbc47c8802822f 0x42c25a8009005a 0xb624685828013) (w 0x12b44d58ad31bf2 0x42c0c684d311f2 0x294c0048e69039e 0xbe0e7899f039e)) (q (w 0x2b7c41483911085 0x5f431d802f17ca 0x1d3c0e783470142 0x1c445ee417d822e) (w 0x2f646d3872f071e 0xbc0be81ab0e62 0x1d3c050863b022e 0x124c2b4417d868e))) (q (q (w 0x6aa128c4190453 0x1b6c36981cf133e 0x5f63a7811702fa 0x14ba142c3750759) (w 0xb7e2c185810926 0xf0a179c4950135 0x70404d4353895a 0x186426241c183a6)) (q (w 0x12a437881b08723 0x40c41841b18a32 0x166410b4103928e 0x31a10bcef715c2) (w 0x15a2035c06b0a56 0x100c22740c783a6 0x74e2f4818308ee 0x160a035c61b00d5))))) (q (q (q (q (w 0x155400b43db8a4e 0x10fe28c89c6881f 0x12b42548f0306bd 0xec224ac6cd0d7e) (w 0x116439444978f6a 0x724211858088b3 0x136e51e8848898b 0x180c2fe8863113d)) (q (w 0x1c442558a1a89ef 0x178646e88a48bab 0x15a2207c40f1441 0x73c671883d08be) (w 0x79c2b887488bd3 0x1c641c4838702de 0x42c6b983150832 0x1d0476b83868d07))) (q (q (w 0xe1a347c3150e32 0x2ee426684ad0eaa 0x1d2c45146a7899e 0x16ec31a872b0df7) (w 0x12b41e3822109ee 0x227c2678bb9099a 0x42c0f986db10c6 0x13dc3a7841889ef)) (q (w 0x1a3c381c8a509ef 0x13341e38a088d1f 0x7cc36d8a77113e 0x2292347c68f0216) (w 0x10643a7851b0d06 0xf9447646838d1e 0x1b6c27b84d3078e 0x1a0c35f810b03e6)))) (q (q (q (w 0x2ec470d822089ef 0x1bcc44581230bca 0x209c34184f7114a 0x13de28d889b0a52) (w 0xf1c476860b0e05 0x13dc53b88cb113e 0x42c0f986db0d06 0x182e0e7819289ef)) (q (w 0x1a0e2668de10e9e 0x4840b082d9070d 0x1a0c45284451116 0x12a452882210806) (w 0x133c36486c5095a 0x42c0f986db113e 0x48627b8893062a 0x89411c89b70f8d))) (q (q (w 0x486090810b0db6 0x228c3a5874d1149 0x222a16cc6bf1b76 0x209c04d8ae309ca) (w 0x1aac0b780d3039a 0x16dc0c881930846 0xd46f0874f1412 0x226c0f984d3078e)) (q (w 0xd6449889f0c02 0x1c643088e1b17f9 0x344c1bb8826839b 0x73472f83f910d2) (w 0xd445284451116 0x42c36d889b05b2 0x48427a8de5062a 0xd627b8893113e)))))) (q (q (q (q (q (w 0x73436781ef0379 0x42c36d87190de2 0x22920e6c4a9062a 0x14640e681ef8e9e) (w 0x64201ac121006a 0x8e43e384ad02e6 0x42c36d8035044a 0x4863688b6c806b)) (q (w 0x13e4413813d1135 0x10a40228e38827b 0xa2a0c8c4930832 0x89464641cd8b3e) (w 0x1cac4fb8a008517 0x11dc13942d98832 0x1c4455784d284e7 0x38d2214c6c50e1e))) (q (q (w 0x33ec18383090ada 0x93a272c32b16d2 0x93e2eb85db05a2 0x338a27bc7190505) (w 0x1d4445144f98a32 0x1494308ce290adb 0x226437987170e86 0x226c0d788928d07)) (q (w 0x28943a8876504a2 0xa0c2c888a30166 0x281c44f86671092 0x1bcc35986d71a66) (w 0x1c545da468f9c52 0x1cde00688488e07 0x1ed43a4c9d5075d 0x1d563a18d330ac2)))) (q (q (q (w 0x1a5a3b0cc8b09a5 0x1cf639e856113aa 0x174c3d9c7b50b05 0x223423287608ff3) (w 0x1fe436287190e7a 0x225c3a88755091a 0x228c341868f0e06 0x1a0e37988991c52)) (q (w 0xdb46aa8747092d 0x2d1c398468f8de6 0xc14359832f01b6 0x1b143638e33111a) (w 0x1c4444b86bb0d86 0x73c12847558e1e 0x1a0e3418b608ec3 0x28c23fdca2f1091))) (q (q (w 0x1fec7a68e010eaa 0x1a0e44c86831146 0x1a0c44484451091 0x1d2c2f046839132) (w 0x1d560e783ac8bc3 0x228c53788a50e9e 0x70c4ea45e18bc2 0x17862f088488ff7)) (q (w 0x2e61af80b90755 0x178436386bb06ba 0x1786573888c86bb 0x13d428885090279) (w 0x1fec1d5413d8d06 0x1b5460b47fb875a 0x202e3038c1c9007 0x30b41978f130355))))) (q (q (q (q (w 0x39c3a6888d060a 0xd9c444836f104e 0x2086379868306ba 0x18d439287311145) (w 0x180c5be833315ca 0x4f4410889f1696 0x209c073836d10d2 0xd741b3888906de)) (q (w 0x2d2c743413d8d06 0x39c1b68869113e 0xd9c444836f104e 0x1d2c451868306ba) (w 0x228c7a6813d114a 0x4f609e88a50e96 0x30421aec9d50ee9 0x26fc43446838a9e))) (q (q (w 0x172c2f98617001e 0x222c3728a0303e6 0x18843118635027a 0x225a410c637113e) (w 0x126442bc48d0672 0x1bc426c87f90ba6 0x2242fe886890bf 0x1b642f985cb101a)) (q (w 0x2245984863913e 0x21a44df864490e7 0x222436c886310e6 0x222c31a86e51042) (w 0x227c3108623027a 0x44c56746458c6e 0x222c44983fb0926 0x7410a4113827a)))) (q (q (q (w 0xf3452d8bef082a 0x17642eb824b0226 0x1a5434d866708fa 0x21a417e878f0f5a) (w 0x164409e888b0dca 0xdcc37881568227 0x222444d81f3093a 0x140c5f78d5f1482)) (q (w 0x224c728803714b6 0x2c2c2d481130c36 0x222c0a3886905fa 0x170433d4113827a) (w 0x18d417e846f0226 0x21a4341888f07c6 0x60c3a24113914a 0x398c5f084d902af))) (q (q (w 0x22c33684711136 0x1cdc4468c43153e 0x229421b87d50fd2 0x44c341888f08de) (w 0x1d2c09e888b0dca 0x27c442f889a8117 0xf1c3a588a51482 0x22a089c61f0c8a)) (q (w 0x11e2045c1130942 0x111c434411386f2 0x85609e888b15d2 0x209c10a845d1111) (w 0x1284341846f0116 0x60c2f74215911e 0x8fc120824b10d2 0x1d6c65a813d1116))))))) (q (q (q (q (q (q (w 0x128c44d87811126 0x11bc1e683d50d5a 0x29045788acf07c6 0x223c3f484a10d06) (w 0x22c09e888b0dca 0x1d2c10a854d114a 0x10de1878c6c842b 0x11be2e386d91111)) (q (w 0x128637285fd137d 0x37ec34982d510ad 0x2e1c00785e50d2a 0x18d45b082d58306) (w 0x128431b889f0c3e 0x854311862110d2 0x11ba2f7c13d1116 0x17bc52083c71042))) (q (q (w 0x21a42508095001e 0x188c31a813d1116 0x85431b889f0c42 0x26bc109869488df) (w 0x185c5b082fd1502 0x22c413863508de 0x22e10a8637113e 0xd0a109c1c90509)) (q (w 0x212418a8b1b0516 0x223210ac8890db2 0x342f0446f801a 0x1d222f0c74b114a) (w 0x17be24987f90ac2 0x9242c086b51ca1 0x226c13d841509b2 0x48c0dc80a70152)))) (q (q (q (w 0x2a7c62181511566 0x17bc449860700ae 0x4f444586e50fd2 0x22241d68375104e) (w 0x73c006888d0bc2 0x1d2c452875110d2 0xbfc17883388bc3 0x16240478699112e)) (q (w 0x224c2f281830926 0x180c30385fd113e 0x178442443398be6 0x22341b981aa8bc3) (w 0x29e22f7c74d075a 0xdcc04486218db2 0x227c30b89851112 0x12d409e888b1b62))) (q (q (w 0x17bc44985e10116 0x1c7c04385d30f6a 0x22626c86f10bc2 0xb7a045c5d10bc1) (w 0x222c04588271da6 0x22444d84b5027a 0x209c2aa8b908117 0x22c3da81d50ba6)) (q (w 0x1b94044889b093e 0x2122044c13d1116 0x2245b0408b839e 0xc3402140898ea2) (w 0x222c44787e90616 0x10dc2a94043827a 0x16442d98e530e46 0xc7c35744378a9e))))) (q (q (q (q (w 0xc2c38080e501be 0x8541ba888d104e 0x73c21b889f191e 0x153c2a685491092) (w 0x223c3f484bb096e 0x17f4192808901b6 0x222c372805910d2 0x1d4426c4215827a)) (q (w 0x223421bcdd7114a 0xd0c360831509e6 0x36c0a5827903e6 0x17f409e888b0492) (w 0xdd464744b78232 0x226c1fb84b7104e 0x1ab424f85db06ae 0x317425e831f093a))) (q (q (w 0x92404480db0fd2 0x1b9402c88690bfa 0x1b6410a813d1116 0x178626c88a4863f) (w 0x173444684370835 0x1b2c36086cd062a 0x226c13c81f30686 0x36c08c81230296)) (q (w 0x17f409e888b0492 0x34452441b8db2 0xd5c185888d0e96 0xdd441388490836) (w 0x36c18f83c7191e 0x16443482490112 0x227c09e888b0dca 0x1d2c10c8cfe863f)))) (q (q (q (w 0x128458a87cf0f1a 0x1fa4355830d1946 0x21a42fe8325111e 0x10cc09e888b00b2) (w 0xdd44134433863e 0xf1c06d8c8f0836 0xfec2408e3a8837 0x32d43c187af081a)) (q (w 0x226c16983f7096e 0x1aa424f84a10bb6 0x67c20d84bd093a 0xc7c219899906ae) (w 0x17f412480890fd2 0x222c372805910d2 0x227c36c8215027a 0xc7e1878dd2842b))) (q (q (w 0x6e00d801f04f1 0x223438c897d0685 0x4f444583010616 0xb4c38083a48837) (w 0x26641ab86af033e 0x12e43a588a50836 0x398c333859101b6 0x7e43ad87a103e6)) (q (w 0x223c00d87e9042a 0x21a412485fd063e 0x222c372808900b2 0x18c42a9441b827a) (w 0x105c6518ed48867 0x31ac31b82e70f2e 0x106c5468a67072e 0x398c21984b907a2)))))) (q (q (q (q (q (w 0xc7c00d82150b22 0x223c3f482490bfa 0x16443480890dca 0x2d8210ac13d1116) (w 0x180c13b82e10cf6 0x11dc31a805910d2 0x106e10a85a91ca2 0x2c8c45287ff1135)) (q (w 0xff4357834d0e96 0x1d8c2a187b10dfe 0x854372888f0fd2 0x21a409e888b0482) (w 0x2514424434d80b2 0x106c1a680df104e 0x180c59a86370b56 0x224010805910d2))) (q (q (w 0x16a472883cd07a2 0x106e1708676869b 0x179423b81830cca 0x39441a6874b114a) (w 0x180c2d482150e3e 0xc421a6c05910d2 0x84c41380e501be 0x12f42a7854d1092)) (q (w 0x1fa459a834d18ba 0x16443486030112 0x1aa425184328623 0x37c6e28826869b) (w 0x153c2a984339092 0x223c3f4834d097a 0x7cc02c88690c06 0x10de0448311003e)))) (q (q (q (w 0x120637e86ff07c5 0x120435780430e51 0x16bc2d884330eb6 0x10dc25d84b907a2) (w 0xc440f9801f03f2 0x224372888f0fd2 0x222c02c8869064a 0x2541404043827a)) (q (w 0x2294007861c8503 0xa2c188c13d0e96 0x1ea41ec84090502 0x16444787e90ec6) (w 0x10c44f86d9042a 0xf660448021078e 0x1f34413803f1135 0x1fa418889e30812))) (q (q (w 0x76c36c8215111e 0x10c44f828b061a 0x222c02c88690dca 0x49c2ae4311827a) (w 0x226c3728b230c86 0x1d2c3a888930f9a 0x1ec421883c907fa 0x1d6c3b183d90f8a)) (q (w 0x894010888f0fd2 0xf1c04482810622 0x854021889f0db2 0x30409e888b00b2) (w 0x1b6410a82810516 0x3061e38043113e 0x12f42a681cf0319 0x254367849d01ae))))) (q (q (q (q (w 0x179418c80db0182 0x227c36c8849042a 0xb52188c0890086 0x1d440e7819308d2) (w 0xc4438a8717112e 0x22406d82151092 0x2d84021889f0516 0x10441fb868085ab)) (q (w 0xfa4449860700ae 0x30402c88690502 0x209c3a588a5042a 0xc643e38c8f06ea) (w 0x22406d8343062e 0xb54021889f0db2 0x30666182668087 0x1d2210ac1ab08dd))) (q (q (w 0xce419581f70006 0x22341bc870110d2 0x229400683ad042a 0x21243a8874b0392) (w 0x39c07480e1104e 0x22402188890606 0x222c372888f0fd2 0x1312001c71f027a)) (q (w 0x21044ea837b0ac2 0x360e783ad075e 0x3b42aa869d1135 0x1fa40a384c51eae) (w 0x4f444586e5111e 0x10fa021c89901b6 0x3bdc44d40898de2 0x4f4192800c81d3)))) (q (q (q (w 0x3600188990ea2 0x3804077841909cd 0x1acc3628bb91652 0xa0c3a286c30d8e) (w 0x36c44c85e50306 0x226c28188268393 0x4f444585190846 0x226c281822684cf)) (q (w 0x1fa41338bb90eca 0x4f444586e5111e 0x3a2113c0db1132 0x2ee40ee81df0eca) (w 0x36c44c8267044e 0x140c44d40e9803e 0x1d84074889283bf 0x3a600188990392))) (q (q (w 0x72607681dd042d 0x1d141c584d90805 0x21220eec1830b82 0x85638f8325042a) (w 0x225a10bc50d0005 0x319c0c188191c06 0x26ec01b86f109b2 0x13d420484d90de2)) (q (w 0x2264280889b0a26 0x3fc4244227842e 0x89e1138b6085ab 0x3d3441e84650e61) (w 0x89c45186d319c6 0x102427a85011136 0x1d2c2f0857e844f 0x147422f83118ea2)))))))) (q (q (q (q (q (q (q (w 0x133219cc4db1146 0xce628e833905aa 0x1d443a587651149 0x20f435984db1146) (w 0xce628e84090672 0xce436b82d51ead 0x7c0ed804285ab 0x33a44dc832b0f8e)) (q (w 0x12d43a7832d0846 0x4f444583030dae 0x7c23f81c88087 0x27f44c280e91c62) (w 0x10c452868107f2 0x1b9444787e91092 0x226c0a38227096a 0x222c20482d50806))) (q (q (w 0x45c452401f827a 0x7c10a81ab1092 0x228c09e888b064a 0x375c136888c803f) (w 0x184323800f10d2 0x1b341f58897073a 0x13344fb87c70516 0x26e45dc84cf146e)) (q (w 0x222c3a7842319d2 0x10e08286d7027a 0x1fa41bb847f10d1 0x45e09e888b111e) (w 0x15540d041c9991e 0xfac44b8c6704db 0x13344fb849d0d7e 0x1a040e48423099e)))) (q (q (q (w 0x22240828043114a 0x226c11386d7003e 0x7e20482d50806 0x1844348e5f0505) (w 0x108c5dc84cf0d9a 0xb5444d813d1116 0x2222021c1050db6 0x79452641c98686)) (q (w 0x1b0c36281d309a6 0xce62f289890506 0x1b1c18b80c103a5 0x4f419c81c90d96) (w 0x179444481050db6 0x3bc36182828183 0xeea060c4030182 0x294530863d003a))) (q (q (w 0xf1c2db85b30822 0x175c434837109a6 0x397c08b824d0496 0x3042c88ae107f2) (w 0x1b9444787e90086 0x89c204813d1116 0x180445182d51136 0x41436d801f113e)) (q (w 0x11f4063401d9112 0x124014841500e2 0x18426683c7028a 0x1b6c08284cf0d9a) (w 0x1d3c1ba84230812 0x4f4444801d114a 0x7c44f8601044e 0x21240be88a4803b))))) (q (q (q (q (w 0x228c09e888b042a 0x22940068848803f 0x228c00e82270e96 0x765008730801b) (w 0x22943a784230baa 0x343698f4d1c12 0x2b1c1a1400d8812 0x1f1c0f58b868087)) (q (w 0x3af401b80b501aa 0x14c42b586f10a8a 0x1b5c09e800d0812 0x18638b84ab07da) (w 0x2d638b85250e85 0x18405a82670bc9 0x17e2030c6d713ee 0x54405284a7009a))) (q (q (w 0x92c1268c2309be 0x226c09183f91a2e 0x1fa42f286f10bf6 0x4f444586e5111e) (w 0x15540918d1e809b 0x1f1c6768d0f1136 0x1b9404a859f006e 0x3441382270812)) (q (w 0x296255813d1116 0x222471481ab1309 0x28543e3888d062e 0x13405286cf019e) (w 0x1c5c03080db0992 0x222c0068827044e 0xfb41e386d7027a 0xc5c740404d8956)))) (q (q (q (w 0x22947a686fa80c3 0x136720804d014b 0x226c20185030d01 0x389c451875109f2) (w 0x222c00688270812 0x29402686d7027a 0x226c28c85e8809b 0xc2c1cf874f15c6)) (q (w 0x2124558813d1116 0x1b4c00688270812 0x2963698b89009a 0x54c6218a9f0371) (w 0x15c1a48278816b 0x26ac43481f3006a 0xc2c444888d15b2 0x4f444583010606))) (q (q (w 0x2ba444540359092 0x2ba443440c1827a 0x222c7a68977113e 0x3444940c7827a) (w 0x31f206ac529019f 0x224c1f383df038a 0x3fc06a800d099a 0x9cc5dd40ef838e)) (q (w 0x222c746823f031a 0x45e08c8893027a 0x28c445187510ec1 0x5740338c7c828b) (w 0x227c5a58a09022e 0xf1c1ef83e507ce 0x342668a371126 0x21a406a80ff038e)))))) (q (q (q (q (q (w 0x3bc1ba888906f2 0x1444142882680cf 0x22243b088990006 0x184445240d5839e) (w 0x2264077c4190e9e 0xc5435387bc822f 0x5f6444810b0db6 0x37e206ac75101a9)) (q (w 0xf9c2568c611e12 0x1ccc26684cf08ca 0x3544518d490852 0x5f4444810b0db6) (w 0x5845b040d59132 0x35444984031cbe 0x293444d889f03ca 0x12b42548ac70442))) (q (q (w 0x222c44486db099e 0x22642668a37027a 0x5f620c868882c3 0x133a0e2c5090005) (w 0xa0a0e4c4a90a32 0x7ae3b281df83be 0x228c052844d1401 0x292126c8930e96)) (q (w 0x1b4c449824d1816 0xb62126c74b1146 0x261406d84290e9e 0x228c369813d1116) (w 0x942126c24d0e96 0x38a445242678dea 0x15b4142c24d04e7 0xb54074884885ab)))) (q (q (q (w 0xcac4c282851146 0x222c1818893044e 0x3a612688a5027a 0x2122142c5f50ddd) (w 0x3a445187510ec2 0x3a612688a51c52 0x93617e861b0d29 0x16042b4856105e5)) (q (w 0x162c40642d58f6a 0x6b42b842d987ca 0x43426842f38a7e 0x1b3403086db07ce) (w 0x12d406a89aa821b 0x212406ac889021a 0x692077c0e901de 0xb4c0fc8357072e))) (q (q (w 0x1eac0bc87571946 0x398c5f48dc707f6 0x43630186e50492 0xce6650834b06ad) (w 0x1ed432389d518e1 0x224c2b4804d0386 0x140c3f3404d81de 0x1a5c44d85750c56)) (q (w 0x110c2268673107a 0x275409e888b1126 0x54c02b88688693 0x226c281812303ba) (w 0x228c3a58311114a 0x70c3da8349014a 0x224c11386db0366 0x4f444580cf104e))))) (q (q (q (q (w 0x2224077804d0ad2 0xe24446404d81d2 0x1b0435d839f035a 0x16843f588a50aea) (w 0xc4609e888b089a 0x179414186c303a5 0x294451874b114a 0xfe41ab823f0622)) (q (w 0x1b944b884e10696 0x1554113813d1116 0x139c44d81231136 0x209c449804d0a32) (w 0x4f444580ef019e 0x1cbc38780a4809b 0x2d82067c6db014b 0x13406788a30ff2))) (q (q (w 0x3a444480ef1126 0x1efc38a81de809b 0x2d84449813d1116 0x33c451800d104e) (w 0x3a444480ef1126 0x229438b81ea83bf 0x225c00688270e96 0x228c026848d03be)) (q (w 0x222409e888b019e 0x36077889301d2 0x38240f7404d8ea2 0x3402688a30db6) (w 0x182006c0e91112 0x1b5419d833d0202 0x1b1c399404d86ea 0x2af431a80db067e)))) (q (q (q (w 0x14343038e511706 0x8840f983751126 0x278c026828b113e 0x1c44500404d8daa) (w 0x224a067c7311862 0x75427a82170452 0x7140018511104e 0x226406788a301d3)) (q (w 0x25dc41340ef801a 0x226417e8b5d1092 0x3c4c1954101801a 0x3bc4448303113e) (w 0x21a20efc13d1116 0x222c0ef89930202 0x3be0778889027a 0x228c00680e91131))) (q (q (w 0x514424400d81de 0x3be198889681d3 0x3a4359871d0e36 0x35419281ab111a) (w 0x3ba074c00d1092 0x28c4369870f0e22 0x1c4400e40e981d2 0x4f4462888a81df)) (q (w 0x1f9c1a78b9a8203 0xebc0d98a25029e 0x3d042b786670e8e 0x1b9437882850e86) (w 0x1444574886901de 0x33c444889901ce 0x222c7a6889f01d2 0x3240ff4145827a))))))) (q (q (q (q (q (q (w 0x1dcc1978c0502d6 0xe8c1cc879d0f36 0x1fa40a288a5073e 0x227c38f800d111e) (w 0x4f444583031e9a 0x1444067888901ce 0x1d1a0a2c0e91132 0x73c2c083af0ac6)) (q (w 0x39c5748869028a 0x3a406788891132 0x4f44458f4d113e 0x1c0658c60828b) (w 0x69e09e89c1034e 0x13b4452874f0abd 0x21a417e81a71de2 0x22640a380e70182))) (q (q (w 0x21a2060c4af0882 0xc0c7ae86091332 0x209c257813d1116 0x3bc39786b10182) (w 0x3a444f80cf1112 0x402060c01d1e9a 0x33c44480c10232 0x22943438f408183)) (q (w 0x22340e3839f075e 0x3040a28759104e 0x7439787310d72 0x212409e888b01de) (w 0x14441538826803b 0x228c42481c50006 0x3a444c801d0183 0xc50088a2803b)))) (q (q (q (w 0x3a42b581ee81d3 0x13d400188a30e62 0x1bc439a874281d3 0xc451874f114a) (w 0x146c44c851f01d2 0x2222001c01d09ea 0x12cc1ab401d819e 0x3be36982a481d3)) (q (w 0x3be077874f04e5 0x27545338329018d 0x18d450085a70dde 0x21245e588270e62) (w 0x1ac435b86d1113e 0x33c444800d1186 0xc44d813d1116 0x229407788990e6a))) (q (q (w 0x22c4208e00818f 0x4f444583031466 0x22c33788268117 0x226406788890926) (w 0x31c3a78f4d01de 0x2222060c0c10117 0x30444c800d003e 0xe04580031136)) (q (w 0x2264424811701a9 0xe00183250182 0x9c41b98eb91605 0x202c0f987bc803f) (w 0x1b9454f8245111a 0xc449813d1116 0x7c4348067104e 0x6e2045c8490216))))) (q (q (q (q (w 0x48c68e8153014e 0x58457785191136 0x2403089ab03e6 0x22c3a881cf0326) (w 0x21a43038057006a 0x222408586db003e 0x89c09e888b0fd2 0x85c44c8067104e)) (q (w 0x2642480031126 0x7e38d83210559 0x34004821516c1 0x12a429840099146) (w 0x18636980a4806b 0x3212045c0e71b61 0x3d3444f8e5117c6 0x1344448893001a))) (q (q (w 0x2442480671132 0x22a006c8270006 0x224c7a6889f17c6 0x3600680090006) (w 0x2400680611131 0x2400e80031126 0x261c789908007 0x3932006c20f0b75)) (q (w 0x7606d820f0c02 0x23aa026c0db0011 0x28c4030c7131e9a 0x76001801d009a) (w 0x3d343988f251461 0x102400e804d8da6 0x2f64085804c803b 0xd426640678da6)))) (q (q (q (w 0x74033403589a6 0x8fc746401d8812 0xdfc0ce816880cf 0x10ec14b87091eaa) (w 0x1d643c2408b860a 0x37444728e7b0d72 0x2963988f4d1286 0x22d436a83730f95)) (q (w 0x2a4c47240a5814a 0xbfc15d40c19cf6 0x395c4568d9d075e 0x36c41c81c7154e) (w 0x1d5c1a38252818f 0x339c405837b05c6 0xf3c063814715de 0x23ec5be800d181a))) (q (q (w 0x1ae41028607100e 0x2a4c47280c10d66 0x2f8c05788b510f6 0x343348730801b) (w 0xaac7a6887b1286 0x36001801d014a 0x11444568a251cad 0xdec5cc8b2108f6)) (q (w 0x1ae4063814701ba 0x165438982ab1cf6 0x16d447280db0042 0x201c6e88a030b76) (w 0x250c05788b5041e 0x761a389191d92 0x370c3a781cf1081 0x25247648003003a)))))) (q (q (q (q (q (w 0x155a00ec9190dde 0xe3c67d40219742 0x28bc6e1802111ca 0x22d4107801d119a) (w 0x3b244a18003015e 0x372200ecbe31232 0x3a4c398402197c6 0x22d4107801d014b)) (q (w 0xc76480af1286 0x21aa00ec00d1232 0x87c0e640c1931a 0x33e3698428818f) (w 0x36c085800917b1 0x1c3c38880cf11c6 0xc61f8dbb1462 0x22ba067c01d0da6))) (q (q (w 0x237c06d810b0012 0xc0678dbb009a 0x126a006c01d001a 0x190420b401d817a) (w 0x14644dd404d8c72 0x250c4bc895e817b 0x3561488866819f 0xa06ec36d14de)) (q (w 0x166417740ef85f2 0x92437589bf1352 0x45e38c87408203 0xf34524834d0979) (w 0x341209ec6050a1e 0x1b9c1d184730966 0x5865a98002828b 0x22bc28a87611095)))) (q (q (q (w 0x5a628888b50a2e 0x676185839f0e0d 0x65e0cd819712e1 0x24c05b8a2b04dd) (w 0x1a646cb849b1c0e 0x7161158002834f 0xf020e6c5a30789 0x77e00a800b0026)) (q (w 0x101a0f5c2230005 0x1de42f385e30806 0x160c29389d483df 0xfca0ffc69f0d36) (w 0x160c211852700e6 0x1a1c34287b50ad2 0x28420380830be2 0x110450a81850806))) (q (q (w 0xc426940738e3a 0x12ac03983ed0b9a 0x1ce04a86d702fa 0x20e09184fb02a1) (w 0x39c20c2c9fd1175 0x257a10ac1231a12 0x311c73d42178e96 0x8ac147422192be)) (q (w 0x2f9400142238c32 0x8ae3708adc844f 0x138c60283d30879 0x33426940e581ca) (w 0x1b4c0b240cd81ae 0x59632a800281af 0x4aa11ac2350005 0x94e007812b8ca6))))) (q (q (q (q (w 0x8aa139c1b11071 0x185c66d428587f2 0x27543ba88228517 0x11dc34f85830a4e) (w 0x29cc31a8b831066 0x3d3441f820f1b4e 0x2f4c4148be50006 0x195c41b8a311072)) (q (w 0x83c31a8a670e62 0x2f940018f4d107e 0xa3e3988bd31052 0xa3c2498b831065) (w 0x20dc1078a311072 0x3d3431a8657107e 0x20a45f280030e62 0x11dc34f428f97a6))) (q (q (w 0x149465e42a58926 0x8cc2c381cc8557 0x200c1b3844b01a2 0x3463898787101e) (w 0x34cc2e985650e79 0x143413942338f6a 0x9ce0438833006e 0x2dcc4de81911071)) (q (w 0xaee3a58844855b 0x2f4c42182ad04e6 0x210c3a88e63107e 0xc5c6d4427397a6) (w 0xc465e98b94855b 0x12fc00d831f01d5 0x1aa419287dd105e 0x30bc61040eb8dca)))) (q (q (q (w 0x73c1fd81250a86 0x153c20b88230f56 0x20bc20480eb0a92 0x1b9435583570fba) (w 0xb34172847081d7 0x102c545827b0432 0x32d400080c30982 0x105c21a877f0f1a)) (q (w 0xd5c0cf85490a9e 0x1b942fe89990492 0xc7c662400187f2 0x425f801b0187) (w 0x1b942fe824907f2 0x407588328003 0x1aa419287dd105e 0x1aac12485970b32))) (q (q (w 0x106401340018bfa 0x20ec0d882ba81d7 0x20e4075883307f2 0x17741fb83110002) (w 0x398c41f82730942 0x9c43728bd31086 0x2112000c2490bfa 0x2a4c1cf80031a36)) (q (w 0x20b2075c3031332 0x398c41f80eb1ade 0xa075c0011052 0xc7c07641259d3a) (w 0x2e5215dc01b04e7 0x1d5441140eb81d6 0x41a3827106f6 0x3084660400181d6))))))))) (q (q (q (q (q (q (q (q (w 0x13646ef40eb9ad6 0xfdc4a687650de2 0xd5c2ee81190246 0x1b94355859112c2) (w 0x1284188c2490bfa 0xcc6000874b0ea2 0x40420980e5019d 0x26a408f803b1cc6)) (q (w 0x6c5f040e58492 0x1eac3d887570826 0x1a6c74f849a8203 0x3942d28bcf013a) (w 0x4041fd84090f46 0x257c07582e1059a 0x48c08f85990b2e 0x128473185dd0076))) (q (q (w 0x371c4b989a91d1e 0x9242fe82710dca 0xc941bd40e58a2a 0x2f0447582210ff6) (w 0x128413883470622 0xcc40728e630492 0x8867a680e58002 0x3ac170877510c9)) (q (w 0x12842cc8dc70bba 0x1b94110890f1036 0x8862fe82490002 0x1162046c08d0f31) (w 0x39c19483dd08b6 0x2c543d4878d0432 0x2acc20a801b0ec6 0x23402b80a70156)))) (q (q (q (w 0x9242fe83610f46 0x29e166811f0076 0x104c025801b18bd 0xfec3d587b10eae) (w 0x3ac166811f014e 0x29e2fe82490076 0x1ee424986150855 0x1d2c5d640ab89ea)) (q (w 0x2ac01389bd0112 0x104c00c809d00da 0xfec3d587b10eae 0xb3405384f50a2e) (w 0x1a942cc83f701d6 0x25cc01d8119023e 0x26a474784a10bba 0x17f413886e51b8e))) (q (q (w 0x88407285a90492 0x48c4d440278002 0x29a036c2490bfa 0x25cc35280e50b52) (w 0x17746e384a10b32 0x3a3c03680270a2a 0x17f44d480010dca 0xec04640898492)) (q (w 0x254204ec2cd023e 0x14cc35b86d109de 0xf1c5c689090b9e 0x22460c809d1a9a) (w 0x15c1b087a303e6 0xb3408083fb0812 0x163c2cc83f701d6 0x25cc01d8119023e))))) (q (q (q (q (w 0x26a474784a10bba 0x9242fe86e51b8e 0x1b4013851501ca 0x3d3448740018002) (w 0x1b61318d7e804f 0xe1c0f380310fad 0xc544f18a191bea 0x375c475806106ea)) (q (w 0x436a8edd12c2 0x29941d740899cc6 0x21840e385b9013b 0x9c44b08dd711d6) (w 0x22ec2fe82490002 0x34ca053ce630112 0x2ae38681d10a5a 0xb8417c8b4b04ed))) (q (q (w 0x9242fe80ab075e 0x398c04488bb0002 0x2f3c3984089814e 0x2ae3a8895e814f) (w 0x22fa044ce630112 0x3ae04480e59e9a 0x27e47a68e791061 0x4075837513c6)) (q (w 0x3ae7318c470112 0x138c58841018ea2 0x13f430a89470b96 0x1d4460c8a631246) (w 0x1d8c3bf8cb508fe 0xc7c00d81f30eae 0x4044c289a70656 0x1b947478001028e)))) (q (q (q (w 0x9242fe89a90076 0x166435486ab0b1e 0x86604484a10b2e 0x7442c2829f11dd) (w 0xc9416283af038e 0x86400080eb05f2 0xc3a880890caa 0xe5c166808c8443)) (q (w 0x298c110426384ee 0x67c01d826303e6 0x17f44b982491352 0x80408040898112) (w 0x2a4c07541018112 0x67c01d84870726 0xe5c10c80891352 0x9240808277059a))) (q (q (w 0x2263a785fd12e6 0x25444918901128d 0x135456384d081d7 0x40636b8375020a) (w 0x13bc3788e6312c1 0x16a10cc4a907ee 0x177200dc2090036 0x9242fe86e50432)) (q (w 0x16e3a7808909ea 0x46412485fd1351 0x398c4a1405b80b6 0x16e044850900b6) (w 0x8664a48e27128d 0x12444f5806d09f9 0x1b5c491896707ca 0x8647a684a90ae6)))))) (q (q (q (q (q (w 0x1b9418183570232 0x142427a80010492 0x1d3c04487510a26 0x2bc45a406d80b6) (w 0x3d346b389228433 0x30e41234105820a 0x15cc08288bf115e 0x16a403682190952)) (q (w 0x142427a800100b6 0x16e3a880890a26 0x24fc4a88e2912a5 0x13fc3a8874f00b6) (w 0x218202dc0890a12 0x17741fc891f054e 0x2261fc85dc80db 0x22ba036c06d1299))) (q (q (w 0x1b2082c8b70112 0x9242fe86e51e9a 0x1b6731805b0002 0x8861c486b91bd5) (w 0x254404487f31245 0x9242fe86e500da 0x267a036c05b0002 0xc02d800103aa)) (q (w 0x3374248408996c6 0x1a6a123c6d70d92 0x30a131c4930c2a 0xc0c1958985040e) (w 0x1b6044806c8187 0x4044c05b08b9 0xa9c3f98104854f 0x412485fd0dca)))) (q (q (q (w 0xcaa036c06d00b6 0x30e18180c303ee 0x402d81d5075d 0x1b402d856313aa) (w 0xdc59c84ea820b 0x1b9408280170926 0xc0c03685210492 0x5e000805b03aa)) (q (w 0x392082c4d90b01 0x148408288c10e96 0x402d81d500da 0x22473180171176) (w 0x48c42e40018002 0x27643ba80179046 0x16e3a284d90ac2 0x9ca044c2e51b3d))) (q (q (w 0x2b9c32e820703ee 0x3961858347184e 0x107c05b802900e1 0x3fc2b484cd02ba) (w 0x1c2c42540298846 0x8640ea84230052 0xd5c08c827101ca 0x259a014c1470616)) (q (w 0xef42ed407181aa 0x183c00140b78772 0x4041f683be81cb 0xdd40bf89e313f2) (w 0x4160b488288203 0x2a3c124801b15d1 0x3be200dc3030166 0xb4c5a2415d8346))))) (q (q (q (q (w 0xa7c001416985a2 0x2640df806482ff 0x153c1f141bf86f2 0x1ca40768a830a92) (w 0xe0414b82b5018a 0x834196870106fe 0x1602062c32b03f6 0x28a400142078a42)) (q (w 0xa5e1b98df484e7 0x1eac041804b0ead 0xc3418783fd042a 0x20e091803f1646) (w 0xd0210ac0df161d 0xb94171875b1c1a 0x35ac5e382031762 0x92402b83610f46))) (q (q (w 0x1ce40d183a4853f 0xc2c2ed83fb10a6 0xb4c3cf87ab0d56 0xbbc172804e8347) (w 0xb4c0d18357023e 0x9246e382030eae 0x48c1fd404f83ea 0x13c6df83510bb6)) (q (w 0x80c0fa87570f56 0x68a027c2491b8e 0x6945d883571946 0x9e41cb8c6b0096) (w 0x4288829f009e 0x1b9412485fd1b8e 0x68e0288c3a809f 0xa0fac2f70005)))) (q (q (q (w 0x8dc001420385ea 0xa7e32c8002846f 0xa153c65b0005 0xb2400142cd8c96) (w 0xb1616280028593 0xa168c6610005 0xb1c001407f80fe 0xac615982b0858f)) (q (w 0x202157c2b3055d 0xacc11d40818566 0x8f6159823c8477 0xa03dc07b0005) (w 0xbac00142d38c9e 0xafe15f800285d7 0xa14ec29d0005 0xa8400142c18582))) (q (q (w 0x1de03b80028543 0xa17acb190005 0xacc31742f796ca 0x86e10d800285f3) (w 0xa186c9d90005 0xacc65c430f933e 0xc7e3c380028623 0xa194cdbd0005)) (q (w 0x2b2400143319aea 0xd2640880028683 0xa1a5caab0005 0x15dc001434d96e2) (w 0xba6174800286a3 0x26221b8c2b318c1 0xacc61943778566 0xe062bc800286ff))))))) (q (q (q (q (q (q (w 0xa1c5c8150005 0xacc09f43bb8fbe 0xef633e8002827f 0xa1e4c65f0005) (w 0x38540014025804a 0xf663db800287a7 0xa0d5c2b30355 0xacc0064005800a)) (q (w 0x1ce1598072801b 0xa111c2230005 0x16c00140d181a2 0x16e23284ca8007) (w 0xace42a88a11045 0x3a321eec6171b25 0x34c0f443df8246 0x3362069c31b0712))) (q (q (w 0xddc65b43e38bfe 0xf9e50c8df506ef 0x92e125824310d9 0x11e21f5c9590759) (w 0x5d40c543f393aa 0xff6181880487f7 0x2524205c76110cd 0x51c5d685150a22)) (q (w 0x114329867e8827 0x5f44808a711ac2 0x1b5c30a83e51c72 0x2362022c4190926) (w 0x1caa20bc98517e2 0x33ec4b38a3b0c6a 0x3744107842d11e2 0x73c187441f8c02)))) (q (q (q (w 0x107c215c8670853 0xb1220fc40b124a 0xdb477d442d82fe 0x2acc0aa88870092) (w 0x261419988d903e6 0x27fc24b41558826 0x104e17e861706da 0x377444382fd02a9)) (q (w 0x107c4b0840b124a 0x5bc1ae41558856 0x36c43381cf031a 0x2c9c4e9415582aa) (w 0x39042c186470932 0x282a1aec6170aea 0x126410f809b00de 0x14fc0ba876f0fa6))) (q (q (w 0xbf477f84d306ba 0x72430b8d3f039e 0x87c1ce44318dae 0x5c40b687d30b3e) (w 0x10c630b8d3f0862 0xf7a219c48d1de5 0x1f8c14488d9047e 0x191c26980410b8a)) (q (w 0x1a6c34c8eed1dde 0x24424c80ad0b06 0x10c40c580810126 0x73c69f81c912a6) (w 0x1b5c0a380db10ce 0x221c17e86170866 0xc1419688f11526 0x2584215815511e2))))) (q (q (q (q (w 0x105a020c40b083e 0x2b6020894901ce 0x556100800511e1 0x221c5438c2d10ce) (w 0x1060208949015a 0x2b61998ae702a9 0x1040aac75100e1 0x10416180708083)) (q (w 0x207c027830e8083 0xe4c187432d9226 0x25240e7867512ce 0xada199c0f1110e) (w 0x181c02b815307de 0x207c0418c78856f 0x73c19685111226 0x3c04a8ea28107))) (q (q (w 0x68c4b081f30db2 0x142ac82b7135a 0x244c19988f1062a 0x73c1968511182a) (w 0x236404186070812 0x252443386dd158a 0x10446080f1110e 0x12044cd880c856f)) (q (w 0xf1c25d86d9001e 0x874208896108a6 0x1d5c3d583ff0532 0x1444489881f0eb6) (w 0x15c303867512ce 0xc3a14cc0f1110e 0x48c15b8299178e 0x15c5598153042a)))) (q (q (q (w 0x236419680830c0e 0x219c36e81cf158a 0x221c4a48511182a 0xa6602088c101e2) (w 0x54c02b87611249 0x7244a985050246 0x221c14c86db0216 0xade02088c101e2)) (q (w 0xa6415b844511b1 0x55443380411182 0x7cc57789248083 0x82a14cc6f705b2) (w 0x436301810d0492 0x3e618c80f90681 0x3c14c85e71d31 0x20c46c42998c8e))) (q (q (w 0x3c444386dd158a 0x336c19b8c80856f 0x3c36c86f7101a 0x5d43e942d9812a) (w 0x8e4112833706e2 0xa040198ec08667 0x191c6b08333178a 0x3c04a82d90ca6)) (q (w 0x41c46c832d0776 0x3c436c86dd110e 0xce25a80410366 0x15a42c1855f0a5d) (w 0xa062098886820f 0xb0c4c280ad11b2 0xcc46080e705b3 0x3544b381470812)))))) (q (q (q (q (q (w 0x2b4443403390ce 0x39c5ae88d9163e 0xcc15b88c10586 0x259c02081b310ce) (w 0x3dc1fd403381aa 0x87c12b8288815b 0x62c0b6835c856f 0x3dc056851909a6)) (q (w 0xadc3e98353154a 0x11436b806f0102 0x185c69f82fd0866 0x1b0403387ee815b) (w 0x1fba033c0f713ae 0x87c12b8b7f0d82 0x48c15880670fa6 0x254c05081430a7e))) (q (q (w 0x23c28c84e70aea 0x24424c85690b06 0x6cc0a380ad0126 0x185c69f83470082) (w 0x252402288670852 0x19e07888c10066 0x38341fc855d09c1 0x724462853512a6)) (q (w 0x5340a48d610f8a 0x25d41ee8a8301b6 0x27f40f9820d130a 0xb0c433842900ce) (w 0xbf430b88c10866 0x104489881f01e2 0x249436b80d512ce 0xcc4a48045175a)))) (q (q (q (w 0x3842033c6e5028e 0x146427c8569078e 0x1a6408780ba811f 0x23c44ea8a1500e6) (w 0x7fc05a852702ca 0x105423e80a90b06 0x12ac26983c707da 0xa6406d85bd1ac2)) (q (w 0x35940a8800f012a 0x181c04789530246 0x207c033888700ae 0x249436b80410366) (w 0xcc4a48045175a 0x19e3728347028e 0x1ab429e819b09b9 0xb644d382010292))) (q (q (w 0x59c46082c30852 0x1b8c03388d9103e 0x3544b3808f12a6 0x51c5d680570c0e) (w 0x252436b8045124a 0x219c02081b30066 0x11403388d90502 0xce0a380331292)) (q (w 0xba020c2db0081 0x1b7436d80a1102e 0x292410a8552805f 0x4f402b854f0f72) (w 0x25240418409079a 0x1b7456288d9005e 0x25843018913103e 0x259c0198041110e))))) (q (q (q (q (w 0x219a017c86701aa 0x197431f88f1000a 0x2304161820919f6 0x1044438603005e) (w 0x3544b3803312c2 0x1606a89670ea2 0x1e5a017c00f0cf5 0x12c17381a51a0a)) (q (w 0x9e41cb82770072 0x92437280b718d6 0x1d440ea40338bfa 0x10635c8bae8073) (w 0xe540778039075d 0x2bbc165808c8073 0xbba022c4831016 0xbac1d5406783ee))) (q (q (w 0x1ce1b783ad03a2 0x203c401813306ed 0x2466e882268107 0x24e39886571d35) (w 0x89c6e8884b1862 0x3b3c050c84f10c2 0x218447a80a48153 0x89a052c0a91096)) (q (w 0x208c1fe8a33041e 0x212c052840505da 0x3d3443080a10152 0x12d409982548143) (w 0x211a052c38f060a 0x161412a8a93080a 0x2a625a8305064a 0x30c54e86251ded)))) (q (q (q (w 0x41248b490fa2 0x2154056c6e11b06 0x213408987f3108e 0x2a43a580ef0792) (w 0x2e0455b875103aa 0x161432e830504aa 0xc9425a88510fc2 0xe92054c0a110ca)) (q (w 0x2d240b480c3024e 0x1b8400082491aee 0xdbc3fb841c816b 0x1e8205bc7191572) (w 0xc0c05a832b1b06 0x1f8441180b7109a 0x219c423884f10a2 0x1bcc3b280d2816b))) (q (q (w 0x51c5ae8751109a 0x2844328ab7016a 0x2a442788670e32 0x4ec4e68742816b) (w 0x1bcc05b81e901a6 0x2f8205bc719150a 0x208c001851101ce 0x5a40cf84870072)) (q (w 0x46bb8b490cce 0x219c05a80b7109a 0x211c05088650fc2 0x21943a580a9109e) (w 0x5c0a740b58142 0x213428880e70366 0x208c38c8765075e 0x1d2c47e886717e2)))))))) (q (q (q (q (q (w 0x219405a82030ea2 0x2d6054884f0142 0x366c12a86f307f9 0x211a05bc7b503aa) (w 0xff42b082010d1e 0x208c12a82df150e 0x12d405b87190eca 0x2c942238846816f)) (q (w 0x219c05b8a89109a 0x2d41ca87510e96 0x28443280a9109e 0x2a422e884a8153) (w 0x194c2928858816b 0xec424b82330ba6 0x27542b0878a816f 0x361443086d9016e))) (q (q (w 0x8fc02c88470bfa 0xd9c38186f31882 0x2a442580a110ca 0x13c3b88846816f) (w 0x2d441180b7109a 0x2a442588510fc2 0xc61b885c816b 0x174c33c855509b2)) (q (w 0xebc1b387b5109a 0x2d407280ef0ff6 0x2192054c0a91096 0x219c05480a10ea2) (w 0x28605088650e96 0x2a60fb83070655 0x24f404180cb06d1 0x3d341898c17044e)))) (q (q (q (w 0x20e09980a1096a 0x213c04180a51095 0x303c0f04083844e 0x269c7458ab70526) (w 0xe3c5e0819d052a 0xe7c05088510fc2 0x16442340a58616 0x68c52484b2816b)) (q (w 0x180c2888c430236 0x1d3c0ea40b7840a 0x148c5f388548177 0x56c0b180db09ea) (w 0xecc170827d0092 0x2dc41183750176 0x46405a8603040a 0x1b7c4288a551782))) (q (q (w 0x1c84430802310ba 0x20c42680a51096 0x213c7048867044e 0x24443040838142) (w 0x20c36a884b0da2 0x161c6f64083909e 0xdf414b8373147e 0x198a048c8470e26)) (q (w 0x83c0a783990236 0xbf41d788610366 0x39c19781f314c6 0x1f8441182550a22) (w 0xdf438f84b510a2 0x20c048884b0606 0x2464238405108e 0x2172052cf4d10c1))))) (q (q (q (w 0x17942f188670046 0x8c1418866816b 0x8e05080830e26 0x28404187130505) (w 0x262c3208542816f 0x19ac39d86a50e0a 0xe640948c7302ba 0x1d743ce87d10f06)) (q (w 0x231412082450eb6 0x28c20640bb968a 0x4a46ea82770f06 0x882051c209069e) (w 0x148c31a84e9139a 0x215415e84010b1a 0xa6c77a8055013e 0x1e741cc8c7305ca))) (q (q (w 0x514120875b0f26 0xe841d180a31d1a 0x39c07088230176 0x264c5748e6b0412) (w 0x1c7c42887e10606 0x180c372871306fa 0x21740418b070122 0x29405b88670046)) (q (w 0x2f5a011c0a1016a 0x270c39681250b1e 0x2c1c011884b0daa 0x2440528603016a) (w 0x8e04187130142 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,60480052191273),(1,77077802335211619243884567),(2,17046683673),(4,32439150157844),(5,128657491853445),(6,139098757693485),(7,15638241382),(9,128657491853459),(10,128657491853475),(11,963856092365250583),(13,257522661737780766182893494296),(14,71939794175223253010284641),(15,15772115107),(16,1139467337351995437),(17,139098690592823),(18,1062939681744789548),(19,15368945731),(20,25424021012769839118459073808554074150),(21,87971467575429),(22,122059549311072),(23,1148547662720925798),(25,274853821217788366514542641177),(26,73752334210295467741446241),(27,13423403111),(28,84121028632629),(31,160627900459416695916788569122126245863430),(32,16443203738),(33,73752924555637177755795602),(34,1967594299905095968840263856758790),(35,3726625139097782820889),(38,14499631789826468495405),(39,255041340201673087950111580166),(44,1482921),(45,9003078579843499704525),(46,9740205152083120300036),(48,139105066057786),(50,534855083523274103454310801556),(51,10967246628989305117305263696784785412),(52,70125113921492577663877265),(53,905332388095271008),(54,963830800309477417),(55,900803498022609028),(56,17046683772),(57,12282175532),(58,1126002722857967760),(59,86321394720812),(61,86321126219820),(63,112710479093804),(64,918813498284212269),(65,139100704440405),(67,140202162593888),(68,2555858464787174035735602555764742),(69,17779763231227729135978901207406133252),(70,1807988108997664309254),(71,4949440321889103617971070257668104),(73,16980598940),(74,15369789542),(75,9076897086833690034331),(77,11678236816),(78,720633117735698468),(80,10469826645),(83,16979361836),(84,32988905938979),(85,138553766740065),(86,1405087155973144933704324911815202486580559878),(87,14228562004),(89,974901),(92,1107986675685277863),(94,9076798001594171441248),(96,54407860475112470654386221),(98,20770526226695852460005858329365774342),(99,1031441426146468003),(100,382836206641291283),(102,1098995420221366419),(103,125352647884884),(104,9335160489621985861676),(105,619044376476645174438402392167),(107,5132014195973871723601123439837280),(110,139100503220350),(116,19607451713049867542484281890147794948),(117,9298190405639774830664),(118,207993875130454222513822023684),(119,1450028),(124,1031441424804110380),(125,122608030015637),(128,9003042551044332789844),(129,76168304069934186304077908),(130,98966247776308),(131,66196510980246884559552608),(134,2089338279058619450611052665053190),(137,96768365895776),(139,140204243271867),(142,102262970482746),(144,76473782570673566584815718),(149,9003083092240293970125),(150,1139513522344337561),(153,1499289),(154,999917878022242400),(159,70730204146705235390537773),(160,963857191877664914),(170,17046683745),(171,17114579046),(176,1044961020786016300),(178,15906676780),(180,61026586763311),(188,7971279148033941493983188487290884),(189,120409073991839),(190,1031444725486919776),(191,102816082649132),(193,17114718310),(194,8412526000524090597412),(200,8449572673190710648928),(203,3247018804229014036511),(208,463922444504809545),(209,3837125451857222901777),(211,4827787950300406179649483396931681),(213,1135006066237988909),(215,4353927053985891147849),(216,1148536116775272544),(220,3541982045879048208390),(222,140200283381930),(223,7969961806681815064724),(224,95668317397088),(225,10805829728),(226,125905424130092),(230,124804368728166),(231,10805813344),(232,11678261401),(233,9408947487359381061734),(234,10805780576),(235,10805715040),(236,9076870068534930620518),(238,1148527867484487776),(239,128657491853511),(241,3726467505962992566307),(245,125905155678252),(246,1022418282765238435),(247,1058473469204021350),(248,8338770590665645785251),(250,11879456812),(255,8707908158314941038688),(257,11879653420),(259,999917325514907744),(261,3837377653436489867269),(265,99516339658848),(266,3247009793179455217672),(267,138553766961252),(268,14227767348),(269,6899875010021461950508),(270,360328107062009881),(273,8449514106052442005548),(275,2072620),(276,118760745992288),(277,60480052568134),(281,1148553160748703840),(282,125906229436460),(283,125905155432492),(285,6641584561993418833965),(286,8412471993069535789101),(291,1031449123533430937),(293,819747498070695971),(294,130857723044009),(295,5963320608758734235036160794886178),(296,117111478550624),(297,9003083090590825029734),(299,92919941062758),(301,96218610196582),(302,102816619503718),(304,96218475946086),(305,1062975419631140960),(306,100617059360870),(307,1044952225028030560),(308,783718705347706983),(309,454892702778204165),(310,1004359347591594057),(311,819750800901554279),(313,8707705475438841454636),(321,17114808422),(322,495452590638293065),(323,604185772123488610947104571494),(325,604186074244249553108765049001),(326,247727119315181573),(327,139098422247448),(328,139654956556414),(334,96218744381484),(335,16980484140),(336,129204361715756),(337,35666780062882018712018969),(338,110511723954272),(339,15906480172),(341,1148557007898730592),(342,1099004215307821204),(343,1053937981793255469),(345,64684910866753048957214761),(349,160630558854513990077229373878108516687878),(351,97318255829036),(352,130303604662316),(353,1143983582973763637),(354,1062946280492531756),(355,1062946280492335148),(356,1062946280089681964),(358,15906725932),(360,130307497500716),(361,130307900350508),(362,1148536665725583456),(363,131403519107230),(366,1139541012483850294),(372,6899870506421901688876),(375,163424709612943488351884935172),(377,122609909063777),(378,1126002723462176812),(379,129205167120428),(380,131403116462125),(390,11879563308),(391,1310764),(392,128654337433645),(399,137451504164908),(404,53199008586589874149933100),(408,130306758639660),(412,292182262275129489041381335062),(413,101167217803412),(416,1031423832416747564),(418,609135717120774578350027063398),(420,1099004214502015020),(421,524947030216719795319502569516),(422,1031411185482768428),(424,125907236102188),(425,117112149655684),(426,125909316288644),(428,17281708413190526589696146536373886992),(429,1139541012483833908),(432,3800358072196287201305),(433,828762947891486873),(437,31435797935129352399659044),(447,1148553157460328493),(448,819754098966593580),(450,12550750362),(453,1071986465028489260),(456,8449568162991865888916),(461,14610105065593773359110),(462,8560320698775345209508),(474,89070240825411),(478,959369537114906668),(479,108312768168068),(480,109412279795844),(481,116009349562500),(482,124805442584708),(485,262473817026188621641226010630),(489,8707894651364685422636),(491,11953868503918762827780),(492,1071986467646193708),(493,986402678342148192),(497,35667370426252420283179049),(499,42041460281030697789724841752921309229),(501,1507481),(504,116561655931021),(505,101165674209376),(506,1765436344710070278),(510,12214247475),(511,179227241136199),(513,14362935495),(514,1384601),(515,1071984267951915110),(519,534852967017326266604579364937),(524,119311307448416),(525,40878588658329509370252511807982084132),(528,1139539913911959654),(529,119311307055200),(534,8707705472689995284524),(535,1806001730732261442),(537,1044961021390094432),(547,11342651488),(548,120407396073604),(551,9076870065234516426854),(555,129204831051872),(558,12147957856),(563,100067035111527),(565,1062962225491771532),(566,32040076413534074370097218),(570,563006585048506404),(571,15638012006),(572,101166882168928),(578,1513262256791060496),(582,14027432032),(583,12282306662),(585,14027399264),(586,7859263336088996159640),(587,101166882340960),(588,14026940512),(589,941364485729419361),(601,163424709428498568361369796612),(611,950371684984594581),(614,118761551593620),(620,140202699579488),(625,15053020599040051159106),(626,257522056647681663110960414726),(632,17114685542),(635,17114292326),(636,1098996520874180704),(638,1062975421309165769),(641,9408303396187145691161),(643,30528955996465790372315142),(652,119311441764448),(656,119311441272928),(658,140202699612256),(659,122610244640864),(661,119310501748832),(665,977397680794959969),(667,4353850486194484994118),(669,163424709797464981081071755273),(672,255035597656455968619560566788),(673,262470491963644302907209203716),(675,2048763556935944383391690479837190),(680,15053106174029839482925),(685,1044957173300117600),(687,122610245099616),(688,140202699120736),(691,122610110439520),(692,118761215754336),(696,1004422578033639521),(702,138552692973652),(703,122060287901792),(704,122060287508576),(705,122059750637664),(708,130857253314761),(713,3800452665933491224649),(717,16577388646),(722,1049464070926041191),(726,19607451722954899014019324377672318980),(734,73753109117679898526916813),(735,128108473950310),(736,15637749862),(741,1062977070777794724),(744,11342708889),(745,17114579119),(751,16912711807),(753,16577650790),(754,17114783846),(755,16040943718),(757,140203773485158),(758,140203772993638),(760,16040452198),(763,77078024074515998504714342),(773,86321596039264),(774,1031441426146426982),(777,37782769240621044566695972),(784,70126147101307335622434980),(788,36876296268389996135145517),(790,130307900006578),(797,1187936),(806,109962437927015),(814,68723436593188),(822,1648386740300103726),(832,140203102093414),(846,4353854988144777551891),(848,1053962173935091798),(849,797228950245154852),(862,118210989703264),(878,100617461932128),(891,1099008066819752038),(892,1044953874765234272),(897,17114685623),(920,2072812),(922,16980598910),(926,9408970010855680376928),(930,17114710238),(931,11879653534),(932,1310878),(937,486445941139071012),(939,14499438098204019703812),(941,14647012050793696116740),(943,963886874463207449),(944,117111478526048),(945,15089733908562725355524),(946,140204511518816),(947,1062960024790573152),(948,140203639161041),(949,6087889455221636931609),(950,3350793),(952,12148088928),(955,3187055),(957,138552693219412),(958,999917875270656096),(962,1139541012484096084),(970,1098979476296147091),(977,2109625636493197938334576721207319),(978,89070240825351),(985,122059750752352),(986,11678261344),(988,116561655046169),(989,900808995714924616),(991,140203504885856),(993,396363501956341780),(996,1130503024219029652),(1003,1026909785281298532),(1004,89070912028804),(1005,100616253915238),(1015,9076829517442761146470),(1017,13490135136),(1019,94019519832167),(1020,140202632413280),(1021,1507424),(1022,810737003167514676),(1024,1148532267679080617),(1025,139100503318676),(1026,1490998),(1028,9334782168009349824601),(1029,328785315336847385),(1030,9003074085041038983270),(1031,139100503318692),(1038,609136625364764877852272533606),(1048,1134996176338190460),(1050,140203706212448),(1056,1384608),(1065,423386199433338905),(1068,128657491853468),(1084,1053962173263708200),(1087,8560118008751278063718),(1089,73753182891128349166551142),(1110,1053962173800874068),(1113,1053962173263806516),(1130,563006585048571949),(1146,1026913084486623269),(1148,117111143162004),(1150,11812544665),(1158,16577421466),(1172,1135035763589218428),(1177,1139541013557887076),(1180,135252212621478),(1201,99517614858400),(1202,1017922379719188582),(1210,32988905807891),(1212,16980287588),(1213,138551887667272),(1218,32989040254996),(1221,3984965149814423920681),(1222,486445391383207977),(1225,454896551404675113),(1232,14698373267),(1235,270245118056177705),(1244,1098997070629642387),(1246,117661167190105),(1250,7933059333877948137574),(1252,140204713083116),(1255,134702322122836),(1256,1049449226176331828),(1258,1450142),(1265,134152566546579),(1267,1139511872942653588),(1276,125906430894243),(1277,1098979476296245411),(1278,32989040255012),(1281,30240126828564),(1284,56631627382820),(1290,120409074065540),(1295,108314177724548),(1304,16980590805),(1305,382835108740366361),(1306,31435502800738821360656454),(1311,139100369002659),(1315,12349415584),(1316,31435797948646747076239365),(1317,1062977070777671843),(1318,108312969625746),(1319,7969952822024025161860),(1324,396363501016604692),(1326,4353854988144777797654),(1331,59380540940324),(1336,1099007517265797316),(1341,8560320698775009304709),(1342,9002984002601855918242),(1343,9003042551046480740557),(1346,137451504328858),(1347,382838957232390169),(1348,842273746102460541),(1350,3800484172986323378212),(1353,32439150157865),(1354,73753035317191153861173381),(1359,531457195314110505),(1366,69219342060636069860417682),(1368,16980287614),(1369,3246955742287815188500),(1371,46733271146515),(1372,137451504328874),(1374,31435797948646748888268820),(1375,138550545735732),(1376,486445391383535689),(1381,125906229543081),(1382,1099004218328064201),(1394,3394597273062567346196),(1395,68723436593172),(1396,454893802491289620),(1399,328789163828871193),(1402,1130504673822130342),(1404,129205167120538),(1405,31435650374687562276347921),(1406,135804183290052),(1408,1098981125563646100),(1409,99517145055380),(1411,2072787),(1417,3247018800378709966856),(1422,75566866754954021060403378),(1423,12282306720),(1424,139103992881254),(1426,270246217769132073),(1429,1026913077574344741),(1431,12282232985),(1434,3837377677628765667349),(1435,16980336853),(1439,1441825),(1440,1071965574308085862),(1443,9003078578194030895252),(1453,6715425587531502321816),(1454,382838957366747161),(1457,562980193548214313),(1461,17046929533),(1469,31435797935126603150729241),(1471,8449410519962276364451),(1472,382838957232504857),(1473,486444290798067748),(1479,4353823444802960932889),(1484,207996898847158477818741964804),(1487,14647012061241271173124),(1488,120409074098333),(1491,1098977826223448212),(1492,109961364119641),(1504,69822948237350),(1505,3726571092053426774041),(1512,9297974263098257735804),(1516,139104596951092),(1520,3579064689608527872017),(1521,2072685),(1525,900805694293991495),(1528,1499305),(1529,1031448573777617060),(1531,3394597273064513642521),(1535,609121814252091692985545334792),(1538,436899197540278292),(1539,7822230224806176006290),(1540,65300374034207100688569364118008643590),(1547,134152700993684),(1548,130307496837164),(1554,134152700993700),(1556,3984965149811403989012),(1558,382838957635182617),(1559,1310769),(1560,16980590773),(1567,2072781),(1569,531457195313979417),(1571,134698496720948),(1581,31435318265738591692202009),(1593,481942341511651369),(1594,75564763641462789311365272),(1597,81919455436868),(1604,7379512870086816972872),(1619,9408668240540568248489),(1630,140204712902839),(1636,73752334255334215747051668),(1637,125906229469332),(1648,33249297426088779860983830),(1651,454892702174224403),(1653,3837161484503136673800),(1659,6715371477258046119973),(1660,623990696393527666154492207129),(1661,3984965149811873849380),(1665,1031449121452834983),(1669,382836208453320729),(1670,671084725137514504),(1675,3800421132487614578713),(1676,138549740429352),(1681,138002401026172),(1689,140204511772847),(1692,1026920231715643492),(1694,828762948495499414),(1696,130307497607301),(1702,31435650374687562141933576),(1704,604184865318240770800217137285),(1706,9076640358562769789097),(1708,7268485587786690797638),(1714,3800421132487614603289),(1715,8449581680390569533588),(1717,3800358068347996520473),(1723,463901001746030614),(1724,9297974255401676275756),(1726,1107986125593714838),(1727,130307497607292),(1730,563006585048506409),(1735,8781713130314444120229),(1739,130857454641328),(1744,3579064689608527888401),(1747,2072811),(1753,1044961021390299300),(1754,1031441424669900933),(1755,140204242788527),(1757,16980287675),(1763,531454995149824019),(1766,125906229469350),(1768,55529297059885),(1771,572013781484757033),(1776,125357748953229),(1779,1031423831544315944),(1787,1031443076219478164),(1790,1053967671761666148),(1807,1053962173263970376),(1812,17114833109),(1814,75566940623002805772632227),(1820,8449581680390435315910),(1824,1053968221517553861),(1837,1130529414847094932),(1838,4161200135),(1843,8191327264457341788313),(1847,215511124738119),(1853,16980541627),(1854,1783493626253754412),(1855,67401968339036117913903126),(1857,138549740183592),(1858,1135006622772535420),(1859,9334507393999207432212),(1862,30240126844950),(1873,4949482416688578056022603790172324),(1874,75566940623005555088785586),(1875,31435797948640151952490501),(1880,1130529414847176891),(1882,74357940935341590908985522),(1885,3837386660635610472456),(1892,16980418761),(1893,9261364529218845106300),(1903,16980025470),(1905,1139541013557887132),(1906,138550947840058),(1909,139104127500388),(1914,3837377660034230853640),(1915,463924643527991334),(1931,74658069272249867607261336),(1939,9003065070144330571980),(1940,14362771575),(1955,125906632220841),(1956,563005482449936429),(1958,2072805),(1963,1098996520873828500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2445022 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c068812d07cd 0x166c04184b504ba 0x3d340508023109a 0x218447a8e8680ab) (w 0x2c1c411812101ce 0x212c12e88470266 0x21342cd831b00aa 0x28404187130046)) (q (w 0x30a43938ae48047 0x15628880e7150e 0x21941818a891099 0xe419580838046) (w 0x197442780551046 0x8c432886111ea 0x1c945fb405584e2 0x20c4118511150e))) (q (q (w 0x219432e884f0d5a 0xe441140838046 0x21940418a330656 0xbc5b540838046) (w 0x21940b280a101de 0x20e04182010046 0x20c430405580aa 0xf6202ac0550c06)) (q (w 0x21642b082a7091a 0xa0c27887450e2e 0x11dc6cb40838306 0x2e0c42c89d510aa) (w 0x81431f87170ac2 0x20c14184f10e8a 0x1d443a588670306 0x20e01188650142)))) (q (q (q (w 0xa0c278871710b1 0x219c0c182530123 0x25401188650e96 0x20c43080a10db2) (w 0x177a02ac0551096 0x365c04840238046 0xbf401188670306 0x28402a88470b82)) (q (w 0x15610182228047 0x1bda041c4a91389 0x115451a409182ca 0xaea04fc53708da) (w 0x3b8a050c9850492 0x216c36989c90c92 0xc5c71640a38046 0x2d600b8d76814b))) (q (q (w 0x1c7475880cd0301 0xdec0bf82f5070a 0xc3c0ea87b50386 0x1fec011885b0dae) (w 0x3e413987d8816f 0x8c42d80b7077a 0x28205bc16501de 0x211c42580390152)) (q (w 0x208c21184050202 0x215434085fb0a06 0x213422b885d0806 0x191c38187bf09fa) (w 0x1b5c42887e10b3a 0x219c3a8802310b6 0x2a67a688650e96 0x2dc1fe8039134d))))) (q (q (q (q (w 0xa4080884f1096 0x216c36b88510846 0x3d3443287510046 0x924372834704e2) (w 0x1d4441a80b48073 0x3d34432874b10ce 0xda05ac0010cce 0xaca05bc1b1010e)) (q (w 0x2d442580b70322 0x1b5c1a385f70072 0x219c3a8802310b6 0x9c47a688650e96) (w 0x2a4c1bf884e8073 0xd9c1d7884b01de 0x213437987fb0466 0x1d2c43387510072))) (q (q (w 0x1fe201ccf4d10ca 0x194c42c85250ed2 0x21943a588670ea2 0x2172054c0a91e9a) (w 0x208c42680b70a06 0x10145f8802f10aa 0xe442382fd0ece 0x219c3a8802310b6)) (q (w 0x2a47a688650e96 0x21946c28182805f 0x211c2b08cbd0e8a 0x218407782fd13aa) (w 0x23d432e4039805e 0xdb41b3884f1096 0x174c3a184970e32 0x2a601c86f3005e)))) (q (q (q (w 0xe405ac7b5075d 0x263413281d28177 0x1b0c39e8635054e 0xbc43080bb1a66) (w 0x216424684d90de6 0x2a638180a90a4a 0xdb424b8db7194d 0xaac05140bb8de6)) (q (w 0x2ec42380a910ca 0x38a442d40398072 0x361414140a38046 0x28c432802f10c2) (w 0xa400183568153 0xa0c03682490cce 0x214418580a90eca 0xe442686e50046))) (q (q (w 0x6f2001c0a310ca 0x7543da837b02fe 0x13dc3fd83af1b0a 0x9c401c802f10c2) (w 0xeba014c0a310ca 0x1fe439e805b0ace 0x1c5c38a8859091a 0x213c00186b30d8a)) (q (w 0xe011885b0052 0x27546c2856102ad 0x28c432800301de 0x4d2001c02f10c2) (w 0x2dc42e8beb0832 0x1ed433381830456 0x8c42d85d30e8a 0xb52014c02f10c2)))))) (q (q (q (q (q (w 0xbe20c84931002 0x13840178beb03b9 0x136442e80170a0a 0x44c41180290aaa) (w 0x2134372802310b6 0xc42382fd0072 0x1d4471488648007 0x2dac001802310b6)) (q (w 0x1cbc04988648007 0x2194011885b0da6 0xdd443540038006 0x14422401786f2) (w 0x8e36e8002800b 0x12014c1cf0005 0xa444b387510426 0x10641528228805f))) (q (q (w 0xbe01780028073 0xab2036c10b0005 0xa745bf40938db2 0x4cc00240a384be) (w 0x3400140a991b2 0x2de07f8002801b 0x332205dc155088d 0xf9455680f3095a)) (q (w 0x28404840c38dae 0x1ec1a581608123 0xc056860b001e 0x244c40f8949156e) (w 0xc0c19581f3028e 0x24940ea898501b6 0x2c940b280ef04c6 0x2a44c989610ea2)))) (q (q (q (w 0x230405d88870586 0x1b5c04840a1805e 0x249430380a1096a 0x1d440b280ef04c6) (w 0xcac4b081f303ee 0x207c1618993164a 0x230418180b31226 0x221c0a380a9005e)) (q (w 0x1600280710176 0x359a017c0fd0005 0x235a038c4a90a36 0x1d2c002409193fa) (w 0x22fa054c5250143 0x33ac44240ad8ea2 0x1a144e440bb917e 0x1c343a187450d62))) (q (q (w 0x24cc2fa82828197 0x32c3fc40d18e1a 0x356519800c8197 0x32070c20f0ea6) (w 0xa3c3f98e1f1706 0xd6c068820f01c2 0x30c406585251266 0x1cc431a8657053e)) (q (w 0x3c9a065c70d1b4e 0x1092068c4230da6 0x387c24984770a56 0x18d41078b8314ce) (w 0xefc1e08933053e 0x1e1400a800b0026 0x22ca068c65701a2 0x34632b80d108ba))))) (q (q (q (q (w 0x1b1c0e78a310221 0x1b5419e8b0312c6 0x21e4459837305fa 0x299c4c681f3041e) (w 0x344499829f0c6a 0x38632b800b0026 0x203c3a980d506b5 0x259443c823d040a)) (q (w 0x24cc14f86510c6a 0x5400983c1078a 0x2c4a072c6570016 0x387c35080db00ae) (w 0x293c20c851901ae 0x4c00a800b0786 0x387c35e86a081af 0x35c3c28b83007e))) (q (q (w 0x8143a980d51166 0xed414f86510c6a 0x39416e89330f4a 0x54009880901c2) (w 0x34414786570016 0x32e06580050dbe 0x1ed40eb806f10fd 0xbf41b98963054a)) (q (w 0xc0c06a40d78b82 0x21e406b835b041e 0x38407282dd0196 0x24cc00580d1051e) (w 0x32e3988657053e 0x1d9a00bc01708f1 0x11dc21040d185fa 0x1b4414540d58926)))) (q (q (q (w 0x38632484430b3a 0x32a072ccf70655 0x38470f40cb9b4e 0x34434d891f091a) (w 0x17cc2fd85f51dd6 0x387a070c2fd0196 0x12346fe80f18c02 0x17cc068869b1e9a)) (q (w 0x38459082fd0196 0x11c06b87fc81e7 0x259403582dd051e 0xf0414f86010f76) (w 0x540058013039a 0x3cc32b89330f0a 0x2e06580e11642 0x1cc432b80f11265))) (q (q (w 0x32c2f98b2104ce 0x34448f400b8016 0x2c2fd85f51dd6 0x2202005c0cb1e9a) (w 0x21b2009c5f50bfa 0x30fc43c401596ba 0x180c300887501aa 0x1cc2023c00b0196)) (q (w 0x4a023c0471dd6 0x2c023864d1d92 0x4e59b800b8196 0x22ea023cdbb11d5) (w 0xac040406b8182 0x126429f8003031e 0x89c22085690b02 0xf6a015c00b03aa))))))) (q (q (q (q (q (q (w 0x1cc41d989d50d22 0x5c43a440c18016 0xc0608159031a 0xae00581d50056) (w 0x4c0838691075d 0x2c0e787310056 0x160c29387488057 0x2c0e7802b0926)) (q (w 0xae288875e8017 0xa060c5f10d29 0x157c103400b8016 0x35615086328197) (w 0x35e00881410fb5 0xac070c7610005 0xae28a8147137a 0x1d12043c515010e))) (q (q (w 0xdc2c087b50bda 0x136404387b90362 0xae28a84f50056 0x1ee2043c6d714fd) (w 0xa009c5150026 0xac05040f18212 0xa009c0131246 0x2c491402b838e)) (q (w 0x3ce18d8eb48143 0xa07cc7950005 0xdec24b40fd9742 0x4dc04b80d881ff) (w 0x3fc2cd8a1f1106 0x108c28c84c90806 0x1a3404d85270b02 0x390425581ff0932)))) (q (q (q (w 0x2542f885e70f6a 0x25e36b880d07da 0x18a206cc2d307a5 0xdd41f540ff8c72) (w 0x41e0c980028203 0x133a084c6c70f91 0x1a4a085c4ab0846 0x8b4581401d803a)) (q (w 0x44608b8004821f 0x12089c6c715e9 0x1b24043411789b2 0x38e453881df0b7a) (w 0x10641f284930c2a 0xd0a043c6d702fa 0x4860f982751a1a 0x1fc2092c1830009))) (q (q (w 0xee01d803d1d1a 0xf636b84430b79 0xd9c18980b91271 0x49e29280048173) (w 0x30a07bc0f70005 0x48c19c40c3848e 0x145c00941298a0a 0x4b618e81ec8027)) (q (w 0x36ca09ac36f06c5 0x167406c41378c2a 0x4f61a98a4e81b3 0x3b2a0a1c6db14f9) (w 0x1bb434e41458d66 0x28e0f580a28293 0x2aca052c6d90149 0x1b34021414d8a2e))))) (q (q (q (q (w 0x55604a82528087 0x3fa0abc6e907c5 0x3c14340ff8e12 0x56e37481ae82b3) (w 0x65a044c2cf0111 0x1b64751415d8332 0x59e285854682c7 0x5e2094c6ed0251)) (q (w 0x17fc3d141719cba 0xfe376803e82f3 0x22a0bec60706b1 0x1c64002408b8872) (w 0x60e37980048303 0x120c5c6f10009 0x1c5c00241918e2a 0x65e2f280048327))) (q (q (w 0x120ccc6710009 0x17b4002419b8cf2 0x67e2b58004833b 0x120d2c5eb0009) (w 0x1d1400241af8ac2 0x6f63a080048363 0x120e3c7430009 0x5cc00140058e7e)) (q (w 0x5d60ba800282e7 0xa0c3c1870005 0x5bc001416d82da 0x5de0bb800282df) (w 0xa03ec07d0005 0x1e4001407f80fe 0x3d607a800280f3 0xa0e4c1cb0005)))) (q (q (q (w 0x1ec00141898312 0x1de03b800280f7 0xa0ddc1bb0005 0x63c001418d831a) (w 0x31618280c48007 0x4920c7ca670249 0x184a0e5c667050a 0x66c0de41cd872a)) (q (w 0x74e0bb818c839f 0x13320ebc6670361 0x2dc7ab41dd816e 0x108c05b84ce83c3) (w 0x7b66f0810683d3 0x7de00182bf0709 0xa0ffca59065d 0x2c424d420780ee))) (q (q (w 0x84e3a7800a8163 0x2f62110c1771509 0x7441bd42238da6 0x26a0e8c3ab075e) (w 0x8b60d482298392 0x113404c82af02f5 0x30617880c08133 0x2af20bdcb2b1405)) (q (w 0x6f2119c3cd040a 0x84c09281970e6a 0x6440ef81d8847b 0x77e0cb86c30326) (w 0x235a122c183038d 0x6f2123c8850002 0x14344194253832e 0xc4c58e42558f72)))))) (q (q (q (q (q (w 0x9ce4c6895e84cf 0x18d44af898d0661 0x9f66eb88ee84eb 0x6f2140c1af0e91) (w 0x62c05e42838306 0x62c00240bd822e 0x64470f4285822e 0x2a3446b42878326)) (q (w 0x6c40d789d48517 0xdbc09a83f28523 0xa5601188d68527 0xe220f6c1ed03b9) (w 0xc7c418832302e6 0x3c5c6aa429780f6 0xe1a12cc31b04b2 0x4940de429982fe))) (q (q (w 0x17c24580be8537 0x8dc168802480bf 0x33e40788106804b 0x24a402f8923004a) (w 0x2a140b981771062 0x210c17b8181063e 0x1dc0fa83a906de 0x764142840280bf)) (q (w 0x7d608b81c6817f 0x20c1ff8afb1245 0x199c0de408392a2 0x1ec404182471bae) (w 0x1d8c47786c10d8e 0x7cc0fc8b010686 0x243c40d83470db6 0x20a14fc8850c06)))) (q (q (q (w 0xd3c12481710f56 0x20e0918119121e 0x46c041829f04f1 0x368402881190246) (w 0x12ca041c8850c06 0x48c13c817d1d4e 0x46e02b811b023e 0x399a08fc31917a1)) (q (w 0x8ca0b8c521035e 0x2a5408f417d8c0e 0xa6a119c6d90d96 0x9e60cb812503be) (w 0x20a214fc213117d 0x3562151c8a70546 0x108c2b48afd08fa 0x65c1fc82a303aa))) (q (q (w 0x3ca42aa81bd0506 0x6c408b88b70a02 0x16941b682a2854b 0xa8e280840907f2) (w 0xa8c06b85c106f5 0xeac07b80f10ffa 0x16c3298b470846 0x644459848d0d2e)) (q (w 0x155415286b30d8a 0x45c79488b7024e 0x16e0d881af13aa 0x1ac16682a71165) (w 0x124c23b86970c6a 0x16c45780870c36 0x6c40d789d5024e 0x22bc0c882a480b7))))) (q (q (q (q (w 0x1a646cb84931166 0x49c0d789d500b6 0x5bc1c4405b8362 0xa660c0829881af) (w 0xcfa06bc18101ad 0x26a151c325188e 0x1fea0e0c1c10efa 0xc341d542a58ea2)) (q (w 0x2e2155c3ad0376 0x15540eb40b98306 0x9e20ebc4e119c2 0xac609282ad9b2e) (w 0x26a159c6e5171d 0x3a215bc38902de 0x41a028c0510a76 0x62c17940e980fe))) (q (q (w 0xaee0c081b1037a 0xc3404d81c9075d 0xaf618a829901ae 0xafe0b780290e91) (w 0xb0e33380010249 0x6c2168c029075d 0xa040d842d3822e 0x1d2c16ac2c30052)) (q (w 0x234c1b988810ea2 0xb42152c2a506ce 0x40441f42d981de 0x6c40d783f285b7) (w 0xb7e201881c85bb 0x1cba028c14b00a1 0x203c69c81e50226 0xc94623880306ce)))) (q (q (q (w 0x22020f2c2a512be 0x34e441f8a3f009e 0x8f44838813005e 0xa944af8227019e) (w 0x20fa173c1e511a6 0xa8c4408375009e 0x241c4098317147e 0x257c11380cf047a)) (q (w 0xb9c0f288d3054a 0x204c02782da8547 0x257c113823d120e 0xc643eb42db854a) (w 0x22041b9810f13ce 0x234c17382a305b6 0xa944af80cf03ca 0x43e0938244819f))) (q (q (w 0x5ec06d81d31dd5 0x20fc0158b2f11a6 0x29c1c788eb0e62 0x3baa0bdc0cf1176) (w 0x28cc18188d30442 0xe3c475806102f6 0x22ec053800d1656 0x612006c731019e)) (q (w 0x4cc4694061819e 0x29c595800d00c2 0x11a030c0cf1176 0x2a1c4a1832b060a) (w 0x29c5958061107e 0x3606788bb001a 0x5dc0204047880a 0xe3c4758eeb1cf6)))))))) (q (q (q (q (q (q (q (w 0x1cc406788bb014e 0x20fc06788bb16ba 0x3744694041808e 0x250a006c00d0082) (w 0x36109800d12f2 0x5dc00182c10709 0x108c05b81ec8083 0x1860b781f6808f)) (q (w 0x2aa053c077020d 0x5ee16c80ab801a 0x257c1ca8b2b0655 0x33c45d8303001a) (w 0x74e0148840830b 0x79617e85c10561 0x2ac0bd81d30309 0x3410b418591a6))) (q (q (w 0x60415f8a84801b 0x22ec4408a9311d6 0x33e0c2817b019e 0x6140678029163d) (w 0x11e2006c00d0156 0x11dc15640ab86de 0x5ee0c081ce819f 0xdaa0c2c1810505)) (q (w 0x22120e7c2090c06 0xa3c42141ed8016 0x85e362828483ef 0x19b2110c181038d) (w 0x4941c542858c4e 0x6c473f8b40851f 0xc0c1598123047e 0xa6404d42a38166)))) (q (q (q (w 0x170434c40d781ae 0x1b42674299824a 0x3bc5ad42a58db6 0xc5415f83888583) (w 0x45c41d42db8302 0x6440d281bc85cf 0xb0c14841a5832e 0x1acc14d4291875e)) (q (w 0x11747a4886a85d7 0xb6400682d5104a 0x754148888485ab 0x35f2148c2d503ee) (w 0x4c409a8269063a 0x4d622e88a68263 0x73610286030399 0x2cbc09a4269801a))) (q (q (w 0xb640ea829104d2 0x9a63468582826b 0xb561f982dd035e 0x75409a8b2f10d9) (w 0x73441241358522 0x73405c8828839b 0xa4400681351056 0xb541d8413585b2)) (q (w 0x7dc46b81d506de 0x246a09ac291026a 0x113c11f880b0566 0x33c0de84030d86) (w 0xb0c4c68753032e 0x73610286030c7e 0x1b0c227823f1015 0x33c0de8403118e))))) (q (q (q (q (w 0x7344c68197024a 0x18fc0d7811713aa 0x4920e6c00d040a 0x734148c1b1131a) (w 0x2d20e6c00d0c7e 0x1b0c201844f04ca 0xac4092829b08ee 0x6bc08b89d5131a)) (q (w 0x7340c1800d0c7e 0x18fc148813505b2 0xac205ac00d05b2 0x132a0e6c5f30bea) (w 0x1b6c1e383af0ace 0x1274354886b0b66 0x214c26e8f4910f6 0x141409189d5039a))) (q (q (w 0x15540d7811710fa 0xeba132c6e50c7e 0x6c40cd87b504d2 0x33ea132c00d04ca) (w 0x7360d789d5039a 0xe540e6818f0361 0x21b405c886b041e 0xb6431f80b504ca)) (q (w 0x6c205ac135001a 0xf2c737418f8586 0x12944c585b7009a 0x137412082490d52) (w 0x48c0a4812909c2 0x1b8c2828c73040a 0xf1c235404d8c06 0x24a449180790c6a)))) (q (q (q (w 0x72c04d82731412 0x6140bd829b0332 0x49c0d782050302 0x206c02688d70306) (w 0x243c2aa811712a2 0x3416c8135110a 0x4f44a34079816a 0x5042b38a5d000e)) (q (w 0x125c1d8825f0232 0xc4c1b3893906be 0x1e44778a93117e 0x13446b818313aa) (w 0x45c4a885050dc6 0x206c0a38555035e 0x2d4442800d121e 0x235a003c2d9026a))) (q (q (w 0x1eca03cc885031e 0x644494819b091a 0x1e412281b10326 0x41a003c0b5000e) (w 0x1e603b820701f6 0x7d2003c1d3000d 0x67412940b58316 0x1e005800681f7)) (q (w 0x180c02b811b02a5 0x15c5ff880a8237 0x4d60c581bc8253 0xec44ea82f10261) (w 0x4f6010800c8263 0x21ac10282490139 0x342fa8805027a 0xae41458884813b)))))) (q (q (q (q (q (w 0x83c533832b0c7e 0x361445f414987fa 0x3404e814910d6 0x60c1b78130813b) (w 0x404202802b013a 0x4c60088c06813b 0x5ec1d7822d038d 0x6a416b41538302)) (q (w 0x6f40e383ad0756 0x12410a417b8302 0x3fc1fb8543084e 0x164433386850456) (w 0x1cc41ad8535037a 0xf1c1e888af0c36 0x16cc56081fd0422 0x22ac3f6859114ce))) (q (q (w 0x8642fa80dd114e 0x1cd45ec86b10446 0x1ac45f181531152 0x20a443582fd17b2) (w 0x3404e8021020a 0x4f45f1806a8043 0xbe2010c02104e2 0xe1c15d82b70552)) (q (w 0xebc360890d0392 0x2a12024c18102a6 0xbf44ea814902de 0x374447781810092) (w 0xbf4024406b91aa 0x8403580ac81bb 0x3b7c010c007001a 0xc2c1cd854080d7)))) (q (q (q (w 0x3a0a082c75b01ff 0x1ac010800700b2 0x12462188ee827b 0x9dc31c82e10112) (w 0x17d440d8843131a 0x92400082050dc2 0x81405c880508ea 0x274010806b027a)) (q (w 0x8f4010c007001a 0x6ec4ea82ac80d7 0x4444774089824a 0xa6a04ec1251ba2) (w 0x27209ec8ef0302 0x840cb80070ea2 0x33a04ec06b001a 0x494442892305fa))) (q (q (w 0x6160dd82288293 0x274003806b0159 0x3a0c01081e4813b 0x33a035c00700d6) (w 0x9e20c7c4770836 0x49423b86930912 0x676080809c8333 0x4943018197031d)) (q (w 0xb9459f811a831f 0x2e446b8bc305c2 0x1454487809d0353 0x674421818f1246) (w 0x34003806b040a 0x6a20c7c021047a 0x248c28a890f040a 0x210c0c786350332))))) (q (q (q (q (w 0x84003823d033a 0x1d44006806b013a 0x1ae1138021800e 0x33a04ec20311f9) (w 0x6c067c12501de 0x180c28388d71246 0x274442820900e6 0x26a00dc81b028e)) (q (w 0x24a41c082a10376 0xb24162807700fe 0x4d44a8409d8662 0x53c04d81230336) (w 0xe040d981bb0392 0x28cc0f9809d0326 0xc0c4a3884301ce 0xeac1b688bf11ae))) (q (q (w 0x251c28488850406 0xc145cf8e7c826b 0x2dec5438a3307aa 0x210c09a86030412) (w 0x22fc487881b0036 0x1c006806b128e 0xac187401b8042 0xca20a7c021026b)) (q (w 0x3dc0c48831053a 0x1ac4269418981e2 0x64c25583c7037a 0x93431a83310b66) (w 0x2741988d8e831f 0xdc1518951033e 0x66c0d8818f1246 0x6ec04d81890a2a)))) (q (q (q (w 0xdb446b83810392 0x16442fa88430756 0x1204ec8bf0406 0x2240ef849b00f2) (w 0x17040a9840908c2 0x5240928299051e 0x2740cb88850406 0x22140a78007001a)) (q (w 0x1e6010801b1562 0x20c202ec08500b9 0x1ec0ba875703b6 0x41c0c683f51252) (w 0x6cc0db81b501d2 0xca03dc90f1036 0xd1c138824706c2 0x65454f80508067))) (q (q (w 0xb8418688ef1dea 0x2cc48783ab02f6 0xa341bd8033032e 0x180c138834715d2) (w 0x22fc4218ce70412 0x1fdc0c08c7480a3 0xc04182836511de 0x3aea042c183117e)) (q (w 0x9ac1978b990296 0x9c440d8119010a 0x22fc4218ce70412 0xc1c0258b98810b) (w 0xa12025c32f02a2 0x9dc2ec81e3059e 0x2e643d382430eee 0x12c071832707ae))))))) (q (q (q (q (q (q (w 0x180c40d84e5010a 0x282422d859119ce 0x8244218a670166 0x36c269404b917e) (w 0x4a40a686b90d9a 0x2bbc17083af0366 0x60c25a82ab0096 0x210c1048a09078e)) (q (w 0x72402f404b917e 0xc0418288ef01ae 0x235c28a804a80bf 0x248a025c84300a2) (w 0x1b1c07d4085819e 0x6ec0e481290136 0xb8416583af00f6 0x694042880b15de))) (q (q (w 0x36c46b81830a2a 0x17c135832f0096 0x824673805111ae 0x1c0a7884300f2) (w 0x6c55888bf0042 0x164442401b801a 0x210a025c01b00d6 0x14600d806b0202)) (q (w 0x8546a682ef0b59 0xf340b3805703f2 0x33a02fca49153e 0x17c491803f021a) (w 0x1454301890f1036 0x6f201fc30b0dca 0x1e66bc805f8212 0x23420a83cf0105)))) (q (q (q (w 0xd0c0f98aef008a 0x248c02b80790632 0x9c440d8197019e 0x310c54f85150c06) (w 0x2bc03682c30dca 0xaf4477803f139e 0x20c082404591ae 0xcc6e3820b03f2)) (q (w 0x2bc03680450492 0x9c4487881b007e 0x235c37285150c06 0xce1a382bd11de) (w 0x14401980b911ad 0x3400d806b0096 0x44200dc021000e 0x1d4400d40218d82))) (q (q (w 0x61c1c24007800e 0xce1b98e828037 0xebc1c4816f13a9 0x11617082d0807f) (w 0x291a025c74f000d 0x2212028c259030a 0x1e6005806b83a6 0xafc0c6407b8096)) (q (w 0x6ac06d88ef0107 0x2c28681cf02fa 0x2140238946810b 0x3400587f31246) (w 0x11e03d804b03aa 0x6341c28131055d 0xb4415f82f115f2 0x28cc18283fd11de))))) (q (q (q (q (w 0x2c0fb8029096a 0x248c6178bc2810b 0x2c042894704a2 0x11c0fb8029041e) (w 0x1d2c006807b0096 0xa7c0034047800e 0x1d2c0034047808e 0x142023c047000f)) (q (w 0x5ac064405186da 0x1ee21785430f12 0x12c023845d03ed 0x12c3b880468113) (w 0x11c0278294811b 0x2214044890f1036 0x276025800b011a 0x25442aa804d0529))) (q (q (w 0x124c35e84770ab6 0x2214487881b008e 0x34025800b011a 0x1f0204ec09d0112) (w 0x190424285951812 0x10542db80df166a 0x15c1e6817d1706 0x14440d1809d1246)) (q (w 0x814044890f1036 0x2c04688850c06 0x9d204ec00d0096 0x199c4a886970abe) (w 0x243c40d8001009a 0x1362aa800d0016 0x97c0a0811304cd 0x50c0088d3d025a)))) (q (q (q (w 0x13446b8367092a 0x15fc0e187b513aa 0x2214249841904a2 0x2240a3808d0016) (w 0x12c04e80af139e 0x56c4a84011808e 0xb8434a84f90cce 0x28245e18635078e)) (q (w 0x4449185a514ce 0x221410280890b22 0x273c006800b011a 0x11c025809d015e) (w 0x25440ae81b88023 0x206c08d81b3011e 0xb8c02b8205121e 0x343018bc305ca))) (q (q (w 0xe40098923052a 0x2744e780af0022 0x2c044808d110a 0x1e003804b008e) (w 0x3604d817f0709 0x4607b80f11061 0xb6201ccd23052d 0x2c45f4007800e)) (q (w 0xe603f8038808f 0x1a026c0610619 0x6c16340078096 0x724186809b02fe) (w 0x118c058401b8376 0x1862d480068097 0x3c01e874b04f1 0x21aa044c007012a)))))) (q (q (q (q (q (w 0xf413c408d83a6 0x23e0038095001e 0x59407780970d29 0x21e0038087001e) (w 0x47a04bc12503b1 0x30204ec0071b6a 0x3c31d809b0b8a 0x8e4418816d019a)) (q (w 0xa40c6809d0686 0x1b404986d70e9e 0x22445f808f000e 0x64c0c888b28113) (w 0x4bc12d83448127 0x6fc0af80650e8e 0x14741bc80b70056 0x1fba032c0070bc6))) (q (q (w 0x1afc1a9840304ae 0x29ec36b81e900ca 0x1c06180950b7e 0x25e201809680cb) (w 0x1c36b84ab01e5 0x1c36b8034813b 0x2c60c9810e806b 0x1a059c6d7000d)) (q (w 0xf9400340c38c32 0x3361f080068193 0x1a067c6d9000d 0x185c00340d7845e) (w 0x3a60b2800681bf 0x1a079c59d000d 0x172c00340fb8b3e 0x4262e78006820b)))) (q (q (q (w 0x1a086c5c9000d 0xfb4003410f8b8e 0x46e2e180068227 0x1a08fc653000d) (w 0x1854003412d87d2 0x4c61128006825f 0x1a0a0c239000d 0x87c00341438462)) (q (w 0x5362e680068297 0x27420a7c647000d 0x29ec003406180c2 0x56e565800682a7) (w 0x1a0aec161000d 0x3d34003415f959a 0x596665800682c3 0x1a0b3cd51000d))) (q (q (w 0x35fc003416b93f2 0x5f66e6800682df 0x1a0bfcc19000d 0x379c00341879496) (w 0x63e1a680068313 0x1a0b1c163000d 0xd440034145828a 0x6662c48006832b)) (q (w 0x1a0ceceb1000d 0x350400341a39cb6 0x6a637b8006834b 0x1a007c00f000d) (w 0x183400341b59bee 0x6e63108006836f 0x1a04ac095000d 0x2fcc00341bd9d92))))) (q (q (q (q (w 0x5660ac8006837f 0x1a0e1c391000d 0x4ac00341c7873a 0x31e06380068257) (w 0x1a021c043000d 0x3ac00341cb8692 0x7360f5800681d7 0x1a0aac155000d)) (q (w 0x98c00341cf87a6 0x78e11a800683b7 0x1a013c027000d 0x15400341e58682) (w 0x7160e2800680ab 0x1a0f5c237000d 0x29400340a38146 0x1c60388006814b))) (q (q (w 0x1a0fac433000d 0x36400341f99e8e 0xf601e800681b3 0x1a09bc137000d) (w 0x8cc0034025804a 0x8161aa800683fb 0x21a003cd03000d 0xc9405981cb0e9e)) (q (w 0x269c03540878112 0x235c3a780890606 0x28540bb83888397 0x72c1c788ef033a) (w 0x53408981c70112 0x21c00780b3012a 0x7cc048419d8e96 0x20c44d089288123)))) (q (q (q (w 0x9fc0a9814b03de 0xe3c47787fb06f6 0xc943a780e10122 0x6740078095007a) (w 0x246044874b010e 0x101a072c3fd01c9 0x149c201809b04c2 0x160424c86850206)) (q (w 0x42c37c89b90196 0x12d400781a9038e 0x75421180950166 0x46c16f40cb836e) (w 0x7740f086bf036a 0x254059806503d2 0x1d3c05b80cb0846 0x12032c0910e96))) (q (q (w 0x181c62d4091833e 0x1961098064816f 0x7640b7819f0805 0x5540ef801d000a) (w 0x65c04a8125001e 0x76032808e800b 0x2740ac813f038d 0x2a4c477800f007a)) (q (w 0x2214192859b012a 0x21c3a580b3091e 0x761098089003a 0xee44798013016d) (w 0x1d44002403d876e 0x7600e808e80cb 0x21e15382cd1251 0x2260ae83f10591))))))))) (q (q (q (q (q (q (q (w 0x1040e481bb0019 0x2440b7400d82ee 0xbf46cb869503be 0x17040cb8751024a) (w 0x23e13881488083 0x1d440478409012d 0x1042e08197012a 0x3bc34a40418e9e)) (q (w 0x23e092800f01d2 0x11dc092819904f1 0x25e06681048123 0x22140478a930279) (w 0x1d3c0cb80ad0ea2 0xefa020c23d0082 0x5940b5831902ce 0x23e1b980cf02b6))) (q (q (w 0x20c2032c0cf00c9 0xbc0b5833b0282 0x244032402f93c6 0x74c020c0410e9e) (w 0x25409280be80cb 0x4ac0ef409d832e 0x2743598095024a 0x3bc074869a813b)) (q (w 0x3445640b78926 0x1dea006c2a7059a 0x3040e840bf803a 0x1d2c0bf800f01de) (w 0x36c04140cb80ca 0x269c0d588ef1406 0x235c44283030402 0xa455f80cb0e96)))) (q (q (q (w 0x272032c0650082 0x104041c00f0122 0x3a4044406580ca 0x7400780ef0113) (w 0x32e014818c813b 0x1af41a18c7b12a1 0xf1c00e894703fa 0x33c0078095029a)) (q (w 0xfc419a8106819b 0x53406681630372 0xa4067801d012a 0x30404d4095801e) (w 0x5d40b6863b02de 0x50474288310196 0x3e00780950262 0xbe1ba80cf005d))) (q (q (w 0x3e020874b001d 0x3d40f2406580ca 0x50419d40958632 0x10403280828183) (w 0x412020c0410016 0x272032c12d03d6 0xe4164409d83e6 0x7cc10082e1010e)) (q (w 0xd9411f880b04f6 0x51401f40cb8232 0x336014831b0e96 0x23bc23b8009016d) (w 0x2afc3a581f701ce 0x1d3c02080cd017e 0xc40b981148013 0x13408380030592))))) (q (q (q (q (w 0x3417b88ad00fe 0x2bba006c0fd0052 0x21ec0068201185e 0xa445a89191072) (w 0x15c0658150801b 0x248c44280e70c0e 0x95455f874b03ee 0xc6c12e80fd001a)) (q (w 0x28ca006c59b003a 0x123c4428a93013a 0x251c0fb88ef060a 0x240068abf0e96) (w 0x263a7801d0082 0x3600487510105 0x166c04882eb0009 0x3402080090106))) (q (q (w 0x140998040800b 0x1405c800f000b 0x452002c23d0082 0xadc0b980a7004a) (w 0x2618d82f5150a 0x70c269814306a5 0x4406380c90166 0x3a92006c0c70ea2)) (q (w 0xd4c0e780d9054e 0x23e436486c50956 0x134c35f80b309a6 0x7340df400f8166) (w 0xacc075401d81f6 0x235c44283030492 0x10243a88843117e 0x12012c005001a)))) (q (q (q (w 0x68c35f803181a6 0xc2020c0b309a6 0x4400740318302 0x102007c01d0192) (w 0x24a200ec0c900e2 0x3dc102801f02be 0x3f400e80f10022 0x22140078a9311de)) (q (w 0x340128751117e 0x12b4021400d8166 0x32403684d30166 0x25a006c00d0166) (w 0x3e0e280c3054e 0x4636186b302bd 0x20c2006c00d0af9 0xa24034806300ea))) (q (q (w 0x86c1748d2304de 0x30c10181c5001e 0xdec155400f800a 0x3e3a88039001e) (w 0x24a400d81450011 0x3f417b8751010e 0x2600684b5001e 0xbec03483110719)) (q (w 0x3ec0f88321056e 0x5dc38e844d0186 0xa241888384801f 0x264224874700c6) (w 0x268422680c3001e 0x50c224400f82ee 0x3e4d0800f0296 0x1ec3b6805d0429)))))) (q (q (q (q (q (w 0x6e2a584e30a86 0x4140a686b90c59 0x83400d84c3078e 0xdf45018c0503f6) (w 0x6e30f80f301ce 0x235c00d81371251 0x206c4878843117e 0x9c428484090ea2)) (q (w 0x235a007c00f0186 0x1d4442188bf1a16 0x21aa007c00f03e6 0x22ac3f68829009e) (w 0x221200dc005114e 0x243c42188d7009e 0x1400787511036 0x20c2007c009001a))) (q (q (w 0x7c0b985430032 0x348c4948a850c3e 0x66487881b01fa 0x2ae403e81e70475) (w 0x5bc0a2813708d6 0x1f0c60283c70032 0x1ab4183830903fe 0x221407382011466)) (q (w 0x1443a88843117e 0x34284800f01fa 0x6ac61640098012 0x1d4442188bf11de) (w 0xebc0cd8184801f 0x3bc097874f0d2a 0x3c006401981d2 0xefa004c0190012)))) (q (q (q (w 0x4bc0c3810500ca 0x3e04a81e301d2 0x23c0ad86cb0299 0x56a00cc0c301ae) (w 0x3a1200ec0c303fa 0x235c1b38c1702d6 0x3c00e8885009e 0x1d4440d890f1086)) (q (w 0x292007c005019e 0xe9c01f401d8326 0x960248181003f 0x26006800f0011) (w 0x4bc34a400d80e6 0x91c33380e901de 0x2402a800d0ea2 0x84012400d800a))) (q (q (w 0x1014004400f87d6 0x23bc3a7800e8043 0x91c5928667071e 0x22fc46b8021110a) (w 0x14004800d0ea2 0x43a006c0090266 0x1ae4190810d149a 0x1a1c17f80750d96)) (q (w 0x1240c080250336 0x1d440174021801e 0x2da004c009001a 0x2afc093400d8186) (w 0x53c08f85831166 0x21ac01480d10926 0x3416040258012 0x2a4456400d8052))))) (q (q (q (q (w 0x124c0a7811f0b06 0xe601480e101a2 0xe601c80e110f5 0xe40e980151049) (w 0x2da006c00d072a 0x53c43c4015825e 0x6bc4ea81db03ea 0x124c09785830162)) (q (w 0x940068bf10e96 0x22ca006c0090052 0x960ed81f5029e 0x6bc12280110125) (w 0x1d2c058802513aa 0x18407088b50036 0x24006801504e2 0x6e0c0803e8023))) (q (q (w 0xc04182874b023a 0x8041ca80290656 0x2400680150022 0x251c1008084801b) (w 0x74c44280e1002a 0x36004800d117e 0x124c3a582810b05 0x33c00c40118052)) (q (w 0x309407c81888033 0x2212012c0cf06ce 0x4601280190022 0x149c00181a50101) (w 0x275417f8583035a 0x199c0cc86930d32 0x124c09788050002 0x4400a80050052)))) (q (q (q (w 0x1fcc004800d0046 0x2f8403340038012 0x35dc0b48a03051a 0x14544878885048e) (w 0x10b2004c00511ae 0xa006c7b5074e 0x1bc1444003837a 0x44c162807708ce)) (q (w 0x3a40ca81c50592 0x4600282fd0006 0x80c0e280df0111 0x1aa40ab40158006) (w 0x5200cc0050b26 0xaac1bd80df0022 0xaac1b68e828023 0x7cc0948842802b))) (q (q (w 0x135c164875101d6 0x64c24d857100fe 0xa0c34b81b10d8e 0x7240dd81850336) (w 0x3a407783af0366 0x2ea400a81830006 0x563a780110006 0x4ec0c7854d1061)) (q (w 0x28c277807f0af6 0x11f424d85550ae2 0x6c436386c50326 0x6140cd82830d2e) (w 0xebc0d981c90376 0xc01b80e901de 0x14cc00880050306 0x2ea43a78015096a))))))) (q (q (q (q (q (q (w 0xf1c01a40118006 0x1d6c07f80531a9a 0x25d410681fb01b6 0x23bc1c789fd130a) (w 0xc5d485fb01ba 0x144a38843121e 0x22141008360802b 0x1d4442188d7002a)) (q (w 0x444bd803b0e9e 0x5600280ad0006 0x240d580dd11dd 0x1d4442180e71702) (w 0x1d3c05683fd002a 0x7c0bd40098022 0x60c0c080490636 0x23bc5498884802b))) (q (q (w 0x1d4400a8bf1003f 0x1d3c0048011015a 0xfac34580208013 0x7a007c00f0092) (w 0xac2e8800f0ea2 0x243a780ad026a 0x74c68c400982c2 0x20e2007c0090016)) (q (w 0x20ba008c01304aa 0x11405d4013807a 0x15c13885fd0016 0xb640fb80030142) (w 0x1d2c00ac0050012 0x11413b401f801e 0x142fe82010492 0x2ac35182928043)))) (q (q (q (w 0x8042fe802111ae 0x11c16c80050016 0x24007801f0e96 0x7e04980b4801f) (w 0xb62010c0090119 0x240e940258012 0x26f405e80108057 0x1fea008c005006e)) (q (w 0xd6015800906f6 0x21ec1108c2d10dd 0xc01b80bd022e 0x60c0184039800a) (w 0x68429c83828063 0x1ca43548551056a 0x22c3c8809f049e 0x38c0fd87630eae))) (q (q (w 0x1c04573865d185a 0x1f94018886f060a 0xfe41a3897510e2 0x19340c1803910fa) (w 0xe5441280110dc2 0xd4002800310ea 0x3c01080250056 0xb400f40218012)) (q (w 0x6200fc029022e 0x16c2c186670aaa 0x22dc0148003115e 0x14bc2074019803e) (w 0x87423e8019116a 0xa400f88b707f2 0x2400780110bfa 0x144148003115e))))) (q (q (q (q (w 0x6c77240198042 0xe5454989a70602 0x84014871f05b2 0x6600c800f0012) (w 0x64005801500d5 0xbf400b40158012 0x9b40d8401784e2 0x660028ef70d52)) (q (w 0xb0c00c82d3116d 0x22bc00b886b0492 0x5e00288a70006 0x35200dc1d5061d) (w 0x7e1438e1f01e6 0x1a84079819101a9 0x123404d801f0032 0x6bc07483d90932))) (q (q (w 0x199c0d88127022e 0x7e00282490002 0x8629081710381 0x129c10680ed15cd) (w 0x6844fe824b093e 0x155408b887d0032 0x21c43f283950362 0xd3c0624025800a)) (q (w 0xfe42808ce10bba 0xa600283950dc2 0xa443e81170041 0x51c01286670336) (w 0x882010c8710fca 0x275401f81af0d82 0x21ba012c18105a2 0x193401b88750042)))) (q (q (q (w 0x2d8c0ea8025000a 0x5c223801b0006 0x111c00d839501ca 0x2400a800f002e) (w 0x6e0058950802f 0x62c290821709d1 0x199c00c801b022e 0x8600282490002)) (q (w 0x7b4010800b11ad 0xc01b80a1088e 0x540078017000a 0x2600a81330012) (w 0x5944fd80f91911 0x24067800306e6 0xc3a005c00310ea 0x78c07783ab001a))) (q (q (w 0x2f02006c00901d2 0x7e40be88ef047e 0x3e0048161110a 0x5600181611245) (w 0x1d3c0b0800d04f9 0x36002874b001e 0x2bc28c84a90549 0x58440d890f009e)) (q (w 0x143a581f70012 0x1d3c0fb8d650036 0x1d2c00a800f001a 0x58446b400d800a) (w 0x360068804801f 0x340048161005d 0x164004400d8e96 0x42436180b4802f)))))) (q (q (q (q (w 0xc01b80bd07e2 0x860028009019e 0x1b841fc812303ad 0xb22012c0050bf6) (w 0x8607480ef0042 0x1b0c34586870219 0xb4408b80b50362 0x2752014c009019e)) (q (w 0x12c416884f30272 0x45c0c580290312 0x5c412802510fa 0xdc3a880110016) (w 0x1400680090006 0x20ec0c581108017 0xb6c0044017905a 0xacc169891a804b))) (q (q (w 0x20cc01288df0616 0xc00086670492 0x2cfc0904025800a 0xb8400480cf062a) (w 0x2bc02780208053 0xa43fa88e7017a 0xdc1b08d6b03e6 0x1412480090006)) (q (w 0x440008667002e 0x460028003001a 0x7c0d8817905cd 0x64008830b06ae) (w 0x199c0098751004a 0xc00580010492 0x201400286e1001a 0x47c263801c8017)))) (q (q (q (w 0x4340a68ba702de 0x2544003826f0316 0x8fc0d38d170336 0x35c06f817d05fa) (w 0x58442188850066 0x240678003002a 0x1e002800b001a 0x3bc164804b0d2d)) (q (w 0x2400181e302fe 0x1dac02f80088023 0x25440c5800900da 0x2bc00280151aca) (w 0x58440d8011009e 0x2401380010cce 0x1c0b08843000a 0x1e4000c00b001a))) (q (q (w 0x78c01040078016 0x206c05e80af009e 0x9c6b281610036 0x240018037002a) (w 0x2c00081f7000a 0x2c0078007001a 0x408080088003 0x20c474280c08003)) (w 0x5840b580cf01f2 0x1d44004800106ce 0x2401180008007 0x6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h64 h94 h95 h96 h110 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2445022 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3917,(R u1 Z5 1),(R u1 Z5 1)⟩,Z875,Z1799,(R u60 Z2661 60)⟩,⟨⟨(R Z296 u69 69),Z3993,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1002,Z2024,Z2858⟩,⟨⟨Z480,Z4088,Z480,Z480⟩,Z1235,(R u60 Z2231 60),(R u57 Z3112 57)⟩,⟨(R Z647 u69 69),(R Z1470 u157 157),Z2470,Z3425⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,Z895,Z1858,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z339 7),Z4012,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1053,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z500,Z4109,Z500,Z500⟩,(R u121 Z1279 121),Z2256,(R u64 Z3160 64)⟩,⟨(R u7 Z723 7),Z1571,(R u121 Z2525 121),Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z919,(R u101 Z1891 101),Z2772⟩,⟨⟨Z387,Z4033,Z387,Z387⟩,Z1112,(R (R Z2141 u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,Z1338,(R u101 Z2320 101),(R (R Z3259 u95 95) u128 128)⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),Z2580,Z3690⟩⟩,⟨⟨⟨Z181,(R Z3974 u14 14),Z181,Z181⟩,Z956,(R u101 Z1934 101),Z2798⟩,⟨⟨Z450,Z4054,Z450,Z450⟩,Z1182,(R Z2195 u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z596,Z4157,Z596,Z596⟩,Z1391,Z2411,Z3325⟩,⟨(R u1 Z823 1),Z1750,Z2632,(R Z3897 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,Z879,Z1818,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z315 7),Z3999,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1019,(R u120 Z2049 120),(R u120 Z2891 120)⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,(R u57 Z1245 57),(R u60 Z2235 60),(R u57 Z3123 57)⟩,⟨Z689,(R (R Z1496 u94 94) u95 95),(R (R Z2485 u110 110) u128 128),Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3942,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,Z1868,(R Z2722 u181 181)⟩,⟨⟨(R u7 Z343 7),Z4018,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1060,(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,Z1305,Z2264,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u71 Z740 71),(R u96 (R (R Z1653 u94 94) u95 95) 96),Z2541,Z3641⟩⟩,⟨⟨⟨Z141,(R Z3961 u14 14),Z141,Z141⟩,Z926,(R u101 Z1898 101),(R u120 Z2781 120)⟩,⟨⟨(R Z410 u137 137),Z4039,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1128 u94 94),Z2158,(R u121 Z2942 121)⟩,⟨⟨Z547,Z4139,Z547,Z547⟩,Z1352,Z2335,(R Z3263 u95 95)⟩,⟨Z797,Z1723,Z2589,Z3757⟩⟩,⟨⟨⟨Z186,Z3980,Z186,Z186⟩,Z966,(R u101 Z1941 101),Z2817⟩,⟨⟨Z460,Z4058,Z460,Z460⟩,Z1209,Z2217,(R u57 Z3013 57)⟩,⟨(R (R Z621 u5 5) u14 14),Z1422,Z2418,Z3352⟩,⟨(R u65 Z849 65),Z1754,Z2642,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,(R Z1842 u164 164),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z320 71),Z4004,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u120 Z2053 120),(R u120 Z2901 120)⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,(R u57 Z1253 57),(R u60 Z2239 60),(R u121 Z3137 121)⟩,⟨(R (R Z703 u94 94) u110 110),Z1507,(R u57 Z2490 57),Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,Z906,(R u37 Z1875 37),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z364 71),Z4023,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1073 u69 69),(R u121 Z2106 121),(R u121 Z2930 121)⟩,⟨⟨Z525,Z4120,Z525,Z525⟩,(R (R Z1313 u58 58) u154 154),(R Z2274 u124 124),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨(R Z754 u95 95),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2560,Z3651⟩⟩,⟨⟨⟨Z158,(R Z3966 u14 14),Z158,Z158⟩,Z940,Z1905,(R u120 Z2790 120)⟩,⟨⟨(R u65 Z422 65),Z4043,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1148 7),Z2167,(R u121 Z2977 121)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4145,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R (R Z1362 u28 28) u155 155),(R Z2351 u14 14),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u96 Z801 96),Z1729,Z2593,Z3821⟩⟩,⟨⟨⟨Z190,Z3985,Z190,Z190⟩,Z970,(R u37 (R u7 Z1973 7) 37),(R u120 Z2834 120)⟩,⟨⟨Z469,Z4064,Z469,Z469⟩,(R u120 (R u96 Z1217 96) 120),Z2221,(R u121 Z3037 121)⟩,⟨Z629,Z1428,Z2430,Z3384⟩,⟨Z859,Z1760,Z2646,Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z889,Z1849,Z2689⟩,⟨⟨(R u71 Z330 71),Z4008,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1046 u5 5),(R u120 Z2057 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,(R u121 Z1271 121),Z2250,(R u121 Z3144 121)⟩,⟨(R u7 Z713 7),(R (R Z1524 u14 14) u32 32),(R u57 Z2503 57),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3951,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z910,(R u37 Z1883 37),Z2760⟩,⟨⟨(R u71 Z368 71),Z4027,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1091,Z2126,(R u121 Z2934 121)⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,Z1330,(R u37 Z2291 37),Z3231⟩,⟨(R (R Z782 u14 14) u32 32),(R u37 (R u1 Z1672 1) 37),(R (R Z2566 u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨Z162,(R Z3970 u14 14),Z162,Z162⟩,Z948,(R u37 Z1910 37),(R u120 Z2794 120)⟩,⟨⟨Z436,Z4049,Z436,Z436⟩,(R u71 Z1167 71),Z2185,(R u121 Z2981 121)⟩,⟨⟨Z588,Z4151,Z588,Z588⟩,(R (R Z1366 u28 28) u155 155),Z2389,Z3321⟩,⟨Z806,Z1735,(R Z2616 u179 179),Z3866⟩⟩,⟨⟨⟨Z288,Z3989,Z288,Z288⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u120 Z2841 120)⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,(R u120 (R u96 Z1223 96) 120),(R u60 Z2226 60),(R u121 Z3041 121)⟩,⟨Z637,(R u96 Z1437 96),Z2439,Z3390⟩,⟨Z868,Z1773,Z2651,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z876,Z1813,(R u60 Z2662 60)⟩,⟨⟨(R Z298 u69 69),Z3994,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1005,Z2029,(R u120 Z2886 120)⟩,⟨⟨Z481,Z4089,Z481,Z481⟩,(R u57 Z1239 57),Z2232,(R u57 Z3116 57)⟩,⟨(R Z651 u69 69),(R Z1472 u157 157),(R (R Z2482 u110 110) u128 128),Z3427⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3939 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,Z1861,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z340 7),Z4015,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨Z503,Z4112,Z503,Z503⟩,(R u121 Z1280 121),Z2258,Z3166⟩,⟨(R u7 Z725 7),Z1572,(R u121 Z2529 121),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3958,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z921,(R u101 Z1892 101),Z2773⟩,⟨⟨(R u1 Z389 1),Z4034,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1123 u94 94),(R (R Z2143 u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨Z544,Z4134,Z544,Z544⟩,(R Z1339 u94 94),(R u101 Z2322 101),(R (R Z3260 u95 95) u128 128)⟩,⟨(R u96 Z794 96),(R u101 (R u65 Z1703 65) 101),Z2583,Z3746⟩⟩,⟨⟨⟨Z183,(R Z3975 u14 14),Z183,Z183⟩,Z958,(R u101 Z1935 101),Z2799⟩,⟨⟨Z454,Z4055,Z454,Z454⟩,Z1183,(R Z2196 u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z597,Z4160,Z597,Z597⟩,(R Z1392 u95 95),Z2412,Z3327⟩,⟨(R Z833 u145 145),Z1751,Z2637,(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,Z1822,Z2676⟩,⟨⟨(R u7 Z316 7),Z4000,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1020,Z2050,(R u120 Z2892 120)⟩,⟨⟨Z485,Z4093,Z485,Z485⟩,(R u57 Z1248 57),Z2236,(R u57 Z3124 57)⟩,⟨(R Z700 u110 110),(R (R Z1497 u94 94) u95 95),(R Z2486 u128 128),Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R u65 Z66 65),(R u65 Z66 65)⟩,Z903,Z1869,(R u101 Z2734 101)⟩,⟨⟨(R u7 Z344 7),Z4020,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1064,(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2267,(R (R Z3205 u110 110) u128 128)⟩,⟨(R u71 Z742 71),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2547,Z3644⟩⟩,⟨⟨⟨Z155,(R Z3962 u14 14),Z155,Z155⟩,Z932,(R u101 Z1899 101),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z415 65),Z4040,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),(R Z2164 u110 110),(R u121 Z2943 121)⟩,⟨⟨Z548,Z4140,Z548,Z548⟩,Z1353,Z2340,(R u64 (R u60 Z3265 60) 64)⟩,⟨(R u96 Z798 96),Z1724,Z2590,Z3810⟩⟩,⟨⟨⟨Z187,Z3981,Z187,Z187⟩,Z967,(R Z1957 u110 110),(R Z2829 u56 56)⟩,⟨⟨(R Z461 u14 14),Z4059,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u96 Z1210 96),Z2218,(R u57 Z3014 57)⟩,⟨(R (R Z623 u5 5) u14 14),Z1423,Z2420,Z3353⟩,⟨(R u65 Z851 65),Z1755,Z2643,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,(R Z1843 u164 164),Z2683⟩,⟨⟨(R u71 Z321 71),Z4005,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u120 Z2054 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z489,Z4101,Z489,Z489⟩,(R u121 Z1265 121),(R u60 Z2240 60),(R u121 Z3138 121)⟩,⟨(R (R Z704 u94 94) u110 110),Z1509,(R u57 Z2493 57),Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,(R u37 Z1876 37),Z2748⟩,⟨⟨(R u71 Z365 71),Z4024,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1076,(R u121 Z2109 121),(R u121 Z2931 121)⟩,⟨⟨Z526,Z4121,Z526,Z526⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2275 u124 124),(R (R Z3209 u94 94) u110 110)⟩,⟨Z758,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z2562 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨Z159,(R Z3967 u14 14),Z159,Z159⟩,Z943,(R u37 Z1906 37),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z424 65),Z4044,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1149 7),(R Z2168 u110 110),(R u121 Z2978 121)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4146,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1363 u28 28) u155 155),(R Z2353 u14 14),Z3317⟩,⟨Z802,Z1730,Z2594,Z3823⟩⟩,⟨⟨⟨Z191,Z3986,Z191,Z191⟩,Z973,(R u37 (R u7 Z1974 7) 37),(R u120 Z2836 120)⟩,⟨⟨Z470,Z4079,Z470,Z470⟩,(R u96 Z1219 96),Z2222,(R u121 Z3038 121)⟩,⟨Z631,(R u96 Z1431 96),Z2432,Z3385⟩,⟨Z864,Z1761,Z2647,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3935,(R u1 Z37 1),(R u1 Z37 1)⟩,Z891,Z1852,(R u120 Z2692 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4009,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1049 u5 5),Z2059,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z496,Z4106,Z496,Z496⟩,(R u121 Z1274 121),Z2251,(R u121 Z3149 121)⟩,⟨(R u7 Z714 7),Z1564,(R u121 Z2516 121),Z3598⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3952,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z911,(R u37 Z1885 37),Z2762⟩,⟨⟨(R u71 Z369 71),Z4028,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1094,Z2135,(R u121 Z2935 121)⟩,⟨⟨Z535,Z4130,Z535,Z535⟩,(R Z1335 u94 94),(R u101 Z2313 101),(R Z3237 u191 191)⟩,⟨(R u96 Z787 96),(R u37 (R u1 Z1677 1) 37),(R (R Z2567 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨Z163,(R Z3971 u14 14),Z163,Z163⟩,Z950,(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨⟨Z440,Z4051,Z440,Z440⟩,(R u71 Z1171 71),(R Z2191 u171 171),(R u121 Z2982 121)⟩,⟨⟨Z593,Z4152,Z593,Z593⟩,(R Z1388 u95 95),Z2394,Z3322⟩,⟨Z811,Z1736,(R Z2618 u179 179),Z3868⟩⟩,⟨⟨⟨Z290,Z3990,Z290,Z290⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),Z2843⟩,⟨⟨Z477,Z4085,Z477,Z477⟩,(R u96 Z1225 96),Z2227,(R u57 Z3106 57)⟩,⟨Z641,(R Z1444 u124 124),(R Z2457 u176 176),Z3412⟩,⟨Z869,Z1787,(R u60 Z2655 60),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,Z877,Z1814,Z2663⟩,⟨⟨(R u7 Z304 7),Z3997,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1011,(R Z2035 u56 56),(R u120 Z2888 120)⟩,⟨⟨Z482,Z4090,Z482,Z482⟩,(R u57 Z1242 57),(R u60 Z2233 60),(R u57 Z3117 57)⟩,⟨Z679,(R (R Z1494 u94 94) u95 95),(R Z2483 u110 110),Z3441⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3940,(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,Z1865,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z341 7),Z4016,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1056,(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨Z509,Z4113,Z509,Z509⟩,Z1288,Z2260,(R u64 Z3174 64)⟩,⟨(R u71 Z733 71),(R Z1577 u32 32),(R u121 Z2532 121),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3959,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z922,(R u101 Z1895 101),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z392 1),Z4037,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1124 u94 94),Z2145,(R u121 Z2940 121)⟩,⟨⟨Z545,Z4135,Z545,Z545⟩,(R Z1340 u94 94),(R Z2325 u110 110),(R (R Z3261 u95 95) u128 128)⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),Z2586,Z3753⟩⟩,⟨⟨⟨Z184,(R Z3978 u14 14),Z184,Z184⟩,Z961,(R u101 Z1937 101),Z2804⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,Z1194,Z2198,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z598,Z4161,Z598,Z598⟩,(R Z1393 u95 95),Z2414,Z3328⟩,⟨(R u65 Z840 65),Z1752,Z2638,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,(R Z1839 u164 164),Z2677⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4001,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1021,(R u120 Z2051 120),(R u120 Z2895 120)⟩,⟨⟨Z486,Z4094,Z486,Z486⟩,(R u57 Z1250 57),(R u60 Z2237 60),(R u121 Z3132 121)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z1498 u94 94),(R (R Z2487 u110 110) u128 128),Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,Z904,Z1870,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z361 71),Z4021,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2272 u124 124),(R (R Z3206 u94 94) u128 128)⟩,⟨(R u71 Z746 71),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z2548,Z3645⟩⟩,⟨⟨⟨Z156,(R Z3963 u14 14),Z156,Z156⟩,Z935,(R u101 Z1901 101),Z2784⟩,⟨⟨(R u65 Z418 65),Z4041,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1137 7),(R Z2165 u110 110),(R u121 Z2944 121)⟩,⟨⟨Z557,Z4141,Z557,Z557⟩,Z1355,Z2341,(R u64 Z3267 64)⟩,⟨Z799,Z1726,Z2591,Z3818⟩⟩,⟨⟨⟨Z188,Z3982,Z188,Z188⟩,Z968,(R u37 (R u7 Z1962 7) 37),(R Z2830 u56 56)⟩,⟨⟨(R Z462 u14 14),Z4060,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u96 Z1213 96),Z2219,(R u57 Z3015 57)⟩,⟨Z626,(R u96 Z1425 96),Z2424,Z3359⟩,⟨(R u65 Z853 65),Z1758,Z2644,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3928,(R u65 Z33 65),(R u65 Z33 65)⟩,Z885,(R Z1844 u164 164),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1028,Z2055,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z490,Z4102,Z490,Z490⟩,(R u121 Z1268 121),(R u60 Z2242 60),(R u121 Z3142 121)⟩,⟨Z705,Z1518,(R u57 Z2497 57),Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,(R u37 Z1879 37),Z2753⟩,⟨⟨(R u71 Z366 71),Z4025,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1083,Z2117,(R u121 Z2932 121)⟩,⟨⟨Z529,Z4122,Z529,Z529⟩,Z1317,Z2276,(R (R (R Z3210 u94 94) u110 110) u128 128)⟩,⟨Z765,Z1659,(R (R Z2563 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨Z160,(R Z3968 u14 14),Z160,Z160⟩,Z944,(R u37 Z1907 37),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z430 65),Z4045,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1161 71),(R Z2169 u110 110),(R u121 Z2979 121)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4147,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R (R Z1364 u28 28) u155 155),Z2382,Z3318⟩,⟨(R u96 Z803 96),Z1732,Z2606,Z3824⟩⟩,⟨⟨⟨Z285,Z3987,Z285,Z285⟩,Z982,(R u101 (R u71 Z1988 71) 101),(R u120 Z2837 120)⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,(R u120 Z1221 120),Z2223,(R u121 Z3039 121)⟩,⟨Z632,(R u96 Z1432 96),Z2434,Z3386⟩,⟨Z865,Z1763,(R u60 Z2649 60),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3936,(R u1 Z38 1),(R u1 Z38 1)⟩,Z892,Z1853,(R Z2697 u124 124)⟩,⟨⟨Z334,Z4010,Z334,Z334⟩,Z1050,Z2064,(R u57 Z2919 57)⟩,⟨⟨Z497,Z4107,Z497,Z497⟩,(R u121 Z1276 121),Z2253,(R u121 Z3150 121)⟩,⟨(R u7 Z719 7),Z1565,(R u121 Z2519 121),Z3601⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3953,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z913,(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨(R u71 Z370 71),Z4029,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1099 u150 150),(R (R Z2138 u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨Z538,Z4131,Z538,Z538⟩,(R Z1336 u94 94),(R u101 Z2316 101),Z3251⟩,⟨Z788,(R u37 (R u1 Z1678 1) 37),Z2570,Z3670⟩⟩,⟨⟨⟨Z164,(R Z3972 u14 14),Z164,Z164⟩,Z952,(R u37 Z1913 37),Z2796⟩,⟨⟨Z443,Z4052,Z443,Z443⟩,(R u71 Z1174 71),(R Z2193 u171 171),Z2999⟩,⟨⟨Z594,Z4153,Z594,Z594⟩,(R Z1389 u95 95),Z2406,Z3323⟩,⟨(R u1 Z814 1),Z1737,(R Z2619 u179 179),Z3895⟩⟩,⟨⟨⟨Z291,Z3991,Z291,Z291⟩,(R (R Z996 u28 28) u148 148),Z2011,Z2847⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,(R u120 (R u96 Z1226 96) 120),Z2228,(R u57 Z3110 57)⟩,⟨Z644,Z1447,Z2466,Z3417⟩,⟨Z871,Z1788,(R u60 Z2656 60),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,Z1817,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z306 7),Z3998,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1018,Z2048,(R u120 Z2889 120)⟩,⟨⟨Z483,Z4091,Z483,Z483⟩,(R u57 Z1244 57),Z2234,(R u57 Z3118 57)⟩,⟨Z680,(R (R Z1495 u94 94) u95 95),(R (R Z2484 u110 110) u128 128),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3941,(R u65 Z64 65),(R u65 Z64 65)⟩,Z901,Z1867,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z342 7),Z4017,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1058,(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1294,Z2262,Z3178⟩,⟨(R u71 Z736 71),(R u96 Z1649 96),Z2537,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3960 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z924,(R u101 Z1896 101),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z402 1),Z4038,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1126 u94 94),Z2152,(R u121 Z2941 121)⟩,⟨⟨Z546,Z4138,Z546,Z546⟩,Z1341,Z2330,(R (R Z3262 u95 95) u128 128)⟩,⟨(R u96 Z796 96),Z1712,Z2588,Z3756⟩⟩,⟨⟨⟨Z185,(R Z3979 u14 14),Z185,Z185⟩,Z964,(R u101 Z1938 101),Z2806⟩,⟨⟨Z456,Z4057,Z456,Z456⟩,(R (R Z1206 u32 32) u56 56),Z2201,(R u57 Z3012 57)⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,(R u96 Z1421 96),Z2415,Z3351⟩,⟨(R u65 Z843 65),Z1753,Z2641,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,(R Z1840 u164 164),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z319 71),Z4003,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1022,Z2052,(R u120 Z2898 120)⟩,⟨⟨Z487,Z4099,Z487,Z487⟩,(R u57 Z1251 57),Z2238,(R u121 Z3136 121)⟩,⟨(R (R Z702 u94 94) u110 110),Z1505,Z2488,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3946,(R u65 Z68 65),(R u65 Z68 65)⟩,Z905,(R u37 Z1873 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z362 71),Z4022,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1072 u69 69),(R u121 Z2102 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z523,Z4119,Z523,Z523⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2273 u124 124),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨(R u71 Z749 71),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2551,Z3647⟩⟩,⟨⟨⟨Z157,(R Z3964 u14 14),Z157,Z157⟩,Z938,(R u101 (R Z1904 u69 69) 101),Z2786⟩,⟨⟨(R u65 Z421 65),Z4042,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1139 7),(R Z2166 u110 110),(R u121 Z2945 121)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4142,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1358,Z2346,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u96 Z800 96),Z1728,Z2592,Z3820⟩⟩,⟨⟨⟨Z189,Z3983,Z189,Z189⟩,Z969,(R u37 (R u7 Z1971 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z467,Z4063,Z467,Z467⟩,(R u120 Z1215 120),Z2220,(R u121 Z3036 121)⟩,⟨Z628,(R u96 Z1426 96),Z2427,Z3382⟩,⟨(R u65 Z856 65),Z1759,Z2645,Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3929,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z887,Z1845,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1032,(R u120 Z2056 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z492,Z4103,Z492,Z492⟩,(R u121 Z1270 121),(R u60 Z2243 60),(R u121 Z3143 121)⟩,⟨(R u7 Z710 7),(R (R Z1521 u14 14) u32 32),(R u57 Z2499 57),Z3546⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z909,(R u37 Z1880 37),Z2758⟩,⟨⟨(R u71 Z367 71),Z4026,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1087,Z2124,(R u121 Z2933 121)⟩,⟨⟨Z531,Z4128,Z531,Z531⟩,Z1328,(R u37 Z2278 37),Z3226⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨Z161,(R Z3969 u14 14),Z161,Z161⟩,Z947,(R u37 Z1908 37),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z431 65),Z4048,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1165 71),Z2170,(R u121 Z2980 121)⟩,⟨⟨Z573,Z4148,Z573,Z573⟩,(R (R Z1365 u28 28) u155 155),Z2383,Z3319⟩,⟨(R u96 Z804 96),Z1734,(R Z2615 u179 179),Z3854⟩⟩,⟨⟨⟨Z287,Z3988,Z287,Z287⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u120 Z2839 120)⟩,⟨⟨Z473,Z4081,Z473,Z473⟩,(R u96 Z1222 96),Z2225,(R u121 Z3040 121)⟩,⟨Z635,Z1434,Z2435,Z3388⟩,⟨Z866,Z1765,Z2650,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3937,(R u1 Z43 1),(R u1 Z43 1)⟩,Z894,Z1857,Z2700⟩,⟨⟨(R u7 Z335 7),Z4011,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1051,(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨Z499,Z4108,Z499,Z499⟩,(R u121 Z1277 121),Z2254,Z3158⟩,⟨(R u7 Z722 7),Z1566,(R u121 Z2523 121),Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3954,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z917,(R u101 Z1889 101),Z2771⟩,⟨⟨Z386,Z4032,Z386,Z386⟩,Z1105,(R (R Z2140 u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z540,Z4132,Z540,Z540⟩,(R Z1337 u94 94),(R u101 Z2317 101),(R Z3258 u128 128)⟩,⟨(R u96 Z790 96),(R u101 (R u65 Z1692 65) 101),Z2579,Z3689⟩⟩,⟨⟨⟨Z180,(R Z3973 u14 14),Z180,Z180⟩,Z954,(R u101 Z1932 101),Z2797⟩,⟨⟨Z444,Z4053,Z444,Z444⟩,(R Z1177 u95 95),(R Z2194 u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z595,Z4156,Z595,Z595⟩,(R Z1390 u95 95),Z2409,Z3324⟩,⟨(R u1 Z821 1),Z1749,Z2627,Z3896⟩⟩,⟨⟨⟨Z293,Z3992,Z293,Z293⟩,Z998,Z2022,Z2850⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,(R u120 (R u96 Z1228 96) 120),(R u60 Z2229 60),(R u57 Z3111 57)⟩,⟨(R Z646 u69 69),(R Z1469 u157 157),Z2468,Z3424⟩,⟨Z873,Z1791,Z2657,Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
