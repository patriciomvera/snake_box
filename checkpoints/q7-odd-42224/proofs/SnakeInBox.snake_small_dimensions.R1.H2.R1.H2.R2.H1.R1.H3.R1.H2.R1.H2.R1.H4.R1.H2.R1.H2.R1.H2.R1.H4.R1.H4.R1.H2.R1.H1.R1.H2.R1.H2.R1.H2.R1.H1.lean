import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109962706092076) (lf 155653) (lf 155653)) (lf 2751782947) (lf 14027432077) (lf 203417839222866)) (node (lf 5435957257) (lf 3154468903) (lf 14967087323) (lf 3227907)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 9445746397716005191888) (lf 3359031)) (node (lf 35736342732825) (lf 516127) (lf 68727060930667) (lf 3309933))) (node (node (node (lf 11074084997) (lf 1572928) (lf 11074084997) (lf 11074084997)) (lf 10920940888539839889416) (lf 123709085524113) (lf 8255266875)) (node (lf 10134659219) (lf 1450033) (lf 68725718556749) (lf 3211529)) (node (lf 981871590655615122) (lf 104466155389082) (lf 13134568224772871192612) (lf 3547567)) (node (lf 123708011454623) (lf 9445602264933595545776) (lf 132507057873125) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 1835104) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318601250) (lf 12544182333624451366932) (lf 8255299679)) (node (lf 117108257235091) (lf 91880723694654925561987088) (lf 139103322218653) (lf 3522841)) (node (lf 8117288054694580748428) (lf 8389107757) (lf 1612349146718060582) (lf 3342667)) (node (lf 10699552938607316860963) (lf 125908377247941) (lf 8855504637150434525356) (lf 102264782405656))) (node (node (lf 42334217805837) (lf 97318390292621) (lf 123709622493337) (lf 70926084087873)) (node (lf 1253401) (lf 132504104607889) (lf 1843297) (lf 3457321)) (node (lf 12819112095) (lf 1135012671898615964) (lf 15638241449) (lf 3440993)) (node (lf 6778363941) (lf 1044953874296242312) (lf 62129856716849) (lf 123155772080156)))) (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (lf 3154436131) (lf 15906611405) (lf 1908953)) (node (lf 9731940489) (lf 7449600047) (lf 1810525) (lf 3293443)) (node (lf 7969822190145161560200) (lf 105565532782744) (lf 827491) (lf 3522871)) (node (lf 53330676293661) (lf 105015844126878) (lf 68727060930661) (lf 3408241))) (node (node (node (lf 13221666949) (lf 138551351017536) (lf 13221666949) (lf 13221666949)) (lf 101716168319113) (lf 1080978823225868432) (lf 14020102025499227553852)) (node (lf 1677893651) (lf 62125695688745) (lf 105180088500219139439820828) (lf 3244303)) (node (lf 85835946946058649289785356) (lf 35738222026781) (lf 129757943210180) (lf 3227975)) (node (lf 106113677893777) (lf 9445602263833815416992) (lf 130307900350637) (lf 3506557))) (node (node (node (lf 92919001325701) (lf 125359358771296) (lf 92919001325701) (lf 92919001325701)) (lf 129205167038635) (lf 120960776315076) (lf 1720445433782452286)) (node (lf 117108257235077) (lf 132503030849709) (lf 139103053652125) (lf 3326235)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 7047258153) (lf 3391829)) (node (lf 93469629776035) (lf 954875284611965060) (lf 925807) (lf 1245208))) (node (node (lf 918828891648401540) (lf 130304812884133) (lf 15101272265) (lf 141304224686305)) (node (lf 10330320810210796666888) (lf 4093943829) (lf 53332690018385) (lf 3309867)) (node (lf 14966579355) (lf 4362592315) (lf 132506789159081) (lf 3539297)) (node (lf 125905424130211) (lf 181426532859980) (lf 111225898279995991730552880) (lf 94569274638376)))) (node (node (node (node (lf 872488965) (lf 109963645616186) (lf 872488965) (lf 872488965)) (lf 11275657378) (lf 62127843418185) (lf 140753059381432)) (node (lf 11879456905) (lf 16040468655) (lf 51133398294557) (lf 3416479)) (node (lf 50031738724379) (lf 11585104751533025091610) (lf 811043) (lf 3522875)) (node (lf 53330676293649) (lf 11806208975238779502624) (lf 68727060930605) (lf 3539313))) (node (node (node (lf 13745036271621) (lf 125357748158536) (lf 13745036271621) (lf 13745036271621)) (lf 8560118005452542083208) (lf 1522266157712302098) (lf 141304224522429)) (node (lf 1946361877) (lf 62125695672361) (lf 139103053766869) (lf 3358995)) (node (lf 88521223397517) (lf 33539064438813) (lf 1062977070777794724) (lf 3424585)) (node (lf 123708011454609) (lf 46734143692805) (lf 132507057823917) (lf 3408255))) (node (node (node (lf 110512261177481) (lf 138553766936676) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064422562) (lf 120960574849172) (lf 8658067553)) (node (lf 954848892909928580) (lf 106114751766697) (lf 9298154428528259072156) (lf 3522847)) (node (lf 6375612447) (lf 106115557073053) (lf 62129454227529) (lf 3539285)) (node (lf 3020202019) (lf 1646665) (lf 7449960495) (lf 138548666662936))) (node (node (lf 148437157003280) (lf 8707709976289488486540) (lf 1008925627771322520) (lf 17248952513)) (node (lf 10330573015638421438472) (lf 20669825044) (lf 53332555735073) (lf 3211569)) (node (lf 8191210140627843104918) (lf 4362592303) (lf 7449976939) (lf 3457381)) (node (lf 125905424130181) (lf 15705260236) (lf 9445818464107210014928) (lf 116559507521576)))) (node (node (node (node (lf 2483200005) (lf 131953878499386) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 62127843385361) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 12819226791) (lf 53332555767837) (lf 3514795)) (node (lf 102815008792731) (lf 104466222637226) (lf 13134568226422340206660) (lf 3440961)) (node (lf 88521357631641) (lf 11806492703664705503264) (lf 59930162339885) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 123159530176596) (lf 40133852209157) (lf 40133852209157)) (lf 32438613270563) (lf 46734814781461) (lf 140754468700348)) (node (lf 5704458261) (lf 35737416572945) (lf 139103322218709) (lf 3375385)) (node (lf 121506572230797) (lf 8389140541) (lf 7449665575) (lf 3195211)) (node (lf 1335331) (lf 11953940561512800755716) (lf 139104127590605) (lf 3539327))) (node (node (lf 900812294115631236) (lf 90671650296583557193433100) (lf 48933972287513) (lf 8657838145)) (node (lf 2080579607) (lf 132504104607917) (lf 6510338079) (lf 3178789)) (node (lf 6375596055) (lf 864795044787617948) (lf 16175145189) (lf 3277151)) (node (lf 2751766533) (lf 119311039013061) (lf 16040935598) (lf 105563585773596))) (node (node (lf 11678236816) (lf 3288719403) (lf 6376087635) (lf 3162371)) (node (lf 101715631349897) (lf 20804255782) (lf 106390194929471083827036192) (lf 3424565)) (node (lf 35736342749209) (lf 516155) (lf 16040960235) (lf 3408231)) (node (lf 1026915284114751620) (lf 7315628109) (lf 9445818463007429755056) (lf 131952670539816))))) (node (node (node (node (node (lf 286725) (lf 116559775957036) (lf 286725) (lf 286725)) (lf 3154452519) (lf 14832738501) (lf 2105577)) (node (lf 3288604689) (lf 7449468971) (lf 14832853147) (lf 3252619)) (node (lf 7969822190145161576596) (lf 12953526441) (lf 9445746397716005191840) (lf 3408183)) (node (lf 53328528777241) (lf 106115691405487) (lf 62129722712109) (lf 3342701))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929608) (lf 132505178546321) (lf 8255135803)) (node (lf 10403094675) (lf 35737416622125) (lf 51132995575837) (lf 3227913)) (node (lf 1286173) (lf 1548349) (lf 13134568226422339960868) (lf 3178821)) (node (lf 88521223381137) (lf 9445602264933595545760) (lf 139104396091627) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 1867876) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 12544200348022960848916) (lf 1720445434587889758)) (node (lf 117108525670547) (lf 91882494582086001678942224) (lf 139103053717709) (lf 3195163)) (node (lf 8117414157133615939732) (lf 8389107741) (lf 1908841) (lf 3195219)) (node (lf 11208532131) (lf 125907840311429) (lf 1957999) (lf 105563317338136))) (node (node (lf 95118293082253) (lf 130303739125925) (lf 14564368585) (lf 17249050865)) (node (lf 18143619768341) (lf 7084346957107568115856) (lf 53332690051161) (lf 3522857)) (node (lf 14966595743) (lf 1564735) (lf 128108474212521) (lf 3473761)) (node (lf 6778298373) (lf 1044953874766045320) (lf 111225898279995991999184976) (lf 125354795368476)))) (node (node (node (node (lf 1335443) (lf 131952938975276) (lf 1335443) (lf 1335443)) (lf 319523) (lf 14832738445) (lf 1777849)) (node (lf 10805715085) (lf 11879702699) (lf 53332555817045) (lf 3318163)) (node (lf 1269787) (lf 1531963) (lf 7181475939) (lf 3359035)) (node (lf 35736342700049) (lf 1581121) (lf 62129722662989) (lf 3441009))) (node (node (node (lf 13221798021) (lf 116561655005256) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 1080987069898653840) (lf 14020102025499227422780)) (node (lf 46730922074131) (lf 62126769446959) (lf 123709890978005) (lf 3260687)) (node (lf 85837127663781805736280084) (lf 4094124077) (lf 129757943210148) (lf 3260743)) (node (lf 123708011454621) (lf 1613893) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 110511187370117) (lf 131956428636256) (lf 110511187370117) (lf 110511187370117)) (lf 102816082649251) (lf 990910679573102740) (lf 1720442135247568958)) (node (lf 117108525670533) (lf 106114751783081) (lf 9298167940976811344076) (lf 3391773)) (node (lf 2214846491) (lf 103916399599773) (lf 7584161865) (lf 3424597)) (node (lf 1351717) (lf 1026932878649892996) (lf 7584210991) (lf 123155503644696))) (node (node (lf 253969) (lf 130303739076749) (lf 123709622395033) (lf 141304224686273)) (node (lf 10330573015638421454868) (lf 169328817504276) (lf 53332690018337) (lf 3440941)) (node (lf 12819095703) (lf 4362592303) (lf 15638012073) (lf 3375461)) (node (lf 125905692565667) (lf 1794253) (lf 111225898279994892218925104) (lf 102265856147496)))) (node (node (node (node (lf 1409359877) (lf 116560715481146) (lf 1409359877) (lf 1409359877)) (lf 11678318759) (lf 62128917192781) (lf 1024123)) (node (lf 14026940553) (lf 11745452199) (lf 68725718605853) (lf 3449251)) (node (lf 10404224882845128286226) (lf 105016045559963) (lf 1876069) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 11806492703664705601584) (lf 62129722466349) (lf 3359091))) (node (node (node (lf 22541129293829) (lf 131954818023496) (lf 22541129293829) (lf 22541129293829)) (lf 8560118009301034123400) (lf 1744981) (lf 139104127525053)) (node (lf 46731190542357) (lf 35737416605713) (lf 121510733455517) (lf 3490067)) (node (lf 121506840682651) (lf 68723570860077) (lf 7449944103) (lf 3457353)) (node (lf 7084274890716363292816) (lf 55531042086981) (lf 139104396091597) (lf 3441023))) (node (node (node (lf 110512261243017) (lf 138554572243056) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 1777753) (lf 8658067521)) (node (lf 954848893111279748) (lf 97318390276241) (lf 9298167940976408625308) (lf 3178785)) (node (lf 2080595991) (lf 139101174472877) (lf 62129454227497) (lf 3359067)) (node (lf 6778298403) (lf 40136939708425) (lf 909359) (lf 92369446043676))) (node (node (lf 1302673) (lf 8707709974640019669132) (lf 1794139) (lf 17248821441)) (node (lf 119307817394327) (lf 169328817504276) (lf 53332287299617) (lf 3309873)) (node (lf 1318945) (lf 4362592287) (lf 7315742763) (lf 3506533)) (node (lf 125905692565637) (lf 7315529805) (lf 9445818464107210014896) (lf 1376296)))) (node (node (node (node (lf 4630814725) (lf 138550948364346) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 62128917192721) (lf 1007723)) (node (lf 1543675923) (lf 16040452263) (lf 68725987057741) (lf 3547567)) (node (lf 102814874558611) (lf 104466222637210) (lf 13134568226422340206628) (lf 3473729)) (node (lf 106113677910173) (lf 11806492703664571285536) (lf 68726792233005) (lf 3187075))) (node (node (node (lf 40134925950981) (lf 125358553464916) (lf 40134925950981) (lf 40134925950981)) (lf 58827831877675) (lf 48933972254741) (lf 1153060608667254972)) (node (lf 5704491029) (lf 62126769446953) (lf 123709890928797) (lf 3408153)) (node (lf 103914654638229) (lf 68723839311917) (lf 1612349146718289990) (lf 3244363)) (node (lf 2617548835) (lf 117111747322053) (lf 139104127590573) (lf 85772107743256))) (node (node (lf 1155085) (lf 90673421238059478307651620) (lf 53332287234073) (lf 70926889525345)) (node (lf 1252017190694215698) (lf 132503030833297) (lf 1576312652513886238) (lf 3375401)) (node (lf 6375858207) (lf 1135012671898730668) (lf 132506789388489) (lf 3318163)) (node (lf 6778331173) (lf 119311039013001) (lf 1974385) (lf 109961632350236))) (node (node (lf 1187857) (lf 3288719399) (lf 6376087579) (lf 3187075)) (node (lf 119307817394313) (lf 20804255766) (lf 106390194929469984315408416) (lf 3473717)) (node (lf 53328528793625) (lf 4228341807) (lf 130857723322538) (lf 3457383)) (node (lf 1026915284316102788) (lf 14027432133) (lf 1007715) (lf 138549740404776))))) (node (node (node (node (node (lf 141839281831940) (lf 1409068) (lf 141839281831940) (lf 141839281831940)) (lf 3154452519) (lf 15906480325) (lf 2105561)) (node (lf 5436088337) (lf 4228243495) (lf 14967070875) (lf 3260675)) (node (lf 7969822186296669536392) (lf 12953526425) (lf 9445746397715736690848) (lf 3424567)) (node (lf 35736342732817) (lf 106115691405471) (lf 68726792478821) (lf 3285391))) (node (node (node (lf 10000375941) (lf 125357211287616) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331913224) (lf 132506252353681) (lf 2072701)) (node (lf 10403111059) (lf 62125695688749) (lf 68725718556701) (lf 3162383)) (node (lf 18143888236565) (lf 4362575931) (lf 130307766132933) (lf 3195205)) (node (lf 106113677893785) (lf 9445602264933595480224) (lf 132507057873069) (lf 3441021))) (node (node (node (lf 9740205143287027277828) (lf 1966192) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 102815948431523) (lf 12544200349672429617172) (lf 1720445434587889726)) (node (lf 86321931657349) (lf 97318524526761) (lf 121510330736797) (lf 3244315)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 7584161893) (lf 3277139)) (node (lf 11476967587) (lf 125908377182341) (lf 7584211051) (lf 109961363914776))) (node (node (lf 95118293049477) (lf 103915728511141) (lf 119311307448473) (lf 17249050849)) (node (lf 13745439023113) (lf 8855234388183685070992) (lf 53332690051153) (lf 3195179)) (node (lf 10671579287) (lf 4362592315) (lf 16175145161) (lf 3490145)) (node (lf 88255274378863047984037892) (lf 8560262142083443753096) (lf 111225898279995991999184944) (lf 131951865233436)))) (node (node (node (node (lf 10872832132) (lf 138550008840236) (lf 10872832132) (lf 10872832132)) (lf 385063) (lf 1712209) (lf 17248886969)) (node (lf 14026940557) (lf 11879702695) (lf 68725987057755) (lf 3326211)) (node (lf 32437673631771) (lf 34638576050203) (lf 6778806307) (lf 3391803)) (node (lf 53328528744465) (lf 35738356162593) (lf 62129722662957) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 1638472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123428) (lf 6107603027) (lf 14020088513050138345532)) (node (lf 1946329107) (lf 35737416605737) (lf 139103322218715) (lf 3293455)) (node (lf 85837127663781805736230924) (lf 4094124061) (lf 127558718357668) (lf 3342663)) (node (lf 106113677861009) (lf 46734412161093) (lf 139104396091621) (lf 3359103))) (node (node (node (lf 92919001391241) (lf 138553498501216) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022243) (lf 120960776315028) (lf 2105473)) (node (lf 954848893111279762) (lf 132503030849705) (lf 8265136760400524181660) (lf 3440925)) (node (lf 2214846487) (lf 139100906021037) (lf 7584161833) (lf 3473749)) (node (lf 2751766563) (lf 1026937276964839556) (lf 7584210991) (lf 125354526933016))) (node (node (lf 385041) (lf 6936768500368374268044) (lf 15101272217) (lf 141304224555201)) (node (lf 10330573011789929414664) (lf 20670021668) (lf 53332689952801) (lf 3457325)) (node (lf 14966579351) (lf 4362592287) (lf 1080992018976014504) (lf 3391845)) (node (lf 95119098552453) (lf 1925325) (lf 132506789224625) (lf 105564391079976)))) (node (node (node (node (lf 2483101701) (lf 1523770) (lf 2483101701) (lf 2483101701)) (lf 11678310562) (lf 62128917192777) (lf 8389615723)) (node (lf 11879587985) (lf 12819226795) (lf 53332555767885) (lf 3457285)) (node (lf 10404368998033204142098) (lf 105015911211163) (lf 59930162520101) (lf 3375425)) (node (lf 87046200935750735069642768) (lf 11806492703664705601568) (lf 68726792429645) (lf 3391859))) (node (node (node (lf 40133315338245) (lf 138551887888456) (lf 40133315338245) (lf 40133315338245)) (lf 8560118009301034107016) (lf 51132995625029) (lf 140754468831452)) (node (lf 1677893637) (lf 62126769446957) (lf 139103053766813) (lf 3211543)) (node (lf 86322065875085) (lf 4362575917) (lf 7449894951) (lf 3490121)) (node (lf 8264866511433774596240) (lf 46734412128261) (lf 139104396091565) (lf 3473791))) (node (node (lf 756688309946753156) (lf 26941055131685) (lf 53332287332425) (lf 8657969249)) (node (lf 1237015) (lf 132503030833321) (lf 1826911) (lf 3211553)) (node (lf 6375596059) (lf 139101174472861) (lf 57731139051561) (lf 3277149)) (node (lf 3020234789) (lf 99135754527523827993837576) (lf 16108085482) (lf 94568469331996))) (node (node (lf 1433745) (lf 8707709976289488437388) (lf 6376104027) (lf 141303419248833)) (node (lf 119307280507017) (lf 169328817504276) (lf 106390194929471084095537232) (lf 3375413)) (node (lf 18144022470681) (lf 4228341807) (lf 7449960491) (lf 3539301)) (node (lf 1026915284316102818) (lf 6241755205) (lf 9445818464107209818288) (lf 123156577386536)))) (node (node (node (node (lf 78582687194285503361908741) (lf 109964048269376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920688686960707141640) (lf 132506252353741) (lf 1007707)) (node (lf 1812127763) (lf 16040583343) (lf 53332555702301) (lf 3383707)) (node (lf 120409073885339) (lf 855787295844155546) (lf 107598382910851810972958756) (lf 3506497)) (node (lf 106113677910169) (lf 106115691389105) (lf 110016382146554406048989228) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 131955623329876) (lf 22541666230281) (lf 22541666230281)) (lf 10994520702001000833058) (lf 12544200349672429731908) (lf 139104060407996)) (node (lf 5704425477) (lf 62125695639569) (lf 139103322218701) (lf 3424537)) (node (lf 121506840682637) (lf 68723839311901) (lf 1612349146718289958) (lf 3260747)) (node (lf 2885984291) (lf 125907840344261) (lf 130307497500845) (lf 92369177608216))) (node (node (lf 24740957921293) (lf 90673421238059478307602444) (lf 123709622493385) (lf 70926889525313)) (node (lf 10201784466) (lf 106114751733905) (lf 15034212510) (lf 3408169)) (node (lf 86441664369572614550798358) (lf 1135012671898730652) (lf 132506789388457) (lf 3375457)) (node (lf 55528088969221) (lf 128107132035209) (lf 62129856946225) (lf 116558702215196))) (node (node (lf 2214731785) (lf 4228259887) (lf 6107586587) (lf 3195139)) (node (lf 119309428072601) (lf 20804059158) (lf 123710025212065) (lf 3506485)) (node (lf 53330676293663) (lf 4228341791) (lf 1941613) (lf 3539303)) (node (lf 1368103) (lf 14832771277) (lf 1007699) (lf 102266124582956))))) (node (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (lf 335911) (lf 13758931085) (lf 2105529)) (node (lf 5436219409) (lf 7449468967) (lf 122060556427418) (lf 3285391)) (node (lf 7969822190145161576584) (lf 12416524441) (lf 9445746396616225063072) (lf 3473719)) (node (lf 53328528777233) (lf 105565935485086) (lf 68726792478765) (lf 3375473))) (node (node (node (lf 11074183301) (lf 131954281152576) (lf 11074183301) (lf 11074183301)) (lf 101716705222821) (lf 1008921229187940496) (lf 14020102025499227553884)) (node (lf 1220629) (lf 35737416622121) (lf 68725718491165) (lf 3211535)) (node (lf 51129237069845) (lf 35738222026797) (lf 130307497435301) (lf 3211591)) (node (lf 123705863938201) (lf 9445602264933327044768) (lf 139104127639781) (lf 3473789))) (node (node (node (lf 9740205152083120300036) (lf 2064508) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 129204227498147) (lf 121510599237829) (lf 1720445434587758654)) (node (lf 117108525703317) (lf 106114751783085) (lf 139103053717661) (lf 3277083)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 7047258185) (lf 3375445)) (node (lf 11476983971) (lf 1026937276964864197) (lf 7584211051) (lf 116558433779736))) (node (node (lf 112711552966797) (lf 130304007577765) (lf 14564368537) (lf 17249050817)) (node (lf 18143619768329) (lf 8855301943827497320592) (lf 53332690051105) (lf 3260715)) (node (lf 12819095707) (lf 35738356244511) (lf 16175145129) (lf 3514795)) (node (lf 95119098552483) (lf 876635) (lf 111225898279995991998988336) (lf 138548935098396)))) (node (node (node (node (lf 1089541) (lf 105565599039546) (lf 1089541) (lf 1089541)) (lf 96218610196643) (lf 53331750395977) (lf 17248755897)) (node (lf 10805715081) (lf 12819243183) (lf 68725718605909) (lf 3350935)) (node (lf 32437539397651) (lf 11585104751533025091626) (lf 876643) (lf 3440955)) (node (lf 53330676293657) (lf 70922862469153) (lf 68727060930637) (lf 3482023))) (node (node (node (lf 1122313) (lf 123158724870216) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 5704933395) (lf 14020102025498287898684)) (node (lf 5704425491) (lf 26941055115281) (lf 123709890977949) (lf 3326223)) (node (lf 88521223397525) (lf 8389107771) (lf 129757741613220) (lf 3408201)) (node (lf 123708011454617) (lf 55531042054213) (lf 132507057823949) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 131956697071716) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438178) (lf 118761551593620) (lf 8658067569)) (node (lf 954846693886673028) (lf 132504104607919) (lf 9298167940976811344028) (lf 3490077)) (node (lf 4228128799) (lf 139100906021021) (lf 7047028777) (lf 3490133)) (node (lf 55528088969251) (lf 21878079559) (lf 909419) (lf 131951596797976))) (node (node (lf 385055) (lf 8707709976289488486564) (lf 14564270233) (lf 17248952545)) (node (lf 10330573015638421454856) (lf 20670021652) (lf 53332555800657) (lf 3178801)) (node (lf 14966841503) (lf 532543) (lf 1925227) (lf 3424613)) (node (lf 125905692598437) (lf 1925339) (lf 141303419117745) (lf 109962437656616)))) (node (node (node (node (lf 4630585349) (lf 123157785346106) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 53331750363153) (lf 8389615707)) (node (lf 14027202705) (lf 16040452267) (lf 68725987057749) (lf 3482023)) (node (lf 10404369013426501148690) (lf 855787295844155546) (lf 57731139018789) (lf 3408193)) (node (lf 87046201075363972919820304) (lf 96718788228421268288176160) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 1736788) (lf 22541666164741) (lf 22541666164741)) (lf 32438747504683) (lf 51132995624981) (lf 140754468831420)) (node (lf 46730922074117) (lf 62125695672337) (lf 123709890928845) (lf 3277079)) (node (lf 121506572230805) (lf 4362575901) (lf 6644359207) (lf 3162443)) (node (lf 8265006124671624773776) (lf 11953868503918762827780) (lf 132507057627309) (lf 3506559))) (node (node (lf 900803498022609028) (lf 33538393350181) (lf 53332287332377) (lf 8657969217)) (node (lf 1677910035) (lf 106114751766673) (lf 6510338139) (lf 3359011)) (node (lf 4228112407) (lf 139100905906333) (lf 62129453998121) (lf 3211615)) (node (lf 55528357437477) (lf 99135754527527676485861384) (lf 16108085422) (lf 102265050841116))) (node (node (lf 1433759) (lf 1433647) (lf 6241869851) (lf 1157563658807279808)) (node (lf 101715094446217) (lf 4228177943) (lf 106390194929471084095537184) (lf 3391797)) (node (lf 35736342749213) (lf 4228341791) (lf 109412288176133265261609002) (lf 3359079)) (node (lf 1026913085091496068) (lf 7315497029) (lf 9445818464106941382832) (lf 125355600674856)))) (node (node (node (node (lf 10000343173) (lf 116561118134336) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929636) (lf 132506252353737) (lf 1007675)) (node (lf 10109185061857406386195) (lf 8781505959783715651750) (lf 68725987057693) (lf 3178761)) (node (lf 120409073868947) (lf 103366643761306) (lf 13134550210374361710628) (lf 3522881)) (node (lf 123705863954585) (lf 7121298999747529801888) (lf 110016824881924623630434348) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 138552693194836) (lf 40133852274697) (lf 40133852274697)) (lf 10994736874783114616866) (lf 12544200349672429731860) (lf 8657952831)) (node (lf 86321931657363) (lf 62126769446929) (lf 123709890863261) (lf 3490073)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 1612345847780524070) (lf 3293515)) (node (lf 2886000675) (lf 125908377215173) (lf 139104127393965) (lf 94568200896536))) (node (node (lf 24740957888517) (lf 97318390292645) (lf 15101272277) (lf 70926889394241)) (node (lf 10604437650) (lf 132504104607913) (lf 14967062686) (lf 3424553)) (node (lf 10805829783) (lf 1135011022429847708) (lf 15638241481) (lf 3408225)) (node (lf 3020201989) (lf 1044953874766045380) (lf 62129856913457) (lf 1277980))) (node (node (lf 3288473609) (lf 7449485359) (lf 104576584825608357357961242) (lf 3219847)) (node (lf 6789122479188201341064) (lf 170428463366166) (lf 141302345375905) (lf 3522869)) (node (lf 18143888220177) (lf 516143) (lf 62129722712165) (lf 3359083)) (node (lf 2751782947) (lf 15906513101) (lf 811091) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6428482691066151428f87710d2e1bec3a682f308fa0c8c41781af073d09a633885f304d20e8248ac86f0a3d24360178883021601f403d801500260044007856b0a3911f603e803100d60054009801700220004487849908860cb423e890c8a3b035418088d905a208d411981e70a3a11bc47088ff107e24541a188d492330bc434c86fc922b20e4482883e90370e1403c451d91b211bc48a82990526238428e8323065a0d0c18b881a8a3b243c48484a510990f9e147816100f107e619f846f020e0f9c41281f91232067c03c82cd0a3a209a48cc123036e01dc17389178c2217bc1f143e788de0f9c40f8611121e242441184a50cca20a248ac1071227067403c49118d2e1bea487c499121304b446ac6cd0d261be417948d188de2382376c78f0dd9220e01a8883061a2002441c0d500f600bc007830d0ad61ffc3b6c30111b211bc46b88d48e031e24345c7a30ed90f9e23283bf020a14b406081e900190c3619f86e500fe01f4036806b002a004c00880030002220c17588d10dea1cf439f869d0d0e1a2c38086c70dd20f9c17c830d022d2356083819d00f20b2c0fcc2350466070c0fc46e580fe01f400a801305ee1b9447b88d491e716d431b48f187c60f841fd83cc91ab00cc01887bd006a1fbc17b80150026005c47987f705e21bd437d869d0d2e1eb43b888f111a924161a1849f025923563f6846f060a1844326866711aa1fec47cc5c90c261912479c033005e035401880350fde1ef43f6807b060a1fb446984e111af11bc2af86110ce20f8c1f083fb08551b9617b807f00fa005400988f7005e004400b8013002a00c401a807f03fa1b9444188d70f8a1efc3e182d1120a1f3417886fb0d2e1dc4478890891db0d0c252862c91af00bc00880170026005403d803500fa035408581fd001e01fc372888311ae0bc437c86fb0dfa1a4c34b86990d9a1dc43a788ed103a200418082d1046623c62a185090a3d23b6183856b046208cc47687ff03ce097c1628265001a01e44788903103d23c6478845308d6111424c882291e3041c0cf816110460c5c24c880f065a04b2476c2d1059623cc03c8803033a119408348d7805e00440098015006a07f403f86e511060bc437e86990e9e23e4007802f00f600d406a88ed0026005c478830711ad243606d811711eb1ad4361c79d0d85235e2b18231046607bc47a87fe91070cfc17582590df21e6437546e591ae220c00a80130dca0bc2485c3050c21242618182328dcb01b4284806b0062005400b800300021bec34b87710a4215cc11f867f8dca19fc35a80da91e710cc28981230ffe24240fc800b01a203fc08281af08a623ca484c56b0461220e01988830fe5241e2dd86369107004c00a807d00fe00c417b88f711ae07f401a802f11061f143df87cd0f860b44482c1ef0ac608ba441c013002a01f403f82f711ee235c0fe80d5006a00bc007888311d923de19b88e711ed240642e871691db23e4476890103de07a43ff8803001a0c04481c46511f92406412880910760c040f388ff88ca003447ec0c1020923b6476856304620c0440f88fb877e14b2441c8d705ee07f403f807d006a0054009802f05e21bdc37e86910d321c5c3a788f7110623e640e883110020c0416881ef045523de19b83909107035403d8013002e00bc44188f10ac607bc3ff8301046623d61658079033a041c229846b11e7111424c880691e32094404830105a215ac1194883805e220c47648ef8f3a1b92476c82510120c04168822a9107158c47646cb91061b2a476c307046123ae237861091d30e44473c7170d221bdc17548e5883e0f8a471c6650c21235e03580310002235c06d48e18cce184246fc3bf0a511476284858d0a8a097428e86eb11bb1e643b748d38fea234c235810691b71b1c3c286e691b311ac0d7810691af01fc03e80150026004435a867f0e72234246ac7ed0ce21fe2469c7ed035e1fd21f3c3e702220902468c33f05d61be434986cd0dd604b412e83f908ee15cc1f448cf8c8622c43ae48cd85fa232e43a86da91931ebc3c348c781d61c043d786b8918b172c2e288c380e20fa4353879d0e71230625d844c917f18dc31c85ab10d522ee22f88ba917b131c31c48bb8972113243cc36f10f20e4a3b2c7670ec922e63d08788916f22c43c348a991521eb2384c69b0e1122d62dd81ef1167158429548b18f5e1eb2457c181073522b63d987058f321c12455c2070a7922a63d787148dff1a6c37f48a78dee22963d186ba9147221c37e48a18182113244fc4a50c551e4e3c986008d3f01c402386a50f361a7a44ec06304e91abe396868f80e21a3c357489b80c601e244cc1d505d9225e1a0889583c20bb2449c1c7042922462ac85b10a55223e0ed82ec911b18b4445c2ef111321843d248878d321d3a128c27504e20714128488591020e52441c7a30e2d220638b87a18f461e8243fc76b10fb1ebc3bb487b855a081c1c8887985f221de38a88758f5e1c02439c7990e3121c600280710cfa1e743534683800a1a06341868090df1bec436c78f0ee11c7e34d871e90d712c426183f090d31e8c3a44867800a0fa434087970e75219625c863490c70fbc26848618d261be242fc6190c5121763d186f68ddf1a943cd86ee90b7081c17c4859841a172c29e449d8826127427d4857877e112242ac2b50725) (ReplayFast.packedGroup 6 0x1eb43d786f48def21d43cf45338a661912375c0c9089d1b9e17082cf00f119ee33d873707d11b9619282ec8d9f142428d46cb8c2618a2348c7990f490c361b7885a85ab01fc03e8398853702e417742698c3e0c3a120c5fb0253147c43782ec81a30a6c1488232806b1e94018c7990e9500461bc82fa800300cc068800f005e0044009801500f601f403f80d5000200d43f780310f7a09043fd826900660344007802f0022004c00a807b00fa01fc06a8001006a1fbc01887bd04821fec23787ed060a041c0d287d3068604a2134c3390ca6246a120c46f05aa1fb41828107034a1f4c13487eb0692090216ac2d506461b2c17587d30dee0d3c34887eb0e2e0c3216ac6cb0fa624c4178891b0dee0c9419a86910fd61fa438b839906c60c6418d824305a91b2e19b81288d3b17242f140d1806203443e446998e0217aa28ec73907d113fe34c86ce88cb04640b8430d864a220a16ac11900f10b36122831e8483041c082819d048201e40518383001a092c18c4269865a04a212cc3831035090618d831f03f305843724113858a01e2068c035105a003c017807b006a034409181f901aa044a107c34f0c7107e606a830c82270e2c183846f0ad6067c4908105018e083c34e867681a3000403f807d006a01ec00a80130022044c068864d033f0c1c2b588ea82271f6c47f881d02520c1c191832d06860cfc40888351002199c16883a9074206741c1807881a3035403f807d006a01ec00a8013002e0044017800f02260c3418380d501a211942b589030481034618380d508de15ac08280d10146067c3b681f90ffd04a646a8128833f035428e819e8227035403f807d00f60054009802f001e044c2b5830704b222fc27f4259860e15ac16a88d28227000403f807d0026004419b81128483003427f891711b1044e36581288007069407f4001806600c416687bd04d21f4c03f807d00da01ac00a80110006000449583050fda248c37b86f9125a1a4434987170dd624cc191839106ca044c3f586c706961a1c3f486e704b209742b98240926724c432987fa9263193449786590fe924be2608638925b00cc16680310f7a24ac18287ed00fe01f400a801312360c8c166803300621ef449583050fda042c03f807d002a004c491891b0dee0c9434887eb0e2e0e641b1831a925700cc01882cd0f7a00d43f7846f04d21f4c08580d500fe01f400a8013005e003c4908105020e1fd405f81a5027600343f689230dee1a4438b892b0c9a198447585650ff124ae48d8399066a0c941b187e90fd6091418e4929898e24961aa863891af0cd419287fc859b09a406a8035006201ec017800f059a235a48cc8b10f3d236611981c30469232632d849709f51dde464877691af1f24186c30d10591d3e220874d92321d3a186c3070ad61d3427f856b0e9a1a74186474d88de15ac3088671041e1f62186c46f0ad6041c3a681a506191d36237856b0fb2236446b874c859b0b3401a882c859b0b3401887c8859b15ac1664923802a004c17842cd84d2035403f807d002a004c0178925059a22fe232830711d604143268663018e1f9c19c891a859b249403f807d002a004c017800f060e248c16a420f820a041c05f8199001a01e410782cd04650b5623786110cc622fc16a891b124f0cd419c880c85ab0b540f78234924b035403d802f001e249418384fe924b035403d802f001e234a491c64d11d5248623581a7020d247e45182f291a70c1c34e838b08de041c186c46f0c220c3433b48bf88de23c2372c29500f11a7623788f111c622fa134c8d3006609a401a87ef0dca005400b85430aca157c3fc87f70a12147c3b5869d0eee24162e4853c91a700cc01882690f7a00d43f780d500fa00540098011005e2414469490986a618e2469c7ed08de0c1447088d30ff6127c1a18908923b16ec295491b91ce0e6a27fc46f020e18441f083e3077e13fc3a6490f8b5a14aa0d9c5010a0e058c0d9490d880a100c31a426984d2241603f807d002a004c47fc36f11ed23f623688e2917f0f841f183bd08551b2e365839a8e571e14395488386ca0e423e5c6130b2e18a23b7c6190c551d363a688f0861b13fc1f14269806a00c413487c50ad600c413487c3060600c413487c3061a0b4401780110026005403d803500fa042c3e282350f961dbc3e384630c2219cc338874c8f970c8c19683430f821f4418f866704c618da186c03104d20c343df476f9212243c25287cb0fa211a447046cd8f1e1e9a134c10b01aa01f401a807b002a004c008802f001e220c134819f103911f63ba81b78dfe0bc20cfc30708de15ac08381b700f205840cf88230d9a08d416a847d103e1d361f183e1077610aa366c1e711fe207c23ec90f06460cb418d880e836f0c1c237856b020e048c03b82c5036e08d411981e705320a4c47f881f08fa242425288e3105111f6191832d062e203a134c883121a00d4017830101aa01f400a8013002e004413485430ac220c4284851f0ede1dc434986970d9a1d3447e882f08fa2414415883506a6199c45f48fd835e11b40834269806a0b4418080d5005e003c11a81e7001a09a4415846711f909a601a802f00f60c0416880d500fa0054009801104d201e40ce810708da20bc4878323065a0e7c1c2881084d300d4017830105a208d40f788310466005400980170536)) (q (ReplayFast.packedGroup 6 0x88204fc42f01ae027a1d8c7d711ad00761d8801c91af20dc40b88d69393202c4dcc5b307e1235e14d83230c711ff6217843e8faf199c41047c38406173417c88ad0c891e6e3e183790cce24243df832b102e2262036c84700da204c3e0879b0fae235c3fe829b055a217438b87388faf18e4191835705361f5c42e81810e2e22961b7839480db0c941b2806d114a26e414d8803128a0c9a4dcc36510ba1c5c1938804914b0c943df83270f331c5c3c9c85d113101b619282530f261e64452829b0fba02c417581d900d922961b2885d0e2e22943ef47998f26094c1b2832502460d5c31c86650cc626e43cc861f0e2a21d41f388b100220be413483110c8e191406b80d9040607fc2ba847b11b7045446d823e93730d9419280b905de217438b839512c3063c420479386ca0c943e387930f7623d605d82ef102f1e5c37a479386ca0c941ab86390cc61f3c30f82bb10221c5438b83e710ba0c44177810b0f251ebe2c6893c8f37199433188171032063c1b782bb0f351e6641c879910790ca620988c280db0d943ee8329114a187c38a887507ce22c4008877f05f209a432280d700da07fc3d1c575000b0014374823e8f3b045447a80da8f370e6438a887506191e660c782bb07310c9e15683268eff0de43bf80108f2f21d442d478f84061e3a1bac75909b505961ba81648f2b08dc438478f83fe256a3c6c6df0f151e16296852b080a0f223bfc16512b607fc17c42e580e60b923bdc1d70449059610182f8814b059405280de8ecf0b44180839e8eb726e41f8475382360c6a3a2c2fb05de1d0e42e87028e631cc418d42c7868a0b1c16b83168e7f135c3a0868708621a3428682da8e6b1fdc2c487f8862f096418b80788907120c18f47338fa6076c3f14731823e0032394c6790d061b6439d859503c91c4e13885a507e11a36389868c8d931c4c36443e98eb60fa2038c75b00e100163ad80048d0b1e1434247258f2e1ca2354c79d0d5114763ce851c8cfb1e7433e47218f3a1c9234ac79b0d290576390815c8dc71c84371470d8f321cc2300c7a30c011b5e3d1870c8d4b1d9c35246d18ece1cd200ec78f00391ace3c7878c8d631e3c3bd46ad8f1e1cca2bbc7af0aed11fe3d7847e83831ebc0e0409f8f5e027a300c7950c0115de3bf857688ff1d4c23f44318e8a10c2354c74308610fa639f83e883831b5c0e0415d8da2057204fc6b1013d1a96359809e80e31ab403846958d4a01c2344c6a900e1007634a801c800b1a2400246858d0a0012346c68d0009234e03988d291a30c1446848ff8b5623fa449c66f12c10a4e1498892938f17244e2c5090a79270e35b86ab8d5601c237cc4a50df119f633e800493831c343d187b08f27029c0a14247848e09ba388c3110e171c8438843e78f5e1c2a04ac09507cd0b6e3d7879285930b6c1648078937f091418c46c5822a1a0600286810d8926f618a826c9377102420582709373092418c49b78f7a076c3e645f587fa10242fa49b583b6213a21ec343065e1f5a21cc43908791b4e3698070936701c40c986d38d4a1e6c36949b183de14c24d7c07500e60e2237cc34301761be24d6c2070b9215024d5c6130c5519ee33d87228d571e1435549a983b620224d3c48306352696309864693470d0c17749a185e2267e370821e887317fc21c851e8d23184c348499d8bee17e4204857907e1170e1b185c30c89266e20183fd07bd26660628108932f07840ea87f690c70fb443144d3868e0e8a267c4d307d6133a37cc2ef0d231be4348862a932b079c122826c9327184c32886469323018c0d181488cf31e6c33c8004931f09ec17c498d91120bca351c7970d45262e2d9863493130b441d0498785de2616451843e9307159c33186109303127c31547418e820fa24bfc877072925f622b80b912e525ee0ed8553044925e62d8853092ef0c2430849758a121524441893f0a3525ce0788971914e0bba4b7c32505dd25b6263844c92d70cbc3b749698d9a146a4b3c46f0ad6014c1f049658a1e14444334963892e10fa4b0c56512bf11a4308495d8bfa10fa4adc0d901ae21c24acc1db05e1255e19782ee91ab0ebc46a491183f61b8648886e0862f046418b49558ac214b24a9c2d7058e01e24a8c2c10ddf1bbc0384771830613ea366c6cd0ee11af635e87990ec2253e22d89409263116c498494d8b1218a2360c7990d791a6e34d86c08d4f1a9c038494b85d6229c07849498a1214ea4a3c86f05e5251638c870510b51a5e34b86e0924316fc490487390e6089236fc7990dbd250e112839910e721cc36f4941882a13ea452c32911491cee39d83e8914b06041ca4749914a1d2249fc68b0db924f61d785510a4524ee22b818f01d524e605d8499126924de28f85ff088124d622a83af088924c60c1893092671164498c04301e124b61a986670c7524ae05c844092470a841cf4755878214ba193c32707251cf63aa868787d21a1c39e492180ce09d235fc7670d7d245e43986bc8d271be437d86930d2e1e943b8862d0bf6146a481c32b113123fe1a6824904e52356284851891a701d416b8389074d22064408392917f146c2fd862891071524103821e90f30cd443c481b840e153c110481186de195c1c941fb81720bd20fac1f5001207ea3d6c34105d91db62b081f104611d2e0f883c50a591ce61b783928e6f) (q (ReplayFast.packedGroup 6 0x8ca572c6ff15c9185630a85870c511ce632987389613008402b4b078d9a1b2a582c20303fe21c2573c2ef15ce18aa581c2d90b6214a429585f903e60fec1e44b018756112217fc20705fe275257fc4690cde107c1ef83e300460154047809114be1414240899c85ff22b417f4a0193aa17245004afd95e21eac3154afb840e0dbc329861306720be454e8af10e061eac3dc885d0c5218ac32289a5111e22641fc85cf08ea1672578c71f0dfe1c24578839295f322c44ea4af7834a031c0814af58c2e18aa579c62b0c520fe4246873a95e30be410c82ec95df184c57882f904320bb437a886111621e945774af18c261c0c38287a10f662bbe31584e713492bb6103881b07a614fa575c6271172034a574c0b10302252a573c0a709121132572c6a70cfa2b8e05482ee8d9f16240ed86ce930b02e444580b90c560a6c2fe898488fb0ebc23e4ae18c9e1b2a2bbc55303b6087a11ec23d0aed2b7e2c086150c512b76065844c932722c44c94adb872a245c0774ad9804600ac1184ad78ac207bc1164a89882a152c06940cb8186032c006491192222a224a4c5450b9225224e3c545138d2b56365836f11092b4e1d585188a5b14b429585b907912b4620a84f8918f231c17d4acf956228d22f0c9d50bf614ea194c5e10652186c3224acd8dbe1b0407882e904492ade55b85289597041c08480a101bd179e1cc8a850bcd296e1b885cd0556296c3244ac58c362b12564c37105560e62563c5c913aa192430d88d6958b18744614ac38192113c0118104958312c42264abf8c3a190a194c41b0651229e05c88a6957b156429483fb157717e42f882910bb1279e058893093b7076c4f3448b891612544ed4ab98ab216b4294852b121a2ade01583c8956b10542ab85e89567062405d839b156324041774aaf896218e234ec18f0731034e32a869c819b033400380d2955b06a416e83a8955721741774aa9896a0fc2553c20713412a9605c874487631b841d84aa38b560fc223ec0b908f9058e0b184de9543076c10382f90e860bb254fc2db0de92a7615d836f128a204254dc86b0c7129e62a682070b920bf453c853c953316b42944a9790b2256a54ac18301d52a4e2d686369523100c2984a8f915a2752546c6390c6e12b45174a8b8972199431c4a8985760ec2543c1eb03e60032517c5a7145d21ce439839a921f1574487436d86da05f41ca48a391460bba1cbc3970bd62a16359871a901f0cbc4074a8383c60bc251ac65914692a061b782fa8e9f217414d447d83b611f42ff874e94ff1bfc4ac447d83b611f253ec53d0a76081435783ce94f712ec063844c94f31ac43834a778892113453ac02907951c861db87210d4129ce3218a71916e178a537c6cb11721792536c6c10ec129ae44c81d50df61a5c40d4a6985b2299e1a883a494cb18a445c85e294c716240ed862914c3222417643ad88aa111450483ad118527962cb89e48e931d240764a5f8cde107c234850694bb0c4404e86c9861e0c442b981150d921d02499c0b3030224ca4afc55f12bd296e45b85e8919f233c27a4a59817210fa526c457092e293431348af857622ba52bc457083606344644a55821a05d40954a538bd6179420d84131189294622b8962949f0de442d88ad13bd11fe088847e949b1e940188444913b0b5c44e4441885e1102525c14d02b213da1b3c36714960e52300c42f0c01292e0a5831086ef03641bb4a198a3a28a450c88c294930a9c1b88392948f1cec39283ce8f030de4322459d8b3a0fa43c0473d8572062c1cd44a98e7a12a2522c153062112862508a438b1e189a513c50d144d290601f80f08b8b171429d4a3f85f21e3c17d4a3d83161a2251dc03703ba089251cc575047d167e1d9859e86ef0ddc17d4a179416285c2c5851c946f22c428184d50c8d28d60c7839494670da415d8325072526e651789b8855f0abc1124a318b7e0fc2517c5b907e126e64dc884e943f16d450f4a2d901616b44044a2b8fca16b43f14a2987020dfc3534a27839e146a0c3c18709f528960c48394864f0da41934a23891613da510c5110a7d287e2dd884e8d2b05e41b3839488ff10b424584d708fd0ee634a86a70e4619f4217843f08820fd41dc4a1d829e054432341978da6065a501c61f09b2280a50dc61f06f628662e68644942f282c29183b30a3901b603687f280b704b4222805b075600b21b2c365072a1c544588a12942b02e44fec32513f9284e1b489de942317243214a0f8146033a506c4f90bc21922505c57f0a16146a504c42d091610fa503c5e909da1922502c5c70afe1792501c37d0c8d280645b85e493ff2404176467b8cf60eda23ec47d0a3d229e0fd88a7126527f64b7836913e527ee34b8224935307544d449f98b5a18d24fbc6e1044927d61ab863893e724041ca49f18e4a0f3c178853b13df1ac437d49ed83aa246a4f5c37106e61a224f4c5bb0c79279e28485490a3527960eb851a93c7063c0c087e093c31c042f249df8c3e27524eec3ab0a3d276e05780bd10cd276624584950e81275e30f8369072622a44ea440f882e103c46b49d58b921912036c06d108d274e021881a926f15541d7893680db01b440a49d18cce18e24e7c353139b16d431d49cb8e860bc246bc4d709b2230a3cdc03d031a03c21d8c0430aae0892036c06d0f360de41d847d7806e) (ReplayFast.packedGroup 6 0x26543fd831906c627bc4ed4a018aa62e0c4ed426786960b3412281390eaa2e3c516857d04ce28043fd82d302320c7a5cbc40902892806150885110a6154c12281db14021b7434589da93e31424112803d13e227aa5c7c34b048a04e413882c706320a3c5cb831e964b02bc33e4a078e321e2c503839894ff220c465885a9403087c0fe81c882730d2c09c89be85a726541698112936b09c4136857d0396146a460c9b50ff122de30989d514021ec415d868b1672209244dc7f70ff61fe45d287ec8f2f20944f786ce8eab07ac12382728e2709141a58319063e059c09c82cd0c1f0b24389460b83d616f43aa452f8fea0aec4254403874a183c1cf426b8bb62e4c2a887f6848f16a43cb4139848a0b341a5806700c60fc412c831f02ce0e1c58c829d04d615ea09bc245059a0d2c09b8319063e117c23384630c161824302836302ce22f45cc82470806226c2978713027204d4228471384e216dc389452f8a5e1fca44dc00911b226540448056848f07ac123852b0f2f16f41f8452f972614bc42388450b12210a297c841108e21144168613164a10544ea88b701a504de12282cd0696226c5c783f1137e0c7c1b1816709be14bc5cc8ba1173609c40e585ab0b4a26545d082710afa04dc1d58b9f0f2e12ec46080a7025e140c33987f3173a29fc5d14797973e09c42be87970912113405387f3108629fe2918a7f0ee92e9619c8afe97472bec4124ba1827204d42264b99851e2e623cbc2710e2615f43cb8b9f973e15242a6884e973f1fdc2a287f88f2f1fcc5ce8613164a189c3cb879e964b19445924b9d90a2148c4f7c9ef10b52e6e122834b163209b45ccc2c7070d04de2248137089d14be1df852e91370914166834b172a2e640f58b190a5e0f041f885a9063e09cc0b3889a8a5f07ac224852f098a16a41f84b99972a0914004834b169e100c2248137063d100e122834b00120f2c2028403080e09c404a828f058e05145cbc167070d2e561a589be97272e4c2a9855710612e4e427855510652e462c48522971f0eec2628448923702c40c0891a971b27fc4084b8b872624044474b898c6e102431c4b8786f20be2166c34b023a0b325c2c2bd0552235a1c1c38306392e0e2e489e0970317dc1ff85f281df063401e80ee95eb21a43d08af496ff16842954b7d848609b25bdc4b50c71215e2318856932728d44c9871496df0ce417646d383b2073434145af8b5e16841f841958da606523bdc5550ef52bb60ed8509040e0bf438187070d161a5c3588aed0a3d14fe2a4853e93df1c243ba453f8a12081c4ac89ef0a7d2d26236830716dd2af608e8486815716bc55e409f8156027a194c65506512b1e32a8ac686cb195c1b244e98caa13a2506c65514192bb62a78aec95670cdc5594ad58ca62b52537c64f14dd2c1e3278b488d9f1534367452d801214b2574c33715d128ce32b8a32862f0d1c18b4aff8c9e2c1a52dc65714b52b2632b8ac88c47159457f447f8c4611fa123c5a9048d23562a388d4871b0c1c1c6480f8672203a44ec3511139284e32b8a12939328b44e44a3188c229ea516c5ab1461287e50f8a2c939f19ac4e7424783d6091a2e2c42d085e1a343968741079e17124e5c0b913960bf25bcc66311e52dde05081068edb01243b6828d846a0a3410a4b758ace1842561c467000e032402483071586057c06f4b7384920c7a5b8c5ab0c6d25fe4bf82f896df159c337861095a72b4c2244b6d80e601345b5c0df020d25c62d4852a8e6323ec11483e08cbf25c407543ef88ae197c24b83391309093e1fd8428823f047c005800707de1cc4127831e84f30b7413c4b6994e219225b3c4d7148d2d962d3863696c70d1440a4b618b1a2d7c38080d296bf07842c68b3293130d4c4c44b5d87420e8c1658b0c923324644ef4417882e064427d4b5b875e147a5acc07501262cc2584cb0904592cb62fc8b2d0bed2d2e1f68b4a872f19840c78415072d251e2c681e1128e2cca5abc34116ab07841794b538fbe2d461a88804969f113c226840307950b9e116823105cd174e2c886ca86e30dc42e98644969b0ffc21548e388d2238a5a5c3ef09992d262c48a6e968f0cec3e543cd880a0f325a2c821056a20125a1c81f056a200a5a0c825056a2022583c589160e2ce259fc8210ce2211259ec39f053e2c3259dc81f0cce20fa14ac37913bd093e14a824e967316245994b3794521a9c59ac4d90c8d2cce28485450a352cc61198b2f91b20852596c5790bb12cae28485450a790e362b58053046909e60288234837b06441c6830f037a09e443846218d561b1c46181150c420c4258dc18f16352ca605a803901e113a63d386b30f3e22c42a285c901a613a4321410380b2041a00fc103003e041a593c023079911f622c855508f92c96426864f109508c6116809104612c8e05d80b10f8d2c861a18337105126063098980963f0ce458ec2bb0725275e32b89d69637010c22d80f096330a5414c81c895eb25743134969882a13d2391c9690f95124e2498af4876f19e439183b682bf04240af8104922b113422480a707560bd648a82f4962f09f427d84f7010e056c3444b1584fe09ec29e4b1383a6078c33e80ad815a0bba588c1d30d052c3e0ed8522961b06a40cd80788bd7050c09f840b00d1020603f80810bd5039e07280e713e727cc1774b0b8542)))) (q (q (ReplayFast.packedGroup 6 0x3fc0cc807881ff01340d180fe8c8317ec320853c92c72a7c372441786ae2de21b8c659105a211c19c8613092e26ac3cf87ab0f4a1ea4458871f00621d941b8836d082e2e643538689039a07643698b25085e258a5d4c9fd10292e9e23388368f330ab43cc8392974b066409f407d80fa06522adc5ad0ab614aa49bc2b913d506160bb81850d1124d636982ec89170d344f44439875e1a2c43481db0a3e10e449b850b0a1a122a21cc3af0d1621a421c8934974705f427b49698caa25a25d0ca33120324043724b9d817e031400649ed855a27b25cdc6130df10c9e0ea83269733184c19c8659092e298431543278dca24041934a5d829200b426483c6948b291452e4b97901a0d443f3490786a6241a375c3c50dd5244e0d68912972b04242278023169d24760f7891c86d70dac1558392969b1acc5a64b8d869a18da5c1c83708aa20b25aec04f16b906f60be81bc96bb068c0844b4d85762ad25a0c7a113552cf6423832f10292c8640f8339107d204e40f8325102521be4378520963f04741f8494187820fc245fc8bf05d900d624b865b006919863308940963320d4479c8f310012bae41a8907100129d605383ab14e92a3e37f8898950b075448848b788b222da53fc4b913c129d6244844a94a315242a387ee944b265c4d487e8924f249c41483410ffd203e40a880f064a20a21e1c5bd03e60f0c29847d996421f9c19c87d8886f18e45c48637086e12b41f885ab0fa927be1a788bc80531124014844c93c31124226890d14e926fe444829a806b00d452849958126025c11946918d220bb24bac5650c2124fe416883708fa210a495c84f125620ca49ec5530a3524be49f851e925711f441e48f1943e20342d8885291670da445948b7875e24aa459c32507291c0646a87010bc5226e2d2839890ab199c413c3490c6d1e5e1a6863c8ecf0cd442a41878836061a389c33f05dd1a8e0d287668d3310542a584970c26196c575465d892e2612317c1bb10e1051e0328146894f163c253862e8c0f16443144603840e271a2ebca8f10b517062c78b848b6f12244d54035806a189a2d2ca850bd115ee011805487ff075417543cd866e289218bc07d02fa0b9e02286a30d110b4e0ed8220849b0ce45cd424b86460ea20e3c36f05f1071606b82fc8387076c4ed886f0dc904e6423813910420c0c33381c28273211c1c585db038a0b4c0f48139163216e42d3838707e205bc25a8abc838b02541a7831b063204740e281c7049a092c1f88b890c0e180c17342d3812a0e2c1a784370bb600241ff863d0c7215f4301860505a6112420285c1049a0c7c08c831685a715f432b838b0bb60f341698842879b0f341ef88f101262d321ffc5db07fe02541c5834f099212d41f8824d063e15ec08c857d062f0e1c58c81cb062e195c1c585c91666151446e878b168a179221bc665125d0ffe14e85d6862f0e2c4048b41066a2e32169c5450b920b4c15a8b431002235446e878b100e105406942d38a8a17943c4868b0392200c46a8800859b154420a869885930ad40e4c58d0391084e5af87750dfe078419a82ec83932d7c2a289e083870d1c556825916b904e60f488b2826f24f42a888dd0f1610542f140f782ae03aa04ccb831665025610983ed04ce04dc1a582cd048a04e43aa8095058e2654138826d137615f42db81cb0baa02641b182590352052405381c9102e0bc204cc245069604e4163826d0386084c13883ff137604dc004800b167a0a7c18b8b0d0132052407b80ce83931fdc3f887f90c2614243278b330ed61dd446e82db0dfe1e94313843705e10256109826706960b3412281390eaa16945ca865d012a07240f382d304e604645cb41c9972a0d2c09c82cd048a1d5413382130b4a197404a82a106c61fb40e482c9023204fc32980a706722ac41c9465d848a265413887ed0b6e226a2d2c34b0cba16944df465d8cba085c109826706960b3412281390eaa09c4136857d0b6e072c5cf884f1732209a2d2c65d042e084c1a582cd048a04e43aa82a10b4a09cc2be85b7109e23044ba45a585420d8c32e834b059a091409c875503961c4c2d2465d84ce0d2c166824502721d5432e81db174519761a582cd048a04e43aa8267137e0d8c3cb865d067227fc58f421386960b34122813907e226fc18f8119042609c42bd82c9051e175a2d2ca7f109d084e1a58139048a0b3418f811905a626fc1b182670eaa084c2d288b70fee1fb4163826d0396184c32789ef167122de2d2834b137e0d8c45b826693df2be43b548b790b6184c3278a8e8b4b084c16683f10b4a15f41a58139048a0c7c08c82d3137e0d8c3aa884f104e1fe4163826d173e072c28489ef0a35084e16683f10b4a084c1a58139048a0c7c08c82d30ff222dc1338755109e15f45cf8b989737194c36548b7859a0fc42d2834b0272091418f811905a6084c3aa88c084270b341f885a5069604e4122831f02320b4c4df875504ce084c44dc38b039318940e481cb1135072612281c884270d2c09c8245063e046416989bf116e07260e48b19042522de1a58139048a0b341f8831f02320b4c3aa85a5173e099c32e838b0afa26fc1b181cb116d2e663298339171f223c45fc6fb10c221b43d288be836f02e424b8627036e1eaa3c6c78d0bc9099e389834b059a091409c8755171e15f4516885104ce) (ReplayFast.packedGroup 6 0x1c7c27589a480d70384035802d108d01ae24b836f0cb20ce407f89ab0f3e1eac3d4887511621c7c37f87651502071c07e836d05de02f403540db8646207c1a78357102a2d0c4eb402d805a20da05fc42b00ea025c5978994805b2084022865906de02fc1b786590aea00b407080db102a0d3c3ef402d86de1964022802d017f15d43ef830708a6260c2298307017e2e0a016c36f0cb215d4022802d01c21f7c0798045060e260c07a80bf80a615ac4b383e307f602fc21540f5860e260c07a815f0cb220b442282cd1085057e18389830c4a2114402813902fa057c00640f586de22d40e4402d81c200b4079c81501b70c9430f865906de0b1437a87150eba25bc37288b306da0e4c05e80af032206f438786d70e0a1ec4540806b038d00b632c836f08de1f7c06d82fb10ea00b44028335056500b6312826702fa00b45ce800d01e603d40f681f314b9036e237882d06de196407080d5005a201419a81c9108607841d782ed0dfa2184443871900de036a0e4c805105a19645d888450ece2d1420a854b039100b6312826702fa2e7400681f300590ca62d3852a858b0c9430f836f10ea0f9c4588a810622280c323809d08f61e72159c6f50e2a0bbc1b680af0b490a8e26c8ba284130e6427d827f0651036e1c9836d05660a8c4e180da81ff02bc4e2406b80d6036c10489c281fb06441cc808709f500b60f6804900ca00b407e8a5c80df02bc220406b8d1a1a1433e86b701b601bc0358a4b166e186c4ec40fd81fa03fc1e382c51241169619a86f50e2a0bbc1768393017a074415982a310e107262e485a4834717240e440bf83462d7405f8b6c859b07842c682b5059a1eba0afc30700920314082c15f01be0412366c2c516f901160228840861b0cd444c414786de0c340a343718b12154c31386cd161d011641087f306de01144a288470cb20ce41c98aef072901163f9804506e225b41b786590fbe062419b820712fd048618c8121063d1ad62af88de8cc3062432c849f110918362e48ba4808b011441045758312208a279c8c5158a1912022c0450fe5086605787fc830b21d416d81c7041a2b120b3c35713990116022821902ce061441f443b88aa198210cc36f0cb2059c4a28bb682cf0dbc0c48659066e2acc592821912fd04860b38120808b01143ef44398cc625d2022c837008a10e2186c30d10b510e6423836f0cb22bf21f2c61f170e22b43234045808a20da186c7050f661c1c35882070a9a19044ea4045808a136426b836f0cb20c3440a861f15e21ee4322885b064a187c1b787990e0621d442e86d70e2a25bc1768311061e292405781cd0aea236a186c65906de1e641a7830d108a2de44024387909e2de44044317869e2ec4405809503e60032186c65906de1e6426c84d706e20aec402809502fa2e74006800f03e6210c0ed8553061a20b402583870cb20aec186855303b60dbc0708a8105f203541018101062e05cc3ba8399142e1c5c35a885d01b602bc4ac43878e061c1c43a87050d161a5c38a87b3140e285c4bd85cd05aa1a9a186c4550c1901161b78659008a205430f864715e21ee20a3c36f0b9219243dc8709061901161a7836f0cb20dc4070879907ca051c22a8805108602545bc817d03b6211400682bb0aa6003c27987750f72191c21d861d0e2e1b7450b839912f61a840c88044828f0d3c58f8b7902fa051c422417d869e02fc08d8753063e09241218387027e050c0338aa8828f0d3c5bc8439105a0aec04a836f0cb2210c00681db0aa605f40a34b1f8cb20dbc3cc880494b712d447f43e5869e0f9404a89e903e6132425a800d11ff046c5b983f087cb0d3c5d8865906de1e6447f880a828f0d3c1f284890c7a051c2df85ab163d0f960258065018a0d3c27b84f502e610340a48109099212d41f283f088730dbc1e88b93169a213c21c870310b523fe52d885a83e70d3c4f484b5099201940f988ff07e1296e2e487050f661922306c553087210543c485c90bd113ce2a982bb0cb21c7c18b839909e6296a21dc68b10ba191c2fd843b05e10c5e15d871f0dc60e6418b897a82fb19643ae87690ebe22c438f868b0c8e19241cc861d0b9a064450b817d0d4d0f962d588ff171a00ac30683e4938b10bc4c348f5840e2712379c207170d0ca6043807106521bcc1614823866e02ec4f9443b8876147a0a3c0c5028d0dc623383711766208c3f0836f0fea20e419b88f4976720841b88bb2910b0cf44424bb38fbe0dbc5d98836976f06241cc8395055a0aec191880316f220f25d9cbb30e2e21740cc8bb581760bba5d9c1890cb20cdc1ca4885910a26aa1b8c46710821fcc410846f08a62ecc1b88836976711bc32c8bb3069e0d5c40a832710092bc61928af097670dbc32c8799100a20b45bc8845169b0dbc32c885b0b922d343834bb18b5a198c31b4afd8c260ce424b8afc870f05841c34baf882e201a5d6c639171218dc25a85a307e11e6619a8798975716ec5c64a5d80ca29725d2c87d116214f42fd8a10859317241644a9f8ad22a7a4b6c0c712d92e6642281db17412c964ff8394953f108c1f149378576275a0c2c3370cb226043d5871f0dfe06122dbc5b7089924d608c8ba4830b0cdc0c280ad815a24d20c2ca49030a0e5449b839a93cb14242a489e489d713ac1ca4a2389ae288a480c9011165066619b87de81ff)) (q (ReplayFast.packedGroup 6 0x174a01dc3170b8e199421b803b0a26080e101836f10b61c0c42e82ef061a02ec50f880b0fca090626083570c75080e18b8437153900ee21b803b106620c4057c65705760dbc5c5403b8cca2e4c27085ef109e23041b783af111e04a412086f50df617fc286850b10ea0f9c4368a81038e2c3c101857d0076202c5c68815061e0c4411f8153013a19fa01dc203111e218438c86fb0d2e1bf444383af055a16643bd8391007601040a68b05032a230c0578491088517be332865705760dbc4088b8b0f321c5c404885d05da0bbc05d85e78e6613044fa44378cca0c8c19b8335086d17862e887ba8ba712b41f845d18982083a0a3c657028d173e0e581d5112220322e6c04303f6229c37d838f13f5171e2dd884681570fb405542c383160b0a2ddcafb0fe503e620f84690aca224c1ef83e301f22c9c4cd8a5e8b4b0e542d28173095e297a2d2c41f0aca19bc1c98395054205cc4ce8a5e82a305440ca457582f228f22b8c6130f3e1eac458871f0c8a26941c983950b9a054415f81948a7b046c29e81428abb010c111453d895e12fc47f453585da0bec1ca82ef037b05340de421b8302086a299c933122e22ba05fc369017d148e025899889d717dc2fc85a30bb11106329865710a50a361468ad888770134084440b8aba2a621f7c56911c90f3619d85d2867b0cf444f43ad80f20a742fb43878b92151458343298b22075e2e48a6e8133075c2c68098862f10cc16ac38b00010a5e06b86c484a326ec20585f5052e0942166c2ad0ef50b162b085bb13610ace14b85d8850b0a1429e42098ac20ca2000c821005a000410487c710722c8441f836f04cf184c32c8a3513261c5438b84d7116221743d08645049a26ac2b883f90e822dbc47c826703a2077c159868c84cf099c2ce81d303c61ca4159c0a9159d099e0ed81d50b39082600083cd041221341b7833901720bbc19c86130ca61bd443088b10e321e943228395072609344d5827f031605e41fc8571091e230a10dc4a51109082601680010f920fbc42341f3869e2eb2000c001106d07962fd861d0a3e146c2c5867a822b0ab40ea88e881fb10b4217811480370cdc19a8015975e1f82000c84106de0f3400a83230001005605c8ace80030f3432c818f08ae02e419b833501fa1f545bc87e503e619640c787d516f21f9422b80010e2e1d7c1cc8a23057e1102000c659031e1f545bc87e508ae02e442e88691412231c06b82f1002a0afc20d83990e2a1c6438e88750d821d9417c80f109f606ec00084950d060acc39d40158172115c0c788c701b2035c50486590a66006c38a871910ea1b0417c80f103760054341868d12b619e413386d90e76276418b81e481fb0f34104818f08ae02e432c821b01fa1c5c35d82c481fb086c32c818f142a205419a84eb059a0e1c22b80b910d20a8c50481d303c6231c06b86830d1a03f438a82b3075903f60c784570cb20b5407886b90d820acc3b089d901f9086e32c818f066a115c05c843b0e2e1c0c35d8399127603c406c82f904f6086c161c6ef058510ee32c818f142a205419a84eb059a0e1c22b80b910d20a8c50481d303c6231c06b895b0d061a3413383ad8e76276418bc3b308890b361b6831714b627a2104c3cd0cb2063c22b80b9041207ce3dc871f0dfe1a6c3848ac9073224ec078807f059a00540f982f8859b02e41784209879a115c0c7865904120afc20d83990e3a1d9427d84890c7a15f42e485e6841319640c784570a46196419a818f08ae02e442e886905e214cc46380d701b2006c38a87190e3a21d4360876505f203c40dd80150cfa1a344ad86a104ce011c4ec843a8037115c05c8a090cb2063c56482cd031e2b2432c84570172082421f84450ed217f400d869b0c8a191c07885c709b20eb434f45338cb20aec0ec869d10ee28fa291c7170ebe288c220c44109e7125420984fa89d70cd440244418cb22b241cc84f309b228321facaab0ebd0f3601687c8878f17242f2436d89920dae2df863c859b125427942a390ba0bc2104c0b91412063c32c8a59054617f410442c585aa03c2159c61b1162173c32242678c360dbc2e886450f721c7c384898f07310826104864483e706ec4ad41c987ea0fe429141bd80320bec04d81bc80df02bc451806e837b0e4c1ca82f9010609ec31741998dea1e7c57340f3801203ca0c8c36f10ea22c416d81c70a6a19120c4c36f10ea22c429981c682fb0e4c1ca836b010605dc035415f8b9221f445885e0817f195c30f83251426275c3dc82bf05561c7c37f870b072a0bbc1b380be81eb07f4585402d805a2102079c561060e1db205fc0bb032902f644b88890f9500b60168820808b2d043d8402d805a011405f830708ce19641b780f3108e198405e830708ce03d433b87df0c22031c5618561169d03d62b38ac30fbe119c0638b4f089a113c24484b30d2225040e58b7e817b067c029856b017a0f8c2f7838d0466072c0fe82ed0e86071a079c339108d02fe0168659008a119c1838983017a0dbc05f80f3031225fc32c836f079a1c54458871b0d661c5c42e8983108a20b410685c9082a152c32485e909b22d1415f88b500d6210a079c46712da1f7a05fc46712da066205ec30708ce014c2b5896707c60eec05f406b8d4e2c4c176402d906e2084016806b06de19644238497067226ac3cf87ab1162) (q (ReplayFast.packedGroup 6 0x1c7c08a815081331f241c5802d0ca60ce430985bb16920264427836f038627543dc871f0dfe1c240de839481331f242dd838b005a2d2419c8653013221120bec17d13c10f2601d8836876b11b401641998c260ce432981988723142448a438f8c260ce43298a6286db1314259821a86cf0fe4364433d876a111219dc87502a60bea0cac34f069a1f520a8c65707260e5458e82bf05561fac0ca81510c3e191c4e0836682a30e541c9808302a1045619b811481e707c407943178a961c02171c37f0f850b26334839085870de41f242b9866a27b2153c33712350a462a28b6084ff194c1e6426b8a9223d2132c651130109062a78aec84530d5c1b6422780a22a7a10dc34b11fd080e3298b46838f144c478418b87a209aa0c4c57d0bc9039e0c582bf073102fe3cf87ab11621c7c32285df072501be19d82b511020f32036c2270bf100ee037803b062e10cc036866f017e243c20581f1040502fe423831700da00ec5a487c9017e0dbc05c86530672086c1778241105902fe423845906de02e43298613067226141778aa50dea1bf40738875116206440c486d1038e191421a853907a901b601d806f0ac20c5c1148437048e01b405c891d06de0bbc4308845100a1c6432b876680db10dc33284e108661f3c32b80bf06de20542e88bab0f761efc591806c848f0c1c47e41c386de070a114c44106de21144238613067227543dc871f0dfe1c2429a41bd85da06f417d420381560f24234889304520fba0bbc2470a5501be037884282cf078440240f98b6a2e32037c31701f200ec0b38b49086e10cc037882d0253159c332820280df14242a383af0f92116405c874f0e060dbc552812905f201bc0f181d3041a1a0c4ad8575007e25ca0b3c0f904ca0c5c01d8167086e19940bb881505361bd44588a13108905de18b85d1108a1f7c1b7865702ed059e21b866509c209fc0cf88330cae0dbc05f817702cd099618b80f9086e151c1d782650e9e1c5c38187790a12211440889c702522a0415f820b03c62a5a132c265062d09fe21b866509c21f3c32b80bf06de20540bb85e084cb10dc33284e1108a195c05f836f102a05dc2e887de840711a420f83ef07be2434593417d8ad6238a07cc843108e03e401d817d0bb6085c101424190c21f7c38c85a48407184c32980b904060ce43a787170e061ec41b7873915020e54322827f01b20b0a101c3390ca61f2c0f0898c82fb0c5c01d8b490f9103e6422838b01f2203c40a817d05361bd44588a1282fb0c5c27080be81f3110407c885102fa0dbc05c81c38672184c4ea8aab0f6105f619c8613062e13841b789d50f721ec438f87090f420e4c1ca833d057e0aac0ca814d150103e642380f908820ce42c489bf0d9503e6220803b062e138407c83070fa2184c2c4833906de093437c857081f3110401d8317071603e43e8846d059220341b7817d0fb205dc3f3417d812a2e740d3834b0212012429e800c82ef02ec08a87510f7227542fe861b0c3a0bbc430871907260e5415f82ab02ee230c1d984a30885045638f86ff02f903e62208339013317242c486130d961e7c458836f0c8901b65588766807700ec3f9404f869a2e3412085ab0ba618e201dc5c7062e199401d8469071601b42af8099083e188c5d885ad0ab60f8c2f885f9009e099414882e28133144c18b8665086e080a036c317007610cc03680f90c4501b62e3831700da20541b4843701fa076c40b86e480db2e7c33285d1086e03f403680990faa1f945c68657057615f4500409983b602ec17586fb10da02644058b8d0afa276a04cc1db01760bac430871905762042036c2ad00da1f9432b809880db075421b80bb05d61bec34b806c81fb2a74427406d83aa0ab4441403b862e171c219843700da00ec2488a9d106500ee03683170b8e10dc01d86651062076c0fd88610e320e3c4198599102a070c3ed80fd10020d5c47940fd862e10dc41881db03f61bd41f3861f06d20c3c18880b9022a08dc0bc818b0d561b1c07e850912c5070e18b85c7086e00ec036883103b607ec37a83e70b32205430f8369061e0c444308719071e1bec43680b90c4a0604086853311ee0a9c15c868f0f06076c52885090386147c2b9859e8b3301b418b85c7007620c40ed843703f6218438c838f1066199431285d10fb606042998b19069a2002299c06d062e171c01d883103b610dc0fd86fb0d2e02e4156811513da18fc0ed80b914a227c21c7c4370cca195c15d8a331236059e40a85d10fb501b618b85c7086e00ec05c86650866116423e8043071e12444b981810fc613040b3803b062e171c21b80b900861164332847d071e10cc248853312e605cc070862503021f8c260806d144a153c2e645338ba20e443f1834d144a2ba21c7c04308b210dc05c80e10cca189421985330bce205430f829b06d225cc37a86fd0df605cc0c083e70d7e1a5c2cc831101da130404e806d0a9e17341c782230da608142ba45e78ba22eac2f387e5150a1f522f3c04308b224cc57486c103aa1c644058657115d14ce219892b0cae244429985e7144917be1918a8c8b3324dc3f2450d95462002120c4bd0b7e18ea01dc3170b8e10cc01d85db09220902285c36f1541090621b866506de216c381885d111e0bb4177830d144a02ec50f82410fc512463328ab8872318dc31c8b890b46) (ReplayFast.packedGroup 6 0x1f8a0bccadf115e124c38b81990e75052e38f8653024b0c3458e41158976215a00ac3c9002a0dbc0c8804f022a04940be814b102a05e45d88323105a210432c861f038505e64228325108228d44548a128297052c3318bb113f207cc1918489098612c40ca89e302fa20b41ca871d0eca21041f884f709f625fc2b7820d081d052e1f2814b058a07bc24583c1041212c41f8414b871620b44208845168a063c20a854b038d049600a81150ac20f241b781910716199422f8125097224745458865117611242dc8527029620541ac813b0a06141c26a84290126025c11781fd059a0b0a0a5c125059a15845458323123a0494270838b105a21141b38b45029621e208ac3c906de0644027811502f220540ca861f02fa20b419281c38386048c420818f146a1c5438c887507ce22c436083111406191c594847b12fe0044105829682f305e433181f3038706140cac659108106160e187de82f3210c416884507ca15444208415042617242058805032a1f7c11484c70c7a15f42d58b6907e2135455e411587920f540c840fd908a199442184371426275c08a83650f720afc15581e303a605e4572409d90860d9c15a87de802b0dbc0c8804f002a061440a87f301fa05f415688410cb220b45d883230086187c420818f146a2b6c38a871907ce22c436083110c8e280c58d8b2908f6027405886c503fe25fa156c3e5108a0c9c41640fd830a0ab41e38a8b064624dc332851301f90f1e01d838b0316204c49b42ad824a12420c2c7f307de20b40c2817d00860f1c3318bb103e62eac19189e3082219643f082ad100d10464f183950e321b0407880b10fbd0f1e422818507ca0c9e15d85571082063c20a81c78b92226a0c2c6650ba212e443285ef175627e40e388330fb6200432b8184838f071c166c65710890ab605881d51295071e2be85130c4a0ab451581c7030b07540c242ad8aae0aec1c9871b0d660f1a00dc5a707e100561b78191009e006c40a882d0fe60b34021841102fa0c9c32c884903b610d457482ad00290c9e20c818f13c6105c1938806883322cc38b885d0832210a21ac1db0aaa27dc20c4411807620dc22f84b9082110660ed86e48823210c0ed8555064a0e42166c2cd0fe50e661f2884b1182063c48042cd9732210a0c5c03b1079006e1e483d50316198c0f9801b0fde20c441787db03b619641cc401b87920f540c5866303e6278c0be82cd0cb21fd442487e10036010c0ed83cd8162252a166c3c907aa062c33181f313c60b341e687d308170cdc0588ace859b198c0f982cd0c6e0e5e31c85a310d50b360218323069a0e544d48719030a1b7c3f182cd0329062e1e483d502fa0e5c4f783e503161fbc41887db03b60e621f2c6590cae212a0c5c18b11821f941ccc33703090e5e1e483d502fa20b432688450317102c3f9818b07ca131c31e857d12c2010c15d839912861c640ed8acd072e21221f2c0430576062c4f1839912861c6436080f105d20f92205c323069e0f943f943f98b5a27e430884470a510fbe01d838b0fe2000433284910ba22eac41e87dd1006195c0c082b981620ae215ac2b503c20a9a1f2c18b0576010c4f1839b10e61c640ed87330d8221240588b1a879b0f343fa43d58cca0f3622f8a7e86cf2014420834d15150ce62cd85870e81099e1b7818f0c26194c19c8395043a2b544c98acf0e2a078c2ca858501521cfa0a8c1e102a1057e10181e102bd066642e81988323211c027819110820dbc19c82668593194c1e2836682fb05f4416419986720b220c8c3c9009e117c27084330c26194c1b7819910ea22c417d89a501b2035c0c8847909b61aa43ab43c5830202c44fe436786d20ce430986530e2a1c5c1f388b110ba1e8418889a512ae09344b5815508f602a41b3430d8672194c38f86ff0e7a27ac164cb6f15c61b4a10ec36f13fe28d20e1c18101620cdc4f9415f82be1eaa0dec3390ca6060405889f2830b060405888e7072905f622d884082bf1bfc5b741518b2e1c8a0a5c8110e2a21d4540871b0d6622c432b85c90a96057c4ea86490bd214dc2fe8159082210640c240c98f721c2417c407d878a0324225402b80560032027c38b0f920ed41e4804f00fa0c1c2b0802d169223f442288470ac21844326861306de2be40cc41258972049203ec7c90792013c1c5802d00fa19943f98513028e03f2092c66513f103f61b7885b0e0621740de40998972215a03ec7c90792013c1c5802d0b761fec1b7885b028e1c0c429885d1462173c3ec82ec809f0f241c587c9076a00b404c804f10a201f43fb830702a101f63e483c9009e0e2c016809910a219941b7843709c20ed454e885b01fa1c0c42e86d702fa205430f8311061e01f42da886480fb216c38386970e062174103880913520ab443d823705d608740a5812500f906f61868a1f10c905f61648865069a168c4d489b905d6029c560404f81321f241e4838b005a0ed40278307108e054633284b902f9045630f836f05da240437a8173146d013e04c87c907920e2c01683b50a1204540a887f90ff619bc21b84b9009e219431c85b30b6a168c1f88359018e2b02027c4b9009e289443282ed0afa1bec4368b010a4105461c5802d076a0dbc5508337086e29ec3f3411587161f2404c802d09c2195c10981470ff61fa421b866506de013c40a8a130f72))))) (q (q (q (ReplayFast.packedGroup 6 0xbb215ac34705aa06a4586825905690b561d182cf075102f61a080bc859f0b8412c4255860a0952038c34300e10b36180827e827715a416f83a107520b3446c813b04650b360b0808f07b60eb20bcc36d028501ae58681c3048604c4138404f82f2013c05a806a8593131c2d6866b06aa18ea162c30508ce184215fc45b00860f3215dc617091a189a087c3330c0d027e43a81650d121a0c087809e82eb03640ba80ea857301cc0488b6a856b0b3c1d042ad89321dc2155c34b038605120cac66703290a9e01783d6853316242a88518852f060c1e6428d901e249c04a8b9d069602540a4814300ca046c00642838c3e0b6a13fc3a9074206b412c42678c3e0c44134810d021e1e520ddc85b0dee25aa081c1bb108a093441b401f803e040a12ac56511d50936338830508ce18442ac8565049a008c053884304aa06cc3f981f315421f6c19f880084ab095441a81f30ff5095612a87d303e61f6a12ac34315421fca011cb4f089e001c011424d818e06945ca41bb871620dc59f81ba84630d0c13241bb88ce0c143088567108906ce1a98b78813706cc00c837900222e1c1348645013606ec3d140dd81420372117ca2d0ffd08a62e582050a8101060208227857a088a00dc635003614943198448843f187c3c0421d83aa087a000c6650001085628483af0aaa24bc40d40bd8ca202f2109c54f0ab9082623184691695080e048807508462cb20f9c9590df621b434b855503b6142429f881b07a6147a0f2c0a30635008e011810483a302543df41c783aa081c4cf87ac82ab0df418881550c8d070e1a58b0d04860e0a0dec4570cb906ce1bd830f050619120ccc26b0bba220a00dc6390c6e2e24258801a832b199401641918df621b45af418f81462dca0c5c9590dea062643e8602830b21d40c0c20705f905f6321864904fa2b120bcc61515e5059e011828c82b3056417d41138462044c116415f92d622244ab404f85de02a4027414b84aa0c3a0a3c1e3162104ee14c8214827328b44e485a3101504a631385fb1279049640085bf0a19045651789b90b46213a07ec42d087d03de4d383f081cf126409540db829e03da05fc93f0fe502be05b833c813b08e4134406f956e14aa035c1df05d5013e34181d10f5900ee17c82fb041a082c4ad401580d60f240c8804f00de19641b780150cc622f40c24015908a0dbc0378659009e063c0c88625002a0f24231803b030a131c2268add014e04e45d4406f80d60f240c88a8b108101b642e8178807700542e3806d08c60e2c02780e1061210e401d87f300420dbc5cf83e5009e10cc037818f013a0e644608799102a2c9440583370fca131c04a8adc813b00541e8804f05761a7438a87170e321c6c458868b0dbe1acc42189d503b628ec50281e480df0f94027884b0a5e21241098a0103b6201c2be8ba1054e20543f084c70f2d01b616a803b8b8e01ac545803a80ab11241dd83f08077005402780e10c4600ec0a3818a8043118c2af83bf07c20f7c0498055004223ea035c09d00d60054027806f05aa01b442086590646210c1b78185043a0d5c0b3406d88c615ac05f806c80df027400a804f01c20e2c0378463015e157c4bb80bf8c62215a057c09d017e1fcc32c804f031e02bc20c8814815f19640c7834d069e02ba05fc06b06461fd42858848815f201415c87de807700ec3f8409d908e00540378653009e01ac191809d015e21043d5818f0e3e229204ec06f0866013c035884104ce210a04cc02f0d1627741f0407184ca02c44c6406f80d60b52036c3bf0e621842035c015009e038401d806b0cca01bc038855f0132257c41e841f0c4616b4036890e80e301bc00a846900d6199401d8071013a12e445d80bf0276297c42240bf802a013c070838b108a107c11381b2813b04a441e407180de0054234806b0076013c19180e10c462e7c460883d109e12e41c8406f802a01ac01d806f013220da037c6570bb60054234806b009e01bc25c807101fa2052038c65709c20d3c04e406f8cae01ac01d804f071620ec06d82130fba200c1e2834d102901ae00a83c900de01ac2b5814b100a07bc47d406f908e0c8c1c5806f00e220541ae836f0ca6013c00a82c90b4a2112038c36f009e0c8c421811504060784530406f8ca6013c191838b00de20541ad836f05921a54129839301ce0aac42180bf00e21ba205fc6130ca616244a6879f017e0f9c458815f117d01be329836f00de0456329880506960612035c04f002a03843118845002a01ac2af804f01c20f243118441024a1fec08a82bb002a0efc191804f0fce22bc153871b039617242a686b3031214c2092c3c9002a01ac02780e10c46110419180af0f3e22c447c8369102a00541e4804f01c2188c220806b064602bc3d581250dfe052c3f4834b0fa605e605882ee82970e2c129811506c1049638f804f06460492057c9ab0912215a035c015009e0384311806b10a62bec3fc406b802a013c0708623064601ac42880af0ff501ae220804f06460e2c309806b102a0d6c1b4825302961fdc39a82c9129a1a541c980e70f3e02fc15586a707ce22c445f88ef02bf09a432281d31471052e1648a3280d70c8c0a587f700d61f4c1a5815f0fd101ae309894d0f561bfc38f8181037a0e6c5648373057e01aa0a5c323071e052c3d5824d04fe163c40481790696) (ReplayFast.packedGroup 6 0x4840a5434f86060d3a00dc40f0035171e2be8591045b08b440245c5892e189a2ddc2d9100916d602182148707130c1c145ab921220122d2c3451009167e17b822703ba256a234c6130f4a1e2c3d986270bc6190c2448468833b01cc0ce816d003d166e2be858d0b332e3440245878ce225d22bdc3a3075226bc0b5828f00f110662028418821f0de408745798afa163431b857586a620122b8c509075e0ecc2e2456f8a8a16241c987a511ba15bc5af88048adf0e2c129858907261e9c359879f11620f9c197821702aa286c27dc5c9010d13e627c84fa8ad3135c55f44f988ea13e22aec42f085a219a142c289050901562318054804b0094067455b906e2084333892886b3105414842cb85960d620bdc4e50bc505760bd838102b9155e22181af02110cee24f877082bb036419d84d902b90cde09c863a80330cdc17040138026006411040878bca021c2f1441983560ea21fbca29147d068620c83a30742068437343f387ee0fcc1eb45558bca178c13e8087810e25421e0c3ef078102b62538343092602b456f873a8a8f15344d64541840e1b3c43f89c68a7f1e6c5368a5687f70fec230453d86062dd229cc40f13c1043e327810e813b017c02e809c89570fbc29a84ab074d05462a381508a6f078417a453583620fbc1d3410f9232043a299c5f70bf215e41a6452f874e0e840d5835e8a4f160c4614411835e104408445258a12151c5ad45218ca20c3228fc46f1059143649c87e68a170cac4a345078d86045a282c32f0fa113d61808258872b1b4c34441d18fca202c1ca8818810b02144d984f681971f043dd81d101950b2e1658912810b021427b439786921f1c3e7866b072e209a11bc23b046e230a042c08509e912fe20c81af074d0dd63438374857b165c15e437383b202d4178426f81b21a244ad872506e508b61688561060607bc1378293045908ae20284be81170d1418482d113120964045808f04da0a4c11541338266070a094c65b02510cce22b8497017206dc3a6895c8253115c24b80b903b616240948333036d140e1a081bc83bb07743eb42bd83c222fa113c03d044d0896207863480670af4019822488d3135420684688633096418c438583360e141d24501887218d227ec5c914e2277a20fc56b048e184213ac27504de022c0fc43d987b22aea101c41f07be0f8c101857a89c30d1c0d583a485a7233416944c18ca2130226ec1db099f081c4e988cb05f1133630c888c8997005440f44c18686127c34844bf868a0c241d081b104b10ec605883b0897b1cac3ac40478e42011a25dc5290a560eac0e5891f088912e632a8ab48003199c00043f588b202ec32a841507ea0ab225bcb87102912be3ee829b0f750b9603b82e487630ac40ea83b106dd028e0518a6900c60962256c5cb054a17a2255c1a100f1128e21081b108d910fe20e843f08d1110631c838f88ba11041c784de8783103c31c42578a92095a094c5890251055630f815487370d0c1cd41518682054200dc667003508a62a682288083155c020430186020f0212ac67104a912462598abc836b13840da448f89c21332245c4e1099511c62708470884f1384213442b89c210aa23dc4e109b911e627084ce88db1414420446b8a062102234c501108111862838840836306c442041a18342210222fc4af108111762568840889f12ac42041af835e2102221c46b10811096212884088431084420441f883e2102220c4fd1081107620e8840887f12dc420443b897e210221cc4bd108110de25d8840834f069c42044358982210220cc6751081105e337884088231184420440f89722102205c46d1081101633988408803117c42041ab835621021ffc66510810fbe336884087cb117442043db88122a42123c469108100b62b5824700590f56370821c81b7036c59a4223868a088a1e9c5890aa6076c45f418f831e2a1c4b843cd868a0b1c13643c990ea2e1a0bcc11b02f10f1e2c48ae0878b0c0c1d4409b865e18644b5815f0d221e7c43a83e71162026a1e0c1ad08750eb63c6821c873702ec252898686731a3c0cb833906c90e661a08afe872b0b1c4a9826102320aaa1c9c32f10bd0e4634982f2871f05bc1d14267833a1b9a04ec09d04cd0e0e335898a85fb096418d42cd86920b32173c33f16a90876158821c82af0cb4179401b88ce006c162407f840e0bf442d815711060b4c13e807f05cd095e10385090172272c178853f1342036437a86fb079e21f434b872d162a0b4c01e868e84470c2413f819d12a5048611082570445002e0058245012a04821bec40508121122132c343016209921bdc04314d5099e198826686e70f3c510436f867e0ffa1b6c4d9143a13da1b4c0b115290d9e05889a2809f184c0274365894a02ec1a182f30dfa218444387a512ba18b20c8c191112903f624780fc86c30cb45da435d880210a21adc0b51505013e1a0804e86b30c041a4827f07460b7412c434f8ac21842087c619021d0d3614e85d8867b0d042c88ae08147052405182aa866f187c04d41298f521dcc0944333910e2572193c35316e10c962708676861b125c3b7402d91a200b20a3c6891186051c5054135869218e2051c0cd025e028c08c8135019e254c01389bd074904be09781c286130ea41d182d704b10bee1a489d0832b0d340ca863884cb222c13242e1865e)) (q (ReplayFast.packedGroup 6 0x115c0c1849905ce0cfc4a58aab0dfa00bc35d84ff06d2039c096815300be01743f9869f05be09dc59841038006040c3e441c780061f22081c103002a20840e3858708c6095c41b41c7905a040e00a88210ce2076c08181ad0fbe060c15f832d102a03e442341ad802a208433882b5102a0de4267410388fa076c423855b0fbe01360c1833f057d000e0c480030ab219c412a82c51572211c08182a1000615643388255060a184420580ab009a0b142e7882d0fe6153c0e3410380060c142ac8671058a0954055806f0c22102c55c8103084e01d403981ad05b211ec1c482d5056a0c4c23c84870b5d040e00185590ce209541828611081602ac162806f0b42173c55c88370a6617dc0b981a5069a0acc1d087df064602ec1af83210216039c27f87a901f708c4423404d85be172c29985f7122603ec06840038006159c1838015104219c412a853d05be102c08182d912260b7c5988533009a109c1f6834d1701040e00186710a7a102c16f82550ace0c1c08183a701f603442e64103800619c429e840b05be09542b38307053a1732001c00304aa0622001c0030ce20622001c4bf0312000c10a88150482210c42383050bb60cbc05e85bb07520694081424190860c8c10a88150006062425f85db108e02f45a8810386f21944081830d0f561e9437f8031111e1fbc49c87d2842b000c0c48305097e0ad41118215106e090413382cf04fd090619189970482214432884970d21090612087ef0ff61f4c22a859706c9090644786fd110e02f42868834842b062418282230006119c162824d0a860d8c0118267014e0c8c4cb82f30df621b442185090a36165c423400383120c14001824d06c60de440a834904cd000e4218189106e1fcc41681db060a09040f9821501aa029c00144bf8312102c18281af0c2217b425f83a906c6093431d8425135e11b423082b50692120443184d1069a17d231dc305081618442f684bf035e18ec00f80df0c7b001c02c80a08c7701cc0b5801e8bdb06bc37385ed033a11b2133c3a304ce09fa319c1cf0bcd00ae2ac82290bce00ac29446319542210a009c549002518be2ac85670fed000e05d802f00061f7a12bc1db04ad0b6618282d88c47184c42345338a660e9a30bc81d0cce20d230ac5a902de1442307c2470b0d182e3278a4e86a30d444024607920e20121a9c35310091196232880484a30944402444388862012097c12f10090aa615488048437086c40241eb83d62012297c60f1009094e129852e86d70dac402422b84562012045c08b100903e607c880484eb09d440242e584a60b920c7c18f1009028e05188048447088c402400b801620120bcc17910090c9e1938804832b0654402406b80d62012184c30910090aae15588048bd7094c2f546038d4620120d9c1b3100917ee36688048227044c40245f192e220122f7cb73100905de0bb88048bcf22444024095812a20121e1c3c31009178651688048bbf26d440245dd8c1620122ecc7551009047e129811e8ba7262440245d195ae20122e7cb03100916fe54388048b7b227440245b18eb620122d4c953100916564e78804858f0b1c4024585932220122bbc8d310091576496880480c7018c402425f84be2012130c2611009092612488048a2b16a4402426384c62012032c06510090916122880486af0d5c40242d185a22012034c25300d109ce139880484e309c4402406780ce2012279c5bd100913862df880483eb094c0fa435f84a60d7a0f6c1ed1009079e0f3880485af0b5c402434b86962012157c03d055d12361b184e086a30d4435144458c321294222875100621bfc3d2848d02ad128e05c84970ca2057a24dc40b08da11ac1fe8428891b123428a88ec891b00c43d2874703a6078c30c88ed05b616142ca855c859b0bec40a42cb802a208433382888487090c402428985960b32143c28705120be20acc15b02b109b6136880487ab211c4f2884286a7254c533422586a612341ea88048143041c05081088027081c13581db0efa1bfc38486e30026256203fc5ad0449004e009807e88cb090c232448d86460d4c44c880488a32ad40208b85136613ca16cc913074d02b63d080ac84a316fc1a9866b05b209444e7444386a60c9c54d43cd86aa2eb21a2c07500ee06d2170c9e9100908a62d88804816f02dc4ec8a09015e230a0e1c443094504ce2a685c9082a106c20984d914fa143c46b8b67045104be04a8133161a070c0978243023604c41e6802b08a10b4e22e83f085530b641a283a48437069c407828d012a117c21d821b001907ae1b1837916c60e82008c2e10136123443087a50dea0f9c43a86510c260de4197896b0726004424d8a44839f07ac4024189802a2082072c553040e062436d86f5044e0774154895b039e088407289588553062436d8207055215da04cc2d301321c0a1f1c56b08de259c02983bd07c610ac0d68b6d16ee0c021ddc4630ad6259c02983bb07c610ac0d68b6d01820c0210cc0b90432035c3a4432985620ca21d6c8350ab220cc2a18667040e20d432a85c9149e20541a4882715d615f415883ac83df07bc40245cd8bee2e042e5cb59084d119623280788a23102c083801f08da0f7430842138936290a100c37904d1052e288820112090486103854f0086187c1bc86f3099e1c0c38381cb0dae1a5c4bc8213100a) (q (ReplayFast.packedGroup 6 0x2bd40ed81cd03b21e7c3d587a50e061aec0ae80310f3628fc1bf83b8813716ec1a3806b0be6170c154407f8b7600f41a3867100061564114806b0bf20aa4051825907fa108c037403d800600ac02e8837102a027c01e807f0fa2125c328809b03aa1414348407f8ce20f3201ec8150056017441b802f0172115c01e807f053500f640a832b000600ac02e8837005e00f404f8b3d0ce20c9c5bd825107e1027e01787de807b0c8c01e87bb095e02e422b807f86f21bd437e874510ea0f9c35f888701ae03640b28b870f362824310878f092a02ba01ec32306aa2d4448188610f4a00f429087d0807b240c37a83e710ea059437e88870d7e02e422b83770f361a3c3bf8201047602da017c02b000620dc017803d00b600bc423405b8ca20d0c0de403d8fa2184c32886f8805f000c3e48003164620dc03f803d00fe00ac0c1883708ae000c0148123019a2c8c24c805d060619c418580f9069218e442a81f5132e0cfc1b7840905460a5c07f86fd091e1aec017803709fe221c239811f01d6016c095800d02a6045c0dc8680807b00ac0c18457093201740148303102a0cb414d898712fa1bd437e85ff006e00f427f8a55013e06cc4cb823903fe070203fc02b106e115c0018b23093219c42ac86070b5a0cfc25d405d80520c0c3f9402b80561594059805c805702ac0c485bb082e02fc2ac807f045218cc42385f9084a0344191832f068600ac40a87df02360bf2068c0d1015602fc2ac8229038e14ac0e582ed10ba1b744e9882c817f071c07e80b3017d03f605980fd14a2210a07ec0b30fe620b40c480ab0366105c42385bb038e210c0ed812d020610dc07e412d865e0d0c40a87df091a133a081c1db0a12100448a40ab831202cc055856500b902ae41680d1016602ac4cb81c7082e081c4e986db0dba21d434583d5017e12dc207813481a31fcc059c02906060622055c07f108e0d04055407f8ab2105c00a882100520c0c02e85ad13f201fc21c806e815700a400a882106061fcc2ac821700ba02ac416405d882e000c02e40ab86f6071a02ec247040500a600187c90206017400a882100521944055850902a203442d288150166127c058815e816702cc3ef40d1802a2084081805d01561424014865102a216ec33883a106c613743f980151042040c02e80ab0a1200a432881510b7619c41d4800301660e840b081b5011e01d42b38b3081670054410810300ba02ac28480290ca205442dd86710a260f4415a8b51102a0ea41d0832f03d62c3414e86310fe6159c2e640ab816618bc02e8029108602ac13287de8157005441086710c2200a408183d1000611c43f98015104219c4055810307a2000c16f874b0b9a172c2998b0d0352015c06840b38206010c02e8029002a20843388843016604b424f87df056a20541978a6a825b02cc014805d0ca20d040ea86908167040c02e80290bce072c03881ad0fbd00a600a88210ce202cc41b84010c2215644218015104202cc41b867102060f4420086110ab200a421b853d0fe603f63ef80ed816207ca014c44900520f2c1f5841d087e058c23040b380ba040c07680b30b2e0ebc05c81e101fa22dc2ff886f16ad03f63a886ff16ad02ce08180ed075e0054410845900ba16ec059822b0172205422287de81db03b4219810307a20054410867101fa173c42140fd825a040c07e813b002a208416f867101da04b408183d100ba1894001829b0dea21d43ef82b5096e094c0fe89af161208ca09dc37b0fe503f6076812d1086017408184330c260f4400a88210ce202ac037857d137e23b2076c10308b2017409680150a8615642b3813b0fee010c0d080b9132e252c0fd86fd0df61afc443869701da03f411082af029a081419c41a18206159c2ac813b0fee010c2a1845900ba04b42ed8015104219c42dd80b304561f8c05c8815094a0e6c555829b12e61334216872f0dea05cc1f9859d07ce0e9c2b9836304d104ee2b3854302061164096805d002a20841d7847d017204ec2dd80b304561f4c2228814827702e428483af0a6d04b602e8015104219c4191832f0342205412c81b105a9040e02e8015104220b42c38463106e040c3388651038e128c40a8b9b056a1f7a08ac49702bd02ce00a88210b762d4420c405d80ba040c4168847002a208433880b30a7a0454289805d0206000c3e48539036620dc0f085b50fe502ce08a805d0006100441b812d108e1f240598015104206cc0f085250eea1bfc173412d80ba100441b8115025a000c23e87c8825b211c3f9805d002a208416f87df06aa106208ac05d0206005441086711086156430884011572211a081c0150c1e208202ec05d0206211c4218015104219c42ac8ab913f22a4c2d6861106aa14a410483d88207211c00a88210ce2017408186110ab2210a081c05d025a040c2ed8015104219c4494800308c604542ca86350b5a28ac3e6804d1061045602e85db0962111c08a813a809b0754026413b8c1214a44214103802a208433887f70c5e0fe202ec10300ba211c41b87f3025b005441086710006159c29e82df08c624a41c185cb0a660d14275405d80ba211a02fc8d50a4a15f40e581e104e901760e38103002a20840d98015104201742198671000611c429e87f280bb005441083d10aca017400a88210b0e19c43f987df06aa04ea02ec1e10172) (ReplayFast.packedGroup 6 0x81c1d682b1156a1e1c43e88b10c1a087c320881513aa21541a482fb06c616e42d380f680370054410884707fe006c1a7884280370c140d788e107fe000c2b686070036008c06f80a10c7a00a403a8091135e12aa011c07702d60b94255401b835e007c0838075012212ac1d48349135d003e007884700b2144c00d83d1106e008c10b8015000615b403e8305104101f6233801511c2208202cc83708ce008c0018189060a016433388e10a86026405180870c0d006e41b84670046003c001807d03120c1400d883510a20efc2af86b50c220df41ef83e1012a101200dc30508ce000c33388e10a86026400d855f075902664278443010f081c056821d0f261b7203ec02301c2028c2e480128047008c41b406985a215d41d440238312003c0348847000621143338b890c7212c43f98289102a008c19383f080d3000c42280590aea0d2440a87f300470c142338667005a0d3c01180a70a16210a02cc847001f2e9c0078188808b056c043400f80d2028c327861300060c1420281af00b20114561819f069e2d3c06080c716da003c24d84d514221ec43d0862b09121124127846080b3016403484050146193c3f8819f069e20ac41d856f0a1220540a8802e80b301a40518217106e011620283050c22150c0d7864f0c26172402c807d07ba11842368489086e13540078045142101f60d7864f0aae028408380c701be003c0b6816b08d611b41d38489081a0a844d588b90bd1016620283050c2206bc001856d0dd601f40608059020e037c039819d0935016602c807301261184236844f09bd01f60d78411089a016422780730126137c2364069800601f441b884500d20c140c440698ca202cc03488430ca2184c0c487f3014a026450840698ca2005418380690c2202cc2b0882480fb01f441b40af86f2175a03ec003108a01f432880b281331ee43d88709013206043ef80d515ed01f63128003064a01a403e4095812610aa03ec3050ca2184c3128015167e1fcc42180a514221ec43da87a10d6602bc2c882310fbe2d4c06381a515ee042404a89ab091201f442b858500b102be30980bd151202bc1df882c814b0c142a685c90ca2184c05280b7017a1e7c3d3887d0d6604cc2f140bd8ca2189a05bc49f015e139427187df07560efc06980c7034a20b43c581090e1a0a9a052c3050ca218942c8858f0b022e1405282310fbe031c57b85b7012b031c1918b3d012a04bc0bc80df001a019449a40a58a9a17243cf87a710fa1acc09985e880d3000c32888450b9202cc03480a50b2202dc3cf88b1043e210c40a85a50b8d02de309862b046225ac19187df102a180c06384f4814b19443098627000621143d386b315120c1400183bb105901a61828489093e02bc45087df018e069457b8301020a037c052804902d605041a8840700d102ce2e486130b1214242a280b30a321dac46e88b10f4a1e2c321817b0c4d02ce05985450a1216242e48613075602bc313879f0f4e1ea4274887d11621acc3b2836d0a76190c4ea85690bc6294c1e784ed0e4a2c5a059c5090b12184c54487890d161e8414c8627075602be244849f0896031c3ef402f860600ba040c18d010203c2056c335067e02ae2ad87de8147000c422409f886e1f7a04dc343094a02ec1c8409986862174056407f83561f7a038c43906d501ae14385e504f609f417c40418b92193c3098207030a060453c82ff0db61e1c3cf87050a1e0e040208ab504261ecc5c2817c80bb16042e0404d839a256a018c85d0d161e841788b0f14ea189a017c2d1045500ae3bb8a8880130c0c2b08405083e0d3c20089550f0a00240b3402990aa0d2408f8a2e8023116c35e80f0801f0d04111843c80070624017800f0052000c26385948007211c0158651005e00a45a885bb0ce2003c001812300ba210c0ed8011102a04bc1c282a908f6096424880630a5e092418a83f1098a0aaa014c02b000600a405e8842805300bc00784330716156c423400380061f24338800f00520c0c0018021005e0b242ac805d005620b442386230ca2013403589d30db61b74458885d0f5a00c2035c1d50452027a026c0290606003c0018021105a01742ac802f059200ac42386510a9e081c021845b102a12dc090837905861c1c1d581bb09ca1ab41eb40318452026a017c7df0ce2003c01780290606000c010805d0056071c41689e7009a1aec30387a101f500be007843300ba00a418186710056000c2ed87df005e1f344db803108860e5c19f8815007b0de4550402f80ba00f410383d1005602c442181db0a1215244ac8071005e268437a86fb108e21f434b81b3162a0774157826e807b210c02e802b00061f2405889590dfa1afc498882c806313043e8402f801e01742b284630a12081c0c085490131003e01787df007a00ac41b81c700622154007807f00d6211a007c029106e00ac0e3845701720174338803d0062027c17886fd0d7e1e6c37a88750606003c035803d00622154423406b8ca2140a007c3470b7602541c2806b06a60d8c12c8a3f0b7a003c0fb409f868e072c0ea85bd0b76096403583a4806315f40188847007a0d1c33885b30b462dec1f84031906e00ac0e384570172017424b80310c26194402181b715ea08640e681d90e061aec33e879b07ed00c60158837092e071c22b80b900ba184c32881b70c4e)))) (q (q (ReplayFast.packedGroup 6 0xd5c3ef40e188761f7a06fc45f0fbd03560cd87de80c7018c3ef40d1827a1f7a032c0650fbd03360d487de818f131c3ef40c5868e1f7a061c3550fbd030606187de80cf019c3ef40bf898a1f7a05ec4c90fbd02de08e87de816704643ef40ad82621f7a055c11b0fbd00c60ed803080a70cc402940a58c9e11a204ec331013901b61a1806c80e30fbc03840a18a9a0ca204dc47d04ad02660e78176808f196c1094017802e011a04bc5bb03a102561a082bc8127115c15640918b56132a046c5a50611021e00a8b3a810b02341ae4083800620ca03ec249063901ee1a587de80ef02c405c80aa80e705243ef4061970e1d0c1b0405f8fbe2d440a1405d8a0e28a2029c25d04b6018411b404b80062e4a024c4b50fbd00b625987de80330cbc00c895680470b441cf400f861e0c4411f8111001d007e00187ce803700543f640018002028a007c3e90dd100163ef84350c71000600f8815000a00041ff801b001e008c0168189060a06bc2ba83a9071e15dc2bd82d10a2100b6007801b000a000400f8815004606241ff840b060a06bc2ba844108d5008e1ff80150a1602ec3ef8435124a208200fc00500020ffc007801b002a166c00f80230eea1bfc016820f0fbe02ec173402d8036078400784350fbe02ec19f82f280470784599401f87fe06542cc845d045e001e18282228003006c0078433000a001c30f88150c361874000859b003e076c16587f2803f19542e48545166604dc3b588dd10fa1e2c4a480d30826291a003c5c9002a001c3d887b50d161ac45af843300022084182857504d61fcc01685d305a220b402f83a8800f19542e48645002a10cc00080070b360de440a40078caa172432184d90c8a007c4ed8006803f1514284876b11ba21f43c58949050a2a2406983cf08361aba003c5c90a8a14245af8b330a32078c0e980070f0e1552009c27d0bc9001e2a2850910fa15c416d40058036003c00a80050caa211c30985890b8a1e7c3d287a710fa22c446e86b30a1215142e48b5f0d9e28444ea80d30bca1364142841b12a1001600d80150006102c0038829060a101430880050ff6144c07085c90ada0f440094005801e006c00a80071052008c18284050446205430f840b0c22150c0d7800305a2107c2bb83a9074e07ac41a85090b92126c1918b97075e13540b780bb0c9601e417a87b90f6209dc0f181d30e161a2c300820111aa15cc00240078046003c00d864f000e007c2028223102a15bc2028223102a0cbc327801b0b120e4c3cf83e71162055450d87a70d66102c30881af001e01243ef8b510aee10641d1857b0c2901262a185890c9e005404d81db09f5007e007801b0046001c327861308160054024801b078e1eac37f840b001e005444787ed0096014c02e81cb03ce07b4179800d0176007c050405d871a0a841c3404b80360f1c3d285890036003c46e801511aa2072024c7d9034e086c14680c50a461224084881d00920ebc1b887ec800f193c309840b002a0c1c18287ed0df20f4c3ef8323101e069c10d8065051a001c062893509120dc41d7881d0096037c08040238036211c1a081e115fd007e0d387de8037000c422801f0036008c42183b50cce102c30385c90562017428f84b9151e1e4202ec6670c0e0c8c19f863917122d9402ccaa90fbd008e00f800f00360ed42058623108e01641a0802280b3125c2e4865508a626ac3d387a90a3e1acc3b28a89097201744b440238816211c24b85c90caa0c14229801501c2008c3dc87b10f6e1ed437187a10eca1ac435983430b8a12842c082070bae0dfc2a38381010a11445b34023864619542298a1113aa135428f8847167a0d8c20a802306860e7c3ef82d7058e010406a8464803f006c421840b0006211432a800f076a0c1423784330b921fcc2b080f30c0a1e140e581ef00b20a2440a821f0656007c3dc810b0dfe0bcc05380bb0fbe06941aa8aad0bd50166205851f108e164434c401f8caa187c10f837906561c443dc401b8312006c0078003060a028c00f840511d6107c2a1855f0fee0164428820700e208940d783a30752110414782e5038601e2038c575064e01c4169863880b3028c182840511d6157c20f87f7035e016200fc00f0036028c42183050006157c46883e3108e195430987f30bae293c1b188150df21f7c0d283470ea60e7c15c834705fa0c6408c828b00f1006e00188450036007c4218073001e005440e8305035e10141a780590fdd01ce2e4864f0c26003c001854b00e6122425287df034e06241828405069e1184235840d09aa067426f8a7307d6164421482230aed01ce0c4864f0c26000c18281af080a0d3c03984d5033a284426f87b107d612043d084610c5610a404b824a80e710140d783050006126c236807301262b2a02cc64f0c26175c37c8a4f06c61f7c2698814803f0054410800f0036000c4228651060a20b42198b83092e184c00a85c90d3210542a585910b1e1604467884309b2135c28e86d500460164464801f0f3e1e9c45886b313aa17a413e8b850106254200fc3050ca2184c00a80e10c5608c4191819300f6171c00f87f301aa010202cc5c90c261d743af876311621e8435989d50c5617a41b183231245008e0b981a511921f7c3af87a10461006e423801b03120c1447080a31086199c1a786670c0e150c32a85c90fe6) (ReplayFast.packedGroup 6 0x199c0244013825e005c0198031002604fc01a857d06f2001432a884313be13f43dc841b0dfe1c241ad803a806b005c0a48033018e1572018c0c70599004e0028149002621140638594802f211c09780310716028c2e488430a8a162428480050ca2184c0038149006a01141e38627002e1e1c3c8878910fa22c434d868b138e27545088b3905ee138c27382e901d500c60978843006202f409a403796a6035406685a904b201e4121814104e100ce31280070292021c0488327011d007e5a98075073d003e0318258800f000c4228843000a10cc007806903b6195401984990176001c22b818305461de43af8093026613da003c03301760014219800f00d2210c2a981db000e20540ab86f50dfa1bec43e847f110e21b449c8a170e4e0f3c4a44007802a208400f86670292001c3e44033806600544108667029204e2019c00f108d007e007801980021f42007c0051086003c00180190252211200cc843001e001432886130002007c2c485c50f4a2374367400f8866004c002c019106e000400a8005104210140a4800f16a601fc00d87f30063000c42285411085009e03f808d16a600c41ce825900c604240938073062a009c136403180fe04c4017cb5300d616a2002c149002a20840078847080a2d4c002401b85a20f12007c00f0c26040c051400f90861f24007809b002a20840a4801b005e1fec2f0845d0221006e00a8821029200bc42a87fa801f20543e4832d05361bd437d83e710da000c422801b1086162c2bf832d0c3e05241bc806104020a04007401b86f2210c46a810c803306240008018801f06fc00740198032052400d804b07ca020c04f807f00621014230842100662054197803c80672d4c1858259012e0e92018c08300fe05245a9809f00960f941e8801b07160064421855301a20cbc40a80a5014e032c00c864f108616242a981db0c2610cc4ac803105c61bf437d88610d761b743d8886d0f4a282c5c8893d144e189c2ff81c9095211dc23a89a50702167c35283b7006600dc0cb80e88107028c00c88430aa6006c1a180d08097012c03f809f080a1004045404b8032210c025801b0686034400f80ed01050346421801903b6006c2c4864f171d006e0a4800300361f2400c8843017b076c09d80e50301006e42985750035022e22483fb14ed006e1f7840f155e0cda00cc0190036000404540a5820e0472045c0a3108600640a4808b0ff616243de80bd07ca101409f85090b920254052809f11ba2b4a05ec0190f7a052404587fb0146176c2028401012a021604f8b5300fe1184235808501f2121408b409590860d0c1b38889078d006600a814900322084423808b8aea0f0200cc82102920064197802f102900660a480a30c9e210c1e3879f0f561bfc017887511620f9c0a4801910290206121829e80eb025412c403588b6105442185510b12194430981490a121724544804514e629943c387910f12189c15d84d910fa0b6c34d868b09ce216459c82e901e1004e051800100d220dc42185890ca2184c3e485c508ae02e43cf87ab0f4a1e9c1998a4d006a22c434d88dd0d66145c1d9842d085e036c04088c5028e004c32240698fe6028c00088470caa005441083030292210c33385d300d20c9c0b9816100ea1f1c0488489011e03f4045894f0ec61acc2bc8a8881170054045408f817a016203ac01510420c0c0a486670ba601a40b085c90caa210c06880fd00ea0e24045859b082a0c5a045c3030292199c034808f00ea174c0b082d116620e242b588550222022c09240d18606052433380690ba60d8c2ba88430a8a142432a82d1028a033440a81f913be1ec434585df01a218e20a8c07904860c720a4c843014607841cc8149108e210c0518151067e06420a8c015029a20820a4c0a310860d640a4410d908614242e4861f07ce21f4458828306222524325842d021a0f3c25e84da829b101406180048293210c0f080a30caa163414885c91666068c20d84130ed60a9443e88b1129215a41e786550e4e1cb428e868f0c361364508414587520e840668258807b00f44214143880a102c48540f181e203ac01f80d70d5610c20a0c0ad063904fe2a28842805b00b41f8413d860a0c0c3de413b8a121c0c383868b0d2e1ac40cc893c82732d4c1938b8900b218e208dc0d5023504de3288392809303cc31b8639009204e209ac00310a5049e0848a0f00e5042e03f80c50749017e197861910ba1b5c3d08957062218b4053810b024e122402f413180fe2d4c1d2412f80021f22096c9bf0fe104ae03380f882471014181841e80f701ec18d407d8b520fc4059807c8243115c29f406b816601aa08ec0f700e602ac08e411980f601fc1d281190b51022e2ba808b04c6120a077c8c310ce035c077411f817e019c039411d80ca003208dc0cd00f1046603d80b30635045e0b484de82230bec410410980c603e204ac06300e501ae07c8261063901461f083df00a210aa00bc5890c52189c02382bb0726151404a85090bc6106c27784f100d61ae43b58b390a320ba400b80f080d715142f2850910ea21f40358b2b0582082c37888ef047a1472022c5c90f3e1e9c43e88b10d662164508804513a9041e03d8245001602dc18f41058ca206f2081c64f0df1040605585ee81fb048c0da40fb827e1f7a07cc1450fbd03de0a187de81e7)) (q (ReplayFast.packedGroup 6 0x1f2005c0a30c9e00242028b5300fe006c00187f10172009440a802701c2037c1f8806300160404124800d0132019413940038f92000c00484050802003c03880a3006e211a007c007010900263e480090146003c00a801100f620da008c655082a152c0088021108d00462e48613002500263e480a3001e0054021884708b6152c20a86550b92184c022802f0012004402280170c26116c2a5865500820b8c06b802d0d721b6c37a879b13a60dcc02640178c26116c2a584150caa172402082e301b200c42878581005622aa008c61308b6105432a85c90fe202e424b8699119e160426c84d70a3a004446b8a19145208340644011831a00fc008400996a60254004857d102a0cbc532400f8146005400387c5000e20ac05c86550716005c281800f106a185c00c4017800e20ac05c8655008620d4309805b022a205400487ef040e048417185d707021a3c344872d079e151c3be87790e120a8c0e286d2802b000c0038845003e005c416833f002a1f2200bc01f0006211432a80550f92116c011885d0f42013c42380c3002d007e0038003108a195400f882d082a1f2422d802f108e010e3338096803f000c422865516a6023c423861300aa152c3e4845b00862cf400f80090fe6175c17180410702035c022802d0d721b6c3cd839513a500b610385c910fa00b428788aa808b184c023858f0f4e1acc544402d8caa183402c8b8503b22682004cb5300660c0c168809f0012026c1cf82350526022412c401f811e2d4c4238043167a152c30986550b92029c05a80a905d2007c3f989d30db61b7443e88b10f4222ac2b4804712c9007e5a9803306060b4404f8009008a007c03c802c8087116c2a584150c2619542e48a650afa16042c780950fe6010c10385d705c601041c0803105de25cc37a818d11ae1832018c0d70caa02d407180590d721b6c3ae84f90061016632a85c910fa22c40a5856910cd0156003882c80a30b744d78534806f193c01b4025804a0a5201bc61306ce0d0c37a886110ea22c43d28a1102b200da022c07500d6047c060800c806f124c56f84a706e900d60bf8a40805f01b43af833a8047152c32a875f0f121ec42e48569082a2a242f484ad0b26160c15b8ac71186235c0a78ad0802b152c20a86550b92060c058845b0e26197c4b986f50dfa1bec06c803f11621d943598569093a034c2568526802716441a08a648013027c08d8045015a17ea003c0090cce025c00388d100261f240a680b1014600540ea82b10a9a2a9a00ac01302461fca009c0090cce001c46880130146005404b80230f922c8c0074023801200863338019818618e40458b8900b10056003800911a2004c41b400f8932060c22b86550b920cfc0418aab01fe261c32f86fd0ebe1ec42fe842d01b213fc0c3821f001e2752004c009002a001c09181430042211c30980a30c9e1be441b40158002211c0048013068620dc08287c8802700842318015000e000c028899b0891003e02e80e6801300040048847000e091c202812300421844051864f001e0d042c880a10d9604b409e400f880a048c05187f30c9e184c30585d7102a0d8c08c4009908e002400780a50f92140c41b400f800e000c00a8463004201441f583ed017e0152004c8470012046c0098b53014a000c00787f3005e205401b80450486018c05b80ad012617541088018801f03542d48b53000e0c0c04f8095022615f40fe829304da02b40228815026e0f243cf40098046029400483630c26175c0514009814a004c011802f102a003c004402f86f206ec24b88368013004c5a980070012266c4d3848a8013004c5a98007005e021c0048069019e16c4055812a80130794004402f81ee01cc05580b700ca0244006400f8c26004c5a980a5000e028c201800f015e2052007cb530b5200bc059800f063a037412f8171090200d2011c0a50146008c3f9400f96a603ec00780670915008e3098b53000e0c0c04f8095004609e42be836304b2275440a805f0f61004e0038003002a118c010801300a1008e1818022804b1cdc4ab4009816e0314004802501ed011606280ba8033033406a811b04b216a40404013813e004c022801880d301d41f8403d807a1402025c04b00d1020e19f8bb4805f0b5c12c802e80f70cfc1fa400f96a602dc03d800f01f500d6041848a8033006401a40bb819a035412c8150811f031c079808e814b194432a8134811302241364009818a02dc07c400580120012014c0290009027e0f780048137174400240998b7e001204bc60700090256116800481271764002409181320012047c2e1000902361a7800481172d940024087831e0012041c3db000901e62f8800480df01bc00240218042001203ac3c3000901ae2ee800480d314b400240638a2a0012030c5a70009012e0f48004809307c4002404589e6001201ec5b9000900d62988004806715840024019877a001200ac3bf0009004e2b18004800f157c002c007106e06240a48001002a006400980051086076c26081350fa202c40c540158312052400a80198cce15d4557832707e206240a484e10986157200ac8430146151400286550a12005400981490066006430982310b120112019c0a3002602544234031918603bc0ff82268027004c0c44017818e2742009c005002e00d432a80130066293c01840358292) (q (ReplayFast.packedGroup 3 0x1afc01a8007102a0de401d809d03be00e400e4007880a00f41a482fb01160b4a002c007001e002402a80030016211c202808d08a6053419f838b00ee00140e582eb0dea1bf435f803510ea1bec376803d006601bc030857d0092012c1818175001a0fc40148473102a014425b805300ae03d2007c0a300aa000c004800b108e05341d88405080202343f9400b80060154051854b0012184c32783410b220cf40eb879f0f560a8445886ff13aa0d8c1b384050216043c40a40038f92002403888470146000c004803680071f240048071108e002c051864f0c2600242028b530006182c2eb881506c6009c09880e101be) (ReplayFast.packedGroup 1 0xc480010f92003c0518055000600240058847029a0ec41c58077000a1fc422c80830dea1bf437d887507ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h27 h28 h43 h58 h90 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u51 := (R (R (R Z4142 u43 43) u107 107) u115 115)
  have u63 := (R (R (R Z4146 u43 43) u107 107) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4005,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u51 Z921 51),(R u101 Z1935 101),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨(R u7 Z341 7),(R u7 Z1141 7),(R u101 Z2304 101),Z3321⟩,⟨Z594,Z1437,Z2482,Z3572⟩,⟨Z770,(R u63 (R u27 Z1572 27) 63),Z2755,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4071 u43 43) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z994 u28 28),Z2055,(R u57 Z3123 57)⟩,⟨(R u65 Z415 65),Z1182,Z2346,Z3352⟩,⟨(R Z647 u69 69),(R (R Z1499 u89 89) u125 125),(R Z2566 u58 58),Z3620⟩,⟨Z794,Z1654,Z2780,Z3874⟩⟩,⟨⟨⟨Z160,(R (R Z4140 u43 43) u107 107),Z160,Z160⟩,(R Z1049 u5 5),(R Z2141 u58 58),(R u63 Z3225 63)⟩,⟨Z470,Z1203,Z2371,Z3439⟩,⟨Z700,(R u26 Z1518 26),(R (R u51 Z2619 51) u59 59),Z3670⟩,⟨(R Z833 u25 25),Z1755,Z2802,Z3944⟩⟩,⟨⟨Z267,Z1105,Z2262,Z3284⟩,⟨Z546,Z1228,Z2435,Z3512⟩,⟨(R u71 Z739 71),(R Z1552 u90 90),(R u124 Z2688 124),Z3760⟩,⟨(R u26 Z882 26),(R Z1868 u99 99),Z2869,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z928 27),(R u101 Z1939 101),(R u124 (R u123 Z3086 123) 124)⟩,⟨(R u71 Z361 71),(R u7 Z1149 7),Z2329,Z3325⟩,⟨Z598,(R (R Z1441 u90 90) u91 91),(R u57 (R u51 Z2490 51) 57),Z3579⟩,⟨Z774,(R (R Z1605 u91 91) u127 127),Z2764,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4077,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1010,(R Z2060 u103 103),(R Z3180 u58 58)⟩,⟨(R u26 Z443 26),Z1189,Z2351,Z3385⟩,⟨Z673,Z1503,(R (R Z2588 u113 113) u122 122),Z3645⟩,⟨Z798,Z1658,Z2786,Z3878⟩⟩,⟨⟨⟨Z181,Z4147,Z181,Z181⟩,Z1058,(R (R Z2164 u105 105) u122 122),(R u63 (R Z3236 u59 59) 63)⟩,⟨Z481,Z1212,Z2375,Z3449⟩,⟨Z704,Z1530,(R u51 Z2651 51),Z3708⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1760 u97 97),(R u63 (R u51 Z2811 51) 63),(R (R Z3952 u43 43) u107 107)⟩⟩,⟨⟨(R Z296 u69 69),Z1120,(R u124 Z2266 124),Z3304⟩,⟨(R Z567 u28 28),(R u26 Z1305 26),Z2440,Z3524⟩,⟨(R u71 Z746 71),(R u63 Z1557 63),Z2692,Z3764⟩,⟨Z894,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2884,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4053,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z967 u67 67) u91 91) u115 115),Z2023,(R u124 (R Z3104 u122 122) 124)⟩,⟨(R u71 Z366 71),(R u71 Z1165 71),Z2336,Z3331⟩,⟨Z609,(R Z1470 u25 25),(R u57 (R u51 Z2503 51) 57),Z3596⟩,⟨Z778,(R Z1627 u28 28),Z2768,Z3832⟩⟩,⟨⟨⟨Z152,Z4108,Z152,Z152⟩,Z1020,(R (R Z2086 u33 33) u43 43),Z3200⟩,⟨(R u26 Z452 26),Z1195,Z2361,Z3401⟩,⟨Z680,Z1508,(R Z2593 u122 122),Z3654⟩,⟨Z804,Z1727,Z2792,Z3882⟩⟩,⟨⟨⟨Z186,Z4156,Z186,Z186⟩,(R Z1075 u69 69),(R (R Z2168 u105 105) u122 122),(R u63 Z3267 63)⟩,⟨(R Z491 u90 90),Z1219,Z2380,Z3467⟩,⟨(R u7 Z714 7),Z1540,Z2659,Z3715⟩,⟨(R u26 Z869 26),Z1818,(R u63 Z2821 63),Z3958⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1126,(R Z2271 u107 107),(R u124 Z3308 124)⟩,⟨(R Z572 u28 28),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2450,Z3546⟩,⟨Z754,(R u63 Z1562 63),(R u37 Z2703 37),Z3780⟩,⟨Z906,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2906,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4061,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,Z2030,(R u57 Z3112 57)⟩,⟨Z386,(R u71 Z1172 71),Z2342,Z3337⟩,⟨Z628,(R (R Z1495 u89 89) u125 125),(R Z2562 u58 58),Z3616⟩,⟨Z785,(R Z1631 u28 28),Z2772,Z3861⟩⟩,⟨⟨⟨Z156,Z4133,Z156,Z156⟩,Z1028,Z2126,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u26 Z456 26),Z1199,Z2367,Z3432⟩,⟨Z687,(R u26 Z1513 26),(R u51 Z2613 51),Z3663⟩,⟨Z811,(R Z1735 u33 33),Z2796,Z3886⟩⟩,⟨⟨(R Z190 u67 67),Z1097,Z2238,(R u63 Z3274 63)⟩,⟨(R u27 Z499 27),Z1223,(R u63 Z2392 63),Z3488⟩,⟨(R u7 Z723 7),(R Z1547 u90 90),(R u124 Z2684 124),Z3754⟩,⟨(R u26 Z878 26),Z1855,(R (R (R Z2858 u103 103) u115 115) u127 127),Z3965⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1132 7),(R u37 Z2287 37),Z3317⟩,⟨Z589,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2460,Z3566⟩,⟨Z764,(R u63 (R u27 Z1566 27) 63),(R u101 Z2729 101),Z3786⟩,⟨(R Z915 u90 90),(R u37 Z1913 37),Z2911,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4008,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u27 Z922 27),(R u101 Z1936 101),(R u124 (R u123 Z3083 123) 124)⟩,⟨(R u7 Z342 7),(R u7 Z1145 7),(R u101 Z2311 101),Z3322⟩,⟨Z595,(R u124 Z1438 124),Z2484,Z3574⟩,⟨Z771,Z1581,Z2757,Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z995 u28 28),Z2056,(R u57 Z3124 57)⟩,⟨(R u65 Z418 65),Z1184,Z2347,Z3353⟩,⟨Z652,Z1500,(R Z2567 u58 58),Z3632⟩,⟨Z795,Z1655,Z2781,Z3875⟩⟩,⟨⟨⟨Z161,(R (R Z4141 u43 43) u107 107),Z161,Z161⟩,Z1051,(R Z2142 u58 58),(R u63 (R Z3232 u59 59) 63)⟩,⟨Z473,Z1205,Z2372,Z3443⟩,⟨Z701,(R u26 Z1519 26),Z2647,Z3699⟩,⟨(R u65 Z840 65),Z1757,Z2806,Z3945⟩⟩,⟨⟨Z287,Z1109,(R u124 Z2263 124),(R u124 Z3301 124)⟩,⟨Z547,Z1229,Z2436,Z3515⟩,⟨(R u71 Z740 71),Z1553,Z2689,Z3761⟩,⟨(R u26 Z884 26),(R Z1869 u99 99),Z2880,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u51 (R u27 Z932 27) 51),(R u101 Z1940 101),(R u124 (R u123 Z3088 123) 124)⟩,⟨(R u71 Z362 71),(R u71 Z1158 71),Z2330,Z3326⟩,⟨Z599,Z1447,(R u57 Z2493 57),Z3589⟩,⟨Z775,Z1606,Z2765,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4105,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,(R Z2061 u103 103),(R Z3181 u58 58)⟩,⟨Z444,Z1191,Z2356,Z3386⟩,⟨Z675,(R u26 Z1505 26),(R (R Z2589 u113 113) u122 122),Z3647⟩,⟨Z800,Z1712,Z2788,Z3879⟩⟩,⟨⟨⟨Z182,Z4149,Z182,Z182⟩,Z1060,(R Z2165 u105 105),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z484,Z1213,Z2376,Z3452⟩,⟨(R u7 Z707 7),Z1534,(R u51 Z2653 51),Z3710⟩,⟨Z864,(R Z1761 u97 97),(R u51 Z2813 51),Z3953⟩⟩,⟨⟨(R u7 Z304 7),Z1121,Z2267,Z3305⟩,⟨(R Z569 u28 28),(R (R u26 (R Z1309 u25 25) 26) u28 28),Z2442,Z3530⟩,⟨(R u71 Z748 71),(R u27 Z1558 27),(R u124 Z2693 124),Z3775⟩,⟨Z897,(R u101 Z1891 101),Z2885,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4056,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z968 u67 67) u91 91) u115 115),Z2025,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u71 Z367 71),(R u71 Z1167 71),Z2339,Z3333⟩,⟨(R Z620 u5 5),Z1476,Z2541,Z3613⟩,⟨Z779,(R Z1628 u28 28),Z2769,Z3833⟩⟩,⟨⟨⟨Z153,Z4110,Z153,Z153⟩,Z1021,Z2117,Z3204⟩,⟨Z453,Z1196,Z2362,Z3408⟩,⟨Z682,Z1509,(R u51 Z2601 51),Z3656⟩,⟨Z805,Z1729,Z2793,Z3883⟩⟩,⟨⟨⟨Z187,Z4163,Z187,Z187⟩,Z1076,Z2223,(R u63 Z3268 63)⟩,⟨(R Z492 u90 90),Z1220,Z2381,Z3469⟩,⟨(R u7 Z716 7),Z1541,Z2660,Z3733⟩,⟨(R u26 Z873 26),Z1822,(R u63 (R u51 Z2824 51) 63),Z3960⟩⟩,⟨⟨(R u71 Z320 71),Z1127,Z2276,(R u124 Z3309 124)⟩,⟨Z579,(R (R u26 (R Z1313 u25 25) 26) u58 58),Z2453,Z3550⟩,⟨Z758,(R u63 Z1563 63),(R u37 Z2710 37),Z3782⟩,⟨Z909,(R u37 Z1908 37),Z2907,(R (R Z3991 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,Z976,Z2031,(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u1 Z389 1),(R u71 Z1174 71),Z2343,Z3339⟩,⟨Z631,(R (R Z1496 u89 89) u125 125),(R Z2563 u58 58),Z3617⟩,⟨Z787,(R Z1632 u28 28),Z2773,Z3866⟩⟩,⟨⟨⟨Z157,Z4134,Z157,Z157⟩,Z1032,Z2132,(R Z3208 u125 125)⟩,⟨(R u26 Z459 26),Z1200,Z2368,Z3433⟩,⟨Z690,Z1515,(R (R u51 Z2615 51) u59 59),Z3665⟩,⟨(R u1 Z814 1),Z1749,Z2797,Z3939⟩⟩,⟨⟨Z247,Z1098,Z2241,Z3278⟩,⟨(R (R Z515 u3 3) u43 43),Z1224,(R (R Z2404 u39 39) u43 43),Z3508⟩,⟨(R u7 Z725 7),(R Z1548 u90 90),Z2685,Z3756⟩,⟨(R u26 Z879 26),Z1862,Z2859,Z3968⟩⟩,⟨⟨Z334,(R u7 Z1135 7),(R u37 Z2291 37),Z3318⟩,⟨Z590,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2461,Z3568⟩,⟨Z765,(R u63 Z1568 63),(R (R Z2748 u113 113) u125 125),Z3789⟩,⟨(R Z916 u90 90),(R u101 Z1932 101),(R u57 Z2923 57),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4009 u43 43) u107 107),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u51 Z924 51),(R u101 Z1937 101),(R u124 (R u123 Z3084 123) 124)⟩,⟨(R u7 Z343 7),(R u7 Z1146 7),(R u101 Z2317 101),Z3323⟩,⟨Z596,(R u124 Z1439 124),Z2486,Z3575⟩,⟨Z772,Z1582,Z2758,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4073,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z996 u28 28),Z2057,Z3158⟩,⟨(R u65 Z424 65),Z1186,Z2348,Z3382⟩,⟨Z653,(R u26 Z1501 26),Z2579,Z3633⟩,⟨Z796,Z1656,Z2783,Z3876⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4143 u43 43) u107 107),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1054,(R Z2143 u58 58),(R u63 (R Z3233 u59 59) 63)⟩,⟨Z477,Z1209,Z2373,Z3445⟩,⟨Z702,Z1528,(R u51 Z2648 51),Z3703⟩,⟨(R u65 Z843 65),Z1758,(R u51 Z2807 51),Z3948⟩⟩,⟨⟨Z290,Z1113,Z2264,(R u124 Z3302 124)⟩,⟨Z548,Z1231,Z2437,Z3519⟩,⟨(R u71 Z742 71),(R u27 Z1554 27),(R u124 Z2690 124),Z3762⟩,⟨Z887,Z1870,Z2881,Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4015,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u51 (R u27 Z935 27) 51),Z2011,(R u124 Z3096 124)⟩,⟨(R u71 Z364 71),(R u71 Z1161 71),Z2332,Z3327⟩,⟨Z602,Z1461,(R u57 Z2497 57),Z3591⟩,⟨Z776,Z1614,Z2766,Z3829⟩⟩,⟨⟨⟨Z87,(R (R Z4106 u43 43) u107 107),Z87,Z87⟩,Z1018,(R u57 Z2070 57),(R Z3183 u58 58)⟩,⟨(R u26 Z446 26),Z1193,Z2358,Z3388⟩,⟨Z678,(R u26 Z1506 26),(R (R Z2591 u113 113) u122 122),Z3651⟩,⟨Z801,Z1723,Z2790,Z3880⟩⟩,⟨⟨⟨Z184,Z4151,Z184,Z184⟩,Z1067,(R (R Z2166 u105 105) u122 122),Z3264⟩,⟨(R Z489 u90 90),Z1215,Z2377,Z3454⟩,⟨(R u7 Z710 7),Z1535,(R u51 Z2654 51),Z3712⟩,⟨(R u26 Z866 26),(R Z1763 u97 97),(R u63 Z2815 63),Z3954⟩⟩,⟨⟨(R u7 Z305 7),Z1123,(R u124 Z2268 124),Z3306⟩,⟨(R Z570 u28 28),(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z2444,Z3531⟩,⟨(R u71 Z749 71),(R u27 Z1559 27),(R Z2696 u115 115),Z3776⟩,⟨Z902,(R u101 Z1892 101),Z2904,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4057 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z969 u67 67) u91 91) u115 115),Z2028,(R u57 Z3110 57)⟩,⟨(R u71 Z368 71),(R u71 Z1169 71),Z2340,Z3334⟩,⟨(R Z621 u5 5),Z1487,Z2548,Z3614⟩,⟨Z780,(R Z1629 u28 28),Z2770,Z3835⟩⟩,⟨⟨⟨Z154,Z4112,Z154,Z154⟩,Z1022,Z2122,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u26 Z454 26),Z1197,Z2365,Z3424⟩,⟨Z683,(R u26 Z1511 26),(R u51 Z2607 51),Z3658⟩,⟨Z806,Z1730,Z2794,Z3884⟩⟩,⟨⟨(R Z188 u67 67),Z1077,Z2234,(R u63 Z3272 63)⟩,⟨Z493,Z1221,Z2382,Z3470⟩,⟨(R u7 Z720 7),Z1542,Z2663,Z3746⟩,⟨(R u26 Z875 26),Z1842,(R (R (R Z2853 u103 103) u115 115) u127 127),Z3961⟩⟩,⟨⟨(R u71 Z321 71),Z1128,(R u37 Z2278 37),Z3310⟩,⟨Z581,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2456,Z3563⟩,⟨Z759,(R u27 Z1564 27),(R u37 Z2716 37),Z3783⟩,⟨(R Z912 u90 90),(R u37 Z1910 37),Z2909,Z3992⟩⟩⟩,⟨⟨⟨⟨Z61,Z4067,Z61,Z61⟩,(R Z991 u28 28),Z2051,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z398 1),(R u71 Z1175 71),Z2344,Z3341⟩,⟨Z635,(R Z1497 u125 125),Z2564,Z3618⟩,⟨Z790,Z1637,Z2776,Z3868⟩⟩,⟨⟨⟨Z158,Z4136,Z158,Z158⟩,(R Z1044 u5 5),(R Z2138 u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u26 Z460 26),Z1201,Z2369,Z3434⟩,⟨Z693,Z1516,(R (R u51 Z2616 51) u59 59),Z3666⟩,⟨(R u1 Z817 1),Z1750,Z2798,Z3940⟩⟩,⟨⟨Z261,Z1102,Z2260,Z3279⟩,⟨(R (R (R Z543 u67 67) u91 91) u107 107),Z1225,(R (R (R Z2433 u103 103) u107 107) u127 127),Z3509⟩,⟨Z728,(R Z1549 u90 90),Z2686,Z3758⟩,⟨Z880,Z1863,Z2863,Z3971⟩⟩,⟨⟨(R u7 Z339 7),(R u7 Z1137 7),(R u37 Z2294 37),Z3319⟩,⟨Z591,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2465,Z3569⟩,⟨Z768,(R u63 Z1569 63),Z2753,Z3792⟩,⟨Z917,(R u101 Z1933 101),(R u57 Z2924 57),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u51 (R u27 Z926 27) 51),(R u101 Z1938 101),(R u124 (R u123 Z3085 123) 124)⟩,⟨(R u7 Z344 7),(R u7 Z1148 7),(R (R Z2325 u105 105) u125 125),Z3324⟩,⟨Z597,(R u124 Z1440 124),Z2487,Z3577⟩,⟨Z773,(R (R Z1604 u91 91) u127 127),Z2762,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4075,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1007,(R Z2059 u103 103),(R Z3179 u58 58)⟩,⟨Z440,Z1187,Z2349,Z3384⟩,⟨Z659,Z1502,Z2586,Z3644⟩,⟨Z797,Z1657,Z2784,Z3877⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z4145 u43 43) u107 107),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1056,Z2154,(R u63 (R Z3234 u59 59) 63)⟩,⟨Z479,Z1210,Z2374,Z3446⟩,⟨Z703,Z1529,(R u51 Z2650 51),Z3707⟩,⟨(R u65 Z849 65),(R Z1759 u97 97),(R u63 Z2808 63),Z3951⟩⟩,⟨⟨Z293,Z1115,(R u124 Z2265 124),(R u124 Z3303 124)⟩,⟨Z551,Z1232,Z2439,Z3522⟩,⟨(R u71 Z745 71),Z1556,(R u124 Z2691 124),Z3763⟩,⟨Z891,(R u37 Z1885 37),Z2883,Z3978⟩⟩⟩,⟨⟨⟨⟨Z35,Z4050,Z35,Z35⟩,Z944,Z2022,(R u124 Z3097 124)⟩,⟨(R u71 Z365 71),(R u71 Z1163 71),Z2335,Z3328⟩,⟨Z605,(R Z1469 u25 25),(R u57 (R u51 Z2499 51) 57),Z3593⟩,⟨Z777,Z1626,Z2767,Z3830⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,Z1019,(R u57 Z2074 57),(R Z3184 u58 58)⟩,⟨(R u26 Z450 26),Z1194,Z2359,Z3390⟩,⟨Z679,(R u26 Z1507 26),(R (R Z2592 u113 113) u122 122),Z3653⟩,⟨Z803,Z1726,Z2791,Z3881⟩⟩,⟨⟨⟨Z185,Z4154,Z185,Z185⟩,(R Z1072 u69 69),(R (R Z2167 u105 105) u122 122),(R u63 Z3266 63)⟩,⟨(R Z490 u90 90),Z1217,Z2378,Z3456⟩,⟨(R u7 Z713 7),Z1536,(R u51 Z2657 51),Z3713⟩,⟨Z868,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u63 (R u51 Z2817 51) 63),Z3956⟩⟩,⟨⟨(R u7 Z314 7),Z1124,(R u124 Z2269 124),(R u124 Z3307 124)⟩,⟨(R Z571 u28 28),(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),Z2446,Z3545⟩,⟨(R u71 Z751 71),(R u63 (R u27 Z1560 27) 63),Z2700,Z3778⟩,⟨Z903,(R u101 Z1901 101),Z2905,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,Z2029,(R u57 Z3111 57)⟩,⟨(R u71 Z370 71),(R u71 Z1171 71),Z2341,Z3335⟩,⟨(R Z625 u5 5),(R Z1494 u89 89),Z2557,Z3615⟩,⟨Z782,Z1630,Z2771,Z3854⟩⟩,⟨⟨⟨Z155,(R (R Z4132 u43 43) u107 107),Z155,Z155⟩,Z1025,Z2124,(R (R Z3206 u122 122) u125 125)⟩,⟨Z455,Z1198,Z2366,Z3427⟩,⟨Z685,(R u26 Z1512 26),(R u51 Z2610 51),Z3661⟩,⟨Z808,(R Z1734 u33 33),Z2795,Z3885⟩⟩,⟨⟨(R Z189 u67 67),Z1087,Z2236,(R u63 Z3273 63)⟩,⟨(R u27 Z496 27),Z1222,(R u63 Z2385 63),Z3477⟩,⟨(R u7 Z722 7),Z1546,Z2666,Z3752⟩,⟨Z877,Z1844,(R (R (R Z2857 u103 103) u115 115) u127 127),Z3964⟩⟩,⟨⟨(R u71 Z330 71),Z1129,(R u37 Z2285 37),(R Z3314 u127 127)⟩,⟨Z586,(R u27 Z1358 27),Z2458,Z3564⟩,⟨Z761,(R u27 Z1565 27),Z2722,Z3784⟩,⟨(R Z914 u90 90),(R u37 Z1911 37),Z2910,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z992 u28 28),Z2054,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z410 u25 25),Z1177,Z2345,Z3351⟩,⟨Z644,(R (R Z1498 u89 89) u125 125),(R Z2565 u58 58),Z3619⟩,⟨Z791,Z1653,Z2777,Z3873⟩⟩,⟨⟨⟨Z159,Z4138,Z159,Z159⟩,(R Z1046 u5 5),(R Z2140 u58 58),(R u63 Z3220 63)⟩,⟨Z467,Z1202,Z2370,Z3437⟩,⟨Z699,(R u26 Z1517 26),(R (R u51 Z2618 51) u59 59),Z3668⟩,⟨(R u1 Z823 1),Z1752,Z2799,Z3941⟩⟩,⟨⟨Z264,Z1103,(R u124 Z2261 124),Z3280⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z1226,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3510⟩,⟨(R u71 Z736 71),(R Z1551 u90 90),(R u124 Z2687 124),Z3759⟩,⟨(R u26 Z881 26),(R Z1865 u99 99),Z2866,(R (R Z3972 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1139 7),Z2299,Z3320⟩,⟨Z593,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2481,Z3570⟩,⟨Z769,(R u63 (R u27 Z1571 27) 63),Z2754,Z3801⟩,⟨(R u27 Z919 27),(R u101 Z1934 101),(R u57 Z2926 57),Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
