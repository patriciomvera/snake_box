import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 55531042054213) (lf 3490073) (lf 139654083887216)) (node (lf 84122774184073) (lf 1540282755513507862) (lf 3375481) (lf 84122774184073)) (node (lf 100616656707747) (lf 53332689952801) (lf 123155772080156) (lf 100616656707747)) (node (lf 105015642742935) (lf 15906676909) (lf 117660629778496) (lf 105015642742935))) (node (node (lf 40133852274697) (lf 57729796874249) (lf 3506487) (lf 40133852274697)) (node (lf 8117414157133615939732) (lf 53332287332425) (lf 425991) (lf 8117414157133615939732)) (node (lf 1044928033423917192) (lf 1892455) (lf 125355600674856) (lf 1044928033423917192)) (node (lf 66524816023605) (lf 13577312605488242360368) (lf 13422420040) (lf 66524816023605))) (node (node (lf 927837191354318982) (lf 1925339) (lf 3195211) (lf 927837191354318982)) (node (lf 53328528777233) (lf 136904298930377) (lf 16107044871) (lf 53328528777233)) (node (lf 3288719399) (lf 62129454227497) (lf 12214255668) (lf 3288719399)) (node (lf 33539064504349) (lf 1810621) (lf 15436734566) (lf 33539064504349))) (node (node (lf 1237015) (lf 1712209) (lf 3539297) (lf 1237015)) (node (lf 29140078338083) (lf 14832853149) (lf 117657945423896) (lf 29140078338083)) (node (lf 62126769446953) (lf 1630363545496281130) (lf 109963377180726) (lf 62126769446953)) (node (lf 9371810785588483047582) (lf 3285391) (lf 131955757547606) (lf 9371810785588483047582)))) (node (node (node (lf 4630814725) (lf 125358017413317) (lf 3309863) (lf 4630814725)) (node (lf 972865490711134356) (lf 122060287959238) (lf 3539321) (lf 972865490711134356)) (node (lf 127005875298467) (lf 1892581) (lf 136349911810076) (lf 127005875298467)) (node (lf 12282282134) (lf 69826572574827) (lf 131954281152576) (lf 12282282134))) (node (node (lf 110511187435657) (lf 99135754527527676485861384) (lf 3408193) (lf 110511187435657)) (node (lf 10671579287) (lf 53332287234073) (lf 12886007872) (lf 10671579287)) (node (lf 32438613270563) (lf 13208364209916567142438) (lf 139649252048936) (lf 32438613270563)) (node (lf 66524816023593) (lf 16175177905) (lf 123158724870216) (lf 66524816023593))) (node (node (lf 11879456905) (lf 15906513101) (lf 3359063) (lf 11879456905)) (node (lf 53330676293649) (lf 14832853147) (lf 17046683655) (lf 53330676293649)) (node (lf 12819226791) (lf 66527500509225) (lf 13422362676) (lf 12819226791)) (node (lf 103916399599773) (lf 210015244632158) (lf 16644694136) (lf 103916399599773))) (node (node (lf 47832446984211) (lf 62127843385361) (lf 3457383) (lf 47832446984211)) (node (lf 55528894341157) (lf 14832803997) (lf 131951596797976) (lf 55528894341157)) (node (lf 132503030849705) (lf 1941613) (lf 123157516910646) (lf 132503030849705)) (node (lf 35738356260897) (lf 3547567) (lf 126458870415456) (lf 35738356260897)))) (node (node (node (lf 1122439) (lf 98530627489893313900199942) (lf 3506473) (lf 1122439)) (node (lf 102815008792731) (lf 1777753) (lf 3359103) (lf 102815008792731)) (node (lf 57727649128487) (lf 1892515) (lf 100066832859176) (lf 57727649128487)) (node (lf 31339772813337) (lf 69826438324327) (lf 1695811) (lf 31339772813337))) (node (node (lf 9887797112474236461060) (lf 8560262138234951729288) (lf 3522881) (lf 9887797112474236461060)) (node (lf 14966579351) (lf 136904298930391) (lf 1695879) (lf 14966579351)) (node (lf 129205167055019) (lf 62129454243941) (lf 13892943916) (lf 129205167055019)) (node (lf 104466222637226) (lf 827477) (lf 136352864600136) (lf 104466222637226))) (node (node (lf 1220629) (lf 663631) (lf 3539287) (lf 1220629)) (node (lf 2886000675) (lf 53332555817045) (lf 94568200896536) (lf 2886000675)) (node (lf 35737416622125) (lf 132506789388457) (lf 14362001460) (lf 35737416622125)) (node (lf 1564735) (lf 17114718399) (lf 125358553464916) (lf 1564735))) (node (node (lf 118209782210711) (lf 1744981) (lf 3285391) (lf 118209782210711)) (node (lf 125355601207458) (lf 69825498701915) (lf 10469408796) (lf 125355601207458)) (node (lf 8855301943827497320592) (lf 62129722466349) (lf 136351656640566) (lf 8855301943827497320592)) (node (lf 11806208975238779502624) (lf 3211535) (lf 126459138850916) (lf 11806208975238779502624)))) (node (node (node (lf 1122313) (lf 963883583378350214) (lf 3506485) (lf 1122313)) (node (lf 33537319477269) (lf 66526963769431) (lf 3506559) (lf 33537319477269)) (node (lf 128104447402121) (lf 59930162274341) (lf 13892911144) (lf 128104447402121)) (node (lf 66524279136297) (lf 1974385) (lf 15301640259) (lf 66524279136297))) (node (node (lf 1433745) (lf 1695949) (lf 3342663) (lf 1433745)) (node (lf 53330676293663) (lf 136904298930389) (lf 14362402902) (lf 53330676293663)) (node (lf 90673421238059478307651620) (lf 66527500755017) (lf 125355869110316) (lf 90673421238059478307651620)) (node (lf 1548349) (lf 1693419987324829752) (lf 14362992726) (lf 1548349))) (node (node (lf 29138736029701) (lf 1712335) (lf 3440993) (lf 29138736029701)) (node (lf 1368227) (lf 53332555702301) (lf 105563317338136) (lf 1368227)) (node (lf 35737416605737) (lf 136905372803241) (lf 16107044916) (lf 35737416605737)) (node (lf 69823350956063) (lf 2040001) (lf 139652204838996) (lf 69823350956063))) (node (node (lf 84626873552489231146975240) (lf 120960776315028) (lf 3482023) (lf 84626873552489231146975240)) (node (lf 56628540153895) (lf 9371954918371161129118) (lf 109961632350236) (lf 56628540153895)) (node (lf 1396149973103861798) (lf 16175177957) (lf 125356808634426) (lf 1396149973103861798)) (node (lf 565315) (lf 3326223) (lf 131956831289446) (lf 565315))))) (node (node (node (node (lf 1335431) (lf 97926090784102505085681668) (lf 3522841) (lf 139654620758136)) (node (lf 119307280507017) (lf 1540279456911376406) (lf 3424633) (lf 119307280507017)) (node (lf 127004935774371) (lf 12986944728738600517664) (lf 125354795368476) (lf 127004935774371)) (node (lf 104465886920854) (lf 15906480301) (lf 123158187999296) (lf 104465886920854))) (node (node (lf 40134926016521) (lf 99135754527527676485877828) (lf 3522871) (lf 40134926016521)) (node (lf 8117414157133615890572) (lf 53332287332377) (lf 1105972) (lf 8117414157133615890572)) (node (lf 1044931881915957384) (lf 1612349146718330950) (lf 126455112319016) (lf 1044931881915957384)) (node (lf 31339638497305) (lf 13577312604388730732592) (lf 13893173320) (lf 31339638497305))) (node (node (lf 1187857) (lf 128657491869900) (lf 3260747) (lf 1187857)) (node (lf 53330676293661) (lf 136903761928345) (lf 16107233392) (lf 53330676293661)) (node (lf 12819243183) (lf 57731139051561) (lf 12482723892) (lf 12819243183)) (node (lf 35738221977645) (lf 15839494332) (lf 16107044943) (lf 35738221977645))) (node (node (lf 47830433718291) (lf 62128917192781) (lf 3391845) (lf 47830433718291)) (node (lf 29140078370853) (lf 123709890928845) (lf 123155503644696) (lf 29140078370853)) (node (lf 62125695639569) (lf 1941739) (lf 13893025846) (lf 62125695639569)) (node (lf 1581121) (lf 3326211) (lf 136353804124246) (lf 1581121)))) (node (node (node (lf 188423) (lf 125358554316997) (lf 3375401) (lf 188423)) (node (lf 972861642219094152) (lf 122060287959190) (lf 3187075) (lf 972861642219094152)) (node (lf 8486285992611741450374) (lf 1925349) (lf 139648446742556) (lf 8486285992611741450374)) (node (lf 104465886920854) (lf 69826572574823) (lf 136352327729216) (lf 104465886920854))) (node (node (lf 110512261243017) (lf 110514274869385) (lf 3440961) (lf 110512261243017)) (node (lf 12819095707) (lf 119311441764553) (lf 13422362631) (lf 12819095707)) (node (lf 102816082665643) (lf 15503777959) (lf 11543150636) (lf 102816082665643)) (node (lf 66524816023577) (lf 991333) (lf 125357748158536) (lf 66524816023577))) (node (node (lf 14026940553) (lf 15906480325) (lf 3424599) (lf 14026940553)) (node (lf 88521223381137) (lf 14967070875) (lf 17046757502) (lf 88521223381137)) (node (lf 16040452263) (lf 136904835916005) (lf 647220) (lf 16040452263)) (node (lf 12685107373) (lf 210015244632126) (lf 17047347326) (lf 12685107373))) (node (node (lf 47832447049751) (lf 62128917192721) (lf 3506535) (lf 47832447049751)) (node (lf 95119098552483) (lf 14832738461) (lf 136349643374616) (lf 95119098552483)) (node (lf 97318390276241) (lf 62129722712165) (lf 125356540198966) (lf 97318390276241)) (node (lf 35738356228145) (lf 3383707) (lf 131956428636256) (lf 35738356228145)))) (node (node (node (lf 1237127) (lf 98531217785703672605851654) (lf 3391789) (lf 1237127)) (node (lf 120409073885339) (lf 53332287348821) (lf 3383707) (lf 120409073885339)) (node (lf 89464347826477860678582308) (lf 1925283) (lf 102265856147496) (lf 89464347826477860678582308)) (node (lf 35737953558569) (lf 69826438324271) (lf 14227767363) (lf 35737953558569))) (node (node (lf 95118293082253) (lf 8560262142083443769480) (lf 3547567) (lf 95118293082253)) (node (lf 14966841503) (lf 136903762043081) (lf 14227767303) (lf 14966841503)) (node (lf 1053937981860438178) (lf 57731273498665) (lf 116559775957036) (lf 1053937981860438178)) (node (lf 104466222637210) (lf 827445) (lf 139651399532616) (lf 104466222637210))) (node (node (lf 29138736029715) (lf 647239) (lf 3277149) (lf 29138736029715)) (node (lf 11208532131) (lf 53332555816989) (lf 10200973336) (lf 11208532131)) (node (lf 35737416622121) (lf 136904835899593) (lf 15033172020) (lf 35737416622121)) (node (lf 69823350956091) (lf 2089209) (lf 126458065109076) (lf 69823350956091))) (node (node (lf 819742003801809030) (lf 121510599237829) (lf 3375473) (lf 819742003801809030)) (node (lf 1368103) (lf 69825498701911) (lf 100066027552796) (lf 1368103)) (node (lf 33538661720085) (lf 16175177963) (lf 105565599039546) (lf 33538661720085)) (node (lf 11806208975238511067168) (lf 3244303) (lf 131956697071716) (lf 11806208975238511067168)))) (node (node (node (lf 22541666164741) (lf 1035941177416278150) (lf 3359031) (lf 22541666164741)) (node (lf 51131384569877) (lf 53332287348761) (lf 3539327) (lf 51131384569877)) (node (lf 792726454291169416) (lf 13134568226422339960868) (lf 116559507521576) (lf 792726454291169416)) (node (lf 66524279136281) (lf 62129454063665) (lf 16107044931) (lf 66524279136281))) (node (node (lf 1695889) (lf 1794253) (lf 3424585) (lf 1695889)) (node (lf 35736342732825) (lf 136903762026697) (lf 15033491552) (lf 35736342732825)) (node (lf 8707709976289488486540) (lf 66527500754985) (lf 126455380754476) (lf 8707709976289488486540)) (node (lf 35738222026805) (lf 16712016089) (lf 15034081376) (lf 35738222026805))) (node (node (lf 117108525703317) (lf 1695943) (lf 3473761) (lf 117108525703317)) (node (lf 1400995) (lf 12839352759550854397980) (lf 109961363914776) (lf 1400995)) (node (lf 35737416605713) (lf 136904835670185) (lf 16643981364) (lf 35737416605713)) (node (lf 105015911309487) (lf 1144050660901912768) (lf 123159664394326) (lf 105015911309487))) (node (node (lf 84628054252200188107210772) (lf 118761551593620) (lf 3506545) (lf 84628054252200188107210772)) (node (lf 88858040197222780681601030) (lf 9371954918370892693662) (lf 13892812828) (lf 88858040197222780681601030)) (node (lf 1396149973103861782) (lf 16175177933) (lf 109964048269376) (lf 1396149973103861782)) (node (lf 581699) (lf 3375385) (lf 136354877866086) (lf 581699))))) (node (node (node (node (lf 1327238) (lf 117111747322053) (lf 3391773) (lf 1327238)) (node (lf 720660063086346376) (lf 12617996333166656798742) (lf 3449251) (lf 720660063086346376)) (node (lf 100617059377319) (lf 12986944728738332016672) (lf 126454307012636) (lf 100617059377319)) (node (lf 12752183462) (lf 8855504637150434525356) (lf 125357211287616) (lf 12752183462))) (node (node (lf 40134926082057) (lf 99135754527523827993837576) (lf 3522875) (lf 40134926082057)) (node (lf 12819112095) (lf 48933972287513) (lf 12214919222) (lf 12819112095)) (node (lf 1044931881915941000) (lf 1612349146718330918) (lf 131952670539816) (lf 1044931881915941000)) (node (lf 66524279119897) (lf 16175194289) (lf 116561655005256) (lf 66524279119897))) (node (node (lf 5436219409) (lf 6241787981) (lf 3342667) (lf 5436219409)) (node (lf 35736342700049) (lf 9150593986187843240136) (lf 16643981319) (lf 35736342700049)) (node (lf 16040468655) (lf 66528037642281) (lf 12885426228) (lf 16040468655)) (node (lf 35738221977629) (lf 2089087) (lf 16107823216) (lf 35738221977629))) (node (node (lf 47830836387863) (lf 62128917192777) (lf 3359079) (lf 47830836387863)) (node (lf 55528357437477) (lf 14832804045) (lf 125354526933016) (lf 55528357437477)) (node (lf 62126769446929) (lf 15906726059) (lf 116560447045686) (lf 62126769446929)) (node (lf 35738356260921) (lf 3350935) (lf 139652339056726) (lf 35738356260921)))) (node (node (node (lf 319495) (lf 1630279) (lf 3424553) (lf 319495)) (node (lf 972865490711117960) (lf 118761685827734) (lf 3219847) (lf 972865490711117960)) (node (lf 8486322024707295297670) (lf 1876131) (lf 94569274638376) (lf 8486322024707295297670)) (node (lf 35737953558581) (lf 62129856897071) (lf 139650862661696) (lf 35737953558581))) (node (node (lf 756688309946753158) (lf 8560262142083443769540) (lf 3473729) (lf 756688309946753158)) (node (lf 14966579355) (lf 136903762043093) (lf 13422878792) (lf 14966579355)) (node (lf 102815948431523) (lf 1071984270166769830) (lf 102266124582956) (lf 102815948431523)) (node (lf 1414164371881812010) (lf 991317) (lf 126457259802696) (lf 1414164371881812010))) (node (node (lf 11879587985) (lf 15906480269) (lf 3473751) (lf 11879587985)) (node (lf 8265006124671624741008) (lf 122060556427418) (lf 85772107743256) (lf 8265006124671624741008)) (node (lf 16040583343) (lf 136904835915977) (lf 1695796) (lf 16040583343)) (node (lf 12685107357) (lf 210015244501054) (lf 117661971955796) (lf 12685107357))) (node (node (lf 100615985504407) (lf 101553901283135817486237712) (lf 3539303) (lf 100615985504407)) (node (lf 125905424130211) (lf 1826911) (lf 92369446043676) (lf 125905424130211)) (node (lf 132503030833297) (lf 62129722712109) (lf 126456051843126) (lf 132503030833297)) (node (lf 11806208975238779568176) (lf 3178765) (lf 136354475212896) (lf 11806208975238779568176)))) (node (node (node (lf 1368199) (lf 98531217821735768159698950) (lf 3522861) (lf 1368199)) (node (lf 119857371906203) (lf 48934106603545) (lf 3441023) (lf 119857371906203)) (node (lf 89464347826477860678582280) (lf 128658297356450) (lf 105564391079976) (lf 89464347826477860678582280)) (node (lf 35737953558553) (lf 69826438291503) (lf 14362001475) (lf 35737953558553))) (node (node (lf 112711552966797) (lf 8560262142083443753096) (lf 3178821) (lf 112711552966797)) (node (lf 1318945) (lf 136903762043033) (lf 14228185172) (lf 1318945)) (node (lf 1417261) (lf 62129454243913) (lf 117659287601196) (lf 1417261)) (node (lf 103366643761306) (lf 696373) (lf 14227767375) (lf 103366643761306))) (node (node (lf 15944596496389) (lf 778319) (lf 3318163) (lf 15944596496389)) (node (lf 1351843) (lf 53332555767885) (lf 100065759117336) (lf 1351843)) (node (lf 62125695688745) (lf 136904835899561) (lf 15301640244) (lf 62125695688745)) (node (lf 69823350956087) (lf 2040049) (lf 131955623329876) (lf 69823350956087))) (node (node (lf 963857191877664902) (lf 120960776315076) (lf 3441009) (lf 963857191877664902)) (node (lf 30239321546787) (lf 53332690001951) (lf 102265050841116) (lf 30239321546787)) (node (lf 11363464596172608667668) (lf 15906726117) (lf 13893058618) (lf 11363464596172608667668)) (node (lf 11806208974138999439392) (lf 3260687) (lf 136354743648356) (lf 11806208974138999439392)))) (node (node (node (lf 40134925950981) (lf 1035945575865442438) (lf 3424567) (lf 40134925950981)) (node (lf 85837127663781805736280084) (lf 66526426882121) (lf 10201653272) (lf 85837127663781805736280084)) (node (lf 1044931881915957412) (lf 130307766132933) (lf 117659019165736) (lf 1044931881915957412)) (node (lf 35737953542185) (lf 13577312605488510992464) (lf 16643981379) (lf 35737953542185))) (node (node (lf 1695903) (lf 1794255) (lf 3457353) (lf 1695903)) (node (lf 53328528777241) (lf 119311307448473) (lf 15301640199) (lf 53328528777241)) (node (lf 8707709974640019669132) (lf 57731273269289) (lf 131952938975276) (lf 8707709974640019669132)) (node (lf 35738222026797) (lf 16712007896) (lf 15301640271) (lf 35738222026797))) (node (node (lf 10470228117) (lf 1827023) (lf 3490145) (lf 10470228117)) (node (lf 1351717) (lf 123709890978005) (lf 13892780056) (lf 1351717)) (node (lf 62126769446957) (lf 8855486620552901755048) (lf 17046683700) (lf 62126769446957)) (node (lf 105015911309471) (lf 3187075) (lf 125358687682646) (lf 105015911309471))) (node (node (lf 84628054252200188107210760) (lf 1761367) (lf 3539313) (lf 84628054252200188107210760)) (node (lf 88859811084653856798556166) (lf 1843297) (lf 116558702215196) (lf 88859811084653856798556166)) (node (lf 1396146674501730326) (lf 16175177901) (lf 13893107776) (lf 1396146674501730326)) (node (lf 1613893) (lf 3424537) (lf 139653412798566) (lf 1613893))))) (node (node (node (node (lf 2483101701) (lf 125908377215173) (lf 3227943) (lf 2483101701)) (node (lf 7969714099905612644488) (lf 119311441649815) (lf 3506553) (lf 7969714099905612644488)) (node (lf 127005875314855) (lf 12986944727638820388896) (lf 131951865233436) (lf 127005875314855)) (node (lf 12752183446) (lf 1957999) (lf 126456722931776) (lf 12752183446))) (node (node (lf 92919001391241) (lf 99135754527527676485877768) (lf 3375425) (lf 92919001391241)) (node (lf 14966595743) (lf 66526963769417) (lf 12483354682) (lf 14966595743)) (node (lf 1400875) (lf 1612345848116068390) (lf 136350717116456) (lf 1400875)) (node (lf 35737953443865) (lf 16175177961) (lf 117661166649416) (lf 35737953443865))) (node (node (lf 10805715081) (lf 14027432133) (lf 3178833) (lf 10805715081)) (node (lf 53330676293657) (lf 14967087323) (lf 16644104312) (lf 53330676293657)) (node (lf 11745452199) (lf 62129453998121) (lf 548916) (lf 11745452199)) (node (lf 35738221912093) (lf 69826438225983) (lf 16643981391) (lf 35738221912093))) (node (node (lf 47832447000599) (lf 53331750363153) (lf 3424615) (lf 47832447000599)) (node (lf 55528894308389) (lf 121510330736797) (lf 126454038577176) (lf 55528894308389)) (node (lf 97318524526761) (lf 1925291) (lf 117659958689846) (lf 97318524526761)) (node (lf 35738356260913) (lf 3449251) (lf 125359358771296) (lf 35738356260913)))) (node (node (node (lf 581639) (lf 56630687899719) (lf 3457321) (lf 581639)) (node (lf 1269787) (lf 122060220711062) (lf 3416479) (lf 1269787)) (node (lf 1384489) (lf 1925351) (lf 11274715176) (lf 1384489)) (node (lf 31339772813353) (lf 69826572574767) (lf 13422362691) (lf 31339772813353))) (node (node (lf 900803498022609030) (lf 8560226109437932765320) (lf 3506497) (lf 900803498022609030)) (node (lf 12819095703) (lf 119311441764505) (lf 1695751) (lf 12819095703)) (node (lf 129205167038635) (lf 1908841) (lf 109962706092076) (lf 129205167038635)) (node (lf 1414164371881811994) (lf 991285) (lf 131954818023496) (lf 1414164371881811994))) (node (node (lf 14027202705) (lf 1695823) (lf 3490135) (lf 14027202705)) (node (lf 2617548835) (lf 1810525) (lf 92369177608216) (lf 2617548835)) (node (lf 1450033) (lf 136904835915945) (lf 14227767348) (lf 1450033)) (node (lf 12684992669) (lf 1720444884026638398) (lf 123159530176596) (lf 12684992669))) (node (node (lf 118209782161559) (lf 8855446076609906966672) (lf 3457387) (lf 118209782161559)) (node (lf 125905692598437) (lf 53332690034775) (lf 94568469331996) (lf 125905692598437)) (node (lf 132503030800529) (lf 62129722662957) (lf 131953610063926) (lf 132503030800529)) (node (lf 11806208975238779568160) (lf 3162383) (lf 139653010145376) (lf 11806208975238779568160)))) (node (node (node (lf 1630343) (lf 127008023060679) (lf 3391797) (lf 1630343)) (node (lf 1286173) (lf 53332287348809) (lf 3473791) (lf 1286173)) (node (lf 89464347826477860678565896) (lf 1876069) (lf 109962437656616) (lf 89464347826477860678565896)) (node (lf 66524816023607) (lf 9372026984762365821102) (lf 15033172035) (lf 66524816023607))) (node (node (lf 9961593105864873607174) (lf 12175328519692063703106) (lf 3227975) (lf 9961593105864873607174)) (node (lf 35736342749209) (lf 123709622493385) (lf 14362001415) (lf 35736342749209)) (node (lf 90671650296583557193433100) (lf 62129454243881) (lf 123156845821996) (lf 90671650296583557193433100)) (node (lf 104466155389082) (lf 2039929) (lf 14228774996) (lf 104466155389082))) (node (node (lf 29139004497941) (lf 909391) (lf 3375457) (lf 29139004497941)) (node (lf 11476983971) (lf 53332555767837) (lf 102264782405656) (lf 11476983971)) (node (lf 62126769446959) (lf 128108474212521) (lf 15435874356) (lf 62126769446959)) (node (lf 69823350956079) (lf 2040033) (lf 136353669906516) (lf 69823350956079))) (node (node (lf 1253401) (lf 990910679573102740) (lf 3457393) (lf 1253401)) (node (lf 30239724216359) (lf 69825498701855) (lf 105563585773596) (lf 30239724216359)) (node (lf 1499191) (lf 15906726061) (lf 123157785346106) (lf 1499191)) (node (lf 12953575601) (lf 3293455) (lf 139653278580836) (lf 12953575601)))) (node (node (node (lf 22541666230281) (lf 1646665) (lf 3473719) (lf 22541666230281)) (node (lf 121506572230805) (lf 48934106505241) (lf 10470088732) (lf 121506572230805)) (node (lf 8560081976655523119240) (lf 1062977070777794724) (lf 123156577386536) (lf 8560081976655523119240)) (node (lf 35737953542169) (lf 13577312605488510992432) (lf 17046683715) (lf 35737953542169))) (node (node (lf 1695919) (lf 1925327) (lf 3162443) (lf 1695919)) (node (lf 35736342732817) (lf 136903762026649) (lf 15436144742) (lf 35736342732817)) (node (lf 8707709976289488437388) (lf 62129454227529) (lf 136350985551916) (lf 8707709976289488437388)) (node (lf 35738222026781) (lf 1941725) (lf 15302516836) (lf 35738222026781))) (node (node (lf 14228324501) (lf 1958095) (lf 3514795) (lf 14228324501)) (node (lf 29139809902627) (lf 14832853205) (lf 116558433779736) (lf 29139809902627)) (node (lf 35737416572945) (lf 7449976939) (lf 105565330604086) (lf 35737416572945)) (node (lf 9371810785588751483038) (lf 3195139) (lf 126458199326806) (lf 9371810785588751483038))) (node (node (lf 84628054252200188107194376) (lf 1540282755513507910) (lf 3252619) (lf 84628054252200188107194376)) (node (lf 88859811120685952352403462) (lf 53332690018337) (lf 117658213859356) (lf 88859811120685952352403462)) (node (lf 11437260579666835849238) (lf 15906676941) (lf 116561118134336) (lf 11437260579666835849238)) (node (lf 55530505183301) (lf 3473689) (lf 136355548954736) (lf 55530505183301))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c9a394c1d30d5d1c9e2a68242815f06140c480af00e91c9606380bb0a011c8e2b182428e4311241fd407180e20be414447158e2a0e8238fc45d08f51c7635785668e3718a413f471983a607b438bc4910e211c5623d845d060d1c4e1a683bc8e230e2c1e5470f84de10cc109470d887611d2385c2f105ee0fc2384c3b50afd1b161ea853c8d870f542834229804a05841a3822884c7098c1f8466f87aa156225ac61d0d7d110e0ac84428963009415486c2895b0ec42c243f984a60fe410a44a587ae140224ec6c500fd04fe0e4813e892713b40738502891704b423b44858976001223fc49d000911e6252800488ef12d4002446f89720012234c4cb0009117e256800488ab12c4121444f802e001210ec25b0439086612d82188437096c10d44378962001210ac2530429084e12982128423094c108421583f60852109c1fb042508460fd8210806f115401b440788fe101a219c47f086d0a562458294882b10cc20a443b890a10ea21ec45f089d0d8623c836087ef11e423b43f388f211a21f7c47908790d862378360806f0fdc01b429587de00da137c3f3006d09b614a849281ff003407f40fb801a03ea07ec00d01f9080e128826c83f307e41014215801e0852109c00f042508460078210805b0044016402f802200ba12cc25904dd01d6009807480e7004c039410b802a042a086c01502190be612e82f8872f097c1cb42fb84ba0bea04fc09f059102b612e80ac8927019c14043f587ea00da212c43308490136026866e88e318f4240446580e2061a21ac49308ca0c8a095c1c9025503be077831e87bb0f7421a43f588e20fd2383c0e70a711c160e48703825e06c2380c3090a411bfe12f825b06591bf625f80048df703a407185208df3005400b832c8def1bdc1a483390a451bde28b833b0b591bd600980048de70c242b54441804e1102378c3090bd11bbe18485de8ddb0184176828a88970bbc13f44458066032c051423585860d6c015823487cf0c0c1f3844a8817187c2054237888a08da375c0e70682045a2ecc3b50bb11ba61d985f68dcf0ebc2ae46e58c3217da371c267044d02960c4818702920292370c2c306b600ac11846df8202191236ec06702f5100e15486ca87fb12141fe43e987d2100a36dc19f0b191846107832287d70fac03386108db309b401b844709160fba36bc61303e11b5608381848da7030c30bc61707711b461ef8116881b121420646cf822e07cc1efc3df081908a613280c7045207cc366c3df08751b2e1328306881f103c23c83fe8d9301bc14646c782020612221c1bd03d90f8611b83e10885100622f84008d8b0f7c1fe42a7854e0ee2361c34704ca089a360c06f03111afe07c817882fb002c006817c8893124c22442c9859202520b4c1690081127e24f86bd8622001221fc37306f6090a1eec3dd087e08da307c38b05e60f3a0b2c16504d60e8a165c38b066e183a056c0ad05960be20a5c55b01ce17d20a2c14b028a048a35dc12d036104ae09580410d6f02440ee81b2825704ac35b46b987160e7235bc1db036119f61ad867d076a134a35ac12d03691ace02d869c8d6307740c346af85e60f32310c62103691ab61d784f08d5704140ed81828d530ed428d42c186b60b041de468183a2061a092c3af0d01034e09180d302491a9e08280408d4b17d4351c3b30ab51a860e681b28d3f131c30c86748d3b0ba413c469b8626090a344c6890ab51a66343854f0d2f0ec42aa469581da0482349c3ad0a4d1a461d785268d1f0d4c331448f875e143a202c48f08091a3606c80048d17194c0fa4689876a175a343c3b3076a1742342c2170519185e30b81f48d0718641d585548d030eb42a7467f876217d2220c1230882049233ec67909bd19ee1ad867985760ef233bc101000919d61d985f48ce700540024671875e162a337c143014b0294020466d875619a2335c101031119a61d785548ccf096412d823288c7123c231466589461862123c35b0779082e1198231048e082a1f3c3e708b1198e1d985208cc30c24273465f8612155a32ec3b309c9104e24784128cb70eac2ad44c38986001232cc4c70009195e1d9850e8cab128c002465382ea105c214465187020f0a327c3d509d1193616182bd0bad192e25a85b7008119262548004894f129c00246478a8a0f642ad46238c4607b2246c63d08ad110606980048837106c24983fa87e300dc11b83f1091a1102322c185031202bc03a41fd83fa09ea321c42f08bb117c22e4641857e0ef2317c39f079218f42394623879612463118490886310c431783cc88cf1214233442387d2108a30dc61b0c7118fe06181f08c7b124c248463b834e07ca31cc5ab0766152231bc27904f60b94104463588ce121424a4483890a120a319c093059918c605d81f48c5f0fa424d462d892a1076242841c8c570a04314c4950c4f12142254625861216b2311c493084d18860968004827f00cc09f43f988720f9601b83e507f1187e24984648c3b124c20d461b895a186618680048c2f120c1efc48508550006000803707be12341f84615876616aa309c3e908610f8e00083e507c5184620d817a882f123c20b460f81f20c92306c06b05ea0a0216cc26305b20c1a305c2d305de0c0a14ec29d05320a9c2d3429d8bb60a742d44609840e09d2303c15d03d918160c6819509a5) (q (ReplayFast.packedGroup 6 0x11f423d861308ba0c1417682cd0126129c0de826083cb031c0f1867704ca0aa418484650d7207ac23983070c7a0b3c16b87150c8a129c0e683c281f70edc32381e301f60c2423240fb86d2064437c850f076e0d543cc854f0c8e031c0f1854d094612842a3854b0cee0994154838b03d60c1418382cf05ae0b5432287350a5605741b683a108e611f431e86130e221eec0f280fb0e1507ae1c5845708b618f41fb871103d60e823c7c5510ede197a3a1c2f30f191be60d186f88cef19dc1e8850f0df3069c1db864687a301dc1ec83d08cef01dc10c83d90ced187e30f863d0df21d0c307418383ee060a26ac799055a0d541a7821b033712743c78070832313540cd8191034a15c20cdc55b0336150226ac07707b213523c2c3b30ad51dbe19a838b0e3d191627b819f09e11456224827e80930054002402f809200ba143c287077906561338304824315f426e81950ac500be017812089b3191426e44d58a2a135426c46db805e034a353c0c704ca1dba33ec3b30a8100560098015031105c608e804902e119de2bd819f0a910b062a9819f0b05086633e821907b20f4c36d42198cfa1ea433e83d90f3a19f416083d90cee19ec30282a305e60f542ac82190aaa0c24232838b0792126421e828100c21e140c442198cee19f4160867b07b2181415183d50ab20d6c1de82f30432119c232421984fa086233bc67d07b219ec1da86048433041c10c426183a6031c0f8422f802a19da00cc261003208ba302c6050a9d0b0633d82c088cb155c0cf858685830b041f6c553070f0ed42e7421987da0e1c10c40fb808603240f881d1030a119435340d181a203ea3ddc1d7072a0f2a3d2c7a503091ee61ea85ea8f6f0f542f947b587aa130a3d9c3d50ba91ec62c0815d0a69119e1798467071603cc1f647af8afe057429947ad8b0e057429d47ab8b0a057429c446b81a61922233c38b0df211ac2338061092a061c0e8860e8f3b077c3ce47a987b214523d3c2cf0f2500460088015024518160cf857e821b034c08644d58c0a135236dc6db0ab91e96080846e8f3b16040cf85508c8b15340cf857c8a2b1454322855e8a2b067c28a478582021952235c2f307161be43c2846a8df30cc419246458a8a064426c45158c0a1502054c0c7034e1e7203ac0a900e90f461e88515033e133a1e8c19d034613621d2c18f0a2a0634288418f833a063c2af4049823a0124090414d820e0f440c2834f077a08640a68107069e0e5c3d183a502450866083834f044e1be410c82c30c890f461a783bd050e041c3d18123028a0e940838397861e06141e88396850f041c14382268f47004435e47a189f6090a3cfc161033a07b238fc20f052e0bcc38f443f8b9210fa3cec025055201fa22ac45500090b4e16982f106051e6e03782af0519026604c809b060d0dee175837b07851e6615683bc8f2f031c0fa40f589221d5a000c0f701ea000231ac711059718d416547958c2611423c9c3cd091a0c0a13bc05b04ed1e4631e87108e1b0d541de438f869e0ef217ac34b07790bbe17a82ef07e10e3603a8186871307641f8432d866e0e341d04269871e0e241f84227869e0cb20efc2b3048d0526011826902921c341d04149866a083c11340b3851606240a480b303bd18461c586108f1f08ec1638054821304240c5478d84ca0c123c5c46108b2184c3c181f486470e2c1914789892a1aba3c3c4210f0b10f41404783881a0ff403f8173022d1e060fa862b8c860c121f6c18503120744030862b079d00c614a83ed00611dfe083864482af075c0ab81f28efb03240f9426b85be09e2131c26b04c51dee32181f28ef309941a383a08eef0dbc1cf463b818e18ea38fc32308d610f413f437786ee090a1e3c2a9034e0f1a1ffc2d704ca0a84061871e878f031c0b0802504ca0d1c03f83ff07fa0fdc2158459074207cc1e383048eeb03641de811d02420aec024802e8e431c8414147738c7a1aba19ec20f0679103e08b840f00f91c7e18385798e3e0e8a253c4a70af20ecc2a14229855208a21efc3df02291b4636881f48ee302e40f7476f83e20e8c3b6c3f7085912761568288800f016434581f5000e12720b7c14701ae04ca0b4c16f02d11dae0ea817a8ed3016c13c446d87e6107a02ac20904e9006e00d805500fd018e032806300010cf619e80f903260c9c23684230d7d1d9e103827a8e8707443a143c985e60f223a3c25104a61d1c38682268c63058431847658a920d342ab462d8c5a1c423b1c56b061a11e23b0c15303ae07b2253c30d094d1d7e0af80c503e91d76062826e8eb71cdc03e40cf822e033c08a40ff81fe045239bc73702291d6618485d28eaf031c0f74755875e153a3a9c1d302c206ec0f647518b6e090a3a7c65f0aa91d161be87448e9b14f41bc85388e9706fc3a4c0c303dd110e0e984428e8f094412b83a08e8b0e042f9423184ae09541e4422d846208b4025802c8e2b074c38840bd817a0b5c13287148e8703cc0c2474187160f22180c3a106020f3a1b5c38906d60e7a317c337071618ba39fc37d07851cf639c867e8e770c4432c437586ea0f0a39cc30d0cb10f762e983090d0d07e61ee81f8850f0a1c0c4473781e601840c5470781c61c1a39ac1cf078501c6038828c8e67109c31e83ce8e63038c345472f83ae0764137472d86a61a62395c37f06ea) (ReplayFast.packedGroup 6 0x10f422e83f303e6055c1408305060601141cd806505a209bc128840706c20344192403d846a0ddc1ec857d00761dbc2d1803f09ba01c42b1827d007a07441c64073846a0ddc1ec857d00761dbc2d1803f09ba068c14980c704320bcc307849b0932184c22e81ef060606e408e407185e6075413686290c1d00fe0d1835b058603b201dc25b04ba16e401d82b5051100ee12d825d0b7212742db83d906ee068c12f803b00e209a42e081df0b460f7c11a8335071613742be83b10b7e13641c0803e80e300ec1b485b906ee08d41ec857d0ac607540f082b30b460ac42dd8265020e0e2c19a839d0f2211ca01dc5b907ae16ec26e8377046a0f642be81a303be168c083838b066a01cc057823507ae16ec0d181df0b46099426e825b04ba12742db82a3018e0ddc01f803b029e02f41d084fb08f6073c07d403f846a099406381a3007e08fc298815d017a048427d81d103a61b1c2ba8133039a06c201dc25b0346077c1eb8377078a08f401d807107761b6c21b4121849207ca083c23504ca137412d825d0b7212742db82a307b215f406383770346097c2e08309020e089c2df8563024203cc100833f03aa0a3c030817f054a107c210861d00420fbc22e842704461e340ab82f7072d0c060e1860684af0f8c21c41038206089a0d1c02d0a31041e0168519020e0d3c37f402d8a9a00b41d785c8805b153412d825d060200b42dc404d818e05840d18347004a1e2c3c6402d8a9a01341cc810f046a00ec18485c104ae0f5c2dd83d30b961dbc1b8802c84af095c1efc3d70b75095e2a6823507a6172c3b7825687330e6415f85b7076a15321ccc3770a9a0f5c1de85bb009a0dc611a830906a617043b785a2827b125409e42578b460aec12b4301893a095e1da85b681230674048424d83860dc405142498eda0e8211cc0f307bd08d606683d50b8907963b98426819b17241d580cd0b7d00b601685a283c3096c12e828882c707143a4413981920f92039c25b007a0974039828e823f1e5413f402d805a199a081c103086d03b6015866681b306340ea817881ab074435740cd861a10da051c15901c604e202fc0a300be0f642be405f87b215140e6805f05d60f0c1bf80ad87661612051c311060200be0e6802f07860bac186805f0a9a01361d985be805f01342e0838b039a0f5c2dd854d047a00fc01e823f04720f140f1802f0e4607840ea818d0d7614c40ae80918386188a017c399047208fc048825b007e097408080a3070216fc01785b90ede058c2d1867b0b6d00be14486c103be0eec01740a3820205c41c2409181da03ac1c2404d809a017e1898474809b00d41e281cd05d60f5c1e1836906fe0934125824901b2035406d81b1036a0244056804d04ea0eec15f8256809b07440f1804d0436079429c87ab0aaa17c42f385ab04c2070c19a86a705120ad4272404d80060d6c11a805f01460334026811e83cb0ecc0f2448b8b0e0ecc16642618be209842f34475839a090c04980db03690c0618083d3061a17da1bbc3d30b950c061e983b30ab905c6076835502e1063e0c78545032615020e4c61d0c7a1dac37683cc827b10ac23a830103e500d606a81c9091604b401a8377027918c62ac81610a1d18461cc84d5067e14822c4c5e70b0f0ecc2a94035891600d22bdc5830b1215ec2c6876f0b0d0dde1c18376806b00d434d44a98a3e145c28e84a90a4513ae2ac87110aad0cce38e856886630cc419985f1066e17ca199c333068217e2198c5210a4a0cc429144d589aa0d041a385aa89ab17cc1a185ae85cf08141738274897f015c05d868a8973008c37144a98a4a1dbc294448b8392024c35a446785761822232c4710d5d10d61d785708863024c0d9436586ca06c220dc5f703aa15aa1ffc4310ead0fe624581b0854f06a415342ef802a1af2152c07d083605fa08fc047023d058e14984668293058c0a44229834e08a2143c19d0ea509a61a7828684c7068c3c14149868e052212bc0d50ee902f615280bc84ab095c134425184a2098a006c25505dd0006006800080c7002c0314007833e001a052c01501490cb600186de82ab055419643d1866218421dfc1a70ebd0e5e00783f886db1d143a643078a62090a10ec5c90485005e00b821c8437005c10d42fd81ae042a089c33702c2044a0fec05103f90b56107829f0e4201ea166c5490ede1542130c5ab0ede1772117c1a70c6107de14882a9052e13ac36485e2834b0cd41078434832302bc0c881a50d3d06f639d85fa832302bc0a2c4a30d06156a07dc45d023a0c1a057c0fb07a2051407d8677043e064417e83c5015e098434382ad09aa060e00980170519047616783c2815f06f407d819f03220d540578799030604743844183802612a40c18010823b0d5408e8004837b08bc0c8411d8d8e03b40fb811c828b05141ec8464828b02bc0c88399069e041c14387a3028a0e5a057c19100ee02bc33b81bd032109863b781eb876617720dec077037a1dbc25c86df08dd06f603b81bc815f041c05741bd897e1b7c37e40fb8cee03ec19a833f0e9d03ee07d8077032219dc37c850f037a128c10f82fd078a135434c4105820a076c0c241e58762153a0dec4a30aa21dbc3bf855681f719dc3c786f90a1e0d543cc854f0cee099415483b70c8e078c06380fb03ca0efc39583810a5605741ff83a30c8a))) (q (ReplayFast.packedGroup 6 0x1bf206ac345002201c409182c301aa1b1c22f876f0f690356148806105e60a04313849501a9048e041806d05860ad41be87a500260604091814302d201040b582d102e211ba1bec35506b20b42085c5510a92153c27882f302150b361668558868b01c4008866b057e0d121bbc557076a174a1a2c655076a11da0dfc1bf037613c2173c551038a13fa16bc729041e126421e82e685a71dbc261426184c217ca168c5dd09161782008c011058b0d142f641958cd61212008c011019706542c5401185de0a4415280110b8e167426285fb0bae193415785b105fa083c17980cb00c20a1431384950e52129c14783770a110a3e10782f3050a189c24a844908ae030c16980c1015e0f241e687bb07220e22065c5d7055e0bf417785fb0c9a16c414880a185e6083c38d86810d5d0216179820f0e360bcc107827f01860bcc22884490c26115c0f782fb05a6030405781d707e20e441e44027841e1c6a008c2a500e20bbc008806f0106009c1d783ab0aae0b342aa855906a20b12008c2a50022009e15e87548023004417982ed05de086c147838c80230a9403882ef05220ebc25085470a96155c2a4854f06720abc2a88085041e1c7c008871b04fe0e441ca84f1079a112406181d908ae02bc16980c107e1004602d8027002102162a485430aa2083c050401185d21aac0e686b107860f6c02083a9074e0042013c02701960212162c13f0ca90a9613883ad0d11042e10780c305ae0f9c17340a18e361ca2038c10b00e215142c582bf0e1101c608580710aa60a942f6407182160bbc038855b0aba155c15a82c3059a19ba038c10b00e206740504071821601c4301811f857e1762038c10b00e2028629382bf0d5101c608582ef01420ed432681af00e20ad415f837d05f901c60e280c30c9a0a442fd85d70b620abc2f182f3041e047c03884a70e5209be248803e823f0bcc0e280c302b2047c0fa40718a7e072c03841af8a120afc27e40a182160bbc13782d1076a0bf41c384a703a61ca424d8613084a1e7c01f81af016a023c05082bf0f6502863268097058a02f4076805b01410e1e17e864d06ee0afc1bec5d30b4a1dbc3d94377839a09dc16242fd8bc60afc2e64147836206140a382fc85a3042c15a82af0d1109be0dd81c3094e00cc1da82bf04dd00ce01983da83f707ec17385948217042c0ca423787860de41ed410b868a08dc37340d781ae042a11bc2d106ee06841778291024a0af437b83b90902121c224845d071a0bcc1bd846503b2075c1d785470a96155c2a484f10e3e083c06080c30722112c1f280af046d0dee005800f05090b461bb81a1076e0bbc1488125057a1bdc1dc8373091e122430984810c7a0edc18382d086e70ba40e782b085a30b441d784430a850c1e244841505d207341e1836907b60df41bd8373070e074435081b10126049c18387270147070c05143878912184c240863d0d5e0e1a1c6c3af0aa10e1e2a883710a690e0e1dc83ad0676174a06bc18b01ae06c20e0c0c30e9607bc0e0854285c30b840504377855e04921b8c1c302b207b2085c18b0362051c085436183520d3e0ac81f486970c4432a4195875e1512060c0c103290d161d78552864b072c3284215842a02bc182815f0db10bee0ec877085cf0bcc13f425384a61c3a137c2e30a65054e137872f02a607ca171c02d08ed0b4629a87290a590ac61e182ab86fa0f6a0d0c1a10352143a113c2270a1d04ee061816102750a9e2ec855c854b0afc1c342a386121a62150c74b052712443944071829e10bc22e83030f1a0b3c038414f8a7e07bc0fa81d102c21c0c0a7807084ef0ba41ed86b707860bec319843e84db056439842698306186212fc44f0f35097637785dc84b709e412bc2cf060509461a482a6849f01bc146832b031108fe1748276843b073c1e1830b047d05b6171821c827f040434a413b8f1a190c0fa408d811a0a4c15085a6811b173414b85a4805300a4065808c825f05843bc412b80de0a34078c3bd069e0d6c10d40ed839a073c25384430a7d00ce26381b9038a070c0dd85090a7e129c016837d025605b4019813f027604bc11f80ed01e109260dc8581038a070c0dd84ff0a6a129c02d82e9088a00540954245805a11fa121c38305d60f0a0e0c1c1038a06ec27a41c18ae6070427b423f85c20bac10e423d817a09e211ac2ab05cd08560b08214809300b402442278376144a111c1c5017a03b2081c10304330b9416f830b043908561a28616841305743cb4201818e18ac0f741e18df61c1c2864035839e0ba41e1827507060822016c02d006905a60168168834700b412140a5805a0292095c02d02550106016804082ff095c10a4157839614fa0a7c2df05ca0872025c04b009e048a08ec34f06961482083c5230cf616b2081c2ab0c11034606885f281f70c4424240ed8372070c328853e81a30ec42ea40cd85d21b0a05ec5d705d21422057c303048a0c12039c2e905be0b943d040718a7e1cfc2ff403f83a600fa032c31105561bd434240458bf60d642fc403f837607ba016c0cd07be068c12d825f005a040c2e0403d869e190201dc2f30f0d00b601d8377034608d43b785a306b600b433c85b6805b0f642be823506ee00ec3b785a3007e137406381a304320e2c179802d0b2212bc127829300e200f430780730936126424b83690c26) (q (ReplayFast.packedGroup 6 0x43c05086410cf600cc1ac826102260184036806f05e6046c08380450a0a1bf413280c3038a040436383050026074423087ad0dad046e24585070b5e13042cd85c3051d044e335846f08be0b4c37e40eb86b6082a060c0110d6602860088029004e021e386869880df0b442ef4027804e0b12019c06f0cd6097a013c0cb05de009c1d9865a804f00a400a803301d6004410d86c902160284179855b0942151c2a585570a9213c414e8339041e009c061871f0a2a0e441ca8457079a03040ec80868143086c1d785c70b3a13142fd85b10a1207dc14780610141042e1c685e2806700a400a803301d702140158357027e0012019c033010b19a42fa4033802200a41ed821b0d9200cc3598377010a023409285b105ae129a042c1250bc500ce0e6803280930b342ab4041821614ea019c351020a005435b804102d21102014c029006600441de855300920d4c04840498052160c2a98033002202142ed804905ea02461d985e6809316a428f819d0f7205841de832f07aa17a41ae838b041e012408f8577076a173c075853701c602440e8818501e6044c205832881d7072c328808385be0b940414049838a14040dd81c30aee012429b408580221b24091821a805300a42a280330022021417a80ac810b00a40088033077a0f542a2804706a602b2023c21b0af61b242c04029823600a42878047006619041d9811c808f00cc08d83d50052011c28786410d1e12a2014c0110066046c02383d50c820cbc014832105ea02142a887650c6215642aa82f3052e099409680b30932125c22e83f70f1a0e8c061836906de13c4075852a825b0f542ac83210c821d9413280470aa20a5c17a8555065e1acc27880c30f1a116c1fb83a306d20dbc29581cb07860b7c172830f0e4d0216019811b0022011c01482f507aa04ec00880330d66011c17a8641069a07ac179819d02c202141d985ab0a060a5c0a7408585ea0714359805a80530f5432080850aae15443188559059a0bcc1a985550052129c05981d3093618bc309836906de14ac07584f1037e18fa014c64107aa155c16683530aaa15641c586310aa20cbc01484f1018604b4097842708e607c41cf81d106de051c0a5c1cb0a5504be1c5861e825b0f542ab82cd005213c43208559071618c42a884a3065e06e40e381470a5607440ee860f092e0fdc1cf836907860b24310408587aa19040ce808506a604b425381d3037604bc357849b0c260a1c09dc3b30be504be2ef811f0bc104b6320808506a606741ea81eb05e600a409683b30be217cc28181610e82030c24881f4825b071402dc3b30a0500a600a805b039a1adc014814703b60102042c19d07aa19041ae8317025a021425381d30d5e126c3098443050e1d2c29e836d01d6141a042c2f3033a052c097861b052e02142fc813b0a09053e13280c30f0102163b784c10b36170c0428506825f0734097414b8372071409781438a0a141c3b784f8825f0ba411f831d078504b60ce83d50bbe178412485a702c2047c1c584a7025e11f4309879f03ea07440618147039a13fa08dc01100660bbc08d41238022093a08dc11b06ee0f541de869906a6186c16683b50f661dbc2e6411f82c21c6208dc3bd0d921cb410d410b8a6a14bc3b7853c814b0ebc2f64033814a00cc0de40d5833a070c071865306e102ce2a187290aa1029601983af013f0d2c2ab403380660b12045c3ad0afd00ce01980ca810f02bc30583f08067004404480330116149c25381d3010e016c2ad8509013e067415085e2810f004419082710ab60674043408b806600440d0808b013f01bc059818681170ebc2a885430a1e0cec0534033811200cc02d808b0a4e156c2848659033a027a045c48f0066022402d8047071a0a6417981a106760ee4244861301161ab406183af06c207bc32a852b03a2072c35d408b8676022c1dc404780de062400a868c8067004402380a50bc6149c262859d0b8e022406a855b0a12067401980850b620ecc08540a5891e004402380a505320e32052c33b034200440238089077212042448487060e1124309845d071a07ec179837b014a1d8417d83af0a9613c404280c3042a1b4a052c1a10022011c19d808907720c1c1c682f30117121c22e83af09e2030c12b80d281130a943aa85d6808f01bc0458089008e0292075c2e90e69021e25381d30bae03ac04b81c1084e18f439480870bc503ae11e85d6813f030c0e2855b00a209b429f812d01d6072c21486bb036a105c0ee809f02ea08dc0a54085852e0212085c7670be903ae0388157029d03560e68276814f0a6439484710771021e037828d04360a2c13c827b058e08ac17c80a7010d034e0dc81c707860aac295407387020c2c0e580730785020e18581a280e3070c1a74011802201c408f855c80e300442ae8011005f0ebc301401381d6046c0b3816b00810046008801300e20bbc2f48195056a176c16185a9041e12ec148806100da020c141844d07e600bc06981690bd60cd419140d381a61212017c35506b2179c1e885ea8027004416182b500e20bbc1a2801300da020c01785810af60d640b4846a805f0d1400882bf00e20bbc017837700c20afc16182b50522042c09183b50b4a16d42598593051e13f2017c34500c2004415a807105de0a4406a85df05e60a0431384950e52129c1ea85f9005e) (ReplayFast.packedGroup 6 0xebc2f1802704e2142405e8768802306340ea86b3075e0044284400b809606340ea801d04e200040878291055e0af4005802f075e171c17e85b105e600ec035804f035e02f41d986af0bea126c24c8013046e184c2118425087a14fc0e681ed0172036413f84a7028200dc10781ad081204a407e404f831a0754013402f84e206e40e281c3075e02f4017404b801a10d200ec01d0112012c00080870111012e16185a5056a17343d9876f00dd00e612c8039009e0434025401d8002022404382b505860ed41ea82a30091004e1c0821c801f073404540018002154c00980010b06147c0068569001e17a41848090801f0754007401380020292007c6350f71000600085450c920c340564001801a003c00083a50a1d0006006800f0a22004c000801d0a3a143c28881d50d6613b4013c1e502c500760ea86b309da143c008c1630102109a007c00d031e004400780130002003400e85510a82075435981e500d10076008800f0026000404681d50d66009c21381630039009e1d981d50c3a18f435f86af04b900761ea84ff0a0e0bcc013801c808b06c402281b4811b0044009800f0002003435984f3011a15b41d986f2811b030c0e2808d084e18f42b382f30e820302046c1f502c20302036c24b07090046006818f00260004359800f001a00442a081d500d2109c25a809e80d313c406180a103e500460098001001e003400881d500da0204213816300d102060ea81c880db075407c86bf083e10741f98495079a0bb424e820d064e0cbc3cc40698d66007624f850480230ecc3b1400f803a143c00e855b001a023400881d5001e00741d580690bba12f417982990d5e126c24c84950c26108c21e848302f21afc306827f04a20ee407b825302221df2034c00d011a07542a886af0936108c35f865e802300740068540801f0074287801300021acc13e801d001a02342ad83ab0a821d3c0ea80f90676004435f82510d5a107c30e841d01860fcc2138495064e029c11883cd001e084417b843302a500763488069001a0e94009801d04e2003421a81d5075e088c2f186af0936184c1b881ef0a7e030c1b9850880d3007400683a500260004359843503aa09c41d785090446030c0f781c9084d004e00980690a8900ee01d817a80d3004c38440478e2e1d2a009c0130a1e004c354404581560252011c16107161ccc0f94013808e004c01187b3008a01ba023c3b50026008c0ea83d50ab2011c316809e808f027c0c98080808b05840c981d50d7e0e2c19b841d0279009e0ea838b05960f3a005c00b096d008e0068565001a01b2009c047008a004c01487390027004c006808d075a01a4011802680d316d425981d500d21732011c27d0612008a034c6af05320bcc0ea849b093212543098423087a120c1c1825107720c8413f8179042603dc088843900d207ca05cc0c902b607ca017c2b10a7d008e2da84b303aa174c07c833b002200bc1288179083e187420e83f3084e125419383cd04220bdc17f843303e6057c0a9400180020afc1628001057e032c00082bf057a0abc13880230522003405c80c3017e1444293851d03aa065c17983ab0d5e1e4c0768520817f003400082bf055e0af40118271017202fc04680d281db126c1678613046e06e40f740d38522034a075c1610ef61e32069c1d50186042c17986af0f26126c167861303de071406940bf8ae20ebc2a040b989e606bc27684ff09f207542328250814f057c05f81f281430f543184069817204e2009c00d0025008e0118001057e0b12011c001057e032c00082bf001a01a40c7802280d3123c293402380020afc15e82e90046073403480a1075e15242a18349014d02860e684a7052603b2034c2af057e042a011c237003a196c2aa401d875e19d2000c3ed001a00041d2818f0a1d000600086a90a1d0006044800d00021c242a2400181420b0c15a81d5052201a42a785930b6a17342d2833d0ba60f5418485d509aa17440b0878901ce103420e8627022e1834011801d000101a60ea8069076a152419e82a30aad002e005803b02f903061ea856e814301b42b2408d811a157c0cc858a811b064c0d48570805f175c01785d28117024c170408183aa1afa037c2a30ba501b61da854080d30ed42a8400182f205ec03480008023075400840478116162a022c6930a3500be0088382805319fc2eb40138ae20eb42b24011896a1202006c011002600342ae80290e1a1ba2014c013005e1572006c01300221574022800d05ea1ba2006c0130aba011401486410a52011c03680130b1a142c0e285ef0bfa00a4320832f002206742cf84c90b66086c36485e5001a0f54300400d841e0a5c061816104ca07d4215842d085e10ec1fb845d09721de41d181550f1a0b641af800c80db0d4c3744047805200443594045802600ba014c013054d009e1d585d0802700a40088027002601141c786410cf60d6402340458afe1c342564013802200a4013838f0026154c019c70d0121004e013802900260114320867b00660d640244045802600a401380110a9e1c3434b40138052009c008870d002600ac0508641023206240408636802700a401380110e1a004c02286410cf600cc1ac826100da0a5c2d6848b0b5d01b6386867b0c820d6403740458e1a04ac00b80eb0119004e0608029004e0054008870d076e)))) (q (q (ReplayFast.packedGroup 6 0xd40b080be8027026c05881d703aa074405e82ad07ae0f5401a87250026079c02781c5094a13b424985070552013401284d50dda103a027c2ad078a15042878553015a1564278808f09aa09941e3820d0132027422c4013817a0ab41e283d5006a004c03680b8806b060c1748035039a00141e1804f04e902e61eb80b901520f5409d40b987ae1444286808f03961aec10d832b0dea062a054c05902c2009439281f50da210ac073849307fa179c02b80a880db0ab40c1813501720ba40e68005078609d41ea804f862601b2009c5410a1e15542a584a1017600941a1852b02961aec00983d50e060c5427885590c620c84117842b07fa103402783d7015902f61e281e3017a0f5c01540bd8086153a04dc0bd016207540e8807703ce07a401b809b0a9216942b081c5016e13e204dc077078a00dc06181e301360f5c01580c501920072062c1c505ce129427682f307aa0134283409b80ee06e42a0850f0aaa15442a780b7004a0d0c14f83d5036613c42ac8075031603cc08a84110802117403f809b0d960232061c1c3038e15042a780b709e102f605881d503a201dc01b80bd0186145c2a485a50b56158407380b707aa13e42d7816100dd030e06280c2819302dc2b485110ace0bcc02640c5818a0ecc29085dd05e601343db40c587660f5c2f340b7802602da061c0770a82143c2aa852b029600941a1801307aa06cc27885590c6201d41178239031502f60ea80bd0cfa15aa05ec135006e074403b80bd0a2e15242d281590e0e02dc05fc06f09f102f609a80b103a201dc34c80b7017202ee04680c700f902e61d986fb0a42140c0ac806e80fb143c2aa8343004a01f205bc2e9039a1a841e181b100ea0d940b7818a816301dc0cf803d0119025e1c581a480fb039404b4061841e0bcc15480c703a206140c380f300c20a14228844d08920fa41f9845700fa0c141108326812b0ab41344015802a0252056c5490552154a040c0810b52020414d85a6815714541fd40a7814e148c1a385ac814f0cd419b8516814b0bb424e40a3806e153a050c1d7033e018c16a409f833e02ec02b865303dd0276154802507fa10ec05481fd0449025e0ac86d0812b0cb4002409382c212c4366863a811f0ab40cd408385e60ffa040c2a9053e176a006c2dd02d9000600680010e71003600085f50d460006000800d099e023c01b84df078a091c1de838f07ae136c1ac84e709c6004404984e8801b134c01b84df0cba020c32e800d07aa13a41eb84e30cc2067401b84df02c20e2c08f84d7012a11f4309879f03ea074406184cd039a020204ac77908ce136a047c4d3006e137c32e864f0572138c047866080030f140f183d70001024e3b784e0811f0ab415d84e10ede136a046c3d70aa5022e2ad852700e214fa044c1a7033e143a02ac36701b60c52027c177034e1d6c027840700a9021e03a81090ce6062a040c43100620dd40d1400f80a2003a03cc1cd039613ba026c2a9009901c60ce807080df067c037401d839a0072008c2ad002101c60e1826c80df071425f4013839a004a035c1d3054101a60ce807080b3087c3084055816e1d72027c0cf01fd012e06283bf003e10ac1fe840d0e6e01e2023c15d0eed010e1d6873d006f0f5c01b403d89a600f40d5855a807b00f42694037878a078c1388036807b0644337403185d600c201cc355070203ba01bc02b0cca1a62018c37f078500ae3848089076a1ecc1da85cf0002137c0638605011200c40158037094d00ae0dc80c70c0a072c0e6802b0a661ebc27e81d103aa082425f80570aca10ac07480e307fa174428d81870e1a0184148807a80630ed42e7800109be181401884fd0072129c0e9804700dd00e627e85cf09be00ac0e881d50aca0fe40d9808f0362071402b80c70c0a14cc3d7820904da12fc214851b01d210142e8809d020a1b1c1678375026500ae27e86050056058a018c3b50002137c01884a70b9e031c3028037807e109c31e871507b900ce033803a806300c41da82e2801710bc22e84270c7a02bc005830280630ed42e7800109be031c30280890a661ebc0e18209085e117401981d103aa074c0ec81d70aca129c35b81b30362024c018851b00be04140c3813300ea0d940ef83c30b4a0b3c2014031824e18140e185cf041210a42098097018e16d425980e304da028c126813700b20da401883c300860bac32581310ea100ce00083b509be181429981c30b9e0824015c4270c7a1a643888758803b1b14009c243005a1c14350809308a900360dd84a7038a13340e1824509a1002e00582db08a60f841e683cb05ee0e4c1fa400b85e20f32000c0010aba000426583b30dc900060058553001a002c0008013057e00ca009c00b014900361f6800b80161514005801d0002003401b858100560afc01e83d501e2004c2bd4037803a00041578011005719c4005c01d00020034005802b057e00f41ea80f10022004c024402f828613fa015c14500170074000800d00160afc01e83d501e20044009802703aa0634017802b02c6109c31e86af03aa06340b184270c7a0f542ef87110bc100ae1ea803d028600aa017c2bf0d6500ae15f86b309fd009e2b6856f0ace1dbc2b04013857e00ac1ad86e10466081401c401181e2077c24e828d0e1a02c417c823b05be0152005c00b009606340ea801d0022) (q (ReplayFast.packedGroup 6 0x7e0dc85550296155c2ac82090eda0e2c023401d800e00dc1eb80230036173a009c007002600561eb824705760052009c007017a004c00dc3c108cd004e00f8007017a0aec0dc80010046006c1ea80130a3a14842928009094e072c0e6850d004213b2009c1b90002009c06381cb039a0784012801d05360584037801300f1009e253800900c1003e0e581cd03c2003c00ec53d003a141a012c535003a13fa00dc007017a008c00080c7003e09c40dc821f0a1e15442aa854b0a8e002414d82f3094e07340a584f101ca05640fa8429085610b4217846307fa0fdc22e801b0c1602bc1ea855906820dbc1b581f90635008e1eb8588803f02240004015878a078c01580a280270bcc038806900a210bc22e825a80230ecc2f8400f82c201bc02d4007800e1ce400386a48013074c03e4007801202f400383d7078a0042003c0bd0012001c000800f07ae008c25383d50046002c040801f002606ec0138015004a01b42b486dd083a125438a86f0804b06ec1848024804f06ec040835502ee0c241de80250062010401c82730ca2073c392804f007e01ac0178426804b176c2ef875709221c52011c00b01020d5418483bd07aa008c01280410386009c01880830bd500c61808427085e18f422e802f018e0bcc307878d0b5900be2d480970bd1009e0f185a70bb617842ef87b1018e099419a838b0241009601c82730649008e0248552801f0024003800107ae003a009c0810a92154c06380b3091a00ba007c3d500160204007814d002a004c2f085eb006615ba00ac0150ac1004e0a683110016018424280c705e61e3422b863d07d60cca007c00b010209840078027002a004c2f080330bd5005604085a7006616a2009c00b0102017c03380330bd205ec23683d0801f01dc00a400b80ee078c0cf803d05810026004800f001600dc04a851a80170024007809507aa000400783d7034e001c00580370baa173c0b0834704ca031c090838b0eb1003e02683d50002002400383d7006a003c31c82ad00261a7402883c70b11004e39281a702c207cc217845d00260aa4049878d041a0292009c1a70aa614040e280a8801f135400580d1004a069c02181610ba212cc2c985cf0c76031c1548265045210b436780eb024207fc18c83f705ee0bc40b282548017010c2d24009800e0004009800b094e0f5400483d7001d00261eb83d50102069c00f80090a92169c2d48293050d007e2ac85e10bd606ec03e4009834e012c0dd82870012047c213863d0d5e1bc2005c00b07ae0f54007c3c5061212a2005c0bd07ae002c2d385a905e6016406381a700461892005c3d507ae020400785590bc217ac06382f30016038c29e87a70649002e2e184c10b3609c4005853d064a007c066400b818e069c0e180690402027c133800a801f0f5c04081a70096014c05a80c70e4a0ba40e68031064a0dd429b81a3001e0352029c161068e009404081a70d9e07cc071842b07fa01fc184805700e60102013c0270ad100260b08347004a069c2ca84b70bb6031c132809304520f1c36781210012014c06f838b02fd004e00380010026129c031863880fb03d4394407b878a00ac2a7406387aa022400983d7010200d4031851d0a3e089c036c26505e60802031c061004a012c0b08287084e10ac31e840d0e521bac2f340618bba017e1d9855080b30f542d7401387aa004a00fc1c5013d004e34c83d70102022413880130a2e15242d0858f095616ac2d385af0b5213540b080e705e6031c31d806f0d9e007c0054013802600d609d85588027004c01a804d8cae148201ac059011200d417483c306d2012c02680c701210136012816103e61b3c21580e704c61a9c2f3404b8aa2154c17980c701d500d6012816100b2022439281f30d9e10ac21783fd08ba01fc0178173015100be2a887430aa5004e04481b9039a1c9400980a90cc5004e0dc808900fa052a003c00103a2074c0ea84a70026001c017803507ae15a41ea8309004d00d603b86c7020a061c0368075026a06dc1858132800f00040e984a70026001c017c0950179001e00081d3094e004c0ea8035000e14442b0856707ae15a4179804d0181001e0e88013017a00d40588077016e0f5c1ea872501020f1418484a9000e16bc2f085f90a0e17ac01282f3041e015c055807e800f0f1425487250102075c0e88161014e00bc2d0858f0b4e13e40e2805700de08bc003804b01be10ac03183fd00f500be0b08081004a1d1c02f802f00ae0f1a02fc1610e4a176c2cb85010bd2071402b806f0716052400380df014100d61eb855307aa0c24024401d80ae01c2009c3c50026007405e83d7002100860ae80e900dd007600981d503a200d430a8013006e07540e880770d3200d401081b903ce07a406181c507ae020402f82e9016e00741e1856b0ace15a41328369067e0bcc2bc830480bf0f54027402183a20754009869900ee008405b80c100be11e2010c1d103aa004c01a80b103ae0f5c1ea80210bc21ee42b7814d00c217e2010c3d707aa013c392808100ee00843c2806d87aa0f5c0a6818700ea06cc0e58041808214da010c15d03ea001c21583fd0041013e27f84f30a0205340a1402180ae01bc03f807b01d2038401085990b7a018c2ee40358a820f5436a80490119004e04d80130a2e15242d580e7006e169415683d50b5e) (ReplayFast.packedGroup 4 0x343044005800e005405e8013000e0f5415d83d7001e000403280110a3e148c29280c70112143c1348007000201dc00d8005094e09bc3884011817a004c00382bb04d200041eb800700260f5405e82bb001e01dc00d8589000a129c01a81610c76109c31e8715002213aa002c183003a0ba411a83c3000a0d8c0168384803b007418a80db00ba09ac022401d84820d9c022401b83a2074c00e84a68027001c05e82bb0e26001c05e800100ee007c1ea83d70112006c00b801300420f140ea867d0835007e00f80230e02195c011c01f06120f5401a8001004a008c0b0863b084e18f401386af0bb9009e01180250002058431d84270c7a1abc02f4025803e0f5c07d40238002007c03b81d103a6129c00780870365007e1eb8007017a0f54000800f00ee005c009801f009a00862c480350002058431d84270c7a1abc38885de803f000403b81d103a6129c0d9807501ad006e28f851d00361442009c2bb0025007602a81b08037019c14d81d50075004e1a982070459003e00380130566091c00383d703c600dc03d801b000e004c0f183d7056600dc03d83d5003a000400581b9001e129c0e980350eae109c31e8715003e0f341768289042e004200fc0650aad003e00080c70016001c0e581cd00ca0cc400f800f0a1a13b429080210a49))) (q (ReplayFast.packedGroup 3 0x192400083d308d100261ec8007898e00161d784a28003003c0028011002a0014008800f04e2001c009853f0ab6088c000800d001617b40e584a70012040c2f14013800a003c0088015000a001c0078011020600142ad81c30002001c0078011001a002c09a85ed018e081c2e384c5043e178c14d82f30012129c0e6850900ae022c1ab80170bfe0de418f80dd00de05d404f815b02a210640ec829508ba004a00bc0570386031c1038209085610bc1fe845d061201fc18280170031005610c800503c6001c0078011001a0f1411b4013888e0a6c1798305015e080a008c0050d49003e0028739000a00a2006c2b70616) (q (ReplayFast.packedGroup 1 0x19b400240018cda00041ec8084800317d41e98000800b0ecc002855a800317dc0008584800b0f642a283b700020f4c2ae40038c32000c00380050012) (ReplayFast.packedGroup 0 0x30002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 5 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h66 h73 h90 h92 h113 h126 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1726,Z3437,Z4164⟩,⟨Z574,(R (R Z2193 u41 41) u59 59),Z3858,Z574⟩,⟨Z945,Z2444,Z3973,Z945⟩,⟨Z1384,(R u126 Z2797 126),Z4071,Z1384⟩⟩,⟨⟨Z159,Z1837,Z3578,Z159⟩,⟨Z701,Z2234,(R Z3903 u90 90),Z701⟩,⟨(R Z1020 u92 92),Z2594,Z3993,(R Z1020 u92 92)⟩,⟨Z1407,(R Z2884 u64 64),Z4103,Z1407⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1901 101),Z3663,(R u71 (R Z333 u69 69) 71)⟩,⟨Z773,Z2266,Z3931,Z773⟩,⟨(R u7 Z1135 7),Z2660,(R Z4017 u90 90),(R u7 Z1135 7)⟩,⟨Z1506,(R u128 (R u126 Z3200 126) 128),Z4123,Z1506⟩⟩,⟨⟨Z493,Z2011,Z3764,Z493⟩,⟨Z869,(R u126 Z2365 126),Z3952,Z869⟩,⟨Z1200,(R (R Z2722 u49 49) u61 61),Z4038,Z1200⟩,⟨Z1604,Z3324,Z4143,Z1604⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1761 u66 66) u97 97),Z3505,(R u1 Z45 1)⟩,⟨(R Z595 u92 92),(R (R Z2217 u105 105) u123 123),Z3864,(R Z595 u92 92)⟩,⟨Z958,(R u121 (R u113 Z2516 113) 121),Z3977,Z958⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2808,Z4075,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z185,Z1844,Z3615,Z185⟩,⟨(R u71 Z742 71),Z2241,Z3910,(R u71 Z742 71)⟩,⟨Z1028,(R Z2619 u59 59),Z3998,Z1028⟩,⟨Z1412,(R u128 Z2900 128),Z4107,Z1412⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1934 101),Z3716,(R u71 Z366 71)⟩,⟨Z778,(R u101 Z2311 101),Z3937,Z778⟩,⟨(R u71 Z1172 71),Z2667,(R Z4022 u90 90),(R u71 Z1172 71)⟩,⟨Z1534,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4127,Z1534⟩⟩,⟨⟨Z509,Z2030,Z3789,Z509⟩,⟨Z882,(R u126 Z2374 126),Z3956,Z882⟩,⟨Z1215,Z2753,Z4043,Z1215⟩,⟨Z1609,Z3339,Z4148,Z1609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1787,Z3514,(R u71 (R u65 Z115 65) 71)⟩,⟨Z628,Z2223,Z3880,Z628⟩,⟨Z977,(R u121 (R u113 Z2529 113) 121),Z3982,Z977⟩,⟨Z1397,Z2817,Z4082,Z1397⟩⟩,⟨⟨(R Z269 u5 5),Z1868,Z3619,(R Z269 u5 5)⟩,⟨(R u71 Z749 71),Z2255,Z3920,(R u71 Z749 71)⟩,⟨Z1064,Z2648,Z4007,Z1064⟩,⟨(R (R Z1495 u89 89) u125 125),(R u58 (R u57 Z2954 57) 58),Z4111,(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨Z440,(R u37 (R u7 Z1962 7) 37),Z3724,Z440⟩,⟨(R u1 Z823 1),Z2330,Z3941,(R u1 Z823 1)⟩,⟨Z1184,Z2686,(R Z4026 u90 90),Z1184⟩,⟨Z1553,(R u128 Z3246 128),Z4134,Z1553⟩⟩,⟨⟨Z538,Z2117,Z3823,Z538⟩,⟨(R (R Z914 u66 66) u90 90),Z2385,(R Z3962 u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1232,Z2769,Z4047,Z1232⟩,⟨(R Z1630 u64 64),Z3384,Z4153,(R Z1630 u64 64)⟩⟩⟩,⟨⟨⟨Z141,(R Z1813 u97 97),Z3569,Z141⟩,⟨Z664,Z2229,Z3885,Z664⟩,⟨Z1006,Z2560,Z3989,Z1006⟩,⟨Z1403,Z2859,Z4091,Z1403⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1889 101),Z3651,(R u71 Z321 71)⟩,⟨Z768,Z2261,Z3924,Z768⟩,⟨Z1098,Z2655,Z4011,Z1098⟩,⟨Z1500,(R (R Z3077 u59 59) u64 64),Z4117,Z1500⟩⟩,⟨⟨Z454,(R u101 (R u71 Z1988 71) 101),Z3760,Z454⟩,⟨(R u113 (R u65 Z853 65) 113),Z2344,Z3945,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1193,Z2691,(R Z4030 u90 90),Z1193⟩,⟨Z1563,(R u128 (R u126 Z3303 126) 128),Z4139,Z1563⟩⟩,⟨⟨Z567,(R (R Z2166 u105 105) u122 122),Z3830,Z567⟩,⟨Z926,Z2432,Z3968,Z926⟩,⟨(R (R Z1363 u25 25) u59 59),(R u126 Z2790 126),Z4059,(R (R Z1363 u25 25) u59 59)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3390,Z4158,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1734,Z3439,Z4166⟩,⟨Z581,(R (R Z2194 u41 41) u59 59),Z3860,Z581⟩,⟨Z947,(R Z2458 u64 64),Z3974,Z947⟩,⟨(R (R Z1388 u89 89) u92 92),(R u126 Z2799 126),Z4072,(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨Z160,Z1839,Z3579,Z160⟩,⟨Z704,Z2236,(R Z3904 u90 90),Z704⟩,⟨(R Z1021 u92 92),(R (R Z2615 u49 49) u59 59),Z3994,(R Z1021 u92 92)⟩,⟨Z1408,(R Z2885 u64 64),Z4104,Z1408⟩⟩,⟨⟨Z334,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3666,Z334⟩,⟨Z774,Z2269,Z3932,Z774⟩,⟨(R u71 Z1163 71),Z2663,(R Z4018 u90 90),(R u71 Z1163 71)⟩,⟨Z1511,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4124,Z1511⟩⟩,⟨⟨Z497,Z2025,Z3776,Z497⟩,⟨Z875,Z2366,Z3953,Z875⟩,⟨Z1201,(R u113 (R u101 Z2732 101) 113),Z4040,Z1201⟩,⟨Z1606,Z3327,Z4144,Z1606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1763 u66 66) u97 97),Z3508,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z596 u92 92),(R (R Z2219 u105 105) u123 123),Z3866,(R Z596 u92 92)⟩,⟨Z966,(R u121 (R u113 Z2519 113) 121),Z3979,Z966⟩,⟨(R (R Z1393 u89 89) u123 123),Z2811,Z4076,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z187,Z1848,Z3616,Z187⟩,⟨(R u71 Z745 71),Z2251,Z3915,(R u71 Z745 71)⟩,⟨Z1051,(R u113 Z2636 113),(R Z3999 u90 90),Z1051⟩,⟨Z1413,(R u58 (R u57 Z2948 57) 58),Z4108,Z1413⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1937 101),Z3719,(R u71 Z367 71)⟩,⟨Z795,(R u101 Z2317 101),Z3938,Z795⟩,⟨(R u71 Z1174 71),Z2675,(R Z4023 u90 90),(R u71 Z1174 71)⟩,⟨(R u126 Z1535 126),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4131,(R u126 Z1535 126)⟩⟩,⟨⟨Z512,Z2031,Z3791,Z512⟩,⟨Z891,(R u126 Z2375 126),Z3957,Z891⟩,⟨Z1220,Z2754,Z4044,Z1220⟩,⟨Z1611,Z3341,Z4149,Z1611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1788,Z3528,(R u71 (R u65 Z125 65) 71)⟩,⟨Z635,Z2224,Z3881,Z635⟩,⟨Z992,(R u121 (R u113 Z2532 113) 121),Z3983,Z992⟩,⟨Z1399,Z2821,Z4085,Z1399⟩⟩,⟨⟨Z287,Z1869,Z3620,Z287⟩,⟨(R u71 Z751 71),Z2257,Z3921,(R u71 Z751 71)⟩,⟨(R Z1072 u69 69),Z2651,Z4008,(R Z1072 u69 69)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u58 (R u57 Z2955 57) 58),Z4113,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z443,(R u37 (R u7 Z1971 7) 37),Z3746,Z443⟩,⟨(R u65 Z840 65),Z2333,(R Z3942 u90 90),(R u65 Z840 65)⟩,⟨Z1187,Z2687,(R Z4027 u90 90),Z1187⟩,⟨Z1557,(R u128 (R u126 Z3291 126) 128),Z4135,Z1557⟩⟩,⟨⟨(R Z540 u73 73),Z2154,Z3826,(R Z540 u73 73)⟩,⟨Z917,Z2388,Z3963,Z917⟩,⟨Z1305,(R u126 Z2781 126),Z4050,Z1305⟩,⟨(R Z1631 u64 64),Z3385,Z4154,(R Z1631 u64 64)⟩⟩⟩,⟨⟨⟨Z155,(R Z1814 u97 97),Z3572,Z155⟩,⟨Z671,Z2230,Z3886,Z671⟩,⟨(R Z1017 u92 92),(R Z2564 u49 49),Z3990,(R Z1017 u92 92)⟩,⟨Z1404,Z2878,Z4095,Z1404⟩⟩,⟨⟨(R u71 Z322 71),(R u101 Z1891 101),Z3654,(R u71 Z322 71)⟩,⟨Z770,Z2263,Z3926,Z770⟩,⟨Z1126,Z2656,Z4012,Z1126⟩,⟨Z1501,(R u128 Z3095 128),Z4119,Z1501⟩⟩,⟨⟨Z479,(R u101 (R u71 Z1997 71) 101),Z3761,Z479⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z2354 u62 62),Z3948,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1196,Z2693,(R Z4031 u90 90),Z1196⟩,⟨Z1590,(R u128 Z3315 128),Z4140,Z1590⟩⟩,⟨⟨Z569,(R (R Z2167 u105 105) u122 122),Z3831,Z569⟩,⟨Z938,Z2433,Z3970,Z938⟩,⟨(R (R Z1364 u25 25) u59 59),(R u126 Z2793 126),Z4067,(R (R Z1364 u25 25) u59 59)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3432,Z4159,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1749,Z3452,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨(R Z593 u92 92),(R Z2195 u59 59),Z3861,(R Z593 u92 92)⟩,⟨Z948,(R Z2460 u64 64),Z3975,Z948⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2802,Z4073,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z161,Z1842,Z3596,Z161⟩,⟨(R u71 Z739 71),Z2238,Z3906,(R u71 Z739 71)⟩,⟨(R Z1022 u92 92),(R (R Z2616 u49 49) u59 59),Z3995,(R Z1022 u92 92)⟩,⟨Z1410,(R u128 Z2894 128),Z4105,Z1410⟩⟩,⟨⟨(R u7 Z344 7),(R u37 Z1907 37),Z3670,(R u7 Z344 7)⟩,⟨Z775,Z2270,Z3933,Z775⟩,⟨(R u71 Z1165 71),Z2665,(R Z4019 u90 90),(R u71 Z1165 71)⟩,⟨Z1512,Z3211,Z4125,Z1512⟩⟩,⟨⟨Z500,Z2028,Z3784,Z500⟩,⟨Z877,(R u126 Z2372 126),Z3954,Z877⟩,⟨Z1202,(R u101 Z2736 101),Z4041,Z1202⟩,⟨Z1607,Z3328,Z4146,Z1607⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1765,Z3510,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z598 u92 92),(R (R Z2220 u105 105) u123 123),Z3868,(R Z598 u92 92)⟩,⟨Z969,(R u121 (R u113 Z2523 113) 121),Z3980,Z969⟩,⟨Z1395,Z2813,Z4078,Z1395⟩⟩,⟨⟨(R Z188 u66 66),Z1865,Z3617,(R Z188 u66 66)⟩,⟨(R u71 Z746 71),Z2252,Z3916,(R u71 Z746 71)⟩,⟨Z1054,(R Z2645 u123 123),Z4001,Z1054⟩,⟨(R (R Z1469 u25 25) u61 61),(R u58 (R u57 Z2949 57) 58),Z4109,(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1941 101),Z3721,(R u71 Z368 71)⟩,⟨Z809,(R (R Z2325 u105 105) u125 125),Z3939,Z809⟩,⟨(R u71 Z1175 71),Z2681,(R Z4024 u90 90),(R u71 Z1175 71)⟩,⟨(R u126 Z1536 126),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4132,(R u126 Z1536 126)⟩⟩,⟨⟨Z525,Z2034,Z3792,Z525⟩,⟨Z894,Z2382,Z3960,Z894⟩,⟨Z1224,Z2757,Z4045,Z1224⟩,⟨(R Z1628 u64 64),Z3372,Z4150,(R Z1628 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1791,Z3534,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z647 u69 69) u73 73),Z2227,Z3883,(R (R Z647 u69 69) u73 73)⟩,⟨Z995,(R u113 (R Z2537 u97 97) 113),Z3984,Z995⟩,⟨Z1400,Z2824,Z4087,Z1400⟩⟩,⟨⟨Z293,Z1870,Z3632,Z293⟩,⟨Z758,Z2259,Z3922,Z758⟩,⟨Z1076,Z2653,Z4009,Z1076⟩,⟨(R (R Z1498 u89 89) u125 125),(R u58 (R u57 Z2956 57) 58),Z4114,(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨Z451,(R u37 (R u7 Z1973 7) 37),Z3756,Z451⟩,⟨(R u113 (R u65 Z847 65) 113),Z2340,Z3943,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1189,Z2688,(R Z4028 u90 90),Z1189⟩,⟨Z1560,(R u128 (R u126 Z3301 126) 128),Z4136,Z1560⟩⟩,⟨⟨(R Z541 u73 73),(R (R Z2164 u105 105) u122 122),Z3828,(R Z541 u73 73)⟩,⟨Z919,Z2389,Z3964,Z919⟩,⟨(R Z1309 u25 25),(R u126 Z2784 126),Z4055,(R Z1309 u25 25)⟩,⟨(R Z1632 u64 64),Z3386,Z4155,(R Z1632 u64 64)⟩⟩⟩,⟨⟨⟨Z157,(R Z1817 u97 97),Z3575,Z157⟩,⟨Z675,Z2231,Z3896,Z675⟩,⟨(R Z1018 u92 92),Z2579,Z3991,(R Z1018 u92 92)⟩,⟨Z1405,(R Z2880 u64 64),Z4097,Z1405⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1895 101),Z3656,(R u71 Z331 71)⟩,⟨Z771,Z2264,Z3927,Z771⟩,⟨Z1127,Z2657,Z4013,Z1127⟩,⟨Z1502,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4120,Z1502⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R u101 (R u71 Z1999 71) 101),Z3762,(R (R (R Z487 u66 66) u73 73) u90 90)⟩,⟨Z864,Z2356,Z3950,Z864⟩,⟨Z1197,Z2696,(R Z4033 u90 90),Z1197⟩,⟨Z1591,Z3318,Z4141,Z1591⟩⟩,⟨⟨Z571,Z2170,Z3832,Z571⟩,⟨Z940,Z2435,Z3971,Z940⟩,⟨(R (R Z1365 u25 25) u59 59),(R u126 Z2794 126),Z4069,(R (R Z1365 u25 25) u59 59)⟩,⟨Z1712,Z3434,Z4161,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1752,Z3501,(R u1 Z38 1)⟩,⟨Z594,Z2205,Z3863,Z594⟩,⟨Z952,(R Z2461 u64 64),Z3976,Z952⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2806,Z4074,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z184,Z1843,Z3614,Z184⟩,⟨(R u71 Z740 71),Z2240,Z3908,(R u71 Z740 71)⟩,⟨Z1023,(R (R Z2618 u49 49) u59 59),Z3996,Z1023⟩,⟨Z1411,(R u128 Z2896 128),Z4106,Z1411⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1932 101),Z3689,(R u71 Z365 71)⟩,⟨Z777,(R u101 Z2304 101),Z3934,Z777⟩,⟨(R u71 Z1167 71),Z2666,(R Z4020 u90 90),(R u71 Z1167 71)⟩,⟨Z1514,Z3231,Z4126,Z1514⟩⟩,⟨⟨Z503,Z2029,Z3787,Z503⟩,⟨Z879,Z2373,Z3955,Z879⟩,⟨Z1209,(R u113 (R u101 Z2745 101) 113),Z4042,Z1209⟩,⟨Z1608,Z3333,Z4147,Z1608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1773,Z3512,(R u7 (R u1 Z101 1) 7)⟩,⟨Z599,(R (R Z2222 u105 105) u123 123),Z3875,Z599⟩,⟨Z970,(R u121 (R u113 Z2525 113) 121),(R Z3981 u90 90),Z970⟩,⟨Z1396,Z2815,Z4079,Z1396⟩⟩,⟨⟨(R Z189 u66 66),Z1867,Z3618,(R Z189 u66 66)⟩,⟨(R u71 Z748 71),Z2253,Z3918,(R u71 Z748 71)⟩,⟨Z1058,Z2647,Z4005,Z1058⟩,⟨(R (R Z1470 u25 25) u61 61),(R u58 (R u57 Z2950 57) 58),Z4110,(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z1958,Z3722,(R u71 Z370 71)⟩,⟨(R u1 Z814 1),Z2329,Z3940,(R u1 Z814 1)⟩,⟨Z1182,Z2682,(R Z4025 u90 90),Z1182⟩,⟨(R u126 Z1546 126),(R (R Z3236 u59 59) u64 64),Z4133,(R u126 Z1546 126)⟩⟩,⟨⟨Z529,Z2061,Z3806,Z529⟩,⟨Z903,Z2383,Z3961,Z903⟩,⟨Z1227,Z2766,Z4046,Z1227⟩,⟨(R Z1629 u64 64),Z3382,Z4152,(R Z1629 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1799,Z3564,(R u71 (R u65 Z127 65) 71)⟩,⟨Z652,Z2228,Z3884,Z652⟩,⟨Z996,Z2541,Z3987,Z996⟩,⟨Z1401,Z2856,Z4089,Z1401⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R Z1888 u5 5) 37),Z3645,(R u7 (R Z317 u5 5) 7)⟩,⟨Z764,Z2260,Z3923,Z764⟩,⟨Z1097,Z2654,Z4010,Z1097⟩,⟨(R (R Z1499 u89 89) u125 125),Z3052,Z4115,(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨Z452,(R u37 (R u7 Z1974 7) 37),Z3758,Z452⟩,⟨(R u65 Z849 65),Z2342,Z3944,(R u65 Z849 65)⟩,⟨Z1191,Z2689,(R Z4029 u90 90),Z1191⟩,⟨Z1562,(R u128 (R u126 Z3302 126) 128),Z4137,Z1562⟩⟩,⟨⟨Z546,(R Z2165 u105 105),Z3829,Z546⟩,⟨Z922,Z2392,Z3965,Z922⟩,⟨Z1341,(R u126 Z2788 126),Z4058,Z1341⟩,⟨(R u128 Z1641 128),Z3388,Z4157,(R u128 Z1641 128)⟩⟩⟩,⟨⟨⟨Z158,Z1818,Z3577,Z158⟩,⟨Z685,Z2232,Z3898,Z685⟩,⟨Z1019,(R Z2593 u122 122),Z3992,Z1019⟩,⟨Z1406,(R Z2881 u64 64),Z4101,Z1406⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1896 101),Z3661,(R u71 Z332 71)⟩,⟨Z772,Z2265,Z3930,Z772⟩,⟨Z1128,Z2659,Z4014,Z1128⟩,⟨Z1503,(R u128 (R u126 Z3198 126) 128),Z4121,Z1503⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R u101 (R u71 Z2000 71) 101),Z3763,(R (R (R Z490 u66 66) u73 73) u90 90)⟩,⟨Z866,(R u126 Z2361 126),Z3951,Z866⟩,⟨Z1199,(R u37 Z2703 37),Z4035,Z1199⟩,⟨Z1603,Z3319,Z4142,Z1603⟩⟩,⟨⟨Z572,(R (R Z2191 u41 41) u59 59),Z3854,Z572⟩,⟨Z943,Z2442,Z3972,Z943⟩,⟨(R Z1366 u59 59),(R u126 Z2796 126),Z4070,(R Z1366 u59 59)⟩,⟨Z1724,Z3436,Z4162,Z1724⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2305422 ok2305422)
