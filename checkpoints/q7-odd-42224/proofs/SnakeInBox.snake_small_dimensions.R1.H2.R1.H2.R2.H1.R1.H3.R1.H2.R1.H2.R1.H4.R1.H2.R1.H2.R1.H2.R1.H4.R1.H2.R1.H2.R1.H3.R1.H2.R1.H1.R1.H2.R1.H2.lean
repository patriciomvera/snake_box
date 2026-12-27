import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35737953542185) (lf 123709890928797) (lf 3277119)) (node (lf 46732801187861) (lf 139101174472877) (lf 1071984270166999238) (lf 12482723864)) (node (lf 15235113123) (lf 7822338331541218279556) (lf 16040927409) (lf 126455917625396)) (node (lf 8707709976289488486540) (lf 14698586323) (lf 139105000063164) (lf 126459138850916))) (node (node (lf 13221666949) (lf 94905178115550791936065562) (lf 1144037465621479630) (lf 3260747)) (node (lf 32437673631771) (lf 140200686117051) (lf 15638241481) (lf 102265050841116)) (node (lf 95119098552453) (lf 8560262142083443769540) (lf 1007715) (lf 12885549120)) (node (lf 35737416572945) (lf 990909030104334484) (lf 8523849793) (lf 35737416572945))) (node (node (lf 95117487743109) (lf 35738222026781) (lf 6778806307) (lf 3391845)) (node (lf 103914654638229) (lf 96716463925156082222497824) (lf 68726792478821) (lf 109962437656616)) (node (lf 89464347826474012186542088) (lf 7315497029) (lf 8389566517) (lf 15436636262)) (node (lf 12953460881) (lf 123709622493385) (lf 3162383) (lf 12953460881))) (node (node (lf 11879456905) (lf 68723570810909) (lf 130307766132901) (lf 3187075)) (node (lf 53330676293657) (lf 1728707) (lf 15906480301) (lf 116559775957036)) (node (lf 59926672416811) (lf 1695943) (lf 8255135803) (lf 15301640271)) (node (lf 93091568007182266614972436) (lf 53332555817045) (lf 3408169) (lf 93091568007182266614972436)))) (node (node (node (lf 13020446852) (lf 12953526453) (lf 139103053717709) (lf 3522881)) (node (lf 117110136283269) (lf 139100905971869) (lf 1071983720075411622) (lf 13422362648)) (node (lf 55528088969251) (lf 15503794375) (lf 130857723297968) (lf 13087752250)) (node (lf 11879702695) (lf 51132995510293) (lf 2089087) (lf 139653412798566))) (node (node (lf 581639) (lf 138001528610971) (lf 123710025212121) (lf 3424597)) (node (lf 120409073885339) (lf 12819325103) (lf 15638012073) (lf 13892812828)) (node (lf 125905692565637) (lf 1695949) (lf 811059) (lf 125357211287616)) (node (lf 106114751783081) (lf 14967054535) (lf 3195139) (lf 106114751783081))) (node (node (lf 95118293049477) (lf 68723570860085) (lf 15772475619) (lf 3539301)) (node (lf 8117414157133615939724) (lf 106115557171361) (lf 59930162339885) (lf 123156577386536)) (node (lf 8560118009301034107016) (lf 15906513101) (lf 8523800679) (lf 13422420040)) (node (lf 3557187603) (lf 6376104027) (lf 3326223) (lf 3557187603))) (node (node (lf 7674638256168252833928) (lf 106115557187741) (lf 1044961022799544484) (lf 3473789)) (node (lf 123708011454609) (lf 55531042054213) (lf 9298226494919463764140) (lf 138550008840236)) (node (lf 97318390292645) (lf 12396644407632502292496) (lf 16980598971) (lf 16913129596)) (node (lf 103916265447573) (lf 53332555767837) (lf 3522857) (lf 103916265447573)))) (node (node (node (lf 4630618117) (lf 1515689) (lf 8265136760400524181660) (lf 3227975)) (node (lf 116560313360516) (lf 9298010295745849426076) (lf 57731273269289) (lf 15033171992)) (node (lf 55528894308389) (lf 99135754527523827993837576) (lf 974965) (lf 123157785346106)) (node (lf 12819226795) (lf 102762974708232082422267924) (lf 140204578824383) (lf 12819226795))) (node (node (lf 40134926082057) (lf 9224227824150620029098) (lf 1013431976714764496) (lf 3359067)) (node (lf 51129237069845) (lf 1144019871287689390) (lf 15906726115) (lf 126454307012636)) (node (lf 8412526037914533249156) (lf 1794255) (lf 2056403) (lf 13422362691)) (node (lf 97318390276241) (lf 53332287332425) (lf 3350935) (lf 97318390276241))) (node (node (lf 1695889) (lf 35738221977645) (lf 1876069) (lf 3309933)) (node (lf 1318945) (lf 869299194036617376) (lf 15906726061) (lf 139649252048936)) (node (lf 58827831877675) (lf 15906611405) (lf 1769656) (lf 125357748158536)) (node (lf 12148170915) (lf 14967087323) (lf 3473689) (lf 12148170915))) (node (node (lf 29139004465171) (lf 139100906021045) (lf 65427854647335) (lf 12885426183)) (node (lf 2886000675) (lf 97926090784102505085681668) (lf 17114718443) (lf 12080144436)) (node (lf 130303739125925) (lf 14027432081) (lf 16846250171) (lf 125358553464916)) (node (lf 846776247694688404) (lf 123709890978005) (lf 3375413) (lf 846776247694688404)))) (node (node (node (lf 13221568645) (lf 12953526441) (lf 15101321435) (lf 3490121)) (node (lf 10330573028832560971784) (lf 69823350956063) (lf 1908967) (lf 17046683672)) (node (lf 95119098552483) (lf 119311039013063) (lf 958515) (lf 139650460008506)) (node (lf 1450033) (lf 119311307415701) (lf 140204511576254) (lf 1450033))) (node (node (lf 1155085) (lf 9224227823600260169882) (lf 1013430876934635680) (lf 3473761)) (node (lf 88521223397525) (lf 4362592305) (lf 16846282987) (lf 98967321215016)) (node (lf 1035923583082487970) (lf 1925339) (lf 1728691) (lf 14227767363)) (node (lf 11879686289) (lf 15101272277) (lf 3514795) (lf 11879686289))) (node (node (lf 3288473613) (lf 68723839311917) (lf 107598678058756990325784612) (lf 3482023)) (node (lf 53328528777241) (lf 680003) (lf 15906676941) (lf 13087637548)) (node (lf 1053937981860438178) (lf 663631) (lf 8523849851) (lf 14227767375)) (node (lf 1482805) (lf 16846151899) (lf 3391773) (lf 1482805))) (node (node (lf 46730922074117) (lf 106115557138605) (lf 128108608643271) (lf 10469212184)) (node (lf 15235063971) (lf 125908377247941) (lf 9372022478413690945710) (lf 13893009460)) (node (lf 130304812884133) (lf 1728595) (lf 139105067180253) (lf 125359358771296)) (node (lf 1564857) (lf 121510733455517) (lf 3506485) (lf 1564857))))) (node (node (node (node (lf 1335429) (lf 35737953542169) (lf 139103322218701) (lf 3408193)) (node (lf 99516339626117) (lf 139101174472861) (lf 1071984270166999206) (lf 12885426200)) (node (lf 8338730055520019054755) (lf 8412634141899923931268) (lf 15906709713) (lf 138550545711156)) (node (lf 8707709974640019669132) (lf 1794259) (lf 139104999932092) (lf 138553766936676))) (node (node (lf 13221798021) (lf 103916399648939) (lf 1843297) (lf 3293515)) (node (lf 32437539397651) (lf 12953575599) (lf 15638241449) (lf 105563585773596)) (node (lf 99517145063557) (lf 8560262142083443769480) (lf 1007699) (lf 13893107776)) (node (lf 97318524526761) (lf 990910679573102740) (lf 8523620417) (lf 97318524526761))) (node (node (lf 95118293082253) (lf 68723839311931) (lf 15504023779) (lf 3424613)) (node (lf 121508719730837) (lf 106115691421881) (lf 59930565189677) (lf 11274936360)) (node (lf 89464347826477860678565896) (lf 5167947789) (lf 7852564565) (lf 16913031292)) (node (lf 7084346957107568115856) (lf 15101272277) (lf 3211535) (lf 7084346957107568115856))) (node (node (lf 11879587985) (lf 68723570745373) (lf 128108474179749) (lf 3219847)) (node (lf 106113677893777) (lf 1859779) (lf 139104127590605) (lf 123156845821996)) (node (lf 59926403915789) (lf 1827023) (lf 17114833147) (lf 15302516836)) (node (lf 93091568025196665124454420) (lf 51133398294557) (lf 3424553) (lf 93091568025196665124454420)))) (node (node (node (lf 1089541) (lf 1515701) (lf 121510330736797) (lf 3547567)) (node (lf 98966516703364) (lf 139100905906333) (lf 1908841) (lf 647192)) (node (lf 29140078370853) (lf 1035941177416278210) (lf 130857723101360) (lf 109963645616186)) (node (lf 12819243183) (lf 102762974726248130400632900) (lf 8523800639) (lf 139654889193596))) (node (node (lf 1122313) (lf 102816351084699) (lf 123710025212113) (lf 3473749)) (node (lf 14631010459) (lf 17114325179) (lf 15638012073) (lf 116558702215196)) (node (lf 125906229436549) (lf 1679555) (lf 679987) (lf 126456722931776)) (node (lf 11879702697) (lf 1827033) (lf 3227907) (lf 11879702697))) (node (node (lf 112711552966797) (lf 33539064438813) (lf 15504007331) (lf 3359079)) (node (lf 8117414155484147122316) (lf 869299194305118384) (lf 13429788191944845393964) (lf 125355600674856)) (node (lf 1400875) (lf 14832738501) (lf 15638143161) (lf 13893173320)) (node (lf 3959840803) (lf 6241869851) (lf 3375385) (lf 3959840803))) (node (node (lf 5570256915) (lf 139101174472891) (lf 1062975421309026468) (lf 3383707)) (node (lf 105563922071696) (lf 55530236715013) (lf 1957999) (lf 139649520484396)) (node (lf 130304007577771) (lf 123709085556937) (lf 17114816747) (lf 17046683727)) (node (lf 846777897163571364) (lf 68725987057693) (lf 3440941) (lf 846777897163571364)))) (node (node (node (lf 4630814725) (lf 106115288703145) (lf 9298167940976811278492) (lf 3375433)) (node (lf 10330428900450345582600) (lf 1564735) (lf 57731139051561) (lf 15301640216)) (node (lf 55528088969221) (lf 99135754527527676485877768) (lf 1007733) (lf 125356808634426)) (node (lf 16040452267) (lf 102762974726248130400518164) (lf 140204578693311) (lf 16040452267))) (node (node (lf 92368641532036) (lf 9224227824150620029082) (lf 1013431976714764448) (lf 3277149)) (node (lf 18143888187405) (lf 1581121) (lf 16846266603) (lf 138548935098396)) (node (lf 1368103) (lf 1925327) (lf 2056371) (lf 13423370312)) (node (lf 11879686313) (lf 53332287332377) (lf 3416479) (lf 11879686313))) (node (node (lf 1695919) (lf 35738221977629) (lf 107598678076773038304280644) (lf 3342701)) (node (lf 18144022470681) (lf 869298094524989600) (lf 139104127639781) (lf 98967589650476)) (node (lf 102816082665643) (lf 14832738445) (lf 15571026104) (lf 126457259802696)) (node (lf 1532083) (lf 14832853203) (lf 3490073) (lf 1532083))) (node (node (lf 29139004497941) (lf 103916399599773) (lf 108203214782563847118798918) (lf 13422362631)) (node (lf 11208532131) (lf 117111747322053) (lf 17114718439) (lf 13087703092)) (node (lf 130304812884139) (lf 15101206729) (lf 16846119099) (lf 126458065109076)) (node (lf 846777897163456660) (lf 139103322218715) (lf 3391797) (lf 846777897163456660)))) (node (node (node (lf 10000375941) (lf 1531963) (lf 140202833862875) (lf 3539273)) (node (lf 10330573028833030774792) (lf 11732696719070832476190) (lf 15638257865) (lf 92369446043676)) (node (lf 99517145063587) (lf 128107132035271) (lf 974947) (lf 12885450816)) (node (lf 35737416622121) (lf 990910679573217476) (lf 140203706269886) (lf 35737416622121))) (node (node (lf 24740957921293) (lf 1548349) (lf 1859683) (lf 3490145)) (node (lf 88521223397517) (lf 4362592289) (lf 16040943787) (lf 102265856147496)) (node (lf 1384489) (lf 1053962173398220994) (lf 137454121795762) (lf 14228676692)) (node (lf 106114751733905) (lf 1777877) (lf 3547567) (lf 106114751733905))) (node (node (lf 10805715085) (lf 68723839311901) (lf 107598678076773038304034852) (lf 3359091)) (node (lf 53330676293661) (lf 811075) (lf 15906676909) (lf 109962706092076)) (node (lf 1053944579064430763) (lf 647239) (lf 8389615675) (lf 14228774996)) (node (lf 93089501971846011145191444) (lf 14967070875) (lf 3440925) (lf 93089501971846011145191444))) (node (node (lf 46732801155093) (lf 106115557138589) (lf 128108608643239) (lf 11274616856)) (node (lf 11476983971) (lf 117111747289221) (lf 16040960233) (lf 116560312827956)) (node (lf 6936768500368374268044) (lf 6107603027) (lf 139105067180221) (lf 126458870415456)) (node (lf 1515687) (lf 139103053766813) (lf 3522869) (lf 1515687))))) (node (node (node (node (lf 1597573) (lf 31339638497305) (lf 123709890863261) (lf 3440961)) (node (lf 117108525670533) (lf 103915996946589) (lf 1044962122311188646) (lf 548888)) (node (lf 1351717) (lf 1630279) (lf 15906709681) (lf 139650057355316)) (node (lf 8707709976289488437388) (lf 1744981) (lf 1139548160517701820) (lf 139653278580836))) (node (node (lf 7231862348606289805445) (lf 138001394393259) (lf 6510321697) (lf 3211601)) (node (lf 50031738724379) (lf 17114341567) (lf 1908937) (lf 13087506460)) (node (lf 99517413499013) (lf 8560262142083443753096) (lf 1007667) (lf 116561118134336)) (node (lf 106114751783085) (lf 14967054547) (lf 8389402689) (lf 106114751783085))) (node (node (lf 112710479126669) (lf 33539064504365) (lf 15772459235) (lf 3457381)) (node (lf 6936696433977169445004) (lf 106115691421873) (lf 68726792429645) (lf 13892911144)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 7852564533) (lf 17046683715)) (node (lf 3959857203) (lf 14564368585) (lf 3244303) (lf 3959857203))) (node (node (lf 14027071633) (lf 106115557187765) (lf 1062977070778040516) (lf 3416479)) (node (lf 123705863938193) (lf 1613893) (lf 139104127590573) (lf 125355869110316)) (node (lf 90673421238059478307651620) (lf 1958095) (lf 16980599019) (lf 15436734566)) (node (lf 93091568025198314593222676) (lf 53332555767885) (lf 3457321) (lf 93091568025198314593222676)))) (node (node (node (lf 2483101701) (lf 12953526441) (lf 139103053717661) (lf 3178821)) (node (lf 116558702747780) (lf 7084401006900703232156) (lf 57731273498697) (lf 1695768)) (node (lf 55528357437477) (lf 1646665) (lf 130857454665904) (lf 13893058618)) (node (lf 16040468655) (lf 102762089264516544363790356) (lf 8523735103) (lf 16040468655))) (node (node (lf 22541666164741) (lf 138001260044443) (lf 123710025179297) (lf 3490133)) (node (lf 14631256219) (lf 140200551866543) (lf 7315742763) (lf 123155772080156)) (node (lf 6641602578041397330052) (lf 1794253) (lf 111830139851395718072385586) (lf 138551351017536)) (node (lf 12953460911) (lf 122060287918278) (lf 3252619) (lf 12953460911))) (node (node (lf 9961593105864873607174) (lf 68723570860077) (lf 15772442787) (lf 3408231)) (node (lf 8117414157133615890572) (lf 869299194305118368) (lf 15906726117) (lf 126455112319016)) (node (lf 32438747504683) (lf 15906480325) (lf 1900760) (lf 116561655005256)) (node (lf 1482931) (lf 6107586587) (lf 3408153) (lf 1482931))) (node (node (lf 1220629) (lf 103916399665325) (lf 1062977070777794724) (lf 196615)) (node (lf 123156108116112) (lf 55531042086981) (lf 13503584176538449985582) (lf 102266661453876)) (node (lf 103915460059301) (lf 15101206733) (lf 17114816731) (lf 17047347326)) (node (lf 846777897163571348) (lf 68725718556701) (lf 3457325) (lf 846777897163571348)))) (node (node (node (lf 10000343173) (lf 12953526453) (lf 9298154428528259072156) (lf 3408201)) (node (lf 10330573015638421438472) (lf 69823350956091) (lf 15638257893) (lf 15435874328)) (node (lf 55528894341157) (lf 99135754527527676485861384) (lf 958563) (lf 126456320278586)) (node (lf 12819226791) (lf 121510599237829) (lf 140204511707358) (lf 12819226791))) (node (node (lf 109960827576452) (lf 9224227824150619963546) (lf 1013431976714698912) (lf 3342685)) (node (lf 85837127663781805736280084) (lf 4362592317) (lf 15906726059) (lf 139648446742556)) (node (lf 56627600613411) (lf 1794243) (lf 1859795) (lf 1597519)) (node (lf 106114751766673) (lf 48933972287513) (lf 3449251) (lf 106114751766673))) (node (node (lf 13825851536) (lf 68723839311925) (lf 107598678076773038304280612) (lf 3162479)) (node (lf 35736342749209) (lf 565315) (lf 139104127639725) (lf 102266124582956)) (node (lf 102815948431523) (lf 15906480269) (lf 15571026104) (lf 138551887888456)) (node (lf 1466531) (lf 16846135515) (lf 3522841) (lf 1466531))) (node (node (lf 46731190542357) (lf 139100906021037) (lf 108203214782563847118798886) (lf 14227767303)) (node (lf 11476967587) (lf 125907840344261) (lf 17114718383) (lf 109963242962996)) (node (lf 103915728511141) (lf 14027399313) (lf 2072701) (lf 138552693194836)) (node (lf 1515699) (lf 123709890977949) (lf 3424565) (lf 1515699)))) (node (node (node (lf 13221601413) (lf 94905178124558541550665770) (lf 17114603743) (lf 3162443)) (node (lf 84628054252200188107194376) (lf 12953575611) (lf 15638257833) (lf 94568469331996)) (node (lf 99517413499043) (lf 119311039013061) (lf 974931) (lf 13087801408)) (node (lf 35737416605737) (lf 990910679573217428) (lf 1148555359906676926) (lf 35737416605737))) (node (node (lf 9887797112474236461060) (lf 35738222026805) (lf 6913040483) (lf 3514795)) (node (lf 121506840682651) (lf 4362575905) (lf 9224444023324234498218) (lf 105564391079976)) (node (lf 31338833174565) (lf 7315529805) (lf 8389566565) (lf 15033983072)) (node (lf 12953460905) (lf 1843417) (lf 3178765) (lf 12953460905))) (node (node (lf 14026940557) (lf 33538661785629) (lf 130307766132963) (lf 3252619)) (node (lf 35736342700049) (lf 1614019) (lf 16980484301) (lf 11543371820)) (node (lf 1053944579064422562) (lf 909391) (lf 8523833403) (lf 15033172047)) (node (lf 93091568025198314593337380) (lf 9224371956933029675162) (lf 3490077) (lf 93091568025198314593337380))) (node (node (lf 29139004465157) (lf 139101174472885) (lf 131407277777095) (lf 11543085080)) (node (lf 15235080355) (lf 125907840311429) (lf 16040960209) (lf 123157382692916)) (node (lf 8707709976289488486564) (lf 5704933395) (lf 139104127525053) (lf 138553498501216)) (node (lf 104465954128038) (lf 123709890928845) (lf 3359035) (lf 104465954128038))))) (node (node (node (node (lf 1597603) (lf 35737953443865) (lf 139103322218653) (lf 3506497)) (node (lf 117110136348821) (lf 139100905971885) (lf 1071984270166769830) (lf 1597464)) (node (lf 29139809902627) (lf 12027628456416746422278) (lf 130857723298000) (lf 105565599039546)) (node (lf 4228243495) (lf 46734814781461) (lf 139104060407996) (lf 138553901154406))) (node (node (lf 73735) (lf 105015911211163) (lf 106389051217826615441096736) (lf 3391829)) (node (lf 10404368998033204142098) (lf 140200686117039) (lf 1908905) (lf 109961632350236)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 811091) (lf 123158187999296)) (node (lf 11879702701) (lf 1777875) (lf 3187075) (lf 11879702701))) (node (node (lf 112711552868493) (lf 33539064504349) (lf 15369789603) (lf 3506533)) (node (lf 8117414157133615939732) (lf 106115557171377) (lf 68726792429613) (lf 116559507521576)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 7852433461) (lf 17047249022)) (node (lf 3557187619) (lf 15101272265) (lf 3260687) (lf 3557187619))) (node (node (lf 14027202705) (lf 106115557187757) (lf 1062977070778040484) (lf 3441021)) (node (lf 123708011454621) (lf 55530505183301) (lf 139104127393965) (lf 126455380754476)) (node (lf 90673421238059478307602444) (lf 1712209) (lf 16980599003) (lf 16912449615)) (node (lf 103916265447589) (lf 68725987057749) (lf 3506473) (lf 103916265447589)))) (node (node (node (lf 4630585349) (lf 1581241) (lf 139103053652125) (lf 3162439)) (node (lf 116560313417877) (lf 9298023808194401697948) (lf 57731273498665) (lf 14227767320)) (node (lf 29139809902597) (lf 99135754527527676485877828) (lf 129757943038128) (lf 116560715481146)) (node (lf 11745452199) (lf 102762974726248130400632852) (lf 140204578824415) (lf 11745452199))) (node (node (lf 22541666230281) (lf 7010609527555859234970) (lf 123709890961569) (lf 3539285)) (node (lf 1286173) (lf 17114325167) (lf 16040960235) (lf 125354795368476)) (node (lf 8412490009117514285188) (lf 1925325) (lf 2056419) (lf 139650862661696)) (node (lf 106114751766697) (lf 1777753) (lf 3285391) (lf 106114751766697))) (node (node (lf 1433745) (lf 68723570860061) (lf 8634112179769926238370) (lf 3457383)) (node (lf 4228128799) (lf 869299194305052832) (lf 16980484331) (lf 138549740404776)) (node (lf 32438613270563) (lf 13758931085) (lf 1900728) (lf 123158724870216)) (node (lf 12550840499) (lf 104576584825608357357961242) (lf 3424537) (lf 12550840499))) (node (node (lf 46730922074131) (lf 103916399665309) (lf 1892455) (lf 12080021511)) (node (lf 123158188531868) (lf 55531042021381) (lf 16040943847) (lf 105565196386356)) (node (lf 95119232770189) (lf 123709085556881) (lf 17114816699) (lf 123159530176596)) (node (lf 828761849185206420) (lf 105181121531399715726917660) (lf 3522861) (lf 828761849185206420)))) (node (node (node (lf 11074084997) (lf 12416622761) (lf 1826911) (lf 3457353)) (node (lf 10330573028833030774804) (lf 69823350956079) (lf 15638257893) (lf 16912449560)) (node (lf 55528894275589) (lf 128106595147973) (lf 958547) (lf 138550948364346)) (node (lf 16040452263) (lf 121510599237781) (lf 140204511707326) (lf 16040452263))) (node (node (lf 109962438189188) (lf 9224218816401005428890) (lf 1013431976446263456) (lf 3318163)) (node (lf 85837127663781805736230924) (lf 4362592313) (lf 16040943843) (lf 94569274638376)) (node (lf 56628003282983) (lf 1925315) (lf 1859763) (lf 1695939)) (node (lf 12953460909) (lf 53332287234073) (lf 3482023) (lf 12953460909))) (node (node (lf 1187857) (lf 35738221912093) (lf 107598382910851810972958756) (lf 3285391)) (node (lf 35736342732825) (lf 581699) (lf 16980484325) (lf 105564659515436)) (node (lf 129205167038635) (lf 8707854109071898083468) (lf 2056315) (lf 139651399532616)) (node (lf 12550824099) (lf 14832853147) (lf 3277083) (lf 12550824099))) (node (node (lf 29138736029701) (lf 139100906021021) (lf 108203214782563847118569510) (lf 15033171975)) (node (lf 12013838499) (lf 112713432342661) (lf 140203773485231) (lf 12080242740)) (node (lf 130304812916909) (lf 15101206673) (lf 114852565098911132447113276) (lf 139652204838996)) (node (lf 12819308711) (lf 139103053766869) (lf 3473717) (lf 12819308711)))) (node (node (node (lf 11074183301) (lf 94905178124558541550665754) (lf 17114587355) (lf 3244363)) (node (lf 1269787) (lf 106115691405487) (lf 1908965) (lf 98966515908636)) (node (lf 125906229436579) (lf 128107668971721) (lf 974899) (lf 109964048269376)) (node (lf 26941055115281) (lf 972894631594852500) (lf 8523849825) (lf 26941055115281))) (node (node (lf 9887797121270329483268) (lf 35738222026797) (lf 7181475939) (lf 3375461)) (node (lf 121506572230805) (lf 4362477601) (lf 1941613) (lf 13087604776)) (node (lf 89464347826477860678582308) (lf 6241755205) (lf 8389566549) (lf 15302418532)) (node (lf 11879653521) (lf 1777865) (lf 3195149) (lf 11879653521))) (node (node (lf 10805715081) (lf 68723570810925) (lf 128108474425541) (lf 3449251)) (node (lf 53328528744465) (lf 1630403) (lf 16980484269) (lf 13892943916)) (node (lf 1417261) (lf 1712335) (lf 8255266875) (lf 15034081376)) (node (lf 93091568025198314593337364) (lf 1810525) (lf 3375401) (lf 93091568025198314593337364))) (node (node (lf 46731190509573) (lf 106115557073053) (lf 131407277777063) (lf 12080021528)) (node (lf 12013887651) (lf 125908377182341) (lf 16040927441) (lf 125356405981236)) (node (lf 8707655931444491223180) (lf 1745107) (lf 139105000063196) (lf 139653010145376)) (node (lf 1515577) (lf 139103322218709) (lf 3391803) (lf 1515577))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16dc2fb862b03c60bd408a83df0dd6139c43442c9893a1e242518785087a122c164845909ce0a040d7810510d20d4c0c24797808e07fc2a8478d8ac607fc2a784ab0d32081436840478ac61d1c3b6881909ba011a015c02b0285027e375809f0d6918b603d85f58766038404b45b98102060e1f482f4808f158c3828183008d0b2637581150916088622c843d09321e22023c56305921cbc2b285690e321d1c3b688190e0a21841108785008e1ad43c6858705161bac2dc854d0b6a1bac2dc854d100615422dcc1150a8e07140ef85f90b7218b42fb85b70c8a0ef43bf85f50a9e0efc3ab886b08d517d61d7848b063e0ba42dac4a50ead0c7e22c85270721011e2b185650ad21c643a3876d10321c144308547038a077c2fc85b90c5a17d42da85db059208843c280af110e1dfc3cb8855051a011c18f8698808f151c0e281df0bf216e431688870efe21f42a680470eae200e2a381c503be17e42dc862d0bee16dc322846b05d2122c2a3811108b2149c1c883b50d31011e2a6848b015e17dc2db864506d6126c25587890da210f4088845905ca0d5c0238802910f0fa417a88858eae220e2528881877e153217ac3b105e90b262b185650ad21c643a3876d10321c144308547038a219c35a808103be17cc2d985cd0d320b2420188828593158c2b285690e321d1c3b688190e0a2184110878510ce1ad40408547038a077c2fc863d0c5a1a642fa85b50bb617cc2d985cd0b0e0c7c164888111071dfc1d980d9012d220643e887f86da10e243ec54b10e10c7e2a8854f063e21d61de877e863f0ebc1f480d9071a02dc17282e900720d5c18f875685eb0ba41c642218ac61c140c1856310e61dfc3a385650eda21d435a878d0e0a151c2b48719038a08840ee88190b0e0a0c39782f50da221ee25188798422153a17ac52f093e119443582f50ead21ae2f985b30b9a0ec434c80e110d521de06c886a90eb158c38285470ad21c640e2822103ba02042fc85b90c5a14bc439877f07d2127c2a68465075e0b941c64873893e21c61de854c90df0f1c42dc4a10a9911ae10886d08443158c38285470ad21c640e287470eda2064297810508ce11ac25084a306961d5c368810b0dd621a4397823d0306077c2f985b30b9a088435a885b0d3221b61da886b80620272434c2810b0d219e3c682830b0d219608281e0813f0a2c04f486380f60e42110c28b0b0d060e03d8698813f012c0658183013e052c11048618eda1d1c11d8247048a1ad4375878d0c43139c2c345af864e16bc310485f809606122e9c63d0ba5217629784450f2e15fa42dc0d70d3114862fa85f70b6a16dc33386450aee148422a4857848a215a42cc27502ae060a42bc1c50f5d21562c385810aca1e5a429c48b08a6116c21e811502221b9c24e86b690a309fc3d682d2902f205c2c0834b1031213e24f854e909b0ffc1e183a29097151c03d81e49093074c14e82328c030f5c055429b809a0a6c2e386570c01211e0318054908b09f42c14419883210c2421c4f1099e141a420c41907060eb20d5c1ab00a920fe266844508c920f6152883b890214bc2cb47fb8ac61fea41cc1c1035a015230ec063031a01522d3c5a70c3a0c9a41bc1c5047a077241ac43d08a9205e2c38583099e137440b483380f60ed40ef852b072120c62ae821c905f1164416c79f03b918a632f862890570154154c153055208c22eec5b90bb90ab615680549053135c3944827883a1662412c155046d208e2b4856f0f15208614f8054903f09dc2c1481d894a153240dc535073920662b288178ace0cea40ac40d0506160a409c251047a1b52408c2a700a9203e32d8390901b151c2a087749017094412a86e88ff31fe437d85430dfd20262218464900f13942334665823a1ffa2ecc6650bb1201625f83df0afd200e0758438829306cc0a44801869a0d2c2bf47ff850e07aa3fec5630afd1fee27985968ff315142a387708fef15bc11c46698cb219a23fac2a50b2d1fce0f087f18f3e11623f7c6450cb218aa0c5c18b00a91fb62db85f68bdb19642f641a983520152320c6650c81046e08d81ea8fd7137c2c047e98b02161c2b2879a837b06cc0de86d68fcf13942c047e384a61f8c0ed87e58f1e180a3f1c25305811cee39d80088bd717ac321c65f0c851c2638480088fc314cc2c047df8ac616523eec20b0aa11f6e24b854c8fb307340f547d78696161a3eac20b0fa70eec2a847d186fe1f3e172839e8f9b10041ce47cb893e15323e2c3c30f891f2620685828f8f158c2c047c587fe0e723e1c4970a9d18ee31e863a8f8315a429d47bf8776154a3dec3810a75017626d81b9030a017428745fb8b7617ea3ddc37f07591ee604c87b78be619942e647b5854a166232dc7a70bf114b632d852c8f67041423347b1810e07c22e4c043030916c602685b10b911ebe08581dc8f5b038c02a47ab893e136c23347a98f22199a3d3c5b90c591e8625387a08f4b06140c080f502b91e8e105854e8f43085c2a7464b8cd6192a2d6c4a70a9d16ae00085ad0b551e7e2fb879d8cb21912304c5bb0c111e6e1fb840906751e6615282ab0519189e33286268f2f0fcc201833a8f2b000419385ab0cba187a3c9c3ff0afd1e462da85f48f1f19942f9422784e6089c0c0439381ca015219bc33700110e361c6851707251e361fd840f0675) (ReplayFast.packedGroup 6 0x229e12082570da9216624c854c905704340a147f784fa1d1e10a81ec8e8709cc021817a8e8314c41ce45c984e6172239fc1551196001a1eec57307b91cf6222853a8e6f074c15587f68e6b075c19a4733815215cc42c41c7838e07242d5471d83a60aac379c56f04611b660eb82368d7f14c41cf43a185ba0e82098c18102f6134426d8007000a04c219dc72302ae00140aa866a861709cc41542d786c20c2a014c35b05ae00a2003c00706750016002833a80131cf400446a58e860022343c687001119ae38e80088cc71bcc00446618e82002232ec6a50011196639f80088cab1d1c004464f8d7e002231ec6d9001118de39980088c631cdc00446238e6a002219ac33500110b7e16f800885c30b84004432b8656002216ec2dd00110b8e1718008864f18dc19346118cba1842000c663000116fe33185be809b1984026460f8cc21952305c6610c1d17a630585e88bdf182c2f746198c7a186230bc6590c9d170632c8616879f19ac31883ce864f188c193404d8b8201322e2c5c50099229645488aa863f150c18f48338a8e20ca415c1d31055214e28888a484430ec4110481785ba205a290c53d0a41145e2a28852870f145c1c341e787fa079a42ec2e310b9227e2a0889e90b30a7445344ed89aa2162154c1d305510c1e1ae84ec85e30b54178402980520c1a1b4c35906d113e61b284f88b3b0aac2ce48d3843216b230ec3650c3919960e8866486030b74180442186c61082181c2dd0605113e171844e86170b7c18544bb832612ea300c0bf0c01234615282d08b8f107421945a98b8e01322cec56f0b3900062d4800086230ba418848cf8f3a116a2fec66b0bf9062e031818a8a5b19ac29648cd82aa08c2465c571046123262e6809687ab0f541e885988c8b19140ef48c786a20d4c0c048c383a609cc46148c583a6230e2b88157046123062788596917f19ec0888692917b0d1c1a8850a8363068c0d88054804b018401241a78372069c02a48bb89b611b245cc571095e165a459c269107222ca41dc26104921a8232bc3870715105619483310829171e32b85c6846b13cc41d422f846a14cc11748b782221b9245ac3d507ae08ca458c4e10a1522ae45588b091670a8416743878a4e0e1c22c48b18a1a143c1a884af067522be1518054915b045408586ca91570b7416f8320855f0abc02a48a986ca0d7c28648a783a609a411948a58a3e147444a48a38886227227cc443088a13e225dc4bb02b1228608c815502f5227e0e2824903c522762798480913713742bf4899842e07ca44bc1af0595218e2a38862912b077c32d838e91270954397488f80e62152446c1df10ef1edc0494863876601ec42ac09d0f6e077a40cc1c5047a077a3f6c54710c5149629e85250a5215dc2ea84548fd314fc1f3838e8f37148c1c7466984060792164c2e90591197e0f086458a560e3a2f2c7ed0bc906d61de8550834b06d40d280548bab19a432245cf876e21da2dbc65f0b9d027e2b1809f0efe1db42b28747008e1ddc3cd85310b6e0ee41ce45b78ac61d1c3b680470eee17543f485b7013e1dfc2b2879b103214c442a839b03ce0bec433c0c1011517562b185650e8e1db440c809f0efe011c3bb879b0a62175242ac563008e1ddc04f888c8b6f158c04f877f0eda15943a380470eee1e6c40c85310b6e1fa42eac34d07720e6a2ddc5bb0ba916de2b1809f0efe011c3bb853107861f140f48550813f158c04f86d10eda15943a380470eee1e6c29888950b6e1e5e1dd839c8b87080c39745b787320d16108855085e7170c026409f8ac61db42b28747008e1ddc3cd88190a62027c1a68892813f223c2b18699068a011c3bb87470eda20642b487190fd2225417982f90eae1e141db80310f2e027c382827d050e1cbc375819d040e04342d9c1430bca16dc2e8809a813f01b42b187470eda011c3bb87e904761a642b2879b103215a438c8557022208142a28073013e1ad42d988670516178439788550dd522562b187470eda011c3bb85650f3614c4449c3bb07351e5e018823b11261c1413e8289050e1cbc35a86eb033a081c43b810d0f2e050a449c1c5022208140ed88918f6e0272447c48b0ac6011c3bb85ff877615321a2c563068a1a622f9c08703d90d162b185650ace15a43a3876d1032011c3bb879b0be61dfc06883448be703443b6874701b2038435a872f10ce0a0c1aa80ad0191027e0e285f30bfe077c0ee8073020a045404f488d87721dfa1a2c3b903cf14c421c83450735011e2b181e70eae011c445c20b10c1222624d854c910f16dc2f24553877e154a43ec20903d521ae00f808c90d30854430c3bf0aa1178e32f85e290ab06740a147d7892a119a110c07510ed079e2b182210f0a1d1c3b68819008e127c271852f08ce11942a781e70fad088611087a3008d200e01881428c3f187c19347978bca19642e84221808e082c110478d8c821782110c5630e8e1db440c84dd0aa20ba402385630a66088432285b70c561e3403681ed05121ad403a86988f1b0ebc1c683bd07be1dfc2c383e905121ad2110c0470ac614cc11081050ffe1bac08687a10da10b2621e84528443158c24582e90a860882023c5630e8e1db440c85690e32159438281c50a8e218402381ff0f1a1d5c3cb8699040a080c03d86d10e5e153c251878505d20ef43bf82c90c8a)) (q (ReplayFast.packedGroup 6 0x1c4a1ccc12b0a7e150429e870f0dda1c4c1cc8447023e11a24ddc70d07ee26ea4e4c5630a75205e26b8581102e14bc23249c7893e1c4a4dcc2150fee09f44dc412b8256270e38785430e26127c4e149c5820a25fa4e1c5470f461bb24e0c4a30a9d16ce30282c088c7124c01885b282570dfc4df812b0e2615143768463078a1f72231c12b0e26151437683bb073a0d2c181802312fd04ae09586ed0a821c5c231838107ee1e5a231c70d13820be4465844502561bb42a0871709a6118c24f846688c704ac4e084630e1a0be446586ed0a821c5c2b284d30a9a0e542bf49c186fe26fe1dd839e89a71c3426984e3119504ae095897e937b027c4ae412b8256047c38449bb8812232a4dcc1f301ee04ac38449b785fe0b724dac25504861bb24cdc243133526ce070820310c524de49b823d0e05093e383824f0ca20934351896d0dad16fe1dd87ba837f23a4100864e8027150c174849305ea1fbc22d400f831e06fa006c077001a02742e6878f0c4e078400987ec801b003400785be93631a94466c1d7119906fe07d8158835706fc0d549af8a9a126425282d693570ed403a80d70406094c4d549ad842206d24d5c8c9101f1e3c313883282a3150c102811102a214a429385bf901e0782179c03f0b7e0bca4d4c1ff0369269e3ee8702926724cc2458499094e129424f87870d9e1d543c1843d05d20ed403a81b503fe082c38181518a8604440a84933934e07fc4998550934f269c25386ce934f1df424f8783122212943aa49a5841e1542499c77d0a960fa403a848b0b5a1264252849f0d9e1e1c3aa8783087a0bd41748543122218ac10282070f3a1c0c396893308b1268e1b9832492eb0e6c1ce887f80420c0a35fc3fd10fd130e35f834b0e8112e62618974896712e4259850a83ab075416e48b183720dc445849a1883a1eea460c571055623024cfc535073d13de27b8596933b082c0da499b8476095412c825b0dda1b543508993839a1f640f6811d1299228e45184f313252666263890c932f09ec0f64995824e22ea4c9c3a90b3526462298527071525ce0e6820b12e61b8c3ec81ed023a25ba4c7c373078e10e24c6c20700ea035c436498b841e06d24c4c69f04fe1b4a4c3c7d90e8e04ac0464985836a1b8a4c1c6b1010619824c0c0830c6d25fe10581cd03dd25b6142896c81a7028406980b492db082c0e687d903da007c4b6497d841e25ee15282cc92f30ecc3f4497786121d3a4bac43f1219187e278856b0b29110630f84410b550bbe0f581f303a22532089c6410c4e0bbc089831e8ca3090c12486ee864f0c9c32849738d5a0a14371497184f609e434e496f8d5a020c004496d823a19aa4b5c27d108a161c26e84cf0ace193a4b4c20910720b4a4b3c02d0226050a176c2ed09952596082814292c7073410482a503f925863b48007000a1a92455c75b1155235e2b385650d1a001446b495f8526209a4aec4d70afd256626b895892b7137447249598ec6137400380050cb1255e26b86fe92ab135c35749538aca159c4744951838a238a4a7c1cd10f925360418708929700bc06e809c929302bc04648d78d1a15942b388d6928f09f43a343cf867e0f3a4a2c125001102b62b380ac928709f414486a29283012432a4747839a1d1a2d7c28705121a721f1c2e105c614ea19fc38f067e0e421e7c5af0c660fba1e4c37b014a0f8c1e483ce927f073410481ed10d607aa40cc2d905aa0e421e4c37b07920e3a1c3c07b1031072e0e5810908820e1c296464f8d8a193a49ec20b0a9e127c0e685870fb2160c0f684df099e13742b3801f000e04ba327c005000e193a49dc07b0222249249cc3bd0ef924de11d823f0fb21ba40928935823a1a92499c105021a1f6413c86e892630dec1f0838e9157001445545a78512160a0a8c4590c92191c2fd87a703c214ac3f6403d82ce059401e81510b4e16f2497c20f034a0b4a48fc91f0aa124b6107886092571b5c494c20f0a9d239639188e4924f12243b24925876a23da491c4a50e15248642587b710d9247e1df86da8cbb001432e491d910e050a45bc10b116d009e01380988c2f17940a146118bf2174c04b42998c22071c01481e108e6185c2fb4297852e0a642e2491b887a123c22a491180ea0fa448882209233190430a49178a860ef41df87270e3e0fa417a82e90c5624563ce84589227242c32484589223173431382f4921717a42dd890a921f16ec04a48e98df223a2481c90303dd24360868454921707340a1810503de01b404c490981c2035c356490788420eb2482c3b300ea0fa41c747d788861f5a481c003011924060fd84848fb3082c3ec48ff85ca116247ec2e908b123ee1df849b0aa923e61df885a91ef124c174831e9197001446548f5875e0ed42a6849b0e1523ce140819f89be161a06fc02f01be027201dc19f0076059a478c3bf0e9d23be42c877a8b8f0ef42e348ed8dbe137446cc00511b123ae37c85870b06133c26e856711d3001c002866291cf0efc38f48e5800e001433548d58e1a2352471c54700f6077a470c52f0b29237e0e8811d03d5235646e88d48623124c18848dd8b06161c2b2856709ce001246dc4990a9d2366003863c8f1b1e340a148d7800e1a1a46ac5830b0e15942b384e71197001c384465d800e1972455c0070e7520d60868834914f229c34e823f0d41) (q (ReplayFast.packedGroup 6 0x103c26e8584836706cc42f4323854a0b3430e82ca80c30dfc3cb405f81ce0b4a019c2150aa100661e3837306420c8c00c803300be01844c7843707a22292000c06f00f20002095c45312320c3a093c681109a1c1c41d884d0e0e1e34376820b109e1c4c3d184990e2a10f4252870b0f421aec2458551024e1c5c09583bb0e1e0ba446a83e705ea18ac3ce899908b21b5408282790fb121363c686ed0416264c340878d0dda082c42787130f46129438582e909321c5421e848b0aa204ac426862f0c9224f422c806d138921363c686ed0f421aec10387a3094a1c2c018820b0aa20ebc24585bb121626340ce884c9077262c388478d824e1c5c4c3870710761e3243bc8770cd120ee41d870f077615344cb849905ae1eec20e899b0e2126ee101807301ae224433449b9842216b24cdc9870e0e049c2d28716932f0f1440e49938fa61c3a4c3c83b0e1e246e10787d285df038c45782ee91eb08443a0483b8d0223d409387170e1a08ec3f7883b04be1c1c36a820f036e24bc16580e3115d23d647a891a927b0ebc0938717071a0f9c49e494d85d2275a47ac4a7093e1aec389820511e9246e48d81270e2e24a438385a5127b0ef4388493b854a248e1d585989237246c2a6492183f2209a48dc5510d02049c38b820f0e0e1fbc10886bb03fe271c47ac111109617e42fb87a70f3a24ec49148d580da01ec03a86ed0d4207344cb484d8d421b541428992906b12944e547ef936a082c4cd478d8b421c62269c20f054a0bbe0d282ca83d31fbc23241bb861e11cc325861282a30dfc1cd412783d21c4434088350e1e0ecc0a8870709a62134095854f0b5a2354245849f094a126435d86a10e261c2c38a82e9087a00c44eb86ed0512049c0dd82ef0daa12fc082819d0f1a115246ac54f0b5a127c46a412789be20d438781510e0e1a04269884d03d21c441438581037614cc35081eb0f42153c09388d58d76129438989110e15213610385ad0d7520d63e984d3842220d434081510e0e07a438880e103fe1aec10586ed09a6213438c809f11aa127c389811111121c3c1bf81f903ea27242cb84b709f626ea46ac4d302a21c1c0f487110d0203842a683bb0e1e01ec43688890b9a0414088880f0e260b9426b846c919f13cc2cb859503ee0ea4243488980f62482426c1510e0e07a42d18710906b220c38544f980e6173a0c6c50f0a0e063427c48338222246a3f7c02306011d0624e854e89a70544383823b04a6204c35081bb09aa134a384c4ab1101140e1e2888889a71c3446a84e70a05128e46a86d488c30edc018809a82a31a040a881ff0fa6118425f88d30d760814376827d129e1d1c0dd886a88c305440ff8551077e1c2c3e9870f1252118438984a30d760814376827d0fde261a230c8d303d21c4438686bb040a1bb4230827d129e041400983df127905460a888d30d7506ee38685870b020fec20789c2835306ec45781a9059506ee07181bb05a505464d283bf07761c2c387815108c301ec38486ec82a326941d7813b1252122c38687410d420a0c269871305d20544376894f08c224f2269c8330b06161c2b384d290671c341fd840f09a6232c2b285808fdf0a0c4a789b9023e25323a0c92903d21c4448889c688c3041449481e90e221c341ef83fb081e232c2b28581097e118400987128e13085413e870d00da01d40f686a10a66074442285810e120fec20784cf0009140e1fd88ca83d306d410781e889430f0c4d241e990e207a40da44398fde0e2a0f4c1e90a9610e4269849709420b5c420443983d2137c281823b08721c3c38981e9097e1b543a086490bf623d40ff811510961a023a0c6d5091604ac3a082e90e1612ac24d86bb106a1c52281c50303d21c342c185670aca137446547418daa122c09588328a0710e43878713091607a425f870702561c34201840707e61a8446584d50daa229c281870b05d21d04324883388b6145c08686ed042e1aea3a0c1ff025617ec3a086bb042e1bb4340807b022a07923a0c5bb13a5140e0ff848b025612ac24d86bb0e2a043421e84550d02192403a820b0bf60794376443984221a041ff81e90a96140c2c1820b0871140e38685310ace15941cd834d119510e635d87130dda04441ff854b03fe122c0f484bf02561c3411d843909ce135414588cb0d420e04039839b03ca0b9446785f688730ffc2a581e9051a1d044198503087120ce0f4870d01821f141c084cf11951d061ff834d06922134060843883d31c344e688330e1e0f0c1ff857f0a62159c2b287410736154446581e905f6219c0f3483390e61c4c43881b5106623d610586ec9067122c4e688330e2a126c24e870b0d760ba434088f513af01ec0a848339066084435d4833887a07fc245823b02560444252870b05d2116432486470bf61e9c419868093ab14b42f849d3931a1a024e6c70d0b02161c2b385650806232a4ddc9bb0afd270e2b288ca825704ac4e14399893e1e8a095c3990256273437685410a8a1c5c389849f09ae1c2417f801f08d927361cc812b01121c221ccc399139a1c5c29e89c693a30f0c2a849cf842a1f4a4e6c3990256127c38985450a861bb438789cd03d21f4a4e6c70d139a137426789bb000e159c2c149cd8b02161c2b289ba93970f1c2a643998a9e15341cc8717000604ac38685ff0e1e02442a181e9102e) (ReplayFast.packedGroup 6 0x168c324874b0ebe0b241ff875a81ff17bc086819d02ca094424440fb847609ac13887230df220cc2f58144806b0ccc194803501f613a4199800f0316127c07f4145833a042c0b240ff80a6014445489b9038503ee3b4817302d600d41b183650b3a1db42d08723041e271a01ac76902960d84029833306ca1c340ae815b000603fc07a80fb020205ac0b982130e46249c26d803510fa1be201ac7690ec614f425f81c50492051440f86c5041a00d20a2c769049207143b1855b097e07fc01a86c5106618fc2fe881b03f900d60288145028e12a401a421389b61d8c38684bf06620ccc19482130eca1f6437c882503fe06fc2538146904b14f441688250d8920b608888330f3e20da412c4a70422051a40fc111105a20ca244c7d90df1084e1b083650911046e109811a8f1b15a440f473f880e160a36cc36506c616543b642298786153210bc2170235055629f853d0ee104661398155023208a414cc1a709c20602114c27302aa04645008003104a134400341b18f020444380418b841e27d2017c549087a08040a18967005e0a6414b4131927a1d5a081c1a704e6000c41281030e7e012c0aa818b03ae1e34098418b83622282081c1d70f1a046408186d904522812081c273000620940aa811903ae1e340c58102940f15a43e44a0583ae055413982310232000c41281a70207040c09847438eae1b4442686988db30554001882504e6032436c840b000d046600188250096010c00385710615040e0aa8003104a09cc0eb811911421d0c0258007089a040c02a4a0389ce1354003413183021384098478d823a1e32500c1a7030127763cf81da93a7158c4d3c58106a2160a0e3c5830afe1394146407d80fa071a412c273015215cc39a8824822701ec1c7407980f2044a379c2a10de50a7e14f822e933f15bc4e2489f80920612415c4c705d218a232fc6270cbd1b662b886d8899b133423347a98ab6150444f87a90aed206e149821c8c73054c0bd45b38ae6130e0548232821f133c2c04107821e041c2d544b38bc616ca210c9330d650f661ce89d313990c96249882a857b269c2a6849f0f0612643c3843d094e1b3c25282d70eaa122c2a281110d2e24f43ba87d306fe1eec4d2832503f21cb427f82bd0f3a1164172839b08560f441a3890712c215ac2cb42bd86ce105c1bf82050c720af4036839d07be10ac3be83b701c2109a192c9a50e5a15340ff84a70d9e127c3c181110a8a12643c384a505ae1d542458697127a00c40fc81f50eea0dfc3dd832507b217dc15e883700da049c261819487b30f640888545087a221c3ce8143106611640cc84bf05ca142c259839b0b1e25841fe8420864b1e0c34b893d0eea1eec1bf8031022215140ec8787087a14ec19282bd110e1e740a1883308b2066425f82e50a160e7c1cd84b707a2113c4b080030816022a192c7bb06fe01b4039899f10361acc1a583d10802258448384b70b2d0af62fb85d10062024c15e86688057123c21e8111110e1e744198459097e0b942878325033200aa4ddc4e109a22582277c0a9019512f60ab84d109de12f21eec0a907b926c604f83f70afd20ce2a28832870f080c1c347c586fe1f12465c56f0ad615b446541ef8a8607ba0e5c543039518a629f86289333250c4ee42e785aa0b9a32fc5470cbd11062a1844085df09fc177400d8a8e00321e4c561079106a610681a89113081444448a384a626ea269c27f09a5125624a88a2931309cc4d8473f83ae1cfa0d9c4e1036500662528018929714f44cc47ef840e252a1c3c547070d0b2624682c8849f1fbc1274937848624da476c4df11d91aee26b86ba92e325c44c448d98dbe2362465c70d119506562b8819493ff09cc4a080cc82e31db4002817093fb03ec09c45e58bca07724fdc5e9027d27e603986b48f9f116403687ce93ef13542c045d5893e1e1228cc5d50aed0bae08e865484130fc41fe8006822f1514175811708b105c63b680070ca905b621e848d08a9005e0208023002e05b40b48171046601a41ab80bd015507960e6820904fa07b4036809483b7076c28c81e493eb0a740e981fc93e70f7c17a49f187761bea4f7c28313db103c2c348978502225a4bac5bf120e0cb41e8897493d701d40c149e987761a3a173c2e705d61e524f3c2e90a8611624f2c1ff0b59278e2d286ee93c315bc155859693bf0b4c16582a70f59277611d86ef0d46078c08a828b0dad276e1d58550932305fc14846298aee199c31486431321227644e84f3075216524ecc5a50d210b262a182c893a7102c1fc8004939b0e7c1ce834b060507be246843d05d218a432182f508b201b408281ee939712dc29d411b83a2046a44cc083024622623a3c27b0e8d271e14e82ca938b0a9c4e1c4f50b2d170e2e187049337198c101866a93270d941b18594909b0384103884c931f106c2b68598930f25dc35e82030cf525de10082050d0525364bb86910ede1b243bc893d876a124c4a64919810201cc34746a984c2094c396465d8d52197246ac81712ba229611d83df0f6122561bf83b907fe25d2426c031076e02720cac5690ae62582081c191032a040a41dc24b043d2026002808a8f63151c44a4797854a0b2a3c6c2850f6111061c8852708a510fe21f84408e270e741cd806d05ca1fc40f2470b883a0eb2038c07103bd1aee24a88088c3b)))) (q (q (ReplayFast.packedGroup 6 0x160c2c0839d11ca135425a86d70e3a0914093439d87aa0fec15583658d46091c09343638aea08ec04e8251047a049c41183630dd6160c4d3858105561c741ea84b511b10d8e007809d0aea08f4093882304a608ec0ff82a9073a0aac35a877f00aa010c1b187770766160c03d809d0d6a147428f851107be0d941fd811302e218bc27685fb10c90d8e35a840d06c50e7611e812703a615d4411823b119a15d411d825104a608f4093882304620d8c45a8365070612ec2cb86ea8707003c462836b800a0f8a1b2c9d3081e1ad21b1c5751046160a199c3b50666238a1b0c24503c50d7e03d82030be90cce32d8094866309dc5034321873600841ce42f787360e74400887e813b152417b809d0d9a129c2a482f7013a21e436642f785ee0ef447a832086531e9c04a4321813a1b2424c89290b461af217bc09d0a9221641a286cc85630ecc1da874e8387147428883b50225069610887d2823b00c40e1409d834a047448d8549013a1caa11cc4490ae212f211bc3bb06fe084e28d851f0a2201841cd806d05ca1fca0a5c3ff02960e6a106c1bf0f05079e1c183dc834b003c08e82050a92147428f81a50e561c9424c8859075e0ef41df87270e3e24f439481e70e5a1aec40b82e504761fb40fdc65b11c5079e03d851d0a3e14441f3897910a618bc12f85fb0dae078426d81050fad06962a481a48387081428f85110f7207820dfc111040a147428f851100f624f40f087550e9e17e43d38978834b05e43b989a5041e213c1df8781127a1d4a0bcc499125105de00781a4823b168408e4175806202620b5c0d7111d059624d83bd02ca07ec2aa4165801e0ef418488410936121c24284b708960b8c00282f706d60c8208ec5a3023a051e49c82bc823b051c2d1854902ca1dec438811d093e1e0208ec54902ca04742d1877b10e2122c1de82050a36147c288811103c217dc3ce845905ca05443b9893d02d50476036807b023905962d1816510b205ce1de83bb077e1dbc3a7893d0d761de20b2c5a3040a147428f851105ca21641d783bd07760efc3b7874f00f61fb449e862f0ef217ec221849711c607841288105100e1b8a0a5c7c5112a00841a6880103ce022c0608586828f168c0a58939075e0f7c2d182050a92147428f8511077a1dec1dd83bf0ede1d3c03d81130f6224f431782510ef217ec3718443028d052e0a582bd07be08142a483ff080e05ac2a6849902c905ae42c88350ea505963b986b100f60ed4129885282b7147c28885e50285052e2d1854911dd051e24b81e109ca1eca08ec0610ee502761dd885880ef1fac370402d840a147c288802d00ee02743db81e081f71dd4359840b07f22582073c40d07ee102432e409585d21fb203ec26b0b01014e10c89c080a301f40ed400f8d1a003c1af83650a0e12943a584a70d8a01440a5876306c20d8c2df875b127a051a028c0e706ca0d7c00780510e46141c25386c502961d8c28581b70dbe043424c8765087a12943a5848b06c20cc4199836306521a341db80310b7e1d6c2a182e9127a116437c86490c8e16ec3d389eb0cba1d1c03682f5084a0252028c00f06be0d9402884a70a0d014615986c500a21da40b286f900a61d7c07d85a30ed9014636280510df205ac029c36506be003c28384a50e96052c3b189d10eb624f4346405186be003c1b2850b00a2014c15981c30aea04740ba815b02d716943af4165801e014c028835f06ca142c0e182870239052e007835f06ca127c283414784161be2097c10b03b5048613881ec81ff048444f405f810e1d1a01ac27d127d003e07f800f0ec6136c24f8146801f03fc09d800f097e014c199832908a2017c36f84e9028e122c2828499094a1d943a580fb0296082c0e68551006a04bc13e857b056207f409c80fd02b30e9c29d412f841615441d781cd08a204ec1b0805306c61f640f6801f025e03cc0fe82b105a61a3406880310b7e07943ad85cd0c820b2201ac56904e2160c01a823682971d94086813b06620ccc19486f90a8a20cc32485fb0bd2052c0938159053a1c8c0ce81bf028600c4346415983a615a41988231047209dc055414b82ca215a0a3c13b00a601441af83650a1a24a40e1405f81fe12fc19884df137605640b5805f0eca1264494814a80bf12fc0b5814b00be1be40b582150b3e039e0da875e80bf05ac198833306be0ca41b285a10e4606dc28684a50e96051c130865d02e60d7c1b1805f01ce152c21b4147828e05ce2cf875e82d714f41b1832906ca1db42cd8993119605ac3b2811d0df209240b9416b8eda264c297836106ca1264240411d8fb2049408e863082b30cc44dd853d097e0d7c1b1832906ca08ec0bc817702b21db42cd89930a1a232c24c876502d61d7c0b986f904f216943914173838a207c10082a50e4505ae11d815b0df2071440f8165840a1a320adc05106be0d8c142827901d625fc21a8437072e10520acc23b06be0d942cf875f0a1a126425287650e96051c37c82790297168439141478ab214f41af83631066044432186670aee16841ef8723086a1284068875b11121a320a2c2a50b3503ee2b18992806b18040f6400f897e0cc40298333029600d426f88ed12b2056c0ac800f01ea040407d80ff93721b1207dc36106ca249c09d856900a601441af836501f6062c39181c30a1a1b6407f84a50b06) (ReplayFast.packedGroup 6 0x147403d83af0a9600b444084b7109a125449c45b58a960ebc08e802d004a07fc3b9887111021dbc3a68031092205ac2f585a50b6911c6248851f0a2207742fc85f70c32221c1898471028117ae085819d02b517761de874e896f147428f8755092b158c25b41c38886044c2a5802d09e6120c0fb84948227153408e820f02261c9435e81c30e5224f4252871e8387147c01281ff023a083c39288e30bf21e9c2e9807b005a216c3ed82d70bca08dc43681c3084a14da089c54d023a00940ff851d0a3e044c36388e30bf21e9c24f86cb012a129436042f38a3e238c2fc85d30c5902561da80948227153408e802d0932044c2ba849f05e6169425282d7046e06fe0df877885e7129416b85a50ede08de20e83ad0a622482089c54d093200b401281ff0a3a147c28887cb05e6238c2fc85f70f4e1e7425282bd0ac617741ef811303860ecc11b45dd8ac6122c28d85110ffa12fc27d84cf09be165406f841f08aa2562179c54d09160474016802503fe146c28f85110eea1d6433a881d0ee21d343b98563022200c440f81dd02b612fc2fc85f7034206740cd87fd0b0217743ce86e107be0a2c13a811708b21aac093834100e6035c05b80d305e516d63ba86e10d56158c14587e682d7147c288816a846f24843a7411d84220eec11b85b5046e21641bf854d091600b401281ff0a36147c2888997093e0b5c2f283ad083a083c29b8729076e044408e81dd00da17dc1cf879d11fd1796107871e8b6b083c35e459d87fe0bda29bc20f0e4d117e22f85f8846f0eec10887cb0a9a122c11b802d004a07fc28d851f0a22169442c899705ae0dfc1d6841d0d921de43a78111006207740ad85f90bee0afc2e9879d0f9e024a11bc3bb046d141628286c1091a1b32282c493091e1d4a07cc39508da119407c8537088a12f600283e2846f027401681d9046e158c3e581c688bf174c04d41c7838e07e42cb423787760af211ac23509e607dc24341c78a9a158c4cb84f109f615fc4d88409081a12f4002800705c2273208cc56305161f2206fc8ad116e1ada016c02503fe027428f851102321bac016877f04221b4408587af01be17dc3c588870f3a083c397819d038e07562458870838f146c4a581430f0a00c4437875681bf0274016877f02321bac01281ff0a3e14443d785f90bee1e9c3ce80df0eee07540e3878483ab027422f41c7813a027c437875703860f7c4ae40df813e146c288879307860ffc25f854d091624344ae8784805b0274016878b041e1694397402d8422027404f81190dd61dac3a2802503fe147428f85110da2042c3d785f90bee174c3d385ed038e1ddc03d83b30f620cfc498890501be0f7c35a85830afe0a0c13b84bf0e5e049c0ce80e1005a00f20e3c51f004a027408c86eb0a2207fc36887af0bee221c0e38785132e1d5c0188325033a07520e3c1ff013a071c0eac20f0e5d071e28f8511013a1b443d785f90ba626f44cb840d13f21d0a08cc211041e0274368872f038e0464438859d013a21c4245872f004a07fc28f851110e61e14088823708021ad441a807301ae141208cc09d013e04643c541c7813a1cbc368802503fe147c28881c70f16075435a807301ae16943bf88350a0b1d5c018888c83ab027439781ff0a0a21c40ea859d8eee127c3c2845f927a20d43ab41d589160ef4200837f02a20c840ea853b08be1e1408882368af70ef442c4505813a04662d2877e801f003c08c4299801e0a621ecc00f07b113b60078a0289d3003c4ef4209801e0822081c00f0205134e0078846897b003c40441a9801e06a225bc00f11a90bbe00782ee896b003c26944a9801e1eb2244c00f125d121600788168357003c0d54481801e25a2002c00f0009112e00788dc800f003c00343a3801e22ba157c00f055d0ab600782ac8727003c4084383801e22ca0d3c00f034d0dbe007883886c7003c42e4357801e2142185c00f06150bf6007882080ab003c02a42a9801e0e4a0e3c09d0e5e1b4401281ff0a3e144415487890fd609d414586b500e6077c2fc85d30f4e0bf41ab877f038e1e1440f84bf0f261ddc4c685b4838f02740ec84e510de071c3c9875707be070c3bb435780e60274252874285fb21c444087430efd0aa601281ff013a1fac14586b501ae2164288851f00e6077c2fc87a7013a14741d7885500621d5c28183c70eee24143bf40258422009212fc1d90ac615bc093823d0ca21cb2127c78704aa1caa0bdc3fb09aa05c2094c6eb04be1e2a066c04b02f6231c00f80cc804b0d8c1078041004a02fe405872d04be1b5a020c127049e08f43964025801e0d8c1078449013a105411d81d30ade0aac38e811904660c2c05483e300820e0c09480bf06960d441a38017004a1722094c00f04760d8c1078449023202740e98415055615bc11980a907060f8c1858041055207fc28e851f0a220bf4094872d0e4a01ec270836f03c217e43d3897906ae1c9a1b7c00f020a069c2e44129801e0bf4020823b04aa26ec094835787260dbc066802106ad04a612a87750d9e04a410683bf057904a624f812885fb021403042fb810a0bec1d1412982520bf423644498d521acc12a86a2882b224c3c5436b801e22d41b543638aea08ec04e820f073a0944129823d06c6049c41183dd8b06269c2c0873f07e6197426a869c873b08ec397856313a6)) (q (ReplayFast.packedGroup 6 0x19f43d785f90f4e0e2c172846508da1114223812c8bd7003434184990bd6084c2f646018b4a1a5a109c00d0a3e1444440854f0a9a07fc1dd867b0d2622fc25e86890d1e07743cf82128bd705942f585ed801a1a5c00689d88bd7110c2b1889d0a99179628d851f0a2220ba24ec51d0a220ba41d8838a892f0fec0b8416582ca00343418497001a16d424e8870892f003434885a30d31084e28d8511092623f20b2c165001a1a6434185a10d2d05962f281b50bca003428d851f0a2207fc34185b5097a059443886890916125c34988bf0426077434785f705d224520bdc583134e160435a817b0dd5179600686990d0617762d18690897b08ec1298251047a19e433e8681001e15a40e98583134e16041fd84d5097916d634c85490d2908261f8820886cb0d94129823d0d411436392823d0e1d06a614181a889c715ac39e40fb88121252073c38501ce03ea25bc53b088e0b7216fc3fb0b0508261fe83b90412001416f87ba85f30ee417c815084270ffc1bf83b904250c8e2018322892b0014003800882eb174c0ba412d800a04b217cc2ff05f2001c16e439d800e0014330432988120c8e27187fc85f7102c17d43198a3a147c2b184d7137a22942c042f38ac610741bf83b907fe1f14190858310ce10ca0fdc56f03f50bbe003863683f7074c29d409d899e256a01ec3bd0e1500b6157859709ea0152012c2f30ead003604e81d9001a153c2a88025007a00b443a83bb063206d43938063047606fc4e089e503f506fe49d8563065102563c1893d0ee900f6012800d0aa2153c0ec802d012a00f4102832313ca1af41948062807b025401e802d004a00342a883af0a9e07643e982ef037e018c2d68329854a24ec299856f03fa0eac2cd819700aa04e44fe81c101e613ec46880e300b626420dfc72d037e1c92177c09d0f161ddc0dfc07b07ce214a04ac00d0aa2027404f832312760ca419182ef13ca00344e0803d004a147439487d30e4a02540df432986460bbc4f2800d0a9e12ac01e80250aa20ebc38f83bb06510bbe1778323013a027c006833392761542194c74d00f6214c1f4806305061a9a177c03d004a00342a883af0a3e261c35e87d3077e1c9438f807b05dd0c8e04e803d001a15441d787d3077e1d5c2d6809d0eee01ec28f86d1040a0bbe0188853084a218a01ec02d001a00f42d6809d001a0094177823b0652018e152897d0596018c191853303fa062402a432386461fd2194c23b0082097c0e982ab0e3a07f42cb819313f90bbe11d872f0f1604a413086b502270bbc244403d813a00941ce823b001a16b401e809d013e1604006854f022613ec3fa42f38da21e1449e87768387027c3e44025801a1544101802503860eec18c803d077a07ea04ac65b012907ee28e851f0ede07ec1794319877e1772179c76f012a1de20e1c025001a154412a81c3127108363bc82c90ef5070e006854f013a095411e8127104608ec128802504a6160c0ad877f080e1ad2012c00d0b5a00920dfc5630a3e144447181df03ba1dc403981150d561b84145858113a605ae2c184d507f622aa08ec2ab124500960168423001a15441d7854f007a044c08e8025037e1694101851d0a3e070c0b586cb06661b1a0b5c0e10406122c28f803110c605ac2f587750dc21aac2b1828b02b5070e28e851f0a221b043a687510ea61d5403d87b1103e05ce1ef8172837f0acc11d825504a2097c0ad8775041a1b3a0adc5810b0613ec26788ed07a21652098c7550fd61b6a08ec00d10c1044e0068551013a1b443c287d3077e04c43bb403d801a213a016c00d11b500963e9800d8422044c2a583af023a00940ff851d0a3e056c00686c70d96238c44085f906521b02006c15b041e044c2a5811d001a1c943948881127a1792006c15b0226152c0068575005a16941df8871037d00b608e887108e10036006815b02260ef401e802d077e1de449e874e805b147401e83af0a3e00940ff88e30bf2174c03d87b107be00b4288884d077e1d4c1068751103e05ce25f87fc807b152c1d7811d005a00940ff851f0a221dc43b98775091e207c4408563097e1d342c0803102d617ac355828b0dc100360ad820f0226047401281ff0a3a147c00686bd0d8e1b2c47185f90f4e025436083c705e61b22006c15b041e044c0e1800d0e5224f4473400d8386044c1d7851d00f6147c01281ff0f62056c2a5811d005a00341f38235077a2532006c113077a147428f81c303fe009408983af11c617e43d387ed05ca056c2a5802d001a05cc3be400d80f6147c0ff88e30bf2174c1d787ef0a3a14443d3833f10321e4430285f70bda03844828931001a08d4279803d063208341d487de807b13cc283850d097e066416082930ff6165c3b387830ade15b40888127137600f437441c3841e044c08e872503860ef4238c5a50edd070e08e81130a9600b43ba8563119d056e10781130a960ebc08e802503fe027428e851f02b61af4363807b0f6221c41ef86c90b4a26f4367415b8386083c089854b075e047401281ff013a147428f815b0e4a01ec47187b110e217e41ef87270f4e26f43f4872c82b7152c1d7802503fe147428f85b500f6238c3d885f90f4e1fb4172849507ce0efc1de877b0e9e124401885eb0dc6136c45d810502b611c40cc83670a1d125628f802503fe16d447185f90ba6) (q (ReplayFast.packedGroup 6 0x1e7e354876310e61a24354879b0a8e149c1c28693117e124c174879f0bee1e7422c843d0af61a523cfc3dd03b620dc48c879f024d1be62c08583134e133c1f9821287bb08f437c823b04a609441ee479f8f4a19e2251c6d3043615a40b984a3134e13543cf47a5880e1e323cfc3f311d11e6e35485a1028d0afe018884b111217dc15f891c828f108c0a3476d80620ed403d87b910951da61e389af003102662e680988ecb267435447638d52267433f44c3855203220cac19509862582051c0a30f291d0e201857e8a4f26a435440b188a6110429485270162087a014c02908e51aa62c48385056605d42d186fd023f1d142d182b30b121a441c281750dfa081c3b1811f0d521b8c0ce823b0b421df414486ad121201d43a146a9850e1aa208fc5a30b120acc1c281750dfa047c08287d88ec70acc2c485a3070a05d437e82950e221d8c13886a88ec71624159838502ea168c37e82950e22073c149875e823f162415983850b46047c354475f84161f6418e81fd003e03cc00441f383e61aca318c1cf0c611d2e3a5867e8eb70a140f581ed003e24d2283c5430a0d1d2e10389b90d711c3624f86fe83e7020c352411f8bba1c342d1811f0e7e07cc10387458f421b220f9c7a103e51cfe1498295024e07342b482710e7d064e4638353117a064c3d241f38d9201d406b80af03e6095c0ce8743858218142db886d11161d3a0f9c20b039a1b8c14387ff10d60c7208fc5a30e1a1774356828903e61b24103811e83e7085c44c8008823f168c38685dd03e61b240ce86ad0512082c18e87d912de047c3bc85430f4615442458499075e0efc3bd874f087a00c4174891283e71ab414486e3041607ca39cc0d70b761c2a1e7c3cf0e7107ce33281f28e7f08c439f831c8cb3196434d473f8fb2007c07a83e28947160c2b484a28e73144c3cd45078926141a391c19d0649079e1fd81e68e1b05d432dc5a30df90e2e32d838a8e1701d404b46f98ad2049a36fc8830d110dee26e8586863b073410581ec82eb0dec39381750b3e1cb20c6c78d0d4505d61bd87270d421a0c392807b02ea0d9418e83df07d21a8c3c6870712a217e42e9818c863b0d941d9807b0bca17340c6c6d9020a0444085872910521b5c32e849f051611b4233854d0d4606342e7831d0e3d1a864dc898682eb0dec392868306ca1c9c36c884b0bf20ecc03d888302ea1c7a1b2c23b0d4215a42b3856506ca02744f688e48d4308ec2c187eb0b021b5c350809c8db326e435e46c5927a220c38f437b86f6168c354c5a10ef91a3624f84db08ce14bc18581b90b9114562e6835e86f70dec28a46358ad209dc346437b8b461a44354837b0bd609d448487110cbe1a441c385f90ba601ec101886d07950dee348823b0dc60dec48483ef93721b24085888907950c064ae83010d750e3e101819d02160b043f2866886f708ec348807b0406151c057827707de1c441c3855d052a07142f885f90f2217f42e987a70c0a20c410f814d0aea19dc3ae89b90f961b241d7819d0fde0b0406a85b10b5218d42eb80a7067e0e3a053c37b06fa029a354c5a30cba0fba32fc9b90d910fbe348877913721b2449e83cb91061d3a19fc33f07960fba31cc40f07f604b22fac61d0b0616041fd84cf0259161620784e70b0914e63c7865e8a2b168c3b742d98bca17342fa42d585b20b5439c87ed0d09115e007866a8347068c31c41f392de25140f9433d88ae145422d4103820609cc29c853107020b8411882fb02ae0012193c33d064d1a861fd825d0d45067e145819e8d1b160c4d3858107f6133c45544cb89961b4c3f5865b8cb623aa330c8590e01132e144828b0da50e2e30e85830b020fec26788e883e304940f84327864e132a07dc3f701f502c6058838a8cbb127c242401d803a0c0a090c1cf0241196e20789528cb3160c4d3858107f6133c327465789ca05ca328c6e505d21b6a322c55b0bd9052625381488bdb07142f641c984ea1b4a038c545106d014602881c900e1190e21e848f129518c613881ea8c5b090411e869e87430b841d04439887a0ba421c84588bdb275441b45eb85161fac26f85650ace161c2078494892f133c24b41738ad205ca2f2c5470f1e189c322418f831e27f22dac40f02e1147e26e88e88a3b095c34f451b84a61a72083c28b03850146083805103b90c061a583008a23202c38182590da5142640986ed047e1b4a283c2e90c82189c32b82f4897b26d4020870286031aec26b830100461f5a232c25303b50c6e24c87a28633045437141bf881204b600280070d0d0036006812c82f30c6c16b400d801a05e410785b503b22694031854f0b5a06fa11bc3670629084e00280070cb105ce13a858082cb158c2cb4067805a141c0338508825b059409682110fa621ec006851f0a221a0c4f286930d1e153c24584ab0d1206d417486910b4a0ec434b8563097a05cc2f281df022a246433e86790516160c4e9858107f6135427680050d0d05ce28e851b0a2217e42fb87a70f3a0e2c0b98452825b059409681c7877a15444d78236825b059400685eb0d0617b400681d90cf6261c34a84bd025a1a4c45f8213091e1794252868905d21a3c1dd85630b12071c2a8412d8b1200344c384bd0f960ebc1dd868f137a0c641ef89190cf20fec207849f09ae003433d81d90a3a147c28884850516) (ReplayFast.packedGroup 6 0x33c04b41d58a62075401e41ab835612ce253850e88ff000423f84b28997069c2854197883a065a23fc4cb008b15ac2b6853305260e1410587a1008a07f20cbc36d080a1432060c48f0c8604344fd8648808b1e8c3ee83bf0756166c0cb847f0272015400180f3000e0dc428080370fb225fc04680c1008914362cd843509ea0aa2022c04500d1132e00084ad0967169443a87dc895b0a4c1edc59907561f72055c3db0155128e007865503e3020c0f844658976165a1ccc9e50d6d0b9e41386e285b70b6c22c42978322015214ac1b90615052e12d814a83d307a423342178aca084a0a5c2530e0505062bd85868103020423240f1822219a2000c883000102ce01880b2800326e4000403b8512226410b873a800300ec000807787761f2a000c03b056601dc43984b30002003432d4077873200ee01d829700ee168c3644077877a267435c800d0002052c363403b8b1201dc01d83bb10b20b5c1a6403b81e201dc01d84a30b46047e3bc876f127a1bf2078c7d500ee168c08f876e816708fc17c4077852e0ef44388859091626742658001029600ec1038295052e0acc3fc84a3006201dc093855d0ee21bec33a87590ee60444038850d038a10f41e480b30be217dc2fe88870f3a20c410f814108b212b403583cd01e20b9a265c00d0a92198203bc031040e15d42b487a507ba132c00680010ee21aac06b82f90dc209d403b44cb8dfe188437d44a38dea1d34006800082970dfc0a543dd87ba128a25bc10b0b0912ce2c481750df511e608884930c2e01c6088807087a3132c34f42f9833a12cc19242b580e6161214ac03b052e0a5409382b50b121cfc23c837f077615a40e987c108860b5c1e883ff05f111e62b48479001a1524180870088f300042c482b30df621cc0ba42b59372162439f82b50dea003400084790e990ad639f84b70b12168c2c582b5057211e400086fb0ee21b1c3b78111092600c43d281430d561784039878f03b511e62b483bb06fe16742a681d3069a1f0423c82d68b0b22440ed44b784061cfc3a543d186fe074c16b85bf120e0f442b98151064212da17cc37f10821cf417c451d81a21afa266c4e10a1d0c9e0428008852f0a5c1dd8326888b0e6c19082dc88830f0c42c434d87760dfc4ba4297869a003414b434d852e0d342d08702869b15242d0831b0f0d0a5e00085a10ee9059e22284cc81671574220405186fe0bda01dc51d007619ec2c28344807719fc2c285a10d2e17742a6848b0f960034000868f07fe0f7401d88590d2900ee3498545027622fc1a682010d161a14336843d08b614c42bf84bf10660f2432486810c1217ec2f7833104ea076c33c867d00a2067401d8167052e02cc16045858cfe003400089e88af7137446b434d8b06161c29888d7069a0e6a293c2870fd514760ec87630d1e17741e187dc8a27081c10186b88993001400383e2897b09dc13a869c802f0cb400b443f801a10fa21cc48d0871056e2b1815a80c7083c03143c98a8a0f220d0c513034100ae2a2802a88b71514389438f84a20e3a220c00d0bd910fe2a086448873150c21c407780ee1dd216dc2db087d0f3e2a2881e879308044164391801e27fa1b4c3310c690d3e0e6875e864f168415e431f84921ea2177c28b0b090bb62b18582857f0acc25e40fb87fe03ea08dc27d023501f62b4807c84e3137c4dd41d5877a26ba00ec34f0039072613881c88397035c38541a18a460f3a098c4df02e5000635489ad000100be258844e80031aa443980010d521e6c29386cb02621d9435c807b005e17e42fb87a70f3a1da436083b505d20e341ef88710916110418f84bf01be26ac2c3828b0d3500be1ee83871096049c01780de8263000433d402f8ad209d40b9851d09aa160c1f9864e80031aa43b486a910e60754354879b00021e7c0988127005e1a9c0d086db0516072a0d0c6a907ba149c3a88111109617c42fe855d052a071410e821f0ce61d2403d8547071e053406a80dd0b52175c05385ed087a15ec3a9402f8d521e6c00083dd0a4e1e7c0ea87510222212c2f885fd0262049c2ae8295038a087410f85f70f3a19cc3a4807b0aea035c050802f0fc6066c0d085b10ca615ec08885470ea6141421e882d08b212b4176413183aa1aa43cd879f0aea15a43d286a701ae00bc09882750db500be0ea86a90a4e1e6c3cf80010ea204441ee884b0bee221c03d8547033a0e3c2c6857b022219cc398874900f6151c3a98505005d0756354879b00020f743cf807b0a8e149c1da893d006221cc1778127038a215406b86af080e067c3cf85270d521e6c00083dd10e6037c0ea82be85df15a43d286f90d5e09d406f88a280031aa4439879f0d5200044ce86f4839715d409886db0aca159c28e80b1800a0bba000c6a90f360e144ce87f90dfe188409380010c5a08ec1c540018d52188409382950aba1bdc33786f10aea000426586d30d3e02c43f5851d12a5000614a855d05d2124c01883b50a4e1aa4211819d021a0c942ef85e10bce178c31386410c321814492845b062a0b040e5800109920374312836881630ba42498031076a0acc0578075131a0a342e585cd0ba2057c2fe86270c8217041c883c901620c542958327095a0872310c2e909260ed42b487a50d3e01d44c685cd0c4e19041c68805088114762018620894708ec3d2851d0945))))) (q (q (q (ReplayFast.packedGroup 6 0x17942db86f5131a1ae2008c3e9110601d406b80c10bb2189c2f280b7071a19bc37b86f50d720164008834305d206740cd803f0dfe1b4c2de86570099029e1f480750e061d5436785e50b9a173a01cc3850dfa1d3c36481470a1a26340bc85cc806f071c44182b113720acc01380af01de000403a80d700561f743d181cd0416127c1d583a70396187c2e685b70bb2189c32086050582066405383e90b4a02dc4998039008e27240168595089e13fc001803700d1029e15880750e9e1b243bc819d05d22494371838d020a0fb43ff877c809b049c069804c812f16940f3402f89ba1d0a013c027040e07fc000802f03ce011c4f280cf0aa21a6c0e685a70512103c1fd8581099203c42588595074a14ea017c027040e00bc4f280958b4a1b22017c9a9004f025401780b3004e1ab4484802b0766151c03d8001008e26e434d838f0d3a137c1384027805e000402381a10166025409383870bf21e9c2e985f10bfa01ec2ba802b070a056c01382d506be025c3ae85eb0dc6035406e80a6834309dc15581d3030d056e44182b0828f1de43a7893d0d9102ce0598095005e0e144dc88350d361a9c49e89550d5e0d8c191849f03d1029e0e28547028e087410f814d0b52175c31980a7067e1ec2059c0b3005d051e2af8561034102ce20e87df080e051c3fe4095812a056c37e83b301c21a7c017802b039226e41e8838b0d7209dc0ce86ed0582181c31d823507be0fec474861f082e109c1b3888310861bd424f80b30dfd08d64dc86b900561ff44ab80b302f7220c37a415b812a1a7c01784070ffa072426788e908361f7c0a3c4f509fa0aa421a4095933a02540158909005e1e8410587a30d36213c43086af0d4e00c417c85af02b502662678958812b00bc0e682890002011c2d38581134e0fec26784c8805f00bc04c86b30e06051c3be89b90d9e02544418754812b038403d802b0a8e0e3c374838500620254444817b1365026601781c70b4a26e436483850a1a15341d788f1070a11f42d2850d00f600c408f809902f31e3c407884b05ca04140bc88bb0dc505ee08281c50d1a049a04dc499046a153a01ec859093213cc243848307522382017c02b005e1acc0e6820b0eb61ba401e819d133a1df407083b3058218142db809b006221843aa403d805e1e84367402f805e2674105854f109e12643ee848b094a0ebc2d287790ef61d3c018803d12e503f62b782ab07b500f60ce864312161922017c5a5133a1d12015c03d000200ac3c5804705260acc01787050b8601ec07e817b076614543c785e5070e0f7c1f487190b0609dc35a40259372220c26b802482f70004149803d00561e2c023802f0e0a03f42a382b30b8600643bf40fd8476094411e8583134e16043758719119a13540e9836a818317340e5402f856e000401e802b0f16011c14981cd0fba1e8c10583a703fa14ec23d80fd0182117401740c1807a0004015878b008e26743ee83bf0eae1e8c3bf83b30b020a2435a80750e7218bc0c185d4808b08ec11f824102f500f615d80450182049c1c385f90ba60a4c01e835f0002011c413829b076a0f2a14dc29b024d03061498045007a03041d98001008e166420f81d3030e08ec0b2807b040613c426484dd04e315fc1ef82d881830004149803d008e0114060882703a6061c13a823b07de0b9a0bcc11502161de443d86c881830384413890902f209dc4e985811172125201ec2b90ada00ac2b589610a620a4c01e80e10766030201ec77d10e200f449984050d6503060158045040601ec15c827101810ae601582930b320eac15e429b80f6080c138c611070d069e118815300aa16cc13881a706e2005c42f4045856e01120f3c9e50d9d072626e840f0ff9061e2cb858307aa03c64d38581095e1322022c04501e2061c1498001008e209c37e821b056600b42cc8597083e13c4474837109ba220c0d589d30ffa1bd435c840f0d3e0a34488870d0999061e1498001008e0f6a022c02b0e06011401584ad0e0505e620f81e681e30a4c01580f102f102d61f480b482f300ac0608293024e0f6c44185990b2e26e438186fd0dea107c27984f10d7200c438088e90922274c26e880104ee072434f819d044224442e886ff110e127c4b2846c81e3209c060c5630ade1c5a015c001018211fc38285a50efe0acc2e18575082a14fc00cc3bd00f600041c288730f0a0d14368802501e20dcc00c84a5061217dc0158788818311fc2ba8179018214bc2b7856d0ad60afc28085a5092a080c1c289b911061b243a7850d023e136423381050ed9033e4f28512818305e423f82930a0203041c385f7110e1e742d28203070a165c27984f10b3200b44dc877b083e1b2424a850d099a0b9c0ce810b0c861de447c874f0922200a060c47f02f214042d2825504060a4c1c2859709e613c42cc802d0ef6107c24a89b90d92143426682e70216212c2fb879d0182190c1d787cb0ef103062808255040605e42d2829308fe0e144dc86c9000200b42cb84f10b32107c24a850d099a0b9c085884b0bf2174c02b84f30ef619dc3ae807b05760ae40608187019e0a6a266c37103721332286c49f094a047c3a740c18182042c3bc888911f21d3a280c47f02f211f62d286fc83ab23a40dc866306e2138400b85c882f307544af403d883a0ef4438803d0b3610c423e8178819f) (ReplayFast.packedGroup 6 0x10f4246820b13721bbc35e811100360dfc22d84010115006e00183650082112422b800b86ca02fa001c00b0e4e000c43987288007000c04486ee80070054010800b0e4e030c38f80770036007c001823b017e010422480850d061c9449e86bd01fe06cc0d184d1000a02a40c1400383b201dc3968451002a0084005872701861c7c00d801f000601b406e87250786021422086830d421cac2468229094e1af4088803103b617e42fb85d3110e1e740a188330c86066425f86d7030a05fc1478223044a055c22787bd0126147419d40c3878e030a06ec00b0e4e0ef41a286bd011f24f4341407780161c9c010801f00da01dc044808f0ddd030e25289a2816b15143f881e2811f0d944dc88350d061a8435e871f022224f40ed87250bee0374220879d097e20cc395408980162674393400b8042007c036800b0e5a01dc047808901061a8c39284510f461f644dc87dd0636122c143872b01aa10f448b408f80161cb4377801f004201dc228842300da023c05780850186028c04e83fb05da1e3401b8100811f1a8c377836500da1a0c350808f01b202d2061c08502f21604061857e80ef1ca4414849f08d9002e036857500161c9404480850dde1a8c22486830d42036403b8729016b26e44cb86bd0e3e044401883b70b09002e036800b02121e8c036800b0dae15d437780bf016a21ec39484c7022a052435081da82930f9c29f85f90f221e9c33385770a4625e434140b588460e1437780a300da002c08486d707ce008400f86bd021602d4394816708da11a425f84d90a5e14d418f8005011e1c1c0548094816b1af405a86ee82131b5c1f384a7093e129435e872901aa1c7c2638012814705d4397400b803e0084052872900161bbc00a80a30d7a02d63628682814b127c45d40a384220522005c3e70042007c005806d0ce21c8438d80830d061a8c1d980d903961ca43ee87a313721f640e6820b0916126425286bd047609b4395871f0e0e07bc21e82e90ab6176c48b8629016a042426284c1014a028a0e5c49f132906f622387aa81ff057c0de80fe838f239419d857109a20a540c041bf849a07142a089870f5d069e1fb81be833709f44a74195838a045412281dc830f09cc2548153053d0406383872b0e521bbc0e28545133217dc3ce87fd097e20cc36c409583a61cdc15581fb04660404139809483070fd42614179813e158c0ba416b8002058e3bb815b80221a620a5c07b00e61c9420686a281fb0f1442d40f98db225dc37740f7813e1602078c5870b06159c27640ef87760542075c5870b06159c04e40dd87860ffc3c98531073502b62b480ac81ab1ca436b810d0d79008e043806106fe008a02fc1cd07c5008e20583f90802017c04380af039a03542b5853b089a0b8c4bf8023137d035607384950b4a2392069c0f301ee07f2063c111028502562b784650e6d01364dc809500220134363409b85160bbc0b58580812b031c367809b110600dc16b80190129033e0e9800f04e6230c222840b06d5031e0d2809a816f0f54277409b80221dd4008809b0d8d00ee06387d3042200ec367804d8ac61f4c108837f0776265c3e582f708120fdc0fc864f09e2059201dc03b018e1f4c108869b04161ae4039804d0776150435b87cb0d96037c26389dd016d031e00889b90d8d01961dc841d086210cc03280ea81830ca42b1858909ae011c4d880f881670eec3b7403b802202cc2b181a10076049c28489b90d8e1ae420681c50afe12fc02386cb01be15140ee85f70f3a02de4cb86c102da00dc36640b393721b3c0e38094814f102c1fc8494813726b4238409787760dfc38482f68077169c206803b0d8d011e2b1895c808b131c08a816c80330ee44d040118002006400880450e0a094437582b3082a011c11d87ea808b00640088001012e1c64121878b008e011204bc0190002025c35a801104ae1bac12d88230a4e1e2a04bc0010032004411d8097008e18742d384970b01025e00c8001039e004411d878b04b2128c3754059810618f2026c03f0a361b4a01fc25704a21a7a01cc3e507c20e2416d402b8196016c0634019807200ac0008019008e004411d87eb114d00e601580010032011c008823b0b06274c1c2803f07ba00e201fc0010032011c008823b039e0aac0c3402b8032000402380110476160c1fd85810056049c11f803d899e23b2015c02b003100e620882ab07a900ae000804703410066008823b00320afc288814b0ade00ac35981d30556230c4c481a7032900ae0088019057e15bc0a585110476095434f800f03a60aac38e830b118616cc0ea4019802224dc07e8126802300040088019040e26e436840258b4a1e2a00cc001002200643bf80e100560e144dc86d100721c1403d85470b4a0e3c3c586eb110600943ab817300621c640e289b28073082c0e68001002200643bf80e10056220c42787570f0a00c448882f90d6a1bac14287d903e20baa00cc0110002267438285470031009e02a82ad1385004600880cf040e009c03a80d713ca267436483e9039a07fc44180370a9e213c36086cd09161b2c2a1843d03060ba40f7862b0bb61e7405b845908a604140b187d907320a1c04b4011802200de24c809b10b200f4279854f075207dc2cd4011838e009c03a80d7005626e444182b1006e00e41f485a5014e004416086030c0a)) (q (ReplayFast.packedGroup 6 0x1e1c2b48583134e1604267839d07ae212206ec6b101121cac15082cb059e07fc06888830ea61a540488701013a036c366811101d6098412e878702621b9a05fc58107f602fa06dc08911a61caa06ac4a9030e054c05d8180813b02743c040cb89f21a5204ec0890e56023e24f8928811300043c4808f0ee602243c0807901a9022606580010f12023c3b980890d9a265c3a980dd013a1ac406d80910e02044434a80eb876e00c415a40dd856602443508700813b0274000878901121b3407c86e7033a02443808201132e1d4c06e871505661a541db803100161e0403c878701d606fa07cc0910e02032c000878901121b3410089970ea6037438a81c5020e1e1c2a08695076e00c407581dd020a06c40de87ab014a0bfc17140eb81c2080422f40dd813a0cc406ac5a50f0d022609d808881970acc04887010476093c11e82510e2a1b9c2b487ea8187073c37940c186f602da05fc4cf073902de2b385650739028e0d682ca81231f543b980910faa082c0e680a303d607b400f89490146082c0e681ed03d61ac44c180d30746038c24040a38416154405183bd0ef5028e11d87d50ee60244132827b04fa09e438a86b10f0e1b9c2ad820b0fba0fa41d7884f12521e0424584a510561d4a04ec08f0ee50256139818701910246395808f80221a52044c04d0d29021606c82b480bb14f402e864280ef1264279883c80bb131c28c404185021faa017c56b1396165a015c41d104e05442b58208805315ac27b402187fe0f0404f8793005e133c0108027800e001416e82e1073500861e083ff06e6106200ec011009a1ddc0d286d08037067400580110a8a06542fb879d110e17c43258245022a0714006843d091e0f3c22c84b912ce04fc1a0813705e21834305860f060e00a2005c03108f1000e047800304161bba001c0030e52127c2a6800b07761c92005c0030e52023c0ff89b90d7a127c02e88730e4d000e4dc86bd011e07fc34180030e4a24f4020871f106a1c9a001c08f03fe26e435e801b0016265c38f8085011e15144cb871f03fe26e435e801b003a1c1c0e2800b03ba17dc3ce849300062164013401d811e07fc4dc86bd0036002c00180210d46007439685410d0601cc0ed88830bf217dc38f85d30f3a173c39388730e52124c49e872507861104013c72b087a1f4422c401b82221ca424f801b004e110c395401d801626e435e808f03fe15a404a809112ba15fc39484bf013a15140e98683011217dc3ce88330e56216400e802b0e3e124c03b84550e4a10ec3de40958222042c39486570dad02462b480210d46220c4dc86bd011e07fc38f80910e52127c2a680270e561aec1ca83008123002c4dc86bd011e07fc2a28683127a052c04487250bf20ffc2e985cf0e4d00864dc86bd011e07fc010868313721af4001854d093e1264252872905ae1c7c49e872506fe0f643e688c1069900862a580270e560074010402b906a0f14051402187760ef4051401d89e62782005c9b90d7a023c0ff800304760d940058021089200742a580270e5608e4048802b11ca012c266830b0ade0254065822d05310256202840b014500ae2b980a906160254015872f07f20fd40ba40918a620c2c26688e501520f4c015401d8d06003c001854d093e1294394871f127a1c9400e853107020c2c335804305f6071a00ec3d9073e0cbc19c801d038d023e2d688830e3e02442a6849f0e521f7404740918e3e236c39586bd016e127c39480bf0fa60ef4393871f0e4a0ba42a18683087a1244001897f063a041404884590e5a191c4a187a713d502fe05b849f011e1ca205bc8db0e561af401387a301f1024639283e70d061c7c1d8843d05d2150c249800308b210e432385230f4e27ac351831d12da08ec41586d6811f1f4c39286bd011e1bba03cc49f01821f2a03bc2e9067a124c36c406f883a187a020c06f00f21b5c1d98423000601dc37787a3063a122c24f823b0e522444351894304de1cb438383e7008101e6211806f00ee1bbc3d1896d093e1a8c488872880ef0e14051893d0e52127c01380370e5501be38f84a500b900e624980790a861904313850711ee01bc01c405d804e1cac21183850f461bbc01b80a2804f009c03b40418ab620aa013c027020a042c08886d70e52006c297809104760d94020844900ba0c2a048c02702221ca400d852f020a042c36b80a505ca136c2a683af077a220c1dd871f0e4a028c3418491005a00c440781b90c2a08dc28740278a9a220438f8027010902260ee81db038a01cc0a5818d0e0d02161d783bb0e4a1a0c03d884b00621ee2013c54d000608ec1b280410892002c1de83bb0146097c01384cd00860aac05b81c68037041408587ab0dad000e00d871f094a000c03bc7a30ddd000e0ec801b0e3e000c4cb809080430d94020401b800601b40108727003607fc427872900ee1c942a182e90a9e16b424584990e5610f435086ef011a02bc0424077803607fc3e9401b80361ca424f85ff00361ca424f80030f46024200dc01b0e4a0ba42a1845100421c9c001806d0d0601dc3d187a10916126435e872b122210f4046808592da035408484590e5a191c4a187a713e603aa03bc0030121006e010872700da26e434186bd076e00c41dd87dd0dde006c08887b903b500864ce8003012221cc3948003078611044e8872b03fe) (q (ReplayFast.packedGroup 6 0x33c018872706fe1f4c1a680ef03ea07e4049802f014e2422061c103018600ec13082490d5a039c38840c182ae15c406040c9855615bc08180c307760322081c14b0ede1a4408189b9094a127c0a341038ede1a4400889290e4d038e4dc86c90012040c37e40c381c6052a037c99f018601ba0b4c27b0be505661cf834b0825052e00486fc823f0dbc46840458a820112071c6e30d22038c08f884f0a6e0044059411f8d22038c1df86910cbe1d3c0ec83bb023d03d62f086410c85038e01d87cb0a9a1de425380db094a1b24321874f040a192401885e9064a06744d28726818712a41c140098d2200243bc87d50ede00443938089842a213a004c7d50ede00443938089029600ec061855901ea1f643ea876f00221c9c10a8089029600ec061855901ea038c371812511be0022071c7d50ede00443938089029600ec061855901ea08540ac83ed0d5a120407183a3069d056601d805d04c6093435680a3024d03d607a803a8187052c04487d50ede0044393803b0efe017c06180f5847609ec13c86ad0dc60fb402e40c38faa1dbc00887270efe0a941a7405f842a155c2ad812704ca017c15080c30596165c07a81690975052e3ea876f00221c9c097c21502b9022636487d50ede004439382150b5900ee01d86fd0faa0222045c13b0099022604580890e4d022e3be803b0dfa022c056c2150fa600d2045c03b0dfa1df413e812f0b4e161c2b38565092a0d541a782a3015a022a097c77d081e0fec24a803b0dfa09f42b2858109621f740e68158823303942ca40f1838a091c0ee40e7801e0c9a063c2fd04650226063876e807700ec3b78089018f004434840898efa00ec3b780c70d2202243a7853710c1022603d87790e4e151c18682e9076a051c10c80fb087a123407383df071a18ac3ce814b08b212fc082811500fa1b8c14081af112e16040c2817d0ace15941a981910111039e246843d05d2151c04e8127038a039c2c384bf059203c432486e30bf604541b040e784760a0418c80b48077039c01d4103840a1a42078c28101e2112c00440fd81660422073c38501cd03ee10c813681cf00040678726818f14dc427403b8efa1dfc04f8691018e049c081803b132e03ec39380e7009903ee14080bf01f60bb2073c1190d5a091c039890901ce1de427287fd01f61f4c1bf81f509c5039e3a78031038a1514446403b8efe1df408180c7024e1a4437180e70e4e00ec097813901fa006c3bc412f833a1d3c00580790ef1040e348820513ca1b22073c385019f02cc4d240c78efe0cc406780c7054209ac03740c7818e1c9a067c27502e60bb426a80fa818f1dfc3488203009a0cc435680730262265c03c86e30e9e1de40ce80270062124c2fb8887018d032608180ce817b0a744e382cd0312134a045c4a90191017e0e7887c804f0974097401784e60d1c1a88049017a05dc0668185044e054c116822b002e0152011c68700221cec01186a505c20b740008655004e039c206808b137d009e00086550046017c352402380021954008873b004e198c2ba832b05ba0cd4105802313a2104c077402780221cec1dd80110e760764170832b05ba0cd419b839f004e022c20085a50011017e2b1805e81cf158c1958335066e039c0e684c881cf15d41958335066e198c176823b02f219ac4cd8011009a1cec073802707420f141d783c3011618dc00481190062038425b863c82f3158c06540e7866e01b403980e7074101de27a82a70b35019603b8064806f00dc0324175920201920b3c44100c9057646d8064829711bc106414988de14120a1c46f031d04fe47d80648273140c03241378e820192084c85900c90406184806481ff126c03240f988de04e2072c4f300c9037623782d681b7126403240ab8f860192044c00702b901be2b785970b3201bc25d80ab045d01be0eb80ab0465019606d869501121dec395801100021dcc3c4806507fa0fc4037839c80cb1cac000878901121dec06e806501ca0abc4c782a90052065c1ce406581121dec34a872b00221dcc00080650f11037639580010f1202242e3877a81b702244c5877a819724ec4d240c1853a074c11840bf850227da05cc0b9030d02de1078112813b15a413585828123071412481dc811302dc0488701013a036c366811101ba1c540e280890d62091c2a280ff03ba17e42e980ca816f220c3a9408981121cac0608787050604fc05b80bf0b050306060877301221c0406e8715038a027406d86cd02221514044872b0492156c1f380ff03ba1e4433385770b3e131c07c40ff81b6040436640f98f1212d437340c181b61b34044872b01221c04060878701f203fa060c283081a03043e440ff81fe265c3a940ff81ba1c5404887010492156c04e80db0d9a04440e2854503ba17e42e987910cce03fc37381090b3e1e22084c089096a1caa07fc09d01b61b3404887010a8a131c2bb842508c21a52051c26901fe038c25482fd014503fe16680ff05a50376044872b01ba042417e8269026e06b410782ca827f13744f7413781121cac06e8055021309a40e080e3053a0b3a07fc1c105f90376044872b0d62037411d826b04ce1e1c07f86e68203024407c870081ff027426383eb01221c0406d86cd0222151444185050a4a14843d780f9840a1a5206ec0dd01120dbc39540dd81ba1e24044872b0b3e) (ReplayFast.packedGroup 6 0x1d340758045048e00ec38740098012234c36340b784fe02da004c8610d1e03f4004877705661d34022808f0ee200ec387855d02261aac12381468227071401882050a8a044c370824510ae0f3c2f885f70bfa221c10e81610649011634780fd040a08ec0a386ab01460a0c13f870f0eea203437088570bee023c3ce80450ee1051e347803101fa081442785510ee20ebc00e8111010903f600487770df603f413e87750b3e046a07ec6fb042a0dbc16582d300530a8c3ec831d095221aa004c20f0a9e083c01486e1001208ec037897b0e1e092c35584a9035a13a2004c68f01fa002406d84a70d8e12943a6849f0ee200a4370814700aa0704086893b11a200cc06884a90df6059e07586aa828f155c2b1877500ba0fac35584a9023d03f64ed80768053127c3b884a50e9a129c3638009036e03f413f8029009e03b40a340fd836e1e5a014c3570d5608ec13c86fb0222051c06880eb0d1d00260b3856d0ad622ac067816d125203f437081b70052142c074858f0b2200242a582d082db059c2b681570dc203f4494416781c61ed20aac36f00aa03a40a340fd82aa1dd42b180fd09f61374267859501ce22aa0aac49f0ee212943a684a70d8e036c0aa84c702ce046c37d40fd8ac616043fe80c9026622ac278861f0b2e03f4162850a82cf04340b686490bf6059c3878857040a1a3a0b3c56f054202f20acc9b9040a1b1a014c39300aa06dc27a807701ce055c28580cf005222aa0abc4e109a222aa0a8c59b055e165430f88b10ada22aa05ec0e30b31026e370809b0d5500ee392820f017a062a013c1331155002e00581571109002e085838500c2265c3c287570a8a00c401d819d004e002c0848719075e0da445186b48077027c3978151102a097435a4027806208140ce803b064a1ad42f080730f1e009a0a8c9970eae00c404f810b040a1cbc0a88815075e029c04286b482af1ddc0b5893d0e5e023c3c24151934a1cba0a5c0a70a9902462d58090825f023c377412b840a19f201cc08f0071048e00e89a48073027c00080028033006401c40f380321e52048c0190b89008e06c85391191001e07980f8800b001c0028022805719f400886d6803300ac091875900321d9c1ad83590aa2153c1d7848b02561d84097874905d20c3c30a801d0c4e0f9c24e809101b504be01588608257213c015c02b0255048e00c8767024600ac37b85a5139e1c82091c02b014e1f7437b411b842a03de00e8550803304bc00c86f701ee052c390811b0c4604bc00c86f702961c8413e80f70246253a0a5c0f700021dac045868a81ef1b0c0a580f68257082c37b40f7825e006437b820b025e006437b88830e920d6c1ac884f0aa21f4c3b0868b075e1d6421e82e90a860044048812b0e42152425f827d01ed052e097849111061d22097c12f006e1daa097c02b0dee0004097872081d70814075401b8402006a005c2030015018603c806080df0a840374147841e2342038c20100e103b621180ec827f108c2084009886e002209bc435001103a6074800882670fcc0044107885e0022081c42d001104061bb800881fb10ac00440e788360022071c41d0011033e1b680088193100c00440c388020022059c429001102ae1ff8008814f0f0c004402b8032036c345802b0e4200442ff875880a7059c004402b841e00ac2a7402f878e0022015c02b0d86006405587610d1603fc3a4893d0fa61d62015c211003204da00ec3bd0011006600c868b040a26e43614019803a0064004802b0b4a1c82015c01900121a2c00e835d06b60d64006802b0d8624b43a483b7092200c418986130c9611dc2cf8133014e1daa015c219094e00ac2a987488057129c015875904321efa015c009076e0864006809113821d8200cc3bd134a1a2c390801100021d643b5854d13a2006406e831703f200aa00ec1d90ece007444187490d160edc1da80090eb206d4179876b0002083c390401d803a1d6401786c300a612ac345801112521c82029c01d0eb200bc361800d0e9202443b0868b0022014c390409186ba0d6c1ac843d091a0ba40dd402f812224b401740918a8e0d6c1ac800d0e921244017868b00f600c418986130c36192c2fd85bb012221b429480d103c2238c085823b09121b72017c0b30e4100763b3801d0ed6027c3e9837f0776265c06e85bf083e01e4010c2f7081207d40fc802f099100763b380210b12246c00e402181861dac01080dd0031030e00084a10e4102ce008868a814f083c15289a503fa14cc49d40938dc2265c36d409186b60d74239402587760e04196815106420c0c07f813f020205d200ec01d000605ac1dd8108803b0024001800102d600743c28025000201863e589bd093e10241fb8395107e05c200ec00300021a6400e8003000200240b58699132e1d5c2a283b703b2170c088803111461ad4012803b8002041c19886eb0036049a004c00902060e1407e40098012040c1c280b30f950026081809311061de41c2803b0aea029c004871101920aac2b7859901660dfc030841f02b100264dc86c900121bf4088800d020610f4247803b0a7a0e14071855b038a02442f885f70a5a1e741bc845905ca02cc1cf40a781ba0d340814093829601b444180dd0e9e1de421e89b90d92123c01d853d02060e1407181110186076c2fc85f70ba61e7422c82e50d22)))) (q (q (ReplayFast.packedGroup 6 0x66024870500021bbc00c806581b624a200cc06500921c1400086ef041e19fc05984a70d7201e437f843d02f6123402487050a920004377866f0fa61bec00c864d0b9a031c01280b909d611d405b869f044227ac09e862b019b1e7402540c78cfe02cc25386b900f21bfc0bd80490e0a0004377859f021a033438140b982f601e437f848d0fa61bec17480b3094e1ae433f8031076e19bc024870500021bbc00c8615062a0d9c0db850b09be167c3814019876e189c320801913d60b24082810d097e00944b881b701ce0b2a059c0490e0a000449486ee810f00742a6407980921c14000812e80cb0074024870500022694377404f816e0092024c04f0aa20194024820f13c50196027867f00f21542027c0b9109e1bfc05986ef077e1bd402787030ac619fc4e2806502a9013e4f8867f018e0efc37a80b901661bbc0ae884f0dfe00742d683e70d720dbc16882cb010e08ec02789c501da155c057805d12e1021e35c82d10952021c34f40c781660a9437740b9841e02cc37740a5814a0092059c3bb01721bea024c01d0cfe02cc02440bb836e0092024c0bb061a1bec0248108818313c40ac80c0811703d439140798e06158c03c8451011602cc37d80a7132e058405484cf0a3d02ce008820f0ddd022e032817a80f3158c37f8957093e1f2c03c8485008e1bec00886ef05860b1c141859907aa143c0598347027d019638185630cde0edc04586b90062031c37d80110dde0104012810d00321854188830500ca033602586470f4e27ac34f82830715022e469808b0ddd031e381856308a2033406384091135033618683bb0151031e47484f10b2e03160fc87d2818313440ab40bb903a1bd205cc0110cfd02ae2668024810f0ec40188086813b00742aa4093814e154202cc0e500cd00ee36083cf0ea100ae03b803b026d009633e8025002200ac35b84a7125500ae02c86d3015619f401283b3005624a4047848b094a1b9432889d680b31e8435b867d004a00ac10a80ab0766220c42786db0dca00c402c808781b201d44f5890f0c5d0166012802b042a07340ec838500b225c40f58083890200f601480d2804b1b8401286e901561f4c10785a50dad009601e802b0126020c369867d007a1b5c04e86b700021bac01586e1015600c41db80610dca037c2a288a30d3a070c20680250ff9020e01e802b0faa1b82037c27d13d618ac3ce804b0592041425f87e110f900f601e80b9015a1b4a01ec0b90da609f410a808f0dca02ac05d86db00de01b404380830dc218f40e881eb020a057402586470f4e0bd41ef85830b0e159c01e406f81721b4c13e821503da14cc2c0806f007902ee05c88690da502e6107891f13721adc4d2808f0dca19f449e83bb0dc10166369869d00b21d1a055c0ab041e261205ac20f023d02ae36b802b00021b8437580a70a9a036c252804981ba0122054c3f70ace0e0417b4025804a1adc05486e50a8a12fc11d867d013a1b5c135828304321b5434e81c500e60e642a781df095617dc36d879d0592069437040a981f61b5c33e809d8002022c37540258dca15f425f823b015202ac04e85f70f3a009415980b505ca24ac07f865101de1b8205ac2b30bee1e7428b892a804b22dc3728545004902ae05488b70dca15142be84bd0d3a1b5414186d700e217dc3ce80258dca12fc01586e102721b6c2498455007a10ec01240a98dca15f425f823b106619242fd809d097a1a7436a828307921b5a04ec8b70152049c04e86d70402076c039867c81531b9445b8545025603c2034c06900a9025e12281150169025617480b480d303a41684051820e0b42025c43d091a279a024c0a706fe051a021c15f051900563c5809f061a114400a4017826a03ca00ac0a700a1003e2ba824904c204a438c86b504ce0304133801702ee025c05c800f02e215cc05480950086012439a80c6801f003c0258655003e033400a818502a60d240348054812f005c1338391030e12a405d80a902a60a640b84017802e0d443998170802f005c1338177012d005e14e801704ce08bc0b780aa802f02a400b81708157099c0bb80d50155005e00780170ca902ae00780c5003e195204bc00f12820612005c00b012e1cba005c00b099e027c1418580812f025c2068162812f002c267809f0afd002e00580970da1002e055809f0b4e1c140cf86eb00161a6204bc09703521cba04bc0ab013e26f40ad80970eed02ae1fd85b480a302ac0284161815615fa071c0e3003a0eb20acc59702020aba0abc4f1099505460fc80bc80df0fec2d340278f46127c013404584ca01ba013c0450dc2002439280010f421b1c0ce8771021a1a3c103815111061d3401887230bc219043218775013e009c1d787dc804f1b1c347820702ae009c14486ab01ae118a0abc20701c2118a0a8c20b02b901160ec804501fa1c92022c20b0089051e07183ac808b0004022877702261dd4092c5a501ed039e07382d282270a1c3e340e7830a05f402d8296808b01143ba820b0cca1cec14381250fb101160ab80090f461c9427d80010eee05442d280e6807703a402a40278b02160c4d384cf004d0026107815d01fa1a3c0ac800913721b1c14980fd011e1dc401d86ab01461c3c0e280b70dc209141e784c70eea0a0c1b782ca8077048c07e89b90d8e023c3b881110d1e0acc06c854f094a) (ReplayFast.packedGroup 6 0x49c3d380a313d61a6a011c01b0b5a19ea00dc03702761144003800300361f4c430875502ba008c35380a30506011c093802b040a009c0e28245007612fc4f785810aca02c2015c00700061a9c14180190336251c240803d1301008e0038003001202bc01180ad0031008e03a83e9076604441028022804f02fc02080250ace005c0584021815e24a4056893280370edc00d8021003200a408680070006057401887d301fa012c32485bb004e1acc3a3827b03e6020c4a74027800e000c13e848101a20792010c0070006006c0ae8019015e1f4c2a780fd00de108200dc007000624f4008c7d30011003606c825d01d5001e00287d302d50016015800700060014006802e801f029404889b6801b0014015800700060eec2d282bc800b220c00380030b120014093800f00420032007c56304ee0da400880d2801b001c00d80950006220c0078005024e02fc015802704160032013c007003602540018883001e001409380bf005616b40168049007e04540138078805b18c44358120801b012401f8115004e01340064027801a0384008816680370014093849f007100162b188830056001c0018589043626e400680110066003c00286c7004e0edc018801b109e127c4ae848509ae019c01684f1006a22ac05581c9008500d60fc83d48037004401a8027012a1fe4088801b1146026a019c8830b12008603085630fa60dfc1dd80a9004100162b180070006036c02c8119099e137420f8004805f169434b80110ee900ae0178033005607e407b4033803a0422015c0dd01c614c405e400f8d1200443a64007800e032c29985570ac615bc4698127001e00a410a808910d205743a886c10eaa093402e802b0eaa02cc1f581690d4d003e0658563000e0acc2c480490056003c49687548057032c2b6856b000e00bc05880cf041e0a944d2836f00a200aa017c02f1039001e02780490236032c2b1804f009200a40228127042a057404487a1061a01543e980090066001a02ac697009e012410a854f0fa60024210827b00c500ae015859302060b42003c36f000d013e10788d303b20ccc2b1804e8067052401983af0052017c1f3824d00ba20ac3604007854a234c02a8049042a0b2c13d8963039a08540ae87d300e213d407c80071205015602a81790f0501564d282b30b12003c10780b500aa040c03b4055854a0acc2c48069001f0764001857500ae01ac007804f9252036c494820f06de23443cb807109ea13ec02a84a900b6013a038c20f13b60512027c2a5041e0ccc299856f03fa01c40a1800700fd003e10786d10f0a2184107815d0eae1a64088800f041e08141db8031010a1ad402780a3098e1c640e283ce80d7234c0014057811e000a014c7d500d6015c10a8481017600a4165406b8006000403580a1013e0202035c7d5004e0044300806a812b1dc405b8728804b159404a4017802e009205fc131004901160af8044812b02fc0124091837a0092020c041004902063f5802480ff05fc012407182be0a42032c4df0049015e13c8024808f159c16f4037801a1a5a007c575001e105201ac0270df5005e2738281036e064c479400d801a01940068683000200dc34c400d93720034341820f0aa224a4047848b094a1a4c0488689087a005c2b488d70d0213744f78679006a19fc0e28247008e1a3c48c8094808f003448d8682806b235c26e89ef128e015c1cb8034802f00343418929094a1a244dc808f01221a4c107807f0fa61a3c00b86470f4e011c33c80ad0b7219fa023c2830be900360008699013e011c33f87a30fba129434483db0756165427d800c808f03043498001013e1a644dc867b040222fc02382ab13c216642788071034e15fc26e80d480e3000404f8699034219e43478081110617dc0668688808f03043498545137222fc0ec867b091e10f4000809f05661a041e48071097e17dc2c0857f0f3a1164023828d081a0312023c0010d32011c0b284f1034e031634782e90dbd0306000809f0d320acc32e849f0f96135c4de87a300ce13c431c8039051a011c49140a1850e0092048c105117e066c33f407f803a048c3418001013e1a640a8855080d700743ee4057908a09f40a040179252023c252869300961a22006c4ff0b2213c424582a50d060abc02b82ab0d020a4c3368685093e06ac349867b001a011c01287fd0b0208fc08683df0c72069c33c87990d1e1f74174804b075e18fc32384390bfa1e9c295852306fa087441d838d029a053c050807f0121003627582a50d060aac34082930d2e003433f820b0249003633d8693087a1a0c121855b0cda1a1400681c5117e261c1e78071087e131426085f10bee17f4325879d043e11d408b83cd00d6005a023c2af0372158c26f80c50202058406084cb0d1e039408980c7008e04cc06440c7855e040428782a505561a0425986930d0619fc33d88bf00e217dc3ce804b094a1a22062c0c70d26137c2b182af03720a9434182ab0d02149c3f580190ffa26e414585450cf622fc33c80710bf217dc3d3879d01be129434485b9018a1a3a06fc56300b2143c033843d091e0dd427884590d12069c174868e818f127c06340d5883e04b204bc1c5012d0326064812c81a70bb40878638818f07e42a740398a9a00e408e40b98f0a000439440b780221a4a059c74d07ce1d5203cc04d0cf5)) (q (ReplayFast.packedGroup 4 0x5412a854506fe116c06186b501ae01cc43b4009800a005c004801b000602e4000816b002a007e4cb87568037083c0034009800e001400d805302d6002200dc01b003b001c00284a70432000c0a5816a8037005c008800703fe00141078003017200040b586d1132e1d5c018808a802f127c0434013800a05ac05387ca8023001c0028699000200261078002800f03dc008859f002e001c00180050d32213c3c280130126002400d84a70da224f408d801880370274009c54f0022001c00187d300120f9c002884f0f0a1a6400b84a70da224f400c8029098e0434009806d00ea1d1c35a401790c200143ab80110b3e03da008c551003a004442780170b5a1b2a00bc0110fa6007c42780070006008c3578693001221843a8801700ca00340108018802f1a4c01880230d5e0ecc03e801b024e15942b38213002e092c01080190216081404240238506011c04c858113de085a00fc007000600440478782803701042c0827d00320036085800c8023001c00180110036007c2d686ce803f16b400380030036008c012801904fa0e144b5801f0042196200fc27d0a6615942b385790fee07ac327801f13de0232012c0070006009c05f8041004a234c2b380170c9d009e03d815d087a001c001811510c2153c2d6848b0d820ba402580970c8e) (q (ReplayFast.packedGroup 2 0x2434c80e102d6004400c8253001a220c3ab80eb020a044400780b8801b001400d80030002002c35a869900220064004816b001a007a008c20b000d002e002801b00060004005878b0b4a002600d80090052006400e8011000e07fc0028003000205ac00986d10f0a029c0298997091e044421e87570062) (ReplayFast.packedGroup 0 0x14003801b0006000423580050036000c000800b0d6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h60 h64 h75 h91 h107 h120 h122 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1405,Z2368,Z3610⟩,⟨Z459,Z1541,(R Z2641 u123 123),(R Z3944 u76 76)⟩,⟨(R u65 Z856 65),Z1760,(R u120 Z2892 120),Z4029⟩,⟨Z1126,(R u121 Z2096 121),(R (R Z3206 u122 122) u128 128),Z4153⟩⟩,⟨⟨(R u65 Z70 65),Z1472,(R Z2432 u79 79),Z3666⟩,⟨Z602,Z1583,(R u124 Z2687 124),Z3964⟩,⟨Z902,Z1865,(R u57 Z2923 57),Z4068⟩,⟨Z1199,(R Z2168 u122 122),(R u64 Z3268 64),Z1199⟩⟩,⟨⟨Z285,Z1503,(R u57 Z2497 57),Z3776⟩,⟨Z690,Z1627,Z2758,Z3987⟩,⟨Z994,(R u37 Z1911 37),(R u57 Z2953 57),Z4094⟩,⟨(R u120 Z1228 120),Z2260,Z3382,(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z366 71),Z1519,Z2580,Z3866⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R u120 Z2795 120),Z4008⟩,⟨Z1080,(R u101 (R u71 Z1997 71) 101),(R u57 Z3124 57),Z4120⟩,⟨Z1312,Z2330,Z3509,Z1312⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u91 Z1421 91),Z2372,Z3619⟩,⟨Z486,Z1545,(R Z2646 u123 123),(R Z3948 u76 76)⟩,⟨Z868,(R u107 Z1799 107),(R (R u120 Z2907 120) u128 128),Z4052⟩,⟨(R u71 Z1161 71),Z2135,Z3211,Z4161⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1489,Z2462,Z3710⟩,⟨Z635,(R u91 Z1590 91),(R u120 Z2692 120),Z3970⟩,⟨Z909,(R u101 Z1889 101),(R u57 Z2927 57),Z4073⟩,⟨Z1213,(R u107 Z2201 107),Z3319,Z1213⟩⟩,⟨⟨Z290,Z1507,(R u121 Z2525 121),Z3783⟩,⟨Z702,Z1644,Z2772,Z3992⟩,⟨Z1022,(R u101 Z1934 101),(R u57 Z3010 57),Z4103⟩,⟨(R u57 Z1245 57),(R u37 Z2278 37),Z3390,(R u57 Z1245 57)⟩⟩,⟨⟨Z386,Z1529,(R Z2591 u122 122),Z3877⟩,⟨Z804,Z1726,Z2804,Z4015⟩,⟨Z1103,(R Z2035 u56 56),(R u121 Z3138 121),Z4129⟩,⟨Z1326,Z2342,Z3515,Z1326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 (R u91 Z1429 91) 124),Z2377,Z3645⟩,⟨(R (R Z490 u73 73) u76 76),Z1551,Z2657,(R Z3953 u76 76)⟩,⟨Z879,Z1842,(R u57 Z2914 57),Z4058⟩,⟨(R u71 Z1169 71),Z2141,Z3252,(R u71 Z1169 71)⟩⟩,⟨⟨Z161,Z1495,(R Z2482 u128 128),Z3733⟩,⟨Z659,(R Z1603 u79 79),(R u101 Z2732 101),Z3975⟩,⟨Z914,(R u101 Z1895 101),(R u121 Z2940 121),Z4079⟩,⟨Z1220,Z2234,Z3328,Z1220⟩⟩,⟨⟨(R u71 Z322 71),Z1511,Z2541,Z3816⟩,⟨Z758,(R Z1657 u128 128),(R u120 Z2783 120),Z3998⟩,⟨Z1032,(R u101 Z1939 101),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4108⟩,⟨(R u121 Z1270 121),(R u101 Z2304 101),Z3436,(R u121 Z1270 121)⟩⟩,⟨⟨Z446,Z1533,Z2614,Z3909⟩,⟨(R u1 Z823 1),Z1734,(R u120 Z2834 120),Z4020⟩,⟨Z1109,(R u120 Z2053 120),(R u121 Z3149 121),Z4134⟩,⟨(R Z1339 u122 122),Z2356,Z3563,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z1438 124),(R u107 Z2409 107),Z3658⟩,⟨(R Z570 u11 11),Z1563,(R u124 (R u120 Z2678 120) 124),(R Z3959 u76 76)⟩,⟨Z891,Z1849,(R u57 Z2918 57),Z4064⟩,⟨Z1182,Z2158,(R (R Z3260 u123 123) u128 128),Z1182⟩⟩,⟨⟨Z247,Z1499,(R Z2487 u128 128),Z3761⟩,⟨Z679,(R u64 Z1615 64),(R u101 Z2740 101),Z3981⟩,⟨(R Z966 u67 67),(R u101 Z1901 101),(R u121 Z2944 121),Z4085⟩,⟨(R u120 Z1224 120),(R u107 Z2250 107),Z3337,(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 Z337 7),Z1515,Z2565,Z3830⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),(R u120 Z2791 120),Z4004⟩,⟨(R Z1072 u69 69),(R u37 (R u7 Z1962 7) 37),(R u57 Z3106 57),Z4114⟩,⟨Z1288,(R u101 Z2316 101),Z3452,Z1288⟩⟩,⟨⟨Z455,Z1537,Z2623,(R Z3939 u76 76)⟩,⟨(R u65 Z847 65),Z1755,Z2858,Z4024⟩,⟨Z1120,Z2064,Z3192,Z4147⟩,⟨(R u91 (R u75 Z1373 75) 91),Z2362,Z3569,(R u91 (R u75 Z1373 75) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1406,Z2369,Z3615⟩,⟨Z483,Z1542,(R Z2642 u123 123),(R Z3945 u76 76)⟩,⟨Z859,Z1761,(R u120 Z2897 120),Z4032⟩,⟨Z1127,(R u121 (R u107 Z2102 107) 121),(R (R Z3207 u122 122) u128 128),Z4156⟩⟩,⟨⟨(R u65 Z71 65),Z1478,Z2435,Z3668⟩,⟨Z605,(R u91 Z1584 91),(R u124 Z2688 124),Z3965⟩,⟨Z904,Z1869,(R u57 Z2924 57),Z4069⟩,⟨Z1209,(R Z2169 u122 122),(R u64 Z3274 64),Z1209⟩⟩,⟨⟨Z287,Z1504,(R u121 Z2516 121),Z3778⟩,⟨Z697,Z1633,Z2760,Z3988⟩,⟨Z996,(R u37 Z1912 37),(R u57 Z2954 57),Z4100⟩,⟨Z1229,(R u124 Z2261 124),Z3384,Z1229⟩⟩,⟨⟨(R u71 Z368 71),Z1520,Z2583,Z3868⟩,⟨Z798,(R u101 (R u65 Z1704 65) 101),Z2796,Z4010⟩,⟨Z1095,(R u101 (R u71 Z1999 71) 101),(R u121 Z3132 121),Z4121⟩,⟨Z1313,Z2336,Z3510,Z1313⟩⟩⟩,⟨⟨⟨Z35,(R u124 (R u91 Z1424 91) 124),Z2373,Z3620⟩,⟨(R (R Z487 u73 73) u76 76),Z1546,Z2647,(R Z3949 u76 76)⟩,⟨Z875,(R Z1814 u67 67),(R (R u120 Z2909 120) u128 128),Z4053⟩,⟨(R u71 Z1163 71),Z2138,(R u64 Z3218 64),Z4167⟩⟩,⟨⟨Z141,Z1490,Z2463,Z3712⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u91 Z1592 91),(R u124 Z2693 124),Z3971⟩,⟨Z910,(R u101 Z1890 101),(R u57 Z2928 57),Z4074⟩,⟨(R u120 Z1215 120),(R u107 (R u75 Z2203 75) 107),Z3321,(R u120 Z1215 120)⟩⟩,⟨⟨Z293,Z1508,(R u121 Z2529 121),Z3784⟩,⟨Z703,(R Z1654 u128 128),(R Z2777 u56 56),Z3993⟩,⟨Z1023,(R u101 Z1936 101),(R u124 Z3098 124),Z4104⟩,⟨(R u57 Z1253 57),(R u37 Z2285 37),Z3432,(R u57 Z1253 57)⟩⟩,⟨⟨(R u1 Z405 1),Z1530,(R Z2592 u122 122),Z3881⟩,⟨(R (R Z805 u76 76) u79 79),Z1728,Z2806,Z4016⟩,⟨Z1106,Z2048,(R u121 Z3142 121),Z4130⟩,⟨(R Z1336 u122 122),Z2345,Z3530,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1431,Z2379,Z3652⟩,⟨(R Z567 u11 11),Z1553,Z2663,(R Z3954 u76 76)⟩,⟨Z880,Z1843,(R u57 Z2915 57),Z4059⟩,⟨(R u71 Z1171 71),Z2143,Z3253,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1496,(R Z2484 u128 128),Z3746⟩,⟨Z663,Z1606,(R u101 Z2734 101),Z3978⟩,⟨Z917,(R u101 Z1896 101),(R u121 Z2941 121),Z4080⟩,⟨(R u120 Z1221 120),Z2236,Z3331,(R u120 Z1221 120)⟩⟩,⟨⟨(R u71 Z332 71),Z1512,Z2562,Z3817⟩,⟨Z759,(R Z1658 u128 128),Z2784,Z3999⟩,⟨Z1051,(R u101 Z1940 101),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4109⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u101 Z2307 101),Z3437,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z452,Z1534,Z2615,Z3915⟩,⟨(R u65 Z840 65),Z1749,(R u120 Z2837 120),Z4021⟩,⟨Z1111,(R u120 Z2054 120),(R u121 Z3150 121),Z4135⟩,⟨(R Z1340 u122 122),Z2358,Z3564,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1447,Z2411,Z3660⟩,⟨(R Z571 u11 11),(R Z1579 u27 27),(R u124 Z2681 124),Z3960⟩,⟨Z892,Z1850,(R u57 Z2920 57),Z4065⟩,⟨Z1187,(R Z2164 u122 122),(R (R Z3262 u123 123) u128 128),Z1187⟩⟩,⟨⟨Z261,Z1500,Z2488,Z3762⟩,⟨Z680,(R u64 Z1616 64),(R u101 Z2742 101),Z3983⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4086⟩,⟨Z1225,(R u124 (R u107 Z2252 107) 124),Z3339,Z1225⟩⟩,⟨⟨(R u71 Z362 71),Z1516,Z2567,Z3833⟩,⟨Z774,(R u37 (R u1 Z1678 1) 37),(R u120 Z2792 120),Z4005⟩,⟨(R Z1073 u69 69),(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57),Z4115⟩,⟨Z1309,(R u101 Z2317 101),Z3454,Z1309⟩⟩,⟨⟨Z456,Z1538,Z2624,(R Z3940 u76 76)⟩,⟨(R u65 Z849 65),Z1756,(R u120 Z2886 120),Z4025⟩,⟨Z1123,(R u57 Z2070 57),Z3193,Z4148⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2365,Z3570,(R u91 (R u75 Z1375 75) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1408,Z2370,Z3616⟩,⟨Z484,Z1543,(R Z2644 u123 123),(R Z3946 u76 76)⟩,⟨Z864,Z1765,(R u120 Z2898 120),Z4033⟩,⟨Z1128,Z2117,(R Z3209 u122 122),Z4157⟩⟩,⟨⟨Z87,Z1482,(R u64 Z2451 64),Z3690⟩,⟨Z609,(R u91 Z1586 91),(R u124 (R u120 Z2690 120) 124),Z3967⟩,⟨Z907,Z1870,(R u57 Z2925 57),Z4070⟩,⟨Z1210,(R u107 Z2197 107),(R u64 Z3280 64),Z1210⟩⟩,⟨⟨Z288,Z1505,(R u121 Z2519 121),Z3780⟩,⟨Z699,Z1634,Z2770,Z3989⟩,⟨Z1017,(R u101 Z1932 101),(R u57 Z2955 57),Z4101⟩,⟨(R u57 Z1242 57),(R u124 Z2263 124),Z3385,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z369 71),Z1527,(R Z2588 u122 122),Z3875⟩,⟨Z799,Z1712,Z2797,Z4011⟩,⟨Z1098,(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121),Z4123⟩,⟨Z1314,Z2340,Z3512,Z1314⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u91 Z1425 91),Z2374,Z3632⟩,⟨(R (R Z488 u73 73) u76 76),Z1547,Z2650,(R Z3950 u76 76)⟩,⟨Z877,Z1818,(R (R u120 Z2910 120) u128 128),Z4055⟩,⟨(R u71 Z1165 71),Z2139,(R u64 Z3220 64),(R u71 Z1165 71)⟩⟩,⟨⟨Z155,Z1493,Z2468,Z3713⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1594,(R u37 Z2710 37),Z3973⟩,⟨Z911,(R u101 Z1891 101),(R u57 Z2929 57),Z4077⟩,⟨(R u120 Z1217 120),(R (R u107 Z2217 107) u123 123),Z3322,(R u120 Z1217 120)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1509,(R u121 Z2532 121),Z3786⟩,⟨Z704,(R Z1655 u128 128),(R u120 Z2780 120),Z3994⟩,⟨Z1025,(R u101 Z1937 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4105⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u37 Z2294 37),Z3433,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z440,Z1531,(R Z2593 u122 122),(R Z3895 u76 76)⟩,⟨(R (R Z806 u76 76) u79 79),Z1729,(R Z2830 u56 56),Z4018⟩,⟨Z1107,(R u120 Z2051 120),(R u121 Z3143 121),Z4131⟩,⟨(R Z1337 u122 122),Z2348,Z3531,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z1433 124),Z2380,Z3653⟩,⟨(R Z568 u11 11),Z1557,(R u120 Z2674 120),(R Z3955 u76 76)⟩,⟨Z882,Z1844,(R u57 Z2916 57),Z4060⟩,⟨(R u71 Z1172 71),Z2154,(R (R Z3258 u123 123) u128 128),(R u71 Z1172 71)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1497,(R Z2485 u128 128),Z3749⟩,⟨Z675,(R u64 Z1610 64),(R u101 Z2736 101),Z3979⟩,⟨Z921,(R u101 Z1898 101),(R u121 Z2942 121),Z4083⟩,⟨Z1222,Z2238,Z3333,Z1222⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1513,Z2563,Z3818⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),Z2788,Z4001⟩,⟨Z1054,(R u101 Z1941 101),(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4112⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u101 Z2310 101),Z3439,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨Z453,Z1535,Z2616,Z3921⟩,⟨(R u65 Z843 65),Z1750,(R u120 Z2841 120),Z4022⟩,⟨Z1113,(R u120 Z2056 120),Z3158,Z4138⟩,⟨(R u91 (R u75 Z1370 75) 91),Z2359,Z3566,(R u91 (R u75 Z1370 75) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1469,(R u107 Z2414 107),Z3661⟩,⟨Z572,(R u91 Z1580 91),(R u124 Z2682 124),Z3961⟩,⟨Z895,Z1855,(R u57 Z2921 57),Z4066⟩,⟨Z1193,(R Z2166 u122 122),(R Z3263 u123 123),Z1193⟩⟩,⟨⟨(R Z269 u5 5),Z1501,(R u57 Z2490 57),Z3763⟩,⟨Z682,(R u64 Z1622 64),Z2748,Z3984⟩,⟨Z972,(R u37 Z1908 37),(R u57 Z2951 57),Z4090⟩,⟨(R u120 Z1226 120),(R u124 (R u107 Z2255 107) 124),Z3372,(R u120 Z1226 120)⟩⟩,⟨⟨(R u71 Z364 71),Z1517,Z2568,Z3854⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u120 Z2793 120),Z4006⟩,⟨(R Z1075 u69 69),(R u37 (R u7 Z1974 7) 37),(R u57 Z3118 57),Z4118⟩,⟨Z1310,Z2325,Z3456,Z1310⟩⟩,⟨⟨Z457,Z1539,Z2626,(R Z3941 u76 76)⟩,⟨(R u65 Z853 65),Z1757,(R u120 Z2888 120),Z4027⟩,⟨Z1124,(R u57 Z2074 57),Z3204,Z4151⟩,⟨(R (R u91 Z1389 91) u123 123),Z2366,Z3589,(R (R u91 Z1389 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1411,Z2371,Z3618⟩,⟨Z485,Z1544,(R Z2645 u123 123),(R Z3947 u76 76)⟩,⟨Z866,(R Z1787 u43 43),(R (R u120 Z2906 120) u128 128),Z4050⟩,⟨(R u7 Z1146 7),Z2126,(R (R Z3210 u122 122) u128 128),Z4160⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1487,Z2457,Z3708⟩,⟨(R Z621 u5 5),Z1588,(R u124 (R u120 Z2691 120) 124),Z3968⟩,⟨Z908,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4072⟩,⟨(R u120 Z1212 120),(R u107 (R u75 Z2200 75) 107),Z3318,(R u120 Z1212 120)⟩⟩,⟨⟨Z289,Z1506,(R u121 Z2523 121),Z3782⟩,⟨Z701,Z1643,Z2771,Z3990⟩,⟨Z1018,(R u101 Z1933 101),(R u57 Z2956 57),Z4102⟩,⟨(R u57 Z1244 57),(R u124 Z2266 124),Z3386,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z370 71),Z1528,(R Z2589 u122 122),Z3876⟩,⟨Z800,Z1724,Z2799,Z4012⟩,⟨Z1102,Z2011,(R u121 Z3137 121),Z4128⟩,⟨Z1325,Z2341,Z3514,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 (R u91 Z1427 91) 124),Z2375,Z3642⟩,⟨(R (R Z489 u73 73) u76 76),Z1549,Z2651,(R Z3951 u76 76)⟩,⟨Z878,Z1839,(R (R u120 Z2911 120) u128 128),Z4056⟩,⟨(R u71 Z1167 71),Z2140,Z3251,(R u71 Z1167 71)⟩⟩,⟨⟨Z158,Z1494,Z2474,Z3715⟩,⟨Z652,(R u91 Z1597 91),(R u101 Z2729 101),Z3974⟩,⟨Z913,(R u101 Z1892 101),(R u121 Z2939 121),Z4078⟩,⟨Z1219,Z2223,Z3324,Z1219⟩⟩,⟨⟨(R u71 Z321 71),Z1510,Z2537,Z3789⟩,⟨(R u7 Z713 7),(R Z1656 u128 128),(R u120 Z2781 120),Z3997⟩,⟨Z1028,(R u101 Z1938 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4107⟩,⟨(R u121 Z1268 121),Z2299,Z3434,(R u121 Z1268 121)⟩⟩,⟨⟨Z444,Z1532,Z2594,Z3903⟩,⟨(R (R Z807 u76 76) u79 79),Z1732,(R u120 Z2833 120),Z4019⟩,⟨Z1108,Z2052,(R u121 Z3144 121),Z4133⟩,⟨(R Z1338 u122 122),Z2353,Z3534,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z1435 124),Z2382,Z3656⟩,⟨(R Z569 u11 11),Z1562,(R u124 Z2675 124),(R Z3958 u76 76)⟩,⟨Z884,Z1847,(R u57 Z2917 57),Z4063⟩,⟨(R u71 Z1174 71),Z2156,(R (R Z3259 u123 123) u128 128),(R u71 Z1174 71)⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z1498,(R Z2486 u128 128),Z3756⟩,⟨Z678,(R u64 Z1613 64),(R u101 Z2738 101),Z3980⟩,⟨Z924,(R u101 Z1899 101),(R u121 Z2943 121),Z4084⟩,⟨(R u120 Z1223 120),Z2241,Z3335,(R u120 Z1223 120)⟩⟩,⟨⟨Z334,Z1514,Z2564,Z3823⟩,⟨Z770,(R u37 (R u1 Z1672 1) 37),(R u120 Z2790 120),Z4002⟩,⟨Z1058,Z1957,Z3105,Z4113⟩,⟨(R u121 Z1279 121),(R u101 Z2311 101),Z3446,(R u121 Z1279 121)⟩⟩,⟨⟨Z454,Z1536,Z2619,Z3925⟩,⟨(R u65 Z845 65),Z1751,Z2847,Z4023⟩,⟨Z1117,(R u120 Z2057 120),Z3183,Z4139⟩,⟨(R u91 Z1372 91),Z2361,Z3568,(R u91 Z1372 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1470,(R u107 Z2420 107),Z3665⟩,⟨Z599,Z1581,(R u124 (R u120 Z2684 120) 124),Z3962⟩,⟨Z899,Z1861,(R u57 Z2922 57),Z4067⟩,⟨Z1194,(R Z2167 u122 122),(R u64 Z3267 64),Z1194⟩⟩,⟨⟨(R Z270 u5 5),Z1502,(R u57 Z2493 57),Z3775⟩,⟨Z685,(R u64 Z1626 64),Z2753,Z3986⟩,⟨Z992,(R u37 Z1910 37),(R u57 Z2952 57),Z4092⟩,⟨(R u120 Z1227 120),(R u124 (R u107 Z2257 107) 124),Z3373,(R u120 Z1227 120)⟩⟩,⟨⟨(R u71 Z365 71),Z1518,Z2570,Z3861⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),(R u120 Z2794 120),Z4007⟩,⟨Z1076,(R u101 (R u71 Z1988 71) 101),(R u57 Z3123 57),Z4119⟩,⟨Z1311,Z2329,Z3508,Z1311⟩⟩,⟨⟨Z458,Z1540,Z2627,(R Z3942 u76 76)⟩,⟨(R u65 Z854 65),Z1758,(R u120 Z2891 120),Z4028⟩,⟨Z1125,(R u121 (R u107 Z2093 107) 121),(R (R Z3205 u122 122) u128 128),Z4152⟩,⟨Z1394,Z2367,Z3591,Z1394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
