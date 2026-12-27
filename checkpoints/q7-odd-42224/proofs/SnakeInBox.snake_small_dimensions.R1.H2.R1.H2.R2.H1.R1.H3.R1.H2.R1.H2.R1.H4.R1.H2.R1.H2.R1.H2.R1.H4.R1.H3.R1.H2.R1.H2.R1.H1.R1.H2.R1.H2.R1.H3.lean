import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 102264782405656) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369347237) (lf 101553310987325458780586000) (lf 909415)) (node (node (lf 9887797112474236461060) (lf 116560447045686) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 119311441764505) (lf 1153060609606910172)) (node (node (lf 30238650343447) (lf 126458065109076) (lf 30238650343447) (lf 30238650343447)) (lf 1417373) (lf 6376087639) (lf 3440941)) (node (lf 6375596059) (lf 99135754527527676485877828) (lf 9076870067985174806694) (lf 3375473))) (node (node (node (lf 1409392645) (lf 102265050841116) (lf 1409392645) (lf 1409392645)) (lf 127005875314855) (lf 121510330785989) (lf 2056419)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 136903761928345) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 138553901154406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228309023) (lf 141302345490641) (lf 3547567)) (node (lf 2214846489) (lf 8560262138234951729288) (lf 57731139051561) (lf 3375485))) (node (node (node (lf 1237127) (lf 11274838056) (lf 1237127) (lf 1237127)) (lf 10920940888539839889416) (lf 12617996333166656798742) (lf 2039929)) (node (node (lf 1812111379) (lf 15435874371) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 14967070875) (lf 3326223)) (node (lf 119307280490633) (lf 1859779) (lf 1876069) (lf 3342673)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 1117020816129196200) (lf 11275395112))) (node (node (node (lf 92918464454789) (lf 109962706092076) (lf 92918464454789) (lf 92918464454789)) (lf 32438613270563) (lf 53332287348761) (lf 16980599003)) (node (node (lf 117108257235091) (lf 14228774996) (lf 117108257235091) (lf 117108257235091)) (lf 136901614297241) (lf 139103053766869) (lf 3391773)) (node (lf 18143888236565) (lf 125908377182341) (lf 61029942616135) (lf 3440993)) (node (lf 1351717) (lf 909391) (lf 7315693613) (lf 14362001415)))) (node (node (node (node (lf 1597573) (lf 10201194520) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 14430150867) (lf 7449927727)) (node (node (lf 647215) (lf 126456051843126) (lf 647215) (lf 647215)) (lf 12819226795) (lf 136903762043081) (lf 25636356158)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (lf 1564735) (lf 123710025162911) (lf 3473719)) (node (lf 12819112095) (lf 119310502125765) (lf 57731273498697) (lf 3482023))) (node (node (node (lf 11074084997) (lf 10469629980) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 121510330671253) (lf 1024121)) (node (node (lf 3288473609) (lf 13423370312) (lf 3288473609) (lf 3288473609)) (lf 3288670225) (lf 9150593986187843141784) (lf 3449251)) (node (lf 10330573015638421454868) (lf 105015844126878) (lf 9445746397716005191888) (lf 3342663)) (node (lf 2214830097) (lf 745551) (lf 66527500509225) (lf 3359103))) (node (node (node (lf 13745036271621) (lf 13892911144) (lf 13745036271621) (lf 13745036271621)) (lf 101716168335525) (lf 8191327264458147414166) (lf 136905775456473)) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (lf 1396149973036613654) (lf 68725987057755) (lf 3277079)) (node (lf 7969822186296669536392) (lf 55531042054213) (lf 128108474425541) (lf 3424599)) (node (lf 1008894837687255184) (lf 7315529805) (lf 7449960491) (lf 12214919222))) (node (node (node (lf 92919001391241) (lf 117659287601196) (lf 92919001391241) (lf 92919001391241)) (lf 1053937981860438178) (lf 53332287332425) (lf 1135045110511911098)) (node (node (lf 10537345173) (lf 15034081376) (lf 10537345173) (lf 10537345173)) (lf 136901614182553) (lf 139103322218701) (lf 3227943)) (node (lf 10477894764999764770828) (lf 1630279) (lf 1612349146718330950) (lf 3539297)) (node (lf 55528088969221) (lf 1958095) (lf 68726792429613) (lf 15301640199)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 14430134419) (lf 7449976913)) (node (node (lf 1433745) (lf 13087752250) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 136904298930389) (lf 17249042656)) (node (node (lf 118207768879251) (lf 125359358771296) (lf 118207768879251) (lf 118207768879251)) (lf 516151) (lf 53332690018337) (lf 3522875)) (node (lf 14966579355) (lf 119310502125705) (lf 7047274537) (lf 3375481))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 990909030104334484) (lf 1024085)) (node (node (lf 10805715081) (lf 14227767363) (lf 10805715081) (lf 10805715081)) (lf 97318457409704) (lf 6376087579) (lf 3383707)) (node (lf 88520954929301) (lf 175926021586976) (lf 9445746397715736690848) (lf 3490121)) (node (lf 53328528744465) (lf 1679555) (lf 136904835915977) (lf 3473791))) (node (node (node (lf 40133852209157) (lf 125355600674856) (lf 40133852209157) (lf 40133852209157)) (lf 6789194545579406164104) (lf 9076798001593970114710) (lf 141303956054201)) (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (lf 1107989974287310998) (lf 53332555767837) (lf 3424537)) (node (lf 32437673631771) (lf 97926090784102505085681668) (lf 128108474179749) (lf 3359067)) (node (lf 2886000675) (lf 14832738501) (lf 16040943787) (lf 1597575))) (node (node (node (lf 7379382255801213173892) (lf 136350985551916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11068532859376786292748) (lf 66526426865689) (lf 141304224768221)) (node (node (lf 14295441557) (lf 15436734566) (lf 14295441557) (lf 14295441557)) (lf 172627486793754) (lf 8265136760400524181660) (lf 3424553)) (node (lf 10805813403) (lf 98531217821735768159698950) (lf 128108608643271) (lf 3506533)) (node (lf 11611185315) (lf 44535388905489) (lf 139104127590605) (lf 16643981319)))) (node (node (node (node (lf 872488965) (lf 138548666662936) (lf 872488965) (lf 872488965)) (lf 88859811120685952352403462) (lf 12544200349672429617172) (lf 1657384043480219696)) (node (node (lf 1433759) (lf 116560715481146) (lf 1433759) (lf 1433759)) (lf 401455) (lf 136903762026649) (lf 3227907)) (node (node (lf 118209782145171) (lf 126459138850916) (lf 118209782145171) (lf 118209782145171)) (lf 4228341815) (lf 12986944728738600452128) (lf 3440961)) (node (lf 8191210140627843104918) (lf 128107668906121) (lf 8121032805) (lf 3506553))) (node (node (node (lf 188423) (lf 138548935098396) (lf 188423) (lf 188423)) (lf 57727649128487) (lf 52232641372183) (lf 16712130743)) (node (node (lf 14027071633) (lf 15033172035) (lf 14027071633) (lf 14027071633)) (lf 1515669) (lf 16846135515) (lf 3162383)) (node (lf 119307817394327) (lf 581699) (lf 15369789603) (lf 3244363)) (node (lf 123705863954585) (lf 1925327) (lf 136904835899561) (lf 10201653272))) (node (node (node (lf 40134926016521) (lf 100067101294636) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123400) (lf 66526426882133) (lf 1153058410315055288)) (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (lf 12416639129) (lf 68725718556701) (lf 3195163)) (node (lf 837756402579759250) (lf 117111478853765) (lf 1044961022799544484) (lf 3318163)) (node (lf 11476983971) (lf 1695823) (lf 7315742765) (lf 1105999))) (node (node (node (lf 24740957921293) (lf 13087719478) (lf 24740957921293) (lf 24740957921293)) (lf 8707655931444491223180) (lf 66526426767385) (lf 141304224653533)) (node (node (lf 7822122132367603810436) (lf 16913129596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1532077) (lf 6510338139) (lf 3195179)) (node (lf 1302559) (lf 8486466157489704943750) (lf 9076870068535266394278) (lf 3457383)) (node (lf 11342749829) (lf 6510223433) (lf 1957999) (lf 85772107743256))))) (node (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 15369281669) (lf 123709085524113) (lf 7449927727)) (node (node (lf 253969) (lf 117659958689846) (lf 253969) (lf 253969)) (lf 11879702695) (lf 123709622509769) (lf 7449862207)) (node (node (lf 47830836387863) (lf 136353669906516) (lf 47830836387863) (lf 47830836387863)) (lf 2072749) (lf 6376054815) (lf 3457325)) (node (lf 6375596055) (lf 99135754527523827993837576) (lf 1908841) (lf 3408241))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 100617059360931) (lf 117112149942421) (lf 2056403)) (node (node (lf 1140957193) (lf 136351925076026) (lf 1140957193) (lf 1140957193)) (lf 401453) (lf 9150593986187843240136) (lf 3350935)) (node (node (lf 1253401) (lf 138555109113976) (lf 1253401) (lf 1253401)) (lf 105015911309487) (lf 141302345474265) (lf 3178821)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 8121032777) (lf 3391869))) (node (node (node (lf 1368199) (lf 13087604776) (lf 1368199) (lf 1368199)) (lf 10920940892388331929608) (lf 119311441748167) (lf 206716307046488)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 170428463505446) (lf 9224371956933029675162) (lf 3457297)) (node (lf 6789122479188201341064) (lf 1613893) (lf 59930162274341) (lf 3375445)) (node (lf 725166411895472272) (lf 1679437) (lf 1925227) (lf 11543085063))) (node (node (node (lf 92919001325701) (lf 11543371820) (lf 92919001325701) (lf 92919001325701)) (lf 58827831877675) (lf 66526426882121) (lf 16980598971)) (node (node (lf 10537312403) (lf 14362001487) (lf 10537312403) (lf 10537312403)) (lf 12416524441) (lf 123709890928845) (lf 3473693)) (node (lf 15944730714125) (lf 7822338331541218279556) (lf 61029942616103) (lf 3473761)) (node (lf 24741763391523) (lf 1712335) (lf 8389501005) (lf 14362402902)))) (node (node (node (node (lf 1204359) (lf 13892780056) (lf 1204359) (lf 1204359)) (lf 56627600613411) (lf 14698586323) (lf 131407344877774)) (node (node (lf 9961593105864873607174) (lf 136351656640566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 119311441666201) (lf 210014103650366)) (node (node (lf 84023517438318590189256710) (lf 126458199326806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228341815) (lf 1008928926708908190) (lf 3506487)) (node (lf 14966595743) (lf 128106595147973) (lf 57731273498665) (lf 3506545))) (node (node (node (lf 13221568645) (lf 13892812828) (lf 13221568645) (lf 13221568645)) (lf 6715398561535624495238) (lf 990910679573217476) (lf 991333)) (node (node (lf 5435957257) (lf 1695811) (lf 5435957257) (lf 5435957257)) (lf 401425) (lf 9150593986187708924056) (lf 3482023)) (node (lf 10330573011789929414664) (lf 175926021586976) (lf 8302034753247350751392) (lf 3375433)) (node (lf 53328528777233) (lf 876623) (lf 136904835916005) (lf 3383707))) (node (node (node (lf 22541129293829) (lf 116559507521576) (lf 22541129293829) (lf 22541129293829)) (lf 92919941079177) (lf 9076798002144061571222) (lf 136905775325369)) (node (node (lf 14161207443) (lf 16913031292) (lf 14161207443) (lf 14161207443)) (lf 101717107859607) (lf 53332555816989) (lf 3326231)) (node (lf 7969822190145161576584) (lf 46734143692805) (lf 128108474425509) (lf 3473751)) (node (lf 1335331) (lf 5436448781) (lf 16040960235) (lf 12482723847))) (node (node (node (lf 110511187435657) (lf 123156845821996) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064430763) (lf 66526963769429) (lf 2072701)) (node (node (lf 117108525703317) (lf 15301640271) (lf 117108525703317) (lf 117108525703317)) (lf 1116994424628641944) (lf 139103322218653) (lf 3260711)) (node (lf 10478164982626875818004) (lf 56630687899719) (lf 1612349146718330918) (lf 3375461)) (node (lf 95119098552483) (lf 1712209) (lf 68726792233005) (lf 15301927012)))) (node (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (lf 30239724199971) (lf 14698569875) (lf 1657385143260479568)) (node (node (lf 1695889) (lf 109963645616186) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 123709622493337) (lf 17249009888)) (node (node (lf 100615985504407) (lf 126458870415456) (lf 100615985504407) (lf 100615985504407)) (lf 516143) (lf 53332689952801) (lf 3350935)) (node (lf 12819095703) (lf 128106595147913) (lf 66527500755017) (lf 3424633))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 990910679573102740) (lf 827477)) (node (node (lf 11879456905) (lf 14228676692) (lf 11879456905) (lf 11879456905)) (lf 97318457409680) (lf 1558297154291458074) (lf 3178761)) (node (lf 84122774184073) (lf 175926021586976) (lf 9445746396616225063072) (lf 3539273)) (node (lf 6509830169) (lf 1794253) (lf 136904835915945) (lf 3506559))) (node (node (node (lf 40134925950981) (lf 126455112319016) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123428) (lf 1777753) (lf 136904835801273)) (node (node (lf 15944596496403) (lf 117661166649416) (lf 15944596496403) (lf 15944596496403)) (lf 1107986675685179542) (lf 53332555702301) (lf 3473689)) (node (lf 32437539397651) (lf 117111747322053) (lf 130307497435301) (lf 3211615)) (node (lf 11208532131) (lf 15906480325) (lf 9224444023324234498218) (lf 13422362631))) (node (node (node (lf 7379454313395251101828) (lf 138550008840236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11068532859376786243596) (lf 66526963769417) (lf 17249050875)) (node (node (lf 10537312389) (lf 16643981391) (lf 10537312389) (lf 10537312389)) (lf 12819325099) (lf 9298167940976811278492) (lf 3457321)) (node (lf 14832345243) (lf 127008023060679) (lf 128108608413863) (lf 3539301)) (node (lf 15369281699) (lf 6510223437) (lf 139104127590573) (lf 16644104312)))) (node (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 100616656707747) (lf 121510599237843) (lf 2056439)) (node (node (lf 1695903) (lf 117660227125306) (lf 1695903) (lf 1695903)) (lf 3288703017) (lf 136904298930377) (lf 3252619)) (node (node (lf 118209782210711) (lf 136354743648356) (lf 118209782210711) (lf 118209782210711)) (lf 4228341807) (lf 12986944728738332016672) (lf 3473729)) (node (lf 1318945) (lf 8560262142083443769540) (lf 7047258185) (lf 3539321))) (node (node (node (lf 319495) (lf 94569274638376) (lf 319495) (lf 319495)) (lf 10920688686960707141640) (lf 1540282755513507910) (lf 16577781975)) (node (node (lf 14027202705) (lf 15033983072) (lf 14027202705) (lf 14027202705)) (lf 12416491669) (lf 14832853147) (lf 3211535)) (node (lf 119307280507017) (lf 1614019) (lf 15772475619) (lf 3260747)) (node (lf 88521223381137) (lf 1794243) (lf 128108474212521) (lf 10469212167))) (node (node (node (lf 40134926082057) (lf 102266124582956) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 48934106603545) (lf 1121531562716496056)) (node (node (lf 46730922074117) (lf 136352864600136) (lf 46730922074117) (lf 46730922074117)) (lf 16711622839) (lf 68725718491165) (lf 3244315)) (node (lf 981871590655615122) (lf 125907571875973) (lf 1062975421309026468) (lf 3342687)) (node (lf 15235080355) (lf 663631) (lf 68726792478765) (lf 1695879))) (node (node (node (lf 42334217707533) (lf 109963377180726) (lf 42334217707533) (lf 42334217707533)) (lf 3288719399) (lf 123709622509781) (lf 17249050861)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 1532061) (lf 6510338135) (lf 3309867)) (node (lf 2214846491) (lf 1646665) (lf 8781695141208057757862) (lf 3506535)) (node (lf 15369314469) (lf 53331750363153) (lf 7449960551) (lf 92369177608216))))) (node (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 941365585509941392) (lf 909359)) (node (node (lf 647185) (lf 123157516910646) (lf 647185) (lf 647185)) (lf 12819243183) (lf 136904298930391) (lf 25636487262)) (node (node (lf 47832447000599) (lf 138552693194836) (lf 47832447000599) (lf 47832447000599)) (lf 2072733) (lf 105784551419033653416149022) (lf 3359031)) (node (lf 10805829787) (lf 99135754527527676485877768) (lf 7047274597) (lf 3441009))) (node (node (node (lf 78582687194285503361908741) (lf 13087506460) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005338427555) (lf 121510599237829) (lf 1859795)) (node (node (lf 5435957261) (lf 138550948364346) (lf 5435957261) (lf 5435957261)) (lf 3288670225) (lf 8265118743802991411352) (lf 3391749)) (node (lf 48929945346057) (lf 105015844192430) (lf 141302345474209) (lf 3211591)) (node (lf 2214830105) (lf 8560262142083443753096) (lf 8121032745) (lf 3416479))) (node (node (node (lf 1630343) (lf 109962437656616) (lf 1630343) (lf 1630343)) (lf 10920940892388331913224) (lf 119311441649815) (lf 141303956299993)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 170428463505430) (lf 1810525) (lf 3490065)) (node (lf 7969714099905612644488) (lf 46734412161093) (lf 13134568226422339960868) (lf 3391829)) (node (lf 1008894837821505688) (lf 5436448837) (lf 7449976939) (lf 11543830572))) (node (node (node (lf 110511187370117) (lf 13892943916) (lf 110511187370117) (lf 110511187370117)) (lf 10994736874783114616866) (lf 48934106505241) (lf 16846250171)) (node (node (lf 117108525670547) (lf 14362992726) (lf 117108525670547) (lf 117108525670547)) (lf 16711622825) (lf 139103322218709) (lf 3490077)) (node (lf 51129237069845) (lf 8412634141899923931268) (lf 57731273252903) (lf 3490145)) (node (lf 24741763391493) (lf 1695943) (lf 8389500973) (lf 15033171975)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 14295916691) (lf 131407344681134)) (node (node (lf 1187975) (lf 138550679928886) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 136903762043033) (lf 141304224751841)) (node (node (lf 84023517546408279781031942) (lf 136353804124246) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228341791) (lf 1843297) (lf 3522871)) (node (lf 10671579287) (lf 110514274869385) (lf 8121032807) (lf 3539313))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 990910679573217428) (lf 991317)) (node (node (lf 3288604689) (lf 1597519) (lf 3288604689) (lf 3288604689)) (lf 97318524526761) (lf 1794139) (lf 3514795)) (node (lf 10330573015638421454856) (lf 21475344432) (lf 9445746397716005191840) (lf 3424585)) (node (lf 6509830173) (lf 12175328519692063703106) (lf 128108608659657) (lf 3408255))) (node (node (node (lf 40133315338245) (lf 117659019165736) (lf 40133315338245) (lf 40133315338245)) (lf 128104447402149) (lf 9076770979996205891734) (lf 141303956185305)) (node (node (lf 14161240211) (lf 13422420040) (lf 14161240211) (lf 14161240211)) (lf 855785096552431766) (lf 51133398294557) (lf 3375385)) (node (lf 7969822190145161560200) (lf 55530236715013) (lf 125909316706469) (lf 3490135)) (node (lf 2617548835) (lf 5167947789) (lf 16846266603) (lf 12483354682))) (node (node (node (lf 110512261243017) (lf 125355869110316) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 53332287332377) (lf 208915598770268)) (node (node (lf 10268876933) (lf 15302516836) (lf 10268876933) (lf 10268876933)) (lf 1531963) (lf 139103053717709) (lf 3309863)) (node (lf 10478164982626875817996) (lf 98530627489893313900199942) (lf 1612345848116068390) (lf 3391845)) (node (lf 11342749859) (lf 53331750395977) (lf 139104127639781) (lf 15435874311)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 1744981) (lf 1657385143260479536)) (node (node (lf 1302663) (lf 12482895930) (lf 1302663) (lf 1302663)) (lf 3288719405) (lf 136903762026697) (lf 3187075)) (node (node (lf 118208171548823) (lf 136354475212896) (lf 118208171548823) (lf 118208171548823)) (lf 516127) (lf 12986944728738600517712) (lf 3375425)) (node (lf 14966579351) (lf 119310502109321) (lf 66527500754985) (lf 3449251))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 57727112241189) (lf 1761367) (lf 16712130791)) (node (node (lf 14026940553) (lf 14362001475) (lf 14026940553) (lf 14026940553)) (lf 97318323159184) (lf 14967087323) (lf 3326217)) (node (lf 101715094462613) (lf 21475229728) (lf 15504023779) (lf 3162443)) (node (lf 6509830161) (lf 1925325) (lf 128108608430249) (lf 3539327))) (node (node (node (lf 22541666230281) (lf 136350717116456) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 53332287348821) (lf 1153058410315186392)) (node (node (lf 46730922074131) (lf 123158724870216) (lf 46730922074131) (lf 46730922074131)) (lf 1107989974220062870) (lf 68725987057693) (lf 3490073)) (node (lf 50031738724379) (lf 125907840344261) (lf 1062977070778040516) (lf 3277151)) (node (lf 11476967587) (lf 13758931085) (lf 1941613) (lf 13422878792))) (node (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (lf 11879686315) (lf 53332287234073) (lf 16980599021)) (node (node (lf 14295474325) (lf 16644694136) (lf 14295474325) (lf 14295474325)) (lf 16845856923) (lf 1826911) (lf 3506473)) (node (lf 10805813397) (lf 7896134315035445444742) (lf 131407143526599) (lf 3359079)) (node (lf 11611218085) (lf 53331750395921) (lf 1067481769849749676) (lf 16912449543)))) (node (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (lf 127004935774371) (lf 119311307530437) (lf 2023651)) (node (node (lf 1695919) (lf 123157785346106) (lf 1695919) (lf 1695919)) (lf 26941055115281) (lf 123709622395033) (lf 3285391)) (node (node (lf 6715326495144419672198) (lf 138553766936676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228341791) (lf 12986944727638820388896) (lf 3506497)) (node (lf 18144022470681) (lf 7969930299079227113608) (lf 7047258153) (lf 3187075))) (node (node (node (lf 581639) (lf 100066832859176) (lf 581639) (lf 581639)) (lf 10920940892388331929636) (lf 1540282755513507862) (lf 16577781943)) (node (node (lf 7674638256168252833928) (lf 15301640259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1351829) (lf 14967070931) (lf 3244303)) (node (lf 88520954912905) (lf 1630403) (lf 15504007331) (lf 3342667)) (node (lf 123705863938201) (lf 1925315) (lf 136904835670185) (lf 10470088732))) (node (node (node (lf 79791760533807327459983364) (lf 11543273516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1400875) (lf 53332287348809) (lf 1153058409375531192)) (node (node (lf 46731190509573) (lf 138551887888456) (lf 46731190509573) (lf 46731190509573)) (lf 101717107875993) (lf 123709890978005) (lf 3277083)) (node (lf 981886983952629915) (lf 125908377247941) (lf 1062977070777794724) (lf 3375457)) (node (lf 15235113123) (lf 647239) (lf 8389501029) (lf 14227767303))) (node (node (node (lf 24740957888517) (lf 12214460470) (lf 24740957888517) (lf 24740957888517)) (lf 7449485359) (lf 119311441764553) (lf 17249050845)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 2072763) (lf 53332690001951) (lf 3326251)) (node (lf 2214846487) (lf 44535120453641) (lf 9076843046387410583718) (lf 3539303)) (node (lf 125905424130181) (lf 5436416017) (lf 909419) (lf 94568200896536))))) (node (node (node (node (node (lf 1335429) (lf 109961363914776) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 1008921229322190992) (lf 7449960551)) (node (node (lf 647199) (lf 125356540198966) (lf 647199) (lf 647199)) (lf 16040468655) (lf 123709622509721) (lf 25636487230)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 138550948757660) (lf 123710025195735) (lf 3424567)) (node (lf 10805829783) (lf 99135754527527676485861384) (lf 66527500755045) (lf 3457393))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (lf 127005875298467) (lf 119311307415701) (lf 137455464104146)) (node (node (lf 2214731785) (lf 13422362691) (lf 2214731785) (lf 2214731785)) (lf 401449) (lf 9150593986187843240088) (lf 3416479)) (node (lf 10330320810210796666888) (lf 105015844192414) (lf 141302345375905) (lf 3227975)) (node (lf 53328528777241) (lf 647245) (lf 7047028777) (lf 3473789))) (node (node (node (lf 1122313) (lf 11274936360) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 9076798002144061571270) (lf 141303956299961)) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (lf 170427993604118) (lf 53332555817045) (lf 3211543)) (node (lf 7969822190145161576596) (lf 55530505183301) (lf 130307766132963) (lf 3359063)) (node (lf 1008894837821505680) (lf 6241787981) (lf 7315742763) (lf 12214255623))) (node (node (node (lf 110512261111941) (lf 116559775957036) (lf 110512261111941) (lf 110512261111941)) (lf 96218878664867) (lf 66526426882073) (lf 16846119099)) (node (node (lf 14295408787) (lf 15033172047) (lf 14295408787) (lf 14295408787)) (lf 16711622809) (lf 123709890928797) (lf 3211559)) (node (lf 51129237020685) (lf 8412670172895966150788) (lf 61029808136231) (lf 3514795)) (node (lf 55528357437477) (lf 1827023) (lf 7315497005) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 14698602707) (lf 131407076245678)) (node (node (lf 1302673) (lf 12482797626) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 123709622493385) (lf 17249042680)) (node (node (lf 100615582834835) (lf 138552827412566) (lf 100615582834835) (lf 100615582834835)) (lf 516155) (lf 53332690018385) (lf 3359035)) (node (lf 12819095707) (lf 119311039013063) (lf 7047274569) (lf 3252619))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 8486322024707295297670) (lf 972894631594852500) (lf 1024101)) (node (node (lf 82209907429036952849055752) (lf 1695939) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318390276241) (lf 6376104027) (lf 3547567)) (node (lf 10330573015638421438472) (lf 21475344416) (lf 9445746397716005126304) (lf 3457353)) (node (lf 2214797329) (lf 1695949) (lf 128108608659625) (lf 3441023))) (node (node (node (lf 22541666164741) (lf 123156577386536) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402121) (lf 9076798002144061472918) (lf 141303956185273)) (node (node (lf 945840594210685075) (lf 13893173320) (lf 945840594210685075) (lf 945840594210685075)) (lf 1107989974287311014) (lf 53332555767885) (lf 3408153)) (node (lf 1269787) (lf 46734412128261) (lf 130307766132933) (lf 3539287)) (node (lf 2885984291) (lf 14027432133) (lf 16846282987) (lf 1105987))) (node (node (node (lf 6198790635083801870468) (lf 126455380754476) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11068532859376786292772) (lf 48933972287513) (lf 141304224768237)) (node (node (lf 117108257235077) (lf 15435874383) (lf 117108257235077) (lf 117108257235077)) (lf 172627486793770) (lf 139103053717661) (lf 3375401)) (node (lf 10478164982626875768844) (lf 98531217785703672605851654) (lf 13208364209916567142438) (lf 3424613)) (node (lf 125905424130211) (lf 5436448841) (lf 130307900350637) (lf 15436144742)))) (node (node (node (node (lf 1089541) (lf 136349643374616) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 51132995510293) (lf 1657385142991847472)) (node (node (lf 1433735) (lf 13893058618) (lf 1433735) (lf 1433735)) (lf 3288719401) (lf 119311307448473) (lf 3195139)) (node (node (lf 118209782161559) (lf 138553498501216) (lf 118209782161559) (lf 118209782161559)) (lf 34638576148511) (lf 12986944728738600517664) (lf 3408193)) (node (lf 14966841503) (lf 128106595131529) (lf 57731273269289) (lf 3473785))) (node (node (node (lf 73735) (lf 136349911810076) (lf 73735) (lf 73735)) (lf 26940786663433) (lf 52232775720983) (lf 16712130775)) (node (node (lf 11879587985) (lf 14362894422) (lf 11879587985) (lf 11879587985)) (lf 1515685) (lf 14832853203) (lf 3178765)) (node (lf 119307280507029) (lf 565315) (lf 15772459235) (lf 3195211)) (node (lf 123705863954589) (lf 1794255) (lf 136904835899593) (lf 10200743943))) (node (node (node (lf 40133852274697) (lf 138549740404776) (lf 40133852274697) (lf 40133852274697)) (lf 8560118005452542083208) (lf 48934106603593) (lf 1153058410315186360)) (node (node (lf 15944596496389) (lf 125357748158536) (lf 15944596496389) (lf 15944596496389)) (lf 12416639145) (lf 51132995575837) (lf 3522841)) (node (lf 10404368998033204142098) (lf 125908377215173) (lf 1062977070778040484) (lf 3293535)) (node (lf 15235063971) (lf 15906611405) (lf 7315742821) (lf 1695751))) (node (node (node (lf 24740152582149) (lf 12214362166) (lf 24740152582149) (lf 24740152582149)) (lf 15906250925) (lf 66526963769369) (lf 16980599005)) (node (node (lf 14295408773) (lf 16912449615) (lf 14295408773) (lf 14295408773)) (lf 1126004372998013082) (lf 53332690034775) (lf 3522857)) (node (lf 14832378013) (lf 8486430125394151096454) (lf 9076870068535266394310) (lf 3424615)) (node (lf 125905692598437) (lf 5436448785) (lf 1135037413930401964) (lf 16912539772)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 119311307530389) (lf 2023635)) (node (node (lf 927837191354318982) (lf 125356808634426) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703017) (lf 136904298930329) (lf 3293443)) (node (node (lf 7895918115861830975622) (lf 136354877866086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228309039) (lf 141302345490653) (lf 3522881)) (node (lf 2214846493) (lf 8560226109437932765320) (lf 66527500738601) (lf 3219847))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 89464347790445215167578120) (lf 1540279456911376406) (lf 16577650871)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 12349374612) (lf 16846151899) (lf 3260687)) (node (lf 101715094446217) (lf 1728707) (lf 15772442787) (lf 3178833)) (node (lf 123705863938193) (lf 1925339) (lf 1049465172316979368) (lf 11274616839))) (node (node (node (lf 79791760605864921497911300) (lf 13087637548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32438747504683) (lf 66526963769431) (lf 16980599019)) (node (node (lf 10268876947) (lf 14227767375) (lf 10268876947) (lf 10268876947)) (lf 136901614297257) (lf 139103322218715) (lf 3326235)) (node (lf 1286173) (lf 117111747289221) (lf 1892455) (lf 3408225)) (node (lf 1017906985415508131) (lf 778319) (lf 7315693645) (lf 14228185172))) (node (node (node (lf 42334217805837) (lf 13893025846) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 136903762043093) (lf 16980484317)) (node (node (lf 47830433718291) (lf 125358553464916) (lf 47830433718291) (lf 47830433718291)) (lf 16980074653) (lf 6510338079) (lf 3391789)) (node (lf 2080595991) (lf 44535120437257) (lf 9076870068535266164902) (lf 3285391)) (node (lf 11611185285) (lf 6510223377) (lf 7449960495) (lf 100065759117336))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dac3ea88a91386279c0fd89a7108a0a9c19687150d621ea434386890c0213ec46c88d30a6a10444c2862693cf1dac4e18993100e1a3446a81b3132a0c0c29a886111b2279615189d78c02275a4f1c9790d0d27862d585b911b2211430082a713af1a1c4dac33312f325e43d4499d89f61c7e38f899d0d111dde3ca87769327270c4da899311a9273e31688d10ed61f5445481fb134e211420685a5054e19f4196842d0e32114c4d049b58ed60bac3ea88a90d1a236c31688d101e21394249842d081a275a4c9c9b51326236c31688d101e2102424089ce932726d43b582eb091a18dc32d85ab11b218044c986868e1b1abc38649df835a0cba4eec5b90aad26d64da88d293b713440d6851693af269c15f49b589f61a244c9c7a90d621c54181830510c2209c15181ad06611dae17588d70c5618cc46d88d10d1a23544da861f0812264c46984fb13ae201c24c80f1057e19f418182fd03c210cc43088930686178418785450d121dac4ecc7ab0f51275e46984fb036611844e189c7932221ec34487a90f5e1ac435487150e9210f407d82d3138e21144e8c2a7066526d646b862b11b61a3446a863311a2274440389b513ab18d431b863911b2234c43d860108c213ec082831113a7260c34349d1893203c44e7c67d085927363588715065d272e18887050a920b1423f89c9820a234a4dac8d70c56236c34688d5036618cc46889c30606218415183310e2a1ac43d486870d12180427d88d911a611fc4da49c7840e088446c86010ad61a1c4e2c7770f2a1eba4e1c30f05fa224a4e0c6630c4d26d6175862b11b6196c34688d509ea13ec46984470ae2266633986268a931ea43828311058a1a2407d810509ea112c46942eb85d6235c315863311b6234434686510c8e0b9c17282db11aa201c422887b054e0c440d9899906650bae33d89b511b60bac30e861f0a920b8c0fd88070aae160c33e862d11a20c0c18282b910c2209c21689bf8546069422989bb93760cd22a4c2eb0c3e18744da88db0c5a234433d854910f6211433e830305fa0ae415b8861112610b42ab829b0616114c2c189bd865a26ee4a8864292fb1e543c942eb9152233c4da88db0c5a23444be867b0a9221ec17582e3108a1f54454830305fa0adc430889305360c2c19687150d621c1438782c305de081c108825d11b214d42ad862703be0d84206801493731ac435487050f521e4c16186870ac6190a4d2c9470a6e26942ad42eb900e26d42a4887b05d60c44181830510c2209c15181a506561c5435887050f520b0c34382070bf2180446c89b78a6a16bc2bc49b58a9221ec346864f0c8e0b9c17288d5100e211418881b313670a9c1998979133526c638c833493471ac43a3843c8a93233c45482db05b20b5c46d8807108a18b4468897d0a9218f431f88d911a6165423386430f261aa43c289a30baa0a9c4d7c6010c29268e16c880705b6236c31688d11152233c4be85490c7e234c23382d7108a18f446c85950c861e4c3548761135e17044d149af898a139446a81b3135b13ec28b497d8c42188c32f86610cde19c41e0835d0ab60aec218454992fa160c16d88db0c5a234416b884505b2201c46788a91356189429b8549128e0ae421849ab8c5a2344313840911a6119c32187930d521c64181830510c2209c14d89a9834a0cd24d3c1f3040600524bec2db11b618b446888cf115225f433d89a3128e14dc2aa89a58842189a4d1c2db11b618b446882d7108a0b644038303060a0ae415b8861104e155c14d81a50c4a14d419a842d11b21c64229859513431aa43c98642933f039c07b8014933b1abc3da497d8c42197c330897c93371c143d482c30d0e081c10885f911b214d42bc49998e2a1ac438287a9058a1a2407d810509ea234c4cbc4090895263e27d898e932b19ec2ab49938b061f5446788a90c5e18cc46e88d10d1a23542ce8585108a2364172865b093211fc40388d306ea13ec4c4887b13230c444c7c1050d120b144c6c7af13171e54383498984420b3c2be857f0a760a3c306498592c2261446886310ce623724c2c6210faa233c45489850aee0dd423f898785b6196a4bec66f12fa0f024c2c8cf0b9e1834147828d05b60b3a4c1c43d13031ebc4bfc7950e9125f61ae855492f706cc19949798f561c524bbc46711a525d6204844692e70384206842c8d67070404f405f8116017c35c879d0d6525c639486c181161a8c360496f89aa145a0ecc1d9045d25b626e84e3078125ae3d2871692d31c5c4b3c7a50f4525961708963893219624b0c2db0cad257e17286568eeb1eac3ba495d8536256e108832b12b30b0c4abc71512ab1eac3824953800a003c10249518f26253e3ca8718929b05bc0b5807d02a605444a5c00101161a5c3cf86ba8d37000434cc69b0d312526357871e928f138427683c0928b03ec16244e98f4a1d1226fc4df09d20f024a1c001075a1a643c78738837f1c1416241b7837e06dc04f494183da07e400a43bd877a005249fc10508c210fa10ac2150c0615aa084c10909fa10f249ec3f309a6147249dc4cb09ee145a49cc93908be11cc4694939920e118c46a493788be11dc407493591f6117c47e493388a6117c23988d311f624c61ab842a925f220c22f8884925b16642c689189257228c43889298616249e151832c924b037c07681ed0029) (ReplayFast.packedGroup 6 0xc4438344fd86321a2217ac8a905ea1f5425c80f7002a03d441380f1100e0af415c82eb0cae1964229849108fe109c46a88d3034e13f446e82fd0f46224a4e3c7050f561b323d1c2eb0cb2114c4e386568c0714e431386750ab513f62c182eb119a229c3e9862f09aa235c32385390b7223642ad88450baa0a9c33687a30d4e1d7c3c1893b0a3a24f428b861507fe13f430185fb8bf6261604583ad0d761e7c39b4553877e13ca25cc2f505d61f5445484b910f60b6c31c82bf0cae19644b181e11282269c2a989c90b0611fc42288d710c218bc14d88dd05fa224c2918207047a1bc43548719061e0caa291c2cf05a6064c08f44b98972218429189c9057e0b9c1728807108a06944ff829b104e102417d88d31126041418582c5130a1c124e4c2f505d61f5445489a7056e235c31788dd060a209c4fa81a50c3e258c40345238972218417a82eb0faa22a42918941134e0adc42288d7053618bc46e82fd11260c2c4ae832b11b21c5431a86b10cb2258c382847f100e272416245238972218415f82e705ca201c422829b0a460c444e549cd92920cd24e5c29b05d6257419588d90e2a1c5c31a86b10d4e1954382876d0b0616ac16288d7020a079c2f088d30a8a10241a1842e8a470b9c40386530c9611fc46981051396237417e88930616148c19549cb8c5e235c4e5896d8c4a10742ac44b985ea0c0c18082f90aa6209c44982bf06160b9c1728807108a069425c847f11a625660828707865e148e4ab82c48973209c0d288dd0c5e235c3ea88a90e0e10b4217852307a20d8446a84f3002a12e429c89d50c4d1c1e20488d3020a0b141538707129e0caa291c62f11ae233c454842d12da17bc29b89e10aad0bd6073840d0a460b9c17282db100e211443d89f913f623744ff82f510c20be4449830b139a25624ffc1a50366209c46a89fd8922266e273842c85eb0a6c31788d705ea1ac438a833485eb0c44206895911261c144ae82c511b203ec31a85ab13360bd406749598e1e1c14185895893f7039c29182db10f60b94422840d06060c1417e8861104e224c14d89f506160cac38a86b10e0a1c3c4acc2c512b20bc24fcc2b70a4527de248896893970cd438a86b11395148e07382bf0aa6148c43049ef93de19724acc14f01f6033a2a9c3030402237431788d68a47039c15f840d000a22a429188dd060a0bf4413889313ea154c27284ed11aa256431a863911b221ec187895d13aa211440381fb09320d9421749598a4623742a984c501ce1034182882713ea0bf444982bf03c20bac46688a70fa6256446b82a30bc20c3c19887150e2e1ac4353870f0dc21bfc17882ef04e6098412f816300f225322a9c0e7081a148c46e8305104e27d417e889304da0afc007800505d622a4218842d08a6124424c847f11aa201c469855306ca08141e986810c36257c4e3c583061e13ec4e34553886225642a9861b0d0127d60d281ad100e235424c896989ca10b24acc6570aa2152c21886770c4d191e31a85ab0cad148e07382bf081a18bc46b81fb108a0a6c32386350a462362323c29b0c5e235c17586570cb2258c2a88491100e10c446a84c50bca06cc33689690669148e31c887b04222562175c2eb11ba18a431788db11ae191c0fd8201108a218429186350c72236443d821105362566188854992b20cb2291c2eb11ba18a446d862f11ae18c4468864711521f544d380e7081a27c4100886103f621144f68549100e189c2a68431085e1314291845308fe235446984fb053606cc19a851713e71c743b2c7670ec927c632689ef8aa210ba2a4c2eb11ba18c4468862911b627b42a4880693db0b9c2b0c4990cb5152617588dd0c62234445487d50c5e235c32389a7081a080443081fb108a18a446d85610cb60b6c43d829b0a920c444c2c6b10e2a0cb22b3c7a50ebd158617588dd0c62234431488db0922235423f88d309f618bc46b864708a6080443081fb108a078414d81b313220cd443d87150e32261435886a911b21d1c3d486f108761a142b085670479270e204844c93371f5446788a90a6a155c2ac862707a6102420583750782193e2e585768c8f0bac46e862911b618bc46b89c305b621ec17288450c8e193c188899b0d621c544e7c2a70659270e45487d505d6237431488db0c5e235c31888d1057e03c407380f501ee201c41380150a72270c2ac84270cb618d431c88d910f627b435887a90c02273a4f6c715034a0c4419749cf85d6237431488db0c7221ec188868693870bac46e862f11ae18c4468862911b60afc07a882701e2201c2dc8845054e069419a871b0d561e1c4e185e510c20be4449830f13c1270e17588dd0c52236c31788d70b5623644d7c583135d26ce38d89ab8d561e1c4d749938c2a1a143b5c9d90f010bae3b582eb0faa22a44d988db0c5a23444c989c30cf626aa4e1c9b311b618b4468876b13861f5445489a701ce273a4d5c9950aba14e41b082bf01ce00524c9c993100e26ac0d28305104d26ae3b589c3135616bc46c89eb8c0227a634389e7939a1ea24d5c9b311b6160c4c988070ed6270c42285c1054e14d419987190d521e4c321846711a618ec33989aa93671dac4e18993100e1a344d988d5036627824d9c993100e1a3446a89d503661dac4f4887b136621140fd89e693670c444d949e99326201c34688d513aa)) (q (ReplayFast.packedGroup 6 0x95a50bca45149e284451b81d9808a285a00ec017008e012c07d81d9009a211402487fb003a1bfc0a78a2d1096298c42187c101e2281c00a84970c56214451e835703e6156c33f8432945b012c07d81d9009a211402380490ff6007431686ff90aa28042db8a05145a2142123c5350aa9007600b804700320074050804b014e02a407d814f03b2013442280490ff6091c520884b01e2281c37f883b0606298e31488569483005c02380a1009603ec0ec804d108a01243fd862d048d28ee1008a358be6155a515c62d10951bfe3e08843066a1c5c35386ff0c5609cc42885d5147a269c2ab49418f4a1b82123ca0110aa12843e088491086052c520865d0cb628341d18527146d07660268049048e201c0ec85bb0b7a28ac40941d98092091c02688070152029c00e801903b2205c4a083350e2e1a9c37f8a3b0ffa18ac13988130baa07ec51a4a3b83ea18ac51d881294c318a440c49418092091c0ec88170c5a2032307c3d307a21a02290c22104ad0766024824710161ee4402804d100e053c07d80ab014e028400d801f008e005c1728567092a285c32e865b12820e841d1861b0c3a187c31a863904ae096c15f83cf050610a4159860f03b2101c13b85d30a42130c1e0456790161ee4402880d14be114c24d881109a2159c20c4a5f85ca196c30e8a0d147e07ec12b825b0aae0a0c13b82b294ab127c5084a37948a0e841d18355080d0d9e50f8334848f091c07d804d008e0b8c1b380430faa27ec5264367848e053c07d804d146e0b8c1b3824701f6011c2dd8a4c94a71aac3cb4367848e03ec026804706ce1f541718a050c5a1f7a1b3c247029e03ec0268367146f22a4513c6e314370b8c07888b392820afa371c62d11a10d9e12380fb008e005c37183668e8b0dcc31d844c8dc7053c1718a0503ea096c371874514990d9e17182470c560d9a371c62d11650d9e12380fb0142011c00b8a0506ce17a452f89fa8bd318b447f436784b2096c0e981fb0c5a289a123c04d008e091c52d82e301f616ec2de86e31235091e0a780fb009a028402380170bd2091c52d82e306ce231c50d81f504b61d1450cc63312351d1651e82770aad0d9e17187450a820d9a50bc65b141b18d431b8378924b295451f43678942052c502836714a51d1625081490e8a07dc49247458942052c12d865b0c3a09dc2ab88ed14a517a617187d1008601143ea87f313f628142508a3e848f005c02380a1009a03ec3a282e302be091c46d8a61057a050c0a4849f1419091e00b80470032007c00d80a1009a029c07d874505c602a400e8a63146e091c2f486e38c66286a2f4c15f0942052c1598099038e12840a48a170cb628442f486350dc5091e12382e3143212840a489fb1249298e00b80470142013407d874505c6298612b8a5f85060aca3a2c74514b70bd446d474585c6096c12c804314b6297c319874494bf0b8c0fd825a94bb149c0e3474584b2010c12d88bf0e8a246a52dc2e3141e285c0a4494192820af45034a5986ae156252bc21b05a529561d183a106a6101a529c1f504ae096c32e82830606027c0dc8690944f22fc51388fe94a30054527c33b067a0e821b3c3af115e0f8c1f28367073d2936315862d140a23fa525c21b059929261428a478312027a522c3e307ca0e8a3b6c3570e061562380c7a50ed91b8e38089208bd317a426c86e304e5290e205842c94831f04424884310aa2804250865b140a18d431b8379147f0e8c1d083cf06cd28f63128539002a037c0674a098a3a1aa635487608e07189429c8a09085d1b8e0b787030f121b8a51dc6290c5a206440685f3146928e64a88332946f217c3e2874510e128d61ab855c94671b1c36cc79f0db128c63d286fe945f039c50347459282128406f81488acf14742b38744945b18cc4254a2b8c56205a4b5c96b0ed928a60fa82be944b125c5124a27892e0054512c0e102911be63cf86f89447114c3214a218c5a205a50fc96b0dc128760fa886c943728144814a1993f6246a50bca0503da037c50ac8b30029284e0fd88d694231a3432e4925917e2492507c4a1092e240a506c2b30132071a505c7df11c2027a504c0e10029281e20680ce8e0317842c282730a8a1c043b7c7950edd224644887cd0029281607884970291280e50080f10291280617382e310a927fe250848b121927ee2dd82e303f6095a375c77f0dd519264f1832c85eb0bac32482f510f6152616d86390cb10bd617582f511a218cc46b864913ea236431888dd06062184382884505360bf4449830b042215224fac6350b561952382c2e50b721972324c2f511a218c446e82fd11260c14413830310c218cc46b88a913ea1c1430e86350c72192c32488d910f6278442281fb0aae0afc2ac85f100620d8a382c2f511a218c446e8305104e27d417e88930606218431988d705d61c14323865711b216e4422829b13f30c3c4eb49f5834a06b4403849f11a92786185895c8e0b0bd4468863111ba0bf44498305104e0c0c430863311ae233c45482e705ca0b6c15b8653100e211443d81a505360c2c4ae832b11b21c5429a86b10ab2155c38283d30bda19d416283c10c4e041420788d293ab0f442aa49cb93b21d724e4c70b0d5a1d343d1c4fb08791bbe4aa86ee897318dc23f865885eb12e407880f5100e209c17a86370c72234c43d8105034a) (ReplayFast.packedGroup 6 0x258e1b585688d630ba44b141bf8d6204140df4aed8e32262c5454a538b621952379ca530de52bae2358ae28d571aac3794ae981161cfc3ce86b895cf088454f4ae584420b3a571c1ad13752b864a782448de31e543784adf86120b4256ec24515b70ccc4a7c94f0de12b6630d86730cad2b5e1fc81b3070e0ccc56ac94f0e592b4e1fc851c95a3046416947398e720eb2567c1a5065d2b360d98acb854e016c122812f15931bcc3c486d29407197c310861b14052b1e08b844c958b128432d4ac38b3a011c1224ac188da06cc0944abf822e0b4255ec309059d2aee0d38ab29573126c55bc5b70ca92ad62378ab380b604ba558c2e1155f127c32c4aad8b5e155a555c21b059d2aa61ae855a8e770794122469d875a1a7439d4aa7840e15b2551c05b08f22a44551812a954b190c0948aa38f321b563b386d489bf188429b84df0d012a861ad8558953f0b4c16780fb06122a760948a9b86562a664a786d0952f185c1c085f906d2160239bc5350b5e1cda359ca1b03fa095c2ab855907a600ac1b141b983721aca54ac5a707f20e12549c11705a52a4623c8642951f14d431d83730b5a15f2546c6350b620132545c21105852a262d78252950b00e401d82c694e70bcc1834a6988460d8a0c6c58b042208f20adc62705ee102c0c6815a94bb138452e4a5b89ca12442194a238c0213ec30b843b0f021d1e3d58746934f16e44cfc1fd04ad251e1ae842a8edb20943de86290c5618b441c8833105a1db441a894703f6269c40d840d01ce16544cf84e51062190c229847314b610ba4cfc62d105a1ef43158833104a251c4d380e7081a267c2184947928e267c3b688350c5620cc316882d128e0d5c41385930c5220e42728831134b11cc321499f8c5a20b431588330eda20d41ab88270b26190c231899f081220ba4cfc62d105a114c23c842d01e21fe24a3c62d105a18ac4198629107220ac41287bd128e156c30e86210c4a14e44d2899f0861251e3b688350c5a20b431588330c5220e441588250bda17c41e089470b1a102c511842a8edb18b4416862b106618a441c882b104a14d43b68361040603dc2ad85ed0be20f044a38a5d881610c23b6c62b106614d4316882d0c5220e441588250f7a1db44d3840d01ce2974217843108a6251c2f685550b06190a52ec62d105a1ef43158833104a269c073840d03f6206c314883906ae209c2d4864308a611cc21684e51061293629a83570b5a15623b6c62b106614d452e862d105a20943de8a4d1062190c229847308ee1db252ec62d105a18ac52e8832949b18ac41985350c5a20b4314883909ca29343218a5d8b06168c2ac8a5b86ae209a526c7bd104a18b4416862b106618a441c882b08a62934417846708c61db63fc88270b5a1db2526c5350c761024313842b0cbe19841ae83c0943707f41b08558940715dc2be828d0c192496283840f088d22ce188832c8e6f07bc2ab473592aa1e822e7c5cf0c4d1bfe29b85548dc303bc217469580ca0d641d0436786a610aa0e4c6950e6a0eb20e2c60109f61a2a0acc2ab07fe1862054c3790b6a0dd2053c18f02b101361b987450c4a15f2025c1c5011e0722024c1910982142a00fc18714b9007618c82c48033012c00f86e114c6012c00f86e100921fec0268845003203a4315862d10a2212c1ab849709de10ca00cc0190036012c053801d003e206c05483668dc3012c024801f0ff6013442280fb0142011c00b885509421b8442b8a030dcb18c442546e190aa1284424884314021bfc492418586ae15520b8c6010c2505a629c8556803f01240b88017008e006400f801b0142029c05480ab01f600740268807030a205c0b48a608acf1cdc1d6416982e2012400d8019003a029c2b381690d5b0c143fc46a78c56204a2b3c6e10d4e1c5c05380a9066906162de82e5030a203424a865b0c721ffc188856706621fe438e81690d5a1b922b3c2e50b7a125432d861f14d203d40b9842c830b16f420a856714e61fe20b8ca5b01f601340508047149a1f5445482e3030a03a40a1862d11a205c445941858faa22a4171862d11a203c450d81430292061424981c6949b296c07d8047150a0b8c0748a4d150f07ec15f4a85808e03ec1718a05003a02a4053801b00322a141b3882c950b18b452d4a838e2a1ac438782f0950303ac53dc4ef081210b253cc6cb075a1a8e351873c94bf13ec3444a5b803a03ec05480a7009a028400d8019008e005c52f815f14b5297e07d836714bd1ea635887a90d11289e17485bd146d0d9e1b38168803b011c02580fb144e013442280490ff6007440d80e914f618b4425849714f205dc53fc43306ae29f6315885094f7215450084a1029129e624b80eb028929de1ab8432944f012451380fb029e00743fc8a69102e0c145304a758c4a10b2534c7b9100a29a44068a73860a29c6318881894d30b94459c0f51165289e00e814f01f601340508047002e296c53488a90faa289a534c0fb008e0b8c5348a05002e0284026801d14b629be3168a6d860a29ae314890494d3005c02380a1009a03ec00e8a5b05c6209c5028a678c5a20b252dc2e314be03a40a48a5b0942283c532c631060a248a52fc2e3104a1ef44158827106e12842de8a0514bd290612c81d304b5285e10f809e924b284450b81d9124928f631c865a946f128432e4a2d83de))) (q (q (ReplayFast.packedGroup 6 0x2a8e44c880d109624144818881105a219c55186d788a6237c458830b159e069414d87150e321c7458289550da21bc447d8a690912121446888fd00b61b5c09680d716be2b3457e4b5f80f20fec3524aa390ce20b4425880d15462c361858acf034a0a6c38a871912ba2c144aa86f1120223ec58688d116bb00741618b5b81f6081c5464b0d8c6a016c23a88fd0d1a19544fa858311fe079c1224aa390ce20b4425880d15460c2c56781a505361c5438c871d12ba2c144aa86d10de2240447d8a6908222c34468874516b303ec00e4b0d80b62854566c20903c608ea551c82d101a1f440e5830b159e069414d87150e321c744ae8b0512aa1b4448088fb0c6a14f45348a1511a216c41b98b450af9285646f88b100b604bc0968a1501ae2bf2534c20d0585285603c83fd0d492836311842c827f095409f8252941322e447387e512952626360875a92ef23a423b880a917722ec47448cb919e11cc47448c78f2a119c3c348c3802a11dc3ca48bf926e241c23388109177117c47248b7916e25dc40348b788c611e440748af915e204423c88d4915f11dc2398806915b1124225863b06ed0f5e29b8626817b0f5c1e9843080c3018405e48a98c4610ba2bdc57b0c3a15fa43cc0110fa1217e19d8430908718f44c4482588ea2b32402c47314111f7e2d48aa283b30f940ec40158fce00523cec7f70f391e563dc87948f1f1fcc3c747898f921e223e8c7df14291e1e3f187868ef31fbc3bc47678f7a1d9a3acc7eb0eb11d5e3e087568ea31f143a8474d8faa1d323d5c66116191e960188a6881530f9405443c18fb60f02389c7d90e250cf6022833c8f3f0f94506437987ca0de21bac3e506e90dde1f283768e631f6c398437187ba0dc21b7c3dd06dd0db61ee836c86e30ce41b8436f86720dba1b6c33906d90f063e883c08027004c1e0400980120f02008c0110781005645d80148f3b232c00a4795900a00523c7c8c700291e2643c80148f0f22dc00a4779918600523b3c82500291d6645f80148eaf210c00a475190be00523a6c8a900291cc645780148e2722b400a43bb8776005219ec33d00290cfe19f801487630ec400a433b867600521a0c34100291a8638986a08dbf1c4c36f46cb8e261b2a35ac7130d6900063ac80008e4f1d643ab46e98f1e1ba2390c78f0e4d159e3cf85668d2f1e7c34b408b8f3a022a37bc7210ded1cb63ca872c804b1e9401246a58ece1a92397c7670e991b163b38730815f1e2405746c38f121e1a35ec7890ef11ae63c4872e89671eac3a884b2815f1b0c05746a58d8a02ba045c6b901151a7e35e808a804b1a9401240018d3e0002350c6a100012d5e2e5860c93130b5c4c447a98a6a1ea250bc2dd142d2b362d38acc95fb00e457e4acb8b4e2b2a359c0090d6528262d18a08949f18b4532470386821c0a51fca4f147d017e01b805e926711ac4994b4188b6292226fc34109bd013631d804c83b30cf40ec4b1d8c6e2c72586c40b161929a619d8a68951b12245464695892e1a52054c33d0151007e05c801e93f701b44fd42198076086210bc03b042d14161ef850486a30cdc1a8405d806e01721b8c03d06e10dbe01e836e86db00f41b6440187b61002086c0390219042e01c810a805700fc0154b158c722c52506c33d14190d8e19d836280e700fc039406f807e01ba038c03f00e110161f18404880f0f8c203411f8082047a090c04102410476020811c845b010c116422b808608aa117c043045d24d65a089348a170f9c285436586760d92305c3e90c1518361f4860c86f30cf41bc4375867a0dd21bbc33d06ed2c7e01f8b1e964300fc590404987ce01225aac63b06e615da524c10508791afe35f808a8d2f1a5c00047a98c7a189a388c7210e211c3e3d5870e816f02dc52446fd8a72077a34cc11905a10c9e27a87a8864b055c00086990db50266193809906491a8e4ec8790875b09941d686a30df92d4e34284f5088d2d4631f811b05a12d3e08b8448969b010402182cc964f225c5934b4b8a0614044c24b498a6a18ec2c04b478bf21602284c63b136d045608a85090891113e1f383e30a611126224861f089d2d1610382c28eff18ec1b9844e8e47072439146bf8efe1afa5a1c46b08e220425a0c46b08b2241a59fc89d09f6226a59ec373088d2cee088844a96730fa41f2857e942f0b441678113142d2cde2c685a311b12cd618485f90d0d2cce07d843c96632cc42d4859310a52cc6422859511b12cbe08b814a965b00a40a14b2b87f21862594c5350aed267e033899e964f1f3404f44f789ee10ea3c9c7930f2a1e12592c0fb06d210fa395c58f06d60e0421d87470e551d2628b86a98d521d22591c44d089e103c2854b218162009c09e806e932f18dc4cb4b1f8162009c09e8070963b12142254b1b886210cc20484a88e7b1cf41d64b1985ca196a58bc6910cb12c5616d82d0962704b4588ca9906692c3e204847d08592c3627084c29617139c2478432948f0b4c168828b148d2c26312858094130fe43218a090f2500ae015839700e12c1e25085bd00da0e82582c30b16070cac580c95715e52bfe24d865c95fb040407e894a95f7121432c4af9840e090a57bc2270a452bd610d852295e704141624abb86d615b236bc47515751b463ca86d08d5f1abc36b4af1854626ea35dc6bb01152bbe23b82a315c5) (ReplayFast.packedGroup 6 0x278a02fc2c11546017c3e287cd0f7a1ee41858b91024a28245b64b6986322da400e4ba58912209a5cac30b034a2b3c38a87170e321c744aa84e90da21d945ca43ad841205541d64ba38606248a5d0c013002222425cfc01300221d9a5aec90f12422d7446e4b9d81b206941858acf0e321b4455a871512aa2bcc545871d0eca1c5c274868d05d62e54236890716ba244a5cac0d9025e04a40278055172a134428e841907b60cdc5b44b959172239c5b44a9580b611d454a4879802621e202fcaa300be2e5441f883d103621545cdc7fb01b2114c18581a5159e1c5438b87190e3a255427486d10eca2bcc097884d09121214422884f09a214741bf8418972b017c5518b9510e21ff442c8b99903a036442d845306162db4567849b09121c6443588690da204145604b9580be2a8c5ca888b0ffe207c5b9c0d908a60a6c0d283350e321c743688765025e016c43d849b091222145b98882972b017c5518b9510021fe440b8b6386160a6c196871d0eca114c5b1849b0912204440784d1035a26b25b1c30b05360cb438a89551516205431a871d0eca114c4038b63102212141ba82c3040e2e62012c0dd00fa0d2c02981e500492e664ec86870bf2160429a8b978c66204a5cacb9115452e0e1068b8297271d542824b9188a60a6c5c788c511e6228c41b830b01b2069419687150e321b440978b8502512e3e14d8453171e126c2448b91104220c441781b316092e4614d80d9034a0cd438a87190da204bc0948105113622d4471830b17092e3e14d845316da20843dd8823104e0c2c02d832d0e2a1c644aa870f13b21b44579882f090a20c40d98b6b025a035406d8101171b0bbc178868904c212c41924b8b8db6055a5c4c01300221e3a5c3c25f12952e1602a804f12aa2da25c1c20915f908962c18243042208925c0c70b0e5e10fa5b0c3dd12e20dc202fcaa300be2164445888d107a1ffc43a881f16c211bc22d846d10f6220c44286370d1a2d625b0c29b034a0cd438e87650e321b4438b89410e2a276406c8129025e013c02d887b16c22e045b7c30f16dd2e06346888516e713444d64b6f8d1213d427d852d11092d8607d87c710ee220c31b8b590d1a2214268851702d613d427f80c308960434208833f0d8e072c34b4b59956e14ce319888680bf017c299881d104220dc3fc881b10720a6c185846f08b611b41968827105e20c438a86370d1a255432a8a8b0b6220d2299c213107620fc3fd885710aa0c2c567846f08b611b438d8845109a213c36186370d1a195455b85330b0621441f585e116af0a8c30c4213842621c4439885b0ffa0c2c567846f08b611b438a886110d221ac4aa86370d1a2a2c4f0c6550b6221ba109c29b04262064400881706160cb438a871b12aa1b0c545881516c220442348455100e2d74407421385360694237845b08da0cd438c86f1024a228c45288931136227431b868d0caa2adc2d8889f1142079c0c641258536069419a871b0d861c64378871513b22554236845b08de0c2c4f08213024a243448f8373159a2d642244acd89ea1a22092c45b024a243c5ae8920824b116c236801d16fe03ec09282250caa1a344838913168a0132112c5830b6216dc12281e71231084e46d88dd11aa23645bf868d0a6619544fa83eb0b062b3446b405f96de017c40e8821106e1fe440d829b06160cb438a895515e62a2c4178b5d1069017e1bd8225107620fc42388410ff6215c42a830b159e03640d287150e2e1c6438d89550e1e250436886c315e604a4097884d020218dc5ab8b8116e6017c10982c2970301f40b784d1109e1a3455b8b7d8c6621425abc2a100f202ac0b784d1109e1a3432a8ab70b062b344284225844a1ff440c880110061edc404881705360c2c19687150e361c744aa870f13b21b0c3b28a8b14d220545b0881109a206b449e851d0a2e0bbc27f84f90d0e0ffc2e48984844b03640d28b7d10e2216c1858acf0e2a1c644aa86d115e62a2c097812910d221bc5bf804701f616c43a28373151a1894208833f147e074c112857716ae155a5bec1a501b20a6c19a87150e321c3c368812f0252013c02a80fb020a2d9c46288f31146243418589e116e6247c0e5874508221e3a5b3c311034a036414d83350e321b440978055009e04a438a870f12aa2df446488f7114a2d9c5b94b7d81b2069414d83350e321b44094812f00aa013c38a895514122d9c44a888f14d22bf2504c1a501b20a6c19a87190da204bc02a804f02521c743b2871709d21c544aa89e114d22d9c0828b7f020203f45be8a090d1a19542d888ef11822bf25bfc6350c6e242a5bec0d909a2147420c83db066e2bf25b7cb6f103a208441b87f91036209c14d830b00b60cb438a871912aa1bc454588350b4e09140f081e710662dee2d5853516f315642ab8b7787a60d8a5b7cb6f107620fc4238841108a1fec1858acf01b2069438a87190e1e1b44094812f00a2015c5b98b7584c20bba5b9cafd16e3097c1774b6f96da20645b2881696db03640d28b6b96d60c2c42d88930536016c19a8a99025d2dae19787150e3225543688129025e013c02d8055114e23345b4ca6915fa2d9e10482c296cb1ff4400880705360c2c19687150e361c744aa86c30eca2a2c40a8b6110222d8e26881ad15a52d8631a868d0a6619544fa83eb0b06204c566c5e10c31)) (q (ReplayFast.packedGroup 6 0x1a345cc82a7059618d431c8889110a06cc4fc42cb97320a9c346841705960b6c1c48bcf132a2f4c0f08303057e19ec18280d1178a16dc2ab855d0a720d6c07c80c517af0b441698bd5851608b25e9c30f054e1a341968bd30e2a16444ec8bcd9226297c4854389854e0b2c16d868d0712078418182bf0cf603443de8bc5979a2eec38a871913b21b4456080fb05a20c2452f8b259212079c43447bd8a6a16ac2ab4389854e0b2c1c4830f054e0b6c3468bc50f7a16c432d8453065a1c5438c874713b21bc45ea8a5f0d0e24442fc859d047a081c1698b250af52f563f189090b3a08f4103852305a6001400780c5057e0c0c10247bd8d1a234c5eb88d487131a342d58bd5061e0b6c2d5865b0a6a19ec2aa83890f7a15da5ebc30f09f61c7c1964bd5894a261a165c2a70d1a0b2c16d8bcf132a12245d3865b17aa07845e682bf036611b418280d117762a7c38c86d1158203ec168828b045a003c00380f897ab160c1878bd385b60a9c346832d0e2a1c644ec86d10de208f410382d301f62e3c4898ac101b22f461828834979f0c3c153868d065a1c545d889d9171e244a5d3c5b70912196a4cac2a7176e2362165c2a70d1a0b2c4ca8bcd17762ec45d38bc8979b24440f38bcb860621aa5d8c71d0eca1c6439686d117612f2646b81e7060621824cac2cb0d1a2f144ca85b105d526565d38994978b0a9c02d85a7048a1aac38d8bba974f0b6c5ca4995854e235446b82db03660c3c2ce865b06661c64378823d040e0b4c167811b088a0ca4147857a859714d42d582cb178a2e9c0f08994859716ac29a8b9509120dcc547857700860b2c11482270e8a183420883bd0b960d6c2aa4bc58b5614d446787d505b6280c32d844315b2189a5d3c2a70d1a016c2d382450d561c6c1878303174d105e153868d110a06cc18783330e2a1c6438e89d90da21cb43b28b8f082e222443d8bc5178f297c4414bc58b622f042994bc38aee15f4146860c97830dcc29a8a8f0aee0a34306822b0b96074c2ab4bbf930210ea5dec4c7099e1cf25ddc30f06592ee62ea85f90c292ede1878bb5865a2e8e4bc8b8e97331ffc4008b99174618e416d8659176a204424d8807101e195c2c18453054e18cc4098647102a0dac1878601171e1ecc3d8872f0d8610ec30b84f507d614ba5dac6570cb2143425285b7172d2ece1fd83ed16c92e8e16d86390cb2121431988130c8e2e8c40a4baf8f161d9428e4ba3861e2e8a5ccc7ff173220025d1c2a710220b6c31c86010b222e3c3d886c30c2e18541fc88070912196c2db88130bc22e8618187fc940716ac29a8639140615f42bb8627044e08a43068411067e172c1018556973b14d435c86c30c32185c2ea85f90aaa15dc1a1836907012e66153830f0d1a204419687150e3a27643b28b8f102a2e6452f880e97331a3440882db0c722e5440383f908d20c143fc84d1035a14725cac489172316c432d4b8f8c021a1a1b7c69f0e420dba5c6c72d0f092ade2448ab69713133c5b24b8581b220e25b6c00917412dae2d8857896cf00245c44b6589f213fc4c24b6380aa06c40974b0980b6169c1224a159612114236bc29d00f209ca112c009175d04963b586188107083430282c3131a1a1a02fc05f11460c2c40b89031246020c4388a090e2a1c644aa89d90da22bcc545890d123e0c145c88837034a03640928b6b02520dcc07d8acd0891020e5d1805f80be241440c88a5142a21cc04188391722069406c81250449020e40c830b14121c544aa8af3121e1c3c38c86d113b223dc46487f5120a057c36b84530912121446e891700b606cc096812f01fa020a36bc15f10320c2c504871512aa2a2c49089050dae27d4541c63312391b5e1858a090e2a255457989d90dae0074541868901fa040425881570a0a1b7c3ad408381b62e340418b68942b28544824b5d8b622c36244865495af016c15385a715ad2a1638f8332942b0c2c40c83011072069406c8acf0e2a1c644aa86d115e62a2c55a8b5c8daf143434843f387e6261202fc30300bd084e00086fb04c9017e182805f1042216c44c8801034a2e4406c8213044b2d9c5b5405f80be005c001830b044a1a3436b87fd101a200c3db88090ff220445b18a09042606b438a871d15062554387876502a6055416182ef127a082413189428daf1a3436b881d10ce2e545cc82128daf1b5c185868d174e1c544aa8a8b15e6276438782ef003a2a14161826101f603f40808207161a2e7450a88fb151a2402112c30b00be005c00182250ffa20343fc8b631412084c5b2871512aa2a2c40a89e18c6a294a112c30b044a207443381a5159e2e6406c82130e2a2dac4aa8af315162dfc4f046d7971e1b5c41642258616282438a89d90e1e2554177801d150a1a1c344826101fa04041f084f5161a08945c786d6844b0c2c504871512aa2a2c5798b7f0e321bc414d852d0caa28542d8822511822e1250ac1a50616282438a895514d21c64368871d176628542368b6c961b208c5c64a15853620b44688b0d14292ece47e8831024a2db202fc30500bd2ec60d98416975f00440098750975b1cb43b2841697570dcc2bb8625088d2d6e57982c3058a2d6c44d441788da016c2d383f9156a0e1c20b851c9753175430c4ba7941221ac0d989d095070a6c541832c954725545454a0985360cb23dec32d0bf2) (q (ReplayFast.packedGroup 6 0x2034181830510ce20b41878be115de069451c871511fa114c566c9d9159a14b260bc62b11fd304e2d2889906060c141538867105a0c3c5db8be11826069448087150bc228e44ec88ff08f2119c343853511a223ec2fc85ad16a930560d9832e98270a7c320830f17c21a4c38a87190e3627644be86c30d12190c30c84f508a60fac295487991c221e2608c305054e2084607c1a513750a7614e8244834701540d1812e981b081c2b54c0b836626ea190c321063e1aea604c0e301e62242603c1e10479301607180f30f2917fe34b869b0d7617fc39c4c038c5a017a600c4c70a2d2ffe01c803702592ff61ed83e10c2d2fee1e383c508312fe61818bf7860a207251cc5a5054e28e43214bf3867e0d043134bf187b60f7c28d4bc186122e3a5cdc63b0b5a2f025c4c055035e04ba154c50d0d2506c60d882a88967131c27c84b2897b060c25e4b4787c20f7c34242a980aa0aa41ff86a4888713fc25e431b86360296302868680bf017c41f884b10ae2154221883d06162d1c3fd88410f7e211c5f58b9b159e1c544ec868909ea14b4052884e95f718dc57d4b478ff621043df88470d1a213c0d980a50dd5280e2fc85789333081c5a340a5836611b418580d909a22b3c38a87170e3a255438789d912821d9416182ef0d121a1c0b7893d0a3a0a042e480a516c91bae185832f0e2a255438789d9003a0b0c17782f103921a2434380fd02020a040e884b102ae085c37586dc888720fc16d863910961fec2218657060a206c0d2863317ee2142221c2db0c7221043df8847107e1a3442781b308da0c3c5f8884d17e621141fc863310a22fdc32d8b8910921f04501844313312fde18785ab10a607243da894906622fd6151830310752e26429858f039218043da87b30f62252438887650d860cc4177851b0a3a2e2430949998c7214d44cc4b8985560a642e38b8897e7213431c8ba716f92fc65d684fb0f661d9428b84d117d70c1440d41c9861e2e3a02fc05f0392248c4468639114a206448282db17d6195c32c8453054e160c16d8639061e2edc19689210e3216c436886f111ba016c5e44417834e13441fc841697d70a9c16d863910321a44187832d176e1c6449086d10de22f9446e805b08de169c5e44be589362e421c7c6e90431072602f81c9071d2f8e30086848ceb17f42eb8614897b0c74344438f97ca228c47a881712060e3c310865f0cc22d9c1828675106e0a9c1878bb7034a0364567891f0e321b4455a88db17de28621c7c88b060a20dc50c82a7034a036434088f50be217b45b38be3054e0cd438c86d1156a236c38a89d917d614d42d68627081e12f4486830f175a1a1c48a85f90a5a14bc1c7857697df0d542d6855493271644300899297cb222c4818be514312fb63008b8f17cf1dac30a4be5854e205c4518903060621c45f087190da22f941828837034a036455a8bed11b52f96481881717ce0784153867b17ca155a5f3c2a717d62f8438c86f11612236c5f38bed8b5a2f8a5f5c63d17c52f9e1538be10e321bc458488db0da21c5c27487150e1e19cc33d8305106e06945f4891f0a6a2f9a5f4c2a7176d2f9e06c88f511e61fc446285570aaa189c15b820303e60d0c1aa878f0822032c209890d05a22d9c22d83090b8604a4097841905de040c02a84cd09ae097c4c24be58a6a2f8e5db891e97c30c3c50441c980be0b2c0e4888090f3002443c4bdf861e2b3a391c3350d6f1c544ec8bac86a32edc48041c9913220340e4830310ce18e416d865908a6195c2c188df11620c1414f882d034a0cd438b87190e3a28c438086d10de21d945e4804f00b623442db8489093623fc47d88fd0bc2079c49d893d04de1514131872306a1072616d86390d1a23f40d9830f054e0ccc38a871913b21b443788bad171e23ec4808b9511a2016c2d3847517910206139826f0102098c0e486b697bb081c07d82d4973f00245cf4995932a11325edc5830b6e16ac44988a117b318043c5478d86260c5434f42cb8596017c3c64b998c020dac3be856896b31bdc3578bc88f1b2e641538b5910ea18e416d86590cae114c2c18bd90e321b443788bc900b6224c2db878c97b30a9c1828335034a20825b9c1b306692d665cc8b7316b12f361878688975b0c3c52f4b7396e618e415382db060a196432b84530b062eec38a871913b21b443788bc900b618e432b85830cb2114c153830f176e2f3424d88d90c8e2eb25e4c2450486078410382bf05a6034407d812a975b18e44138bc9034a03645d64bcd894a16c45e64bb1840e0b3c1698193023f031408f4b738c720a9c16d83050cb212142448b6f066a1c643688b7311aa20c406c8ab496e72ec417a4b6f836606944184b59854e2d644418303060a216440f8b73034a0cd438a89d916dd2d66153863706060c1442c881f16e6069406c83350e321b445ac8ab510f52f4e43f8013001200443c44bcf854e06cc5d8833296bb18dc5ae4bad847a081c54f42cb8d1a017c5cc82cb10ea227415381b308da2eb459f8305066a208438e84d10eca145a5e2c7470d992ebe2748418975b1a3444e81b305b60a9c31c8baf11421644300878b11262e9c3c6c633113d1e2e1fc86170f1a1e143c586af17592ebe44e81b305b60a9c31c8b9511262ec419a42cb80be0b2a4cac11b0a16111a20bcbaf0c2d0e263b2878a8597) (ReplayFast.packedGroup 6 0x153445188970a960574248817314b610cc1a584e709ba138c2ad83070bde2db20b9c54d11461f342a5815d057e0b9c40082e5107e311c43a889706ae0d7444981730c4a187c204840b11360dd45b6810508ca0b1c45085ab0c9e1ef2163c21103230dac626417386ae224c02d835d0922225c21689f713361374183882116da17bc29b85570f7a160c4508211054e26a44a7824282bb1534451854b188e21d444e864b057e0b94173883f100206cc163835706c2224c23a805b13fa2244206842d181e10343e680fb020a281c44d8173097622b40c8815c93fb153445187cd0a96227432582bf05ce2004172883f058e0d5c449805b08ea06cc62388750a7227f42168c0f01f6041444d8637089a189c1bb867718231a444fa4c0f825a1b344aa8c7293fb102444d8735820a04b4366874714910b1e2a5864b0a9a228c15f82e710020b9441f8c4710ea10cc217834b098a102425b85590ab6226c64585ab0baa041445288a1042219b439a82c68c971534451854b188e21d424c880108fe226c08284950f9a0dd444981b3057e114c172864b0ca620fc02d812d0d9a25541638207042222844f7c5350af926c607d84f51159191637889b08a97080c0f98891081a153445182b70a9627f4100885b03f620fc14d820303e6224420681e1113a191432388a113de126424a8801112606cc02d859715c32b8419a4645913a080442d81fb107e0a6c10181f3112210344f88c0f08a6126424a847f0c8a2004449889b0366016c19a87190da21bc40968c57020a21d2607c20303e6224420681fb107e10bc4c3865b06ae21d431a86371126228444d836b0622317a2a5c54b04020c1a2a5c20303e6224420682010a9a228c4fb889d060a20840d6854a8a9b18a445283050a9a18ac44f8629114a225c410830310b6321c52e8c91107e303c10181f311221034218867709da0f5c5b64c0f853629746458431086618942298c110ab220042c18c0e99232974181885b03f60afc1718801034a322c21884330c4a114c2ac858315e1322e44b867f09da156c29b8b6c990f0d5c4498c87107e323c15181fb191a322a647c5a31125323617182be990f0d5c449829b0b52321c645c801034a322623c89ba990f0d5c44985a91906227427283610f9a30442168a0d0812103444d8bf308c607cc15f82d90c8621d4642c79b129222ca641c47315c5304622984970926224c44e85a915c52b662768b6c9493226c59f8a488a9b187c315889f0c522294181830510b6208456c82bf0a9a20fc1718801182216342d188a1149a224a608c1a515de2bc444e845312d12b66315889f03f6153441f495d892e10ba2a6c629114a0c0c42d829b060a208430f854d10ea18fc31e889b114216544ae889d08be2b8a4aec4e5085a114c2498c111001153630f8311065a1c544aa89d915160b1434488a10c76226c59f810509ca2004249842c8a9707cc1018891081a07ec41f82b710b60c1c56c854b0c7218d443a88a1062225722a5c6270a96153432b867d08612b6615b8ad90cee15442184c818c7218dc43a8b3f06221a2263fc5bd163131f6198861918f71b0c38d4c798c6e11fc4ba4c778da204ba625caf318962d0263ac36b09f615a428d87650ef52a7e54f88570b722a0a639c311058931c64bc81c886fb1c5438c871b0eea1b443618569025e0df430b4c6d84220c446364c6f962a0b4c184820718db0ccc2b586bd0e352a7e319891d0b6e237463686f50c6624742db88dd00b611bc2d5892101b2160c0d282a70486081c108888d0c720b6c54f4c6d8daa3142635c2a704221b3436989550eea1aac10a824300aa2bf41634abd840e2af2634c6010ad61df438682c692e315ac2b4820f12e20db2633c42d18cb00c41b240d7809e035c0974c6385b20b4a630c10301fe252a62fc5970e6708442b6877d0e1a2a2a2ffc3570ab20d2e312842e8417226c1b5846f00b61ccc3a7877d07060e1421f856d0ad20d2c1a283fd01fe040c10585fe98bb1b443b04c5b912616c44504c5989f61a1262bc2db025a04bc07d80d105a6311c10381e10475315631a857d0aee0a36146822a98a718dc242865492c318e44b045c785e2030c17782f10b8e055c36f873c98a303640d28ab495ff16dc57f4c4f8b6e126c4c34c4d97020b1a625c72f0e1531261018750974f18dc5d349878c72261a623c2db057d31161ed83dd17fa2e341c249a9854e26a20cec151033a05aa621c98d15e53106545898d171d30fe209862689670554259475b86e20e120bec17d0306145a186c10b0a0a1b2c3ad417b861a05ec1974bbb81e6038c3e843178f3625245dd417b82f60bc2080c101062d0c863dd8823130902962b38321014a261261ec63d0a7a089c2bc4c3b90620c044354c3988f2234261bc5fd0d0d30d60bf82f08a2b0f6c1ef8514986714d42d68556986323ac45e87e91309017e6018a2b00bd30be151883a985b06945784c2998521a6c39dc04f0e7530ae0ab82f09853078c104823c984f0b0c5c182c49807017c6018c258c5a2412611c1af0d3d2f765ee812c984314e42ad41e9809e07a412241cd848a073412142198432090a60fc79b183b25245f04bdd97ba090a18bc3170589306e06a89429833017c60186410d1d2ba65748400982723e4009800900221e72601c05f180622644068c130b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x41452488910e9e03943578821034e04a22aec5570aba1874213865a8beb05740fd841d114a18c444c80f101ce03dc40088910a72156421383570cb6261c44986350c6e21d4450889b020a0dac232843f12fe1ebc1888b8e883b1a3444e815d01a20c1433d88210aae1ef42ae861d0a7222841a180310cb622443008453084e031444c84d108321d0c4ec868706120c44395415d82ba226431686331146227c20e8389107d10760ae88990c62229431688a30c66227c20e889d0bea1cd43b98875188e261c10181f308a6128424683051122224c44d8b3f1042043c1fc81ad162a146c184875d0efb276452f477382ba226431688a30c66227c20e85f50e6a0a9c173889d0622310445086350cb6114c250848d1126226c1fc85a714be2e743d8477186d6317a39ac8010bea057444c8631114a18b4451841d0e6a21d418887711142057444c862d11460a9c20e889d03662f3c19988930e2a25545ad4771883a22740d9876f8b220a9c3008c6c8e6b08c44b0867d060a012c60c47338e5e1dea37ac591054e06cc5ec45f582ba226431688a30c66227c20e889d0bea200415381b317b517d620e889d02ba2264319889f0c5a228c2db889308d216ac450858304620a9c2fa86f510ea311c10181f31122043c6318bd516291bd60ae88990c5a228c319889f0b562284322c311188117d61fc863711360dac511441d82ba2264319889f0c5a228c31888a50d1a0e2441f841d10020b9c24f818d15f6191c57f865d0c72226c45088930b06153643a836b06221cca20ec15d113218b44518633113e18c44528389107e0c14410830310b6223c44a80d9034a106c2c185ab0b6e2284449846f18a22b2c0f081e503c6311c6358874883718c4452862d11461a341828821034a03644b08c5310ea226c22d810502521b344aa831115e50e261728a8683af069414d81d5962231420c6c2e7155d05762a688a302ba227c0ea82e71002075c204889b05b621d408282e5107e18bc452861f06060c1442d882103ce0a6c0d2841d09ca106c33e889d0caa11842c1838900b6224c2d888a10c8a063220ec15d113e153445181d505ca20fc31788a503ae0c0c42d829b03ce0c1441082e710020b6c43a84091136188c30f86f5068610742fa889d0d1a1a0432a85d50b0615143b986f7031a2c2462d45f58c5e22941828821034a0c0c42d829b03ce0414230854b1126168402d83888a970c442a54389848a2b2409641d582ba227c2a688a30c5e22940eb84091136103420586230c3e189444b82bf03c20c0c182885b10420e2441f829b0bea1bd41a1841d0066196432d88910d1a160c0e981d5113a2db42f083530a8a224c2df87710ede11741fc86c50f0a2a5a37aca5b086622742298499092a06b440088930b42016c12286f50de21b5438c812d065603ec08283090e572c5443a41d5907e227c31788a50606216c44d87cd03aa074c395868d0cf622742e9859d0bc217e45f38c588e571a0432c86570b9612542df83750b0117d630f841b0be90e260fc81ed11210d7e0fc83bc858f14741c4861883af1cac43a854d11460d7c21784991002057444f81d7107e0b94163862f114a225c52e843109da2db432f89f7113a13bc41081a708fe226c24a88930c4e0afc29d81f51142216c1b5893f054627343a7472b82ba227c2a688a303ae20fc163862f114a225c1af8a5d086213b45b6865f085e11fc44d84951126114c4fb889d188e189c0fa853b10b622842c4836b07f20a8c51141d7858e1534451872b03ae0b6c43a42c78a9a228c1af842f08fe226c24c880102ba227c31788a513ee18e459f82c683af1534451835f085e126440084951126016c0ae889f0b4208c431788a5112e297421884ed16da197c23f889b08a61f343958875188e189c0eb853b0606228442d820506d60a6c0028b590a461df4553472b8a9a228c1af842f0932200424a889300b6057444f862f114a10c44fb889d09de20840d3847f1136114c39a435f8a9a228c0ae889f0c5e22944fb835f092a10b427788210c9a21d4395883f113a06b4188854b10020a9c17383330e2a25544ec8a8b19022e44450472b85ca16f433e865c8c9b18e416d85f58cfa19622a5c2a706661c544aa89d90a962e3c450454b8b622d6c4c3887486bf0d0c2a688a302ba227c31788a513ee2274449854b06be10b4262859b0cfa17d2325c47515ad17d61fc86350caa19642d982e7107e200402d81b308ea0e1c28e84258d721d8a1afc54d1146152c449815d113e18bc45289f70f9a11fc21283750c9a0d7c32583bf0cc21a0418185f48c9b1534451847f113612644008453113a225c3268b3f036626441fc88750a36311c421876903c220fc37b864f854e2c22325c54d1146126440084250a96224c0ae889f0c5e22944fb889d112e0d7c5b6865f0d020c0c2ea885b03660fe42cd82a30bdf186463d833486bf1534451847f11361264400863502ba227c31788a513ee1f341af8b3f0606264443a82db188e25842d98205001e2bda2a5c54d1146057444f862f114a27dc3e688a106ee152c32585ef1135192e4fb863708fe111c22681950a1517be4498343113a10d422e84ba8a97224c0ae889f06861534451862f114a27dc270842d08a611fc25dc89b113a0fe459f872a858f264443a4173912e17b42f88b6c82bb) (ReplayFast.packedGroup 6 0x20043b98c09042a208444c86310c66229444f81730d1a2ae4449830303ae216a0b9c4b7083e20040ae80e51812208444e81a702e6108c10a88990c66227c31888a5058e228c028883f00960a9c1658bdb13aa13c20b9c215113218cc44f8631114a05740728c09083e0b1c4518051107e05cc105868d0975082e10a8899095a18cc44f815d01ca302441082c71146107c400877300a220fc3e5888f112a12dc55c841b1126160c2d582b918a2228457d86af041512de20f880100a220fc10a88990c622294330842302ba039460482c711461dcc02582cb096e189a211c215113218cc44f815d01ca302441082c71146107c4008051107e14d445084230a8e106c44e81a709be25843b7887489bf085444c841f100218c44528633113e108c2a3841b00a220fc0ae80e5181212ee33c804b1805108e10a88990c6222940ae80e51812107c16388a300a220fc211868d009619f41654423842a2264319889f0a6a228431888a5058e228c20f88010ee6014441f815d112e137c44e82b90cae1bd42db8892883f03940ae80ed01be224210ac0e5042a0572163c0e502ba18b444c821581ce03dc44840e5883e0b1c451862d1132057407a8821042a2004315889f03e614e431488a501ca160c211889306ae156c2f685f30bea216c4df893088470b1c451862b113e14e431488a50c5a22640f98613083e189c10a880101ca014441f815d01a20dec2e0863d0c7621d444d81050fbd107e16388a30c56227c0f985390c5a226431488a502ba102c21181730ab50b1e0728583058e2294317889f0b5616dc450889300a220fc318889902ba03c4400805b0c0218c444c815d01e220043b980f51042014441f80d1054e06944d4876f0e3221d436882db18de107607d8126858f03942c18051107e0574153841d11320b1c44985b70b62227c450860101ea03c418188211002216c2f089a918f61852163c41d11320b1c346889d00a220fc0ae80d101e2200423a8990883b0b1c028883f054e1a3444e80e50b0605740688633113e14e40f985ab0b6e228444983050cf618041fc84691042156c30b84d106862ebc3c142c781ca107444c8633113e16dc44985ab114207cc29c8583000e003c028883f02ba0c1415c882101f20a9c20f855b0baa0b1c44e818d15f618e42a6889a858f13441fc8469035a0b1a20fc89306860d8c307861b0cb20634229848d097510760ae80f110021dcc028883f01a20af418182b910b6196420f8491084e125444e8603112620940f3889e81cb0394400815d01e2039440082151146001c44c86310c66229444f82e70a7207cc2ac855707a6107451b8362842b057431680f111310396028883f02ba039410a88a30c5218ac3168735114a227c44c88930a7228ec07a85a910b630b4410421581ca014441f815d01a21dcc2a588a50c6218bc10a8899113e196c15d80f50a7220842ac81a506ae26a4449871900b631da2a5c0e500a220fc0ae80d10daa1f34346889d036624fc4c88893130e152c43a499183660a9c02d83f90b4e04bc36986d10d861c643b0861706661a0c28d493f8246001c007815d08fe0c1407c47cd80a220fc153877302ba034432a8c5308fe122444e8899112606cc31983f90dea169c55a889f11422e7436946d5913603940e58051107e057406887cb111e225436a887512c21a3444e8b3f03660a9c3e6893f0d0a1ed44a486af066604bc5c48313009e318249fc5f90c0230f445047cd887a2f1409446d5913604143b980e50daa1c2c63946d591360414028883f02ba034436a872f0256292402d868d1126126c32a477380a220fc31c86350c6e21d4450889b020a16441088c68842b0574318862f1132227c213853903e61562072c0e511261cd410a88a28e6b18ac316889f0e86226210ac21511320394449845302ba03d439a88208e8714e40f98a588e6b261c43a81a50a9701442a5883e842b18c4236845b114a227444d868d18a503962298051107e11e4237847508ca228c44c889d1136314c31b84090d1a229431782a7113e07cc4c385390c4e21d42ab85cd062222cc33487150a0e25544a28b1c80a3057407288a30c5218ac31688a5113e22640fd80f501e2039c07b88211002224429c81a500a228ec2ac885b06ae0a8c4498c8f1911014607288a30c56227c0ae862d1132039c07b889101e2200407a8821034a072c068888f112a160c2dd85af1126228423c8aa50c8603ec3c8879b0eea2764357812f00ae014410a887505ae2f045254215842a2bf2309c8970cc2197c0b98aa916d917be16b8af481cb05743e680e50b0616cc2dc85bd1142227c44983770c5e18cc452889905ca03d4078882110020c0c42d85e1034a0a8c39a8613092222741fc85ee8c271964346889d0c0211d41fc861318ea1e0444d89d908122d4a39ac15d01a218e431b887511361804188846506fa0cc2072c15d01ca227c3178633114a226417280f110021cd432d8987142218dc43a8b3f1322226a39ac0e5113e18cc44c82e502ba03c407b80e7112220043e6847f0922226c59f899110ea18e457a40e585ca03922fac89709c22b62072c5f50c8e195c450861d0c7221d407288990c62229451d885b0c020a8c395c3110c9103962fa86570c6e226c31c88750cba114c30e815d01a212442138499143622742ac880103de)) (q (ReplayFast.packedGroup 6 0x18f4065460587c218121f9c3db07e5252e01d894a96970f7c5a54b6587be2d92601c6251989264600389908bdf003c2f7432190520c825afc2311805265631f8994948f06ac5af499f994e291a359c99f0d65111616f844493a716bc4e94af5801a2bd25bbc5bb19392cfe59f8b7693ab16144ea4bc588ae2f12630c5ad18c1339616f8c7480cf16ec0334ca18b76328209dc2df027531de1748c76958f18fc563457f8c6a15fa5f7c53517dd2f9631a8be496c300f45b04ad18c7e2b4265ac63f19692eee07a8bba980b03a46024ab78c6e2ada112c86504492db644b8b6c96cf23d45b344c38cca130a054c04501511e7e022879e86f301141bc4377808a0dda671c12d159208ea670c0fb0336051a66fc61d16f1269e03189a704b60a0c1174cdd81da061e0fc82be8243061c0904cdb828e02c40394cd98c3a16dc52c406f816a01ba66bc2e5057d33561ab842e803f01b40a683a3003e05220c8c2110321334e26e84e30025334646b8cbf1211333e48184091219312e27d8c4a999b0dac3a3843e999718742ab4cc9844218f44f7499f8b76267a37fc3570b761bfa4f7c5af13dd148e65385228e6b14d42bb8bc3076a172c39a4375808a0dd2059c0b300e2095a191c21f06460b3a663c765127d3316215842d006203141a04cc389f624fa660c775181a0b3a65fc58f0c02075a5bbc5b90e0a2c8c0fd83890c3a32f42ac8557084e2dda65ec007004e2bdc018825b0ab20a0c29a822e98b718dc62d4af5801e2bd265dc747087532e61a18558996f063c1944cb58822046422844458c72111432d41b587f606d428e4abb87f6146a2c4c58915750d361a3834d1285064e1698193059d32ce0cb8450996306cc1fc8c7c995f103415f8cad83da07e419f4cab92ce13143364ca9885e10b41e88364994f010402182d281c7038c15f4ca584a602cc159439f83c20afa033c06706b60e7a651c22105a5173e11085790b9e0b3a2eec6010bba1614626861506121e041678775040e321a304c3130c121a1a650c06703fb07f412d4a118936284264fc3050e4606b43fc4c4d8bba313264ec1fb14b11c8e17e872300a1326e1848bda8ef71d1c599477389f61dec30082070ee532661518866992f0a8c4374c95854621b23bdc601190e1dec3bb80fb0f5e0b4418481c4992710b421580e706753246520822e991f13445ed47df8cb61f7c32b4c8b8bca2162644c98d14bd1f7e24d86908ef713ec3008c870fbe1dea643c5850ad532066408c8711fa118447d4c8788da116c4834c81901a204422a880e98ef16f4036825a98571afc36e8c2a91470bf418788a2973f06cc637496988f625a259cc22705a52b16425884f08aa2132059c2530166095a2e7c2d303262b12065c2cf051e0b4c065853b0b9e1832222c221088a15fa4e9c53503fa07bc19e857c888b1114169413b8b66196c1108b3905a62e7c09d8445108504ee11082d3008216cc32d852313a604ec1ba85210afa07e40f6862117e52e7e11082d3008216cc32d8b3902322e7c12c884307220dd25cfc221059e0b4c0c982850232107c2d9884306520dd417e8be50d210bde4158b9e819b18d429a85ab0afa2f0c2bb82270cca172c2e886270f7a155417b80cd00660cfa63ac6350b66196a0ebc36b08ba13ec0eb4c7391ea17b42f88b6698df016c23a812e8987198c3338c128827004c63740c78826031c2614c6f802200241e08bf298db132c27c851698d7045c31f84811385148616e8520830f05340c3814898d31ba434f427d84fa09ec2b5424b84960e7a630c535151e0a345aa4c5f8e2a305262dc47f0cb5314e204847f08592e365c68618989b16145f64c1992f230524a5c20d0412252a5cac6351729064608284650321303e3868af2981306cc52f812d17cf1abc3da4bdb8d12272c28b4bd9881211fc31b8c791386223c0ca842d17ab12d42854bc5820a0dac21f499b81ea266a5e0c34306952ee65f386868ddf090c37782c8975f035406d8696955f18dc5574b9d8b72196a5c8c61f085d2e265dc857896b718d42d5865a96a7180452949658c72259259fc63905be2c8e2dc8656963b16f4588c4950cb5181630285fd130914ee29d860c961b0cbc54c812c95ef009c017825695b316e40fb825282e30fe42c7817095af069c4b74acb904a1e822bfc5b30afd2b161478328956b04bc09680d502192abe24485bd0cb52aa61a28380954f10244984a53971e27142b746a98d5210ea524c44b05a60a2c0cb8328946f1614511c6010ad127f60788201057d2756300896293a70b9c56244418d12260422049bf8c7a089c16a49a38e6611024c8c5390ab2155c2f88362927f0fe428d488f889a111c0ca80c5023920964ec8b8e8fbf1cbc21e47cd93e6146a3e5c4491646065c5a84773859e0b4c18480fb13a51cd63de84238846155237ac0f108591b8618882c28dab0c4c14c83328cf303ec0a54613881210aa301c1b5066517d6023829304a115361b58bbe8a9714ec313454789c210b226fc3590dc10fce1ff83f28977118460a89a30e2912de4bc897a884700cc1b1441f8c6a16cc32b441b93e60cca165c3f904150b1e2f08614842b18d424a8a52841711a428e41d78ad21dec397843a83ab18dc58641738a6a2f0a0aec2a71165039615381a503a901460ae8051107e039416388a3083e) (ReplayFast.packedGroup 6 0x1f5e405811d10920b5c0fd82bf01a20f941db83b907c60ebc17b8307034a09d40338af701ee233c2dc88e108de2a9447a4275823a212416b81fb057e024c39880f90a72077c5bb827500e209423d3c11d10920b5c0fd82bf01da03a406f83070e62086c29c81df05a609d4099825089b30dac21d4459823a212411085b30569070e31488f4823b047447a862911f2070c1dc83b7075e0c3c1cec2fd16d9070e0e1887f023a23d415388f90b4a0cb438c897d0c8634cc40584d9023a23d411883e507c60f9c22987a711ca118c22c88cf11c21394295862b11da0d5c2198b2107391e9e1f283e7169d136608e88f5054e169469a86430f362524196811d11ea34d447483b707720ebc1878b6d023a23d415385a5076e0ee41d782ff15c60bda0e1c8f903860c4408e88f509b214c631688e089b323a408e88f5076e0ee41d7830505ee06b451c862b08a6232c45d897711da113e1ab840901e210ba0e1c2a7190a0c4408e88f5054e16941f183e70c8618b422988e109ca14ac0cd83330e2a25544ec82c5142a1a2421b88e4823b04741db83b9075e0a9c22788f1038623e4182868d05fa0bdc4748897035a27e20e1c44f11e2164415381c3023a1f6c1db83b9075e18bc476853105f60be417b88650bca26cc4d4880b0f16238426c866d13561e9a3c5c0f105ce27b415f89f10e4b07cc1018653881a0cfa298c897089e2fa4478444f965223b4153811d07ca0edc1dc83e7075e113c47c83050d1a0bdc47481ad0e46239463c8d42889f2ca411543d981ce0e7e31888e0845718bc47641c38c721e2c43f411d873e21fc3c5839f10fe0c4415381c311d20474472865310160b9c298865883870e7c43f8311075e0edc1dc822b05ee22ac3eb83d90136024c0c6880b03860694227849b0922233c39288e0873f0ebc1db83b904560bdc153839f1016069431c82db0cb2114c4b08583066a1c6436886f11792016c46784950b6e273669288e0873f18e416d865908a60ebc1db83b905ee06344b284a111d2238446781ad09a20fe428e89cd0ed108ae1cf8549073e08ac474811d11ca0a9c43f83110ca6202c17386590f1718d432288f0873f08ac474811d11ca0a9c1cf887f062214c44058653960225ea298c11d11ca128424c88cf11c232fc4788b291a490e7e1cf896511c20c146a4439f92c20b6c11588e91a8e08ac474880b036625842c1811d054e233c252805b01ea311c0f08ae0823b0a9c1f283e70c6e31e4470811d08a6122424688cf1016169c02d8bcf03661e2c188868310fe24fc16d8d44823b18dc1f283e70cb2111c16d82e7023908ae1f283e7073e0b6c173822b11ca18dc242852f823a111a115c39f05ce202c16d887f046214bc24d8653119e08ac0c888f08a5f0c4415383e307ce14c40cd8b02873f0f8c1f3852f037a202c1cf88cf093605dc294439f80b6169c0cd82a702ea0e7c570452f87c60f9c227852f092213ac4708d498c6223e26a3c639091212542d888e511c223c43b985b711d935165ac8768823b0f9404d83e7023931ee63d8616965316ac5944d438c66238208ec449082204726a0c2d9057d34fe08782d2957f18fc55f4d3d8c3a077a69dc30b13bd34d669a89769a730f941f3863b090225d250ac3e507ce0fa454582c3058a23c410380fb142934ce1f283e708a6119c2388d329a6b0f941f384531a6934de27285289a6b2d3c45d422b87ca02741f486350aee0ad429e822a9a672394470863f12e929160368a4496530f941f48635165134c61848a5e9a5f0d5c1cd4d2d834a2c12695c2df04a534a60798730942b18ec50a4d278c4a11424eec53913b9349631988ec9a4718cc4804d2190d232fc4304cd19232334448849dd83de277268fc1930646027a68ec49b090a0dd268dc6311a3318bc47f4ac99532049a4dfc05b08de090c564812a874b126c2d883a4826b18f411389bf026a0b3a5b5c63516d5345e31c82e115250e3e1c7878c9a2b248c689c62f12353446315891e9a1f247c686c62b1231342e1d2839d0b620de2684c62f1231341e348865499d72bf41888cea9a0b0a9c4274d038c5e2142680ccf90b36214267fccbf124133f634886568883213c422884d107a214c3fd84fb06d604142204cfb909e21144268cbf10a52f1e5e3888499f316742d388d699ef1234250837499eb0b9420f4cf386320b0a2a9c3b50aa52f4e27084ed17a533c624a89308de7169454886f3161133be3518a5e9677104459d4ced8c5e2bf2675c62f11192ebe35f86c902192bf6188888695b71c7c60a4a7389aa06b427d845d17b51d6e16d8639057a03c407680e901be329c3ad82f90cd2089c29e828983260b3c0ef8289065119a65f983bd077619a23adc75b0f3a18c43e8475b844e14f41678a7303bd1c962d382a700b611bc1998adb0e32084410682090da21cb4097812d01b62ebc0828afd0e4a0ff43ad4ce986222232673c1f103fe1e724e3c12d138e0b2256dcadb048533162048975111e065465480050239280e1038a028ee711543b94b998b1e2e6239ac6350e6917be00685ee888b16cc2224b3f85ca2cfa4b4c40912d104ee31e813a993b010c022857a856b0f941f4857a85630ac404882b486fb163c1be40a5968e029262bc63918ad1e2e2d3878a897713ec25d441788de105a1a6c33706992ece1ef8bb28197))) (q (q (ReplayFast.packedGroup 6 0x1174468406b80d6027a44bc2dd194521fe2d985bd06ed14ee2be857b059e0a3c29d4865861e01422b9cc5b18d615cc68b46998d321e3a2ebc471187102a62c080a90af109ae26e85d682ff05fc13548498bda156a421c4ed0f9920ae2d1859911ad1f6e29a8357030a29742f685f10fb5202e20886268baf138c23d85d70012004419e89748fbf11ec3e586128fb7002400880130f0d1f5e20486268f9b004400480130029167e2d4859f11ad1f2e1b0835d0f4f0f04008801306751d3e008801300121de239ac5390c4d1cc624184e5154d1c2e11385228dab0a9c36a46e186b210ca36ac5a513751ace020804508991aae31989108d270a8c5b9465791b21194485465183661f34197460f8812331422644218c4a10842ad454f8866153c34043d988120f62033c0671a3d175e0338cd28827019c209456180ce1f2a004c0670011004603380108027019c00940b780ce02da298c067142d14be033899e8373019c0dc445980ce210a04fc067013d06de03381b68893274c544441f8a6a0d7431386650cce2d9a1f1c5af07c5105e2078c7287d310ac018842c87cf13842768b6687cb10ac216860f18c90f8e29a89d30d6602ca12cc0b5017609621ecc47d12610ebe32f866116cd0e7e355824085ef010c2be426b8186055c519810c84b711fc683424b8b561cd2115c923122e1214487409b923e24344458ccf1206236c1b9809b12ea265425f86268283247c48688db151e246a098c90f1242241446e837318f1047628b83c70a35027627784e109da0bda04dc53d0c4a0dcc23e874512ea265402084b51805024e16f841e80cf026c47a8531013623d4049806704b6233a033c06711f2024c08e84e5013623d41f183e70b460274229847908c614ac40588e5045604c44b4409d813623d404e86428127026c47a809d0282202c135809b11ea024c12541418126026c47a824b013623d40a088e51a7223c42c6809d1196190a0a0c093013623d4474809d08be18ac4768141073d024e04d88f5013a114c049880b092e0e7e46783498b46190a049c09b11ea027404988e508fa09ae46785a31521024e0918453013623d404e84350952024c321411d80ce23e41f183e709ca14a4249848f1016233c04d88f50b460274548409b80ce23e41f183e7013623a4346811d11c2124469b411d80ce23e404d88e90d1a04741d7841f11e20d2404d88e9073e09ac405806711f21a3432b8a110c72233c43f8311178a303c3a7439f823a16e4692426b80ce23e4346811d07c60f9c174849f14aa14a42dc84e51399026e08e809b11e22ca4476826b10160d8c6a1426b813623c422c887f06921184082826a86c716cc31a82e90ac109ae04d88f108b204741f283e90afe081c1a489c906c5026e1a4811d07ca0f8c65f88cf0b7a0e7c40581b301361184470849507460ee4023887f020a0c440968be70389026e20b8349197e233c1cf880b07b221fc31c811d05be10d404d83090ee60b44476811f04d5105e1a48cbf119e0e7c40581b313ce07121ecc4fb06222d044c081c487730b7c51e439f823a16f42508a44869304741f283e711ca31e431b88e106920ba42468b9d1a490d264728637023a0f941f3839f06920b7c328852e8693019c47c88e5073e1a34474811d155e233c1a486010b1e019c47c868d11d2047455788cf10160f941f38c7911c20ee41fc81b300ce23e443282a3082e0edc415830f05fe225a1dcc067060623e21dbcc7b06650d261fc880b07ca0f9c4728c7911c211b40d98637023a0fa44788b2908b215fc2d988ed10fe081c2bb83490b360c44312845101f60b244e387090e16255402b86b90eca1c541c0893f0daa13fc5b0439f873e0ebe172811c873f0f941f38c7911c218dc08e8b231a490d8e370887e8533127c13ac68d0cb1070e15582990bae177c5b2409d8f36252403388f9013a21fc0e18897125209d20e1c06705fa23e204ec06711f2027417e8896813b047416b879113b20bb444b809d0136072419488f10c7a070a15ac30b065909d61818864812716342cc88f1012623b212dc48f0497050431588ec845f06b4402422b87ca0f9c224847b0d25070e572811c828304741f283e30b7634ba049c11d0b5e0ad41f283e306ae092c52640678456070c08e81fb00ce21fc049866b0b722ca41728ccb11e20c445c7839f0f6a09dc3868b4515b1024e335811d0126070c2dc806704ea07ec1728cbd0cb60e7c117825702821f7c038422f823a16e4172865b03f632f4594809d075e08bc0ed89dd0ab209dc213825b072a0d8a1cfcb29023a16e404e83b9075e17dc65289dd045d047608e884884eb18bc47681c304d704741c4884880cf047442482d700ce0afc0fd822a80cf019c47884590385019e08e884905ae0ee41db83af00ce2db417c8865054619ac2fb826b0bba23b4314863103f623d447085b90ab9019e033826b8c72070a033c11d10920b5c31788ed03f60afc04e826b0b06019c18087d704363292033c11d10920b5c31788ed03f60afc13580670cd60bb43d3830707b21cc410d827480cf160c08e884907ca0f8c0338af7119e08842c788f084d719ac176862f11da047442482d703f60afc135821b07b21cc407b839e8faf038c694426b8f4e047442482d703f60afc04e83b905a603ec06287d7060203cc13586fd0e61) (ReplayFast.packedGroup 6 0x20e41b581ad09a21d246014d0785f601445d686310f66248446e872f06d6300a647c399091a28d21ccc4a108a60c1417e8051061e0e6427d8bad0f661cbc6018d07129b06b4647439985fa014418783050942123422987e1116a242c469882f035a13445ed830310d20a6c19887150e3a27643b286090d0e14743038bb28397019422981cb0732253427d8d45123e248c50788db06d635246948d4b835a1aa44b74d4989f60bec0288d47977e2eb26a2c4fb086a114c4c187910f361e644ec89490eca35145e281ad198a25bc43982f9165935165d68d3785f601424a6c1cb129a01940e583991a6e350e314890e9a6f12045354399860a0e6421a8d371a5234e60d68b409a6f114c699830305fa2ddc24b8b310c862b8c69ac791053627643bd4d33860a34c617e89fe96ef24044338595190927fe3b686a30f190e661cc894d921a12044814399860a114c17e8399121620bc44d859516ed0e6618284530902122c4168b3106062b8c14d88668397072c116c62d1489072e03283050c5a20dc0d684d116820c1441b81ad123e1fc446288f305b2114c48689ff0c7e045c46d82fd18c60b44028828b06120ca4116839903960c0c068887105360cc438a87170e3a27644a087650c1206d44a64d059a0a2eda697c631124134a641b849910593496486849911f5347e65f88d089b313ec41a84d9104d341e41a836b104d321614d8ae286bf18b447d406b807e01aa054c6430c5a165448040658c7a0b6465380650442318c1678117021e04dc64280a9051e183468381ed06bd341e31e822118c604dc6a04c858a7a061c1a04c358c7a0884631810f022e0b640c982cf194e0afc17e81ed03f20ca4092c341051e02a2032c12508a601944278c350c8616a431688d5092e23f261ac125181f1e6c4a48395072129ee14d886a872b0c0c17e8c0f10d501960928c3500ca29ec1ca8a631307114c3218c250c5216a424b88dc872b114c1ca80fb05fa3214426883f09f6260c5d64c8580a20c3c6424cd394be24221cac2d90c7a114c63182d10a7608a418482fd190a213440d883f09f62eb40d68bdb0f6a13444a4884b092e0e52642c4530eda190c0d685a90c5a0cbc38a89d914be234c24b88fa94f7049461a806505b2321453d810f026e2aea3d1c7a3121d29ee0328c35190a0b6431e82d106121e6c4a48a7b024932163cd89490f22276418182fd0ef61e340d68c85198b0a6c19a4c85909a2eb441f4c358c7a045c631822905b214ec245848100ca049461a8c398c5a23f261ac117186a30e463d8c258c52309263dc2d905a20bf41cc83289873037c076874d11f21d5a61ac2d9022e0b44184879b12920e5453dc32f035a2f12372c2f9065a0cbc14d81ad10390e5616c82d106120bf4194839507332ca415f439581be03b44ef8766872318a448b406598720494182863d05b204e40748a7b057e0c0461a8064848f1b9442b4065844e18f40a18391073201941ca82050a6a091c2bb85cb178531963148b2c94f730e41148125060a18f416c813901d230d407482d905a229ec0a14c39824a0c1407482d90c7a318c61ac10f1575303e5f0889c957718a431582bf123a07cc101879c835706ac55d469f833e06a434f4c0389f610ea1b7c3dd06dd2f9e4ec8a5f11692f16314883896ef0c3c3218b3992a2277a3c6c82f175a208214bc69f0f1a0a5c1994b2d921e2eb4452477b90d22eb442d453b8c7a2ce2092c63d05b20494110853b18c6043c09b876393660afa092c2d90c7a114c3b18915024a20dc0d6877b13fe283c27d84d1087b145c3ae874713b210f407d8d3105a11dee3b18915024a20dc0d6885505b218f422988db165a240c240890d09f62d044918a7312de0c243ae877b05a12d06451830305fa21c4028829b136a2eb2596c2d90c7a1054251811718c60b44114822716460afc594832905fa2912594c08f0312050c01480729647037c076878e9643245426881ad054e2a9e20d8ad2824b1d8c092885494f703a417d82bf065200a453d4125860a248c48a82a714ca283c48188db09020fe42d382fb121a0c040288871175a17940924a458c62248a3b1c4a119ee12641258a450ec62a2635588fc8ec7128417a84a119ee1264125848d08a62a2447d884b11fe20b427d8cf9054e0fe40d6893f0eba1d8c4ec86c3175a186402885e105f2219a544c4a119ee1264125848d08a62a2450a82fd00a20c3c55380fb15b22c0e319890895b313ec4c18a5e954f0b6417e8303188e18f46318b150452089c194820503122cb2544c63d01be03b409b8c63044e18cc3ac4a45893233dc2508305148929ee0478072948b092c5164a3d91f628d6318890e946718c446e4a2d942a285e68c8904942b18c4541453b85ba088431e8cf70b6614ea4f8c24b16f906ee3188856827304e40dd49dd861e273635b89de837706ec2974049882204640678049196926ce0f681f90f1d171e61a85c693570afc0fc8ca8934b0b6c58b499f85ae088429e81ed0511152e32f854a91c314f4470498181ea29ea385c00f0e1525de07380f717e523b62768009002623b247cc5a9134923d63c78227059d07de0fb8a3491e3120454048ed80221e52474c0090022004c3ac48e589c62d9a470c2270af9233e10d8a2c919702440e348bb87ae1f2a455c8ab08aa11a446948ab91f6)) (q (ReplayFast.packedGroup 6 0x243427d82d90c7a240c5328837035a134422a843c91370b6408b8a130a762c8a11fc23f113603c4515489b847e03ac02480df01da03c461282d905fa18b44808303113618f408b85610a760cf249dc62d12011dee2fc868a847f012411f82d914261dea3d0c0fb0a751dee531884d05fa0c1441f89dd13fd08fe0758049047e1dec47c82d914261e8447c862d1a660c0c44d862b00a20c3c4ef871513b22eb448588d312121f6e2d687da9137226447d8867175a25e45f0471f8e3e0cba3bdc23f00921e443cd89d912920b645098c65060a27fc18181ad198a1dea11fc04905b20bf411f88f90f4330943148abb02f223742068cd4847f0b6450982fd0f361e644a48765047e06b46a184fb08be25bc662838d85f221ca11fc2fd05f62f120e5c5a50c8504e620a84090a9604e421640eb81d624540e58d051139072e17e8390823b047449d898481d70b64024823f03960e3442a8051061e1e8407588371136273448647a180a20c3c2af80490f4224345d687b512920afc50b8923144621c41008d1294470a6c31783311236066c10181f3028e043c3c74a17860a2d040d68836871b08fc078838c913718fc08b840914920b421c6c1cb047e157c024838d0f42298c2ca8d430d4601422a6cbe110d10e360e5823f0abe01243d0830506060e3441f884d10360c3c5d684fb08be06b45ed854d098a29fc422438d8b2a27fc0d6838d08be1a8c4dd829b10b50e3644d886905362eda0e5c23f01e20b640248a13071a243427d82fd12460bec17c883710e213540e5874d8bca19b21c6c2d905fa298c0248a1305f60be41c6845f1a850e362ca86430f361e644a487651a8613ec5e281ad12de3314439423f9446285c3a682d9149e240c028823f121a13ec22a8bad0f661d944ed80e9106d08fe50b82d90e9a293c028830f10aa157c024863f022e15841bb8b23060a318c1688303106e081c0ed81d30ec621c40d6814b0536011c1c9838d0662156438c891b0de2162c0f3823e949f293c2af80490c7e045c2b083770c5a0c1406f80ed18c60b443e881db03a61d8c0a58393071a18ac2ac88fe942f0bf450b82fd18491d363a68a22949f18b442588fb113216543514a23984a285e52289028e9b0b6402482fd0e9a21541828a13106e34e4486474d8abe01241828a13126a0c0c3a6884b16ee20b23a6ca17107e206c426830f0e99285e2af8595015227fc69a8aea942718fc08b81490163051c058852e8f43045c3d046a388be2eb435186428f4318fc4e1840906ee112c216842f096a0e34285818b028907ae0d68cc4839732cc3d04139813a20b209bc4f9180101960f58251055a0abc04f404983960b7403280490c72126409b891311fa284c52b8a170272311a50bc1fb0d55284e2468907094223541b584530e9703ec21f874b0d7a283e2c78a22826f01240e58065142613ec24c84a108a604dc6238a0f03da07e40fd89010ef2285c0878835162a06b42688c9a826f0b7431c849908a6037c07480ed026e2c5452b83090fa225343b34a0f8932128462381fb1a3e128431c848d05ba283a50bc3051a0e285a509c639091a0b7450980df01da04dc52b8786942712343208d25188e07ec5814a0f8ee633424bfcc7b00a1232e3b98d1e8ec7062446583288e9b13ec4a644d38f0e32fc3a64049809224540e584d3122a0b745df84a301e20afc0fd856b8c56244209cc0df01da0052024c1cb05ba012408781370ec60b7431582bf03da07e40fd87588093072c16e806502720124507806d0c66246c2dd81fb119e2c8c15f4049923e114c1bb88db0ad620dc0d68049121a13ec1b5843b0e8e25fc3ae87af12de297c451892280930b7431f8a57164601243b1456b949e240c07882dd057e07ec48d83050c5e248a09cc1cb0272134e24b84cb80da0b74316862b11fe16ec0fd88cf057e037c07687d08357323c3c841398272072c16e8065094603c415f81fb1a1a06ac27d827d8c5624220d5c1cb0272128c16e80f1057e07ec229862b02f2284c48482fd0a9a2eb402841798c5218ac48e413983960b74032863f0902122c52b8ca705a60b441bb8207051604e40bc84f508a232d4656833f01da0afa0bcc30908a618b448088df0fba22c4468882d0b2606b4314868917b624143da87b30f62134c26582fd12921d9435e8331065206ac2b5827d02f217ea09cc0e9027131ee27d8c7a996727645f14c7b86d6351a42fc33f10bd303e314892096cb1a1c304860716c9050e66387b28273045c31f82dd194e0b4416981390092086c145814300c601a419f8cb3013d072e0e58c7b122e303c24c8d498c6223f263dcc0f0c720bf4028830f03960194489848d120e128446a836b109e165c24c88fd0c66244463d813718c635161038b5298f718e463d8c46991f27640e44c7b840607cc00a810f162a318c1458c7a981f072c42780651226114c48a8595181e190a601c62d12292efe2408c388397019422981cb10a62efc42a848d09421264426884509f60dac21d897f0f5e2eb402882fd048d2efe03281cb10a6114c316884b0902125c426884509f60dac5df8bad073320fc17e8a628397019422981cb0c821234250849907323494468890109f60dac60189051a92352c4164c03860a0c0c4168867035a0a6c39143998942114c1cc8c8f09f6341c318892111ba) (q (ReplayFast.packedGroup 6 0xcca11bc39108a6012411b883d1096206c18884d1035a022c2468a23109908de1c88049130633dc250848d08a61dc450683111102220c11b8532941b283451e88fb133a289251ec1ad09a218cc5ed84fb1212092c620890a944b06b44e84a0d835a220444184d109f6145c3b4894913a11dc667b84a1091a190440f8d29105e209c1888771106a001c52749838722114c0ad83111306240c41b84d1035a28344868a2389f62f6a506c391130620dc481815b0622114c2458b2111b527c65a2857893470c4451c49838722056c18884530c5a20b4465c1ad1471194e01c803b0591056e024815a8723194c24c88cb122a0c141c848cb8ca612640248305119625fe531885491971264465831112fe260c467ca5f0f6a2524504887105f2233c0284983862233bc4c1497f890212646a1890c919f0a9c15a48cb892e120424c888b110621ec2d486a305f621d23abc62f110d10f60f9843c805b00b41b2465382be01243ab8885109e0c4411f84a119ee0c1448b86530e2a18bc4aa891115161dce00389128eaf08fc67b84a1091a1d5c42589f119f51d5e11f804919ee1284246875706220c1451e877314be22ae3da894914120c04433477394660c4451e86310ee2248454180078c6a16ac003475791021b8e18285138c62223211bc87b049632fc444417d836a05f45b08383070208dc19985130d1102a648180a912011ae6598891f0b2e236a146c57d0aee074c1464653941230ea003c53518aa15f400381d316f517a64418889197e21ea2a9c30514c5153e103857a847f29bc11f45318c5221ca290c3110265134e44586291119132e10181f30ead10f6101878886970c441878874847f299448140a9826602a20adc88b0c5a2202099caa30f21022e425862d10a9019e6548033085d0126024808b05ba0494033863918fe2e7467283770696334454481331a4618e446541338c6623ea092c2dd041e1d8c1ad406781160b74024815b007e018c034820f026618f411f82210a62318c0c98067021e027c4cf8124841f01b4031803f01e20afc0f681fb0ca632a2099c08b02b6083c0994269872e18ac2f4420f8c7e01b4107873e8267022c0ad806905ba012409980df021e093e29781468267012404582dd02b601b41bb82690266093c26543938d721e5a127c06d00d2018c01f82dd1156154c2f4862b123e0e4c3c7821b00cd04ce0368063007e0b740fd82bf0266258c6318341049e2de20adc08b05ba01243b1835b02b60b743b18521087a132e2b58914887b0b743b1852106b610f43168c1686b703c40a482bf19ba01040f68cad067610ba0adc0490116134c0ad863f06f20b7466e835b0b76132c1cbca1912050d6e16e8763074228fc16e89fb119e0d6c021833a82b7134c024808b05ba1d8c653815b06f20e5c2a784cb1229153e1bc82dd0ec61b8c3b9891f0c56153a49dc45f08aa240a3b9c93b0ee6132c481477385ba1dca49dc4cb12351b8e265890c82b70b7408b8a1304d2295c0ad44d389a61cfc31f820f841e1b8c49d891e8dc732fc37188da89a7134c39fcc391229134e024808b05ba0ddc134876309a6334439f88cb1a21134e16e81fb057e03b4269896384362aac29c82f385120bcc0ef476381be043c0a4473f8c5624322f4c5e91235134e26987788c9b2894077833c8a43088431e85af13a614822c4c06d06ae16ec1d0454f923216ec1d088cf06b61de222ec2a306610e5e03682dd0b76233c1d183a106b62944087814b017214ba1c9c97f11b50d7e506854e841f0d7c48640eb9a4221ba045c08b01d618e41708049162d022e1c9884f01d618e417080490cb60c141ca883111fa0bf444e808b16b61aaa045c30f054e160c3f288e7122618040e48bed0f6a1ec44a486bd0d860cc430b81a9033e0f241cb837b0b6e1004488873f190e083c04543979226180446a83770696258c483439381d618e417080490cb20e4c34841ff8c722c5416780fb040e11720f8c2f903fe07c4654840d0cd10e4e075804907260e56182863905c2329c4c380f10c9a0bf415f8433085a00cc206833f03a6064c16783290ec602440a6839700e50e4e075863905c20124182898705fa014418789a30b6216dc1c9858909f6297c3da87b312921d941ca81ad0662276c153884a93b711544ed4395905a0e5441a45898b1221321c9c98705c2045c1a58b1507261d8c0a549a381d6012417e8051061e0b841828a2316b608fc455855309f6297c3d9876513460c144168a4f8c6620ca511c30f06ee0d2c67d88ab0b1213ec52f87b30e5e1d9426c89a3835a276c28d83f911a11626187890b105e072415381ad136911762c4845d06d6268a0e2c6010eea27646438abd0389285e5f4890a940f20d465f88268ac30a9c2ee4553960623ea1cac77310650d2e31c82e104d3045c2b040eb81d6245461c839105b203c415f884f072a0bf438a889d0e1e0c3c31582f11222053c0f98203002a043c503423f85b218f408b8a130ac214ec06f815b81da0cf2075c0eb009208fc48f885505b2226c486843d01e20afc50b892302b601441878a5f0f6a2524511887113fa344a0adc89b121a0b640788a1712460afc31e82fb05f220dc43881ad09aa0a6c524833106120b44167810f0452089c3c7803308660d2c454855304d2056a524c7171457259c3a6443d9136) (ReplayFast.packedGroup 6 0xc4414b8a0905f6014418083110422288c437436f8c6a2c5a14bc237021204cc5324139911a0b9c17d834b14ca2f1c3da8949141221644fe87568267012409c883d0622022c084823702660a5a09cc1390212022c11b804905fa01441a5836f060a0c0c108850f175a27343da8c1d1039143e434890b16fe0b9c4f6829b14122d6c2c185b10e36242446986c30bc22caa108c211151628344aa84fb0e2a15321b7c883139a072e182881e827304240458237026718dc07889db0cfa314a084c049026604e44bf81091116243418888ce8213134c18886290fea04244874139826604e418881cb052f2134182881b139a0bf441f41cb827204cc0e5890d060a20dc0d68311133a27420e5c139062204cc045862b039624243f4810989f6117c52f87b50f661ebc4a4870d0e5e25f41618a8b021210ec47c8643041a0dbc11c860283970c44078830503960a5c4ef87150e3227644be8a5f11f2242c3ed88d2852f0c445458c89052d072e3b68cef105d04e60998049111620f4441892f02722eb417e88748273222c3d7897d039504ce09c897f0272022c2048435046e0124269831102661fcc491862f01e2246c217835707fe1c5450488710602277c41b43ff92aa2764162817d93621a22099c31102f218a4078842d085e13141a1835711ba11cc2d488f902661e443cd879912aa27644a486c50eca0b140be82c2848f25143a241398116102411b8a810272215440d80f1035a10b421784c50c5621441ab8805108904e604582371502102421a8049048e18ac1ff8311052e04e4287891901e218ec21684e109da152c474450f88122ce447c80f1085a10bc27087cb06ae197c46c863b07ad0a5e18882110b2a148454588f90eda1c244aa898b035a1af438a87af0ada1dc45a38689007a0db427f8721052d0ffe54084090f8e21dc40f888701e206b4216842f098a2f4c1ab85c30cbe21ec1eb847311f218ec3c88799111227643b286090a2e2ecc28e424795021024078842d07ce0ffc123891e87ff20dc0d6876f1115091e31d854a82732a0441a80f10c7604e20bec20d02f908fe2d585350c6a0a345e185ed0f7902a64e482c48117022c11b8049015220f411f824705ce212c26881ad0f7e210428784f909fe13ec42686370cb6160c17e805107fe0296188846907f20b2c3ae87690ec21c3c4ec89490e5a0bbc5c7868706360cc42e482ab014a2d8455445419746277a287c84b05ce0c444a68ac508d20ffe4228ba716f908fe054823f048d0fce3028686847f2fac054c08b046e02a40d6823f06220fcc1ff8905065e1c5417389551a362a2c5ad890087ff18c451f82e7062218c4551875d1196150448743f386220fcc27d83ff144a23ec38d86370d860b9c32d86450b060a9c48085b116b6234447f83f90c321784181886687ff0fcc32284fb16fe0b9c32d81ad0622134415383330e3a1d9416583ff11a616c448543ff835a0c4415383330e3a1d9438d86c30e2a2764387895509f62dfc173865b0b0613fc27c83df024625c45ad85b111ae229c33a82fd07fe0144287801d05e218640a985df14f2042a4b8c8c111b2266448c867507fe143c30c85e10a670c0c43743ff8ca613fc27c893d0a3a0ffc05243f3862206b41538a84847f02a404582370092220429984f909fe13ec4418637047e13440d682e7054e0bf4028834b041721dc3e383310e2a1c744ec8765171e1a1c18d88890bfa2e541f9820b10f524d630082a709f613fc19983b70e2a0fe41ff877512e114ce02482370a2614cc455c2fd069514ce17388ab11122d6c29948ab835a0a9c30089b50d1502a60458237015222ac416831105ce310441a8b5b149d22ae0548311011608dc18289351156297c53288fa91570c444554935860a022c49a84fb146a299e11b8a658c6e08fa49ac0a9126a022a51fc921144718d411f4a0d99e626343444935846e24d469b49db85ce19624d1c9e3141126661738ba69307030c109493586221a243da870d003a03ec4a482a7066603a60cd80e905ce051a003c375000d02a602488810152207a371c6011111150631b8b16847f0b9c58b40a980921b8a045c08b01520e5c11f815b062202a44818541144a1c5438e89550eca232c1618a8b040e05042348b20919713ec4ed40a9847e056c02488cb126a02a460b4935835a24d44d140a9862206b421a80a9173623442398a38919708fc0ad831108d6232a11fc23f14ce20da3bfc1f304061e3a288c9550efd02a646f87dd0622240410885950a4202a447c82c30e1225544c586bd0e2a1ebc2b6868906da13fc288872106660a9414b477f928a1dfa421c1f304061de21c8c4f50c4a1a2c4cc82c2815702ac28e42378092114c11b8499092e0e44442884f122a235418885a90c861e6c4a489ce8ee713844214391846e125c2408415072201243b981ad130620f442689e78622279c52f49838092114c11b84990902125c1c884150ee6260c0d68a0d1446114c0d68311147b13ec20dc2a7083624fa511c311035a114c51c890c941b268c46d4983835a222c441887b09f616a447c86a30f3221d43b2896f12af0bf44464773903e34a440d882f104e0c4467788f8846f012411b8885109e23f44c184a119ee18c4319891712221dcc108831105fa0c0c44e886b1412255c6794983846e1cfa3b8c2a50352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ac44e8453092e23542e1892883b3006402488850622022c25084f305d2076463a891304b223542c786a306062444290886a84b30ba412c44a1803213cc2508cf705fa227418186ab10d51a8e17485b903f6092c4c886a3002a1cfe06f82be8d5723f4355824b12261ac61518bb68d4716e417489a68a8f14dc42444f380321cfa00fc01f0e11062e205854682ef16bc2ac40198032022c024818b01e20b8c10884f309320d8c1bc81770c3e1c2400f842c82ef1a44358401f944e01b42de801f02ee0532279c0f105c6134c27986290cf318bc543891a89e70c441718923121e13ec4f381ad10720bec59688a50f6a1a8c50689490b06081c15a8179052607ec129421181e21204204842f085a19e41e8817709e612d410846038d2212e20c5c019011601240c5849905d202ee1b181d901760d6e078820f06b61034384454b93be27342a5454d940e20ba0c5c01901e2022c171860300921534188818b00da28140a686e581f6066c383418b8032022c17e8603031601242a68311060a1dbc372890d139a0142372c311035a0cbc38c897d0e2a27644aa83751272190c372858311a61a1c16185930bf2081c2bd890a8edf27fc41b418b81e2102421684e10cf2062c108c2110e470b8c107835a8423002c108418b8316142a384c2bf03f626aa33cc2e301e2083c0a6454d85c6222c17e834b0cf2220c4978bc709f615343d9806d140a1cbc599467985c619e40368a0502220d6a33cc0f1081210b426282fd039606b41a5887b08e60c0c09c88588c07006420a804908a6120424b854d0622180c33c86e5835a279a33cc019090210541828d311a51180e2298d2511a60c1441781ad0bbf0cbc2e1c71912fa0d222a6c88310f60bf427d81cb10ea06b40a1c1431759152e38a89d9171e242a05dc2e9093201b42de8b0707460d4c05d440783b2102431b8aaf18f2270c5ce81950a160ecc270815b98ce184a00cc08b0032056c5358903080e056c00c8905011629ac481862f09b223fa0adc08b02b60064203815b003218c40458633123a13663488b3e891b055c22ac6df1779101e3488a2682b70064116411d8c5220da052c62d12450066045815b00320ba40528311023a114c203411d82b60294188808b00320ba408e840798ea24041fac305060620b464c81ad13ad0a5664c8bb6823b0c4446f88b10fba123447d84fb060a0bf4181882d00a2219c0d68bad0e461ed43d982a1052a1c443b282ef05e2098c0a8811c83b321fc0ec425980da16f458383a3079e02ee20380910176324412c40a58032022c174815b06220294229845508d231d41fa81ad0606153431b8aaf0cb62e7446c88610b06152a1fac46908aa0ba41828296814b056c188808b00320ba41fa81ad09b231d4052894d060613ec2a6c86913ca242a052c2e9062210d431b8aaf0cb62e744a682fd0606160c27c84ff00a2029446c88610a97235c290c2a30a1f17845f640a589a206b4188813910ba1f0c05244d9862206b4268848d0942253418184fb10d204e446943f582b60c44045801905d20fd463a84d9060a20bc41a8bf9054632fc391882715b2066c036867889b3022c00c82e907ea18dc5ce8305149d0fd624684a119ee0c1417e8bf9104e20bc3c687b30f621cbc36184d9049620cc2cd85e107f22d5a14bc827155e20ba00cc15b011600644818311052e11cc468830505fa20b444c89df0e2a2554679820713f6305a14bc01902b6240c188808b052e0c1417e882d139a226214bc31111f60c1417e882d1132277c38a871912aa27644be8cf30d0e190c10385f90ac618ac480850911fd08de29b85ed0aad006600c815a82172e3c48f40198622048c18282fd060618b447988c50fe220dc0288871035a27344ef87150e36255438789d90966007417882ef0886054c12f826104c6042c36386c90ace1a5c35f807f07ea006415080ae84170f841ef868a82b7022c024888102b60ba417e81cb00a20d2c10582a306062162105c4d1035a0cc438a89d90966110c1058bc684230b8c06f84110222052403688ac82730a8c553408b809208dc0458885109e04e448b8629122a0b9c1b78645122504e609c808b01e2213c0248885046e0a5c17e889d060621ac14d82e7042224445f081e70e2a1c644aa86f1003a03ec5618148852f022c5e5808b052e244c48a8139109e01244428311046e18ac4888a090e2a1c644aa89d912fa0b1434484f501f61f9c42785a50c8610dc4838409173622b214bc08b109e0124322888484230c441084139811623f435581390116213c0248885062208dc173821196b63104489413981161cfa099c63718a610bc1ab837718f211340ca8bd482130dd42bd40e9881a132c15f408b809204e441e83110212022c11b80e91036277c38a895513b20b1452f868901f6213427a899681d3012409c883d062204cc084823714ce213452f87b512921c3417d8051003a0cbc07d80e8827304cc084808b046e012409c82110622299414b831113be20bc07882e714be1b943da80510e1a0074670832e8423223440f81ad09aa08441a582f910b20a6c5248334842306b417380f1065e18bc38a888713b20afc5e38689087a18dc27a8b3a827304cc0458109046e012409c831104220a5e38a895513b2297c1738a8b16fe2c5a108c237021204cc024808b0272) (ReplayFast.packedGroup 6 0x38c623863901a203cc60a8a570e3203ec3688ac082d720643fd83050ff2277c4e681ad09a21c74165880e80ff035402880770c62018400c841500fe06cc236869b02d6305438c871d0da21d945ff804f026e036e06d80ab860a012c05540db982a1c544ec84430e321bc43878955119220e444680db06020074679887305e203f411a8c29171503ce079883882d711b403b863100c2078400c8415188e034460a826f02d613145af8175009501fe06a80770c62018400c8415103201fc3ff8303060a1ff43fc804b0536079c0d68b5f12b6204c33e8647102901fe00c88030c6220643db80d500a201dc03081e1188e0c0c182852101a21ff43fc87150e2e06b426889d9096625040b7807900fe128206ac0770c62006417e85c7103101de00c863100ee035209cc76517e10356187805105fa029203bc311061e014403b82db12ad01de17e82fb1032223441c8639153e33f2030c415014604e4318806105ca0b6c674819c80c31054051863100ee215c00c8139103211b40d988f711920184028869b061e20e41808873182a1c5438c871d12aa1c3c4ec86d10eca2cb45d68443026e098446e8075099e035400e82ef05e203f4131848c81ab1a1c2fc868908da06cc47b88c90fea223422289210c0e2d9434e80570d922ad203ac30f182a1c544ec86870bf206cc236871d0eca04dc34484430e1e255434d88f711921fd428e81b507da05ac5b280d5124211144468cf3050230aa030c415014618c400c881905f620e438384d10c621054051807710ae04e400c881908da06cc3fb83090622223431c832305a22aac07d82fb009620e406c8ac10d9a1b3c368874712821c643b087a302de0cd428e8b51023201d414983eb013e01843ce40778032105405181390c62206435880510d3620e436d84c7099e01dc180887280ef014419b846d036623dc46487f514120a6c03b87150e3222344ec86d10de22cb462b826100b6237236dc415014618c400c881902720cdc23681b317b613ec4878261179e2372358c415014604e4318801910320cdc2e3c7070a2f0bec41c433786120c3c18888a5111a18e416880fb05f620e406c84d11582317418788a506120c444468639059e081c16880fb08da06cc28b84fb121e098446e805b19c60a6c1c6428b8c6e329c15f820303e619a408c8ad108220a2c58a403980722eba165caaf0eca0b2c40342618c6e122458b419d8272028c16d819d10ae2234625890f04c22f3c32288dd16ba2482130c0a30d210206080898d088501de14d8a090e2a1c5c38c89550e1e28c4368801d0b8e013c03b808081b70a9419b404f81b6013a0cec0a3003229c2079c0f30f3904e60518631184a248a051c01902721ac436d86dd02be012c23480a317960a8c0d2832f0e2a27643878955033a221411882fd113a33cc08082ef1a5a072418d82f10d1209840aa82170657141439386ec833b0c0c09d886b12260a8c5da40a381b22f2c17e889d034a213c14d832b0e2e250438a89d90fca22e4335805f0d0e1314051819d02de055403c807f0c091b76358830510611b6e3588c028d6b262428246b18272006418282fd00961c9402880ab0d37134406c830f0d6902ae18287bb104620a45fc82fd00a20c3c0d9846d065e1c5438e89550e1e27643b284430f1a1a1c09b86b1103e007467980fd05de0bc414081d104c6055c36d86dd0dbe1a6c35f8bbd01b602aa358c2fd00a20c3c19787190de21b445fc83050e7204ec35888348e730b6c31b8bf905fa0c14335881b00be0a6c62b867d00b62e9432c47258e4a04e20fcc2bf03f207b44d9869902321044568828b819e0a2c65b4725860a0bf437288650e0f134406c86b5836611b435a46e58c5a20da35ac9df015605ae38e8765036605aa19bc20b184d09be0d98b63054a2a6a055c7190e3a1b443b280ab025d05ae236851d026e1c5438b871913b213a4368846d17fe10645fd83370941028e19a8a1f02d501de139826f00ee028c1318261183604ba290c303065a0a6c3fe413980322044234813909a21ab2234c30f068b0bf402841398d6a0064408813908a632042348637100e31fc5cb87fb174e0b6c3ff8b9b0557191440a41398d6a006440887b710061b9406881390ff60b9418287f9035a253427c84ff09f6203c557880715a61d743b4875f13b22524274833308320aac1a283f282731b9435a8019172e08c400c866b02720c1417e804b00a2017c5f483798cfe0de209cc01910221edc4048201057607cc3fe8c050ff206b44a6813909f61484403880f172a2052372c019172e1ad400c86e507121fea372c6b5003220443358231060a0c0c17e804b0ff21ff4028805f035a273433e8139101e2adc40346b580322882355c30f0d470bf440045f58bfa1ce22e1c6b50e8108de2dc823688ab055c2e4845489431a1c2508688809f013c09740a9820a02a2290c591126913ce2de83b8894313fc30243798f7a205212cc12f0bea0cca108c4f90d11083e23b8b43101907661ab8a4d0e4a10ba05dc0ef0e05007e02c894a8033022c00c87e70176245c0ec80f105c608446578629122a12641b1842d06f2007a0ecc0190176352448b40bb8032022c02481d905c6083c48a84990175083e0248019110a022c0ec82e301e20c4412c820f029a1b940a442e981f61c1a12cc2fd0606)) (q (ReplayFast.packedGroup 6 0x18bc40940e59072038e3178832800f001c02780e301ca105434685230ff60bf4028830f0a42126c4f08ab7189e214c426883d18860722290c68d05fa014409b852110a5148e346849f13ea0bf442980510a432fd45db44cb971e27144ea40e596fa001e02780e30d1a001c24d89e101ca148455c8ab70b6e187431c8a3b05fa0c1402884cb142e0f2c0d2829b160a2fa4444452181c6001c17e8051009e1a3424d89e10c66100228bc63905b609d2200cbe912310396071804f0d1a001c24d89e101ca2ae457f863905ce0aaa072c0e3009e001c17e849b06f603921e5cbe910dd0396028868d060a039418187fd13b62fa431a886e81cb014434683cb01ca1fe4265863513b50f2e40989db17d218d448c40e58a1a01760f3829b061e16742f08a090e2e1c6438d8a310de21b0c36b8273048a186403e83cb00ba170c2004007800e013c07180e5068b1a3420a81370a2e0d1446c42258be2089228bc4150d1a04dc18282fd00a212cc265cbe91069039617a800701c618cc0728305106512ce628840395322f7a0c6c2a708de0cb209bc40313e9001e02780e30d1a105409b818d000e0aac25984cb09a3191446c44cb89660c44027849f0d1a0a9c32288b30fda23bc46089db0e2a2dfc4aa870f13b20c1441a82fd00a233cc00e82f10d12082408384b10a66009638a89d90d0e17f438b85a705e600942f38942896722241a2cbe906890aae15587fe800f001c24289f4831b013c071868d172e12cc31a818c896716fc1738a54826f013c071868d082a18e424686ab05b6196409b8d1d102a092c5cb448d8c722ac2237c4c70e310e0e0d08c228433073410c40e38c62013c0718857091a12cc265888d054e105419687190de21cb4319891d0b5614d4268890f17362374125846f0b4e016c327836903c232e41c144d196020cb2267c3fd184d132e20a82db087e2a0a263c6d10de22f22259c2a70c6a1054184830f0622014444682db162a0b3c21f8be501f6081c17d88dd19f22e144df448d8c62123440c44a197121ef2246c04f0c62038c17382cb150506a61738309061e0c44028888d03520be4055446d85de115e0e8821688ab0be441d4443860220ca21fc63516b60de4201cd1d04950e8e57c857881c7038c31888571242191416d888c871b015402d8ae884572d1c3b58bfc81c7038c31881bb90ae24840d7c6451119038e07181ba80af06bc02b8b1281c734bc071804f054e2edc02886310b2218e4320850d0c66247462788dd08de016c5ac8b990456261c54f851686f3126c2db865a86730be417d881c81c7038c6238a15040607cc31c8a710c621e7419bc10f17ad038e02780e3142a313c17a4175854e2ed2071c1bb009e29c424f89870b060af4318892117d2038c1848174850b206440a85611025009e16782d3032603144d982fd060a0ca407c8285004e0942191c63f15561a62102caf70165036e16780fb040e036a014c229044e06e4102802902990bce5dc87150e361c3c4ec86c305e21a2430c815503020ff41f78604850718ec5d540f3893e07ec2dc8b9d01e631dc665879f00da27ec14183a304ee100c15940f383f616e40798cbd19ad03ce0fd85b901e50b1e15182c6850316fc32d426f854218f465382cb11b60bcc137828085e70b2c31e806b057e08a469f877e85030b2c06f877f05010b2e24f8b5a8543247c62788d88227127c5f2827511b901ae24e81b9028e0534089806a8503037c076863d05022f9459188f5044e14f417942818352236a11ac04f049a08d2130c639093e2e72126c24d123e18f43188923186a0bf44cf8b22849b18e424f8ce504ea34ba11ac37b009e18c41268261123e248c31e826f05fa0afc3bf810f18c608d4168426f8a6a18f406f8b230efe089c17e828884c318e424f827516b62482126c631009e10541cb8639093e09d45414235965208a419441a98eb6311a0cec1a905420cc20bac6010c72013c24f8275171e1ec435e8135121e303468b416b867215a2065c2210c7233942428d1d0afe032c29141698b66339468e8458826f013c3468afb101e18e413a849b100e0dac4b0858308a604dc3a582d2826f18041b5820714a504d61b58a0e81b718042c780da81e7337c5ce40ab969a18e458a849f059e063413a8117021e261c0e9824d0f3a03b41018029029a149c0dc82290155038e0288639162a127c62382fd059e196c07d8117021e03b41038583121e1e7409a89210c02036c46e8c4f1505036e22b836b087e1ccc2b740d583f6132a055c2050b7e00cc68540a58c7a2b92051c081114a0c0c42d408185fa0e32027c04f082a18c4051891680ff06bc35d407794121c5403ac95513b233cc501868680c307cc0b4404f8c6201dc0278061014a0c1438386e480c30064510804f80ee18c403a82e500fe013c42b8081060a014434d881a809f01fc23681b300ea0b6c03b863100c2006420a8c150e321c74368876517fe013c09b808100a21a6c06d408185fa171a03fc07505b60b9403b863100c2078400c841510321fec3ff82fd0a420c0c18287150ffa012c4aa81e716be2a2c1bc881280eb01840f0863100ee0354028807f003205ac03a869b082a02aa03ac69b119223dc42b80e3111a312c040890f155e237460a80750e2a131c4aa870f13b2007417782f10d0e03f422a40e39072) (ReplayFast.packedGroup 6 0x40c012880d102e205433581690d22191c2904169892204565ad852081631dfc08780b10e0d040e08180190462009408a861f0c72240c07884930c5e0afc217891b04061dfc1ab8161821e336c38341158206157c1188025194e04540b082bf03e6080c5eb810f0efe2fcc19d87d1093222a20b0c14102c22fa402841618c5e0be443641158032157c07880ed01be1f44481849f0b220a9c2ee8141130e23fc43385b703e614e417c88d106ee0a2444c820704460c3c5a9836b11f62afc08a8328820700944068103102d050614d85910201040e31c855f0cd60a142c88601054e04043fe820105f2311c40080f701ce0c3c5c787950f6214e414486bd1819040630085e50c2a2ee43c08309198100f60768203057d00ee01e803b0ad903765768be0804b18b4012407d924e2fe2013c2d70c7a328a012c22d000e1b24081855f01b210d401380071116013c2868311004a03740a08051159e1c544aa870f13b20404178831b0d120554195807c8283040c06c800701ba21541168a190c7614d42d781fb1382105c2ab4103845a001c3648027000e247c4458311004a1ac402881c912f22b3a06cc027000e222c116890d0d920094082845b062216fc0df86cc804f0094003822d01ba215416b8305106e0694234830310e20a8c091841501b20ccc48687150c7e27640858221004e0bf40fc40d9804a116c116800701ba2154234830310e20a8c16b81a501b20ccc38a89d9171e247c31e8ae681bb18b402780dd045a001c4458103121a1b240038645123e18ec1888025054e069419987150e3225544ec86d118a2236c1b984830a220e441234103845a001c01282a701ba222c188845b020a158436440dd8c5a001c11686c9000e196406e86b10206014431e804f004a0a9c1168acf09661c5438c88db13b21bc41b984830d121a1c27a85f90506111c2c185ad0c4a246c2c08207047a079c35d41038c7a23143f987f1009e0094153822d0cd6048c20a890d020620dc2758b5f033606dc19982290e2a276434385f9143214d42c086cf0af1040e012845b054e069456780d9153a1c5438b8719020627644a084e90da21a2434381a30a0209bc3028419079a05ba06ec007054e247c358856e81870b045ee82190dd20e0a057c48504e9028632382cb0d2102660b4869119e90096316824d0c5a009203ec46d19e5009635882350cb2001c44580510fe22314479802501321c5438b89550e1e27644a08cf3003a0bbc178831b03921a1c0e880c30b92055410b86e70dd21be434b85670d3e099403e84d701ba05ba04cc6b1000e08d4445822d060624aa012c6b100a2001c11a888b11e623143f88659054e020c19687150e2e1c6c4aa870f13b228c4679801d05de0bc43438209097a030c2e48155004a03740b1816112961a84000873d0df60fdc13280af0bce08cc36b4025800e08d444586b100a21964153832d0e2a2764343870f05e205540a782ef0b9209744aa801d018633cc0418645102e0264116804f0c661aec38a89d90d0e17e434484f5097a03ec10482070e2e13a411888f3118a1fcc3f8826d004a0ac40a08291086e06e40cc809f0142252c5a5826f069e1062266c95514d109be26684d707e507de2d781f6846b18b411a824d845a001c36442358d361ac411a826f0e2a2764316805103920932137c62d045a196419682a3000e1aea11ac62d000e215435880510cb205d434d804f0a1a08b400382d9046a1aec137805d123507c610081f08e7307bc4b1403787b600da385c63f0fad173e31e88968ae718f438542e185c215ca2a5c46118110e3631e85ce806f00dc1c6431f861e152a041c31f01051cce18c8a0c880f11fc203435b85c60d6a393c63d133d1c9631e88f480cb0034032426185c209820bbc53502ed137e24b84de8e0f0b643b146e585c6337208ac4870229083e286820e8d7308c435c46dd89ca1dca36dc63d11c10f561bd8d00805b0f5401646cf8b5a0dd2364c305106d07de29a81f68d770c0c43846b185fa08b2355c63d123d1a6e0038a208cb318b400388a3045916fe0d280d902510936171824d009d148e438851385f20142168c84d0c8a220a116c0070459036e31f8a92800f001c168804f04a6001c02782d101b60b9420a843f1a5d036e00382d1009e036c129c68d0a462cfa06dc00705a216e402780db0c6e121458c40db809e001c16880db04a6196451a85bf0a261a666218b8e8b7f094c2df465984a60b9420a80f314e1094e0d08a3281b7001c168804f01b618dc24282e51739036e129812306f60b4400380db146a16fc2e38607840e170a2e3c5b905ca07ec10282be8b87163c1b58b528b7f0c4428940db946a036c1b5858f104a1c541688007065a0a4c2dc81fb1a8a34aa129c00705a216e402782e504a615fe31b84850cb5094e00382e505a216e402784150afe16fc1b580f30ffe07ec2c7831116a62094103871504a60a4c45945bf85ca03cc407457f800e0b94168804f0c72098440781fb0b1e036c1b58b531762311a168c63305a215fc48c42d1809e28543468cf5000d036e00382df0c720c2406d82d08aff18cc50a830305fa32542b7cbb700a115860d280d9153914ce38a89268a4f16f450845238b7a0b9450842c992aa27641648687040e17e42bf40cb85be032a0d0c49b09e501fe0d0807e8a43))) (q (q (ReplayFast.packedGroup 6 0x2c441b832d037a139c5668714816319ac34782a7062223cc46288b30e2a1c5c38d89550e1e276426689670d861a2434384f50bfa02c42f185e510e20be40288cf305de0eb417840b18cda186426283eb0a5102864458019062203c4317892309ca10cc1a1830310e201762ce81e70bc228244b5854480930b9c40680a105ce0174408804910320b943fd82db01620aac31a85ab047e14d44fa804501d207641ba840918a619c431340e983360aec0308a590ab217c433787a50c4d028617388130092206435682e70092206415c805d102202c416d82e50ff60aac15387ff062206b41998ba10e2e1c042ce81e70bc202845e0854481630b9c16d82e50ff61ffc188845308fe125405840a18e361b0c38c86f10b3a0a9c0f38199058e08f440385f9040e2daa02ec2e70092206417287fb05b61ffc28684910d1a139415c830305fa0c144fb87fd10021fe430f865500ba0d7c409404985b60b9c17287fb0092028429a82aa81431ffc18882a711660aac38a86490c6a16ac4aa806b8bf227c2024c2e70a4100a60128029009201ac48187f3111603c400c850d09260284491830509ca0bf441b8973085a014465782bf060621543bf88711236017614d859d1166066402e40a180920094035890301e2028433c885481430124012806b120603c4014888b0032124c18887f30c5e246c15f89fd0efe21c42068a09085e1c541ab855112aa276434385f915160b0c1ff891f040e0422035c049005201ac07980a100321264078816f0fee215c65783890299028600c80f10cd6126408980a103460e244298acb01e203a44fe842d107613143a641a386222a1c41e411399da044c681849901e20d8c3f78caf029b10b40d1814d0a4a289c1ad41a380da018c654411381e212643178b8f10a21fac3d68caf12ce10b4262866d0bca28a443640f3809201ac014823101e6022c0ae849901e205bc3fb888d0c8a248431a82cb17ca044c48e8cf9034604ec43941a3854e28240ccc5e103ce1c5c38c871b0e021bc43618545048a0dfc30c416f8532187c4fb415d915633a2079c2310092022c024806b01e219ac24c802901e60574050888906220afc4fe82a7040607cc437832d0ef2179438b8cab12e505760788ced0cd6126415387570c5e22cc48c87eb0e2a18d45f284cd19f2235c08a886d027707c415f411591661c544ec86870bfa1a2438d86c30e2e259c4aa85e50cda186425783c707fa0b140c18c3081e701240358499005203cc08a8645054e16445f689fd191504560148645054e313444340f381e20d2c18882bf054e164430082f90c5e216444385e5087a18544b98cab0f0501ae0128049005222041888019093e01ac42580f318ea23fc48085850c5e241418188671932143a035c881003201ac48282990c6a1914480406b8032019c48082cb1a31019e3228880809300a4012880d102e1ffc18880490ff6019c63a881500d6206418282fd0ff2200408a8811080e0c7a08ac68d04a6149c25c8813100e132c407406b80ce01243ff83110ff631d440a862f10262e740fd85b90c6e0afc66c880f040a181c403406780921fec3ff831108a6124423f84951022203c40384fb00ce206418287f9035a0bf40a1880080cf12444088495100e11fc4078a730ff203d4317806680931ffc188806b1032012440a8635054e04545ad865b04ea204c2c185b11022201c1fc83050ff206b40db411580d620643ff831108a6124423f8495102202c6407880709f6106c0d686ac80d71ffc188866b00d62044024881506de11fc4078a5f0f6a25240ae406b8922012408a88148093157c1554029804a00a403580b1120621540928493009102c60358029004a02c409d8499024a215c0818394827718e44828299009102c631c8ca7004a01ac01480b112ca12643c581251a0502c6425801904c23462035c029004a203440b87fb0c722c74403806b1032040c09d8811080e205465f880e80d718e43fd806b173a1482035c63908fe17bc317819b00cf2a1c4094029804a08c4058819900ce240c3f9892301e20c0c35d82bf05fa228c0358169123e02ac44d801909ca25cc2198a750efe00cc014872503260ca414785810af20e2c1ba40ab8926022a035c29b0032124c27289730efe246c2c5850e80cf0664118863900ce0a640454067804a02c40cc806b0c72329c1188905124203c44b289ed09321e2c17082bf0d22160c2d8891d054e0dd40f88067035221cc01486250bc205bc2c0406b8c72329c118855f0032123424f8299130e24142c180f10f160a9c15f891d050201ac048824f021e339c43980ab0bc20c245f64199804a02c44068817103211a408188110332205415381a308fe260462d8b9516b61fe42c18807102606b41fc81b786061ff42f08c7c8347040c4088c9f101d066e07b80e70f29066608188110b220a9c0cc89870346203c0cd8cbf102616dc40341a393021fe40d689f90d45066e3008639101e07143c082c71741066623f8495101e32fc40341038922145a058c103016205a631c86aa816305a4118808b02d2040c33580250332066c48180f1092602c415f419b994e1234050878b120106660b481031a26329c3358231093e261c2c18d1b01e20afc509862f12320a9c5f2806703e20dd4312886d005217941678581061205be2fc8bb882d3) (ReplayFast.packedGroup 6 0x1ed44a488b30546115209ac13504de09d617c886e84df191417c8858826b0a9c2f2813511b223bc46088890b4e0c4445987150e321c6c4aa86f10d861cec2678618826b179415383770c8a1644300899310f6185427a878118f21dd409a82d083bb032c0158029092218e416d898716b60be42c1810103ba081c167830904c30ddc16d8639054e05d419688d90e2a1c6402d89d9098e1a2432b84f518f1077616d82f90c7200a40ee805b0542050443041dd85b618e415382430de21c644d4833902820bec41a410190a620ec15181008197032c01584d9019600ac01481dd00a20c3c01288d111fa212c0d9832f0e2a1c644ec86d114be2e7c47d80d1041a08b616d828a83bb077401288d111fa212c02d81b308ea085c17c88670536282438c86d10de2315a114c2fb106107761848311004a234447e884b1102016c58a81b308ea0be407d886705362c4a065c02b0052032c028830f045a0772065c0cb045208b62dc8123004a23442e382e5040e10fc2bf89010b8623ea114c0cb03bb07740e28217804a083644081ff854e1914055890083bb0094425802505b605d421f890081970c2418880cb02df009444040cb824618e40b782df0196001c468890105f2163c4338c99020105be0b781c5804a212a0b7c17d034a05bc0f0802511a2016c58a8c47135203ec0688ac882fb009417d882c82df009415389a911a2253c5844093921e245c46e8691012633fa09cc3430c2501965a388e70f6606cc09c402d82de10ea015ca2d0052048c015806508fe00b410b837702fa215c1728c7482fb00a40918a2d00ca00ac016821706d2223418888dd123a05f4127891682fb23742d08029062211fc20487f7133620e415381a506661c540cc88730a2602664ec895502fa0072016c63708fe102448e82db045a261c25c899b0b0620e40d2809910ae1c24672887f01ee039c4908c790f3a180427a851f03da2aac10d8613061200b41b2868b07a61ed43d889490d860cc4163829310e602040ee82788133261c2c182db11ba2474118805b05020a9c0d282db0fee2b844d481e103ce1c6462386d10102034407b80e7024e1e8433440658056237448e8a2d0052243c032885705ca0264446815d020a071425d8916838b124463a84cb12410266015806510ae243c46e81c5122e026467f41c58056019442b890f11ba247401481230196166c490836b0c0228dc3ba87770f021ebc16381b9839204ee289887280cb00ac0148065111a237448781050622119446488f7123a0a9c048411b953604b2048c5a1065a015c38a871912aa1bc40f48c2680cb00ac48e8a2d00ca245c01481b311ba168402d890f012220e407a8301188e21cc0f0811585362b82048c4fb005206cc04883090e3d024627d802903660b6c31c85a100b6119458a81ff059e03ec0dc8207045204b2032c02b11ba00a44878465123a168416d8639145a016c15384c70e3226a413a8838805728b401481230c5e1fac08a847f081218dc09d885105ca180c62d84b918ea160c43f8919138631e410b811b0a3e184c13281c51556086c03282f906520244015413b945a045446b8029024604ec4438afd042e0da4106824f12210836014840908fe1fac4cd883304c226a209dc8d700b618dc204847f05b608b44c3899b0b0620cc0d289a9054e1c6457086d10de207841218c47040e034420e82d2822b24240148a2d022a214409d891109f6083457e8ada841b00a4516811510a204ec04c8cd082770b944848123092231d448c813b110e2bf434c413b85ca124463a891911ae163c3f586390bde071417c813b01ee039c33441c590da3254080411591ae00a402d890908ca045448881b309f6071456d888706122c5407d812d16261b4414d876110da25bc221411591ae00a402d890908ca09bc4198275110e2bf40828cf906020a9c43686ef041a045213ac4911336187c01482db130e160c0c682fb10c909be0d2826f110e2bf40828b0c84df124431c82db130e160c153846f135109961f48c9284c30ffc38a424f854e2a5456a897a849b13dc2648748848f146c21283848483213c426883d046b0c444c741dd83ba0a22119c8b510ee071445c422d88fe18e44d241b985b600a409181e103ce06e4623886f01ee039c2b9875084530e7c36942238c720b6c58a82d30612081c197894f0481085e23f86370c1d082623f840918f226541d984b502b5081627d8ada83e311d42328906838b0c44082854a837b009448041b98052069462382f901a20144201812e836f137447240bb86ae16ec52c80bb0bfd03be1b080ef086506a620f8376806700cc19d41a3804a240a0b7c6830ad10536189838e822718d42d58535178615dc14681098b961ef2079c2a7121602ac44140e989ca1a3455c861f19e1033631186650cce02c63e5842a81570c4429a85ab0c6a01ae459871512aa2764035868681431a342728527014209d200fc053003d028630f861b07c9012617b80cc8053009401480491206205c16c82e3140202ac4458019062203c43f987f1118a0a9c322891f0142246c29a81d911b6169c058892309ca25a42168433121a187c1a182fd060a22cc02888370e2a1c6438d895513b21cb436182f305860b1434386890c22081c21b8a968163191448f87f301e2076446d85a7054e0064188866b0d1e)) (q (ReplayFast.packedGroup 6 0xdac01640a98056068a049c02b1a29023e07b82be80e307d415f80f701ce1e3c57a821b0c3a09440ef807104ce023c194811f149501ae0d28065860220da024c1e7022900ae014802b00ca01ac02485b9012618dc079409391ba245c23a890f012602a4446404980ca01ac48b88dd005600a40918857009202d4028830f029a001c089414d861e237448b81b3065e1c643688b9f01a208b205ac857122e237409180b5111a001c1888113920a2f64084c369049d02d631b80b50b5603ce003825b120902d6003890508fe04ca024c02900ca01ac48b802b00920144596830f1831012648b890f09f60dd446e805b08ea06cc05a89210c6a16ac29a857d040e01244468311020a271a024c91700920c2420d40b5921e32fc46e406b80ca00ac012890500d616e405a82e518b502d6032802b00d60094482802906ea243c07980b5124103ce2dc84910c6a14d463a89ef178615dc1248108816b009448284910b720ee446e8465111a0c441b5810517020b12035c065004a241424887f7005600a442b806b111a0c4407984090c6e1914490853513ea02d44cd80511072040604c814c81e7223442b88dd06ea243c0c88113124101ae0328025120a124446e802b005218e4079805100d604041bb8535016a27d2080c409124a03342718c1309860f5a066c0cd015501ae46e806b121d03ce153830f17d20cb449087190e361bc4361813480d711942d3805b054e18e416d82fb098e20e438c89a880cb00ac03584d900c902a618880a8819716e41dc81fb188e109c07b80e706821562032c06b019600ac014812301e6019402881010446075c5ec4077861e2214427807710d5088e1208c1104450406080811903af30441bb41198c72102435989c318f2265408c84b5097e091a080c1f102010196091822900ca102431b8bd906ee16ac29a836f0c4e199433387cb085e0aec2ac4065845230440f8812300ca1104135827714be1ed43868af30bd101960f8806506220c54189883d10f621dc3e38883110a222402d81b303ad08a61148c11026718e420486b306ee04cc4e18c79132a031425a8667048f184c1f486270a720cea114cc11045107c60f8826111a908a611481b304c2091c137824c84c307c423088d2848f08a4123824d85f61532123c15f04c108a646a822903e20bec0d2826104dd03ce03580cb005600a4229847f06ea03cc02881010482044c111c30f04d6305456d871509f625544418a8b1215040608088450287213c42681b309f6050a080c639061e0dd411185ab0a6a15dc2fc8101061e091c4f18c14848f0c3c4d18c3a84470c3c10281b3182a2b6c38c84fb0da2242c4698b9f0b2e016c0688b0d188e03ec0f08222840b341448940f388fe0dd4079824708a6048c126844101e6093423f826b040a11fc079827785a2242a135c8d5120e22140c88912849b114c23f806506ea0c4418a8313107a21ec43b87c71106221402d81b303ae2224123c6350b5614d42bb828d0f7a25b42ac85cb0c4e077633387ca83af13ec1b58597049a091c0eb83ed07f617ea079c63908fe0dd413585ab0a6a15dc2fc80f3020208a417d8276820306944f440f388fe114c184810105f6114c079410182be077413c884d05f22c5443480fb020109e627d8c5913962b5a135c2fb04d611fc2298b6f04de08a413bc205105d09be19787150e2e1c6438e89670da21bc43b28bff04ee09bc427427793b21a1c34484d517ce297c336851d1216234c2e28609176509be46a805b05f229ec62b426b85f60c2423f845304c203ce40d8339053603ca130c30903ba0984422884d10a613ec1b586a915ad09865b7830901e60a6c58a82f905ea03ec437886900b604b427d836b19761b32079c0f301f62c520eec84f162a0be407d886b02030a6c079cb6f1626016c17a40b58812189c33280cd0a3e09aa024c5350b5618e402440ab881224941eb87de80d7032c248802b005201ac2dc83b9015601441a584910b720ee409185c703f60b941038043057e2e745ad8c5b01ee039c07a855d0c3a1564214833b060e09dc5208b1f00e202d429584f50e6621ec44485c3110502ae24885b90772048c2e381fb05ca0be410382bf173a2d6c62d80d101ea02ac4448c9716fe195c41a8311020a069454e40ab81560c445c787b50e1a0b0a055c60110f62164441881f054611940d2837d066901ae065802b005201ac0288101061e02ac41e80f310a618d42d5853500ea1c544598bdf0546206c180883a829b1c5456740f3861e2e3c5db87b50546252441d8bdf0602206a055c30f01e60a9c19687190e361bc43618135015621ea09ac2a70a6a16ac31a805b0b4e04d432740f3861e12441bb8be911120a9c459871512aa007457980fb01e62dfc4e1410180d6032c2488100826b090c0f082070941040631c8051061e00ac01482db130e2d6c2c1813510a604045c783010f6a206c4a48bde826b00ac16d8b5b130e160c02880cb00520c3c130406b819600ac01481dd026a18d42d5853505f2053441d883d05460c44035414d892218d42d582f913ea0a9c0a680ab10b1053615385350abe17940a6832d0e320bac32486f100b6169c2fc83a2829b0a9c188887b10fa1f1c02d85a705f6207c0d289a915c21c6438d81e30de21b0c121861907fa053209ac13510a620f430083110d0e) (q (ReplayFast.packedGroup 6 0x18dc1ea83f9159e194438c871d09ea1cb43b2897515a60da42628139070102d631b80af0162001c42540838052008c02b802101060bf40288cf90c6e02d423f840913021acc05c88d5104e15044ef88d90e2a030404c887a818311fc46b863708120b6c1048987097215c431386710c260d0c181805d10c102e602d847f13022dbc09182a706661c6436886f1017211d41278c5706d22f6205cc2a716de0ccc4888199179502d667c807100b6009415388ff0fba22c447e897b036611d41fc864b0e362b7420d83b7068e150c36184ff09f2056430240838046015c010802905fa014431b80af05b6020c058c2b912d1020e0128cf900e2220447f87dd1162020c153805b11661c5438c871b0332255438786f10d86007417782f103d2073433a898280e30094468402380ae0084014807105fa014401180b1109a2114232884f19f606cc31a80c08163001c4258103060a02aa054c6230cbe1984058406b920e20c44358885053634b2011c0a900d602e405481f10b4e008a035c1f100d6023a054c34506ea03340818305047e02a4268887a8153016c05a82a7034a27e432b80a8819b0dd41258be912010306426884f09f621141ba8cfb127e16ac29a85770eba27643bd40bf8bd22212038c057004200a417e807100a1024660c8bac80e301c404888450173234c15380b911aa12dc5d640b982060c1443d8d2d104d024604881f1028602440f88cf900470c1402d8b6f054e2b74199811b0e2a1c6438e89d90da21bc43b2820b025e315c121802304662f1c5c1810507fa1a94483882f02ce1472048c071060a040c04880aa816b20bc40f8191106902ae426881b107a2f7c082871512aa0072048ccf900b6040c0488465105e06941538add06062c92048ccf900b60a9c62280a9034a20bc4198823103e041404840a989ca124434683330e2a1c644ec86d10d1204bc27a80d10a5a14a452d83cf01721012038c071011d024e00388fc80d7001c425806b11f5023e00388d080e3001c42588ff11f633e402d84650996240431a807100ff0c144164071854e34b444082db031901ae47e81b3147901960328bd906ee14d44e04065881211fc31b8663138214d41bb813309ca02aa02bc469004100ae075886a8043024c01580211116015c21a8065148a240c667831100d61c544aa89d90d0e17e416182070a12042a035c06b00510196015802111162154522890300ae10d466780290622019438a806b982a2b3c48a883708f6266a032c02b0042222c18889d90d0e17e44aa80570052024c46d87f315160b0c1ff891f040e11ec5a481091229015e015802111160c44014890d00ae21c40df871500d60cba02bc029005b0c4457989550a6500860158923012600b431f802103f60b5c15f87390c62240c07b80e70f1d00b6049802b004200b41ba8cc9123e00944818029024607ec16b82bf01ea20dc0d288250e2a0cc414982a310e20be4038402d8042024c0158309005a009448181fb05ae023c191402d805629144818093005600841ba8cc9123e236c014890d08ca0c3c028830903f60b5c17d82bf106e034407b80e7034a1e3c52580fb025233343664021858200ac42a802d00a202a4010805710e2019420484350056248c18788db0052016c3f988f30fe223140d28acf0e2a1c5c38c871d0e1e27644b386d10d121a1c17882ef09ea054c0a8815504fe172403f845308ea22b428280fb0ea61d5409385670d7e058c1f882a50d4901fe0d28b0d025e00e4086816502c60a9435286c70cda0f242b34057815200842048435005600b4028830f11b600a442a805b058223cc3f8829b17c21c5438789d900fe20dc34482f105de12c40bf818104be015c22984751336245202bcb0d00ae06cc35a407f805a09b40af8306804300ac491802d00a2236c014885500b623cc3f888c5121a0dd4232802110e201940148465061e016c3f888c5034a2b3c58687150e3203fc38789d90da21bc434380d705de09fc2e48213039e193a010c30f05362f8438a87170e321c3c4ec8a3112ce1b4437886890d0e140c28085f9018603cc17882ef04be008403f86d902ae03fc060812a80432c3409780ff02ae0c9436f802300420334139402d8056215401680a9005602d417c8870816b00a401588db0126045431f80b5122a11d4160811300520694015892314121c743b287190da21c5c4b3871513b2102421a88db00b61fcc47988c5161a04bc07d80bf0d1213d40c188ad021a11ec365891509aa31b4066866c822b00ac17685230056236c014890d08ca0dd402d892311e61fc4462829b14121c5438b871913b228c44b386d10de21a2434385010bf2030c079811385f620da079c29b034a035c589812f01fe1a84066866d09b6059c39e85c904e103362f585db0e79030e0f181cd0476160c2a786b8805b00ac42a80a901260c4c18a83090056236c014805b058223cc09182f910e20a6c0168915036611d45b98b130e321c7436886f10eca2e7c06880bf018610d431f840900722f740da86b9098a107c58d40c391b6330c486402d8056024c17c887105f620dc016863f016b102405a81b70cca0f5a05ac47b0812184c0d480cc805b0a6c01588db0052243423283130612016c47987f1034a0cd438a87190e8e1dd436886f1005a157c31e85a7018500b646d891f0d72) (ReplayFast.packedGroup 6 0x8c01482fd06060c14028834b008e019460a80ab10d2220c38a80dd12162dfc2d8821500ea2c4433e82b914e9011e035884e8057000401c84950042008c01482fd0606261c23480510b62011c0158065122500e601180930052008417e805100ca001c47d40218002008c3488039156e012401485b7004a1c144af8495004223f411a88fa809300040118691007216dc02484950cba195415b8cd8809300944258961041900e600080390b7a008c3488a2d092a0b9432e403980461a440008029145a085424a803900a201242a483010376011c03f8913192e2dca024c30f0d222dbc2a4832f00fe06ea01cc2fb0d222dbc2a48ceb065e1c544ec80490375008e011800100721a3410a84e501d2126c01480710a2e0c1417e830300a20d2c023886f1232214c4448c97106a34b402e81391215011e5f48c2f176d00e60118001093600e41ab8047056e0af45c88378808f16dc24d8cd90bfe0ae41bc40398072011c028830f0052000420a849b06f601dc439830110722f7c38a89d90392248431a85b118fe261c42b888d054e1a2469684f5026101de000849b005201dc1728c7f17ca187c4cd807f17be038a03fc71513b20724684407780ee18bc221886c80ef00040148bdf0e2a25544ec81c90c5e214448c82a70b62261c443801d19e634b407d8207151a242201cc04700a20c3c000849b04da0c1c07a899b1616187c1a18c7f05460cb438a87170e0200e448e88570bc216740f38544808f0bec07282f90052069402380810c5e21b2023c02900020a8c19a871513b2011c17281a1155e2f94024815d111a015e0df890e809318bc57e8b8f1231011e00082a3066a1c6c36187170e021c5401c891d10ae17842ce81e7009218641638545008e0fac3008343074a248201cc9d912aa00a4000849b0c5e214401c8afd110e2e3c3448af3123213d42888908807318e416d814117ca2462011c0010936008c028803906061a34012886713c20a8c1a84039805200040118051061e00945168c4f110207fc42582e5155e2f9447d86991201008e17e817d145a000424d8029034a313c012888106220cbc38a89d911020c4410b8b8f1096240431a8c7e804318e40038880800300a401188db00fe245423a81b30042000421a88f3118a0bf44518303060a0144438883700ee015c4ef87150e3225544ec86d100722154047888b19e61a1c10385f90a12150448f403993be1c5438780910e321b444aa871d08ea06cc02d829b18de035c5238b1301a62da401c409182a20bc201ccb710071023e16b863f03f2034407b80e702521e3c07d8a5680ff008c0108305106e0bf402888a3000210d43f9802900fe2b3c38a80251206333c272847b04ca02a429c870b011d01fe011802100021fcc48d807f09ca102423d826508560d0c0118021060a20dc17e8051114600a4567871513b20c0c43880010fe62e3c02e891f10aa1c9c047c099111501fe011839680cb0c3c04840018052008c0108305106e0694181887100ca0144187807706ea2434197871513b2000403f885480030194028830f004600a40d2832f0e2a276434385f90e321bc436888db121a11941ba87f1118a016c14d80d701862c3458280ff00021bb45c7831b0b4e0862041c2a313f101fe0df888b1992042a03bc06500a2008c18788db1236166c01087f1118a00a4181830510e220dc15185e1034a0bcc198406585fa008202bc023034500ae483890b18e23052011c065004600841728071080e0084011806500e2015c014812306ea00ac2dc85c703f6081c021823705fa0c14028807700fe18d40b9407f817e33cc4aa8715159e153441840778c7217bc065402b8042008c032807100ae00a417e80510056234c46a8bad03661ed44a4830308ba2182015c07103e201dc015855f00fe023c4ee80831211023e0d982310dd6072a041c3f90366277456788e3116a1f8444186510e2a1c7405784f913b21d941b88687127a1c842fa407f920e22140df8715159e01f2015c303005501de1ba8303005616cc22c402b99a200ac2cd85e10546143c658891280e30b941298491014101960118057004201941298b3f03f6009447e83f5120219ec3de40658046015c010802900ca01dc03882fd00a2009447f87dd11be22c447e81b308ea0fe40418901011e220403f8369060a20b4057c59b07f211d456787150e3219444aa870f13b21cb427c8cf3003a0bbc343838101fa07442fe834c80ff01fc2d98637159e1c5432882c900ea13d407d8d26811f16cc172844508b215d41c640838b360fe43008b8f0f661ec43b286c3127e05c40e1861680ef008c17280290246023c2528c7501b223ec4808cbf11f9019601182e500ae00843468afb19ea023c00388fb11fe132c48040238046020c0108077004a212c23f80af08121f0402b80290246260403280b110360144080883c80ef008c31b8083004202d40148057024602bc032805101622f641bb85ab0a6a28ec03b8c150e2a1c6438d80750de21b0c09a887a816311fc16d811916b60dda032c0af081218dc03240af8c6e02c405740b5805200840118083016a015c038802511fa0a9c2d383f9049e06cc1db83690c02092c48040b58c6e1a340578137068a0b6c033c0671201020e04180290042015c01180b5004a212c23f89811036211442784750366))))) (q (q (q (ReplayFast.packedGroup 6 0x26c48987ef022a034407b810d01e21de441a8815034a046416b81ed043602cc0388d0c8167205446c80b308f2160c5528a9101f61e6c16689490d5e0c2412c4119800e247c08a80f1102a043441a80f70ef2214c08c8d0d0a72046c38c897d023e18a432181091241047e2c18a591661046e0d28bdf198a09d44504115800e247c08a881505b20afc08cc8431a190456003891f0136244c089892112d2242c23381190f36252408a8bd08233001c48f809b1226190c3158583123202d44218b31091e17fa08acbdf0221044e0038629123d026e003891f0136303a088c2fd1141026e003891f0a1a026c0888019102a06cc42980070daa247a088c007123e1434027890105ae0c1441a811101ee039c3bc82fd11422774485862b0c7e1ce448c4111800e247c05a8d0c801f0b640078336815b0c2c4a4870d0e220ad419782c305de05ec13d80ad047231a422b410d81ea06f2085c7910c85026e48980190135042623b846708f2244c485873111b1040e03685b504ad040629a8aac81ff01b424082dd0c7e045c6358a570c9a0522079c1e303ca250a075c41102221132074c2f105de05440a98b86815302a440a40bb817616ec2c48a1b03de0cf2072c62b10d9038e15186430f26186206cc6250a7e00aa069c3c100260024008833b067e10aa04cc3190131033633281dc80e70afc0a381490406070403940a9808e030c06684530f7218a431588191026139429a80a901ae034c45b40d78c761f5a069c1d9149a07cc0cd40cd819a204406180cb10320c1417e87f910022774187880f13be18ec23e83730e2a0c9c4ba40cd8196206402388af100e204418287f9035a011c17e8801061e177a065c629008d030e012880c81830c7417881810d1102fe27088ec800f190400340b9835a0cd205ac2d7150d02c6272842a815f04840a440ab840607cc19f40a185ae061a04dc4771029024e52681f304060cf203bc8bf121a01dc40b409183a60b3a047c1c1003102061f783fd07e501fe1858af280ef118448a4071891e00e2035c2a70b4a26f2033c4230aad019601288ff00bf18ac023404b82f2011a01bc2d9157d00a6003803711160c444c78028808f001c01b888b062200a402384150092000417e805100960f9c27286770cfe245411a8c15121a333c38a847d12aa1c3c4ec801d05de1a1c34480fb04ba17e427a805f0ba5012e00380371116012417e8051062200a402384150fe600040258915046a30544868ccf0e2a11f4216826512aa1c3c4ec82bd003a33cc177868901f6081c12e84f503be017e30e844a80970004023848f000e00dc445804905fa01441828837062200a420a87f317be1c544aa870f13b200746798af305de1a2407d8207121a333c12e84f512d2099422582bd1a7900de00080070092011c01b805f060a012c41b405f86ae13942478067126210342058c730efe156a01bc00700921b2401b804a80bb11844d6404b800e245402f8049009600a40d282c1008e1054000837b05fa0174028890d13f218fc04d405f800e011c000847d121a01240258029034a0176024800711460bf419886b700a100de0248007006e012e15186ba806f001c02486bb000e246c02482fd00a200a40d2805f06661c544ec8001000e0124023805d091e139428684150fe60c6c0e486870d12247c0b485f909ea0084313804b081a140c01b8c3d12ee1b8442f405d891e13943118367075d012e025890c806f17840d2832f0e361b0c2c185b50c3221540f3805d15c20f1401b405f8092001c4514049808e000402f8357000e248c0248915082a00a40358065182a1c5438b89d912ce297c4868ccf07b210bc26280f701ce19b43bf878f0baa3082032c029000e00043f9804700be01ac01c88551246012448a830f00a20be4438829b00ca2dca035c047000e00a40248915000211f448684fb15b6001c187805105f221c4089800700922454023800108fa243427d8453124600a40d984d512de28ac3af4049800e017c0008047091e1fcc01c804910aa05d448f8a4d03b2039c3bf4067891e189429b81b7126101261878051000e248c02f8001008e123c3f9802900920bec4388837034a00e442a829b066a019638b871b12ce1b0c2f2866d098a24c4312840d0efe293452c89af123d00e61ab85bb03f615642ff861d0c4200e202fc0071a29012e6678b3c80930c3c2894047800e068a01cc53912ed00ae1f4842b06a61e9a010c6250a7a0992003c001000e18dc2448c7f0041008e4128c5e8043000400384890c6e0084011802902460bf4028830f005600e460a871512aa2764023840917b20dcc344868709ea112c07d801d0dc5011e01c80230052048c010830500960bf4003866b0002071402f867d16ba0094033403980420bf4028830f004600a4091830500962dbc1818001000e122433589870a9216dc2d8867d00be184c1a180390796017420040399076020c429402b804600a40918021060a012c17e80510002001c24486370cd6213c01581d50cb619f415c8c5316bd00ae2d88204800f001c0008029005600841bd82fd060a0b94028803900ca23ec14b849518ea0c7a01cc029004600841828b6f05fa01441818039120e221443582a3160900e600080290056008401184f3092a024c01282fd11f60194028402b8056000401c84950042) (ReplayFast.packedGroup 6 0x75440488e30d52072a027c48b009d00ae0ea802a83ef143425141f58a1a12aa0f8c50d094d07b628684f083d3143428540198a5200620e0c1c10031079e283801883cb137400c41e388f600620efc4870031077624e801883b7138c00c41d9892600620ebc4e500310756247801883a717b40c241d18be204ba0e7c01300220024389402b8c46197c330802a839b041c0888040839711dc0d98bf0838f0c441054075863201d20e1c2d90345059e1ab849702cd06f615782ad013d06ee0838111111d06de2fc808c803300640038629122906d62dd8aa08357125c0ac408b802a189a03bc09301ce056200cc019008d013e08880ea8033245c5e58019109e190448b862b1222022c027881111fa06ac44e830f17c21c5438c870f13b225f434385f9036a1b740d488d507b201dc03541b5861e197c2f685370ba6097417741ab85fa245a0d4c5a9152100f616c803c834712045094019803215ac408802511fa245c0d181ab0dba0f6446a88af0b4606a20d5c811004a23f40fd89170a8e17b41ab800f115e16340d541a383f6204432080770346160c0d5c91703530c0c182886b185a20c20d1c6411022009447e81a300ee245c2ac8a591476155c1ae88d5095221ac2f687cd0b460a8c0c580f516de26ea0d1c9170c3a188431285370a72060436e818708620d5c25441a188fa0462015c6dd0055066630e81db059d050604b8109029210340a040e996ea03a205dc4970175064604b862681ff03fc0068c6a8307060c344418d822604a459a82ce815703c400b4003800602aa04cc003013100ce00180328177000c05d4039800600e2010c0030041061e001826482b3000c0ac4181800625da0bfc003195905f60018bf282f7000c1dd4177800629420b9c003077905c6001833e82d3000c1d840b7800602da0b3c0030e05027e001809e82030454022409d88fa111a039c00300ba1e541d883bb077a00640b3807280bb000c1d883bb077a048c065879d000e2d9c0588101000605a401287d10f321d943cd8949067e0d041d883bb077a05cc0b8885f0dba02740d98c1500ba2f7c188878716da1e2431f89c082e3000c4a4802507620eec1de817082e7000c01287d112920ec41dd83bd098a217c0b8cbbb0ece2f7c1ce41698c521e720b3c50d09261b7406941018c86000c2c1833b068218ac3ac85590b4a0352058c0030f2a0cec19f845308e2230c05887d0801f040400740d781ae003a081c103001d024e049800e80eb01d400740218042003a0b2c283001d009e013800e814b029400741639992003a0aec1f7001d05660ec800e82af05dc00741518a76003a0a6c9b7001d05263d4800e828f1b6c00741458b9e003a0a1c7db001d0506224800e82730f8c007413793a6003a09acb55001d04ce5e1800e82633184007412f97de003a095cc33001d04a661e800e824f157c59841218e6e003a08fca4d001d0136026800e82372a3c00741198e8a003a08ac21d001d044e113800e82230dcc007410d8a7a003a084c221001d041e31d800e816716bc007409b8b6a003a04bc63d001d02562d6800e811b160400740458af6003a021c579001d01062be800e807f15dc00740358abe182a00fc55f1259005629a800e801b157c1bb400b8abe1702001c047003e023404b80950c5a282c31487f70c561fac021803f00160c0c159801500061f0406a825104aa0ae417185830b7625a445b86428007023404b80950c5a282c31487f7002a1394006800300160bf4448809b06061f14494871512aa0c2c022804100d62a2c22987ef006a231c31d89c2806b114c0468097012a18b4505862b0fd603c400b8a770fc6118c3ea40158c521fdc046809706060acc04d800d0016000c17e889106160c143b380950c5a282c01f8041002a071c0d680350f8228e422988c301e2051201ac01f0c561fac021803f001a000c00581fb04a2095417185831186190a00fc79113b2255431587eb01360c443438689058a0b0c2fc801f171e003a00fc1830f321b143c889d90136011402187cf0fb200d45a48c9d0b5e16b43f185830f821f542808107086e10e400f80810709026e04b80950f92026c17680b30c7a003c1948b4d05b20b5c3e081ab0f9202cc31e800f0c721fcc2ca863f001a000c00588c70c8502ce04d82ed0f92025c04a804300820ca416a409b812e02540468b27008e0bf431487f680e700943e8406389162cba030c06303f9005e20484810859003e007811305fa2482007c0471142005c48981bd0c522484320862b1232018440a8109001e190c039848f166d01ce3f785a5166e00e4429406189ca124c078897301de10cc0c5877906ae1f2c39185c10bda0182007c79b12921e444aa800f111218a4490830b15e62b3c485883508f6260200bc00f111222843148921061623bc46087ed00e6277c31687151202255438782c5058603ec103862b05de0bc448c825d03a2053c0a98155145e210c181886f04c61bf43bc801706c203dc4a1854714ba0f0c3a74073906a18a4182892080e30a7c39d400f800e247c607800f004a240403880e700e602d4429840d000e247c04d891309ca0c0c216886f091e23645988a910f3625245f0811080e7001c687400f800e247c6868071102a043c06f82d90136244c05a800f0c3e06f42498cd500e501c60de8007123e)) (q (ReplayFast.packedGroup 6 0x1fe4c7877d0f2218b422f86290c56297c3da870d0586190c2d284fb0f661cbc21d8565015a1c3432982fd00fd02b642b8819120a2474047c2e301e22a1a03fc0ad00a1019e07380f702d1018e0a38b928087005402140618b76296202cc0970212052404380b30282064c2068287037a04dc652405386162562026c063022e023c297403f83ae1a02018c04714d60bf40858c9900622edc44c4031808e29b40238a6b009a234401f80311096011c2d1810b00ce219a018c065008e013446885a3002a042c0fd80b302ae2de401880b51102326418882fd065a226438a871900ea25f408386430dca22da026c82d00ca0054023810b012a01344258103101a29ac64c81a5066a0bf438a889913b20c3c34385f9010e04d44408d2d11f5013602385a50216219c14f8065012a00fc02685d50bca04bc095890503c20bf444c8053061e1c6402c806b0de2119c11e88fb040e046a026c0cb120a01343cd894900a7042c43382fd17c22262026c047019624142d2864300ca074402385a50216219c14f8095007e005417e8899061e01645dc846700a500fe0238a6b009a011c01f884b0b4a042c433829f00ca00543208305105a061464188fb11a2041c08880950265013603283b5077e032c48280010bda1a0418281ec807f00fc02380650216219c03085a311a2013453581fb057e040c4068015036a000417e8305113203e434980c9018a1c540c8811912aa220403f88fa809b011c032810b007e01842d188d10206203405982d7110232643148905060a20b405c871512aa0bf444c830b00fe0b0c16288fb040e03ec026406190ce01844688103101a32640ad406183f6003c2ea83f908e6038a01fc04700ca0054320810b08a600fc1b481c7022223440fa85a307f2071442581fb01660b8c007855916f217541a1806107020a4c5c641c78c820dd40f88103038a212a01fc0470c8201940e3884b007e07c408181f6807f01940e3884b03f6003c00a80b3020e00fc2e58132838f011c08581c58b4a219c14f84530c861e6c4a480b914da20b206ec30b01b9061649d8ae2820700540fd82e3036a040c39f81150fa1056e091820f181505661038369011904a60a9815502b1042e023830314d5021e04b808681d3119c47d40678fba22c4033808185fa2262033c2a7061e2f8438a871b00d61c3c4ec86c308c61a1c34485fd01820bc425880810a0a18643a985e7021501660328015054e16943ee88b100b2234403385d50bda21e4256832d05fa1c5438d88990e1e276436186190182020202cc065002a203415381dd065a1c5438c895513b21bc44be86430d0e1a242fc84f502ca23ec21b82c51102025c16c803d0252010c3e88207180e1cfa029c8fb0bf204d2014c4c103d1006620581e5126100461ab81d314ba0042009c107081200a2004c02101ad000600980090cc60064000802517d2226200cc1fb0389000600c865f0cc2020c097804700260784004866304020c14012882d0fba22c444c88d110ce0c3c2d4829b17c21c5438c870f0de2091402c8053000203a2056c001015903ce00080f282b300044a1414d800226120a3c0010d39042e0008566813b0004360409380022da2044c16302122b441ba408782120532042c5a3108900be14f86f280330024330865f0be2009443c4013808e006400985f10012198c18180251132212c14a800e8033004c31085f10ab60f4400483cf06aa155c2c18663060619cc182802511322344433882d061e0a6c5f08c830e2a1c644ec897d0d12190c27a84530031004e330865f01050026330865f0c421f2c042865f0cc21f2c3118009002613b421881f301ce05a2009c65f0cc21f2c0048011002601ca004c6610cbe188c017800909da10c2042c55b0be2020e0088013001201ca03bc1fb1439005e00a81fb0166155a000c017000218a447b406f8812056a024c09503aa01dc1ab811f02b20e841cd81fb040603c40374041812a00540c240298222027200bc04900030eac0428089010e0e9c1d48001002e00a401288df03c6260419081d7081210b40788809034a0c0c17e88630106225200bc047002e01043cc876517e206b418288288083010400b800100520eac1d483a70112021c04286430c5a18ac2c988df18620f644664041802e00041d583a9074e02240438085098a1454316876111be25f427684e10c8618ac0e785830b2630c429b81d31199005e020802900020eac1d483a70112021c04283df07b611ac23b88df101223c407880ff0642005c43e82fd035a131444a851913e634ea020c029008e0104229847308d611dc46688df10121024078842f06ae051a020c847008e01041ef83e10c861e444ec86848083164400040298082024c01488e2808300042c6809311c6117c020409391c6011c049862d11bd024e0eb80010b1a024c2298040812701042318467119a20240788a77028d010608583df07ba32ea000c05f0756021404483a70752021c6188041119a00042d1822b054e0a8c423815d10c501060238093008202540a34093808e041c04b88e310fa071c188862d0f6a237c38681cb15e62024078809280830104023802511be072c049c159028d010601288df008e03dc07380730082024c0a3c62b11d5010608683df028e010443e82070e660bf444a41cb87be0f74229849708fa) (q (ReplayFast.packedGroup 6 0x1db43cd8949125204a440f82d7103501a60038069106d04a61538007106e0c5c3b64059800e20dc02c80698c5201a202cc0590252206a02ec0f101ce03dc02e819a8253046c4108007106e307c3b6411b800e046c41b411d8812068202cc007106e0164315883280b3001c41b8025105a047441c806905fa0004151882100b2207c15a89510ed90476003811c82370bf45e24119804a2412088c87b00a6234a026c15d0099043613685f681930be4026409b8602013202ac0550539013e083804f022201b404d80c90d2a05da061c4530c5a11cc22f80c281c7189426f8166818718ac314891d121e23742278904817f25544ec8cf30d0e081c0db40a984020132050c203012a2a8201ac0cb1032005c023862b006a204a00bc04714c2011c00b80010d4d005e061805f1026028402387b71006005c2ea85ed0be617c40268083054612b42058019100e168c054801503221ffc188864301c62ee43c883ef07fa25544ec860503060b12054c0a1008e180430a89a10f09005e02f88130142011c3db880305fa0c0c1828801009a1fe418782a300d6005c3fd87b50f6207ec4a487110d86003c198819d05e20bbc300858d033e0554131825f0c2e2ee41e4814c8143011c53080470152030c17e8801061e2e3c3da894900be204c0008be90ff602843ff8929016b0c0c02640a188a602d401c80db021a066a01ac0bf014217e40618001006a00540ae80b3009a286c151872b0ffe052404b810902c60186204840d02020dd409b8060806b000405f80a10186011c32082a9006a17b434086ff098a13bc403822f0ff102fe02380c30ff6046c000811908a602a449b84730c8a102440387ff126218fc1eb80be8237298402340a1808e298402380c30142114c49b84730812201c49880bf0cfe1bfa050c6ad035a057c02380c306060bf40fd804d10020a8c4fc8087023e1ffc40385a3014104663fd804700d61b5418781ad10020bfc3fc410d819e22da00bc0470d0e180403580170ff5042e2d280468113022408481388207102407fc1e3013103961788b750251037e312861f0812103420580030aae156c3e5835706c205cc1ba800b0226037c37e40d988ea11cc40b40cf8c7e1cd2066c0cd11750136023804d0a61029e20481e3085900660ea8018809b013406c407781e210ca026c047009a2164072862910e60c2c38a89d90e1e18ac436802509fa0bc443384f5029e1eac067804d10b2011c072862b10da040c185871512aa0b1407d870f0c5a0bc4433814f00ee28bc41d80ff00d6047c05388608207013442c830b008e039438a8955151620ec38c897d0c5618b443688670b1a190c22980a700722182072c0470a62013442c80e51a762fda072c02510ce0394153883b009a21641858bf9159e1ff406281d90e45039602682b510b1037e2e8808c814f029c023846310d2102423c87fd08a61bd2053c04708e6075c06f407780ee003a04fc001011501360238531008e013400080e4809b0134430802510ce011c053840910d2118c06d883b013e1ff40238305103a03e60d286d481b71024206861f05ae05fc15f80f115ea0602053c02510ce01344308047014e025c2c9809f0ffa2a443c889d903920362053c02510ce029c04f87fc814f036c023804d10c211e42c986430f36252417e80a717f1036e023808b01c9029e5ef885a809b009443380db01be029c15b804c81d7075c0ea818701f210ca026c02510ce036c06f80a70ffa011c026845308ee119c0eb886908120ae4216404d804a219c023804d023e0392026c02510ce037c5fc80db009a20ec02385950ffa190c3cd894917be036617e885a814f219c026883b008e1ff4182881d034a03ac08182bf05fa03dc02e86d5008e114c23b846703ae00ac43484090c7e189c0cc80d9014e079c3d54103808e219c02687fd060a20740d280eb01ca03fe0f98c4881d720ec023840d01ce0afc4a98357085e114c36a404d808e03ac05a804c8193026c06440eb8ffa039c07b805d008e0af402680618a72018206fc0cb10e5036e0238531013f011c07882d9034621a415f82fd17f2216c4ee804d018a027a067c5ed044902de0f180088143190c3cd8949056a2b8c410409f807a08040f9875080d32fe441c404d8c5605e4181886c806f03c446981ab121100a60858117009a122c014800d028900a60858069006e037c0144069806e042c08b863f00d211440cb80cf05ba295c050817b03d101a608584110c7e0b7408b8a570c461b940be404d85ba042c31f811714ae027c0268ac701d605c2026c10b05ba036c0848069142604f4026800c813f042c16e80db021203fc0348037016e040c04f8b4e820700dc034810b0312033c0818ac7081e07a2081c03700d202dc16e810b01b6042407f809f801a3284032404d8c7e0132034c0370216045c16e814b00da01a406d821f0212043404f40cf806e042c31f811705ba077c06d821f0212033c297809f020604360cb800d169d033e03481c1029500de01b810a80530b7450981df022e10440678cb5031e00a2085c04704fa02d4078802511f503b631588d6814303b4050410380da07740a54101881a05c207cc40d06b205c2064c10d022a0732021c2070b0617e42b18107008503160ec81d712e502e6065883880ff0c4403f40ad802a02cc50d810102f5) (ReplayFast.packedGroup 6 0x7c05a80470b3e011450487190da225f4315864311ae0304037801b08c600d40e18908803f011402380b5124e1c644be801f03ae20ac321805f00de235c01a84630156242200fc0b5124e1c644be8715008a011c00f845300de11cc22f80351126211446981250812026443d401f803e011a010c2fd0095007e41586428037011c07880a10069004e234804a8013012c02380130012006c00f82fd00420c3c0634021808a02e40118034803f012c00980470c56006c0048047008a221c188807f1212008400f81ad05c601b41748a04803f221c023803508ee06cc00f40218112022c587401f8622011c197871513721c6200dc009008a011c00d805f110e01fc484847d009e026a00dc0470c560b5c0528309004e03ec02280b9006a002445e87e90366011c23b80b505460ccc54e87150e321c7438789d90da21d9417e8c37025a019444f801b127a0392004c045008e07540eb802b00be01dc00f8021001201f40c84009808a075401581d7001224240328887011a00d40d282fd00a6227a046c1d505c603c403680c5015d01de022805f0056075c0ea804705fa02d444f82a3061e2edc19680090e2a1c64484895513b225f4344864308ce10dc01a801d0172221a009c04b00ee00d4023804505fa02d40328043034a0a6c66287150e3227644be862b113e0c3c00981d503ae00ac2d289bb02ea119c004890880272f3427a830f008a011c23b8a5f0c86242407a801280ef011c022849701e202d403b82fd00ca010c0d68cc50e2a276431580c1113e0b64509830f19a501de02280f1092e075c53a807500ee02d415180eb008e0bf402180c717c21c54647808c818f18ac44f408d808e1c544ec862b00a2030418782d9022619240c685f907160232051c2d901450286068808b034a0282051c0f10346243c5d688a5014607ac01840c1818e221a05ec47d013502ee0f28a428137102408e8013037606540c581e880b3026c02c408989de0162032c30500b100160028064805300a4044403f800200fa034c5a300d1028623c8ab2810f01740a14081802a028203ec62301b501be23c806e80cf019c05e407783b201da03ac61f0de901ce07180ba805300a40b1843506e901960708160809b185c30a83f90bca2372022c025002d00c617d8058802f011c31489050102011c32080310552011c187890500fa011403582a717d20cb438a89550e1e27645e686870bf2030417782f104ba12c427a8065002a00040188017060a19ec02c85d302a601340b7801d086e0c32026c01508a6000402382d9007a025c0c8804d11f6118c175812f0256020c61f8002809b025c08b8b3b02a201ca022c30f008a1ed44a4832d054602d2022c84b00ca005c1878687039217e402680b3002a021c151816f065a1c544aa807519e6041c103804513f60dd203ec905008e190417680cf109609a418780e90f6a25245ef807c81d30c3c34381c90bf201340598015010e0a8c0b7832d0e2a255403a801d020e0412067c899061e1904018810b139e1c5438c89d912fa2f343438a910c8613d42fc826905d6114c0748601012a0592027c497009d031e320829b018e033c076889f0c8a0ad4185871500d625544ec8269058a075c08d8909016e102401580fe823710dc27e40cf8536033c44f80ed85fa031a067c645056a0c2c38a871912aa25f416288f90c5a03ec08588d711fe190c22f811d1211031e314891c817f06fc3c840b1881607640f2842c8123102c3308190807f00fc2f885ed0121029e30f8625017d01be037862911b901be0768123116e175c204847708a6075c03780a707d210ac000811b10f618fc06788bb0162079c063411b88ee175c09188b708a603b40eb806f023610240c38059000214e406b81a5062227aa08dc5d7024622dc229898081db048c45b85d7081211dc22980ed03b6251a07bc0e701ee1e1a074c47101d1041647d8105110103d62c3859510a102460eb81d901a5022e07a8058808704a41cc808b107a298c05a8043026a04cc012884b0236211404885990b1a01244284091804a212c09981350086298c05a808b107a049c08d88450546075c61686430ff61e6c07882d9129210b46a080eb065a187c18480908237168c61687fb01e2031416c811b14f9049e53180b5008604d40998025109607640ea87fb108a168c616408b808600944258a63016a04cc04581e303b221343fd82a31a59022e02180251096298c0eb80b5026a04cc04580f10ff60694151862b185a2c1442885a3109a0f64422408b83ae24a4315871910a225f453b834910890176204847d19a9010e09a8133004a212c4ee830f0c5221344ef885708121c5438c89550e1e27644be8bcd0d0e190c31584f505e221440a7800100861eac679883d0c7e0f5c39a808b0106017409384ed161d04d6012884b08a604d423b847308be1fec422884d01e2102466a8a7c826b18a442b8453004a212c0eb8135109a118c23388450ff603c453b805f10a104d6012884b08a618a442b81d7081202ac3fd8479108a24c453e41338aa60162094c00710a9046e06a82be821301fc42640bb86ae02ec070840d12b901860b180b30212005404b81491436018205cc497024901a61fc8473070d016605c8059000e20dc3b6879113b2072417e882080b30164034812902362082094c007106e)))) (q (q (ReplayFast.packedGroup 5 0x440f080b5003a20f4017887a803b0784000807f003a008c017884c804707840008015020e202c017808c803b005406b88d28023005404a80af017a01b400e807f0116039c008401d81ee01f200dc035005602840098021004602d400a801d107a21ec0d487930035007605080210002005403f86430f221e6c3cc879712aa276437b86c3003a006c06b884c80370fe400d829f068600f200ec0150fa621144698071020e10244e08893063200740498211186e03f402a81b100f603ca01ecba900ad00ae02780350026028401180b50002019417e81a7002a30b42d180d702220142014c66b0025008e2298937004610240dd805c804701bc06c8806804316940424013800e00ac0658923012e017c46e802910ae019c009803501e200f416c81a31a82243c03684630f3a008c035401391ba004c03781a9185a1e6c4a48be10041019e054806701e23502033c8571246206402c806f01f100a604b82d70051017e02080a1012a02e402f80a90202002403385cd021900260a48008807f00fc00440b98e860022030c061001101ce039800880bb017400440a981520022040ccd5001100a6014800880bf0204004403780be00da04fc09f0011010602080088167037c00440018002002200cc019001102b6056800880230044004403d807a0022057c1d1001102ae0598008801f003c0044015802a0022052c1210011025604a80088143047c004409b94ee002204cc5550011000e0018008807300e4004408f81de0022046c0d50011022e21e8008810f1084004407d810e002203cc5ed001101de0f7800880db07cc00440698be2002202dc5570011015e2ad800880a724cc004404f83f60022026c357001100ae01580cb111a002449188190092215c02588dd01e20c4402781d90162014c504871500d6118c4878409020e040c026842e80a70c4415388dd0192229415a806b0e2a118c081890e809f11cc035404d819a2292025c00901e206aa024c08f001100ae06580090096248c4468311009a215c01580490b4a01bc321879b12922822026c009111a0c4400a80b303f6003c2ac811f06ba01bc08680130b9a190c06b80570f21012e00489230152016408f801300de190c3cd894901922f7c452402b90ae223403f890f020e00ac46e85a903521e6c3cc87970dee1b14361804a805700ac004404b80120a7c00a88dd009a016c54a85f902b2090a015c0950e8604c2013c07902d9008e0878ade804300c4452401f857e0b64171888d10ae03742ca829b114a00c40618ae28037016c03483930351004e2d188dd0b4a215c2cc891d0b1a04640fd811e8013004c004804b0042) (ReplayFast.packedGroup 4 0x3c01a81a5002202d40658857054e27e409d4011801200d402380450b1a032c008864308a600e40374011801202d43c889d90371003e0048059008e0a8c01880650c522edc4524009808a001c023800f0026004404b8009000300040114011812e0072007c02b0026004401681d703b2006400d8375001e008407880b1085a00fc17e80430696282438a871912fa190c175805108c6029c441400f8022075c0ec808f018a0054055802f0082003c0528033013100be055801103b20efc05d817b015a045403b802e805b00ac00980010022006c0258049005a0aa4010829b007a0104340808915c6320c22f8036808301a403c8082807b102c270806500a62b8a00dc01b002500be3068287027d00b6084883c805702d4009402981e202a46a04011800e0042011c06900f2104a00ec40b013d00460088013012e000400a801d00d201e40488412803b0044004c00100c202cc00440118022200c462887700522324000801d03ae006405b88a700de22d42d18311017e190a00ec011118a21dc01488c90002005403f80d7116900460238013002200d400c806f016a0074011887a803b004c00880b5003600d400c806f003a008e2d18c2d00c9007601688d28033075c020801903aa02bc03c80d28037000400a80d68023004c015801b006a)) (q (ReplayFast.packedGroup 3 0x320c00c88448037003c0398042802b003c07880cb002a215c00cc04f19190056004800f000e032c49180130b2a00540618c84802b003c00480cb005206ba009c00701960194491800f0196019402c80f1002a006400988dc8033002400780cb00ca0164078804d12ba1034001801e802b00240078857009e007a009c8f90f3625243c889d901960054009888c802b003c06580a2802719140044011801e125c04d400f8012011c01a800f00220694300858d05462bc4577833508f2119c32487150e2e1c6c18983150eea27644a086c302d600ec2b48be30c2e18541b683c90bb21ca4031809d095e12c401340118012) (q (ReplayFast.packedGroup 2 0x16a002c009002a001c002864509a50016007801301e200340ec82d9157610340408004802b010c009c049001d0036023800f0012005405a80130b1a0a8c00c8c851906114c22f801b001a234c635864510f5006e007801501e20044040867f081a000c04340198012003c00d8015016a0a8c009858d01e2) (ReplayFast.packedGroup 1 0x4a005c023800f001200340ec800701e202c40098005018a075c0088075085a29d400580030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h58 h63 h89 h90 h94
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3944,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u90 Z908 90),Z2033,(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R Z269 u5 5),Z4041,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1148 7),Z2253,(R Z3205 u122 122)⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,(R u94 (R u90 Z1543 90) 94),(R u63 Z2394 63),Z3530⟩,⟨(R u7 Z720 7),Z1839,Z2646,Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3964,(R u1 Z40 1),(R u1 Z40 1)⟩,Z952,Z2148,(R u121 Z2939 121)⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,(R u32 Z1196 32),Z2269,Z3327⟩,⟨⟨Z545,Z4160,Z545,Z545⟩,(R u63 Z1572 63),Z2469,Z3620⟩,⟨(R u32 Z764 32),Z1868,Z2663,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3985,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z994 u28 28),(R Z2195 u59 59),Z3052⟩,⟨⟨(R u1 Z392 1),Z4093,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1341,(R u101 Z2317 101),Z3390⟩,⟨Z587,(R u101 (R u65 Z1704 65) 101),Z2541,Z3696⟩,⟨Z802,(R u101 (R Z1904 u69 69) 101),(R Z2698 u120 120),Z3900⟩⟩,⟨⟨⟨Z179,Z4005,Z179,Z179⟩,Z1028,Z2230,(R u121 Z3137 121)⟩,⟨⟨Z470,Z4115,Z470,Z470⟩,Z1430,Z2361,Z3452⟩,⟨Z653,Z1758,Z2600,Z3760⟩,⟨Z864,(R u37 (R u7 Z1974 7) 37),(R u56 Z2766 56),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,(R u121 Z2093 121),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z316 7),Z4045,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1169 71),Z2257,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,Z1553,Z2415,Z3577⟩,⟨(R u71 Z739 71),Z1846,Z2650,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,Z961,Z2161,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u7 Z340 7),Z4080,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1201 56),Z2274,Z3333⟩,⟨(R Z569 u28 28),(R (R Z1603 u96 96) u127 127),Z2482,Z3651⟩,⟨(R u32 Z772 32),(R u37 Z1879 37),Z2667,Z3880⟩⟩,⟨⟨⟨Z152,Z3989,Z152,Z152⟩,Z998,Z2218,Z3086⟩,⟨⟨(R u65 Z422 65),Z4099,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1366 u28 28) u59 59),Z2332,Z3427⟩,⟨Z596,Z1726,Z2570,Z3719⟩,⟨(R Z810 u96 96),(R u37 Z1908 37),(R u37 Z2716 37),Z3906⟩⟩,⟨⟨⟨Z184,Z4009,Z184,Z184⟩,(R Z1072 u69 69),Z2234,(R Z3155 u127 127)⟩,⟨⟨(R u90 Z478 90),Z4119,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1440,Z2369,Z3501⟩,⟨(R Z673 u30 30),Z1765,(R (R Z2615 u49 49) u59 59),Z3764⟩,⟨Z880,(R u101 (R u71 Z2000 71) 101),Z2771,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,(R u121 Z2106 121),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z321 71),Z4052,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,Z2261,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z523,Z4147,Z523,Z523⟩,(R u63 (R u32 Z1560 32) 63),Z2442,Z3596⟩,⟨(R u71 Z746 71),Z1853,(R u56 Z2654 56),Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3973,(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,(R Z2168 u122 122),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u71 Z365 71),Z4085,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1230 u96 96) u120 120),(R u37 Z2291 37),Z3341⟩,⟨Z573,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2486,Z3658⟩,⟨Z776,(R u101 Z1890 101),Z2681,Z3884⟩⟩,⟨⟨⟨Z156,Z3993,Z156,Z156⟩,Z1017,Z2222,Z3097⟩,⟨⟨Z440,Z4105,Z440,Z440⟩,(R Z1390 u89 89),Z2342,Z3434⟩,⟨Z602,Z1734,Z2583,Z3733⟩,⟨(R u1 Z823 1),(R u101 Z1936 101),(R u101 Z2742 101),Z3914⟩⟩,⟨⟨⟨Z189,Z4014,Z189,Z189⟩,(R Z1100 u30 30),Z2239,Z3187⟩,⟨⟨(R u90 Z482 90),Z4123,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2377,Z3510⟩,⟨(R u94 Z681 94),Z1791,Z2623,Z3782⟩,⟨(R u90 Z895 90),Z2024,Z2796,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3958,(R u1 Z36 1),(R u1 Z36 1)⟩,Z943,(R Z2139 u41 41),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4056,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 (R u32 Z1191 32) 56),Z2265,Z3321⟩,⟨⟨Z535,Z4153,Z535,Z535⟩,(R u63 Z1566 63),(R Z2459 u64 64),Z3616⟩,⟨Z754,Z1864,(R u56 Z2658 56),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z977,Z2188,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z369 71),Z4089,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 (R u90 Z1326 90) 94),(R u101 Z2310 101),Z3382⟩,⟨Z579,(R u37 (R u1 Z1672 1) 37),(R u121 Z2523 121),Z3665⟩,⟨Z791,(R u101 Z1896 101),Z2688,Z3896⟩⟩,⟨⟨⟨Z160,Z4000,Z160,Z160⟩,Z1021,Z2226,(R Z3101 u122 122)⟩,⟨⟨Z453,Z4109,Z453,Z453⟩,(R u90 Z1423 90),Z2348,Z3443⟩,⟨(R Z646 u69 69),Z1753,(R Z2591 u122 122),Z3756⟩,⟨(R u65 Z849 65),Z1958,(R u56 Z2757 56),Z3919⟩⟩,⟨⟨⟨Z261,Z4037,Z261,Z261⟩,Z1125,Z2243,Z3198⟩,⟨⟨Z488,Z4129,Z488,Z488⟩,(R u94 (R u90 Z1531 90) 94),(R u63 Z2385 63),Z3519⟩,⟨Z705,Z1817,Z2642,Z3789⟩,⟨(R u90 Z904 90),(R u56 Z2028 56),Z2806,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 Z910 90),Z2055,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z304 7),Z4042,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1161 71),Z2254,(R u63 Z3231 63)⟩,⟨⟨Z500,Z4137,Z500,Z500⟩,(R u94 (R u90 Z1544 90) 94),(R u63 Z2401 63),Z3531⟩,⟨(R u7 Z723 7),Z1842,Z2647,Z3827⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3966,(R u1 Z43 1),(R u1 Z43 1)⟩,Z954,Z2152,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z335 7),Z4062,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u56 (R u32 Z1197 32) 56),Z2270,Z3328⟩,⟨⟨Z546,Z4165,Z546,Z546⟩,Z1590,Z2473,Z3632⟩,⟨Z769,Z1869,(R u56 Z2664 56),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3986,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z995 u28 28),Z2198,(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4094,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2325,Z3395⟩,⟨Z593,Z1712,Z2560,Z3707⟩,⟨(R Z805 u96 96),Z1905,Z2700,Z3901⟩⟩,⟨⟨⟨Z181,Z4006,Z181,Z181⟩,Z1032,Z2231,(R u121 Z3138 121)⟩,⟨⟨(R u90 Z472 90),Z4116,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u90 Z1434 90),Z2366,Z3455⟩,⟨Z657,Z1760,Z2601,Z3761⟩,⟨Z865,(R u101 (R u71 Z1988 71) 101),(R u56 Z2767 56),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,(R u121 Z2096 121),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4047,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),Z2258,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z515,Z4142,Z515,Z515⟩,(R u32 Z1554 32),(R Z2432 u127 127),Z3578⟩,⟨(R u71 Z740 71),Z1847,Z2651,Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,Z964,(R Z2164 u122 122),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u7 Z341 7),Z4082,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 (R u32 Z1202 32) 56),Z2275,Z3335⟩,⟨(R Z570 u28 28),(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2483,Z3652⟩,⟨Z773,(R u37 Z1880 37),Z2675,Z3881⟩⟩,⟨⟨⟨Z153,Z3990,Z153,Z153⟩,Z999,Z2219,Z3088⟩,⟨⟨(R u65 Z428 65),Z4100,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1375,Z2333,Z3430⟩,⟨Z597,Z1727,Z2571,Z3721⟩,⟨Z811,(R u37 Z1909 37),(R u101 Z2729 101),Z3907⟩⟩,⟨⟨⟨Z185,Z4010,Z185,Z185⟩,(R Z1073 u69 69),Z2235,Z3158⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,(R Z1445 u96 96),Z2371,Z3503⟩,⟨(R Z675 u30 30),Z1773,(R (R Z2616 u49 49) u59 59),Z3775⟩,⟨Z891,Z2011,Z2773,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3954,(R u65 Z33 65),(R u65 Z33 65)⟩,Z928,(R u121 Z2109 121),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4053,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1182,Z2262,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,(R u63 (R u32 Z1562 32) 63),Z2444,Z3613⟩,⟨(R u71 Z748 71),Z1854,Z2655,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,Z973,(R Z2169 u122 122),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u71 Z366 71),Z4086,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2299 u41 41) u61 61),Z3351⟩,⟨Z574,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2487,Z3660⟩,⟨(R u32 Z777 32),(R u101 Z1891 101),Z2682,Z3885⟩⟩,⟨⟨⟨Z157,Z3994,Z157,Z157⟩,Z1018,Z2223,Z3098⟩,⟨⟨Z441,Z4106,Z441,Z441⟩,(R Z1391 u89 89),Z2344,Z3436⟩,⟨Z605,Z1749,Z2586,Z3752⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),Z2748,Z3915⟩⟩,⟨⟨⟨Z190,Z4015,Z190,Z190⟩,(R Z1102 u30 30),Z2240,(R u94 Z3188 94)⟩,⟨⟨(R u90 Z483 90),Z4126,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u94 Z1475 94),Z2379,Z3512⟩,⟨(R u94 Z688 94),Z1799,Z2630,Z3783⟩,⟨(R u90 Z899 90),(R u56 Z2025 56),Z2797,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3960,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,Z2144,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z331 71),Z4057,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u32 Z1193 32),Z2266,Z3322⟩,⟨⟨Z538,Z4155,Z538,Z538⟩,(R u63 Z1568 63),(R Z2460 u64 64),Z3617⟩,⟨Z758,Z1865,(R u56 Z2659 56),Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z991 u28 28),(R (R Z2191 u41 41) u59 59),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z370 71),Z4090,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1328 90),(R u101 Z2311 101),Z3384⟩,⟨Z581,(R u101 (R u65 Z1692 65) 101),(R u121 Z2525 121),Z3666⟩,⟨Z795,(R u101 Z1898 101),Z2689,Z3897⟩⟩,⟨⟨⟨Z161,Z4001,Z161,Z161⟩,Z1022,Z2227,(R Z3102 u122 122)⟩,⟨⟨Z455,Z4111,Z455,Z455⟩,(R u90 Z1424 90),Z2349,Z3445⟩,⟨(R Z647 u69 69),Z1754,(R Z2592 u122 122),Z3757⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1962 7) 37),Z2762,Z3920⟩⟩,⟨⟨⟨Z263,Z4038,Z263,Z263⟩,(R u7 Z1135 7),Z2250,(R u94 Z3199 94)⟩,⟨⟨Z493,Z4132,Z493,Z493⟩,(R u94 (R u90 Z1532 90) 94),(R u63 Z2388 63),Z3524⟩,⟨(R u7 Z707 7),Z1818,Z2643,Z3791⟩,⟨(R u90 Z905 90),Z2029,(R u56 Z2807 56),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,Z913,(R Z2060 u120 120),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u7 Z306 7),Z4043,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),Z2255,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z503,Z4138,Z503,Z503⟩,(R u94 (R u90 Z1545 90) 94),Z2404,Z3572⟩,⟨(R u71 Z733 71),Z1843,(R u56 Z2648 56),Z3828⟩⟩,⟨⟨⟨Z61,Z3967,Z61,Z61⟩,Z956,Z2154,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z338 7),Z4063,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u32 Z1199 32),Z2271,Z3330⟩,⟨Z555,(R (R Z1601 u96 96) u127 127),Z2477,Z3644⟩,⟨(R u32 Z770 32),Z1870,(R u56 Z2665 56),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3987,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z996 u28 28),Z2205,Z3084⟩,⟨⟨(R u65 Z415 65),Z4097,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2329,Z3397⟩,⟨Z594,Z1723,(R Z2564 u49 49),Z3708⟩,⟨(R Z807 u96 96),(R u37 Z1906 37),(R u37 Z2703 37),Z3902⟩⟩,⟨⟨⟨Z182,Z4007,Z182,Z182⟩,(R Z1046 u5 5),Z2232,(R u121 Z3149 121)⟩,⟨⟨Z473,Z4117,Z473,Z473⟩,(R u90 Z1435 90),Z2367,Z3456⟩,⟨Z659,Z1761,Z2604,Z3762⟩,⟨Z876,(R u101 (R u71 Z1997 71) 101),(R u56 Z2768 56),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u121 Z2100 121),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u71 Z319 71),Z4048,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),Z2259,Z3302⟩,⟨⟨Z519,Z4144,Z519,Z519⟩,(R u32 Z1556 32),Z2435,Z3579⟩,⟨(R u71 Z742 71),Z1848,(R u56 Z2652 56),Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3971,(R u65 Z68 65),(R u65 Z68 65)⟩,Z966,(R Z2166 u122 122),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u7 Z342 7),Z4083,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1209,Z2276,Z3337⟩,⟨(R Z571 u28 28),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2484,Z3654⟩,⟨(R u32 Z774 32),(R u37 (R Z1888 u5 5) 37),Z2676,Z3882⟩⟩,⟨⟨⟨Z154,Z3991,Z154,Z154⟩,Z1000,Z2220,Z3095⟩,⟨⟨(R u65 Z431 65),Z4103,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1388 u89 89),Z2336,Z3432⟩,⟨Z598,Z1728,Z2577,Z3722⟩,⟨(R u1 Z814 1),(R u37 Z1912 37),(R u101 Z2734 101),Z3908⟩⟩,⟨⟨⟨Z187,Z4011,Z187,Z187⟩,Z1076,Z2236,(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨(R u90 Z480 90),Z4121,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1447,Z2372,Z3505⟩,⟨(R Z676 u30 30),Z1787,(R (R Z2618 u49 49) u59 59),Z3776⟩,⟨(R u90 Z892 90),Z2022,Z2784,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,Z2117,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4054,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u32 Z1184 32),Z2263,Z3318⟩,⟨⟨Z526,Z4150,Z526,Z526⟩,(R u63 (R u32 Z1563 32) 63),(R Z2456 u64 64),Z3614⟩,⟨(R u71 Z749 71),Z1859,Z2656,Z3861⟩⟩,⟨⟨⟨Z88,Z3975,Z88,Z88⟩,Z974,Z2170,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z367 71),Z4087,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1234 u96 96) u120 120),(R u101 Z2304 101),Z3359⟩,⟨Z575,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u121 Z2516 121),Z3661⟩,⟨(R u32 Z778 32),(R u101 Z1892 101),Z2683,Z3886⟩⟩,⟨⟨⟨Z158,Z3996,Z158,Z158⟩,Z1019,Z2224,(R Z3099 u122 122)⟩,⟨⟨Z444,Z4107,Z444,Z444⟩,(R Z1393 u89 89),Z2345,Z3437⟩,⟨Z609,Z1750,(R Z2588 u122 122),Z3754⟩,⟨(R u65 Z843 65),(R u101 Z1938 101),Z2753,Z3916⟩⟩,⟨⟨⟨Z247,Z4034,Z247,Z247⟩,(R u94 Z1104 94),Z2241,(R u94 Z3193 94)⟩,⟨⟨(R u90 Z485 90),Z4127,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u94 Z1483 94),Z2382,Z3514⟩,⟨(R u94 Z690 94),Z1813,Z2632,Z3784⟩,⟨(R u90 Z901 90),Z2026,(R Z2802 u120 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3961,(R u1 Z38 1),(R u1 Z38 1)⟩,Z947,Z2145,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z332 71),Z4058,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1194,Z2267,Z3324⟩,⟨⟨Z540,Z4156,Z540,Z540⟩,(R u63 Z1569 63),(R Z2461 u64 64),Z3618⟩,⟨Z759,Z1866,(R u56 Z2660 56),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3982,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z992 u28 28),(R (R Z2193 u41 41) u59 59),(R u121 Z3040 121)⟩,⟨⟨Z386,Z4091,Z386,Z386⟩,(R u94 (R u90 Z1331 90) 94),(R u101 Z2313 101),Z3385⟩,⟨Z583,(R u101 (R u65 Z1698 65) 101),(R u121 Z2529 121),Z3670⟩,⟨Z797,(R u101 Z1899 101),Z2693,Z3898⟩⟩,⟨⟨⟨Z163,Z4003,Z163,Z163⟩,Z1023,Z2228,(R Z3104 u122 122)⟩,⟨⟨Z458,Z4112,Z458,Z458⟩,Z1428,Z2356,Z3446⟩,⟨(R Z649 u69 69),Z1755,(R Z2593 u122 122),Z3758⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1971 7) 37),(R u56 Z2764 56),Z3921⟩⟩,⟨⟨⟨Z264,Z4039,Z264,Z264⟩,(R u7 Z1139 7),Z2251,(R u94 Z3200 94)⟩,⟨⟨Z496,Z4133,Z496,Z496⟩,(R u94 (R u90 Z1533 90) 94),Z2389,Z3525⟩,⟨(R u7 Z710 7),Z1825,Z2644,Z3792⟩,⟨Z906,(R u56 Z2030 56),(R u63 (R u56 Z2808 56) 63),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,(R Z2061 u120 120),(R u63 Z2817 63)⟩,⟨⟨(R u7 Z315 7),Z4044,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1165 71),Z2256,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z509,Z4140,Z509,Z509⟩,(R (R u94 Z1550 94) u96 96),Z2409,Z3575⟩,⟨(R u71 Z736 71),Z1844,Z2649,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,Z958,Z2158,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u7 Z339 7),Z4079,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 (R u32 Z1200 32) 56),Z2272,Z3331⟩,⟨(R Z567 u28 28),(R (R Z1602 u96 96) u127 127),Z2481,Z3645⟩,⟨Z771,(R u37 Z1873 37),(R u56 Z2666 56),Z3877⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,Z997,Z2217,Z3085⟩,⟨⟨(R u65 Z418 65),Z4098,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2330,Z3424⟩,⟨Z595,Z1724,Z2568,Z3716⟩,⟨(R Z808 u96 96),(R u37 Z1907 37),(R u37 Z2710 37),Z3905⟩⟩,⟨⟨⟨Z183,Z4008,Z183,Z183⟩,Z1050,Z2233,(R u121 Z3150 121)⟩,⟨⟨(R u90 Z476 90),Z4118,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u90 Z1436 90),Z2368,Z3500⟩,⟨Z670,Z1763,Z2613,Z3763⟩,⟨Z877,(R u101 (R u71 Z1999 71) 101),(R u56 Z2769 56),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,(R u121 Z2102 121),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u71 Z320 71),Z4051,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),Z2260,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z522,Z4145,Z522,Z522⟩,(R u63 (R u32 Z1557 32) 63),Z2440,Z3589⟩,⟨(R u71 Z745 71),Z1849,(R u56 Z2653 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3972,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,(R Z2167 u122 122),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z360,Z4084,Z360,Z360⟩,Z1220,(R u37 Z2278 37),Z3339⟩,⟨(R Z572 u28 28),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2485,Z3656⟩,⟨(R u32 Z775 32),(R u101 Z1889 101),Z2677,Z3883⟩⟩,⟨⟨⟨Z155,Z3992,Z155,Z155⟩,Z1006,Z2221,Z3096⟩,⟨⟨(R Z436 u89 89),Z4104,(R Z436 u89 89),(R Z436 u89 89)⟩,(R Z1389 u89 89),Z2340,Z3433⟩,⟨Z599,Z1730,Z2579,Z3724⟩,⟨(R u1 Z817 1),(R u101 Z1932 101),(R u101 Z2740 101),Z3913⟩⟩,⟨⟨⟨Z188,Z4012,Z188,Z188⟩,(R Z1098 u30 30),Z2238,Z3186⟩,⟨⟨Z481,Z4122,Z481,Z481⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2374,Z3508⟩,⟨(R Z678 u30 30),Z1788,(R Z2619 u59 59),Z3778⟩,⟨Z894,(R u56 Z2023 56),Z2786,Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z3957,Z35,Z35⟩,Z940,Z2135,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4055,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u32 Z1187 32),Z2264,Z3319⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,Z1565,(R Z2458 u64 64),Z3615⟩,⟨(R u71 Z751 71),Z1860,Z2657,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3977,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z976,Z2177,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z368 71),Z4088,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u94 (R u90 Z1325 90) 94),(R u101 Z2307 101),Z3372⟩,⟨Z576,(R u37 (R u1 Z1666 1) 37),(R u121 Z2519 121),Z3663⟩,⟨Z788,(R u101 Z1895 101),Z2687,Z3895⟩⟩,⟨⟨⟨Z159,Z3997,Z159,Z159⟩,Z1020,Z2225,(R Z3100 u122 122)⟩,⟨⟨Z451,Z4108,Z451,Z451⟩,(R u90 Z1422 90),Z2347,Z3439⟩,⟨(R Z621 u5 5),Z1752,(R Z2589 u122 122),Z3755⟩,⟨(R u65 Z847 65),(R u101 Z1939 101),(R u56 Z2754 56),Z3918⟩⟩,⟨⟨⟨Z259,Z4036,Z259,Z259⟩,(R u94 Z1117 94),Z2242,(R u94 Z3194 94)⟩,⟨⟨(R u90 Z486 90),Z4128,(R u90 Z486 90),(R u90 Z486 90)⟩,(R Z1499 u89 89),Z2383,Z3515⟩,⟨(R u94 Z694 94),Z1814,Z2641,Z3787⟩,⟨Z903,(R u56 Z2027 56),(R Z2803 u120 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3963,(R u1 Z39 1),(R u1 Z39 1)⟩,Z948,Z2147,(R u121 Z2937 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4059,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1195 56),Z2268,Z3325⟩,⟨⟨Z541,Z4159,Z541,Z541⟩,(R u63 Z1571 63),Z2464,Z3619⟩,⟨(R u32 Z761 32),Z1867,Z2662,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3983,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z993,(R (R Z2194 u41 41) u59 59),(R u121 Z3041 121)⟩,⟨⟨(R u1 Z389 1),Z4092,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u101 Z2316 101),Z3386⟩,⟨Z586,(R u101 (R u65 Z1703 65) 101),(R u121 Z2532 121),Z3689⟩,⟨Z799,(R u101 Z1901 101),(R Z2696 u120 120),Z3899⟩⟩,⟨⟨⟨Z164,Z4004,Z164,Z164⟩,Z1025,Z2229,(R u121 Z3136 121)⟩,⟨⟨(R u90 Z469 90),Z4114,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1429,Z2358,Z3449⟩,⟨Z652,Z1756,Z2594,Z3759⟩,⟨(R Z859 u89 89),(R u37 (R u7 Z1973 7) 37),(R u56 Z2765 56),Z3922⟩⟩,⟨⟨⟨Z267,Z4040,Z267,Z267⟩,(R u7 Z1145 7),Z2252,(R u94 Z3204 94)⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,(R u94 Z1536 94),(R u63 Z2392 63),Z3528⟩,⟨(R u7 Z716 7),Z1831,Z2645,Z3823⟩,⟨(R u90 Z907 90),(R u56 Z2031 56),(R u56 Z2810 56),Z3943⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
