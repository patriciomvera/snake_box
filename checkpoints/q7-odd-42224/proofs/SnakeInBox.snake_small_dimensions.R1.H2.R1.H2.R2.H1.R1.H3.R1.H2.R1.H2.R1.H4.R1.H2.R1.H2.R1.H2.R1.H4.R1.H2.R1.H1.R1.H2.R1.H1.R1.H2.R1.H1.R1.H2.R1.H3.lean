import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (lf 123708011454609) (lf 1153027620231053472) (lf 123709890961569)) (node (node (lf 253969) (lf 15033491552) (lf 253969) (lf 253969)) (lf 96218878664867) (lf 14832738501) (lf 16040960235)) (node (node (lf 99516071190661) (lf 102266661453876) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 9003002018649834406084) (lf 811091)) (node (node (lf 981886983952621714) (lf 15033172035) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980123835) (lf 68725718556749) (lf 69827243663455))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (lf 15235080355) (lf 117111747322053) (lf 6913024035)) (node (node (lf 5436219409) (lf 105563317338136) (lf 5436219409) (lf 5436219409)) (lf 59926672416805) (lf 1712209) (lf 59930162339885)) (node (node (lf 87421443301523) (lf 105565330604086) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 9076798002144061571222) (lf 1859795)) (node (node (lf 14832345237) (lf 125357748158536) (lf 14832345237) (lf 14832345237)) (lf 16979959965) (lf 139103322218701) (lf 140203773386943))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (lf 11611185285) (lf 40136939708425) (lf 16443613413)) (node (node (lf 3025491222364862709779) (lf 102265050841116) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449600047) (lf 1728595) (lf 9298240007367613317292)) (node (node (lf 84122774184073) (lf 13087752250) (lf 84122774184073) (lf 84122774184073)) (lf 135802505322647) (lf 1008925627905540248) (lf 16577650871)) (node (node (lf 10671579287) (lf 16913129596) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 53332690001951) (lf 141303419248833))) (node (node (node (lf 13490069641) (lf 12483354682) (lf 13490069641) (lf 13490069641)) (lf 127005875364007) (lf 1794253) (lf 16175128777)) (node (node (lf 29139004465157) (lf 100067101294636) (lf 29139004465157) (lf 29139004465157)) (lf 132503030849709) (lf 51132995624981) (lf 9372022478413690945710)) (node (node (lf 32437673631771) (lf 13893107776) (lf 32437673631771) (lf 32437673631771)) (lf 434201) (lf 16846151899) (lf 17114816747)) (node (node (lf 53330676293657) (lf 125359358771296) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866527) (lf 9371954918371161129118) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 811075) (lf 123709622460577)) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 14832738445) (lf 16040943843)) (node (node (lf 117108525670533) (lf 109963242962996) (lf 117108525670533) (lf 117108525670533)) (lf 3691405347) (lf 9003002017000365523092) (lf 2023669)) (node (node (lf 51129237069845) (lf 15435874371) (lf 51129237069845) (lf 51129237069845)) (lf 12550774941) (lf 105180088500219139439820828) (lf 69827176546366))) (node (node (node (lf 11074084997) (lf 3227987) (lf 11074084997) (lf 11074084997)) (lf 1351717) (lf 8412670172896167502018) (lf 15504007331)) (node (node (lf 14026940553) (lf 13892780056) (lf 14026940553) (lf 14026940553)) (lf 486415151055323172) (lf 12396644407632502292496) (lf 139104396091627)) (node (node (lf 118208171548823) (lf 12214460470) (lf 118208171548823) (lf 118208171548823)) (lf 3557072917) (lf 123709622509781) (lf 16980549861)) (node (node (lf 4228128799) (lf 139651399532616) (lf 4228128799) (lf 4228128799)) (lf 1135009372759752860) (lf 121510330736797) (lf 9445881521099197104318))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 99517413499013) (lf 43985364615176) (lf 9003074083391570215076)) (node (node (lf 12013723795) (lf 109961632350236) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 6107619411) (lf 13503516619794991923246)) (node (node (lf 119307280507017) (lf 116560715481146) (lf 119307280507017) (lf 119307280507017)) (lf 1107989974220161174) (lf 6241869907) (lf 8389615723)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (lf 106115691405487) (lf 105785658228184424664121374) (lf 1157564758318907584))) (node (node (node (lf 24740957921293) (lf 1105987) (lf 24740957921293) (lf 24740957921293)) (lf 1368229) (lf 1794243) (lf 1974501)) (node (node (lf 83417800140907063963435012) (lf 13087637548) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460909) (lf 50583239802900) (lf 16175194289)) (node (node (lf 10404368998033204142098) (lf 125357211287616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279255615845777434) (lf 53332555817045) (lf 2072701)) (node (node (lf 123705863954589) (lf 139653010145376) (lf 123705863954589) (lf 123705863954589)) (lf 9371810785588751483038) (lf 53332622934096) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (lf 3422871587) (lf 1859779) (lf 9445746397716005126304)) (node (node (lf 1433759) (lf 16912539772) (lf 1433759) (lf 1433759)) (lf 1053944578930204834) (lf 663631) (lf 16846250155)) (node (node (lf 7822230220957683957892) (lf 117659824472116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282405043) (lf 51682885648406) (lf 2007219)) (node (node (lf 414347110381682700) (lf 16912449603) (lf 414347110381682700) (lf 414347110381682700)) (lf 12953493661) (lf 139103322218715) (lf 141304358985919))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 55528357404677) (lf 8412670172895966150788) (lf 59930162274341)) (node (node (lf 7674638256168252833928) (lf 125354526933016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218149) (lf 132505178579089) (lf 139104396091621)) (node (node (lf 118209782210711) (lf 123157516910646) (lf 118209782210711) (lf 118209782210711)) (lf 1098977826827436180) (lf 123709622509721) (lf 16443547829)) (node (node (lf 6375596059) (lf 15033172047) (lf 6375596059) (lf 6375596059)) (lf 35738356244511) (lf 9298167940976811278492) (lf 141304359002337))) (node (node (node (lf 40133852274697) (lf 10470088732) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 14027399365) (lf 60480052543526)) (node (node (lf 15944596496403) (lf 117658213859356) (lf 15944596496403) (lf 15944596496403)) (lf 16040452263) (lf 14430150867) (lf 140203907735783)) (node (node (lf 720660063086346376) (lf 126456320278586) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362526773) (lf 8255168603) (lf 8523833435)) (node (node (lf 35736342749213) (lf 138552693194836) (lf 35736342749213) (lf 35736342749213)) (lf 106115691372703) (lf 123710025195679) (lf 3252619))) (node (node (node (lf 95117487743109) (lf 1695751) (lf 95117487743109) (lf 95117487743109)) (lf 1450149) (lf 1679437) (lf 1925227)) (node (node (lf 99516071190675) (lf 117659287601196) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833297) (lf 121510599237843) (lf 132507057660081)) (node (node (lf 120407194837147) (lf 139650862661696) (lf 120407194837147) (lf 120407194837147)) (lf 549471593488007194) (lf 51133398294557) (lf 68727664902236)) (node (node (lf 88521223381137) (lf 139653278580836) (lf 88521223381137) (lf 88521223381137)) (lf 4362592289) (lf 123710025212121) (lf 3326229)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (lf 12013838499) (lf 55531042054213) (lf 6913040483)) (node (node (lf 1187857) (lf 94568200896536) (lf 1187857) (lf 1187857)) (lf 26941055131661) (lf 1712335) (lf 59930565189677)) (node (node (lf 47832447000599) (lf 16107601972) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 122609976631495) (lf 2023603)) (node (node (lf 10805813397) (lf 13893173320) (lf 10805813397) (lf 10805813397)) (lf 16980123805) (lf 139103053766813) (lf 140204578693311))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369281699) (lf 8486430125394151096454) (lf 59380406452260)) (node (node (lf 3422724115) (lf 139648178307096) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 132506252353681) (lf 139104127590605)) (node (node (lf 7896026205551422750854) (lf 138550679928886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642841239) (lf 119311307448473) (lf 17114783959)) (node (node (lf 10805829787) (lf 15435874383) (lf 10805829787) (lf 10805829787)) (lf 69823350956079) (lf 53332690034775) (lf 141304358772929))) (node (node (node (lf 10268778629) (lf 12080701492) (lf 10268778629) (lf 10268778629)) (lf 12282355879) (lf 876635) (lf 15503777959)) (node (node (lf 46732801122323) (lf 16107405340) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622125) (lf 14430134419) (lf 140203773452463)) (node (node (lf 972865490711134344) (lf 12885450816) (lf 972865490711134344) (lf 972865490711134344)) (lf 532535) (lf 14832853203) (lf 17114833147)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 95118293049477) (lf 14228185172) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 3984911095072614285324) (lf 8255299691)) (node (node (lf 117110136283283) (lf 16107536428) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607889) (lf 134705007239381) (lf 9445818464107209818288)) (node (node (lf 120409073901723) (lf 14227767363) (lf 120409073901723) (lf 120409073901723)) (lf 9224227823600260169882) (lf 53332555767837) (lf 17249050845)) (node (node (lf 123708011454621) (lf 16913399932) (lf 123708011454621) (lf 123708011454621)) (lf 17248559295) (lf 123710025179297) (lf 3244315))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7084274890716363292816) (lf 565315) (lf 141302345474257)) (node (node (lf 9961593105864873607174) (lf 15301640199) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 15906480325) (lf 15906726115)) (node (node (lf 117108257235077) (lf 105565196386356) (lf 117108257235077) (lf 117108257235077)) (lf 3557187619) (lf 8117540287063797563540) (lf 811059)) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (lf 12550840493) (lf 51132995575837) (lf 69827243663423))) (node (node (node (lf 2508919334607006007301) (lf 3211601) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12013887651) (lf 117111478853765) (lf 15772459235)) (node (node (lf 2951695242168969035784) (lf 10201096216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 59926672416781) (lf 53331750395977) (lf 68726792233005)) (node (node (lf 100615582834835) (lf 12214362166) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 9076770979996205891734) (lf 1859763)) (node (node (lf 14832345229) (lf 126457259802696) (lf 14832345229) (lf 14832345229)) (lf 864793395117523100) (lf 123709890863261) (lf 9445881521099734106334))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (lf 12148056197) (lf 43985364631620) (lf 15906676933)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 5839167571) (lf 1957999)) (node (node (lf 119307280507029) (lf 109963645616186) (lf 119307280507029) (lf 119307280507029)) (lf 135801968320663) (lf 1008925627771322520) (lf 1144050110474928310)) (node (node (lf 12819095707) (lf 17046683727) (lf 12819095707) (lf 12819095707)) (lf 96111964126363120197550110) (lf 69825498701855) (lf 1157564759124345056))) (node (node (node (lf 13490135177) (lf 12885426183) (lf 13490135177) (lf 13490135177)) (lf 8486322024707295297670) (lf 1925325) (lf 1974503)) (node (node (lf 46731190509573) (lf 102266124582956) (lf 46731190509573) (lf 46731190509573)) (lf 12953460911) (lf 46734814781461) (lf 16175194349)) (node (node (lf 32437539397651) (lf 116561118134336) (lf 32437539397651) (lf 32437539397651)) (lf 532505) (lf 14967070875) (lf 17114816731)) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (lf 140200551833775) (lf 9371950412022486253726) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (lf 2617548835) (lf 1614019) (lf 9445746397716005191888)) (node (node (lf 1695889) (lf 1966087) (lf 1695889) (lf 1695889)) (lf 837765199746654370) (lf 15906480269) (lf 16846282987)) (node (node (lf 117110136348821) (lf 12080242740) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 9003002018649834291348) (lf 2056437)) (node (node (lf 144131132739452940) (lf 15436636262) (lf 144131132739452940) (lf 144131132739452940)) (lf 16980074669) (lf 105181121531399715726917660) (lf 69827176415294))) (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (lf 55528357404707) (lf 7822338331541218279556) (lf 15772442787)) (node (node (lf 11879587985) (lf 116558433779736) (lf 11879587985) (lf 11879587985)) (lf 486415151055323148) (lf 123709085556937) (lf 132507057873069)) (node (node (lf 118209782161559) (lf 13893025846) (lf 118209782161559) (lf 118209782161559)) (lf 29140413874196) (lf 119311441764553) (lf 16980549845)) (node (node (lf 6375612447) (lf 14227767375) (lf 6375612447) (lf 6375612447)) (lf 1135012671294636188) (lf 139103053717661) (lf 9445881518900173848766))) (node (node (node (lf 1630343) (lf 10200743943) (lf 1630343) (lf 1630343)) (lf 8412526040113556504708) (lf 114912455614661) (lf 1892455)) (node (node (lf 14161207443) (lf 10469629980) (lf 14161207443) (lf 14161207443)) (lf 12819226795) (lf 5839151123) (lf 13503584176538449985582)) (node (node (lf 88520954912905) (lf 117660227125306) (lf 88520954912905) (lf 88520954912905)) (lf 1107986125593821334) (lf 8255152219) (lf 8389615707)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (lf 106115691405471) (lf 105785658223678075989245982) (lf 1157563658807279808))) (node (node (node (lf 24740957888517) (lf 1597575) (lf 24740957888517) (lf 24740957888517)) (lf 11879637129) (lf 1925315) (lf 1876169)) (node (node (lf 83418980732527781374738436) (lf 109962706092076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879686289) (lf 46734747664404) (lf 17248952557)) (node (node (lf 10404369013426501148690) (lf 126456722931776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 549473243359494186) (lf 68725987057755) (lf 68727664902236)) (node (node (lf 106113677910169) (lf 126459138850916) (lf 106113677910169) (lf 106113677910169)) (lf 9371806279240076607646) (lf 53332622934048) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (lf 6644129827) (lf 1613893) (lf 9445746397715736690848)) (node (node (lf 1695903) (lf 17046683655) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 647239) (lf 9224444023324234498218)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 47834259308566) (lf 2056439)) (node (node (lf 414348759850450956) (lf 16913031292) (lf 414348759850450956) (lf 414348759850450956)) (lf 16980123829) (lf 123709890977949) (lf 141304358756543))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 1630279) (lf 59380406698052)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 15906218125) (lf 132506252353737) (lf 139104396091597)) (node (node (lf 6715326495144419672198) (lf 125356540198966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 119311441666201) (lf 16443416757)) (node (node (lf 4228112407) (lf 15034081376) (lf 4228112407) (lf 4228112407)) (lf 69823350956091) (lf 9298154428528259072156) (lf 141304359002305))) (node (node (node (lf 9739988966106397196292) (lf 11543085063) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10846928735012479320070) (lf 14564270277) (lf 56631426072614)) (node (node (lf 46730922074131) (lf 123155772080156) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 14698586323) (lf 140203907735727)) (node (node (lf 7969714099905612644488) (lf 16107651130) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691421721) (lf 6376087579) (lf 8523833403)) (node (node (lf 53328528793629) (lf 139652204838996) (lf 53328528793629) (lf 53328528793629)) (lf 140200686117047) (lf 140202833862871) (lf 3260675))) (node (node (node (lf 95118293082253) (lf 1105999) (lf 95118293082253) (lf 95118293082253)) (lf 1351817) (lf 6241787981) (lf 7449976939)) (node (node (lf 117108257235091) (lf 123156845821996) (lf 117108257235091) (lf 117108257235091)) (lf 12953460881) (lf 121510330785989) (lf 17248952529)) (node (node (lf 102814874558611) (lf 13422362691) (lf 102814874558611) (lf 102814874558611)) (lf 12819325099) (lf 68725718605853) (lf 8389492828)) (node (node (lf 106113677893785) (lf 16108011622) (lf 106113677893785) (lf 106113677893785)) (lf 35738289045536) (lf 123710025212113) (lf 3211543)))) (node (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (lf 15235063971) (lf 55530236715013) (lf 7181475939)) (node (node (lf 3288473609) (lf 98966247473176) (lf 3288473609) (lf 3288473609)) (lf 59926672416811) (lf 1695943) (lf 68726792478765)) (node (node (lf 47832446984211) (lf 138550545711156) (lf 47832446984211) (lf 47832446984211)) (lf 12282388643) (lf 122609976533143) (lf 2056419)) (node (node (lf 14832378013) (lf 116561655005256) (lf 14832378013) (lf 14832378013)) (lf 12148121757) (lf 123709890928845) (lf 140204310388959))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 99517413499043) (lf 8486466157489704943750) (lf 15906676963)) (node (node (lf 5570207763) (lf 94568469331996) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 8265082710607389065360) (lf 139104127393965)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 100617327796375) (lf 123709622395033) (lf 17114783927)) (node (node (lf 10805829783) (lf 15436734566) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 69825498701915) (lf 141304224686305))) (node (node (node (lf 110511187370117) (lf 12214255623) (lf 110511187370117) (lf 110511187370117)) (lf 15503581351) (lf 12175328519692063703106) (lf 9076870067985174806694)) (node (node (lf 15944596496389) (lf 138548935098396) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605713) (lf 8043744303020015894674) (lf 9372026984762366017742)) (node (node (lf 972865490711117960) (lf 13087801408) (lf 972865490711117960) (lf 972865490711117960)) (lf 450585) (lf 16846135515) (lf 16980599019)) (node (node (lf 35736342732817) (lf 16107880534) (lf 35736342732817) (lf 35736342732817)) (lf 105015911309471) (lf 140202699612319) (lf 3211529))) (node (node (node (lf 774704907479523460) (lf 14362001415) (lf 774704907479523460) (lf 774704907479523460)) (lf 32438613270563) (lf 14027432133) (lf 7449960491)) (node (node (lf 86321931657349) (lf 138550008840236) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320592) (lf 121510599237781) (lf 1007715)) (node (node (lf 837756402579759250) (lf 14228676692) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953542837) (lf 68725987057741) (lf 16980484317)) (node (node (lf 106113677861009) (lf 17047617662) (lf 106113677861009) (lf 106113677861009)) (lf 141300197744817) (lf 123710025113761) (lf 3326235))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (lf 8264866511433774596240) (lf 581699) (lf 123709890896033)) (node (node (lf 1187975) (lf 15301927012) (lf 1187975) (lf 1187975)) (lf 102816082649251) (lf 13758931085) (lf 16846266603)) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 9003002018649834406036) (lf 679987)) (node (node (lf 18143888236565) (lf 15301640259) (lf 18143888236565) (lf 18143888236565)) (lf 12550840477) (lf 68725718556701) (lf 69826438225983))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (lf 15235113123) (lf 125908377247941) (lf 15369789603)) (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (lf 59926403915789) (lf 53331750363153) (lf 13429720636300764741676)) (node (node (lf 118207768879251) (lf 13087719478) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 9076798002144061472918) (lf 1728691)) (node (node (lf 8117288054694580748428) (lf 16107765832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1135012671697354908) (lf 139103322218653) (lf 9445881521099734106302))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 15369412773) (lf 40136872591368) (lf 15906676901)) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 6107603027) (lf 69826438324327)) (node (node (lf 88520954929289) (lf 12482895930) (lf 88520954929289) (lf 88520954929289)) (lf 855784546461073558) (lf 1794139) (lf 2056315)) (node (node (lf 14966579355) (lf 17047347326) (lf 14966579355) (lf 14966579355)) (lf 96114251527134608588390430) (lf 69825364451415) (lf 1157564759124345024))) (node (node (node (lf 7379382255801213173892) (lf 12886007872) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879637157) (lf 1794255) (lf 1892553)) (node (node (lf 46732801187861) (lf 105564659515436) (lf 46732801187861) (lf 46732801187861)) (lf 16174686383) (lf 51132995510293) (lf 132507192107217)) (node (node (lf 50031738724379) (lf 117660629778496) (lf 50031738724379) (lf 50031738724379)) (lf 1405158271735988248) (lf 9224371956933029675162) (lf 17114816699)) (node (node (lf 87046201075363972919787536) (lf 16107962464) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 140200551833759) (lf 1843297) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3227961) (lf 1204359) (lf 1204359)) (lf 2885984291) (lf 1630403) (lf 8302034753247350751392)) (node (node (lf 1302663) (lf 1966215) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 8707854109071898083468) (lf 16040943787)) (node (node (lf 117110136283269) (lf 13893009460) (lf 117110136283269) (lf 117110136283269)) (lf 3959840803) (lf 1761367) (lf 2007267)) (node (node (lf 414348759850500116) (lf 1966147) (lf 414348759850500116) (lf 414348759850500116)) (lf 16980074653) (lf 105181121517887267174711324) (lf 69826371108926))) (node (node (node (lf 10000375941) (lf 3195229) (lf 10000375941) (lf 10000375941)) (lf 55528894275619) (lf 8412634141899923931268) (lf 8634112179769926238370)) (node (node (lf 14027071633) (lf 117657945423896) (lf 14027071633) (lf 14027071633)) (lf 11879686315) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 100615985488019) (lf 116560447045686) (lf 100615985488019) (lf 100615985488019)) (lf 12148170917) (lf 119311441764505) (lf 16980549813)) (node (node (lf 2080595991) (lf 14228774996) (lf 2080595991) (lf 2080595991)) (lf 1564735) (lf 139103053652125) (lf 9408965512754617893054))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 14564270279) (lf 61029808365639)) (node (node (lf 7748434236364146507923) (lf 13892812828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 6107586579) (lf 140203907735787)) (node (node (lf 119307817394325) (lf 123157785346106) (lf 119307817394325) (lf 119307817394325)) (lf 1107989974220062870) (lf 6241869851) (lf 8389615675)) (node (node (lf 8191210140627843104918) (lf 126458065109076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117051) (lf 123710025195735) (lf 3195139))) (node (node (node (lf 42334217805837) (lf 13422362631) (lf 42334217805837) (lf 42334217805837)) (lf 1450151) (lf 1925339) (lf 1974473)) (node (node (lf 83418980840614172431630340) (lf 13892943916) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 16174686381) (lf 414377900465750036) (lf 16175177937)) (node (node (lf 87421711769747) (lf 16107700288) (lf 87421711769747) (lf 87421711769747)) (lf 549473243359494170) (lf 53332555816989) (lf 8389607532)) (node (node (lf 123705863954585) (lf 16107995236) (lf 123705863954585) (lf 123705863954585)) (lf 1581121) (lf 53332622835744) (lf 3195157)))) (node (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (lf 11208532131) (lf 46734412161093) (lf 9445746396616225063072)) (node (node (lf 1695919) (lf 17046757502) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 778319) (lf 1941613)) (node (node (lf 30238247673875) (lf 125356405981236) (lf 30238247673875) (lf 30238247673875)) (lf 12148170915) (lf 51682885550102) (lf 2023651)) (node (node (lf 10805813403) (lf 17046683715) (lf 10805813403) (lf 10805813403)) (lf 12953428125) (lf 139103053766869) (lf 140204578824415))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (lf 11611185315) (lf 56630687899719) (lf 59380406698020)) (node (node (lf 1543675923) (lf 16107372568) (lf 1543675923) (lf 1543675923)) (lf 8707655931444491223180) (lf 123709085524113) (lf 139104396091565)) (node (node (lf 7895918115861830975622) (lf 126456051843126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 279253416822489110) (lf 123709622493385) (lf 1135041811574325428)) (node (node (lf 6375596055) (lf 15301640271) (lf 6375596055) (lf 6375596055)) (lf 35738356211743) (lf 9298167940976408625308) (lf 141304358904033))) (node (node (node (lf 84122371432581) (lf 11543830572) (lf 84122371432581) (lf 84122371432581)) (lf 11745419427) (lf 14564335817) (lf 60480052314150)) (node (node (lf 29139004465171) (lf 125354795368476) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715651750) (lf 14295916691) (lf 140203773485287)) (node (node (lf 972865490711134356) (lf 138550948364346) (lf 972865490711134356) (lf 972865490711134356)) (lf 450613) (lf 4501428942933745877018) (lf 8255266875)) (node (node (lf 53330676293663) (lf 123159664394326) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117039) (lf 123710025162911) (lf 3285391))) (node (node (node (lf 112710479126669) (lf 1695879) (lf 112710479126669) (lf 112710479126669)) (lf 96768164659336) (lf 6241755205) (lf 7315742763)) (node (node (lf 99516339626131) (lf 125355869110316) (lf 99516339626131) (lf 99516339626131)) (lf 16174817457) (lf 121510330785941) (lf 17248952497)) (node (node (lf 102815008776339) (lf 13423370312) (lf 102815008776339) (lf 102815008776339)) (lf 12819325083) (lf 53332555767885) (lf 16980599021)) (node (node (lf 123705863938201) (lf 138553901154406) (lf 123705863938201) (lf 123705863938201)) (lf 12953575601) (lf 123710025212065) (lf 3277079)))) (node (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (lf 11476983971) (lf 55531042086981) (lf 6778806307)) (node (node (lf 5435957257) (lf 100065759117336) (lf 5435957257) (lf 5435957257)) (lf 59926403964965) (lf 1827023) (lf 68726792429645)) (node (node (lf 84022336846697872777953286) (lf 139650057355316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388627) (lf 9076798002144061571270) (lf 2056403)) (node (node (lf 10537312397) (lf 117661166649416) (lf 10537312397) (lf 10537312397)) (lf 16980025517) (lf 139103322218709) (lf 140204310388927))) (node (node (node (lf 73735) (lf 3244399) (lf 73735) (lf 73735)) (lf 125906229436579) (lf 1646665) (lf 130307497681093)) (node (node (lf 1812127763) (lf 98966515908636) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 8855378520966094717072) (lf 9298240007368016167084)) (node (node (lf 144128933447761928) (lf 105565599039546) (lf 144128933447761928) (lf 144128933447761928)) (lf 105015642742935) (lf 1008925627905638600) (lf 16577781975)) (node (node (lf 12819112095) (lf 1966159) (lf 12819112095) (lf 12819112095)) (lf 69823216705591) (lf 53332690034719) (lf 141304224686273))) (node (node (node (lf 10268844169) (lf 12214919222) (lf 10268844169) (lf 10268844169)) (lf 15503646887) (lf 1695949) (lf 16175128805)) (node (node (lf 29139004497941) (lf 139648446742556) (lf 29139004497941) (lf 29139004497941)) (lf 1369129474381430800) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 4362510361) (lf 14832853147) (lf 16980599003)) (node (node (lf 53328528777233) (lf 138552827412566) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866551) (lf 140202699579551) (lf 3227913))) (node (node (node (lf 918820095555379332) (lf 14362402902) (lf 918820095555379332) (lf 918820095555379332)) (lf 58827831877675) (lf 14832771277) (lf 7181459499)) (node (node (lf 99516339658901) (lf 139649520484396) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 119311307415701) (lf 1007699)) (node (node (lf 981871590655615122) (lf 14362001475) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953542829) (lf 53332555702301) (lf 9445872513900345131228)) (node (node (lf 123705863905425) (lf 139654889193596) (lf 123705863905425) (lf 123705863905425)) (lf 12953460897) (lf 123709890961617) (lf 3178785))))) (node (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (lf 8265006124671624773776) (lf 680003) (lf 141302345474209)) (node (node (lf 1302673) (lf 15435874311) (lf 1302673) (lf 1302673)) (lf 129204361715875) (lf 15906611405) (lf 15906726059)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 3959873587) (lf 9002984002601856041108) (lf 67076786634802)) (node (node (lf 51129505521691) (lf 15302418532) (lf 51129505521691) (lf 51129505521691)) (lf 16980074677) (lf 68725718491165) (lf 69827176546398))) (node (node (node (lf 10000343173) (lf 3195219) (lf 10000343173) (lf 10000343173)) (lf 8338730055520019054755) (lf 125908377182341) (lf 15772475619)) (node (node (lf 10805715081) (lf 109961363914776) (lf 10805715081) (lf 10805715081)) (lf 216197523944275980) (lf 12396576851988690042896) (lf 132507057873125)) (node (node (lf 100615985504407) (lf 109963377180726) (lf 100615985504407) (lf 100615985504407)) (lf 3557187621) (lf 9076798001593970114710) (lf 9224480056518695862450)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 1135012671697289372) (lf 139103053717709) (lf 9445881521099733975230))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 15369281669) (lf 43985364631560) (lf 15369543845)) (node (node (lf 10403111059) (lf 13087506460) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 5704933395) (lf 69826438291503)) (node (node (lf 119307817394327) (lf 13893058618) (lf 119307817394327) (lf 119307817394327)) (lf 1107989974220161190) (lf 6376104027) (lf 8523849851)) (node (node (lf 12819095703) (lf 117661971955796) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 69825364418591) (lf 1157564759124213952))) (node (node (node (lf 1155085) (lf 1597447) (lf 1155085) (lf 1155085)) (lf 11208532105) (lf 1925327) (lf 16175112393)) (node (node (lf 46732801122309) (lf 11543273516) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607919) (lf 50583239802948) (lf 16175194321)) (node (node (lf 50031738707987) (lf 123158187999296) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 1810525) (lf 16846250171)) (node (node (lf 88521357631641) (lf 138553498501216) (lf 88521357631641) (lf 88521357631641)) (lf 7084410014100092207262) (lf 53332555735073) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3244351) (lf 1335431) (lf 1335431)) (lf 2886000675) (lf 1728707) (lf 9445746397716005191840)) (node (node (lf 1433735) (lf 16912449543) (lf 1433735) (lf 1433735)) (lf 1053944579064430763) (lf 1695823) (lf 15772442795)) (node (node (lf 6641530511650192507012) (lf 116560312827956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 51682885648454) (lf 2007251)) (node (node (lf 414348759850500108) (lf 1966275) (lf 414348759850500108) (lf 414348759850500108)) (lf 12953493677) (lf 123709890978005) (lf 572024230268092478))) (node (node (node (lf 11074117765) (lf 3244381) (lf 11074117765) (lf 11074117765)) (lf 55528894341157) (lf 8412670170696942895236) (lf 1876069)) (node (node (lf 14027202705) (lf 123155503644696) (lf 14027202705) (lf 14027202705)) (lf 11611185293) (lf 123709085556881) (lf 139104127639725)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 12148056213) (lf 123709622509769) (lf 16443547861)) (node (node (lf 4228112411) (lf 14362992726) (lf 4228112411) (lf 4228112411)) (lf 35738356244527) (lf 9298167940976811344028) (lf 141304359002353))) (node (node (node (lf 40133852209157) (lf 10469212167) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137507) (lf 13490512009) (lf 60480052543558)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 102157552558725185994768402) (lf 132507192090799)) (node (node (lf 119307817394313) (lf 125356808634426) (lf 119307817394313) (lf 119307817394313)) (lf 9076653868811560468630) (lf 6376087635) (lf 8523833451)) (node (node (lf 1318945) (lf 16107864148) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 140202833862875) (lf 3227907))) (node (node (node (lf 86321394720901) (lf 13422878792) (lf 86321394720901) (lf 86321394720901)) (lf 1368201) (lf 1053962173398220994) (lf 131956832239816)) (node (node (lf 86321931657363) (lf 116559775957036) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 50583239688212) (lf 16175177905)) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (lf 549473243359428634) (lf 68725718605909) (lf 8389607516)) (node (node (lf 123708011454623) (lf 138553766936676) (lf 123708011454623) (lf 123708011454623)) (lf 4362592305) (lf 53332488618016) (lf 3227925)))) (node (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476967587) (lf 55530505183301) (lf 1859683)) (node (node (lf 927837191354318982) (lf 85772107743256) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055131685) (lf 909391) (lf 68726792478821)) (node (node (lf 47830433718291) (lf 126455917625396) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 122610110881943) (lf 2023635)) (node (node (lf 14832345243) (lf 17047249022) (lf 14832345243) (lf 14832345243)) (lf 16980123821) (lf 121510733455517) (lf 140204578824383))) (node (node (node (lf 13221798021) (lf 3342687) (lf 13221798021) (lf 13221798021)) (lf 12148056227) (lf 7896134315035445444742) (lf 55531914428452)) (node (node (lf 1812111379) (lf 138548666662936) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 132505178546321) (lf 132507057627309)) (node (node (lf 7896026205551489900678) (lf 16107618358) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642841255) (lf 123709622493337) (lf 17114783975)) (node (node (lf 6375858207) (lf 15302516836) (lf 6375858207) (lf 6375858207)) (lf 69823350956087) (lf 1826911) (lf 141304358904001))) (node (node (node (lf 9731907717) (lf 12080021511) (lf 9731907717) (lf 9731907717)) (lf 12282290339) (lf 7969930299079227113608) (lf 495452590436827174)) (node (node (lf 46731190509587) (lf 126454307012636) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 14698602707) (lf 140203773485231)) (node (node (lf 972861642219094152) (lf 139650460008506) (lf 972861642219094152) (lf 972861642219094152)) (lf 4362526745) (lf 14967087323) (lf 8255135803)) (node (node (lf 35736342732825) (lf 125358687682646) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117023) (lf 140202833862815) (lf 3326211))) (node (node (node (lf 112711552868493) (lf 14227767303) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 7315628109) (lf 7449960547)) (node (node (lf 117108525670547) (lf 126455380754476) (lf 117108525670547) (lf 117108525670547)) (lf 16174686353) (lf 121510599237829) (lf 16174948529)) (node (node (lf 120407194820755) (lf 1695939) (lf 120407194820755) (lf 120407194820755)) (lf 16845889723) (lf 68725987057749) (lf 17249050861)) (node (node (lf 123705863938193) (lf 139653412798566) (lf 123705863938193) (lf 123705863938193)) (lf 12953575585) (lf 123710025179345) (lf 3326231)))) (node (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (lf 12013854883) (lf 97926090784102505085681668) (lf 7181492323)) (node (node (lf 5436088337) (lf 102264782405656) (lf 5436088337) (lf 5436088337)) (lf 26941055082509) (lf 1958095) (lf 68726792429613)) (node (node (lf 84023517546408279781031942) (lf 102266795671606) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824099) (lf 8191327264458147414166) (lf 2056371)) (node (node (lf 121506572181645) (lf 123158724870216) (lf 121506572181645) (lf 121506572181645)) (lf 16980025501) (lf 123709890928797) (lf 140204310257855))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (lf 12148121765) (lf 44535120453701) (lf 125909316706469)) (node (node (lf 3422740499) (lf 100066027552796) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 8855446076609906966672) (lf 9298226494919463764140)) (node (node (lf 88520954929301) (lf 12482797626) (lf 88520954929301) (lf 88520954929301)) (lf 135802505322663) (lf 977398781112287384) (lf 16577781943)) (node (node (lf 14966595743) (lf 1966287) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 69825498701911) (lf 141304224555201))) (node (node (node (lf 110511187435657) (lf 12482723847) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298467) (lf 1679555) (lf 1892581)) (node (node (lf 46731190542357) (lf 98967589650476) (lf 46731190542357) (lf 46731190542357)) (lf 11879702701) (lf 51132995625029) (lf 9372026984762365821102)) (node (node (lf 17044376608787) (lf 12885549120) (lf 17044376608787) (lf 17044376608787)) (lf 532533) (lf 14967070931) (lf 16980598971)) (node (node (lf 53330676293661) (lf 139652339056726) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866543) (lf 8265145767599913156766) (lf 3293449))) (node (node (node (lf 918828892453707908) (lf 15033171975) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736874783114616866) (lf 15906513101) (lf 4501501009324950700074)) (node (node (lf 117108525703317) (lf 100067638165556) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 121510330671253) (lf 1007667)) (node (node (lf 981886983952629915) (lf 14362894422) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953542813) (lf 68725987057693) (lf 2089087)) (node (lf 123708011454617) (lf 17248559281) (lf 141302345474265) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d3e13b836a969b18643194b4b8e3a1c4c5a4c12b0a452c9e0638b26968f03945a2c579167d2d0e31b870109d52d0620c8a8c967f10642774b3d82560d22597c759123a2cbc4ef8759138a22544cb875d0e3e1c74389835506c20d7c49d88b912e204ac550834b069209741e8809703f601740ac85310a66178421c85269677057413b8370965f1d6459780e511ba0e6459cc35f12e12cde33489f0965f1d6459a8b2f13e12cd63ac8b338cd227ea597c4c3165e13aa598c14504e92cbe3ac8419165b2b8c4d44b2b84ae0d1a40dc8310fab116c3ea881a96530b2410e8292964f07040c0429983da0a62592c12b06952c8e3a38adc964318d437d876c963f1c9c1bc84d3038205f258bc595162d2c760fd82f3080120463f3883f10212c6e0df80ab012d2c662128500962f134c2844b15824e025a589c7c103fe1852588c4d30a012c3e1728096961b040c283451b805a00c40a9851b08ad2c2e17c82e7012d2c2605582c7012d2c1e38384df0c652c1630c8634960710ec332843696031d1c3b64aff838605ea57ec6730cee18ca57dc1c50ac6178257cc4c30a210276222809d08852bde38284ea95eb1d4c1b54af38dfe1e2a578c9cf0f762722577c1f303ea259a576c741069105ce0b98a7695d7205c22d4ae98e760d221f0c3df07c2025a573c66d13c9291e18d8a4695cb19b449b4ae38cda27ea570c0ff0b561cac26885048fb31f6440f4aa386020caa1e4c3c915452b7e3de895295bb16fc3c54adb87ba0d2256cc25907b20d1256bc7210a092b5656788c895a71d6c3ae846e95a312cc29d8614959f19b446c4acd87aa0f5c04b4acb84ae0d2a564c259012d2b1e0778ab2958b1a542b3877c95871cec1f283489583120c240877c957f1d643be4abd8e6e1e9a55dc359126d2ae63b28378956f1d1c55ac69f0ed92ace12b801695631d343b74aaf8dfa1dba556ca9b12b92aae4b58a7b12d12aa612b831b06952a9e12b8274954b0f4c39d87a495470f2c04b4aa184b22a5654a83cf153f1c641a64a9d84ae0c6c1a24a9b8cda25b254cc2c5152f06f404b4a95879e0d12549c66d11f12a461718096951f134c2824a8d898613aa545c0f914ed2a26174823f04e92a165428a8785d20bb44b64a8591ca0bd447c4a838a7203cc0ab4a818af213ba403c849100d29fe11f88f494fb19ec327497b92f6005a53dc6190c6d29e643c89ad012d29de26a80cc94eb25d44378a0492832504430801694e719b44e74a71914e19b445a4a6f921229b6336891894d714ec0ff815894d31efc30a4a678cda27b2532c1050a72055a531c72d0e662742530ca4f1341297e0e2817c94bb0ef43c54a5b8106116c3f18849102d2966502833094af0d1c1a581c702692956268852294a715e4528c1df0bd5293e33489a4949b0c5c18a8016949707040638132949316fc2f54a47863a005a522c4d10a41290e0e185649477134428e4a1181e613542824a098b0a1dba14cc1fd012d08ee14c89a714121b4443789990da61b0c11d892714760d6c1ac88a712ba0bd452183d71422025a521ca3908012906261858509d128fe17a81eb0801284617b805d134628fc12686510c32284251fc9a304ea08fc4758229048a268451ec61914391fae04187d90fd528ee11d8a1b124d28e60f581fb012d28de2bf85ea946b23ac1ca88c8946701cc0584a2f843a098a514c1ef0402025a511c41309d508ee14c89a714121b444d186c30e7608ec3d34a1d8d3e18d211dc23b1421281e12283308b3312e4308423b87a625741ee89430e9a21bc39d89750c32288c48486510eda1dbc12686950d3e23ac503899b047609261b188a684771ccc188810506960cc409182490476005a14cc2990e121cb4514429985321cec493859914370d5448445998726286a14cca090f4e28a414c86e30ef90a661c9895d14261b341d686d114220c444ba89990b32232450e899f072625741c38943073a23ac510899b0ace268c36186190532033c06f88a7145e0cc2518c21b0c5928be188886f12ea1944126834b0246281214cc1df032613a41f982990dfa1c141b54a2d83260634035816302c228ae00180830f9a21243f14a298f4e288c4844a27800628963e887ce94470d7c1aa895d07a6249a510c5950b4e11ba50fc3d307ba0e8a50ec5910b4211ba504c7a30e76249c5048a1b86b2257250cc08701120f9a50bc00308b61f3c4228818941328244d387a30e76249c1aa83931211285623685b294131e8c39d89270f520eb438b886f133225d450a895d07ae0f541e6809712860be4183874d06d60db43b6876f04ee057434a85670df228242b284b108dd28563d1873b14270d644934a118cd226823ebc0030fb21f5a505c74d0ed9282636686930e2a1e8a503c577133e1614464856709ba281c39d87b510de26644ba8a0b141a28242e985d70b9e025c25c861505e201cc39d899912ea02c437c86cd071211bc246802b085e191c29f82b502920a4c18d834894131ed43088a090f4d283e3b0876308dd28360fb81e9012d282e3da82e10da61e9437c8a098ec21d8c256846e940f21bc4cc83e307ca025c178876f0ace16142bb88c9133e1ed40fb84b90c221e8437c4a05846e090c00b4a038832139a235c46b002d16662cc85ad08dd28062b685b90bd527fe42e835910c90d5e1a883571135) (ReplayFast.packedGroup 6 0x2fc633488d897cb159c5ca835506fa2f925f7c5c70b8a296a5f6cab1071224f25f5c4e309cd2fa61aa88e097cf19a447c4be59562247a5f1c87d0b6e147a292c6d50f49147e28f87170a492f862b38ab1174e255a2d9c45d08ca16ca5efc11302a92f7655889529023204404147e7907e1f9a5edc94d12ae16fc4a54a33896e28ca5ecc6b70df12f5e1aa8361113910c6205843097ab060c2d94bd380c202c2514c5f5040228a456686d30f512f3e26184e689c71c0427186369763049429044bd897a2ec45e78bd18ace2e9a5e7c66d0ace2f3c4d44ac986920d1c0938ac8979f2ebc20c8b36979b048c0a84bc984b20d1a5e3c3c707512f160f981ff0b5d2f0e0198110976312f42b38ba713f52ace3618788941f15642ab851c8c0b0f441e78096897b2ec41b082950ed20c9425e873b0c0a2acc45288a1109a22a41e98bc30f4e1d9450785a307512f0e2fa85d708022a461798a9095672acc0ff83d3163a100417a82e30d1617cc2f88bc68d171cec3d487a7093e1c7c345834704ba1b72559c86512c20a544b68ab30bea07f45e14ab392b625844328ab30e76159c5db85fd0be22f0c17b8bbf0912283c3d387a30d9a11bc2c9807f005a00bc0a8833d04e92f0e39d8bbb0f521e9c369871f012e049c1a44ab38e76017402c8a4717760d241a3812315652eee1f183e5012d2ede0ad8159019e04ac5c9cb5d12c929ae25a86128c0b1ed43024a158256056225ecbb1177612f4302c7b912d912f65dd8bb106c213745e188b512da17cc2fe8605052a1da41928a6b052a1da4192896d178a12f4043805d172512f623e8499176e12f456682e300c6056c0d08a1494d717f43028a6b00ba2c740ad83cd03420ea2535c47d0c0a12645db84bd05c6018c53580470252025a5e1cbbb06c222d45dd8bb1052a25b40ff8bc305e60b8c5e3853b0be214c444689bf052a13743b48325159a025c50a85a30b26065c5e48bcd022607325e6c9a513b627cc5e5c4c3086a144a5e4c7a90daa2af64c7846e942b1ea41d48a150eca2af436e4bc78c2612742eb8097178b011c022815897871da419281ff08020f341d481a3177e26fc5db4bbb97620d8414a8769064a1ed45ca82f517761eac0ff8401079a0ea42d181a3177e2edc24f84670df22f0633486be977f017405847ab86aa22723d4c7ab0e261ea25dec66d0a7d2eee17a87b50ace1da419284990972181425685f3176e22944268a0f159a1ea43d386cd0e7211bc4568593112e2ee60728b5c976f10041e683d507ae0ea404b81a1176d2ed6336895c942b118c50a4bb1976219a45da4bb7808e01140a84bb59762159c3b484dd0b5e0d845da87b7176e0bd41aa889d07a6066c2004bb78f6e159c3b484dd0b5e07cc55887730d3e253c17a83cd08012ed64b48bb38d3e1dca5d8c96d0ed213742b385af15620dfc4a94baf8ede1bf42734bad8986144a5d5c69f13d916d601582748b5f16d423085ae975319a44f04ba78e8e1dba5d2c861012d2e8e4b48ba18cd225b25cfca8d09d625942608b9d8e821c9a5cdc68d05192e6626485b90a1d2e5e3a3878a902b211440a4b9586aa24825c9c15902b6030c09c4b918226144a3eec8450fb92e3e39b86290e4d2e36389870917171acc3be4b898a46149426b85e094b3029c013814b00c92936244807c805306e40de81bb171225c4014814b00b222544cb835f06b2247449d8a4d14b20d225c4c1eb00512e1e3a68b858afe1dba5c1c81f08b5296638b87090e32033452c4b818e2e14025bfc5ab0a092df62ca8564952f0d2c1a482cf152d28861a2834904ce1c241984029814e073c02688b9112a265c4e28029019e009c09e836106b60d8c089826f123a24ec4b88a4d15420d141e8809680532b8c44a80a711720194014826f144224741ad8363127625c418883f706621c241a34b7b8d3e2cda285c73306621c9428345038a061c3c2854b798e260d1a5bbc41909d52dce30f8621142d2dc62bb84e896df1bf42744b6b849a0d2a5a6c41916992d9e12b8a5695a710d432947e38fc6020a502c75915a6247450288b907262d9a569c759140a28861b088b8940b1d644e2875b132e1f444e98a2115a61d7c4ab88950e3a1c2c502891d16d627c42128b710a112dae3ac8997138a1f444e98b7312e20e5c47e875b1442281448e822f06aa24ec5b7841316d52dd630c864e96df1c74385850116de14225b9c75916d228163ac839312e21d643e889d30e16041438f8331140a0d6449d4b71819e040c079801706021d1438f871b0e260cac1aa82291276095c1a38227075a2d3a5b7c895132e040c07980170e3e1c4c0a18aca96db0eb42004b6b94f62d4a5b4c35f12392d9e1b18970830307140c04b65824a03325b1c2c3051d2d8612e83468fa31d643e88b2c96bf09a41a54b5d898613a25adc7bd13f52d6624286488fa31d643e88b3313e12cbe097834a940b1c7c3ac8895132e0e7c3af875d0e3a1c4c1978a0502460d240668b07838605fa3e8c419160e1d64597839f11ba265c4e28ad308e2265444989c30e3e1c2c3e88b5784520cc23e8cb430c6e038c06b87010c36187400184e70f9e15c43e88b559032116a5a9c9f716a3198c4fd4b07819e2cbc3ac8997138a2b4c23889951126270c3a28b4309d613bc3808705098a131c583839d11fa08c41158699142d)) (q (ReplayFast.packedGroup 6 0x13540908175019925fe3b9876d0ae6161c3a48b5492f71c2c38e850692ef056c0a8852d027125d638887250a11256e0098850920f102c28440258a66009200bc88d002d23a64408906918f224447448a5909a229243cc85d118d219e432886690932164424485190f225ea423c87d108d21164448844907f214441f4835910a20d2416c895105920ae42a882a905321bc41449258eba2c0a43ac49b15b111be43a846e902700ec409440d80961032435c049145d10ee24d843a886f126c21b4439893610e2413c875104d11be435846e802b0054237400b801611ba009c01308dd005e4c78016920f260c00b48e99326005a452c8a5002d231e492801690cf256c00b4849920e005a423c97f002d21164c58016907f231c00b4835930e005a416c997002d20ae4748016905325d400b482792ee005a409c867002d11a62348016881b103400b440f881e005a22fc45f002d102e20580168823104400b4805902620123fdc8130ff51fde40987f68fe3204c3f8445b906a116a041c83501051f7e41a87de800720fc00144cf908a133a406c8451019200642288008fdf21143f747e190921f8240ec84915d51f3642487cc8fdb212441647e990921fb23e9c8470fa5133e41484ce8fcb20ac26747e1904e133a22dc81d08b5020e3f480828fa71f84041451b8fca020a001c7d300050096012851a8b5f125c2d74b1788122dca543c1ff150d2c0e2698b7c95b3103458146cb86322b62129c04104a5047601f811c899f101c26746c9892e1b2a253c491094d172e24b86c88b9312542e5441f892a1722029c403083d00f601e805289531244254411f807e047a408c3dd10212c2624f8b0895f7127458d4ad18e562c5a215c40b0855019602280648977126425d44bf893212fa09ac047026904e602381388267011c0994137808e04da517c2c9145d1b7624f86dc84c7012413145e1893a178226dc40f09b510a62058428885b102c216442f881610ba36dc49f0db51b7e24f86de94631044518462d882218b22f1c49d0bc5177e24e85de8877103421d4437881a10da370c49f0dc110e6206843894b30b345cd4a4b808a2962523c49d15f528960238a4a80e701cc1d28a4715a228925cfc3d30f6e10025b7c6190ca12896512858501ca2cee5b7876e944b0d841aa88c1112e22fc55888cd0aee234c46c8aef0f8210041e88605176e12e42368a2495df0f4c3dc840095a30df40394ac78b0a2e9a54cc4c3023214423f3c7e701052a1e3e08ad0948f0e5403948118e761d943d643c390220f0a519c7150e1219223e6c7cd0005207e02b8274903316dc3d6480981562a62039ca8700e51f3e312822689c31d1c3b5407380e608361b088a080f304bc1a44073946624f403987d915de2f42039ca33127a2f44519893d0e9a0c045ca886512be25644ad8863074a1dbc3b685810d2a08342b7807301ce0364270870716e625ac39f825d068e291c120807880e71a54519893d0e9a0c045ca886512b60e94551822900f2291c404807300ba1f3c563827480f301e407d87ce901308a434a886512c22b2438a87090e262e7c20986310c9225a23e7c1a516760ad2106c74d0ede16043b6830112be256443183ad06da0dac2a6867508b6083440c80e701b2138442287070f9e084c001420d875a1d34180886512c2257c4ac829506d61db455182770d2a19d4114820d056a116c039881f1776204c4b888090f120aec13f4bd191862f162c28ab094672e545198389118616145fc896110ca0e2446185850632256c6028ac906920d1c05280a7024604fc12b8017048200e42098bae946725b45ca831910ca25844ad8389118616140728bf91466259c5e2834706922b2412b81230972005c0388bbe978b230c2c28c0494672fe418c8c05069204ac4b284c316e1289630a86110a62178a40bc2f105c2025a3fcc05f14651f662bb8ab08b67000c51287f88b5f116c3648817109220ea25ec27f08b61f6440443a5897a2f941d288e5150a16cc3b484dd0b5e2f445e24bc780ba2efc0ad8489005a01fa5e2c5b309ba1da41928bed178a2f1c2004bd18f8223e22d9c5b311f21edc5e888fc8b6716cc5f6c361113116ce2b385b309ba1da45e28401034223a442a88ed0ed213745e282f305c6025c093815100b209ac52383448b670f1c55888e2874b2f945f683a505d216ca5fec74102620d225f0c55b0aae1e9a2d9c5b30efe0df45f045b397fa1da426e85af0ace16cc1be8c070f721cec20085f514531a2c3d382590e3e0d1a2d9cbfd0ed213742d985af0ace1f04200837d0bea301c39d8a290f4e011c38f8348980f2ac44ab4c01801a011c0028045022205425fec3c707a62f825dbc3cf07a61f0425c8663177e1b8415986f8874b30041d24b938da61be21d2c56717ca2fb45fc8bb710ca256c3b484dd0b6616bc1b088a1074a0a640fe825915920d345238145048209d21d2c56717ca2fb45fc8bb710ca1da426e85b3064a2e4c564831907492fe639d8bf8976f301c5fe4b938ed213745f685af17ca017446180e50ace2edc2988b92980f2f942b38c0587ba2fe2601c12b0a3d2e964a38ba4980312f45424bff80c6056a5fec93d0ace2ac25fdc7210e3a1a4a5fccba712e12fb61ca856717d92fde558893c97cb12f45f28be8843f088410f872697eb01740a84bf391aa) (ReplayFast.packedGroup 6 0x218639586350c6e1a54209877d0e3a14222d9cc4d12aa0d7c672893c869b0bcc1718605012e049c1a6419182462a0a05ec12b0e8214b452a406786be24f41aa891f06c2227c4a3886100ce02f4095874115422a741a4831d1282016451c8cb6817b0d7c49e8aef129a0d5448f8067189a255405e81cf0bd616dc5ed87b30eb2313a05ec35f127a019c66780bc82d7033c19540bd86be24f4626895515be1002033c35f127a2bbc4a68355123e0d8444f894710c2217c49f83ad0c0a0f4c17981fb00ba255c65b894b17b62b742f58af30bd21bf43a881d3094214445df811300ce0544067832b032208b411980bd0b6605aa65bc12b02a2056406785330a5a250c59f8948989b0d7c49e8ccf12a60d7c49e8aef129a15fc3b787450e8e255c3db8355123e2e7c1e9873b039e1e9c2db8a3695df0d7c49e835506c2247c44f8ce912aa07fc6778ce715de255c3a3894710c2254c3e08401196e3132677c53b0a6e250c4a48ced883233ae2c28bae99d30d7c49e8361113e0d5448f8183064a18bc67587bf03fe251c4308ce715de100430283d119d133ae1b0889f0a6214ec29b894b128633644a44ce980ba056c0ac833d018604ac13a803302221cac2ce86150c1e12d425785e3085a2c42673c94710c20bcc1718605012e049c66e8a9d02aa01641358941018a0d12662c573198933961178ce3872e238a58ac73f162933863668aa499bf040c4a04cdd824e056266dc15b0376055a66cc0e51681335e65f876c99ab1e8c0e587a499a73184287417182e21592668c7490d361db2667c2f512a52abe2bb8aaf16e133360448064906710d428a441f9066107a665c0ff0a05332638b8506998f15ac662c74b0edd330e3b7876d08ee15ac5aa4cc18b8216e452d4c798b6e31e265fc6fb0c6532d665a8632997b0ee41ddc3bb14b532ee05a811c997304ac5a4851f0e4a1e4c1a44cb78ace1dba65ac6fb0ed532ce082850a9963104c3194caf890210c25c4c51f0a462e2439281cb17f92dae17e8b6a99571d3c6554cad89a21402655c75114b532a60268446994f1c043274ca58c4e1c9a651c5950a0932862118b0c993f10d43274c9d8d861e8a64dc1bf0bc5326618a8b66992f090c11b8940992b090c2354c7998f21e8a647c3310a160c5c18a8c8e99271c942824c91940a3112647c4270815323648f874d127105f61bc837f02f90b2616782d10f490a36164821d05192c3e17b8b0e991706ec0994c898a02321e2828c85806a10b2064c0c9027125ee4bd848116352c5630283470692098458a4c8386220d2a640c4c90996285a144c289044d2f6618d831d08150c26184830b0f9912c617884b117b131fe38687210a0d31f61c888c098f71b5c3d24c798d86193a63bc5bf0f0d309e2778c27082a296a3fdc6330e02139a0b4c36d017a0dac1b6867502d21fec5c14c758ade1dba639c39511a531c645e839511bd19de33b870698df0ef460a4c6d8aee1dba635c4c709d531a62db8b9693070c344c14c67861e3196263870698c7186c3194c618e02194a62fc6cd0ec21e8a41ccb550c3a289a352c3bd0f11116e352845b1071317626284e698b7222c4c68a5a98b323641cd88f8903727b44f087b513e1162640d858895d30f4c5744c5787220e3c45d4c55835a0db2248c491092a17a2629c31710f13146203840309cd288e0678a22910726d44c2888314b5313e39d87a6989b0eb4302878b0b6e1662333c6250c9110ae333842a98971cc44f74c49938200540058013118d311e2db878a92b726b44ad458b8eba1d6c454800b0b15311639486b10ef930266208c0898873014359896c8d771ad435d8abc98831ac435c8abd937e2af2604c9ed136e1acc00a800b18112ede12686508b1722a43ad875d176d06ae0d584e9186a162a07ac0f5020e229261fc393073e230a61ec5bd0bd530ee61c89fb0f7627a261cc7b10f5e279261bc40f08221c9a61ac4e908ea13aa2c5c7d51062162a619c7bf0f7a27922aac4c502ca15c40d585549863101c20184ea985f2d6c4b887af12d92d6e3d98b5a835713142a384e8835306a40d5878a985b101c2048706984b1d4c2e18c2498571a543be4c2987661e2a613c4c50ad213a2612c3c10f15308e0ae85b70ac9256e005895a980b25846024b7d80162df2610c3b90776146a60fc75307662b72603c90d180d307634086dc9837030c09a4c1992560054005801310f1305e2bc84e88197032c3934c158ea62b72609cadd125d0b1e16386dc982312942518c0a981f18643294c0d88322d0a5cdc00b1735302e2dd85c314b50456263811501812f460058bd09813004c41a4c07802a004c0058848980b0054009800b10cd2fe638d87a297db19ec04188410b952f9618a88c697a3004c00a882a976f005400988a497370054009894096fb0054009883e92b700544ad4b738b6e17aa515c2791455028e03484a501452d960e080c702712c6e385871d0a092c0e36a86270d252b5e3868ad695d70c64141823504ae089c38a834b068e049c1ec809700ba0bac13a4ad981e6048c09081510d96017404b473d8a3e148439e843895731cbc3118726945f0c641ee8ab8932f017c25b80b0932703cc5b2430386060c14513498f890e120c284498b80ae02c24c3c5bb0b7e2e0c3ea87e50fae260e30e870686431cbc32441218642))) (q (q (ReplayFast.packedGroup 6 0x26fc4d9876907da123c232808b08ce1174334866d136e266408389c517822adc476823f093a0e6c4668ced135a041408680f900ca01f44138275043a0ad224ec46508ce1174198839b0e66233467689ac820f0c4424789bf012a119c24c849d093e1ed439d88110df221c413882ed04da1c6c385828f06960cc411380c3020e0e9a6b5cbcd104d251e4b08d6b128d35d60f187ea9ae714242828647006e114c2164947937e271433489b7128e35c61ac892a9adf15dc5cdc419175d251e2328467093a117424f8b9b1022251c5c3876d119a1a7c1cd88ec9ad717944b0876907da123c4df8499093e1dfc3e386f9178319a41768bc1136d258624789bf0932127c4b0866905ea26dc37c87b70f821ef44e289b313821194233845d156e2e9c476857f072a23325e0cab711d926ee2968a3a8d5f106431c448f937e123c23286af1a5e1a545e0892b13760d544864bc18d2a1bac5e04b9b88ca119c24e845d093e1d343a38b9b102227125e0c76d0e8a1d1c43889c493770e0c505894689370414647448f91da1a544df846708ba123c4b08669136e1afc33189bb072635ca247c9bf091e126c4d7c669136d126e476869508ce117431786bf093624341178b051ad5126e39683ed049a126c24e86630cda09a44dd89991aea24ac188825706622f044138c711a2a26ba5e0c10106c622a2247c8ed137e123c233845d1781123e4df8663137611942338c091ade123a671c7590f5e338a247cd710cc626ec34a87770eea35b44868d7512560c4443889c5091e19b44cc48718e76338a247c61910e2123c04a80930efe0fa41a383450e82044c4d78435194e144c60786c5160a18cc26484cb0416339a6bac35912c135c633189bb0c321a541c98d71121935ce6b6890c9ae308bc31a4d6f8d2a35b41c3890c9adb08bc5824107820e209a6b5c663137535a66878d29012d359e1d289629acb1cfc12f83469ac71d9c3b286de9ac308a431a4c13982624c26afc4c109d1357638f8ce49ab709146ab4d598d4e1b3437c4861883221826abcab7126535563db86cd0f51314e18a8c529aa71e2c16087869083020c4204d51848621e26a7c69f0ee110ae3248481085535363548c18976313645d84d4b8d3a15ec3b94d499a1e0d1c11382cb07d1351e3b087a49a5f1adc3558c489a272814640c72b0b2a1df2616c22f11f9261e6168986835730c40d54ad9801a2b62613c00f19012bae0078aea822b034c08a42898c560a22360c577174d1af635e84630d81261e24a898689db13b461341ab892a06aa673c4031a25304624a8c10998312546604bef892a2fba2aac7570aa9302e24a8c0a99331ccc6734c8180223262203c4071901323e3978c8e98b726f462d40a383ba028a54bcd01152d00a6053802896cf003c5b34c758e9631d208ac30b022934b61758d2e9a371c646964ce58f6e339267fc73b19fd2d263a08b4885130c7c144499389b2264a54fc741153d31c63a08d1a8d77315c63840f581fa03d2357c6af0d7535163568c4096071d845814bd191da2f425cdc94717350486079812096fb01245be4875809621d221dc04b087510e602584389a871c4c38a82cb05a61a4a6a0c5570bc534fe34a8b4c9a7b186420c86369a77033c0ab4d39820234de12183309a6b336c09c40298052081a699c08700ba04e40ac4233883608cc31b417d86f207040be4ca7994e144a40fc2f3103d34c61e38319068d34be120881e889b149c22685208213042407b88489a5b1c9419d852694af340452b4437809610da695c60517fa025a694c31904b20f641a34d278e4a1472692c36106b623fa691c0df16892d9e0088b669a4309f433f4d1f885a142268ec4d9025e0d2c1a480cd04b2070c1f44d1b89b204bc2934d19894a078c2f74d17894a17b268ac61915a5330e4a28cc29a27105c20d8a169a2316fc56e86fd0a1d343e1a581c7068d32de0e5852686af32dc1ab88a09a1b1d941ee87a49a17186412786529a13135468387250661341e11b8243081d34162b38772996332c42834d038a0e1414240842c9a03011c024834a99ff09641f1834699fb1a243934b6786362d9a595c31b16551c86390850899f71354061850898c331842894cf984ba0d2a627c0c7189d33de17e87068caf18643a38a5b0a361a5c362867f1002195c67ac20f04a50ee61dc86c70f1133ce2bc85ea99e308dc121882c99df0e7c45f4ce986360c744334ce78a0a140407c840a99cb0f5436987a4999f159c0e785ea86af0d5c44e4cb7996e333c4904cb786ba32da671c49f093a1e8a667c90306a6228265bc35711fd13b6203840309d9313e0e08134989b0c6c12f834a804f0554013815896fb196421c4b598636103206ec0e501ba22aa597c74717092a7e18e8b2e919b23345be4345953e0d12577c4350b7e193c37d878695bf0b2c16782269473122c5ac4323802a004c005846f064630da4a2c7490d2e1db2430c4eb0e0218ca2d9c56d0b7617aa194c24d04e9019e1af893d06c2227c626895515de25340338579129215f42b68567065216cc19587030c6a18dc67184130d2a31344aa872b06be24f442f893f128a1a644a98b550f7a0c0c3be841b0e3a250c29c850086532bbc4a68579129215f42b68567189a25541af893d10be24fc4a280cf01aa038419489530f7a218441cc61b1071) (ReplayFast.packedGroup 6 0x38560a88da183ce3682708ca9d075a19b45cb89f89c171b044484e058d8237326e9c91b0af22e9a523c0fb18a9232e18e8a46909f0ecc70543f1902614cc64a8333027638446f98e07109e0fc47028df2909f130c2df8e0503aa078c0ef88c5109e232c288878b0f1a1b1c6e94e058b7e38142f54e119c220ecc1c68dfc9c2719b44ed4e11902614cc1c68e0a9c1f07c40f38d7b1c1b0eb4705c66d1bfe16fc4ed4d7b961e35ec1a24dff8cda1e2c3a989529027137429e812b0e8232546ff8813019e383418c8e0b076637f2706c4dd192a37fc40980cf0a7a04ac3a08349075a382e21c8e011c0a13a2700c4c10dfa311c2934813992a37fc26e853d02561d0421c8e010e4a0c7418d83190a4e16dc70288129c03137429e812b0e820d2c12b824d192a10e45238dff1baa01640a881cf133202640528e071c0238261af89089c0f0d7c48b4e019c0238162bc8e0386be22f2700c5eb0bde16dc2dd85c30946149c26084e7082610fc20c80390ca61954123861f0d8e220a6ffc4dd0a7a04ac6ff80ef01f6380418d8dd49c031d041a582571ba937fe26e853d02561d0421c8c550e4a0c7418d83190a4e16dc6ff429b8c320a6c31a4dff9bfe30a44a04dff800a01640a881f103ce025c12c8345075a1e2c3a98dfd86be2402409ccb7102630a44a14cb792a230a63a98c28902731442f58491039e054402c881312820ecc6554c5582561d046808349069631545238257059e054402c805d081e32dc04b4dfb919e2cbc4e84cab9a3217ac2f4878b0f1a075425186c7195537e63fa811c9bef235c6fac435119137ce1af89109ba732ac3f38c350fea32ea6cbc0451b2d35fe3598c06992b1cfc6bf83111a02097464183470256048c0a186631be6363416986df1ba608dc64a4dd38e7e0974641814302560c446e94df38e1a18a469b84109be310441698d8c9bdf03c408088669bb3376c6ec8ab713ae37b660f894e9bd715e45dc481192ca16fc12e873f1bca1bf43a98511102224f26bfcd7f1bcf0d7c6f34de981f621226f3c663123137962df825d0e7e2b743c383ad0d860d1c3918d8c9bc7016400b4d1783ba345a0e8c1d103b6146a6f0c03f00862eb443d4ddf8d82236a6eec8d1183e23026edc9dd183e25526ecc8f1183e238a6ebc0ff1b9137561af8848989b1cfc6264beb88322fac59f4dd386621994399853c9ba316fc6e7c6c114a6236a2d7cd530b5e1e1a62ac14718a9373607780fb118d372e07780fb108d372607780fb10a105ce18c812302e531560f88998948f136409780cd148e31c20b4cc5502d1371e39983310486340a6e2c25d062218a411b8d489b8703e40868c36959704ac29680bd0872018c541815702062d6456588449b8309d40a085229b7f198c45a4dbd888a027401e4dbb845e23ca6dcc8fb072a236a6dbc12b0a5a02f40138b589b4b002c00a8da49b6b1d843b18014961b1cbc58642619b56098454a4b0d884e2c326d9c127158536c612e834c8a4b1d842924daf84ba0d126d6c05d02b136ae0fd81eb012d36a60158d029b4f14b45704da5802622926d1c15502b604a402e80969b4307c404b4d9f84461a4a665c00b0026005441a47f98b56332a178c2f103e21fe26cec7631ae1366e68089b313593666044820680ab01540ad4d9780be025a6cac059004e055c4048d93806609d26c8c26f02b1363e07788669b1b21d432d46278daa189c32d4d8b93c6198c4f24d898cd227ca6c3c663126d361633489ea95731d8455c4d838cc6276a6c0c96b1aff198c4b64d7d8b4e35da438c3dd06320d3a413c4dd104e21c26bdc259012d2d6618e8b589af3002c0098015108d35de009800b002a23a2253c4a70bd135c621384251ad711bc6b4c013002a102a695c013002a002c4224adb86322b6a671c0c3021d3216211850297831d945e04c43802a20a25e0c3190e4d2eee4b686a918852e263d78c44967b011c02585228bbb26cc3d387a50bba2c563698096961f011c024834496170934575c3ad06892b6634a8abe959b169c60246438c861df2564c8370b911a4634882268117022c6b44a9181162a421a6c08b06990c8e0458322952f022c6954a0d81162e224e2c08b162927060458b0e8017022c00540138116004a4dfc08b15b126de0458aea802b022c00a460581161812404c08b101126ce0458bba87c3022c1f049af81162b324d6c08b1591205e04588169333022c54b496181162c2a14cc08b05310f2604583c8812f022c04b494781162832495c501006a1412486c5010a0a2b0464248ed8ac21c9a454c03508ad11ce2f584730bd921c64e888db0b52165c62448278b5616542d388cc9023044c24fc319069512763a083191679126e07284e885d30ba403944998a5a126a247c4350a1d119e2df8af888cb1354207445d82261452083c31106610256091834a81271d0459e408b891e26fc04a809308ce126424f896107da041c4e0808b0f761be41ac835f06c624ac48688a905da09c4136845d0e5a0c4419880f102020e1c41383e9051e2cac38a822688bb1cec671408b937e26bc4df8961020e27041af890d13660fb4232846708ba0d641b1892b115219b44cc808b019e03f408288cd168a26b2045c3110e5a024c0458331073e08dc1218273040e35aa083c961020e0d7c486410792c235c44a389610622)) (q (ReplayFast.packedGroup 6 0xeec48b4e378cd638d61af89149c6704ac02d8a0d155203ec2064e31808e0124046808f161e127c1f44e2f824603bc0ab4e2d93ae27ac712c9a11c4716fc710c4351615387e60f8942961711745854a0d82562832566c5951599385e188873f025630a45068c4d1c2b03c4707c101081937ee1c188fa992b060c64a405b8e8204ac5068c2902ae016c21c4c9593ba2d6659788d080b7016c5ac4c298e8204ac571c15702aa029c4cc49c38e821c9418c8521120216dc61443f18e4a2d645a4416f82de32544fb897107e237ec48e831115c6277c4f489c3132a26a429e84350e6604141988229047e091447e89f10c322e6468a864f0c6e2c1415f84170d3220746ffc83b0d9137ee0b78b389bbb08d413a82df05d6025a1f8c9e90e8204ac29685331552274c21c8b6906220fc446e8a530b6e31c4293882d19e21c3c42f4ddb824636661348c82982f06f46cc83e89197096413a416f82de305c18888cb0256048c0a18b0706621ccc573853c919705bc64a8c1715ce232a583c237048623a2465c31113c610e44cf88cb13aa14f421a8733020a0cc41148237047e090c12288f311d2278453b8c0f14f62adc126841313ce0d141cf838715a22c1a465c7410a5a0fc455489c911a6232c0788cf3820223a2465c311119623a412183310e5a1cc44f38ced13c1305e0b7881392ce0d7c489449b87b62a720c6c7cd0ffe094a0b7c16f0622063424d81130256048c0a189650b7e204c4b1873306622bae11b824310cd126e0c68c9512d605bc24d89650b7e2bac29c8963098633cc06780fd182e230a679c53912c6018c2df8151039e376c67988c29bb7018c0a88dd3070a079c6bd83ad1bfd2bae4b2831112ba14f421a8733020a0cc412289690a1e303c37e824d15d61e2a24dcc9506221d0429685330692258c21c895d075a0fc446185791c0213a427380cf083225a41228731066106360b7818d0226011c095812302860c4424d853917b637642338a47119e0cc45978a629bb3271c3f888d1066215e43968cd297b70c441cf884f08ce0e1460f8948948f08dc1218850909f1fc41988731070a0e6c6ec47f1846e090c423449b862214f43998331046e08fc1218245108e291c2df8e1e831b05bc0c6849b0fe216fc6ed884f17b5376e29c89c7070a23442bc838719a72e9c4ee47f180c614e46698ddb0fe2377460f8a531291376e07e839f1ba605446ed81e7172e0eb46bd4cd3870a0e1c6e78dfa98ab2cbc46747f1938e294c468418d82de126c1888325192a04ec29e84dd0e6604141988229046e08fc1218245148e20cc62a84950b7616fc4be899d11e2211c4eb88d10166135453b81df02ba29ec5828413082e106c34c85091706159c3f880ed031920ce4ec88f713d6307c55b883298ab05bc24d853d0e660c440828331048a315470b83ad07660d144a58943129e32ae1268d1498ab05bc24d853d0e660c440828331070e31541d68269068931565cb89a71c1e2772523c39f070a376224dc311192a1d042968533155234041a4843907e2126c2db852718e21c3c683840f10bf0404198449b875a126c4e6899b119e25e443b89ab195615fc3c589d10ea60e1c4a4449b89361e2c3a38753106727d41c3895089371e2c3c68753092e20cc1c388c11286217c49f849a90671e3424b8b971322223c4d388db093715e465543f1862203f462a416f992a0fc4481886502de16dc2df89650e8204ac29685331552258c21c852718e21c94260840f148e126a0b7c3f1192a25ac0b781130256259440989630a7220cc4ae481395f225920b7c3f1120632544b5816f1186204c4b28cd312c614e44ae84351617143c37e87010f162c2c3294cd39bd62592409c52d1026258a0b7c3f110ca32544b58e1512c614b429c816f12ca257449e8435182a0eb41a2824d19a538561f8890309ba204c54d853c902732544b5886312be1d042998aa912ba204c1d6849d161e0d141a4893d04b20c743a98c25077e219c3c386c51b1e230c2bc80e51a2e13b26c7c05901f63852409cc950a6610e43a0878b1c021d4c49e88130937230c2bc849a90271d0418c8d010d9612741ed80971552374c5238d8e82df03fc6e986cb02e605bc1ed809687e30fc464a8e231026044c0958e251c3b0d7c48b890910662442409c81307e2325470e853d1c42242e708890b01fe374c365817302de0eb41ed8097172e22420b7c3191ba62a7458783451af60d240f3816f0e2605441bc838900b211ac146481387e2325440981130256388c65b838d1c5738944854e29922a389e33489189217242c7034cb7996e38962df8df2996f32dc712878b0766250c419894a9c4b1bf43a985111295204e1f888131c4714e4539481387e2204c710c5bf1c3a37ca409cc951c0e0fc44098e1d12170d7c1ddc857120a242c48488bd122210d40ef8aef0d8a1b1c6888b991a2e11cc1dd4e1f920e20fc2b38a509c3b14b470dc35f121d204e64a843907e2204c70cc38d1c230d7c7084e178f161d4c4a18e0f129538464808c1f1221383e21a8d109c1710d42224907881e241a6e9c05d03e20542409c7410a5a2aa46e48c55063230a44a443f187e2204c2998dd31c1a16fc705811315f1383636089dc9ba7377c1af8dd29c17018c2998e0b1c1a383c0a84e0d9c0a383454e4e0b9c16018c3658e111c0a) (ReplayFast.packedGroup 6 0x113e018842c83cf11dc31c416f845218da074c3b70766247a05acd03006e141a014c1e702de00a44088b39123900a60f3802913a5022e227843880b734f44f8402983ce25c44f4889502de283448e8311016a23740ef857900b6016402e8063005226a404585eb0b6e20cc4ef84c3086a13a45d680cf17bd016e0f38b5103ce283448e816f19a627a405a88dd0af2016c4ef84c301d2033c27440e983ce283448e816f19a633c44f480b511ba0c44198872d0e6227f44f88ced1659016e3a0805a816b24741888895066604ec0c180fd073e30a44fe89df0aee2d1402c805d00c626a400f808b93ee1cfc12e808b19063714409401f898610d4289850f09d2139c0da80b5003e32ec07487e90fe52d1607e8311112a334c0ad8cdb19e207c404b833104b21c2413a8809068d28360f38b3890671d040958c290a42033c6af4813824620b2408c31108ca334c42741e79026259c0f3816f1066385c4084833902638ac4b3481383ce0c440b78813008a016402e846510661cfc70b825d135a320c687808b0246025c6e28df088cb018c02c8045020a1ccc1988237048a11946814833902601740f3831102de283438b883301e2048c06681550372065410348338e821c240318059009a2f6c6158e2d06222d1467989cd108a08dc198883301fa0e746e84b45938e26743f88b4506612f6e3a0870900c60c441228669066203f44f289db0b7e37244e68a5311ad2836409805d03ce0c440b78a0d01e2048c4cc8154941b05bc40980630872283402681e7182e2f6c615c9e31392267c4ea89e1086a10642224bdb80c6017402c804517b616fc61589cd1c42266a615c311135a0eb4615884504ae022c60a8950985716fc7108a53105232dc4648c2b15512f6e02c8311108e2aa4089814117b6376260bc311048a1cc4198814104de320a409c1e7062205bc669884f10261cfc71886650cc62794188873f04ba385c6418113068e334c32f884f1b06271c4ce87f113ae09d4404815b168b033c07e8b4511a1213e082873302ae0cc469c8047046e341c2058506902705bc0f38813109e1d0433689e50cda384c4e78c1f0b7e2be4529811302ae03f46e783871181213e409816f03ce334c02d866d13ca384c4e78c1f0d82254c1c389f880b704ac02d8a0d1552383a409c16f03ce334c18888130e121d0442789e31392267c4ea8b07098610d419880fd0202234c4748ac704ae144c4f38113070e305c0ac484f8e82213c70289da996f03f452988c8909f213c2df866919e627ac4e68cb7134533ce71185bf1336307c5298943070a37da427c741109e19a44eb4813887205bc0f38cd3141a204c4f189c9133e275421a8bad0226055c5548cf2902705bc21c8a0d1c62079c66988131a7627b44278e0593e6372671189a4909f276430c884e9a770c4412287310662040400b862584ae2cac3128d4906e6089a669c0f10246055a409c669102627ac4ec89cd134616fc65bc41915f22a340898d3a902719a44098619109e16fc65b8cd31192294c4cd4cd39b9203c470281271a2a27046694e059956320a6e4ccdb02ae27040918d1519a7093413a82291a7a291a65bc0fd1c5e055c615c11317b5213e18889c7133a106431b8229109e23445a28c95019e1cb4198484f862203f41cf8e2f109d204e71289d6877703cc081801683cf079c409428986be259a0f3c16f0776079c4328e3d12de0a24485cb2f11850a264b5816f1c761d0461541e7877605bc0f3873f1c62386472482890e7e39340898d831be50a2670682890226360a144c25d0e7e36bc626834b1b2a0c7442886c1118d079e1dd8e490776392c0b78e050e121c5c0f380ff0a0a141c2b385971b92011402c80631a0635c4485811302460d0c65b840b04720a22485c90b0b7e334a6e4c7170e1203fc282819b02b5079e1dd8e4b02de390c022805d00c6384470e81130d96025c0f383db02aa2a746e44e438776392c70685bf1c86044c1af8af9121d387670685bf1c39390e0b78e429c0b0eec725816f1c6238147268113024e393c02e8063012e34a465b4e4f9c9a049c07f815b03e2025c6948e109c9b03fc0ab81551ba601644cc87110e4a2f642834e0586be243c360891a9b9338146e44e0d9c1a271a725c16f0e8230ac7244a839506040c2064e4986be22f4597891a877705bc1dd88651c5638f670c88109c5725ac7158e3b9c66259271cc10310cd38ce2df8e2115592dfe3958b7e9c5725ac0b78741141a30ac21c8741025605bc03181591c7609345068de5886619ac60789689b0716fc28886fd1bc90eee0b783bb0e7e38c470c825d0e7e360c2df8de5183e1bf428881131b5e2aa41a5849f1b2a0c744a04e1984ba1cfc0958a0d153e36bc5548d9508190eee1dd87290e561c24388816f1c3238d471e8e070c3204ac506834b086609343294c2b80b603bc71943bb9c56386471c874108761c4c0b78e490b7e0d7c48b88bd077618640ef80630bda17ac250856708ae19b420987c9185618ca724ce390e8237ca715ce191c7238dc3a08e2a9bef37dc5854e199c721d0470c4e47819e2d72722c04502ad2dfe07f8b7e9c87055c0cc81589c832be428a8435133538e671c8e3f86be29b271ecdf30b7e0d7c4878a53117938ee24f8c17982e0d1271cc16f087228341af89171212388c48843bb8b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x372633688a69ab722b43a388a31096388421a878907721dbc362858117de027420c88a98cd222c217dc3b705f6356c17d8d4106be0ecc6fe83ad0632127445483470e7e10ec1a281131be61d4448b8dd1121214ec0318dc90452376425989189bb3115c335841314f624526e4c063068a049c5878dc89ba3388421a8785194d372613a89c1123122a61d683b31bfa12746f98b0f0ea2093412b825d04b210ec454835f122e371c48448a9853214ec0318cdd02b6056404b80c3096a22a46ea4dc79c4210d43c286549ab70d7c47f4d579656005a6a0c35f11350bee1db8d571b92355c1d9875105f6356c1d68b0f07660cbc6a08c9702460d1413382591c1935061978b0f070e08dc1218e0f118d0bee6ab8dc7052a0ecc6ad83ad161e0c441d987510efe0fb46a089550e5a0cc469c80f11282095c5958a9d0e2a1d040a18127027e0504113827513822d8c16182fb015e11b42f1860d0ef2184a6a0c311070e12744ee8d4106621c2439883471bb227bc126825d0a7627d468a89a69a8312745878311020203c4463825716562a7438a8143024e04fc0a0822704ea0a144e082fb0f8a02bc3098d410c29356e44f8387116d355e6e383b71ba237c46ad83b701d20c4c70283310e62355a702c3b70e8e03f46fdca09117d37c66e887471b8e0ecc1d6875107da37c46fd873f048a38141c28ab7129d38161978769052a0e9c1148b0f046e090c7028e0f82460d1436582671c1b0a640a84e05906a28f44224dfb86220d241a38123042a28246fb8385192d37de121883e9be30eb41888dd10ed2371c14a83b30ea20fb46f883a701fa0cc43848731068e37644a7825d0a761a7c4a88b4d128537c61d683111ba2371c3a88385158e37c419887090e620d1c6ec88d504ba14ec34f88d7169a23226f8c3ad161e0404078883f04ae2a74093814104ea270446c4dd9961e26b402e81fd02b537463a383b3113e0e14504889696c31cfc5b04dcf956e22c26e3c3b31b8e373c4aa839d11c5373e1c38dfa9b9303a41c389389b8f1d1c1d98dc711c60e6c50488c09b8f1d1c1c18385141222ea6c3c23f046e090c41547518ea20fb43bf80291a130d8c45747518efe0fb45ed80290ea20d8c44d475186c6361c36087510efe0fb401488b70efe0fb41ac889d1a120e741cf8899112e077c1f988970af2077c067829f0325361e360877f07da00a41d98d8399460e1c1b1889e99470d8c45b47518efe0fb4651836300521d4234bc6970ed535f61218237002d35d668789c104e9328e1b18ca29a3b19b44844cf38cd22452651c02917b6226c4578359113a34241cf88970af2328c1ce8899073e225c0ef88b5112e033c33488b119e60fcc0c982a385462c12684c3110e5a0e1c198889f104a1d4c1d9878b0b7e22b43a08d1c99e7198c4594ca38766321e1c3889e904b08dc12188a4894f1fac6058825094d30ae15e8650982710645da4bdb86be00a41064b7d80d2062a570c6a91b491d4636088b68b77130c38341e78ea216ec3c540ab88ea079a014c0ab005224ec485c35912e102ae01480ab0cb324c41ac8966830b18643834145862e03c419840ab805206140a2892115c202ac4b7865912ca2c8c1de893d070a242a055c18515c205140148921070e24f41de8bdb01562df25edc52d16fb30544b24ae1828a2b844814b3d8e56134c6514ae180522e520a2c185005205146ba865906b224e43a38b85117e0e140748c12909f1ccc68446598e66041429684d10a0e14145ed8481033616c42ab8cf31a4e1c641898315106614841d3840d0252328410384390cb234b224cc66d13f111960828465109e135460b414586be06140148c871aea0d6424c40ab820a1cac2688ae10a0e14142ca8bdb185633cc6938719062a20cc2908b3d081605141218ca101562df413a4d2788ca213a679c00d19e530ae0df85e0982f0cc41228dc697b704140ad8155008a0164232812517b5126660b872b09a212640318a6519420494629884e89331cac08284d10a0a169c2838387123e1d4c677818301d221743c585b719e630ac24c842d00b202ac69389369aeb00a469dc35f06b223fa643c18506be14b40148359182d31ae60f8900982f23fc4978387183e247a4afcc87195913b66c38934830b00a40c28d51125906160c2802909da1b044b740ab82b6336c055820689db1b0413cc3591271061660b8d51182e31ac69d8903070e24f41ce88e5187e0c1c1de875306da2bd413c827d184a0ef43a9878b10c625644af8aad0af230442f781dd030a13b26a8c35912c531ae1ac8c168f1b03646354495892e12543c64d3b86aa305a32fc6690cbe27ca65dc8f70cc623e260bc029124224b465d8c1711fe34ec1ce88e09a770e1c0748cef03be247c3a9878b0b7e24bc2db872d07e621746798c2b0af2077c494892310b60b5c16c82db126e349c6298879066208240678a2c9a4f016469c8275106619b45be4cf381e21364092815700c61cf260bc029182d32ee0148cbb11c2305c1ce88fe997700a4490892310b6305c47f8cef03be15e41c380e9123e1d4c3c585bf125e14cc4938cb7126610643c483f315fa17bc16c8c10996f19a449b4c2b846e354260bc35f12412f7e0798e3897b70c542054b51839e0fca5a2c1290a3d2836354895a90671c6469348138b2a35f23f4c1d51ae9) (ReplayFast.packedGroup 6 0x149c51285648d472c045d38cd108ee162234dc6a30d362e0a70acc1b153920863e988210951384608680f911d1383e339861f0c9d32664958c989c1b043407c80169c0b113c2168483056937f60f68cdc990b040c6424dfb8f7631126fcc0370815000e0018df89be31e143274de9863621226a6c6b31a99379e22781a499eb0dac68a83b919e9015608180549bbb018c02c8d029ba3043407c88a48933090c24c4043808601043294dc59a7a269a6e1c69d0c6533e64ee812b116d1a3e39f8cf8844b1a3c112862c9b6314bc21c4d9b8016005461b4d959b2e115a677ccef11fd363e394872d1229036e1c388fe8047036c011462584721892232c73308c9129e39d8d9a8923124425340238836008a312c31b0c49352618d8d48883b1c5420e4d759a0235d260bc733182d2436395890c9073102441c4d658e7e37126b1c0051b29177639d85dc9a771ccc6e14cb98e8232e2697c0051b1d33de0078ddc95971cfc6d849c38e822b2a0b9c31d138503de07b8172994314e46504bc18e762f02633c31b1ac931660fd8bf482df03f40b748138b3a204a438c73b10e12b6e39d8ada8a4b1cdc29246278e6e189a242c6b51a5d113e242844e98a70c446294c4380ba09d261ac39d113530c60238131012d2dae1078af49697044c5d64b25870a0e0c45d4b0b8e822c92572c6830c592b06009800b18852ace2e3851a94d70d8c00f406b958210c2011c06b0462013c01149c3825a05b4066409b8b421df200fc01f0136198c55d478183ea03f40ad409b803e0bec3c08929013634ea494c3591269026e04d86691575026e04d855594260d64572409b887a10e4535827906b21cb43a8885b1252248c499838719de186420c891f0ea6319c3c4878b1a7a2d3436285b70452026c4e1853110660e7419888e1019e08ac11886a10aaa285a04dc4c319ee026a535c3590e8e24cc55b88e1073637ea4e1c359125d1e0600f80f586b2227200fc01f1bce03d214cc05d02b503d600f835f14de007c07a87411be6130c1af8917120a215c17d84351c421e0448c83b90f121b14334891508322d34273847714d503d600f835f01ea38fc48440f586be007c48b885901ea1d4421e843916162acc6f9812b16922d2c4e18aa90e1e136461b829906952c2e1af801f01ea1d442988df31567130c21a8781175a24640898ab319e51e0637d878116152ace30c8c0f16d61c1a14cc2590532009a535c09d17dd05be0778de8803f03d417d87510efe13741f68311003e05bc24a8ab30e7e097471883470696343c091841d1b1a0b4c14c83e9012e198c36f8d6308da136c2f187270e5a1f144d2853b14d52ace4d18a098cda27ca32bc65b0866144a0b7c65f06221d443bf84dd07da12540b786570e7e097471883470696343c091841d1b1a0b4c33183e90dbe358c23684db0e4e1cb44fc46578622221c4dc898913d627644fa84190e5a0e7c04d88d682df0fb43bf8751092a0c443a3816f0e7e0974718834b024610745598d8c883b1c3438d86291a7230da0b7c74713d6282446b8ab7073623da04dc4c3151a139c06780e301ae160c2b88331107205ba00fc0f505f6007c04d8c590ea21dfc1f68495083a1d4c0d586570cda0e1c4a947f3870e252a32bc3871285126611b88c6892b0c442988741025630a432b8aa91c291076188875103561cb41cf839d083a14ec0318cd30cda384c2618de1092a1e241dc878b0d8a17142e3898d1afa23e419880cf186a23640e88a5a883b25cc43689a1133a232447584c30f120ee43c586c503a22fbc0edc583083a139a0e8c1db0fe506ae24c89a681431c54349409b803e192c18880f505f61d443bf83ed087a10e432b8de103a209143988331019e220c2618e21086a17142e38dd1186a30c424a87510bca1e241dc86c514b606ac0ed83f30142026c22348838cd2276a32bc3110a621d040958c29169238c4554810101e2103a0e8c311066637840e884c31c4210d428981131106195c6e8c6fb0f031e0432746578b8e171421a84c30a2612543a885e50f120ee4362865691071c243968c83195627ba32bc435098634e432b8331019e220c0d54657845208dc69e8985106a02cc32b811c9107130c0678b41186a27bc441839d03b623d43f9c2db07e507466f0849513ba0e1c4eb897d073e0e744a58619083229ec5a688d111e21d4c633823104560a841dc8a2703a20fca32bc7f30fea20743f384150139007e00f865718b319ac52746578e8e282432b866d13da2adc62c46579342232455b839b11d5007e07a87470622007c1228731066203f45048bf0803f192c21e84390e8e0c9407a833305f61d4424a8b970f120ee450485b70d8a37646f0865703ea03f46f884c3086a144c00f81130b0205440268445088e100c20c8bef1ba20b6c04f83f29be3275c55b839b11e1195e46a88c511a210645a684350b8a171c34e809d0cad37662988c029ba323541cd88f49b7f1014204864e95ef130c24740f59ab622d445480f5116e0d7c44d8311116a0e7444c872d05f6372420c8a7b169a08a414e8d8306622bd40678af681eb03d46adcdbf116503d61af889b05f622d407a87311162372455b8899073633b444b40f587da356c6e487410c961d1c188877f087a10e45cb876f0b6e16146388897104a0cc41cd80f5113218946e74d5b9ab6)) (q (ReplayFast.packedGroup 6 0xaa6e1c4cb0992101c6738dc2847b002411e842a9c870c5c07c8c1699fb1d8467e87a497031c245c04c8b827e030c6454d69884610846b44c7b8ec231ea707c62b0d0e089a237c46f002a002c009840b081e14026fdc72509822e441a546a58ea61a926cec7a51b370b2c3494d738736239269bc6c90ca134d61c288c2805700ac2d446978e921a5a64bc5bf0a292fe639d8e5288b71db43b784771c1e116a5e9c3c106da06c43c54b57892a22c258fc39f112d2aae3b9857b16a9281e45a8dfb115d1c863908320877f0c4450343ab86e60b2c1454215877e2aac4818b57047208d410a820d01fe14dc1d583a30ebe16744b687bb0cda1df448684d317750856555890316ae086410d8217046a085400883bf17a603fc01483ab07461d7c58f8b9497a722845558b6586c2240a58fc8710e760f7458f4b579556240c0198b56877f2aac4818033077e2d5e43380f304190efe3958aab120608d41d580ff04190aee1df836b05761e2255cc46108da1afa555c0f915d516662e785910b31251e12b8cf6904f001c016813918b1036620c8b4301b2039c2728bea85cb0c4472142c985ca0b2413a46d98d3e2c820b6c10b0e6605b431fc5050e4a11922d4cd3502ad12de0238e4482db1ccc085816d0662051418a8975096e109c2058669111912de1cf839b07220e1473b839b070a0e7c132835904f223846468ab51265114e0228059120d05b629685370e660e14132810b08a6104c01b8245089e10b4230839f072208dc25b87370b52198c3e5888d02da024436c85df17f236320b6c9071b4206945b2816d1ba6025a2d4c04904ce096c6d081a516ca054225bc22915560d644948a7b1265114e08587330a120e7c12284d5109e325c24c8d871c9e2212132c10b0e660c4439d84b71a020994427850884cb1cec1888d0102161ccc19884b704ca08f431f8df909aa16a2132c10b06221ccc198873b1a0212dc1328421109e35ca132c10b06221ccc1988037070a12dc227842d08c211ec22982648b53142455c8d9d0e4d165e4a28cd111e912de39d8311096e042c680884e896f16a42cb85670e760c443998183096e2ae46cd8e4d104d15861888d36896f1ccc188873b0ace0e141cd8183096e251c72a8826896f16ac399810b0ace0e141cd84b70a0e395420989ef13ea2d5c53d44b78b561ccc08583110e76159c2cb85a9070a0e6c27b8e5518921d84393862b066212640cb859f0e760e44188810b0e6605cc53b84b7025e15845e94b5786222d5a72ac76f0e9a238c5d9894e97a7165c2cf8e54896f0f94188810b0e66003426a89b30a12141c25b8bd3025e065c53b4bd38622167c085819714ee048c2a044b782161ccc26a85090b52165c009873b06221d8439386890b3e16ac283800d0722114c29585df0f461f2c25b81a317a539563d687a70b5616a472a87ca9cf306ec09a4e7792de239449e89691c9f1a7c5054ca594f6253a4a3c7611949114e085873b06221ccc67f8e4f066206540cd8da1128e213c12182370a0a14244838a77025e114c2a04e498ec615922b0c5df0ac211b472442658e760c440d28b2706920d2c68089b304ca099c0584e75820a14dc0ad4e7383fa36ac0144e7186220d1a737c4750c65210624b88410d9139b648f8385117d39ae33489ce9c7f1cec3b28e3f145d39a61c288ce9ccf1c7c3d64079863a01e271cc269153d2e263ac8b888bb71a7c6b641718bb605c22bac8d70cc62362272c5750ad2139471c4db18ba636c202bc057048200e2732c5610bc5398e4fa872d122d363e4f58731122d312e6c78c4b12353986488872d13b936c638787091b61397e4e086f8962b1cec4d98b149b6336c42934e5d98e205ea226c527089a10e204dc6b3013536c66d885209cb70bfc180891e944b135c2ec8a249cb335dc35489e49a8b351460486a913d9395e0de83e6958b10644308ac509dd39563668d9a9a7f34fc4eb4e5387ba0d1a728c2730161393e1888d009c9b1d143b74e4b8f62177a40cc6c31031392631687268b5b1acc2d68abe859b1a3416686dc9b3711bc0098d9a8b47236c2d189e6962b1ed43d387a50bae2c525e9c9c117a5390e0978aec94bf158c52f4e3f94b21e9271ec73b16550a36346828c9c771a743b94e39907218da13dc30d04f62bd26b2c255044d33d613a866d00c92ace1148b04935708a453d44958cd222d21dcc8b505f719a400fc01f05f6233c1dc839f1c350ee600f82fb119e0ee4477839b1c350ee600f8e3885f7007c45582fb0ea238ec4e5887713561dfc1f6835906be24b44878311073a12543968d3911de271c1c389490ea635944e689cf0cda266c67a878b077207444008ab29acb0c443478d650246214271dc9cb13a238e4477874712f226ac3bf83ed06b20d7c496890f092a273c5808945198a1a745c1866d100a271c4cd8663139a33d41c1894899eb0ee467a8d15061a094a71cc9d1156e272a718c66d133538be350863298bb15bc62e4e2d969a0a8469e4e2b8cda269a70ec385112d386600680051149385e33689268ea31dfc1f680290ea222aa6f8c89f12961276188809285f70edc1d983ad05f622ac4e58949125a127418c8b61138e273430c89cf0cda266c21a8df11c4135ae4958501084235aa592cb25117a0e2446f42a38546062a579c75302c2170c579836c944b) (ReplayFast.packedGroup 6 0xd2c1a28725075a0f4c0d985268b5f0b7442c885d0096003c05e849f86c2386216ec85d000a314c680422590ba023c0468085174a089416e435d86be216216ec0470092127a112c85d008e01240468085011e2e944388895001e0014006874110fa0b741d683c710ce0894448835d08ff2c8c474435d801e0014006835d0b5e114a1aec00f06c63862112c895001e0034002886706ba00a4112435d801e11fc2d782259c320d7411245af801e00140068537096e04146ea447f801e0014006845394d6214216ecb0f10b908961c38858836731a444a40c78ef61be204dc453044a06cc4f18a5f12d6031c3df87b105ba07fc04d891711120d5449a839908fe2a441fa812711ae37f223fc4010c0a01740ac80c3067a364c0884453818e06cc4f1847f0b22297c4b587bf0f620b740ff809b122e05540ad835508a624d4309812b024e210c2f1447f8366278c3d88a5f12d6031c16e81ff14d2114e0d989e314be25ac06387bf0f620b740ff809b122e22241aa815502b624d409380a90c0a2a4420042258366278c52f896b018e1ec416e81ff0136245c444872b0b3a29a450882250a0a1c5c1aa815b126a114c0548605165508960d989e314be25ac06382dd0b3a089454389f2844b033c52f896b018e1cac1cb88f70f6206cc4f182dd03fe167453487bf044a140438e84d30efa11fc1c08d2b12a21ab42d742258366278c52f896b05ba1ec4063872b0b3a040c0ff8a690366278c52f896b0f7e11ec11286430859031e4f982dd0366278c52f896b03fe1f0406387b1162612e404d891711120bd4200860506aa24d2063c1b313c6159c52f896b13e61f044fa82dd03fe0bd420080c70edd235e13583448f631ec404d891714be25ac0d989e305ba14dc4e6888903fe235c4fa82e913851ec604d891714be25ac0d989e305ba14dc4e6888903fe235c4fa82e911ee1b643d848d78366278c16e809b122e14dc4e68a5f12d60e044a883010732235c072832b0136245c52f896b072e270e47b822f0f6126e616986e09347018c095880b154236aa4c4c73b0eb20f4c3d987a6916713dc27f815a90870174421831d094d221e11c8aa6908b36ac0a38aa090871cec444805900ba21144d98b2a901714cc50a45af8136245c18089eb0b3308bc19541b3836627ca1e1c7b3154906ce0d9893501360d5448b41b383660b76459809b06c2245a0d9ca5f12d606cc1e989f7078e25443a9809b122e0c04444860501320eb44dc888706d60aec5e98bed0f1106ce52f896b1112074c4fb866d03650aa6019815083a70bd43db8b9f0e762c746d58d5d094d06ce6c289a30b32235c52f896b0666026c48b89b91312221c5a389cd138627642df8d17055225440d98747070227d20d9c5bf1a2e2b7463b8d530786074c0d985ed140211cc64b85af087e2bf2154c09b122e361452f896b1372221c1808b870ea6309415d89f518ee1fac04183971086202c47b85cb05ba08bc339827d0551166652f896b05ea36140f98b9f13ee0e641ca859913e92ad6268852d0a092a2e18083709407130c5014a5f8136381a494c66d08c91f2e2bb877281371f2c4b5809b125129763d78abe94130c5c545456b8e9615ac3b5485f8ea6297208ac16302291f2e4f98d8506f625441c989f50e9a0e3c55a88f6844b1d743ad8d2a818f1d343a38951079a27da04dc09b044a1f2c063809a8f971d3404d838f11ee1db434f87b19b1227aa2cccab711ed08961bd8950818f0e4c4fa409b92d6031c4f187cb06c622cc04d8225025636c2112c96b064a026c7318d8f044a27341b188b3018e278c4ec84c30b3214ec4d1841909ce161446b839b11ee1e0634f8cd68b3308944e6896b064a026c7318d8f06c622cc3e580c713c60c44253805d14121e044d18ced11ad026e4b5836311661f2c06389e31112217c3d8875913e6026c58a84b9010e07f42cc8d2b0d521b3472f4a2f81e22f3242fc96b06c622cc3e5831110be03f4742833090bf25ac4fa8225139a0d8c45987cb0622235c2c2885f07ba2b6c24e812313b22d740678e830661217e1d3896b06c622cc3e58311094e34e411f808700ba05144a388448f9727dc4b5822514d62732112c0c713c608944598537102108961b1896a818f25ac2f280c70efe00a411240c792d627dc39d80c70e5a08943e58ddb02891f2e18884a700ba1cb469c873b1d06211412b8d7513e5031e4b5822513ea031c46b8265139a15dc07e831107363a1419883850e623952063c73b15e627d40c180c7028a048c3998adb139a3a1c1d340c792d627d40ef831103061f2c063884510be1c2c39989cd1d0e1cec1d383dd1c7e297c3d347cb8e762cac62183ad05ae0fca063c7cb139a1ccc4b583111d12031c1988105044b0d8c45940c784ca1ccc122823f046e090c42284d5074e2b6c5e080c7044a28ba3e5c7cb1cfd3a263d789f28f9717943b485770f9619a44f58e87176623da743c57707062ac44a84e8581fa3a0411b824310892bce11b82431bb621121e0c3c115e53a0e69c82371089310e18d82571886129a740c123063a374c2534e7f93e61ebc4fa4a8380c614b43a0812b017a2aa454181568303158c0c04e7d86021d4c3834e7b89b204942914e5387ee0d040aa4a2b8ea60db457a816102c628aa726c47d0975391638382331b8500ae6818507000e))) (q (q (ReplayFast.packedGroup 6 0x259c4dc89ad11ae268a4f1c6cf012d235e4f184fb108a27cc4ec86ad024e235c0a849f389f627342d588d310261cac43f898113620eb41e983c70c0a27a44a6809918b20c041a0812306721c9c31588e9003227ae13d8a2a93c72734409872b0a0e03cc08188e90c560c6c39389e3079e18141a0885d1b59278e54e8127027e1ab44ecc77908012736392871709e213d44e1815b00ba271630286e093871c5c392885d03f60f3c37049b992ce26b439589b9138330cc72c877c9373259c4d6872b135e27924d9c85d02b126be3de8b8a935b1cac38e87130eb6204c6bb85010a12050c079810308be2aa44d1c355126125864f3835f12c125ae24f843b06361c9a4b0c39712cd25465418047017922364468288926b278448bc66913c922364f389e513920e044a683010732234c0728669111a2782483c6050801074e1e981d287f70fec35688f7824e0d1244acd2f1123049c04b488d872e36ec19548898f1a039c41c4885820a2ad218fc31f050a3592440c2f3177d1af614a86bc90fb08bc31c48798b4e165455e4005800a268a422c0051089074e00281d290e700147394871800a35a2437c0051b4121ae0028df885d300141744869800a326220ec0050839213e002884e90cb0014483464d800a193242ec0051b5521660028da284c3001413045dd800a177242ac0051a750d36002834c909b00146834843800a2a5a40bc00517b118a60028628901300144e047bf800a323a3d8c005186d102e002840a882300142084469800a11a2235c00508d5103e002840e88bf001422f473d800a1cf2039c00500e5181600286048e870014404473f800a26ca1f0c00507c11cde00289ae8dc300144d646dd800a205a36dc00516111b5600289608da3001457d43c9800a0f2204bc005012d1ab60028a908d4715fc3b9468f87e204ac013467d886a36f20d4c5c3035217aa33ac00510f2314c39d8c3688a700141b188a507da117c234846b0efe00a4229872b0bca14dc409846e8cdf2e9c46346658da60f543d4464b8c9626e2163c64b058d0b3632582cc8caf192c60e444d8c96113204dc6570135198e3258ae4883b107404d46618d1e026a32ecb610135022e325808a8cb7313404d464d9596026a322cdaf01350986130809a8a4b149404d46278c4e026a321cd8d013518b6633809a8c53271404d45af9606026a25ecb8f0135096e12d809a84bf097c04d44b78daa026a24fc6290135097612e809a88ff1cdc04d44778cca026a21dc73f013510e6330809a85bb192c43542638c961b72112c64b04c506ce32d809a82db192c36d41698da2026a047c64b14610236325862c810b192c21d404b8c961b82024c64b0cdd011e3258438808b198c04d403b8cba026a007c64b0e85003617a86f8800b00ec0b4803b06b200ec0078045008e0214047808d000a29e443281b303fe39d2002c00f000a0034024886506f60e4c1c8894111222f1441f404986b200ea023c03b008e0d541128858808f003c006800500922144474816d0af2060c16e808d010a011402388670052081c52985b7009613a406781508097012c02384c1098611dc43e416d80760ccc4ff8005001a003c41f82dd00760d540f98045001e011c0b78150809300ec0b4822505ba00a40248539020a02340428045008e0544103819b02d911de39c852686bb1ce451242dd8076003c0d940c189960302112c00f000a0034474800f000a00341bd8393072225044488213970e20fa024c03b001e01240d9c35b1c31012601d8169001e0034002804910a223a402280470366056425b81cf03e6033c41f85790096011c5ae8be30bd506ce192800f001a0014024885111d2012c022804710ce06cc0a980cf02de20fc52985790b6e2d7428f887c8367003c192808d010a081c0b784b68093012401d816986aa2162024c105096d00ee42e808f044a0d9c0d9873b011a00ec1f48b0e8077089442e81b30e7622543a9874110fa1cfc04d804910d221cc023803b0306084c4488345075a2e5c3c48add0b8a0e541c8876d174e215442c84770d460c0426181690e0e19345d64213873200ee002800d001e20fc42e804903661cec44a8045007621645448855072622444468669156e221201dc22510ba011c0248345075a06cc39d88950ea60c041b6816502c62bd439f809b0e8221f4446804510d221cc01d82f504ea19a43368229110a21bc1958a7b1a2a2c140708417041e19d450b41b390ba003c002800d042606cc41683d3161d06ce112875304260b740d9885d08fe0d740238049068a0d2c38f88590e56012c022800f000a0d8442680bd10fa127c0a8815909f61df41cb83f504ea1914125449f875a003c002800d03fe2b74474447f85ba2164007849f10ba011c024821305ba0d140d9839907ee30021aec7bd1119084e007800d000a219c42e8049008e0d2c1888dd483670894448835d10ca0b7442c81b310ba01240238345075a0f4c44a887d0e9a01140078005008e00342d7847f02a205640678b23110214dc42884c318ea1dbc2c083010e9a21a44398e7d06d60aec109867d15461db414e84bc88ff003c002800d03fe11fa2d7c00f093d0d76024885d008e320c1ae41b3844a22443a6885d0096003c002800d0b5e21440d9886706c62134535882d18da22042e98dd8836721740258049008e) (ReplayFast.packedGroup 6 0x1f4e24987d29507124c5aa451b8926146a4bfc49312fd29fe2498b16945b124c51644af810e12bc30886150a62178a43cc4ad0c290c8643c8a7f0cd224641908a3986aa24da190c321048e08e422f87130e3e0d8451c4a7f8eba1d6c3348abc947309a41a5812311690c8643c8e270eba1d6c38d87290c5e0c8400980150016102c604864886432a0c19087290e3628e435c864908f60d8453f849495070d5465b4a7f910206b6389871f138900fe45f80e51259000e01f81ad00050c86334896d0cd20c8459a8a6b139d21e61908e6b07262cd45358ba08eeb1d743ad871d0066002c2d3850888a7301400980150016114a190c75b0eba35c438d872906421dd432443218cd2091448c83610eb61d746b8871b14fe0c8412382390cd221e454188b490f31d6c43c4a838eb61d746b8871d0e521424079801694ff1d743ad8c4094f312d422b48ed8abe23b2534c89914bf0d8c4724a3181fa0e6c6b98a2b86c62262512c57706f62f741bd838f0cd227824f4c24514fd27960678aaf13f127862bb8e5493ab07bc04b49c999160cc24dec5d70f5126d61228144936307fc0aa495f89a2257a4cfc4ad0b36182a4c0c4b90e6d259e30780ad0c15253639c85d318bd13de27b84970d521df249ac59d0c1612cc35886e5121a1c5c3d1493195a2141c2ef85369227174c60148f38ba61e8a469c53b03fe185215dc75305750ba63a98bd281b3124c06c418d87da0ba2020c041031913de29a84f6910307ec44045ad8f5e16b224bc535092d19963db866490e7022443947c98a7232123e1c7bd11a517962f287c28f8f17943e3453d8bca14f22a1c5e50a8508162f28204840f179410345b18bca16c22a0c5e50a81184e2f287c88977179425d44bf8bca12fa2f0c5e50bc1177e2f285de8053184c014460d8c1a00a2308c6110051183e30780288c17182c01446158c2a00a20fec1fd00510806100802883d307a401441ed83da00a20f7c1ef005117362e680288b27164c01445918b2200a2303c6070051163e2c780288c03180401441ff83fe00a22fcc5f9005114a629480288a6314c4014452f8a5e00a229dc53b0051180e30180288bef17dc01445fd8bfa00a2304c609005112be2578028897312e401445fb8bf600a225ac4b5005112ce25980288beb17d401445f38be600a22eac5d50051175e2eb80288ba3174401445cf8b9e00a22e9c5d3005112b625680288b37166c01445a18b4200a2255c4ab00511ed63da80288b3f167c01441f583ea00a20fbc1f7005116962d280288be317c401447c18f8200a22ffc5ff005114de29b80288b3b167401447bb8f7600a23dcc7b9005107e60fc80288a6b14d401448d38f5e1eec5ed44978e3a1d6c3ae84f6892726f402284930c3226d433489bc8927124c24b864e915f2514555487f86c20d7c45046598022002408742898e123322014c02911a623cc1cd8913051200a463988f2864f0bac16f809683130c740918b5e805300a40c489348593217412c8b31154100a645782c90cb223cc4b3802906be244c11f8311094e021c02e894713c227242c2876f0e9a0e0c4a6418993ca2b9c4cf8659115e23cc16489b1130221fc0e989e90e8e2b1c4e4838f12261dbc5808cc5128a161c5aa80450c322544193823313aa18c41818ad3065639140c4820f15160df44a64327915e196416488f313622b9c4cf8ac713920e3c48989450e8e21fc30c8a7b12a20c9c1168e4513a91966479893106aa289432c48af915e23cc1b0836312260e3c4b34a25871e244a510c12315b528563998105066127ce59482b4812b0c7404a49178a2e1592479c917115e23cc1b1896692c310ec69848f392c20b24479869f1269279e18a8237066125864b089e7122527863998e110661245e4f28ba913ca19b416489611226245c08289c901fa234c2c280cf167e267a48bc8f30592245c4f0869f13e527fe399884f0a090a660fd829893e7258448982c913e61db4164874d129a0e14469858513920b243a6894d06261bec3998d61066127de11489a293eb186402249f38ee60b224f3c2c90eda1d341bd894c93c714b423249c186222a8462c885d0c0a28840a849b9862219824b0cd8b11e6279416485db175123a616086c891af339404b488d8b0a353a3a8c52d18510ff60b487a28593223432c83fd12260b2446b8b07111a048c014873b1b310b2646b83fd1226279c39682c9066204144e4888d12ce04ec3a887d113d2033c4f28c390cd2278433689e707fa244c3968ac5133d0b261fe891311ae279c3968145111a1c6438f8311062a23a402c802913ca30e41648045044a09d440486e919a9235e4468d0912cd22364f383fd0726244a1fec9e7111a0d7c4b3896107fa1d742ca88d713c223cc11785950eba1cac4f28c33135b1df434a89a3960a011246bc96713ca30cc622481395fe1e9a1fec3fd06c222ba27bc72b102635aa1fec96106be279c44688f311ae104c1fe8d7113c208bc4f28a7b008913ce43585b487fb235c4d18967137230cc27f84f709e61dec3ad872b135a37744e088b302ae21741fe812304b20a1c4358274935b13cc27b84ff0c4619ac58688170e4e394c4d649c189e613dc27f8ddd116621741fb83fd04b20b5436789e493731d6c23189670e5627024d6cb1d1c9a279458e82f5147e278c37c48d791e6)) (q (ReplayFast.packedGroup 6 0x1c241f0c7a30f4e1cfc1f082d31cad325e2d085911579323e25a8614991706f404b4c858e561ca400f4c7d8c22183c259853e98f7178c3084c6f8a6a12cc30a4c6788c212b430881cb0bc5284629b859d14212ffe29d8bfe96470d545914ad78a0a2b5c38481b29843387444f4b2398de31ec5978c6716460ef41db8c2098f72c8c1de83b718e731cc1bd8d3498e731f449e4c6f98ce246c59183b712060ef44808b2f06fe22f2171c2e310b9027e04f85ea83bb17a42f681dd0b1931a62c685ea98cf0d5459183b7077a319c61b890098cf30dc620c38112052c8e620835906aa240c6378b2312020e0448d4c63808a2462626c0630a72056a620c35918de2c8c6108c37870e0e4c49e4c2192de0dec4aa4c1d93f20e7c48c409f813e17a2600c7c103fe10025fcc8970a6e20425f6c0f9021a117a5f1c6ed0ef92f76119803c92c309744b04bc9865a24725bdc4b303ea14ec30a4b3380c626a2589c733000e004407c88690a1214d421648438e8218145e48842948f1f04589432d865a291c196838f11fa27ec5bd832d06f6282c4ab432d92e20cb41b188b8965b30bc4fe4a47872627f2485c4350c32106457b8bad1a2a193c04e81b5057e2bf4420489381fa291a405c80b025621cc4cc463990e6025a196c32d1659142e35086990a150cb619689d3166627c44ca88930832242c4fe872d0fa20e741cf88fd11ba007434a86a10d3227ec27185670af21eec3be401d883218cc430863918c61c0430e801d01ae139c3eb85710b062a1a485c32d13a62ccc4f88419175e161446e839b0f0223f2277c2bf1081138e27384ef098a131c07184e30a1708ac50b432d8a1608fc47e8cf1065a08a40828b3313e2265448588110ea2048c29b853913be19844d48619086a2e6468a864f160a0afc350867317b720746ff490b9276242c2858733020a213c599839306f60e444fe895711ba1d345a989a900c61ccc082884f1666142c1c989fd072223741bd89570e9a2d4c4d4853902b62e140ff4b53887a02d45c285368a171ccc08281071276142c4fe83931215142e5a98b3313e2041439983310626255c3a6884f028a0c544168ca100b2041c30c80470a16104c5ec8b8511ba0e6c47e869f0c652f6629b85050056056c2fa88328a17041439983310626255c3a68145062a20b44ba850b007214dc0d18b8511b92f4e5a68044979b03c409189c0974b048c0778dd302e6025a4e2cba5138926d639889b4978303ec077882c976f03942774ba98e5616743be4ba586360c744164b6190121be2586ca511c3507de0fb809694a329444e74aab8e8e1dbc5c285670972311c308412d87a204b41a24a518cd2150a523c1f502b526f636a83f51379150e4e78543008921de2c885a112b5204e0f785d500511c161888db281430b1416180a118f5150e4e78e311396150c4b18b6111de1c1434f837b16191c162a18b1712c5150e2a185dd86b224b22a1c705138e272c5b088ef0a861a7c55b876d0ee6274c3a2874d12920f74584857f1cd1150e43b89630e0a271c3a0843d008e273c4e88a631556274c50285dd073e0e1c46788130efa159c2a18a0f18be31c44ad847d09120d8c45582f7148e041c601814d177d283e2db8a510ba5150e3a085910aae135c50785270256150a409c741141a1dec2ec84d70aca31c44094aab90ee2d544b148778e0a271c4e78877174a274a43bc31115d204c436a8b9f06f60e4c1c8894913a2233c3a68b850ba6080433288428e0b2aac5d4831113962d8447789d30e7610d421e861910ee34541268bf906960d1c4a48113075a1cfc3278e410a26026415f87050dfa0db41b581b104fa21025d4cba9174a0d8c4b14ba593962d845d288ee9753272c5b088ef003e2ea2555c9cb16c223bc55589d316aa2ea64b18ba5956e2c5a555caab14592e3e118841b0c6d2aae126892d1396273c5b088ef06b20d6c4b188ab05ea2c5c1bd869f07222524467874d170a07fc200873700ba2acc13a4a2d9a2a272a19ac619155633042474329875a0fdc1fa815902b6044c1978329066907960f28a2c9707058c0b28a1696c32d841ce89d096c30e3c4b189cf008a273c1cd88cf070625245c783110e9a2d8434a8363047e2e945c288ab062212e42538b82974b0bb445586690df2272c00f86c30c32274c253805d176e09d25c7c92d071e35425c5c5d30a392e0e17d89d296c30e0c4a4839d14162742579c635160a185c57946dd8dba1be25afc1ef0402025a5aac363003d2cd62e6860a96630c846224a0d8d662832565c43b15952c5e1c989d0962b12e40144b13897218244834b0f89721be2586ca0b12912c2639c85d30f4d172e41e85ca960f16442d08452960704ac0ff81590d1e017c302809295ff041439980b502b636a42854afb8ac61782579c31108761c9a1fec47f07f92b9e029881515052b961af8cee95bb2ad450885a89597048c64148af8112012c37c4493892622ba4f5c49313d5222624988889557124c6e14aa78926391222dc49308b5139624984e48d37124c34d4a178926285a410c49310412a962498cbc9073124c41c47e989261fa254bc49319852a462498ce6880f124c2034a898926308252dc49314b5162624985888fab124c3ea481d89262072543c49317051fae24987ea8fcf124c3f347e389261f8a041c4930105) (ReplayFast.packedGroup 6 0x1ab41fa88f6867701bc164826304c2096412b8121067601640a883bb824e0cf458e80968677143419d82c904c601bc1308e230686269409182f518b2241a19dc2c904c601bc13089fb05ea18a420082570c0a0cf402e8c5902b214f4090c10302410b8e1cc8dcc85930b8c164417782ee1002131c06f0426129c1e98b1c82ef3374356406f84c2084c037826304b221741fd808502ee0cec1dd89de87f704ac6d6884287771edc65c89da867705dc037826304b20c7c067885d04ae084c1fd83ff02460cec41489a902061ee43d9899b155e269a19dc06f04c6096418f821310ba05dc1fd83ff0282049c04b812304c2143412b866d06761ee43d983bb002e040466489ce86771434042882d02060cea1ffcae9166605621fdc26100de098c12c885d049a18ec0898d9082ef0984131824d07f60ffc089863b04c609641ff806f063e048c12b84fd020605da27ec46b08d2117c414866d157905de037826304b20c7c1ff8141024e217404b812304c20fec28680850efe095c126817713362144336833b806a115c19d84b482ef048c08980cf0276318457c846716ba16dc61985670c1a12d4414864101f605da1ffc06f04c6096442e8d9087f701bc131825910ba3644037826304b20c7c42e82570246049c09586ad012e211c016898b0de6276a18fc85d053222440aa426380de084c130813b06660fec58582c904ea018c02c805d094e181437083450e2a044c09181270282025c1ff831f04c6211c113828111e22adc44189d684c70ccc130821316160fec13a806300b2017425386050dc21c541a2811302460b240a08709024e025c09d806f07fe0c7c38b82631052089c14088eb156e2982131c7470ed20984711876f0f82159c1318505139d0c7e15b89df132a26a4416843504120c7c113895705021d3447e8c610ede14541298a0b0a8e201434d43ff87da2cb438483310e2e0d3467c891107321ef461989d90eee236402485051466271c2098579176d0d361a689a70f7a26921a6c34d1c461f044fc434d9c4630ca0bbca411be9048602380bd02ed01be422821307fe0fe4049812100c614e429d84550cda09d412b833b094e2ba43d98bbf024601bc1a689da80df01bc00b434d939e0a4c51289f8867717941c9839913b6273c149c8d91bd62462090c21307f2024c1ff812109ba14f43dc8c0118662694131c09313f227ec5d3858513b6098421a8bad11b2044c5508349153a34bc38b8ba5002d048610983f901260ffc13088450276098c0908123024e052413a824d04b2095c62a8049012e2e7c3de86f3177e0d0c03780710c820a4c19d89a113522adc475433b9a2a388c4f8429396b2277a090c26304260fe404983ff069a048429e8c0118660cea090c21315d20fe454e809304c214dc090810302ef03cc1a141218a6e0fe41a2821306921c5c3848ae9153a2a8404983ff04c221144e0815118b2013402c8343024227643de85090826330c4d24121812e04845d283a902ee14242168e0508c60a4a0bbcba5012e05dc526846313e50d3610987770dd60cea1a1c8471052388c4164177974a03340bb85b084c7084c1fc8093108a19a41a6826306920d1419d8a3304de30cc0a884fd0a79098e1a6866904260fe404983ff108a098409181270292050c13a888704b20d0c4e785370e5e195c45986490e02276438d86230bca098c3d647018aae177a32bc72f0e422192320c11319f2269c31dc43515a61c04289434d8cd2084c1fc809307fe098434a87770c8218ec19d81270292050c13a82590686195c4e785370bca0d3438e87450ec21d8c4c7876d18910d3639387ad09a6177a19dcae90bca14dc4e742138e461c4418e8319063625841a6827505920cec19b840102b205444e282130cd2192434a877712ea335c3b6874d19be25224bac7770d2a25d43dc80cf13f22c044f28bc111b927962c28b3a92eb1ddc4f2421384c2315418883190636335406782fd04262abc4ba866d0f7a27bc48d89a71b9a2d1c46d497584c201242f28397073224641958975045e23e24bac97511a9084e188826106320c6c66a831d0426335c3de80490a72273a66bc9d10206231a62acc010a760122109cdd70426040c62a89d28427084c4a04cd584c21edc3dc87b30092001429c8cc91292375c4678b8713a133260678aaf1b9a277448d8deb11b50d3638c826d0699271601a881692eb001429d8deb13ad258638c896104d60d324b0c311063a0c6c02c884900ba181418c894100c620a41308719059210044b087c3173e300446389c51c461d34423876f12a215dc4284961863a0c6c6f1464d922a2a8c4a74261808a11dc130462984ea0b2402e890684c3269421d825d12c219344a9826113b625d432e862906960eb41e9805d024627ec13a8753182a35f43c489190d860c04321861704361c1c20884c30066273c29b829892eb2694130865f13da276c326825d0e221c94188831d0636246400b805904ea08a44358033048223e436c89f91992273c05a8975108a276419c8150999333641cc88d884c30974585812b153e3324188831b0cbe2a8413089cf1232005c4f6868f1a5e14c45a388d899932c2c09582611b6d330e70589da971714a4268873917151c863978247084e1c8265ec1fd0fa307b404b432186c613743e88321003d32de14a83a29933))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c4209886b102e11442108217046a0a4c0be83d31c7905f60c8800504c201bc114833f03f621740d6860515420b54361816d08da05f453d89f113ae253c3a98c76867f14e4408826100de08a462680cf01fe01fc440860502ee1794164c38114f632945518914852709840ff829319ba22cc07f86150c1a01fc3dc85e3110211b4302809702da0b52135ca73035d098e04280370066273c29c87c905260a6422b847d097d06be037826904e2098413181af04d60b241238033005e01240f281d30256274c4e38e2303fe30040ad8605148e2efa164c06f04d209c41308851043208d411c8b0b11de272c02489c703a6274c7118ab703fe30043e089d10c0a0e6425c8657110109ae130831d02462a7c550834515d2271c42e89d302b2388c09089ce835f098c13582c9067e06bc41681d3002d0dae39d83d303a628a420085df03fd06be1308047017a09ac1fd806f07da0ccc1048235047208dc02481d311fa27c448e83bb06d606bc4ab436b80de08e41348271078e34c454e84010e121c5c422813f1a0506be1808619086a345432782bf04a62004407883d0d921d5413e836b151606bc1e243fb80de098442389df0472074c024433f859209ac1308047017a098c0378229067e21ec4be88470fe224441048235047223c44eb8ab70c3227741c0839912962344180875307f60aec1e0832b14f62c1411980d5082e1a644c38a271a2e146a1fdc53707f50cfe3bf826b04c2011c05e806f04e20cfc0ff85370526337407f83fb08d2178c00b840983fe30043e08b150c090fee0ff806f04e2098411a8239009230043e0860509720fd65e38614867f388c13042c984c2011c05e826300de090c1238033009207940e9829305922444711891c85930984023811300de091c02481d3048200cc01b80bd04d20b244ef89f111fa0eec19f89c3108a0fdc05a82890e220d1a1ddcb5b0bb627f219fc26103a601bc12389f10c3210d412088fd132a00bc00c8271027610041d68605078e02644c5895709420c041798339067e1d541a6c27d06d50cfe21a8a830fba00f42234339882e38ba179c4c90a250b8e63084ef194d0b26130806f048e01241208033006e006402380bd04e208a409d8e2310f6275c4788619156e33e453d8b050e560e043de8775082e1a5434c894b0efa0c043a98e7d139a0cac05d80b5130e21145b6878a852707fc29b815a84c701bc4cd826b052620a4121824704c50a4e0378239046e098e131890884d7048c07981e484c7098402380bd133a01bc13889a10092074c4d482630e121c5c13581e5016a0d04422853708020d3455b8747170a28d2135c229019e00cc0798829046a23ac55b89a707022a8c4a1426384c201240e989a9008e02f44ce806f04d208a4698894306020254131826b10522cac1d6860504fe05ac14c427f982a14da135c06f04d234c44a1830104c201240e989a9134225cc4368271003200cc12088eb156e269c39587bd073223241358347075a181404c89ea84d701bc3928339016a2114200426380de2aa40f280331051084e55089b283cb2a8442e815082c309cc03741218c0a0bcc0378aa110ba04840a880330f82291c5df82af033a195a090c06f04ce0174302834480df01bc0908161000a26920b0c06f02c2276a090c06f02c204844ed416581e6040c423412184c2048403782c9077609ac0a880cf02b20fec12b821312a21d042988093075a273c55782e3087a011c0f288d8824301bc13189fa80df058416483bb04d60544067815900de098c13082f508020f1c334812113be0cb448e895713e22544298830113a62abc4fe832b072e30b2090c26104c601bc16483fb04ae0eec135815902a20bd43368401078e19a4023833f075a033c13f812102ca14f44cd8aaf05c60794464427f84c601bc16483fb04ae0eec135815902a2058417a84010c0a0eb42988a471b962efc468802d0c922aac03f839713b9059602380cf024214f40b289cb155e0b8c46a81e58af2380427441658c3238045bb8a51129239f4487416185920eec1fd824d04c60984149833b02c226a44fd8d15166d05860b2806f05920fec1dd8293067618a41e381e512a605844d241e582ca09ac03782c904c2098c1fd83bb02a20564149833b0c520fd430283ad0a1a09345238bbf005a07943248d1500fe23241cb8aab134d079633481650d8223520b2c06f05920fec1dd826b02a20564149862907ea181412b82591a5e06740778881148e005a0b0c3fb049a098468a8bf30ea609841fd824d07760b24135806f02a20a4c3148641019e34543028099075a0fb409d8ad30e061024310861f0d822bd41b6816502c20aec44587e30fa6316c40387fd0b06079413f46c184d601bc164826307f60eec0a88159052618a41fa8605075a1434523866915562efc4f7802d072e195e03f86498912319a320c26b059209841fd83bb02b20a4c19d8537049a266c4e78669145918a6136840084d70fec164806f00ba09ac483433b80c614ec0ac429387760fec12b806f0592098c19d806302b2054429c862908020bd44fd89cf0d8227e41718393052518a61d683c70cda0ffe4fd8c1512a50cee28683bb05920cec1ff860500ba14f40ac43ff87760fec164806f163a10046bd826b0a7a337219dc33b07f50eee1fd825900de0eea1fdc06f0c52) (ReplayFast.packedGroup 6 0x2c419e8b290de6351a0b2c9db02ca23c407b81ad03a62444188839b073a129c46889dd00ba015c4238123144203c40a8894b170e07f202bc10100ad06b611a808482cb276c336899d008a07944eb823904c605944e38d3d0452084a0b2c0f70e7607944eb89db008a19b411c809504c6211c0b281ac84c703dc39d8095000a259404282618fe237ca0d6c121035908e64ce800512ca095c1348213138e05946f982198e66041a109c0f7000a25941998b4d1a7a1a7c11789dd1cc224443ac8145020e084c33a405780e2015a103c20701ed084e0808df283cb03dc39d81e500220c6c12b823902c235d44ed41e5800a25940f28847136a37ca103cdcb1d0107960bb81ad83a6244207bc00512ca37cc07b88d113be0e6c0d6839f11e2275c55b89dc81ef00144b289df0276074c4888311035a007c4eb81050e6620441988537045208fc3f881df11e2048c53b80f70cc205744a5875307660dbc14d83f2835b00144b28731077e04140d641d3800a0d7c4b240f7800a259456d86cb03a6059454e83db012e0174439815901ee14da0e9c6cb03a614dc0ab815500ba1f420e9c00512ca03de07b88d115b6277c1b3835f12221fcc64a40f78d9603dc07f8dd31a5e025c24d8846835f095c18d8d29050a1c543848717044e08e46ee41ad94d6271a0bec5311225058602c805d02c2211a0bac31d1616136412c8ba480df0c74365806f012e03341ed814f8e2e0d22037c1750d96025a02dc05b063a00144ae813b00de017425389a902fa24244da801f12a220444ce814f0a6e26fc70f417d800a0d7c4ae406f80b60c74002895d149e04ec037801f1352129c4cd8123008e0d7c4848cd301e2054474081cf03fa232429e857916e631c2037c05b149e2684091831d000a25740798a7702a2055c0dc853706be242439981950662081c114887300de29ec51089a708262b440bf417782021cc42b0416d85be232a0b0c31b094d016e02d89a482431ccc2b0405b800a257402d8e08810b0c6c62182f7094d016e53a866900b60c445308619000a257409d8085020a040400f8829065a095c39d8d74810b0c44002895d02760cc4384870b0e661cb46ba899b003e269c126832d094e01bc089812b067a267457c88190ca101be6e9815115b623240fe8b871285016e188800512ba04ec02e8273094e26a450a801e800b0584037826104d606b402d800502561d045858a9f008e0794109834515521c9429380330a620f4c23485e080b709ac0d686ad02fa01bc09082130226048c0bb81af00b6033c0198469108e130c2338b71105a231c3d9836a80b706bc0be81770242084c091806f02b607cc02d8245048e21244238deb107d016e090815b03e606bc0be81770426048c089826100de08a4042866d03a60d0c121805a810b048414c815b03e6073c18f806f0426048c0d7886b02fa05dc130808504d606b4356804908ae128425f846108c6117c120816d06d61ecc2f785790aee236a0b6c3cf02da0b5414885ef070215e414941af82ee0484130808504d606b4356817d09ba01bc0048217043208e40d7866d04c60c7c14c83cf19fe0b540b68463086212fc22b426384d606b435681af0cda01bc11c823502fa05dc0908213022608a409f83fb07a627ec23389da835f01bc11c82610092074c11b817d02ee04841098123022608a40d7815b03e6016e02d891113be23444eb899d01ca098c20c82c880b70cfc711805a867f119c4d441af846e08e426e8229019e2f0c55783991b8a27ba0bbc12104d606b4356806f04c207fc0d7823902ee01240e9840918021f042f185570c0a12e430a417780de04840ff815b0426048c0be84dd035e08dc5e1866d02ee0cfc4ed417783fe056c0bb86050342323a19fc17d098619b403781ff02b6084c09184dd046e2f0c1bf8239019e098411487b90c9a18644fd89191cfa254a0d7c06f024207fc0ad80330426048c130817d0452211c0d788351a7a13f20d7c17d00de00cc091811304c219ac5e58828824306bc1358121067e048c1a283c703ca033c5e683c4835f048419f831d02462ba4135834502fa13740d74121908a09ac0d686ad02fa137403782610012086411a8239046e086c1ff866d03a614f462a8a4702421f043028341177e192403f839903461cd430888ed0bc50ffe0378239046a211413581ad0d5a05f41308229009214ec1fd83ad07a60f1c1ff89da87f70d14200811308410cfe422826b035a1ab40be84dd04c201bc114833f048e00cc12081e502260fec3028c55080214f4336842191f2276c4f686d908ce2d6c4fc43fb848e00bc22a853d077712e4024433f908e09ac0be8261067e044c5d6843509f90cfe4238345075a0f4c1e3882d128230540908016805f00bc4c541af835e19b429e42939bbe2372135c26900dd098e2bc8ba71bd627720d7c531024106b61e888f682fb0984037827104d206bc002866d010a098c1358539032205f422b8293035a0cfc00b8299019e20441dd83c7078b01bc11489191546254a1ddcb1d165617943bc8b80867f181425f845f08fa2e04595429384c20014042853908ae06440ff84b5095618140bb860317022cac1a3846b08d21c4423741ad87a61cec1a28b2b068e049c235846908be103c388836b08de141c3d980ff0b6105f60c885390cd619b4002806f04d2)) (q (ReplayFast.packedGroup 6 0x6408181570a72242431d817702c6000c3108ad282ef2b4c08ec7030df60db2059c0f104ae052c39f80f703be060c02e809915b624041f2803104ba0cdc12683ad10ae04ec19980b301e629dc0c8815d02fe24242ae863b02ee170408e87f50fce0fcc15c81e586d21bfc1b7417788c203cc3bf8919146e246c56887af192208e20a5c0f1066e09640028175040e03c412b8259109205dc02c810307b618e40a840f1806203c41ec83e3029503c6078800503ca212418e80950e7605d4103c0f314ee070c04b83e910e626fa0f2c0311552196c39d8175123a05dc1ed809700ba21cc0ac85391c4624220bbc031029731ac48e40f1806203c439d8adb0e7e0f941a587110e3e1c946b1850d02960596536853c829700246968d6300b2001c2868539020624240a8874304ea091c43589150a12159c38089191caa011448d84350c32193c3d78c9c81e3358c02c83ad006205d448e810302a206f4439809707b209fc4804031806204ac3a0814b0a6603c4023825d19060114077816186be2462078c031029614b40bb8079063a2a7c12c816101e203bc0b2835f02eb243c535891c82cb05dc0188079063a2a7c12c816101e205d4095874102ca149c0a5852d01de1e4c1af8b0d03ca22f20bbc079006204ac3a081650a4e072c0a5852d012603bc554817710a211a40f285e1107e1cfc6e980fd1ba905de018812b040e34bc0bb4207806204ac3a08059029614b403c80ef027609641f182c5190609d4123801f16d105de018812b0e820594293814b0a5a024c03c80ef000a081c70d831102ee09ac2a187930f8d081e07781e51c0600c409580ef14d6237456d88c101260c4413587d911b50796049857901de0d7c0188a6b02561d040b2852703ca283c48e41e5941e0cb20b2c031029614b4392870f09b21d040958aa90e3a1ec469c8b0b04b234bc12e84c10a66024c077805b06be243c45e857909ce1064714414b80621d040958aa902ca052c5a48e7b081d052e0b28031040e2c2c12e895103ca1d04095899903e230a40a58079012603bc5548047081a334c1098bb082cb00c41038b0b04ba30a412680ef020205946018433008e19ac32986191c69059603c81e50062081c6148101161609744a88741025626640f881bd012603bc2db82611692135c0b285e084c301e40f28031040e30a40a58101161609744a88741025626640f8809301de011c109c5b70e82202c0b2c79302ca2c32103c079006204ac19b8d6307e1079603c803102560564013806300ba0fc4585825904ba079404b409380f200c43a0812b0a62024c1f88b0b04b209740e98999012e0cec0f2c1cb008e300a0e9c05d03fa0562049c0310a6201e43a0812b004e358c0fe8337133101e601887410256024c39280790a620fc429080270baa07f46bd4079806204ac322834504b20934049874100f212740778aa903a6186432984331a3616dc0f28a53040e212469788bc840f0d7c07741e5806204ac32280ef093a254470d41d383a600c424e8e3701dd074e07780310256191424e8951068a0964049874100f22aa40238d1b0b6e386c0b28d2f1ba905965298e0281df07940028031042614c40e9874102562aa407788670206258c0b28903040e257407d8b471185084e00280310e8204ac55480ef10ce081c0e9810312c603ec4618059019e05641098d63037a096412e8097008e07f45a485791abd084e09580930c8a1c940238b48840f001454d40ef806200143a08a9f049a097407785331bca39ea077c0050062059448181d301e6258c07788c3153e097426c895d008e2d242988b4703cb00145d141d38e8204ac554800503a6219c18e8a9f00f230a412c825d0a66011c0b041d3800a059448188630e8204ac00c805902a2055c29885330a5a25744b181d30112024412c89991af60bf416282750452091c4b4841917d60cac3c684e483a700146c08005025634bc46181e506321c9402c81570a5a258c0b2890301ca14cc0a88741008e149c0df86d1012e029410381d30689081e43983371a5a287a0f2c005025601640ab852d12c6059448180e50a6605443a08b0b012626643a18873014a2b6c0e9cba1127a0c044b4832b045208bc01c88e5042610a20b2c74102562aa400283110cc2320c5768def12a2096461489630a6214cc023895d02c2219c0bb826b12d235bc4b74161985214c409584d9174a033463881c30ac62bec56d817e81ef22f40b78dd2806303dc39d800512ca00c4008831b04ae05844ed82611ae900c60b280f70e7600c404a816110d6276c0d6c2750e760bdc6ba86e90dea1cfc38f87a4806300144b28031062237ca018c165040e102c018803501ee06b414a81e5000a129c709826d03a6244409089c7085211ec142826b131607c41d3428582ca104c1b387f313ba0e1467588d084d71cb469c420782ca079407b8007063a048c5108207094e2b0c02e823908c205fc1318e13085d098e0798a76835b05940f280f70e7623c40d6831d14420254253805d05d608e413482128473001c21681910861084e231848300ee27ca0d6c16510d6102c47880f702c2276c0b28031006a104c0f289d701ee00144b282ed008a09d430c824d0ca218cc3618695035a23441af8911073a08641c189dd138e2f144a541ad85da0ad413a816d0e7621bc44a8d2f0712) (ReplayFast.packedGroup 6 0xc410d80f19c4603c2047c08f197505b6188841d017b0974565408f8e761ccc18880bd113204140b687050662361c0478094817b02f439d8265117604ec0eb82210a82309c39d8733062221544348b3d0ace169c2f58bd10b6e0b8a110c3110e661cec393859d18722ea411088550cc618f42844221862200441108a56817b32ec02380bd14550b8e3ad873306221cec39386890ef21e8a166c7b516110b2629c881085732a4c46f88eb14d2137418888e50062143453588fd057233fc253872d04d6017416481451056021447c42c99b0e0cbc66981230a7a32f40a842b994d223ec01888530572242c65d42b991ea27a439881071462033c4f288ba85370974313422386c2088a08dcc611732194c08d8a7e853316543ae84d312190a4e2ca8b10852316744864223800a226210ec77b0eb611b423f8525096e16bc3d181cb0756088c00884bd043a189c28c87010b3a136a144c53713610a160fa85370b3e183a130c36d0a9a1dc211cc7b90471091e3e0823996be1002109c7250e2e13542688e790691081e61981af13aa10020e0c3990eee10040dd8e79040a05ec2e68564835f08046198400834f17fc3008400834b24ac6718504833f0d142008e790402001c008824b19e9064620081f9075105de31586910e4d023e26a826506221ccc39d8759070e1c9c047846d0d1205fc504833d025e33f472587ac82e707042b24037806e16d20b7cad1157105b639683be8213173c2c8861081e314dc508859d10d6140a038c41314f501be04b8d9703fa29e40ac8433169501361888ae280731ccc398801e8007000c71380f100de013401c81d2809b03c4043806f064e000c0fe805d1c4e04ec026801f123a1cec48a853b121200e40a88919008a12e408480b0807301740438947064e07f4091803910920974038816d016101be00180f103fa0174043806f1c4e04ec026801f123a1cec018890f0986245448c8045101212e4058866d121210d407b810917220542084c031028600b468a8aa91092093404a40f783fa0174058815b07ea067c30a40f180de389c09d804d003e247439d8003094e1cfc38f87a50f4e175c04b86d3123101be713813b009a007c48e80030f6a2462026ce27122a000c018850d0a6e01bc08180f301fe21240268109024e04fc4a388df01e2318c0b6816f16561cec48e8ab71236167407b861482df05b429b816f05ee24620b7c0b1178e0fd403f860d08c21e4c2f1416d896a0eea0b2c2570636089c6ba82cc81e30424093806f020603cc42482570062143404b80f10876127c31682d30c8503c6026806f020603cc4248109024e251c07f8097000a03c40018e27122a0134037810301e621240848127128e237c18d84a7123a025c55b891b0b3a095c29b87151702104c4d582750586089a084c04d00de040c079884901fe000c29b800503a605640f68097128e1b2c1d140f78f762462026c06f020603cc424831b0412389c48a890500620ccc026806300ba050448484a70cb6247430c84351c421714607864f088a1b1c362841704a62014543406f800614dc037805d01ee025c09381ed02a903de037805900c6000c29b8e2704b2042407b81651092135404a87091bb90596048832704b20c6c11a8281044e381463f410980b2018c29b81f50b3e05542818123089e102c21681a5035e118459340f791be01bc02c8109123a389c48a800301ee052e55b891a8213096439d8cff012a37a207bc0590a6e0014395859d142221940d783a280df000c29b8e27122a00140ab8cdb02b6048c0fa81fd012e01bc424831b128e129c46f891d156e246c395859d0a0a1c5c078cd29074501be001853719b6056c0fe809702ae048c7138915001201bc43582410512140c46f8d290ace1674480891b0e9a353a037c0030a6e336c0ad81fd012e09647138915006214340b6827511be21d440487430db602cc078859d0bea246c0378ab7123903c63e4804915ad02ce39287170dc1029640e841e8007389c01880a5123a16fc00181130a22307c37e89010f160c641d6865d1c4629ba052ca6d00621dfc48a8003024e044c42b8909123201144048d15086a093465385150d8616dc2e0806f0132017417182750ce62aca037c73b0e7e399c2534039824e048c02e8d2d128e2122001c003153a0d1412c8039117a03c4437816f00dd00e6018850d0072029402e80b302ca055a052c0a50167033c01c890f0af22d7401840a5800635ec01c80310c8a0d141268a9d0a1a01bc0df81750e76129c38f831d0f5a2124361805902ae14f43358b6f122901be018850d016500e60188003153a00e4424831d01e60d2439d891d014a01bc63540a580ba21cc0a8403983be00c40018645068a093402c810302a2055c29c890901ee1cec1a4871f021235ec05280391a2a245201cc427048e00e2084c73b006210d40df87ad0d86195207bc0311402191442b8905123a21cc2df8aef1af611cc68b86c70d8a069c52d40f1917a03dc6978109012e212426a8172816705540a880630a79000e078825d04ae00c40a5873f01ee000c48784c30af202cc27388570c3224540bb84150cd624220bbc1df0af2130c2748a0101c6035c53f40b381e20974126803115a629b402d400381e2095c0a5873f01ee017456d890104ba09341d68905006204ec19980b31092))) (q (q (ReplayFast.packedGroup 6 0x18bc34f8ab70ad6165c5ed40b7807a100c30c8435173202dc34f8359160a124c1158801015502de68a8619086a193c15f8b99007a106c20b84190806010c05b82db031e082c58286990faa2a1c66088310fd231a20c7c359010710d432782bf008602ac02088030996020c05fc513036a123a05bcd150c3210d432782bf173200f420d84170832100c02180b70d322c1411583590082132c1b580bf0a2502de40e87d5150e20ec41887e90d9216341f98d19154900f630c80430c6e18cc114822f046208ac34f86990d42063c05b81df03c200f440e87cd099a0cfc19b843517310cfe2b484e6866f0cdc185833f06b222fa19fc33f13a20e7c487433f84f2369c1cf8910807b07840f181df00861f6c6de803d086a11242f3835905420b0419bc0311156226c44b810b04310c2e45b8b1f11350b0667789388543139c26384c5142d077601881939842226a0b3c2c1185502de30c8633031e1a8434c869f0c6e0a841158231045e010c1f9835906c60eb40c9843500f2059c3ff883b066e0c2c05b8579063e1f5441882bd0ca223a45528785094a077215ec2bd04a50cde1d983af04a634da0b3c6190c6e18cc34f82a106b20fcc1d6823104560d8c0c9843500f2063c3508699053a08bc021881d0f9a0c7c1858757061e059c1b8431f8ada02da03ccca300f224e2185c36315ca0a96152807911350a961c38df0832702ac6de87df1005063e34f86950c321014201898d132218dc221822f05422414396818f0ace179c52e838707e60cb41d9893e831f18642018637045e241434f8991016e0e7c46240b79a321a6430c804303be17bc2f580b7080a100c6df8c0f0c6e0afc15083f3036e1e1442040b78d421a6430c804305fa10fc31b8231054a063c0c98553016e142a17ec6190086303c32782bf18161b24420883b0b7a207215cc6a10d32106462884e283ef1cec39c892e83031d4c1b6827b170505c60f481f6811f05c40c0839912ba0e6439585ab073e240c15c808f05121df41cc839f12061cac2d5887f0a722a3c5dd408f87320e7c04742b981fe21fa144c72b0e3a1d6c3ae88710a11023e0478902850b2f5c692889a82e305c40c0c39912c505c61cc8171073e240a0b8c72b0b5610f44b687c3067e0e344b4835510fe248407f8031030201147118971140a16b452e8e81177634542698ad102e209342168809001213ca0c0c0ff0e5616ac14281f50a6e28440c08de70ff100ee284803b0a05096e12d8274811f1f0c4b6403b89a2150200dc30b003623bc01d808f11f501be18383bd0ea60db4611885e80370bf446f801b007623ea00dc06f11c61d3400d82fd11be0ae44728b8518ad01be17e88df05720dec472401b91f22a4c4758289152601bc00d88ea80df01bc25c82fd11be0ae4472803b11f6159c2f98ba711fa1cdc6aa4289863e006a037c06f11c20bf446f8a93066e0ae447287c10e6601bc082853703fe0a2401481c907b2141c57f86470f7d0f6626a84d102710f163998423021a141a0e2c563038a177a1ddc4d10a5214121d1c7b512990dae33c867686d3041462643438d2e1dac34e8a86803701bc470801b066f0d6c44c43358e22324a00dc8f905fa237c00d803b80de23841c9835911c9006e03788e106aa237c0828733007623d447d833711e201bc47088e710a60d0c02286191a2a10d4128824f0c9e213c28484130c6e18cc222809d15fa1a7400d833486870414399843d068500ee47d843d066e23c439782fd11be04141b488fd00760dac471874d074614dc3da85050a062a3c2608717084a2f4462f85b7091d0e8e21a862f11ce2e6422d436b820a1cbc317831313d20cc21b4c1050e5e01bc4708b23068714dc31f433f8f862cc219dc1fb05f202c219bc06f11c21344296833b0a0a1ccc19b433b80de2384082833786aa237a18fc59b0b1e2f42047c08f0617237c17ec06f17d10bae3a4874b1505023e04788e5057301bc1ac88e0811f023c2c28be706f63952111c30b18c9023e1c888ba80df0ae4047822311be1aec1bd839311c62f1447d405f898614ec044805f00de288c0ad42e38622289417142b9811e0fb454288f9011e088c46f88ef072623ec1bd88e30e9a1dbc2b3839111762e1c18882b90cba001439982470112024455088430cd204d460d88f519f6086420989aa85c733fc12342b9811e088c46f839111760f4c1e3860511fa238c1d687530f1616dc1c983f707f223ec3b78b870ace184425c88f884731ab411c427f8f6e19945af861084bb1edc3b08ce08447088c047421b849a2dbc12e40ab8c9e194c15f8252811f023c1af88e4811f239451588e5011e23ec54988eb11be0ae447787330622041419880ab11fa09941d38a211b0d02ae47788df062204143998331015627a20ebcb2f0a6d02ae3a388ef11be0c44082875111e21ccc198822911ce18bc3b780ab0b2e075c59288e30766307c5cb85c50b11075e317873306220414198874716a605b638e80f0811f0ae447788df11ca023c3ac875f11fa238c1d983631132204413f8030811f237c15c88ef011e03c626884d50e2e1ccc188884d066204145b38854811f239446f82b911de2a4c475808f11fa05b421d874111e228ac3998311020a0cc411b80f082db239446f82b911de2a4c04788fd11d61ccc188872714be2264082816d0662) (ReplayFast.packedGroup 6 0x9744508069175222ac20c831f1a8101a612e88a10eb2011439d86b50d521acc00d8da50b9e16443d186c30dca18440e78069066f10d45ba431f8e5a0e7452e801b0b22168405c8da5074622b212ec759008a1cec1e9898904ba0f0c361831f1b4a17645f088ad171210d45ba88b0863f1acc1828399112e0e4c44d80dd07020e5c44f801b060219a42cc88b085af16846d242938962006a0e8c1d1116e020c18f8b5683a31d1c04183ed10fe226c14981d100350a4e1cd8b85112d020e1dc877f07da020c00d887f06b2226c44e8039047e0c441c18331021a03e46e88257116a0bb413a866d00ca022404383e9068a2cac3a081348107020c45b81d1956e2d5a041c0830b16074435988b483a3020c3af889f07720ecc3a287890d861e2c2db858b0b3a22d43dd84ad0df2184416b8b5081070ee42ce8083140e22c20b7c7bb1889020e6ad88b50c3218bc1dc859d190a13741f688a30f762ea434a86a90d6a1acc58286330036114c010822b082635b4269816f0526226c0858535016e0e1c44b88a7113e2b4c1d9806f03a2020a18fc3ed10fe226c1ce801b116a19b40228001114d0c2e39585350b3a347a0a4c3090e160ff43b48c4b0e56243c38487a70f461b0c387873705f226243368909008e18643bf8857121624443288d3d0a3a149c12682291a4a09d40a4889a8613240c001c36311360d6400188fe860b1cac2d38a5c85fb16141c888d485df14c40ff84d115fd0b6e2c982a685b312cc46942c5802a002c009840c85830d8c45842bd893e1042155c36311590a9e15385a10b450a9e62485a511990a960ff87b908010a8e1ac8902853f12cc3da860a852f0c1c1de8af4847312cc59a84f684231cac2ce8cad0e72174c61c8a3b0896182a107c43518f22bda069c0d30b0220e2105c5d70471078e177801a83c3175c3ca86dc83bb1cfc3d341d58d5235fa0dbc5a7135d06c61be801a831f0e2c00d418b858a1e9204fc09f1aa612420b3c3970035057e1b08355112e001445f40ed86aa0e4c45e40db9236310448040bf89921c1c2a8848e817318645c786190c6e10d404e8d15086a186432782bf0456000421a86190086193c319844315fa1a8420380bf1041028e5d4875b0eba114c502408186aa24b203cc619008629ac485406980021864034841906c629ac0218b8f1a7a38b45a6822f04560fcc1ac86950d3e1a6435083ad010201e415083211876159c3be872d03ba23fa034c001087a01a2049c529147501a6023862f06b20d7c1b180a300d2024c05bc8ab0a5222b2051c89d125e24b447f84d10a5a1ccc08284651bba2f62034c0470c5e024c05188ab115a226c3a08311043204346e88257009235d4032808900d1028e04988ab115a226c41284d11c8501a61f68093115622b444d874109a2148c10c8a3b026237442e98b2b065a0fa455b836700d102064918093114501a605c809301b500f634c86a11039000601e8403082e02dc0ef806905b20b6c1ac80010102028c22c83af087e0bf2051c6190086146c40087eb106e296c34c8b050456094c68a86510d8a1722040c6190086146c4008417080617ac2f6856d087e296c055869904562c12000c0b703be00042b68c3c800302dc051836306be0d6403482d903be00f420d84170832100c30c80810c9e194421a843f0bde17b42bf81b100021a64582829703ca057a000c81d15061ffc3f78253000208ac07682a2810302dc051806905b2077c01e84170806082c0408435087e17b42e181b117b60d8c1af83590cf219ec1b7815f817200c406d4081807a100c20b806905b2082c05b80a306c60d7c1ac81df0836303c0b38699160a08ac040815f0081059e40e883b0d920f0468880b9006222dc643889a81b7360c44d40b981b624e2051c3ef00d10206115829f04a601040c587ff017202ec1b5881c80d302dc0ef803d0c32010c1f9816700d2303c68a8651087e11041c685ed014606dc3c2833e80d3186405b81df07e6059c1ac803d0836105c201804303aa18c41158253100220144bf80810a3601a405183b50556110453e8a8681030eb41b1835f01020ec40c78079054a036a0eec0031135036e06d891e83ab186405b81df07e6059c1ac803d082e100c0218b050d320c7c40e87ff10760af410782a700d2296c55281b711d217b421f864e816f02dc16080b703aa0b6430c816707e607842ed869f141607741ac8e6d11fd075605b8619061619440ea87ff05821a7c59083590456094a0eac03d0c320c2c327843f0ca202dc20d84170832100c02183b70612200440283db0e0e08443e68305066e2a1c1d781d503c6146a1d7c3af0bdd0cde30c8699066e19fa1edc61907b6207434c867f06be0cde13e8cd1066d0c2630c8043007a100c20c8417016e0c2c327843f076e194420d83090e0e0f6c3f0800106b2094a1dbc7ed076e20743a4874f0b1a17bc2f481d50fd22b221edc54f0a9217a2184c2110612094a1dbc5510a9617a2185c03d0806105c10580b705830d641af8363058200c4185438d876a116430c804307b620041c688410f0a1e0c1db85eb0bda152421f8707181e0844055438d8c3216f41c685eb0bda152c2a4843f0e0e084460743db907a2a2436443b59a3212941d7c5470bd90e360db83b50bda10fc055433f8fd62b2219bc35906c60774160420b852a)) (q (ReplayFast.packedGroup 6 0x24641c989f9071e006c1c689530e9a27e45d5876c871b0d5448c838b07660e3429b83b087670d5448c838b020a0ec61ad88b4875f213c57f438d848a1efa1c5c38d12320d541c543a58a62183a1c6c165139e0e344a943a3956227e21cac953002e23641ca8164873b0d8445a439587260e521cbce470661082e3dc820a871b0e4c00b838d11b10df60b28005116a0c441be438b939e24dc4a9801711b20e340b28005116a0e4c1be420b87a633fc105868a82cb254c00b88d912da0d7c48c816507161cb41cacb8713f10e2e4b68165072a0e5c55d89ed07160d7c48c8311020a204410c8539047e35f44d2801b02460004330439792da005c46c816506be24644e783630af229ac45a89fb06b224dc39d8397020e06246be439786c60e5c45a439592da005c46c816506be24641ca89cf06c615e445a8359126e0efc1cbce4700610e564b6835f123209141ac8937043204141c5c363116905961c589cf12da29ac0b2839485371c8c20e416592da0d8c45a835f123230ec190872d13f6005c46c898d11160d6449b803106221c14143850d04d6129c65e805f134a10dc0b2865f053627b464b8ad90039059649b89fb0622129c02e80310e76222c57b890b041e16dc4f686170f4626d412281650ce90e5600b88d912a60e365e289f887170e2c1c688b4871725b41af89190a6e204455d4017802e22d41c5838d86c625b21c5c391002e22d41bec36112310d9e5d58b00802f005c07e81f386ce246200bc01712da001449b81f306d70d5448c41f3802e0e444b6401795760d7c60e89190736006c00b82451afa27b47408ab713f5005e00b835f12320e6c60e8219020e273c398838513c1005e1af8c1d12320e6c00d80170a6e273c1ac8a6b126e27ec7408d7d020e1cc41c28bab1416254a00bc1f313da0d9c48c89b5048a0e1439887bf0662254c4e78315183a1d3400b8c6d00b2224a0c6c18d003507ce0f9836786be25b40028a3883e707cc0fa815b00ba01643178919067e0e444b68b5506b227ec49b8c53094d0cfe2cf89fe83e718bc0f989cf067e2464399884f0a0e14146ee819b11650cfe0f989cf14720014408816182c225b20f9c1f302b6018c4d2841911160cfc1af896d01b208bc1b2c39500350cfe48c839b003630742bb869f196907ce26e862f03e621bc4b6835f16aa24644fd8abb050f0c4467f40d1848a0c4c19840c1861e058c06880c084ab18ac12a8287044d07ae04881eb10b10c7e205850685af00c4490426592de1d645dd8ba882b304141dd40c382b2030c0ad425d871e006a11ec3a511862dec4ae4239896614ec3dd859d020a31bc3058b3d03da178a10ec6230f76281436686930e520e1c1ce823d05160eac16187a90be6356210dca51121d081e2ce872b09a208e2102c58f1809078638981e083cf10ec03441e180d20e4c5eb889a839f074445041c1873a006a034c8b5038222841cc88970702227c33488b100d222ac1c983971136006c072822f154501a624a8a71038222841c0889f00d222e404188b1066622d417a87bd0732225c0f08099008a020c61287531142212c4518619039e0eb40f3878b0f121b1c3628c110a36296c3ee880d082e0d945ee8448839f020c612884b11460e5c200801b0726073c44d85b3060235b401e82bb0fc5078617a843d0c0a10040228213040a011c71181bb037e149c45641c183a2067e45c8069916a1ebc3368069114d03762e6860e810722d405388b90106228406e87bb16620e4c44d8bd7033e19b40f0419f814e22e404188a105ea0e043dd80dd07260e5c0f7820107ee067c6bd87110e3e1c9418e877d135e070457041e1914e029c45c8083114203741cb87bb07262cc444d8bd703c20bd4308861508020f4402287bb014e22e404188a101ba0e4c44d839700362cc4458822f1a7a35b445586950a5239945d4419f85ea08041fb8b5f108609640cf41e185ea1eec25c84b3148e18142008207008a17ec12c8047033e0526419884281bb029c45c8083114203741c9889a81bb169444b859d01ba22ac2b3866d0cd2229c59f88b0814f1d643dd80a702921aa43668abf0e1a1c243498c5f0f4a0b2c2eb81ad812e20245874149814e1eec0a487090e762e3452e889d1b4a1bb41ac85cf04fe22820a4c7bb0eb2029c0d687a30dc61b9c55f827f0e5a21fc0a441ad8f7616dc2e985cf0bae22b46d286b3060a22ac26180b702d219b424788a6816f12b45b040a78cda229c3dd80a700d22272053c7bb0ace169444b859d1156029c1d188ad0cda229c05b88a10efe212c1a8889b0e5a0e7410e890b115102de1c98bb91135029e2c882d680d322a405388b700d2011412e88a10002006c1af8c34814f01a405383dd07a6227c5c381ad112d029e0348045016e1a7c00d80a7113e2e1c44b8395035b1f64455826510fe226a053c73b008a186405340b78e761864505889f014f0c6468686c30ca209341a340698e76011403488b7014e0c7c3b2889f016e1a5450540b78e760114053831f0ec21d8c6d284ad0e8a01a445b876f0eda1a7c00d81e10ace184430587a90d861b4c5ba8171086a225c2c280b6814f01a445b83dd07a6227c450874d0eda1a541af889b0e7e12e41f2876f0eda159c34f801b0dba1b0c3d0823f0436184405381ac863f1e9458486c3066e22b2034c0450eb2) (ReplayFast.packedGroup 6 0x19b44ce80b70f5207dc4b28737040212e417c86110df21aa415c40b78b9e175c3dd8759007206b46bc86b3016d06b63dd87590bae1aa41f78a5d0e1a1c2434987a5059606b21f7c6a90f76175c10ec5f316c107de3dd875900720ff43d1870903ee0fbc2d282b900be08741a8891087df1d646228d3f14b90ae62c885a11af108763ac87bb0f461c240e083fd007221ec3bf84dd0d522afc10e856713ae0ae45a643db8f761acc2d086f910f22e340c586d08787240c6b3896e85b7060c16d423d847a25b2151c2a311fd0f06085805e87733314668869f17661b643b6858704621bec5738632876f1b5460043b5857200721d9c0cf01fa2d742bc805e854308bc002835506561bfc72d888d070224e2073c62f042213745aa80e712ba18bc26e8b551535039e20c862f09ba2d544318959045e1e3469e887d168618dc34c86a101ce222437d861d0542151c51387871aa6172a1d8c1f500bd030e02e80c31a6503fe07f805e86cb0d9402f40dd8b220372196c66d002d0846108832d06aa24721d5c045002d0c863348016842324ec196891d0422001459c405780ae017a171c59f00bd0a1e65e815b02aa01744484211875622e20fcc1f900bd05f61008b1482bf30cc5d4405f82fa017c0af88bd07da31cc61f88db17e2393c46a417d80be057c35d405f9186017c1af817c80bf230c02f8bf111aa15d40008ad480a711d40298ae7102a20bc668858c83132e2c2948211008d05f60be88bc80bf230c0c4805f119e0d8c1ac8897117e06d608280ab0431062670188c282fb0d6445f805f119e0d8c5fc410198722ea2076c10506c63742052c10100b2056a042c4ad0035017e2ba80ed11860d6445f80ed11860d8c44b80a5117a29ac46e873b00be08dc0c48df680bf03b44618363112e22fc05288bd062229ac46e805f11b609ac3968321028a19d404288d8814b03b41af88c280bf02942bb805f0ee502960be88d1159e03b44618a6b00be23144648df515ee2eb43b9876d18ea06d42c08749014905f607688c306c6225c1438047076222fc0be8a6b11b90a1e07688c300be0d8c44b853114d61dcc46e85670ba60a7c46c405f81da230c701805f05c61dbc3a680991181017e171856f0b0215dc07688c314d623741b18897118a0d7c45e8359117e00c405582870e0a32f404b832700ba09d4126805f11922b4c57b863b0c3e06d405243b181da0d6446142a58f820b62076c3b101da236c58082a48763057c45e80ed11b60b8c12e42a582be22f407688db11ba0a942bb83ed156231ca171c69f17e50a9646c815f117a03b446d82a5079a0f4c46088bf0e9a0974183866907622352152c15f117a03b446d82a505c622fa152c2f5054a091c44b86650b6e174c54c88d085c70f4c17a82e28763186434f86330e0e137c3b840ed87da03b444b8361187e22f2076c00501da22fa1d5c36117910ea6280892b085a1184256899f19361852175ca971a960baa182c77f1a260c141c743a78eb207cc5d443a39096216c0028862817702ec3f2438f802a0e3a01ac4ff006a32ba1d0c7290d72168455f439d8b2230121cdc4230a6a1674280439592420d8c44e438f8026002c1b188a4841f1864107438d858225a214ac483090e14020c8c295032103de14a80f680371b7400d4327864e006a1c5c29507550e2614a8ab887070a5472a437d928e006a1b8c2951ced0a3614a828c86d733dc00d42f185e2006a1b3c48500350bb64db801a80e701cc00d42e9852a2962170c29516c50a06140801a855b0ab400d42df85c2006a15ac2df003501fe14a807e85670acc00d42b1852a1afa141c28300350abe1d0801a80f70a5403d428b852a0a2a147c295051d09de15a801a80ef01dc00d424b852a092a120c295074d08fe14a83a8846b1aac00d420b8d6e006a0f9c6b50035061e158801a82cb090400d413d846a006a08fc2af00350346176801a815708fc00d40578712006a027c39b003500e639c88f2802f02ac45a81f3002e24dc1ac811f12d9005e05588b5027a27e400b88d901a21ccc4e785850e62013c189800512da00e44fd8baf094e059420980570ee62eac00d40d1815622d409e89f9009e0c4c1c18d3906f6006c4b68359126e05944fd8a6b139e0414068836682cb02ac45a804f14420f7439d8d56827b0e1c027411f86f6013a055c04f06c20d8c48c837b12d902661c1801a809f05940278919076a0dac027c395071a24dc1be8165071a24dc10589fb009e0e2c1ce891907261ccc1c783bf0761013e0b2838d126e001445a838b12a6005c46c898d1116033c1d189a506fa082c4fd8753073a24641c9838f1c1a0cbc4fc801b0412095c3b785730b0e2c046688bab0d36197c3e787f7100a09dc02782e905762bd41b88a5b04a6371c0b1818700a2047c09e404f87160e3449b83a302ca26941be820b073a24647068733065e0e4c4fc89fb12a6001445a8b010d2a0e3c00d8bab0cce104c00b88d90ea61dbc2c3898d0ae6334440e88230d36201432f820911161c0c18780ab0fae10d402789db0892210c04c84a8873b0e740b243a3871a24dc1c589530a6a0ecc3888725138a14042b3859d07450ece0b2838d126e0e2c10589fb0766383448c8165071a0ed649b839d800a0e721d9c165000a005c32c8393071e19ac1d8c9f906ce006a1c6c16506aa)))) (q (q (q (ReplayFast.packedGroup 6 0x19a4150893282df00e4108839307da1da40b7835501b624443a98307098619a40c2891482df1aa43ad839302be0d5448740b78d9e366a053c61b0d3218d2050c393014200e410887bb014e11c42d084ad07322e3459881670702017c05b891512020bd433686f912120114325804b05a23004041802302020d1c0a9c857120a23fc084c3bd060e0a5c13e818082031c4438f877c816f029c05084ad0f7600e417a86f9008a192c60083610105029e603836106aa020c0028c18814301143598c0903e61a54582822f016d00e601c80a10726029c2eb85cf0daa07541b0808303fe2e7c1aa8d4c814f029c01c87bb04fe26040c440b78726301a053c77b014300e405087590ed204041c980a7095a12e40b787370ace16441538877059a301c5dc82b8814f00e405381ff01421eec08480b70b420e4c603800506aa306205bc7bb007202dc053827f0bae1b5404b86f90f422c72053c0390eb204043dd80a702fa02dc5af818b0cda054a0c5c0a702fa1eec01c80b716be04241c980a10b420d84603417d80720284256816f0be616444c4835b183105be01c84b90e6e1d643dd8a5d03121c242eb88d682a709fc30a85d30a7d02de1738b9280731d643dd8039016e04040b785a1074212b45c6887902a60f6c0c585d30d8605a465e866d071a05f430c877f03ba218c4b1890b12c9077664f82aa82df05bc3ac80b7020200e405087bb180a00540058013071e256c205840d03ba16dc2e985d71af2083c52e870904422b0457b8044844312cc0c58d94841f0114050816f007230141c78013002a002c205840d03ba175c2f987bb0eb202dc110818b1b2a2b04080895b0ba6083c6bc418b8da6062c37c422183ba17cc05b85d70f761e6c5b041dd814205bc3ac80b7020230143dd83fd02a6088439d873918320ae40ee866d158107764ad8351180e070433481dc84431d643dd80a102de30141c780390f461b4c65e86e70051054e05b80390eb21eec0a9416f816e00e43ac87bb0b9e16440a9c60f12ce326452e40b7807202843ac87bb0d66054c0b78c050b9e24d414f860f12ce258c05b895c82a71acc358803901421d643dd835f06b219b4001872d02a6173c2c882990476183c4b380b70435054e00a800b002619d205bc15304420f8201cc0a10eb21eec01c85d30b9e17c462280b70d6607cc5dd8d79071e14ec29b8ac1141a077402240b78eb200e42e98101177a011401c85f114ba1cb42e980b71be6259205bc7bb0eb2040410b80390a7617c452e872d0b6e2bdc704895c807302843ac87bb07fa02dc25684b9096617f46228153007214dc298823b0312085c11087a30d861b943698a5d012e1c3c0e185651af20cdc66542218f761d6462283fd0e122afc34a8b4d12660d644b441dd86e6332a0c4c7590f4e1ea438486e5157d054e39d81dc80731eec3ac80b70bfa18240c486c30072054a0c4c7bb0eb202dc2fe8c4507fa12cc02384ad014206244b48c0512ba186464f835d12c906263ac87bb07fa02dc25980470bfa12b4050838f06ba02dc3dd87590bfa18240a9cc7d0dda040205bc0a10eb21eec05b82cd0f4e1ea438b86c30da606240a980970442180465e81b9171a15941c742218eb21eec1fe80a10c2204242d082b9071e14ec11d8c9f0cd2186466541538eb202dc3dd87a70f52062439d80a102a6184408485a50b42002c60c838f06a20bdc5df8c0700fe07020a9c759016e1eec3d387a90e1218040a941bd870e2c4c0bd41898e121eec050816f02a71b8c55f40b78eb21eec1fe80a10ed202dc04481bd02de18440fe81710442258c1d382650312054a110c0a704420f74156422189ba029c3ac87bb07fa02840b7808714320d84481872d157e2eec5de852f09ae011c72e8e48837b02dc3ac87bb07fa02840de8363010614ec29881fd0476184408485a10572088450c873b041f083c3348cca84430f7460c8351070e301a0dec0b701421eec0de853703fa21dc30841bd81421eec0de8305042d06f605b80890eb21eec1fe80a10d6607cc1c7810902e2054c1ee818914a20206040890e83130dd449241538eb2286410b818909a6088465b40b781421d643dd80b7042e167408085370c221acc0de8203032a023c492838e816f1d643dd83fd01421da426e815306c6020c29d8531047602dc2b385910b420a9c15c80150016004c5dc841110921cb403c8ccb1a8a091421540b78eb21eec1fe815306c6020c29d823b0e7e311430883e10e861e7437c80b703e60dcc0fbc3591265054e39f87590f760ff4050892102a625a40b7861107c21d0c3ce86f90d2a0d6c041853b169a25720b7c5910b4230120a9c0a10eb21eec0b783a1073902863ac87bb0d9a1aa408081f70f461c2455f81530bfa1be44de80a1042d05f6124895c82a71b343dd81f70f52054c0be873686e7106405c41538eb21eec0fb83fd0d9a1aa408087a90f461c543498373042e02dc6a1873b1cae00a42598395047610d425083e7038e1c2455f856716ba033c6548152872b1b343dd875903ee1e8c39d80a7055b0d6c1ca4217961a258a0fbc6a90d9a1eec2eb8b610bae1aa43ac87bb0be612e452e80970e1a1c246ce40a18eb21eec35486f9014202dc3d187a90e2a1c6438489bd0d262afc1b982ad0516159c2d28217072e32da0d6cb3f12d102de3dd87590072) (ReplayFast.packedGroup 6 0xfe3dd80250b222cc400f8167072601bc0ff80dd0c1e174436a861509720e6404b8039042230041e7803f122a086c480891111fe1d4c2618307030a011201fc05f06aa24b4499803f054101be00f87bb004a1644598806f05b214dc14c406f8f7600942c88b31003e0e4c01c80830732134c395846d00de12cc29a820718de0e6c3058a8f034a07bc10083f708721964087808d018a23b46bd800e80df1eec012859116621d7400f8393007208441c0815f0d2a134c0b382990a5204041b089151202242442b806f011e23fc1d6801f05ea2a8412340a3861e0c340118a26811f1d4c2a2827b0f1616dc492815d06da04741b7830f0c6609f4548401f811e007c00180250f76039c2c88b3106c2020c29b866d0531007e00f808f0145039e00f87bb004a164459880390422023c5aa80a3972a240a00fc7bb004a164459880390422028c077815901ce007c09d8bbc81cf00e410887bb004a164459881590142028c047890312c6259407382af0cda04ac02f40e782b2258c0478903007208443dd80250b222cc407380a082b303bc047853701062d9407785370315040629b84d308c2313c08085d11249040629b8c1b026a001c18540ef811e03bc1b18b6481df023c01c87bb004a1644598808301de157c0ac82af16fe04020acc0250146023c01c87bb0b22017c336815882030404108415984222cc414c80a1003e240c4b18965025733644ae40ef8106023c01c82110f7600942c88b310c1e182c0fa84b300be0a64050801f1206258c0b7895c814700942e684d70e82028c041812b0a621482051c08f0072028c07780250b2217343ae84d70aca1eec0ca860e814700e40ac872b0276023c43f80a282b304ec01285910b9a1d7426b8565011e00e43dd877d03e632dc0bc80ef0c1e259c10140ef8a520d84051c1751205023e01c82110f7600942c88b31014603bc047413f8e82149c638813102f503be2c885cd0eba135c2b2839f00be1cb4230813f01ba14a429780a114a22d5406f80ee827f04ec02f872d037206f410180a114a2259c5aa80df0a5e03be562895c811f00e401287bb0b222cc410880a3011e02845288b5512ca0e7c02f80df16822ed2047c0a30f7600942c8875d0e5a1df434a83870382023c598846109a62c4c33680ef06c625a2077c3630276134c396875d06b62484579831108da08a4083810d08d22d9c12b8715044e09d4666828e81471cb43dd80250b222cc401c80830146134c29b815904720ea2051c0250eba1eec2c8872d0efa1a5401c82111662028400f8a510cda2f4c4ae408f8f7600942c8875d01de00e43dd80250b222cc4047813f0276028c0a7c87f1205028e5aa8210811f1eec0128591011e118405186f10c221744404413f811e1eec012859116621d74041813f09a614dc6378290827f00e410887bb004a164459880a1003e240c4b180e701a1023e012875d0f76164404780ef8e5a1bbc3be408f8e8600e410887bb004a1644598808f027632f40fa82df058632dc07785370203028400f890301ce258a077c7bb004a16443ae80ef06f2158c37b860a81df1bbc080408f8f7600942c8875d011e20240dc81bf0c161594378870f0ef9023e01285910eba17e41ab88090e8606e40dd85650e4a053a012c0450cd2009203dc2310a1500963368039042200943dd80470312114c58386b3171a01ec10b872b17521c74077813f075214dc041817d06c6023a0c5c363010505f63dd8047004a00e4108818908a62c1c5c686b300f6085c3958ba90e3a03bc09f875f095a32dc06886f900960224048817c827f14a41dd8a5510f2066409f81a481df009401c82110312114c35987bb00f6085c5d4875f0e3a1c6c39584ad160e04040e0839f01de1be40258089012205f44428529035d05f6395802500721eec1d48537040631ea077c27104da0b84198822717d901ee3dd8025007208440c484530d6612b45838101008e13745aa80a112ba05f4481872d03820e7c077850d031634e4217848d00f621cc257418b8a7e06ba077c6b30f7600e41088b070e5a1df438e8c370ea630fc1cf81c110c625640808b8d095a259407781af035a18442ea851710121be4025864b05a20d3c4908307031506b63dd803904222c1c396877d0e3a0e7c2fc844d037606b20d7c4ad0d6600e41088b070f7621e430581bf035b2024457820281df259407785311cf621e42918aeb1391062601c82110f76118c354875b0146028410b8b5512ba05f4481872d03821df42b38c37187e06b406f80831406075416b417d8072039c157805f02df039420c835506c2020c54682d682a732f4298885881432d544b4402581421aa43ad839900be0e040b38025010619a41b0815f0f7619b417a803904220e4c10d89011212245406f8753167e008c2b385830202054c5a08911108612e410081af0df218441d680818d8616dc3c74025808a07fc050839902ce1aa43ad815f08c600e410887bb02de14c404084b3102600a436a86f90d9e025c4cb802500fd020602f8393008e062404081dd11fe00fc1c9817d11fd07761c983ed14360d543b480db0cd224540eacd3d169a0a7414b418b8c3234f4118870704461314285801c81030e4c04041898e8204ac73d8155004e04420b7c0a1000a059c1cc805f0d521d6c0af839302de23fc49680e502fb)) (q (ReplayFast.packedGroup 6 0xabe0ea8240850715745ea4281834a088415341c98cd20ac412e4173839205ca06bc0d7122901b6350857d00da105c23c414f92da08540a080d10502053c18d82570012026413a83471a1e019404482c28503034412b8215063600240a087150e82089c141828104ea019404382c31c29050610a8333020a0b5c0818bdf120633a412b8141064e0cdc4ae834b0cb6069471182ed036725b400e896e82832ab45ef8257020633a419982d70a1a03cc10a843d086e05041a8843b0cba0af40d98227008a2b7c34682ae82832f7c12b810319d208540d28aa9028235d44b6435186660b5c711896d003a19a41a7c96f067f2adc4b442ed97be095c0818ce9042a0bb449e874d06020cdc1a2834b075a1c545a78226866f049c0a0837c864f095c29c806306d609d40938cdd0e860d12190c1c116c906562688529035a03740ca873c861f14dc07f82e30a090c3607f8ab486170754150430581fe0b8c28141c5838a0a9a181c27f04210bee38487110dc2098404b416b8e66240c0b5874d0e8e24f443f89030e121c441aa81311242075432e8cab068d05ae3998903128a33144ac8863170a1dbc3b6896d0ace161c54187dd10fe0d8429b813102d627d402282330cf905ae209841b0c62140c181816a80bf183c4b3805f012d006e11a801a85ef083c15042f1841e025a173c70b0e1208444b382a70c1e083c6454183830632da120c183048108fe0c185b08407060c10141e9830608fa088c183022101fe0c1807e80fb060c03e417f830605fa0bdc18302f5017e0f4805e85c3164c02f41a38346017a0cdc19b00bd03ee07d805e833b067402f41a18342017a0f8c1f100bd0b7e2d5805e85b70dfc02f42d9873e017a168c39900bd0b361c8805e81fb03f402f407580ea017a0cbc19700bd0b0e3bf83e885731dfc1f5400f8efe003a025c77f00950abe3bf86de855b1dfc2f142118f460842153c7a704210a863d28210853f1ea410842918bae0842147c7b9042109fe36b821084fb0f7c108426d87ae0842132c3d5042109861f1821084770f9410842398bb20842111c3cd042108861e9821084371e7c10842178f320842107c6d30421081e366821082d305a410841f58f3a08420eec7a10421076e3cb821083ab0f7410841bf8f6e08420dec791042106e63d78210836f1d8c10841af8ec208420d6c7390421069639d821083331d9410841958a5629120c5c74b04c106263958930822f1c5c6fd40c1822e03020bec005104d05e64278c1680df1d54037417588062b9a0b8c4d51c8504c6001813082df1cac0db4165962e03c20afc53b1605057639988848243043409041598622197209fc1671b71042e1b1815881e300844b140258e260854082810b01f20434450886702b2309c09f80f1004905661ad8920827f1c4c38d825716560ddc6a440f180be1d143ac8b8512dd0096389870b0e3e1344286852901de056460b8e4301e2043443380251b6a04fa0acc71f0e16125c1e28159163625ec198833f0b1e02ac60287670481056638f87130e161c6c10a80f910ce095c5958177044e2b7c1bb828f012e01841b540f18a521344077871f0e261c2c38d8c171c860854086886704ae2cac0bb8adf06ee03c41f480970b36174c3c88966827f04fc450887f06b6240c490866b1c860efc086862510cd04fe33584650263240c1aa82d681e31c743858c050ab63222065c81101e2309c42a8c16819304e406480ca82571c2438c8330823b05c402f410f8b9e0842077c7410262175429040e7855e017a001c35f00050086190802080a70e1402f4021802e011400b89cb021e039c1088979023a000401080ef13a1008634f878116422ecc66383b90042014a08ec01701ce08443da8b0c821f272c1b188ab0756005c0738211021e1774068861900620474428805902ca09d4336824d15a6266a08ec73b027a0c6c12b8c431a1e0c9a087c01701ce08441f68359125a1cec018831d012a2884253824d1292085c3d787b513a21d345c28d1500be0bc44cd40ef8f5e2c32027c04f00bd039e07380ee8203007400b40ef86c60fb410b877f01de0bec30940ef87da085c57889d081cf1da41f682170efe1f141b182fa81c71ed410840dd8ba60842062c71f16f1023e062808e81af023c05080c586aa0014499408f86c222c2040c9330142272c04083551229020600e89ef06f6097417e838280df1a64690403f824620d201cc2db00bd0096397859b1631007e2e683a4803b007c1c0808f00de00e4108803f010619b401287bb0b22007c1c9808100be059c598854506c20072047c01f0cda00942c8803f09ae1d742e685650102020c1c98045008e3494047813e81030e6400f403f803e0e6402f806f004a164400f81670f762cc401f8355000a24cc046892c807f007c06282f5004a1d743dd85910efa1c3c384870d0072084400f8393011e24043a981ff18020eb406b803f0df20204308403f803e300401c8211004a1eec2c88393011e24043a9803f0a622444037821b09860b645988915086e12e4523809711fe0b4c1678307030a06ca06bc5d1148503160128591003e1eec1c98b31122a0b64484806f04361a545e9408f8702007a046c0e5054100fe00f8381007d00764828857122a086c480891112121d4c261841909d6038c06b89830fae076c00e8699150d) (ReplayFast.packedGroup 6 0x864018842d046e117c09189b900b602e46f6405586b2247c60f892e806b2d5439983ed1946054401a8055020a041c0188537134e126471180bc80ab328c29c803587da20440a840278cd200744f7866d134e159c01385370a62274450189dc804f00744f780050cda009c02a803504ba04b2013c01d13de07fc3e082f5080219b40a481cb038e00d40f580270e7a04fc12e84d109b204420a4c01d13de001449c81ff0f820bd420080090cda05242f984b9012e057c1e482cf0596255401983070ea6011430c80470e0e147c41984c1024a147446387151a86089c01c823703d204f20a4c3b70daa07fc3e0800900521be406e82d3012e0ae407b81b080ab07fc3e086d5080200740aa84ad0292015449c4155801200a437c8557055a07720a4c6d50f8207fc20084b9012e007416784ad0666159c3348033085a052412e80cc829327bc4d38991111e0d5448d81a3059a0ed44e8403583fe1f0417a8401003a19b44d3862f03960f2c0e3802902aa12b406781a1006a07a40a481a30ab2274439e819796822772099c361123500b65af82650059004e00982c501ba06b428e85270a620a7c0e380cb044204ca09cc0dd035a084206bc0dd035a024a017c1a5061500b63e085f501ae2d7a00ac3111739003e45b89ef134e037c430400b8b1e14dc082873300160054009840f063d0026371802d001e0a1400e8487001200bc17a8c010ace04b409782e1174e02c2097c12f183102c600e822302be07a425c82b31101003e00e84870012072400e802d032d0026022802d090e00742368685046a1a0c0048139050a042c17a82cd00fe2f5439981d10c0217f40d3852909f613c44f3846b062e0cc43938273001e02c40af41d1805a04e408582f50f820a1433680090d0e1a0c11a848705c605c403f846b062a08dc11382550dda09bc1238b5f016200a40e580968273121c23686a7005a19b411a86eb0dde1bb409c8149003a065a0d1c1050e66213c05a8cb2832f1a542b3877302a309e44b74149803a07fc16681490a6e2f5209cc02d090e1a542b3801d027230040ff81510a6e2f540d18bbf02be1384096415f84da099404b415183fe00a407b81cb012e09945d3812c82930b345ea8105075d04e615180fb80062e52004c66d0dd6001c353846d008a00b42438695003a011c004810b00b2065c0af85f10a6e14c40a48bd5053e03ec0a881c70271057e0af810a832f042c02c80070bea0ec43008bd5020616a428688331a4e04c2004c0450dde1bac342846d005a121c34a8567003a00242fa81f903fe2f541428733021a090c1988719032e0842004c009005a10040e8822503a601640198275038e0aa20e9c009005a089434a8567003a0a14121881f012e065c13641d1805a1a542b3801d012209941678033032f138445b835b127100ce003805904ea00cc0ad81510a6204e2085c10b01ea22820afc059014a056c08181968293042c0e785670a6e2d543b9896e825f0d54603412d927203361aa891a805f065c0018204805b00740af802d005e1a54682402f994625ba016c02f02be121c2b3801d05ea0334096860507a20f1c1fb866d097200b4022804703a2155c2f882ad0e82052409784d90a4507460af802f025a0fdc30284b90f8200a400e83c7005a19b417a80cd090e159c023814918e214fc2c782e309f6004c10c81e9046905260a482570cdd00b617a8487131619a40d182b3005a07a41c4821917a9052640f8669174e22dc46383610636246c12e8e0f056104b617a87c1008a069c2008247040207bc2fa8259152a19b413a804700ca001c0a48134819b1f04096402f805e1f0417a80cd025b088420082470bea035e107829e819b061c243801d019a19a415840cd805e061c0af8487003a11b435381d106c203345ea82cd0296035a066c01d02be061c35381d106c21a0c342846d0ace2e9c26e802f003a246c531837b062205b419784990e4e0b8c17a8269025a19b40bf80b5019a0d040d341d19b9e22da017c15f090e00740e9858f01961a9c11a802f069e0d8c0e840cb871e3012017c1a501c6057c35386850d0208d4150821104c208ec2f985f50be2037404b88090cda2d9c017824b0622032a0e9c22902be1a5400e8197048a268c1c6415f83da074c0af8005090e00742c78811000625bc0a08c05050e1a9c11a833f04c107b60e9815f000a159c0788031000a1a5400e81ed04c2097a0e9c005090e1a542b3801d0be217fc29b853b01e2011402d81d303db29ac270896e83a71a540d286690dc608445a681cd836e06bc665415f808a19b402d81cd02be17fc29b800501e2011434a86690dc60a7c5a680a0832f000c1e1415f839a057c0cb8cbd012e12e43758028832f057c0cb8113008a00c4336805b086a00140e9858f175a03c20e9c1cd03a61bac376802883a709640af8809000a121c00e83b117aa2044371800305aa1a1c60241cd82be0114018866d00b610d42db85f108ba065e0e98d7a82bf00c40028567012207b4093815f05c603c40cb81cd0be2097e5ae80cf050d057e09381ed090e00740af85f10a6e0a0c0e6415f824e0d140f6826f19b901563e081ff003a088430283d1097200a42ab82ad0d1e30a40d08bd509ea14dc0ff87c1044218141e883c7097201540bf8029055a057c6db8b491616264c023825f0819))) (q (q (ReplayFast.packedGroup 6 0x313c0e1405f8226040405782e3016603dc06e852900be098414f820f002d03de010802512de1a7c05780b3007e25b4106890313ee04e2069c23b17f903160d28128816700fc08540af8042009401f88a101e22ab443181b308321a7c62e86af10c21fec319823101a500fe01f8537015e06940a082870112024412c826105f6031437080b31bba0cd40ad85f50c0e0a9a057ca9b124200fc29b8355120605c401f8aeb0255026e2c280ae807f044c07881b3004a25644318021007e16141da8aac807f00fc4ae809b047a240a01fc0210d3e2f4c4b64025836603dc01f8733015604ac0858121043205b409c80f9004a035c29480ef002a219c15e808b06f904ae3998537020a0514408812b109e0cc46ee85050e3e16a40ad800b01ba054c30383028273048410c81a5184e03e4433403f9206083448180f70a6e03ec0d28141050e022404882b504b2098417d8347016600fc674412984b2089a07bc96d004203c407b8585024f19b45cd895c8247038c0a98331041e1c7c09c411381c6005a07bc04f01e2240c43f83b1150a01ca04dc3b101fa2ffa042c5871c75002e2cd800a8027026c29880dd035a04e438e81b70a420d9c00981290109032e5cd8908805f06940cc802f03aa08141bc40af8d3e106465f8d4e814303740ca84d10a52267c04d80cb036e163c0b9860f12ce080a04dc1af040e04e2041c083116d00e62b38039179e06bc09c89dc805f0664017408f833209f417b408184420a3c00281a503de2d7c12c8aa1068e031418e828101ba04d2035c1a5063207540e183470226093431d40498e3e06bc163865c807f00dc2834021807e25a40108002807f0084047891480571d746404021805627bc010839312d100ae4f6802112d200fc458806b03fe0124002809b01021ccc08283690a6e213c015409b804225a401f88b100d601243a3866d05de272c17e876e812b055430a406b804225a41668b2f009300fc4588049004225a404a806b05990256010896905ea3002035c02112d207fc12e81bf02be09b417c84b9177e03dc298817d00fe122c24486f903ba1842026c61100121be201fc02112d200fc1bd894e807f00844b4804d007e1f044f6403f804200fc4b4404d86b624cc0268049126600844b4837b129e0b3412e8985174e15cc58089ed0d3619b440289a100d60eb41fb8aab0c0901ae010896905ea24cc18881590802091c10082b71542210c08989d70c7610d47108253194e1e1413d404d809200844b48221034a39c412c8b5f017a0bd44f64049804225a41bd894f007f1d345c282cc8043077c0268095004200fc4f78585070607dc1f68095071a0c4c05081a503aa070c018865d068e044c126863b14ce268201fc1f70e5a0fb404a80a1071a0c440d28d39007e025401083ed071a00c4261850d06221cb469c80a1034a281411d8261012e0174091801d187632f40358a2f028e20d41988aa904ae050c089827510ea29e4057804900520a6c0ee809a8247025401083ed071a0c4439680a104c208ec04b805d006214344f6866d0a7a334c0a383b3066100fe1a48b2b007d02560e681270e6601341f68359071a24cc0828311024205b416481a5020e1424216814708c2048c13181c3012a0d220e6c04d07da00d41ac838d1266075c40841278ace049c2ce89ef174e049c2cd81cd058214dc2c78ccb0b3a077c09f89ed1036081c0e987191251074e10882910439049e1f6838d009a077c1f68105024e1da41ac8933062208640a3824102462cbc0e1c1a503aa0d22093c04d13de00d40fb85950b4e332c0828387140a213c39983110432069439381470ef21a240918a77054202560e1817e809b0fb41c681ed07da074c11a804d0e6602540fb404d87da074c0f682450142008411a8359126600c404a804d0226049c09182fb03e201740a3823700a619741a3894f049a18ec4d087d917fd08de19e8d7513d9051e1218237106901361a4804d0476051c5fa82fa812b0cc469c8237106a048c04a804d04ce051c517424585b227ba11ac3ed046a02841224235846a09160d281f6846b1c2438b830f03ee0b240188e250875089e1308346840b0a341a341ed862207da0efc0ab03be1ccc1f681f7020e04141c641df83be008402780990b0a2ac44a741df838227ba0e9c0fd07190746098887e8393242421a8b7519e501460af8221097223fc30a853706b6226a006c7c11136014422384a1001906a62e385c517de1fac34e8e6f0685027e0d4809e838f08840d282a0834f069c4fc41bb8a620a445a241a7820a274407e80cf1322223c3368669134e27bc1da84190ae22d0c27584c700f621820a3c14703e226620d0c06305920da43358a650a721ccc08281bb13de0f6428383c50826052453d8229139105461f6803102a1052618b8be480db128c036413f80121af2088c2070d2503a618a83130e3e1c6414582e905960a8205ec221051e100201ac035000501560008044806b2d541f68733006a0d641b181cf070e041442780550a72018c1648ca10a0a055c074891f18a616746938125182a24ba02acb5503820e1c1f68363039e0d6405e859d00aa20445098933000213b202acb5505b20e1c0e080bd0b3a077c2b383ed06c6073c2968055149200c205ecb5507da0d8c0e78105109e1ccc0ae85090a0a104c29b80550242) (ReplayFast.packedGroup 6 0x3f403080f10e660ccc035806306d214e40cd8adc80d70ccc010800b0036005c02880551425014e057892680a3006c028805306e1018634f87ca80a325bc010801b0d3e240c1178b20805b0da429c819b0a09006e016801b0382000a00dc02d001600840e0890310fe005c0f98c2f140a014449082d7034a143403080f10e56006a030c04510c6242c5da4051985e005c0f981c112062a14502833301ce0144078872b031e00ac3be85a7159a081c33686f90976021c50c82a1053e06b42ef405181ca304c540404d8a823222016c02d06c600b402688b700a20d6449c81b50005014602688b7005a002c01080f10006013c2bc80170cda269c20c8bcf02a10136016800b00420144001809901560d64030804d170e227a030c0990156013c0828219191a2e1202bc1750c65014600b80f11ade372433680af142501361e0821901e900e63e580f0805b002c010896f00722d940164049809e240a016c96f005a00e602780990afe2fda016c96f1206005c016857f01f607443b7874d127a075401c8bb4805b005c481802d12de015c49e83010e9a07444ac88630ede15ec17589450fde19b44ae89f50e0e08cc20384cb045a03ac195402d92de15dc012c127002d006e3be8acd040e0a84108823b0e01002e080800b051e006c1108081017a0bd43568291053e0124140401b8016006c49c802500a20a3c03540258016006c49c822302be2554183802d004a0134028c35b116d003e45b89d101be26444478021134e003c03d8c0c809b24e402e853106510096147815f04ba0094136893904020d6c04180c3009a014425c801680a30804440861102fa122403f404d84ba09b4356815f04020a3c0ee85f7011e1be400b402d803604b2014c361116d009649c82cd0199006e005801b0102018405e401b804a002c1478021002e0bd40228029048e30042008091041e19b40fc802d053e17e42fd86f90036064403a835b124e026c528873300a21c5c02640758042227444f88a7060e1d3404d818514a213043998051852a3222026c71d0541006e14782f50df20a7c087825d0036082c097402985ea0dec6008284804b0084005828f02be080401280290d3e005c25c8d050c2100a6012800b02be080413686ad04ca0884111828f002e011425c804d005218440ed81f5040e19b412e807500a214c4142406780ce2402028c6ad00a2022a03ac58f09f2166c19140518402017403a8bbf0e6a01dc08f832304ea156410f8224804b002c0af820104da1ab4132822104460eb4010828f0b6e0374087821b03ba085c028817f004a1a7c0f48017008a12e433686f9012a023c09b853f14121ccc05080790ed9028630c869f1146212c44e889f115a229c3a68307086a20940c58d0b0a1e130426580a1062a1c9c3158da508e22874118834d142d0286112881f1149023e3568bbf02fa122c03f407986b6323203ac20100f10096028800b02be0a3c0ee810f04da088412e8075002e12e4012829300360d4c603408b84021ab400b853f0972025203ac00b04ba01d400b40798a6e030a03ac26d0d5a057c14784b90df20a4c00d80b11b490146005815f051e03741368021059a0d9403a807905c61a7c0af8201051e005c0228d6d00a101e609d82010d5a005c25c866d0a7e025203ac00b02be0a3c13686ad059a085c0ee821b01ba08041108017097219b437c8095001201d429b87ab00a101d61b286ad0e6a14fc5df8075033a0ac462c8683019101ae0ff840100c30bd400b40258972043c0ee829300363062009c59b10f1002e080802506c6004c0128021001622dc035889d034a018434f807911361ccc188816d011614d40478241033207543938b2b0c2e03b4658408f8e660b8c1e085048117002c035889d00f2226c45b80250042004c030869f034a022c0478b6701da005c4fb8218811f035c02382af02b1022e0108e4f032501e61af802480c306941af889b0e6602ac188816d04320314076825716562aa46138d0f01ba035c2948c3106d6018452580a9011600a40de896a80d70d64012400b804a002c0014039863201ac32e400b802614dc3998105109e3774282815b001632f430385f5035e09fc14f82110e860b3c6a18275027e061a009c101004a00e401080f100260d8c041805f01ed00e600980f1004202e403c81ab0a1a00c40d6853101ba2ec420c80a10932069c0a9801701c6048c047820f05ce090401c40b98042009403c81ab13ba02ce20c80b90755028649c8355054501e6012802100f2017c0594079802e19b4509805f88321e02009c02501e20d8c010807901ba004c041810b002e038c001831101a603143368097049212e45cd85670b0a047430840138042009403c805f022614c406e80170cda004c050820f02d2025c02381ba80bf01e4089850d006203c400b866d00be16145cd8a1280bf037429883b100be183c2b38b9a814307f458a405f802e1434018805e80f303c41b1807910960aac00b80451216028207bc017014319b4124407981e2028403c40b3802e19b4057c05b008902866f080170cda00c400b80451216016a03cc0a113ba005c33689a700f20112050c03f0b0a2e6c2aa405f8cda284a01fc04f000500960898101015e017c01f80250142005a012c05f016600fc012812912060c4407b8240825300fc43f40f7805e)) (q (ReplayFast.packedGroup 6 0x388c036802f00021d4c0108a830faa028c38382bb099e02ec52d816316f900de010802d000200d44818919008a18644828857000e001406d88ff077a0c1c336890900da0a5c3528b8f0cf60602017c6c500dd00b600c8007004208bc000803506c20d5400b83a3005a21fc1428029114607840f3838100d21ef458280670e121d0434a86a10d321d4c3be88ad0ace16fc711809e805b01140168005004208bc000802d14f6100c2098b050d421864053803506aa0d841d1812d0f7a0e0417a80671cb61d4c5518e7d011a033c07080d5098200440c089870e560eb42848ccf080100b60008035026203ec022802b9c462ed200dc361039d001e00c8007000200d448182d11235001e003801980022adc0104007800e21fc1688028800f0eac00b8007000a0d54005c2d11271001e0008035004208bc4b7801d0f86001c078872b05be03fc18689651646248458286951c461df4144895c800f00841178d3d17690006003802b0036001c000800b004200640d88b8700cd006e003801b00570974000401b8036246c0008361025a001445b401b800e059c00040198002001c1b240158a5a02d46ee81eb02b61ab412d885c8023001449640078756008400a8011000e00040058017059a006401c802b003624e2015c039037e06941108b2b0cda269c6918a510242231c0b882e50a81006e1ad8019859a00e445b401580020e4c008c0070002002c0108011002a176c0144011802e002c00080070022226c5028b5b05ea349411081c7050210041038019121e1cac0b78213180e155c11c866d0099006600080070042002c16880111136348c68e401186c2067c3d54007802e000400280210022001c1968047001606fc166837b05ea00ec01c888f132224e44aa8051060e2944531810513ce006c4ee80190d3210d430c80bf15a62dd401e82511bfd00660108039111e26440288a630031006e00581ad0a5a05744dd82390346120411f4019804218645828229028a18cc463841300b2068c13a852d049a34544ee4011800e0e4c00040078002002c01080070022005648d80391c9e0b6c4804011800a00441aa80391271004600282db06aa247c7278938800f28140008b5b00420cb430c800b002e0b44016801b10ae241400282f511fe0144487816f002a244421a83390056004438b8007147e2c7404b820f053e06242168019006e093408d400780020014003402b800228140b782f516b60cb4005810300fe10b40158a3f163a100401784bb012e05345c0820f018d00ae3958005140a2d6c0af83f700ba030c19d84fb17c500560008a0502de1cac5ad832d008e06b429689bb12be00bc008829903ba1dec0af8015180d006e010800b00020cb400b82d1005a2d1c1aa8a0516b6001417a892d0e5605bc029869500561df460c82070df212ec054808703f62c7400a801b00210056079810309f613d423580150c5606b46cf872680a735b4010401180020bd4002802f000f09b40af826507ee01744bb80070022092c1128274805f28145ad8a3f163a0bc4150402d92120d54029401b8e2a25dc34980110715005600281fb0185000600b80450002008400d802d065a2574017887f1206228400b800b12b2218c011803912de28140dc872d1a4603c461b80150d2a1a8434c877d159a081c02f805512ca150421a80c102f205c410a810d0272219c490820902320bcc50b4055802e0004010800b003600b4196895d007225bc0dc80150d2a00bc4508d2301e221fc481872d140a1df42d38acd040e017c1c381ad09a20a841088727039618ac5b088550976286409081071c721ec200ac0010042006c016832d12ba00bc43f8903001600e44b78017037228144508d2301e230dc3968023002a25942a0829901822eec3be8acd0ce218644b2833910c62c14319822b1522101c2dc848e802b21fc48188a109a206b400b81b9140a0e1c3968619160a18cc114841306b6248418880d3002a041c42a862b01f22aa4566817b0efa32b448b8bba805f005c0058001004200b400d803912de011400b800b00020cb4010802d003628140dc805501e21cac0178105070e213c02d80570d2a1df42d38acd040e017c1358331085a2bac13882730df212ec04380ad031228bc50c829e80bf1c8c074869280af0414427872b0372281430c8b050c6608a4209833100ae142202dc1b9140a278c0ae80578e4603a4566877b022100be481818306aa24840d28951063207540e2802e80ab0004196895d12b2218c016801b00160084028c57907690006196800b0036008400b800100aa0922000c32d00160084000801a8077269c01cc69f0d450006022800100b6284a016c02d007200ec61f89028077002c01c802d003600844b6822f140a06e401d80f10e560b7c4d6403b845e218c06c8bb4807300b416c8002805b006c0058021002e0144016803900aa06aa01cc69f000600ec21e803909ba011434f80568077017c39983c100be2ecc3c08567082600ea02fc0f100be092202bc619147a1db43b982310e961d242bd8056805b002c028801700360084001802d00c2018c0d0804480c701544d34061805a008400d801700a203c41ac8939006202cc715402d8042002c00d8051000603f403080f10e66213c01680630042002c00d801700a2015402940638042002c00d80510006) (q (ReplayFast.packedGroup 6 0x19a400280030002002c5978034800b00140048014800b00540018001000e0ccc00280111b02001600380050029001e007832501f6003c003835500320032007c01500060004009890312422c8c4b2815d0ace00040038ba7001d004e003825d0032004a00ac0150002006c00f800b0002000c5978028802b007400a8903000e070200ec00702ce00560038019002a25ba00cc00300022cbc00540119c660b5a005c00b06be0064005832502c200040018011008a21fc015813080230064005832501f5002e003803f0032001c02440098016000e0018009003a03c2004c001004200440018b55003a240c0048007150a01cc1d8801a804300040018b55036600760048019800e0d92008c009000e013a004c0190012000c00e890f06c20d5400888aa803b0024003825c80330024003825d00322b1c00040198032020c1b0801c80330024003825d00310076080891a803300240ff8021003a006401180170cda032a011c0070319006600480070026001c00c8008803b002400385850026006600283550019004e0b3891a801b059c49c4009800600045aa81b3000603c40008b55004216140124003802e19b400e80190a6e001c00b80d1001a000c39981050156068c016884f0a0a113c13a800904ee0b74022400d802e01140108001001a257400e892110c6006429b80130e8e1864023802312ca10d468a864f049e1b14013890302e21ccc082802d0b51009e17f8aa68047003400c85370a1a04c4399846502ba068c01688330bea22ca00ec0170cda006400381b5001a005c0098003004200c44fa853712ba050414382b704b20114000802110c6256429b8747086a388432781170d8a06a404e84130a0e05ac1824019802e19b4006810b001a00040e7887f06120d8c00380ab0e66041c07c81210002053c433400d802e004c00687c1000e000406881ff08020eb429b87470ede159c623860e801b005c3368013002e001c00e825d1136001c12e8909120a215c00080d10e8e0084692804506ca02143b689450d2a006448884351a2a072471086c3057e00345f74019808e00043e0852909a21d0428e80ef0b6e1e1c3c586c3075a006200ec0130002005c0108007064a0d8445188a706aa0a140d8889f0602011430c801d115a10d47108e7d057634545ba84cb04661e145b58040803b001c02280470362227c068852909a21d0428e80ef0b6e00043e087470f0e1e2c50586c3075a1a5400ccb610bf61002009c017003a001c00080350366078c3e080190a6e07fc002802706ca004c30784010c2a0a940e584b9012e0b3c165803300fa10b428180f3118e04f437682768033007445b801d000e0974099400b800e002c078801106aa0974487400b801615dc5d380008017001c00589d102ce03c2005c00116aa002c00c401f800e059a00cc007001e059c00ac25d1235003e4b781c11205002e000802116aa001c1aa800f168e002c1b28007000225bc19081ce801700845a38007002a0014005401581ce25ba007c35500022d5400b800f06c23722007cbb5000a385a003c019002e011400a801d000200d40d98007001e298c017866d003e0bd409d8021008e0d6c49c8121004600dc0f78b5f040209645508065026a09d40b882290c0201c467d4037800e048400a87c105ea0b3400e8001080218141e883cf0972025401b82ad0c22166c27d807f1ca2086201bc00108da0e240258b60804705b409083110f82007429487410126210c0b885cd04021264463801304ae05dc624400f808a005400080350366001c17a82cd003e037c00e837b12aa26444478021001e24e4188866d134e008c01b8843032d00de01084190112091c1d680210c3218cc53d86a10d3208ac14e8b8303c9003e010861909ba00043a9813b003a0c1c08a8707098a19b4007401f802a000401a81b3000e020c0ff801f14c600bc29b810502b600b6082884f1bb9007e0008015006a06cc0038083000200741bd89550ea60084022801d06f625540028939060e186400f85bb13b9007e01382a5008e00744d387c105ea30040ff8531003e185443c860f014a12e462485d50292025c5a6802d0d2a1c3438580b6805b0b3c16582d308322d3453d86950452350c5fd8dc10661005600b802d006e0052017ca510f7a274200ac015000e00e4016803b008a0d6c0ec80010042186402185b30726264449c837b12aa3094336802f134d00ee00a80070072000401a802d12de00ec4908c37008a218c4ac81d90002008430c8c250b6619b4017895c80770d6c00ac0070072298c000802d02ca00ec1c988b7007a0014082893908ee213c591801513b900f600088b7000a041449c884f164627740ae852d0a0e37742408157047e04942ab8d270cda011c419403b800200d4003802d12de073c61b832d12ba0114010800100da218c4ac8619171e04244908e2305ad00e6010802d007200ec016800700420e4c447899100a238aa01dc02d000213745aa802112b2218c0288bb4805b006400382cd000e000401a82d912dd001e0008021000e00b448c801d029500b60108001156e00b40038361010500b600c8007000200d40d98017003a00140964007800e00b401bcb2f000100b60168919120a215c0008007004200d448d8903008a186401b889b050a07641c08067184a16cc68e8d23005f) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h59 h60 h64 h84 h94 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,Z804,(R Z1657 u92 92),Z2474⟩,⟨⟨(R u7 Z304 7),Z3926,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1050,(R u101 Z1936 101),(R u101 Z2729 101)⟩,⟨⟨Z480,Z4018,Z480,Z480⟩,(R u57 Z1242 57),Z2164,(R u57 Z2926 57)⟩,⟨⟨(R Z651 u69 69),Z4089,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u94 Z1530 94),Z2346,Z3225⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z853 65),Z1749,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z344 7),Z3945,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1089,Z2011,Z2772⟩,⟨⟨Z520,Z4035,Z520,Z520⟩,(R u121 Z1280 121),Z2219,(R u121 Z2942 121)⟩,⟨⟨(R u94 Z697 94),Z4108,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u94 Z1546 94),Z2369,Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z902 84),Z1822,(R u116 Z2578 116)⟩,⟨⟨(R Z410 u137 137),Z3964,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1149 7),Z2064,Z2805⟩,⟨⟨Z574,Z4052,Z574,Z574⟩,Z1386,(R Z2274 u124 124),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z742 71),Z4129,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1569,Z2389,Z3310⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3908,(R u84 Z186 84),(R u84 Z186 84)⟩,Z961,(R u101 Z1891 101),(R u116 Z2679 116)⟩,⟨⟨Z457,Z4000,Z457,Z457⟩,Z1212,Z2124,Z2858⟩,⟨⟨Z602,Z4069,Z602,Z602⟩,(R u60 (R u28 Z1410 28) 60),(R u101 Z2316 101),(R u121 Z3142 121)⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,Z1595,Z2432,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,Z811,(R u37 (R u1 Z1678 1) 37),Z2479⟩,⟨⟨(R u71 Z321 71),Z3930,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1067,(R u101 Z1940 101),(R u101 Z2738 101)⟩,⟨⟨Z484,Z4022,Z484,Z484⟩,(R u57 Z1250 57),Z2168,(R u121 Z2930 121)⟩,⟨⟨Z659,Z4093,Z659,Z659⟩,(R u94 Z1534 94),Z2351,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3701,(R u65 Z64 65),(R u65 Z64 65)⟩,Z864,Z1759,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z367 71),Z3950,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1098 u30 30) u150 150),(R Z2035 u56 56),Z2781⟩,⟨⟨Z526,Z4039,Z526,Z526⟩,(R u28 Z1302 28),Z2250,(R u121 Z2977 121)⟩,⟨⟨(R u7 Z713 7),Z4113,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 Z1551 94),Z2373,Z3261⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z907,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2592⟩,⟨⟨(R u65 Z427 65),Z3968,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1167 71),(R u57 Z2076 57),(R Z2829 u56 56)⟩,⟨⟨Z581,Z4056,Z581,Z581⟩,(R Z1390 u92 92),(R u37 Z2281 37),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z749 71),Z4133,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1581,Z2406,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z261,Z3913,Z261,Z261⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1898 101),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨Z461,Z4004,Z461,Z461⟩,(R u84 Z1219 84),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u116 Z2892 116)⟩,⟨⟨(R Z621 u5 5),Z4073,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1468 u30 30) u157 157),Z2330,Z3158⟩,⟨⟨Z788,Z4152,Z788,Z788⟩,Z1603,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z825 1),(R u101 (R u65 Z1704 65) 101),Z2485⟩,⟨⟨(R u71 Z330 71),Z3936,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1074 u69 69),(R u37 (R u7 Z1962 7) 37),(R u101 Z2746 101)⟩,⟨⟨Z491,Z4026,Z491,Z491⟩,(R u121 Z1265 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨⟨(R (R Z677 u30 30) u142 142),Z4099,(R (R Z677 u30 30) u142 142),(R (R Z677 u30 30) u142 142)⟩,(R u94 Z1538 94),Z2358,Z3241⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,Z883,Z1763,Z2560⟩,⟨⟨Z386,Z3954,Z386,Z386⟩,(R u94 Z1120 94),Z2053,Z2790⟩,⟨⟨Z538,Z4043,Z538,Z538⟩,(R Z1338 u92 92),Z2256,(R u121 Z2981 121)⟩,⟨⟨(R u7 Z720 7),Z4118,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1556,Z2379,Z3293⟩⟩,⟨⟨⟨Z159,Z3898,Z159,Z159⟩,Z935,(R u116 Z1856 116),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z441,Z3972,Z441,Z441⟩,(R u71 Z1174 71),(R u121 Z2093 121),Z2837⟩,⟨⟨(R Z593 u92 92),Z4060,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u28 Z1395 28),(R u37 Z2290 37),(R u57 Z3117 57)⟩,⟨⟨Z761,Z4138,Z761,Z761⟩,Z1585,Z2412,Z3322⟩⟩,⟨⟨⟨Z285,Z3918,Z285,Z285⟩,(R u116 (R u84 Z1009 84) 116),Z1905,Z2700⟩,⟨⟨Z469,Z4009,Z469,Z469⟩,Z1224,Z2144,Z2901⟩,⟨⟨Z629,Z4078,Z629,Z629⟩,(R (R Z1472 u30 30) u157 157),Z2336,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z795,Z4157,Z795,Z795⟩,(R u28 Z1612 28),Z2462,Z3420⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,(R u65 Z845 65),Z1726,(R u57 Z2490 57)⟩,⟨⟨Z334,Z3941,Z334,Z334⟩,Z1079,(R u101 (R u71 Z1988 71) 101),Z2760⟩,⟨⟨Z503,(R Z4030 u56 56),Z503,Z503⟩,(R u121 Z1274 121),Z2207,(R u121 Z2938 121)⟩,⟨⟨(R u94 Z690 94),Z4104,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u94 Z1542 94),Z2365,Z3253⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,(R u84 Z894 84),Z1814,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z395 1),Z3959,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1132 7),Z2057,Z2796⟩,⟨⟨Z545,Z4048,Z545,Z545⟩,Z1379,Z2264,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z733 71),Z4122,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1562,Z2383,Z3300⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3904,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z948 84),(R u37 Z1885 37),(R u116 Z2630 116)⟩,⟨⟨Z450,(R Z3976 u56 56),Z450,Z450⟩,Z1184,(R u121 Z2106 121),Z2850⟩,⟨⟨(R Z597 u92 92),Z4065,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u60 (R u28 Z1401 28) 60),(R u101 Z2307 101),(R u121 Z3132 121)⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,Z1590,Z2420,Z3328⟩⟩,⟨⟨⟨Z290,Z3922,Z290,Z290⟩,Z1025,(R Z1931 u166 166),(R u37 Z2714 37)⟩,⟨⟨Z476,(R Z4013 u56 56),Z476,Z476⟩,Z1228,Z2155,Z2909⟩,⟨⟨Z641,Z4085,Z641,Z641⟩,Z1499,Z2342,(R u94 Z3200 94)⟩,⟨⟨Z800,(R Z4163 u56 56),Z800,Z800⟩,(R u94 Z1636 94),Z2468,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z805,(R u37 (R u1 Z1666 1) 37),Z2475⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3927,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R u101 Z1937 101),(R u101 Z2732 101)⟩,⟨⟨Z481,Z4019,Z481,Z481⟩,(R u57 Z1244 57),Z2165,(R u57 Z2927 57)⟩,⟨⟨Z652,Z4090,Z652,Z652⟩,(R u94 Z1531 94),Z2347,Z3226⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3690,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u65 Z854 65),Z1753,(R u121 Z2519 121)⟩,⟨⟨(R Z360 u136 136),Z3946,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1092,Z2022,Z2773⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,Z1282,Z2220,(R u121 Z2943 121)⟩,⟨⟨(R u94 Z698 94),Z4109,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u94 Z1547 94),Z2370,Z3258⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z904 84),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u116 Z2579 116)⟩,⟨⟨(R u65 Z415 65),Z3965,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1158 71),(R u57 Z2067 57),Z2806⟩,⟨⟨Z576,Z4053,Z576,Z576⟩,Z1387,(R Z2275 u124 124),(R Z3050 u124 124)⟩,⟨⟨(R u71 Z745 71),Z4130,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1574,Z2392,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3909,(R u84 Z187 84),(R u84 Z187 84)⟩,Z969,(R u101 Z1892 101),(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨Z458,Z4001,Z458,Z458⟩,(R u84 Z1213 84),Z2126,(R u116 Z2886 116)⟩,⟨⟨Z605,Z4070,Z605,Z605⟩,(R u60 (R u28 Z1413 28) 60),(R u101 Z2317 101),(R u121 Z3143 121)⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,Z1597,Z2434,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),Z2482⟩,⟨⟨(R u71 Z322 71),(R Z3931 u56 56),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1070 u69 69),(R u101 Z1941 101),(R u101 Z2740 101)⟩,⟨⟨Z485,Z4023,Z485,Z485⟩,(R u57 Z1251 57),Z2169,(R u121 Z2931 121)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4094,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R u94 Z1535 94),Z2353,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,Z871,Z1760,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z368 71),Z3951,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1100 u30 30) u150 150),Z2048,Z2783⟩,⟨⟨Z529,Z4040,Z529,Z529⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2251,(R u121 Z2978 121)⟩,⟨⟨(R u7 Z714 7),Z4114,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 Z1552 94),Z2374,Z3262⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3895,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z915,Z1845,Z2594⟩,⟨⟨(R u65 Z428 65),Z3969,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1169 71),(R u57 Z2080 57),(R Z2830 u56 56)⟩,⟨⟨Z583,Z4057,Z583,Z583⟩,(R Z1391 u92 92),(R u37 Z2284 37),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z751 71),Z4134,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1582,Z2408,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z264,Z3914,Z264,Z264⟩,(R u84 Z1002 84),(R u101 Z1899 101),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨Z462,Z4005,Z462,Z462⟩,(R u84 Z1220 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u116 Z2896 116)⟩,⟨⟨(R Z625 u5 5),Z4074,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1469 u30 30) u157 157),Z2332,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z790,Z4153,Z790,Z790⟩,Z1605,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z830 1),Z1712,Z2486⟩,⟨⟨(R u71 Z331 71),Z3937,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1971 7) 37),Z2748⟩,⟨⟨Z493,Z4027,Z493,Z493⟩,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4100,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R u94 Z1539 94),Z2359,Z3247⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,Z884,Z1765,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z387,Z3955,Z387,Z387⟩,(R u94 Z1122 94),Z2054,Z2793⟩,⟨⟨Z540,Z4044,Z540,Z540⟩,Z1341,Z2258,(R u121 Z2982 121)⟩,⟨⟨(R u7 Z722 7),Z4119,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1557,Z2380,Z3294⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3901,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z938 u20 20),(R u116 Z1858 116),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z444,Z3973,Z444,Z444⟩,(R u71 Z1175 71),(R u121 Z2096 121),Z2841⟩,⟨⟨Z594,(R Z4061 u56 56),Z594,Z594⟩,(R u28 Z1397 28),(R u37 Z2291 37),(R u57 Z3118 57)⟩,⟨⟨Z762,Z4139,Z762,Z762⟩,Z1586,Z2414,Z3323⟩⟩,⟨⟨⟨Z287,Z3919,Z287,Z287⟩,(R u116 (R u84 Z1012 84) 116),(R u37 Z1907 37),(R u37 Z2703 37)⟩,⟨⟨Z470,Z4010,Z470,Z470⟩,(R u84 Z1225 84),Z2148,(R u116 Z2902 116)⟩,⟨⟨Z631,Z4079,Z631,Z631⟩,(R u94 Z1475 94),Z2339,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z796,(R Z4158 u56 56),Z796,Z796⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2463,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z847 65),Z1728,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z340 7),Z3942,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1080,(R u101 (R u71 Z1997 71) 101),Z2762⟩,⟨⟨Z509,Z4032,Z509,Z509⟩,(R u121 Z1276 121),Z2214,(R u121 Z2939 121)⟩,⟨⟨(R u94 Z694 94),Z4105,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u94 Z1543 94),Z2366,Z3254⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,Z895,Z1817,(R u116 Z2568 116)⟩,⟨⟨(R u1 Z396 1),Z3961,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1145 7),Z2059,Z2799⟩,⟨⟨Z546,Z4049,Z546,Z546⟩,Z1381,Z2267,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z736 71),Z4123,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1563,Z2385,Z3304⟩⟩,⟨⟨⟨Z182,Z3905,Z182,Z182⟩,(R u84 Z950 84),(R u37 (R Z1888 u5 5) 37),Z2646⟩,⟨⟨Z451,Z3978,Z451,Z451⟩,Z1196,Z2112,Z2853⟩,⟨⟨(R Z598 u92 92),Z4066,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u60 (R u28 Z1404 28) 60),(R u101 Z2310 101),(R u121 Z3136 121)⟩,⟨⟨Z772,(R Z4143 u56 56),Z772,Z772⟩,Z1591,Z2424,Z3352⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3923,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1028,(R u101 Z1932 101),(R u37 Z2716 37)⟩,⟨⟨Z477,Z4015,Z477,Z477⟩,Z1232,Z2156,(R u57 Z2923 57)⟩,⟨⟨(R Z646 u69 69),Z4086,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 Z1527 94),Z2343,(R u94 Z3204 94)⟩,⟨⟨Z801,(R Z4164 u56 56),Z801,Z801⟩,Z1641,Z2470,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,Z806,(R u37 (R u1 Z1672 1) 37),Z2476⟩,⟨⟨(R u71 Z319 71),Z3928,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1060,(R u101 Z1938 101),(R u101 Z2734 101)⟩,⟨⟨Z482,Z4020,Z482,Z482⟩,(R u57 Z1245 57),Z2166,(R u57 Z2928 57)⟩,⟨⟨Z653,Z4091,Z653,Z653⟩,(R u94 Z1532 94),Z2348,Z3231⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z856 65),Z1755,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1095,Z2029,(R Z2776 u56 56)⟩,⟨⟨Z523,Z4037,Z523,Z523⟩,Z1288,Z2221,(R u121 Z2944 121)⟩,⟨⟨Z700,(R Z4110 u56 56),Z700,Z700⟩,(R u94 Z1549 94),Z2371,Z3259⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z905 84),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u116 Z2580 116)⟩,⟨⟨(R u65 Z421 65),Z3966,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1163 71),(R u57 Z2070 57),Z2817⟩,⟨⟨Z577,Z4054,Z577,Z577⟩,(R Z1388 u92 92),Z2276,Z3105⟩,⟨⟨(R u71 Z746 71),Z4131,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1578,Z2394,(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z189,Z3910,Z189,Z189⟩,(R u84 Z997 84),(R u101 Z1895 101),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,(R u84 Z1215 84),Z2135,Z2888⟩,⟨⟨Z609,Z4071,Z609,Z609⟩,(R u28 (R Z1415 u20 20) 28),Z2325,(R u121 Z3144 121)⟩,⟨⟨Z783,(R Z4149 u56 56),Z783,Z783⟩,Z1598,Z2435,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3583,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),Z2483⟩,⟨⟨(R u71 Z327 71),(R Z3932 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1072 u69 69),Z1957,(R u101 Z2742 101)⟩,⟨⟨Z486,Z4024,Z486,Z486⟩,(R u57 Z1253 57),Z2170,(R u121 Z2932 121)⟩,⟨⟨(R (R Z675 u30 30) u142 142),(R Z4095 u56 56),(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R u94 Z1536 94),Z2354,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3743,(R u65 Z66 65),(R u65 Z66 65)⟩,Z873,Z1761,Z2537⟩,⟨⟨(R u71 Z369 71),Z3952,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1104 94),Z2051,Z2784⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,(R u94 Z1319 94),Z2253,(R u121 Z2979 121)⟩,⟨⟨(R u7 Z716 7),Z4115,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1553,Z2375,Z3263⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,Z917,(R u116 Z1852 116),Z2606⟩,⟨⟨Z436,Z3970,Z436,Z436⟩,(R u71 Z1171 71),(R u57 Z2083 57),Z2834⟩,⟨⟨Z585,Z4058,Z585,Z585⟩,(R Z1392 u92 92),(R u37 Z2285 37),(R u57 Z3112 57)⟩,⟨⟨Z754,Z4135,Z754,Z754⟩,Z1583,Z2409,Z3319⟩⟩,⟨⟨⟨Z267,Z3915,Z267,Z267⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1901 101),(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨Z464,Z4007,Z464,Z464⟩,(R u84 Z1221 84),(R (R Z2142 u58 58) u170 170),(R u116 Z2897 116)⟩,⟨⟨Z626,(R Z4075 u56 56),Z626,Z626⟩,(R (R Z1470 u30 30) u157 157),Z2333,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z791,(R Z4154 u56 56),Z791,Z791⟩,Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z840 65),Z1723,Z2487⟩,⟨⟨(R u71 Z332 71),Z3938,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,(R u37 (R u7 Z1973 7) 37),Z2753⟩,⟨⟨Z496,Z4028,Z496,Z496⟩,(R u121 Z1270 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨(R u94 Z681 94),Z4101,(R u94 Z681 94),(R u94 Z681 94)⟩,(R u94 Z1540 94),Z2361,Z3251⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z891 84),Z1773,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z389 1),(R Z3956 u56 56),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1125,Z2055,Z2794⟩,⟨⟨Z541,Z4045,Z541,Z541⟩,(R (R Z1367 u59 59) u155 155),Z2260,(R Z2998 u124 124)⟩,⟨⟨(R u7 Z723 7),Z4120,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1559,Z2381,Z3298⟩⟩,⟨⟨⟨Z178,Z3902,Z178,Z178⟩,(R u84 Z944 84),(R u116 Z1861 116),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z446,Z3974,Z446,Z446⟩,Z1177,(R u121 Z2100 121),Z2843⟩,⟨⟨(R Z595 u92 92),Z4063,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u60 (R u28 Z1398 28) 60),(R Z2299 u173 173),(R u57 Z3123 57)⟩,⟨⟨Z768,Z4140,Z768,Z768⟩,Z1588,Z2415,Z3324⟩⟩,⟨⟨⟨Z288,Z3920,Z288,Z288⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1910 37),(R u37 Z2710 37)⟩,⟨⟨Z472,Z4011,Z472,Z472⟩,(R u84 Z1226 84),Z2150,(R u116 Z2903 116)⟩,⟨⟨Z637,Z4080,Z637,Z637⟩,(R u94 Z1476 94),Z2340,(R u94 Z3193 94)⟩,⟨⟨Z797,Z4160,Z797,Z797⟩,(R u94 Z1634 94),Z2465,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z849 65),Z1729,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z341 7),Z3943,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1083,(R u101 (R u71 Z1999 71) 101),Z2770⟩,⟨⟨Z514,Z4033,Z514,Z514⟩,(R u121 Z1277 121),Z2217,(R u121 Z2940 121)⟩,⟨⟨(R u94 Z695 94),Z4106,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u94 Z1544 94),Z2367,Z3255⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3821,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z899,Z1818,Z2573⟩,⟨⟨(R u1 Z398 1),Z3962,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1146 7),Z2060,Z2801⟩,⟨⟨(R (R Z568 u44 44) u140 140),Z4050,(R (R Z568 u44 44) u140 140),(R (R Z568 u44 44) u140 140)⟩,Z1384,(R Z2270 u124 124),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z739 71),(R Z4124 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1566,Z2386,Z3305⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3906,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z952 84),(R u101 Z1889 101),(R u116 Z2674 116)⟩,⟨⟨Z452,Z3979,Z452,Z452⟩,(R (R Z1207 u20 20) u56 56),Z2117,Z2855⟩,⟨⟨Z599,Z4067,Z599,Z599⟩,(R u28 Z1406 28),(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨⟨Z773,Z4145,Z773,Z773⟩,Z1592,Z2427,Z3353⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3924,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1032,(R u101 Z1933 101),(R u37 Z2719 37)⟩,⟨⟨Z478,Z4016,Z478,Z478⟩,Z1235,Z2158,(R u57 Z2924 57)⟩,⟨⟨(R Z647 u69 69),Z4087,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1528 94),Z2344,Z3205⟩,⟨⟨Z802,Z4167,Z802,Z802⟩,(R u94 Z1646 94),Z2472,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,(R u37 (R u1 Z1677 1) 37),Z2477⟩,⟨⟨(R u71 Z320 71),Z3929,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1062,(R u101 Z1939 101),(R u101 Z2736 101)⟩,⟨⟨Z483,Z4021,Z483,Z483⟩,(R u57 Z1248 57),Z2167,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z656,Z4092,Z656,Z656⟩,(R u94 Z1533 94),Z2349,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,(R u65 Z63 65),(R u65 Z63 65)⟩,Z859,Z1758,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z365 71),Z3948,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1097 u30 30) u150 150),(R Z2034 u56 56),Z2780⟩,⟨⟨Z525,Z4038,Z525,Z525⟩,(R u28 Z1290 28),Z2222,(R u121 Z2945 121)⟩,⟨⟨Z705,Z4112,Z705,Z705⟩,(R u94 Z1550 94),Z2372,Z3260⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z906 84),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u116 Z2583 116)⟩,⟨⟨(R u65 Z424 65),Z3967,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),(R u57 Z2074 57),Z2824⟩,⟨⟨Z579,Z4055,Z579,Z579⟩,(R Z1389 u92 92),(R u37 Z2278 37),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z748 71),Z4132,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1580,Z2401,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z247,Z3912,Z247,Z247⟩,(R u84 Z999 84),(R u101 Z1896 101),(R u116 Z2685 116)⟩,⟨⟨Z460,Z4003,Z460,Z460⟩,Z1217,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u116 Z2891 116)⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,Z1447,Z2329,(R u121 Z3149 121)⟩,⟨⟨Z785,Z4151,Z785,Z785⟩,Z1600,Z2450,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3609,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),Z2484⟩,⟨⟨(R u71 Z328 71),Z3935,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1073 u69 69),Z1958,(R u101 Z2745 101)⟩,⟨⟨Z487,Z4025,Z487,Z487⟩,(R u57 Z1254 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨⟨(R (R Z676 u30 30) u142 142),(R Z4096 u56 56),(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R u94 Z1537 94),Z2356,(R (R Z3237 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R u65 Z67 65),(R u65 Z67 65)⟩,Z882,Z1762,Z2541⟩,⟨⟨(R u71 Z370 71),Z3953,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 Z1119 94),Z2052,Z2788⟩,⟨⟨Z535,Z4042,Z535,Z535⟩,(R u94 Z1331 94),Z2254,(R u121 Z2980 121)⟩,⟨⟨(R u7 Z719 7),Z4117,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1555,Z2378,Z3292⟩⟩,⟨⟨⟨Z156,Z3897,Z156,Z156⟩,Z932,(R u116 Z1854 116),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z440,Z3971,Z440,Z440⟩,(R u71 Z1172 71),Z2086,Z2836⟩,⟨⟨Z590,Z4059,Z590,Z590⟩,Z1393,(R u37 Z2287 37),(R u57 Z3116 57)⟩,⟨⟨Z758,(R Z4136 u56 56),Z758,Z758⟩,Z1584,Z2411,Z3321⟩⟩,⟨⟨⟨Z284,Z3916,Z284,Z284⟩,(R u116 (R u84 Z1006 84) 116),(R u101 (R Z1904 u69 69) 101),(R (R u116 Z2694 116) u124 124)⟩,⟨⟨Z467,Z4008,Z467,Z467⟩,Z1223,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u116 Z2898 116)⟩,⟨⟨Z628,Z4077,Z628,Z628⟩,(R (R Z1471 u30 30) u157 157),Z2335,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z794,Z4156,Z794,Z794⟩,(R u28 Z1611 28),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z843 65),Z1724,Z2488⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3939,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1077,(R u37 (R u7 Z1974 7) 37),Z2758⟩,⟨⟨Z497,Z4029,Z497,Z497⟩,(R u121 Z1271 121),Z2203,(R u121 Z2937 121)⟩,⟨⟨(R u94 Z688 94),Z4102,(R u94 Z688 94),(R u94 Z688 94)⟩,(R u94 Z1541 94),Z2362,Z3252⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z892 84),Z1813,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z392 1),Z3958,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1129,Z2056,Z2795⟩,⟨⟨Z544,(R Z4046 u56 56),Z544,Z544⟩,Z1378,Z2262,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z725 7),Z4121,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1560,Z2382,Z3299⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3903,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z945 84),Z1866,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z447,Z3975,Z447,Z447⟩,Z1182,(R u121 Z2102 121),Z2847⟩,⟨⟨(R Z596 u92 92),Z4064,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 Z1400 28),(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨⟨Z770,Z4141,Z770,Z770⟩,Z1589,Z2418,Z3327⟩⟩,⟨⟨⟨Z289,Z3921,Z289,Z289⟩,Z1023,(R u37 Z1913 37),(R u37 Z2712 37)⟩,⟨⟨Z473,Z4012,Z473,Z473⟩,(R u84 Z1227 84),Z2154,(R u116 Z2904 116)⟩,⟨⟨Z638,Z4084,Z638,Z638⟩,(R u94 Z1477 94),Z2341,(R u94 Z3199 94)⟩,⟨⟨Z799,Z4161,Z799,Z799⟩,(R u94 Z1635 94),Z2466,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z851 65),Z1734,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z343 7),Z3944,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1088,(R u101 (R u71 Z2000 71) 101),Z2771⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,(R u121 Z1279 121),Z2218,(R u121 Z2941 121)⟩,⟨⟨Z696,Z4107,Z696,Z696⟩,(R u94 Z1545 94),Z2368,Z3256⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z901 84),Z1819,Z2577⟩,⟨⟨(R u1 Z401 1),Z3963,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1148 7),Z2061,Z2804⟩,⟨⟨Z573,Z4051,Z573,Z573⟩,Z1385,(R Z2273 u124 124),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z740 71),(R Z4125 u56 56),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1568,Z2388,Z3306⟩⟩,⟨⟨⟨Z185,Z3907,Z185,Z185⟩,Z958,(R u101 Z1890 101),(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨Z453,Z3999,Z453,Z453⟩,(R u84 Z1209 84),Z2122,Z2856⟩,⟨⟨Z600,Z4068,Z600,Z600⟩,(R u60 (R u28 Z1407 28) 60),(R u101 Z2313 101),(R u121 Z3138 121)⟩,⟨⟨Z774,Z4146,Z774,Z774⟩,Z1594,Z2430,Z3357⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3925,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1046 u5 5),(R u101 Z1934 101),(R Z2722 u181 181)⟩,⟨⟨Z479,Z4017,Z479,Z479⟩,(R u57 Z1239 57),Z2161,(R u57 Z2925 57)⟩,⟨⟨(R Z649 u69 69),Z4088,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1529 94),Z2345,Z3211⟩,⟨Z803,(R u94 Z1647 94),Z2473,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
