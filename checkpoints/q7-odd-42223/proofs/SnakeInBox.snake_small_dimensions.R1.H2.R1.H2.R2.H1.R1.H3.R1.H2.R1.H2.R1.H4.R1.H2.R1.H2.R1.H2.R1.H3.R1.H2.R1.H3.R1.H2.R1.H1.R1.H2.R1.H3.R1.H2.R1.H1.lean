import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2481200 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080971816) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 745551) (lf 4501501009324950700074)) (node (node (lf 647199) (lf 14362001475) (lf 647199) (lf 647199)) (lf 11879702699) (lf 414379549934633028) (lf 1859795)) (node (lf 84022336846697872777953286) (lf 9076653868811560468630) (lf 14967070931) (lf 17248821441)) (node (lf 12819095707) (lf 35738289045536) (lf 6778806307) (lf 3285391))) (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 5436448837) (lf 130307497500845)) (node (node (lf 2951695242168969035784) (lf 15301640271) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11215841098488869093392) (lf 119311441649815) (lf 8523800663)) (node (lf 18143619751945) (lf 12819325099) (lf 123709890928797) (lf 3162383)) (node (lf 106113677910169) (lf 1613893) (lf 9003074085041039229124) (lf 12214919222))) (node (node (node (lf 319495) (lf 14362771542) (lf 319495) (lf 319495)) (lf 128104984289445) (lf 1695943) (lf 16040960177)) (node (lf 1220629) (lf 3691405331) (lf 48934106505241) (lf 8255135803)) (node (lf 7969822190145161576596) (lf 864793395117523100) (lf 105785658223678075989245982) (lf 3227943)) (node (lf 3422871587) (lf 125908377182341) (lf 8781695141208057757862) (lf 10470227992))) (node (node (node (lf 92919001325701) (lf 123157785346106) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064430763) (lf 5839167571) (lf 811091)) (node (lf 117110136316053) (lf 34638307581975) (lf 123709622493385) (lf 572024230804963390)) (node (lf 10537312397) (lf 106115691405495) (lf 436900846807679008) (lf 3244363)) (node (lf 95119098552483) (lf 3837319128084159971396) (lf 128108608659657) (lf 1474716)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 12175328519692063703106) (lf 59930565189677)) (node (node (lf 1433745) (lf 15302418532) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 9003002018649834406084) (lf 2007269)) (node (lf 118207768879251) (lf 106115288719513) (lf 1810525) (lf 3227907)) (node (lf 14966841503) (lf 35738289045536) (lf 15772459235) (lf 3187075))) (node (node (node (lf 4630814725) (lf 123156845821996) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 7315496973) (lf 13503516619794991923246)) (node (node (lf 14026940553) (lf 125358553464916) (lf 14026940553) (lf 14026940553)) (lf 11879702697) (lf 9076770979996205891734) (lf 7986667575)) (node (lf 396334361072533512) (lf 1532085) (lf 14832803997) (lf 3293455)) (node (lf 106113677893785) (lf 46734143692805) (lf 9003074083391570215076) (lf 1597575))) (node (node (node (lf 1368199) (lf 17047126142) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 53331750395921) (lf 1153052362330144944)) (node (lf 1243039678052057092) (lf 12550840499) (lf 5973385289) (lf 2056379)) (node (lf 1269787) (lf 35738356244511) (lf 140202833862871) (lf 3178801)) (node (lf 12013838499) (lf 1630279) (lf 1908841) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 13087801408) (lf 110511187435657) (lf 110511187435657)) (lf 216197523944275980) (lf 5839151123) (lf 2023669)) (node (lf 117110136283269) (lf 531454995955236886) (lf 1008925627905638600) (lf 9445881521099734106334)) (node (lf 2214846491) (lf 140200686117039) (lf 123710025179345) (lf 3342673)) (node (lf 125906229436579) (lf 114912455614661) (lf 128108608430249) (lf 1278019)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 127004935774371) (lf 1925325) (lf 15906726117)) (node (node (lf 927837191354318982) (lf 117661166649416) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 9003002017000365523092) (lf 16443547829)) (node (lf 118209782145171) (lf 864792845495992472) (lf 1567305453124927564) (lf 3293443)) (node (lf 53330676293663) (lf 565315) (lf 15772442787) (lf 1278087))) (node (node (node (lf 10000375941) (lf 12483723322) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 13758931085) (lf 17114718439)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 53332287348821) (lf 16577781975)) (node (lf 119307280507029) (lf 12953493661) (lf 69825498701915) (lf 3227925)) (node (lf 123705863905425) (lf 97926090784102505085681668) (lf 61029808136231) (lf 14362001415))) (node (node (node (lf 40134925950981) (lf 117659958689846) (lf 40134925950981) (lf 40134925950981)) (lf 32438613270563) (lf 123709085556937) (lf 1153051262549885104)) (node (lf 99516339626131) (lf 12282388643) (lf 6510288921) (lf 2105565)) (node (lf 102814874558611) (lf 69823350956087) (lf 140202699579551) (lf 3178821)) (node (lf 1351717) (lf 127008023060679) (lf 7047274569) (lf 109961363914776))) (node (node (node (lf 7379454313395251101828) (lf 116561118134336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611185293) (lf 14698586323) (lf 2007219)) (node (lf 1237015) (lf 105015642742935) (lf 1794139) (lf 9445881518900173848766)) (node (lf 4228112407) (lf 140200551866543) (lf 9445746397716005191888) (lf 3244381)) (node (lf 125905424130181) (lf 8560262142083443769540) (lf 15638012073) (lf 1695900)))) (node (node (node (node (lf 1089541) (lf 12081004588) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 1925315) (lf 1941709)) (node (node (lf 2214731785) (lf 139651399532616) (lf 2214731785) (lf 2214731785)) (lf 35737416605737) (lf 4353854988144777773078) (lf 974951)) (node (lf 1253401) (lf 279255615845777434) (lf 14832853205) (lf 3211529)) (node (lf 53330676293649) (lf 1614019) (lf 486445941139456068) (lf 11543830572))) (node (node (node (lf 13221666949) (lf 13423247432) (lf 13221666949) (lf 13221666949)) (lf 101716168335497) (lf 647239) (lf 140203773485231)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 12953460881) (lf 53332287348809) (lf 8523833451)) (node (lf 119309428007061) (lf 12148121757) (lf 69825498701855) (lf 3178785)) (node (lf 8265006124671624773776) (lf 125908377215173) (lf 4353927054535982366758) (lf 15301640199))) (node (node (node (lf 79790579942186610048679940) (lf 13087752250) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204227498147) (lf 14027399313) (lf 974899)) (node (lf 99516339658901) (lf 6863008549520194945170) (lf 119311441764505) (lf 69827243663423)) (node (lf 981886983952621714) (lf 69823216705567) (lf 1843297) (lf 3227975)) (node (lf 55528357437477) (lf 1646665) (lf 7047258153) (lf 126454038577176))) (node (node (node (lf 918828892453707908) (lf 126456722931776) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 14698569875) (lf 2023603)) (node (lf 47830836387863) (lf 9076653869361651925158) (lf 6376087635) (lf 17249067233)) (node (lf 10805829783) (lf 7084410014100092207262) (lf 9445746396616225063072) (lf 3318163)) (node (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 7315742763) (lf 15302099044))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 876623) (lf 16040960235)) (node (node (lf 647215) (lf 14362894422) (lf 647215) (lf 647215)) (lf 12819243183) (lf 414379549934632980) (lf 1859763)) (node (lf 84023517438318590189256710) (lf 101717107974313) (lf 16846151899) (lf 3162371)) (node (lf 14966579355) (lf 4362584112) (lf 7181492323) (lf 3309935))) (node (node (node (lf 2483134469) (lf 109962706092076) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 6241787981) (lf 1957999)) (node (node (lf 11879456909) (lf 15302516836) (lf 11879456909) (lf 11879456909)) (lf 97318524526761) (lf 9076798002144061571270) (lf 8523800631)) (node (lf 396334361072549908) (lf 9224227823600260169882) (lf 15101305037) (lf 3211535)) (node (lf 123705863954585) (lf 46734412161093) (lf 9003074085041039229092) (lf 12483354682))) (node (node (node (lf 581639) (lf 15033860192) (lf 581639) (lf 581639)) (lf 128104447385737) (lf 1827023) (lf 15906709713)) (node (lf 46730922074131) (lf 3959840803) (lf 5973401625) (lf 2089211)) (node (lf 7969822186296669536392) (lf 1564735) (lf 123710025195735) (lf 3309863)) (node (lf 3422904355) (lf 7822338331541218279556) (lf 9076843046387410583718) (lf 92369177608216))) (node (node (node (lf 110511187370117) (lf 125356808634426) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 6107603027) (lf 811059)) (node (lf 99516339626117) (lf 279253416822489110) (lf 123709622493337) (lf 572024230268092478)) (node (lf 121506572181645) (lf 106115691372719) (lf 436899747296051232) (lf 3260747)) (node (lf 99517145063587) (lf 3837319124235667931144) (lf 128108608659625) (lf 12215091254)))) (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 88858040197222780681601030) (lf 1695949) (lf 59930162339885)) (node (node (lf 1302663) (lf 15436636262) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 8117540287063797563540) (lf 2007253)) (node (lf 100615985504407) (lf 101717107875993) (lf 53332555817045) (lf 3252619)) (node (lf 8191210140627843104918) (lf 4362469408) (lf 15369789603) (lf 3219847))) (node (node (node (lf 10000343173) (lf 125355869110316) (lf 10000343173) (lf 10000343173)) (lf 468400752277372936) (lf 14027432133) (lf 13503584176538449985582)) (node (node (lf 11879587985) (lf 126458065109076) (lf 11879587985) (lf 11879587985)) (lf 12953460911) (lf 9076798002144061472918) (lf 17114783975)) (node (lf 88520954929301) (lf 12550774941) (lf 14832738461) (lf 3326223)) (node (lf 123705863938201) (lf 55530236715013) (lf 9003074085041038983332) (lf 13422878792))) (node (node (node (lf 1630343) (lf 102266795671606) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 53331750363153) (lf 1071986469257216176)) (node (lf 86321931657363) (lf 12148170915) (lf 5973385241) (lf 17114816747)) (node (lf 87421711769747) (lf 69823350956091) (lf 140202833862815) (lf 3260721)) (node (lf 11476983971) (lf 56630687899719) (lf 7047274597) (lf 102264782405656))) (node (node (node (lf 110512261177481) (lf 109964048269376) (lf 110512261177481) (lf 110512261177481)) (lf 486415151055323172) (lf 6107586579) (lf 2056437)) (node (lf 6641530511650192507012) (lf 531458844581478422) (lf 1008925627905638552) (lf 9445881521099734106302)) (node (lf 2214846487) (lf 105015911309487) (lf 123709890961617) (lf 3293523)) (node (lf 125905692598437) (lf 110514274869385) (lf 15638241481) (lf 1597596)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 1794255) (lf 130307900350637)) (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (lf 26941189365801) (lf 9003002018649834291348) (lf 16443416757)) (node (lf 118209782210711) (lf 864792845361676440) (lf 1567303803656110156) (lf 3326211)) (node (lf 35736342700049) (lf 581699) (lf 1876069) (lf 11274616839))) (node (node (node (lf 11074117765) (lf 12886376512) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 15906611405) (lf 16040911023)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 48934106603593) (lf 16577781943)) (node (lf 88520954929289) (lf 1581237) (lf 53332690034719) (lf 3211543)) (node (lf 123708011454617) (lf 97926681079912863791333380) (lf 4353927054535982596166) (lf 14362402902))) (node (node (node (lf 22541666230281) (lf 125356540198966) (lf 22541666230281) (lf 22541666230281)) (lf 58827831877675) (lf 15101206733) (lf 1007735)) (node (lf 117108525670547) (lf 12282388627) (lf 5973286937) (lf 1153058959936815324)) (node (lf 102815008776339) (lf 69823350956079) (lf 8265145767599913156766) (lf 3195205)) (node (lf 24741763391523) (lf 7896134315035445444742) (lf 7047274537) (lf 116558433779736))) (node (node (node (lf 1207006482650996740) (lf 117660629778496) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8707655931444491223180) (lf 14295916691) (lf 2056439)) (node (lf 30238247673875) (lf 135802505322663) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 6375596055) (lf 140200551866527) (lf 9445746397716005191840) (lf 3277149)) (node (lf 125905692565637) (lf 7969930299079227113608) (lf 1049465172316979368) (lf 14228357204)))) (node (node (node (node (lf 872488965) (lf 100067101294636) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 1925339) (lf 1941677)) (node (node (lf 5435957257) (lf 14228774996) (lf 5435957257) (lf 5435957257)) (lf 26941055115281) (lf 4353827965996922093590) (lf 974935)) (node (lf 18143619768341) (lf 549473243359494186) (lf 14832853149) (lf 3227913)) (node (lf 10625756950164884619280) (lf 1630403) (lf 486445941139456036) (lf 1474567))) (node (node (node (lf 13221798021) (lf 1474639) (lf 13221798021) (lf 13221798021)) (lf 128105521160359) (lf 778319) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 6510288983) (lf 8523833435)) (node (lf 119309428072601) (lf 1482925) (lf 69825364451415) (lf 3277089)) (node (lf 1335331) (lf 117111478853765) (lf 128108608413863) (lf 15301927012))) (node (node (node (lf 79791760533807327459983364) (lf 109963645616186) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082649251) (lf 15101206673) (lf 1007715)) (node (lf 117108525703317) (lf 12148056213) (lf 123709622509769) (lf 69826438225983)) (node (lf 10805813403) (lf 69823216672815) (lf 53332690051105) (lf 3342663)) (node (lf 55528088969221) (lf 44535120453701) (lf 57731139051561) (lf 139648178307096))) (node (node (node (lf 253969) (lf 139650862661696) (lf 253969) (lf 253969)) (lf 4228243495) (lf 8043744303020015894674) (lf 2056419)) (node (lf 47832447000599) (lf 9076653869361651925142) (lf 8255168603) (lf 17249067201)) (node (lf 12819112095) (lf 9371810785588751483038) (lf 1859683) (lf 3342687)) (node (lf 1368103) (lf 8560262142083443753096) (lf 7449960547) (lf 15436316774))))) (node (node (node (node (node (lf 1106053) (lf 102265856147496) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 745539) (lf 9224444023324234498218)) (node (node (lf 9961593105864873607174) (lf 15033983072) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 396363501956268052) (lf 1728691)) (node (lf 87421443301523) (lf 101717107974297) (lf 14967070875) (lf 3187075)) (node (lf 12819095703) (lf 4362584096) (lf 6913024035) (lf 3342703))) (node (node (node (lf 2483200005) (lf 13892943916) (lf 2483200005) (lf 2483200005)) (lf 216195324652584968) (lf 6241755205) (lf 69826438324327)) (node (node (lf 10805715081) (lf 117661971955796) (lf 10805715081) (lf 10805715081)) (lf 11879702701) (lf 8191327264458147414166) (lf 7986798679)) (node (lf 396330512580509704) (lf 1581243) (lf 15101304989) (lf 3244303)) (node (lf 123708011454623) (lf 55530505183301) (lf 8707908163813707907236) (lf 12885426183))) (node (node (node (lf 1122439) (lf 15302295652) (lf 1122439) (lf 1122439)) (lf 128105521225897) (lf 1958095) (lf 15906513073)) (node (lf 46730922074117) (lf 3959840787) (lf 53332287332425) (lf 2056427)) (node (lf 7969822190145161576584) (lf 35738356244535) (lf 140202833862875) (lf 3326247)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 9076870068535266164902) (lf 94568200896536))) (node (node (node (lf 110512261111941) (lf 126456320278586) (lf 110512261111941) (lf 110512261111941)) (lf 26941055131685) (lf 5704933395) (lf 679987)) (node (lf 117108525670533) (lf 531458844581576742) (lf 119311307448473) (lf 572022031244836926)) (node (lf 8117288054694580748428) (lf 106115691372703) (lf 123710025212121) (lf 3342667)) (node (lf 125905424130211) (lf 3837319128084159971336) (lf 15638257865) (lf 12483526714)))) (node (node (node (node (lf 1204359) (lf 13892911144) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 1679555) (lf 15906726117)) (node (node (lf 1433735) (lf 17047249022) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 9003002018649834406036) (lf 2007221)) (node (lf 118209782161559) (lf 101716973658265) (lf 53332555767885) (lf 3260675)) (node (lf 1318945) (lf 12953575601) (lf 15772475619) (lf 10201653272))) (node (node (node (lf 11074084997) (lf 139649520484396) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 14832738501) (lf 16040943847)) (node (node (lf 14027071633) (lf 139652204838996) (lf 14027071633) (lf 14027071633)) (lf 97318390276241) (lf 9076798001593970114710) (lf 17114783959)) (node (lf 84122774184073) (lf 1532077) (lf 1826911) (lf 3178773)) (node (lf 123705863938193) (lf 55531042086981) (lf 1892455) (lf 1695879))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 12396576851988690042896) (lf 1153052362329948336)) (node (lf 99516071190675) (lf 12148170899) (lf 6510288969) (lf 17114816731)) (node (lf 102815008792731) (lf 35738356211759) (lf 140202699612375) (lf 3277119)) (node (lf 15235080355) (lf 98530627489893313900199942) (lf 57731273498697) (lf 105563317338136))) (node (node (node (lf 110512261243017) (lf 12885549120) (lf 110512261243017) (lf 110512261243017)) (lf 486415151055323148) (lf 102157552558725185994768402) (lf 2007267)) (node (lf 7822230218758660702340) (lf 105015642841255) (lf 977398781112287384) (lf 9445881521099733975230)) (node (lf 4228128799) (lf 105015911309471) (lf 141302345441489) (lf 3178845)) (node (lf 99517145063557) (lf 119310502125705) (lf 15638241449) (lf 13423050824)))) (node (node (node (node (lf 1597603) (lf 125355600674856) (lf 1597603) (lf 1597603)) (lf 127005338443943) (lf 1925327) (lf 1941733)) (node (node (lf 2214731789) (lf 125357748158536) (lf 2214731789) (lf 2214731789)) (lf 35737416622125) (lf 1761367) (lf 2023543)) (node (lf 6715326495144419672198) (lf 1531963) (lf 123709890978005) (lf 3350935)) (node (lf 53328528744465) (lf 680003) (lf 59930430971973) (lf 11275395112))) (node (node (node (lf 13221601413) (lf 1474627) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 14832738445) (lf 17114718383)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 12953460905) (lf 5973401685) (lf 16577650871)) (node (lf 119307817394327) (lf 1581229) (lf 69825498701911) (lf 3227927)) (node (lf 123708011454609) (lf 117111747322053) (lf 4353927054535982596134) (lf 15033171975))) (node (node (node (lf 40134926016521) (lf 139650191573046) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318601250) (lf 15101206729) (lf 974947)) (node (lf 117110136283283) (lf 12550824099) (lf 123709622509781) (lf 2089087)) (node (lf 837756402579759250) (lf 69823350956063) (lf 9371954918371161129118) (lf 3227973)) (node (lf 55528357404707) (lf 8486430125394151096454) (lf 57731273269289) (lf 117657945423896))) (node (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 14698602707) (lf 2023651)) (node (lf 47830433718291) (lf 135801968320663) (lf 6241869907) (lf 2105599)) (node (lf 6375858207) (lf 140200551833775) (lf 9445746397716005126304) (lf 3211615)) (node (lf 125906229436549) (lf 8560226109437932765320) (lf 1925227) (lf 14362574934)))) (node (node (node (node (lf 1409359877) (lf 102266124582956) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 15906676941)) (node (node (lf 3288604689) (lf 14362001487) (lf 3288604689) (lf 3288604689)) (lf 35737416605713) (lf 4353854988144777674774) (lf 974903)) (node (lf 13745439023113) (lf 549473243359494170) (lf 123709890928845) (lf 3178765)) (node (lf 88521357631641) (lf 1728707) (lf 468429893160960036) (lf 1474695))) (node (node (node (lf 73735) (lf 1695924) (lf 73735) (lf 73735)) (lf 128104447402121) (lf 909391) (lf 16040960233)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 53332287348761) (lf 8523833403)) (node (lf 6789122479188201341064) (lf 1482909) (lf 69825364418591) (lf 3309861)) (node (lf 2617548835) (lf 125907571875973) (lf 9076870068535266394310) (lf 15436144742))) (node (node (node (lf 79791760605864921497911300) (lf 116560715481146) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 837765199746654370) (lf 8265082710607389065360) (lf 1007699)) (node (lf 99516071190661) (lf 9002839869819446395028) (lf 123709622509721) (lf 572024230805094494)) (node (lf 10537361557) (lf 69823216672799) (lf 436900847076180048) (lf 3162443)) (node (lf 55528357404677) (lf 40136939708425) (lf 7047028777) (lf 11275567144))) (node (node (node (lf 647185) (lf 13423370312) (lf 647185) (lf 647185)) (lf 7449468967) (lf 1744981) (lf 2056403)) (node (lf 47832446984211) (lf 9076626847213796245654) (lf 14967087323) (lf 2105569)) (node (lf 14966595743) (lf 1581121) (lf 6913040483) (lf 3211631)) (node (lf 30239321546787) (lf 647245) (lf 8255299691) (lf 17046929534))))) (node (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 876635) (lf 1941613)) (node (node (lf 1302673) (lf 15301640259) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 414379549934518292) (lf 9224480056518695862450)) (node (lf 100615582834835) (lf 106115288719529) (lf 9224371956933029675162) (lf 3195139)) (node (lf 14966579351) (lf 35738289045536) (lf 15504023779) (lf 3252619))) (node (node (node (lf 4630683653) (lf 117659287601196) (lf 4630683653) (lf 4630683653)) (lf 468400752277372964) (lf 5167947789) (lf 69826438291503)) (node (node (lf 11879456905) (lf 123159530176596) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 9076798002144061571222) (lf 7986798647)) (node (lf 396334361072549896) (lf 12550840477) (lf 14832804045) (lf 3260687)) (node (lf 88521223381137) (lf 55531042054213) (lf 9003056068993060733092) (lf 12886007872))) (node (node (node (lf 1237127) (lf 15436513382) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 1712209) (lf 1153052362330144976)) (node (lf 1243006692703223812) (lf 12282405043) (lf 6510288981) (lf 2056411)) (node (lf 7969822190145161560200) (lf 35738356244527) (lf 123710025195679) (lf 3195179)) (node (lf 11476967587) (lf 8412670172895966150788) (lf 9076870067985174806694) (lf 12080840728))) (node (node (node (lf 92919001391241) (lf 12885450816) (lf 92919001391241) (lf 92919001391241)) (lf 59926672416805) (lf 6107619411) (lf 549504032302579762)) (node (lf 117110136348821) (lf 531458844581576726) (lf 123709622395033) (lf 140204310388927)) (node (lf 1302559) (lf 140200686117047) (lf 123710025212113) (lf 3178833)) (node (lf 125905692565667) (lf 3837319128084159954952) (lf 15638257833) (lf 12886179904)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 100616656707747) (lf 1794253) (lf 1941739)) (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 9002984002601856041108) (lf 16443547861)) (node (lf 100615985488019) (lf 106115288604825) (lf 12839366271999406669900) (lf 3285391)) (node (lf 35736342749209) (lf 9445602264933327044768) (lf 15504007331) (lf 1277959))) (node (node (node (lf 13221568645) (lf 12215287862) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 15906480325) (lf 17114718443)) (node (node (lf 14027202705) (lf 123159664394326) (lf 14027202705) (lf 14027202705)) (lf 11879686313) (lf 1777753) (lf 17114783927)) (node (lf 101715094462613) (lf 1532061) (lf 53332690034775) (lf 3195157)) (node (lf 106113677861009) (lf 55531042021381) (lf 61029808365639) (lf 14228185172))) (node (node (node (lf 22541666164741) (lf 13087719478) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 12396644407632502292496) (lf 1153052362061512880)) (node (lf 117108257235091) (lf 12550856883) (lf 53332287234073) (lf 16846119099)) (node (lf 120407194837147) (lf 35738356211743) (lf 122610245099679) (lf 3350935)) (node (lf 8338730055520019054755) (lf 98531217785703672605851654) (lf 57731273498665) (lf 13087473688))) (node (node (node (lf 7379382255801213173892) (lf 13893107776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 486415151055273996) (lf 14430150867) (lf 2007251)) (node (lf 7822230220957683957892) (lf 105015642841239) (lf 1008925627905540248) (lf 9445881521099197104318)) (node (lf 6375612447) (lf 140200551866551) (lf 123709622460577) (lf 3195229)) (node (lf 125906229469349) (lf 128107668971721) (lf 128108474212521) (lf 1278031)))) (node (node (node (node (lf 873787397950718084) (lf 139649252048936) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 1794243) (lf 15906676941)) (node (node (lf 5435957261) (lf 126457259802696) (lf 5435957261) (lf 5435957261)) (lf 35737416622121) (lf 4353854988144777773126) (lf 1040503)) (node (lf 7895918115861830975622) (lf 34638576115755) (lf 15101305051) (lf 3178761)) (node (lf 53330676293657) (lf 811075) (lf 59930162274341) (lf 11543085063))) (node (node (node (lf 11074183301) (lf 1597620) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 663631) (lf 140203773485287)) (node (node (lf 3422740499) (lf 125359358771296) (lf 3422740499) (lf 3422740499)) (lf 11879653521) (lf 48934106603545) (lf 2056315)) (node (lf 119307280507017) (lf 1581213) (lf 53332690001951) (lf 3277079)) (node (lf 7084274890716363292816) (lf 125907840344261) (lf 4353900032388126785574) (lf 15033491552))) (node (node (node (lf 40134926082057) (lf 105565599039546) (lf 40134926082057) (lf 40134926082057)) (lf 96218878664867) (lf 123709085524113) (lf 974931)) (node (lf 86321931657349) (lf 12550824083) (lf 119311441764553) (lf 69827243663455)) (node (lf 981886983952629915) (lf 69823216705591) (lf 9371950412022486253726) (lf 3211591)) (node (lf 24741763391493) (lf 8486466157489704943750) (lf 7047258185) (lf 125354526933016))) (node (node (node (lf 112710479126669) (lf 125357211287616) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 14430134419) (lf 2023635)) (node (lf 30238650343447) (lf 7010591510958326464662) (lf 8255152219) (lf 17249067233)) (node (lf 10805829787) (lf 140200551833759) (lf 9445746397715736690848) (lf 3277151)) (node (lf 6641602578041397330052) (lf 8560262138234951729288) (lf 7449976939) (lf 15033663584)))) (node (node (node (node (lf 2483101701) (lf 105564659515436) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 1679437) (lf 15906676909)) (node (node (lf 5436219409) (lf 15033172047) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 122610110881991) (lf 8523800679)) (node (lf 18143619768329) (lf 549473243359428634) (lf 15101305045) (lf 3195149)) (node (lf 123705863954589) (lf 1859779) (lf 486445941139210276) (lf 12214255623))) (node (node (node (lf 188423) (lf 14228553812) (lf 188423) (lf 188423)) (lf 97318121808009) (lf 1712335) (lf 16040960209)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405347) (lf 5973401673) (lf 8255266875)) (node (lf 7969714099905612644488) (lf 1417373) (lf 105784551419033653416149022) (lf 3211559)) (node (lf 2886000675) (lf 125908377247941) (lf 9076870068535266394278) (lf 17046757502))) (node (node (node (lf 92918464454789) (lf 117660227125306) (lf 92918464454789) (lf 92918464454789)) (lf 1053937981860438178) (lf 1728595) (lf 1007667)) (node (lf 117108257235077) (lf 1499191) (lf 119311441666201) (lf 572024230805094462)) (node (lf 10805813397) (lf 96114251522628260181950494) (lf 436900847076180000) (lf 3195211)) (node (lf 10773096719422698307588) (lf 44535120437257) (lf 15638257893) (lf 11544002604))) (node (node (node (lf 385055) (lf 14228676692) (lf 385055) (lf 385055)) (lf 7449600047) (lf 46734814781461) (lf 2056371)) (node (lf 47832447049751) (lf 9076653869361651826838) (lf 14832853203) (lf 2105537)) (node (lf 10671579287) (lf 35738356162593) (lf 7181475939) (lf 3244399)) (node (lf 56627600613411) (lf 630851) (lf 7449960491) (lf 94569274638376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229a460c3b90911 0x224a461c8a50976 0x2242462c8af097e 0x231646284bb099a) (w 0x231e24c866505cd 0x232607f8537069e 0x8142da866305c9 0x106620c80169197)) (q (w 0x23362f382170499 0x233e0f181ed002d 0x23460d6819f0121 0xa8439087890e91) (w 0x1c543894749810a 0xa441c147138006 0x2356199883891a7 0x102438487870ec1))) (q (q (w 0x148c20e48d78006 0x1c2c38448d98a2e 0x1e2c39147098006 0x1c2e00180850e0e) (w 0x15f446dc1d90b35 0x237e23c868691bb 0x20e4470c33d0fd9 0x239622d857491c7)) (q (w 0x232a473c1970709 0x81417248cb8d4e 0x21438a872a91d3 0x1cae2f688948e2b) (w 0x1a9c2da866305d1 0x1c843c4871691d7 0x242476c08500ba 0x11cc24648ef8362)))) (q (q (q (w 0x11bc25148f1819e 0x23d610285b491e7 0x45247bc52d0db9 0x12a247cc17f017a) (w 0x61408b48fb88de 0x1d7a47ec2f905fa 0x21420487230f16 0x24061ab86e091ff)) (q (w 0x17bc18681ef0495 0x38427281429207 0x1cae395880a920b 0x5a405c5eb1089) (w 0x233a3d1c8590f46 0x2fa42cc87d0f56 0x33c00b48cf88e6 0x1ebc44d8090920f))) (q (q (w 0x242e22a83f89213 0x1d1a43fc87f002d 0x33c0a147478f16 0x1184242490d89ca) (w 0x241c247490f896a 0x241e34786810b16 0xfe41fb842b078d 0x2446238848c8857)) (q (w 0x93c12681c503f1 0x244e153809083f3 0x245615382130499 0x24248bc36305ed) (w 0x246e141891982f6 0x247610782d105ed 0xd8c48fc67905fd 0xfda48bc213122e))))) (q (q (q (q (w 0x5c490c3990736 0x15f42e5859c9247 0x83c16882fc924b 0x1a3c1dc85a6924f) (w 0x24ae239848e9253 0x24b61e886b10951 0x1baa497c6890da5 0x24ce35589318c62)) (q (w 0x92a49ac6c30da5 0x10b43694937842e 0xddc17d4939885e 0x1424369493b8d5e) (w 0x18542d1493d8c0e 0x250630f85a2927f 0x9324a1c1e50495 0x84c04849458552))) (q (q (w 0x9340e2824e928f 0x115427385789293 0x253629281ab1297 0x9524a7c6810919) (w 0x956134826f0bf2 0x17e6109836b05ed 0x1b824a8c36f05f5 0x11bc24649538a6a)) (q (w 0x255606d85290d16 0x1bb24abc35710f5 0x1bdc4acc5490d5a 0xdc41b9809092b7) (w 0xdce35782fa86e3 0x10224aec1ef05b9 0x544467495f8ebe 0x258635a82fa82a3)))) (q (q (q (w 0xb9a4b1c3b90b41 0x9324b2c6a306ae 0x193a4b3c28d050a 0x1b824b4c6350552) (w 0xc6a4b5c6590cbe 0x194c371431b8d7a 0x26c1f046538dca 0x118424c46e387c6)) (q (w 0x60c28285548dcb 0x17dc2fd859892db 0xf5c2f483d292df 0x25c62be859a8bd3) (w 0x1c16382875d0811 0xaae15c82ab0121 0xfda15cc6c31261 0x123a3aec0630776))) (q (q (w 0x16242d0493181be 0xaa404849738c1a 0x25de238848892eb 0x18bc4bcc60f0c8d) (w 0x1a2430a86d292f7 0x7c41e085a692fb 0x17842d3497f8d1e 0x12424c0c5870772)) (q (w 0x2ac048498388e2 0x1e043a6498582fa 0xd7e042835f0e4e 0x6bc159830f071d) (w 0x260e28c89828e9b 0x261e2e78205044d 0x262601f804105d1 0xbf2474c6a711d1)))))) (q (q (q (q (q (w 0x68c477498b821a 0x162446c86d291df 0x56246cc6890cf6 0x1bf445d498d82fe) (w 0x102438787629177 0x8b23b1c7730e1f 0xefc2d4498f83ae 0x264e10782f89323)) (q (w 0x91a4cac5f10ca1 0xc2c17d49978266 0x1b0c4244999821a 0x26761a182f89337) (w 0x121a4cfc10d05f5 0x12124d0c4c5074e 0x26324d1c59d0cc2 0x7ec113498d817a))) (q (q (w 0x269e08684a8934b 0x10224d4c57d0b31 0x1a7442a47618ec2 0x26b619e87fc9357) (w 0xbf24d7c18102ad 0x3643fe49b18222 0xaf41a288e89367 0x26d62ef85a291d3)) (q (w 0xbe24dbc4610905 0xa0413049b9842e 0x1b0c4d6899a9377 0x5660c181589337) (w 0x19ac24481390921 0xa641c541398cfa 0x26f64d688488307 0x16da391c7230109)))) (q (q (q (w 0x1aa417349bf8796 0x83c47e49c181f6 0x26a61d389a891fb 0x270e07b80f30e15) (w 0x124a4e2c65d0905 0x123a245c48b0cde 0x124e34982dd0d0a 0x19bc25383ed0959)) (q (w 0xa2c48c49c78cd2 0xf9248cc2fd05f6 0x146428349c98896 0x2736294848c9397) (w 0x10224e7c6770911 0x11d42aa47658eca 0x245a4e8c4a90956 0x18643694917860e))) (q (q (w 0x16f24e9c6730cd2 0x1c6a4eac6ab0c62 0x3c424d471b8f0e 0x27661d0848093af) (w 0xb924edc06d0499 0x1e1c3aa49dd84ea 0x1e2438180028eab 0x119c29784968e07)) (q (w 0xadc035824c93bf 0x1a240f885a293c3 0x161c2c4863a93c7 0x3c429684a693cb) (w 0x27a615a838e93cf 0x1ba24f5c58713a9 0x118424d49ed8c62 0x16ac33685a493df))))) (q (q (q (q (w 0x16ae32e84808b4b 0x27c6222843f0c9d 0x1bbe37886730ddd 0x512378c0670161) (w 0xddc04849f3821a 0xacc48949f586ea 0xe641cd83f09227 0xd941b1809087e3)) (q (w 0x27de078849886c7 0x13fe27f84fd0945 0x1072077c03701dd 0x193c32884330c06) (w 0x27ee083813c93f3 0x251a4fec10d0281 0x251e17d82f90216 0x11fe330847f0b39))) (q (q (w 0x27fe23084b50901 0x28062f286310c9d 0x27e21e3c399078d 0x12d445743f187e2) (w 0x1a5c4d549f9898e 0x1c9e3c087269357 0x129625286770955 0x1ce2255c6370dd5)) (q (w 0x1ce604287210f12 0x129223fc47f0901 0x1abc1804a03821a 0x281602380490f7e) (w 0x44e35a811305f5 0x51c21a803100f1 0x1cea503c0670de2 0x1df239dc74b0f02)))) (q (q (q (w 0x1024314875f0f16 0x1d2e29686e08813 0x24212cc259039d 0x15c2152c2b1054a) (w 0xac62a4845509b6 0x166a3afc11105f5 0x162c0e74a098cc6 0x246e055891a9417)) (q (w 0x1bca506c3a70b3d 0x8141144a0f8a5a 0x284e1d383e29423 0x212383c7070005) (w 0x174442d47278e4e 0x15f42da4a1590ca 0xd9c37d838e942f 0x23e602388f89433))) (q (q (w 0xf524b6c44312d9 0x111431d43d58736 0xf4e1cd83d28c77 0x154a1ebc39b07ad) (w 0x110c2ab45538886 0xf161cc83c48aaf 0x155223dc39d08f5 0x27e446145558886)) (q (w 0x88602482209187 0x87a10ec0490439 0x11c08a421f8092 0x45e0238116822b) (w 0x1ba21fc43f08b9 0x114038406f808a 0xf0e1cc83c280e3 0x261222ec68b1305))))))) (q (q (q (q (q (q (w 0x1a3c4c044438886 0x111622289e49303 0x113a081c03f0205 0x10c1e6444f886e) (w 0xf3e02183ce879b 0x16a02cc03d00b1 0xf402e405b807a 0xec61c883b080bb)) (q (w 0x150229fc43b0a7d 0x10f431445418876 0xece1c883b28c53 0x18aa226c4370899) (w 0xe54236462b887a 0x836020820c88db 0x82a080c03f0201 0x1b4481420b8082))) (q (q (w 0x245618389149207 0x17e24b2c2bd12c9 0xe6c2f445f9859e 0x25c62e589708bd3) (w 0x1d724bdc6f512f5 0x11c44e5475d89ca 0x26162f889e09307 0x23b246cc39f11b1)) (q (w 0x173c46e48ed807a 0x10ae490842a9397 0x26da483c39f120d 0x10f42044921896a) (w 0x232635488c88813 0xfc24e1c03f1385 0xc2c4a343f193e2 0x1c363868002928f)))) (q (q (q (w 0x212001c7110005 0x1c8404247118e4a 0x21639480848e43 0x1c82236c76b08d9) (w 0x1e2c38f47218f12 0x1c963c5872e8e3f 0x1dba394c78b0ea5 0x1e2c383472f8f16)) (q (w 0x1d4e3c5895e8e0f 0x1cc23acc7870eb1 0x1e1c39a47318f0e 0x1d063c387408e6b) (w 0xa386c7810e19 0x1de404240038ef2 0x11b63bc846c810b 0x5a3a2c74f0e89))) (q (q (w 0xe6400b439f873e 0x103620680168733 0x5a1cec39d002d 0x105c00b439b8736) (w 0x1d3e43e8016882f 0x5a3b5c821002d 0x223400b476f9012 0x1e0644480168ef3)) (q (w 0x5a3c3c7eb002d 0x220c00b47899116 0x1fae41b80168f17 0x5a404c869002d) (w 0x1f3c00b4821909e 0x5e44280168f9f 0x1072009c0130839 0x5420e400b8016))))) (q (q (q (q (w 0x10763d4841c802b 0xf3a1e6c3930799 0x10e41e643cf8726 0xf3e21c83ce879b) (w 0xf4a1eac44107a9 0x11041eb43d38882 0xe6e025839a87af 0x17a220ec7ad0839)) (q (w 0x1b1c4c144418882 0x1d3e3d5874e8bd3 0x1dba3b5c7990ed5 0x1efc3bc476f8f2a) (w 0x1e063dd87808ef3 0x1e223c3c7910f0d 0x1ecc3c547898f7a 0x1e463d7887e8f17))) (q (q (w 0x20223ccc79d0fd5 0x1e8441047a98f4e 0x1e363c687ce8f43 0x124200bc7b7002d) (w 0x4c3c847ab8732 0x170433a85c48f5b 0x19c434284908b83 0x4140a980be8b8b)) (q (w 0x16a2082c2d708e6 0x160433347af8d1e 0x1ece2bf86668b03 0x230202fc05f0161) (w 0x116405847bb8d1e 0x1ac41ea47bd80d2 0x2423dfc4a5094e 0x41409e85f900ce)))) (q (q (q (w 0x253a082c0cf020e 0x163430247cf8cda 0x1be42bc47eb8c6e 0x1a8c172480988b6) (w 0x20de0ec822c9043 0x169c2d1842f0785 0x7f40e98228909f 0x1eb600a87ac90d3)) (q (w 0x21f600a80130f0d 0x1daa43fc2990705 0x18a23b5c013002a 0x1ea2441c0850f06) (w 0x221600a80130016 0x54009800b0f31 0x222e00987809113 0x209430c800b0ed5))) (q (q (w 0x14c0ca81288ed7 0x14c429c88fe832b 0x22362be85b6904b 0x23063888759079d) (w 0x1d924a7c6a112a5 0x16724a9c50b0a1a 0xcf43fd495f874e 0x22c40ec88269307)) (q (w 0x278635e894e904f 0x1fda4f2c28b043d 0x266c4ac49f1832e 0xd0c1a588431092) (w 0x27e61c58383032e 0x61450dc0bb022d 0x1fe250ec2f905fa 0x23763ef87fb11ba)))))) (q (q (q (q (q (w 0x253a444c83d1111 0x1c4250fc6bd0696 0x492510c35306aa 0x21f201ec03f007a) (w 0x21bc44241258016 0x7ec078830090df 0x94c382871c90fb 0x2216137826b00e6)) (q (w 0x141a3d6c00b0f59 0x1682511c1490a5a 0x1b821dbc3b70bc2 0x142c241435986b2) (w 0x4c3b745e188c6 0x1b823b7c00b002a 0x20343b74a258696 0x12141d787068edf))) (q (q (w 0x289e37f8832901b 0xd6635e853906b1 0x28a60b6816f0dc1 0x120c24284250765) (w 0x1c8c3a8870708ca 0x13cc24143b38e42 0xcfc40c4a2b88c6 0x21fc517c7e1145b)) (q (w 0x21ea513ca270696 0xe0a518c6ff0dea 0xe12519c297068e 0x28de0c78a358692) (w 0x289e51386f51091 0x28e61ca83910909 0x144251dc33d0fcd 0x11844878483084a)))) (q (q (q (w 0x1c9c3b687770a7e 0x144229fca2b0e42 0x12123b6c70f0ee6 0x15823bbc483084a) (w 0x1a1a21bc4370876 0x1f7a51ec39d073e 0x22ea51fc33b067a 0xa6451f48bb8dea)) (q (w 0x290e0cb838b1483 0x28c2522c3331475 0xd2c4734a319486 0x21fa518ca31148a) (w 0x28fc5228a438696 0x289c51888bb148f 0x89c00f822a9177 0x289e37a87da803f))) (q (q (w 0x120c3b6c7770ed9 0xcfc3e04a2b9456 0x289c5218a318f8a 0x289c37f87cc944f) (w 0x64c09447cd9176 0xcf43f248bb80a6 0x48a524c831144f 0xd6c3914a4b82e2)) (q (w 0x1f34524435b86ba 0x1f3634e882e86bb 0x1f82526c1970715 0x29464198a4f866e) (w 0x294e24c80f105f5 0x1c8c11681d30e0d 0x4861c581930242 0x295636286c71111))))) (q (q (q (q (w 0x20cc52bca431031 0x237252cc337067e 0x21fc30a83431266 0xcec4cd87fd147e) (w 0x1b4c5228607067a 0x1fe246ec99b0d1a 0x23742ec89338c2a 0x266c34686d3067a)) (q (w 0x13c213888494b7 0x764116826f1346 0x222440c84f10532 0x211430786190c36) (w 0x28e430388bb1076 0x11542ba4a5d8996 0x185452e8a5094bf 0x298634d86e494bb))) (q (q (w 0x210408f81970a7e 0x27e4116838b0692 0x20640ec829910fe 0x22ec51987e1067e) (w 0x2944265883b007a 0x29743698689108a 0x211201eca5b1336 0x266c36989f98c2a)) (q (w 0x211252ec5d914b6 0x176452e8a638d12 0x48201eca5b007a 0x28cc43f82990692) (w 0xcdc19f88331032 0x1e6c41a883b0fc2 0x48606280c311ba 0x1a34369833d1265)))) (q (q (q (w 0x21144fc892e91bb 0xf409085d911ba 0x2c445403d9336 0x4864518619002a) (w 0x222e5238a590fc1 0x8b2451c61910dd 0x185409048dd8536 0x2924445803c8243)) (q (w 0xcf43e0403d86ba 0xf601e835d8f8e 0x1fca3d6c89b0f59 0x226e41f888b867a) (w 0x17ac1e1403d807a 0x13e027898e925f 0x20044c7c33d0fb9 0x29661a58384948f))) (q (q (w 0x1e7a01ec03d148d 0xe44240479f9312 0xb343d04989872a 0x297602b83e494b7) (w 0x143a1b9c36706e5 0x134c44747638ec6 0x1fdc19c882894cb 0x20b419c87fc94cf)) (q (w 0xebc0ed89a28673 0x163c10c85be83b7 0x268e2f2882d8d66 0xa5e14b83530705) (w 0x8aa534c2991499 0x1fa447f42e185c2 0x1b2c3744a6b8f1e 0x19842db4a6d8c5e)))))))) (q (q (q (q (q (q (q (w 0x5a60b4831c94df 0xb1616284650ccd 0x1e422c0c2c30b01 0xe12068c0e301a2) (w 0x157a071c34902d2 0x199a0b4c16b02e6 0x15fc46d4a718582 0x29d631186dc94e7)) (q (w 0x26da2fdc5fb0ccd 0x14d436e49b7896e 0x188c2d94a778d42 0xd4435186e094f3) (w 0x18e631c86ea94f7 0x29f63368681091d 0x29fe34783b90b4e 0x261a540c0fb05d5))) (q (q (w 0x1ca438c498783b2 0xb0438347298762 0x3d43854a83857e 0xb4c1cc40f581f2) (w 0x11a446b4a8585a2 0xc1417e446788ce 0x18245394a87858e 0x2a2601c83c494e7)) (q (w 0x157a1fdc45507f5 0x1d824f3c12313ce 0x7ec4ce4a8b8eb2 0x2a361d083f2933b) (w 0x97a4bac2b712e9 0xf320e5c2870396 0x1baa143c7070eae 0xe12146c28b051a)))) (q (q (q (w 0x2a461a78a8f8322 0x24fa549c4e5091d 0x266c4be4a958bda 0x2a66342848c952f) (w 0x2a6e078852d0f7d 0x1ba254ec5870b85 0xc0c47e4a7994f2 0x5f42ab4a9f8596)) (q (w 0x261e14c89869543 0x16ca551c1970711 0xec1e14aa58796 0x191c142863a954f) (w 0x199424c42858ca2 0x12f607d84bd1382 0x1232554c3bb1261 0x19842d94aab8a32))) (q (q (w 0x16740268a8c955b 0x2abe35d88fe951b 0xb92558c46f0911 0x118424b4ab392d6) (w 0x2abe35c8aae956b 0x1c76390871d00e5 0x44a553caa70b41 0x12a44e886850312)) (q (w 0x8641804ab7894a 0x124a55cc2d10d66 0xec125449381c2 0xdc125402f805e) (w 0xd5447f4abb8056 0x14b453c4abd86a6 0x2afe07882fc94f3 0x2b0629b852f11fd))))) (q (q (q (q (w 0x2b0e14f81990715 0x2a441a6819911fd 0x122a1a6c3830716 0xb840934ac581b6) (w 0x30c062870685c3 0x2b261e589ee958f 0x1bb2565c6650935 0x19f423b8115030a)) (q (w 0x4562a484a3094a 0xf2c24d866505d1 0x2b3635380fb0982 0x7f610081fd0e15) (w 0x125a100c3cb0939 0x29bc24b470b8796 0x26c04c8560959f 0x1ba40c486ea8133))) (q (q (w 0x258a568c6310d56 0x1be437449638d1e 0x27aa56ac54915a7 0x115432749eb8bbe) (w 0x2a563448a9495af 0x16fa56cc3c91569 0x168256dc62d0b1a 0x2b7e2c38add8d12)) (q (w 0x1aac15c4ae18bbe 0x9d42da42b98dea 0x5e40a1427584f2 0x42c0a24ae3828e) (w 0xc2c49b4ae58616 0x1ad426c88fa926f 0x42c17f4ae7821a 0xacc15383630122)))) (q (q (q (w 0x19842cc42ff861e 0x2c0754ae9890a 0x133c0944aeb8026 0x1acc10f44cf80ae) (w 0x196c36e421d843a 0xf2c35085350b66 0xbde48f82f695db 0xf4a092c7f10249)) (q (w 0xe6c2e143ed87da 0x1fc62c381f103ca 0x92a48fc2d31361 0xe6a053c249014e) (w 0x2410f49b185a2 0x504015814495df 0xb4410c82fc95e3 0x151436686ec95e7))) (q (q (w 0x5fe0bf811695eb 0x93a267c197099d 0x1b41274af780d6 0x2bee301863a95f3) (w 0xd6c39185390dc1 0x18d4375435b8d46 0xe6257fc36915fb 0x2c06246848901aa)) (q (w 0x24fa581c33d0fc5 0x7c4127493f83de 0x1b7a583c065160b 0xd4e34f83530c4e) (w 0xbf205ec0bd02fd 0xef41fa417f842e 0x29bc24d406580ca 0x264e168899294df)))))) (q (q (q (q (q (w 0x93247ec2d111f9 0xbe2584c249005a 0xbf2585c21306ea 0xf12586c0470092) (w 0x2c3e247848d085a 0x2c460f181ed0739 0x11cc588868505b9 0x2c560c484ac9627)) (q (w 0x2c5e17e818505f1 0x14d44a7865d092d 0x26fe2be89be9633 0x6642b14b1b8b9a) (w 0x4442564b1d8896 0xf142484b1f88ee 0x23f600888fc9643 0x16fa446c5cd1119))) (q (q (w 0x128a591c58f0422 0xdac17c4b258d0a 0xf4a593c2cf0426 0x178c54e43d38096) (w 0x3940698798953b 0x12161d3848481a7 0x2ca610b86b31539 0x1552556caad0935)) (q (w 0x2b32595c1890a02 0xee42474acd840a 0x2cbe0f682dc965b 0x3040a14b3181ba) (w 0x15f42e6895e9667 0x2cd627383fa92bf 0xe2c1a381990e21 0x12c1ea4b378706)))) (q (q (q (w 0xf5e02583d687ab 0xfb2220c04b0881 0x1b2c3f543ed8096 0x34607380d08fd7) (w 0x2c7a570c61515c1 0x1ad448f4b1f8d6a 0x1dae30d876a923f 0xeda530c4b514c1)) (q (w 0x161c4da43b78b0e 0x269e35a89a6936b 0x2c2a56ac6ad15a9 0x1bec57f4b0b8d5e) (w 0x2c1e2f78b0695ff 0x26a2032c5ef00c9 0x3c47e49a98b9a 0x1fc62f187f091fb))) (q (q (w 0x29aa48ccb0d1231 0xe542334a6b8fde 0x2a7e0088a9e88cf 0x2ab2580c6931601) (w 0x10ec4124aad8d4a 0x4161858104904b 0x2a0207ac03f01e9 0x1aa425e4a818d52)) (q (w 0x7f602081fc897b 0x2b02463c6a9118d 0x1a8458c4ac18876 0x28ae21d8a2a9633) (w 0xeca29fc43b0a7d 0x3c54f43b39472 0x4160068104953f 0x4f2515ca391455))))) (q (q (q (q (w 0x1b4a59cc30f00ce 0x2cee4cd868b0a32 0x66a2edc5db106d 0xa241bd47398e72) (w 0x20de58b82f9039e 0x2cf645f835110a5 0x4742cb85950459 0x11844db86e50902)) (q (w 0x165e05a81268b2b 0x24ba4dbc60d0b45 0x24be2d485a3085a 0x296a3c1c0850f05) (w 0x13245744a5b8596 0x18bc3264ae9874e 0xf042e2460d8c1a 0x2bfe33f8afe967f))) (q (q (w 0x76a5a0c45f0905 0xd5c41041db818a 0x272602a89c89043 0x184e30986210029) (w 0x18860f386211321 0x1956331865505c9 0xbe2350c6a11081 0x1acc10c8ab9025e)) (q (w 0xbac32c82e2825f 0x21142ec880085c7 0x2c5c593809085d7 0x208615e88208cb3) (w 0x3ce16080f305d1 0x4924c8c3430705 0x7444b84ab9866e 0xa5414e87229687)))) (q (q (q (w 0xcf40924b458ea6 0x20f420984150816 0x45635681148817 0x267a209c1990e29) (w 0x41c17e44158d6a 0xb1c18282dc907b 0x2d1e33e84ac933f 0x2a525a4cac70e45)) (q (w 0x3c424e4b4b83de 0x2d3e239839c969b 0x77a5a8c3a10b3d 0x2662001c0030e7a) (w 0xe0a0efc6b5059e 0xb3c17e473d868a 0x4925a9c0f11333 0x2d5629485190a4e))) (q (q (w 0x108e2af84230ac1 0x1eea5abc3b90915 0x140c34347bb89ae 0x2a4057824c8a07) (w 0x123449c8a888153 0xe42464a898912 0x1a9c43c4b598912 0x102c4684b5b909a)) (q (w 0x246205809091a3 0x2362477c40b11dd 0x102c15548d98816 0x274620589d08557) (w 0xa9248cc40b1231 0x102c4a342a58816 0xdc62058370928f 0x246a4fac40b13e9))))))) (q (q (q (q (q (q (w 0x102c1b1491b8816 0x56205801486c7 0x4a082c40b0209 0x102c00540138816) (w 0x25d620589748017 0x2baa55bc40b156d 0x102c17f4aeb8816 0x184e205861285ff)) (q (w 0x1962489c40b1225 0x11bc3dd440b8816 0x1eee3bd85408cb3 0x21ba5aec197024d) (w 0x18c42df4b5f8a4e 0x2216278888496c3 0x7ec5b1c34305ed 0x2d9e1a1838496cb))) (q (q (w 0x1fca091c0c10245 0xbda5b4c8a70a4a 0x2425b5c0470092 0x1bac2a88b6d8c6a) (w 0x12a22a8c9f50dda 0x2b825b7c0470096 0x1bd44be4b718772 0x228e30788a296e7)) (q (w 0x27525bac0150e9d 0x17943234b778bca 0x111c1f24b798c62 0x177c4f586470792) (w 0x2ec07543e58c62 0x2dee22a8b788177 0x27b636186f713d9 0x2b524a8c2cf12a1)))) (q (q (q (w 0x187449a4b7d8c62 0x4c00a839896ff 0xefc5c1c41d1703 0x2c0fb43bf8782) (w 0x2c00a8016970b 0x543c54b878026 0x2dfa5c4c00b0026 0x26c25bfc6890a46)) (q (w 0x11dc34349b185a6 0x2e361df85a69717 0x2a725c7c2130121 0x2e1a5c8c2171362) (w 0x2e443434b878a4e 0x2e462f1858712fe 0x85c2e18b091361 0x1a6c4594b938d06))) (q (q (w 0x16342e34b958d32 0x18c42e0458d8c6e 0x11042df46378bce 0x132c53244418b8e) (w 0x2b4e3618ad294cb 0x1ea256bc5f115ad 0xdc1234b978196 0x18457881431236)) (q (w 0x2aec48d813c9733 0x85c17b82fd1726 0x51a55dc0610616 0x1a40484b9b834e) (w 0x1a60348b9a973b 0xbec10d810b0121 0x2e7e58689f505f2 0x12e645284b9111d))))) (q (q (q (q (w 0x12e425884c51121 0x2e8629686ee8973 0x250a5d1c3430c46 0x27d44a34943841e) (w 0x27d40894ba5961a 0x8642e141138122 0xf4c1f48b78974f 0x27ae4f5861515c2)) (q (w 0x192200cc01900b5 0x2eae3238ba9815e 0x2332562c5291589 0x543c04bad92ea) (w 0x2425d7c00b0026 0x13644aa4bb1834e 0x1a240f589409767 0x1b342a686e883d7))) (q (q (w 0x2ed622383e69283 0x6860d781a10121 0x7ce1e081f30f5d 0xbfa255c6cb0955) (w 0x42c49d42ff842e 0x280622c8a009277 0xbf21e0c3c11261 0x2ede55b89319362)) (q (w 0x85c55d89311539 0x2aec5db49318616 0x1a3c1e04a9d8bce 0x27ae37a89ea8783) (w 0x2aea4ecc50913b1 0x1ea45dbc0050bce 0x2eee0338bac9773 0x28f2350c6a11091)))) (q (q (q (w 0x2e9a5dec0d501d2 0x78c41b4ba78b1e 0xc0c10b82c70b1e 0xb740f68b0e977f) (w 0x25b458f4bc18d26 0x25b623b8111017e 0x4ec5e1c1a71231 0xb3c08381508277)) (q (w 0x32c06b879082a3 0x32c06b878a978b 0x2f2609a8bc2978f 0x2f2e58b81371759) (w 0x5ec09e802d00e1 0xec4da402d810e 0x2f3657086150786 0x26825e7c1910abd))) (q (q (w 0x2bca23fc3a708fe 0x295c41849a18d66 0xcbc4248a579002 0x183c3b54af3867e) (w 0x2f4606d8bc48ed7 0x2f325e9ca1f1081 0x1f92216cae1085a 0x1f825e6c7f5143e)) (q (w 0x10845454bd595e6 0x157435c86bb079e 0x14d44a78b1913fe 0x10c4f787b093ff) (w 0x2c6444047b1807e 0x10e44604a8b8726 0x2f5e29a8ab49183 0x1d4a1aac355151d)))))) (q (q (q (q (q (w 0x2a3e2af84230a16 0x20ca5ecc32f10ad 0x2c345e54bdb97aa 0x85c35982cf1332) (w 0x1a0c2204bdd8616 0x1b741a1862305f2 0x14d410b86b3129e 0x3c44cc883097bf)) (q (w 0x2f8629a8a61143e 0x27dc4cc4be3907e 0x287c5ef88310cba 0x1e624fbc8410a6a) (w 0x43448f89a1176e 0x2ede18582170d66 0x27da5f2c0d70f31 0x1acc2578849176e))) (q (q (w 0x210c5ed830b042e 0x247c4d08bb893ef 0xc2c10b86b3021a 0x2ee65ee8bda976f) (w 0x2ee442b86bd17bd 0x2f6c1858bb710e6 0x21ee4fb887510f6 0x1af424c8b5310ad)) (q (w 0x85c3598bdf0cba 0x21824fbc8730a6a 0x299e1938a671486 0x21ea5a9c0f114c1) (w 0x3743c34bb7867a 0xb416e4bb9819a 0xca41bd8bb9005b 0xc1416382fb0d1a)))) (q (q (q (w 0x268426f8bb7021a 0x434543821b060a 0x2f325eec6b310f6 0x2edc5ee8bdf8652) (w 0x14d45304bdd90f6 0x1fcc5f4c7f517cf 0x2edc5ee87fc97d7 0x1ea25eecbb70fee)) (q (w 0x1f9a5f6c0cd01ba 0x11025dbcbb717ba 0xdec5eec39f051e 0xb7419481e303da) (w 0x2c5c17c8b0d0d1a 0x41c08682c7060a 0x2fbe3598217150e 0x2edc10b8bcb150d))) (q (q (w 0x21ec1638305161a 0xcfc3f0487b8d66 0x18644444a5794ae 0x2e760228b9c976f) (w 0x1fec5e5c3cb0fd9 0x2fce50f883097e3 0x2fd639387370201 0xe544408535092d)) (q (w 0xa7c39c43958726 0x1b92440c383070a 0x29041c14bf781e2 0xbec5fcc3431483) (w 0x1fd418282c7021a 0x1ad43fa4bfb867a 0x2f7a5fdc33d17f6 0x2f6c19e8bfb092a))))) (q (q (q (q (w 0x2ff626c87f297f7 0x2f6a5ffc33d17bd 0x1fda4c7cbfb131e 0x299c3fb4bfb867a) (w 0x263c4098bdb14cf 0x27964f28a86931f 0x263e4c78a3b17b5 0x12744e4846917e9)) (q (w 0xb7c08c8359092e 0x14d41e587a510da 0x1e962e98aed0c4e 0xce61c182990671) (w 0x263e4c789ad17b5 0x19c1ce8b150121 0x83c145813d00c2 0xbec17e8bc912da))) (q (q (w 0x43435a830b161a 0x272635e8a2492db 0x2d9c17b4aed90ca 0x69c0ce80910426) (w 0x14030813d031a 0x27243d14b158616 0xb3c256852d162a 0x25b434282d305a2)) (q (w 0x13a408686b507aa 0x83c3cc4b1588fa 0x1e625edc6b505fa 0x32c06b8bdb05a2) (w 0x13a4086830b162a 0x1d2c2564b1588fa 0x1f823a5c45f0cba 0x2c5643d898f162a)))) (q (q (q (w 0x2f925edc34b0fc9 0x2f2409e8bf58196 0xc2c17e820f0fc2 0xa0c1264bc980da) (w 0xb3c1768c0186f6 0x2dac5c782f69807 0x2e3c2f88c02971f 0x1b418581a7033a)) (q (w 0x2f9409e4c03931e 0x263c036830b1806 0xb3c5e682d105a6 0x2c5426f898f1792) (w 0xcbc2f88c009793 0x69c0ce8b8f05e6 0x263c58a806d0616 0x2f4c4184bc99792))) (q (q (w 0x1e64469894897a7 0x4f406580d70be2 0x2c54036830b1792 0xcbc57648d3931e) (w 0xd2c19788309793 0x217a469c7e111a6 0x14d44204be59392 0x29841978be49807)) (q (w 0x234c26f80f11806 0x2c5426f8be9162a 0x25b2469c8d301e2 0x6745d84b1581ae) (w 0xb3c4e4885c9763 0x13644938bc512da 0x4f25f2c30b0d6a 0x1eaa5f4c067034e))))))))) (q (q (q (q (q (q (q (q (w 0xf2c1f147ab873a 0xe8442d885f142a 0x19dc37084910d7a 0x1eac48e89270686) (w 0xc2c026804500c2 0x30161e58b18942b 0x2e3c42d885f0686 0x4f40c6819d14b2)) (q (w 0xc2c06d8be9142a 0x216c602885e942b 0x2e3c1a186e10d7a 0x285416988cf0296) (w 0x36c2948be9065e 0x12bc5f284e90d16 0xf54469898f0616 0x1fea50ac7e110f6))) (q (q (w 0x21ec50a8aed065e 0x1a145e2896c942b 0x1ad426c84ad124e 0x234c4c788410616) (w 0x14d4296887b07aa 0x2ff43fa4bc5942a 0x234c50a8bc50a6a 0x217419787f2942b)) (q (w 0x137c27288a5143e 0x217a50ac8d3142a 0x2f1632e86bd0932 0xd2c42d820110bd) (w 0x300c5768bc50dc2 0x1fd45f8849c95db 0x2f1429a87f4978b 0x2bb62578aed065e)))) (q (q (q (w 0x1e444a380330f79 0x93c126894905ea 0xb3c1a185f112ea 0x287c32e885d0dc2) (w 0x139445285350932 0x42c09a813715da 0x3c4023810d020e 0xc2c43d84af142a)) (q (w 0x72a17ac8d3131e 0xc8c19580610832 0x6740a68673027a 0x2dac17b8b8f05f6) (w 0xb3c1858be9123a 0x5341b68090829b 0x36c5f485f902a2 0x2c545cb414d8616))) (q (q (w 0xdb4048892717d2 0xb3c58685f903be 0x215c3f3830b0d6a 0xf544c786e10d7a) (w 0x2420a8c87b09be 0x72e5f4813d033a 0x1f9c0efc06101ae 0xbec10982d30f52)) (q (w 0x5441a18b6b05ee 0x263c18586b5124e 0xcae4f08bd882a3 0x77c3d480cb0395) (w 0x247417b82130f4e 0x13a4036832b0686 0xc2c23e815110e6 0x2b3a0a8c2f5131e))))) (q (q (q (q (w 0x27841a182f703f6 0x21ac42b85d10796 0x1364272814d10e6 0xc2c257815110e2) (w 0x1e9c43d8879131e 0x2d942db414d85ea 0x125c32e86610dc2 0xbd40a687e682a3)) (q (w 0x72e5308872829b 0x21c4272820110d5 0x3c408688730396 0x21ec43c84af029a) (w 0x2c543f3414d85ea 0x12b458f8685073a 0x43426f892707aa 0x14b429a88730d6a))) (q (q (w 0x21ec17a87a7029a 0x25b20a6c98f0616 0x1f92100c2c701b2 0x1b8435e82f58652) (w 0x37416e46618686 0x2c7c3378b11073a 0x804330852d095a 0x249c58682fb07aa)) (q (w 0xc2c43d86b509be 0x2192330c2c7131e 0x1ef64598a1f0652 0x3002469c33d1799) (w 0x67409d8b8f05e6 0xc2c06c8be9027a 0xc9c3fa413b858e 0x5343308bfe92db)))) (q (q (q (w 0x285619e87868cc3 0x1a4c16e81e303da 0x2b3e163830b09d2 0x2bb60f181ed0f15) (w 0x2c560f181ed0f21 0x2b3c272833d17d5 0x3c408681070262 0x19860a6898f0cc2)) (q (w 0x137c1ea82010fcd 0x1b82567c87b131e 0x223432e81fb16c6 0xb740f78877092e) (w 0x13a41e5869301c2 0xb1c18584af10d6 0x17c409d4b6390e6 0x1f9c09dc06d064e))) (q (q (w 0x2e5e06c87e696cb 0x21cc29a8b6516c5 0x21e40a6898f159e 0x1ea2567c66110f6) (w 0x1a4c16e81e303da 0x21cc29a81cb10e2 0x3c408681070262 0x5341638661159e)) (q (w 0x82a0a6c98f0616 0x2c1a0e5c7070e7e 0xa5439c466192ea 0x2b3e1c28383013a) (w 0x210a5b1c975048d 0x37400b4b65829a 0x80610087f6978b 0xcf4194845d135d)))))) (q (q (q (q (q (w 0x24940fd83a105ee 0x5c45b88cf111a 0x7440f181ed03de 0xf2c34980e105ba) (w 0x224c10088af09d2 0xb1c45c830b07aa 0x78c0f680168403 0x80409d87f6802f)) (q (w 0x53443d898f16ca 0x17c44ba824e8277 0x5c16e869309d2 0x41c0858131026e) (w 0x2d94163813b021a 0x263c185814d0f6e 0xa8c1568090826f 0x26f209dc1e1048e))) (q (q (w 0x2bbc0384137826e 0x674595813f0602 0x1294342808f010e 0x1ad41ea89a713a2) (w 0x153c4e3413f821a 0x5362d285a70c26 0x80634289b1134d 0x1f9a252c4470ac5)) (q (w 0xcbc3f0454f865e 0x28b2309c3050b4f 0x295a3dbc8311486 0xc1441983050c26) (w 0x21ee3478b2c8c27 0x1a1a4c7c09f0ac1 0x1f824d7c6c90d16 0x29448c49c781b6)))) (q (q (q (w 0x434052c1430282 0x18c4d849d18d6a 0x2adc4e881431363 0x4fe35a810d027e) (w 0x210252bc3290b4d 0x20c450f87e1027e 0x2f3209fc5ad026e 0xb1c577c33d13a2)) (q (w 0x184c52b8137027e 0x21141f5814c827f 0x6742be81451016 0x174c1bd88190b6e) (w 0x7ec0e681c51486 0xbf441888010516 0x32c1cd820105f6 0x43435a87e101ae))) (q (q (w 0x5362d683d50792 0x1f743f28a430fbd 0x2adc0a6833d0676 0x53609b810d0d6a) (w 0x184c0a688d317a5 0x271a09fca57027e 0x4fc2a7414d81c2 0x50c4d883d487d7)) (q (w 0x1ad40868ab713a2 0x63454787329017 0x189416281410202 0x298453b85af01e2) (w 0x464263835917ae 0x1ea21acc5350d7a 0x7d40f483b91256 0x19dc52945af8d26))))) (q (q (q (q (w 0xd0c1d0848f08be 0x16bc43b89e1124a 0xb743d281d110d6 0x21c441982c70d26) (w 0x21cc29a83590976 0xb7c1f588571016 0x21b430985ad026e 0xd6609f880710ce)) (q (w 0x4fc1ac8b971065 0x202c1828842827f 0xc9c3fb43598b5a 0x14f444043eb9086) (w 0xd2c35e83530dc2 0x218408c889f0f6a 0x204c1ac88af07d6 0xfae06c87f686b3))) (q (q (w 0x4fc43a83591086 0xc14577413f826e 0x295c09b8bd5058e 0x16be3db87e086b3) (w 0xd0c43f46138b4e 0x2adc4d0839a8f4b 0x2ee23dac6b3021a 0x1ed45f580f11342)) (q (w 0x36406e80e10ff6 0x4dc3098305019a 0x200409fc359027e 0x1ed406c87dc8f6b) (w 0x20cc09fc359027e 0x1ed606e839a86b3 0x2adc4d087b7819a 0xb1c359810d13a2)))) (q (q (q (w 0x14645af4861860a 0x4fc51d835890cf 0x21d45338843027f 0x2ada09fc13f1026) (w 0x11641fc4359821a 0x5465a6815090db 0xd6444fc32f17a5 0x4dc09f830b07aa)) (q (w 0x17441e581509257 0x41c06581429363 0x2dac4cc837a938f 0x11c024808b011a) (w 0x35c57186608117 0x271c2f789431246 0xe6a046c30b00da 0x202c1ac892701ae))) (q (q (w 0x2112330c30b021a 0x22c09b892b011a 0x2462046c13f0616 0x2a140838145015a) (w 0xfe41fb83bd1246 0x1b418585ef1286 0x23604687e09257 0x26661e5853502a1)) (q (w 0x21044628a3b8b96 0xf541ac88471072 0x4fc185808d026e 0x3c40ef8798918b) (w 0x2f84530820f0426 0x271c420883f0a6a 0x7e2529c30b00da 0x1a144a3891b0be2))))))) (q (q (q (q (q (q (w 0x1a40a3848d0776 0x36c2948ac5067e 0x4dc4e3866114a6 0x2342c9830b0116) (w 0x1a609f88c500da 0x1f82046c5f110d9 0x36c4e6406980d2 0x278c1e185a090db)) (q (w 0x26662e88998918b 0x5441e5832f10b5 0x1a435a889e939b 0x17440a840698fc2) (w 0xfda0a8c7ed17e2 0x227e03683b90bde 0xc2c40580cb0cc1 0xc2c2e589cc8cc3))) (q (q (w 0x287c53185351792 0x19c45e18144939b 0x2344844a538cd2 0x42c530885d164e) (w 0x27340368a5301e2 0x1a2c334830b143e 0x230c420853507ae 0x19a409f81370cc2)) (q (w 0x1a63f080690d16 0x1acc185810d1539 0x2f8c420408d842e 0x217610b86b30616) (w 0xa3c04880671735 0x1a142208b1705f2 0x36c294886d0f9e 0x85c359830b10ba)))) (q (q (q (w 0xa3c5dd80908f9f 0x19c42208b1705f2 0x22c04682170cda 0x2343e7830b0d66) (w 0x1a418586b30116 0x24da034c137027e 0x85c35985e30fe2 0x1a603487e08f9f)) (q (w 0x4dc35a86610fcd 0x50c06b87a88cc3 0x35e18589c7124e 0x117c42ec68b10d9) (w 0x3c4530849910e2 0xcaa06bc06d01ae 0x69c0ce8b8f0686 0x26c4435806d028a))) (q (q (w 0x2fdc18585350976 0x19a433b886d10e2 0x12ec4d8886b01ae 0x21cc3f3830b0a6a) (w 0x4fc09b88790cc2 0x21cc25d89f681af 0x1a43d380d7011a 0x1a609f830b026e)) (q (w 0x23648680df0735 0x2252034c0691085 0x35e25c88b11332 0x2c520cec33d0fe9) (w 0x7ec12381d112be 0x25d40838b1b034f 0xcae1858ae30286 0x117e54381fb137d))))) (q (q (q (q (w 0x42c58d8975034d 0xc2c19580cd08be 0x35c0ce833d0fda 0x35e2f685c90616) (w 0x298448780f11665 0x225c29a81a7874e 0x35c45e88b31156 0x2b9206bc30b0bda)) (q (w 0x25d415b810b1232 0x41c0a1432b8616 0x28ec3a7445f819a 0x7bc57687890f02) (w 0xcac127894903da 0xc2c22f82c701ae 0xc840e740d78972 0x83c4c9858b106e))) (q (q (w 0x22c06b80688cc3 0x4fc18583d506b2 0x249c5e240d7826e 0xf2c4f780f10286) (w 0x229c44988af1186 0x117c1ac80d71172 0x4dc09f830b00d2 0x1ad40ce40d787aa)) (q (w 0xb7406e884e906f 0x26c2436c1ef0bda 0x542459c5350616 0x14d450f885b064e) (w 0x12e418588b302a3 0x22ac0d38896864f 0x14d44368327117a 0x19d4163830b106e)))) (q (q (q (w 0xb720d3c6b50cd2 0x19a40d3801707d6 0x1a422f82c701ae 0x5e09b813f0616) (w 0x202c1ac89270f69 0x93a06bc30b021a 0x17c4195842b03da 0x69e49582c70616)) (q (w 0x117c04580d707ae 0x4dc09f830b00d2 0x1241cc4327802e 0xc2c4818943077a) (w 0xc2c22f83f70856 0xf5c59885f10093 0x5c19386690d6a 0x4fc1858069058e))) (q (q (w 0xe642474017826e 0x2cc402381e31622 0x384349814305ba 0x22c58b8bac864f) (w 0xc9c00b86b3042e 0x4fc185813708be 0x213a00bc069058e 0x1984543839f047a)) (q (w 0x7bc34882dd025a 0x18402282c70616 0x26c4470423d80da 0xcae29a84b90616) (w 0x83c20589e110c9 0xd0c185832b0f12 0x1140ce82c7128e 0xcae036806700c2)))))) (q (q (q (q (q (w 0x230c2e583cb1425 0x229c44988af116e 0x8f419583eb9172 0xf541ac804d00d2) (w 0x4fc185801700da 0x24640a0423d826e 0x4dc11e80cd020e 0x19c03482c70616)) (q (w 0x21b211ec13f002e 0x19d403682c70616 0x3643fa432b8cd2 0x542215caed05ba) (w 0x10ac3de85351362 0xfac18584b9058e 0x19a4036804d0656 0x56c0dc41518d6a))) (q (q (w 0x41c05f814102ee 0x8f433b8151019a 0x1a4163830b026e 0x54609f801700ce) (w 0x78c0f78b4f161d 0x114070869305ba 0x2f7211ec06d00c2 0x102c0838091177e)) (q (w 0x85c4a38a87162e 0x8f40a886b310c2 0x5c022806100ce 0xb1c09f830b026e) (w 0x69c435401780d2 0xf5c43985351362 0x21c426387a701ae 0x117c00b887910ea)))) (q (q (q (w 0x4dc09f830b00d2 0x78c5cb82dc81af 0x35c3348b310f52 0x4fc185813708be) (w 0x35e00b8069058e 0x266443986b506b1 0x35c036886b07aa 0x4fc185813710f2)) (q (w 0x5c43a8871098e 0x35c43089f681af 0x1a409b8871098e 0x5c43a813f0616) (w 0x8f422f8326802f 0x5c06bc2c70616 0x5e09b813f00d2 0x26f2034c1911469))) (q (q (w 0x257c45f4017802e 0xd441a5884a826f 0x54635e8a7a827f 0x1ae43cf843d1105) (w 0x69e53d896b0ca6 0x27fc3ab850d0ea5 0x10e41e786b90d76 0x12545458bd7129e)) (q (w 0xd6604e898e8657 0x20ca1f5c6b70dbd 0xf12215c33d15e6 0x1364420445f806a) (w 0x20ca25cc32f17e6 0x5c3f14661867a 0x1e241a88a408f13 0x10417147898fc2))))) (q (q (q (q (w 0x16ac36f42e3807e 0x1e2621587888b57 0x1f72209c1910825 0x10ac3f3842b0f12) (w 0x1e2628c8b868857 0x2c923cfc017105d 0xcf43cf47a78cf2 0x1f9a3cfc0170fc6)) (q (w 0x81450b47b58cc2 0x202e19e8a2c8f7b 0x237a41bc60f0f59 0x1194081484f85ae) (w 0xcbc3f1446588c2 0x1f72430c84b10b7 0x14641df4865867e 0x1e14224871490db))) (q (q (w 0x16c4224c6290812 0x125c329856104fa 0x1ae435d82e51192 0xd4453d865f0cba) (w 0x26ba43ac4bb0a6a 0xe6243cc58f05aa 0x2a6c37048838596 0x225e5fd88429127)) (q (w 0x1efa453cb03105d 0x11dc084814300da 0x194a3dfc30d019a 0x254a455c43d0876) (w 0x1ec0b4835b0d72 0x1c1c39b810300fe 0x20c203dc7130e1a 0x1fe4b2832f067a)))) (q (q (q (w 0x31c13e80270b55 0x1ccc39b87250e4e 0x40e45580b50206 0x1b7c39b827d0e4d) (w 0x40c241865d08ca 0xa7441141039156 0xd6e0cc8b1d0712 0x1204241802700f5)) (q (w 0xb9433282bf0582 0x26240b4835b0206 0x1ee1a888ab05c6 0x20c415fc55b02a1) (w 0x1ec19e832f070a 0x12541a8811900fe 0xb064b282f480ff 0xe143f282bf00f5))) (q (q (w 0x1fc3f082c10652 0x1ee24a83510232 0x1fe3cf84af09be 0x194c4b585b105c9) (w 0xd4429a832b17ae 0xcae0ce8840857f 0x1fc27483d9057e 0xcfc03fc79f095e)) (q (w 0x1ed403f833b0fc2 0x27c2b1407f9136 0x69a04fc1990712 0x194c0cc83cb04fa) (w 0x21d415f88c917ae 0x131c45582e30a6a 0x14e45e741a786a2 0xb9408182e6857f)))))))) (q (q (q (q (q (q (q (w 0xd6e0ee89248207 0xd4429a81a71565 0x29ec2ad8102834f 0xcbc41886bd057a) (w 0x69c0c881990fc2 0x1e6c41a84c7070a 0x1e7c1a880170232 0x2f34036807a8207)) (q (w 0xb040c680f1028a 0xc341a884c7070a 0x10ac19d8329067a 0x1ee03f879f0206) (w 0x1ed203fc587127d 0x6e203dc89b00f6 0x2ae0a38ae30156 0x1fa081c85b027d))) (q (q (w 0x12e403d407f8bce 0x2f7c3f041a7867a 0x69e03d84d9034e 0xcbc29a81511061) (w 0x1ec0d389551082 0x5e3f08017105e 0x18411e81091105 0x3840a38141008a)) (q (w 0x7bc5e04045861a 0x5f42aa410985ba 0xe2600687be82a3 0x12e6186823d064d) (w 0x91c1ea85bb049d 0x4cc0f68aa90156 0x1e9c2538b6f0732 0xe2425c86790596)))) (q (q (q (w 0x123428c804502a2 0x1a2c2378955091e 0x69c469830d01c2 0x5c03d842b0652) (w 0xc9c2398108802f 0x2c4a022c0e1047a 0x175c4b7407b8d26 0x5462388aaa8157)) (q (w 0x29120d3c0171065 0xf0a00bc1a7002e 0x14ac46241a793c6 0x199a11ec97d0c2a) (w 0x33416e43278afa 0x5c44b4389859a 0x7f602a81fc802f 0x2122215c0df120d))) (q (q (w 0x5c3fe8017067a 0x2a445a2834c802f 0x1a1c2848b40869b 0x10b6216897c8973) (w 0xd7213dc27b0b69 0x169c4184539802e 0x65c1c2834b0ab7 0x16ee29c88430b57)) (q (w 0x192a332c2990bb5 0x1f92325c6150bda 0x2d8a386c19714b2 0x1c3429c4713962e) (w 0x14e62dd8329067a 0x16ea386c76d1389 0x193229cc53917f6 0xdf429c44a5894a))))) (q (q (q (q (w 0x16ac3e345398daa 0x16ee0c987228b57 0xae015803907f5 0x1e1a1fdc6b31371) (w 0x193a3b6c7dd03da 0x2c5c4ba8091051e 0x2a523cfc08b05f2 0x1e7a3d3c61511b2)) (q (w 0xdec044806f08aa 0x2eb44ba8b090652 0xbe404586fd0bce 0x1acc1638217162e) (w 0x1184259870a80df 0xe4c1cb85b28f3f 0x1efe2f8890a8727 0x1d4c39383a30dc5))) (q (q (w 0x2cc08087330e6e 0x78c4af88870f02 0x40626485d103a2 0xb74393c0c11455) (w 0x11842648b310202 0x1b7c1a986250796 0x126c45585390ab2 0x14ec1e584610992)) (q (w 0x1b5c2d941018a7a 0xf2c34681010cb6 0xb7c3d8819d1362 0x4062e884c9058e) (w 0x249c06e80cd0739 0x4344e889a70116 0x22e16384dd0d6a 0x1eda0cec6750c09)))) (q (q (q (w 0x4344e8808b124e 0x22e16384dd0d6a 0x17b430a88d90b41 0x23ba1a9c6890dfa) (w 0x51a29ec1450426 0x1bf43d3465b80ce 0x50c08683d68daf 0x1cce273806d0f7e)) (q (w 0xfd236bc1ef0dad 0x2bdc048473787ae 0x2fa3c0c5f112ea 0xf1a087c10f0296) (w 0x15c115414b9272 0xe441cb85988457 0x1e9e0b78738872f 0x2dd23dbc5170249))) (q (q (w 0x16ea411c0130016 0x181c4d445bb831e 0x187c46c81ea90b7 0x187e35a898a83d7) (w 0x1aec386c65d0e19 0x2a0c17348758d72 0x22be03382469107 0x117a459c2c714b5)) (q (w 0x1acc5d3445f8862 0x1636355858c916f 0x2542255c6ab0955 0x1ab44a048b98d5e) (w 0x230e37b8b7e917b 0x2fd23c4c51f0f11 0x162c31048c581b2 0x234e0d78b388c43)))))) (q (q (q (q (q (w 0x2dea097c2d1025d 0xc3459848df8df2 0x23be3528b1a91c3 0x2302481c4e51551) (w 0x1a2403f48c18086 0x1e7e352879e80ff 0x2e4a087c2d3021d 0x1acc5cf49098cf2)) (q (w 0xbfe35982fe9217 0x4ea486c30b1749 0x173c3de413b801e 0x77e00281de8b9f) (w 0x2ef2205cb0d0815 0x178c49847bd8d26 0x24c60028aba9257 0x2e422a8c6af0aa1))) (q (q (w 0x145cc49378d66 0x25063598bbe927f 0x22a022c30d0089 0x1a2c544408b860a) (w 0x195e32b874a928f 0x1c4a084c6930211 0x35c0244713961a 0xb60c2802c8093)) (q (w 0x153a06bc437151d 0x10f42244437864a 0x153e34786208893 0x173a310c6af1219) (w 0xb3c20545cf8d4e 0x1a9e359892a8817 0x24da3a5c6b31261 0x1a4c022490d8d1e)))) (q (q (q (w 0x24ae2eb8a0c808b 0x12223fc4c508fd 0x12dc2ca404980da 0xe0c04e87a6898b) (w 0x165635e86e1070a 0x1e5e455881d0f2e 0x22ac3c785950fc9 0x30426e89fc8b2b)) (q (w 0x28a432f82e68f4f 0x1a34422493182d6 0x5451e49378d12 0x136c1ea49518016) (w 0x2556181896092a7 0x5fe18186b302fd 0xc024b0c34b144d 0x24624c5c6b3042e))) (q (q (w 0x16da4c7c0bf0cee 0x122021c0430082 0x1ccc27385f10056 0x17442e588948057) (w 0x1cce4ce82268093 0x266606e81f505b9 0x25040f180a70815 0x1f743c385e7042e)) (q (w 0x1acc06c80cd01ba 0x102e033840a81b3 0x250607480d50f19 0x26760368061161d) (w 0x1222028c05103f9 0xef459a41fd877e 0xe621dec5eb00c6 0x168445b89a78076))))) (q (q (q (q (w 0x26e62c385df136a 0x2b924dfc6fd12f9 0x10ac53f49c58346 0xee42f7842b9252) (w 0xf142178272938f 0x16244db427388be 0x26de5ac8b00885f 0x25924e6cacb1381)) (q (w 0x2732449c6bd1126 0x185c2d0496581f6 0x1c843b3844e8b43 0x12b447c8506889f) (w 0x26bc16b839a8c2f 0x1d9e15e89c085af 0x19f436286c703f9 0xb5e43c82d683fb))) (q (q (w 0x21e6340858f136d 0x2d6424483b51705 0x12f629a84bc91f3 0x105616383050829) (w 0x1f024d7c6970a71 0x27361a587cb065e 0x25324fbc33d05e9 0x27dc2d3494d8dfa)) (q (w 0xd2c4fb88310696 0xa8439d819a93ef 0x9e404e8a290337 0xa8636f8383070a) (w 0x257a037c30300dd 0x1f4239dc9a904ce 0x1bc3ec873b15ae 0x290c31182910f86)))) (q (q (q (w 0x1f1435e86df0706 0xdf4194833b0f96 0x1be37e86970daa 0x1f1a3e2c87f1461) (w 0x27dc4d787d700de 0x188c3b5864c80df 0x15dc28b852d0ca6 0xe14148818d1296)) (q (w 0x115427386fd0706 0x1f2e52182f48ed7 0x184c19e833b0fbe 0xc1406c8bee8c27) (w 0x1fb206cc33d0fba 0x1fec1eb81010056 0xcf43ee808b01b2 0x1a5c36a837d060a))) (q (q (w 0x2eb420588308057 0x211c35e86b3042e 0x2b3c39d81671452 0x22ac34b8383070a) (w 0x2064185879d0f36 0x1f844a6833f1072 0x1564309802b1002 0xae03789f7135e)) (q (w 0x1fe419f887f1055 0x21d43d388b08117 0x5bc0b58a2914c2 0x20ac2648acf070a) (w 0x6ac4a6833f112a 0x22c40a830b0ff2 0xac3dc88871142 0x27dc4d7855900de))))))) (q (q (q (q (q (q (w 0x24c4440402b8d2e 0x22ac34b8297070a 0x290c430406f85c6 0x1bc3f1833f1036) (w 0x229a037c9af0ab2 0x9e40cd408b8056 0x36604e86df1452 0x2b3a080c51707e1)) (q (w 0x22ac34b83851262 0x26bc2ac816785c6 0x1ffa0b5c08b13ee 0x277439c419b90ca) (w 0x27406c89310cbe 0xb8c4558383070a 0x26bc2ac816b0d2e 0x22c4fb802b00de))) (q (q (w 0x1be34b82a08057 0x226a045c33d107d 0x1b5c3e3402b8056 0x26fa06cc02b135e) (w 0x1f0a0b5c6c70a2e 0x3664e680d90f8a 0x248c12681070a79 0x27144a1804b12ea)) (q (w 0x139c1de806d0f7e 0x25343ee830b0bda 0x12c4a687e28097 0x12a150c3510097) (w 0x26bc2ac82a102ce 0x69a025c0d90056 0x1f7429183530bda 0x2364364832f12fa)))) (q (q (q (w 0xa120b3c6fd0c2a 0x19fc362845307f6 0xc2c4f1823d0786 0x20143f283530bda) (w 0x185437e88d902ce 0x59c09f41a78d12 0x1b541a1834b034e 0x1e4c2f68648834f)) (q (w 0x28a436f8acf0c46 0x165429289bf0d6e 0x1a5c30a86fd02ce 0xe1401589af0ab2) (w 0xe0c14a82911156 0xac4d7804b034e 0xa843b5404b81b2 0x12c06c802b135e))) (q (q (w 0x17b40f5881c847b 0x1bc35e86fd02ce 0x12c0cd823d034e 0x36401589af0ab2) (w 0x1be1a588308097 0xa64197833d0706 0x295c3f240d98096 0x12c06c8a4302cf)) (q (w 0x20741a5879681b3 0x156434b832f067e 0xcb45ed85948337 0x36414b819b0fbe) (w 0x12c34b89af0ab2 0x36655385a28097 0x2c20cdc1d11249 0x14fc37041a780d6))))) (q (q (q (q (w 0x28e40f5c69710ea 0x94418d423d9156 0x2b1c51382518586 0x10142888988852f) (w 0x1cbc11e829707fe 0x28fc14a88ab0b76 0xe1404e818f0ab2 0x295c4b083830a72)) (q (w 0x1e3a0c7c6970996 0x2d220c7c18f067a 0x27413c81eb04a2 0x1b7c3cd8835145e) (w 0x28dc4558383070a 0x63c418834b0d7a 0x132c29c855914ae 0x2df43fa409d8d2e))) (q (q (w 0x63e3fe87f70ff6 0x9b4135802300e5 0x7ae07881228047 0x69a11ec69b1569) (w 0x152c5b641a792ea 0x94637c86ed0dd6 0x9e621c8ab51139 0x1dc40481a709d9)) (q (w 0x152c4ac825111a2 0x1be437586350dda 0x5d4530407788a6 0x5b4525417182e2) (w 0x69e21d827882db 0x89a13cca571491 0x48c16e429783b2 0x3c40888a3d03da)))) (q (q (q (w 0x1ab44aa83031326 0x274502868d1336 0x4c4a84111858e 0x204c0c188288247) (w 0x1b44376852d0abe 0x46401e85090676 0x256c356831508fa 0x2c0c088809d1336)) (q (w 0x27c201ec343068a 0x266c4ad803d067a 0x211201ec343013a 0xcfc54b88190e76) (w 0x157c3f0844d0a12 0x1da420f838b0ac2 0x153431787151112 0x1bac42380930a5a))) (q (q (w 0x1bd415c85510dda 0x1e743568349068e 0xd14417879b1076 0x266c4ad8843032e) (w 0x9e401e8343013a 0x11ea01ec4cb0656 0x440e686870a02 0x10740914111843e)) (q (w 0xca41a287e48247 0x73619e87e3067a 0xbec18083030221 0xae431a8b53058e) (w 0x1bd437686eb0a5a 0x266c24a834308fa 0x734357868d013a 0x14b437a86ec8223)))))) (q (q (q (q (q (w 0x4441a2855a839b 0x14ac49a4279807a 0x180c5db42a18c32 0x149437b899b0da6) (w 0x18bc03b88888587 0x1bdc3758af50f3a 0x1de357847d0a4a 0x1dc1898b5305f5)) (q (w 0x2bd41be82c30ce2 0x1bdc376852d0dd6 0x4643f086af1336 0x9e4417809d0686) (w 0x180203bc03d0222 0x181c12989f90afe 0xb0e35f86d31016 0x211c18ac79f1071))) (q (q (w 0x8ec11c821707f2 0x19c417d83010626 0x142422380d70586 0x3c41e4835f0e46) (w 0x8f41ac855f0ac2 0x1bac296862314c2 0x266c1a1837d0dda 0x1abc41a879b1076)) (q (w 0x1bd413b8171105e 0x13ac0cb838b0fc2 0x44413c80771086 0x46401e8495096e) (w 0x283a01ec09d08fa 0xc4c17d40778c46 0x44630c812481af 0x5c649c861d15bd)))) (q (q (q (w 0x212401e809d1359 0x239c01ec03d013a 0x8ee01e83848473 0x8f652f84ed0ae5) (w 0xb1c58683030f29 0xb0e563880c84f3 0x1e7a18dc85b1161 0x1be4158432d8a5a)) (q (w 0xcfe03583f48563 0xe9c574893d090d 0xaf43f243498bae 0xf44e083538652) (w 0xf2408a4359867a 0x172c3f685b309b6 0x1a7437b83490afa 0x5ac092435f8fc6))) (q (q (w 0x1cec001416b9186 0x16ec3f6838112be 0x81c08a8ac709b6 0x30c06283c90412) (w 0x172c1af85b30b6a 0x5ac3fc85cf0afa 0x152456a8a6d0c46 0xd643fa818f0d5a)) (q (w 0x15644cd803d0232 0x132c3f7878f0fd2 0x1bdc19e87e30d3a 0x236425c4003813a) (w 0x30e49987f90da6 0x136c15882b70201 0x115437b89690226 0x1ac39b41018be2))))) (q (q (q (q (w 0xddc4fa89751402 0x24d430c812515ea 0x248448785090742 0x9e44bd81010fea) (w 0x1bdc11183030be2 0x1ae22a82c70d5e 0x29b4080c5230f6d 0x44e37b85490562)) (q (w 0x76414c88850249 0x28fc303860f0c32 0x24843bb8509126a 0x76c08987f508c2) (w 0x1f743f288bb0bb2 0xd243f6806b0652 0x1fbc3f4899b0186 0x132c04e86f7067a))) (q (q (w 0x1b4a035c2c70d5e 0x1fe44d486070202 0x63c2a48a6d02d6 0x1bdc2ac899b0fea) (w 0x24ac49e84808187 0xb743fc81d1074e 0x45616383030dae 0x5ac3fd832d14d9)) (q (w 0x1bdc49987f907ca 0x63c3328a3e831f 0x4543ee85dd00ae 0x132c4cd80c308c2) (w 0x1abc04e86f7067a 0x1fec2a289ec8187 0x181c30c8971024a 0xf5c11f83f4822b)))) (q (q (q (w 0x52c08a88df0ca2 0x1fe44bd81d103da 0xc0c36b85f105ba 0x44c22a82c70dee) (w 0x17ac4bd414b8d5e 0x4520b5c45502d6 0x1bdc49a8a3f03b2 0x13144e541018202)) (q (w 0xa4451f87fb0a12 0x193446f86d30a5a 0x404317860f14da 0x52c3ee816b0ff2) (w 0x115408987f50d36 0x1ac06080c30fda 0x1bdc19e899b08fa 0xe00186af013a))) (q (q (w 0x2592035c17b06f1 0x27c41c240c38d52 0xe01e8003067a 0x18d431f88d10ae9) (w 0x22f44e088408203 0x183c44485450202 0x149449a879d0542 0x20bc1978831057a)) (q (w 0x44e00187e1007a 0x22242a2810115a5 0x24d43ce82a10c1e 0x1f8408986af0a4a) (w 0x153430b41018006 0x8e4421411388ea 0x1bd40018101022b 0x1afc360870c8007)))))))))) (q (q (q (q (w 0x12b44a984a68203 0x1abc4fa82508297 0x63e22c899482d7 0x52a0edc68d0005) (w 0x23920a5c66f0cd2 0x2443f088d10a4a 0x52c31a8185008e 0x1be45be8ad50dda)) (q (w 0xc33586690a92 0x76c08a404783b6 0x21f42da4047808e 0x188c33486710932) (w 0x19a437686eb0a5a 0x1a3442041158cd6 0x169c3b388308297 0x52c346882f007a))) (q (q (w 0x210a0edc0470006 0x52c00142518d1a 0x24dc0014279808e 0xb1416185ba8563) (w 0xe0c08082750b02 0x8e4230803d0476 0x132c2e58a390afa 0x69c34688310d36)) (q (w 0x4541b780470f62 0x132c15885cb0afa 0x9e434d86f908c2 0x2492080c1db0006) (w 0x18ac1d685b5037a 0x1e1435f86c10ea6 0x3d438a87230b02 0x172c34d846101f2)))) (q (q (q (w 0x9d41c040f58afa 0x14b4372811b01ea 0x14944688093047a 0x20d441887e102d6) (w 0x404062868d0f3a 0x69c3d8837506de 0x4642e5857d022a 0x19ac01e809d08fa)) (q (w 0x76c26580470006 0xac413c869b08c2 0x1a34423403d8df2 0x13b456c8b76818b) (w 0x5ac29288d11012 0xdd4346879d0fc2 0x18c437486eb0a5a 0x46437c803d018a))) (w 0x19ac334866d08fa 0x76c26580470006 0xc12882790d36 0x38472))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,140193437327385),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1144037463540572278),(12,9740479889253112872969),(15,468400752277372933),(17,81002014753200038947930128),(21,1026937271796375576),(22,40545510826309376730891530528487579796),(23,8560176560494236450949),(33,531481937547378695),(34,65289853472984818926297241),(36,125357748199527),(37,116556755902488),(39,3837138964855463813125),(40,1582208708279871308746537518120969),(44,9740061028098951421956),(45,9740205143287027277828),(46,9740205152083120300036),(47,62870636635070970534658181),(50,8449545644995675234437),(52,53330676506655),(53,7084410014100092207265),(55,837768495260770367),(56,900812294115631236),(59,9408965512751395758175),(61,64383085249239957564981382),(63,127008962420905),(66,14942214005766452543494),(69,14228365396),(70,4320650957624447180485462869581960),(72,95668115996806),(76,436900846807162889),(78,69824693149721),(79,3579082729848245305361),(82,609131788111892360949530804372),(83,8560118005452542083217),(84,8560230603689764896913),(85,499958389288804420),(93,6641530511650326749316),(94,117658147291287),(97,3247018808627530489881),(104,815240603533221972),(105,959365687549337749),(107,4989948188904125261088249311592598),(108,604186074354943536047022768328),(113,549474892626935839),(119,7822230225905956069522),(121,531454995149824019),(129,819724955532386358),(130,64382199801014222205427859),(132,4381527900321481439729077982666900),(135,7748456757111532191891),(136,130307833151644),(137,5172633493307874108342654270357656),(139,963857191877664914),(144,130307833151588),(145,75566940623005555088785586),(146,128657491853468),(151,8523251546599267180693),(155,76775201828336747751743524),(156,9261256434031359631513),(157,55616971036922052972101768),(159,837769594772398143),(165,16443424854),(166,14295441557),(168,1098998720098902164),(172,1004422576154566802),(179,1278010),(180,436899747295649815),(182,396351403905458196),(184,77380476926378989888250061),(191,8523220020303370723478),(193,35737148137504),(199,9445795925764081000593),(202,3579064689608527872017),(205,90716622331972),(206,9224484556820459643050),(208,869290396399902854),(229,1338772745269375909803418336673796),(230,1148555360443285599),(239,55617007930405251917725829),(245,680125463255056409),(249,8707894651364685750405),(252,4706083584322330994628697533776004),(254,9261364529220120412373),(256,7969961814379738636420),(261,10846928735012546469922),(262,10847144907794660253730),(270,1112484776747786402),(271,1035923583082487970),(272,1035927981531652258),(277,3837251556495415623705),(298,737829794609565677363315097612),(300,71032730632416633300484259),(313,564561111473924030507882152068),(317,35667370430758769427734575),(322,77380624464303882124443856),(323,212947450041573385342862540804),(326,9445881521099733590183),(331,3837377657285250457638),(336,1153061708715630749),(338,97318390186118),(341,106114751643782),(348,17114652862),(351,4685909894469522038815),(352,815237302984302614),(363,609136323133377543584632758404),(368,2109588495269298967992738181750792),(369,4161200135),(373,125356406538345),(378,12147982394),(379,855785096552431766),(383,69822587350213336656715910),(394,7379508334047905112149),(397,71637267491291341035053129),(403,4501537035372787810354),(405,1753174),(412,9371761210250601414697),(415,70125372288515545213771921),(422,17614238560734473457059873699915997190),(425,99516271747123),(426,69825498456095),(429,463926291520135173),(430,1245208),(433,869299743725060230),(440,1148522920890466438),(441,9408708773487305965718),(452,9002839869818506780819),(457,531485236149411907),(458,7895778485578060464195),(459,59380608049219),(460,887298196832829572),(461,109412279795844),(462,950348591616016516),(463,1022406185653944452),(472,11953868503918762827780),(473,1115157053444316988857010559924295777032126468),(475,9003074084491283243209),(479,1053968221517553861),(480,8449581680390569140357),(482,1026932878649892996),(483,1026937276964839556),(486,179226167279687),(487,179227241021511),(489,14362935495),(490,15436677319),(491,15436792007),(501,1130473333378105406),(502,119311374540937),(509,8523251547150365376681),(516,33551602663466231138893870),(518,923326993851793540),(521,123616244075262640916799494),(522,968378385771700377),(523,986377388634980484),(524,1058434982672908420),(526,128657491853447),(529,436900846807654432),(533,4706086069875033720018330048471174),(534,77380476926378439998079176),(535,1099007517265797284),(539,1531968),(543,1008921229187940496),(544,74357719596934553090203814),(545,1004400035360940166),(546,1144045712361414830),(548,18445188629502782599727253331441336326),(551,237708971168674583382570696710),(558,120410819035284),(559,125357748953229),(562,10256772556582583205911),(563,262469585527588075253608267780),(566,14942268070955837972498),(575,31435797989182994966454308),(578,3726638666391285735444),(581,990910679573102740),(585,65289853454972069885542553),(594,633897239908037660842060873760),(597,1153061708111863998),(606,4685909891718998056985),(615,3578997148809330630676),(639,9076793500193768792262),(641,74357940935343790536409266),(672,12913288357382577635358),(679,1031441426414936227),(681,1008928926708973726),(682,1144037465621479582),(683,1144036915530088606),(685,1474618),(710,1148547113099509926),(715,3246771085906261729288),(720,9003056068993060806852),(722,1062977070777794724),(723,1532084),(725,810731504334020673),(727,837768495260770345),(736,1071984270166769830),(738,990909029164671124),(743,495452590638030889),(749,3726571092053426774024),(752,436899197540278292),(756,122060489269402),(764,6899911046515867852950),(765,4501537039771236974642),(774,9445881512852255801520),(783,7932928714643804045465),(784,9408663734191557648528),(788,1648378493627318318),(789,1648386740300103726),(795,1148544911861424294),(796,77380661420849021597499567),(797,1144045712696983726),(805,1071982619355644073),(809,69826371108926),(810,54429986775078),(811,74356870898046587466571838),(812,1031445275377049801),(813,65288783422205408773832849),(816,12886188096),(818,3726571101399275610120),(848,139652339499127),(851,69823915515782244624154758),(881,3837319124235667931153),(882,4353854988144777797654),(887,1153061708313116862),(888,62870636635070971071570060),(897,14351864145614343290884),(898,14352044320389790793794),(899,14499438098204019703812),(900,14647012050793696116740),(901,35667112131297494145056841),(903,14794766178158820032578),(904,14610172612439680614406),(905,609122116668419432823647404168),(906,15089787958356128956422),(909,3252489),(910,193141617416327572405648146436),(911,3219725),(912,14351918195407746891782),(913,14462598659850004201478),(914,3219733),(915,45036397922786360118911058),(916,9777152703221035737092),(917,1049448671051579432),(919,3219805),(920,3252501),(921,4989928379747691700900711121625124),(922,3252503),(925,3800484189480675581997),(926,35738087776304),(928,3252519),(930,3350823),(931,3219755),(932,193133457167108237248782532614),(933,70126220757662196756037765),(934,9445602264932320223377),(935,900808995714924616),(937,14499618272979467206722),(938,3252549),(940,3252551),(942,8560248627436069265541),(943,74356870862036485904154771),(944,14610298737421724516418),(945,262472305979671137239970709570),(946,15053020595190753755202),(950,6678464537692285845544),(951,1053962173263708200),(956,1144003375592931454),(960,60755311621173496046141574),(961,13540261456164526620678),(963,89070912028804),(964,128657693253728),(965,963859390498111574),(966,729666712316706840),(968,954852191243370580),(972,98966919331972),(975,463922444504834121),(976,819744202422255670),(977,837758600931737658),(978,105007722897449),(980,864780198695960640),(981,604181237950387018668943917188),(982,1053962173800874068),(983,8707894651364685938852),(985,4501537037571811065906),(986,1572928),(989,15053110669932885622814),(990,619044376439724661944037318790),(997,6678423986048078290985),(998,12215287927),(999,69823915515782244624121992),(1013,1148547663124029610),(1016,74357461333478982599090322),(1029,1286188),(1040,69822948237350),(1041,1053962173263970376),(1042,2576128492272046993798200480104454),(1043,8412679162495584509989),(1046,1071984270166646947),(1051,1067472972682985556),(1054,74355727132375418844422291),(1063,75566940623001157109244051),(1068,7379512873936181411912),(1070,972894631594533017),(1075,1053963823135326272),(1076,3837170490052855488520),(1078,1053968221718880453),(1079,1053962173263904832),(1084,604184563013161039129321316486),(1085,8449581680390569533588),(1087,35738289020969),(1089,973056536625236998775969464324),(1092,128657491853492),(1093,14228562004),(1094,4353895527687310065702),(1097,35893517124252781412683819985146437687),(1099,1835104),(1101,1736788),(1103,69218973125754597615673497),(1105,130306759196736),(1111,55617081717386495296479377),(1113,99517815881782),(1115,1044962120432017571),(1116,1148520721666203798),(1120,3763460089245669244944),(1122,89070979195029),(1123,3468384250457521315862),(1124,3579064714899979952159),(1125,4058752127206357917737),(1126,8523224525002375504008),(1127,7859114700806403817619),(1129,7121204404911619604625),(1130,13423353928),(1131,2150158270771006118228631549427716),(1133,3984965149814423920681),(1134,3837125451857222836232),(1136,9002826357370692771973),(1137,1638472),(1139,53330676531225),(1140,463906499706937385),(1141,4058752127205888016406),(1142,193140408490553001469529890820),(1143,463926292795432998),(1144,9003002018649833939091),(1145,9076798002144061595846),(1146,35667370430758769427669033),(1147,1004372544080232558),(1148,604185469449262325870014120137),(1149,9076770979996407218326),(1150,74356833941526190025367704),(1151,2150158270771006118235229424582662),(1152,4686022498754260066359),(1153,9002970490153102155909),(1154,64382716314358482300223624),(1155,567045152502920110435027959940),(1156,70126220762173494709846185),(1157,77077544224957612397109392),(1158,75566387153117803982545065),(1160,9003002020299303198868),(1161,869292046204256390),(1162,8560158545546373832840),(1163,869295345141883030),(1164,74355727132375418508853392),(1165,105015240040582),(1166,7010591510957722460310),(1167,968375087236694163),(1169,574469467638996418572978274436),(1170,56631627382820),(1171,9076626847213192241302),(1172,8560320698775009566884),(1173,486444290798067748),(1174,8523368657784919367830),(1175,604186074244249558057103949956),(1177,15906078820),(1178,1153061708715884764),(1179,2007140),(1181,9408668240540568117401),(1183,534847829968333896031388483717),(1184,7859128216003466666008),(1185,70126146975197199200444552),(1186,8560118008751278309512),(1187,633900866390546823362899493064),(1188,8560118009301034098824),(1191,572024229395619902),(1192,5071211541165355067697819817230470),(1194,64986773391292577327947926),(1195,9371810715761507786807),(1198,73752924434039987816964244),(1201,8707908163813708046537),(1203,8818588603513530818696),(1205,69825297104947),(1206,117660295012438),(1207,499958389490360388),(1208,59380540940324),(1209,1099007517265797316),(1210,97318121750662),(1211,9003002020299303198916),(1212,1153052362263036112),(1213,140203505025232),(1214,140754267447516),(1215,8560320698775009304709),(1216,1040457422299799716),(1217,15436521574),(1218,905324691513983121),(1219,3800484178484351311913),(1221,8523251546600273944726),(1222,119859250946199),(1223,3732416506929425325266455986593936),(1224,12818325552),(1225,9076653869361651851427),(1227,455615133428830169469295992983),(1228,73752924434039987816833157),(1229,2056318),(1230,4949472509238775234862699766775945),(1231,9002835366218879410324),(1232,1040432681274597526),(1233,1071983718397567139),(1234,752158315597078564),(1235,887299847174111366),(1236,486445391383535689),(1237,17047142519),(1238,17047134334),(1240,3732416491514034475475223639154761),(1241,1144013821423296638),(1242,1099008066954502308),(1243,604181238061297200779406622854),(1244,604186074318050032504494243974),(1245,1053944579265757355),(1246,2080894),(1248,391847256133091353),(1249,1582191373794443236556237485244420),(1251,567041827846181647724343140486),(1252,572022030170857531),(1253,486445391383207977),(1255,9113790571682373214404),(1256,65289927187904619238072468),(1257,140754066047181),(1258,1148545463832297670),(1259,5571448183400665071686),(1260,995403825450491986),(1261,70125113957525223174881433),(1263,4353868500592994476102),(1264,572010484828979259),(1266,4990042272649342409390900605296790),(1267,40878142403238240929929655794224275476),(1268,9445602264933326987424),(1269,140203236565206),(1271,4353827965997123420182),(1273,65289927187904618030112904),(1274,1148522920622030982),(1277,55617339931263982684496008),(1281,8191327264457341984921),(1283,300845505733192607123278528083850012336273),(1284,486445941139071012),(1285,8449410519962276364451),(1288,3837386668332527419400),(1290,99516675145860),(1292,9408708773487305949344),(1293,963857191877664917),(1294,609131183648982553635815882901),(1295,572010484829003835),(1296,119688341966159519812812806),(1297,9224362949183414198299),(1298,4686022498754260115515),(1305,35738087710761),(1307,35738087579673),(1310,619044377583409274917980520580),(1311,1482796),(1312,99510164897833),(1313,571992890763747369),(1314,1482816),(1315,1376296),(1318,53330676416537),(1319,1581236),(1320,1474624),(1322,16845996212),(1323,187),(1326,31435318297265438485454873),(1328,51682885672982),(1330,116561655046169),(1332,436884901003075609),(1333,47152018080079915230937104),(1334,1153061708850094302),(1335,292185285143085369019565654038),(1336,4501537032622733451283),(1337,481942341511651369),(1338,1076430138118160478),(1340,42540468498610612043376402009982492742),(1341,572024229194113079),(1342,1022435876964696212),(1344,391847256132993049),(1345,14499438109751106387972),(1346,887309743919513732),(1347,9076622342513851834518),(1350,4381515518200931344485162485579785),(1352,53330676473887),(1353,73752334255334215747051668),(1355,140752858087550),(1356,9003002018649834152084),(1359,74356833937021490886369432),(1360,1144036915530088609),(1361,436884902143983641),(1362,35667370430758769427931209),(1366,33249297426088779860983830),(1367,2576170576490284032236265043787782),(1368,9003002018649968648388),(1372,128657491853505),(1374,21103644591356310488466182758950109190),(1375,9076626847213796245527),(1376,2150175607069896720337866078683142),(1377,53330676359185),(1380,35667112104275346490728470),(1382,3800421132487614603289),(1383,237708063994631475549702389766),(1384,1153061709118496927),(1389,1108014716520554662),(1390,1062977070778040516),(1392,15504023748),(1393,7969822189595405746312),(1394,65288746528717261757423752),(1395,968391031162069145),(1397,70730204146705234585125013),(1400,7969822190145161576581),(1404,70125113957525223174865049),(1405,1144045712898310318),(1406,9445881521099733713071),(1407,1148553157863170223),(1408,544758907139085341769740632196),(1410,70126146975193350909526149),(1411,8449514110450958409861),(1412,8560118009301034123397),(1413,9408668240540568248489),(1419,9076626847213796245663),(1420,4685909892270431715390),(1422,3579082729848782200849),(1423,999917328065290387),(1424,4949472510447701054496573549084804),(1425,9076870068535265927331),(1427,9076640358562769789097),(1428,1040457421293019305),(1431,73751264213560905203613829),(1435,980477830443131674390876635142),(1437,1153051261677510782),(1438,9371972910221762240575),(1439,8449599694786998206597),(1441,90716957892709),(1443,9261373532570748764310),(1445,125909249466537),(1446,5571448186699267104838),(1448,887268507200036900),(1450,15705284821),(1451,8449599696438547783828),(1452,9003002018649834406021),(1453,1035933479626268736),(1454,3579064702802667421704),(1456,9408947490659057287334),(1459,12818325536),(1460,121510262734932),(1464,127008962683081),(1465,140204511633628),(1468,9445881513402145833161),(1472,8634058123378244501636),(1474,579421832369809290518511001762),(1476,1053962173935091798),(1477,75566940623001156840734867),(1478,604185469892033728732838142116),(1479,57430765657765662059315344),(1482,15436791927),(1486,905319193217540233),(1488,1153061708312854623),(1489,1153061699789250623),(1492,9445804952208547651729),(1493,1153052362330144913),(1494,69822255308815611099938950),(1495,1053967671761666148),(1496,783714856385847430),(1497,118211795460249),(1498,7711207445555250233352),(1499,130307833151668),(1507,7895936133009253769302),(1509,900805694293991495),(1512,729669461565677652),(1523,572010484829167638),(1524,55616823408919120069165201),(1526,7084364964907732607040),(1529,6862999513178378526785),(1532,105015507689513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481200,get4 s2481200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205a01ec5010aad 0xc4d640478672 0x2740018849013a 0x2763618b728007) (w 0x18da062c1e50491 0xefc2d040f5842e 0x406169875e81f3 0xe0a08ac67f0de5)) (q (w 0xd144e0416b852a 0x1e0c31541a7857a 0x68400b41db887a 0x72417c42398362) (w 0x1b34283423b838a 0x5e60bc8116847b 0x26040f481f50735 0xb1c1818b2e84a3))) (q (q (w 0x7d40f4839c84eb 0xac605e816484f3 0x21dc40f81d9100d 0xb162f389d48587) (w 0x1bac33f8b4d0601 0x83c09d43018d5e 0x194c13b8aae8277 0x3fc460432d8dba)) (q (w 0x1f9a1a4c499092e 0x1aac5b0435981ce 0x20ca1b7c5e706bf 0xa2412e435986b2) (w 0x12ac0e383818642 0xd6424841c78fd6 0x1a2433e86c510ce 0xbe44c289f486b3)))) (q (q (q (w 0xc0c4ae43ad8d5e 0x1a0c5a543bd858e 0xf60be803c8787 0x12721f2c261039d) (w 0x3ec0618aad1746 0x8ae2ea822a8187 0x18121f8c49f07a5 0x167a144c6eb0512)) (q (w 0x9be305826f084e 0x1222091c6770245 0x2c0098399073a 0xe6a1fac41d002a) (w 0x17bc44f897f03ca 0x1b2c31c43ff938e 0xeec1da8b80880b 0x102e33489ce876b))) (q (q (w 0x107600481e9125d 0x107e2f3890907f5 0xd601a8431078d 0x50a0acc50502b1) (w 0x4345738927011a 0x1b426c830b0d6a 0xf1e2f58962811b 0x1a642e883cb0185)) (q (w 0x83c45786208187 0xbea213c30b05a2 0xb1c008810713ca 0x181c5a84431860a) (w 0x12e001804a8873 0x240221dc0cd13f5 0x1bd449a443d8d7a 0xee4272842a889b))))) (q (q (q (q (w 0x11bc26c848c8857 0x63c06780d888f7 0x11141b1841111a6 0x68450c838f0c76) (w 0x19243448107122e 0x1bfc15a86150bda 0x31610780c4888b 0x1882243c0611609)) (q (w 0x1abc3a681a115fe 0xc1c15a86fb1432 0x193c57d818e860f 0x63e22c80890be2) (w 0x245a24fc4df13e5 0x68209ac1a1026a 0x1b4086849f122e 0x12ae4c18846893f))) (q (q (w 0x1e4225bc60f0da5 0x3443c344b98096 0x25c4014859881a3 0x44e35681128053) (w 0x2852262c0571421 0x1e740078005001a 0x362ef84aa800b 0xf52007c8cd0955)) (q (w 0x16b431d43d58b5a 0xf5e2d683d689b7 0x12aa275c5870955 0x16f425545118c62) (w 0x14e62e184aa8a57 0x12aa29ec5bf0955 0x171c255453f8b82 0x8862d682208a9b)))) (q (q (q (w 0x12aa10fc5ad043d 0x1acc25545518bca 0x16062d685f28aff 0x12aa2c3c5e30955) (w 0x1ac425545958bce 0x168635584aa8b3f 0x12aa10bc2170955 0x18b4255458f8b1e)) (q (w 0x16ee31984aa8b47 0x12aa1e8c3d10955 0x84425542198432 0x85610a84aa8423) (w 0x12aa10dc21b0955 0x260425545bd925a 0x17064ea84aa8b7f 0x12aa2e1c7eb0955))) (q (q (w 0x268c25545c7905a 0xede1db84aa8bbf 0x12aa2f1cad10955 0xae425545e595c2) (w 0x179e4da84aa8573 0xa122f9cadb0955 0x1fc425542858b5a 0x4be09784aa8c07)) (q (w 0x12aa220c4410955 0x1d2c25546138d4e 0x18b645b84aa8c2f 0x12aa318c5ad16b5) (w 0x2434255463393d6 0x16362c684aa8c6f 0x12aa31ccb790955 0x2dc4255463b975a)))))) (q (q (q (q (q (w 0x19462d68b948c9f 0x12aa353c90b0955 0x268425542ff85fe 0x1ac63e784aa8d57) (w 0x12aa03fc07f0955 0x2ca4255442d885a 0xfee1fd84aa8d67 0x12aa0bfc17f0955)) (q (w 0x26e425546d79646 0x1bce4c584aa8dbb 0x12aa37cc8790955 0x5c425542d785ae) (w 0x3d607a84aa82e3 0x12aa1afc35f0955 0x71c255436f86de 0x94612884aa838f))) (q (q (w 0x12aa20fc41f0955 0x16b421842c5858a 0x11162d684448863 0x1bba0c7c5ad031d) (w 0xc021b4c63506d2 0x85c29c43019742 0xcfa255c5950afe 0xfd219fc5f108b2)) (q (w 0xfd62ac84e30f12 0xc3c8841916a9 0x1e4434587ab000a 0x1e6222cc0050006) (w 0x34622c800301a2 0x5c25c868b07e9 0x105c20c86d50d2e 0x3443c6837d081a)))) (q (q (q (w 0x2f443d54017800a 0x11f420c878716aa 0x1abc51e43f5800a 0x106600287a11166) (w 0x3443c6868b07e9 0x12e626b84a288b3 0x2420b5c34702d5 0x144834091800a)) (q (w 0x110e0028442868f 0xa92155c0050555 0x141b842a5800a 0x16b600289f486e3) (w 0xd8a386c0051235 0x142064363800a 0xe76002839c881b 0x105a39bc0051245))) (q (q (w 0x141cf4417800a 0xe660028398873f 0x25d239cc0051479 0x14542474b800a) (w 0x1d9e0028b008ebf 0x1ef23b4c0051225 0x14309476b800a 0x18ee002863a8c27)) (q (w 0xbfa0d0c0050341 0x143d542ff800a 0x1ee002807a8eef 0x1b723c1c005136d) (w 0x143c046dd800a 0x1be600286f88f03 0x25423c2c0051125 0x141ff4793800a))))) (q (q (q (q (w 0x1e5600289a687ff 0x2ec21d6c0050759 0x141da4797800a 0x9e60028278876b) (w 0x10aa11cc0050471 0x14222442b800a 0xc1e0028306888b 0x127a09ac0050269)) (q (w 0x167c3434005800a 0xacc378449f88de 0x1e86070847a8f3b 0xfea3d3c10b0121) (w 0x42c17b47ab8616 0x1cc38f87188f63 0xd9c183405b80b6 0xc1e1b1838e80e7))) (q (q (w 0x107e20f806706c5 0xdc414185ad06f1 0x1ba43248bab0312 0x172c2d087198dd6) (w 0x165438c47b78b92 0x1b0c2d087bd8a22 0xf5457347bf8dea 0xb44343408d811a)) (q (w 0x5123e2c58f0afe 0x13941ff47cf8342 0x1a2c3c488f887ff 0x1f4626b8ab08f13) (w 0x16f23ebc58b1695 0x144437445bd89ae 0xa64399887e8fb3 0xc1416389988e67)))) (q (q (q (w 0x1fae30a85e68fbf 0x1a1a218c6af0861 0x144437547ef89d6 0x13ac1af47f18b42) (w 0xc3c4ed47f7801a 0x18ec03683d28ff7 0x11207ac30b01ea 0x6bc32d40458592)) (q (w 0x1bbc1ea85108593 0x8441b7465b8946 0x17ac49442118b1e 0xb1c18182dc86df) (w 0xf1e27583c68fff 0xb72402c2d31079 0x2be2404c69301c2 0x107c007480d8be2))) (q (q (w 0x84c4cb8916801f 0xa8c048441f8342 0x2407542a3855a 0x13941a340eb8022) (w 0x1b6c2af42ad8772 0x1b141df8358868f 0x12fc38543598d8e 0x204e2698a5c8e17)) (q (w 0x204a3fdc2b50ff5 0x1b1c3c448138bba 0xeda40ac67d0d8a 0x258a1dbc6890c3a) (w 0x168c4bc481b8c22 0x13862708896903b 0x225a37bc6f7112d 0x147c44b46fd8dfa))))))) (q (q (q (q (q (q (w 0x138e27188968a3f 0x225a380c701112d 0x149444b45658aca 0x6b60d688968a4b) (w 0x225a0d5c1ab112d 0x114444b45218a42 0x148e291889688a3 0x225a28ec51d112d)) (q (w 0x152444b445388a6 0x15162a288968a93 0x225a2a3c547112d 0x159c44b454b8a96) (w 0x115622a88968acf 0x225a22bc457112d 0x116c44b456d8ada 0x15be2b7889688b7))) (q (q (w 0x225a2b5c56b112d 0x139c44b45698ad2 0x137626e889689cf 0x225a26ac4d5112d) (w 0x145444b41b38366 0x145e28b88968a2b 0x225a2a1c543112d 0x68c44b41a5834a)) (q (w 0x67e0cf88968347 0x225a0dac1b5112d 0x15e444b41b18362 0x15c62b888968af3) (w 0x225a2b9c573112d 0x15dc44b45758aea 0x154e2ac85528aef 0x10fa2aac5590aa9)))) (q (q (q (w 0x1564277443f8ab2 0x6e62ac81b889df 0x2da2274c55909d1 0x22411c45598a3e) (w 0xda637d83688473 0xa8240ac4e11029 0xc2400242a18dea 0xc26351843c800b)) (q (w 0xb220d7c1af0f39 0x17c43fd42c9861e 0x1e262708788887b 0x107a007c30f001d) (w 0x103c07c441f861e 0x10602081ca81f3 0x1c2a0e5c5d50989 0xc3c22244c58d4a))) (q (q (w 0x30e26080c2861f 0x26c21a4c6a90691 0x1a8c3c244458d3e 0x17562a486e88983) (w 0x20403e833d14d5 0x100c20083fd0106 0x2062a48a0280fb 0x1ba203ec07d1075)) (q (w 0x185431f89470cee 0x20e28f857108aa 0xff63c48815096d 0x1006356854914d9) (w 0x2b62b980ad0ae1 0x15c2201c3d10971 0xe2225bc4530a3a 0x152c37744b983de))))) (q (q (q (q (w 0x1a8e31a80908a3b 0x1472281c5010a05 0x115c1f9451d8c82 0x190600a8b8487e7) (w 0x1ebc01b833503ed 0x124457580eb0c3a 0x19f433d86890a3e 0x1aa636286c7077e)) (q (w 0x147c35484e303f9 0x185456e46a98d12 0x1b1c1df867b0bda 0x2c00b47858d8a) (w 0x1e764378013002a 0xdc00585270921 0x1ebe36386c50cfa 0x5400b8ab90f51))) (q (q (w 0xefc3d7899b0026 0x5e34486c50d8e 0xbf429a8309105d 0x4e426c81311082) (w 0x20c40fb81c501d6 0x19fc19b83350d52 0x1e144cd86c90ce6 0x124416d81fd0f5e)) (q (w 0xefc33e80170a4e 0x4e634486c50d8e 0xb6c09c85af06b1 0x149c248899b0d92) (w 0x1b1c1df867d002e 0x103209cc6890d8a 0x20020fec1e901aa 0x149c24881fd0272)))) (q (q (q (w 0x19f434487af002e 0x1e1436286c7077e 0x5c09085a8802f 0x19ec3448593077e) (w 0x291200bc6c70d8a 0x5c19e87f30096 0x12c41f41399336 0x5c09c899b03fb)) (q (w 0x1f9200bc1391066 0x293c00b42fd866e 0x440fb40178272 0x114c2bc4139800e) (w 0x87e0e2821e86b3 0x23b21dfc333149d 0x1f44e145a980fa 0x19ce03e87108b5f))) (q (q (w 0x1c82354c07d0ec1 0x1f4042471180fa 0x1c8603e8722810b 0x1d9238ac07d0e29) (w 0x1f43a9472380fa 0x1c3e03e870e8ea7 0x1d8a382c07d0e09 0x1f447f476180fa)) (q (w 0x1d9603e8a208ec7 0x119a1d9c07d0765 0x1f438e446780fa 0x1e1603e8b368e3b) (w 0x2aba209c07d0825 0x1f456747af80fa 0xd3603e834c8ff7 0x1423a4c07d0e91)))))) (q (q (q (q (q (w 0x1f455e405180fa 0x113e03e844e903f 0xcb2414c07d11ad 0x12c3f9407d80fa) (w 0x136c326432d867a 0x1ca402e482b8112 0xec43aa86a880bb 0x167c23784028d53)) (q (w 0x1ca62d087d88807 0x1f66163857f0d0d 0x20b6347842f1719 0x1e7241dc5050aa9) (w 0x18a241ec5170a46 0x152437646298efe 0x15bc18348438d5a 0xa6c2d7484788b6))) (q (q (w 0x8ac43481d70526 0x15e10280570396 0xfe20e5c45b0aed 0x186441b429388aa) (w 0x20de00b897c8537 0x6960d281b50121 0x13fa0dac2a50c99 0x128a152c59f07a2)) (q (w 0x152c37643d18a92 0x14441bd44ff86ee 0xeac2ce485b8b76 0x14d4222486183ba) (w 0x2a341164865897e 0xa040ce840490cf 0xb1c49d419d8506 0x145c29187ac90d3)))) (q (q (q (w 0x21e60d6809090eb 0x1ac243ec5d11549 0x1b4a309c613020e 0x12e2358c68b0a3e) (w 0x24225cc691061a 0x41c0658be9021e 0x92c15482209103 0x2403084870fbe)) (q (w 0x8860f78691061a 0x76a442c9b305b9 0x85c2f9489384fa 0x2c5c31d48978b2a) (w 0x251244ec2c7042e 0xd141c24215842a 0x9f44b781da913f 0x23bc2d986e302e6))) (q (q (w 0x15f41d3879f13de 0x1c0442348a18796 0x124427083c4908f 0x1c00880d50f06) (w 0x17bc49447838d26 0x6ac2738578914f 0x7644d248ab88aa 0x13641e048af8532)) (q (w 0x22de1668b8a9167 0x103606a80e90819 0x22ee38081b3071d 0x10261f384250811) (w 0x125c1e787590c51 0x253c329865d0d72 0x15821e7c5350976 0x102204ac095012e))))) (q (q (q (q (w 0x14fc2e483cf0132 0x15740fd86230792 0x197424b85b10892 0x3fc4b582e504fa) (w 0xe5432986b9118e 0x253c35d82e3092a 0x25e29a869d0976 0x14402c80010419)) (q (w 0x1c5c3a1842507ce 0x1c4404283490f5e 0x11242e4855d012e 0x9f41e485b10a7e) (w 0x188c172849703f6 0x3f432e86bb0d72 0x253c329896b01fe 0x1a741718395118e))) (q (q (w 0x12f429a84bb092a 0x1b427281468003 0x166036890480a3 0xd4421b82fd10ad) (w 0x157a000c00106ae 0xa9c0d040978a26 0x8361ed855c81ff 0x23c2153c3330fc1)) (q (w 0x38a171c4e30a3e 0x1f943fd86bd057a 0x4643c78329147e 0x1f8415387e706a2) (w 0x3ec16040e38002 0x38e3f080e30f82 0x114c2ba81890aad 0x11542bc42c1881e)))) (q (q (q (w 0x155c2ba42fd89c2 0x15cc22a84ec8693 0xa5433943958aea 0x10e436943cf853a) (w 0x6c422b857687cf 0x10242d688428813 0xa3c03544098a92 0x1bb4035c5ad06e2)) (q (w 0x10e633484378dd2 0x15ca224c2630681 0x210c37480ad00d6 0xaa035c6ad09ba) (w 0xc23e899b002e 0x12f6239839c892f 0x13b60d881a30121 0x135423786ad07a1))) (q (q (w 0x107c03383068c53 0x3a388c30b048e 0x1843cc400f85fe 0xbfe16382d305a2) (w 0xe3a38bc0390ebd 0x107c17687598dfe 0xc2c17f82b5048e 0x154e27e855285ff)) (q (w 0x1e2c3a788650ef1 0xf5457380cf0f5f 0xb243d381408ff7 0x1fd2164c1a10616) (w 0x1a6453747a7978e 0x22f625f83cb0ba2 0xbfc31083670e99 0x3fc20f42ff8dfe)))))))) (q (q (q (q (q (q (q (w 0x107e06f87fa81ff 0x41c15a88d3060d 0x1bfc007830b0f5e 0x1ebe24a80ff05fe) (w 0x42c178874d0121 0x1ebc030813d1183 0xc2c109820f083e 0x1bfc07f82ff001e)) (q (w 0x1da41c687b08f5f 0x1bfc18587111187 0x84c37f88c08e23 0x1ebc38848c18e22) (w 0x8d42748ae48f5f 0xc2c3a6838f171e 0x230438880ff0dfe 0x19c2748144918f))) (q (q (w 0xc2c3d788c706c6 0x1ebe24a88c101fe 0x27a41b1838d031d 0x3fc17f830b0f5e) (w 0x5120c7c00f0dfe 0xc1a3d7c06d09ce 0x1bfc1858067046a 0x211211ac71101fe)) (q (w 0x10d416043078bda 0x6ba463c079086b 0xe341b18161108e 0x4f40a2818f13d2) (w 0x3fc18588c1046a 0x17b43fc88cd8dfe 0x3fc4f4838d049e 0x234611a830b0dfe)))) (q (q (q (w 0x7ec46888ef0fd9 0x1c44460818f0f5e 0x233418580ff001e 0x195c242889a831f) (w 0x195e19b87f8890b 0x12bc20f84e9090a 0x1e9a20fc3d50182 0x51409e818f09ba)) (q (w 0x1c4410788c1046a 0x23520c7c30b01fe 0xbcc1a1818f083e 0x20341c7824f0bda) (w 0x8d40a2813d056a 0x3fc388820f1182 0xc2c00782ff0dfe 0xbda07fc2ff137a))) (q (q (w 0xc2c118806706c6 0x584463418f81fe 0x1c0442386f104e2 0xc2c0c7813d006e) (w 0xacc07f89170342 0x68409e416186c6 0x1f3a118c30b122e 0x27842714235922e)) (q (w 0x41c067823084e3 0x6cc27181468567 0x29bc4498aac85e7 0x2104432884885ff) (w 0x7b401b807305e6 0x2b9c46a80ff0616 0x21921c7c00f07aa 0x15e220fc00f0616))))) (q (q (q (q (w 0xd8c22d8485940e 0xc2c0f088bb0e02 0x1c460d980ff0482 0x22ec38081cb06c5) (w 0x105c2ab81cb8366 0xbcc57280db0e22 0xc2c20f81b309c6 0xf5457380ff0482)) (q (w 0xbce36a82b3001e 0x235417983370fe9 0xe3c00783d515ce 0x78c039884885e7) (w 0x1cc3bc441f81fe 0xe3c179841f0e23 0x21940b042f38566 0x22940d088ad028a))) (q (q (w 0x247c48b82f706e6 0x3c18582d3020e 0x116c46381ae871f 0x22ec3808363066e) (w 0x1cc45688650366 0x7240f0861f114a 0x904007830b0f22 0x1bc20d7c0ff0466)) (q (w 0x22ec0a38363108e 0x22b445288650366 0xcc1188073021a 0xbcc1c781af006e) (w 0x904007830b11aa 0x8d20d7c0ff0466 0x17c40d742358616 0x1cdc3b48948835f)))) (q (q (q (w 0xc2c272875d15ca 0xf5c15989150342 0x22f2179c00f011a 0x9343a7878b03f6) (w 0x2b9407887691292 0x24540d0830b046a 0xbcc159800f011a 0x8c403987fa871f)) (q (w 0x1d3c18588bd01e2 0xacc007808d0f16 0x138c185824d03f6 0x23615a82f3071e) (w 0x2522159c3650f61 0x3fc18581c51186 0xbc437f874c838b 0x42c3b48091049a))) (q (q (w 0xc2c04680370462 0x2360e2891501fe 0x15b415ac33f09d1 0x93402f82f10e9a) (w 0x4343b4809107ae 0xcc11882c90216 0x3c185803b006e 0x23448a81a101fe)) (q (w 0x32c3f941a1835e 0x6843c881070462 0x2360d781c5011a 0x8cc007830f03f1) (w 0xcdc0778037045e 0xb6c046847d0616 0x32e19a823101fe 0x17a0d0c2b51175)))))) (q (q (q (q (q (w 0x22f43a740338066 0xfdc16480370f16 0x1e54078823303f6 0x4341eb820f020e) (w 0x3fc10980cb001e 0x1e5404883d70342 0x41c085810d05e2 0x84c107822f0196)) (q (w 0x11f407f800f0616 0x27840b0405f811a 0xd9c1b087790f46 0x1e2c18582f70686) (w 0xf2c2f8874e8197 0x1a6406580f113de 0x1da4126808d001e 0x12bc02f830b0566))) (q (q (w 0x13a422d40cb8f16 0x13a2019c03307de 0xcc1b188bb0be2 0x23423e80ff0196) (w 0xc2c1598769049a 0x1e2019c13500be 0xd8c3788435066e 0x13a445d88470e02)) (q (w 0x240f0843d00e6 0x1da4046847d01fe 0x4d402f830b0566 0x10f4274816080f3) (w 0x17c17b808d08fa 0xb4c185810706e6 0x15e2019c0790066 0x155c27e836308b6)))) (q (q (q (w 0x1cc0e588bb0e02 0xc2c15987690366 0x3ba03cc03300be 0x32e0f1847d066e) (w 0x1fd43f68865026d 0x32c0a381a901df 0xcc11a810703a2 0x3c039808d00f2)) (q (w 0x17c418580ff03ca 0xc2c1598769049a 0x1cc07740cb80be 0x3c07f81d1087a) (w 0x6a4046807900be 0x1ce019830b028e 0x6a403981f10f0d 0x41c18580ff028e))) (q (q (w 0x1ce0658033046a 0xdc3c58be70e21 0x41c03c80cb00e6 0x3fc019823501e2) (w 0x105c2aa4033811a 0x12b401b84dd06ce 0x8d417b89270d0a 0x187c48f83d50462)) (q (w 0xcc002810d0d6a 0x3c185805f0566 0xd8c3ac400581fe 0x3fc11f813300ce) (w 0x161858005031e 0x19a41b6842f04c1 0xabc0858b1705ee 0x282c06282810e96))))) (q (q (q (q (w 0xc2c168820f03ca 0xce1098090801f 0x1d3c02fc4b91071 0x2252039c00f00c2) (w 0x17e2e885cb00be 0xaa408581df0fd9 0x17c3a784870e96 0x17442e58895001e)) (q (w 0x92a02fc30b0b92 0x26b203cc20f03c6 0x1a4c15b802b0c42 0x7b406e8275049e) (w 0x46403c874f0442 0xb1c002886b0616 0x2264404802a811b 0x1d3c31081e3018b))) (q (q (w 0x234030806700e6 0xc2c08c8839058e 0x312039c00510d6 0x46403382430c42) (w 0xb1c002886b0616 0xc2c5f487ec811b 0x298403b85b4818b 0x3c408682f11122)) (q (w 0x7ec4d68621018a 0x1a4c389888f0056 0x46416e86690cd6 0x21ac02f86990616) (w 0x1c4a02fc2c7000a 0x1d3c4d6820f0d5e 0x17c07080dd0056 0x14435830b0232)))) (q (q (q (w 0xb1c111872b0afa 0x216403985ed011a 0x1ce37b86b080bf 0xb4421382b70c41) (w 0x17e02f883880ef 0x2360a985f90121 0x2fc1b6867705f5 0xb4c2fc808d0122)) (q (w 0x11dc1098880811b 0x316169830b0c3e 0x2672040c4dd0101 0x19a433b81cf03ca) (w 0xc2c593825b0cea 0x192065c20f05a2 0x1ffa032cb07015e 0x1a3447040af8d26))) (q (q (w 0x3fe22d80b081df 0x1f84099c8c517d1 0x20ec45c8156826b 0x2fc58f81810a0a) (w 0x137408684771102 0x1ea209bc30b13a2 0x137c1ea813701de 0x25545f6821313a2)) (q (w 0x14163817f150e 0xc2c35a810d124e 0x54e19580051066 0x1e640b0c1df0fc1) (w 0x1ad40808415124e 0x43418582f70426 0xbb448c41018656 0xc2c578893f0362))))))) (q (q (q (q (q (q (w 0x137408086b5021a 0x6c40a2418f8656 0xf5450141a180ce 0x2443d781a98312) (w 0x84c10b81a11232 0x13740c782010c3e 0xcac35a810d0616 0x6a4048418f8202)) (q (w 0x80430f8213042e 0x514578806d00ce 0x404195810d0616 0xd0c1c281528353) (w 0x6a608081a9031a 0x238430f821302c1 0x434493867d0e72 0x19bc23b86b50616))) (q (q (w 0x4020b0c32b0d0a 0x21220d7c15316ce 0x2a1c12381f10056 0x46410983750506) (w 0x136408081530616 0x43435a80610352 0x3743f041538656 0x77c0d7818d027a)) (q (w 0x434185806102a6 0x4cc2d640dd8656 0x37420b85550f0e 0x6240c7830b124e) (w 0x43435a8161095a 0x1f8206ec1010656 0x84c09b80cd018a 0x404169830b123e)))) (q (q (q (w 0x2122062c0dd0656 0x185a06ec83f0096 0x85c48f839b0b2a 0x6a426f80c507aa) (w 0xcac08686b5124e 0x9c441840c58616 0x5ec11c809106d6 0x37442480df027a)) (q (w 0xd0c06284950d42 0x406185893f00c2 0x2408081350b59 0x2fcc42441018616) (w 0x20e209bc0c50267 0x8e40a284e510ca 0x4dc1b6809100ce 0x1a5435780dd1092))) (q (q (w 0x31418589270d56 0xdec11c8104826f 0x33c46781810122 0x201434a86af01ba) (w 0xc2c09b879905a6 0x4ca080c101000a 0x314080836b06ea 0xc6432f831e8203)) (q (w 0x4f403684e8820b 0x1e5c46281338282 0x31424a830b0fc2 0x4de080820f0426) (w 0x2443cc8473021d 0x1f8409a81df01a6 0x83c09b80d38616 0x4ca080c1010426))))) (q (q (q (q (w 0x231418580c5092a 0x84c3f080d30f2e 0xc2c080891d05ee 0x19fc0e686e481a7) (w 0xac42486af1616 0x34c078830b0232 0x31434d883f0962 0x1abc5f388488203)) (q (w 0x2b24359410f907e 0x1a6c24a83d31072 0x194019824a8267 0x250c1eb879903e2) (w 0x4cc03685ef0c26 0x3c406284950616 0x402019c10b020e 0x212408580910b5a))) (q (q (w 0x31425880330056 0x19608c80d3107e 0x3d402f85cd1141 0x125418582ef075a) (w 0x1a6c08581070f36 0x3142588033108a 0x1e0202fc84901a6 0x228441c833f0076)) (q (w 0xc2c07a83d70b96 0x1a6c085879b092a 0xcc0158849108a 0x34c41f80c50962) (w 0x1e6403280890232 0x43c083830b1326 0xee06980c501e2 0xac01d82f100bd)))) (q (q (q (w 0x12c406981190066 0x1882019c0c5107e 0xee35785ad022a 0xbfc12385f71685) (w 0x14dc01d809300ce 0x2ab424e86230a5a 0x1d2c47783cb03f6 0x1254185883901ea)) (q (w 0x34c08580f10f36 0x1a6c2e486d5108a 0x17e2f880c50976 0xfe43cc820f0151) (w 0x19c18584e50eba 0x7ec15b824c80cb 0xf5c032883911de 0x34c08384950616))) (q (q (w 0x19c42280c50066 0x42c24a80f500cb 0x2a602f80c501a6 0x259c24885530075) (w 0x1e6403080df005e 0x84c4c986710d0a 0x2a404885ad0c42 0x125418586af00be)) (q (w 0x34c0858107018a 0x1d2c126402f8066 0x18b2019c2130616 0xf4c41c879910ca) (w 0xc2c019806d00c2 0x20e2019c0c5092a 0xee3d588650be2 0x287c41882cf06d6)))))) (q (q (q (q (q (w 0x42c083830b0066 0x314017884901a6 0xb3c1a1803a8067 0x287c32e88310dc2) (w 0x34c078830b0932 0x212429a84bb0d36 0x18ea017c0c5005e 0x244033802f00ca)) (q (w 0x34c085830b0066 0x3c2438798805f 0xee185874b0067 0x1882019c30b0065) (w 0xc2c16881e5014e 0xbc2f6803a80bf 0xbe06981070216 0x20143cc830700bd))) (q (q (w 0xc2c42486af0b26 0x41c09a862080bf 0x17c107879905a6 0x4d202fc30b1092) (w 0x164c1858307001e 0x1b4273829280cb 0x68c28a8156814f 0x504246808d0356)) (q (w 0x1a3c0678473119e 0x1e6416981fd09c6 0xbc1858307001e 0x3e02f80650b26) (w 0x41c08583070075 0x1472007c593001e 0x3742d286f706ee 0x2bc409e84e30072)))) (q (q (q (w 0xcc01d810b0346 0x164c017830b060e 0x3c0f88061000e 0x84c3a58246801f) (w 0x2b8c0a381b10122 0xce185802f09c6 0xe63ca851f0915 0x50c08380090066)) (q (w 0xce185802f09c6 0x19dc01dcb270681 0x4ec345851f091a 0x6c404880330f32) (w 0x2b8c0a381070356 0x138c002830b0286 0x32c1a04033805e 0x1a2c28f82e30eee))) (q (q (w 0xbc03084e3000a 0x103c4c6405f8066 0xe641e281650196 0x504245810708be) (w 0x138c18581ab0a42 0x29f2032c06100da 0x78412b81cf04e6 0x23c151821305a2)) (q (w 0x2014334899c811b 0x17c046879908e6 0x3c185821300ca 0x184036802f09c6) (w 0x68c0a0405f8066 0x19c02f80910216 0xbc271830b0066 0x82c3a287228067))))) (q (q (q (q (w 0xf8c3138625074a 0x111429d888d0b66 0x15f42e683cb097e 0x188435586a11092) (w 0x1b4033812d1072 0xc2c16f8223009a 0x211441a80c5092a 0x1e6416881bb001e)) (q (w 0x17e01980df019e 0x24409d85f90681 0xc2c0d081450346 0x36c01784e3000a) (w 0xcc06f80cf0f32 0xa040e7406180be 0x102c1d0819b048e 0x147c10784e30cea))) (q (q (w 0x18408582d10122 0xcc06f80cf0f32 0x3c422805f0616 0x244002803b005e) (w 0x184085813b01b6 0xcc06f80cf0f32 0x1102002c05f0616 0x15fc2c7812f051e)) (q (w 0x31424a8091000a 0x37c0678799041e 0x16030810b0066 0x116c28f86fd0af1) (w 0xcc030812b000a 0x1bda002c02f09c6 0x140158849005e 0x1a8a019c00f0232)))) (q (q (q (w 0x19fc37586ed0a96 0x1abc01786210b5a 0x464002802b1092 0x15e201dc033001e) (w 0x2c40a3848502c6 0x201202fc1b100ce 0x23bc493879903f6 0x31418581310062)) (q (w 0xc44eb813c8063 0x20e425983cb00be 0x1a940588035067e 0x3d43a5845b07ae) (w 0x118442284950616 0x212435780c5107e 0x3c08c80050056 0x6c403380870066))) (q (q (w 0x3fa019c02f0076 0x6c4083879900ea 0xc2c043813b0546 0xc4058403580ce) (w 0xd409e80f508b6 0x125418584e71072 0x212435780c5108a 0x3c08c80050056)) (q (w 0xa8c01781b100ce 0x1601d80870066 0xcc00280350341 0x16185802f0076) (w 0x3e0438177131d 0x87405f818105ed 0xbe008808f0cee 0xbec1a1832d008d))))))))) (q (q (q (q (q (q (q (q (w 0x50403884e5005e 0x1c066800f027a 0x21a40858087058e 0x384196400f860a) (w 0x205c1a18338805f 0x2212018c30510d2 0xbec334857f043e 0x23c163803105ee)) (q (w 0xc618288690216 0xbdc17d821f0afd 0xac0f487908067 0x50403184e50096) (w 0x46416e802d027a 0x3c0858305058e 0xc4017817b0062 0x1a4c348802a801f))) (q (q (w 0xcc01782dc805b 0x464018802d001e 0x42c0478305058e 0xc1416380a4801f) (w 0xbe0ba8384805b 0x2afa018c2390371 0xf241eb89ef0afe 0x138c17180388067)) (q (w 0xfd42ee8018806b 0x7ec0838227044a 0xd0c38d82f905f6 0x6640c8887f0f0a) (w 0xd43c787e50716 0xcf435781190652 0x1a4c07082dd03a2 0x6614c82c7060a)))) (q (q (q (w 0x154401ac3d30a99 0x8ea01cc35f0a22 0x1abc14c80191322 0xc1434980e105ba) (w 0x15d200cca3f058e 0x4a01dc5450a2e 0x148a023c61d0c22 0x71c00983b709d2)) (q (w 0x13a202fc047126a 0x170c37b8013076e 0x11cc23c804700be 0xb43ec88b70702) (w 0x10c408384eb05f6 0x7bc3ef81e90832 0xb1c18282dd05be 0x1b0c357868d0676))) (q (q (w 0x11e39e87e4805b 0x17e2c7858d07c9 0x15d2030c5f1014d 0x2ec24640638a8e) (w 0x135447d406596b2 0x1d628f894680e3 0x251a046c51912ed 0x29628c86c708e2)) (q (w 0x1fba053c3a11249 0x28fc40c40a98d12 0x2ee37b88428163 0x82a05fc58b114d) (w 0x32e2d985b704fa 0x15d2066c4d51561 0x34e37d8369034a 0x23d2054c0170151))))) (q (q (q (q (w 0x8a206dc69d0ba6 0x1c200ec01d004a 0x19c454c40258d5a 0x162c16a868680e3) (w 0x3fe001802a81eb 0x120c01380b5018d 0x1cc439a84650902 0xc04f81690ce6)) (q (w 0xc34028409f898e 0xc84375405181c2 0x4a205ac62f0c0a 0x861d880270042) (w 0x1002013c5fd0bf5 0x135424641018dee 0x288c184410b88de 0xaf41ab86bd063a))) (q (q (w 0x45619b8660821f 0x4b641780011081 0x8642bf85df0069 0x2ea421f40358b1e) (w 0x4c60cf8878825f 0x16543de87690c91 0x4ce2f185a10a22 0x144432482ab0e31)) (q (w 0x214209ac5e30b42 0x1d4a09bc6af0d5a 0x18ac0ed877d0a66 0x22342d9827d104a) (w 0x1fa209dc57d0086 0xe2a09ec835067a 0x16642ce814184ce 0x9ea0a1c57d0bae)))) (q (q (q (w 0x39c057414584fe 0x39e3e987c70f82 0x1c840a2c1450705 0x6640c886990086) (w 0x39e06280e6828f 0x1f0c3ee8bb3101d 0xcf442041539022 0x11a045c08b1766)) (q (w 0x22c3f087e30652 0x11e0a980e706ba 0x277a045c50b0901 0x11ac04580470796) (w 0x65c0a387530e0e 0x1824305813d0286 0x7640ee81d504ce 0x10c2ce859903a2))) (q (q (w 0x15f42eb8699099a 0xe1c58e881e8117 0x1dcc209862b0a26 0x1d4c38787230efa) (w 0xe2c0cc871c81cf 0x2dc24d413d9192 0x4f40208469004e 0x17fc4b8826d03aa)) (q (w 0xe4402180e70c12 0x22c1d583a5074e 0xf2c2d9827d13be 0x175c26688ef0afa) (w 0x5cc385413d8d32 0x11a404281438936 0x10c06580410e86 0x1a641e585b304fa)))))) (q (q (q (q (q (w 0x2a0c23480268083 0x23241a687210e0e 0x9f44ef80430082 0x1a6426683cb0b66) (w 0x1dcc2098096810b 0x182438787231582 0xa7404281bd12e2 0xe9c1c88043027a)) (q (w 0x277c04583ab074a 0x15f41e585b304fa 0x1a642eb84cd11de 0x144c1a38b18810b) (w 0x1df43b984130c56 0x25e3a9870f0e46 0x10c04b8a730109 0x22c1d283a70722))) (q (q (w 0xf2c2d9827d13be 0x175c26688ef0afa 0xafc3b140858d32 0x1dcc14e862b0a26) (w 0x1d4c38780e70efa 0xf6c0178560812f 0x13340c88a910196 0x26405040e78d32)) (q (w 0x25414e81990896 0x1dd407385410e42 0x1a6426680430e7e 0x220c05c8026812b) (w 0xdfc1ed80cb1506 0x1d042a0855f0aba 0x189438a86730ef6 0x2c7402183910e0e)))) (q (q (q (w 0x644017855e804f 0x144c58e8023004e 0x75404a871f0e5e 0x189404283ab12e2) (w 0xe9c1d280970bfe 0x15f4021808b0722 0x182426686990bae 0xe9c2be8043012e)) (q (w 0x13340458391074a 0x1c82011c6990bae 0x32a013c1910332 0x5d41a7856107b6) (w 0x2562798560805f 0x18aa04bcb1d0896 0x223204cc77f0eca 0x13d41ed86670382))) (q (q (w 0xbc2af856109ee 0x175c266857d0a66 0x704065402f8d32 0x13d41ed8667111a) (w 0x1b641a8855f0ac2 0x1d0401781db0db6 0x101c2be80430132 0x133434c85d7012e)) (q (w 0x832017c08b070a 0x6fc333888d09ea 0x15f412a82690386 0x25c0e88046812f) (w 0x1aec370837f0696 0x76c38e87470a62 0x6440cc8197004e 0x10c0118407005e))))) (q (q (q (q (w 0x2141d583a70afa 0x175c266808b074a 0x290c12a40238d32 0x9c0ed871d0e8e) (w 0xf7c09d85610322 0x176c2d881ff00aa 0x7645398299044e 0x1a6426680430046)) (q (w 0xe941c8857d0bae 0x1572011c08b0756 0x82a017c4fb09ee 0x157202ac1c11506) (w 0x1eea04bc4f909ea 0x158c2ae81910826 0xbc3a986b90a26 0x2934023402f8e5e))) (q (q (w 0x18044b8826503a2 0x199c04b87530c12 0x19942da83ab00aa 0x16cc1ed802f07ba) (w 0xe9c1d280850046 0x15f4021808b0722 0x15626686990bae 0x9940e88b5d008d)) (q (w 0x11e304860112e2 0x25c23687530172 0x15f402340978afa 0x25604a8562808f) (w 0x2540c881990ce5 0x1c1c05b80470e46 0x1d1404b86670382 0xbc02a87430e82)))) (q (q (q (w 0xe941d383910086 0xf6c2da80850756 0x8c2d983dd0cca 0x175c266808b0afa) (w 0xa74390402f8d32 0x82c013838b1522 0x1c3c304897103aa 0x158c04a85130ee6)) (q (w 0x1994017873f004e 0x16cc2da83db07ba 0x1a6426680430046 0xe9c1c8857d0bae) (w 0x512011c08b074a 0x175c01182950afa 0x18942a040238d32 0x75410588ef0b6a))) (q (q (w 0x1dec3b1860912e2 0x10c33987410e2a 0xbe2be85d70d32 0x1d4a023c5d710c1) (w 0x1f5202ac6090c16 0x203a042c7d309aa 0x22e40887c315ce 0xb1c4c989410211)) (q (w 0x1ad423787c70606 0x63c3e987d5010a 0x196a045c3430116 0x1f6c35685490dee) (w 0x1f54042835108de 0x2161a187c90fa6 0x215204ac3511379 0x2ea04bc0950206))))))) (q (q (q (q (q (q (w 0x1ab42a484a30cfa 0x11442f409989ba 0x214427183451082 0xd0c04b8099114a) (w 0x1161ea808b010a 0x200c04c8351102d 0x22c04280451022 0x1d2022c34307aa)) (q (w 0x1bf423784d50b26 0x7ac08540758d92 0x1ad428f868b11f6 0xf5426a80751096) (w 0x8c1ec834b1136 0x1d604a89bd09a6 0x1d437b86c31085 0x1ac203ac3430046))) (q (q (w 0x15143178b890c32 0x21637b86ed0dd6 0x22e420896d10bd 0x1b0c0428137068a) (w 0x22a042c3430046 0x229404288b50696 0x60c1c2804500ea 0xe2a022c02307b2)) (q (w 0x2282022c0450e76 0x15f4021847d0096 0xc0404985ac80eb 0x7ec25f882f0082) (w 0xf2c34c85b30c46 0x138c20586ea810b 0x30c1c287c70686 0xe5c0ea83a1010a)))) (q (q (q (w 0x24d430389710b32 0x8c28f868b0d86 0x16cc311804711de 0x1d444d83cb0afa) (w 0x1a640c185d7097e 0xe1404a86f7008a 0x114c52a40858046 0x1a2c37e86d30c9a)) (q (w 0x7544b886070a3e 0xe2c148829d0082 0x23bc0118835010a 0x15f42d98623008e) (w 0x12fc03a889b0796 0x11434c81830bae 0x1b1c3ce899a810b 0x114c045c6b10d8a))) (q (q (w 0x181c37e86230c9a 0x16cc011837d12e2 0x1d444d857d0796 0xe2c1488045097e) (w 0x10204ac6990bae 0x2540ea8267072e 0x12fc2eb838b053a 0x114023818311de)) (q (w 0x50c22740418afa 0xf84055860b08ce 0x175c02185b30b32 0xf2c25f857d0d32) (w 0x16cc13e81d50046 0xf2c2eb86990afa 0x12fc2eb86e311de 0x10e1ad89250796))))) (q (q (q (q (w 0x1baa022c65710ed 0x183c5db40478506 0x25e2d686ec812b 0x1a941e58a790f3d) (w 0x28600b842c8133 0x1bdc47983e90ae1 0x147c55886ad0a92 0x150c1fe40ab8d16)) (q (w 0x1a2c23784550ae2 0x134c41c80b78a3e 0x130c42084cb107e 0x134437e84af09a2) (w 0x2ee0ec89248173 0x39e42285d71071 0x40e22a86f70ae1 0x42629185250249))) (q (q (w 0x4de3ea80031149 0x9ac00d842900b5 0x144429f401b84d2 0x2c009839a80b7) (w 0x10cc3c9413b802a 0x2d5c342847308e2 0x79c058413d90f6 0x20dc43680a08287)) (q (w 0x1132050c5e50d12 0x20ba0a2c68b0a4e 0xa5c0584147800a 0x116c32681b50522) (w 0xe40fd828d0122 0x120428486d30cda 0x118425a8839074e 0x1edc41f88010aa2)))) (q (q (q (w 0x21143588133026a 0x15144208633012a 0x1ca42f185110a92 0x1b0c37e837d0b42) (w 0x1ae2a4806a82a7 0x2a5c28d82a11111 0x1bd436a8845126e 0x138428f8b2082af)) (q (w 0x1b4425241618d16 0x180c05f41638a12 0x11bc23984bd07a6 0x183c30c879c817f) (w 0x27e04f82e682d3 0x5ce37b85490e51 0x58e1c5829102c5 0x16ba0bac68b0119))) (q (q (w 0x46c00e82e104ee 0x7c143411b823a 0x15245a3401f8456 0xf2445888430d5a) (w 0x16e41a180f101f6 0x15f445f865505d2 0x8142e9869d0cc6 0x46c2678044823b)) (q (w 0x81447585cf1196 0xa7c19a8876808b 0x23ac02b80b1008a 0x652022c5cf040a) (w 0x1d6c3838715003a 0x1141e6401d8eae 0x161400f8277003a 0x16e401f80fb01ee)))))) (q (q (q (q (q (w 0x232c475839301b6 0x8142e9869d01e6 0xc94431401d89a2 0x36c43b811d1042) (w 0x742e786fd040a 0x94454401f86ba 0x22c400f8003167a 0x16e407880fb0792)) (q (w 0xb7c46588eb0b9e 0x7410285d30d3a 0x156441b401d86ba 0x159c306401f8dfa) (w 0x9741c082810dde 0x1a24194833b083a 0x1bf44cd862f0c0a 0x151408140258b12))) (q (q (w 0x240c156403f8a2e 0x255a022c68f0d02 0x3ec3fa4057868a 0x228c35840db8f82) (w 0x2e43e340f38d86 0x3de1cc848e8173 0x96207dc2c71615 0x15f443e411b8b22)) (q (w 0x14e02988dc823b 0x2c20bbc6ad0ba9 0x186c0584189855e 0x646131825e831f) (w 0x7da0cac2630575 0x98c4dd419b84c6 0x6861318826833f 0xb0a0d1c54f0161)))) (q (q (q (w 0x46c05841a584c6 0x6a613183808237 0x190209cc2630271 0x7cc05841af84c6) (w 0x2c60da80b08367 0x1e3202fc26300bd 0x6d6009800b01a2 0x2bc16386af0ed5)) (q (w 0x6d600a81b48377 0x6f6361818f0d61 0x1b5459d81450369 0x12dc5508578828b) (w 0x2d641e2840f08a6 0x53c0c541bf8912 0x15e41d08bb4829f 0x40a0c5c4d5019a))) (q (q (w 0x1abc27f41c189ce 0x13b41ba8afc8387 0x11442bc41c58d5e 0x1bb42a28109024a) (w 0x1bdc3578375080a 0xfcc4ec8578838f 0x71c0488b9d08ae 0xf5c25a8461038a)) (q (w 0x1f0427384090fea 0x1ff437b81c30006 0x1f9c24b847d0096 0x5ac39041c3854e) (w 0xb1c51f86210126 0x2b0c51987208127 0x1a43c780930fba 0x30445e83b28127))))) (q (q (q (q (w 0x267c3fa80f103f6 0x74c20a82fb05f2 0xd0c0e881d903ae 0x1a343c7887f0e66) (w 0xc3e08305058e 0x174c15387e7098e 0x1f745618a33147e 0xca43f280690d5e)) (q (w 0x11f402587fd0fc2 0x5ae15387e70fc6 0x1541d780c70bc1 0x1db44b889250166) (w 0x7440f781e30ff2 0x131c3f080030fd2 0x88c39282a70fce 0xe2403b841880ab))) (q (q (w 0x5ac0778a3f00aa 0xb1c34684970126 0x1f0418283290fca 0x12c3fe87e10006) (w 0x1f8c15387e708fa 0x31e182843a8127 0x31c20c81e300ed 0x3ec31084ed00ce)) (q (w 0xb1c346849701de 0x1f9c00187c1060a 0xb2033c7e3054e 0x2643fc85830e4e) (w 0x1fd423084c51142 0x1fb41ea84c90102 0x19c3ee85d30386 0x1abc3f080930dee)))) (q (q (q (w 0x1f0434c878f0fc6 0x12c3fe84970006 0x19e15387e708fa 0x59a03bc3290fc1) (w 0x19c040c7dd11d2 0x1fb2049c2a70fce 0x1edc25a807500c2 0x18bc3fc87f507ae)) (q (w 0x148c09280250202 0x1f0434c86d30a2e 0x1ff437b84970006 0xa9c3f3847d0096) (w 0x963f0868d0126 0x145c2a281c10fd9 0x186449981251352 0x1ff400187c10c1e))) (q (q (w 0xa9c3f3847d0096 0x1fe2012c0250c0e 0x20342f687ed0e76 0x9c3a480550492) (w 0x2a443c781fb0412 0x940cc822300ce 0x1f043f0830d0522 0x9615387e70006)) (q (w 0x1f84012835305c9 0x19c34c83850706 0x59a012c2a70fce 0xa9c3f38067068a) (w 0x1f9c0338081004a 0x1afc3d94025854e 0x7643f587f8804f 0x15651f868d03a2)))))))) (q (q (q (q (q (q (w 0x1a3401682db0fd5 0x7ec5fc82f8805b 0xb43fc85d9044e 0x168451f829900aa) (w 0x9423e804b0ffa 0xc3e08305058e 0x17a016c7e1148a 0x1a6c3c3803303c6)) (q (w 0x23840868107096a 0x1f740bf8217018a 0xc143538089005a 0x28fc3468025058e) (w 0x12c3fe80030f82 0xb623e87e1148a 0x1b40e8892b0fd9 0x4cc10a82490c0e))) (q (q (w 0x1fdc3fc830d0b2a 0xce01287f10506 0xde40198a410fb9 0x7ec37a87f10bc6) (w 0x1a741a282bd05ca 0x1f94012802d0fc6 0xc3e084970666 0x1f84522804b0ffa)) (q (w 0x1fd2012c07708fa 0x16842cf87fd01c6 0x65c37e818a805b 0x134c1c2818d023e) (w 0x36c23785bd0fda 0x943f986930f82 0xd1415e82e701e2 0x16c3fe40338d3a)))) (q (q (q (w 0x1fd4272827107a6 0x38403d847b091a 0x17cc5aa86930066 0xaf434e82e503f6) (w 0x1fcc2ca802d068a 0x11bc2de4033804a 0x1fb402c80db0097 0xb9c07880330bae)) (q (w 0x1fcc34e8345057a 0xce03f87f9004a 0x14fc37c84a107d9 0x61442d8b550a7a) (w 0x85c0bf8897113a 0x1f8c2bf82c707f6 0x1a4c2ca87e50066 0xca43f380250fe6))) (q (q (w 0x3a406889408067 0x1fb202ac0e101aa 0x17743fc8933078e 0xb740e882270bb2) (w 0x1a4c0fd821900aa 0x1f7414c80250fe6 0xbe416387e70066 0x1ff43f185a1058e)) (q (w 0x21fc1a1834b068a 0x1f743f383290fca 0x42a019ca3f0066 0x69c3fa88e70ab2) (w 0x1a4c19487e5068a 0x1f8c02cc0250fe6 0x15418683030f82 0x1ff202dc0250fe6))))) (q (q (q (q (w 0xca415c87e50696 0x17e3f3887f0686 0x1f9c019805b0fba 0x17c51f405b947e) (w 0x188c1f5849e80bf 0xd4407186d70fea 0x1f8c4d587fd005a 0x1f7418185950422)) (q (w 0x16c2c782cb00be 0x943f986930066 0x7a016c7e10fce 0x3c018401f804a) (w 0x5b2007c431018e 0x1c0c339872d0192 0x14c551804f0e12 0x2cc00787c109a2))) (q (q (w 0x1e1c10181ff009a 0x7a40fa8227045a 0x943f4878f03a2 0x174c3f0801f0d32) (w 0x1f9c3ee8299005a 0x267c53487c0801f 0x1a3c1de87dd001e 0x1f9c00f80250fe6)) (q (w 0xdbc3f6400f8fc2 0x7a42c580c1099e 0x3843e087e700aa 0x7c3f080250fe6) (w 0xc0c2f680788067 0x4a402680330fba 0x1543e0819709a2 0x1fcc00780c101c2)))) (q (q (q (w 0x1f9c3f0801f004a 0xcc3eb87dc801f 0x1f8401287f300aa 0x1643f0401f8fce) (w 0x7c00787e30fce 0xb447482f48067 0x3c3f187e70fc2 0xc341e182dc801f)) (q (w 0x1f0400787dd03de 0x1a3c3f0801f0066 0x1f82007c0250fe6 0x3e007801f947e) (w 0x1a2c49a860f0221 0x1132019c0250fe6 0x943f986070d16 0xce37a8032809b))) (q (q (w 0xf52027c4f10a12 0x16631484d50156 0x267c24581d1014d 0x15202dc69301c2) (w 0x16c18182dd153e 0x15634982c70d5e 0xec43aa87710a25 0x16640ee805b884a)) (q (w 0x1f9c01280230b36 0x1fe4016857d0b96 0x29c202fc01f001e 0x1c2406585fd08d2) (w 0x1dc45e5887d0e82 0x1d8428783d90fea 0xe84212805b019a 0x166c2cc802903aa)))))) (q (q (q (q (q (w 0x1e3c3f086931396 0x1a6401287f30fd2 0x1fe4016857d0b96 0x17c284801f001e) (w 0x13e284804f009a 0xc0c05784e31439 0x16e3578055058e 0x138c02fc30d0925)) (q (w 0x1f8c37b80c30f82 0x1f843ee81d100b6 0x172c02689cb0b36 0x1f9c02183a10afa) (w 0x1fd447781fb003e 0x1fcc1ec83d50c52 0x3c3fc802d004a 0x1f8c0d387c080b7))) (q (q (w 0x122c02a87e501c2 0x7441d084e10652 0x16643f687e10fba 0x16c3fa89cb0b36) (w 0x1fcc2ac8059009a 0x15f42e587e7004a 0x7c00787f9005a 0x1fcc0ba803280b3)) (q (w 0x172c2cc83a1004a 0x3c3fc802d0afa 0x108404d805c8067 0x36c0cb81270ac6) (w 0x1fcc01984e50f82 0x16644e5804f004a 0x15f42e5859b03ba 0x1fe401680230fda)))) (q (q (q (w 0x12ec3f3801f001e 0x23f2019c0590fea 0x15418181bb09ca 0x1fcc01987e30d5e) (w 0x272c3ee86c3004a 0x15f42e5859b03a2 0x16401187ed0fc2 0x7c00787f9005a)) (q (w 0x8c3f687d10fce 0x943f9801f0d16 0x1f9c02c85990742 0x1fe4016857d0b96) (w 0x65c4f34033801e 0x30407087c109a2 0x1fcc23786ad091e 0x14bc3544055804a))) (q (q (w 0x16e2b1855f0842 0x6340cb80510f81 0x17a02ec0250fe6 0x135c02a405f89ca) (w 0x1f04268805b0fea 0x2d542fa805d00be 0x7440ee83a10066 0x166c2cc87e10fba)) (q (w 0x15f42e587e91396 0x1a2c01680230fda 0x1fe400f804f00b2 0x943f987e7001e) (w 0x13440cb81628067 0x23a400c87e2809f 0x18bc02787c10fba 0xca43f2804d16aa))))) (q (q (q (q (w 0xcc303802d0fc2 0x1f9c02c80250fe6 0x2eac57181b88033 0x17c4186805100da) (w 0x13943f080e10032 0x1bd4317804f0f82 0xcc303804d16aa 0x1fcc02c80230fda)) (q (w 0x1fe401687e7004a 0xc200cc01f001e 0xc34028806d15c6 0x1f72018c0e109ca) (w 0x1ff434c80310f96 0x1fb43f087f30032 0x1f9c00f80250046 0xc600787f9005a))) (q (q (w 0x182c01087550ec9 0xa6405d8aa300a6 0x15f42e581d911b6 0xce0cb84d10046) (w 0x1aec2988a2505e9 0x1a643f487510e0a 0xb400c87fd0fc2 0x7c304860b0fce)) (q (w 0x2492026c00f0ff2 0x182c02680210282 0x1fe40168023004a 0x65c268801f001e) (w 0x1363f380310f82 0x1f9c0188a4d0f81 0x1462cb8128809f 0xd5439085a90e0e)))) (q (q (w 0x7540278295053a 0xcc026859b0052 0xc43e084d1032e 0x943f4878f0046) (w 0x1fe4016857d0b96 0x643fe801f001e 0xd2c0b340238fce 0x1f9c00c87fd070a)) (w 0x1ff41a582f48063 0xce3f087e70032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(1,5704785945),(2,824257699197952065),(5,128657491853445),(6,15638241382),(7,15369502876),(9,128657491853459),(10,128657491853475),(11,2056421),(12,17114333340),(13,178277874427326272746599612425),(14,8412399905234968043561),(15,1277996),(16,802211744924353257518410235929),(17,12886179937),(18,1278037),(19,4353913542086423437362),(20,3984965150914137309189),(21,1026937271796375576),(22,12886179942),(23,9409543107272468118957954156567456266584131354640),(24,12886179872),(25,12886179903),(26,1071974371340607590),(28,9408947487359381061734),(29,9445881504054753099872),(30,1144036915261628577),(31,1148538315999879264),(32,31133566426178101128306720),(33,31133566489232894897692717),(34,1031449123533430937),(35,77380661420849021798719663),(36,125357748199527),(37,968391031363125350),(40,396334361072525320),(43,1144019862696714295),(48,905332388095271008),(49,77379370009131377726054496),(50,4949452702198146668784348896100503),(52,53330676506655),(53,633902378359478080341422579808),(55,837768495260770367),(56,990910679572963476),(57,1148555359772385376),(62,21103888029793991583204930840321720326),(65,633902378359554645384989679712),(66,54405462366841195930689568),(69,9445795932363030003808),(70,1098998720098902212),(72,11678236816),(74,15906586804),(75,77380661420849020725026960),(78,17114636508),(79,19608080559365722637895041472975454214),(80,1153050162836865126),(82,9445759906865351401672),(84,1108011416508842086),(86,9445732885817342435424),(88,9445804952206936621100),(90,633902378359595185479492583611),(91,9445705861470598275168),(92,12080840793),(94,117658147291287),(95,4990039803419388945244282319568998),(98,100616656592982),(105,9408839397669386854496),(107,4989948188904125261088249311592598),(108,604186074354943536047022768328),(110,139652205281345),(113,85770430505015),(115,125357748813929),(117,810737553594581141),(121,77380661276715688693334080),(122,75566940623002805772705955),(123,604180029024783584518598705284),(124,73753109117679898526916813),(127,1026937271796539457),(128,140203504885856),(129,9408839397669923790944),(130,34088820228122),(132,128657693294688),(133,9003002018100078084192),(135,75565981279710531260211255),(137,631424986016823653483358371992),(138,1286208),(139,963857191877664914),(141,8670771446647633502252),(142,4353927053986092474441),(144,130307833151588),(145,75566866790984467414089906),(150,963870387896049761),(151,633897239908289924001361887329),(152,95668317429856),(154,9445881521099062968422),(155,963886878691082305),(156,810740302977589293),(157,128657491853511),(158,41543364945227495999353672159240724628),(159,837769594772398143),(161,125905155678252),(162,77380661357792028267839553),(163,810740851927425078),(165,16443424854),(166,14295441557),(167,67103463518288104782012566),(168,1098998720098902164),(169,1148516867871866945),(171,1148546559920808036),(172,122608030015634),(176,564566249999106342468864475232),(179,1278010),(180,130306759196799),(184,77380476926378989753835622),(185,1148555358362189920),(186,120411020501188),(187,9445881521099197046880),(188,963858841145106578),(193,35737148137504),(196,11879653420),(199,1941548),(200,1053937981793255469),(202,7084346957107299483693),(205,6641584561993418833965),(206,633902378359559156682473218223),(207,1053944579265749037),(208,8412679115213833052197),(209,1031441426414854188),(210,8412580081103282741285),(212,105014837395501),(213,88521223381088),(214,88521223315552),(215,70730204146705235390537773),(216,88520954880096),(217,8707894651364685422636),(218,1053962173263577153),(222,1153061706634362924),(223,348491351665379668113272046864657339187296),(256,7969961814379738636420),(267,100616656707686),(268,100616522457190),(269,100617059360870),(286,9408839397670125191322),(296,69218862391245859177250918),(311,3837377673228370419748),(316,1031440325292630162),(322,77380624464303882124263527),(324,5192928283521803768455752859795631),(333,130306759360596),(338,8154447287659701805158),(339,1581212),(341,12953460894),(344,544758300720581955918033485964),(348,17114316902),(352,633902075021191505166166392928),(354,1148542163082354790),(363,609134811496474162534714212454),(373,125356406538345),(379,855785096552431766),(382,9445723874768790487136),(394,7379508334047905112149),(397,71637267491291341035053129),(403,4501537035372787810354),(420,5192925798573748424815567262957664),(422,2150175605558333572413412574863366),(426,69825498456095),(428,9445723876418326364256),(430,1245208),(440,140200551866512),(458,633892403614634591978979000416),(461,109412279795844),(462,116009349562500),(463,124805442584708),(474,1053962173867958469),(475,125907840344166),(479,193),(480,8449581680390569140357),(482,1026932878649892996),(483,1062975420436652134),(487,14610114067294798987270),(488,77078097771412606093410400),(489,14362935495),(490,13423403111),(491,14362927207),(499,633900866980842623268928921636),(504,122610110759111),(510,633899052706660487391061024864),(511,69219342060636069860417682),(513,999917329072070758),(518,959379432719794325),(523,120407396073604),(529,436900846807654432),(533,8560320691627378376857),(539,633902378359595177780024975504),(540,633902378359590674180397605008),(545,122607426191521),(548,864793395117391917),(550,140204109037788),(553,14027432032),(554,14027399264),(556,959355790870741057),(557,14026940512),(558,120410819035284),(559,125357748953229),(562,10256772556582583205911),(573,9003002018100078125204),(575,31435797989182994966454308),(587,16845021249),(591,75566866754954021261688934),(597,1017922379719188582),(606,117112149655684),(608,534855084482621865781197496375),(618,119311441764448),(621,1144045712696524903),(622,119311441272928),(624,119311307448416),(625,119311307055200),(627,119310501748832),(629,15369789542),(630,95668317397088),(631,977398780306587745),(641,9076897086833958805682),(648,17114718310),(651,14832853088),(655,14832803936),(657,14832738400),(658,14832345184),(661,9076870068534930620518),(668,9076843043636752203878),(670,9076870068534930358374),(671,1071984267951915110),(673,122610245099616),(674,140202699612256),(675,122610244640864),(676,140202699579488),(677,140202699120736),(678,9076870065234516426854),(680,15638012006),(682,1144036915529629793),(683,1144036915530088606),(684,14831845460),(685,1474618),(690,122610379333728),(691,122610379268192),(692,122610110832736),(693,121510599204960),(695,119311038685280),(696,9445732885817342951520),(697,9445732885817342558304),(698,9445732885816805687392),(699,9445732883617782431840),(700,9445723876418527690848),(703,16577388646),(704,1049464070926041191),(707,128108473950310),(714,15637749862),(719,16577650790),(720,17114783846),(721,16040943718),(723,1532084),(724,21762362033678585266511876),(725,810731504334020673),(733,16040452198),(735,1031441426146426982),(736,1148545463496523878),(738,990909029164671124),(739,1071984266945257574),(754,15369535590),(755,1099008066819752038),(756,122060489269402),(792,864791192000061504),(795,75566313294082264026914918),(796,9445881513400602271846),(805,1071982619355644073),(807,125908377215078),(808,14362271847),(809,69826371108926),(812,1031445275377049801),(856,1153058959399755872),(857,1031433178601300070),(878,73753182891128349166551142),(887,1153061708313116862),(889,7010587004609315913830),(894,2105440),(900,14647012050793696116740),(902,12819243169),(907,108314177724565),(916,1153061709118423142),(922,3252503),(926,35738087776304),(933,11879653534),(938,3252549),(943,108314177724548),(945,262470491963644309505084358662),(947,66498890031626628634001540),(951,1053962173263708200),(961,564567156693471053442960220256),(964,8634058128326919790688),(965,963859390498111574),(968,954852191243370580),(970,108312969625746),(972,98966919331972),(974,1053962173263904895),(976,9003002018100078354585),(978,105007722897449),(982,1053962173800874068),(986,1572928),(991,1148547660237840486),(994,9224471030624857383014),(998,12215287927),(1004,75566866754951270469378150),(1013,134155787862118),(1029,1286188),(1033,360328107062009881),(1034,138003005120608),(1037,8671014675666288943305),(1038,1153050712794071142),(1041,1053962173263970376),(1044,262470491963644302907209203716),(1045,633902075611577389165680140391),(1046,8560320698775345209508),(1051,17181745372),(1054,1053963821725507680),(1063,75566940623001157109244051),(1069,8818408463377464803430),(1070,972894631594533017),(1075,35893375125102029574022451082675167268),(1079,1053962173263904832),(1082,1053963823067430996),(1085,8449581680390569533588),(1086,4353927053985891147849),(1087,35738289020969),(1092,128657491853492),(1093,14228562004),(1101,1736788),(1103,35738087776288),(1105,130306759196736),(1109,9445723868168767873120),(1111,6161680950509936418857),(1113,8449577176790941769861),(1115,75566940623001156840759443),(1137,1638472),(1147,1004372544080232558),(1149,9076770979996407218326),(1160,9003002020299303198868),(1170,56631627382820),(1178,1153061708715884764),(1208,59380540940324),(1209,1099007517265797316),(1213,140203505025232),(1214,140754267447516),(1215,8560320698775009304709),(1219,3800484178484351311913),(1229,2056318),(1236,486445391383535689),(1246,2080894),(1252,572022030170857531),(1253,486445391383207977),(1257,140754066047181),(1284,486445941139071012),(1293,963857191877664917),(1295,572010484829003835),(1305,35738087710761),(1307,35738087579673),(1311,1482796),(1314,1482816),(1315,1376296),(1320,1474624),(1323,187),(1330,116561655046169),(1332,436884901003075609),(1337,481942341511651369),(1338,1076430138118160478),(1341,572024229194113079),(1344,391847256132993049),(1353,73752334255334215747051668),(1368,9003002018649968648388),(1382,3800421132487614603289),(1395,968391031162069145),(1412,8560118009301034123397),(1439,8449599694786998206597),(1452,9003002018649834406021),(1476,1053962173935091798),(1495,1053967671761666148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481200 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14b43fa84d50ae5 0x15f434c865310fa 0x1fcc17e87ed0066 0xb437e80250ab2) (w 0x3c3fc80190ffa 0x1360118031031a 0x64c1d28813005d 0x38c02183cb0a76)) (q (w 0x138c22387f50f82 0x5bc2b9857509aa 0xbf43f687e90a5a 0x1bf401285590fe6) (w 0x1f9c00787f9003e 0x189c0118031031a 0xb400c87fd009a 0x1b8435e8166801f))) (q (q (w 0xb40198699001e 0x9e2007c0190ffa 0xa9c007401988e6 0x3a00fc331001f) (w 0x202c0074023867a 0xb60d5800e804b 0x15fc31b897f017d 0x1acc2c3821709d6)) (q (w 0x33c2398a92805f 0xc634783b907fe 0x38443d80190855 0x12d41e8878a8033) (w 0xce1ce839b095e 0xd644e980470885 0x1bf430c85230c9a 0x145c2918b88809b)))) (q (q (q (w 0x25f418d844c809f 0x149400740538d86 0x1ba4334805300ab 0x1bf436181770e52) (w 0x1660a5844c80a7 0x1b0c0bb860f00aa 0x186402c405b8dfa 0x5dc02d804f1712)) (q (w 0x1662a286fd0d86 0x139c155813710e5 0x2e2430c804d0c9a 0x1b0c0bb854b0a8a) (w 0x4da026c4550dfa 0x40c02dc87309ce 0x5dc027804d01a6 0x13622a86fd0d86))) (q (q (w 0x1c341c6805b0aed 0x13e36181770dde 0x21cc09b84e710cd 0x152c05882ab0342) (w 0x22c4408857d009e 0x17ac2f883d70522 0x25ec31c864d0b92 0x11f422a804d0c1e)) (q (w 0x13637e86c302ee 0x134448805900a5 0x13637e86c302ee 0x1ba433480551269) (w 0x19b43348288809f 0x159c22d844d0122 0x152c30786c30dfa 0x59445580ec80a7))))) (q (q (q (q (w 0x2401a81590b02 0x6a41bc84490022 0x1a3430286eb016a 0x25f4226866d0cd2) (w 0x2c44bd80730202 0x28c221874b0556 0x152c361819d0122 0x18bc30780530c9a)) (q (w 0x10a008c0550dfa 0x440274035874e 0x1bf4307862f0d86 0x145c291886e8023) (w 0x8f40ad800e8087 0x10dc33b89d310de 0x1bf400880430aea 0xb42ba404f8d86))) (q (q (w 0x1bf4027800306ba 0x13c28b8108809f 0x17a40da404f8022 0x5ec0db815b022a) (w 0x1cc27185750c32 0x1bf4027889b0a3e 0x3a027c0110d86 0x6d401d80538262)) (q (w 0x22437e80110c32 0x51444d4059809e 0x16600886fd00b2 0x138c0d888750ae9) (w 0x13c00886fd00b2 0x15d401d810880b3 0xc1ae81b10077 0x13c37e801100b2)))) (q (q (q (w 0x10c029857480b3 0x44027808900b2 0x1e0c0aa404f8dfa 0x18d402940598652) (w 0xec02786fd0dde 0x16201dc6fd0022 0x272c429404f867a 0x2c24400801d00b3)) (q (w 0x1124188815d02c2 0x604048828b009e 0x191432186ef06e2 0x17a423886070c7e) (w 0x1ca41ca8073037a 0x15ac4be845b0ade 0x440da86fd0d86 0x6d4089803b08a6))) (q (q (w 0xf542b584530022 0x1bf4394803b08aa 0x44c439401d8d86 0x21ac318857d10fa) (w 0x4400e887710de 0x1ca422a83d508a6 0x1b0c01d856b12fa 0x261c44a401d8dfa)) (q (w 0x21044008059159a 0x57408a81611612 0x13c14584490622 0x3ca027c1810122) (w 0x190c0278507036a 0x1cc0de86070c8a 0x1bbc1ca867706e2 0x7431181770dd2)))))) (q (q (q (q (q (w 0x114c2b787290022 0x15ac4be845508b6 0xd7437e86c30076 0x13e3578096803b) (w 0x1bbc334863f1269 0x2eba02cc6c30dda 0xe8c4144035806a 0x3f410382530752)) (q (w 0xb9c172810507c2 0xd4278823d0292 0x21dc15e85d10796 0x214c3dc888710c6) (w 0x134303818f1352 0x19a433b86e7126a 0x1b0c4be87290022 0x2eba026c3430dfa))) (q (q (w 0x6042838b89023a 0x18d422680910cde 0x13437486230c7e 0x194402c83711136) (w 0x7427184dd11c6 0x11542b5897d009e 0xec223845308b6 0x4436186fd0e52)) (q (w 0x14b418a401d895e 0x139c2b2844d0d1a 0x1b0c039889b003a 0x113434685491082) (w 0x54c01dc01d0aca 0x742b2844d0d1a 0x201c0d2822680b7 0x1934058829100b6)))) (q (q (q (w 0xe428885c903f6 0x152401d87bf026a 0x1b0c4be85690a96 0x1134334866d0dfa) (w 0x226a01dc01d0aca 0x16e1ae88330006 0x1cc226868d0076 0xee361801d0aca)) (q (w 0xe402ec8af0edd 0x175c01a85a1058a 0x139c27188230536 0x2e240da839f0736) (w 0x48400a800b0026 0xec30c818f1146 0x15242a2856512fa 0x4436186fd003a))) (q (q (w 0xb142e4805c803b 0xe7c1cd85c10072 0x48400a800b0026 0x1ca40b985451146) (w 0x4436186fd0b42 0x10da01ac18f0c32 0xe60278371009a 0x1644548895088e)) (q (w 0x40c2b88573015a 0x2ebc2a285170106 0x7400886c30dfa 0x229201dc6190c2a) (w 0x12fc264887500d6 0x20c532835d11c6 0x7400886c30dfa 0x2e2425f8822809b))))) (q (q (q (q (w 0x4402685490a8a 0x1e243d6404d8c32 0x4c5c4839d096a 0x15242a280150016) (w 0xcc356878a809f 0x540058013096a 0x20c081851710ea 0x1b0c37e804d009e)) (q (w 0xce30c801d0022 0x6d43b7839b00c1 0xfc00a800b0026 0x26a4471403f8022) (w 0x13637e80a51136 0x208c22c89a90f21 0x13400a800b0026 0x7400889cb007e))) (q (q (w 0x63c30c86150c0e 0xd434c80330076 0x111c01c80588027 0x15cc056887110d6) (w 0x151404181030ae2 0xcc009804310de 0x1bf430c80350d32 0x4e00e80110d86)) (q (w 0x15cc05684390899 0x1b0c37e85450a2e 0x42400ac013003a 0x11c32640338022) (w 0x1a3444440358c6a 0x4c00a8033089a 0x13b402d40118022 0xd6422680350d1a)))) (q (q (q (w 0x44291845313a6 0x1bf400e801300e6 0x1b4a008c3bf0d86 0x2072009c6710cfe) (w 0x5637e84550aa2 0x226c00ec0ff0f69 0x1bf4208860f0116 0x6da019c011137a)) (q (w 0x15c40be874b1056 0x26f441e86fd06b2 0xd622986190022 0x444de847d0039) (w 0x73c206401d877e 0x90411b819f05ba 0x6dc1a44039848a 0x4437e81bf09c6))) (q (q (w 0xd201dc68b077e 0x23c01d87a109aa 0xe432684db0112 0x20f40098a3f067a) (w 0x1a2c22982850b02 0x1ac4364867d0cf6 0x186437e801d1136 0x444de80330f3a)) (q (w 0x4ac0324035877e 0x42c47d835902be 0x23c01d403989aa 0x62432684db0112) (w 0x114c14285810892 0x19f401a80390d92 0x7444d868b0d62 0x1e7441e89d30c32))))))) (q (q (q (q (q (q (w 0xefc00889bd0066 0x1b7a01dc6fd07aa 0xaa4326862300de 0x1bf430c84530d2e) (w 0x4fa01fc011137a 0x91411b838305f2 0x4c432682c10522 0xec08a803f09b6)) (q (w 0x1adc36480350072 0x226c34586b10cfa 0x4c1428581003a 0x20f430c845313a6) (w 0x1bf41ea80330f3a 0x7600889bd077e 0x20ca019c8150d61 0x26f444d803581fe))) (q (q (w 0xd44de40398022 0x18640198038806b 0x26f41df86fd0f3a 0xe201dc01d0022) (w 0xec208860f0116 0x291201dc3bf0dfa 0x444de888b01fe 0x2dc01e403f8076)) (q (w 0xbf427083fd0ae2 0xec346803f0a3e 0x4437e801d08aa 0x7402a8836803b) (w 0x5406c401d8dfa 0x34291851f107a 0x20dc344861509d6 0xefc00889bd0dfa)))) (q (q (q (w 0x4401a4015803a 0x8c44d83bf002a 0xd62dd8052802b 0x188c01a88f70ae9) (w 0x114c00e86970c9a 0x147c35886b70116 0x26f41df8169002a 0x2a0201ac6fd0022)) (q (w 0x215c439884d00ae 0xf653d882e8077 0xfe4de869714e9 0x65401d8a3f0079) (w 0x191c2a6859503f6 0xc4a01dc9bd007e 0x12ac17d8195147e 0x23c04381870076))) (q (q (w 0xfc42ab835d0582 0x15d427184d50a5a 0x4c019801d0af2 0x147c04589d308a6) (w 0x1ac436486b70cf6 0xefc0b486fd002a 0x4e01a8011137a 0x634007838b0229)) (q (w 0x4e01a82910026 0x226a00ac02b1065 0x374419401d81fe 0x1bf40ad85728057) (w 0x150c36384750a0e 0xaa019c0130a2e 0x44007803309aa 0xb42b9402b8046))))) (q (q (q (q (w 0xd7437e80130a2e 0x217400a89bc805b 0xd740168501001e 0x1bf40098517106e) (w 0xe200ac0230022 0x1bf40098517106e 0xe14419402d8046 0x2240c883230686)) (q (w 0x141422480eb036e 0x15c40c6815f0a8e 0x63c22a82fd0ebe 0x294046891116b2) (w 0xb434584710116 0x106c20780150232 0x145c41b80230d8e 0x35a00ac6fd0026))) (q (q (w 0x2112019c57f0de6 0x3a01ac839010a 0x1c0b04039835a 0xee2718a1b022e) (w 0x14b401ec9c90ab5 0x1a5c22d80390aea 0x1bf400985170046 0x53a01cc011137a)) (q (w 0x86c04881310a8e 0x5e4158403f85ee 0x14e431e854c8087 0x117c021803f05da) (w 0x105c18980e50922 0xb3c16984ab0892 0x8c28b88370d06 0x103c045818f09c6)))) (q (q (q (w 0x5427083d30dfa 0x1a2c3e2857f0056 0xfe00984710d8e 0x14fc31f806310b5) (w 0xcbc4008595042e 0xe0c0c68299001e 0x22c0c78343070a 0xac27083d3081e)) (q (w 0x1bf400985170046 0x151c2f44043802a 0x11c420780bd0076 0x10c019403b89c6) (w 0xec2718023007e 0x145c41b802b002a 0xae01c80130dfa 0xc741328a091089))) (q (q (w 0x14b42838149063e 0xd2c35e89c90706 0x1a5c01580490ab6 0x11c428b88370046) (w 0x22c0c7860709c2 0x4c36386fd081e 0x20cc00889bd002a 0x156a00ac02d0046)) (q (w 0xb4238882f021e 0x444de8023002a 0xefc00985170d8e 0x4e1ab84c08023) (w 0x191a00ac0e5001d 0x14444de402b825e 0xce37a89bc805b 0x60c41780051001)))))) (q (q (q (q (q (w 0xe600187c7113e 0xaf41a28295013d 0x1e6c3e6882f0e7a 0xc5c34c83268077) (w 0x6c15c84630d82 0x8b413783430ec6 0x21fc519847f14e6 0x2004175829903b2)) (q (w 0xe40cc803b000a 0x1f1c3cd88350b26 0x200200dc0690006 0x1abc00286eb0f4a) (w 0x11240ab803b0c5e 0xc3e3837d0036 0x6e37a8831092e 0xbac5198a730ec5))) (q (q (w 0x21143cd88351002 0x9c39a84648077 0xd141a683cf05ce 0x1f34417873d057a) (w 0xe40cc803b000a 0x142c286809d108a 0x1e6c41a801b0a12 0x1a406e80030f8e)) (q (w 0x9444d85a71062 0x16242d1853c800b 0x104407c401b801a 0x1400840278d1e) (w 0x226c001835c8073 0x3e294800e8077 0x314359849507a5 0xc60228030807f)))) (q (q (q (w 0x1d9a021c6890fd5 0x162440d4045897a 0x662728018808f 0x5c2024c6cf109d) (w 0x1a3c09e404d8d12 0xa62be8028809f 0x26f2029c6cb1379 0x16844de40558d9a)) (q (w 0x16637589bc80af 0x1760c386d50aa9 0x53423d405f8952 0x14641f3845c80c3) (w 0x168c01540638d16 0x28430a800d009a 0x100a015c011002e 0x14aa025c04b00ba))) (q (q (w 0x19ec02a80530276 0x13ac3ec404d80ae 0x182c01040538d22 0x11600780448043) (w 0x16aa025c2a50095 0x156345800f00c2 0x287c2ad405d8022 0x74008805d1082)) (q (w 0xd14418401d8046 0x196016805880bb 0x171459f83bb0069 0x11640168015001e) (w 0xcc16982d100b2 0xd0c02e834b105e 0x19e40088197070a 0x20c4001889b0cfe))))) (q (q (q (q (w 0xe011802514ae 0x564b880211249 0x4a010c4711111 0x2112009c46f09b2) (w 0x15c34340358046 0x18a02cc57b0afa 0x1b4c3e38095029a 0x14345800f0066)) (q (w 0x1ed44cd80110bb2 0x18e01a802503b2 0x18a032c05700c9 0x29a43da40638046) (w 0x291c0088063004a 0x1714091849080c7 0xed2033c68b08ba 0x1a60a684e502a2))) (q (q (w 0xb6402c80e70b31 0x11c40a3803505be 0xf1400380090016 0x183c03383a100d2) (w 0x295c36986070c32 0x5344cd80630066 0x44002868b001e 0x291441980078046)) (q (w 0x1443844007800e 0x1d5400a81d50b52 0x1942e580290082 0xa741e7834300ba) (w 0x28dc1c58385052a 0x20d405c8831032e 0x1b4c30387c70f36 0x11f44cd803314ae)))) (q (q (q (w 0x88c002800f0d16 0x1c01a802500c6 0xefc3da80230022 0x1400e8a50800b) (w 0x1400e87b4800f 0x128a002c007003e 0x1c5c558400780be 0x942004c67100e2)) (q (w 0x127c34383d308e6 0xb4013804d0a56 0x15c275868f001a 0x22cc1cd400b800a) (w 0x1a1416682cb07a6 0xb400580190a56 0x1402b84eb001a 0x13944b9804e8017))) (q (q (w 0x3434783b9078e 0x1a3c0024015800a 0x761dc80048033 0x1200fc1ef0009) (w 0x7d4002402983d2 0x10641b8004806b 0x12027c5e50009 0x196400240518346)) (q (w 0x1761e0800480b3 0x1202fc64f0009 0x9e400240638c96 0x19e36e800480cb) (w 0x12034c5e70009 0x16fc002400d801a 0x1b6275800480d7 0x12021c0430009)))))))) (q (q (q (q (q (w 0x11c002406f876e 0x1c64168004808f 0x1200bc0170009 0x3d400240738152) (w 0x1de0a1800480eb 0x1203cc1b30009 0xbc00240318062 0xfe01f8004805f)) (q (w 0x1200dc01b0009 0x9c002407b967e 0x14e0298004804f 0x1d2002c02b0009) (w 0x12c02c402b8d9e 0x127c0018a508097 0x1b400b80191082 0x7c4178001003e))) (q (q (w 0x13a001c04306ba 0x4e40e4801f8f2a 0x13c24f8840809f 0x400b801900da) (w 0xc0218025105e 0x167c45b801e8007 0xa400b801900da 0x7c2778044803f)) (q (w 0xc02f80350052 0x12001c0110086 0xc02f80058066 0x1e6416980728007) (w 0x1e451f857f097a 0x1f1200fc06d031e 0x86403b811b0042 0x6400f805105a2)))) (q (q (q (w 0x10a00fca3f002e 0x5c029847300ca 0x200453488328043 0x5c01783bf0042) (w 0x44001835d003e 0x1a409c80668007 0xc018803e803f 0x66c10c801a8053)) (q (w 0x80428180710276 0x43423784a700ba 0x15fc001801915ce 0x3403680270052) (w 0xac02e84168037 0xae00c84710092 0x6a017c0370335 0x5200dc00309b2))) (q (q (w 0x6c1e9806b005e 0x9c2e3852b009a 0xc036802d001a 0x1a006c02900ae) (w 0x1b426c859f05ae 0x4c42040078006 0x641788310002 0x11bc015805d000d)) (q (w 0xc03684d90b3e 0x11c0ba81ae800f 0x13942a8806b00de 0x4e0128003003a) (w 0xc26c804b0001 0xb2c07b4001800e 0x17400080e1116e 0x13642cf846f093e))))) (q (q (q (q (w 0x5c001801900da 0x60088023025a 0x1e00c800f00c1 0x4e00180310025) (w 0x1200ac0df00f5 0xc00580010026 0x5420b40018002 0x14643e2807305a6)) (q (w 0x5c001801908e2 0x2424f40058afe 0xc00c806d09b2 0xefc0b4801e8007) (w 0x5c00c800307a6 0x40028029004a 0x94006800f0026 0x600080210002))) (q (q (w 0xe1df80391065 0x1ed2000c0230002 0x188c0314005877e 0xe2c148829d00fa) (w 0x1584211844706aa 0x9402a88410a6a 0x1e6c41a81970d3e 0xd7400884d1000a)) (q (w 0x60c01240098002 0x140cb80091002 0xefc02d835d0022 0xcc02040098046) (w 0xec004800f0017 0x14d401e4005800a 0x1c00788410016 0x40028a510d32)))) (w 0x8c00180110046 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h14 h26 h28 h56 h58 h60 h62 h64 h94 h120 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481200 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3981 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,(R u37 Z1879 37),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z315 7),Z4087,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1158 71),(R (R Z2138 u58 58) u170 170),(R u121 Z2942 121)⟩,⟨Z514,Z1393,(R u101 Z2313 101),(R u120 Z3310 120)⟩,⟨(R u71 Z745 71),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u57 Z2497 57),Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u37 Z1906 37),Z2798⟩,⟨⟨(R Z360 u136 136),Z4120,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1205 u56 56),Z2205,(R u57 Z3011 57)⟩,⟨Z557,(R u94 Z1475 94),Z2368,Z3382⟩,⟨Z790,Z1712,Z2588,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4026 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1009,(R u101 (R u71 Z1997 71) 101),(R u120 Z2889 120)⟩,⟨Z440,(R u57 Z1251 57),Z2232,(R u57 Z3124 57)⟩,⟨Z595,(R u94 Z1547 94),Z2408,Z3501⟩,⟨(R u1 Z825 1),Z1758,Z2643,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z181,Z4058,Z181,Z181⟩,(R Z1073 u69 69),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨Z482,Z1358,Z2260,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u94 Z695 94),Z1580,(R (R Z2460 u64 64) u176 176),Z3665⟩,⟨Z891,(R Z1839 u164 164),Z2676,(R (R Z3962 u14 14) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,(R u37 (R Z1888 u5 5) 37),Z2760⟩,⟨⟨(R u71 Z321 71),Z4092,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),Z2164,(R u126 (R u121 Z2977 121) 126)⟩,⟨Z523,Z1426,Z2329,Z3321⟩,⟨(R u71 Z751 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1915 37),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z367 71),Z4134,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1215 120),Z2220,(R u57 Z3015 57)⟩,⟨(R (R Z572 u28 28) u140 140),(R u126 (R u94 Z1533 94) 126),(R u126 Z2374 126),Z3388⟩,⟨Z796,Z1727,Z2592,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4033 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1018,Z2026,(R u120 Z2907 120)⟩,⟨(R (R Z465 u14 14) u26 26),(R u121 Z1268 121),(R u60 Z2237 60),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z599,Z1556,Z2414,Z3545⟩,⟨(R u65 Z845 65),Z1765,Z2647,Z3943⟩⟩,⟨⟨⟨Z185,Z4066,Z185,Z185⟩,(R (R Z1097 u30 30) u150 150),(R u57 Z2080 57),(R u121 Z2930 121)⟩,⟨Z486,(R (R Z1365 u28 28) u155 155),(R Z2270 u124 124),Z3258⟩,⟨(R u7 Z707 7),Z1588,Z2466,Z3696⟩,⟨Z899,Z1845,Z2683,(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,(R u101 Z1892 101),(R u126 Z2784 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4106,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,Z2168,(R u121 Z2981 121)⟩,⟨Z535,(R Z1443 u124 124),(R (R Z2353 u14 14) u62 62),Z3325⟩,⟨Z768,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4018 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,Z999,(R u101 Z1938 101),(R u120 Z2837 120)⟩,⟨⟨Z386,Z4141,Z386,Z386⟩,(R u120 Z1224 120),Z2224,(R u121 Z3039 121)⟩,⟨Z576,(R u94 Z1538 94),Z2385,Z3415⟩,⟨Z802,Z1734,Z2613,Z3923⟩⟩,⟨⟨⟨Z157,Z4042,Z157,Z157⟩,Z1028,Z2048,(R u120 Z2911 120)⟩,⟨Z472,(R u121 Z1276 121),(R u60 Z2242 60),(R u126 (R u94 Z3200 94) 126)⟩,⟨Z631,Z1560,Z2427,Z3632⟩,⟨Z864,Z1799,(R u60 Z2655 60),Z3948⟩⟩,⟨⟨⟨Z190,Z4070,Z190,Z190⟩,(R u94 Z1119 94),(R u121 Z2096 121),(R u121 Z2934 121)⟩,⟨Z493,Z1384,Z2276,Z3262⟩,⟨(R u7 Z722 7),Z1594,Z2482,Z3745⟩,⟨Z906,Z1865,(R u120 Z2692 120),(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3999 u26 26),Z35,Z35⟩,Z958,(R u101 Z1899 101),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u7 Z339 7),Z4113,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1193,(R Z2193 u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z546,(R (R Z1468 u30 30) u157 157),(R u126 Z2361 126),Z3352⟩,⟨Z778,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4022 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1004,(R u37 (R u7 Z1971 7) 37),Z2847⟩,⟨⟨(R u1 Z402 1),Z4148,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u120 Z1228 120),Z2228,(R u57 Z3116 57)⟩,⟨Z588,(R u94 Z1543 94),Z2392,Z3469⟩,⟨Z808,Z1752,(R Z2619 u179 179),Z3927⟩⟩,⟨⟨⟨Z162,Z4052,Z162,Z162⟩,Z1056,(R u120 Z2056 120),(R u57 Z2922 57)⟩,⟨Z478,Z1282,Z2253,Z3226⟩,⟨(R Z651 u69 69),Z1569,Z2435,Z3645⟩,⟨Z877,Z1818,(R u60 Z2662 60),Z3955⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4074,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1139 7),(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨Z500,Z1389,(R u37 Z2287 37),(R u120 Z3298 120)⟩,⟨(R u71 Z736 71),Z1600,Z2487,Z3756⟩,⟨Z915,Z1869,(R u37 Z2710 37),(R Z3974 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,(R u37 Z1880 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z316 7),Z4088,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),(R (R Z2140 u58 58) u170 170),(R u121 Z2943 121)⟩,⟨Z515,Z1422,(R u101 Z2316 101),Z3317⟩,⟨(R u71 Z746 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2499 57),Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4005,(R u1 Z41 1),(R u1 Z41 1)⟩,Z970,(R u37 Z1907 37),Z2806⟩,⟨⟨(R u71 Z363 71),Z4121,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1209,Z2217,(R u57 Z3012 57)⟩,⟨(R (R Z569 u28 28) u140 140),Z1499,(R u126 Z2369 126),Z3384⟩,⟨Z791,Z1723,Z2589,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4027 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1012,(R u101 (R u71 Z1999 71) 101),(R u120 Z2897 120)⟩,⟨Z444,(R u57 Z1253 57),(R u60 Z2233 60),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z596,Z1553,Z2409,Z3505⟩,⟨(R u1 Z828 1),Z1760,Z2644,Z3940⟩⟩,⟨⟨⟨Z182,Z4059,Z182,Z182⟩,Z1076,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨Z483,(R (R Z1362 u28 28) u155 155),Z2262,(R (R Z3235 u64 64) u191 191)⟩,⟨Z696,Z1584,(R (R Z2461 u64 64) u176 176),Z3666⟩,⟨Z892,(R Z1842 u164 164),Z2677,(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3987,(R u65 Z23 65),(R u65 Z23 65)⟩,Z938,(R u101 Z1889 101),Z2772⟩,⟨⟨(R u71 Z327 71),Z4094,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1172 71),Z2165,(R u126 (R u121 Z2978 121) 126)⟩,⟨Z525,Z1428,Z2330,Z3322⟩,⟨Z754,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2523 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1932 101),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z368 71),Z4135,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1217 120),Z2221,(R u121 Z3036 121)⟩,⟨Z573,(R u94 Z1534 94),(R u126 Z2375 126),Z3390⟩,⟨Z797,Z1728,Z2593,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4034,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1020,Z2029,(R u120 Z2908 120)⟩,⟨Z467,(R u121 Z1270 121),(R u60 Z2239 60),(R u121 Z3142 121)⟩,⟨Z626,Z1557,Z2418,Z3548⟩,⟨(R u65 Z849 65),Z1773,(R u60 Z2649 60),Z3944⟩⟩,⟨⟨⟨Z186,Z4067,Z186,Z186⟩,(R (R Z1098 u30 30) u150 150),(R u57 Z2083 57),(R u121 Z2931 121)⟩,⟨Z487,(R (R Z1366 u28 28) u155 155),(R Z2272 u124 124),Z3259⟩,⟨(R u7 Z710 7),Z1590,Z2472,Z3704⟩,⟨Z903,Z1848,(R u120 Z2685 120),(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,Z948,(R u101 Z1895 101),Z2786⟩,⟨⟨Z334,Z4107,Z334,Z334⟩,Z1183,Z2169,(R u121 Z2982 121)⟩,⟨Z538,(R Z1446 u124 124),(R (R Z2354 u14 14) u62 62),Z3327⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),Z2541,Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4019 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1000,(R u101 Z1939 101),(R u120 Z2839 120)⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,Z1225,Z2225,(R u121 Z3040 121)⟩,⟨Z577,(R u126 (R u94 Z1539 94) 126),Z2386,Z3424⟩,⟨Z803,Z1735,(R Z2615 u179 179),Z3924⟩⟩,⟨⟨⟨Z158,Z4044,Z158,Z158⟩,Z1032,(R u120 Z2051 120),(R u57 Z2919 57)⟩,⟨Z473,(R u121 Z1277 121),(R u60 Z2243 60),(R u126 Z3205 126)⟩,⟨Z637,Z1562,Z2430,Z3633⟩,⟨Z865,Z1813,(R u60 Z2656 60),Z3951⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4071,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1125,(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨Z496,Z1385,(R u37 Z2278 37),Z3263⟩,⟨(R u7 Z723 7),Z1595,Z2484,Z3746⟩,⟨Z909,Z1866,(R Z2697 u124 124),(R Z3971 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4000,(R u1 Z36 1),(R u1 Z36 1)⟩,Z961,(R u101 Z1901 101),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u7 Z341 7),Z4115,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1194,(R Z2194 u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z547,(R (R Z1469 u30 30) u157 157),(R u126 Z2365 126),Z3353⟩,⟨(R Z780 u14 14),(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u58 58) u178 178),(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4023 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1005,(R u37 (R u7 Z1973 7) 37),Z2858⟩,⟨⟨(R u65 Z415 65),Z4152,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1229,(R u60 Z2229 60),(R u57 Z3117 57)⟩,⟨Z591,(R u126 (R u94 Z1544 94) 126),Z2394,Z3472⟩,⟨Z811,Z1753,Z2630,Z3928⟩⟩,⟨⟨⟨Z163,Z4053,Z163,Z163⟩,Z1060,(R u120 Z2057 120),(R u57 Z2923 57)⟩,⟨Z479,(R u94 Z1331 94),Z2254,Z3231⟩,⟨(R u94 Z681 94),Z1571,Z2439,Z3651⟩,⟨Z880,Z1819,Z2663,Z3959⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4078,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),Z2112,(R u121 Z2939 121)⟩,⟨Z503,Z1390,(R u37 Z2290 37),(R u120 Z3299 120)⟩,⟨(R u71 Z739 71),Z1603,Z2488,Z3757⟩,⟨Z917,Z1870,(R u37 Z2712 37),(R Z3975 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,(R u37 Z1882 37),Z2748⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4090,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),(R (R Z2141 u58 58) u170 170),(R u121 Z2944 121)⟩,⟨Z520,Z1423,(R u101 Z2317 101),Z3318⟩,⟨(R u71 Z748 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4007,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1910 37),Z2817⟩,⟨⟨(R u71 Z365 71),Z4132,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1212 120),Z2218,(R u57 Z3013 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R u126 (R u94 Z1530 94) 126),(R u126 Z2371 126),Z3385⟩,⟨Z794,Z1724,Z2590,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4028 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1014,(R u101 (R u71 Z2000 71) 101),(R u120 Z2901 120)⟩,⟨Z455,(R u57 Z1254 57),Z2234,(R u126 (R u121 Z3136 121) 126)⟩,⟨Z597,Z1554,Z2411,Z3506⟩,⟨(R u65 Z840 65),Z1761,Z2645,Z3941⟩⟩,⟨⟨⟨Z183,Z4060,Z183,Z183⟩,Z1077,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨Z484,(R (R Z1363 u28 28) u155 155),Z2264,(R (R Z3236 u64 64) u191 191)⟩,⟨Z700,Z1585,Z2462,Z3670⟩,⟨Z894,(R Z1843 u164 164),(R u120 Z2679 120),(R Z3964 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z940,(R u101 Z1890 101),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z328 71),Z4102,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1174 71),Z2166,(R u126 (R u121 Z2979 121) 126)⟩,⟨Z529,Z1434,Z2340,Z3323⟩,⟨Z758,(R u94 Z1634 94),(R u121 Z2525 121),Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1936 101),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z369 71),Z4139,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1220,Z2222,(R u121 Z3037 121)⟩,⟨Z574,(R u126 (R u94 Z1535 94) 126),Z2382,Z3412⟩,⟨Z799,Z1729,Z2594,Z3920⟩⟩,⟨⟨⟨Z141,Z4035,Z141,Z141⟩,Z1021,(R Z2034 u56 56),(R u120 Z2909 120)⟩,⟨Z469,(R u121 Z1271 121),(R u60 Z2240 60),(R u121 Z3143 121)⟩,⟨Z628,Z1558,Z2420,Z3610⟩,⟨(R u65 Z853 65),Z1787,Z2650,Z3945⟩⟩,⟨⟨⟨Z187,Z4068,Z187,Z187⟩,(R (R Z1100 u30 30) u150 150),Z2086,(R u121 Z2932 121)⟩,⟨Z490,Z1378,(R Z2273 u124 124),Z3260⟩,⟨(R u7 Z713 7),Z1591,Z2478,Z3742⟩,⟨Z904,Z1853,(R u120 Z2686 120),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3993,(R u65 Z33 65),(R u65 Z33 65)⟩,Z950,(R u101 Z1896 101),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R u7 Z336 7),Z4108,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1184,Z2170,Z2999⟩,⟨Z540,Z1447,Z2356,Z3328⟩,⟨Z776,(R u37 (R u1 Z1677 1) 37),Z2553,Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4020 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1002,(R u101 Z1940 101),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z389 1),Z4146,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1226 120),(R u60 Z2226 60),(R u121 Z3041 121)⟩,⟨Z579,(R u126 (R u94 Z1541 94) 126),Z2388,Z3425⟩,⟨Z804,Z1749,(R Z2616 u179 179),Z3925⟩⟩,⟨⟨⟨Z160,Z4049,Z160,Z160⟩,(R Z1049 u5 5),(R u120 Z2054 120),(R u57 Z2920 57)⟩,⟨Z476,(R u121 Z1279 121),Z2250,Z3211⟩,⟨(R Z646 u69 69),Z1563,Z2432,Z3635⟩,⟨Z871,Z1814,Z2657,Z3952⟩⟩,⟨⟨⟨Z285,Z4072,Z285,Z285⟩,(R u7 Z1135 7),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨Z497,Z1387,(R u37 Z2281 37),(R u126 (R u120 Z3292 120) 126)⟩,⟨(R u7 Z725 7),Z1597,Z2485,Z3752⟩,⟨Z910,Z1867,Z2700,(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4001,(R u1 Z37 1),(R u1 Z37 1)⟩,Z964,(R u101 (R Z1904 u69 69) 101),(R u126 Z2796 126)⟩,⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1196,(R Z2195 u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z548,(R (R Z1470 u30 30) u157 157),Z2366,Z3372⟩,⟨Z785,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u58 58) u178 178),(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4024 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1006,(R u37 (R u7 Z1974 7) 37),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z424 65),Z4153,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1248 57),Z2230,(R u57 Z3118 57)⟩,⟨Z593,(R u126 (R u94 Z1545 94) 126),Z2401,Z3495⟩,⟨(R u1 Z814 1),Z1754,Z2641,Z3930⟩⟩,⟨⟨⟨Z164,Z4056,Z164,Z164⟩,(R Z1070 u69 69),Z2059,(R u57 Z2924 57)⟩,⟨Z480,Z1338,Z2256,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u94 Z684 94),Z1572,(R (R Z2456 u64 64) u176 176),Z3661⟩,⟨Z883,Z1822,(R u60 Z2667 60),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4080,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1148 7),Z2117,(R u121 Z2940 121)⟩,⟨Z509,Z1391,(R u101 Z2304 101),(R u126 (R u120 Z3304 120) 126)⟩,⟨(R u71 Z740 71),Z1606,(R u57 Z2490 57),Z3820⟩,⟨Z919,(R u37 Z1873 37),(R u37 Z2714 37),(R Z3979 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R u37 Z1885 37),Z2753⟩,⟨⟨(R u71 Z320 71),Z4091,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),(R (R Z2143 u58 58) u170 170),(R u121 Z2945 121)⟩,⟨Z522,Z1425,Z2325,Z3319⟩,⟨(R u71 Z749 71),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4009,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1912 37),Z2824⟩,⟨⟨(R u71 Z366 71),Z4133,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,Z2219,(R u57 Z3014 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R u94 Z1532 94),(R u126 Z2372 126),Z3386⟩,⟨Z795,Z1726,Z2591,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4029 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1017,Z2011,(R u120 Z2906 120)⟩,⟨(R (R Z461 u14 14) u26 26),(R u121 Z1265 121),(R u60 Z2235 60),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z598,Z1555,Z2412,Z3519⟩,⟨(R u65 Z843 65),Z1763,Z2646,(R Z3942 u26 26)⟩⟩,⟨⟨⟨Z184,Z4065,Z184,Z184⟩,Z1089,(R u57 Z2076 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z485,(R (R Z1364 u28 28) u155 155),Z2267,Z3255⟩,⟨Z705,Z1586,Z2463,Z3689⟩,⟨Z897,(R Z1844 u164 164),(R u120 Z2680 120),(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,(R u101 Z1891 101),(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨(R u71 Z330 71),Z4105,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),Z2167,(R u121 Z2980 121)⟩,⟨Z531,Z1437,(R Z2351 u14 14),Z3324⟩,⟨Z764,Z1657,(R u121 Z2529 121),(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4017 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,Z997,(R u101 Z1937 101),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z370 71),Z4140,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1221 120),Z2223,(R u121 Z3038 121)⟩,⟨Z575,(R u126 (R u94 Z1536 94) 126),Z2383,Z3413⟩,⟨Z801,Z1732,Z2606,Z3922⟩⟩,⟨⟨⟨Z155,Z4037,Z155,Z155⟩,Z1022,(R Z2035 u56 56),(R u120 Z2910 120)⟩,⟨Z470,(R u121 Z1274 121),Z2241,(R u121 Z3150 121)⟩,⟨Z629,Z1559,Z2421,Z3613⟩,⟨Z859,Z1788,Z2651,Z3947⟩⟩,⟨⟨⟨Z189,Z4069,Z189,Z189⟩,(R (R Z1102 u30 30) u150 150),(R u121 Z2093 121),(R u121 Z2933 121)⟩,⟨Z491,Z1379,(R Z2274 u124 124),Z3261⟩,⟨(R u7 Z714 7),Z1592,Z2479,Z3743⟩,⟨Z905,Z1861,Z2689,(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z952,(R u101 Z1898 101),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z338 7),Z4109,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1187,(R Z2191 u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z541,Z1458,(R u126 Z2358 126),Z3351⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),Z2560,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4021 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1003,(R u37 (R u7 Z1962 7) 37),Z2843⟩,⟨⟨(R u1 Z401 1),Z4147,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 Z1227 120),Z2227,Z3105⟩,⟨Z581,(R u126 (R u94 Z1542 94) 126),Z2389,Z3427⟩,⟨Z805,Z1750,(R Z2618 u179 179),Z3926⟩⟩,⟨⟨⟨Z161,Z4050,Z161,Z161⟩,Z1050,Z2055,(R u57 Z2921 57)⟩,⟨Z477,(R u121 Z1280 121),Z2251,Z3225⟩,⟨(R Z649 u69 69),Z1566,Z2434,Z3644⟩,⟨Z876,Z1817,(R u60 Z2661 60),Z3954⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,(R u7 Z1137 7),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨Z499,Z1388,(R u37 Z2284 37),(R u126 Z3293 126)⟩,⟨(R u71 Z733 71),Z1598,Z2486,Z3754⟩,⟨Z911,Z1868,(R u37 Z2703 37),(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,Z1905,(R u126 Z2797 126)⟩,⟨⟨(R u7 Z344 7),Z4118,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,Z2201,(R u57 Z3010 57)⟩,⟨Z551,(R (R Z1471 u30 30) u157 157),(R u126 Z2367 126),Z3373⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4025 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1008,(R u101 (R u71 Z1988 71) 101),(R u120 Z2888 120)⟩,⟨⟨Z436,Z4157,Z436,Z436⟩,(R u57 Z1250 57),(R u60 Z2231 60),(R u57 Z3123 57)⟩,⟨Z594,(R u126 (R u94 Z1546 94) 126),Z2404,Z3500⟩,⟨(R u1 Z823 1),Z1755,Z2642,Z3938⟩⟩,⟨⟨⟨Z179,Z4057,Z179,Z179⟩,(R Z1072 u69 69),Z2064,(R u57 Z2925 57)⟩,⟨Z481,Z1341,Z2258,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u94 Z690 94),Z1579,(R (R Z2458 u64 64) u176 176),Z3663⟩,⟨(R Z885 u26 26),Z1831,(R u120 Z2674 120),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4086,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1149 7),Z2126,(R u121 Z2941 121)⟩,⟨Z512,Z1392,(R u101 Z2307 101),(R u126 (R u120 Z3305 120) 126)⟩,⟨(R u71 Z742 71),Z1614,(R u57 Z2493 57),Z3821⟩,⟨Z921,(R u37 Z1874 37),(R u37 Z2716 37),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
