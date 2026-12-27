import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10469900316) (lf 286725) (lf 286725)) (lf 125905692565667) (lf 1859779) (lf 139104127393965)) (node (node (lf 11879456909) (lf 116560447045686) (lf 11879456909) (lf 11879456909)) (lf 130304007577765) (lf 909391) (lf 3252619)) (node (node (lf 118209782210711) (lf 13422690376) (lf 118209782210711) (lf 118209782210711)) (lf 1387137825643986964) (lf 123709622493385) (lf 3244363)) (node (lf 6375596055) (lf 4362559517) (lf 1585320401323032608) (lf 12482723847))) (node (node (node (lf 188423) (lf 125355600674856) (lf 188423) (lf 188423)) (lf 100616656707747) (lf 98531217821735768159698950) (lf 974931)) (node (node (lf 14161191059) (lf 117660227125306) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 1728595) (lf 3326223)) (node (node (lf 119309428007063) (lf 16912449615) (lf 119309428007063) (lf 119309428007063)) (lf 11437512784544503578646) (lf 6376104027) (lf 3244383)) (node (lf 53330676293657) (lf 8389042205) (lf 125909316706469) (lf 15301640199))) (node (node (node (lf 110512261243017) (lf 117659287601196) (lf 110512261243017) (lf 110512261243017)) (lf 3288670247) (lf 972888033719779464) (lf 7986798647)) (node (node (lf 46732801155093) (lf 125357211287616) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446929) (lf 1531270608053633044) (lf 3211569)) (node (node (lf 102814874558611) (lf 138552827412566) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719513) (lf 139103322218715) (lf 3359091)) (node (lf 106113677861009) (lf 106115691372703) (lf 1071983720075411622) (lf 102264782405656))) (node (node (node (lf 1433745) (lf 116560312827956) (lf 1433745) (lf 1433745)) (lf 10994520702001000833058) (lf 7315529805) (lf 8389501021)) (node (node (lf 954862087519248530) (lf 15302418532) (lf 954862087519248530) (lf 954862087519248530)) (lf 3557187603) (lf 118211661586583) (lf 3375425)) (node (node (lf 86322065875085) (lf 17047535718) (lf 86322065875085) (lf 86322065875085)) (lf 9150449853405433594008) (lf 8265136760400524181660) (lf 3416479)) (node (lf 15235080355) (lf 1441187619047604256) (lf 6778593321) (lf 92369446043676)))) (node (node (node (node (lf 1335443) (lf 94569274638376) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 55531042021381) (lf 138554371571884)) (node (node (lf 14026940553) (lf 126456051843126) (lf 14026940553) (lf 14026940553)) (lf 1062946280693907620) (lf 1712209) (lf 3449251)) (node (node (lf 7896026205551489900678) (lf 14227767375) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101716973625493) (lf 119311307448473) (lf 3375445)) (node (lf 12819112095) (lf 8389091381) (lf 123709823778976) (lf 1597447))) (node (node (node (lf 1237127) (lf 138549740404776) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 8486466157489704943750) (lf 811091)) (node (node (lf 12013756563) (lf 12483166266) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 6107619411) (lf 3408153)) (node (node (lf 119309428072601) (lf 117661971955796) (lf 119309428072601) (lf 119309428072601)) (lf 105015777091735) (lf 14698569883) (lf 3375457)) (node (lf 88521357631641) (lf 1564735) (lf 125909249589412) (lf 1106032))) (node (node (node (lf 95118293082253) (lf 11543642156) (lf 95118293082253) (lf 95118293082253)) (lf 101716168335525) (lf 745551) (lf 2040024)) (node (node (lf 86321931657363) (lf 138551351017536) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 121510599237829) (lf 3522869)) (node (node (lf 120409073868947) (lf 15033303136) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297241) (lf 139103053766813) (lf 3252619)) (node (lf 8265006124671624773784) (lf 105015911309487) (lf 6913040425) (lf 109961363914776))) (node (node (node (lf 1695903) (lf 126455917625396) (lf 1695903) (lf 1695903)) (lf 102816082649251) (lf 14832771277) (lf 2072796)) (node (node (lf 47830836387863) (lf 16643981379) (lf 47830836387863) (lf 47830836387863)) (lf 12282405043) (lf 118761685827734) (lf 3506497)) (node (node (lf 121506840682645) (lf 138555109113976) (lf 121506840682645) (lf 121506840682645)) (lf 1531963) (lf 9298167940976408625308) (lf 3383707)) (node (lf 1351717) (lf 106115624272048) (lf 8120770601) (lf 102265050841116)))) (node (node (node (node (lf 1409359877) (lf 105564391079976) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 125908377215173) (lf 139654017630414)) (node (node (lf 7674638256168252833928) (lf 17047142454) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 62128917192721) (lf 3211529)) (node (node (lf 1261021641035644936) (lf 15033172047) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 99517749035156) (lf 136904298930329) (lf 3539285)) (node (lf 855771900802187414) (lf 4362510381) (lf 6913040483) (lf 1105999))) (node (node (node (lf 22541666164741) (lf 102266124582956) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 4899512329) (lf 1859795)) (node (node (lf 15944596496403) (lf 12885450816) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 14295916691) (lf 3195163)) (node (node (lf 7969822186296669536392) (lf 136353669906516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 68725718605909) (lf 3514795)) (node (lf 123705863954585) (lf 34638576148527) (lf 6912794663) (lf 16912539772))) (node (node (node (lf 112161729937549) (lf 100067638165556) (lf 112161729937549) (lf 112161729937549)) (lf 6789194545579406164104) (lf 1679555) (lf 16711876792)) (node (node (lf 117108525670547) (lf 1597519) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 972894631594852500) (lf 3473719)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 139103322218701) (lf 3449251)) (node (lf 2617548835) (lf 140200551866527) (lf 8121016393) (lf 117657945423896))) (node (node (node (lf 3288473609) (lf 17047126068) (lf 3288473609) (lf 3288473609)) (lf 1417261) (lf 15906480325) (lf 17114710206)) (node (node (lf 87421443301523) (lf 2080835) (lf 87421443301523) (lf 87421443301523)) (lf 12550856883) (lf 136903762043093) (lf 3195205)) (node (lf 990879889489084564) (lf 105015911211163) (lf 12913148743045081579550) (lf 11274616839)) (node (lf 29139809902597) (lf 106115221553312) (lf 68726792478821) (lf 109961632350236)))) (node (node (node (node (lf 4630683653) (lf 13892911144) (lf 4630683653) (lf 4630683653)) (lf 30239724199971) (lf 1026937276964839618) (lf 7584194641)) (node (node (lf 5570207763) (lf 109963645616186) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 123709085556881) (lf 3211535)) (node (node (lf 84122774184073) (lf 917583) (lf 84122774184073) (lf 84122774184073)) (lf 34638307581975) (lf 9150562459341049888920) (lf 3490135)) (node (lf 35736342732825) (lf 8389140525) (lf 1035953273856082082) (lf 14362001415))) (node (node (node (lf 79791760605864921497911300) (lf 109962706092076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 110514274869385) (lf 8121147495)) (node (node (lf 29139004497941) (lf 13893107776) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605737) (lf 8043744303020015894674) (lf 3227943)) (node (node (lf 10404368998033204142098) (lf 125358687682646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974313) (lf 68725987057693) (lf 3375473)) (node (lf 123705863938201) (lf 106115691405487) (lf 131407143297191) (lf 92369177608216))) (node (node (node (lf 647215) (lf 13087703092) (lf 647215) (lf 647215)) (lf 828759099802173576) (lf 119860593524930) (lf 8389615675)) (node (node (lf 117110136316053) (lf 14362001475) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 12618104422856248672326) (lf 3244349)) (node (node (lf 85837127537679366701088780) (lf 17047519332) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 136902151184553) (lf 121510330736797) (lf 3187075)) (node (lf 12013838499) (lf 9371810785588751483038) (lf 7584129097) (lf 10201464856))) (node (node (node (lf 5436219409) (lf 13087719478) (lf 5436219409) (lf 5436219409)) (lf 95119232770189) (lf 15906480269) (lf 17114710206)) (node (node (lf 118208171548823) (lf 116561655005256) (lf 118208171548823) (lf 118208171548823)) (lf 12550824083) (lf 123709622509721) (lf 3342663)) (node (lf 2214846487) (lf 104466155389082) (lf 53332555735073) (lf 12080021511)) (node (lf 95119098552483) (lf 680003) (lf 68726792429645) (lf 117658213859356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136349911810076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436579) (lf 1613893) (lf 138554371768524)) (node (node (lf 14026940557) (lf 117659958689846) (lf 14026940557) (lf 14026940557)) (lf 130304007577741) (lf 1712335) (lf 3326211)) (node (node (lf 6715326495144419672198) (lf 136352864600136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973740197) (lf 136904298930389) (lf 3342667)) (node (lf 6375858207) (lf 8389140539) (lf 123709890961569) (lf 12483354682))) (node (node (node (lf 319495) (lf 126455112319016) (lf 319495) (lf 319495)) (lf 127004935774371) (lf 127008023060679) (lf 974899)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 5839167571) (lf 3522833)) (node (node (lf 88520954912905) (lf 16913129596) (lf 88520954912905) (lf 88520954912905)) (lf 11437512780695877238806) (lf 6376087635) (lf 3277151)) (node (lf 53330676293649) (lf 8388976669) (lf 129757741859012) (lf 15301927012))) (node (node (node (lf 756688309946753158) (lf 123156845821996) (lf 756688309946753158) (lf 756688309946753158)) (lf 2751782921) (lf 972891882211819656) (lf 7986667575)) (node (node (lf 46732801187861) (lf 126456722931776) (lf 46732801187861) (lf 46732801187861)) (lf 91880723694654925561987088) (lf 1531274456545656852) (lf 3375413)) (node (node (lf 120407060603027) (lf 17047404630) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184567) (lf 123709890977949) (lf 3391859)) (node (lf 123705863905425) (lf 140200686117047) (lf 7584145509) (lf 105563317338136))) (node (node (node (lf 1302663) (lf 117659824472116) (lf 1302663) (lf 1302663)) (lf 96218878664867) (lf 6241755205) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 118761685926086) (lf 3408193)) (node (node (lf 121506572230805) (lf 16643981424) (lf 121506572230805) (lf 121506572230805)) (lf 9150418326558640242840) (lf 9298167940976811344028) (lf 3441021)) (node (lf 12013887651) (lf 106115691389105) (lf 8121098313) (lf 94568469331996)))) (node (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 97926681079912863791333380) (lf 1957999)) (node (node (lf 11879587985) (lf 12214730806) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 62128917192781) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 14228774996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101167217918116) (lf 136903762026649) (lf 3391829)) (node (lf 10671579287) (lf 3959791645) (lf 123709555343520) (lf 1105987))) (node (node (node (lf 1368199) (lf 17047027752) (lf 1368199) (lf 1368199)) (lf 127005338427555) (lf 1646665) (lf 811059)) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 5839151123) (lf 3424537)) (node (node (lf 6789122479188201341064) (lf 123159530176596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7010591510958326464662) (lf 120960977617050) (lf 3408225)) (node (lf 106113677910173) (lf 35738356244535) (lf 1062975421309026468) (lf 16643981319))) (node (node (node (lf 112710479126669) (lf 136350985551916) (lf 112710479126669) (lf 112710479126669)) (lf 92919941079177) (lf 876623) (lf 2039992)) (node (node (lf 99516071190675) (lf 17047224384) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 121510599237781) (lf 3359031)) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 123709890928845) (lf 3375481)) (node (lf 8265006124671624741008) (lf 105015911309471) (lf 8121098343) (lf 10201194520))) (node (node (node (lf 927837191354318982) (lf 12080513076) (lf 927837191354318982) (lf 927837191354318982)) (lf 95669055742114) (lf 15906513101) (lf 16980476124)) (node (node (lf 47832447000599) (lf 16644595832) (lf 47832447000599) (lf 47832447000599)) (lf 12550840499) (lf 118211594469526) (lf 3522881)) (node (node (lf 121506572181645) (lf 17047683192) (lf 121506572181645) (lf 121506572181645)) (lf 94905178124557991190806554) (lf 53332690034775) (lf 10201653272)) (node (lf 29139809902627) (lf 106115624272032) (lf 109412288176133265261609002) (lf 105563585773596)))) (node (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 125908377247941) (lf 131407076245678)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 101553901283135817486237712) (lf 3227913)) (node (node (lf 1261025489527685128) (lf 15034081376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101167217803412) (lf 136903761928345) (lf 3359063)) (node (lf 1318945) (lf 4362510365) (lf 15504023779) (lf 1695879))) (node (node (node (lf 40133852209157) (lf 105564659515436) (lf 40133852209157) (lf 40133852209157)) (lf 8486285992611741450374) (lf 5436416009) (lf 1859763)) (node (node (lf 46730922074131) (lf 13087801408) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622125) (lf 14698602707) (lf 3522845)) (node (node (lf 7969822190145161576584) (lf 138552693194836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 53332555767885) (lf 3539297)) (node (lf 123708011454623) (lf 34638576148511) (lf 56631493189671) (lf 2080775))) (node (node (node (lf 112161730035853) (lf 102266661453876) (lf 112161730035853) (lf 112161730035853)) (lf 828759099802173604) (lf 1794253) (lf 16711876792)) (node (node (lf 117110136283283) (lf 1695939) (lf 117110136283283) (lf 117110136283283)) (lf 106114751733905) (lf 990909030104334484) (lf 3506487)) (node (node (lf 2214830101) (lf 15301738596) (lf 2214830101) (lf 2214830101)) (lf 136901614280873) (lf 123709890863261) (lf 3473785)) (node (lf 2886000675) (lf 140200551833775) (lf 8121016361) (lf 123155503644696))) (node (node (node (lf 5435957257) (lf 102266795671606) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 13758931085) (lf 2089150)) (node (node (lf 100615582834835) (lf 2080963) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 119311441764505) (lf 3342661)) (node (lf 990879889489084556) (lf 855786745484361882) (lf 1843297) (lf 11275395112)) (node (lf 55528894308389) (lf 1597507) (lf 68727060930661) (lf 10469629980)))) (node (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 56628540137507) (lf 1630279) (lf 62129722499121)) (node (node (lf 10134659219) (lf 12482895930) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 123709085524113) (lf 3244303)) (node (node (lf 119307280507029) (lf 1695856) (lf 119307280507029) (lf 119307280507029)) (lf 65425170161687) (lf 9150593986187843141784) (lf 3539287)) (node (lf 53328528777241) (lf 8389140509) (lf 1876069) (lf 14362402902))) (node (node (node (lf 92919001391241) (lf 11543371820) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 972891882211819716) (lf 8121147479)) (node (node (lf 46731190542357) (lf 116561118134336) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446957) (lf 1744981) (lf 3309863)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974297) (lf 68725718556749) (lf 3408241)) (node (lf 106113677893777) (lf 106115691405471) (lf 130857387704518) (lf 94568200896536))) (node (node (node (lf 9961593105864873607174) (lf 109963242962996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 828759099802157192) (lf 1679437) (lf 8255266875)) (node (node (lf 117110136348821) (lf 14362894422) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 12618104422856248672278) (lf 3277117)) (node (node (lf 88521223397525) (lf 15435956326) (lf 88521223397525) (lf 88521223397525)) (lf 136902151184537) (lf 139103053717661) (lf 3219847)) (node (lf 15235063971) (lf 9371810785588483047582) (lf 7584129065) (lf 136349643374616))) (node (node (node (lf 82209907429036952849055752) (lf 109963377180726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125925) (lf 663631) (lf 3162371)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 6863008549520194945170) (lf 136903762043081) (lf 3490121)) (node (lf 4228128799) (lf 102816283967642) (lf 1585320401457348688) (lf 12080701492)) (node (lf 99517145063587) (lf 1614019) (lf 139104127590605) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 55531042054213) (lf 138554371768492)) (node (node (lf 10805715081) (lf 123157516910646) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 1695943) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 138551887888456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973740181) (lf 123709622493337) (lf 3178833)) (node (lf 10805829787) (lf 3959857197) (lf 1013430876934635680) (lf 12885426183))) (node (node (node (lf 581639) (lf 11275206696) (lf 581639) (lf 581639)) (lf 100617059377319) (lf 7896134315035445444742) (lf 1007699)) (node (node (lf 12013723795) (lf 125356808634426) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 6107603027) (lf 3277077)) (node (node (lf 101715094446217) (lf 2080847) (lf 101715094446217) (lf 101715094446217)) (lf 11437512784544503480342) (lf 14832853203) (lf 3318163)) (node (lf 87045020344130017658339344) (lf 11658900736126495326236) (lf 129757741858980) (lf 15436144742))) (node (node (node (lf 900803498022609030) (lf 125355869110316) (lf 900803498022609030) (lf 900803498022609030)) (lf 2751766537) (lf 972891882211803272) (lf 2039929)) (node (node (lf 46732801122309) (lf 12885819456) (lf 46732801122309) (lf 46732801122309)) (lf 91882494582086001678942224) (lf 119311307530437) (lf 3391797)) (node (node (lf 120409073885339) (lf 125359358771296) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 139103053766869) (lf 3506547)) (node (lf 123708011454617) (lf 140200686117039) (lf 8121016421) (lf 10201096216))) (node (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 5167947789) (lf 16980476124)) (node (node (lf 30238247673875) (lf 917571) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 118761685926038) (lf 3440961)) (node (node (lf 121506572230797) (lf 16912449648) (lf 121506572230797) (lf 121506572230797)) (lf 9150449853405433495704) (lf 9298167940976811278492) (lf 3506557)) (node (lf 15235113123) (lf 106115691389089) (lf 8121098281) (lf 98966515908636)))) (node (node (node (node (lf 1597603) (lf 100066832859176) (lf 1597603) (lf 1597603)) (lf 810742502202319010) (lf 117111747322053) (lf 62129856929839)) (node (node (lf 14027071633) (lf 136351656640566) (lf 14027071633) (lf 14027071633)) (lf 1062944631225090188) (lf 53331750395921) (lf 3547567)) (node (node (lf 1253401) (lf 14362001487) (lf 1253401) (lf 1253401)) (lf 101167217918100) (lf 136904298930377) (lf 3424597)) (node (lf 12819095707) (lf 8389091373) (lf 1013430876934635680) (lf 1597575))) (node (node (node (lf 1630343) (lf 98967589650476) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 40136939708425) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 138550948364346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 14430150867) (lf 3490073)) (node (node (lf 7969714099905612644488) (lf 125358553464916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530086) (lf 1810525) (lf 3440993)) (node (lf 123705863954589) (lf 35738356211759) (lf 129757741613220) (lf 16644104312))) (node (node (node (lf 112711552868493) (lf 138550008840236) (lf 112711552868493) (lf 112711552868493)) (lf 101716168335497) (lf 12175328519692063703106) (lf 16711876792)) (node (node (lf 117108257235091) (lf 13422362691) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766697) (lf 990910679573217476) (lf 3408183)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703129) (lf 139103322218709) (lf 3408249)) (node (lf 8265006124671490523280) (lf 140200551866551) (lf 7584145481) (lf 13892780056))) (node (node (node (lf 1187857) (lf 136351522422836) (lf 1187857) (lf 1187857)) (lf 102266259734699) (lf 14027432077) (lf 16980476124)) (node (node (lf 47832446984211) (lf 16912449603) (lf 47832446984211) (lf 47832446984211)) (lf 12148170915) (lf 123709622509781) (lf 3547567)) (node (node (lf 720662262378037388) (lf 17047715964) (lf 720662262378037388) (lf 720662262378037388)) (lf 105015911276715) (lf 53332690001951) (lf 10469212167)) (node (lf 55528894275619) (lf 106115624206496) (lf 1941613) (lf 10469531676)))) (node (node (node (node (lf 4630585349) (lf 109962437656616) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 954875284611965122) (lf 139654017433774)) (node (node (lf 1543675923) (lf 12482797626) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 123709085556937) (lf 3326217)) (node (node (lf 1261025489527668744) (lf 15301640271) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1499191) (lf 9150593986187843240136) (lf 3408215)) (node (lf 35736342749209) (lf 8389140533) (lf 15369789603) (lf 14227767303))) (node (node (node (lf 22541666230281) (lf 11543273516) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707362447494) (lf 12101424440460528091144) (lf 1728691)) (node (node (lf 46732801122323) (lf 109964048269376) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 14430134419) (lf 3178785)) (node (node (lf 7969822190145161560200) (lf 17047388244) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855784546461073558) (lf 68725987057749) (lf 3359083)) (node (lf 88521223381137) (lf 11732417495893935505438) (lf 131407143526599) (lf 2080903))) (node (node (node (lf 647185) (lf 105565196386356) (lf 647185) (lf 647185)) (lf 792726454291169416) (lf 1794255) (lf 8389615723)) (node (node (lf 99516339658901) (lf 14227767363) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 990910679573102740) (lf 3522871)) (node (node (lf 6241394717) (lf 136354743648356) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 139103322218653) (lf 3506553)) (node (lf 11208532131) (lf 140200551833759) (lf 6912811049) (lf 125354526933016))) (node (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 15906611405) (lf 17114710206)) (node (node (lf 118207768879251) (lf 13422420040) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 123709622509769) (lf 3211591)) (node (lf 990878240020267148) (lf 104466155454634) (lf 53332690051105) (lf 11543085063)) (node (lf 55528894341157) (lf 565315) (lf 68727060930637) (lf 13892812828)))) (node (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 56630687899719) (lf 13577312605488510795824)) (node (node (lf 10403094675) (lf 13893058618) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 1008921229322191048) (lf 3260687)) (node (node (lf 88520954929289) (lf 16643981391) (lf 88520954929289) (lf 88520954929289)) (lf 11437260579116744491030) (lf 9150593986187708924056) (lf 3162463)) (node (lf 35736342700049) (lf 3557138461) (lf 6778560549) (lf 15033171975))) (node (node (node (lf 110511187435657) (lf 13892943916) (lf 110511187435657) (lf 110511187435657)) (lf 2751782949) (lf 7969930299079227113608) (lf 8121147447)) (node (node (lf 29138736029701) (lf 117660629778496) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 1531274456545771588) (lf 3309867)) (node (node (lf 102815008792731) (lf 14362214486) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 68725718556701) (lf 3457393)) (node (lf 123705863938193) (lf 140200686117051) (lf 130857387704486) (lf 98966247473176))) (node (node (node (lf 1187975) (lf 12080242740) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 5436448837) (lf 2072701)) (node (node (lf 954848893111279762) (lf 15033983072) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959857203) (lf 12618104419007622332438) (lf 3277119)) (node (node (lf 88521223397517) (lf 136354877866086) (lf 88521223397517) (lf 88521223397517)) (lf 136901614182553) (lf 139103053652125) (lf 3375485)) (node (lf 11476983971) (lf 9371806279240076607646) (lf 8121000009) (lf 138548666662936))) (node (node (node (lf 9731940489) (lf 12214460470) (lf 9731940489) (lf 9731940489)) (lf 130303739125901) (lf 647239) (lf 3195139)) (node (node (lf 100615985488019) (lf 123158724870216) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 119311441666201) (lf 3162443)) (node (lf 6375612447) (lf 4362559541) (lf 1585320401457348640) (lf 12214255623)) (node (lf 125905424130211) (lf 1630403) (lf 139104127590573) (lf 125354795368476))))) (node (node (node (node (node (lf 1335431) (lf 17046929436) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 46734143692805) (lf 130307430383788)) (node (node (lf 11879456905) (lf 125356540198966) (lf 11879456905) (lf 11879456905)) (lf 792728653582860428) (lf 1958095) (lf 3416479)) (node (node (lf 7896026202252887867526) (lf 17047289928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 99517816152213) (lf 136903762026697) (lf 3342673)) (node (lf 10805829783) (lf 3959857181) (lf 123709823844512) (lf 12886007872))) (node (node (node (lf 1122439) (lf 136350717116456) (lf 1122439) (lf 1122439)) (lf 127005338443943) (lf 8486430125394151096454) (lf 1007667)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 5704933395) (lf 3375385)) (node (node (lf 119309428007061) (lf 2080975) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 14832853147) (lf 3342687)) (node (lf 87046201075363972919820304) (lf 11658900732827557789724) (lf 1062975421309026468) (lf 917511))) (node (node (node (lf 900812294652502150) (lf 126455380754476) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318121824421) (lf 647245) (lf 25233924214)) (node (node (lf 83418980840616371454885892) (lf 136352327729216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318524526761) (lf 117112149942421) (lf 3506485)) (node (node (lf 102815008776339) (lf 126458870415456) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297257) (lf 121510733455517) (lf 3539315)) (node (lf 123708011454609) (lf 140200686117023) (lf 6913040457) (lf 13087473688))) (node (node (node (lf 1433759) (lf 125356405981236) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 14027432133) (lf 2072812)) (node (node (lf 30238650343447) (lf 1597552) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 972895731106496662) (lf 3473729)) (node (node (lf 88521223348365) (lf 2080880) (lf 88521223348365) (lf 88521223348365)) (lf 9150449853405299277976) (lf 9298154428528259072156) (lf 3539325)) (node (lf 8338730055520019054755) (lf 869299194036617376) (lf 7583899689) (lf 100066027552796)))) (node (node (node (node (lf 106663500726406) (lf 102265856147496) (lf 106663500726406) (lf 106663500726406)) (lf 1026915284316102818) (lf 125907840344261) (lf 140203773452463)) (node (node (lf 14027202705) (lf 138550679928886) (lf 14027202705) (lf 14027202705)) (lf 1062946280693858444) (lf 62128917192777) (lf 3178761)) (node (node (lf 1261025489527685140) (lf 14362992726) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 828761849185206420) (lf 123709622395033) (lf 3490133)) (node (lf 12819095703) (lf 8389091357) (lf 1859683) (lf 13422878792))) (node (node (node (lf 1122313) (lf 100067101294636) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 44535120437257) (lf 13651140118577370775602)) (node (node (lf 1220629) (lf 17047175226) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 14698586323) (lf 3522841)) (node (node (lf 7969822190145161576596) (lf 14227996756) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552530070) (lf 53332555817045) (lf 3490145)) (node (lf 106113677910169) (lf 35738356211743) (lf 1892455) (lf 16912449543))) (node (node (node (lf 112711552966797) (lf 17047060524) (lf 112711552966797) (lf 112711552966797)) (lf 97318121808009) (lf 1695949) (lf 16711876792)) (node (node (lf 99516339626131) (lf 13423370312) (lf 99516339626131) (lf 99516339626131)) (lf 97318390276241) (lf 990910679573217428) (lf 3424567)) (node (node (lf 981886983952621714) (lf 17047486560) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184565) (lf 123709890928797) (lf 3424633)) (node (lf 1335331) (lf 140200551866543) (lf 7584145449) (lf 116558433779736))) (node (node (node (lf 2214731785) (lf 138550545711156) (lf 2214731785) (lf 2214731785)) (lf 102266259726498) (lf 14832738501) (lf 2089198)) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 119311441764553) (lf 3178821)) (node (lf 8117288054694580748428) (lf 105015911276699) (lf 12913153249393756454942) (lf 10470088732)) (node (lf 29140078370853) (lf 869299194036617376) (lf 68727060930667) (lf 13087506460)))) (node (node (node (node (lf 4630618117) (lf 11274936360) (lf 4630618117) (lf 4630618117)) (lf 56628540153895) (lf 1026932878649893058) (lf 62129856716849)) (node (node (lf 3422724115) (lf 13087752250) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 114912724066449) (lf 3162383)) (node (node (lf 88520954929301) (lf 15302516836) (lf 88520954929301) (lf 88520954929301)) (lf 34638307680295) (lf 8265118743802991411352) (lf 3424599)) (node (lf 53328528793625) (lf 4362444829) (lf 15504007331) (lf 14228185172))) (node (node (node (lf 40134926082057) (lf 13087637548) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 119310502125765) (lf 15168323762)) (node (node (lf 15944596496389) (lf 12885549120) (lf 15944596496389) (lf 15944596496389)) (lf 62126769446959) (lf 14698569875) (lf 3162407)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 53332555767837) (lf 3285391)) (node (lf 106113677893785) (lf 106115691405495) (lf 131407143526567) (lf 85772107743256))) (node (node (node (lf 647199) (lf 12080144436) (lf 647199) (lf 647199)) (lf 828755251310133384) (lf 1794243) (lf 8389615707)) (node (node (lf 117108525703317) (lf 14228676692) (lf 117108525703317) (lf 117108525703317)) (lf 864788446912512144) (lf 1761367) (lf 3359035)) (node (node (lf 6241361941) (lf 138553766936676) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 139103053717709) (lf 3539321)) (node (lf 11476967587) (lf 7084410014100092207262) (lf 8121098341) (lf 126454038577176))) (node (node (node (lf 5436088337) (lf 12214362166) (lf 5436088337) (lf 5436088337)) (lf 130304007577771) (lf 14832738445) (lf 17114710206)) (node (node (lf 100615985504407) (lf 13893173320) (lf 100615985504407) (lf 100615985504407)) (lf 12550824099) (lf 136904298930391) (lf 3227975)) (node (lf 990879889489035404) (lf 104466155454618) (lf 53332689952801) (lf 11543830572)) (node (lf 55528894275589) (lf 581699) (lf 68727060930605) (lf 116558702215196)))) (node (node (node (node (lf 73735) (lf 123156577386536) (lf 73735) (lf 73735)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 1007735)) (node (node (lf 12013707411) (lf 116560715481146) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 941365585509941392) (lf 3293455)) (node (node (lf 119307817394327) (lf 16644694136) (lf 119307817394327) (lf 119307817394327)) (lf 11437512784544503578662) (lf 1794139) (lf 3211615)) (node (lf 53328528744465) (lf 8389042221) (lf 59930162274341) (lf 15033491552))) (node (node (node (lf 110512261177481) (lf 116559775957036) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663433) (lf 936859236700815496) (lf 7986798679)) (node (node (lf 46730922074117) (lf 123158187999296) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446953) (lf 1531274456545771540) (lf 3178801)) (node (node (lf 120407194837147) (lf 136353804124246) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 123709890978005) (lf 3482023)) (node (lf 123708011454621) (lf 106115691372719) (lf 127008761233574) (lf 100065759117336))) (node (node (node (lf 1302673) (lf 13893009460) (lf 1302673) (lf 1302673)) (lf 58827831861283) (lf 6241787981) (lf 8389615709)) (node (node (lf 954862087250813074) (lf 15301640259) (lf 954862087250813074) (lf 954862087250813074)) (lf 3557187619) (lf 12618104422856248573974) (lf 3350935)) (node (node (lf 121506840682651) (lf 138553901154406) (lf 121506840682651) (lf 121506840682651)) (lf 7084382990303170461848) (lf 9298167940976811344076) (lf 3391869)) (node (lf 12013854883) (lf 1581121) (lf 8120999977) (lf 17046896664))) (node (node (node (lf 10805715085) (lf 13893025846) (lf 10805715085) (lf 10805715085)) (lf 97318390243469) (lf 778319) (lf 3227907)) (node (node (lf 118209782145171) (lf 125357748158536) (lf 118209782145171) (lf 118209782145171)) (lf 3557187621) (lf 136903762043033) (lf 3195211)) (node (lf 4228112407) (lf 4362559533) (lf 1585320401457250336) (lf 12214919222)) (node (lf 99517413499043) (lf 1728707) (lf 130307497500845) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25be44385d71115 0xc824b8c4110999 0x15b41d784db0c5a 0x157422c497381de) (w 0x3ac26e49758a92 0x9aa4bcc64312ef 0xd4c327497b83ae 0x25fe0df83ec92fb)) (q (w 0x26060de81ad00d5 0x1afa4c1c3710515 0x1b1235fc6970eb2 0x261e3a689858ec2) (w 0x1c024c4c54d0cc9 0xc226867f0e92 0x17c03083d69317 0x15042a88458931b))) (q (q (w 0x26463b0870a931f 0x264e2a2855708b1 0x13aa375c68d0dd5 0x1a0433f49958966) (w 0x1d6c34c467f8006 0x1a06001805b0cfa 0x1d3c4cbc7510dc9 0x266e0ed85989333)) (q (w 0x1b2a4cec009041d 0xd4c325499f8ed2 0x268e25b86369343 0xfa24d2c33d0c95) (w 0x267c3a549a78696 0x26ae285864c9353 0x9ba4d6c7610ebd 0x26be147828b03ae)))) (q (q (q (w 0xc32345c68b0e1d 0x100c26049b1815e 0x6cc0e3806a9367 0x26de0ee8236936b) (w 0x1a824dcc5390af9 0x1be4342c05b0d0a 0x26ee024828e8d43 0x1a3a4dec0db0621)) (q (w 0x16c01c86970eb2 0x1d063a0862e937f 0x133a4e0c1c300d5 0x1b1a4e1c0cd0962) (w 0xf0c33949c58d16 0x27263b086a8938f 0x12b427149cb8d8a 0x273e34686c8939b))) (q (q (w 0x27462a9854308b1 0x1b3a4e9c4af0c6d 0x28c08146cf8ea2 0x164c2de49d58316) (w 0x2766258863693af 0xcba4edc7510e9d 0x1a3436a49dd85d2 0x277e079832e8dab)) (q (w 0x278617780d30619 0x1d7c4f1c7610e55 0x279e1aa89aa93cb 0x1ba4397c7310e5d) (w 0x27ae1d4867293d3 0x19a24f6c55b0cd1 0x153c26749939326 0x27c62ca863693df))))) (q (q (q (q (w 0x27ce31884c50b51 0xcb4198818f0209 0x27de23a860893eb 0x113434c875b0dfd) (w 0x1da435349f980b6 0x27f608789fb8d96 0xc2c4ffc1db0c6d 0x280e26586689403)) (q (w 0x16a2502c4f10c99 0x18cc2d44a078b2a 0xd4410482569413 0x144c27e893e9417) (w 0xd541a88826941b 0x143c0e28132941f 0x225c3c1800e9423 0x285625880ac9427))) (q (q (w 0x1aa50bc0cd001d 0x231a50cc7971216 0x24c250dc35d06ae 0x21b250ec5130a12) (w 0x3a50fc35d06a2 0x144c32948d791ae 0x288e10288449443 0x1d32512c5fd0cd9)) (q (w 0x81c12a4a279322 0x28ae2fe86669453 0x28b642482cd1189 0xb34102834b04a1) (w 0x278e4f1870a945f 0x32c1864a318b02 0x285251ac2ef1467 0x1d6c3584a3781a6)))) (q (q (q (w 0x28e629b84c28d63 0xf8251dc4230b7d 0x128c26049999332 0x165450b84d0947b) (w 0x1a243964a178c62 0x28fe25784ce8d13 0x19ca520c3511441 0x25644528a43877a)) (q (w 0x291e176830a948b 0xc2a524c3bd06ed 0xb2c0354a4b83f6 0x1ace34686b2949b) (w 0x293e11082f30661 0xa7c528c18900d5 0x8941df833294a7 0x295e1dd806a94ab))) (q (q (w 0x110252cc2db063d 0x296e00783fb07fa 0xc0252ec3c30ce1 0x10442d44a5f85b6) (w 0x298e283865294c3 0x2996166820504b5 0x139a2dcc5b90cf1 0x19cc4a74a678846)) (q (w 0x29ae114825694d3 0x29b6238846f0cc9 0xc2a537c5930b51 0x108c40e4a7183fe) (w 0x29ce31c863b1046 0x82c53ac5fd0b49 0x29e60ff831094ef 0x1aa53dc5930b45)))))) (q (q (q (q (q (w 0xbdc0074a7d854a 0xe544264a7f85f2 0xe543ee4a818722 0x2a1628386489507) (w 0x1aa543c9c50981 0xedc1974a89844a 0x2a3629a85809517 0x2a3e12c81d504b5)) (q (w 0x2a461e283c700d5 0xdf44184a9387d6 0x18ec3234a958722 0x264e4c98804952f) (w 0x2a66035826506f1 0x19a254dc63d0c8d 0x35c0964a9d8aaa 0xd745104a9f8a12))) (q (q (w 0x8941e4832a9543 0x2a8e1e6832e8657 0x1aa552c52d0cd1 0x62453e4aa7858e) (w 0x61453ec37706f6 0x2aae16583e89553 0x191a52bc3b914ad 0x2ab652f8987930e)) (q (w 0x2abe17883cb065d 0x19d62438675124d 0xdea558c26706f5 0x7e41284ab3827a) (w 0x2ade09e806a956b 0x1a1c55cc74d0c8d 0x2aee2e588c48d0f 0x232a55ec6210c8d)))) (q (q (q (w 0xf440354abf879a 0xef44934ac1879e 0x2b164e78a5e9587 0xe144174ac78e22) (w 0x6245344ac990e6 0x8241874a698362 0x25341cc88429597 0x2b3e1bf88ac959b)) (q (w 0x1132568c3c906e9 0x99c1b946ff8dfe 0x2b562ca85a495a7 0x168a56bc42309d5) (w 0xd2c5324ad98822 0x2ade1328ab694cb 0xdda568c26515a1 0x1ac56dc13d0796))) (q (q (w 0x99c1ba4add95a2 0x2b861668ab495bf 0x1d8c386c7510e19 0x21b40f9895495c7) (w 0x2b9e2ee895895cb 0xf82574c4a309b5 0x732575c07100de 0x16fa0e4c1c900be)) (q (w 0x7362118a670c62 0x185415682a706e9 0x299e07d8a6695db 0x102c37e87590ddd) (w 0x22c150806a8dfb 0x2bbe21189cc8543 0x1ffc578c5cb1001 0x2bd625784cc95e7))))) (q (q (q (q (w 0x138a57bc0f700d5 0x12cc2714af9896a 0x8a454d87e695f7 0x1ff43f085930b7e) (w 0x2bcc40085d70bca 0x108c54b87f895e7 0x2bcc40085cb0ffe 0x2bf624d858895e7)) (q (w 0x2bcc3f885e31001 0x2bfe256863695e7 0x134a580c59314c1 0x8040074b03895e) (w 0x2c1e045806a960b 0x1b7634e87370db9 0xfba584c2eb0615 0x149c0a64b0b86ae))) (q (q (w 0x11d422c4b0d813a 0xbc41db8376961f 0x1c4e3b487129623 0xc7a581c5451605) (w 0x28ea589c641042e 0x3ec1984b158b26 0x6c60d889c0962f 0x1aaa4e0c4ff0c91)) (q (w 0x1cc43564997932e 0xa8c0ee826e9633 0x8541d8831e9637 0x2c7e027828e963b) (w 0xcb2590c4130b55 0x4741284b238442 0x2c9e06084c0964b 0xcba594c14f02e1)))) (q (q (q (w 0x2582595c0fb068a 0xdc08a4b2d8c72 0x2cc620184c2965f 0x1932599c19b165d) (w 0x10142614b3589fe 0x2ce60d0810e966f 0xa3a59dc575021d 0x27243854b3d88ee)) (q (w 0x113259fc1151393 0x18f444847018e02 0x2d0e07f83309683 0x16025a2c48f0b01) (w 0x2ec59949e993d2 0x2d2623985aa968f 0xc2a5a5c20b0621 0x192a5a6c2090696))) (q (q (w 0x8a41964b4f869e 0x2d4e027828c96a3 0x53a5aac2d507d9 0x36c1864b57813a) (w 0x2d6e06c830c96b3 0x26aa5aec35d1355 0x1a6402d4b5f86b6 0x1a3634686ae8d33)) (q (w 0x1602355c7510d55 0x1afc02d4b618336 0x1aa161c2c30d7f 0x295a5b1c2d10592) (w 0x190c1904b658376 0x38c2754b6781d6 0xc0431684be96d3 0x1b16362870b16d7))))))) (q (q (q (q (q (q (w 0x1a025b6c1f314bd 0x12fa5b7c0e701ca 0x2bec22c4b718c4a 0x14d425f4b738846) (w 0x2dde020844096eb 0x9425bcc0c9001d 0x454180802f03d2 0x2df6060811496f7)) (q (w 0x25b25bfc72d0b01 0xe544654b8193da 0x151c22c4b8392da 0xe0c4574b858ab2) (w 0x134431a8310970f 0x23cc4938b849713 0x201c4ba8668970b 0x25d647989270702))) (q (q (w 0x2942343c6870ebd 0x1d7e198832f0552 0x1352528c39f109d 0x20aa5c5c54f0a02) (w 0x15142954b8d8bbe 0x2e461c98870971f 0x23cc493898f0cd1 0x1cc43aa8646931f)) (q (w 0x17944b346ad8d5a 0xc8a5cac82b1727 0x14343244b9785b6 0x277619e89dc9733) (w 0x21c25cdc2eb0621 0xe844b64b9d969e 0x2e861d08806973f 0x232a381c7030899)))) (q (q (q (w 0xd2c1894ba38736 0x1354256851a974b 0xaec4b34ba789a6 0x2eae4e284be9753) (w 0x48e04281230089 0xc4a5d6c2cd07d1 0xcfc52a4baf86a6 0x199c2928b0e94ab)) (q (w 0x1c5a587c3ff0cd2 0x1c5e2be86898d12 0x12f25d8c5970c6d 0x1d243494bb3944e) (w 0x2ed607281108d27 0x4425dbc04104b1 0x19ec0014bb981d6 0x6d40bb467b8eb2))) (q (q (w 0x15ac26c4bbb8092 0xfc12c44a98952 0x2efe0a08170977b 0xa1a5e0c26703cd) (w 0x2f160fc8bc384ce 0x13925e3c4a3164d 0xf343394bc981c6 0x2f363c1806a9797)) (q (w 0x158a5e7c2290665 0x16f22b1c56908a6 0x157a2b4c2270c1e 0x13725e8c45108ae) (w 0x2f5620d8bd38946 0x203a5ebc6250979 0x2f6e1de8bd98712 0x1d2a5eec03b0121))))) (q (q (q (q (w 0x2a443394bdf8e26 0x162a5f1c49b17c3 0xf540354be58936 0x18d41984be787a6) (w 0xb4c5264be989ca 0x2fae4e387c2949b 0x1e3a5f6c5e51189 0x22225f7c7730bd2)) (q (w 0xea45894bf18c7a 0x2f8e5f1858a9627 0x2fce1e083bf00d5 0x2fd623784690875) (w 0x2dce287842316e6 0x157c5fbc52509c5 0x2fd627e842317ea 0x2fe60db81c50ac5))) (q (q (w 0xcbc19680f71511 0x2fee25184be9513 0x2fd255dcabb1185 0x164c2d34b7396e6) (w 0x81c53745a7840e 0x23142eb88c117eb 0x22f425184bd0806 0x14b425d865d16e6)) (q (w 0xe7c41988b91166 0x1d343b0870b1576 0x2aee43a863d0c8e 0x198c5b9c5ed0b59) (w 0x189420188c117fb 0x12fc26181e90b3a 0x2aec3e180c114be 0x1d843b186c90e16)))) (q (q (q (w 0x1d5c3a687510dda 0x18f429686470e9e 0x18943314abb90ea 0x128c5d9864697ff) (w 0x30064d486469767 0x2042601c42309c5 0x2aee55d8c0597da 0xfb2603c0e30645)) (q (w 0x3026548806b0592 0x2f8a605c35707e1 0x64c1f64be389ea 0x225c4e887e8981b) (w 0x303e1de83ec912f 0x159a20cc3fb0831 0x304604884770092 0x304e3da8a57115d))) (q (q (w 0x220a60ac04902d9 0x157a60bc63b0c7a 0xdda60cc44f08aa 0x307653f8c1b8a4e) (w 0xa2a60fc41b087d 0x11dc0b68c21956e 0x2f442b18c1d0abe 0x11d42af4c239832)) (q (w 0x308e5e88c1d1846 0x58c0078a7f15a5 0x2f442b18c230192 0x30961de884e95a7) (w 0x189414785ed0cc5 0x5ac36284bf03d2 0x1d443b1852d015e 0x1d343b0870b0e9e)))))) (q (q (q (q (q (w 0x57c0d58a98984f 0x2a662b18c191846 0x17b42cf85ad1149 0x7a431284030cc6) (w 0x30455684bf0986 0x309c54c87c110e6 0x1d843b1870b0712 0x191c3a7874d0ea2)) (q (w 0x197425d85630a5a 0x30a62f6828e9847 0x6ec01f836307cd 0x309e61386469857) (w 0x30b632e84bb0ac6 0x305c44484fd1805 0x5b4616863d0c72 0x11a42af85250a4e))) (q (q (w 0xb4401e80490122 0x197425d856317f2 0x2a441c48c12985b 0x197425d8c19185f) (w 0x30ce1de87b49863 0x30b461883890f06 0x1a7639b869c9863 0xed61da86dd00b5)) (q (w 0x30c436ecbf907d9 0x1cde55d865d0976 0x99c13a8b7902d9 0x203a5bcc13d06f2) (w 0x30de4548c358bca 0x2f442b1806b16f2 0xe2432e84bb1832 0x1ea42f287729873)))) (q (q (q (w 0x1aa61ccc391877 0xb2461c4c3d96f2 0x30c46168737059a 0x197425d8abb17f2) (w 0x197425d86dc8e6f 0x30b62f288088dbb 0x3094616835707d5 0x1cdc42483891062)) (q (w 0x12ec1cf8abb17f2 0x260c4d747378cba 0x5b4293855f08ea 0x6ec1688049184e) (w 0x197425d856300c2 0x1e0c54888ae9307 0x30cc52b4c2d8712 0x12ec60c8983185a))) (q (q (w 0x11a42af4c2d8cba 0x309c0b680910a4e 0x6ec16880491856 0x12ec2b1864505fa) (w 0x175c3d14c2b8cba 0xac3d48a291863 0xd8c6118c39804e 0x30ac32282fd07ce)) (q (w 0xd8c1f54c3f985a 0xbf461f8c41859a 0x308a61fcc2d0c8a 0x30e461d4c23985a) (w 0x308e6168c2b1846 0xb341648c3b00d5 0x30ac61f81ab1846 0x12ec60c8563185a))))) (q (q (q (q (w 0x30742af4c238cba 0x17b40f485ad08de 0x1b1c331830112de 0x21cc39883bd0eca) (w 0x30425f83890e1e 0x18f45a0877f0f7e 0x308c311861f0c42 0x197425d8bd10a5a)) (q (w 0x17d437e844c8e1f 0x6c331859f0bde 0x12fc2618625094a 0x1d443b087630e16) (w 0x3043a7874d155a 0x21243dd863d1536 0x1c3c41a883b105e 0x2aec215852d0e6e))) (q (q (w 0x2fe45f2444d873e 0x120c2c5459f8a1e 0x1bf45488c128dfb 0x12ec2cf850f17f2) (w 0x159a387c3890cba 0x295a227c44f08aa 0x13a222ac3bd124e 0x1e4c22c45678846)) (q (w 0x150c38787378f1a 0xe24457470f8aa6 0x12ec2278c2e97cb 0x384096444f8cba) (w 0x113c0028029004e 0x2fe417e859f0e1e 0x386287865d0976 0x167e3c6879313a1)))) (q (q (q (w 0x1c3e1d083890fd1 0x2842070c0e10db9 0x225a508c029004e 0x1bf452b8c138712) (w 0x12ec5fc83e31422 0x2de2611c50f0cba 0x30ae0358b7991e6 0x30aa617c78d13a1)) (q (w 0x12ec5fc8c2f0ce6 0xb440a88c230cba 0x54460980e10592 0x12ec5fc850f0dfa) (w 0x284422746fd8cba 0x19cc5d0444f87c6 0x38416886fd089e 0x1dfc43f8be281c3))) (q (q (w 0x113e31e8c171682 0x1bf641e883713a1 0x1bf4508c3a10fc5 0xfc60840e181c2) (w 0x295c4bf46fd8936 0x2f8e2a181bf0dfa 0x100c48784f50875 0x1c2c25f84c30946)) (q (w 0x304323874d0ec2 0x304624184850f9a 0x25fc609ca9117c9 0x197437e8c1117c6) (w 0x6fc2a1852d0976 0x246c2f288188dfb 0x18402f83dc97c7 0x1bf41b183f09823)))))))) (q (q (q (q (q (q (q (w 0x167c0df864505fa 0x5b400580de8b3f 0x4f41bc827513a2 0xb240df806b14ae) (w 0x304c1f546fd85a2 0x6fc25d82fd0dfa 0x30bc1668be305a2 0x167c166836317c6)) (q (w 0x27422cfc64505fa 0x1ff25f1c87910fe 0x198c2f685f30b5a 0x130c0f486250806) (w 0x1d8c38586c5097e 0x20043a887610182 0xe843a7874d0f6e 0x14b42cf8c138c8e))) (q (q (w 0xe840df87e68b3f 0x304a227c63d089e 0x167c41b883d13a2 0x2aec22680e1089e) (w 0x1ad2070c39f0a5a 0x694226c6970eb2 0x19dc46541a580b6 0x167e2f188c4889f)) (q (w 0x7a4312840317f9 0x167e2cf88b48cef 0x260c52b4abb81c2 0x260e32e84bb1832) (w 0x11d400782670515 0x1242af816d0282 0x2f444c18ad3183a 0x12ec2b18c2717f2)))) (q (q (q (w 0x30cc1f64ad38cba 0x2b4c25d865d17f2 0x2f140074ad39576 0xf9c0b683630282) (w 0x260c54c81bb0092 0x309c5e8864505fa 0x2ff632e84bb0ac6 0x2dd425184e90f35)) (q (w 0xb43cf876b0182 0x2b4c28e8bfd0052 0x1c2c55d84bb0c8a 0x384323874d0ec2) (w 0x2f444c18c3c95a7 0xb4416485631832 0x2fbc32e84bb17f2 0x6ac1f54983859a))) (q (q (w 0x2fbc16882c900d6 0xb344c18c2d06c6 0x158c32282fd15a6 0x2aec32e84bb1832) (w 0x113402d498381c2 0x22642f188a8889b 0x3841c4898315a7 0x21ec2f1888a9307)) (q (w 0x260e4c1863d01c2 0x5a60dd81691531 0x20c441983bd0db9 0x28b236ec39f0712) (w 0x17a44044a998bc6 0x294436e8a9917df 0x130a36ec39f1072 0x2ab433bcb750cee))))) (q (q (q (q (w 0x1c2c36e87bb0182 0x1d443b088450ec6 0x2a6c3a7874d0bba 0x20bc42188390c7a) (w 0x3841cf852d1306 0x249c47989d08dbb 0x197425d8bf9181e 0x1ac52b8b789307)) (q (w 0xb2432e84bb17f2 0x290c4c1892705a2 0x294652188069307 0x1dba4c1c3a11306) (w 0x260c3c6879313a2 0x227444b478d8742 0x2aec36e878d0f27 0x27423c6c3890742))) (q (q (w 0x1f9a44bc8f7119e 0x260e5f188f78742 0x2a664e885e311cd 0x10143318b73122d) (w 0x130c0f486250806 0x1f3406086c5097e 0x1d843b1870b1532 0x191c3a7874d0ea2)) (q (w 0x225e44b863d0a5a 0x100c2028b730ff9 0x1b140f4870b0986 0x1894331852d0182) (w 0x3043b1870b097e 0x1edc3f887510ec2 0x191c1d0874f0e9a 0x38436e88970c7a)))) (q (q (q (w 0x1b744c1852d0f1a 0x1e36521896681c3 0x1b7244bc1df0c6d 0x38441e883713a2) (w 0xe7c0708a11073e 0x99c0a0800e81c3 0xf341ba86dd86ee 0x3a48bc2f117a2)) (q (w 0x245c465498384ce 0x197425d80e10f0e 0x28461788adc922f 0x245c54cc3891125) (w 0x18845d58300922f 0x1d843a686470c46 0x5a41f646c58d8a 0x5a632e84bb076e))) (q (q (w 0x2b72556c1f312a5 0xbc460c816905a2 0x1b1255dc65d0976 0x1ea455d4b798182) (w 0x2eae1e18be49577 0x2aec5e8c3891151 0x30d255dc0e1122e 0xfa45f1c33f0712)) (q (w 0x245c07081691756 0xedc19a41699576 0xac0148bab85e2 0x1ed41e1833297f3) (w 0xa40158bf917c6 0x2aec48b80e102d2 0x12ec60c8a1082d3 0xfaa5fcc2d10cba)))))) (q (q (q (q (q (w 0x2fcc5fc81ab17c6 0x197425d8c1900d6 0x1e0a5f1c2d10592 0xa401583891756) (w 0x245c55d816917c6 0x22e44e8416981c2 0x22ba48bc1691166 0xfc24e8c3b70786)) (q (w 0xe244e84abb8682 0x22745e649d192fe 0x1ed44938bf29757 0xb441f58bcd8786) (w 0x22ba5f1c1bf13a2 0x12ec17e86fd0ce6 0xb445e68be30682 0x13a237ecc2f13a2))) (q (q (w 0x19d437e4be381f6 0xe244e882d1179a 0x5a60708169122e 0x5a433ac3a10fd5) (w 0xa401583348dfb 0x11d423b828a922f 0x2fe65218ba093a3 0x1c3a080c101065d)) (q (w 0x5a60b486fd17f2 0x20cc37ec9c7109d 0x3861cf80e102d2 0x11620b4cac11195) (w 0x5c40bb8145009e 0x5cc1b8828697f3 0x2ff4024816897fb 0x30660da81689827)))) (q (q (q (w 0x2bc611c1e914bd 0x5a40248bbb17fa 0x2a6c3ab86ed0d92 0x30643c388b901c2) (w 0x5a654c87871172 0x21d22c2c49b0b09 0x29fc1bd416982d2 0x6240c6817304ea)) (q (w 0x309e2ff84589833 0x3012615c5e51021 0x306660c806b059e 0xa7c3c388b91166) (w 0x5a60b480e11532 0x2b2616c4030979 0x4f406480f1096e 0x29fc035800f08b2))) (q (q (w 0xa2458f826504ce 0x2fe60578bf8985f 0x30be1478049185d 0x297c00781e91785) (w 0x1245dd80af0192 0x5cc55b82869787 0x30ce53f8374956f 0x30bc55b8c3584fa)) (q (w 0x3844c38bc2956f 0x261e31e87871166 0x1bb43648bf90601 0x2adc0f486470eae) (w 0x22e445980e1130e 0x261e16d863d0f0e 0x2eec14580c91305 0x30840b949838092))))) (q (q (q (q (w 0x2adc13c8c32956f 0x2b7a4c1cc2f1306 0x2ade064800f14fe 0x18cc40885691185) (w 0xdd446585df0b8a 0x5041438b051182 0x1ac132837902ba 0x22cc4c381b50352)) (q (w 0x261e54c87871172 0x38455bcab702ed 0x30ca5e1c7871166 0xb1c6024bf984ea) (w 0x2f0c04581a900d6 0x22e43c3898717f2 0x1da43a049879166 0x5a44c38a988e83))) (q (q (w 0x7a4609416990ea 0x1d5c37686c914be 0x1e1c45c80e10c8e 0x261e3e180c10c7a) (w 0x84411d8b7b1021 0x1b2418f8b7d14be 0x1da437686cb0d5e 0xb6c31e874b0eae)) (q (w 0x261c0c98a9b0182 0x3062357c3a90f86 0x22cc07086af053e 0xdda357c7871172) (w 0x3c53f86cb8282 0x37a4c3c28904ce 0x29fe0bb81730282 0x22fc29a8bff16e9)))) (q (q (q (w 0xa1c53f82651302 0x7a44c385ed186a 0x1d8c364870b14be 0x1d343a886ed0ec2) (w 0xbf4323874f0eae 0x22e445980e10976 0x1f0c060863d0f0e 0x1d46167806a8e9f)) (q (w 0x20425bdc2fd14fd 0x309c16388c103e6 0xde40c2814500d6 0x1e1c45c88b304ee) (w 0x16b44604bc38116 0x14d426184030bae 0xa341328981117e 0x297c0f488c51786))) (q (q (w 0x1bb43b086c90e16 0x18f432387570e9a 0x22e43c38bf90182 0x1d3c5fc8b7b1166) (w 0x22cc07084bb0d5e 0xd8454c87c30f0e 0x21d432282fd02d2 0x30d455b41698cea)) (q (w 0x2afc0b446af9306 0x22cc07086af0e9f 0x1abe33a87871172 0x1e1c45c81b515b9) (w 0x1abc0b4867505e2 0x16e419a46af9532 0x260e0248a7e8b73 0x2a641e483cb00d6))))))) (q (q (q (q (q (q (w 0x22e407084bb05fa 0x2afe35781690f0e 0x2dee4c38c3514fd 0x9e422c814506e5) (w 0xbc45bd8a7f009e 0x29fe07f832e86e7 0x1fac55f83731531 0x38425d82fd0742)) (q (w 0x5a43c388b91166 0x1d3c54c43738d5e 0x30d436e82868e9f 0x22cc5bc81e9130e) (w 0x1fac3a782f10f0e 0x5a435787c30742 0x22fc0de8adc8d5f 0x22e417886af0a6a))) (q (q (w 0x1fac1b981690f0e 0x79a1b9ca990742 0x2fe455b46af8b2a 0xdcc07088b30e9e) (w 0x12ec17e80df0f0e 0x2fe40b9814102ee 0x1d3c070878706e6 0x1b7633a8a991166)) (q (w 0x22e41c48a111125 0x1b7404581690f0e 0x22c529416986e6 0x5a60b4867486e7) (w 0x208233ac5350d89 0x209458286c58bae 0x179444546dd9026 0x177c58289528e9f)))) (q (q (q (w 0x2ff436e85e511ce 0x2eec0648c0b0092 0x179445446dd94ae 0x294e5ed8389130f) (w 0x294a36bc7690dad 0x18402f83dd1816 0x1b745f243dd8dba 0x5a407083dd1522)) (q (w 0x14d4343866287bb 0x1b7609280908d0f 0x177c529c5e512a5 0x5a41ee83ec9533) (w 0x2ade01d8ae087bb 0xf760b48abb07b9 0x227255dcac307d9 0x5a41ee8abb0712))) (q (q (w 0xfb44c18a5687bb 0x5a407084bb05fa 0x27406f498387ba 0x5cc55fc1771577) (w 0xbf45f28a910092 0x19f40014ac38976 0x38456183ec8cfb 0x260e4c183dd02d2)) (q (w 0x5040b8809b09d5 0x17b41448267001e 0x18942518687121e 0x12144698b750942) (w 0x191c3a687610e16 0x1624489470b83d2 0x1bb43648a5f0e16 0x191c1c48757113a))))) (q (q (q (q (w 0x21fc3e6863d0182 0xf7407089830906 0x1b262f2894887bb 0x260c2438a5d124d) (w 0x2e821eec16907ba 0x5a60b483dd181e 0x2dda34ec69d00b5 0x3ac26d470b8846)) (q (w 0x108c2dd47cd8946 0x243e1e183ee91a7 0x5a61ee81690e1d 0x2c321eec02913a9) (w 0x9c091491382c6 0x260e153826a8247 0x41a023c027008d 0xff421341078052))) (q (q (w 0x10961fe8424884f 0x1662214c3fd0851 0x10044cd45998802 0x185624386149337) (w 0x105a308c4870c21 0xffc25c441787f6 0x8de01582368973 0x184a118c02b0461)) (q (w 0xac1194613890e 0x8d601582348467 0x4224dbc2a3136d 0xa408141098052) (w 0x42e014810a8207 0x1272082c0290209 0x120c24f449d8906 0x11601380448907)))) (q (q (q (w 0x1052021c0270085 0xbb4538441587f6 0xa8624382a0893f 0x108220fc025083d) (w 0x7c01c4421804a 0x15be23f856e8073 0x102a2b8c47f0ae1 0x11ec249440b87ea)) (q (w 0x87e011821e8927 0x29e24eac0411415 0xbc41954a0b85da 0x29761788ad08657) (w 0x2e3a538c4fb0399 0xd6c5104a79895e 0x2b46178832e9587 0x26fa55bc357156d))) (q (q (w 0x100450b49bf803e 0x1a60348aa8942f 0x25ca554c48715d9 0x1fbc4c949738c86) (w 0x2b760108b6e9327 0x3072544c3451511 0x1a0c0014ae188ae 0x1a0e34d805a8007)) (q (w 0x16a34bc69700b5 0x1a8c03d405b8d3e 0x17ae39a85ea80f7 0x18ba34dc7430c5d) (w 0x1d14317469f8e8e 0x17ae3b485ea8c5f 0x1bea351c73f0e79 0x1cc438c46fb8e62)))))) (q (q (q (q (q (w 0x1a6e3b0869a8e33 0x1c7203dc6ed00f5 0x1d6435b46ed8eb2 0x1a5e3ac86968d6f) (w 0x19f2378c75b0de1 0x1d6c37f467d8eb6 0x1bde3a486f68dff 0x16a35cc7490d71)) (q (w 0x1b7c34a405b8e4a 0xe36f80028d2b 0x3a200c401001d 0x114400743fb87f6) (w 0xffe1ff800e88a3 0x3a1f9c3f3001d 0x115c00743fd87fa 0x1b7e3c4800e88af))) (q (q (w 0x3a38ec8d1001d 0x20dc0074725919e 0x1cd6409800e8e63 0x3a39ec8f3001d) (w 0x1fbc007473f91c2 0x1d16471800e8e87 0x3a3a3c8db001d 0x22cc007474990b2)) (q (w 0x1d6e43c800e8eb3 0x3a3b0c8eb001d 0x23bc00747698f8e 0x1f1e46e800e8f13) (w 0x1162007c8e7001d 0x3422c400b8016 0x107e1fb841e801b 0x107a1fbc3f70841)))) (q (q (q (w 0x11f41fb441f88fa 0x1086242842687ef 0x10a2212c4850849 0xac4db4427890a) (w 0xfce3c583f28853 0x1b7a1fec02d07f9 0x1e4438e4459803a 0x1b7e3c78724890b)) (q (w 0x1cd238ec7770e61 0x1ed439e47258ee6 0x1cd63d1873e8e63 0x1d1239ec76f0e85) (w 0x1e6c3a3473f8f4a 0x1d163cb88d68e87 0x1d623a3c77b0e91 0x1dfc3ad47498f0e))) (q (q (w 0x1d6e3d687608eb3 0x1e223b0c76b0ed1 0x1e7c3e347698f62 0x3e3d4800e8edf) (w 0x1a23c4c6430f99 0x1fd44c9406980c6 0x1e3e1fd84d28f17 0x115a3cbc00b0e89)) (q (w 0xbe41bd47c78292 0xc823e6c4570f8e 0x18d426947ef85b6 0x1f3417b837a9027) (w 0x4f41bc47cd8a4e 0x209241bca5700d6 0x21e641088598be6 0x20da459c2f91429))))) (q (q (q (q (w 0xdd2467c2c905a2 0xde2468c2f1079a 0xdda46bc13d0796 0x11c426948db8f8e) (w 0x11cc26948dd88ea 0x238e0a28b1091c3 0x239e17c82f708ad 0x2c2a475c9850d99)) (q (w 0x3dc56848ef859a 0xd041f38b6311e7 0xb3c1284993876e 0x3dc1e4806b0076) (w 0x7e41108331065a 0x49412949b785e2 0x1241434ad184aa 0x62c051810a95db))) (q (q (w 0x25142ef881e960b 0xb5602f82d49617 0x2c361c083971061 0x16a42d284710829) (w 0x1fa25bbc59316df 0x2c3658687e306fe 0xfde23e86a107ed 0x1a86462834f10d5)) (q (w 0x232a5bdc6ab16fd 0x1c6426e4b7f869e 0xd3c3264b8f8da6 0x2f0e33488ac9743) (w 0x2b725edc4070985 0x2c3ad4bf98426 0x19a44024bfd801a 0x304e5e1838b17ff)))) (q (q (q (w 0x1e5a5fcc21517f1 0x2c39e4797801a 0xe045ff4c19801a 0x340058a1297ff) (w 0x3086211843c983b 0x200a5e1cbff1785 0xe044564bff8702 0x1c72617c805184f)) (q (w 0x27e2619c00b001a 0x33c1864c358916 0x30ee3b78c3985de 0x6841f082bf12c9) (w 0x267c37083ab0fba 0x1240278482987b 0x444057858902ee 0x250448280eb006e))) (q (q (w 0x30f44a684f70a1a 0x30f63ee86d31632 0x30fe48285e712c9 0x30f45b3894109f6) (w 0xeac17187dd0c92 0x310e27d8648987b 0x30f4622c3811009 0x30f41bf884c987b)) (q (w 0x22b261ec669115a 0x33c3ad4c4786fa 0x5dc142866c9893 0x2f0c24f8c490626) (w 0x21b418a83df06ca 0x212a5e1cc3d12d2 0x30f44558bc306fe 0x2f0e61e88ab06fa))))))))) (q (q (q (q (q (q (q (q (w 0x30f6006800b0e91 0x312e006800b0e8d 0x161a253c4a7097d 0x67c08a4c4d89ee) (w 0xb445494c4f806a 0x14a45004a9387e2 0x33c3b4814f05da 0x2134609817702e6)) (q (w 0x2a441e382d10102 0x1ec449183f107d6 0x2324437834f12da 0x304e2f389049403) (w 0x12fa628c64909f6 0x3ac629c7891676 0x1c6462889410946 0x1b3436989911632))) (q (q (w 0x31444a04c558182 0x31564f58c5516ce 0x1c4c58c868b18a5 0x3ac25186c30d8e) (w 0x24cc1718c5498a7 0x315645689650fba 0x1bde34186f7083d 0xec410b8037006a)) (q (w 0xc8c26e81110766 0x267c3898b1916ce 0x190c17186c30d8e 0x1bb435a4c5781d6) (w 0xd40be81a70ade 0x44408787890a42 0x264458c8719097e 0x3ac25186cd0da6)))) (q (q (q (w 0x143421285be82fb 0x85c4af86490b26 0x255c0be83230422 0x315c180838703e6) (w 0x250432184a301d6 0x25b462a894d189a 0x25a41718a010182 0x24843ee88ad0f62)) (q (w 0x2f0c33489330f5e 0x280627d86508d6b 0x16ec2df82ab0c29 0xcf4174830a9787) (w 0x315600480dc989b 0x18da62cc5930b49 0x14dc25f40a7814e 0x33c3a44c5b8176))) (q (q (w 0x317e38986a698bb 0x21fc006800b0eb1 0x6840cc87fa90ff 0x318e04d810498c3) (w 0x31961968331031e 0x17ec42fc85f1895 0x1aa44c88b369897 0x2d1e05d8537168e)) (q (w 0x319e010801f0221 0x192a45cc8b91879 0xf045b14c3d8686 0xd0c634c3f107d6) (w 0x31b6339893498d7 0x17c16b4c6f8752 0x103c2d14c7180ce 0x129429784be98e7))))) (q (q (q (q (w 0x31de4e3896a98eb 0xea41f34c79911a 0x31f64e3896c98f7 0x232263fc67312d9) (w 0x21bc63e8c8186fa 0x1da263ec88f115a 0x20140ff8c83819e 0xe04626830d109a)) (q (w 0x3216174833d06fe 0xcf44b683c307d5 0x321c64288c8990f 0x25a444788ad18fa) (w 0x1c9235ac6b50cd2 0x206640c800d0016 0x1ad463ec6691051 0x69e22681a68d6b))) (q (q (w 0x11362528521097d 0x12960ca8181021d 0x148615e819d07c1 0x321e4278a2512b1) (w 0x32261fc83f50981 0x13020aac155097d 0x15fa231c4bf08c6 0x18da645c47b08fe)) (q (w 0x254a646c3ff0802 0x11742614c8f8bfa 0xba41b24c9188be 0xc32649c3110626) (w 0x44a64ac2e9066e 0x251264bc021003e 0x1c0264cc8430416 0x19f433f86990c1a)))) (q (q (q (w 0x326e06787608c1b 0x2c7e0ff8b1f0019 0xc2a64ec0cf1425 0x214264fc2e9066e) (w 0x2041f84ca18c7a 0x329631d8ae89947 0x3a653c4f50b0d 0x32a648d800d0016)) (q (w 0x18046544cab8bf6 0x1e5e4858796995b 0x1da2485c9c71101 0x248e491800d0016) (w 0xc82657c3c3065d 0x1bb42b843b38766 0x16542d546ed8dde 0x32ce2ca84009963))) (q (q (w 0x32d618f8bf90641 0x19a465bc5e512c9 0x12cc31b46b58d6a 0x203c1be880a9973) (w 0x18f44e3880c9977 0x1ad635a8c7c997b 0x245446f87a113f1 0x198459885aa91bf)) (q (w 0xfd425e4c7d8bda 0xbbc3ac4cbf87f2 0x11ec23f857a9983 0x14ec2fa86629987) (w 0x331625086368a77 0x331e3fd80cf0edd 0x65e0cb80e70225 0x332617782ed001d)))))) (q (q (q (q (q (w 0x254c1058ccb8622 0xe2442a4ccd9092 0xbbc3b04ccf8706 0x334e105830a99a3) (w 0x335617782ed1425 0x8b42de4cd78616 0x1fb44fc4cd98b2e 0x2fc33f4cdb8eda)) (q (w 0x337e067848499bb 0xeca670c3831189 0x2c721d9c2e301ce 0x2c544ad4b1d85c6) (w 0x1d12671c901127a 0xe0c45d4ce5819e 0x33a619b8c6899cf 0x15f2675c17b0641))) (q (q (w 0x5da0bcc1790302 0x2c5444c41818092 0xb444dd4ced914a 0x33c61058c5899df) (w 0x160425e845d0925 0x256a679c1a10a6a 0x3382678c95319e2 0x33c0bb4ce18bca)) (q (w 0x338667086b499eb 0x18843b1870d0979 0x33de29a86870cc6 0x3427a842315f5) (w 0x33c51e83fb127a 0xe3c4008ccd015e 0x191c4a4874d1322 0x222c201863d19ee)))) (q (q (q (w 0x33a42d485ed0bfe 0x1964138820b19e2 0x164c480891b0f52 0x212248dc95312b6) (w 0x17a42ef891b071a 0x1ad467085e50ba6 0x130a48dc5e5125e 0x21aa666c7630e1a)) (q (w 0x246c2f28ce18712 0xbbc31b46b58d6a 0x1ad4454491b896e 0x2bc26046b58bca) (w 0xc340ff8c5c99d3 0x317619e82e9189a 0x33de248819f1519 0x33e617782ed0eb5))) (q (q (w 0x333629a8ccd0cc5 0x1c7267dc0cf0621 0x1c7267ec7e31872 0xc4c17782ed0416) (w 0x28246694cff861a 0x1c643694a098416 0x13044e481109a03 0x341627b86489a07)) (q (w 0x16ec683c2ab0461 0xbbc1864d098b7e 0x7fc5098c9d1a17 0x214c41887e919ae) (w 0x34361ca83990736 0x2cba687c6ab0e59 0x2a4a5bdc48f16f6 0x1c5c3c44d11869e))))) (q (q (q (q (w 0x195432b87028e2f 0xb9c33e4d138cc6 0xcec1984d1585ca 0x8bc57b4d1785d2) (w 0xd045f9832d065e 0x346629f858695ef 0x40a68dc0a50215 0x28c459b4d1d830e)) (q (w 0x2c645e4810e9463 0x347e1c988c89793 0x2a2a543ca870601 0x8145844a8b85e2) (w 0x348e1a1864c9a43 0x9aa692c3c70ce5 0x34043c44d2783ba 0xbe43654d0196ce))) (q (q (w 0x2b7e17b8ade8d97 0x2a1a694c6cb0ed2 0xc02543c013002a 0x6c5934d2b83ee) (w 0x1aa44c289910602 0x6e05e8a87022a 0x19c205ec2a31a4d 0xd4c6904d278556)) (q (w 0x34be10485a89a5b 0x1fac62ecc5d1065 0x224c1c78ccf071a 0x32141be886e9a63) (w 0x1b9e35186e6990b 0x214a686c3831a19 0x34d61ca8d338706 0x19a269bc50909a1)))) (q (q (q (w 0x8245d24d398a9a 0x34f62ab8c1c9a77 0x34f269fc635099d 0x168431b4d3d8a8a) (w 0x35062c985be8b43 0x138a6a1c89d1839 0x7ec5094d4589e2 0x352615f88a89a8f)) (q (w 0x34f26a5c19b021d 0x317c0874d3d913a 0x34f43344d4d89b6 0x15442a08c1c9a7b) (w 0x184a6a7c669113a 0x3546339866f055a 0x19226a9c68b0da5 0x314c5b64d558a06))) (q (q (w 0x228444f8d578182 0x178444c8c430a0e 0xd3c3e0880f10a6 0x1924325835b06b2) (w 0x30f44398d4f1146 0x31642fe88309ab3 0x227a6adc1e903de 0x310c28388a118a6)) (q (w 0x357e2f388a89abb 0xc046ae8d619132 0x1f043248d4f1146 0x30f443982db06b6) (w 0x203c1a788531ab6 0x3564452864b06b2 0x227c2838d609ab3 0x203c4298d590182))))))) (q (q (q (q (q (q (w 0xd6c1ac834f0f82 0x1c526acc6490c96 0xd643254d5b9322 0x22a42e7880f1abb) (w 0x214a6accd59114e 0x27ec0884d61969e 0x13c43244d638646 0x164c5b688a49acb)) (q (w 0x84435485bf130a 0x359e16d8d630222 0x22742a4855d1839 0x22ba6b4c669183b) (w 0xb4c1f84d6b938e 0x28c26b7c1bb1adb 0x28c605d819b0a6e 0xf143094d71891e))) (q (q (w 0x192a6b9c6730cde 0x2a945fd4d7586b6 0x35e60d083e09aef 0x2a526bdcd690fd1) (w 0x269445288531456 0x35f66ac88930bb6 0x181c6bfc4750cd1 0x144c3244d818cce)) (q (w 0x36164e48b389b07 0x1f0407580bb18b6 0x310c45084a31b06 0x179c44c8d690fd2) (w 0x35f44398d4f1146 0x227a6a7cd591126 0x1fa269ecd4f1a7a 0x35644498d690726)))) (q (q (q (w 0x353c4d088529a9f 0x32d269ecd3d101e 0x22a26a7c62d0c42 0x124461a4d3d9a7a) (w 0x35662a284ce986b 0x35a601782b104a1 0x13326bec0d50619 0x81c62c4d87895a)) (q (w 0x362e25184d89b13 0x18724f1c9e30979 0x3622373c3e10dce 0x13ec2104d898bfa) (w 0x8141854d8d884e 0x27f64fe87ee9b1f 0x10526c8c48f0afd 0x16542d485a50bf6))) (q (q (w 0xbcc11683349b27 0x35ae6b588929b2b 0x365e69a833d1a19 0x3666174833d0619) (w 0x13626cdc3551441 0x27942bd4d9d8d12 0x12845ba49e58cc6 0x26e60cd89b89b3f)) (q (w 0x2dd26d0c20704a5 0x35aa6d1c4a30182 0x35ae69e88ad1b2e 0x27e26d2c3470c95) (w 0x15ea2b5c56d0ad6 0x7545b74d9d9b3a 0x194c2df8d090a16 0x176445446538b26))))) (q (q (q (q (w 0x17544538653114a 0x35ac3c184d7084a 0x2282329c2390856 0x194e3e08653166a) (w 0xd6c6d3cd351125 0x194c1aa8d3d115a 0xd7432546538f82 0x1f04329880f1b53)) (q (w 0x194c56188988ca7 0x366c69a4dab8f82 0x22643e08d3d115a 0x194e6d588930ca6) (w 0x36ae05980bf0cf9 0x36c4f74dad8222 0x36c631684dc9b5f 0x164c45285db1151))) (q (q (w 0x84410b88a70b7e 0x194c0758643064a 0x35e26d9cd6b10e6 0x1b845cc88a31a92) (w 0x22643298db3133e 0x14d42be4d499abe 0x310c4504db38342 0x357c44c8d491b6b)) (q (w 0x357c54288989a93 0x2f245fd88a09b6f 0x35e437186e91322 0x34f445681a10a6a) (w 0x367c6db889f0ca6 0x36dc44f8d3d115a 0x194c6bc86e31322 0x108c2e788a69b3f)))) (q (q (q (w 0x2fc6a789791142 0x1c4c3978cf71b3e 0x35e437086e9133e 0x34f445688951136) (w 0x22643298d6b10e6 0x227c6a4841b1abe 0x25e26cfc2bf1b6e 0x13ec38988a10946)) (q (w 0x228c6bc8d9f0dc2 0x35ac43982bf1732 0x106c6af88990ca6 0x35266db889f1a92) (w 0x36ac0188b3f16e9 0x2cfe31682e51a2a 0x198a6a4cd491151 0x33cc249862508c2))) (q (q (w 0x160436689ad1322 0x68429a86d30e5e 0x122c30c8d1288c3 0x26b4342870708c2) (w 0x1b4c39785810d9a 0x22a2230c1a10a6a 0x1b4c397846119ee 0x22b43c088951136)) (q (w 0x228c1d783ad1a7a 0x22644398d491732 0x11863298d6b1abe 0x1a3408980eb1b69) (w 0xd44548cf70e66 0x228c0d08d3d115a 0x357c44c88731732 0x102a679c6531ad6)))))) (q (q (q (q (q (w 0x344c25e80bf0be6 0x15c4245852318ea 0x26b43968db30b02 0x68435486ab1322) (w 0x2262291c7270a6a 0x2fea689cd5f1b6a 0x107c6d58bd31ab6 0x3ac19182170426)) (q (w 0x2cfc23085351a26 0x2e6445181a10d32 0x22b43298d5f1132 0x1a1437c88951a7a) (w 0x35241d783ad19e6 0x1e0444d8d6b10e6 0x100c4f18a8c88c3 0xbc22184410912))) (q (q (w 0x108c45485230226 0xc6c45088a709f6 0x118431086430c82 0x33cc34c86850de2) (w 0x1e0444a889b0a6a 0xebc1d68d3d115a 0x35245cc88a30342 0x35ac6af889910e6)) (q (w 0x2a1444f431b8ca6 0xc6e6af88990636 0x12d4081818f0ce5 0x16a21d6c4e309d2) (w 0x173c45443af83d2 0x368c6a9832288c3 0x12fa291c0eb05b6 0xb6c6b046f99362)))) (q (q (q (w 0x35ac439831b1126 0x26c611d81108f03 0x314c38883010d1a 0x3ac3218b750a46) (w 0x359a291c0c10946 0x2e6444c8425006e 0x1e0c06085231146 0x11844538d3d115a)) (q (w 0x3ac32184d70f02 0x35ac43986531a26 0x11846db889e88c3 0x854109868088c3) (w 0x224c2308d608a47 0x5ec5b3431b8636 0x3ac34686d50226 0xd641a98da688c3))) (q (q (w 0xc6c4078d3d115a 0x194e1ac83f08637 0x34d218dc31b0c95 0x2f823c0cd0d06a6) (w 0x13c42674a8d85a6 0xd4c5024b3f895a 0x344e09f852a99e7 0x34f6039806f0afd)) (q (w 0x302a6a4c42317c5 0x175c4544c0b836e 0x356e18d88ab1aa7 0x357e18d86471155) (w 0x214c1a5820919ad 0x22aa6b3c39f1ac3 0x234a569c31b15a6 0x35ae2c98b151a0e))))) (q (q (q (q (w 0x81464e8cd50621 0x228c27a81cc9b3f 0x38c07581a11142 0xbc0578111022a) (w 0x88c17682550622 0x79a0e6c2051b3e 0x32740e6822304ee 0xd4418888730f82)) (q (w 0x16946868cd50672 0x34d43f488310416 0x203c569839b0732 0x172c45385930bca) (w 0xc6c45585d7114a 0x1f045e38852839b 0x2c54020834b1142 0x227c1668a2904a6))) (q (q (w 0x1aa5e3c2071602 0x5a40248d9f8356 0x22ac44e87830e1e 0xa1c6b088930636) (w 0x2f1c113822304de 0xb342c985a90806 0x20c41038b01113e 0x179440788931ace)) (q (w 0x22942e588a715a6 0x73418d88ab0bae 0x26443ab868d1152 0x33b20e6cd5f0e9a) (w 0xc6c45585e30bae 0x3ac45088a90f07 0xd5c3e0833f10e6 0x303244ec2cd04a6)))) (q (q (q (w 0x227419081130752 0xbc43987c105b6 0x94c12a833f06ae 0x1d5c346874b133e) (w 0x227644982cd1abe 0x81c569cd531149 0x227618d88ab113a 0x35ea5e3c0f10255)) (q (w 0x2274606c831073a 0x2b4a44ec1cd115a 0x33b618d88ab0412 0x335e676834b19ad) (w 0x2276449889d10a6 0x164c2d285fd1819 0x6ac0dd8baa981b 0x20c41f3839d0fd2))) (q (q (w 0x303410382470492 0x29641d48d5b114a 0x8a44398cd710a6 0x267c44e8211044e) (w 0x7344568d5f0e96 0x261c45542479126 0x172c45442498636 0x9244078247114e)) (q (w 0x2282123c31b1156 0x327451e8223162a 0x227c66a8311015e 0x16a45808b0d0806) (w 0x178c44c820914ee 0x22ac2e588a70b26 0x362454a42498636 0x172c453824910a6)))))))) (q (q (q (q (q (q (q (w 0x30dc18d88ab1152 0x1d344c8831b1156 0x91c0e688ad1abe 0x73618d88ab15a6) (w 0x17943c18229101d 0x21cc454831b1156 0x18ec31e88a71142 0xc6c45581cd0c72)) (q (w 0x91e0dd8d9e839b 0x29aa124c1ed0cfd 0xf143384783868a 0x13cc274489d8c1e) (w 0x3dc19944e981f6 0xb2c5f9806b130f 0x198a535c35705a6 0x26c41914c0d96e2))) (q (q (w 0x30de243866e9363 0x2c39b82fb1919 0x12dc04e852a993b 0x32760068c9c99af) (w 0x1d0c1fe80291329 0xd34519499588ae 0x80c5234a3385de 0x2d2623c8b48948f)) (q (w 0x33b615282a903cd 0x264429a8c7d1819 0x31f6323874d135a 0x2ff2583c185160d) (w 0x15ea6a9c91f0bf6 0x1fd460c49e393c6 0x306617583768feb 0x164c0fe83fd0b7d)))) (q (q (q (w 0x2d0e17a8b429abf 0x1d4268fc3a11a3d 0x2e43e74751853e 0x21c12b4d618186) (w 0xbcc1fe4d7b84a6 0x369e29e8bfa9b3f 0x36ce179822d0661 0x36d606b850909a9)) (q (w 0x2cba082c18b0209 0x185c2f5418b8342 0x1c7c2b84617986a 0xbbc3a44db78cfa) (w 0x223a6ddc1df1b73 0xedc1f44dbd938e 0x9c01582589b7f 0xdec152826a9b83))) (q (q (w 0x133406983fa9b87 0xabc1234dc5899e 0xaec41f4dc787ce 0xaec4204dc99176) (w 0x11c420c4dcb917a 0x37360fd87588833 0x373e3f38c390616 0x374639a80cf0ff9)) (q (w 0x292a6e9c9830cf1 0x7ec3984a4b85da 0x375e5848d0c9bab 0x2ebc18681fb19a1) (w 0x96401f8bf299a3 0x4126e0cdc1065a 0xe3441641058146 0xe144264dd98712))))) (q (q (q (q (w 0xcc26eccdd910de 0xbcc5914ddb8452 0xbbc067830e9647 0x377e1c787ea9bbb) (w 0x3786014802b0661 0x1344267846f082d 0x37960a088b29bc7 0xcca6f3c9c7110d)) (q (w 0x19c26f4c0290056 0x184c3374deb8c26 0x37be25c86369bdb 0xfc41f483c5048d) (w 0x137438c862e9be3 0x1ef41ca87c28c5f 0x63c1964df38fba 0x1a2426f4df58662))) (q (q (w 0x37de0a081748d13 0x37e625a80ff09d5 0xfa41f582cb048d 0x8941e4832c9bf7) (w 0x11412b4dfd85e2 0x4040354d7b9af6 0xb4212410197e6 0x37fe2c98bc2884b)) (q (w 0x4024facde113e9 0x26cc2d441018c66 0x2fca4d9c58f0c52 0x37025f9cdfb1ade) (w 0x8a451d86330452 0xb4c16581009477 0x8a42118a3b0b7e 0xedc178832c8203)))) (q (q (q (w 0x37061148d409477 0x236a700c2f50eb5 0x52417c80091b86 0xee44bd837a91b7) (w 0x24c4256893e92f7 0x380e52587309b87 0x381e1a98e059872 0x25b2704c6e507c1)) (q (w 0x186c30b4e0b8712 0x3400587308c2f 0x152c0064e0d924e 0x265c0874e0f8a7e) (w 0x352e0758d4a932f 0x10a708c41109a1 0xe4442740438112 0x38564e48c5a9c27))) (q (q (w 0x25b270bc1dd0465 0xe541c88c87990e 0x386e0a087309c33 0xc6c4554e1d82e2) (w 0x108601684209157 0x3632213c02d084d 0xbac66a4d8d805a 0x247e48f8bfc99ab)) (q (w 0x212241ec83d1865 0x35464d4bfd991e 0x326e06d8ce49867 0x2122034c05f00d1) (w 0x941fb4ce5995a 0x32161c18c8487ef 0x33ea639c59318e5 0x365c6984cfb85de)))))) (q (q (q (q (q (w 0x359e1c68d669a63 0x1d7a533c4fd14cd 0xd144db475f9bc2 0x336e3f98cda936f) (w 0x4025f9c33f17e5 0x3145434101867e 0x353e1fc8d4e950f 0x15aa291c0230a45)) (q (w 0x11ec61a456b88fe 0x2f8661b8be0986b 0x185a240c4810c19 0x1446d460d88f6) (w 0x236e31d8bb28c2f 0x19924dbc007136d 0x5142954bb38a8a 0x44c4fd8324986f))) (q (q (w 0x165c0fc8bc093f7 0x17844ab4bc185ee 0x387e0ff87689b2f 0x30e4710ca4b0ed1) (w 0x38961af864a9c47 0x19fa713c341065d 0xf620f5c1f103d6 0x37d419681e7054a)) (q (w 0x38ae0a283769c53 0x38b64c889ad1819 0x38be0cf80350225 0xc42660c2ed1981) (w 0x14d42614e318406 0x38d60a281729c67 0x26f271bc14510fd 0x98c1434e398416)))) (q (q (q (w 0xc2c17687589c77 0x38fe25084be9c7b 0x291c720c5db110d 0x33046e7880d0eb2) (w 0x373e44581511872 0xdd2721c3b906f1 0x17ec43f4e45877a 0x30425f4e478cda)) (q (w 0x5cc0248c089c93 0x5144738ab09813 0x15142ab887e9563 0x3936175830c9c97) (w 0x5c40ba807f00a1 0x39466bf86669c9f 0x13fe27f85130849 0x7741158aed106d))) (q (q (w 0x15642664e5383aa 0x17844804e55881a 0x179c47f4e5792a6 0x202a72bce570bb6) (w 0x27fc5a94e59872a 0x99c17b841708e2 0x39762ac800c9cb7 0x2ac472d8e5f899a)) (q (w 0x104c0064e5b800e 0x1c5588e5b1cbe 0x397e46783da9cb7 0x208441285c31045) (w 0x17242ed895a9cc3 0x25442e789529cc7 0x397a730ce611cc6 0x39540064e5f853e))))) (q (q (q (q (w 0x396e0038ab11cb6 0x26f2731c5ff0019 0x11ac24e4e6583fe 0x39a6300800c9ccf) (w 0x1c558855b0cda 0xa2c73380909cd7 0xd7c1f28a570092 0x399413380070c96)) (q (w 0x2562733c04705ee 0x39be4b38e6d8b86 0x232c737839510d1 0x1c558800c9cdf) (w 0x16fc737896c9ce3 0x76c32484f1084a 0x1ac57681d50402 0x234446b83b70792))) (q (q (w 0x399413380071cce 0x32733ce6b05ee 0x39ce5e28e6f809e 0x399e0038ab11cce) (w 0x39ce0038ab11ce5 0x39be0038ab11cdd 0x20a473ac3951021 0x1b9a73cc80b1cef)) (q (w 0xe5445a46e7857e 0xe544624e7b90b6 0x2a0c3de4e7d90d6 0xb6c5b34e7f8342) (w 0x39ee73d89049d03 0x25344328395117d 0x2ac472e81769d07 0x1c73383731cde)))) (q (q (q (w 0x2ac472e81729d0b 0x17644104e5d800e 0x39fc1f04e879cae 0x39ee7438e7a9cff) (w 0x3ac0d0864313f9 0x1f64435888b118a 0x62c4804e899cf6 0x1aac73d88250fb2)) (q (w 0x396a73dce7f0dca 0x22f272dc4ad09e2 0x3a0a744c8bf1d12 0x3a140578e891cf6) (w 0x396c73582f71cca 0x99c46782b10752 0x63414f806b059e 0x399c73783731cba))) (q (q (w 0x396e0038ab11cc6 0x241c415818b0fbd 0x253c73f86e50d56 0x18c446e800c8317) (w 0xc9c0c581e7015e 0x396c468864b1196 0xbdc7328ab10502 0x233c15883a91cd6)) (q (w 0xa7c03582cf04ce 0x39bc1b98e5d031a 0x202a0c5ce67000e 0x21ac42d83278bce) (w 0x30fc4144e5b872a 0xbdc7328e5b187f 0xa7c03582cf1cd6 0x1c1b98e5d031a))))))) (q (q (q (q (q (q (w 0x230272dce6f1cce 0x39ee46288b50bb2 0x62c14682011cb6 0x1c7378e67119e) (w 0xafc4a4418b84ce 0x17fc5904e5b903e 0x62c56f4b218402 0x399e28586488317)) (q (w 0x202a741c5c910d1 0x62a742c86b057e 0x398c146418b9cce 0x35540c54e898402) (w 0x35562e788c28317 0x230a745c39510c9 0x2a140c54e8d872a 0x25942f289688317))) (q (q (w 0x25742eb89509d1f 0x39e47478e7d0b9e 0x39941b98e7316ca 0x39bc744818b05ee) (w 0x2d960038ab104ce 0x2ab64128aad10d5 0x99c730ce891cc1 0x39ce73780071562)) (q (w 0x63473987511789 0x1c4f68b651cba 0xb3c55347519cde 0x2b7a553c007178a) (w 0x391473a47518ea2 0x39ac41482671056 0x2d9617b8e651016 0x21d25e0c2231781)))) (q (q (q (w 0x176c4b24e5d872a 0x255a748c9571d1f 0x39144b54e938bbe 0x2a644368395118e) (w 0x2d9417b8e650316 0x39bc74487511782 0x3a560038ab104ce 0x3a544ab85df12d1)) (q (w 0x39ac3a88bc116ca 0x99c7378e890316 0x20920c5c0071562 0x13ec61047519532) (w 0x30862f3885a96cb 0x3a5647f85e71041 0x1c558855d0019 0x3a247484e978cd6))) (q (q (w 0x7e441480071562 0x3a5c7378267051a 0x25de25189769d2f 0x2a9a74cc47502e5) (w 0xbdc74888291566 0x39bc7448e971cd2 0x2ace0038ab104ce 0x39f274bcaa90b79)) (q (w 0x233c0ff8ab30bb6 0x99c737828b000e 0x3a6e1ad80de9cfb 0x1d8c4e7870d16d5) (w 0x30429a86630ece 0x91c1dc8ade8ecf 0x27442af4b6b800e 0x21940b4894a9d3b))))) (q (q (q (q (w 0xfc436e8a569d3f 0x39c423586dd87da 0x3a740bb80df0516 0x7fc5588ab30cba) (w 0x99c73788cf050e 0x2dac003818b0012 0x39142cb8e9696d7 0x99c00388cf1ca6)) (q (w 0x2a644b54e5385ee 0x3a762ed880a9d2f 0x99c4688aa919b1 0x39d45594aa985ee) (w 0x22ea66cce531782 0x14342224e7581c2 0x3a8e2ed88c49d43 0x39bc7448ea59182))) (q (q (w 0x394c0038ab104ce 0x39f41464cd999b2 0x336273ece6f04ce 0x3a5266ccab3072a) (w 0x25545d884b916ca 0x10645e080091532 0x99c4a981ff051a 0x2a644aa4e9585ee)) (q (w 0x1c5588e949d4f 0xa7416b8087011e 0x219c0ff828703ce 0x99c7378e8905ee) (w 0x165c0c580071562 0x3a5666c8e531782 0xa1c0f3829d05ad 0x2d942ec887a9d53)))) (q (q (q (w 0xbdc0048bb10972 0x3ab62ed8e949d57 0xc7619286230639 0x33b411a88d11055) (w 0xc9613382f703ce 0xc9619281ff1cb1 0xc7272cc0d50625 0x3a0c4334eaf933e)) (q (w 0x256c2e489529d07 0x35541ca8e829d63 0x99c7378e891566 0x397a6aac0071562) (w 0x31c41ba829f1bda 0xbdc6aa81ff050e 0x8e400382671cde 0x39bc7448eb0853f))) (q (q (w 0x1c14f8ab104ce 0x20440ed8324853f 0xc961338bc5050e 0x2a9c146813d1d31) (w 0xc941b98e7303f2 0x99c737829f15be 0xa7e7388ab3000e 0x2440bb812501bd)) (q (w 0x371c1578837048e 0x11ac4e8818b0012 0x7fc0ea8e710516 0x39bc00388cf050e) (w 0x1b7406f412584ce 0x49452b81bb02ee 0x274423581ff0c22 0x233c722828b050e)))))) (q (q (q (q (q (w 0x39bc17b8009053e 0x39c40c5800704ce 0x1c5588e60824b 0x99c09288d7154e) (w 0x3043ea41259cde 0x5fc087429f925a 0x209454c896282ff 0x4945e08ead055f)) (q (w 0x2ac41338e6f1d12 0x175c4134325800e 0xabc19288210c23 0x4945e08ab11d12) (w 0xc9600382671cde 0x49236ece950249 0x38b435448379d5a 0x252407585351672))) (q (q (w 0x24bc5b28ea1127a 0x2acc41b8e570fb2 0x3a240c584190bda 0x21c23580071562) (w 0x39c436e8e7d1d52 0x4942cb8bc11ca6 0xd541338e6f050e 0x2e6c05782f70616)) (q (w 0x222a41bc1ff064a 0x106455488371d56 0x1c5588e890316 0x39f4754808708d6) (w 0x2f047298e710dba 0x39bc14381250b2e 0x7fc19282f704ce 0x49436e8e531d46)))) (q (q (q (w 0x1b74756886a8dbb 0x205236ec12519b2 0x2ec425c8b650bb2 0x21c41082f70012) (w 0x106423588251d52 0x202c0ff8287051a 0x394c66c83250dba 0x39c409285971782)) (q (w 0x99c7378e890316 0xc9617b80071562 0x1aa20cc3531495 0x37ea36ecdf51bfa) (w 0x383241bcd6f14ae 0x19bc49348d79ca2 0x15240064487890e 0x27461a58a4a924f))) (q (q (w 0xc8a493c55d124d 0xc2a553c2e701ca 0x37464a4ab1869e 0x336606d8c94978b) (w 0x2e6a6aac2051749 0xcec1864dc78416 0x3cc1984ded85d2 0xba419d830e9cbf)) (q (w 0x8c60ee82309cc3 0x12f4571cae30cc5 0x2d62737c4050be6 0x12c41ff4e7185d6) (w 0x1c0273ec2031ce7 0x3546f641eb83d6 0x5560a981549d07 0x15f2744c0d91bd9))))) (q (q (q (q (w 0x2d6a0a9c15702a6 0x25ec1bb4157869a 0x3a560b0828c92f7 0x23ba74cc2cd02d1) (w 0xbc45954ea1836e 0x3aae201843e9657 0x2d32327c3470c9d 0x10145934ead85d2)) (q (w 0x3ace1ca89689d63 0x2c9c1808403075d 0x273c31086230182 0xebe3a689910eae) (w 0x108c75ac4ef1399 0x3ae617883309d6f 0x24ca75dc0ff0eb5 0x1fd259fc941167e))) (q (q (w 0x3af62ad85450aae 0x20142ac85471245 0x117c2bf4ebf9266 0x8fc089445f8afa) (w 0x200c2ad8968847f 0x272c1804ec19262 0x24e42fe88409397 0x3b1620884d49d87)) (q (w 0x24fc4818b1512a9 0x156c3f34ec792ba 0x2592764c88f1102 0xe4c3ff4ecb97fa) (w 0x3b3e1c987f89d9b 0x3b461c88a251095 0x19a42a88541123d 0x3b564e283009da7)))) (q (q (q (w 0x23f4363868b16e9 0x3042f08301120a 0x7ce0f986210c46 0x150c76bc4b3186d) (w 0x3b6e27789709db3 0x39224e5c9cb1665 0x188c0608ed50c42 0x2b8e5718b749667)) (q (w 0x105a76ecd5f1af5 0x247a76fc4cd14da 0x2ce2770c5450aae 0x2c6464ee38182) (w 0x306c7288ee5890e 0x19141be88ab0cd2 0x22ac178891715be 0x3832773c64506fa))) (q (q (w 0x201c774ce510a92 0x3b9c1e68eeb8cd2 0x19141be88ab0726 0x3b9c5e5884e9dcf) (w 0x19141c8837d1156 0x3bb61c388aa9dcf 0x19cc2a483cd0fd6 0x232c72886691172)) (q (w 0x15043fa4eef8c8a 0x19a47288a9d1de3 0xd0c7738eee9de7 0x3bbe39b8c8c9dcf) (w 0x3bd62438c1b0016 0x250c62185e7120d 0x20ac44889670c86 0x1fe462187f09def)))))))))) (q (q (q (q (w 0x1fec3fe8d570bc2 0x15243f087f70fce 0x32741c385410a8a 0x28ac77b8a431156) (w 0xd7c72886690c8a 0x121c08682fd1dce 0x27b459989349df3 0x213c0f7839d100e)) (q (w 0x290c334852d1056 0x43417e8ee706be 0x152464e4efb9df2 0x22ac1c283870fc6) (w 0x19a47288ef91df6 0x121c32282fd1dce 0x20141ca87ea9dcf 0x125c2224ef99a3e))) (q (q (w 0x3bee1ca8c3e892f 0x3b9c1a18bcb1705 0x22ac6988c809dfb 0xe7c4194c818c8a) (w 0x3202698ca811192 0x3bf677383431dfa 0x201c77fc6cb0e61 0x3c0656f896d0742)) (q (w 0x3c0e44786431281 0x3c163f386430ff1 0x3c1e24382471811 0x18da780c6731e01) (w 0x7a42c98aed06da 0x24d40f98b3312b2 0x5cc29685470a86 0x310c70681450966)))) (q (q (q (w 0x201c02489611286 0xe8403586410c86 0x20ac4b687b51122 0xeec1dc83e507c6) (w 0xd7c7738f01077a 0x121c08682fd1dfa 0x3bde77e8ef683e7 0x3c064068e411115)) (q (w 0x5ca77bc6731ded 0x11c0a0809108d2 0x250c7298c4308a2 0x190c403804912c2) (w 0x22441d08a570c82 0xf941f1896d0f6a 0x3b9c0f98ef7077a 0x43417e8efd06be))) (q (q (w 0x341424e41f3890e 0x310c02380911886 0x149c0a743e58092 0xf9252bc16d02ee) (w 0x1ec444e8247021a 0x2d5c78343e5890e 0x114c4d7847502ee 0xf1c548804907ca)) (q (w 0x22741238c7f07c6 0xd7c4b68f030f62 0x19044af810d05fa 0xe1c4028487111e) (w 0x19140f988ab0712 0xf9cefd1dce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(5,119860593524883),(6,119860593524899),(7,10872832112),(13,25692699171557228517990405),(28,9740205152083120300036),(33,114910240637065),(34,109961364504713),(35,109962438312073),(45,14942214005766452543494),(52,102816283893919),(61,130869171668525777130979336),(83,124256760553619),(94,11544125607),(112,8154023897059201384501),(128,571993285513613861330126971014),(129,819742003801809042),(130,117658147291287),(131,963870386017198226),(132,963870386419859607),(133,963870386419851410),(145,109961968525449),(146,8486430118245580431517),(169,1585320401456832533),(170,1531270608053346333),(171,959372835650158745),(180,3570132465858263811203232050970677),(188,1585320401322631191),(190,51675685662887813990250139063127580692),(191,10330460425648139870228),(192,8117346603139205333137),(197,7859240819739455676573),(203,10330613560679854186504),(210,1582186419313723367543556622385158),(211,1947304459941199242945950717706246),(216,8301962670360853946502),(228,1008911880453062808),(230,1523770),(245,17614096554156082120614530692296097798),(249,75262458345533041157775385),(271,10847144907794660253730),(280,819750801170038951),(281,1035923583082487970),(282,1035927981531660455),(283,1035927981531652258),(287,84626615338612293112111126),(291,7600927848764735201414),(292,982954919004746136508650536964),(335,8412670144302153113621),(336,1076457628526428294),(343,136354744041584),(353,1582186420220897410657437207363590),(362,797232803100295327),(397,16711630906),(398,1396149973036613654),(402,927844339186688157),(403,810740299487322164),(405,6899911046515867852950),(441,927846538478362758),(470,9408812373322172383384),(471,113949708125343501122969625),(473,11437512782895235981337),(474,193137991266184144307630505990),(494,100065961246871),(505,10872832067),(507,3763523139640452431888),(509,108312768168070),(510,13355991186),(511,116009349562502),(512,124805442584710),(517,11953940561512800755716),(522,116561924391109),(523,125358017413317),(524,136901345747107),(527,179227241021511),(528,15436677319),(530,14362935495),(531,15436792007),(532,126456052408487),(550,1531276106215890964),(551,130854770163776),(552,112710814679174),(554,869299743993495686),(555,120407396073606),(556,10872832007),(559,1585320401457225760),(560,130869429954477903000576008),(561,1531270608053706772),(576,153826074712310752356334116195437035700228),(577,114912656949392),(578,10872832079),(579,207),(585,12396716465226405969936),(587,7969916788280210366600),(590,123159329734856),(591,101167217877155),(594,10330604558978157584404),(595,1531274456545263635),(596,12618104424505784590406),(604,981902380739747986),(628,968391031162069145),(639,136903761911961),(656,11806208975237504245777),(657,1582191373794258791636246970105860),(669,14020088513050473832525),(689,1135030266232471708),(691,1040450275608436886),(692,1148544913740521641),(693,2150175607069896720337866078683142),(695,1576312652513886238),(696,1576312102422495262),(706,8302025743848065728657),(716,126459139874978),(719,109964048670784),(720,1031439776610664613),(723,8707903660212067082409),(732,77077544292515455434113174),(757,124826092376219787239112746),(774,37726371512884956802973384372658518878577282498566),(776,1116985074148745256),(777,16040902830),(778,17047609518),(779,120409074008211),(791,302093036513265115335368261654),(807,136903694672041),(809,1121502421899878560),(826,37783396411918896077242388),(827,7708157517829964115542581627363348),(829,14351864145614343290884),(830,14499438098204019703812),(831,14647012050793696116740),(832,1582191371073917402547305542893572),(833,14610172612439680614406),(834,15089787958356128956422),(835,37783433413511580186583125),(836,13023932792477858709526),(837,3514709),(838,3547417),(841,3252489),(842,3350793),(843,14351918195407746891782),(844,14462598659850004201478),(845,15385134061506068627506),(846,14794640053176776130566),(847,15938536383717355175986),(848,1121498019557539892),(849,3481969),(853,3449113),(854,18858582134),(855,8449410519962276364451),(856,3219739),(857,3547421),(858,544757697216952384430357291049),(859,3186983),(860,3252519),(863,11252865191024542220294),(866,1026913082138304552),(868,123153423269929),(869,104466155282579),(871,3449143),(874,3547447),(875,3383611),(878,4178639423544276851893519315501190),(879,109962035609672),(883,279807698323392388059248271392),(885,3547457),(886,1463722111738232862),(888,3219781),(891,252563344724350988826827685894),(892,102765483884312000228663378),(893,3514697),(894,106115154411564),(895,14499618272979467206722),(896,14610298737421724516418),(897,15053020595190753755202),(901,69823436044569111323549849),(902,3449173),(903,102265051390005),(905,3383639),(907,240188780772717486579109855257),(908,3514711),(910,94568872820780),(914,92369849565224),(919,3514721),(920,17046978706),(922,125355198398564),(923,14631403655),(926,89070912028700),(927,126454710026342),(928,15237560108916392214578),(929,117658617004118),(930,116559105376340),(931,98966919331892),(932,105563989098560),(935,100063678742569),(936,125355600846960),(940,100066430959670),(941,136350314676344),(943,62266468936229126761791632),(944,89070643593240),(947,309521886043776930732528926745),(948,138549337931900),(951,123156175143008),(960,1121498573139058753),(961,8523220013705361301640),(964,12617996332616766644249),(965,117108458356764),(966,12953542768),(967,66498779337624997000790150),(969,1013431424675954716),(971,119860996178004),(995,986391133604241542),(998,995415926722871430),(1015,11437512784544503603222),(1018,119860458913820),(1033,990909029164671124),(1036,119860459012136),(1051,62266800995640151115014278),(1054,119860459044908),(1068,756673464190672936),(1071,119860459110452),(1084,1026913082406707240),(1087,119860459126838),(1099,124258908168355),(1102,140203236270255),(1109,12483231802),(1113,7859155233203050152083),(1116,119860459208768),(1127,510089633756252594936701231238),(1128,140200283398314),(1129,1071983720075550921),(1131,17047724250),(1133,544986138285875268),(1134,1067470223769706644),(1135,564532698138107373520033136656),(1136,8117526774615312072845),(1137,986394433817075869),(1139,120409074065542),(1141,2548021),(1143,7121298991500185829529),(1145,7010605022307299877017),(1147,819740902477447221),(1157,1148534466164719670),(1159,9408708773487305949344),(1161,121506639339669),(1163,104465887019143),(1165,124259512262803),(1167,136354073247864),(1169,138553096503420),(1171,1139532215585366173),(1207,125356540370998),(1208,8449599696438547857609),(1209,103374594995273491332653087),(1210,139654955802683),(1211,103367511400512091415044121),(1212,12617964804669589348377),(1213,7121285483450284155034),(1214,136903694655657),(1215,1013416031782568093),(1216,8301962670360853979270),(1217,131403183644834),(1218,3416373),(1219,7010591510957521100953),(1220,139104060448981),(1221,2150158270771006118228631549427716),(1222,864796144299327633),(1223,17047724257),(1224,3416405),(1225,510089633756279616533794332806),(1226,120407396073558),(1227,1445673074249875476),(1228,1697892797807722528),(1229,126459139874981),(1230,1026915284316102803),(1231,3383607),(1232,16711590057),(1233,124259512238227),(1234,16711606453),(1235,869299193835290793),(1236,3088695),(1237,136903493353625),(1238,3416445),(1239,8707700969090300878988),(1240,51513264203524986388969750141889331220),(1241,12544817384603760893972),(1242,8301962680807086891142),(1243,62266579616690820777009305),(1244,12987070831177568067609),(1245,8707655931444088512657),(1246,959366238378950813),(1247,193140408490553001469529890820),(1248,16711868569),(1249,990910679572750483),(1250,2793781),(1251,17114341559),(1252,2793753),(1253,1967574486820059665611604044750868),(1254,118761685950662),(1255,3547445),(1256,106115020169379),(1257,124259512524978),(1258,8449514108801221181593),(1259,130857387729062),(1260,124259109585043),(1261,3449209),(1262,1121500773102297238),(1263,7010591510958326358163),(1264,117110337872019),(1265,29319919527918515348176964),(1266,37783433354953239219109968),(1267,136903493329049),(1268,1445708812874547232),(1269,2089023),(1270,16980287645),(1271,8302007727800892760212),(1272,125908175700131),(1273,1031443625975373988),(1274,64684320575458385446764690),(1275,138554371711148),(1276,2150158270771006118235229424582662),(1277,292172589650866774116155965448),(1278,292172589650934328110566522900),(1279,115460667646115),(1280,136903627710648),(1281,139102785282197),(1282,136903627808952),(1283,125907236061347),(1284,1031432079156879533),(1285,99517413482644),(1286,977391630326628438),(1287,833265447134494760),(1288,62266579616690819971547270),(1289,102265454215226),(1290,7859114700806403817619),(1291,69219378967641615043338374),(1292,954858789118541908),(1293,833258850064728128),(1294,977391630326628436),(1295,833258850064728116),(1296,136902688047257),(1297,8412530542063915925548),(1298,139103590645933),(1299,3088725),(1300,8449401514412490408072),(1301,16980418733),(1302,797230050293841964),(1303,7121258459103539544200),(1304,30528955996469640005132313),(1305,106115020038291),(1306,101167217713299),(1307,7859128224799693914259),(1308,12544222866020157857812),(1309,869297544769233062),(1310,1531271707766587412),(1311,990912329042010260),(1312,1121506820281933977),(1313,17114341563),(1314,125357278396474),(1315,125906430894243),(1316,1148524020402372762),(1317,101167217844387),(1318,7600927850414539522182),(1319,828762948092846230),(1320,106115422715932),(1321,125352446558249),(1322,869295345141883030),(1323,56220954281838906400981132),(1324,11437512784544503603238),(1325,7969898752437868626054),(1326,102816619552941),(1327,1387138925356941332),(1328,1031448573777617060),(1329,136903493492920),(1330,869294245496037512),(1331,8523364151435908800665),(1332,88521357598816),(1333,510089633608678640147733094534),(1334,16980222149),(1335,127008962543780),(1336,9187518998432269516950),(1337,7416487426324184358952),(1338,1139536614974136484),(1339,1139536614974202029),(1340,139102919499930),(1341,129757876101316),(1342,62266579594166224563601542),(1343,7932955736791659724947),(1344,138550008356917),(1345,1134990673343586328),(1346,16711852233),(1347,3136315816840481808389),(1348,510088726914318432774606946438),(1349,869297544769233046),(1350,9408767325229861380230),(1351,828759099802149000),(1352,9408767325230800699526),(1353,77076621928286872986189958),(1354,102266124640309),(1355,25233924183),(1356,15301812265),(1357,25233924151),(1358,16980385949),(1359,64382716206258897103798408),(1360,136902687924377),(1361,9408681751889541742742),(1362,2072669),(1363,11437512780695071825939),(1364,1040434330542121123),(1365,869299194036609193),(1366,1026919682362179621),(1367,842274297670262934),(1368,1121502422235496612),(1369,7600900826617349382268),(1370,55617081735402543207702664),(1371,58337054131054968615149713),(1372,27918278774),(1373,954862087452164245),(1374,25233924179),(1375,544757696995555425099757846668),(1376,9408767324131020636294),(1377,136902688120985),(1378,1950088878778253332),(1379,1535757713060167700),(1380,837769597792206901),(1381,8449437547608159887508),(1382,1135030262943187009),(1383,1135009369000779821),(1384,6494015113553259995285),(1385,125356808806458),(1386,129757741351075),(1387,1040449725517078678),(1388,1062975421309165769),(1389,842273747578904733),(1390,1582191373794443236556237485244420),(1391,104466155413667),(1392,995415926924337286),(1393,309521886043776934582967484436),(1394,9150611980239077974053),(1395,139653278539849),(1396,12618104422856248696854),(1397,1441187619047350281),(1398,6494033130150792765585),(1399,1040450275608535241),(1400,85770027982876),(1401,206718655995932),(1402,990912329042010308),(1403,571990564950823309456392192134),(1404,118761685827731),(1405,120411020517574),(1406,1013430875927609489),(1407,124259244089522),(1408,1040457422299799716),(1409,1139531116543770772),(1410,117659959255191),(1411,7600855791170697257094),(1412,102816686710948),(1413,1026943871618064480),(1414,102266125385793),(1415,16980271310),(1416,106115422937242),(1417,11437841569857289994281),(1418,1040457422434017446),(1419,7932928714643804045465),(1420,3514649),(1421,12483649703),(1422,11437512782895236112425),(1423,584373592600742293711931859101),(1424,8449626716386507464867),(1425,855785096552456355),(1426,455615133428830169469295992983),(1427,12544168821175362166809),(1428,544759510605645776477924524178),(1429,7932955738440927092889),(1430,139653412757623),(1431,10330505466592283009044),(1432,1531332181376016404),(1433,4390739467441392615449),(1434,136903627571353),(1435,12544240884268099248148),(1436,10330613566177009647636),(1437,84628386469267435451236372),(1438,8707858611020311666852),(1439,76171514105143635567362132),(1440,139650191532151),(1441,968375087236694163),(1442,12987016787981905764384),(1443,30528955996465789566951449),(1444,1031448573240443021),(1445,1031423832416952468),(1446,1031430429688086697),(1447,16711688373),(1448,8523251547150365376681),(1449,8707786535833684967581),(1450,58337681342874771747242128),(1452,959367887847833757),(1453,959367887847833753),(1454,136903493230745),(1455,136903493427353),(1456,12986944727638283100185),(1457,7600927850414807957638),(1458,75264155635161002522738824),(1459,11437373172956055093273),(1460,118211594469399),(1461,67707446826275146149683357),(1462,11363649243207575085076),(1463,1031448573710500004),(1464,1531291499445788692),(1465,125907236061293),(1466,12544348973407935283220),(1467,1040457422232682660),(1468,4464526443736230821913),(1469,279803768724151291762180300820),(1470,10330559516384881221640),(1471,1144051206966386752),(1472,139652272201852),(1473,139654889734197),(1474,139652809531549),(1475,139650460000321),(1476,7969952814327443783828),(1477,8301994210404001357972),(1478,139649252008037),(1479,11474406286437630132246),(1480,139650056855581),(1481,17046642729),(1482,17047027833),(1483,11437512780696078565398),(1484,16711950537),(1485,102816485245076),(1486,139654688415796),(1487,139654888595485),(1488,136903694753973),(1489,139650862653469),(1490,869294245227561108),(1491,614085967448973804700899147924),(1492,139642339205165),(1493,837765198806908986),(1494,869299194036592809),(1495,1121495824360308884),(1496,127007687327907),(1497,139104060399829),(1498,10330424393002091962376),(1499,7416419876731041923225),(1500,10330568524683177787400),(1501,8117346601489669456017),(1502,7416419876731041923217),(1503,8117409653533988520083),(1504,1040434329870999715),(1505,139653480726726),(1506,64080189707046046227693714),(1507,55616491376532992417751176),(1508,129665264115498192266797076),(1509,17114292407),(1510,106115691372688),(1511,8523251547150365302934),(1512,102262970908725),(1513,12618104419007823659030),(1514,12618469227620205240342),(1515,1531291499445788740),(1516,837761898056687656),(1517,12544200348022356475909),(1518,62870636635070971071570060),(1519,3088727),(1520,140200685731974),(1521,972895730301067417),(1522,139650460000309),(1523,9408767324130752200838),(1524,7969961814929762992278),(1525,1148518520494489624),(1526,105561236963369),(1527,774711503005229100),(1528,1035927977974489190),(1529,7600927853713074397318),(1530,1040457421158719657),(1531,995415928669397190),(1532,1582191373794258791633498526580740),(1533,1531274456680013844),(1534,1139541005369638956),(1535,1116978477548445755),(1536,20871848054),(1537,1040450275608510665),(1538,105564391546944),(1539,11437661434118532382758),(1540,42373605005846630055969309873677746310),(1541,869291496448434329),(1542,114860497212369227316109332),(1543,1148524020402356384),(1544,1144019321196298385),(1545,1135017065582567465),(1546,6383294111765882896529),(1547,117659958976631),(1548,104466155479194),(1549,995415926924337330),(1550,1139532214243139642),(1551,936859236566106183),(1552,900818889104326697),(1553,1387199398630826004),(1554,869299743993724972),(1555,1135009369000779805),(1556,792728653180010605),(1557,864783495552966720),(1558,1531332181376016466),(1559,1135009371148746817),(1560,125353386254449),(1561,815240603533221912),(1562,2292174757820739162940200003551238),(1563,990912328639144093),(1564,101167217746067),(1565,8264970106869990531168),(1566,16711688375),(1567,138551888248956),(1568,5030515483991470279207996773105816),(1569,16711868617),(1570,1134992876326363195),(1571,1135009369000779829),(1572,9150400301163470823544),(1573,9335119980317432512564),(1574,136901480063140),(1575,10330613552982870097937),(1576,9298280527662651678761),(1577,93393098625440303915671572),(1578,954852741670437013),(1579,51343196109873635959484802685452058630),(1580,129757876101284),(1581,12544222866021097381913),(1582,75262716644993218741010476),(1583,2810137),(1584,1008892082800304153),(1585,963857191877664917),(1586,64684320575458385446764693),(1587,153933305774087),(1588,62266800982128802745548934),(1589,75263233198864379468316806),(1590,14228635732),(1591,14227767359),(1592,105564995911839),(1593,1062976521022054601),(1594,1531277205727518740),(1595,136352395354232),(1596,136352394838070),(1597,869295894964731967),(1598,4645231397704560354186831107629076),(1600,9298280515022429282357),(1601,9297974253753147236476),(1602,1135044007576477755),(1603,1144035259953479724),(1604,186922681524244),(1605,193520556695584),(1606,97867407704198),(1607,1139541009463378020),(1608,1531270607986597908),(1609,74960485181075215837495444),(1610,106115154485396),(1611,153933775577095),(1612,8264956587270854148140),(1613,815240603533221972),(1614,8043708269823272599732),(1615,106115154485412),(1616,819754096349077556),(1617,869295893890867341),(1618,12618117933655130808342),(1619,1013430876867469472),(1620,14631403632),(1621,1139541013222342768),(1622,1139541012483776624),(1623,9408708773487305965718),(1624,1062975419295498403),(1625,125909316288646),(1626,421969742677092898114105378711087295365124),(1627,138546787590185),(1628,124259512541362),(1629,837768498012233768),(1630,9408708764687051710504),(1631,186923151433795),(1632,100067706298422),(1633,193520556802127),(1634,15168061523),(1635,8264956585624875040796),(1636,12148170864),(1637,99516809379952),(1638,37783433354953238614933524),(1639,105565196886075),(1640,75262421488074242728820760),(1641,1031425481885761709),(1642,12148170810),(1643,120960977117331),(1644,959372835784401053),(1645,386269332112014665571836854288),(1646,982950083301382103002163331078),(1647,815240603533221967),(1648,98964436025403),(1649,8449356444876615106632),(1650,1139541012483276844),(1651,954868682508107835),(1652,1531305792627163204),(1653,93696104699460626004828182),(1654,8338788606713825362083),(1655,8707732492637753811089),(1656,8707678449438735253604),(1657,1121514519010910377),(1658,8117382631936224288908),(1659,106390084321065884673318929),(1660,136351590015096),(1661,99516809453715),(1662,6789217065226541039644),(1663,1031425481885515820),(1664,28412966877252667945926681),(1665,25692699239097478362071048),(1666,16711950551),(1667,1076460377775333538),(1668,8523413684433464918178),(1669,101167217672339),(1670,102266930438209),(1671,2892057),(1672,631424683268742803478510043270),(1673,990912328638914717),(1674,14499438109751106387972),(1675,824258248752439446),(1676,1013430327178862752),(1677,963870387829194903),(1678,819743653069250706),(1679,138551350435869),(1680,842274297536159913),(1681,136903694753975),(1682,17114341535),(1683,140200484659367),(1684,9298014799894762725500),(1685,11363649242107861958661),(1686,1121499123700572329),(1687,1031448572636602537),(1688,138551351410741),(1689,837768495126552628),(1690,102266662002753),(1691,7859258841836089974932),(1692,16980386005),(1693,1031430429688012948),(1694,1585320401456734217),(1695,990910679572963476),(1696,127008962560166),(1697,119860459159610),(1698,1121514519011147974),(1699,6863004039872313966650),(1700,8523368657784315240601),(1701,84628386433217747979804692),(1702,292182262238213470250569220116),(1703,6287752498754880331020211216056324),(1704,2089190),(1705,9335169524312118607992),(1706,869294245496037524),(1707,250093207596888775321025060889),(1708,9335038908376978964628),(1709,12483076154),(1710,16711688361),(1711,8523427179288354660498),(1712,954846687443263509),(1713,292170473846215003929512673288),(1714,16711868629),(1715,8449478082752980951085),(1716,6789163018732611969033),(1717,69823915659915026832359586),(1718,869295894494970001),(1719,869295894494945425),(1720,34155881083312061513179161),(1721,17114644673),(1722,16711688345),(1723,1531362967366049812),(1724,11806353092076257017881),(1725,7379526384735130779800),(1726,828761849185149081),(1727,16980484301),(1728,16980410540),(1729,16711753881),(1730,12581116343169574944788),(1731,990910679707459780),(1732,1139537714687090857),(1733,12618104422856248696902),(1734,136904634474695),(1735,828761849185280169),(1736,12987016787982039982112),(1737,9335083942173356621987),(1738,1040435979809480854),(1739,1135032458745028649),(1740,136901480063124),(1741,136902688022681),(1742,292183169190877664491053121606),(1743,109413689352338),(1744,8449437544859045273766),(1745,102763306790158905553362969),(1746,16711606441),(1747,12544348967910376710164),(1748,16711491737),(1749,118780098020886115820675078),(1750,7971680246349215079729945590693894),(1751,8302007727800892956829),(1752,12618104419006816870422),(1753,1040432681274597526),(1754,8117526769666905841817),(1755,1927051767548320303795608844550148),(1756,864790646271262784),(1757,864790646271303744),(1758,1148556456397602870),(1759,869297544769233072),(1760,1040457421293019305),(1761,1117008714118381652),(1762,66498890031626628634001542),(1763,1031427131153162388),(1764,7822284272946888998961),(1765,7896071249241727221809),(1766,6715430087282637553718),(1767,828762399142289462),(1768,8412530538214551486492),(1769,1148522370128240802),(1770,1144013822497169554),(1771,828761848245362753),(1772,138550546104379),(1773,8523224525002509721750),(1774,828761848245624979),(1775,864776898751234107),(1776,101167352135815),(1777,8412688192243150422164),(1778,7859155234852317593747),(1779,1148543262257872950),(1780,104465954168967),(1781,140203169136814),(1782,100617461899412),(1783,8338910223697456808082),(1784,77076621928286873187491974),(1785,1135012671294472216),(1786,828762948696850591),(1787,8117409651884117090444),(1788,118210789040275),(1789,62266801009150949997125766),(1790,842274297670394025),(1791,139653480751302),(1792,1116993324915638392),(1793,1144015472569950354),(1794,1144015472569950365),(1795,1144051206697853085),(1796,1891547581784653856),(1797,139654888644661),(1798,17047437516),(1799,1013431426489106595),(1800,8449581680390569533588),(1801,139649519984693),(1802,10367507065323370291225),(1803,1035923583283822759),(1804,1144035258342580277),(1805,1144017120562225307),(1806,76774906955183586295390356),(1807,9297974259800998035580),(1808,9297987774998195093628),(1809,9297987774998195183740),(1810,9187343339903450939544),(1811,7121298996998347890838),(1812,42207573166166701167635867785179201699),(1813,986392784549593245),(1814,15385147566806989971476),(1815,10330613552982870114321),(1816,1031423832416870548),(1817,12544348973407935168532),(1818,8117553783565672751244),(1819,7527113855269910831158),(1820,8449568151997353664669),(1821,6494042138999314997388),(1822,6789221573774105788470),(1823,1531339877957410836),(1824,1026920778182344745),(1825,869297544165146778),(1826,1148524020402372778),(1827,9335083946572611239990),(1828,12544200348022960726041),(1829,1139532216055283766),(1830,102816686710932),(1831,8117486221324723634324),(1832,2072781),(1833,69823067010600747205419165),(1834,7969952822025636094109),(1835,15302459433),(1836,828761848245624985),(1837,1008898681950707761),(1838,864791192402313269),(1839,6789226075724599992467),(1840,824258248618221716),(1841,8744788135113588580515),(1842,7859128224800969089181),(1843,16711852185),(1844,9335119974269313196195),(1845,76472417331445034755842205),(1846,139653278474343),(1847,309521886228262389718572482633),(1848,959369537316626589),(1849,117112149655686),(1850,66800973817955370804969525),(1851,1135012670488354856),(1852,1135012671294603304),(1853,125357748912192),(1854,8449568168490229342342),(1855,792357794110791564582921420848),(1856,11437373172956055117849),(1857,100617461932185),(1858,810740296265924657),(1859,1026930677478465609),(1860,117110270763161),(1861,1008905280966885441),(1862,1035933475800924213),(1863,138546787426345),(1864,138553766936617),(1865,1135032458745421865),(1866,71333006696414731956347029),(1867,139654621593641),(1868,32071134673644622428321234520367431733),(1869,75263454559794363964235922),(1870,810740299487551540),(1871,337597330020722469243183307324646488711232),(1872,7121298991500185804953),(1873,105559894786089),(1874,125357210992681),(1875,136354743484457),(1876,37554585544326720830197337870600110220),(1877,936859236700323909),(1878,1031430429822329001),(1879,1860020734655774742),(1880,102762421292397422382063641),(1881,1135043453592805429),(1882,118211795820742),(1883,127008023158985),(1884,842274297670320278),(1885,9150553435096009072760),(1886,139103053717532),(1887,1135028610454421532),(1888,9150580424255361155100),(1889,9335119972063175688236),(1890,8449599696438547783828),(1891,74959525675627517491986504),(1892,8154280603887161753628),(1893,1067421288924741676),(1894,1035913683047817269),(1895,963856087936147509),(1896,76473708707131124238262325),(1897,139104865755256),(1898,1535756613347213332),(1899,990912328974688413),(1900,1013430327111540893),(1901,8449599695888792043721),(1902,571997516532545009258778001554),(1903,76472970796833586428920008),(1904,1139547059999383672),(1905,84628386424216047893815318),(1906,981896880899506310),(1907,76473745402432300683534361),(1908,139654957080733),(1909,17047724060),(1910,102262634881053),(1911,981896880899506322),(1912,9335065932722917834780),(1913,16980385820),(1914,8154379719369760850082),(1916,138551351279669),(1917,1135017068534964277),(1918,75262458390569037431480345),(1919,1144018771507429533),(1920,125356540756022),(1921,1135024766056366199),(1922,963870386285371420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213c1f1c39f12d9 0x2d5e52188aa87cb 0xf94322884d070a 0x2d5e1c48b5698ff) (w 0xd7c0f983e518fe 0x43417e8ee71dfa 0x3ba433441f38c8a 0x3b9e1c98eea98ff)) (q (w 0xd64775c8cb1706 0x176436f4ef783e6 0x190c3a18c431dfb 0x2c656887f0e6a) (w 0x19a451583250a92 0x22f2783c4870cce 0xe4c784c8750c86 0x17643f84f059e0a))) (q (q (w 0x3c363fe88011e17 0x3c3e46285d91169 0x310c78683931cf5 0x21d432088c29cf7) (w 0x39ee73d8f049e1b 0x39ec2a48f071939 0xbf472886691456 0xe547844e7b890e)) (q (w 0x39744474f039e06 0x187c29a8e6e9cbb 0x3a344af4f078c42 0x259415b8e7e9d1b) (w 0xc0477181ed15ba 0x1c4437589cf0d1a 0x18dc2c989571d62 0x2b0417c84b500da)))) (q (q (q (w 0xbf469487690752 0x1ec44768325021a 0x68400d80c11242 0x24cc24386230c42) (w 0x6e464894d120a 0x198c46085ed18b1 0x1d8c0f488c51cde 0x2dd429a870d1666)) (q (w 0x22fc45a88bb0182 0x310c278801b072a 0x188430f8d050c92 0x19047468f031df2) (w 0xd1c77b8e7b1cba 0x232200dc1f306b2 0x6c455837d199e 0xd1c32282fd1cf6))) (q (q (w 0x20f200dc1f306b2 0xe4c3f18e6f8a92 0x39ee3348e510722 0xe743f585491171) (w 0x39443348e7b1066 0xd6400d8e7b9a62 0x1504706401b83e6 0x260277bc55103e7)) (q (w 0x121c0354981890e 0x28462438a1080d7 0x26d253ec48714f9 0x121c0d849b5890e) (w 0x2c3e2438b0e8363 0x2a223afc4870ebd 0x121c5484a89890e 0x2b062438ac09523))))) (q (q (q (q (w 0xdca5f3c48717cd 0x121c4c94373890e 0x36243800c9327 0x26da467c487119d) (w 0x121c5b149b7890e 0x2e243800a96c7 0x2c7a634c48718d1 0x121c57b4b1f890e)) (q (w 0x34462438d1095ef 0x31aa549c4871525 0x121c1234c6b890e 0x2a362438a8c848f) (w 0x32725f9c48717e5 0x121c6fd4c9d890e 0x29ae2438a6a9bf7 0x62a583c487160d))) (q (q (w 0x121c559418b890e 0x383e2438e0e9567 0x37c2604c4871811 0x121c7314df1890e) (w 0x39a62438e689cc7 0x2932735c4871cd5 0x121c0804a4d890e 0x2dae2438b6a8203)) (q (w 0x492729c4871ca5 0x121c1924125890e 0x1b7624386dc864b 0x249a41bc487106d) (w 0x12b476d4487890e 0x3c4631f8882924f 0x3c4e44486431275 0x3bba788c6411e21)))) (q (q (q (w 0x343a14eef8016 0x3c467888f129e2b 0x20fa789c5571171 0x223a78bc9331456) (w 0xdda78cc95f0c82 0x3c761978f1b820a 0x103c2d64f1f879a 0x3c8e1038b769e43)) (q (w 0x3944792c5491031 0x6e00d864a9e4f 0x25b4794ca2b109d 0x3cb62a487969e57) (w 0x1fdc797ce510cd2 0x253c2aa88069e63 0xbc41e68ef49e67 0x213c0f78b329e6b))) (q (q (w 0x2562599c82b126a 0x271c44245c78b8e 0x3ce62ed89669e6f 0x161a640cbcb1901) (w 0x17844224f3b9302 0x3cfe3228b569e7b 0x3d06014802d09cd 0x25aa571c53515c5)) (q (w 0x3d1600d8f439726 0x25627a3c5e9120d 0x3d144154f498bbe 0xf34715891e9e8b) (w 0x22ac3008f4b85e2 0xe441be866d1096 0x6c1c988031d82 0x24fc321888d0cba)))))) (q (q (q (q (q (w 0x3d3625d801b118e 0x164c56c83911d85 0x177c49c4ec38b36 0x24ec45e8ec31e9f) (w 0x3b0e7a686390c76 0x3d362568ee11db5 0x25547a8c5db12c5 0x3b0c00d8f4d1ea7)) (q (w 0x3adc7614f4d9e8a 0x156c7664f559e8a 0x2542766c4ad1db6 0x230c76689518bbe) (w 0x3b0c7a686391eaa 0x13bc2714ec39e8a 0x29cc75a881c9e9b 0x6c76188270c76))) (q (q (w 0xe4c7608ed094e7 0x3ad600d84bb0cba 0x240c75a85e112a9 0x23ea75ac01b118e) (w 0x17944804ec38bd2 0x3ad675a8f558bd2 0x3ad27abc5df1181 0xdf44074eb594e6)) (q (w 0x6c2f188269eb3 0x29cc75a8815104a 0x38061798e0094e7 0x6c75aceb3118d) (w 0x3cd476d4f5b94e6 0x22b410085ff095a 0xdf45408e5d1282 0x164c56c8b01072a)))) (q (q (q (w 0x18f431d86391d1a 0x3cd617886369db7 0xe541be8e5d115a 0x164c76184ad1ebb) (w 0x3a3476d863d0c76 0x333c4494e8d8c72 0x164c2568f351d87 0x232446188bd10ea)) (q (w 0x18e47a282fd1d1a 0x3d6c539863d0c76 0x29cc1ca8e929d1b 0x231276dce8d1eb6) (w 0x3b6c7ab4f458be6 0x2092746cf5b1d1a 0x20a276dc8150bc6 0x3a3473b4f57872a))) (q (q (w 0x152448f4a7394e6 0x3a364018e778aba 0x25a4768c3931da2 0x3d7e00d8f5b872a) (w 0x1b1c3458aa51c91 0x25a47af8ae50602 0x231c49880c1072a 0xbf43108623104e)) (q (w 0x2ff2572ca730036 0x3d862cd866d0bca 0x3cb63fb855d1e59 0x7a42f28bfd18b1) (w 0x3d842968f2d16f2 0x37847724bfd8b36 0xc94178855d0a92 0x1ffc42388a7144a))))) (q (q (q (q (w 0xe441be8bfd1112 0x2ff631e86390726 0xd9c5fe8a9915c9 0x29cc086801b05fa) (w 0xe5465b4a7395ca 0x2892539ca7315ca 0xe443f088091e4e 0x2ff61ca88290726)) (q (w 0x3b9641085d71049 0x30145728a7317fa 0x2a744014a7395ca 0x8b44fa4ae58726) (w 0x3c9e4f6878a97fb 0x22d2796c63b1279 0xbc45514f618bd2 0x3d661e68f589547))) (q (q (w 0x6c7b1cee10cd1 0x3d9e365875a9ecb 0x16b27b4c547123d 0x200a7b5c4130bfe) (w 0x354c4258549073a 0x3db633486671456 0x200c1de8adf1ecd 0x25ac1c483a11156)) (q (w 0x25a41cf884b0036 0xaba7b7c01b1eda 0x29cc7b789550bb6 0x179c4b14f6f8036) (w 0x15147064f719206 0x3dd63348f739ca2 0x2f9631b82f117c9 0x259c7bbc5e51edd)))) (q (q (q (w 0xbd417987689ef3 0x25042c984ad0c6e 0x18e44f6888f12be 0x19927bdc63d0c76) (w 0xe1c4544f7d8bf6 0x18dc445880105e2 0x24f4256895b0b26 0x18f431d86390bca)) (q (w 0x3dee7b78f7b1ede 0x3adc7bfc63b1e9d 0x3e0e4e388889f03 0x29cc31e86391f02) (w 0x240455689ca9f03 0x200405c82fd0c46 0x2c2c4f68f810bca 0x3dbc7bd8e931ede))) (q (q (w 0xbc45e849cb9ef2 0x24f425686371116 0x3dbc31e863b0b26 0x2c00683fa955b) (w 0x3a4e2098b0b8e6e 0x18e47bb8aad12b5 0x1fea4e5c9cb1ede 0x3adc72b4aad8742)) (q (w 0x3dbc4e58f771e5a 0x272c7b7863912a2 0xac25a83fe92a3 0x18f448549cb962a) (w 0x3de47b7895114e6 0x17a42ef88fe9217 0x28ac2968b3292a3 0x3d2448584bb0cd2))))))) (q (q (q (q (q (q (w 0x16a2599cf6f12da 0x2c006820d07f6 0x19a472885490e6e 0xbf42c98cb71456) (w 0x7bc5bc4f779ede 0x28ac33488470a5a 0x242c7bb863912be 0x177c6f34b799ede)) (q (w 0x2ccc5398f6f0c7a 0x241a5bccb791bcf 0x17a470685ed1e42 0x25643b188e30cc6) (w 0x177c0f4870d115e 0x19d429a8b750712 0x188430f8b41129e 0x8b40074f218182))) (q (q (w 0x18f47968b151c6e 0x5c44ad83bd0d96 0x2df4207819301be 0x9142d683bd0d96) (w 0x198c2f685e5039a 0x1c44386868d0ec6 0x14d45ba838903d2 0xbf4310861f0cea)) (q (w 0x30425d8639021a 0x2de479083df01c2 0x38de5398f6f1216 0x210c09e8b631d3d) (w 0x91c35a839f1622 0x234c58a860f0056 0x251c49b88850b26 0x6c08682fd1c6e)))) (q (q (q (w 0x12ec31e863b0c72 0x2de479083df01c2 0x3d545398f6f1216 0x2a647b74b799ede) (w 0x9141804b7996f2 0x1c444e7868d16fa 0xebc579819b18b6 0x30431086230b26)) (q (w 0x9165bc8f6f1216 0x91431c85e512b5 0x343b742459ede 0x91479b43af8016) (w 0x2ccc7b7863d14e6 0x289c57942459bce 0x289e06083a116ea 0x242c5bc8245155a))) (q (q (w 0x2232122c6211ede 0x257433986410786 0x6c7b689689217 0x201c1ce8f289667) (w 0x3c525bcc96d153a 0x271c60b4de78016 0x3a7e2a88f7c9c6f 0x32e429580a90295)) (q (w 0x164c43f85410966 0xf0c1e383bd1112 0x2a7474f8e370ce6 0x18f46de863d0c72) (w 0x3a7e1c388049b7b 0x2cce5998dbd16f1 0x914599801b1d2d 0x271c4464b7994e6))))) (q (q (q (q (w 0x3a5e00d8dbd8c86 0x13d44ae84230759 0x178444689030c82 0x3a5c49f86730786) (w 0x2ccc00d810d12aa 0x126c27a858a9d2f 0x17844da806b10f6 0xf1c1e288870efe)) (q (w 0x18f471b86730786 0x29cc5998b791d2e 0x12b45f24b33848a 0x250c59685931682) (w 0x2de600d896b0c76 0xfb445782d11421 0x1ed432e838907ca 0x2ccc5398b41037e))) (q (q (w 0x2f9600d896b048a 0x6fc5f283b70d69 0x24d407083a1100e 0x29cc1ef810d16f2) (w 0x25ac5a08b33048a 0x152c64e4b798036 0xf144da85871a32 0x3d0433983c3077a)) (q (w 0xe244554be589da 0x2cca78ac3bd1d2f 0x3c865398b7916ae 0x305c44084ad17c9) (w 0xbf45f2c6730786 0x19cc5bc4f298c7a 0x1dfc4da86b49e5b 0x3cb41e183bd078a)))) (q (q (q (w 0x2de40868f290976 0x3c8431e8a73048a 0x3ca40708be49e53 0x2de459983df05fa) (w 0x3c8431e8a73048a 0x2f9679c895896f3 0x240a790c6731ef1 0x24fc6538f298bc2)) (q (w 0x1eb444689b50c86 0x3c024dac01b12aa 0xf0c1e289b50c7a 0x9147bc8b791e42) (w 0xff44e649b594e6 0x152c2768e0f0016 0x305c440853f139b 0x18f407086730786))) (q (q (w 0x2ccc7bc89b516ae 0x91653983df048a 0x209c4158cbd14e5 0x367a122c01b048a) (w 0x12d431b49b585ea 0x241c2f1896694e7 0x2cb45a08229162a 0x25ac31d8943048a)) (q (w 0x13bc72a4b338036 0x175c4b54b57895a 0x3fc6464b798036 0x367e2a48668997b) (w 0x2ccc4ac8b7912cd 0xe1c5f988069667 0xddc082833496f3 0x22ac707c3cd05e2)))))) (q (q (q (q (q (w 0x1fc0e54e5586fa 0x3c060b88175030e 0x190c44682291ca9 0x2ccc122810d127e) (w 0x247a790c01b118e 0x22ac3368601186e 0xdf44018ec11096 0x3b064b483930722)) (q (w 0x231c25d8f21095a 0x370c7604f218036 0x6c25d895d0c7e 0xe5400d88c71e42) (w 0x2a6e1c01b118e 0x16a2760c5590a8e 0x383c4504f219d26 0x305c49d822906fa))) (q (q (w 0x2ccc122810d1c1f 0x3cb66e1863b0c72 0x3b3473585991e69 0x22243ff8847114e) (w 0x12b431e863912be 0x3b361be83910726 0x3ce625d8ebd1d7d 0x3502766ceb71d99)) (q (w 0x391a7a0c229136a 0x1dfc4398ec911ce 0x164c7ae86371e82 0x391e1be83930976) (w 0x23fe2f185d711fd 0x3d764a985dd1201 0x3dbe1e682f10669 0x21fa47fc8ff1eb9)))) (q (q (q (w 0x20bc3368601186e 0x223c43987e71d92 0x23fa764c4ad0976 0x18f425682451c8e) (w 0x391e6e18f2d1d9a 0x39ac79a8a250b31 0x1ffc42388a70ab6 0xdf47648e4712be)) (q (w 0x18f431c83930722 0x391e79684ad1b86 0x383a735c557075d 0x18da707c63b0c72) (w 0x22d2764c5931e82 0x18ec45e8eb70bc6 0x391c6e186391186 0x134a723ce47118a))) (q (q (w 0x391a766c4cf086e 0x17744604e47872a 0x12b475b88b51d92 0x391c46188bd10ea) (w 0x370c31c863b0c7a 0x36f449f4dc3848a 0x370c5998e370036 0xef45e08f669b7b)) (q (w 0xe7c40188ab1096 0x38de4b483a10712 0x2ccc00d82451eca 0x26d42df4e479b86) (w 0x370a796c6330452 0x19a27aecb33138e 0x18f47ae888f1c96 0x3b7447f4f5d9c8e))))) (q (q (q (q (w 0x8a475b833f1686 0x1d6275bc245021a 0xef45e08f658d96 0xe241cf8873105e) (w 0xe8475b87e71eef 0x370c59982451eba 0x36f6723863d1b7a 0x391e49f863f12b9)) (q (w 0x391c31c863b1275 0x36f400d890a9277 0x3e0a485cb331b86 0x18e45998dc30c7a) (w 0x303a485cdbd1216 0xe7c455884b059a 0x200c1238c0f8712 0x231c7b689690742))) (q (q (w 0x9142c985691ebe 0x247a2b4c01b0f5a 0x3aec7b74dbd8c02 0x395442588ab1782) (w 0x434114839106fa 0x240a6e1c01b048a 0x3d9c4014e478bb2 0x22ac5e083931cab)) (q (w 0x3ade1c8884b06fa 0x12d46fb809b15ad 0x2f043ad8e771d77 0x3d763d68ac10092) (w 0x4540f4802f04b5 0x1c444e7868d0602 0xb3c7ae89031d62 0x212c4558eb71582)))) (q (q (q (w 0xe4c1c8837d1006 0x1eb412286210c46 0x6842b489550182 0x4341b0839512d2) (w 0x2234321893f05fa 0x242c49888c71b86 0x15a600d8b331296 0x39dc0248abf1811)) (q (w 0xe14401884b048e 0xef454888ab070e 0x1eb417e8673078e 0x242c2b4810d113a) (w 0x91471b801b1666 0x15a62b4801b1666 0x22ac1e68ab31ecd 0xe441be88031096))) (q (q (w 0x2ccc1ca86238726 0x15a44ae8641111a 0x271c4634abf8036 0x2574320888d157e) (w 0x15a6599801b0ad2 0x2afe31d8e0f1179 0x165c19a80ff0801 0x8a421185bf0c66)) (q (w 0x138479a40ff848a 0x164c6a081cd1ede 0x23fc12282291666 0x2afc2cf856906fa) (w 0x4341228b330ad2 0x224c1c387ea8b3f 0x18cc48b80fe9813 0x8a42cf84230b7e)))))))) (q (q (q (q (q (q (q (w 0x4341228569157e 0x157443f40ff9666 0x28944b74dc38a92 0xe443f3882f1b86) (w 0x18f407f88750726 0xdf444f40ff8ad2 0x32f42754e0f9176 0x16fc31886330b2e)) (q (w 0x167c12282290846 0x9140868569157e 0xdf4509459f9666 0x1400387491c6f) (w 0x3fc59983cd0b3e 0x370c75d87588b3f 0x1dfc56080491782 0x28942ee88869d6f))) (q (q (w 0x21cc75b887b1b86 0xe441be87e7105e 0x3fc2cf88750726 0x2ccc122810d157e) (w 0x24ca07fc5690c7a 0x22b22cfc8bb072a 0xe541be8a811a52 0xb3c0248c28957f)) (q (w 0x20cc3b18a110cc6 0xe7c0f4870d1126 0x19d429a8b75199e 0x188430f8abf1192) (w 0x397477c824505fa 0x167c06085690c7a 0xe543a4461f9216 0x2afe00280070f62)))) (q (q (q (w 0x2322614c395188d 0xf34614cc291d86 0x3fc72e8abf0c3e 0x15a431e8b3305fa) (w 0xf34365873e81ff 0x1ffc42388a71566 0xe541c9839106fa 0x3fc46188890c3f)) (q (w 0x15a431e86391666 0x1b2c5e0876e81ff 0x1fec42188a3079a 0x22fc1c9839106fa) (w 0x91407f8947110a 0x15a431e86391666 0x24cc1c4889e81ff 0x25041c488a08e7f))) (q (q (w 0x311e515896e957f 0x271c33983bd1592 0x15a431e8b3301fe 0x223c7bb8a269593) (w 0x18844e388811592 0x18f44858b33048a 0x2ccc79b856901fe 0x3e0c07f85690c7a)) (q (w 0x15a431c863d01fe 0x386c0b940ff9666 0x28440de80490ad3 0x3ccc42788af1782) (w 0xe4c1c8837d100e 0x242e2b987b51196 0x1fa2311c623118d 0x3024513c39306fa))))) (q (q (q (q (w 0x19cc1e68a9d1593 0x242e07f82451216 0x188e46383950c45 0x2f2c604c2fd1851) (w 0x25aa485c90b1706 0x2b944634c299682 0x2a743f34ae58036 0x2b9431e88750726)) (q (w 0x3ad2667c90b01fe 0x242c6678e5d0c7a 0x2cb44b5490b8036 0x18e430f88c2999f) (w 0x6c4858ccf0c46 0x2b9431c8bf08c3f 0x187c78683951e32 0x200a30fc0ff1216))) (q (q (w 0x22ac54e8623870e 0x242e4b58673077a 0x303c1d081bf1005 0x25ac122890b12d2) (w 0x6e30f80ff0036 0x242e45787b516f1 0x21cc54e83870fcd 0x2b964e38673077a)) (q (w 0x1f9c1de82cd12fd 0xe7c1d08873105e 0x271c572888f0712 0x2ccc00d863d048a) (w 0x284200dc61f01fe 0x2a0c3e140ff9776 0x39442a48eee848b 0x1f0419282f10cd2)))) (q (q (q (w 0xe441be87b70f76 0x3b9c465461f8726 0x192c1a4861e92ff 0x6c1224a838036) (w 0x2b9601e806a848b 0x2a0e7758a831901 0x6c3e183490c95 0x2f9c5444a839506)) (q (w 0x8b42df4b339bc2 0x212c07f88aa96f3 0x3fe3d6839106fa 0x22ac0648aa90eb5) (w 0xe441be80ff1096 0x2aa62fe85aa81ff 0x3fa5f8c37d1155 0x1f6c1c988031cee))) (q (q (w 0x3acc49d80ff8036 0x320654188c7181f 0x2a0c46380ff1d65 0x29741198f6e81ff) (w 0x200c42588ab024a 0x3ec1c9839106fa 0x320407f801b0fb6 0x3fe54188c71dd6)) (q (w 0x2ad61678ab50eb5 0x303c07d8aa317e1 0x303e00d87db068a 0x6d409580c90eb5) (w 0x231c60780fe9903 0x389207fceeb1506 0x190c6f34a8385fa 0x39443348dc30a92)))))) (q (q (q (q (q (w 0x2ecc7354c0f9e0a 0x3c0a332c9890cca 0x2a0c4e08989981e 0x3c943f04a8381fe) (w 0x303e2a48cac9767 0x30da667ce511939 0x3439a4ae195c2 0x179c4084eb38016)) (q (w 0x3ade45a88c51d6b 0x36243ee8b5d1e45 0x1f625aec01b1cf6 0xd743ea87c90bb2) (w 0x2cd273dc01b0c96 0x2d7473d4ebb86ba 0x3fc1ca89891886 0x190c3e849899506))) (q (q (w 0x6d40354b5d8f7e 0x3b0e00587609cf7 0x1f0c50d8b351e11 0x2a0c07f801b1312) (w 0x1efc32087d69313 0x2a0c4c48f111d76 0x16a24c4c0ff0036 0x17fc48f4a83881e)) (q (w 0x29d61038a74966b 0x12cc27184231c8d 0x19a46078601123e 0x3b444aa8c0f8cce) (w 0xe444b488031096 0x257446383950726 0x2234321893f0c82 0x3b7a723c98901fe)))) (q (q (q (w 0x2bbe2568ee115de 0x3aee4c48f5b118d 0x3aec4aa85d912c5 0x24fc72384fd1206) (w 0x26243ed888d0c86 0x2a2a07fc01b01fe 0x179c3ec498981f6 0x2d743dc8c430f92)) (q (w 0x192c61e835b06b2 0x1aa5aec0ff0036 0xa2a723c1c1035e 0x29ac12c4ebb84de) (w 0x21c1f84ed18452 0x25aa043c0af0256 0x3fc4e38edf96ba 0x3bbe5ae8f6c9dd7))) (q (q (w 0x200c73bce770cd1 0x3c163398ede9e07 0xe1c4258c0f1005 0x190c49f8955070a) (w 0x2d747778eeb111a 0x3b7c78283bd1156 0x28347944c0f81fe 0xf7c50d8827181e)) (q (w 0x190c07f8eef12aa 0x6c3ed8eeb111a 0x13cc5774a1b96ba 0xfc2577c93f1262) (w 0x2db44138f0d949a 0x18842608711139e 0x18865ae87ad01fe 0x200c07a8ca314ad))))) (q (q (q (q (w 0x188405780c3010e 0x3c141e383bd1522 0x303c5068903080a 0x190c49f8a1b15de) (w 0x3bbc4aa8eeb111a 0x3fc76f889d1c8e 0x6c5ae87db0f5a 0x25a478a8f04810f)) (q (w 0x2d7407f896b010e 0x25743208c78810f 0x21e07f8b5d010e 0xd145e740ff8bca) (w 0x25764da83308c43 0x20ac1a2822917d1 0x250c5a080fb01fe 0x21c00d87df0c76))) (q (q (w 0x25764ae8d40941b 0x283427e85e3120d 0x18ec4a1801b0fbe 0x8a44ae4a0d810e) (w 0x28344b3495d868a 0x286e1be88ae941b 0x91252bc37d0f81 0x18f43df87c30c3e)) (q (w 0x379a30fc01b010e 0xf341788c1b0aba 0x1fe442088a1144a 0xe4c1c8837d1282) (w 0x305c577c8bd072a 0x2d060438a0d0c76 0x199a5aece511079 0xe542cd80ff1d96)))) (q (q (q (w 0xf3469440ff8722 0x302477c8d31179f 0x3fe506839501fe 0x1f9c4178dc31449) (w 0x2fa61c983911cba 0x2fa2607c52d1859 0x3fe043863d01fe 0x18f443a8d491ec1)) (q (w 0x2d0407f80870c3e 0x3fc7bf808681ff 0x21c6a489509683 0x2fa62ef87fc92a3) (w 0x2544616c5df110d 0x3fc30f80870c7a 0x1e4c33440ff9682 0x19cc1be8393079a))) (q (q (w 0x370c0d885868c3f 0x183c30f877f0fce 0x21c31e83930cde 0x2bbc7a741b1941a) (w 0x2834043863b182e 0x6c2f287d88c3f 0x3d540434793810e 0x187c07f879309fa)) (q (w 0x15242ae88b881ff 0x295a3c9c7eb0c3f 0x347614951879a 0x12e025817694af) (w 0xe743f34aef8aba 0x28ac334882f1b86 0x21c31e89c7185a 0x3fa5a0ca0d01fe))))))) (q (q (q (q (q (q (w 0x1d82616ca0d138e 0x1eec5b58c798d96 0xe841cf87c10f6e 0x2dae3ee83c30712) (w 0x3fc31e87bf1682 0x328e00d8087141a 0x1fe442081b71325 0x250455f83a1073e)) (q (w 0x18d45338f549327 0x37a44c980fb1c4e 0x2d0450683c30682 0x328c043863b01fe) (w 0xef47298f649327 0xe7c43987e7105e 0x283431e83890742 0x264c447808701fe))) (q (q (w 0x264e5a080870c7a 0x2732651c54110fd 0x161c07088811a32 0x1efc44784f9038a) (w 0x21c31e801b182e 0x2d0407f899307be 0x2f0463c40ff985a 0xdf43db87bb0f82)) (q (w 0x3fc3dc83930722 0x6c50689510036 0x2546506801b17d6 0x188459180f30e85) (w 0x18ec07f881d068a 0xdf44504993810e 0x18ec45e8993079a 0x264e4a88a0d010e)))) (q (q (q (w 0x1c924e6c4fd1a91 0x1f844078b418d96 0x3654408839306fa 0x264c07d80ff0c42) (w 0x3d645064c2d92a2 0x30b407f881101fe 0x13a61fe84e8985b 0x31e650683cd1c6d)) (q (w 0x18d45338f4111fd 0x30b41a282290662 0x2544043899301f6 0x21fa47fca0d138e) (w 0x1c2c221846715f6 0x119e27e84230082 0x164c53a8391105d 0x25462ee80868e17))) (q (q (w 0x21ec4a8870b110d 0x203400d87bf08ce 0x21c31e8c1701fe 0xf1c786470b91fe) (w 0x22741ab8e470ce6 0x20343bf870b10ea 0x283400d87bf01fe 0x1c2e043863d11fe)) (q (w 0x1c2c4a083951179 0x2afa44ec0870c76 0xd14114889d1476 0x18ec00d87d1103a) (w 0x227638580ff010e 0x20441a0898917b1 0x6c3dc8829072a 0xd0644e870b01fe))))) (q (q (q (q (w 0x2312122c70b0489 0x230445a88bb1e0e 0x13a463c88bf1192 0x18d41798f4114ce) (w 0xd143108b430662 0x2274385824501f6 0x2daa122c3410452 0xf0c19f833301f6)) (q (w 0x6c1a08229048a 0x91644e870b141a 0x18f4122870b1cb9 0x5040564341810e) (w 0x223c7bb88f689d3 0x3fc40683410e16 0x21c31e8245141a 0x13e40d88e5c848b))) (q (q (w 0x305c00d87bf048a 0x21c31e88ff10ea 0x11a46b684828363 0xd5c0e285870b16) (w 0x203427c84670362 0x91447f8c170f7e 0x21c31e801b01fe 0x18e42f2882281ff)) (q (w 0x3fc4ad80ff010e 0x230a0d8c0870c72 0xd1455188a706fa 0x22240d88b2d01f6) (w 0x24ec00d87d70c7a 0x21c31c80ff0c8a 0x18f44448b2d138e 0x6e04380ff0c72)))) (q (q (q (w 0x34c646408790e2 0x6c60048bfc81ff 0x38a2122c59716f1 0x8a4174859703f6) (w 0x7ec3ad43418672 0x5b40a08c8c88cf 0x11a602481b5064a 0x284423480c91919)) (q (w 0x201a234c2f1064a 0x32c3ad46218726 0x34d4604886e8e17 0x222671b87468faf) (w 0x2a54429837f1059 0x229e7ab880a913b 0x2a0443783991059 0x945e987989187))) (q (q (w 0x11a442748f78042 0xdf41c887b5115e 0x1bde23e86f688d3 0x232c43884690c41) (w 0x14dc0618bfa88d3 0x37b40658c8c91ff 0x24ee19d82e91bc2 0x37b24a8c33b1b66)) (q (w 0x25b24a8c9510236 0x2544234495b8736 0x2546101874888d3 0xcd41ba82a30465) (w 0x264e2a481709313 0x1f92506c3930fc5 0x214a533c82d072e 0x7741ba4a759592)))))) (q (q (q (q (q (w 0x305403541dd866a 0x2b92540c0050282 0x174c4b04027804e 0xcb41518e16957f) (w 0x2eea572c2f106ea 0x8cc198811b1dd2 0xbc456d806b024a 0x384c3da8ae50792)) (q (w 0x25ac1a48bf10c42 0x21c45c18b9508d2 0xf262a483ae824b 0x24ea092c1251195) (w 0xc2c08d8d1703aa 0x24ee19d82e9061a 0x3a0c40385370df1 0x201a37cc33b05d2))) (q (q (w 0x128c37c4ae58736 0xe0445546f99286 0x49649d812495f7 0x3294596cbdf0c8d) (w 0x2de60d48e7a96d7 0x2f6601d81b50255 0x1aa3c7c3ff0f1d 0x1cbc3aa4bdf8352)) (q (w 0x2ff60fd874497e3 0x2f7a60ac1fb0e91 0x7ec3b74bdf97b2 0x31e67678862985b) (w 0x32961c0837d0fc9 0x293c2108df90e61 0x34661a280fb09fa 0x4ac5ef832b1435)))) (q (q (q (w 0xf62195c7b5068a 0x7e44db8251058e 0x2c8c7098221068a 0x3dc07983450e62) (w 0xcae46580410656 0x94416382cf00d5 0x293c39841f983f2 0xcac08d8a1b8192)) (q (w 0x12ec1c98515100e 0x11a40928d19068a 0x25426e411b9196 0x174448340958956) (w 0x258449a8509024b 0x46e234811b12d6 0x46e08d893b10e1 0x144c48385cd12cd))) (q (q (w 0x46e23489610236 0x15fa096c1930259 0x2143af432b80f2 0x3ec234c131025e) (w 0x14561c08a748957 0x3c4a3afc5290971 0xd24326493b8a8a 0x2f7e03e805094eb)) (q (w 0x346607980c90261 0x352602084110881 0x2f8c5a18a4f07f9 0x2f8e114834501f6) (w 0x1e0e1148d5f0f05 0x4c606580f30261 0x321e2968535190d 0x20aa6d9c0f30e61))))) (q (q (q (q (w 0x20aa55fc96b157e 0x385e07d85671e8e 0x2f4c2c080e30259 0x1104222841b0912) (w 0x236c25f8403015e 0x26443a58713190e 0x191c3aa872f0e9a 0x3d1c1c885df0946)) (q (w 0x1ed4508412d9286 0x22bc5158e0a888b 0x177c4278959088a 0x25ac4658393100e) (w 0x4b47a38391007a 0x20ac08d8abf1c2e 0x4b6465894f12d6 0x12ac27280af1c7d))) (q (q (w 0x201c29b86f901f6 0x191c3a689911d06 0x21c419d82e9129e 0x4b64b5811b025a) (w 0x1cc445789b71c25 0x201c1a28d1906fa 0x46c09688cb0726 0x11140208124888b)) (q (w 0x4964b5812d12c2 0x241c2128d4115cd 0x8a45f184450082 0x4b44b5811b024a) (w 0x345c1a08db2824b 0xd064b082290dba 0x3754398822104ad 0x4b408d83450262)))) (q (q (q (w 0xd02098c12510e2 0xec02089070ba2 0x49443882e90262 0x1ed44b5812d068a) (w 0x49408d8a74824b 0x27b45c1411b926a 0x21c446586210236 0x13a208dc11b1d12)) (q (w 0x25441884125896a 0x4c61018724825b 0xd0642284051071 0x2dda03ac0750655) (w 0x164c68485bf03aa 0x111600586de8657 0x341a255c2eb0c6d 0x13a62df85bb03aa))) (q (q (w 0xf6a310c1451325 0xbe409243db8312 0x1b762c98a76824b 0x1d6a37cc5451cd5) (w 0xc943ad49518406 0xe0c1cc88ab1096 0x26de02f80509327 0x2a55fc2a507b5)) (q (w 0x5b40b8804f0a92 0x1b2c1bd826507b6 0xf6e06482f90282 0xc32573c4250655) (w 0x321e06a8be386aa 0x268a683c2eb1af9 0xd543264d1985f2 0x382e0c6814c9b67))))))))) (q (q (q (q (q (q (q (q (w 0x148a05ac0b5094d 0xe0c41844a785ce 0xbdc31b4e13909a 0xdd4705837a9c2f) (w 0x62e0c58e729c17 0x157a714c2f90c6d 0x5c402782790f9a 0x30e471e4e3782da)) (q (w 0x30e46e64e3d8fce 0x16fa6e6c7e71c7a 0xd446be4e3d8446 0xc3417784669afb) (w 0x38fe525870b0626 0x394e5258a350e91 0x1602695c0c51a55 0x1e60d183e100f2))) (q (q (w 0x34ac4e2c9c50985 0x87a204c0c50812 0x81472c4e6b83a2 0x3a2610283129cf7) (w 0x3432761c3971099 0x27847104ecb9c9a 0x12bc6ac4ecf9d96 0x3b7e51a876e9ab3)) (q (w 0x3bae17780cb061d 0x1fea777ce891599 0x25341cd8eef01aa 0x1bd420f4eef86a2) (w 0x3c1e300866a9e0b 0xf6c3984f0d8aba 0xdf442788af1566 0x201c32e88cb0722)))) (q (q (q (w 0x46e465811b0726 0x38f21edcf0517a5 0x39f42684e3d8b2e 0x2e262088b891cfb) (w 0x39f62088e7d1601 0x1cc2782cf431055 0x3c461a88a4b146a 0x3c1608d88711e0a)) (q (w 0x28d464382ed0e61 0xe5c4274f1386aa 0x3c4c4038731093e 0x21c47828355146a) (w 0x3d2208dc8cb0236 0xe6c40380d51696 0x21c4788882b05d6 0xe0c4578399109e))) (q (q (w 0x232c08d896d1706 0x3c4e0fe87309e0b 0x169278ac11b1705 0x3544034cb39966) (w 0x21c41aa839b1d96 0x25b4782896b1e2a 0x1f1208dc8cb0236 0xfe41fa88d5164e)) (q (w 0xfe659885ac87eb 0x1c9a3e2c6f10815 0x35a41f048d58006 0x1a4401c4b31822a) (w 0xb84758867d1ad3 0x295a16fc62d05be 0x1602170c55d0a92 0xb12758c5330916))))) (q (q (q (q (w 0x306c2b046bf8d7e 0x38d62a48e349e0b 0x3c163348e511e09 0x95278ac0310229) (w 0xc7c08a8211005e 0x1b84372899f0d56 0xe434a87069e33 0x1cc648842f0926)) (q (w 0x1ce2618581022a 0x334234ac6011171 0x292c619470786a6 0x33462a48ed69923) (w 0x325a00bc01700e5 0x363a356c7ab0d5a 0xc3276bc2e90672 0x27ea791c2e90672))) (q (q (w 0x27ee010801f0046 0x814792c2ef0e39 0x10641a98baf061a 0x12444f483e09e53) (w 0x33c39249e98582 0x3d0e3f08809064a 0xfce3f680cf07e5 0x38227a3c2910d7d)) (q (w 0x313c15e8e098d56 0x33c00742bd8342 0x3d3e0fd800e9e93 0x4424cbc99707c1) (w 0x3df27abcbd318be 0xd4c61d4f598aba 0xc946194c3b8832 0x3d6e1928c489867)))) (q (q (q (w 0x33f278ac0bf1e29 0x3d0c6908f5d9496 0xe641cd8ecb1a1a 0x212c7ad88029ebf) (w 0x3d8667d87589eb7 0x20bc7b2c7e7064a 0xbac1888f430672 0x3db662488029ecf)) (q (w 0x3dde44783391051 0x37764028ddd1c41 0x2a11fc23f0639 0x37dc056804f096e) (w 0x2b52710c1411e02 0x2acc6634ad58406 0x67434c4ab382a2 0x277e17489de9e03))) (q (q (w 0x3de640481ff0e49 0x3de410281fb0e39 0x4c610481309ef3 0xffa233c467104d) (w 0x3dee2558e4d0142 0x21127bec203001d 0xc327bfc7fd1cf6 0x3e0e24f8f818e16)) (q (w 0x1d6a7c2c1fb0ed1 0x14a41bd4f8783fe 0x3e2e0ed84009f13 0x3de27c6c0c90e8d) (w 0x4ec0564f8f946a 0x33c3ac40fd81fa 0x3d867b087e68277 0x3e462a185530015)))))) (q (q (q (q (q (w 0x5c47c9c04914f9 0x140a08f911bee 0x3e5e7a4800f1f2b 0x3e660a08f9102e1) (w 0x1cd27cdc98102e5 0x21141928dd11f2a 0x2e6a6e8c2eb0ffa 0x3e547bc4f9d9e86)) (q (w 0x3e561758f431f3a 0x3e7e0b88141001d 0x3e5e17583251f2d 0x320c4024fa19002) (w 0x3e267c486369907 0x2a1b8c37102d9 0x3e447d1cdf7009e 0xc947b083090eb2))) (q (q (w 0x29f27d2c7e7105e 0x5142a18171037a 0xc947b08fa50612 0x3d86417877f05d6) (w 0x19a4728854110bd 0x1fd41cb883c9f4b 0x3e9e3348e510a82 0x328a7d4c3931de5)) (q (w 0x21fa651c6691ca2 0x15447834fab8c02 0x3eb477886689f5b 0x15047594faf961a) (w 0x11127d8c6691ca2 0x3e9a222c8391cd2 0x17ec41e4fa7953a 0x3c060ca8f009f67)))) (q (q (q (w 0x3ed60cc80bb132d 0x268a7dbc5ff10bd 0x268e3bd874711ce 0xba44c481051831) (w 0x22ac7ad8dc69313 0x22a27dcc86d1096 0xe641c188491f2e 0x3ee61cd8fb89f2f)) (q (w 0x3e5e1cd8f971001 0x1f8a7cfc3251f3d 0x341e1a88d071a42 0x348273dc3511cf5) (w 0xb041f04fbb8672 0x2ec0874fbd833a 0x34541904fbf8332 0x115c479814c9f83))) (q (q (w 0x277c6f48b0903ae 0xbc460c833b06ea 0x312c336414d9d06 0x21b419d8f8291e7) (w 0xec12849df9096 0x3f162f287b89f87 0x21a64338d8910d1 0x3302648cc911c99)) (q (w 0xa8c1184cc185d2 0x3f1e23984168463 0x3a1a732c2ed1cc9 0xd3472c4e878856) (w 0x15362a686f89cb3 0x3e3237cc3df0fad 0x6c52c47d781aa 0x1fbe00d87ee94b3))))) (q (q (q (q (w 0x2892590c5951641 0x54428a4f8d8a92 0x2b6e1788ada8a2b 0x3f2012c0250ded) (w 0x11d45d940fd85ea 0x6c617981b08def 0x7e2599c3451665 0xd4471f41f9800e)) (q (w 0x38fe1a88e529767 0x388a729c3511efd 0x8e435a4e2386a6 0x27f600d89fc8d6b) (w 0x77270ec3251c39 0x28ac7d341dd85e6 0x3b4619f8ed09eff 0x145200fc01f05bd))) (q (q (w 0xbac66942df87be 0x68e0d189e88a2b 0xc2a4f4cf610fcd 0xcec1748f619f1e) (w 0x21a62eb88689f1f 0x2ecc4364fa78b96 0x20b27e4c8270fb6 0x99c7054fcb9f4e)) (q (w 0x3f3e56487e49f9b 0x1ff27e8ca4b0e79 0xbac6be4fd39b12 0x351e6a383129fab) (w 0xbbc7ebcf790625 0x35f66be80d506a2 0x323243dc5e710f5 0x2ac3af4fd9801a)))) (q (q (q (w 0x1d7e13181e68157 0x3d6c7edc2051735 0x2f41994fdd9096 0x2fea7efced70672) (w 0xce41974fe18a5a 0xbac7ef83749fc7 0x3f960f285989fbf 0x3f8c5258de91979)) (q (w 0x13d42b34cbd8672 0x376e19c8dda9bd3 0xcd27f1c33916a1 0x34c3b04fe78452) (w 0x1f046e387ba9fd3 0x38827f5c3830732 0x38ac52b4fed9d82 0x21c08d4fef85e2))) (q (q (w 0x285c53040878a22 0x3343ad4ff18822 0x3fd61928c9a9fe7 0xc4c18582ed1935) (w 0xfea7fcc2051fef 0x153c4f784cd01a2 0xc943bd85030316 0x27be6d88b668317)) (q (w 0x21326d8ce090225 0x3443b74e099c3e 0x3ff62588de29ff7 0x3ffe1928c9b1b8d) (w 0x27ba800c399105d 0x27be075899f0e26 0x400e47e85d5128d 0x13a468489f31c2d))))))) (q (q (q (q (q (q (w 0x3abc37050058b26 0x1241b88aeca00f 0x2bb60278f9a86e3 0x38e27cdc3991f71) (w 0xe547cd4e3985d2 0x34c3ad4f9b8706 0x402617589bc9f73 0x217a805c3dd0a55)) (q (w 0x17543ff500d8a8a 0x40461718b66a01f 0xd4c61c84190e89 0x40565018e4ca027) (w 0x19c1548c6313b9 0xaa619e82e918ca 0x13344eec40d1615 0x318e2ca80fe9617))) (q (q (w 0x27d61748c3913e9 0x1d6a80bc54d0cd1 0x8843ad501995aa 0x40760698950a037) (w 0x2b7280fc20506c9 0xc7c190821d0436 0x408e0028760a043 0x351a812c39310dd)) (q (w 0x292c39e8fd501aa 0x1f026a3c351146a 0xe0c3db87bb1866 0x37cc7f5839b0732) (w 0x1052619c3df0fba 0xe0c407447388e6 0xe645674df39052 0x4092709ce13159f)))) (q (q (q (w 0x18c44d14fd58736 0x3e4c7cc49a3864a 0xbac00280cf1bee 0x3e4e20d89ee9bef) (w 0x1b2c7f5cf791f39 0x3ca47ee50258fc2 0x40a61928f48a04f 0x34b41a9841919f9)) (q (w 0x252267ed0271eb6 0x33f48124fa19f42 0x2dae31d8b6a99fb 0x18da61dcc3b103d) (w 0x12e44c1902583ca 0x38ac365867106ea 0x23643cc89f8a04f 0x1b26364881e8f33))) (q (q (w 0xa9e1ba82a70cf1 0x174c2708245108d 0x91619c88091e6a 0x13860578bfb0e85) (w 0x1f9c6cc809d01b9 0x3bfe56f8efe91b3 0xea44f5884f100e 0x12a815c3990736)) (q (w 0x344c0806b0aa6 0x2cb46c5404b84d2 0xe0c4554b2d8c76 0x11f46c5890ca05b) (w 0x40ac4f58b86a05f 0x2cd659a884a970f 0x1e624e4c9c917f5 0x2e6442d4799921a))))) (q (q (q (q (w 0x1b2c3a3502b8bce 0x5fa819c3252063 0x317c633417b82f6 0x40ba0bfc4d711ee) (w 0x6843564c5f88fe 0x1ab63d5879d0c7a 0x6846458bf10c8d 0x2474488863d0f57)) (q (w 0x1894314860ca05f 0x36444df80150982 0x45464485710afe 0x183634e872318ea) (w 0x9846c880010071 0x45463a860d0ae2 0x1a7439186830d26 0x2532000c05b0d7a))) (q (q (w 0x3f6281ac8050aa6 0x152481bc7370016 0x394481b50399ca2 0x40f6728885ea077) (w 0x40fe188901f0619 0x174c2ef8c8f19e1 0x208436e8808991f 0x172c2f285d71046)) (q (w 0x108c6fc8c8c9047 0x32ea33cc6790c26 0xdfc1b485e51f96 0x41066cf903c9bf3) (w 0x1832769ced31295 0x2c6436180c1057e 0x684363872f0d16 0x29b42fd8a7aa087)))) (q (q (q (w 0x370e6e18668a08b 0x27ac5c3898f12d9 0x3c140a288d6931f 0x21c246bc2eb1832) (w 0x263c46b8ee79dce 0x2e1c4b683a90976 0x27ac44883ab115e 0x2af655e8c5a9e0b)) (q (w 0x263c46b8975115d 0x2e1c4b684bb0752 0xbc477a48d793d6 0x394442788af15be) (w 0x21c41c8837d0cd2 0x2e1c4b683a911ae 0x253a46bc9eb1e0a 0x3754185498f9dee))) (q (q (w 0xba47918339019e 0x3aae0178eaa970f 0x1d661928c390eb1 0x1d6277ac499206d) (w 0x1d6641787e713d2 0x3bde6f083390ee5 0xce47918a4b1e91 0xba477b4f05904a)) (q (w 0x411e2a190369def 0xc2a824c6cb1919 0x3ddc4148c391f0a 0x41361e6832ca097) (w 0x3e6436583cf1301 0x1e6c1928743019e 0x8ce15482328f37 0x1b2c62681d71919)))))) (q (q (q (q (q (w 0xba46f083cd06ea 0x304c41442a9867a 0x5047c88df69827 0x304e5cc8c129bef) (w 0x25cc18e8e2f094d 0x2502253c0eb16ce 0x413e2538f999886 0x191c54d801b10a1)) (q (w 0x414e32189eea0a3 0x16244c6846b0905 0x21ca4c6c673194e 0xf5a653c2db05ba) (w 0x26340c4866f055a 0x265439b41898ce6 0x207a1ebc005000e 0x19a24c6c8fd0bc2))) (q (q (w 0x13d42c249958792 0x41564c88d768b0b 0x241282bc4a109d5 0x264455e50599bd2) (w 0x2af637289db0dc6 0x24e22dcc5b9087d 0x24f440e905b8bb6 0x3efc82a86a8a0bb)) (q (w 0x369a82ac0bb01d6 0xadc34c4da78176 0x1aa44c88da6a0bf 0x27264e48d4aa0c3) (w 0x221449b90551299 0x222c82a893ca0c7 0x23ae4758a58a0cb 0x19f421882431ad1)))) (q (q (q (w 0xc7451e8c89002a 0x1a3436a89910222 0x1c540ce82e705ca 0x136c6a68d010e36) (w 0x5fc07584a311ae 0x10c62d7861282ff 0x7ce3348fad03e5 0x13ec60186311785)) (q (w 0x129c4b089430846 0x300e19e8a009787 0x31344fa81d51919 0x27d619e82e91872) (w 0x130c64584071a9d 0x267c4c8872d16ea 0x2cbc35386a90d56 0x14d40d088d7057a))) (q (q (w 0x34066c28bfa857b 0x3ac0d088d7132d 0x1b2c1e683649a9b 0x200c7ad89931d96) (w 0x22ac1cc839b07be 0xe641cd8fdd0706 0x3d7a4c9c3831156 0x20e26b4c23906a6)) (q (w 0x3d6e4248d858bce 0x2bc06782bd0dbd 0x20541058e86857b 0xe6c4048f9d104a) (w 0x3e82743cd690732 0x395a7afc8fd0bce 0x3e8619282bd1b8e 0x20047eec5e70fe1))))) (q (q (q (q (w 0x21ee43d888aa0cf 0x3d6c7af90671f42 0xe641cd8d051d0e 0x1f847ca88089ebf) (w 0x340e2028d029f2b 0xc946fb85e70dbd 0x3e547ee8f951b0a 0x35a41cc839b1f2e)) (q (w 0x36c40c98e369b0b 0x1dbc0758b9b0282 0x1e7c49b8e5b198e 0xc941cd88d70976) (w 0x371c2f089529b63 0xdc6d882bd0bce 0xaf61cc8f5b064a 0x2fc37085231d5d))) (q (q (w 0x68c6bc856d1b63 0x3ac38b8093132e 0x1b7c0d08535057e 0x240447d88cd11ea) (w 0x235c19282bd11fa 0x419c43d83991eb6 0x36146b4839b1d0e 0x264c5cc82bd9ebe)) (q (w 0x21ee1c188ab021a 0x4344c98c430579 0x26fa466c3831156 0x44c1f088fb856e) (w 0x106c82986a70dc2 0x12dc005846f087e 0x214056856d017e 0x42438b8d01011a)))) (q (q (q (w 0x14d40d180eb1c6e 0x38841e88ac10342 0x2094406881d0282 0x3e747a18cfd1876) (w 0x1f8440488171fd6 0x235c25d83df0ee6 0xbac6b483990736 0x4344c982bd0856)) (q (w 0x21ec46683831156 0x15b40598db0887f 0x68c38b8d011af2 0x68429a80eb057e) (w 0x212441a883b1877 0xe6446b8acd1082 0x18c47c98d0899fb 0xf8405689470dc2))) (q (q (w 0xf440c981090b92 0x5043658c991c6e 0x331c3b786431736 0x4343cf89371cb6) (w 0xe641cd88d70976 0xbac67e83251ad2 0x1c6460f89788f3f 0xc7400586d308de)) (q (w 0x1b40568523096e 0x2fc04680850212 0x15b471b83d11582 0x5043658e211a02) (w 0x3ac38b8b9b0126 0x24f47a4800f0946 0x43447289190f52 0xaf446b84bb07be)))))))) (q (q (q (q (q (q (q (w 0x6841758cfd064a 0x416a046c79f0a6a 0x129c5ba80af1b8e 0x32fc78a8c8b1a9e) (w 0x1c4c4c886ab0e5e 0x1b8c37286e9133e 0xafc0d18d790dc2 0x1e7c0d08535011a)) (q (w 0x1fe2046ccfd11ae 0x20043f687f31876 0xe6c46b808d0ff6 0x222c1058e40811b) (w 0x10fc046882f1eca 0xe641cd887b119a 0x4344c983831156 0xf3446c8376811b))) (q (q (w 0x264c04683150552 0xe6c1c188ab05d6 0x304a046c4bb021a 0x2012049c9651342) (w 0x2b67118d2d1d86 0x1c4c3558f15209d 0x241437086e5133e 0x20a415f85e71af2)) (q (w 0x24c4a681a1015a 0x2594476892111ae 0xd4c6ee4093911e 0x314441440ad840a) (w 0x35e44a642bd92ca 0x1b842f389051732 0xaf44a08b67133e 0xb8c0568829057e)))) (q (q (q (w 0x24c70988ab0702 0x25a44b288d7111e 0xaa406e4093811a 0x36644558aa30136) (w 0x25a40498c85067a 0x23625d810d011a 0x2bc4dd85ed1c59 0x24e36581251582)) (q (w 0x2bc1038b3710cd 0x14d43bd81250126 0xc9407187471322 0x2b62ec88668127) (w 0x44c108802f1452 0x39fc1588093063a 0x1cac4cf86eb0d1a 0x4345a287290e66))) (q (q (w 0xe543f288c30df2 0x14d40d088a71faa 0x12cc272409391ae 0x24c621885a8553) (w 0x21444358d0510ca 0x268c61b4093872a 0xf3c576443f8a86 0x5047c886cb0016)) (q (w 0x1dec21f87470f3f 0x417c73f443f864a 0x2fc4cf86eb1f82 0x340439487330ada) (w 0x14d45a281a30e2e 0x216c21f88650342 0x230c37c88d7021a 0x1f9442b885d0ef2))))) (q (q (q (q (w 0x3ac1ca886b1faa 0x23ec73f47338c86 0x43435386e10226 0x87420f487b8342) (w 0xc747e086f50d32 0x2fc43d899f20a6 0x68c38b8d010ada 0x2e6443281a10a6a)) (q (w 0x3ac32187330856 0x1de446b809310c6 0x2144435885710ba 0x28044314093872a) (w 0x1c4c3558f15094e 0x216c37086e5133e 0x21940d085e71cfe 0x8e415f835f2056))) (q (q (w 0xf7c08688510126 0x21ac42b885d11ae 0xf348184093872a 0x21b43f283250126) (w 0x1be47ea88c3072a 0x10b45e94093811a 0x2c6438c8b270222 0x1fbc36686d31322)) (q (w 0x2e6425180eb120a 0x34146d28941111e 0x87643780c10036 0x12d42c9842109d5) (w 0x297c6958248885b 0xb6c15b90430d06 0x235c4fe80e501ce 0x308a253c1a10182)))) (q (q (q (w 0x39fc3718f19130a 0x9742168957094e 0x1b4167837b0c6e 0x2b0417c8141096a) (w 0x24840868d290ed2 0x6c3d787b111da 0x1be47ea8805064a 0x38c16d84d71186)) (q (w 0x68443780c113fa 0x97646b821d129a 0x31d46c881d11b6d 0x26443978a5914be) (w 0x1b8c374899f130a 0x310c12e442d8dc2 0x223c4fe80eb1282 0x8744a681a1179e))) (q (q (w 0x21bc060896511ae 0x230c37c8fd5100a 0x25340d089fc843b 0x21bc4478b9901d6) (w 0x3bec15e8941179e 0x21bc40280c1043a 0x230c7ea809312d2 0x23646b808d0df2)) (q (w 0x8241888d931891 0x12ec4b185d912aa 0x21b4175808d1206 0x28c451589548127) (w 0x212c7698963091e 0x240c0498803072e 0xe047814093811a 0x24e04680931156)))))) (q (q (q (q (q (w 0x200c10ece770119 0x952049c0930726 0x32e43378d510b6e 0xfc3338601123e) (w 0x1eb43398ac1059e 0xe5c425820505d6 0x97640183811156 0x223412e89c9127d)) (q (w 0xe5c29b884b1dae 0x8744018ed30176 0x24e049808d10da 0x223212ec0eb13f9) (w 0x334449f825d1e96 0x3c344a5891f0342 0x200c06088d7153a 0x22ac1c8884b0726))) (q (q (w 0x24e046809306fa 0x410215ec37f1155 0x1c5e04680931342 0x219a399c5d91d65) (w 0x20b4515886b1ae2 0x219442d87e5072e 0x21ee62189a11f4a 0x233645589a11949)) (q (w 0x1f9246cc9a114cd 0x219c432885b1ae2 0x28ac6968fa510d6 0x2ec4e448d991b2) (w 0x219442887e510c6 0x2f2c46c89a11732 0x21ec46686690a5a 0x1c5e04680930e2e)))) (q (q (q (w 0x20f451587331959 0x15241c88667088a 0x9746f344458cd2 0x6842228c431b86) (w 0x235c2a48bcb075e 0x3ea406086691ca2 0x31e46218f0a888b 0x1ff41e687e704ba)) (q (w 0x318451586731002 0x3ea445584450fc6 0x3041c9839106fa 0x235c049871705fa) (w 0x353c25f4093811a 0x1116413891d111a 0xbac3d681dd0cf1 0x262233cc3cd14ba))) (q (q (w 0xf3433c81dd0b72 0x100c0178489088a 0x130c78a81150b02 0x267c4c886ab0e5e) (w 0x1b8437186e50dd2 0x3ed41f0890301c6 0x14dc15f85e70346 0x212c1758ed312c6)) (q (w 0xe4c1cb88ab10da 0x200c0cc83810176 0x235c0868827043a 0x40da10ec093011a) (w 0x19a42a48e5105d6 0x1524728885f011a 0x1cd2222c08d0cd2 0xbbc41e85db0dba))))) (q (q (q (q (w 0x40f481d8d5105da 0x22ac1bf86f719ca 0x199c7288093088a 0x234334854902a2) (w 0x16e65e58e24888b 0x111417e837d1156 0x87404983df021a 0x12740238090888b)) (q (w 0x2b04135827d04ee 0x32e41bd83d703ca 0x34140e485610a4e 0x199c3348e5109ae) (w 0x4172023c3cf05d6 0x3dfc7798ca320aa 0x11143398047079a 0x12ec0468093043a))) (q (q (w 0x19220e4c10d07be 0x43402381c90a2e 0x111404984bb07be 0x11e046821d0ce6) (w 0x19a47288541206d 0x418c3fd41c985d6 0x1fe415f8d4c87af 0x24c3f087e71002)) (q (w 0x415440e4517888a 0x3aac08a4679901a 0x1b944c886ab0986 0x1b9c1f084890dc6) (w 0x145c8328679057e 0x2e6c2da80af07ae 0x794135827b0c26 0x19bc255837b0c16)))) (q (q (q (w 0x31842b085250a4e 0xf340238c430392 0x12ec1758673079e 0x3944049865d11ae) (w 0x199c2f686690a5a 0x16e4222808d043a 0x87404983df021a 0x7262ed87fc808f)) (q (w 0xe0451587e11002 0x23404988ab161a 0x1c72023c047088a 0x1c3d8808d8732) (w 0x2ac31b4093800a 0x2b0477a8588843b 0x3b6417580931302 0x184a1ebc673079e))) (q (q (w 0x10142018dd117ea 0x12844c886df0982 0xeb4275874d09ea 0x2bc1fe81031536) (w 0x34845cd8df713d2 0xf5c1388325040a 0x19bc1e783d1079a 0x3cea081c1510ce6)) (q (w 0xe6444743ad879e 0x2bf428c43d78eb2 0xf3c4c08ac1075a 0x12ec08690270126) (w 0xeb617580470c8a 0xb9400a88d50add 0x129451e844d05ce 0x1a344c88b670222))))))) (q (q (q (q (w 0x1d2c3ab874d133e 0x2bc22c80eb02fe 0x27a41f98c17152e 0x34843cd8b9b1bee) (w 0x9c41928ed7040a 0x235c0868103075a 0x40e023857302a2 0x40c0bfc553208d)) (q (w 0xf3c153410385d6 0x2360468c82854f 0x8e47c283991ef1 0xd041cc8c3e875b) (w 0x2a6c3a689910982 0x291c0ed86370942 0xd941eb85850616 0x260433983cd1582))) (q (q (w 0x19141ef810d054e 0x32340578151008e 0xd0604982eb019e 0xdd471581e51bdd) (w 0x76c10e837a87af 0xf341b2830b03ae 0x33c646834107ae 0x191425d83df021a)) (q (w 0x87604982eb008e 0x2b6c715804b1ba5 0xc341b283cd11a2 0xd0604982eb07be) (w 0x4341a0817f0439 0x5fe17580470c8a 0xd9428a85df0f45 0x876014802b1ede)))) (q (q (q (w 0x3e5432283df021a 0x37dc646804704e2 0x544081817f064a 0xacc56e410385d6) (w 0x32242608015109a 0xf8459c811516ea 0x1d34375868d1322 0x235c54d902f0eae)) (q (w 0x5fe56681a10c8a 0x15c21a0d001111d 0x244244857f01d6 0x2b040b0815b0e4e) (w 0xa441ba837b0d0a 0x18b431b831f03ca 0x39c017817f0942 0x45463a82b100e2))) (q (w 0x264439783e11672 0x1d544cf86eb0d1a 0x40bc3a587570e9a 0xd0431e8a9b0d5a) (w 0x2340e78a4b0672 0x191446b80af019e 0x24c02382eb02a2 0x38cacd0342)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93412322037213714660913464331847287108905265649199574540041461586437385355270),(1,15089733908562725355524),(5,14631403667),(6,14631403683),(7,10872832112),(11,32156827529098476517428733506724829024396507250701),(13,974901),(15,462800802240091335288811390850228853743620),(18,3763460089245669244944),(19,905319193217540233),(28,9740205152083120300036),(33,114910240637065),(34,109961364504713),(35,1148483881381928985),(37,4564081959202345858818721358971014),(45,14942214005766452543494),(52,102816283893919),(53,95668115996806),(56,2843688054660687897276786732300565680851787801),(57,3925393985485653871756437195514511942807093252),(58,1585320401456996369),(60,106397278479194287239577617),(61,130869171668525777130979336),(67,9372067505061565464729),(70,623976490039578846938448535580),(73,138550008930369),(74,12618104419006816624659),(83,124256760553619),(85,117661972979867),(86,1026919678670872628),(90,1531274456545533971),(94,11544125607),(112,8154023897059201384501),(126,7748456757111532191891),(127,7859128224800230776966),(128,69823399088026170202333318),(129,5172638438719953040609406607695897),(130,117658147291287),(131,963870386017198226),(132,963870386419859607),(133,963870386419851410),(141,1144037463540572278),(145,109961968525449),(146,7932942211147155800211),(150,69218087537911223741988928),(152,1031423831544315944),(157,6715430083433810010166),(166,855786745819996313),(169,1585320401456832533),(170,1531270608053346333),(171,959372835650158745),(180,3570132465858263811203232050970677),(188,1585320401322631191),(189,1261042532360593428),(190,51675685662887813990250139063127580692),(191,2810198816596475968109088861696294713559253008),(192,8117346603139205333137),(196,631421057192381850274860843190),(197,616562149500627947289085976628),(203,10330613560679854186504),(209,4169401060404111065105),(210,1582186419313723367543556622385158),(211,1947304459941199242945950717706246),(216,8523359633541422145688),(228,1026906484531077148),(230,1523770),(238,855786745819848854),(245,17614096554156082120614530692296097798),(249,139654957113517),(252,55616971036922052972101768),(270,347129224221912253310792238919739788697641),(271,10847144907794660253730),(280,100067035119783),(281,41376886852907998277196680800939212949),(282,1035927981531660455),(283,1035927981531652258),(287,6288240242294397210951375544066070),(290,307650986492183779597407638345636004175916),(291,869290396399935622),(292,982954919004746136508650536964),(302,26296424220610443245461524),(335,8412670144302153113621),(336,1076457628526428294),(339,140200283357359),(340,120411020517526),(343,136354744041584),(350,102262634979373),(353,1582186420220897410657437207363590),(362,797232803100295327),(367,102266661511197),(368,1139532212296941592),(397,16711630906),(398,1396149973036613654),(402,102815948365981),(403,810740299487322164),(405,69823915646403679268290728),(416,1135007173198749750),(440,3874403277071281158368234816307345),(441,105015240040582),(470,9297974257601974779969),(471,123159933714528),(473,11437512782895235981337),(474,193137991266184144307630505990),(484,9335061429123290472544),(491,529902416893187352010507395218),(493,970648358311206202707257393174),(494,100065961246871),(497,139654888595501),(498,139654889570357),(506,1531340431739609141),(507,3763523139640452431888),(508,102767402561860751554420756),(509,108312768168070),(510,13355991186),(511,116009349562502),(512,124805442584710),(516,3726656680787848871941),(517,11953940561512800755716),(522,116561924391109),(523,125358017413317),(524,136901345747107),(527,179227241021511),(528,15436677319),(530,14362935495),(531,15436792007),(532,126456052408487),(534,16120290017049341418877945700587715991304630584971947308793860),(536,16040444007),(543,77077322877537877161648180),(551,130854770163776),(552,112710814679174),(554,869299743993495686),(555,120407396073606),(556,10872832007),(559,1585320401457225760),(560,130869429954477903000576008),(561,1531270608053706772),(563,9150400302811999830056),(564,65288783485265699161686164),(569,116561655931021),(576,153826074712310752356334116195437035700228),(577,114912656949392),(578,10872832079),(579,139103053308061),(585,12396716465226405969936),(587,7969916788280210366600),(590,123159329734856),(591,101167217877155),(595,692763570505364143700780828504897687762493551351422910470),(596,12618104424505784590406),(597,124258908332213),(604,981902380739747986),(624,102766590603372090587054165),(628,8523413684433464918181),(639,136903761911961),(650,1031427131354554541),(656,11806208975237504245777),(657,1582191373794258791636246970105860),(669,14020088513050473832525),(678,139103053717600),(689,1135030266232471708),(691,1040450275608436886),(692,76774906955183586295390348),(693,2150175607069896720337866078683142),(696,1576312102422495262),(716,126459139874978),(719,1135023667215499317),(720,1031439776610664613),(723,8707903660212067082409),(739,139653278392393),(757,124826092376219787239112746),(774,11402871342433314777943538126446202038165844958301736591682278238153998342),(776,1116985074148745256),(778,17047609518),(779,120409074008211),(783,1139532214645792832),(784,9335038892430503157908),(785,1116978477548396597),(791,302093036513265115335368261654),(807,136903694672041),(809,1121502421899878560),(818,139104060350560),(826,37783396411918896077242388),(827,7708157517829964115542581627363348),(829,14351864145614343290884),(830,14499438098204019703812),(831,14647012050793696116740),(832,1582191371073917402547305542893572),(833,14610172612439680614406),(834,15089787958356128956422),(835,37783433413511580186583125),(836,13023932792477858709526),(837,3514709),(838,3547417),(841,3252489),(842,9335119974268373672000),(843,14351918195407746891782),(844,14462598659850004201478),(845,15385134061506068627506),(846,14794640053176776130566),(847,15938536383717355175986),(848,1121498019557539892),(849,3481969),(853,3449113),(854,9150593902614287687687),(855,8449410519962276364451),(856,3219739),(857,3547421),(858,66498742336049359281397801),(859,3186983),(860,3252519),(863,2271823009066154195719340926566406),(866,1026913082138304552),(868,123156577591392),(869,104466155282579),(871,3449143),(874,3547447),(875,3383611),(878,1139537714687156397),(879,109962035609672),(885,3547457),(886,1463722111738232862),(888,3219781),(891,9335119975916029411356),(892,138550948823105),(893,3514697),(894,106115154411564),(895,14499618272979467206722),(896,14610298737421724516418),(897,15053020595190753755202),(899,9187293793158845071384),(901,9150400301163202388088),(902,3449173),(903,102265051390005),(905,3383639),(908,3514711),(910,94568872820780),(914,92369849565224),(919,3514721),(920,17046978706),(922,125355198398564),(923,14631403655),(926,89070912028700),(927,1135023666812846133),(928,15237560108916392214578),(929,117658617004118),(930,116559105376340),(931,98966919331892),(932,105563989098560),(935,100063678742569),(936,125355600846960),(941,136350314676344),(943,68310876637341842658328739),(944,89070643593240),(947,309521886043776930732528926745),(948,138549337931900),(951,123156175143008),(960,1121498573139058753),(961,69823915515782244624121992),(964,12617996332616766644249),(965,117108458356764),(966,12953542768),(967,8117526748223207784582),(969,1139532214645030940),(971,119860996178004),(972,529870376669163829950157144080),(975,631417430156519947475606462598),(981,4464643543925357289497),(994,14499591243684718878724),(995,986391133604241542),(998,995415926722871430),(1003,729669461565677620),(1015,1396149973036736534),(1018,119860458913820),(1033,990909029164671124),(1036,119860459012136),(1041,9334867745196685008940),(1051,7121285486748617646214),(1054,119860459044908),(1068,756673464190672936),(1071,119860459110452),(1076,626452067923619701780386725940),(1084,1026913082406707240),(1087,119860459126838),(1092,837768497610244161),(1099,124258908168355),(1102,102266662387777),(1107,1135006073418686504),(1109,12483231802),(1113,7859155233203050152083),(1116,119860459208768),(1121,138550546104385),(1127,58337570675921678262050950),(1128,140200283398314),(1129,1071983720075550921),(1131,5704785983),(1133,544986138285875268),(1134,1067470223769706644),(1135,564532698138107373520033136656),(1136,8117526774615312072845),(1137,986394433817075869),(1139,120409074065542),(1141,1391646373409366054),(1143,7121298991500185829529),(1145,9335083946572611223604),(1147,1540348728224423943),(1149,18776927646694034044683919624002150404),(1151,12544222867120810532893),(1157,9371815286439398416437),(1159,9408708773487305949344),(1161,121506639339669),(1163,104465887019143),(1165,124259512262803),(1167,136354073247864),(1169,138553096503420),(1171,1031445275377049801),(1181,1139532216055365696),(1192,9150616484391481917560),(1197,139654888693789),(1198,8523427186985137283222),(1207,125356540370998),(1208,8449599696438547857609),(1209,103374594995273491332653087),(1210,139654955802683),(1211,103367511400512091415044121),(1212,12617964804669589348377),(1213,7121285483450284155034),(1214,136903694655657),(1215,139654956843061),(1216,1013405584475791494),(1217,131403183644834),(1218,3416373),(1219,7010591510957521100953),(1221,2150158270771006118228631549427716),(1222,1008916278968885344),(1223,139654957080672),(1224,3416405),(1225,77078171400728273652482113),(1226,1139533864718540896),(1227,19647332181193240051105812),(1228,1697892797807722528),(1229,126459139874981),(1230,1026915284316102803),(1231,3383607),(1232,16711590057),(1234,16711606453),(1235,869299193835290793),(1236,3088695),(1237,136903493353625),(1238,3416445),(1239,8707700969090300878988),(1240,51513264203524986388969750141889331220),(1241,12544817384603760893972),(1242,13356163251),(1243,112161730060429),(1244,12987070831177568067609),(1245,8707655931444088512657),(1246,959366238378950813),(1247,193140408490553001469529890820),(1248,16711868569),(1249,990910679572750483),(1250,1391662868097171476),(1251,17114341559),(1252,240188176125331214833752940564),(1253,8523427204580142293154),(1254,1040449724912951449),(1255,3547445),(1256,106115020169379),(1257,124259512524978),(1258,8449514108801221181593),(1259,130857387729062),(1260,124259109585043),(1261,3449209),(1262,119861063262405),(1263,74960153126162840892637228),(1264,117110337872019),(1265,29319919527918515348176964),(1266,37783433354953239219109968),(1267,136903493329049),(1269,2089023),(1270,16980287645),(1271,124825944698663512391999513),(1272,125908175700131),(1273,1031443625975373988),(1274,75263528301732461962002566),(1275,138554371711148),(1276,2150158270771006118235229424582662),(1277,4353710854811068604423),(1278,18740379584583234373206036),(1279,115460667646115),(1280,136903627710648),(1281,139102785282197),(1282,136903627808952),(1283,125907236061347),(1284,1031432079156879533),(1285,99517413482644),(1286,774704902177202220),(1287,833265447134494760),(1288,6899906537417474179206),(1289,102265454215226),(1290,7859114700806403817619),(1291,69219378967641615043338374),(1292,954858789118541908),(1293,628929157296944978227444760725),(1294,977391630326628436),(1295,833258850064728116),(1296,136902688047257),(1297,8412530542063915925548),(1298,139103590645933),(1299,102265050898485),(1300,8449401514412490408072),(1301,16980418733),(1302,797230050293841964),(1303,7121258459103539544200),(1305,106115020038291),(1306,101167217713299),(1307,7859128224799693914259),(1308,12544222866020157857812),(1309,869297544769233062),(1310,1531271707766587412),(1311,990912329042010260),(1312,1121506820281933977),(1313,17114341563),(1314,125357278396474),(1315,125906430894243),(1316,1148524020402372762),(1317,101167217844387),(1318,869292046204256390),(1319,828762948092846230),(1320,106115422715932),(1321,125352446558249),(1322,869295345141883030),(1323,119860458881048),(1324,1396149973036736550),(1325,7969898752437868626054),(1326,102816619552941),(1327,1387138925356941332),(1328,1031448573777617060),(1329,136903493492920),(1330,869294245496037512),(1332,88521357598816),(1333,58337423101966889293914246),(1334,16980222149),(1335,127008962543780),(1336,9187518998432269516950),(1337,124259243802771),(1338,136903694672025),(1339,1139536614974202029),(1340,139102919499930),(1341,129757876101316),(1342,6899884012822066233478),(1343,7932955736791659724947),(1344,463042169349179571497212215443),(1345,1031448573240746148),(1346,16711852233),(1347,3136315816840481808389),(1348,57430728741759516167766150),(1349,869297544769233046),(1350,1148524019731210374),(1351,828759099802149000),(1352,1148524020670529670),(1353,9408708773486634729606),(1354,102266124640309),(1355,25233924183),(1356,15301812265),(1357,25233924151),(1358,16980385949),(1359,64382716206258897103798408),(1360,136902687924377),(1361,1148520721666203798),(1362,2072669),(1363,11437512780695071825939),(1364,9335083949869669654692),(1365,869299194036609193),(1366,1008892086827352117),(1367,842274297670262934),(1368,1121502422235496612),(1369,554653661560417910808780963936),(1370,5030493195932348730587519055364216),(1371,58337054131054968615149713),(1372,27918278774),(1373,954862087452164245),(1374,11843354684208462405657),(1375,9371810785588483023009),(1376,1148522920890466438),(1377,136902688120985),(1378,1950088878778253332),(1379,1535757713060167700),(1380,105565599793205),(1381,8449437547608159887508),(1382,1135030262943187009),(1383,138550947881005),(1384,6494015113553259995285),(1385,125356808806458),(1386,129757741490339),(1387,1040449725517078678),(1388,1062975421309165769),(1389,102816619421853),(1390,1582191373794443236556237485244420),(1391,104466155413667),(1392,8080619764672686694534),(1393,37783433354953238615048212),(1394,139648446734401),(1395,69823915655417475727016104),(1396,12618104422856248696854),(1397,1441187619047350281),(1399,9334975827192111595665),(1400,85770027982876),(1401,206718655995932),(1402,990912329042010308),(1403,69822587350213885338714246),(1404,118761685827731),(1405,102262634979357),(1407,124259244089522),(1408,1040457422299799716),(1409,1139531116543770772),(1410,117659959255191),(1411,797232802361991302),(1412,102816686710948),(1413,8117549295912521187529),(1414,102266125385793),(1415,2072787),(1416,106115422937242),(1417,11437841569857289994281),(1418,1040457422434017446),(1419,7932928714643804045465),(1420,3514649),(1421,12483649703),(1422,11437512782895236112425),(1423,71334666952927559860641949),(1424,1031441426414936227),(1425,855785096552456355),(1426,455615133428830169469295992983),(1427,12544168821175362166809),(1428,544759510605645776477924524178),(1429,7932955738440927092889),(1430,544987237797503046),(1431,10330505466592283009044),(1432,435607956371035546270329286130333533806612),(1433,9408663734191557648528),(1434,9150652539580336504876),(1435,12544240884268099248148),(1436,10330613566177009647636),(1437,84628386469267435451236372),(1438,8707858611020311666852),(1439,76171514105143635567362132),(1440,7010605013509797552168),(1441,968375087236694163),(1443,30528955996465789566951449),(1444,1031448573240443021),(1445,1031423832416952468),(1446,1031430429688086697),(1447,16711688373),(1448,8523251547150365376681),(1449,8707786535833684967581),(1450,58337681342874771747242128),(1451,968391031631978653),(1452,959367887847833757),(1453,959367887847833753),(1454,139102852055084),(1455,136903493427353),(1456,12986944727638283100185),(1457,869292046472691846),(1458,75264155635161002522738824),(1459,11437373172956055093273),(1460,118211594469399),(1461,544987237797502998),(1462,11363649243207575085076),(1463,1031448573710500004),(1464,1531291499445788692),(1465,125907236061293),(1466,12544348973407935283220),(1467,1040457422232682660),(1468,783714856385847430),(1469,279803768724151291762180300820),(1470,10330559516384881221640),(1471,1144051206966386752),(1472,139652272201852),(1473,139654889734197),(1474,139652809531549),(1475,1144014922814136477),(1476,69218973125754596474650758),(1477,8301994210404001357972),(1478,139649252008037),(1479,11474406286437630132246),(1480,139650056855581),(1481,17046642729),(1482,17047027833),(1483,11437512780696078565398),(1484,16711950537),(1485,102816485245076),(1486,139654688415796),(1487,139654888595485),(1488,136903694753973),(1489,139650862653469),(1490,869294245227561108),(1491,614085967448973804700899147924),(1492,139642339205165),(1493,837765198806908986),(1494,869299194036592809),(1495,1121495824360308884),(1496,127007687327907),(1497,1116992224732848248),(1498,10330424393002091962376),(1499,7416419876731041923225),(1500,10330568524683177787400),(1501,8117346601489669456017),(1502,7416419876731041923217),(1503,8117409653533988520083),(1504,1040434329870999715),(1505,17176050852032711115006335839408131586418309006082948575993860),(1506,64080189707046046227693714),(1507,55616491376532992417751176),(1508,129665264115498192266797076),(1509,17114292407),(1510,106115691372688),(1511,77078319001719506744877180),(1512,102262970908725),(1513,12618104419007823659030),(1514,12618469227620205240342),(1515,1531291499445788740),(1516,55616823408919120069165201),(1517,12544200348022356475909),(1518,62870636635070971071570060),(1519,112161729912969),(1520,140200685731974),(1521,1121495824964198548),(1522,17047519273),(1523,1148522920622030982),(1524,1026906485067948060),(1525,1148518520494489624),(1526,105561236963369),(1527,774711503005229100),(1528,3088737),(1529,869295344739131526),(1530,1040457421158719657),(1531,995415928669397190),(1532,1582191373794258791633498526580740),(1533,1531274456680013844),(1534,7822234731705210650708),(1535,1116978477548445755),(1536,20871848054),(1537,1121514518205620405),(1538,105564391546944),(1539,11437661434118532382758),(1540,138551351525429),(1541,869291496448434329),(1542,114860497212369227316109332),(1543,1531345382561980498),(1544,1144019321196298385),(1546,7084364968756828586048),(1547,117659958976631),(1548,104466155479194),(1549,995415926924337330),(1550,1139532214243139642),(1552,900818889104326697),(1553,1387199398630826004),(1554,869299743993724972),(1555,1135009369000779805),(1556,139654621216887),(1557,864783495552966720),(1558,8264956589474239889504),(1559,1135009371148746817),(1560,125353386254449),(1561,1135033010379825176),(1562,2292174757820739162940200003551238),(1564,101167217746067),(1566,16711688375),(1567,138551888248956),(1568,5030515483991470279207996773105816),(1569,16711868617),(1570,1134992876326363195),(1571,1139510772893687862),(1573,9335119980317432512564),(1574,136901480063140),(1575,10330613552982870097937),(1577,93393098625440303915671572),(1578,954852741670437013),(1579,51343196109873635959484802685452058630),(1580,129757876101284),(1581,12544222866021097381913),(1582,75262716644993218741010476),(1583,1540348728224424015),(1584,1008892082800304153),(1585,69219378954113222767190150),(1586,64684320575458385446764693),(1587,153933305774087),(1588,7121271975400248180870),(1589,9187347844052364296326),(1590,14228635732),(1591,14227767359),(1592,105564995911839),(1593,1062976521022054601),(1594,1531277205727518740),(1595,136352395354232),(1597,869295894964731967),(1598,4645231397704560354186831107629076),(1599,17047724189),(1600,5030493192607359946244923663122552),(1601,9297974253752610160668),(1602,1135044007576477755),(1603,1121495824964231321),(1604,186922681524244),(1605,193520556695584),(1606,97867407704198),(1607,9334867747945464070185),(1608,6899911045415953473560),(1609,74960485181075215837495444),(1610,106115154485396),(1611,153933775577095),(1613,815240603533221972),(1614,981896881436541108),(1615,106115154485412),(1616,819754096349077556),(1618,98966516015163),(1619,102266795630643),(1620,14631403632),(1621,1139541013222342768),(1623,9408708773487305965718),(1624,1062975419295498403),(1625,1062975417147867270),(1626,421969742677092898114105378711087295365124),(1627,138546787590185),(1628,124259512541362),(1629,837768498012233768),(1630,7932955736241769693353),(1631,186923151433795),(1632,12148170806),(1633,193520556802127),(1634,15168061523),(1635,8264956585624875040796),(1636,12148170864),(1637,99516809379952),(1638,37783433354953238614933524),(1639,1139530564975902900),(1640,1139531116677914781),(1641,1031425481885761709),(1642,12148170810),(1643,120960977117331),(1644,959372835784401053),(1645,386269332112014665571836854288),(1646,982950083301382103002163331078),(1647,815240603533221967),(1648,98964436025403),(1649,8449356444876615106632),(1650,1139541012483276844),(1651,954868682508107835),(1652,1531305792627163204),(1653,93696104699460626004828182),(1654,8338788606713825362083),(1655,8707732492637753811089),(1656,8707678449438735253604),(1657,1121514519010910377),(1658,8117382631936224288908),(1659,106390084321065884673318929),(1660,136351590015096),(1661,99516809453715),(1663,1031425481885515820),(1665,250089580634908431006122016776),(1667,6899897528018926927900),(1668,8523413684433464918178),(1669,101167217672339),(1670,102266930438209),(1671,2892057),(1672,77078208348275562740187270),(1673,990912328638914717),(1674,14499438109751106387972),(1675,824258248752439446),(1676,124259512311955),(1677,963870387829194903),(1678,819743653069250706),(1679,138551350435869),(1680,842274297536159913),(1681,136903694753975),(1682,17114341535),(1683,140200484659367),(1685,11363649259700249575429),(1686,1121499123700572329),(1687,1031448572636602537),(1688,138551351410741),(1689,837768495126552628),(1690,102266662002753),(1691,7859258841836089974932),(1692,16980386005),(1693,1031430429688012948),(1694,1585320401456734217),(1695,990910679572963476),(1696,127008962560166),(1697,119860459159610),(1698,1121514519011147974),(1699,815244451554738204),(1700,69218973125754597615673497),(1701,84628386433217747979804692),(1703,6287752498754880331020211216056324),(1704,2089190),(1705,9335169524312118607992),(1706,869294245496037524),(1707,250093207596888775321025060889),(1708,1139531116745236628),(1709,12483076154),(1710,16711688361),(1711,8523427179288354660498),(1712,954846687443263509),(1713,292170473846215003929512673288),(1714,16711868629),(1715,8449478082752980951085),(1717,69823915659915026832359586),(1718,869295894494970001),(1719,869295894494945425),(1721,17114644673),(1722,16711688345),(1723,1531362967366049812),(1724,11806353092076257017881),(1725,7379526384735130779800),(1726,6678482549341814095912),(1727,16980484301),(1728,16980410540),(1729,16711753881),(1731,990910679707459780),(1732,1139537714687090857),(1733,12618104422856248696902),(1734,136904634474695),(1735,828761849185280169),(1737,9335083942173356621987),(1738,1040435979809480854),(1739,1135032458745028649),(1740,136901480063124),(1741,136902688022681),(1742,292183169190877664491053121606),(1743,16980336797),(1744,8449437544859045273766),(1745,102763306790158905553362969),(1746,16711606441),(1747,12544348967910376710169),(1748,16711491737),(1749,118780098020886115820675078),(1750,7971680246349215079729945590693894),(1751,8302007727800892956829),(1753,136903694655641),(1754,8117526769666905841817),(1756,864790646271262784),(1757,864790646271303744),(1758,9335169524311380041848),(1759,869297544769233072),(1760,1040457421293019305),(1762,66498890031626628634001542),(1763,1031427131153162388),(1764,7822284272946888998961),(1765,7896071249241727221809),(1766,6789221573774440579100),(1767,828762399142289462),(1769,1148522370128240802),(1770,1144013822497169554),(1771,828761848245362753),(1772,138550546104379),(1773,8523220020303370723478),(1775,864776898751234107),(1776,101167352135815),(1777,8412688192243150422164),(1778,7859155234852317593747),(1779,119861130395734),(1780,1040455223410761878),(1781,140203169136814),(1782,100617461899412),(1784,9408708773486836031622),(1785,1135009371953569832),(1786,828762948696850591),(1787,8301877105817029943443),(1788,76471199463489512420106292),(1789,7121298997547499757702),(1790,842274297670394025),(1791,139653480751302),(1792,136351724232824),(1793,1144015472569950354),(1794,1144015472569950365),(1795,1144051206697853085),(1796,9297974255401676275756),(1797,8043622687135627444370),(1798,17047437516),(1799,954868686601748533),(1800,8449581680390569533588),(1801,138550948757569),(1802,10367507065323370291225),(1803,124258908332195),(1804,1144035258342580277),(1805,1144017120562225307),(1806,76774906955189633609343124),(1807,9297974259800998035580),(1808,37222846487515946744272974856313798803),(1811,7121298996998347890838),(1812,124258908332179),(1813,986392784549593245),(1814,15385147566806989971476),(1815,10330613552982870114321),(1816,1031423832416870548),(1817,12544348973407935168532),(1818,9335038892430503157900),(1819,343041848540521826656499617527838088003718),(1820,8449568153097066619037),(1821,6494042138999314997388),(1822,127006881947811),(1823,864790645600100416),(1825,869297544165146778),(1826,1148524020402372778),(1827,869290396399902854),(1828,12544200348022960726041),(1829,1139532216055283766),(1830,102816686710932),(1831,8117486221324723634324),(1832,2072781),(1833,68915450200581002192322588),(1834,9150440847304347811868),(1835,15302459433),(1836,869294244891959449),(1838,1135012671427887157),(1839,6789226075724599992467),(1840,824258248618221716),(1841,1067479020399337635),(1842,959366238043398301),(1843,16711852185),(1844,1139541012483776675),(1845,10847144907794660253733),(1846,139653278474343),(1847,9335047908976412041260),(1848,959369537316626589),(1849,117112149655686),(1850,66800973817955370804969525),(1852,1135012671294603304),(1853,815246651652546713),(1854,571997517122971441599870042246),(1855,792357794110791564582921420848),(1856,11437373172956055117849),(1857,100617461932185),(1858,810740296265924657),(1860,828761848849703060),(1861,1008905280966885441),(1862,1139547059998621724),(1863,138546787426345),(1864,138553766936617),(1865,125908712857797),(1866,71333006696414731956347029),(1867,102262970974261),(1868,32071134673644622428321234520367431733),(1869,75263454559794363964235922),(1870,810740299487551540),(1871,1134992876326314037),(1872,7121298991500185804953),(1873,105559894786089),(1874,125357210992681),(1875,136354743484457),(1876,37554585544326720830197337870600110220),(1878,1031430429822329001),(1880,12987016787981436035104),(1881,125358956970084),(1882,864783495015768128),(1883,109964049055808),(1884,842274297670320278),(1885,71333486338787744800850060),(1886,139103053717532),(1887,1135028610454421532),(1888,121510330343571),(1889,1135001672419385373),(1890,8449599696438547783828),(1891,74959525675627517491986504),(1892,1040457422098325673),(1893,828761847171620929),(1894,8117526774615044055188),(1895,76170185777458886856572993),(1896,69822587350208937536323718),(1897,139104864895072),(1898,1535756613347213332),(1899,100617462063273),(1900,1013430327111540893),(1901,109962438058024),(1902,571997516532545009258778001554),(1903,8264970106869990498400),(1904,1139547059999383672),(1905,84628386424216047893815318),(1906,125355600846888),(1907,139654956744769),(1908,139654957080733),(1909,828761848245592211),(1910,102262634881053),(1911,76170591592311111440662593),(1912,9335065932722917834780),(1915,100617461751848),(1916,138551351279669),(1918,900808995714768997),(1919,1144018771507519645),(1920,118477608307068424572575750),(1921,139104864895004),(1922,824258248148123688),(1923,139102986543277),(1924,963875885588340800),(1926,139101979648157),(1927,109964048506944),(1928,139650124816537),(1929,1144040210776236178),(1930,10330559509787811454981),(1931,1031440871222575148),(1933,7896062250293172306071),(1934,64684541954404968146813080),(1935,77076917049170455246028952),(1936,1031448574113259684),(1937,100617462030484),(1938,815249950388797484),(1939,139102516117532),(1940,1121495824360177708),(1941,139653345673260),(1942,127005875396777),(1943,139102449279060),(1944,139102448680988),(1945,1144053408404865052),(1946,124258908332215),(1947,1148541063234584630),(1948,121510330073116),(1950,1026915277939769385),(1951,1148554807130169397),(1952,1040457420286353577),(1953,56523960545025250742829084),(1954,864759855247564864),(1955,2271823009066080390728097823064070),(1956,815240603533222000),(1958,968391031967523014),(1959,815244452360765552),(1960,136347495735337),(1961,136354743648297),(1962,13422764073),(1963,292180146544188121310654791688),(1964,139103590523037),(1965,109962705862697),(1966,6789217065227010801692),(1968,6789217068524471943208),(1969,139104865656952),(1971,463045494190349374123116134428),(1972,9150580473189266333816),(1973,1031441426414936228),(1974,9150400301162933714972),(1975,1148520721598955670),(1976,136352864600105),(1977,139654957080789),(1978,17047724245),(1979,9297992278594801811496),(1980,815242252061605928),(1981,8338770595614253400198),(1982,1031423831544316016),(1983,139103590686785),(1984,74960190033175533908598904),(1985,74960190033175534646796408),(1987,9150400307211321622648),(1988,1017933924859789482),(1989,124805643911302),(1990,1139536614504374429),(1991,824258247879131176),(1994,68008977250850352933437468),(1996,1135044008784920662),(1997,1117018610058854465),(1999,66497819940298878983766128),(2001,66498963701488990584733843),(2002,139103321882676),(2003,76471199697707483127488564),(2005,9335119974267702583350),(2006,139103322087597),(2007,9335065913478242377756),(2008,139103523577956),(2009,9335119980317432447020),(2010,25692072022790019326615574),(2011,8744788135111843749940),(2012,9150544426797242687608),(2013,842273747780346025),(2014,11806425149670294757393),(2015,10330559522981749661718),(2016,7971754532725210340484412470247428),(2017,55617081717386495296479377),(2018,756688308403052568),(2019,125357748953229),(2020,1116958681775538200),(2021,76471199679666695801569324),(2022,65893357053016709761564818),(2023,864793395117391900),(2024,6789217063576871780380),(2025,76473081265603003850457116),(2027,6789217052031327764520),(2028,981896880899375238),(2029,842272647731814548),(2031,7010605021757409927318),(2032,1531345375180005396),(2033,8523251546600475345065),(2034,126459139874987),(2035,8523251546600273944726),(2036,7859128216003466666008),(2037,56523960545023601475387420),(2038,37222704510648721182580007225554796691),(2039,61662227405367843709190168),(2040,69218973125754595333841030),(2041,9150544416351278243960),(2042,6899897530218219479124),(2043,828761848245624916),(2044,6789217065776767541332),(2045,8265100700813488201824),(2046,8412688192242478907539),(2047,8449451058406706356308),(2049,1035951073020084265),(2050,571997517159864928098424635560),(2051,1445689568937689110),(2052,959369537115160733),(2053,8117553796211532824727),(2054,9335047913926362038324),(2055,1035913681101463580),(2056,11437373172956323569689),(2057,9187433411345504247892),(2058,9335029899526711738549),(2059,16980287584),(2060,9150648035978226319480),(2061,9150409312211687325816),(2062,74961850384259005312835704),(2063,614076294751005180472480538776),(2064,421969743184182849975524084990973204103172),(2065,89070643503128),(2066,115460667695267),(2068,6899897530218219479152),(2070,102262970974273),(2071,9150593910311540416537),(2073,7010605020107605516340),(2074,9298154421375527026716),(2075,14631403698),(2076,139103053430941),(2079,614076294640320210781328310420),(2082,139103724937421),(2084,7010605019007355691142),(2085,76169005158803374520844328),(2086,9408681751889541742758),(2088,206720401309817),(2089,15237402456538739040281),(2091,118210788769875),(2092,76170850044911815545028680),(2096,10367633167212649619481),(2099,109961632096284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5860ba807f02e1 0x1b2c1bd83cf04d5 0x7ec1d683f38282 0xbac0388311075b) (w 0xe6415c904a80e3 0x7740718245132e 0x7941858365062a 0x4341ba83d703ae)) (q (w 0x191446b84bb07be 0x23405782eb008e 0x33120eec151019e 0x1b4185817f03b6) (w 0xf3456083650682 0x33c04681cf03ba 0x19141ef810d015e 0x24c02382eb02a2))) (q (q (w 0x2360388acd0342 0x2344049c1d71ba5 0x324c1868365079a 0xf7c0868071011a) (w 0x1c602382eb0c8a 0x264425f905709c1 0x2bc3a680290a6a 0x32343b783fd0ed2)) (q (w 0x3d9c67d83111536 0x54411c82051a42 0x236175832504e2 0x33c7a1821d1919) (w 0x54432283df021a 0x234175832504e2 0x41220bfc04700e2 0xc341b283cd122e)))) (q (q (q (w 0xf7c086808d02fe 0x1c419280470c8a 0x21aa038c10305d6 0x10fc461408d8bca) (w 0x186c039410380e2 0x130c7168115002a 0x5fe29a85811322 0x1b04343861b0589)) (q (w 0xc847e082910c4e 0x1d1a0edc63d063a 0x38c0758863024a 0x5fc05780bf03b6) (w 0x1a343978e7f0b02 0x1d343aa899f0dd6 0x4144036874b0eae 0x4341e68ac110a2))) (q (q (w 0x215c3bd877911ae 0x11c461832504e2 0x8e443785350342 0x40c43288c32066) (w 0x234453410380e2 0x1c602380710206 0x1ac4c082cf06e1 0x49627587428207)) (q (w 0x331c0d0817f07c1 0x1bac3a688d7015e 0x1d5439787570d1a 0x40c3cf80de83b7) (w 0x297c4a081e91db2 0x1d5c4cf89cf1d02 0xf3c17e810d0e96 0x19cc32387b107a2))))) (q (q (q (q (w 0x11c46b84bb1cba 0xf7c69880c10036 0x34c45e78071072a 0x37e038839507be) (w 0x297c10881e91661 0x39741b0810394b2 0xbf446b83df021a 0x3f9c6f541dd8182)) (q (w 0x77417883cd14ba 0x273c3468ee301c6 0x1d2c3ab899f0dd6 0x37c4a686470342) (w 0x34c400d80470c8a 0x37e038839507be 0x267c37585211969 0x235c323874b0eae))) (q (q (w 0x1d5c0f88ac483bb 0x30400d864703ba 0xf7c72e81e585b6 0xe544768921008e) (w 0x1c417e80df114e 0x13d427240719796 0xe0c0e640df8942 0x87673185aa83e3)) (q (w 0x267c18f85cb043d 0x257a122c63d0e96 0xae62e585e320b2 0x16c35d82e30489) (w 0x18f43a5899f0766 0x38c15c8964858b 0x267c5b383211282 0x18f446b8a9b0e96)))) (q (q (q (w 0x22b444782e3008e 0xdaa1a0c07103e2 0x1bfc0e981390cb6 0x1c8438f867f0d62) (w 0x14bc08a8571017e 0x1e457580750a66 0x1d60d088d707c2 0x18344fc825f0489)) (q (w 0x26443ab868d18ea 0x16c35d8b670e9a 0x267c18f82910766 0x3ac431e82e30e96) (w 0x4e654d87550e5e 0x36ac0e78cfb0ed1 0x8e410286bf0272 0x1a644a688ed04e2))) (q (q (w 0xa443d789210766 0x2a6c3a5899f063e 0x91631e88ad05c6 0x9144148f1503b9) (w 0xc841f080e500ea 0x1cbc1d98b67063e 0x267c36b86eb0d1a 0x6843a587570eaa)) (q (w 0xb8c1a0894d1536 0x1ebc456888f0c7a 0x235c0f8892111da 0x384c37c8151008e) (w 0x1c40f8424580e2 0x91476b8e1283e3 0x20a2038c0710df2 0x11c0388245996e)))))) (q (q (q (q (q (w 0x37a43f8407183e2 0x7c62e585e30ffe 0x345418f821104a9 0x2bcc3a5899f0fda) (w 0x1fcc34c802f0c7a 0x37c260425f8eda 0x97c01980150fe2 0x3ac3fc8801056e)) (q (w 0x43c57580e301ce 0x1d344c8868d022a 0x1bac46b83e10562 0x11c1cd8af30eae) (w 0x1ff42eb88008067 0x97e0578dc701bf 0x1f8c10280470066 0xce1cd87e50732))) (q (q (w 0x38c07581f10ff1 0x17aa0f8c39b008e 0x3f042408f01052a 0x14c433080151316) (w 0xb9429d84bf0982 0x189c315862d05ce 0x7c418e83210222 0x1db43f688d71002)) (q (w 0x1a343a5899f0fe6 0x1d344d689910eae 0x654023863d15e6 0xe6c3f38033033a) (w 0xe643f187e504be 0x8fa019c0470736 0x14841f082b515ba 0x1f8428a8be8832b)))) (q (q (q (w 0x19141ef810d06ca 0x5fc0578b9a833b 0xcc63087fb07c2 0x235c0ce8239040a) (w 0x1d341cc87e30fca 0x1cbc3ab868d0dd6 0x11c1cd8af30eaa 0x5fe2f288008067)) (q (w 0x1f8c0198fbb0fc2 0x11c1cd83990fca 0xf7c77c89650067 0xae44a0419d80e2) (w 0x1a347df80e301d6 0x18f40ce86470eae 0xcc4028047111e 0x6761ef80711df2))) (q (q (w 0x5421788fb00e5 0x28e403c858101ce 0x26443978fbf022a 0x1d343aa83e10d1a) (w 0x2a6c29b8abd0eae 0x235c11c819d129a 0x2ec0cc8921008e 0x3be4019888f100a)) (q (w 0x11c122807107be 0x1c41ef8ef90066 0xe0c3f440339796 0x1c40198c2f0736) (w 0x117c21984928067 0x1c8c38285710afe 0xacc63a869d0d2e 0x39c07588491292))))) (q (q (q (q (w 0x1cbc08a810f15d6 0x1d54375868d1322 0x40bc54d87570e9a 0x11c32288d70d5a) (w 0x3d3a038c033153a 0x2bc18881fb07e6 0x1bac1f082eb00e2 0x235c4458a9b0eae)) (q (w 0xb9466e419d808e 0x1a341908b3905ce 0x1d2c3ab80e7133e 0x1b6c31e8a9b0d3a) (w 0x20ec1d3882f0db2 0xb044218775106a 0x7c646b82bb056e 0x25bc6688f5910fd))) (q (q (w 0x276c3238a9b182e 0x235c0f883e10dca 0x5441b4865d008e 0x7c60198a9d05fa) (w 0x1bac057807107c1 0x2a6c1b287571c9a 0x4340f8888b033a 0x11c32288d707be)) (q (w 0x393480f8b9a80e3 0xadc073869c833b 0x1a347de83e11672 0x116454d87570dd6) (w 0x337c09d8ab31e92 0x1b6c0ce80af019e 0x1c41388325074e 0x191446b83df021a)))) (q (q (q (w 0x5441b4865d008e 0x1c60198a9d05fa 0x4ee43583911091 0x7c6417839110a1) (w 0x3d1a09dc0710275 0x29640f280e715d6 0x246406089fd16fa 0x9c4435888b11ca)) (q (w 0xf843a5899f0276 0x1a3464b88d70dd6 0x11c03890510eae 0x20b406081028277) (w 0x79646b81f11012 0x7c62f28fa71015 0x3940e880130d01 0x296452f83f501ce))) (q (q (w 0x7c406089fd16fa 0x235c25d810d205e 0x2a740e8cc970c8a 0xe20f8c0470066) (w 0x17f400a88870bb2 0x43478667147a 0x8fe43e8c970d2e 0x3a44418cd110fd)) (q (w 0x2a747868885047e 0x3045be810f06d2 0xadc0f281f110a2 0x4ec2f28fbd0576) (w 0x1a344c8872f07c2 0x1d544cf86eb139e 0x41443a587570e9a 0x1c41b0803311ae))))))) (q (q (q (q (q (q (w 0x11c32283df021a 0x25147ac83ae80e3 0x3a66cf89490bae 0x3a209dc5d71289) (w 0x11c03881a1153a 0xe5c40040718066 0x15042eb8ce501d3 0x3dfc7d886690cce)) (q (w 0x7960198071008e 0x1e400a8d4f00e5 0x1cbc08a8c5b0986 0x1d544cf868d1322) (w 0x1e63a587570e9a 0x14dc55e80bb1536 0x210c3f1883b105e 0x266457941f191ae))) (q (q (w 0x11c07481f0847f 0x14dc55e807883e3 0x222c48c89491536 0x7c40ce80af1002) (w 0x191446b83df021a 0x1e60f28071008e 0x7c61cb82bb047d 0x3efc6a580e70001)) (q (w 0xadc34689910e5e 0x1d2c3ab874d0eaa 0x2ec54d81a307c2 0x20ec4178537157a) (w 0x17943ba88430fc6 0x19b20d1c8d703e2 0x8da11fc601167a 0x1474211825503c2)))) (q (q (q (w 0x12cc15482a709d6 0x24dc11f83af1972 0x45407180eb005e 0x8143ab868d1f7e) (w 0x1fec442881f1536 0x2bc2f282eb0976 0x79403c81a3033a 0x1914019836900e2)) (q (w 0x78608683df008e 0x43c07380eb0001 0x1d5434689910e5e 0x2a6c3a587570e9a) (w 0x179432286ad205e 0x311c000c2c1056e 0x235c0f882b103c2 0x1e40d1819d015e))) (q (q (w 0xcc1b4807103ca 0x4341ef80470c8a 0x7c654d8c4683c3 0x7841f086e513b6) (w 0x235c0f280790346 0x1c41b48033008e 0xe5c1c887e480f3 0x68c506882c8347)) (q (w 0x7961c9880083c3 0x8de038807910d6 0x3e9433483931de1 0x1c401981e11f5a) (w 0x774039423f80f2 0x7840e887e6848b 0x1a344e7874b133e 0xadc7de874d1322))))) (q (q (q (q (w 0x41443ab86eb07c2 0x4432425f91ae 0x97c05d839310a2 0x41443ab86eb07c2) (w 0x1e40d1823f046e 0xda4019804711ae 0x3dfc06f407980e2 0x1c403c819918c2)) (q (w 0x1f8a038c033008e 0x3f7a03cc7e11dae 0xbc41bb8cbd020a 0x1c65e580708347) (w 0x8de454837f1091 0x1d435f8f1517f1 0xc8418f80e50522 0xdfc17183b316ce))) (q (q (w 0x1cbc1f088a911ca 0x267c36b86eb0d1a 0x40bc3a587570eaa 0x252431e89fb0c8e) (w 0x11c32288d71116 0xcc54e815100e2 0x8fe1bf81cc80eb 0x211458a85e31071)) (q (w 0x2fc81088470bae 0x3ef46e582110272 0x1bac5b3831f07c2 0xb8c3a58757133e) (w 0x20ec418863d1536 0x20bc4218775106a 0x235c11f85e507be 0x8fc000887284bf)))) (q (q (q (w 0xa5409c8c46852b 0x43481f80af1912 0x26442f2864507be 0x1a3464b8fbd0e9a) (w 0x235c3ab86eb07c2 0x7c43aa872f1916 0x33ec3b742a784be 0x207c1628205039e)) (q (w 0x325c45188851222 0x4920e7c7570d1a 0x2d9c19080e307fa 0xbb41778cc10c7a) (w 0x73c15382d90c6a 0x1bac1f08fbd056e 0x7c43a58757133e 0x235c03a85e504be))) (q (q (w 0xcc54e8071008e 0xf24512813a80eb 0x25241bf88431e1a 0x2a7403a81a11146) (w 0x1d60388033008e 0x21aa092c0711151 0x1d4092c12506fa 0x228c1be8864839f)) (q (w 0x22846538b6683e3 0x218a12fc85310e6 0x97c1be88512022 0x624335425f91ae) (w 0x74443941898aaa 0x273c3a5899f113a 0x3ef43a689910d1a 0x1d5c37583e1056e)))))) (q (q (q (q (q (w 0x21a20e8c8d720a2 0x18f417180bf2042 0x215c42888650272 0x6240e8837d10ba) (w 0xf847de8c9704be 0x1d5c4cf86eb0d1a 0x17948288cbb0e96 0x11c46b83df039e)) (q (w 0x1c403a889d0066 0x97c0c481f0839f 0x684828874b133e 0x11c1ef8075039e) (w 0x8da03ac0710066 0x1c40238f05191e 0x203a0c4c03300ea 0x3d720e7c8311dae))) (q (q (w 0x7460a888090672 0x8fc0e88ed71045 0x1c402381890bca 0xf2203ac03300ea) (w 0x1d409241898aba 0x7461be8df8824b 0x7c64d7804900d5 0x11c09281d10399)) (q (w 0x1d603880750066 0x19a41c085411a85 0x4965868fad1f5e 0x2ec1f081cf0529) (w 0x22a43f48abd0bca 0x2c3413888d71146 0x1ffc2eb8fd2839b 0xc7c05f8add0436)))) (q (q (q (w 0x4e431e82e30642 0xf847de87e7056e 0x267c37580790fc2 0x1fec3a587570bca) (w 0x1db43f98af31002 0x235c0e683810fda 0x4946308b0d04e2 0x1c403a8033008e)) (q (w 0xcc16f8fce8067 0xce1ef807100ea 0x5043658abf06f5 0x5046fb8d991c6e) (w 0xc9439880cf19f6 0xf7c4b68399109e 0x25ac17587b50976 0x173c5e140478066))) (q (q (w 0x241c47889251122 0x1b84389899f0bce 0xf8437286ab1e2a 0x20ac4b382bf11ae) (w 0x1c6019894f0342 0x241c0388c0313e9 0x2a7441589670bce 0x4344b580471c0e)) (q (w 0x1cc2023c0330f6a 0x40fa038c3251bee 0x19140a882eb03b6 0xe644278071064a) (w 0x224454d810d07be 0x77203ac0470066 0x1d478a819505ca 0x1a34038894f0342))))) (q (q (q (q (w 0x1d2c3ab899f0dd6 0x235c4488c291536 0x11c32288f1124a 0x1c60198399109e) (w 0x3a2203ac0cf0e61 0x371c4ac8b8d0672 0x213c192807100ea 0x1c602380330732)) (q (w 0xcc0388a9d12d9 0x1bac5d483e080e3 0x253c0d086470eae 0x30a446b884f00e2) (w 0x1c601980470c8a 0x1c419280750339 0x11c32283df021a 0x2e4c02340718066))) (q (q (w 0xcc0388b871056 0xe5c0f9884e808f 0x11c403839b12da 0x2d944b040718066) (w 0xcc07585cf1286 0x300c5fd8942824b 0xbc24481251122 0x130c08a85810806)) (q (w 0x1ba44c886ab0e5e 0xf847da86e30dca 0x20ac2f382bf120e 0x66446b8d2d12ce) (w 0x14dc1cb884f0176 0x11c4038071129e 0x18b412241258066 0x45451c8c5b002a)))) (q (q (q (w 0x1d5434689910e5e 0x2a6c00087570e9a 0x23c449288911852 0xf8429b83970176) (w 0x25ac0cc88d7157a 0x2e52000c033129e 0x4944b580011dae 0x201c1cb884f00e2)) (q (w 0x60198369008e 0x22bc1c1897512d9 0x1cc2000c0330002 0x11e1928f8d0016) (w 0x7b40e988eb0601 0x129c02d86bd04c2 0x24943d982c1056e 0x11c4ac896711e2))) (q (q (w 0x213c1be88af1e1a 0x39c12e82db0722 0x3040d088d713fa 0xe4c4038a9d129e) (w 0x443883df1706 0x34f401c40718066 0x19ec390868f0ae2 0x4540f6842d0cfe)) (q (w 0x1cbc52f8d2b18ea 0x1ba44c289910d56 0x1c41f086e30dca 0x27f412e80e501ce) (w 0x23c43d988d705b6 0x253c4b381a10182 0x3c340238959153a 0xe44427837d115e)))))))) (q (q (q (q (q (q (q (w 0x21c45c18393100e 0x1c601983df0002 0x28044838aa5166d 0xd1c786804712b2) (w 0x383466b8e20824b 0x250c5fd852d0e62 0x2a74192810d024a 0x496178882b1e1a)) (q (w 0x258478680471cd9 0x3b8c0718eb90452 0x30409287110d1a 0xe4c4038a9d129e) (w 0x20ac1a3837d115e 0x213c4b380711122 0x44388b830722 0x25642ed803307be))) (q (q (w 0x2e0c4b38f0d008e 0x213c1c9880707be 0x21c41be88af0722 0x922023c0330002) (w 0x1a34081407183ee 0x1d5c4cf86eb139e 0x6c46b86470e96 0x22444b588710182)) (q (w 0xf7c08683610066 0x259a081c001008e 0x3ccc70c81258bae 0x2e0c1c981030342) (w 0x25ac000887107be 0x15a2081c033008e 0xc944a78f33037a 0x2c9a09cc8070092)))) (q (q (q (w 0x2564316801f002a 0x23c40f482070602 0x256200fc82b0182 0x7c4dd85fd024a) (w 0x273c167806d16fa 0x1d5c346874d1322 0x6c023896b0c8e 0x201c3da81031422)) (q (w 0x213c1be88af1056 0x21c45c183930722 0x68401983df0002 0x20ac0818a110272) (w 0x201c1ef8b830f6a 0x22bc1c8884f0726 0xcc000887106fa 0xcc023896b1726))) (q (q (w 0x7e1cc89688003 0x2d645fe40339096 0xbac1a98c391fee 0x2022023c0011186) (w 0xcc02388290732 0x449740339c26 0x4c410183f2808f 0xbea081d00905d6)) (q (w 0x151c41e413983b2 0x27b449841958ab2 0x206a0cec0330002 0x736334855b2026) (w 0x7341c889ed10c1 0x6760008033033a 0xcc0ce89ed107d 0x1b2c7ec40338002))))) (q (q (q (q (w 0xbc41e68f591c56 0x7361a38a04833b 0xcc0e8c3971005 0x74442541d39096) (w 0x20141cc87e283a3 0x76c1cd8ec283b7 0x27ac12e41db8066 0xd4c80a864c83bb)) (q (w 0x1fdc0f9cb0d03c2 0x76c0e980330002 0x86e1cb883e83ef 0x77211bc0011aca) (w 0x268443081dd8172 0x66400088811252 0x74c0fb81f3046e 0x20220ccc03303b6))) (q (q (w 0x6640edc7e1072e 0x3d8c49841998066 0x36940cc41f38002 0x151440c419983a6) (w 0xcc0cc81da83a7 0x25a408689928067 0x76e74985aa8333 0x25a40cc839510d9)) (q (w 0x8146eb419983e6 0x7ce000886106a6 0x7ca0fbc2f11e3d 0x66401983df0b3e) (w 0x7ce00089331036 0x40da11bc2f514fd 0xd4c7fc423f881e 0x92662288aa848b)))) (q (q (q (w 0x44378d2d048a 0x1ae42d8821e848b 0xc7417282910d06 0x1c4c4f78b6712e6) (w 0x265c08786a7133e 0x87e07586430342 0x62c12fc39b0fc9 0x3594431821f10ca)) (q (w 0x21743bd806b00da 0xf3c1e888510ef2 0xea40cc80331a5a 0xcc12286730f02) (w 0x1d1a0c5c19903e6 0x40cc1e881091bca 0x21bc6b2825f064a 0x7cc019810d1a5a))) (q (q (w 0x87e0c580af0332 0x1be405783531d9d 0x7cc0cc818b043e 0x87e32c88aa8317) (w 0x7de1a3810d03ed 0x7340fb8c851155 0x62e0cc81f30316 0x3440e6c3950ed1)) (q (w 0x916257903683ef 0x3fb212fc6490331 0x7dc0e6826185f2 0x434192825f0a06) (w 0x7cc0cc803307be 0x62c1ef8ef90316 0x62e0c583df1812 0x7361758c631b8d)))))) (q (q (q (q (q (w 0x3f320fbc39b0fc1 0x402406980ff13a6 0xbac1058dc7039a 0x3fac7ca8260839b) (w 0x7dc138815101b6 0x7cc01983df021a 0x62c453818b1052 0x7de4f08f7883e7)) (q (w 0x62c41481f32059 0x34b41c988608317 0x2bec0008f2f0fee 0x7ce0008f2f0fee) (w 0x394412fd00d0cd1 0x280c5d742919a5a 0xa561a982050c9a 0x27b414a83810fc9))) (q (q (w 0xa460f982911156 0x392c75e81dd1bcd 0x39443348c610a8a 0xa446b289ed1a72) (w 0x6640c5803303e6 0xa562ab8c9c83bb 0xa440ee8bcb1591 0xcc1ef81f313da)) (q (w 0x19a2019c1990316 0xcc40d8e5103a6 0x20fa019c0010316 0x66600089330732) (w 0x21120e9c16114f9 0x1f8c08181dd8bae 0xe644248e130736 0x40e46181990066)))) (q (q (q (w 0xbac40283ad2011 0x213470988c3072e 0x36ba081c1990206 0xcb20ccc4ad09da) (w 0x46a0f9c2e9066e 0xcb208dc1c31c8e 0x53a148c1d503b2 0x105a153c4b1095e)) (q (w 0x3c8a154c4530b42 0x50c1fd42b181b6 0x344c0e5805d02c2 0xace269840d206e) (w 0x151c15ac559206d 0xcec06d8cd90566 0x378a159c2e916b2 0xcec06d82b30a36))) (q (q (w 0xace1748b59067a 0xade03180fd07f5 0x2e9c2a385590019 0x36c10780071302) (w 0xf4c19d833d0562 0x57c50a8c8c8573 0xba40e58ba700ba 0xcec19e80db19b2)) (q (w 0xae4732832907aa 0x1ec41c187868573 0x6f44c089ed1756 0xf4c1e68cd90572) (w 0x3aec10742b987aa 0x53c002800906e6 0x114c2ac847102ea 0x36c15c8fc7082e))))) (q (q (q (q (w 0xf541e983cd0562 0x2c0410183fc8563 0x151c17482b48573 0x323419e8de0856b) (w 0x26f215dc2e90eb6 0xe3444942bf85d2 0xb0670988c91066 0xf34049c09306e9)) (q (w 0x2ca2162c2e90582 0x1740318f6f0396 0x399464680290056 0x12c425782bf058a) (w 0xad466c82e901b6 0xe0c50942bf8676 0x40dc0a18e1f0e92 0x5dc13c88d105d2))) (q (q (w 0x39944de82b302e2 0xad406d8cd905d2 0x146c20682c104f3 0x36c269833d099e) (w 0x336419d82bf056a 0x40244ff820e8567 0x146c20682790566 0x36c15f84d3099e)) (q (w 0xcf419c82b505d2 0x245c7c542798676 0xf348048f350d96 0x22c0f842b385d2) (w 0xac40e5891700c2 0xba406d8177041e 0xcec19c82b519b2 0x105c15b88dd0622)))) (q (q (q (w 0x133c2778fc705d2 0xacc15a80db09a6 0x53a0e5c279095a 0x114c0ba8177030a) (w 0xacc0e58009082e 0x134c26784ef1f8e 0xad406d8279095a 0x14041228dae830b)) (q (w 0xb020e5cb8b081a 0xac40b841f199b2 0x32340318917029e 0xba406d84b1095e) (w 0x349c19a4245856a 0x6f4158800500d6 0x5d40bb8105029e 0x134c1548fc7056e))) (q (q (w 0xad417480db048a 0x26f40e581990676 0xba406d81f11cca 0x12c3c74199830a) (w 0x1b2c56d8e2b122e 0x6140cc83cd06ea 0x12e15a82e901b6 0x245c0c2c20307fd)) (q (w 0xf3480486cb0566 0x12c71c82c105d2 0xad4334404b99b2 0x5dc4db82a68333) (w 0x66402541cb82e2 0x12e06d82e9061a 0x31c04c80970e81 0x4608781130022))))))) (q (q (q (q (q (q (w 0x2e6a04bc22103f1 0x344130409981a6 0x7c63e68e0a818f 0x1d240ff838b1065) (w 0x7e606d87eb01a6 0x181a122c3a30fd5 0x19b4705826188a6 0x7e444982451192)) (q (w 0x80c0eb883301b6 0x34c3a481ff060e 0x7c63c381f083f3 0x7c4419838b1125) (w 0x1fac0ff81d703f2 0xc1c06980db0e92 0x7e62ed88c083e3 0x19a2122c4f10849))) (q (q (w 0x17fc00542799276 0x24d400087de854f 0xac605d8d4a8553 0xcf4174823318c9) (w 0x91c1328e428467 0x25c40fe8e728567 0x16bc6a842b59602 0x19542f88662856f)) (q (w 0xb161aa864a857f 0xac216cc09d06ed 0x272445e42dfa0c2 0x1a7c36a8322863b) (w 0xcb670a82b08653 0x2fc5ed43418946 0xdc66d188bc86d7 0x107c01a8dad0de9)))) (q (q (q (w 0x85c10a8183004a 0x267c1918b670426 0x13743c487570d1a 0x3ac251874b0e26) (w 0x19242628636806b 0x2e46a541838b26 0x164410b8328874f 0xeb62ff88b88653)) (q (w 0x133211dc23b1cd5 0x3400583fb07fe 0x18c458543c98e6e 0x21142e2884687a7) (w 0x21bc1c787e487af 0xfd43878e9e87eb 0x35240fe83fc87eb 0x26c68e44059fe2))) (q (q (w 0x70422a4117822e 0x389a216c3f107d2 0x139a219c3c301e6 0x8ea07ac4b501ea) (w 0x26fc02d841d0d76 0xa5c4d8801300de 0xc04088810f02f6 0x1a34740832317a6)) (q (w 0x1c444cf8713139e 0x30416d801b0e12 0x1764462405b81d6 0x11160208256887f) (w 0x74e17c814103a5 0xffa226c0190815 0x87631884b1043a 0x5ca22cce631961))))) (q (q (q (q (w 0x35444b0445f8566 0x12bc263821c8903 0xfac1e08a4c843b 0x14dc5b0448987e2) (w 0x1174376840a8927 0x124c21780e7002a 0x43c51c8c750afa 0x1a344c8872f022a)) (q (w 0x191c3ab874d0eaa 0x5629b863d0176 0x28da073c2eb1c89 0xea4190442f85de) (w 0x114c0a28e4e88bb 0x12b427984ce8927 0x9940ae828a894b 0x5c2253c2470566))) (q (q (w 0xd5c21644c19d82 0xfac1688454898b 0x56c15944cd87e2 0x1041ab825a82b7) (w 0x17d42f781ea89c3 0x2d463a8e2d0cea 0x191c3a689910a6a 0x47c52a41eb8036)) (q (w 0x81c554411f9c8e 0x14d42f98c0c89cf 0xfac16984548a2f 0x9ba28cc357085a) (w 0x3dbc3da451b801a 0x17401580291756 0x14763bf806500c6 0x2864025839b0e79)))) (q (q (q (w 0xcdc3a483d90002 0x345c19a8de12046 0x1c01480051982 0x194031805d0056) (w 0xf6628e83690efe 0x1ec41ec83890ef5 0xe0439e43d98a3a 0x330419b8de08a43)) (q (w 0x17843d1452f8efe 0x1dfc15d88888a63 0x143a4851d06d2 0x66429042bb800e) (w 0xf6428e877f06ce 0x191400380050e92 0x345c44441998576 0x1dfc01580290332))) (q (q (w 0x143a4851d06d2 0x22220ccc239000e 0xda43bf81991dee 0x1c00287490a3a) (w 0x345c1be877a8333 0x6643a280010ed6 0x14743bf802b0052 0x66600380050e92)) (q (w 0x66419882e91111 0xda43bf802b0052 0x1c00287490a3a 0x19a42a487368053) (w 0xe143bb41999e1a 0x1474297877b0332 0x1cf20ccc02907b2 0x14bc3bd8199070e)))))) (q (q (q (q (q (w 0x147400380050052 0x6662e587a88053 0x30c215dca250e39 0xac3d287a91a82) (w 0x920ccc199005a 0x2d9c1918297042e 0x1cf2012c0eb0c7a 0x11b4241433193da)) (q (w 0xf6662083ec86cf 0x2922236c3a907d1 0x35043d1448385d6 0xac2ea85e10f4a) (w 0x19243d6402b805a 0x192c3d6451d8332 0x1eb41ac85218332 0xcc398452f8332))) (q (q (w 0x14ce00380050332 0x1dac0cc8da90f59 0x1e92299c7490a66 0xb411c85d50656) (w 0xb62158029062a 0x14c2015c02b0ee5 0x1eb41ac8773005a 0x1d1400087870332)) (q (w 0xb63258007000a 0x109a210c5af0841 0x164c24044278b5e 0x14ee2d785988a63) (w 0x12022b7c5af1335 0x16ec24045718b6e 0x16062df84808aff 0x12022c2c5bd0901)))) (q (q (q (w 0x16bc11a45918b82 0x10a62d78428846b 0x1202114c2290901 0x183c24045938b2e) (w 0x108e21184808b2f 0x1202116c22d0901 0x89c24042238446 0x8be1178480844f)) (q (w 0x1202115c22b0901 0x29c42404599962a 0x16c658084808b43 0x12022dacbb10901) (w 0x316424045a78b4e 0x16e663984808b6f 0x12022ddcaf70901 0x35ac24045bd9a12))) (q (q (w 0x17066ca84808b7f 0x12022f5ca7b0901 0x16bc6c645f191a6 0x181e2d78d728beb) (w 0x1202306cb770901 0x3504240460f9abe 0x186e5e084808c27 0x1202315cad70901)) (q (w 0x3b7424041018202 0x159e2b384808cb7 0x120233cc95d0901 0x2fd4240467b9da2) (w 0x1a3e76484808d03 0x120234bc9cb0901 0x3d04240469f9e5a 0x1ab64eb84808d57))))) (q (q (q (q (w 0x1202358c9cd0901 0xcac24041b18362 0x1ae66ff84808657 0x120235dc6dd0901) (w 0x13a424046bd95ce 0x1afe3c1848089d3 0x1202360ce3d0901 0x39f424046d794de)) (q (w 0x1b766c484808db7 0x1202371cdc10901 0x3f8c24046e596a2 0x1ba66ed84808dcf) (w 0x403a376d0050901 0x16bc80146ff8b5e 0x1c4682284808e0b 0x12021ebc5af07ad))) (q (q (w 0x16bc11942b98572 0x60e0c184808467 0x3f9215ac2b50901 0x6643d644818b5e) (w 0x143401686de8333 0x147428887610a06 0xb60cc8007000a 0x1da429681ef0575)) (q (w 0x314c5ba8e490602 0xb6c060873500b6 0x14841a787471aae 0x6643c8801d0946) (w 0xb43b780290e4a 0x18c50c80010e92 0x1c002805d00ca 0x1b7c2f3800e803b)))) (q (q (q (w 0x143a181991886 0x1c00e8725000e 0x360c36f401d800a 0x1400e87610056) (w 0x1b7a00ec199000e 0x66400e802b150a 0x14ca00ec005000e 0x7411c8007000a)) (q (w 0x1d12002c01d0a5e 0xe4c3a480010662 0x350a003c7470e92 0xe0475e401d8956) (w 0xae00087450053 0x100422884570039 0x19a200ec00507fe 0xf7c003801d0056))) (q (q (w 0x741ca8746800f 0x761c180070ed2 0x1e00e80070ed1 0x231200ec50709a1) (w 0xb6454802b9486 0x1aa02ec5491951 0x1450b4063800a 0x1ae002845480cb)) (q (w 0xa820ccc00514f9 0x1454442a1800a 0xcc60028a908577 0x2f9a22ac0051581) (w 0x141b9451d800a 0x5a6002816886e7 0x233a228c00508a1 0x143e64521800a))))))))) (q (q (q (q (q (q (q (q (w 0xffe00283fe8a5f 0x115a299c00514b5 0x142004457800a 0xfee00283fa8803) (w 0x239a2d7c00516c5 0x143e34717800a 0x1c860028c688e3f 0x16ea391c0051919)) (q (w 0x1468845bb800a 0x1cce0028a928e4f 0x91a39bc00518d5 0x145464247800a) (w 0x1dae0028bf28eb3 0x37ea3b9c00517c1 0x145354777800a 0x1dee0028b068ef3))) (q (q (w 0x29323bfc0051be1 0x140804781800a 0x1e0e00288368203 0x19ea07fc00501fd) (w 0x14723467b800a 0x1e260028ae08f0f 0x2e223c7c0050f1d 0x146594791800a)) (q (w 0x1b6e00286da8f37 0x37123cfc0051ef5 0x147ec47a3800a 0x73600281cc8f4b) (w 0x3a620cec0050339 0x1421647a9800a 0x10160028404885b 0xaca3d6c00516f1)))) (q (q (q (w 0x140c242b3800a 0xad600282b4830b 0x46a0e9c00503a5 0x1422f411b800a) (w 0x876002821c88bf 0x1312253c005094d 0x1426644c5800a 0x56e002815a899b)) (q (w 0x146208fc005023d 0x142444519800a 0x12261758ab0800b 0x1ac031806907cd) (w 0x155c2a28ca88f63 0x136c25084d28f6b 0x136e52f80eb015e 0x382a3e3c02d12cd))) (q (q (w 0x1f360048267064a 0x282c1888f7d0c09 0xd3c74d46058012 0xb4c5ee47ff8012) (w 0x20ee519800e906f 0x133421681af0b5d 0x108c4bb893c835f 0x22c031442d8836)) (q (w 0xa761f5829d030e 0x211e1ef8a2d0efd 0x23143ec803312cd 0x8e4322835906ba) (w 0x21ee80b894c90d3 0x21fe1c28a2b1085 0x3cdc060805b1aed 0x24ac3ce8911126e))))) (q (q (q (q (w 0x21ec4a787d3117e 0x179c4a4479d929a 0x220e40f8c4311fa 0x1e744418d5d117d) (w 0x16f23cec8bf1aea 0xd241ae84e91b26 0x192432584ff0a26 0xe443ce48838a62)) (q (w 0x210c7868994910b 0x23361c987fa9113 0x25343ce88851112 0x93463d831e8f3b) (w 0x17944a5424d8422 0xfbe5e683ee910b 0xef4451887f0275 0x25344a4894f0ce6))) (q (q (w 0xdda09dc79d1296 0x18044ca479d80d6 0x624466487f929a 0x210a0c4c8bf0cd6) (w 0xe4c1c887fb10fe 0x253409d8189117e 0x164c17986368277 0x1f40448bdc8313)) (q (w 0xefc5e68a8f0f0e 0xd5c1108b230ef2 0xefe28484048113 0x2c441f582cb0ef5) (w 0x101619f8dbf076e 0x1dba3bcc5450cd1 0xbbc616487f93c2 0x21941a5830d0626)))) (q (q (q (w 0xbbc06e48898276 0x175c4a28b4d119b 0x21fc4448cc702a2 0x4ec432834b13a2) (w 0x4ec76f886490ff 0x222443f89489113 0x4ec432834b13a2 0xf761ee84e490ff)) (q (w 0x253400090171255 0x21fe3e9887f117e 0x21941a88a4b1111 0x18da43fc87f0276) (w 0x21fc36448cf8a62 0x222624f888890ff 0xf8207ac42301e9 0x26443ab86eb02aa))) (q (q (w 0x9c46c043e18e9a 0x21fc5a7894a8dd7 0x23f2468c13b10ca 0x2222469c9490bb2) (w 0x24ac00087d306aa 0x19a472883af0a8a 0x22fc4a6813b10ca 0xebe43f894b11a2)) (q (w 0x21946d9851311a5 0x22fc00087d30276 0x24ac43f894b11a2 0x8e40194513928a) (w 0x144e43d85129113 0xd544d582b71105 0x253c4a6813b10ca 0x4ee289887f1296)))))) (q (q (q (q (q (w 0x1fec1d783971085 0x1f4c000892b13da 0x234445f894d0276 0xebe1cd87fa8277) (w 0x144e15c80d30db5 0x21ee17682ef0edd 0x19242838705103d 0xbb431b47059342)) (q (w 0xd4c27485bd13e6 0x141c2128531067a 0x6144f9487f89e2 0x21fc32548d18962) (w 0x1f32382c6490e0a 0x263243fc59313a6 0x268438289450a0e 0x39941d747058c9a))) (q (q (w 0x31c1d748d38276 0x22ac08688d30ede 0x2b3409d88bf0706 0x1974382834f117e) (w 0x22fa063c6450276 0x31c4958001169e 0x75c1398982818f 0xef407383e90ce2)) (q (w 0x210a0ebc34f0912 0x127c3fd84898746 0x4ec43d876f190e 0x31c3e98355146a) (w 0x9d409e845e818f 0x210a382c5210b5e 0x2eda43dc13b073e 0x142436d48d386ae)))) (q (q (q (w 0x235e21184e291ab 0x1e0a244c4890275 0x2b3445188bf0696 0x210c09d865d071a) (w 0x12243fd887b10ca 0x210e06388848913 0x122440f887b10ca 0xd2c5ac44899292)) (q (w 0x40e32e810290f7 0x4ea442c3831145 0xe5409d43af875e 0x2194804888491b3) (w 0x4ec000892b11b2 0x81474543af875e 0xebe244813b075e 0x2cca442c2f51cbd))) (q (q (w 0x3cc55148e78076 0x3bba476c34511d7 0x4ec1d787d30cba 0xebc46c8864875f) (w 0x5840cc8170875f 0x124198894e82c3 0x91c0b38e3a8333 0xf9c0cc82868fa7)) (q (w 0x35540a88cc70fa6 0x22fc166834b040a 0x21920ccc489075e 0x23661a587d38712) (w 0xb34152824707e2 0xebc45f84890276 0xa940cc87d2854b 0x23643bb41998276))))) (q (q (q (q (w 0xebc45f813b0332 0xa960a084c08333 0x5a44958ffb0ede 0x122419288bf059a) (w 0x5043b744c18276 0x1dbe24483250566 0x23662448cc71aa9 0x219426086531295)) (q (w 0x228c192876f11b2 0x22fc16681510332 0x2ab40ccc489075e 0xef44a744c18276) (w 0x1304432834b07d2 0xebc45f8489059a 0x122616689a6875f 0x4ec1d7838f1145))) (q (q (w 0x29520ccc1990ff6 0xebe3c38225164a 0x18a1f7c03b07dd 0xfa2163c2cf058e) (w 0x210c40f44c1979a 0x4ec3e989490332 0x9ce13985208ca7 0x253a290c521050d)) (q (w 0x194e32988a31486 0x3a2a0ccc1990d91 0x22fc0cc894b018e 0x1602063c13b0ca6) (w 0x30f4274413b8836 0x142403241998a62 0x91432440658822 0x37244974245950a)))) (q (q (q (w 0x1b260d08c8a8ca7 0x226a3b7c0011211 0xadc49247d39e6a 0x207e07584de8ff7) (w 0xd6445b80331249 0xd743e582390c8a 0x179c48c48438c96 0x360c451c8f510cb)) (q (w 0x31a45fc843102e 0x1b544d8450d8a1a 0x314c38d83010d1a 0x6c4868c5f01d6) (w 0x30416d8843102e 0x31a46cc8bf0f96 0x310c46c88fb9732 0x236643e8a851212))) (q (q (w 0xd0c46c88a3102d 0x228a46cc8430c96 0x22dc0008909150a 0x205c45f87cb11b2) (w 0x178c48c48439086 0x2366421891d117f 0x246247ec2070b6d 0x210c48e89118bae)) (q (w 0x108c2c04917922a 0x24de25688d69257 0x1212488c9111229 0x330a4a2c00d0016) (w 0x16e24a3c64717e2 0x251c06349498bf6 0x210c48e801b0a82 0x245c4a489450a5a))))))) (q (q (q (q (q (q (w 0x19a43fd88d911ea 0x140628080c6922f 0x31a0dfc1bf018d 0x13dc06345038a06) (w 0x144628880c689ef 0x31a282c505018d 0x6f406345558aaa 0x6e60dc80c6837b)) (q (w 0x31a2a7c54f018d 0x15440634495892a 0x154e2a980c68aa3 0x31a2a5c54b018d) (w 0x1264063449b8936 0x143e28780c68933 0x31a27ac4f5018d 0x13b406344f989f2))) (q (q (w 0x7160e280c689db 0x31a2c1c583018d 0x1504063453f8a7e 0x150e2a180c68a83) (w 0x31a0d9c1b3018d 0x71c06341ad835a 0x70e0e180c6838f 0x31a2c6c58d018d)) (q (w 0x162406345878b0e 0x31e2c580c68b13 0x12722b1c5730ac5 0x15cc2af449d8ae6) (w 0x15862b985608abf 0xfd22b2c5730ac9 0x18408d43f586d2 0x1619f80048237)))) (q (q (q (w 0x3d22b9c1c1106d 0xd0c48740f589fa 0x20de11c8d7c8b17 0x68a1d7c357075d) (w 0x151c249414d829a 0x124e1ef87a88347 0x40a194c6410651 0x66c00a41038472)) (q (w 0x27441778484802b 0x175c40b88df169a 0x16402b80550bca 0x21742258449088e) (w 0x24723d4c919122e 0x245c42e87a9169e 0x1f2c283876e8f53 0x210c42e8d9b0c92))) (q (q (w 0x1dbe3d488b7123a 0x1f2c486863b0f55 0x1eae28484ef0a02 0x1e62487c9dd09a1) (w 0x1cb44ed8a97126e 0x16402b80550d92 0x1eac2258449088e 0x405c3d488b70ede)) (q (w 0x15ec2a646c98f96 0x136425084cf0a5a 0x1d2c3aa87130e5e 0x11fc23e847b0c8e) (w 0x1ea445b87ab01b2 0x12b448749378ede 0x243431d8936921f 0x1b2406c8d59121e))))) (q (q (q (q (w 0x1ea445b876f0f56 0x11fc23e8b2c8d93 0x243e2eb89148f57 0x12cc4a289191292) (w 0x15c02a87ab0f32 0x112c224844700b2 0x235c3cc49378ede 0x16402b80550f56)) (q (w 0x1dbc2258449088e 0x24de3648909126e 0x24dc27e87ab1219 0x1b2448480010f96) (w 0x1b263d488b70ede 0x1b26364891710b9 0x1b243b7c8bf11e9 0x219643288168f53))) (q (q (w 0x23d446c885d1342 0x43e546c98d92 0x1ea448e48bf916e 0x1932364c7fb0d92) (w 0x172c48c47a98a22 0x24de2a8866a922f 0x252e1a784f70c99 0x25124a6c2ad0861)) (q (w 0x3d324a2c54b0a7e 0x2b624a7c8f50846 0x251415a495d8a62 0x17942eb881711be) (w 0x1fec48e88f50a02 0x15c02a884311b2 0x112c224844700b2 0x82406c804291bf)))) (q (q (q (w 0x16c436d84410876 0x10e28085130822 0x178c40b89a11239 0x217402188f50bce) (w 0x140c4be443b91be 0x172c2e7891d102e 0x10ee46f885d0876 0x176448e8a8511e9)) (q (w 0x246421d89150bae 0x237e4f084848877 0x121248ac6491239 0x1dba4a2c2ef05da) (w 0x1364486476f8822 0x14c4697881692bf 0x12124b0c5d10bd2 0x14c42d8820313b2))) (q (q (w 0x25144b088f5122e 0x14b44f2476f8ede 0x27c44d88130cb2 0x11ec0ec848505f2) (w 0x1b24490843b08fe 0x14c42d185ed0b62 0x236447a84110ff6 0x1c4c57f895e890b)) (q (w 0x330c4f287290c4a 0x10ec23f847d08f6 0x168c2f686c91242 0x23d420887fb0a62) (w 0x1dbc42e848511b2 0x21f425087d2890b 0x273c26d84d90712 0x191c3a587570e26)))))) (q (q (q (q (q (w 0x1fcc4868db50f96 0x12142968539124e 0x248421d847f08fa 0x7a420885310d92) (w 0x236447a87fb0b62 0x2464487876f10ba 0x1b9c2f48816890b 0xba41cd88b70786)) (q (w 0x336c4a786c91242 0x1e6443e84ad0096 0x18ec31e885d124a 0x154242801b0c72) (w 0x1124223805900ae 0x141c48a44858896 0x322a26cc485123a 0x21f40d080eb0d12))) (q (q (w 0x11f41a7833d116e 0x2474421885d08fe 0x22da21dc43b090a 0x12c5d08cdb0736) (w 0x21f43cc892509e2 0x15c02a86410c7e 0x112c224844700b2 0x210c42e86c91242)) (q (w 0x237a23ec485123a 0x190c43e833d0362 0x210c42e89e709ae 0x21920d8c485123a) (w 0x6c43cc84f112fa 0x16402b805508fa 0x21742258449088e 0x23d4242891d1086)))) (q (q (q (w 0x136445141b189b2 0x11f4679881688fb 0x121448e884310ba 0x210c4f3885c88fb) (w 0x192a26cc485123a 0x243426c87cb0876 0x121448e81b108fa 0xd3c1aa88be8363)) (q (w 0x210c42e81b11212 0x178c48e443b8c96 0x14d44f1447d8876 0x110422184030936) (w 0x3e42508063004e 0x11fc23d856709c6 0x1b2449081b11212 0x251a221c4fd0846))) (q (q (w 0x242436489210a6a 0x11ee21d891d0362 0x14c42f882ab0885 0x82477542ab8b32) (w 0x6c43d589088887 0x10ec48e82ab121a 0x10ec3d5891c8557 0x246223fc1b11212)) (q (w 0x121621d891d0bca 0x136627184b507fd 0x21f431e847b09ea 0x108c2cc81010446) (w 0x15c02a847f0f32 0x112c224844700b2 0x445b843b123a 0x6c448482ab0f96))))) (q (q (q (q (w 0x246202ac485102e 0x244402a88f508fa 0x1563fd843b123a 0x15e24d81c7018d) (w 0x20ca02cc2091445 0x19a2080c7bb0002 0xaae3ee81b1890e 0x1f0221dc26300c5)) (q (w 0x1d8419284478706 0x112606a8001019e 0x33c00087610556 0x1d22155c0d50202) (w 0xaac225c0cf0362 0x11f62eb88c488f7 0x2b5223fc419118e 0x16cc19144859cc6))) (q (q (w 0x128c075874109ba 0x121e389899f0c7a 0x28f424384030d01 0x26442428cb9117a) (w 0x2a6c171874b0e9a 0x23042ca8ed710ea 0x11ec464865908fe 0xc9444982ed015e)) (q (w 0x33c3a48419118e 0x35415587c30202 0x31c4045843a88f7 0x2d245a981730877) (w 0x2c7c638814f001a 0x11fe2ca832503fe 0x32242cbed118d 0x2304658847f08de)))) (q (q (q (w 0x231422588c90be6 0x17b4067874903fe 0x1494812828c88ff 0x2b543a4448782d6) (w 0x3d1433688c889b7 0x11fc24384db1182 0x1d2417681ff0bda 0x10ec146447f819e)) (q (w 0x18da21dc167051e 0x26445ba44e38a52 0xea45b386cd02fa 0x224c43a82e30946) (w 0x18c115875e8a53 0x5cc02485290322 0x121c2c9843b09c6 0xb8c07586030652))) (q (q (w 0x2bc6268875020e 0x7fc06a87c302a2 0x135c229881105da 0x112c46486590946) (w 0x1d2419288931182 0x177c4634107819e 0x41e40888c1020e 0x6f403182631d51)) (q (w 0xc8a115c167035a 0x3c2417180eb02fa 0x1ad44638c4d10ea 0x5cc13e81e70422) (w 0x2b8c2a1822b09c6 0x3e3426d88c90cb2 0x135c25181070b2a 0x1f0c0a880af0976)))))))) (q (q (q (q (q (q (w 0x224c17681ff01aa 0x20440678749064a 0xbb465c410788fe 0x5f645e80cf0e92) (w 0x120429586031d29 0x7fc0be85950b26 0x12cc22980cf0e92 0x150c33488bd0a86)) (q (w 0x176c50388c082fb 0x19644628ccd0806 0x2bc0be81b11192 0x1d24192889303fe) (w 0x41c23f8811019e 0xdcc150844e820f 0x6f40318263050e 0x33c3a481ff035a))) (q (q (w 0x13ec5e4416782ce 0x128c45a8765117a 0x176446386630942 0x230432c853515c6) (w 0x1a541d688c917da 0x224c05788c50876 0x59c0c98811064a 0x1d240ff80d50f86)) (q (w 0x59e083847f019e 0x5ca0bec5531171 0x16220a7cc71029e 0x53a115c00d08d6) (w 0xc940068b1f009e 0x59c083817d0456 0x7e20a7c0cf0e92 0x53c666840308b2)))) (q (q (q (w 0x6c44648659118a 0x7fc057847f020e 0x33c3a483251126 0x404155847b1022) (w 0x124035410781aa 0x128c1f08a96829f 0x143c24d843c82cf 0x2fec51e85370806)) (q (w 0x8ae006820c82fb 0x2052131c06705a9 0x2d0c21242ab8bc6 0x83216ac6e30452) (w 0x154341420d8012 0x10ee02a87008653 0x315a21ec05517f1 0x15434c444b80aa))) (q (q (w 0x116602a869c889f 0x1c0a235c0550d09 0x1540d3447b80aa 0xed602a83b4834f) (w 0xb0a23fc0550a45 0x1540d242c380aa 0x16e02a805a834b 0x22e202ac05503d5)) (q (w 0x270435e41eb8aa2 0x187c33444819b06 0x1bc0d344878fd6 0x136e6c982fa834f) (w 0x199c2fe839d1065 0x14a642a8523890e 0x192213cc2791175 0x14446d945b38a06))))) (q (q (q (q (w 0x18fe6e688508c73 0x942320c0d91415 0x23840ba407d80fa 0xba431b42519c9e) (w 0x1d3400d86468d07 0x1a160618a391322 0x12de31b84b7206d 0xe8c4578515109d)) (q (w 0x314c52f4689871e 0x12bc29f89708d33 0x143c07d85668d3b 0x5860a281608acf) (w 0x1d120c0c1bb0301 0xbac64d81611f46 0x13dc21246c9864a 0x31bc12e46e78a1a))) (q (q (w 0x1c063e7819b1ac2 0x22043808c431251 0xe4c7984701987a 0x952381c8bb0b3e) (w 0x27545b7475f807e 0x227a3b2c5310412 0x40fc41f476f8706 0xc9470788608f33)) (q (w 0x1eae1ef87451416 0x39341888bfd06c9 0xe4444f886106de 0xf7c3d5883f06fe) (w 0x1e64430436f8c8a 0x50444f8e0f06fe 0x19141ef836f0152 0xe0c797893286df)))) (q (q (q (w 0xf3449a4799913e 0x40fa3e5c7990f57 0x5b23e9c64507be 0x24d422a8049036a) (w 0xc941758c9b0fa6 0x167a3ccc7cb0f32 0xf7c3cc88611e5e 0x1840d8826a8b3f)) (q (w 0x20fc1cc893306f6 0x3d643cb459f8b3e 0x24cc49785d7125a 0x58c364883f0732) (w 0x1e5a0b1c14506de 0x5141cc893315de 0x167c0b187ad01aa 0x1d120b1c06105d6))) (q (q (w 0x5040b1883f064a 0x18a0b1c2eb0b3e 0x24ba1b7c1b3038e 0x206c105892d0bb6) (w 0x206a2cfc9311a5a 0x24bc4988d2d0bb6 0x28ac1cd89328d93 0x3fd43fb86c9125a)) (q (w 0x75c45d859f0622 0x22ea2cfc2eb1262 0x24cc3fb83bd0736 0x1b263398a2b1ffe) (w 0x167c36485d71259 0x58c3fb459f925e 0x1b262a0866882c7 0x2fda2cfc59f1269)))))) (q (q (q (q (q (w 0x114c30147998846 0x1dbe2cf876e8c07 0x1f2e49685d7125d 0x30e43e9c38f0fed) (w 0x24c41a7859f113e 0x1fce3b788bb0f96 0x1d123fdcff70fa5 0x24c41a7849f0fe6)) (q (w 0x1dbe3b788bb0f96 0x167c44f834f0ff5 0x167c44f8ce70416 0xbb43a247cb8ede) (w 0xd2c7fb47f385de 0xe0c1c788bb0fee 0x20562f2881a8ff7 0x82c2cf889f0ff6))) (q (q (w 0x1dbc49787cb1262 0xd3c1c088ba8edf 0x227c2eb89310c96 0x17f4496892f0b3e) (w 0x1dbc4998f2f0fee 0x24b410285b68edf 0x17942eb85cb1036 0x24ca3e5c92f0ede)) (q (w 0x227c3b786670706 0x91c3e947fb8b3e 0x1dfc3e948178592 0x22ec1a78727102e) (w 0x227c33389330ff6 0x1f2c498876f0b3e 0xcc41f4459f926a 0x1dbe0d981c70b5e)))) (q (q (q (w 0x24ca3e5c20b0b6d 0x167c41f838d1b02 0x24cc2cf8d808fa7 0xfac0d987808ff7) (w 0xfc20d9c34b07d2 0xf1c1988781038e 0x227c3d58c6c902f 0xef40d947ab8fa6)) (q (w 0x11541cb81629087 0x58e2cf883f0ce6 0x58e0b18a431175 0xfa41f580690f01) (w 0x24d242ec34b05d6 0x1f4c44f87ab02c6 0x1eae1cb87f682c7 0xe6449990390cd1))) (q (q (w 0x167c41f821b0fee 0x1f4c44f421b85d6 0xe3441f421b8436 0x75c44f47d38b3e) (w 0x22ec0b189310fa6 0x19420b1c9350436 0x58c3fd421b8a1a 0x1946035837482c7)) (q (w 0x24c23e9c9a51261 0x192c49847fb969e 0x206c2e7892e90cb 0xcaa43ec9311342) (w 0x23e244dc6e70a1a 0x24c44d0881b0bce 0x414c37048a3925e 0x220420d89eb1af2))))) (q (q (q (q (w 0x1f3c49a859f0ca6 0x192444d886506aa 0x1fec45d87d31342 0x58c4518c431252) (w 0x35e2370c93110fa 0x160410889eb200e 0x310c49480eb0dc2 0x14c4324889b1146)) (q (w 0x21941aa87cf10fa 0x22ec32989351342 0x24c43e988810ff6 0x24ba329c1630b3e) (w 0x23e2370c81b0bca 0x367c3d547d38bc6 0xe6449987ab8f2e 0x11c441f834b1176))) (q (q (w 0x8242db85310b52 0xc2a3fdc1630b3e 0x58c3fd82090fe6 0x58e329892f102a) (w 0x58a329c1bd00c5 0x1eaa0b1c9350c0e 0x22ec2cf883f1ca2 0xe6449947ab82c6)) (q (w 0x22ec2cf883f0f56 0x3cc35f416382c6 0x12041af459f8cf2 0x32439846798c96) (w 0x110e1a884428d7f 0x3245ec80fd00c5 0xd2c70240fd81e6 0x1fce334896c8f57)))) (q (q (w 0x25aa3fdcaa50985 0x232c1a581250c96 0x49678887df0002 0x1e04169813d0f39) (w 0x21963a68a9a902b 0x25aa43ec98f0cd1 0x44658d5d10ca 0x1502432cf110fbe)) (q (w 0x14b47068bfb002a 0x228e05d86691ca2 0x2564451868912d9 0x35744b588651322) (w 0x232c3d588070696 0x49478887df0002 0x1259122 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,15089733908562725355524),(2,106115154387104),(3,89070240276505),(5,14631403667),(6,14631403683),(7,10872832112),(8,4605485045608365730540918975052787824577421334),(10,299611716231608098855497998361),(11,32156827529098476517428733506724829024396507250701),(13,974901),(14,9187437930890198024340),(15,1135043453592805421),(18,421970241320147861890977270150474930266128),(19,905319193217540233),(20,1139532216054325307),(21,140200282816576),(22,140195249258554),(25,1148483880039546905),(26,513165417194493137499368051697914164224006),(28,9740205152083120300036),(33,8449568162992670687328),(34,109961364504713),(35,116555749269529),(37,1148535015250239645),(42,20771641885505120832108639064814682118),(43,972888033383817312),(44,815244452360388652),(45,103064136238452171058913286),(46,1139532215451099248),(49,11678236816),(50,1031449123533430937),(52,102816283893919),(53,106115691405456),(56,119989614136321549866778630),(57,3925393985485653871756437195514511942807093252),(58,1144013822027341973),(60,6752323568275110035484),(61,130869171668525777130979336),(62,55617081717386495296413837),(67,9372067505061565464729),(68,869295344739180697),(70,98964167098409),(73,9408695264337355702437),(74,12618104419006816624659),(75,55617339989819574940057736),(76,959369537115160723),(83,124256760553619),(85,117661972979867),(86,1026919678670872628),(90,1531274456545533971),(94,11544125607),(99,118761215754336),(111,125354795540508),(112,8154023897059201384501),(115,1148524020402397354),(116,85769423691821),(122,968384431072108646),(126,519990433839854038631796908179),(127,959366238378934421),(128,864785696656367660),(129,9408614189644900737049),(130,117658147291287),(131,7084364962158684577836),(132,963870386419859607),(133,963870386419851410),(139,100066363891861),(141,1144002826306986102),(143,8006756223334684565657),(145,109961968525449),(146,1144014373058322517),(150,69218087537911223741988928),(152,1031423831544315944),(156,6863008549520194969746),(157,124255954845767),(166,855786745819996329),(167,7121303502796663005325),(169,1585320401456832533),(170,1531270608053346333),(171,959372835650158745),(173,7121285480700766822549),(176,8117553783566880710804),(177,14228562004),(179,36573216159653064612380701),(180,435807185773673309542933856309),(188,1585320401322631191),(189,1261042532360593428),(190,56496267075459760903946180644961493012),(191,85770027474972),(192,8117436682278578323601),(193,9187509990133234810982),(194,1031440325292630162),(196,115461003173990),(197,9408974450673028759577),(202,995412627181248556),(203,10330613560679854186504),(204,75264081771615265467179110),(206,9408979014204228296861),(209,8080633273821294731412),(210,158470228893074475671022075910),(211,237703832053155936910962663430),(214,88521357631584),(215,869297544769151129),(216,16979878045),(217,869299193835233376),(220,88521223381088),(222,88521223315552),(223,106113677893728),(225,88520954880096),(226,106113677860960),(227,106113677795424),(228,1026906484531077148),(229,4462657539038467159283364202258580),(230,1031441425207042221),(231,6863013053661456990248),(232,1116987276057837633),(233,8117409654083744333971),(235,1148554807130677429),(237,8707894651365021622436),(238,1026915281161560108),(240,98967590502465),(242,85769423691829),(245,9335047916674335113280),(248,7859177766045600620608),(249,869299193969549478),(251,7859141737248580796456),(252,1026926275740565545),(262,810742502202318995),(269,136902688047200),(270,8449568168489692463253),(271,102262970998904),(273,92919941062758),(275,96218610196582),(276,100616656707686),(277,8043699249428938686629),(278,100616522457190),(279,100617059360870),(280,100067035119783),(281,5050849884961114803738298037739623),(282,819750800968704103),(283,968378385838825619),(285,10847144907794593128457),(287,1031444174925766834),(290,16711852231),(291,106114550341789),(292,9297996768450534375489),(294,51511499777524971953680092136319934514),(296,66498779337630495162974356),(302,26296424220610443245461524),(303,1139527817404776500),(304,130307430506668),(305,97318323159199),(313,7121285482900595450013),(316,139101106503744),(328,855785096552423587),(330,76472712533407704160846004),(334,7121298997548036710551),(335,8412670144302153113621),(336,131403519107230),(338,7859155236502054797459),(339,1067479020399337619),(340,139652205051969),(341,900812292571930664),(343,136354744041584),(344,84628386433234242399084569),(345,7121285480700766822554),(346,69219120713224583445291110),(347,2089063),(348,69218862391245859177250918),(349,7010587004609315938448),(350,102262634979373),(351,1711436585059000412),(352,138551351525548),(353,158471136067117589551607054342),(354,16711590041),(355,97318390276254),(362,69218382699329952165290086),(364,855786745484189843),(367,37782510923167361879220249),(368,1139532212296941592),(397,16711630906),(398,35560743350078576772347899681486086164),(402,102815948365981),(403,810740299487322164),(404,1783450743219552262),(405,69218825493253562442252390),(406,29319661241974634943062041),(408,140200686117008),(416,3579060210200169652249),(435,114912388055181),(437,12544200348022356516869),(439,106114550341728),(440,6896549161611433551316247430733849),(441,12819243169),(467,84628386433217749590450201),(470,8744788135112649056320),(471,58337423097463289532391577),(473,11437512782895235981337),(474,19345137664821423367127046),(479,8449568162991865798802),(484,990911779286196428),(489,8375812721243422630089),(491,1026915281161478188),(492,614076597166927524317113876632),(493,970648358311206202707257393174),(494,7969961829223346954392),(496,113944394814502238073258013),(497,139654888595501),(498,139654889570357),(503,477900472504160116484682752137),(505,77075920884451479804682387),(506,138550545973307),(507,3763523139640452431888),(508,102767402561860751554420756),(509,13221773458),(510,13355991186),(511,14161297554),(512,15235039378),(514,106115422937257),(516,3726656680787848871941),(517,11953940561512800755716),(522,116561924391109),(523,125358017413317),(524,136901345747107),(527,179227241021511),(528,13423403111),(529,118210990497894),(530,14362935495),(531,14362927207),(532,100067035111527),(534,6937081796493077469748905346785305),(535,959366236768223379),(536,16040444007),(537,9408708772937214402707),(541,1783483732595408962),(542,163424709428498565612926271492),(543,105559894859840),(545,1031423831812808851),(546,7416419872882549883033),(547,837753101963763736),(548,54710276618158537163055169),(549,6267479993880358082788650075193350),(550,11953940561512800755733),(551,1765436344710070278),(552,13758644370),(554,140200551866512),(555,14698168466),(556,1805968741356404742),(558,11437841578103627202582),(559,66498041364285305107202188),(560,130869429954477903000576008),(561,1531270608053706772),(563,9150400302811999830056),(564,65288783485265699161686164),(565,1841997538375368710),(566,106115221553215),(569,116561655931021),(573,1837526928123854914),(574,105561237266496),(575,163424709428498568361369796612),(576,75264081834659612936314982),(577,1148524020402397338),(578,136352327270441),(579,139101106339868),(580,869299193835266217),(585,477897147441575260404673323061),(586,114912724066400),(587,7969916788280210366600),(588,114912723607648),(589,114912455172192),(590,114912656949345),(591,101167217877155),(594,990910129816936596),(595,71333744642745472147267741),(596,12618104424505784590406),(597,124258908332213),(603,124258505605267),(604,981902380739747986),(608,869295895434625168),(610,869297544232247449),(614,869297544769151136),(620,118761685827746),(621,42041480563444230524100499738069336210),(624,7416460409127688241305),(625,124259512238235),(627,9335083949869669654697),(628,8338820134109770457190),(630,119311441764448),(634,119311441666144),(635,136903762042976),(636,119311441272928),(639,136903761911961),(640,119311307448416),(641,136903762026592),(642,119311307055200),(646,136903761928288),(647,119310501748832),(648,136903761535072),(649,69218973125754597682880614),(650,1031427131354554541),(651,940937193163751233120312664084),(652,869297543762411673),(653,981896881436475563),(654,140200551833744),(656,58337570657905630082474124),(657,1139536612691542069),(660,1139536612692492352),(663,121510733242538),(664,15369789542),(665,972888031303450760),(669,125359560605799),(671,121510733455456),(672,139103053766752),(673,121510732996704),(677,121510330736736),(678,139103053717600),(679,121510330343520),(680,139103053652064),(681,121509793472608),(682,139103053258848),(687,9298154428528259072097),(688,8154442781860312612961),(689,1135028616360591457),(690,9298154428527721807969),(691,7933005275835791097952),(692,76774906955183586295390348),(693,2150175607069896720337866078683142),(695,125359560630375),(696,131406874599526),(697,7674714822310257369228),(703,130857051930726),(704,124258102853734),(705,121510598811744),(706,130857051668582),(707,120960775880800),(708,120960239009888),(709,9408960980014241022112),(710,990910679237263456),(712,1071980969417031782),(713,15235047526),(715,140203772993638),(716,1031442525658071142),(719,8449433037409784758374),(720,9187446933139301253222),(723,8707894634869326946406),(727,106114751766686),(728,1031441426146426982),(729,16711852128),(730,115460667629670),(731,129757741351014),(732,1062975419899781222),(733,7121267469050499432550),(734,8338820134109770432614),(735,69218936178212807294337126),(736,855784545454309478),(739,139653278392393),(757,129757741613158),(760,1071980970558169190),(762,136903761911911),(769,138554371768539),(770,76171071207661976362844272),(771,17114341479),(774,1031440876323504230),(775,8449369985366539518054),(776,1116985074148745256),(777,125907370295398),(778,17047609518),(779,120409074008211),(781,842268249416818790),(783,1139532214645792832),(784,9335038892430503157908),(785,1116978477548396597),(789,968389382095683686),(791,302093036513265115335368261654),(796,136901345615968),(799,6789221567169653276700),(800,959366238043398297),(807,136903694672041),(808,869297544366473360),(809,783714856452989024),(813,567036991072847916094341660774),(818,139104060350560),(826,37783396411918896077242388),(827,7708157517829964115542581627363348),(828,616563358389576592868959912038),(829,7121267464102697042022),(830,14499438098204019703812),(831,14647012050793696116740),(832,1031432078418583654),(833,124258908299445),(834,4464548961735374446621),(835,37783433413511580186583125),(837,3514709),(838,3547417),(839,1031439775671066726),(841,3252489),(842,9335119974268373672000),(843,8449577175690826236006),(844,240186664894134611164583370772),(845,15385134061506068627506),(846,8449595192838920413280),(847,100617327812710),(848,1121498019557539892),(849,3481969),(853,1031424931995656294),(854,130857252995174),(855,8449410519962276364451),(856,968384433085423718),(857,3547421),(858,66498742336049359281397801),(859,3186983),(860,139653346279526),(861,1139536611954237542),(862,69218899334274152320532582),(863,1144003376331301013),(864,108862993883238),(866,1026913082138304552),(868,16980336736),(869,104466155282579),(871,3449143),(874,3547447),(875,125907236061286),(877,69218973125754596474650726),(878,1139536611417333862),(879,109962035609672),(880,116559507824724),(881,1031433178601300070),(882,7010591510958326489190),(883,136903761911904),(884,6752323580378127450214),(885,16980410413),(886,567042130077623050479567437926),(888,3219781),(891,9335119975916029411356),(892,138550948823105),(893,3514697),(894,106115154411564),(895,702618171617910812),(896,5050844938641566500247466026639389),(897,116561118134325),(898,8117436689976502100125),(899,9187293793158845071384),(901,9150400301163202388088),(902,3449173),(903,102265051390005),(904,139103590522982),(905,3383639),(907,14698373299),(908,3514711),(910,94568872820780),(911,120409073926299),(912,869295895434600608),(913,11946705042),(914,92369849565224),(915,9408960980014106779808),(919,3514721),(920,17046978706),(921,1148524020201005216),(922,125355198398564),(923,1121502422369673376),(926,89070912028700),(927,1135023666812846133),(928,15237560108916392214578),(929,117658617004118),(930,116559105376340),(931,98966919331892),(932,105563989098560),(935,100063678742569),(936,125355600846960),(940,140200686002345),(941,136350314676344),(943,7416383844085530919057),(944,89070643593240),(946,69218825407669225529745510),(947,309521886043776930732528926745),(948,138549337931900),(949,106115154387101),(951,9408708773486634737760),(953,17114341520),(955,869299194036560029),(956,16980336853),(957,97318457319579),(959,1148524020201029789),(960,106114751733918),(961,869297544769118365),(963,106114550341785),(964,986403779867271325),(965,117108458356764),(966,12953542768),(967,990909026882715794),(968,8449581680389965389972),(969,1139532214645030940),(971,119860996178004),(972,8154447287659701805158),(973,129757741351058),(974,869297544366342288),(975,1017916332472443042),(977,8117540287063797440674),(978,119860459094162),(980,136901546942560),(982,95668317429913),(984,58337570707449624835506320),(986,139103053717616),(994,14499591243684718878724),(995,7516717114),(997,1062975418288939110),(998,981887535050760355),(1001,954873080286421076),(1003,729669461565677620),(1015,1396149973036736534),(1017,17047453820),(1018,119860458913820),(1021,1531362967231692820),(1023,9187433417943647805589),(1033,990909029164671124),(1034,7121285483450619732125),(1035,9408708777335663698016),(1036,119860459012136),(1039,103367511432038388318265369),(1041,9334867745196685008940),(1051,815244451823951916),(1053,869294244757708912),(1054,119860459044908),(1057,9408708775136439115872),(1059,77076142272400312480170028),(1068,756673464190672936),(1070,869299194237984937),(1071,119860459110452),(1076,136901614182512),(1084,1026913082406707240),(1085,7859182269646100570269),(1086,17047724128),(1087,7859155246398733312102),(1089,9335174023512558084198),(1090,828762947891437715),(1092,1148510821765619737),(1099,124258908168355),(1101,616563358574134105597796991072),(1102,102266662387777),(1107,1135006073418686504),(1109,12483231802),(1113,7859155233203050152083),(1116,119860459208768),(1121,138550546104385),(1126,7822234737202164859029),(1127,125908175700070),(1128,1031443625975374005),(1129,7416460409127688257689),(1130,69218862391235961693569126),(1131,972895731106521190),(1133,544986138285875268),(1134,1067470223769706644),(1137,986394433817075869),(1139,9408663734191557648521),(1141,9408681751889541537939),(1142,9408681751338846199955),(1143,7121298991500185829529),(1145,9335083946572611223604),(1147,1540348728224423943),(1149,16711753824),(1150,1062975417752035430),(1151,12544222867120810532893),(1157,9371815286439398416437),(1161,121506639339669),(1165,124259512262803),(1167,136354073247864),(1169,138553096503420),(1173,1017931726775959654),(1179,139104060285024),(1181,1139532216055365696),(1188,1139536613565079654),(1189,1121514517668733024),(1190,16040583271),(1192,9150616484391481917560),(1197,139654888693789),(1198,1062975420436652134),(1208,8449599696438547857609),(1211,103367511400512091415044121),(1212,12617964804669589348377),(1213,7121285483450284155034),(1215,139654956843061),(1218,3416373),(1219,7010591510957521100953),(1224,3416405),(1230,1026915284316102803),(1231,3383607),(1232,16711590057),(1234,16711606453),(1236,3088695),(1238,3416445),(1241,12544817384603760893972),(1242,13356163251),(1244,12987070831177568067609),(1246,959366238378950813),(1249,990910679572750483),(1250,1391662868097171476),(1251,17114341559),(1252,240188176125331214833752940564),(1255,3547445),(1256,106115020169379),(1258,8449514108801221181593),(1260,124259109585043),(1262,119861063262405),(1263,74960153126162840892637228),(1264,117110337872019),(1267,136903493329049),(1269,2089023),(1270,16980287645),(1272,125908175700131),(1273,1031443625975373988),(1275,138554371711148),(1280,136903627710648),(1284,1031432079156879533),(1285,99517413482644),(1287,833265447134494760),(1289,102265454215226),(1290,7859114700806403817619),(1293,628929157296944978227444760725),(1294,977391630326628436),(1295,833258850064728116),(1296,136902688047257),(1298,139103590645933),(1299,102265050898485),(1300,8449401514412490408072),(1301,16980418733),(1302,797230050293841964),(1303,7121258459103539544200),(1305,106115020038291),(1306,101167217713299),(1309,869297544769233062),(1310,1531271707766587412),(1311,990912329042010260),(1312,1121506820281933977),(1313,17114341563),(1314,125357278396474),(1315,125906430894243),(1317,101167217844387),(1319,828762948092846230),(1320,106115422715932),(1321,125352446558249),(1323,119860458881048),(1324,1396149973036736550),(1327,1387138925356941332),(1328,1031448573777617060),(1329,136903493492920),(1330,869294245496037512),(1332,88521357598816),(1334,16980222149),(1337,124259243802771),(1338,136903694672025),(1339,1139536614974202029),(1340,139102919499930),(1344,463042169349179571497212215443),(1345,1031448573240746148),(1346,16711852233),(1347,3136315816840481808389),(1349,869297544769233046),(1354,102266124640309),(1355,25233924183),(1356,15301812265),(1357,25233924151),(1359,64382716206258897103798408),(1360,136902687924377),(1361,1148520721666203798),(1363,11437512780695071825939),(1365,869299194036609193),(1367,842274297670262934),(1368,1121502422235496612),(1370,5030493195932348730587519055364216),(1371,58337054131054968615149713),(1372,27918278774),(1373,954862087452164245),(1377,136902688120985),(1379,1535757713060167700),(1380,105565599793205),(1381,8449437547608159887508),(1383,138550947881005),(1384,6494015113553259995285),(1385,125356808806458),(1386,129757741490339),(1388,1062975421309165769),(1391,104466155413667),(1394,139648446734401),(1396,12618104422856248696854),(1400,85770027982876),(1401,206718655995932),(1402,990912329042010308),(1404,118761685827731),(1407,124259244089522),(1409,1139531116543770772),(1410,117659959255191),(1412,102816686710948),(1414,102266125385793),(1415,2072787),(1416,106115422937242),(1417,11437841569857289994281),(1419,7932928714643804045465),(1420,3514649),(1421,12483649703),(1422,11437512782895236112425),(1424,1031441426414936227),(1427,12544168821175362166809),(1429,7932955738440927092889),(1430,544987237797503046),(1431,10330505466592283009044),(1433,9408663734191557648528),(1434,9150652539580336504876),(1435,12544240884268099248148),(1437,84628386469267435451236372),(1439,76171514105143635567362132),(1440,7010605013509797552168),(1443,30528955996465789566951449),(1445,1031423832416952468),(1446,1031430429688086697),(1447,16711688373),(1450,58337681342874771747242128),(1451,968391031631978653),(1453,959367887847833753),(1454,139102852055084),(1455,136903493427353),(1456,12986944727638283100185),(1459,11437373172956055093273),(1460,118211594469399),(1461,544987237797502998),(1462,11363649243207575085076),(1463,1031448573710500004),(1464,1531291499445788692),(1465,125907236061293),(1466,12544348973407935283220),(1469,279803768724151291762180300820),(1470,10330559516384881221640),(1471,1144051206966386752),(1472,139652272201852),(1473,139654889734197),(1474,139652809531549),(1479,11474406286437630132246),(1480,139650056855581),(1481,17046642729),(1482,17047027833),(1483,11437512780696078565398),(1485,102816485245076),(1486,139654688415796),(1487,139654888595485),(1488,136903694753973),(1489,139650862653469),(1490,869294245227561108),(1494,869299194036592809),(1495,1121495824360308884),(1497,1116992224732848248),(1498,10330424393002091962376),(1500,10330568524683177787400),(1501,8117346601489669456017),(1502,7416419876731041923217),(1503,8117409653533988520083),(1506,64080189707046046227693714),(1507,55616491376532992417751176),(1509,17114292407),(1510,106115691372688),(1512,102262970908725),(1513,12618104419007823659030),(1514,12618469227620205240342),(1515,1531291499445788740),(1516,55616823408919120069165201),(1518,62870636635070971071570060),(1519,112161729912969),(1521,1121495824964198548),(1522,17047519273),(1525,1148518520494489624),(1526,105561236963369),(1527,774711503005229100),(1533,1531274456680013844),(1535,1116978477548445755),(1536,20871848054),(1538,105564391546944),(1539,11437661434118532382758),(1540,138551351525429),(1541,869291496448434329),(1542,114860497212369227316109332),(1543,1531345382561980498),(1544,1144019321196298385),(1546,7084364968756828586048),(1547,117659958976631),(1548,104466155479194),(1549,995415926924337330),(1550,1139532214243139642),(1552,900818889104326697),(1553,1387199398630826004),(1554,869299743993724972),(1555,1135009369000779805),(1557,864783495552966720),(1561,1135033010379825176),(1562,2292174757820739162940200003551238),(1564,101167217746067),(1566,16711688375),(1567,138551888248956),(1569,16711868617),(1573,9335119980317432512564),(1574,136901480063140),(1575,10330613552982870097937),(1577,93393098625440303915671572),(1578,954852741670437013),(1582,75262716644993218741010476),(1586,64684320575458385446764693),(1587,153933305774087),(1595,136352395354232),(1598,4645231397704560354186831107629076),(1599,17047724189),(1600,5030493192607359946244923663122552),(1601,9297974253752610160668),(1607,9334867747945464070185),(1608,6899911045415953473560),(1609,74960485181075215837495444),(1610,106115154485396),(1614,981896881436541108),(1615,106115154485412),(1616,819754096349077556),(1618,98966516015163),(1619,102266795630643),(1620,14631403632),(1621,1139541013222342768),(1623,9408708773487305965718),(1628,124259512541362),(1631,186923151433795),(1632,12148170806),(1636,12148170864),(1637,99516809379952),(1638,37783433354953238614933524),(1639,1139530564975902900),(1641,1031425481885761709),(1642,12148170810),(1648,98964436025403),(1649,8449356444876615106632),(1650,1139541012483276844),(1652,1531305792627163204),(1653,93696104699460626004828182),(1654,8338788606713825362083),(1655,8707732492637753811089),(1656,8707678449438735253604),(1658,8117382631936224288908),(1659,106390084321065884673318929),(1660,136351590015096),(1663,1031425481885515820),(1665,250089580634908431006122016776),(1667,6899897528018926927900),(1669,101167217672339),(1670,102266930438209),(1671,2892057),(1674,14499438109751106387972),(1675,824258248752439446),(1676,124259512311955),(1677,963870387829194903),(1679,138551350435869),(1680,842274297536159913),(1681,136903694753975),(1682,17114341535),(1685,11363649259700249575429),(1686,1121499123700572329),(1688,138551351410741),(1689,837768495126552628),(1690,102266662002753),(1691,7859258841836089974932),(1693,1031430429688012948),(1695,990910679572963476),(1697,119860459159610),(1698,1121514519011147974),(1699,815244451554738204),(1701,84628386433217747979804692),(1705,9335169524312118607992),(1706,869294245496037524),(1707,250093207596888775321025060889),(1709,12483076154),(1710,16711688361),(1712,954846687443263509),(1713,292170473846215003929512673288),(1714,16711868629),(1715,8449478082752980951085),(1718,869295894494970001),(1719,869295894494945425),(1723,1531362967366049812),(1725,7379526384735130779800),(1727,16980484301),(1728,16980410540),(1729,16711753881),(1731,990910679707459780),(1733,12618104422856248696902),(1735,828761849185280169),(1739,1135032458745028649),(1740,136901480063124),(1741,136902688022681),(1742,292183169190877664491053121606),(1743,16980336797),(1744,8449437544859045273766),(1745,102763306790158905553362969),(1746,16711606441),(1747,12544348967910376710169),(1748,16711491737),(1749,118780098020886115820675078),(1756,864790646271262784),(1757,864790646271303744),(1758,9335169524311380041848),(1763,1031427131153162388),(1767,828762399142289462),(1770,1144013822497169554),(1771,828761848245362753),(1772,138550546104379),(1775,864776898751234107),(1777,8412688192243150422164),(1779,119861130395734),(1782,100617461899412),(1785,1135009371953569832),(1786,828762948696850591),(1790,842274297670394025),(1792,136351724232824),(1793,1144015472569950354),(1796,9297974255401676275756),(1797,8043622687135627444370),(1798,17047437516),(1800,8449581680390569533588),(1803,124258908332195),(1805,1144017120562225307),(1806,76774906955189633609343124),(1811,7121298996998347890838),(1812,124258908332179),(1813,986392784549593245),(1814,15385147566806989971476),(1815,10330613552982870114321),(1816,1031423832416870548),(1817,12544348973407935168532),(1818,9335038892430503157900),(1823,864790645600100416),(1830,102816686710932),(1832,2072781),(1833,68915450200581002192322588),(1834,9150440847304347811868),(1835,15302459433),(1836,869294244891959449),(1840,824258248618221716),(1841,1067479020399337635),(1842,959366238043398301),(1843,16711852185),(1844,1139541012483776675),(1847,9335047908976412041260),(1848,959369537316626589),(1850,66800973817955370804969525),(1852,1135012671294603304),(1853,815246651652546713),(1856,11437373172956055117849),(1857,100617461932185),(1858,810740296265924657),(1862,1139547059998621724),(1863,138546787426345),(1864,138553766936617),(1865,125908712857797),(1867,102262970974261),(1870,810740299487551540),(1872,7121298991500185804953),(1873,105559894786089),(1874,125357210992681),(1875,136354743484457),(1878,1031430429822329001),(1881,125358956970084),(1882,864783495015768128),(1883,109964049055808),(1886,139103053717532),(1887,1135028610454421532),(1888,121510330343571),(1890,8449599696438547783828),(1891,74959525675627517491986504),(1893,828761847171620929),(1894,8117526774615044055188),(1895,76170185777458886856572993),(1897,139104864895072),(1898,1535756613347213332),(1899,100617462063273),(1901,109962438058024),(1904,1139547059999383672),(1906,125355600846888),(1907,139654956744769),(1908,139654957080733),(1909,828761848245592211),(1910,102262634881053),(1916,138551351279669),(1918,900808995714768997),(1919,1144018771507519645),(1921,139104864895004),(1923,139102986543277),(1924,963875885588340800),(1926,139101979648157),(1927,109964048506944),(1928,139650124816537),(1929,1144040210776236178),(1931,1031440871222575148),(1933,7896062250293172306071),(1934,64684541954404968146813080),(1936,1031448574113259684),(1937,100617462030484),(1938,815249950388797484),(1939,139102516117532),(1940,1121495824360177708),(1941,139653345673260),(1943,139102449279060),(1945,1144053408404865052),(1946,124258908332215),(1948,121510330073116),(1950,1026915277939769385),(1951,1148554807130169397),(1956,815240603533222000),(1958,968391031967523014),(1959,815244452360765552),(1960,136347495735337),(1961,136354743648297),(1962,13422764073),(1963,292180146544188121310654791688),(1964,139103590523037),(1965,109962705862697),(1968,6789217068524471943208),(1969,139104865656952),(1972,9150580473189266333816),(1973,1031441426414936228),(1974,9150400301162933714972),(1976,136352864600105),(1977,139654957080789),(1978,17047724245),(1979,9297992278594801811496),(1980,815242252061605928),(1982,1031423831544316016),(1984,74960190033175533908598904),(1985,74960190033175534646796408),(1987,9150400307211321622648),(1988,1017933924859789482),(1990,1139536614504374429),(1991,824258247879131176),(1996,1135044008784920662),(1997,1117018610058854465),(1999,66497819940298878983766128),(2001,66498963701488990584733843),(2005,9335119974267702583350),(2009,9335119980317432447020),(2011,8744788135111843749940),(2012,9150544426797242687608),(2017,55617081717386495296479377),(2018,756688308403052568),(2019,125357748953229),(2020,1116958681775538200),(2021,76471199679666695801569324),(2023,864793395117391900),(2024,6789217063576871780380),(2027,6789217052031327764520),(2029,842272647731814548),(2032,1531345375180005396),(2036,7859128216003466666008),(2039,61662227405367843709190168),(2041,9150544416351278243960),(2043,828761848245624916),(2046,8412688192242478907539),(2052,959369537115160733),(2053,8117553796211532824727),(2054,9335047913926362038324),(2059,16980287584),(2060,9150648035978226319480),(2061,9150409312211687325816),(2062,74961850384259005312835704),(2068,6899897530218219479152),(2070,102262970974273),(2074,9298154421375527026716),(2075,14631403698),(2079,614076294640320210781328310420),(2086,9408681751889541742758),(2088,206720401309817),(2099,109961632096284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256a344cf7312d9 0x24d406d88071ee6 0xe6434447ab824a 0x49449a8fdb109e) (w 0x21961c1896c8d13 0x1eac34488af1ee6 0x1a264658125126a 0x9423d5c3830fe5)) (q (w 0x3f6c6ea84b10282 0x2e8c40380db2012 0x19a44b68125126a 0x232c34487ab115e) (w 0x1eae4f08e028d13 0x1eaa3f9c2090b61 0x24d434488a38696 0x15bc31b4125824a))) (q (q (w 0x3254050809b0dd2 0x228c7568c9f178a 0x232c09282e91e22 0x15be09288cb0ed6) (w 0x24d22e2c5c50dd1 0xce42b780010f56 0x49678887df024a 0x15be4b680e11269)) (q (w 0x15ba344ce350a8e 0x1a2470685590aba 0x5b422f807510e2 0x386c2b7c3251196) (w 0x1ac02483b9048e 0x2e5a1dcc3251196 0x278439846898036 0x1eae62189428ed7)))) (q (q (q (w 0x22bc58888911aae 0x241c56187df070e 0x150451589590bc2 0x201c7288e0d0a4e) (w 0x2e744b686691dd2 0x22de6ae882a9147 0x22dc7ba88a31269 0x2fec3d548a392da)) (q (w 0x7bc52f86c70d16 0xd0c43888910182 0x2a1449a864b069e 0x19a429688a3109e) (w 0x2dc23d5c96d116e 0x3043b386271daa 0x173c2df47678a6a 0x1ecc448805b1286))) (q (q (w 0x280408247b38472 0x1ecc1a18b111516 0x232c060810d16e2 0x173c36b41058002) (w 0x7a40828ccd0806 0xc9429a80c10ece 0xe2445783a1100e 0x176c4ac839f109e)) (q (w 0xc9470d410590e2 0x9cc25383ec8b9f 0x2cdc4678958894f 0x13ac27d85f5120e) (w 0x3a044a1852d09ca 0x1b0c363899f0d16 0x28404d87df14be 0x1d443887310192))))) (q (q (q (q (w 0xa2c0b6836d015e 0xedc4b580491122 0x129c1d483b900d6 0xc941ef81e904e6) (w 0x173c1598b85126a 0x33bc0358efe84e7 0x1754356427384e6 0x8e40828231120e)) (q (w 0x3684126825a820b 0x1854082882b06b2 0x7a4290827704ca 0x259c71687670d9a) (w 0x6c16d896b0c06 0x1afc438856f0fbe 0xf7c057807502d6 0x3ba44b6852d064a))) (q (q (w 0x173c1598b85126a 0x238c44885430bda 0x41613984751c1a 0x4143c4814f02d9) (w 0x9cc23a8e0d0a4a 0xaca082c5cf0566 0x4141928e1d1c36 0xc940278568829f)) (q (w 0x12438b879c82d7 0x5ac706814508be 0x416082814f02b6 0x1ec20a7c15f0565) (w 0x16dc319842900fa 0xbbc539407d8b56 0x22bc082880682bf 0x19741c483a107ca)))) (q (q (q (w 0xcfc1148a3a820b 0x21446e787e682d7 0x9ce4f0873c849b 0x69e08781a70221) (w 0x15ea139c49f04e5 0x32443e0407780ee 0x15f213bcd470f6e 0x27c16c407780ee)) (q (w 0x15f40a981a485b3 0x1c243948b7500ee 0xb2c3c340778a6a 0x1f84738881a82a7) (w 0xbac5ad41a5901e 0xdb60758b6a8597 0x200442487051151 0xee62828586876f))) (q (q (w 0x32a21f2c39512c9 0x24aa214c5510a82 0x1f6222fc5930446 0x12c41ff4047808e) (w 0xf440da8a80894f 0x3243658455079e 0x1f644b3800f09d7 0xc944f6892f0002)) (q (w 0xdf445481e51092 0x8fc48041e587ca 0x16942d685d10c66 0x79211fccab0b6e) (w 0x29a403141e58722 0x1a7c2dd41c38386 0x24c21f2c67b0076 0x54c1d745219fe6)))))) (q (q (q (q (q (w 0x2f3419943af800a 0xebc1a2824b0076 0x3804657896a8497 0xf22199c3451b52) (w 0x15a622b84510aca 0x7045e68e010575 0xaee69181c1800a 0xf943c0858b0b8d)) (q (w 0xccc07b82bb023e 0x3cc1d7858b1e26 0xaec08f80f70f02 0x288207bc1c10666) (w 0x10cc483411f868a 0x70408f80f705ea 0xaec04486de8577 0x2260e0811f01ee))) (q (q (w 0x1207bc3c1130d 0x962002c2250f0e 0x141a280f70f02 0x92c08e83ee800b) (w 0xebc002824f068a 0x3de1798b32800b 0x2c5c25a822501f9 0x1d0a07ec2f5068a)) (q (w 0x1d0a07bc03b01ee 0x221407b8df5012e 0x210204bc943068a 0x413404b88a106fe) (w 0x22f41a282f30442 0x210204bc943000a 0xdfc43187f91cf6 0x1d0a07bc37d0702)))) (q (q (q (w 0x3dc450809711da 0x25e4a18005117a 0x2abc3eb8bd900c5 0x351c44e81e11bfa) (w 0x293c1388391072e 0x2f6207bc34501f6 0x286a08ec7e50fae 0x4ac403834501f6)) (q (w 0x293c08e801b0236 0x37f4031803b1546 0xd1407d8b2b0796 0xd1407d8aa31722) (w 0x289c07e8a128237 0x3ec527811b10a6 0x2a8c0e7411b868a 0x8e407b811b024a))) (q (q (w 0x1e207bc0fb068a 0x1d1a03cc239106e 0xdfc03c8ca501fa 0x293c07b837d0702) (w 0x1d2203cc34501f6 0x141b48ac901fa 0x1e41a280fb149e 0x224c55188ca81ef)) (q (w 0x141a2885501ee 0x1e471f807901f6 0xba43744079800a 0x1e603c809681ef) (w 0x22aa04bc5d710d5 0xba423440fb8c46 0xcec18540fd8676 0x14c4341411b85d2))))) (q (q (q (q (w 0x47e2128590823b 0x1c720e0c33b16b5 0x89610581cf8406 0x2cca125c5fb0015) (w 0x241798221156a 0x25ac1a282f311ce 0xec6408bfe849f 0x3cc4768b331156)) (q (w 0x25ac1a2875b05ea 0x209c1278089118e 0x9661c288aa849f 0xd14475901b2099) (w 0x231c15e8e0112d6 0x93c413884b0112 0x93e019896a8113 0xf045e687811779))) (q (q (w 0x93c46342bb867e 0x22604487db18ee 0x212a127c889109d 0x151457a42bd9cce) (w 0xaf615e87ba8667 0xd5441983951059 0x212c42687bb06b6 0x39ba1d7c84b0c96)) (q (w 0x220a1e0c6691ca2 0xebc4278d810c0e 0xaf615e87bb1096 0x1f8a1e5c64b1095) (w 0xebc1f2c3930782 0xd5441682bd1066 0xaf63dd884b0796 0x43408085b3107d)))) (q (q (q (w 0x1af21d7c84b057a 0x10ac2ea86490a06 0x212a1f7c23909ae 0xfbc79e44338c92) (w 0x13dc28688411072 0xd641a188090866 0xebe1e5884b075e 0x3eca219c6c91f65)) (q (w 0x11a633386690a92 0x2fea2b7cf5b1011 0x14dc420857b80b6 0x15bc54287011886) (w 0xebc08687750172 0x20bc42584690fc6 0x213a234c2bd0dfa 0x2d3c416456f8c0e))) (q (q (w 0x212c6ae884b08d2 0x278438e44699b02 0x39442a2883c8b17 0x16ee41f85918cd2) (w 0x11a415e810d0202 0x171e4f687e288d3 0x20fc2e7ca851071 0x179c15e884b0002)) (q (w 0x93e15e824f1012 0x20c22e8c24509d1 0x1dfc1de87e3071e 0xd64427875907d2) (w 0x213442585e71012 0x17d6127883308d2 0x368a2e7c84b0b9e 0x173c41f861580b6))))))) (q (q (q (q (q (q (w 0x20bc1d782bd0eea 0xf2c1a7882d0686 0x213412788331096 0x310c420424f88d2) (w 0x212c2fa8839049e 0x100c5b9424f9092 0x1d7433b8a5e857b 0xebe29a86c30e12)) (q (w 0x6d44ce810b153d 0x20f201ec351007a 0x40c1b243cb96ae 0x1eec1de88330207) (w 0x93c32285090126 0x11a60258e7105d6 0x20cc01e81030f75 0x19141e883bd08aa))) (q (q (w 0x24c0258e71049e 0x27b442684690db6 0x36c0d182eb0796 0x1e441eb403d909e) (w 0xf6127803d01b6 0x213c23489ed1099 0x1774422403d807a 0xf601e8839049e)) (q (w 0x50412885591079 0xf4101871d0962 0x212201ec0db0346 0x8e47b041038bae) (w 0x2fbc080833b05d2 0x68e416824f1072 0x946426839b0fc5 0x210208dc11b0201)))) (q (q (q (w 0x93c2e98a970d62 0x16407985c48797 0x93c1e588091ef2 0x3e3c08043cb85d2) (w 0x32c67f899c87af 0x5f431d8bd48b8b 0x147442080e30232 0x7541488b171a2e)) (q (w 0x37b43f180af041e 0x894174824f1d06 0x8e4427833b0b8a 0x1c4c3a6899107ae) (w 0x40408d83cb0e96 0x162a08cc82d0346 0x213a08dc3391496 0x1654530417da09a))) (q (q (w 0x93c2f288488347 0x20fc08d81d59012 0x402208cc82d0232 0x40c127411b807a) (w 0x20cc54a8118844b 0xd14178817c8523 0x1c720bec8090522 0x884148834511d6)) (q (w 0x5f6427880902fa 0x20fc17e89ed03c1 0xa462768d868443 0x46441981010441) (w 0x5f608c8d3102fa 0x5f4110c5df049d 0x21140ce884e82fb 0x20cc0f0817d113a))))) (q (q (q (q (w 0x271c08c8d3105fa 0x5f611482ba8233 0xfa208cc119109d 0x1642db419d853a) (w 0x19840f483f880b3 0x17b402c882d14be 0x26443ab89cf108a 0x20bc31e86470e9a)) (q (w 0x17cc2e5824f0232 0x16612788491012 0x212402c85e5049d 0x786521884e80b3) (w 0x20cc1608d071185 0x1974419839b0202 0x784418429d83aa 0x78614e865d1bb2))) (q (q (w 0xcc41c78d6f0fc5 0xd2c42181b31062 0x75414e81e1109e 0x14d47168ab883c3) (w 0x20bc31e805903c2 0x34ea02cc24f0232 0x21120f0c059015e 0x40e12781e10206)) (q (w 0x213c17783f30581 0x1f8c1898f7903f6 0xd4411c80af0cba 0x40c419839b0202) (w 0x884422405980b2 0x195432b843a8207 0x16602c81d483c3 0x20ca0eac65f0d35)))) (q (q (q (w 0xe2441883951486 0x1664278059105a 0xc42110c34d0595 0x178c424429d830a) (w 0xbb479242bb849e 0xd1680584e48597 0x11ea1e5c5951c2d 0xafe15f86630bf2)) (q (w 0x4ac0718c010fdd 0xaec41c43d78c7a 0x2f7a1fcc50907e7 0x13540b78839081a) (w 0x2c140ca80d70576 0xfe409781350232 0x3d32097c1b701ae 0xaec26a88390872))) (q (q (w 0x6dc06b83f9026a 0x4be0ca812f095a 0x135441c84110205 0xfe406b81950576) (w 0x40e09783571012 0x1034188803d0395 0x153c26a8d3f099e 0x16441f850101b6)) (q (w 0x4201ec82d037e 0x1a9415f86290aea 0x11ac254897909be 0x38bc422802508b2) (w 0x20d43ba8f79039e 0x1d5c3468713105a 0xecc32c874d135a 0x3ac17183210762)))))) (q (q (q (q (q (w 0x18f4323874b133e 0x4608c882f049e 0x14c426989f715b1 0x20244ce82170822) (w 0x4425882ef10f6 0x20b406d842b02a2 0x267c07582e30646 0x27b442686470e96)) (q (w 0x40c3dd84ef1082 0x20bc31e883f0a02 0x26f2008c24f0232 0x20fc41680110596) (w 0x20c423490088023 0x213c4f6884d0022 0x2112008c83f105a 0x36c3c88025844a))) (q (q (w 0x7f438e412f905a 0x6561c085c682df 0x20dc0e5c8231091 0x93c1ef883f0202) (w 0xda444e8b0d032a 0xad20cac383109a 0x2a6c41742258a02 0x135215dc24f0232)) (q (w 0x9845ae42bf81b2 0xde21d8c6670866 0x84405e8a590752 0x14dc5fd884087f3) (w 0x3542ca87e31972 0x73c188871d015e 0x185c1f2882d05d6 0x26441d880251f66)))) (q (q (q (w 0x40433382bb0e9a 0x65441883df0b76 0x406280869c804b 0x133a0e7c02504a1) (w 0x230a128c4ad09da 0x73c0ca88310236 0x944268059107e 0x46e5218830804b)) (q (w 0x235a0cac36f0b0d 0x27841858f790ba6 0x73e165824f095a 0x1f8c1c782211061) (w 0x88601288330206 0xc2a1f2c53916c1 0x94419834d0596 0x10ce21986668877))) (q (q (w 0x15e33980570661 0x3de421d445989ea 0xbe438e443b9466 0xeec5aa446985ee) (w 0x244c033805f00d2 0x177c42289710f22 0x93c0e7834b1012 0x19e25680251066)) (q (w 0xe840e7c5911099 0x19c241884e8777 0x9441983bb105a 0xe3c0e740678fc6) (w 0x19e3f180671062 0x15147d981dd19c9 0xe8442686690cce 0x1f8c03382cb105a))))) (q (q (q (q (w 0x37644184067849e 0x4bc17e846913da 0x37646128830839f 0x94419812f05fa) (w 0xf741bb41dd80ce 0x20c425681cf03ba 0x40c09782fd1bb2 0x19c08c80251066)) (q (w 0x1dca033c06713da 0x54c28c410380da 0x15bc3cc4153898a 0x360433486671f66) (w 0x10ca0e7c0251066 0x20bc1278845002a 0x16442641dd8232 0x19c41f81cf0597))) (q (q (w 0xe2401e87e280cf 0xf60128833071e 0x39442cd82610ac1 0x135c333866903ba) (w 0x1f8c02c884d09ea 0x13bc41f84fd0f76 0x16442683c100ce 0x16603384ef107e)) (q (w 0x19e012843b1065 0x1f8a0e5c1cb049d 0x19a41e0852d1392 0x162c3dd883f0762) (w 0x8e44e8834b00ce 0x46441780af0396 0x16442080251066 0xc341778f7880cf)))) (q (q (q (w 0x72e11c834b174a 0x19e0338cff1b01 0x128c1e0832d0fc5 0x464417883f0762) (w 0x19c1a687bb0b22 0x16442080251066 0x1f8c1c3811a80cf 0x20b41e080251066)) (q (w 0xb2c033c84f00ce 0x213401e811a839f 0x213c012883300ce 0x21140b785b0807b) (w 0x17942e585d71012 0x1b2c0e7883f1092 0x20c40128833077a 0x20b41d087e31bb2))) (q (q (w 0x93c4278067109a 0x46008812e8237 0x8843dd8d4b0fc6 0x9441987570d1a) (w 0x73c41f8067109a 0x210408c882f007a 0x4be08d82fd00b2 0x8e41a581f71749)) (q (w 0x94008883282df 0x46c0e7883f05fa 0x1bd42e9841e8023 0xc8c3168d1509ba) (w 0x2c405b856d08fe 0x38bc00887e31372 0x1eec075816f1012 0x1a3439780af0442)))))))) (q (q (q (q (q (q (q (w 0x1d54097899f0e26 0x46c15d874b0eae 0x21340e7883f007a 0x10ac02c884100ce) (w 0x20bc31e88350eea 0x94419824f0232 0x12b427684e48023 0x4600883f2804b)) (q (w 0x3cba01ec0891119 0x6140ed405993da 0x19e31884b1095e 0x38ca044c1ad0ca5) (w 0x7a44c88e2d057a 0x14d432386750e9a 0x15040f540b18036 0x466434864a816f))) (q (q (w 0x214208dc63f1019 0x46e3df811b06a2 0x49443884051215 0x19a20b7c9c7025f) (w 0xf1c3c041ad9d7a 0x1ff20e7c3eb07e2 0xe3400841dd8bae 0x7de281864c83d7)) (q (w 0x8860ee8d5d1005 0x73c3c383c51555 0xfc198424f86ae 0x35545d68a650246) (w 0xfec2d44123839e 0x8245a6863305de 0x48c6c042bb93a2 0x3ec43641238576)))) (q (q (q (w 0xaee1e7837481f7 0xaf62a8854110bd 0x3082165c0010f79 0x218440586490a0e) (w 0x191442a80011112 0x14c42bf432d90d6 0xeee4e388508763 0x21aa0ccc1990dad)) (q (w 0x357440543c18bce 0xcb21e0c32d0782 0xb8c42943dd8c0e 0xfce1d483bd0642) (w 0xcb20cccd5d0331 0xd6474e4433938e 0xcb443588670c96 0x149412381708877))) (q (q (w 0xd0427186370fca 0x103c3ff800d03be 0x6642c085bd0b2e 0x357432585310762) (w 0x218442d832d0876 0xfcc33943b190a2 0x214432180eb065a 0x106c4bc871b0daa)) (q (w 0xf7421988510762 0x13ec43088630946 0xec61e0885b0a0e 0xc546ae83ef1015) (w 0x216c196886b015a 0xec427b88630a1a 0x2b6324832d0776 0x1202196cd8310b5))))) (q (q (q (q (w 0xd266d4864b0692 0xc9c3228a1f0c95 0x2b43de832d10d6 0x198a193c871015b) (w 0x81c306432d8a6a 0xb54114865a8763 0xeee390801085ab 0x217a1e0c4f70c91)) (q (w 0xe6442a43dd9c56 0xad615a880a87e7 0x1fd2219c6ab0dc9 0x40d221dc9230aaa) (w 0xc6a21dc43b0aa2 0x11a6403896d071e 0x1d4189827f02d9 0x634266873308d2))) (q (q (w 0x127c1f883eb0b5e 0x115c2af4075869e 0x127c398418d88a2 0xd3c1b9867313c2) (w 0x115c2b281f686e7 0xd3c4f0849f08a2 0x11a43bf873088d3 0xd3c24f89e106e6)) (q (w 0x30e40c6437380ea 0x19320c6c49f037e 0xdcc0c685630b06 0x159203ac34f00ea) (w 0x1f0a0c6c45108ae 0xe3c4644373858a 0xe0475f44698fd6 0x306c18d84690706)))) (q (q (q (w 0x14ec3cc8109031e 0x15942938637085e 0x12c42688de308de 0x1ee20c6c4bb031a) (w 0x11dc146442f8066 0x99c297856508ea 0x2e6c04c84cb0ad2 0x11a62ed87d8851b)) (q (w 0x3b2a235cc330faa 0x1ee41a9864d0996 0x42235c7dd08d6 0x4494446f840e) (w 0x166448344778fa2 0x2a6223dc94312b2 0x1f52240c5e919c6 0x2a1472b44a98002))) (q (q (w 0xc9c14f8698898b 0x1f5400088c1069e 0x23ec6218d831272 0x192c2628e57125a) (w 0x11a14fc23d12aa 0x24ba023c4c51b06 0x23ec3ec86a11aae 0xf7c561864b098a)) (q (w 0x11c46244cd8bb6 0x176c2f08901099a 0x310c49e4047853e 0x176c2f08901008e) (w 0x3047ab4047853e 0x11c4b144cd81d6 0x24c2023c29f0bb6 0xa7e02b850117a6)))))) (q (q (q (q (q (w 0x24c430e85ed12b9 0x137c0898bd30aee 0x1a8c58c8719053e 0xb8c19086d10da6) (w 0x190c30583bd1156 0x3b1c481867301d6 0x106c4b1859b0bce 0x84429885850b02)) (q (w 0x85c1208243008e 0x21b410581ea853f 0x27b453089690712 0x66c6d588031262) (w 0x444717844f076a 0x1c6c34684610226 0x90c10982150046 0x3ac48188e90a62))) (q (q (w 0x3b1c463829f062e 0x166c10b89630bce 0x3da20f5c211008e 0x2bc4018ecd11ba) (w 0xc8608981110336 0x14b4770866312d1 0x297c80e886c89bf 0x26b426f8ecd015e)) (q (w 0x17b419086a9130a 0x1894498895d14c2 0x7ac4bc8bd30942 0x160420d8243047a) (w 0x3ac32189030a62 0x85c4b185e71d8e 0x7ae10880470b36 0x4040ca8475123d)))) (q (q (q (w 0xca2080c95d0a02 0x1c6c33f84610206 0x3d5c5e980bf0166 0xc5c0f581011262) (w 0x85401180eb053e 0x160420d82430426 0x23a429885850b2e 0x3b1c3218903118e)) (q (w 0x166c10b89630bce 0x31a05fc211008e 0x143c02b40c7892a 0x362c38980768203) (w 0x18a03bc9310946 0x165c6928027092e 0x103c46380bf0fb6 0x240c2988585123e))) (q (q (w 0x85c02389630bce 0x113425e40278422 0x198c3b1870d16ea 0x15ac37886550bde) (w 0x14244748077089e 0x240c50e85350946 0x189c67540778fb6 0x26b439486630afa)) (q (w 0x1c5438986190daa 0x15b45e98d9d0e36 0x14d4251864301de 0x3bc081807681df) (w 0x8540118027143a 0x3b1c32185810836 0x2fc3ed81010b36 0x25244b4845b118e))))) (q (q (q (q (w 0x179c4818531123e 0x11c10b821112c6 0x1de33f81e0804f 0x12f433180950032) (w 0x1c4c4c889ad1c5a 0x128c30e87390e76 0x38441008520812b 0x257453084af0c12)) (q (w 0x114c2988931143a 0x198c32a8c348207 0x1c3439d87630c3a 0x65629a84bf1c5a) (w 0x2b7c43683a11ca9 0x28220f0c3bd1b8e 0x12f44368403069a 0x198c3b1870d0712))) (q (q (w 0x2bc0f088ab0cb2 0x23a42f68609032a 0x258c32e851f08a6 0x21b20cac5350946) (w 0x7863e581e11d2e 0x12fa0f5c91b2031 0x440f080af158e 0x6540f5886d073e)) (q (w 0x40c251853501de 0x40e4b185310cba 0x152433983bd01f5 0x254418940fb8cd2) (w 0xd345238a350e16 0x9c081896901f6 0x240c05f87db0202 0x258c46385e71d8e)))) (q (q (q (w 0x90411e82150046 0x182c2c0841b0b36 0x84402385310b0a 0xef409c4027842e) (w 0x2fe29286730c6e 0x10dc2d4820d0cd2 0x91432485310d7a 0x3ee515864b069e)) (q (w 0x192c1a780bf09b5 0x2fc106860c817f 0x32e433983bd0cd2 0x91451580fb0b32) (w 0x14c4325834f0b02 0x24142cc8940817f 0x24cc3ee85e7099a 0x90c10b821112ca))) (q (q (w 0x2c1fe40fb8036 0x1c4405f8103801a 0xd6c1a7832701f6 0xc5411c864b048a) (w 0x84429885810836 0x2ec7ab40bf842e 0x3c2445e87eb01d6 0x16640b183731b3e)) (q (w 0x22d412285291172 0x231446485e70e22 0x106c1218315017e 0x85c10885310b02) (w 0x17ac1058608817f 0x10dc32440fb8dae 0x1f0a07dc65d01f6 0x141c27f88bb099a))))))) (q (q (q (q (q (q (w 0x114c07d83270c92 0x34c419340fb8836 0x124422741398cba 0x3bc7ab80951b56) (w 0x141c37388bb0a6a 0x4e41b980eb0c92 0x116c2dc85ed075a 0x3c2445e80fb1172)) (q (w 0x22c42f388b50b32 0x8540118315118a 0x106c12182410426 0x14c42c2860b0b02) (w 0x25605f82170422 0xc9a077c3890635 0x254325834f1e7e 0x9e0238027017e))) (q (q (w 0x1e9204ac2450cf1 0x18d425884af08ea 0x4205fce111d8a 0x8e404a40fb8402) (w 0x11c2988581062a 0x9c1ef82170422 0x4e60008c32812b 0x1d8409c8711096d)) (q (w 0x10dc36b82030606 0x43ec85e70f92 0x192c122816309fe 0x160404a80270c92) (w 0x85c02382110a62 0x6563e58010812b 0x25a20f0cf8d0021 0x15240e841eb9ec6)))) (q (q (q (w 0x1c443348a2b123e 0x85c0138f9b12d2 0x31a013c047012a 0x33d2023c50f0386) (w 0x2e3c5b34095837e 0x25aa063c4a301d6 0xd244ac41d1804e 0x9c4b387df0bb6)) (q (w 0x1ae2100c21703a2 0x80410b8027048a 0x8040e884c503a2 0x298c289835e8403) (w 0x232c48382a90a0e 0x176c2f389590d72 0x74401383150472 0x259c100810d042e))) (q (q (w 0x2a140e8420d804e 0x25641228612853f 0x84414f89070bc2 0xa7e10b81d1004e) (w 0xdac20385790869 0xfdc21e8c43120e 0x313c08a81111286 0x85c10a8c53032e)) (q (w 0x23c410081d10486 0x2c6414f8027126a 0x446363868b0df6 0x2f9408ac89b0c91) (w 0x24d40608a5f0222 0x8f410b83150472 0xa7c10081d1004e 0x9c5a78326804f))))) (q (q (q (q (w 0x1202013c1d1041a 0x9c2f282170422 0x65e2a1843a8223 0xb204fc09f05f5) (w 0x7945158011070a 0x74601385e512ce 0x8061a68a471075 0x3c1768b0f0b69)) (q (w 0x32a40e8886b1236 0x252429880270bca 0x9c2f28965042e 0xf6a0e8c0271eaa) (w 0x42106c0eb1b56 0x21ac10582158732 0x82c670423d83ca 0x2984016838d0022))) (q (q (w 0x298411e89670a62 0x246c654423d8a62 0x2b542f585b907f6 0x3df42d4429f8a62) (w 0x15e02b891b086e 0x3df46d380951001 0x11e402385a90fb2 0x15c654847508e2)) (q (w 0xe244358531053e 0x11e2cb87151322 0x11c21681010fb1 0x2002016c8c5005a) (w 0x32a403d813f02aa 0x116c232848d0322 0x1b4205833100c6 0x1e1c001847f0de6)))) (q (q (q (w 0x1f6407180ed0032 0x26442168bd316ea 0x1d5c3a6856d0e26 0x191c59688db0e96) (w 0x106c2cb802d0a6a 0x23144b385810b0a 0x18f412182410426 0x239429885df0bd2)) (q (w 0x3d5411e892f0946 0x8c108821703a2 0xe01381110bca 0x4440084491b8d) (w 0x2f4c18c839907c2 0x1c4c45485810836 0x191c435874b0706 0x24bc251800303ca))) (q (q (w 0x14c40e88f55047a 0x18f412082170422 0xe08880270bca 0x2a6200cc5411d65) (w 0x1942001c0270006 0x9940a083fb1026 0x6ec12382b302b6 0x1382013c325029e)) (q (w 0x178c435402d840e 0x15e193886d008f 0x19a203dc8b71195 0x183c0d1409585c2) (w 0x12b425884a7084a 0x406512801081db 0x1f72088c49f0021 0x82c008414f8732)))))) (q (q (q (q (q (w 0x15042a88a5682ab 0x371c56f80fe82b7 0x7461048a828347 0x4520adc15b0cd1) (w 0x1f7a103c64b067a 0x5f42194213938e 0x6ce40b81b282fb 0x1f020a6c3cd0299)) (q (w 0x3b5c008814d06fe 0x3c347f7414d8fbe 0x5347e287d8842f 0x5341be87bc829b) (w 0x85c1c987b6847b 0x1f041e683910022 0x1f7c0a687bd047a 0x420a6c7df17d6))) (q (q (w 0x2543db42179456 0xe043e040958726 0x2544d287bc847b 0x84c3e1814d0fb6) (w 0x19a47288560812b 0x84e2f187c8829b 0x1f1a120c2ed1c61 0x1ed4334424386d2)) (q (w 0xace0b18860853f 0x32a2170c4290cd1 0x12c47be42fb8bfe 0x2fe05f85aa862f) (w 0x199c33485410d29 0xc861a687328633 0x4ce099809b0269 0x3642088065017d)))) (q (q (q (w 0x4145c140658416 0x6bc00840bf8cba 0x4d61fd84d0820b 0x420d7c2870021) (w 0xe74008426584ca 0x34b400842879456 0xcc64f08f4e8653 0x44516802707cd)) (q (w 0x3d3c189402787be 0xdae0f2886b146a 0xf6e5258a35001d 0xf8646281e510d5) (w 0x42198c3311fed 0x82418943f78926 0x23141278966880f 0x10a21b5c36b0853))) (q (q (w 0xdac06a886b03ca 0xd441ab83e086d7 0x814665436b86d6 0x1f64000892f01b6) (w 0x23140f2886b06d6 0x10a41bf80108853 0x2efa214c8c51152 0x10a48048f4f03a6)) (q (w 0x79443580db0ab6 0xdac3ec8001125e 0x3f6c4544429918a 0x25941cc80110706) (w 0x21ac49780db0852 0x1f6446281e50002 0x10d63c6843386d6 0x22a4219834b19c1))))) (q (q (q (q (w 0x157402e4433886a 0x10cc02ec9650cd2 0x91c1e287768867 0x10a221ac433118a) (w 0x24ba214c43507be 0xc4a198c4330662 0x30e45258f4f1e92 0x9c5e844358866)) (q (w 0x9e0f288c50866 0x14d45be801300e5 0x1d5c34680c10cea 0x1d54397874d1322) (w 0x9a039c01b0c8e 0xf14039892f073e 0x7944628247037e 0x10a44b2843510d6))) (q (q (w 0x4644b182390326 0x211a013c36b0fb2 0x27b44b2838d0866 0x1cc3c188a880e7) (w 0xcc443540738866 0x12ec03988c503ca 0x40e788c480e7 0xdac3ec8073125e)) (q (w 0x9e4b38433004e 0x2312039c35107b5 0x22a401388010702 0x446c7886a8327) (w 0x9c400838b070e 0x64c1a588a91992 0x9c400838710d6 0x259c01581939152)))) (q (q (q (w 0x414f892e8057 0x79401541cf8056 0x8141d180108057 0xd2c58480271002) (w 0x91e0c981cf12ca 0x2004123839b1189 0x9e0e78965004e 0x9c43581e50485)) (q (w 0x1cc43540278326 0x9e01387d90056 0x1d42015c34b1c99 0xc433e4073804e) (w 0x107c10686f51772 0xd45e982e505ce 0x1a343a5871301d6 0x2bc63e40318eae))) (q (q (w 0x13a41768ad50c0a 0x116403985310b7e 0x10ac2168031127a 0x9c41288e50f4e) (w 0x231431e83150cba 0xc63a587130002 0x3d52059c0b31769 0x9c4128a9b0062)) (q (w 0x40a47cf4031925e 0x174c01889668327 0x2092018c027104a 0x2e4a0e7c0270ba6) (w 0x23140138825138e 0x8bc1b741e58002 0xc40f2888a8487 0x2844674031925e))))))))) (q (q (q (q (q (q (q (q (w 0xc34013800f041e 0x291c1058f7d05de 0xc2c7a488cc83cb 0x1cc52381e50626) (w 0x28400741e5821a 0x91e29883050c6e 0x91c62a8d9f047d 0x25940f2810d1996)) (q (w 0x32ac33341e58062 0x14c40f28f7d1236 0x209454c803112ca 0x3a2018c1cf004e) (w 0x185c7be8ccb01aa 0xdfc45441cf8022 0xc43ec8cab039e 0x9c4128a990022))) (q (q (w 0x7960a682e0839f 0x396418682ed041d 0xd3413081e501aa 0x9c0e788c50402) (w 0x3a0e7c0310fb2 0xd3451981e5893e 0x79651a81e4841f 0x9c4128c8f039d)) (q (w 0x32e449e41cf8cce 0x100c1fd88db05da 0x82c17d85a91236 0x14c41cc801119e2) (w 0x14d42ef85d31532 0x82e4b28027104a 0x1ca107c20f0021 0x1f6410588c50402)))) (q (q (q (w 0x1cc10087d88417 0x150c2a98ca880e7 0xe6c40081b90326 0xe6400883831152) (w 0x25943ec8073118a 0x24bc01881cf0416 0xd540f282148063 0x258c49780010fb2)) (q (w 0x1ce4b288c50062 0xc40398b4f12c5 0x64e168801080e7 0x420e7c2050021) (w 0x7fc0084205859e 0x82e2fe801083ff 0x4210ac28f0021 0x1804008423f8512))) (q (q (w 0xa262ff8010848f 0x42026c04d0021 0xa2c008404f809e 0x9b6138826c8517) (w 0x142135c27104d5 0xb34008405184e2 0x99e1338010851f 0x4213dc27b0021)) (q (w 0xa1400842818502 0xb361388608850b 0x42029c27100a5 0x9d400842c98592) (w 0x9fe13f801084eb 0x42141c2830021 0x124008427d84fa 0xb3e51780108093))))) (q (q (q (q (w 0x42168ca290021 0x2eec00842e79416 0xdae55b80108663 0x2c320b4c1690021) (w 0x16bc008436f84e2 0x107e477801087b7 0x42214ccef0021 0x334c008442d94ee)) (q (w 0x10d669080108867 0x4221ec7270021 0x9c405e44498e6e 0x11366c78010817b) (w 0x25ea227cb210021 0x2b7c008445384e2 0x116e70e801088b3 0x42232ce650021))) (q (q (w 0x39a400844759cc6 0x12065a5801088f3 0x42246cdc70021 0x3dac0084325864a) (w 0x124e1388d308923 0x227224bc2711185 0x3b5c008449f84e2 0x12fe7c18010896f)) (q (w 0x4226dc5150021 0x3e1c00844df8dba 0x7360e6801089c3 0x42277cdbd0021) (w 0x9c416044f7a07e 0xa9e15380108583 0x26721d6c3ad0021 0x9c44fb44ff84e2)))) (q (q (q (w 0x139e27380108a27 0x421ecc3d90021 0x186c00845158d76 0x87610e80108a33) (w 0x4228ec5a70021 0x23f4008451f8d02 0x8ae138822a8a43 0x42244c4890021)) (q (w 0x1f3400842c7858e 0x14ee43f80108a4f 0x42131c27104c5 0x3e8c00845558c82) (w 0x6060c080108ab7 0x42139c2730021 0x13ac008455f9e0e 0x158e7d5801089d7))) (q (q (w 0x422b2cfdb0021 0x9c41fc456b8ede 0x24e138809287f3 0x42130c27104c1) (w 0xec400842719f6e 0x1d603a80108763 0x42146c28d0021 0x68c008402d805a)) (q (w 0xbee17d80108347 0x4218cc3190021 0x19400843218642 0x15be750801080cb) (w 0x1baa008c1e50021 0x3a4462820f0402 0x25941aa805d0022 0x4625d803112c6)))))) (q (q (q (q (q (w 0x402ec6a10c95 0x12ec018896305fa 0x133a008c0110fb2 0x3a62a780db0a06) (w 0x119425883fb09a9 0x140c074854f01b6 0x7960ff83fa81d3 0x382a100c4750b49)) (q (w 0x5842ad447584ce 0xe6c80b896c82c3 0xd5415480e9100e 0x144415440e996fe) (w 0x1cc226ac1f70c9a 0x156e088830d05de 0xfbc0758d0312b1 0xfbe01b84a31122))) (q (q (w 0x1124119824318c9 0x156c05783ef05d2 0x14444a181110fbe 0x7dc326894b126a) (w 0x494465882b120e 0x3a410d80e909aa 0xd3c2b5843c81d3 0x12a446040e981d2)) (q (w 0x90e1cd87b68467 0x1f2425d85d900e5 0x8cc32483550a1a 0x192c1aa80e902aa) (w 0x2e6c083824287df 0x1f0c32283831156 0x1f74325835501d2 0x90e1f7864b06aa)))) (q (q (q (w 0x12ec47d82071cad 0x432583531022 0x23ec45a43ef81d2 0x440883ef0baa) (w 0x192c1a980e90486 0xfbe1c788aa8487 0x90e12185b302c5 0x56c18c800102c5)) (q (w 0x192c1aa8243202e 0x131421740e981d2 0x279c45581cd0652 0xe0479c42438c8a) (w 0x129c26743198486 0x44c01b89050a0e 0x3ac5b386d31632 0x36c2328319167e))) (q (q (w 0xb8c1d581a10066 0x6b444787dd100a 0x3a44f382430702 0x1e8a019c6450976) (w 0x395a0d0c507094e 0x62c1c188ab039a 0x19140d080330cba 0x1edc0e982a4839b)) (q (w 0xbac39189e701fe 0x22ac1c1803283a7 0x73632281cd03a6 0x73481682ed0a75) (w 0x1e3a0e6c0330c8a 0x1d820e9c2ef060e 0xe6c0e64243800e 0x13140c541cd8066))))) (q (q (q (q (w 0x73432289e708d6 0x1922019c0330cba 0xcc0aa86d70992 0xf4a019c9a5039a) (w 0x18c46a28421068a 0x1bfc3f8418b89e2 0xce15b8032839b 0x129a152c00b0485)) (q (w 0x149c25342b785ce 0xc660198f74860f 0x18d425783072059 0xcc322831912da) (w 0xcc18c8864868b 0x4444f0800687a7 0xcc4f387df067a 0x34c760818c887b))) (q (q (w 0x5540ff80070f46 0x1f7c074831907be 0x10f41a2803313ce 0x26429387308893) (w 0x19141e988ab0892 0xbac81640998066 0x3fc240818c87a7 0x2641ef87a30a8e)) (q (w 0x279c1a2843d07a6 0x3a4019831912da 0x119457240998c8a 0xcc18c896d0132) (w 0x1bb42f089588133 0x241c1c185d51156 0x2642788507084a 0x25b4092882b087a)))) (q (q (q (w 0xce32280330632 0xcc1768ab11195 0x3fe01988ca8133 0x3fe07f834f0ed5) (w 0x7fc07f40998132 0xcc49d40998132 0x1da41c7873c81ff 0x36c06982ed19aa)) (q (w 0x22ac1c78e08831b 0xd3c0eb8ab104e6 0x36c06980990c8a 0x20446878b2e8133) (w 0x123c20c819b07ca 0x23243a487eb116a 0x141c04c88c506e6 0x34c057803301d2))) (q (q (w 0x8744b8409981b6 0x14ec589845883af 0xe3c33188ab0c4e 0x1a9c354899f135a) (w 0x2bfa18cc5390c8a 0x22f425688d70316 0x23042f983191a96 0x21d45bd88b503ae)) (q (w 0x31340cd85391022 0x23240f887eb0832 0x2e842b488c506e6 0x34c06d818d0132) (w 0x279c01980e9015e 0xadc26940998cd2 0x3ca40198eb68317 0x63604c82e70342))))))) (q (q (q (q (q (q (w 0xd3c4f081e50625 0x26604c818b031a 0x2e84462815503f1 0xc420c6c0330992) (w 0x20440c681a19b72 0x26401984c91742 0x16f20c6cf2905ce 0x13c445a84250baa)) (q (w 0x18cc31a84d1003a 0x3ca4408818d05ce 0x7e200ecd990066 0x2314408801d0902) (w 0x765a78f290066 0x1fac14683ef1191 0x132c5d081f101fe 0x191404c801d01b6))) (q (q (w 0x231200ec03301d2 0x682019c8b50bce 0x310c18e409985ce 0x1fac05d8b47116a) (w 0x3fe334852d0c3e 0x8cc79485db1021 0x22ec04c82c502aa 0x11a204cc8c5003a)) (q (w 0x3f5a0c6c001058a 0x3ca43dc8355146a 0x58c04c8001031a 0x73c410418d803a) (w 0x4e40b141d782aa 0x26610b8099003a 0x26409cc2331259 0x33fa04cc18d003a)))) (q (q (q (w 0x1cd20f8c09906aa 0xd540f882e7146a 0x1b7a04cc18d0132 0x63603985d91b36) (w 0x199c0db828107e1 0x74074818d029a 0xc34177873508ae 0xb9c1a7831319fe)) (q (w 0x1dfc2ad418d8132 0x534333828103e3 0xb9c22b801d01d2 0xd3c18682ef0626) (w 0xd3c0f8414d8132 0x6ac0bb41f18132 0xc4c0f8827f07b6 0x2640a68075069e))) (q (q (w 0x1b7c500874280eb 0x1d439e8b4705be 0x1cd400e874501d2 0x33040c6876119fe) (w 0x5343b481cb0e4a 0xd3c18682ef05ce 0x46ef40758132 0x220400087be8133)) (q (w 0xb6406e414d90ea 0x317404c88ab079a 0x19141b988bb1192 0x375a0c6c075003a) (w 0xd54065873d03fe 0x58c00080750f6e 0x1d4083839b003a 0x1ee20f8c01d02c6))))) (q (q (q (q (w 0x85c3ea89a10bb6 0x740b180010fba 0x115c2b041f983e2 0x3a40888e510cd2) (w 0x1d40658355003a 0x3824584824883ff 0x7e41aa80cb03fe 0x58c03a810703e2)) (q (w 0x1ca0f8c645003a 0x7c43ec801d03fe 0x58c03a81070002 0x3fc0a641f1803a) (w 0x85c46082c5067a 0x740b189a11022 0x192c0f880e906e6 0x7e662188bc81ff))) (q (q (w 0x5345bd82df116a 0xca440888cb031a 0x3fc46480991156 0x23143f585370336) (w 0x41c0f882c506e6 0x1d405780e90c8a 0x765a7801d02c6 0x114422b85d71951)) (q (w 0x16a203ac01d0eb6 0x100403a873502aa 0x2dc334407587f6 0x2de00682a48133) (w 0x20a2074c0271049 0x1dc440e87b90c2a 0x1f2400088f881ff 0x1f740008932820f)))) (q (q (q (w 0x7c62538e28831b 0xe241c6801d064d 0x8ce2a0843a83ff 0x1202124c45d06ed) (w 0xc9a13fc2ef01a6 0x36a43db42819df2 0x19143f588071112 0x181c1af428d9aba)) (q (w 0xa96403828d05fa 0xa343f08a850399 0xd3c3f580010fee 0x201c3db82a5015a) (w 0x1b5c0ef8182815b 0x9142de84e90b02 0x16c51e41838a62 0x66462184030ff2))) (q (q (w 0x1fac3f3876d0656 0x60c3fb80c10002 0x419c3f04199851a 0x314c61141cd851a) (w 0x310c21b87f90dae 0xc9c0608199039a 0x45400087eb069e 0xa3432481830fee)) (q (w 0x72405687e70f6e 0x2b614687e11002 0x60e4028a430e1d 0xd0c19e8bcb1f9d) (w 0x19a2056c807015a 0x70a0ccc65d0466 0xe5440241cd855a 0xd6c1aa828083bf)))))) (q (q (q (q (q (w 0xe4410b4233815a 0x1fac1198355064e 0x1f840e480ad06b6 0x2b63258801051a) (w 0x200a0e4c34b1611 0x1f82119c0ad15e2 0xef41f542818ba6 0xa061a58280851b)) (q (w 0x1cf213bc35104ed 0x3f3c19d8a350222 0x3f42152c7eb06de 0xab60e783511dd6) (w 0xc7c15680030fc1 0xb8c579874b133e 0xa943f3863d0756 0x2b4401836f1f9e))) (q (q (w 0x43db83df0fd2 0x1f941a581228007 0x2b42f288028247 0x85c1c28122854b) (w 0x200415287e10442 0x1a0c05081848247 0x2862988c9f192a 0xc3f58123100d)) (q (w 0x27422940038fd2 0xd2c4e884350e7a 0x1f84175802b0392 0x1b5c20187fa8057) (w 0x2bcc3a689910466 0x2760f480ad1006 0x2cc087806f0071 0x1b64349807101ca)))) (q (q (q (w 0x7d469585dd074a 0x1fb43b6809d0ffa 0xc0434683690cba 0x1d5c4e787b70182) (w 0xb6c056880315e6 0xc3f5802b0fca 0x1f8400187eb02a6 0x2b42eb88028057)) (q (w 0xe4426f40719002 0x9dc3f280710ffa 0x1f8401580010f6e 0xae00183690466) (w 0x1c61c88a430fd5 0x19a472885250fe9 0xc03887e50956 0x1ff410b82330a62))) (q (q (w 0x200c01585df100e 0x5e423f402b815a 0xc5e5880680e3 0x77c001c02b0fce) (w 0x27652187e88057 0xac3f580030305 0x3d4299402b900e 0x272059c04108be)) (q (w 0x1fac0018805071a 0xc40288070732 0x17cc0ca87fc813b 0x1f94119832d0bda) (w 0x26b432c809d0056 0x200c4008af30e9a 0x3960018805015a 0x6ca07ac1c50641))))) (q (q (q (q (w 0x3942f287e10696 0x2b44018a430fd2 0x39601587e51002 0x1fac00183831009) (w 0x3e2423a400381ca 0x1234065873d04ce 0x1f9417582330a62 0xc3f481dd0056)) (q (w 0x3943f580010f6e 0x2b44018801100e 0xa3c0164003813a 0x1ff43f987f08057) (w 0x2b440185d70bc6 0xb32016c0030fee 0x1c7f4409d88e2 0x1fda072c0d901a6))) (q (q (w 0x200a091c0030f16 0x1f820bfc0ad02fe 0xb6400817f005a 0x1fdc1ca8f271df1) (w 0x1fac01687e50006 0x13410a402d8466 0x51c031800b058e 0xdd41bb82650292)) (q (w 0xbb44f8404d85f2 0x5262578306828f 0x51a0bfc4b10309 0x16ac39e82e7098e) (w 0x1fdc13f81550a62 0x51c39e41838006 0x60c14487f5095e 0x1fdc3f4838d04fe)))) (q (q (q (w 0x290c38787e50006 0xb20c1c807005a 0xe343f481b394a2 0xfd414082728393) (w 0xc3fb81b30fd2 0x19740568803005a 0x37c09181c90306 0x356a001c0ad1006)) (q (w 0x175c074402d870e 0x37e2f08906815b 0x2d3c4b541238f56 0x25ac1cb801c8307) (w 0x2e020d9c1831196 0xaa40d980030732 0x25ac00e81831196 0x17644834183821a))) (q (q (w 0x60c16287de8367 0x15442af418392d6 0x60c0928b948393 0x60e0df8002824b) (w 0x3920dfcf751269 0x77627b83650222 0x77e0018397042d 0x6ce4b38ac30365)) (q (w 0x19740d981230fbd 0xaa40438a748247 0x25ac09281231196 0x21c2043c9591eea) (w 0x21c091c125050e 0x2e4c0928871173e 0x2fc4b640879122 0x4944388c7f0367)))))))) (q (q (q (q (q (q (w 0x21e04381f58006 0x88609280bf10e1 0x21c2119c54f0005 0x232a139c1250366) (w 0x4bc41542778722 0x1a3a097c891010e 0x3b6371822901da 0x20ac448800512fd)) (q (w 0x21e0928871010e 0x1f7c4658001037d 0x19743d54087810e 0x6cc09780868503) (w 0x22ba043c12510e2 0x164001412f820a 0xe1c0014059873a 0x22bc1c2828f1816))) (q (q (w 0x54e092887102a6 0x1f2143c2390159 0x82c10a823f04ca 0x7a41ab88af051e) (w 0x297c4658387073a 0x21c418a80c30726 0xa1c4ac8087024a 0x3f0a03ec22112da)) (q (w 0x1c5c1fc879d102a 0xe140f488af028a 0x273c3a5899f14be 0x6c04386470eae) (w 0x38341ab812510e2 0x25b414389591eb2 0x304402842a58442 0x188409f878107ce)))) (q (q (q (w 0xa94057817102ee 0x21c18a8ee91c1a 0x25647ac81b706ae 0x85c110896d050e) (w 0x8844b6828712b2 0xc10b827784ee 0x273c110896d00fa 0xa1c4ac86470eae)) (q (w 0x1f609288710036 0x100c34282770005 0x85c092887100fa 0x8844b6828712b2) (w 0x25641108f2a80fb 0x21c403e8059050e 0x1f6110896d024a 0xa059c4fd0165))) (q (q (w 0xe4c1c88277864a 0x494438837d115e 0x54e0a988ca854b 0x3ccc0dc86bf08b5) (w 0x22bc1c983910006 0x21c40a9837d054a 0x34da03ec07d024a 0x10441df80cd0962)) (q (w 0x21c403e81b282a7 0xfe203ecb95024a 0xc23d8e0d028a 0xe141ce8a3d115e) (w 0x16a426f89490806 0xc0405881e912da 0x1d2c4cf82db0182 0x1d344c88757139e))))) (q (q (q (q (w 0x21c09288711536 0x172c29885e51056 0x178c48385d712b2 0x1f603e87df12ce) (w 0x16c4237805907c5 0x2564483807d126a 0x175c2e585e31056 0x259c09288710bca)) (q (w 0x21e0df827280fb 0x1f6139807d10f9 0x37c03e807b12d5 0x25ac110896d0502) (w 0x1ee00088cb00fa 0x256405f812312d9 0x7d4092887100f6 0xe741c3812e80f7))) (q (q (w 0x21c41ad8c7f0006 0x1f603e896b024a 0x1f446581251dcd 0x2fc03d87df12da) (w 0x1ee043812510e2 0x346a03ec0d70005 0x2c141bd8379031e 0x2c614d8062810f)) (q (w 0x660e480190cd1 0x41205fc1b90005 0xbb42da40df86b6 0x2044217807a820b) (w 0x4961a781f68247 0x48e322834f0245 0x48a097c5411031 0xa0c7c64b06aa)))) (q (q (q (w 0xe6c1b2881b0096 0x1ee40c783df0002 0xef40498b9a8097 0x36c1c6880f05d6) (w 0x4c436240939052 0x17dc60680af1736 0x203c1de80e90d96 0x24c40d8535071a)) (q (w 0x26b41d180031322 0x209c4068a9b0e9a 0x2d02049c829031e 0x39e0738267077a) (w 0x542618517002d 0x14d405d8da702b2 0x26443ab86b30d1a 0x1d54397874d135a))) (q (q (w 0x3b9200bc19b1536 0xc00b881b0346 0xef4241813701ce 0x209c3dc880d05d6) (w 0x6043b94017831e 0x166c43c86630a5a 0xe3c00180db0cb2 0x1d344d68017101e)) (q (w 0x204419b880d1536 0x39e0c788270096 0x39c410827f0e49 0x203c1c7800308ca) (w 0x12c4088337002e 0x75c214877281cf 0x203431e86870bda 0x209c4078659066e)))))) (q (q (q (q (q (w 0x206c3438859031e 0xc32c863d01ce 0x203400b880f071e 0x209c0258811066e) (w 0x204419b8093031e 0x58200bc8290096 0x5c03d404b9d82 0x24e06d8002802f)) (q (w 0x231a06dc01b1941 0xfcc43740e7980a 0x566338807a826f 0x65a0b0c67300f5) (w 0x39d4464418182a2 0xe443a4419790aa 0xbac3a3807b049e 0x1cd20d1c2f705f2))) (q (q (w 0xfec273800f0bae 0x1d241de856e8367 0x18cc0d98769072a 0xbe417b82eb0e8e) (w 0x3a0d1c07b0346 0xbe40d187250bca 0x360c77e41a385ee 0xe4400782170e6a)) (q (w 0x1d6c17587470ed2 0xe5417b82f90346 0xbdc17c82eb0e8e 0x6dc1ad828c801f) (w 0x3c3a441b380f6 0xbdc0d1875b0366 0xa6c135400f85f2 0x6ce193886c8347)))) (q (q (q (w 0x22d20dcc4771179 0x440d41bf820e 0x14141e441d79022 0x94408441f58a9a) (w 0x79a084c187022e 0x3ac44041178446 0xd341f541879252 0x255c11289048443)) (q (w 0x17942eb85e31052 0x9ce0c688c8844b 0x1ea117c22f0b09 0x165c03d428193d6) (w 0x19942fd81f4851b 0xa3c58d81ae8537 0x151c00142a5859e 0x6060c080028553))) (q (q (w 0x1a0a156c03107c1 0x152400142cf895e 0xb7e1c688aa85b3 0xc1e2ca820314c1) (w 0x1d6a18cc5b91171 0xc7667c89510d5e 0xa190ca471f01 0xba44ef417782ee)) (q (w 0xf3403d432985fa 0x3d607a807a867b 0x8d21a2ccf9097d 0x99c22c831d19da) (w 0x2e6c38580cb0b2a 0xd141a8832905d6 0xe04001423582aa 0x231c11a88ab01aa))))) (q (q (q (q (w 0x25a218ec345069a 0x1204319842d0706 0x231c11a88ab063a 0x65411ac345069a) (w 0xca6133837a863b 0xbac5cd84e30e16 0x2cd44b483831156 0x8d4298831d0416)) (q (w 0x5541a2834d118e 0x25547a88a0e8417 0x19a2105c3450416 0x133a11ac2670a5e) (w 0xc7625785050a7e 0x22921a2c2b7099d 0x290c03d435586fe 0x93e127807a86bf))) (q (q (w 0xf7c1b4c5d70559 0x1c0c193436f925a 0xf7c1b78931003a 0xe96337807a86df) (w 0xaca15dc2650575 0x3c5a1b7c36f0722 0xdbc1598391072a 0xca627183288567)) (q (w 0xab21b7cbcb00f5 0xefe42d83ab8bc6 0x1ef400184eb00f5 0xe5400183250e8e) (w 0x469a839b0732 0xda443343c98566 0x6c443743cd87be 0x23ca0d8c26b0792)))) (q (q (q (w 0x6c41bd814502ca 0x21bc0318049079a 0x43de800f0792 0x9a43a341658566) (w 0x1ec22a83750d96 0x43de800f00c2 0x115403d41b18566 0x4f41e9c37704d3)) (q (w 0x3c0d8816500be 0x17e15980010f7a 0x3c030826907b9 0x1867ac80010f7a) (w 0x1843d68e3510bd 0x1ef402f83cd1eb2 0xacc1e4886f0002 0xf341e4886f03be))) (w 0x5f893e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,1277980),(2,106115154387097),(3,89070240276505),(5,14631403667),(6,14631403683),(7,102816350970009),(8,99514124730453),(10,299611716231608098855497998361),(11,76169152746272812272721960),(12,1139536056761974828),(13,974901),(14,16711589932),(15,1135043453592805421),(18,118211795402848),(19,1384560),(20,1139532216054325307),(21,8449514115398290841644),(22,102261359812637),(24,116560380239984),(25,109964048203817),(26,513165417194493137499368051697914164224006),(28,9740205152083120300036),(30,136347495350312),(33,8449568162992670687328),(34,109961364504713),(35,98964167270452),(36,86321394720812),(37,64382199778489626193453100),(38,71333633962277180995166252),(39,112710479093804),(40,112159850864685),(41,112160656171053),(42,20771641885505120832108639064814682118),(43,12080193588),(44,139093858492461),(45,103064136238452171058913286),(46,136896714375220),(47,7822230201710592557101),(49,11678236816),(50,69218973125754596474691628),(51,1062975420436734133),(52,102816283893919),(53,106115691405456),(56,479133691380275356906772583492195738320900),(57,138552693661808),(58,99516675145772),(59,309522187094500574044067250180),(60,100616656592982),(61,254),(62,117108257234972),(67,963873136809689239),(68,95668317429856),(70,98964167098409),(73,117110136283164),(74,139100503080984),(75,98964167499828),(76,139101106602048),(78,138554371514413),(79,6863008549520194945173),(80,1031430429822328934),(83,124256760553619),(85,117661972979867),(86,8120999976),(88,97318255968400),(89,968384432145899622),(90,1531274456545533971),(91,119860458881089),(94,11476983853),(95,88520954478620),(99,292180146544188141653834743833),(109,100067638714487),(111,1121502422637944876),(112,8154023897059201384501),(114,959366237305086017),(115,136352328122432),(116,917544),(118,1031441424938508390),(119,136901680930869),(122,869294244153262124),(123,824258248953741414),(125,125905155678252),(126,7969817698090406297748),(127,5111697109237527760501093981134888),(128,139103590645804),(129,14631403719),(130,115460868956262),(131,954873082366459969),(132,66498779211523657947078752),(133,963870386419851410),(136,101167217795116),(138,75264081834659612935897184),(139,68310876614821645363994726),(140,16711491696),(141,55012360035185511142490136),(142,1031439775671165030),(143,8781668110262699606118),(145,9187311814155498094632),(146,1121513418157105248),(150,69218087537911223741988928),(151,9335047908976143106088),(152,1031423831544315944),(153,7969822190145161552008),(154,7969952822022749978770),(155,1135012671293653037),(156,1026937276159164516),(157,124255954845767),(163,125908175724707),(164,959382731657461804),(166,954868686333870134),(167,1134990673343520792),(169,1031441426146467993),(170,125906229436460),(171,959372835650158745),(172,1949886),(173,139098422247448),(175,124259243827347),(176,190),(177,14228562004),(179,36573216159653064612380701),(180,435803255473469442647319289900),(181,869297544702009446),(183,12953510057),(187,990879888884989980),(188,1585320401322631191),(189,1261042532360593428),(190,69218419633351046926245990),(191,1031441426817654949),(192,121504357154844),(193,106113677393948),(194,1031440325292630162),(195,7896161326729886113815),(196,115461003173990),(197,8117526766917120065580),(198,1135023664531472449),(199,136901345738792),(201,106114751537196),(202,1062975418288357420),(203,76170481051470903827701824),(204,16979329052),(206,869299194036543639),(208,7084364966007848206400),(209,97318256001069),(210,55617266180278545673420828),(211,46524927122264234894378948426043916294),(214,16980287516),(215,792727003912568876),(217,12080578612),(220,963886881375977558),(222,88521223315552),(223,954873085051469896),(224,959367338092019865),(225,95668317397088),(226,106113677860960),(227,106113677795424),(228,139101979017260),(229,869294245227429932),(230,1076465325107781728),(231,99517145063468),(232,8449626711988192583849),(233,8117526758670648778914),(234,126035128912322157192298546),(235,954868685393428505),(237,8707894651365021622436),(238,41210388498001957754719898607634882604),(240,1139536614504243244),(242,887308643468460076),(245,136353737048184),(248,1017930626324775059),(249,869299193969549478),(250,9335034403127479705696),(251,136903493353568),(252,1121506821019451456),(255,16711131195),(256,8449626719132534988844),(258,97318121644076),(259,75264081834659063180083296),(261,1116992223658836012),(262,3813588059175344966522127390773645502092320774),(263,869294244153393196),(265,900803496478908440),(266,1062946280089681964),(267,16980418604),(269,136902688047200),(270,8449568168489088360492),(271,102262970998904),(272,869299193835159705),(273,92919941062758),(274,623988278578781951435867996256),(275,96218610196582),(276,100616656707686),(277,8043699249428670226477),(278,100616522457190),(279,1071980968410472550),(280,100067035119783),(281,121510329843740),(282,1139531114798669868),(283,968378385838825619),(285,10847144907794593128457),(286,837753097936936984),(287,1062946280492531756),(288,125906229420180),(289,89070643593281),(290,16711852231),(291,139104127393836),(292,767579348206737263809467400214),(293,1139541013222342803),(294,828762390618603548),(295,12953395353),(296,990910129816895584),(300,102262634881069),(302,26296424220610443245461524),(303,1139527817404776500),(304,130307430506541),(305,97318054649901),(306,102816082649132),(307,102815814148140),(309,95668988559405),(310,102266259726381),(312,8744788135111842758700),(313,1135023667216056444),(314,97318255829036),(315,102815276302364),(316,139101106503744),(317,130303604858924),(318,130303604662316),(319,1031441424804110380),(320,63),(321,130304007315500),(322,130303202009132),(323,11342389349),(324,130307497500716),(325,1062946280492335148),(326,16040452198),(327,106114751733804),(328,990910129817288800),(330,76472712533407704160846004),(333,9335083945472763830368),(334,8449559144798098718866),(335,16980287600),(336,131403519107230),(338,477901076893251419556918919212),(339,1067479020399124524),(340,121510733455388),(341,900812292571930664),(342,116561118437488),(343,136354744041584),(344,84628386433234242399084569),(345,14227767361),(346,4645216558143371571892739855777832),(347,959382731254562860),(348,69218862391245859177250918),(349,1148520721263484972),(350,1139532213839986740),(351,8117540287062857916569),(352,138551351525421),(353,158471136067117589551607054342),(354,16711590041),(355,97318121750572),(356,106114751782956),(357,810731501515186228),(358,138554371571757),(359,1017933926604660917),(360,8449401512213265580076),(362,69218382699329952165331046),(364,139103053766684),(367,102262970974253),(368,16979460192),(371,99516742271020),(381,1067479020398837804),(387,1031441426146566307),(395,8449568168490229342320),(396,71335072947944112853401664),(397,16711630906),(398,986405426651365472),(400,74961850253654616991539320),(402,102815277228076),(403,16711581748),(404,8338914712451395379244),(405,69218825493253562442252390),(406,14020088513050138386517),(408,8117274541696272703532),(409,1139531116745236676),(414,12819325111),(416,3579060210200169652249),(418,8117540287061851013164),(420,1121522215524966502),(426,1026922976333275181),(431,1581243),(435,114912388055181),(436,116561118437477),(437,58336906543589930118029356),(438,4464535452037144829977),(439,1532087),(440,6896549161611433551316247430733849),(441,1121501872478748696),(466,238),(467,84628386433217749590450201),(469,116561118437449),(470,8744788135112648163372),(471,1020131807986449198361308733460),(472,8449563658842482196524),(473,11437512782895235981337),(474,19345137664821423367127046),(475,66498041319215767084171292),(476,990909026748538976),(477,869295895434493996),(479,7822320312743520837684),(480,16711868512),(484,116560313163841),(485,125908175773859),(489,102816283836560),(491,3732359554131352128755719853236277),(492,614076597166927524316241395756),(493,106114751643692),(498,12987070831176628543513),(503,102262970974237),(507,477895938183556624260329283628),(509,13221773458),(510,13355991186),(511,14161297554),(514,106115422937257),(515,1031425481885687956),(516,3726656680787848871941),(517,11953940561512800755716),(522,116561924391109),(523,125358017413317),(524,136901345747107),(527,7121298989300558536748),(528,13423403111),(529,118210990497894),(530,14362935495),(531,14362927207),(536,16040444007),(537,1031425481885761580),(543,105559894859840),(545,1031423831812808851),(546,7416419872882549883033),(547,837753101963763736),(549,6267479993880358082788650075193350),(550,828761849185247276),(551,1031441426414854188),(555,14698168466),(556,104466155331628),(559,968384432145981542),(560,130869429954477903000576008),(561,1531270608053706772),(563,9150400302811999830056),(566,106115221553215),(567,125905424130092),(569,116561655931021),(572,1139541012483694636),(574,105561237266496),(576,1031423832416747564),(578,136352327270441),(579,139101106339868),(580,869299193835233324),(582,1031427131152957484),(584,1031441426414862380),(585,138551350435885),(586,114912724066400),(587,138550545227821),(588,114912723607648),(589,114912455172192),(590,114912656949345),(594,990910129816936596),(595,14295916706),(597,124258908332213),(603,100617462030380),(604,981902380739747986),(608,869295895434625168),(614,292180146544188137805409624072),(620,118761685827746),(621,1031427131354554412),(623,1139536611148349484),(624,9150400302811999830060),(625,124259512238235),(628,8338820134109770457190),(629,9408681737044121247788),(630,119311441764448),(631,9335169524311379607596),(634,119311441666144),(635,614076294640320210779918991404),(636,119311441272928),(639,1026913085091373101),(640,119311307448416),(641,136903762026592),(642,119311307055200),(646,136903761928288),(647,119310501748832),(649,138554371711021),(650,1139536611953655852),(652,842266049990410284),(653,981896881436475563),(654,8707894634869057962028),(655,1031432078149599276),(656,1062975417483051052),(657,1139536612691542069),(659,981887535050678316),(660,1139536612692492352),(664,15369789542),(665,972888031303450760),(671,121510733455456),(672,139103053766752),(673,121510732996704),(677,121510330736736),(678,139103053717600),(681,121509793472608),(682,959366237372227628),(687,139102986543148),(688,8154442781860312612961),(689,9335119974267701608492),(690,842272647463206956),(691,7933005275835791097952),(696,131406874599526),(697,7674714822310257369228),(701,227807264501280808414853890054),(704,124258102853734),(706,130857051668582),(707,120960775880800),(708,120960239009888),(710,990910679237263456),(713,15235047526),(716,1031442525658071142),(719,8449433037409784758374),(720,9187446933139301253222),(728,1031441426146426982),(729,16711852128),(731,129757741351014),(732,1062975419899781222),(734,8338820134109770432614),(735,69218936178212807294337126),(736,855784545454309478),(744,75263971158698770306474086),(757,129757741613158),(760,1071980970558169190),(769,138554371768539),(774,1031440876323504230),(775,8449369985366539518054),(776,1116985074148745256),(777,125907370295398),(778,309514329482587028516182892550),(789,968389382095683686),(791,302093036513265115335368261654),(796,136901345615968),(807,136903694672041),(808,869297544366473360),(833,124258908299445),(835,37783433413511580186583125),(836,1396146124611698710),(838,3547417),(843,8449577175690826236006),(844,240186664894134611164583370772),(849,3481969),(854,130857252995174),(858,66498742336049359281397801),(859,3186983),(864,108862993883238),(868,16980336736),(871,3449143),(874,3547447),(875,125907236061286),(879,109962035609672),(880,116559507824724),(881,1031433178601300070),(885,16980410413),(891,9335119975916029411356),(892,138550948823105),(899,9187293793158845071384),(904,139103590522982),(905,3383639),(907,14698373299),(911,120409073926299),(913,11946705042),(914,92369849565224),(919,3514721),(922,125355198398564),(927,1135023666812846133),(928,15237560108916392214578),(930,116559105376340),(931,98966919331892),(932,105563989098560),(935,100063678742569),(941,136350314676344),(943,7416383844085530919057),(944,89070643593240),(946,69218825407669225529745510),(947,37782916796572979628900377),(948,138549337931900),(956,16980336853),(957,97318457319579),(960,106114751733918),(963,106114550341785),(969,1139532214645030940),(971,119860996178004),(973,129757741351058),(974,869297544366342288),(975,1017916332472443042),(980,136901546942560),(994,14499591243684718878724),(1001,954873080286421076),(1015,1396149973036736534),(1033,990909029164671124),(1036,119860459012136),(1039,103367511432038388318265369),(1041,9334867745196685008940),(1070,869299194237984937),(1071,119860459110452),(1089,9335174023512558084198),(1099,124258908168355),(1107,1135006073418686504),(1109,12483231802),(1113,7859155233203050152083),(1116,119860459208768),(1127,125908175700070),(1128,1031443625975374005),(1129,7416460409127688257689),(1130,69218862391235961693569126),(1131,972895731106521190),(1133,544986138285875268),(1145,9335083946572611223604),(1147,1540348728224423943),(1149,16711753824),(1151,12544222867120810532893),(1165,124259512262803),(1167,136354073247864),(1169,138553096503420),(1173,1017931726775959654),(1179,139104060285024),(1181,1139532216055365696),(1188,1139536613565079654),(1190,16040583271),(1192,9150616484391481917560),(1198,1062975420436652134),(1211,103367511400512091415044121),(1212,12617964804669589348377),(1218,3416373),(1224,3416405),(1231,3383607),(1232,16711590057),(1234,16711606453),(1236,3088695),(1238,3416445),(1241,12544817384603760893972),(1242,13356163251),(1249,990910679572750483),(1250,1391662868097171476),(1251,17114341559),(1255,3547445),(1256,106115020169379),(1258,8449514108801221181593),(1260,124259109585043),(1262,119861063262405),(1264,117110337872019),(1267,136903493329049),(1273,1031443625975373988),(1287,833265447134494760),(1289,102265454215226),(1290,7859114700806403817619),(1305,106115020038291),(1306,101167217713299),(1310,1531271707766587412),(1311,990912329042010260),(1312,1121506820281933977),(1314,125357278396474),(1315,125906430894243),(1317,101167217844387),(1321,125352446558249),(1323,119860458881048),(1324,1396149973036736550),(1327,1387138925356941332),(1328,1031448573777617060),(1334,16980222149),(1340,139102919499930),(1347,3136315816840481808389),(1355,25233924183),(1356,15301812265),(1357,25233924151),(1360,136902687924377),(1363,11437512780695071825939),(1373,954862087452164245),(1381,8449437547608159887508),(1383,138550947881005),(1384,6494015113553259995285),(1385,125356808806458),(1396,12618104422856248696854),(1404,118761685827731),(1407,124259244089522),(1409,1139531116543770772),(1420,3514649),(1422,11437512782895236112425),(1427,12544168821175362166809),(1434,9150652539580336504876),(1437,84628386469267435451236372),(1446,1031430429688086697),(1447,16711688373),(1453,959367887847833753),(1455,136903493427353),(1459,11437373172956055093273),(1460,118211594469399),(1462,11363649243207575085076),(1463,1031448573710500004),(1469,279803768724151291762180300820),(1485,102816485245076),(1490,869294245227561108),(1495,1121495824360308884),(1497,1116992224732848248),(1500,10330568524683177787400),(1507,55616491376532992417751176),(1513,12618104419007823659030),(1515,1531291499445788740),(1518,62870636635070971071570060),(1521,1121495824964198548),(1526,105561236963369),(1533,1531274456680013844),(1538,105564391546944),(1539,11437661434118532382758),(1540,138551351525429),(1542,114860497212369227316109332),(1543,1531345382561980498),(1546,7084364968756828586048),(1547,117659958976631),(1548,104466155479194),(1550,1139532214243139642),(1555,1135009369000779805),(1557,864783495552966720),(1561,1135033010379825176),(1566,16711688375),(1567,138551888248956),(1569,16711868617),(1573,9335119980317432512564),(1577,93393098625440303915671572),(1586,64684320575458385446764693),(1587,153933305774087),(1598,4645231397704560354186831107629076),(1601,9297974253752610160668),(1609,74960485181075215837495444),(1610,106115154485396),(1614,981896881436541108),(1615,106115154485412),(1619,102266795630643),(1631,186923151433795),(1632,12148170806),(1637,99516809379952),(1638,37783433354953238614933524),(1639,1139530564975902900),(1642,12148170810),(1652,1531305792627163204),(1659,106390084321065884673318929),(1660,136351590015096),(1663,1031425481885515820),(1669,101167217672339),(1670,102266930438209),(1676,124259512311955),(1677,963870387829194903),(1679,138551350435869),(1689,837768495126552628),(1690,102266662002753),(1691,7859258841836089974932),(1693,1031430429688012948),(1697,119860459159610),(1699,815244451554738204),(1705,9335169524312118607992),(1707,250093207596888775321025060889),(1710,16711688361),(1712,954846687443263509),(1713,292170473846215003929512673288),(1714,16711868629),(1715,8449478082752980951085),(1718,869295894494970001),(1723,1531362967366049812),(1725,7379526384735130779800),(1727,16980484301),(1731,990910679707459780),(1739,1135032458745028649),(1740,136901480063124),(1741,136902688022681),(1743,16980336797),(1746,16711606441),(1756,864790646271262784),(1757,864790646271303744),(1777,8412688192243150422164),(1779,119861130395734),(1782,100617461899412),(1785,1135009371953569832),(1800,8449581680390569533588),(1811,7121298996998347890838),(1812,124258908332179),(1814,15385147566806989971476),(1823,864790645600100416),(1830,102816686710932),(1832,2072781),(1833,68915450200581002192322588),(1840,824258248618221716),(1843,16711852185),(1852,1135012671294603304),(1858,810740296265924657),(1862,1139547059998621724),(1863,138546787426345),(1864,138553766936617),(1865,125908712857797),(1867,102262970974261),(1873,105559894786089),(1874,125357210992681),(1875,136354743484457),(1881,125358956970084),(1882,864783495015768128),(1883,109964049055808),(1886,139103053717532),(1887,1135028610454421532),(1895,76170185777458886856572993),(1897,139104864895072),(1901,109962438058024),(1904,1139547059999383672),(1910,102262634881053),(1921,139104864895004),(1924,963875885588340800),(1927,109964048506944),(1933,7896062250293172306071),(1934,64684541954404968146813080),(1936,1031448574113259684),(1937,100617462030484),(1946,124258908332215),(1960,136347495735337),(1961,136354743648297),(1962,13422764073),(1964,139103590523037),(1969,139104865656952),(1974,9150400301162933714972),(1976,136352864600105),(1979,9297992278594801811496),(1996,1135044008784920662),(1997,1117018610058854465),(2012,9150544426797242687608),(2018,756688308403052568),(2019,125357748953229),(2020,1116958681775538200),(2021,76471199679666695801569324),(2027,6789217052031327764520),(2032,1531345375180005396),(2046,8412688192242478907539),(2054,9335047913926362038324),(2059,16980287584),(2070,102262970974273),(2075,14631403698),(2088,206720401309817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab2030c08d1015 0x21bc03083df1f96 0x206202fc05f0792 0x5960f084df1eb2) (w 0x229409c84eb0e69 0x40445283250202 0x172c0b28eb28363 0x6c42ae85490bca)) (q (w 0xe4c00183df0bae 0xf7c156839100f6 0x1da20b2c05f06fa 0xe440d8c32509d6) (w 0x5943ee88ad00f6 0xc1e4800106fa 0x596159805f0726 0x1be40d8c1b100f5))) (q (q (w 0x43ee83930006 0xacc1e4805f0722 0x77e2f282ac80bf 0x8401186890ef9) (w 0x8e1cf89688043 0x2e920f0c9c700f5 0xcba134c82708ce 0xcdc17481f3033a)) (q (w 0xe6c0078002833b 0x3443b4432f9a6a 0x1da417c804a8793 0xc941ca818d0792) (w 0xe4c00183df1812 0x6c4001404b8722 0xe4c1ef8c090096 0x1ea025c3950722)))) (q (q (q (w 0xaee03181b18576 0x3c1e94395827a 0xe441ca83930006 0xe561c98003001e) (w 0x22ac60e810115a5 0xe4c00183950722 0x5921cac04b06fa 0x22ac60e833101ae)) (q (w 0x3c192872281af 0x12c1ca80d709d6 0xe441be83930006 0x1f6a007c07b05fa) (w 0x35e159800102ca 0x199c1238d9f016d 0xe441c98003001e 0x155c2af400f8096))) (q (q (w 0x22604480028097 0x16a2192ce670691 0x135c212433188de 0x29a03cc0790dc6) (w 0xafa053c10b1a36 0xd743d4410b8a0a 0x14c4021811e857f 0xd2615988ba823f)) (q (w 0x82a1aec08306cd 0x9c157420b803a 0xd9e00e84e0855f 0x522091c3530245) (w 0xbdc293414985d6 0x5f619f817c86fb 0x203214ec6350539 0x2684103411b8236))))) (q (q (q (q (w 0x80607d8200840f 0xb52032c50900c9 0x6c26642d580f2 0x31e32180c6867f) (w 0x235a112c5cb0449 0x7427b439189f6 0x77600e81dc872b 0x69a01ac6430069)) (q (w 0x190c10641a798ce 0xf0e1e1807a841b 0x1ea1dec3bd00f5 0xf1403d43c987aa) (w 0xf1e1e3807a878b 0x1ea1e6c3d100f5 0x504001407b879e 0x50e0a180028283))) (q (q (w 0xa0aec15d0005 0x4fc001413d827a 0x5160a28002827f 0xa1e7c55d0005) (w 0x13c00143d18ab2 0x35606a8002809f 0xa067c0cf0005 0x32400140d181a2)) (q (w 0x6de0db80028193 0xa0dac1b50005 0x12400141bb8376 0x6ae0d580028093) (w 0xa0d4c1a90005 0x154c00143d38a86 0x6f60de800287ab 0xa0b8c1710005)))) (q (q (q (w 0x5cc001417582ea 0xe0b6800282e7 0x14a0a5c1510295 0x54406e405382a2) (w 0x5460a8856081bb 0x22f20b6c35d02ed 0xd7620d842312ee 0xf7618682ef1829)) (q (w 0xf861d2894d02c1 0xf8e18882411b71 0xf721f9c0cf0e91 0x504124435386a6) (w 0xe3419688930c4e 0x121c46442498bee 0xbbc00e88c50492 0x21d445e80eb1e12))) (q (q (w 0x1b544d682b106e6 0x25e438d87150d1a 0x22d42df88bd0946 0x21d41f088c50bce) (w 0x81c004881106e6 0x13fc29884e90836 0x36641f0801d0976 0x3a8c408420786a6)) (q (w 0x4b4196c8c10493 0x192a096c20706a6 0xcb2096c12d0606 0x4b60968baf07c6) (w 0x2406e84870599 0xb1432484370b7a 0x11c420a8531003a 0xf8425d85b70dae)))))) (q (q (q (q (q (w 0x26844088ea5025a 0x81c184864a840f 0x1832096c9a5025a 0xe7c23742078976) (w 0x215429188c9040e 0x124c2374207825a 0x16c6d28874858b 0x3043c288bd147a)) (q (w 0x21541038aa10f86 0x1d22181c403025a 0x108c27d845f15f2 0xb1410386d70606) (w 0x81e09688550a46 0x4b442a85230925 0x173446242c588de 0xc0e1038aa1116a))) (q (q (w 0x3c72184c12d0a51 0x21d41a382f1067a 0x21543c284d70c2a 0x1e6a196c7c3025a) (w 0xd4e0a08145075a 0xdce03182c70ebd 0x2154604832d03f1 0xc244648303025a)) (q (w 0xf7625d8b6e83f3 0xddc1d48b690fdd 0x267c1ee86310c66 0x3041628875075e) (w 0x81c0fc84210f86 0xc0c464832d117a 0xc2409688551812 0xbc419e837683f3)))) (q (q (q (w 0x4b442a8c0903f2 0x13c10a41f98612 0x51416383ad1172 0x347c60481f9027a) (w 0xb140968855073e 0x18ba0fcc3091192 0x3ac20e8bfb0cbe 0x30400d84a300b6)) (q (w 0xf0445e430985b6 0x21d41ee858f0612 0x26446487c30f0a 0x369445a812d10aa) (w 0x7e418182c5040e 0x1a9c0178bb88613 0x100c32f87410882 0x109c5938bfb1366))) (q (q (w 0x6c26b84a300b6 0x14aa1d7c2db0182 0x16b41d683c187a6 0x103c1e088b887bb) (w 0xeb42d243c187ba 0x22f41e086310966 0x14343278875075e 0x3024249830906a6)) (q (w 0x7e404c88c91a3e 0x81c16283030f86 0x26609688550f0a 0xfc24d80490121) (w 0x30402d8d76807f 0x310c3e18875117a 0x21543c28aa11b4a 0x1dc6664091825a))))) (q (q (q (q (w 0x18742ce8aa70916 0xed41498299052e 0x10241c4801b02f6 0x1b343b381ed05b6) (w 0x1cac67b873b0d52 0x30429a85f31c5a 0x84407185a080ef 0x170c03b831f0fde)) (q (w 0x185471688bd0d9a 0x22c43c287c30182 0x17cc47d85350036 0x26446080911192) (w 0x4b442a82db118a 0x8dc3a440779542 0xcb419e8459117a 0xd1c5508c090926))) (q (q (w 0x244464807710ea 0x3c3c096885511f6 0x92403bc0991182 0x18dc05583768123) (w 0x34641d683188133 0x8043a440ab8a62 0xdec133874882f7 0x14c4055817b028a)) (q (w 0x1de03b8eb68157 0x2ac17c82f70e91 0x124c6048d1f00ee 0x230409688550a46) (w 0x9e403bc3e10122 0x141c2e688b48123 0x2ae03b8349118a 0x2b2a096c33d02b1)))) (q (q (q (w 0x5ee40881231b76 0x21541c48e291125 0x1cb41f280d102f6 0x244464850b0f86) (w 0x184c4628503091e 0x23042988749094e 0x204436088b5087e 0x13c428384250066)) (q (w 0x24605580770692 0x1a240d980d302f5 0x8443a480910d9e 0x1b046d2861310ea) (w 0x10fc01988c11022 0x141c21288b50c8a 0x1dc1a4850b09e2 0x369475a40338156))) (q (q (w 0x1f0c01980eb10ea 0x13c428588b5117a 0x1dc1a488c50a0e 0x1de1548a3e8067) (w 0x1292019c0330c91 0xcc242409180fa 0x5cc13a83788157 0x5ee024817281a7)) (q (w 0xfc20f6c3cf0cd5 0x19aa0fcc357036e 0x164c44b420785b2 0xc3427f80dc846f) (w 0xb7c4b442498616 0x9e605b88b884eb 0xa4e1e383c500c5 0xaca14cc18307e1))))))) (q (q (q (q (q (q (w 0x292c07242b38002 0x3f1c0bb42c59d9e 0xc0e22c80e485bf 0xc2604982330689) (w 0xc6617681fb0621 0x223a181c3030ac9 0xb7416d88ad02d6 0x89c14686ac82d7)) (q (w 0xc7e1a0801485bb 0x824237839d10dd 0x255c18f89330b62 0x20a4114888f0bae) (w 0xdda18fc5cb0bca 0x18aa196c2f90282 0x3ac4a08769096a 0x88c108868901c6))) (q (q (w 0x223c54d874b133e 0x101a1a0c7dd0452 0xd04437834b1906 0x24142eb8957063e) (w 0x179441482230bc6 0x21ba18fc7dd0b96 0x9cc00785b10412 0x255c2e5831f1192)) (q (w 0x24142f288290bae 0x110c3b4431f8bc6 0xd1e06487688683 0x1a24071812b073a) (w 0x267c1ab87870056 0x41440b2874b1192 0x54c020834110de 0x88c114888f063e)))) (q (q (q (w 0x255c2e58211044e 0x24142f288290bae 0x3245e3431f8bc6 0x23fc22287810c1e) (w 0x26441ab878711a6 0x59416e874d1192 0x2754499886f20a2 0x25040a980410b3e)) (q (w 0x183a064c5311256 0x16c420884d301a2 0x137475f89330942 0x3ac309841b17a6) (w 0x1c4c346888f074e 0x23243a5875702fa 0x18ec437800f152e 0x95c21c858085bb))) (q (q (w 0x16a453082730696 0x3243ee82dd0412 0x14c418f892b1282 0x20a42eb89570b96) (w 0x3262f189050bca 0xd2c12982cd051d 0x8240e885b704e6 0x8ea12bc5310086)) (q (w 0xc8c37782970d6e 0x273c36a840b14be 0x2f4c19f871b150e 0x30425180eb018e) (w 0x16c2318a3d0276 0x18ec29884a30182 0x894289851e818f 0x31c499895d0822))))) (q (q (q (q (w 0x23240be816b111e 0x1f7412b886f001e 0x3242f288290f5e 0x178c482892b1282) (w 0x172c2eb89570a62 0x11140fe8768818f 0x4ec11187688277 0x143c1ab81c50266)) (q (w 0x3c46441338082 0x32443781330277 0x255c2f288290b96 0x4ce2f189050bae) (w 0x4cc4ea82230681 0x20a42eb89570b96 0x4ce2f189050bca 0xd2c17782cd0865))) (q (q (w 0x7442db82730ed2 0x255c29880430412 0x3242f189050bae 0x20a409980c70446) (w 0x1f120b5c5cb0bca 0x1a442518b2708c6 0x1bc53080391266 0x297c08781e90026)) (q (w 0xb6c48289571ac6 0x2c643668991130a 0x4e07586890da6 0x30449982330449) (w 0x4cc3ee80c90172 0x4a01cc16b10de 0x108c26c40138c7a 0x4c4a0806f89ea)))) (q (q (q (w 0x223c0b5886f0072 0x31c10882230452 0x241406481330fba 0x178c4ab85311052) (w 0x4e2eb85cb0bca 0x16da01cc00f10dd 0x3c43140c7859a 0xbdc3a340c9917a)) (q (w 0x21bc699810f85f2 0x3c0874133801e 0x4014834882d7 0xf7c0b588530266) (w 0xa60998669001e 0xbb408682ef0485 0x35418940298052 0x5ae00989648267))) (q (q (w 0x3aca0bec13d06ed 0x7463348e5105b2 0x4e20bac14302e9 0x255a112c0d50126) (w 0x199c4ab423b83a2 0x3acc38f837a84af 0x2e6c12b824704f6 0x8ec1c088a505d6)) (q (w 0x3aca12bc95705ce 0x9ee4ab804b0ef2 0xe04452823506f9 0x9ec09c80cb0e6a) (w 0xf7c4ab823b04ae 0x5f61e6817c846b 0x3a9a11ac39b0469 0x208212bc821003a)))))) (q (q (q (q (q (w 0x27746f1427b94a6 0x22cc090807709a2 0xa43ea42dd8282 0x8d41128e530622) (w 0x8d61ef8257039e 0x95e11a82eb06a9 0x95c1ef822517c5 0xc4c13d89548627)) (q (w 0x7ee0fd87348627 0x89418983510619 0x8d2112c25707be 0x6b44ab42578732) (w 0xf7c112813904ae 0x3aca09cc235072e 0x8963338e5104c2 0xe8c0674235803a))) (q (q (w 0x255c1a782ef061a 0x4e4460801d046a 0x986169829284af 0x95e20c82570e69) (w 0xc4e1de838d1149 0xfac13182a102b1 0x7412b831307d2 0x23041a7823512ae)) (q (w 0x71c6b641598272 0xc2c1768734838f 0xc4c460423593c2 0x64c14942578272) (w 0x18a150c3f104c7 0xf6c26043138376 0xc7e1dd81ab0376 0x22920cec3c30339)))) (q (q (q (w 0x1dec0d5838f1832 0xfa41f582c907b6 0xfc2164c1391182 0x22940c9838f0376) (w 0x230416483bd0526 0x2c432842c98272 0xe3445282eb00d2 0x95c1f483eb0116)) (q (w 0x1a616481391182 0x18a045c9a90645 0x5da058c79d027a 0xb7a12bc3d1009e) (w 0xc24119818b0a02 0xbac0d842c98126 0xcfe1a5827a85bf 0x255409c88c100d2))) (q (q (w 0x93c410406982b2 0x255409c88c10bca 0x255a1a0c95302b2 0xd4e29680690cd2) (w 0x255409c833f1181 0x7ec13d433f82b2 0x255419f89e1046a 0x5bc124427b82b2)) (q (w 0x5444382e9066e 0xd043ea80bb17f6 0x23041a9827b125a 0x2ee0ac89550272) (w 0x255a0b7ca9b110d 0x3a9a112c069044a 0x3da124c82102b2 0x327c0fd809b0b96))))) (q (q (q (q (w 0x255409c88c1192a 0x254c124816f02b2 0x255405d89910e9a 0xbbc06e409b82b2) (w 0x72c0e7844d046a 0x4e4460834b049e 0x1a44ab89531046 0x26e04d815912aa)) (q (w 0x6404d80690475 0x1a6112806912ae 0x5841de83871149 0x1a443382070137) (w 0x1a404d88668177 0x26e05d8eb303da 0x2ee1c3835f1155 0x3de034886703a2))) (q (q (w 0x3da09cc29302c1 0x29120acc8211532 0x93c0ac416f870a 0x7b6060857a8397) (w 0x64034816f10cd 0x7b459d836c8033 0x1a340b7c0c101d6 0x24b400a8a9b0eae)) (q (w 0x3acc2028779110e 0xe741c38247114a 0x26c43387a103a2 0x6403480f702b2) (w 0xde200cc1cb0faa 0x5ec0b9806b04fa 0x3c433409b828a 0x6446080f780d2)))) (q (q (q (w 0x3dc1af88c08033 0x1a41c4886681ef 0x161a00cc01912ae 0x2292034c5030466) (w 0x34a00cc0f70032 0x98c1f540d3827a 0x3de0db835b07e2 0xdd20acc343063d)) (q (w 0xef41f541cb877a 0xa340e141d18306 0x7ee1ac821a8387 0x231a103c00f0065) (w 0x81e103821b801e 0x82c31c8399118d 0x2a64103c2070366 0x5f403142259022))) (q (q (w 0xf5442f423585be 0x8ee112800f07a6 0x1be413b81410e8d 0x197405f823b02e2) (w 0xda211dc225001e 0x81e10380190976 0x1414184807d0475 0x8941cc82070692)) (q (w 0x89601988c6840f 0x82c11dc00f0365 0x93e0c085868493 0x6cc31c819912d1) (w 0x2a641128207001e 0x9ee80b886e84c7 0x81c13181991051 0x1f6c00e823a840f)))))))) (q (q (q (q (q (q (q (w 0x747a842638002 0x89411d82df8032 0x1f72184c0190bbe 0xe64184431f82b6) (w 0x16cc4b44309844a 0x8940cc8309031a 0x620c6ca99040e 0x63c4138207815a)) (q (w 0xc26408800f1016 0x7340b0418d831a 0x8920e6c3a50b0e 0xe3c449433788fa) (w 0xcde19b8018867f 0x59a1a0c23b1d49 0xe4c4318e850502 0x3a941a4818d0682))) (q (q (w 0x21bc15e81cc82cf 0x59c27c839b0726 0x6320b3cea5031a 0xa0675281cd8736) (w 0x3a940c683970415 0xc7a0b3ca9902ce 0xd240b380010736 0x7d20b3cea5031a)) (q (w 0xc742a6810b14da 0xd0431c80d912d2 0x642ef81670502 0xe6c007827a8217) (w 0x9ee17581dc83eb 0x744b142bd8732 0x10c42b88334863b 0x116400386370146)))) (q (q (q (w 0x4b40a48c190362 0x772003c2e9067a 0xa0418f8029072e 0x6340b3810b03ea) (w 0x405c4b440a39d4a 0x1c613412d803a 0x59c0c681f5202e 0x42c140831f1d4a)) (q (w 0x63475283970146 0x28e0078326800f 0x42e00381cd1021 0x20a40e4812f0cd1) (w 0x632085c0070216 0x42c0038811072e 0x6c17f81d4800f 0x4be17582348217))) (q (q (w 0x620b3c5d7055d 0x126c5ee418d850e 0x6c416380630092 0xaea05fc0bf02fa) (w 0xa1c124417d82fa 0x6f4102803e8363 0x1ef43e08107025e 0xc7c00783830bba)) (q (w 0xc7c131839b0002 0xcdc0d883490002 0xd22083c019000e 0x3c3de412f84c6) (w 0x6f61cc83368363 0x6f44b48639092d 0x6f40b541c9866e 0xc7a0dec1070392))))) (q (q (q (q (w 0xd2408380010732 0x3f22083c337037a 0x56c15f8239001e 0x41c19b83490002) (w 0x9c00c85d7000e 0xe641244107800e 0xcdc00382bf12d2 0x6f6007833682b7)) (q (w 0xe6c0e4c0930729 0x7409687db0052 0x41c19b81bd0366 0xf2096c31502b6) (w 0x4b400781b3003a 0xf619b80070472 0x8e400f812303ed 0xf40ad800f0366))) (q (q (w 0x405c0038337020e 0xb1c11f403d820e 0x99c1be83cd0c06 0xe5445680e50606) (w 0x3960e481cf0702 0x1e01e818d000d 0x3a5a01ec4b70391 0x4b6003810786be)) (q (w 0x6cc00380f712d2 0xd7c0ff88aa82b7 0x1c0ad87dd0fb6 0x7410587da82b7) (w 0x6ca0adc15b0393 0x2c740d3412d825a 0x267c58c80eb0766 0x310c36186c71282)))) (q (q (q (w 0x365c060890516da 0x4b441489691266 0x6cc00d835f1156 0x56c00383df0032) (w 0x69e7a9882682b7 0x69a0e6c5db0031 0x6ca0adc15b003a 0x56444741a7820e)) (q (w 0x67444641d592d2 0x56c0ea812d003a 0x60c034412d800e 0x60c1dc4069800e) (w 0xf620adc233000e 0x1a40ad83630542 0x78400381830592 0xe7c034c007025a))) (q (q (w 0x1434127412d8366 0x4b44148d97120a 0x6cc01180070306 0x1764482402380d2) (w 0x1934455850d071a 0x4b61a7807303a2 0x8c096835f04e9 0x4b603480070032)) (q (w 0xc420adc39f1265 0x134c409863109d2 0x1420e8c4251f8e 0x14042c6849b092a) (w 0x7d42e481d083eb 0x9440bb8125104e 0x8cc0118093033a 0x640c18069025a)))))) (q (q (q (q (q (w 0xe840d94023800e 0x1f7406f8eec80d3 0x112a06fc023000e 0x22ac62189410946) (w 0x37c2f0835f120a 0x20a4003801916da 0x30e01180c30f5e 0x24cc06181e1111d)) (q (w 0x6cc011800700d2 0x2d3c01181b3073a 0xef41104069800e 0x37e1af83ee8187) (w 0x1a44b4812d800e 0x4242c340698046 0x2ec0d94109804a 0x1a401181250177))) (q (q (w 0x14fc48f4069800e 0x42627681090a96 0x38c0758025127d 0x25a40968022804b) (w 0x1a654c802380d2 0x21aa092c18307d9 0xe3c407412d8062 0x8c034820683a3)) (q (w 0xd2c1c481b28047 0xa4c0e383bd1156 0x1a60b08023000e 0x1a20e3c2231f71) (w 0x462034c023031a 0x25a40fd89050bb2 0x1a40118019050e 0xe144564023800e)))) (q (q (q (w 0x466147812480d3 0x4961de86c9199d 0x1b2400e84ef0ccd 0x1c01186eb024a) (w 0x19140b380188047 0x7840b08023024b 0x2aec0bb4007800e 0x2ac408402382f6)) (q (w 0x28e05180328157 0x59e051800f01cd 0x59c42a805f0365 0x9cc6cd890480bf) (w 0x7403985e70732 0x176c3084167831e 0x6402f80ab02ce 0x6ca02fc05f00e6))) (q (q (w 0x5f2039c00f0392 0x3c3a34167836a 0x5f402480030282 0x59c03e839904ee) (w 0x6c4197839b0732 0xe055805f0df2 0x1f62aa82eb0e45 0x2d6c03e839b05b9)) (q (w 0x1f617580d90292 0x95c50a81430015 0x10ac7fe81290242 0x1dc206800a8243) (w 0x48444c85091a6e 0x155406c82b71426 0xe641c18d0d19aa 0x4a412b841680ef))))) (q (q (q (q (w 0x142415b84d316b6 0x4ca090c0d9068a 0x4840bb81d30252 0xd1426985091f8e) (w 0x4862aa80d9056e 0xe6403e839b00ed 0x1de00180ab00be 0x17c03b82bd088d)) (q (w 0x306203ec0030156 0x111c094c33d0282 0xe6c04982e70486 0xc03e80770732) (w 0x25a2001c0ab00be 0x17c055803913ce 0xe54c80030fba 0x206201cc0ab114e))) (q (q (w 0xe6409083d10552 0x20a43dc80390736 0xe02f80ab0006 0x324c1b381292059) (w 0xa4086801d03ba 0xd2400781b30126 0x642ef83990002 0x2ac1cd80030156)) (q (w 0xe6c04940399d22 0xa44058017061a 0x204441481d7001e 0x1c001810d0072) (w 0xe60d683488007 0x3a9425d81650475 0x1d6005807480bf 0x37b203bc0cf0485)))) (q (q (q (w 0x177c0e4407d81aa 0x97a02fc01900be 0x19b2094c393048e 0xe4c094804b201a) (w 0x17c1a48ea5035a 0x5d405b41298006 0x19b4649828503ca 0x3af404981210316)) (q (w 0x1d2090c04b003a 0x1d62aa804b0ef2 0x1d404a827b0479 0x17c1a481290242) (w 0xc37580031d4a 0x3af4008834880bf 0x3d8a008c65d0cd2 0x6cc3758075803a))) (q (q (w 0x8940008349001e 0xe54c805f0006 0x17e33386f70cd1 0x682001c0030611) (w 0x1cc19b41218632 0xc01380190bae 0x6cc1cd803c80e7 0xd24014800f021a)) (q (w 0x1cc00185d70002 0xc01383370032 0xc18a80e4807b 0x21bc00083490052) (w 0x43419b803d001e 0x3ddc16240e580e6 0x41a4823901ca 0xcdc007886f0006))))))) (q (q (q (q (q (q (w 0x18a01ec073007a 0x2ba2039c1b50352 0x5c2072c1790ada 0x6ca094c1a9027e) (w 0x12cc3154133837a 0x5d6124833682cf 0x4bc00780750365 0x175c19b803d02ea)) (q (w 0x204c81b403d8032 0xf401340759606 0x89424b803d8006 0x5d67268ace825f) (w 0x5e65208a350dbd 0x8e450780d502e9 0x4bc112803d0006 0xd24000814f02eb))) (q (q (w 0xb120a7c225007a 0x5d400f82390246 0x89401e8003029e 0xe64139401f825e) (w 0xdec03d826a8247 0x642eb801e80f7 0x5e200fc003004e 0x283c5d98a4b0bb2)) (q (w 0x1da097c2390032 0x8e47e487070832 0x401c414f85fa 0x4cc008812f029e) (w 0x4600f8003044a 0xe008818d0005 0xe00183970079 0xcda008c2ed07f5)))) (q (q (q (w 0x9840fc40038006 0x7e0db835707d6 0x209a01cc3a312d1 0xd7c12c403d831e) (w 0x258a097c0030366 0x17600183df00ba 0xfa41f881bb0525 0x53e1de885c8267)) (q (w 0x5d614981ab07d5 0xd2c09982d30f02 0xbf402e4179807a 0x4be092812e80bb) (w 0xa0bec1ab0625 0xe20bcc12f02f2 0x4bc0bc803d1342 0x4ba01cc1250dd6))) (q (q (w 0x6401c85df00ba 0x4ca01cc039039a 0xa3c746805d86b2 0x172097c05f0cd2) (w 0x1764148969051e 0x4be0018039025e 0x3c0a0bcc5c90031 0x62e001803901ee)) (q (w 0xffc36f83911bcd 0x11e40058d570bc2 0xb642b18a570f2e 0x199c0ac82470cd2) (w 0x640bc818b1ea2 0x6cc01c8003000e 0x355c7cc890482b3 0x75407b87dd0bc2))))) (q (q (q (q (w 0x4bc0ac89691266 0xc00380190366 0x5d41ed40f78072 0x7e2097c1330326) (w 0x1b40384133851e 0xea41498a590fde 0x1c62ef80ac80db 0x8441eb836b068d)) (q (w 0xea41498a590076 0x141ab841f111e 0x3da002c1b710de 0xc05d801900e2) (w 0xb61af802c80e3 0x62038c12500e1 0x12c42f81ad005a 0xb601c80030ef2))) (q (q (w 0xfa2025c46d04b9 0x2504025888f0786 0x2e414783591aca 0x1f7402e88290336) (w 0xe4747896916be 0x21bc0018019000e 0x1e0928071005a 0xf41a58cf90899)) (q (w 0xc092802d803a 0xe416f403d8072 0xa9201ec125007a 0xef4149807f010a) (w 0xa3c1a5848907e2 0xf4003404b839e 0x1c0838002800f 0xf61af88a8800f)))) (q (q (q (w 0x1a02ec15d06f1 0x25c00c4007824a 0x1f62003c0070366 0xb40034071841e) (w 0x5a001c0030072 0x27847eb402d8696 0x494001407f8126 0xe418e80068007)) (q (w 0x1e00c80030bb6 0xf201cc5e31131 0x177c0034085871e 0x692001c0190006) (w 0x342c1344007805a 0x209c1a58a4b1eda 0x18c13283788033 0x2b61cd833e812f))) (q (q (w 0xf6a02fc05f1051 0xb6466740b981a6 0x2cc42d40bb8cd2 0xa2a069c80b10c6) (w 0x1ac031826500ba 0x1760d581bb07b6 0x934406834b10a1 0x41e2cd800281ef)) (q (w 0x34ea003c0071015 0x216a092c0030126 0xb403f41598bc6 0x24c120872480ff) (w 0xad20aec27f024a 0x5d600180430a02 0x202c0ac84110a3d 0x3c8203fc00300fe)))))) (q (q (q (q (q (w 0x18dc0a284a703fa 0x214c1de810f06ee 0x1fc1c68007024a 0xc08685310976) (w 0xc0ae8158800f 0x5761af885280ff 0xe340ae81250555 0x1c119817500fe)) (q (w 0xe3c0ae400781d2 0x12c1af81d080ff 0x16a420980c681d3 0xc2988209024b) (w 0x1fc1d180e882eb 0x71c6bd4007800e 0xd2c67c85b1061e 0x1c0d988270412))) (q (q (w 0x332a003c003021a 0x18da074c00302aa 0x22a41758311062e 0x24c29880e9071a) (w 0x5fc31b40e98006 0x5e600182eb0622 0x212074c5e501d1 0x1c04680e90bca)) (q (w 0x90413f875a810b 0x3a60018093011b 0x24c074817904e9 0xfba074c0030a62) (w 0xa0bfc003091a 0x2bc0bf408d811a 0x5542d8890316f6 0xe8c00185390336)))) (q (q (q (w 0x3ee410e810482ff 0x2360018155011a 0x2762082ccf90621 0x14c4082895119f2) (w 0xa3413641058006 0xbb4108811f03ce 0x2bc7dc8d630406 0xb8c321808d020a)) (q (w 0x4244558037127e 0x94021835f1206 0x2234086853102fe 0x6cc074800312c6) (w 0x9e2003c007010a 0x12c42578747089e 0x215409b80290c6e 0x96001810d0a62))) (q (q (w 0xc0aa80931925 0x4840148310806f 0x2fb2021c0030412 0x10c01b40858732) (w 0x204201bc093021a 0x10e01b81750732 0x8e41b28e4d0581 0x43404980370086)) (q (w 0x246c0a383fa806f 0x147c2488279095e 0x10e00181550a62 0x10c1b284db0159) (w 0xdc1d18003021a 0x492003c007004a 0x25a2012c0030a62 0x216a003c00702d6))))) (q (q (q (q (w 0x14c40ed4037808e 0x15c42d40438006 0x6cc030800302a6 0x1d82023c0070f7a) (w 0xc13f834b148e 0xbac0a4863680af 0x15c7e28070811b 0xe341af87c080af)) (q (w 0xa02bc7db00ae 0xe3466a407199fe 0x3641a6807102ae 0x15e023800700ae) (w 0x1f0c298808d088d 0x1c63e183990006 0x110c2d48011061d 0x36429883510412))) (q (q (w 0x37cc40840118006 0x72424680651eaa 0x15c038801101b2 0x1960018047000e) (w 0x23600180d911a9 0x14c41c681791125 0x19406c83990006 0x1c023805700e2)) (q (w 0x24142f48968808f 0x1f74008808d1052 0x1e003804710de 0x1a008c4af1e69) (w 0x113c42f404783c2 0x4431b84b10e8e 0x1be4001853105e2 0xe64003804710aa)))) (q (q (q (w 0x46437804710aa 0x15e00189e10261 0xa032c4110005 0x16ac00140718412) (w 0x3a62d28002811b 0xa082c5a30005 0x80c00141098512 0x4960fe80028243)) (q (w 0xa098c5a90005 0x2d34001414985a2 0x5e6625800282af 0xa0bfcd670005) (w 0x291c001418b9aa6 0x63e63e8002831b 0xa0c9c9b30005 0x1234001419b889e))) (q (q (w 0x69674980028343 0xa0d4c9f30005 0x30cc00141ad91e6 0x6d67cd80028363) (w 0xa0dec2b90005 0x61400141c7854e 0x7262dc8002830b 0xa0e6c6d70005)) (q (w 0x166400141cf8b6e 0x74e34b800283a3 0xa0eac5bf0005 0x41c00a41db8b62) (w 0x41e3098002802b 0xa0eec7110005 0x14c400141e58bd6 0x7de371800283eb))))))))) (q (q (q (q (q (q (q (q (w 0xa0fcc6ad0005 0x252400141fb8656 0x7fe441800283fb 0xa101c8d10005) (w 0x167c00142058eca 0x6560ca8002840f 0xa104c2170005 0x19c001420f8886)) (q (w 0x85e4ae800280cf 0xa10ec8cf0005 0xf2c0014221853a 0x8ce1258002844b) (w 0xa11ac2710005 0x454001423b864a 0x8f616a8002822b 0xa123c51f0005))) (q (q (w 0x40400142499c22 0x3ee07d80028203 0xa100c2010005 0xbec001424b89b6) (w 0x93e2908002849b 0xa128c51d0005 0x137c0014257966a 0x5560aa800284b3)) (q (w 0xa12ec5150005 0x1204001425f8762 0xae015800284c3 0xa131c46f0005) (w 0x2840014147828e 0x54e0a980028143 0xa076c0ed0005 0xc1c00142418482)))) (q (q (q (w 0x1e603c800284cb 0xa08fc11f0005 0xa6c00142698662 0x9c6190800284d7) (w 0xa063c0c70005 0x4762538003823a 0x5a13dc0f30e45 0x15c18540178672)) (q (w 0x61200bc2e9002e 0x24c3418c930962 0x424046405783ea 0x5a046c1a504f2) (w 0x3c8c02b4017810a 0x6c43e140578126 0x24e0da88c6810b 0x8f213fc1f5059d))) (q (q (w 0x3c6c2e0423d8672 0x47c146826d067a 0x340d2854b0522 0x7d409081e704fe) (w 0x23400b82e9045a 0x24c0fa827f0242 0x48408e4017823a 0x5e00b80d91cc2)) (q (w 0x23208ec0d91cc1 0x2360aa811d02aa 0x9fc046839700ad 0x5c0e081f51192) (w 0x1c00882e9008e 0x460a383fa800f 0x5d42e880250039 0xc9c4d281f5003a))))) (q (q (q (q (w 0x89c12a4007800e 0x6ac0dd804500c6 0xa3c154814302e2 0x1d6c0688247034a) (w 0x694098401783b6 0x1167aa8eda804b 0x12bc31b87170071 0x76c0fa803d004a)) (q (w 0x14aa01cc0070712 0x129c15484570286 0x71c0d28104807b 0x98c0fa84e907fa) (w 0xe8401e804781f6 0xe402bc39f01f6 0xd8c0974039800e 0xe244558277002e))) (q (q (w 0x1c1cf82fd0742 0x5e00380570072 0x35ec01282230079 0x2ac1d081db03ea) (w 0x5c1b08007001e 0x39a01cc00705fa 0xe4007839f04c6 0x28a00bc007002e)) (q (w 0x197400b4039803a 0xf61cf8006802f 0x22b202bc01702d5 0x43c04f408d86be) (w 0x12bc581821d03b2 0x76c10b806502f2 0x87417781bc813f 0x99403884a709d2)))) (q (q (q (w 0x27e0fa81db013e 0x34604f8159053d 0x694257891b0021 0x460fa8071039a) (w 0x16404f80d1008a 0x29e2068c4bb0412 0x15a08ec4570152 0x5e00b81eb01a2)) (q (w 0x79c271827d02e5 0x19e033800280af 0xb3c10e802910a9 0x32014c279095e) (w 0x34625784a70336 0x5a08fc1e1002d 0x3c08f80e701da 0x78410d411f800e))) (q (q (w 0x66e11e804482eb 0xa7c0dec5e51015 0xda076c0ed0142 0xde00b821700ce) (w 0x3b401b8d7f0051 0x5c08f809503ea 0xde6bf90368053 0x6cc167818b00cd)) (q (w 0x5c08f81f50052 0x16449d81008053 0xa400781e10976 0x8da00bc017023e) (w 0x13a42de85810352 0x357461e8649048a 0x16f2014c01703ea 0x19241228203028e)))))) (q (q (q (q (q (w 0xa40518011134a 0x2aa008c1f5002e 0x2940c84017801e 0x18c3c384570152) (w 0x89c11186370526 0x96c12984af0076 0xd5c131828f004a 0x922014c01103ea)) (q (w 0x3ec25783fd019a 0x14240ed804709d2 0x16f201dc01103ea 0xec022404783ea) (w 0x14fc2c340298052 0x9468c83fa8077 0x7d413182470a32 0x30240148017004b))) (q (q (w 0x115a00bc0070052 0xa62578d19044a 0x1d6a052c1091245 0x7d41de845903e2) (w 0x2a40da80aa8153 0x3a5c00b8969004a 0x5e00b8969000e 0x25a2012c16b007a)) (q (w 0x5e00b8025007a 0x5a012c22703f1 0x34431b403d83c2 0x1c60481f505e2) (w 0x5a01ec03d002e 0xe7c034401786de 0x1e01e8007002e 0x15cc09c40178412)))) (q (q (q (w 0x7c0ee8053093a 0x1c00b801102a6 0x1c04f8044803f 0xccc115401f803e) (w 0x19428481db03fa 0xf600b80070022 0x5c25d8059003d 0xec135401f800e)) (q (w 0x4400f8505038a 0x3e40a5401f800e 0x2444e18a7909ca 0x12b427985450052) (w 0x12ec02c810e8053 0xa540d28d868077 0x13cc57f80170076 0x4400381f50052))) (q (q (w 0x57c0a381348053 0x13cc256802901b2 0xf2014c01103ea 0x87201ec01102a6) (w 0x41c11184a7023a 0x1c014803d084a 0x35fc01d8c9c80a7 0x87402981a503ca)) (q (w 0x5c0838223094e 0x1c01e8029084a 0x6b2014c03d008a 0x19b201dc4bb00b2) (w 0x51c22b403d806e 0x7d4257891b00a7 0x6146bf804280cb 0x36426980750962))))) (q (q (q (q (w 0x10e0088065034a 0x10c75e83971275 0x7c00b80070052 0x87417a8456803f) (w 0x1d1a014c4af0312 0xea032ca13070a 0x7c00b80070052 0x155c01490368077)) (q (w 0xbc40324075800e 0xec03a82f305ea 0x19a01dc01f002e 0x1c01482e9006e) (w 0x1a00fc01f0076 0x6cc00b84bb00b2 0x3b840214017803e 0x399c00b801f000e))) (q (q (w 0x13a40e740078022 0x852008c1f50846 0x1ac04b401788e6 0x51404d81bb0356) (w 0xa3c00b8250803f 0x73a00bc00704c6 0x4fc0b9402980e2 0x73201dc05100c6)) (q (w 0x274403882ef07f6 0xef4026404382ae 0x744151874504de 0x1c00b823f08be) (w 0x22a026c263051e 0x59c54d821101c6 0x4243cb87d303a2 0x9c16d8007009a)))) (q (q (q (w 0xb0c30e404d873e 0x9440cf85770bda 0x182c2308113103e 0x1614017841b0872) (w 0x84414b8149020e 0x9c5b381870646 0xf7c0fa802b0f9e 0x1c49487950472)) (q (w 0x9a015c28f0d1a 0xac47c802f8bc6 0x1c4c351839f000e 0x1d2c3ab8753133e) (w 0x36c0268929152e 0x24cc003886105b6 0x189c603402b800e 0x17b411a868702ce))) (q (q (w 0x267c0e88211049e 0x216a026c6470e96 0x21bc026802f805e 0xe840be83f6809b) (w 0x9c146801300a3 0x84a02cc1f50be2 0xfdc71681b70182 0x4a031c0130a6a)) (q (w 0x17b401380630742 0x1d340268059002e 0x1d1a026c0db0c8e 0xe7c0bf83bd065a) (w 0x117c01380130746 0x9c1cf801280b3 0x13402c802f00c7 0x236c2018246809b))))))) (q (q (q (q (q (q (w 0x16643788630a6a 0x1f72012c28d0049 0x250447f800502de 0x267c012805900a2) (w 0x1d344c887570d1a 0x191c3a5871311ee 0xed410c8322800b 0x33dc5b380eb041a)) (q (w 0x2c40f181a280b3 0xf9c09582d3010e 0x1ef41ab81b70082 0x17dc343862700b2) (w 0x3941de80af004e 0x10ac0bf83a317f6 0xbc4318535071a 0x941ef886f10ae))) (q (q (w 0x1cbc3a68991133e 0x1d2c38988f70eaa 0x9a017c0db0c8e 0x18c01740278026) (w 0xac02680db000a 0x21441cf8050800b 0x940028881111e 0xb9401a4005800e)) (q (w 0xae3a58713041a 0xbe00380050dc1 0x5a402e801f0499 0xf7c07088a9076e) (w 0x6dc05c8168803f 0x9dc0ea80ff006b 0xf7c070880f077a 0x9dc1968760809b)))) (q (q (q (w 0x4a46a140518f82 0x5dc1ed80b9009e 0x1b402881b702d2 0x15405780c50182) (w 0x1cbc1ef80e1009a 0x7c4c880b50eaa 0x1d2c4cf8021073e 0x1d341d085350712)) (q (w 0x264465f80450c8e 0xbc29a86470e9a 0x7e002806101b6 0x5aa010c1090391) (w 0xd43df401f803e 0x15443980c1077a 0xe7c1d0888b0712 0x223c428880d01c2))) (q (q (w 0x7c440877d10ee 0x161ef8007000a 0x7e33482d910bd 0x115a00ac2b10029) (w 0x5e409280a701e2 0x2bc08281cd0256 0x10446d8bfb0806 0x7d421580b301a6)) (q (w 0xd5c11c800710c2 0x543de878702b2 0x940ee801f0a6e 0x1d344c887570d1a) (w 0x218406d886b0c8e 0x1443581bd000e 0xe741af80ba803f 0x34023402f8412))))) (q (q (q (q (w 0x7f433482d90206 0x7a01ac39d001b 0x214200fc005005e 0x16002801f005e) (w 0x1c0b1401f8086 0x14d45eb8686805f 0x17b42018013009b 0x7d40aa81950262)) (q (w 0x13e323874d1322 0xc341a685e50059 0xe346068cd5015e 0x26b44c885350bee) (w 0xb631e86470e9a 0x3a4028c09d0261 0x3ac3ee405583ea 0x106c4a08bd31466))) (q (q (w 0x48427481d50ed2 0x1c4c027802d00aa 0xc401786470e96 0xb631e800703ea) (w 0x3a420185ed0099 0xb4022402f8262 0xb43a780f6805b 0xb600f800505fa)) (q (w 0x18dc04c826703a5 0x33541de83750746 0x7d4499838f113e 0x13c018404d800e) (w 0xff42744059800e 0x7d402a8a33031a 0xe8c00a87dd069a 0x191c3ab868d00b2)))) (q (q (q (w 0x56022863d009a 0x13600385e50061 0x7c0168015101a 0x340224015800a) (w 0x246c2928052801b 0x19a4728800d02a2 0x7d400280150086 0x26440174005800e)) (q (w 0x191c131800d8e9a 0x7d446480e7073e 0x59442a80db0692 0xcb200ac005000e) (w 0x88c52c87490752 0xe1408388930422 0x7e003834906ba 0x494111808115a1))) (q (q (w 0x1c5c391817302e2 0xb60fa8d19028a 0xb4017c3851125 0x96429688b90076) (w 0x50c0b8402d80e6 0x4943c988b90e92 0x236c0578403039a 0x2cc45e802d17f6)) (q (w 0xd2400f87c300e6 0x7f412c8875000e 0x1d344cf87131322 0x215406d90510e96) (w 0x7e012800702ca 0x59400f83ab1169 0x77c408401f800e 0x7e0038165003e)))))) (q (q (q (q (q (w 0x7c016c39d0411 0x140b28855002a 0x343234015800e 0x7d40a682730c7a) (w 0xfea006c0070692 0x7e102820f0446 0x7d40388131000e 0x540028071001a)) (q (w 0x35466082608077 0xd24027800d0c7a 0x3600382ad02aa 0xd24021c0010361) (w 0x140068014809f 0x50403d8098801b 0x14e1208221096a 0xb0402780d50c6e))) (q (q (w 0x1c0fa837f19aa 0xec00280e7002a 0x2bc0d0400d801a 0x23241c7818f1126) (w 0xe6c009403b82aa 0x540fa82ad0076 0x1c0028349001a 0xe5c464403b8c7a)) (q (w 0x34002803b0746 0x223c1cd88748077 0x36002800d0076 0xd241ae86c10e91) (w 0x22d43e1891b000e 0xee0fa8e3f1172 0x12ac18884a119d1 0xdfc6a387c105d6)))) (q (q (q (w 0x26442f1803b0002 0x2a6c3a5874d0e26 0x35fc12c83490c7a 0x1c409884030052) (w 0xee00381f5055a 0xec0a6810d0235 0xee17e80070472 0x1400a800d180a)) (q (w 0x1f040c6879e809f 0x303c0f2405586ca 0x88448d8233007a 0x7d466a821d0942) (w 0x246c119866680b3 0x9040fa82eb0e46 0x15406a805880bb 0x2a6c3a6899106fe))) (q (q (w 0xd240fa804f0002 0x3400a803b04ba 0x21ca01dc007000a 0x21d406a805d06fe) (w 0x1412e803b029a 0xee0068015000e 0x51c10e82ef07f5 0x1d344c884bd0942)) (q (w 0x1c1a485371536 0x13e03881cd0806 0x964027839710e9 0x204400381de809f) (w 0xec12e8397009e 0x160068015000a 0x360028969034e 0x340a783ef0031))))) (q (q (q (q (w 0x5600289690472 0x3746668277043d 0xc4448d80af0eb6 0x33e42f682570806) (w 0x24c40fa81950262 0x140aa820b000e 0x26411881d08033 0x1c0fa83bd0396)) (q (w 0x4409080508077 0x9d2008c1f503aa 0x25a400c8cf90076 0x3dc40028015001a) (w 0x360028015104e 0x18dc00380d500a5 0x34049401583ea 0x19b2006c00512d2))) (q (q (w 0x6600680051d1a 0x62c027c2d90cd1 0xb4002800d0032 0x6600680050366) (w 0x149448d81470eb5 0x7d433386690316 0x1462928150805b 0x14006802d0031)) (q (w 0x46401f8292800b 0x9c1af817f051e 0x3600280250112 0xe0c429810f017d) (w 0x4dc43780010f7a 0x66003834910aa 0x297c5fd84a30215 0xd2406080c90326)))) (q (q (q (w 0x26443ab89cf04c6 0x21406d86470e9a 0x1bc00c814d04e6 0x64249800704ee) (w 0x2fc17c8532804f 0x124c020850f04ee 0x646048019004e 0x942006c005001a)) (q (w 0x4f40b984730506 0x660038169058e 0x6bc28d83d30045 0x5c14981090092) (w 0x1c147826307b2 0x141af80250112 0x21bc1c6815c802f 0x1a41af817e804f))) (q (q (w 0x3400b8027804e 0x9c099401786be 0x215200bc35f002e 0x65c00c40278596) (w 0xb600383be8033 0x3c00380190691 0x302401680250112 0x124c016813b005a)) (q (w 0x140068017005a 0x5e093816c801b 0x202c00385e50259 0x60c2c34019801a) (w 0x6040708796805b 0x5a01fc3d307aa 0xfc01685890a1e 0xf7c003812f06c6)))))))) (q (q (q (q (q (q (w 0x5aa00bc0050306 0x640068017073e 0xab42f28e78802f 0x360068017000e) (w 0x3403f839b10a9 0x234464401790de 0x341d08393070e 0x6341f9400d802e)) (q (w 0x12a00bc3651926 0x1c40988471018e 0x15a00cc02903ea 0x1c40fa82ed0446) (w 0xf4c48d84570052 0x1c4098847104f2 0x94044802903ea 0x1c40988471059a))) (q (q (w 0xb600c802903ea 0x12cc31b82eb0159 0x236c0dc827903ea 0x11c4201802d0a7a) (w 0xa40fa80710262 0x1400680190692 0x1c4098801f000e 0x66006800703ea)) (q (w 0x11c1fd891b0205 0x4240fa81550262 0x5ec09c401f832a 0xbb410084e307a6) (w 0xb60c181f5003e 0x1f0435a802b1fc1 0x21cc40788a1112a 0x1c4c4c8803b11ee)))) (q (q (q (w 0xe343a5874d19aa 0xb40088c170c8e 0x60c00381630856 0xbbc06782608023) (w 0x4600880448057 0x7c00480dd05cd 0x2600883a3000e 0x4446498077002d)) (q (w 0xfca008c36502aa 0x3354186401780ee 0x441c6818d002e 0x3400c800906ca) (w 0x92c0564011800a 0xd9400883a3002f 0x6400680050012 0x6341c68a128013))) (q (q (w 0x3d4061834d1466 0xe0c3a44011838a 0xac13082e719aa 0xe64449401981aa) (w 0x561758014803f 0x4400c838d003d 0x5400680050012 0x3400480110032)) (q (w 0xca41be4015800a 0x2e6c31b80cb07fe 0x7d4056815505d6 0x340048011002a) (w 0x2600a83a3000a 0x3400380130061 0x117c03740098012 0xd7c3648c9c801b))))) (q (q (q (q (w 0x35fc49b401183ba 0x1400880088027 0xe741cb88548023 0x2400882090332) (w 0xe2c6a14011800a 0x664364801306be 0x150401b40138412 0x45a00ac2eb0cd2)) (q (w 0x6603881f505da 0x641fd891b0465 0x734012801504da 0x7d412c80710052) (w 0x4600280090022 0x15042c381c30749 0x8241cb8198802b 0xb8400980111856))) (q (q (w 0x247a004c0050012 0x126448f401187aa 0x1400481610526 0x240d340138b12) (w 0x4e00280128033 0x66004801912d1 0x5dc14c830509c5 0xa4c041808f02e6)) (q (w 0x60c1e981610b12 0x7c0c18012803f 0x7c00881f5000a 0x24002801903ea) (w 0x2406f89688023 0x6d44b440118022 0x3b4c0048011118e 0x784002c0050012)))) (q (q (q (w 0x7d4146822e8013 0x26440e883708023 0x39c3e1874d0452 0x9cc00281650c8e) (w 0x1c1a480270036 0xf241b940138012 0x38c13189b5066a 0x1d2c3898bd3073e)) (q (w 0x3420d81b9152e 0x6c1a4822903ee 0x1ee2006c0070022 0x204011401983ae) (w 0x440cb816905ae 0xd240138273073e 0x224006800f000e 0x9cc00280110026))) (q (q (w 0x1c0048349004e 0x3e1d581be801b 0xe840038009001a 0x241a48273004e) (w 0x104103400d800e 0x594073401180f2 0x4e00880070012 0x3192006c005001a)) (q (w 0x8f4791833903a2 0x39a00dc2e90452 0x67400383490086 0x7e002800d0036) (w 0x7a011c5e50031 0x96002800d00fa 0x7cc713822d04f5 0x28d2013c2e90786)))))) (q (q (q (q (q (w 0xcec00b40298676 0x1da200bc0270746 0x5c19d8029031a 0x140068025003e) (w 0xdd405e81d0801b 0x7d4178833d0132 0x14104802f000e 0x2154003800f001a)) (q (w 0x4c00380d70012 0x4400d400f800a 0x25415984868023 0x14006800f0142) (w 0x14007807d000e 0x28402680188027 0x115a00bc011000e 0xcec01e818d146a))) (q (q (w 0xba40038051002e 0x340fe80050006 0x8a009c013001e 0x3cc0c24017800e) (w 0x12e200cce6101fa 0x159c00c80cb002a 0x4c17080170a1e 0x3400180a1000e)) (q (w 0x66c002800f0022 0x6ca001c005001e 0x36002800302ea 0x7a420189c50601) (w 0x3e0fa81cf020a 0x43ed833b04e1 0xc4988009118e 0x1400682e9000e)))) (q (q (q (w 0xe13b87228003 0x2a002c2690b79 0xe0fa80031a32 0xbdc1fd83fd0009) (w 0xe0fa800305f2 0xc003873f064d 0x732002c0010042 0x28f4180840303d2)) (q (w 0x2504060805b18a6 0xe243d7888f0fba 0xc18d8ca7000a 0x462183270042) (w 0x1c0ad83268007 0xe7c19340058002 0x7bc34c40098002 0x1f7441489410182))) (q (q (w 0xc0028009111e 0x28c6ae83271886 0xd7c07740038002 0x179c02f40058002) (w 0xc9c0028965120a 0x405180031aba 0x2611d80008007 0x240018d5d0229)) (q (w 0xe00080070146 0xca005cb4f0001 0xc00e800b0246 0x411d8001000e) (w 0x461e80a28007 0x400189a50006 0x1c1d089328007 0x12cc1c8400b8006))))) (q (q (q (w 0x7b40078941014a 0x1ebc44787dd05b6 0x358400585370742 0x23ec00180070012) (w 0xc9c001839d0002 0x1419340098002 0x1c12f8c3f0002 0xe7400140058012)) (q (w 0x30f40008327000a 0x160008b4f0002 0x1401983970071 0xd2001c0010006) (w 0xc9c1048d5d0686 0x4001864b069e 0x7ec0278102800b 0x1432583431aba))) (q (q (w 0xc00081dd000e 0xd3c1048327073a 0x1600080030c96 0x2dc0a385250cd1) (w 0x1c0ff80330146 0xc000800503ba 0x77405b891b0486 0x7fc00280330146)) (w 0x7d400380010006 0x7c2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h63 h64 h66 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3976 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,Z897,(R u101 (R u65 Z1704 65) 101),Z2799⟩,⟨⟨(R u71 Z363 71),Z4041,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1115,(R u37 (R u7 Z1974 7) 37),Z3322⟩,⟨⟨Z538,(R Z4110 u120 120),Z538,Z538⟩,(R (R Z1312 u28 28) u58 58),Z2260,Z3665⟩,⟨(R u7 Z723 7),(R u30 Z1503 30),(R (R Z2461 u44 44) u64 64),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3993,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z945,Z1791,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z422 65),Z4057,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1165 71),Z2064,Z3390⟩,⟨⟨Z582,Z4128,Z582,Z582⟩,(R Z1364 u28 28),(R u37 Z2278 37),Z3753⟩,⟨Z777,(R u30 Z1519 30),Z2577,Z3927⟩⟩,⟨⟨⟨Z187,Z4009,Z187,Z187⟩,(R u52 Z977 52),(R Z1868 u116 116),(R u57 Z3014 57)⟩,⟨⟨Z456,Z4073,Z456,Z456⟩,Z1202,(R (R Z2141 u44 44) u58 58),Z3546⟩,⟨⟨Z631,Z4145,Z631,Z631⟩,Z1426,Z2358,Z3833⟩,⟨Z801,Z1585,(R Z2646 u123 123),Z3944⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4025,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1044 u5 5),(R u37 Z1908 37),(R u30 Z3178 30)⟩,⟨⟨(R Z491 u66 66),Z4092,(R Z491 u66 66),(R Z491 u66 66)⟩,(R u57 Z1245 57),Z2211,Z3614⟩,⟨⟨Z683,(R Z4161 u63 63),Z683,Z683⟩,Z1443,Z2377,Z3875⟩,⟨(R u65 Z853 65),(R (R Z1631 u28 28) u64 64),(R u52 Z2663 52),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,Z905,Z1732,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u71 Z367 71),Z4045,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1124 u94 94),Z2011,Z3333⟩,⟨⟨Z544,Z4114,Z544,Z544⟩,Z1328,Z2264,Z3707⟩,⟨(R u71 Z739 71),(R u30 Z1507 30),(R (R Z2485 u111 111) u128 128),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3997,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,Z1817,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z430 65),(R Z4061 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1172 71),(R u57 Z2076 57),Z3433⟩,⟨⟨Z591,Z4132,Z591,Z591⟩,Z1373,(R u101 Z2320 101),Z3758⟩,⟨Z785,Z1553,(R (R Z2591 u116 116) u122 122),(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z287,(R Z4013 u120 120),Z287,Z287⟩,Z998,(R u37 Z1879 37),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z467,Z4077,Z467,Z467⟩,Z1210,Z2154,Z3570⟩,⟨⟨Z644,(R Z4149 u120 120),Z644,Z644⟩,Z1430,Z2365,Z3854⟩,⟨Z807,Z1590,(R u52 Z2651 52),Z3948⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4029,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1060,(R u101 Z1933 101),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z500,Z4097,Z500,Z500⟩,(R u121 Z1265 121),(R (R Z2221 u111 111) u123 123),Z3618⟩,⟨⟨Z691,Z4165,Z691,Z691⟩,Z1447,Z2381,Z3881⟩,⟨Z864,(R (R Z1654 u94 94) u128 128),(R u52 Z2667 52),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3984,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,Z1752,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z386,(R Z4049 u63 63),Z386,Z386⟩,(R u7 Z1135 7),Z2031,Z3352⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4118,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1339 u94 94) u122 122),Z2268,Z3715⟩,⟨(R Z754 u111 111),(R u30 Z1511 30),(R u57 Z2490 57),Z3919⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,Z964,(R u52 Z1834 52),(R u121 Z2942 121)⟩,⟨⟨Z441,Z4065,Z441,Z441⟩,Z1182,(R u121 Z2100 121),Z3443⟩,⟨⟨Z596,Z4137,Z596,Z596⟩,(R Z1391 u123 123),Z2335,Z3763⟩,⟨Z791,Z1564,(R u52 Z2604 52),Z3936⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4017,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1017,(R u101 Z1890 101),(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨Z473,Z4083,Z473,Z473⟩,Z1222,(R Z2167 u122 122),Z3577⟩,⟨⟨Z652,Z4153,Z652,Z652⟩,Z1434,Z2369,Z3861⟩,⟨(R u1 Z814 1),Z1595,(R u52 Z2655 52),Z3952⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4033 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1076,(R u101 Z1937 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z520,(R Z4101 u63 63),Z520,Z520⟩,(R u121 Z1274 121),Z2252,Z3633⟩,⟨(R Z701 u94 94),Z1487,(R Z2408 u63 63),Z3899⟩,⟨Z878,(R (R Z1658 u94 94) u128 128),Z2758,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3989,(R u1 Z44 1),(R u1 Z44 1)⟩,Z928,(R Z1763 u66 66),(R u52 Z2871 52)⟩,⟨⟨(R u1 Z396 1),Z4053,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1149 7),Z2052,Z3384⟩,⟨⟨Z574,(R Z4124 u120 120),Z574,Z574⟩,Z1358,Z2273,Z3722⟩,⟨Z770,(R u30 Z1515 30),(R Z2537 u117 117),Z3923⟩⟩,⟨⟨⟨Z164,Z4005,Z164,Z164⟩,Z970,Z1848,(R u57 Z3001 57)⟩,⟨⟨Z452,Z4069,Z452,Z452⟩,Z1193,Z2112,Z3501⟩,⟨⟨(R Z621 u5 5),Z4141,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1422,Z2345,Z3826⟩,⟨Z797,Z1581,Z2639,Z3940⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4021,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1021 u116 116),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z3112 57)⟩,⟨⟨Z482,Z4087,Z482,Z482⟩,Z1235,(R Z2191 u44 44),Z3601⟩,⟨⟨Z674,(R Z4157 u63 63),Z674,Z674⟩,Z1438,Z2373,Z3866⟩,⟨(R u65 Z845 65),Z1603,(R u52 Z2659 52),(R Z3956 u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4037,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1108,(R u101 Z1941 101),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z526,Z4105,Z526,Z526⟩,(R u121 Z1280 121),Z2256,Z3651⟩,⟨(R u7 Z710 7),(R (R Z1497 u94 94) u125 125),Z2450,Z3903⟩,⟨Z891,(R u37 (R u1 Z1677 1) 37),Z2770,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3977,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,Z1712,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u71 Z364 71),Z4042,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1118,(R u101 (R u71 Z1988 71) 101),Z3327⟩,⟨⟨Z540,Z4111,Z540,Z540⟩,Z1316,Z2261,Z3670⟩,⟨(R u7 Z725 7),(R u30 Z1504 30),Z2474,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z947,Z1799,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z424 65),Z4058,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),(R u57 Z2067 57),Z3399⟩,⟨⟨Z583,Z4129,Z583,Z583⟩,(R Z1365 u28 28),(R u37 Z2287 37),Z3754⟩,⟨Z778,(R u30 Z1520 30),(R (R Z2588 u116 116) u122 122),Z3928⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4010,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u52 Z980 52),(R Z1869 u116 116),(R u57 Z3015 57)⟩,⟨⟨Z459,Z4074,Z459,Z459⟩,Z1203,(R (R Z2143 u44 44) u58 58),Z3563⟩,⟨⟨Z632,(R Z4146 u63 63),Z632,Z632⟩,Z1427,Z2359,Z3835⟩,⟨Z802,Z1586,(R u52 Z2648 52),Z3945⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1050,(R u37 Z1910 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z493,Z4094,Z493,Z493⟩,(R u57 Z1248 57),(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨⟨Z685,(R Z4162 u120 120),Z685,Z685⟩,Z1444,Z2378,Z3876⟩,⟨(R u65 Z854 65),Z1637,(R u52 Z2664 52),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3981,(R u65 Z32 65),(R u65 Z32 65)⟩,Z908,Z1735,Z2806⟩,⟨⟨(R u71 Z368 71),(R Z4046 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),Z2025,Z3337⟩,⟨⟨Z545,Z4115,Z545,Z545⟩,(R (R Z1336 u94 94) u122 122),Z2265,Z3708⟩,⟨(R u71 Z742 71),(R u30 Z1508 30),(R (R Z2486 u111 111) u128 128),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3998 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z956,Z1818,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z431 65),Z4062,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1174 71),(R u57 Z2080 57),Z3434⟩,⟨⟨Z593,Z4133,Z593,Z593⟩,Z1388,(R (R Z2325 u111 111) u125 125),Z3759⟩,⟨Z787,Z1554,(R Z2592 u122 122),Z3933⟩⟩,⟨⟨⟨Z288,Z4014,Z288,Z288⟩,Z999,(R u37 Z1880 37),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z469,(R Z4078 u63 63),Z469,Z469⟩,Z1213,Z2156,Z3572⟩,⟨⟨(R Z646 u69 69),Z4150,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1431,Z2366,Z3858⟩,⟨Z809,Z1591,(R u52 Z2652 52),Z3949⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4030 u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1934 101),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z503,Z4098,Z503,Z503⟩,(R u121 Z1268 121),(R (R Z2222 u111 111) u123 123),Z3619⟩,⟨⟨Z696,(R Z4166 u63 63),Z696,Z696⟩,Z1473,Z2383,Z3896⟩,⟨Z866,(R (R Z1655 u94 94) u128 128),Z2722,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,Z1755,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z387,Z4050,Z387,Z387⟩,(R u7 Z1137 7),Z2034,Z3353⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4119,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1340 u94 94) u122 122),Z2269,Z3716⟩,⟨Z758,(R u30 Z1512 30),(R u121 Z2516 121),Z3920⟩⟩,⟨⟨⟨Z156,Z4002,Z156,Z156⟩,Z966,(R u52 Z1837 52),(R u121 Z2943 121)⟩,⟨⟨Z444,Z4066,Z444,Z444⟩,Z1184,(R u121 Z2102 121),Z3458⟩,⟨⟨Z597,Z4138,Z597,Z597⟩,(R Z1392 u123 123),Z2340,Z3764⟩,⟨Z794,Z1565,Z2610,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4018,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1018 u116 116),(R u101 Z1891 101),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z476,Z4084,Z476,Z476⟩,Z1225,(R Z2168 u122 122),Z3578⟩,⟨⟨(R u30 Z664 30),(R Z4154 u120 120),(R u30 Z664 30),(R u30 Z664 30)⟩,Z1435,Z2370,Z3862⟩,⟨(R u1 Z823 1),Z1597,(R u52 Z2656 52),Z3953⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4034,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,(R u101 Z1938 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z522,(R Z4102 u63 63),Z522,Z522⟩,(R u121 Z1276 121),Z2253,Z3641⟩,⟨(R Z702 u94 94),(R Z1494 u94 94),Z2435,Z3900⟩,⟨Z879,Z1659,Z2764,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,Z1765,Z2875⟩,⟨⟨(R u65 Z415 65),Z4054,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1158 71),Z2055,Z3385⟩,⟨⟨Z576,(R Z4125 u120 120),Z576,Z576⟩,Z1360,Z2274,Z3724⟩,⟨Z771,(R u30 Z1516 30),Z2541,Z3924⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,Z973,(R Z1865 u116 116),(R u57 Z3002 57)⟩,⟨⟨Z453,Z4070,Z453,Z453⟩,Z1197,Z2117,Z3505⟩,⟨⟨Z626,Z4142,Z626,Z626⟩,Z1423,Z2346,Z3827⟩,⟨Z798,Z1582,(R (R Z2641 u116 116) u123 123),Z3941⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4022,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1022 u116 116),Z1905,(R u57 Z3123 57)⟩,⟨⟨Z485,Z4088,Z485,Z485⟩,(R u57 Z1239 57),(R Z2193 u44 44),Z3602⟩,⟨⟨Z679,(R Z4158 u120 120),Z679,Z679⟩,Z1439,Z2374,Z3868⟩,⟨(R u65 Z847 65),Z1604,(R u52 Z2660 52),Z3957⟩⟩,⟨⟨⟨Z360,Z4038,Z360,Z360⟩,Z1109,(R u37 (R u7 Z1962 7) 37),Z3317⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,Z1282,Z2257,Z3658⟩,⟨(R u7 Z713 7),(R (R Z1498 u94 94) u125 125),(R (R Z2456 u44 44) u64 64),Z3904⟩,⟨Z892,(R u101 (R u65 Z1692 65) 101),Z2796,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,Z1726,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u71 Z365 71),Z4043,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,(R u101 (R u71 Z1997 71) 101),Z3328⟩,⟨⟨Z541,Z4112,Z541,Z541⟩,Z1317,Z2262,Z3689⟩,⟨(R u71 Z733 71),(R u30 Z1505 30),(R Z2483 u111 111),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3995 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z948,Z1813,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z427 65),Z4059,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1169 71),(R u57 Z2070 57),Z3417⟩,⟨⟨Z586,(R Z4130 u63 63),Z586,Z586⟩,(R Z1366 u28 28),(R u101 Z2307 101),Z3756⟩,⟨Z779,(R u30 Z1524 30),(R (R Z2589 u116 116) u122 122),Z3930⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4011,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u52 Z986 52),(R Z1870 u116 116),Z3052⟩,⟨⟨Z460,(R Z4075 u120 120),Z460,Z460⟩,Z1205,Z2145,Z3564⟩,⟨⟨Z635,Z4147,Z635,Z635⟩,Z1428,Z2361,Z3840⟩,⟨Z803,Z1588,(R u52 Z2649 52),Z3946⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4027,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1051,(R u37 Z1912 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z496,(R Z4095 u120 120),Z496,Z496⟩,(R u57 Z1250 57),(R (R Z2219 u111 111) u123 123),Z3616⟩,⟨⟨Z687,(R Z4163 u120 120),Z687,Z687⟩,Z1445,Z2379,Z3878⟩,⟨(R u65 Z856 65),Z1638,(R u52 Z2665 52),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3982,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z911 u66 66),Z1749,Z2810⟩,⟨⟨(R u71 Z369 71),Z4047,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1127 u94 94),Z2026,Z3339⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,(R (R Z1337 u94 94) u122 122),Z2266,Z3710⟩,⟨(R u71 Z745 71),(R u30 Z1509 30),(R Z2487 u128 128),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3999,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,Z1822,(R u57 Z2928 57)⟩,⟨⟨Z436,Z4063,Z436,Z436⟩,(R u71 Z1175 71),(R u121 Z2093 121),Z3437⟩,⟨⟨Z594,Z4134,Z594,Z594⟩,(R Z1389 u123 123),Z2329,Z3760⟩,⟨Z788,Z1558,(R (R Z2593 u116 116) u122 122),Z3934⟩⟩,⟨⟨⟨Z289,Z4015,Z289,Z289⟩,Z1004,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z470,Z4079,Z470,Z470⟩,Z1219,(R Z2164 u122 122),Z3574⟩,⟨⟨(R Z647 u69 69),Z4151,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1432,Z2367,Z3859⟩,⟨Z810,Z1592,(R u52 Z2653 52),Z3950⟩⟩,⟨⟨⟨Z334,Z4031,Z334,Z334⟩,(R (R Z1073 u69 69) u117 117),(R u101 Z1935 101),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z509,Z4099,Z509,Z509⟩,(R u121 Z1270 121),Z2250,Z3620⟩,⟨⟨(R Z699 u94 94),(R Z4167 u63 63),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1484,Z2389,Z3897⟩,⟨Z873,(R (R Z1656 u94 94) u128 128),Z2753,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3987,(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R Z1760 u66 66),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u1 Z389 1),Z4051,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1141 7),Z2048,Z3359⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4120,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1341,Z2270,Z3718⟩,⟨Z764,(R u30 Z1513 30),(R u121 Z2523 121),Z3921⟩⟩,⟨⟨⟨Z158,Z4003,Z158,Z158⟩,Z968,(R Z1840 u44 44),(R u121 Z2944 121)⟩,⟨⟨Z450,Z4067,Z450,Z450⟩,Z1187,(R u121 Z2106 121),Z3469⟩,⟨⟨Z598,(R Z4139 u63 63),Z598,Z598⟩,(R Z1393 u123 123),Z2341,Z3801⟩,⟨Z795,(R Z1577 u63 63),Z2632,(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4019,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1019 u116 116),(R u101 Z1895 101),(R u57 Z3110 57)⟩,⟨⟨Z478,Z4085,Z478,Z478⟩,(R Z1231 u120 120),(R Z2169 u122 122),Z3579⟩,⟨⟨(R u30 Z668 30),Z4155,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1436,Z2371,Z3863⟩,⟨(R u65 Z840 65),Z1598,(R u52 Z2657 52),Z3954⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4035,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,(R u101 Z1939 101),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z523,Z4103,Z523,Z523⟩,(R u121 Z1277 121),Z2254,Z3644⟩,⟨(R Z703 u94 94),(R (R Z1495 u94 94) u125 125),Z2439,Z3901⟩,⟨Z882,(R u37 (R u1 Z1666 1) 37),Z2767,Z3970⟩⟩⟩,⟨⟨⟨⟨Z88,Z3991,Z88,Z88⟩,Z935,Z1773,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z418 65),Z4055,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1161 71),(R Z2058 u120 120),Z3386⟩,⟨⟨Z577,Z4126,Z577,Z577⟩,(R Z1362 u28 28),Z2275,Z3750⟩,⟨Z775,(R u30 Z1517 30),(R u52 Z2557 52),Z3925⟩⟩,⟨⟨⟨Z185,Z4007,Z185,Z185⟩,(R u52 Z974 52),Z1866,(R u57 Z3003 57)⟩,⟨⟨Z454,Z4071,Z454,Z454⟩,Z1199,(R (R Z2138 u44 44) u58 58),Z3524⟩,⟨⟨Z628,(R Z4143 u120 120),Z628,Z628⟩,Z1424,Z2348,Z3829⟩,⟨Z799,Z1583,(R (R Z2642 u116 116) u123 123),Z3942⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4023,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,(R u37 Z1906 37),Z3158⟩,⟨⟨(R Z488 u66 66),Z4090,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u57 Z1242 57),(R Z2194 u44 44),Z3610⟩,⟨⟨Z680,Z4159,Z680,Z680⟩,Z1440,Z2375,Z3873⟩,⟨(R u65 Z849 65),Z1605,(R u52 Z2661 52),Z3958⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4039,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1112,(R u37 (R u7 Z1971 7) 37),Z3319⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,Z1288,Z2258,Z3661⟩,⟨(R u7 Z714 7),(R u30 Z1501 30),(R (R Z2458 u44 44) u64 64),Z3905⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),Z2797,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3979 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,Z1727,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u71 Z366 71),Z4044,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1123 u94 94),(R u101 (R u71 Z2000 71) 101),Z3331⟩,⟨⟨Z543,(R Z4113 u63 63),Z543,Z543⟩,Z1322,Z2263,Z3696⟩,⟨(R u71 Z736 71),(R u30 Z1506 30),(R (R Z2484 u111 111) u128 128),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3996,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z950,Z1814,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z428 65),Z4060,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1171 71),(R u57 Z2074 57),Z3432⟩,⟨⟨Z588,(R Z4131 u63 63),Z588,Z588⟩,Z1372,(R u101 Z2311 101),Z3757⟩,⟨Z782,(R u30 Z1525 30),(R Z2590 u116 116),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4012,(R Z191 u66 66),(R Z191 u66 66)⟩,Z997,(R u37 Z1873 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z465,Z4076,Z465,Z465⟩,Z1209,Z2152,Z3569⟩,⟨⟨Z637,Z4148,Z637,Z637⟩,Z1429,Z2362,Z3841⟩,⟨Z804,Z1589,(R u52 Z2650 52),Z3947⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4028,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,(R u101 Z1932 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z499,(R Z4096 u120 120),Z499,Z499⟩,(R u57 Z1251 57),(R Z2220 u123 123),Z3617⟩,⟨⟨Z689,(R (R Z4164 u63 63) u120 120),Z689,Z689⟩,Z1446,Z2380,Z3879⟩,⟨Z859,(R Z1653 u94 94),(R u52 Z2666 52),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3983,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R Z913 u66 66),Z1750,Z2850⟩,⟨⟨(R u71 Z370 71),Z4048,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1128 u94 94),Z2028,Z3351⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4117,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1338 u122 122),Z2267,Z3713⟩,⟨(R u71 Z748 71),(R u30 Z1510 30),Z2488,Z3916⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,Z961,Z1831,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z440,(R Z4064 u63 63),Z440,Z440⟩,Z1177,(R u121 Z2096 121),Z3439⟩,⟨⟨Z595,(R Z4136 u120 120),Z595,Z595⟩,(R Z1390 u123 123),Z2330,Z3762⟩,⟨Z790,Z1559,Z2594,Z3935⟩⟩,⟨⟨⟨Z293,(R Z4016 u63 63),Z293,Z293⟩,Z1008,(R u101 Z1889 101),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,Z1220,(R Z2166 u122 122),Z3575⟩,⟨⟨(R Z651 u69 69),(R Z4152 u63 63),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1433,Z2368,Z3860⟩,⟨Z811,Z1594,(R u52 Z2654 52),Z3951⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4032,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1075 u69 69) u117 117),(R u101 Z1936 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,(R u121 Z1271 121),Z2251,Z3632⟩,⟨Z700,Z1485,(R Z2406 u63 63),Z3898⟩,⟨Z875,(R Z1657 u128 128),Z2755,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3988,(R u1 Z42 1),(R u1 Z42 1)⟩,Z926,(R Z1761 u66 66),Z2869⟩,⟨⟨(R u1 Z395 1),Z4052,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1146 7),Z2050,Z3382⟩,⟨⟨Z573,Z4121,Z573,Z573⟩,Z1352,Z2271,Z3719⟩,⟨Z765,(R u30 Z1514 30),(R u121 Z2529 121),Z3922⟩⟩,⟨⟨⟨Z161,Z4004,Z161,Z161⟩,Z969,Z1846,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z451,Z4068,Z451,Z451⟩,Z1191,(R u121 Z2109 121),Z3498⟩,⟨⟨Z599,Z4140,Z599,Z599⟩,Z1421,Z2342,Z3823⟩,⟨Z796,Z1580,Z2633,Z3939⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4020,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1020 u116 116),(R u101 Z1898 101),(R u57 Z3111 57)⟩,⟨⟨Z479,Z4086,Z479,Z479⟩,(R Z1233 u120 120),Z2170,Z3589⟩,⟨⟨(R u30 Z671 30),Z4156,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1437,Z2372,Z3864⟩,⟨(R u65 Z843 65),Z1600,(R u52 Z2658 52),Z3955⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4036,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1106,(R u101 Z1940 101),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z525,Z4104,Z525,Z525⟩,(R u121 Z1279 121),Z2255,Z3645⟩,⟨(R Z704 u94 94),(R (R Z1496 u94 94) u125 125),Z2444,Z3902⟩,⟨Z884,(R u37 (R u1 Z1672 1) 37),Z2768,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z940,Z1788,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z421 65),Z4056,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1163 71),(R Z2060 u120 120),Z3388⟩,⟨⟨Z579,Z4127,Z579,Z579⟩,(R Z1363 u28 28),Z2276,Z3752⟩,⟨Z776,(R u30 Z1518 30),Z2560,Z3926⟩⟩,⟨⟨⟨Z186,Z4008,Z186,Z186⟩,Z976,(R Z1867 u116 116),(R u57 Z3013 57)⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,Z1200,(R (R Z2140 u44 44) u58 58),Z3545⟩,⟨⟨Z629,Z4144,Z629,Z629⟩,Z1425,Z2356,Z3830⟩,⟨Z800,Z1584,(R (R Z2644 u116 116) u123 123),Z3943⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4024,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1041,(R u37 Z1907 37),(R u30 Z3168 30)⟩,⟨⟨(R Z490 u66 66),Z4091,(R Z490 u66 66),(R Z490 u66 66)⟩,(R u57 Z1244 57),(R Z2195 u44 44),Z3613⟩,⟨⟨Z682,Z4160,Z682,Z682⟩,Z1441,Z2376,Z3874⟩,⟨(R u65 Z851 65),Z1606,(R u52 Z2662 52),(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4040,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1114,(R u37 (R u7 Z1973 7) 37),Z3321⟩,⟨⟨Z535,Z4108,Z535,Z535⟩,(R u30 Z1293 30),Z2259,Z3663⟩,⟨(R u7 Z722 7),(R u30 Z1502 30),(R (R Z2460 u44 44) u64 64),Z3906⟩,⟨Z895,(R u101 (R u65 Z1703 65) 101),Z2798,Z3975⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
