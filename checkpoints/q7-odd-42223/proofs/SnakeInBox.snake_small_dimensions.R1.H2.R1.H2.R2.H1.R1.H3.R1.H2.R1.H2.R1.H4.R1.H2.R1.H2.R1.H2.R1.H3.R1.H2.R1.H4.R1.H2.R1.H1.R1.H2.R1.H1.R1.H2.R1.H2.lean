import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2395781 : Store4 := (node (node (node (node (node (lf 286727) (lf 3959840803) (lf 1108016365720617126) (lf 3244383)) (node (lf 3288473609) (lf 46734412128261) (lf 62129856716849) (lf 15033171975)) (node (lf 6375612447) (lf 16174948557) (lf 17114783975) (lf 704579)) (node (lf 127005338427555) (lf 123160135155916) (lf 3227913) (lf 127005338427555))) (node (node (lf 78582687194285503361908741) (lf 105015642742935) (lf 109412288176133265261609002) (lf 3211631)) (node (lf 7748434236364146507923) (lf 13960265924) (lf 9445818464107209818288) (lf 116558433779736)) (node (lf 10805829785) (lf 981901281160872082) (lf 1007675) (lf 15033172047)) (node (lf 89464347826477860678565896) (lf 1144036915530023070) (lf 3359011) (lf 89464347826477860678565896))) (node (node (lf 13745036271621) (lf 34638576148511) (lf 893029) (lf 3424633)) (node (lf 30238247673875) (lf 1925327) (lf 2007219) (lf 123156577386536)) (node (lf 1351717) (lf 6510272597) (lf 14093884496544902398014) (lf 136353669906516)) (node (lf 1351139265060569100) (lf 7181492323) (lf 3408183) (lf 1351139265060569100))) (node (node (lf 630797) (lf 1564833) (lf 110620845065368920025317422) (lf 3441023)) (node (lf 84122707067016) (lf 14832738445) (lf 2007269) (lf 136351656640566)) (node (lf 30239321546787) (lf 14832853203) (lf 1157564758855909600) (lf 139653278580836)) (node (lf 3288719401) (lf 1062975421309026468) (lf 3162443) (lf 3288719401)))) (node (node (node (lf 1335429) (lf 12282388643) (lf 57731273498665) (lf 3342691)) (node (lf 11879456905) (lf 14295867589) (lf 111225344864161882050265136) (lf 15436144742)) (node (lf 10805829783) (lf 16174948497) (lf 2039929) (lf 15301640259)) (node (lf 8486285992611741450374) (lf 69825498701915) (lf 3244303) (lf 8486285992611741450374))) (node (node (lf 10000375941) (lf 1107989974220161174) (lf 15906726059) (lf 3342703)) (node (lf 5704425491) (lf 13960265864) (lf 974947) (lf 126454038577176)) (node (lf 123705863905425) (lf 121510330785989) (lf 17114816747) (lf 15436734566)) (node (lf 792726454291169416) (lf 123710025212065) (lf 3326247) (lf 792726454291169416))) (node (node (lf 92918464454789) (lf 69823216672815) (lf 132507057823949) (lf 3187075)) (node (lf 100615582834835) (lf 1053962173398220994) (lf 2023603) (lf 136350717116456)) (node (lf 6778331173) (lf 6510272537) (lf 9445881521099734106302) (lf 15435874390)) (node (lf 4228243495) (lf 15772459235) (lf 3440955) (lf 4228243495))) (node (node (lf 647199) (lf 2105505) (lf 140203907735787) (lf 11275395112)) (node (lf 3959676955) (lf 778319) (lf 8121147495) (lf 14227767354)) (node (lf 56628540137507) (lf 16846151899) (lf 3227907) (lf 136355548954736)) (node (lf 7583703057) (lf 1892455) (lf 3342667) (lf 7583703057)))) (node (node (node (lf 1335443) (lf 1499191) (lf 66528037642341) (lf 3457381)) (node (lf 14027202705) (lf 15369543813) (lf 141303419363565) (lf 16644104312)) (node (lf 14966579351) (lf 5839167571) (lf 140754200477940) (lf 16107724912)) (node (lf 57727649128487) (lf 69825364451415) (lf 3358995) (lf 57727649128487))) (node (node (lf 188423) (lf 31339772715033) (lf 7584194667) (lf 3457393)) (node (lf 10268876947) (lf 745551) (lf 1007667) (lf 100066832859176)) (node (lf 1335331) (lf 1098999269653364884) (lf 25502367852) (lf 16644694136)) (node (lf 96768365985928) (lf 1153045214564941984) (lf 3195179) (lf 96768365985928))) (node (node (lf 92919001391241) (lf 12819292319) (lf 131957302001868) (lf 3416479)) (node (lf 819742003801809030) (lf 5167947789) (lf 1859795) (lf 13087719478)) (node (lf 125905424130211) (lf 8120868889) (lf 141304358969569) (lf 125359358771296)) (node (lf 11879702695) (lf 1876069) (lf 3178821) (lf 11879702695))) (node (node (lf 1302673) (lf 680003) (lf 140203773485287) (lf 1105978)) (node (lf 10604470418) (lf 1827023) (lf 8523800663) (lf 15435874362)) (node (lf 88859811120685952352403462) (lf 761947) (lf 3350935) (lf 88859811120685952352403462)) (node (lf 16174686383) (lf 108203214755541699262988326) (lf 3293521) (lf 16174686383)))) (node (node (node (lf 2483101701) (lf 93696104730989123407855638) (lf 13282196226605860044900) (lf 3424615)) (node (lf 1812127763) (lf 12027664488512300269574) (lf 132507057660081) (lf 10201022488)) (node (lf 2214846489) (lf 102157552558725185994768402) (lf 2056315) (lf 14227767375)) (node (lf 89464347826477860678582308) (lf 123710025195679) (lf 3326231) (lf 89464347826477860678582308))) (node (node (lf 1237127) (lf 11585104751532957909034) (lf 7584194661) (lf 3424627)) (node (lf 117108257235077) (lf 1679555) (lf 2023669) (lf 11274936360)) (node (lf 12013838499) (lf 6376054855) (lf 2089087) (lf 123159530176596)) (node (lf 10994736881380318601250) (lf 1859683) (lf 3375405) (lf 10994736881380318601250))) (node (node (lf 6198790635083801870468) (lf 140200551833775) (lf 69826572574823) (lf 3539325)) (node (lf 2214797321) (lf 15906513101) (lf 16712114405) (lf 123157516910646)) (node (lf 125905424130181) (lf 6241869907) (lf 17249067233) (lf 139653010145376)) (node (lf 16040452263) (lf 13134568224772871192612) (lf 3342661) (lf 16040452263))) (node (node (lf 1695919) (lf 1728707) (lf 8855513644349823500462) (lf 14227767303)) (node (lf 1279072873855795220) (lf 62127843418129) (lf 7986667575) (lf 1597519)) (node (lf 100617059377319) (lf 761933) (lf 3522821) (lf 100617059377319)) (node (lf 16174686353) (lf 1108016365720846534) (lf 3424597) (lf 16174686353))))) (node (node (node (node (lf 9518817198302440767492) (lf 1499315) (lf 9076870067985174806694) (lf 3277151)) (node (lf 5435957257) (lf 55530505150469) (lf 62129722499121) (lf 15033491552)) (node (lf 6375596059) (lf 132506252353741) (lf 17114783927) (lf 1597526)) (node (lf 127005875298467) (lf 121510666338508) (lf 3326217) (lf 127005875298467))) (node (node (lf 10000343173) (lf 135801968320663) (lf 16040960235) (lf 3244399)) (node (lf 1220629) (lf 114362498449544) (lf 1153054011731607728) (lf 10201251864)) (node (lf 123705863954585) (lf 1744981) (lf 8523833451) (lf 15034081376)) (node (lf 97318121824421) (lf 1843297) (lf 3211559) (lf 97318121824421))) (node (node (lf 22541666164741) (lf 69823216705591) (lf 7315693645) (lf 3449251)) (node (lf 30238650343447) (lf 1794243) (lf 2056439) (lf 125355600674856)) (node (lf 55528088969251) (lf 8120885333) (lf 140204310257855) (lf 139652204838996)) (node (lf 7449485359) (lf 6913024035) (lf 3424567) (lf 7449485359))) (node (node (lf 13691363460) (lf 2105535) (lf 110621361578709332567638062) (lf 10200743943)) (node (lf 87971199107208) (lf 15906480269) (lf 2007253) (lf 139650191573046)) (node (lf 30239724216359) (lf 16846135515) (lf 3162371) (lf 131956831289446)) (node (lf 7583703087) (lf 1099004218327990436) (lf 3195211) (lf 7583703087)))) (node (node (node (lf 1597573) (lf 12282388627) (lf 66528037642343) (lf 3375461)) (node (lf 14026940553) (lf 15369609413) (lf 13577312605488510795824) (lf 16107044871)) (node (lf 12819112095) (lf 132506252353681) (lf 1693419988264484920) (lf 15302418532)) (node (lf 8486322024707295297670) (lf 53332690034719) (lf 3260687) (lf 8486322024707295297670))) (node (node (lf 13221666949) (lf 1107986125593821334) (lf 16846282987) (lf 3375473)) (node (lf 1677893637) (lf 13960249480) (lf 974931) (lf 131951596797976)) (node (lf 15100813465) (lf 121510330785941) (lf 17114816731) (lf 16107044943)) (node (lf 96768366002340) (lf 123710025113761) (lf 3408169) (lf 96768366002340))) (node (node (lf 92919001325701) (lf 69823216672799) (lf 131957302051044) (lf 3219847)) (node (lf 100615985504407) (lf 5436448837) (lf 2056419) (lf 139649252048936)) (node (lf 55528088969221) (lf 8120885273) (lf 9445881521099733975230) (lf 16107044950)) (node (lf 7449468967) (lf 15369789603) (lf 3326271) (lf 7449468967))) (node (node (lf 647215) (lf 140750240481440) (lf 140203907735783) (lf 12214255623)) (node (lf 3959644179) (lf 909391) (lf 8121147479) (lf 704570)) (node (lf 56628540203047) (lf 9224371956933029675162) (lf 3252619) (lf 139654083887216)) (node (lf 62125695639569) (lf 61029808365639) (lf 3457357) (lf 62125695639569)))) (node (node (node (lf 1597587) (lf 34638441930791) (lf 62129454227497) (lf 3539301)) (node (lf 7674638256168252833928) (lf 125908377247941) (lf 132507192107217) (lf 17046757502)) (node (lf 14966841503) (lf 6107603027) (lf 16712122612) (lf 16643981379)) (node (lf 57728185999399) (lf 69825364418591) (lf 3424531) (lf 57728185999399))) (node (node (lf 319495) (lf 66524279136297) (lf 7584194667) (lf 3482023)) (node (lf 117108257235091) (lf 876623) (lf 811091) (lf 11274764328)) (node (lf 2886000675) (lf 1098995421161226388) (lf 25502367836) (lf 17046683727)) (node (lf 3959808043) (lf 9445746397716005126304) (lf 3244331) (lf 3959808043))) (node (node (lf 10268844169) (lf 17114325175) (lf 1957999) (lf 3441021)) (node (lf 819742003734659206) (lf 100344827939109294114897932) (lf 1859763) (lf 13893025846)) (node (lf 15369281699) (lf 8120967193) (lf 17249067257) (lf 126458870415456)) (node (lf 12819243183) (lf 13134568226422340206660) (lf 3195205) (lf 12819243183))) (node (node (lf 1433745) (lf 811075) (lf 131407411994799) (lf 1597575)) (node (lf 14631026843) (lf 1958095) (lf 8523800631) (lf 16107044922)) (node (lf 96218610196643) (lf 6510321749) (lf 3424517) (lf 96218610196643)) (node (lf 11879653521) (lf 108203214782563847118569510) (lf 3342673) (lf 11879653521)))) (node (node (node (lf 4630585349) (lf 93696104703966975552176150) (lf 1925227) (lf 3228009)) (node (lf 82814444134824463330082835) (lf 1035941177349128326) (lf 1153054011731837136) (lf 13087473688)) (node (lf 2214797329) (lf 14698586323) (lf 1040507) (lf 14228774996)) (node (lf 89464347790445215167578120) (lf 140202833862815) (lf 3522845) (lf 89464347790445215167578120))) (node (node (lf 1368199) (lf 11585104751532957909018) (lf 7584194661) (lf 3252619)) (node (lf 14295441557) (lf 1794253) (lf 2056437) (lf 13892911144)) (node (lf 15235063971) (lf 6376054807) (lf 69826438225983) (lf 125358553464916)) (node (lf 15704875170) (lf 6913040483) (lf 3457325) (lf 15704875170))) (node (node (lf 139277) (lf 140200551833759) (lf 62129856897071) (lf 3359103)) (node (lf 88520954929289) (lf 14832738501) (lf 16712114389) (lf 125356540198966)) (node (lf 15369281669) (lf 6376087579) (lf 17249018097) (lf 126459138850916)) (node (lf 16040583343) (lf 13134568226422339960868) (lf 3211591) (lf 16040583343))) (node (node (lf 927837191354318982) (lf 1859779) (lf 9372026984762365821102) (lf 14228185172)) (node (lf 1279072873855746060) (lf 62128917192721) (lf 17114800375) (lf 1695939)) (node (lf 127005338443943) (lf 123709890978005) (lf 3547567) (lf 127005338443943)) (node (lf 1080961229026295952) (lf 1108016365720846502) (lf 3359063) (lf 1080961229026295952))))) (node (node (node (node (lf 1106053) (lf 1466531) (lf 62129454243941) (lf 3318163)) (node (lf 3288604689) (lf 55531042021381) (lf 13577312605488510992464) (lf 15301640199)) (node (lf 4228112407) (lf 16175079633) (lf 16577781943) (lf 15033172035)) (node (lf 127005875364007) (lf 123160135106764) (lf 3162383) (lf 127005875364007))) (node (node (lf 11074084997) (lf 855784546461073558) (lf 15906726115) (lf 3285391)) (node (lf 1677893651) (lf 114362498449544) (lf 1153054011597390000) (lf 123155503644696)) (node (lf 15100813471) (lf 5704933445) (lf 8523833435) (lf 15301640271)) (node (lf 92919941079177) (lf 6510338129) (lf 3227943) (lf 92919941079177))) (node (node (lf 9739988966106397196292) (lf 69823216705583) (lf 893005) (lf 3473785)) (node (lf 47832447000599) (lf 1925315) (lf 2023651) (lf 126455112319016)) (node (lf 6778298403) (lf 5839167513) (lf 140203773386943) (lf 15033172054)) (node (lf 3154468903) (lf 106993846205060452603936802) (lf 3359035) (lf 3154468903))) (node (node (lf 385041) (lf 1450145) (lf 110621361574202983892762670) (lf 10201653272)) (node (lf 87971199090824) (lf 663631) (lf 2023543) (lf 1597498)) (node (lf 56628003282983) (lf 14832853147) (lf 3187075) (lf 136354877866086)) (node (lf 3288670225) (lf 9003074083391570215076) (lf 3244363) (lf 3288670225)))) (node (node (node (lf 1204359) (lf 1351829) (lf 62129454243881) (lf 3391845)) (node (lf 11879587985) (lf 15369674949) (lf 13577312605488242360368) (lf 16107233392)) (node (lf 14966595743) (lf 8855446076609906966672) (lf 140754200477940) (lf 15436636262)) (node (lf 1384489) (lf 69825498701911) (lf 3293455) (lf 1384489))) (node (node (lf 13221798021) (lf 1107989974220062870) (lf 1941613) (lf 3408241)) (node (lf 5704458261) (lf 647245) (lf 974899) (lf 136349643374616)) (node (lf 15100813457) (lf 1098999269653364932) (lf 139654822969562) (lf 16107823216)) (node (lf 92919873962120) (lf 1153045214564942032) (lf 3457321) (lf 92919873962120))) (node (node (lf 10268778629) (lf 11732696719070564040734) (lf 131957302051020) (lf 3375485)) (node (lf 100615985488019) (lf 7315529805) (lf 2056403) (lf 12214288438)) (node (lf 6778298373) (lf 8120967253) (lf 9445881521099197104318) (lf 16643981398)) (node (lf 7449600047) (lf 15772475619) (lf 3350935) (lf 7449600047))) (node (node (lf 9961593105864873607174) (lf 565315) (lf 132507192058031) (lf 12214919222)) (node (lf 6107389979) (lf 1712335) (lf 8121147447) (lf 15033172026)) (node (lf 88858040197222780681601030) (lf 1810525) (lf 3260675) (lf 139654620758136)) (node (lf 11879702697) (lf 108203214782563847118798918) (lf 3178833) (lf 11879702697)))) (node (node (node (lf 1597603) (lf 34638307581975) (lf 66527500738601) (lf 3359079)) (node (lf 1204243) (lf 125908377182341) (lf 132507192107185) (lf 92369177608216)) (node (lf 8191210140627843104918) (lf 5704933395) (lf 17181909238) (lf 16644595832)) (node (lf 57727112241161) (lf 105784551419033653416149022) (lf 3522835) (lf 57727112241161))) (node (node (lf 581639) (lf 66524279136281) (lf 7315742821) (lf 3359091)) (node (lf 14295408787) (lf 12175328519692063703106) (lf 811059) (lf 11274838056)) (node (lf 87650737709102135901454371) (lf 9003002017000365523092) (lf 208915397443676) (lf 17047347326)) (node (lf 3959775267) (lf 1153045214564843680) (lf 3309867) (lf 3959775267))) (node (node (lf 11342585993) (lf 17114325167) (lf 62129856929895) (lf 3473789)) (node (lf 1253401) (lf 14027432133) (lf 1728691) (lf 116560447045686)) (node (lf 11342749829) (lf 1794139) (lf 141304358904033) (lf 131956428636256)) (node (lf 16040468655) (lf 13134568226422340206628) (lf 3227973) (lf 16040468655))) (node (node (lf 1433759) (lf 1614019) (lf 140203773485231) (lf 1105999)) (node (lf 2214813709) (lf 1712209) (lf 7986798679) (lf 16643981370)) (node (lf 100616656707747) (lf 794717) (lf 3482023) (lf 100616656707747)) (node (lf 16174686377) (lf 131407143297191) (lf 3227987) (lf 16174686377)))) (node (node (node (lf 4630618117) (lf 93696104730988573316399126) (lf 7449976939) (lf 3359083)) (node (lf 10134659219) (lf 14027382981) (lf 1153054011731837104) (lf 10201194520)) (node (lf 6509830169) (lf 14295916691) (lf 1007723) (lf 704591)) (node (lf 89464347826474012186542088) (lf 140202699612319) (lf 3178785) (lf 89464347826474012186542088))) (node (node (lf 1630343) (lf 1564735) (lf 7584194637) (lf 3375481)) (node (lf 14295408773) (lf 1925325) (lf 2007267) (lf 116559507521576)) (node (lf 12013854883) (lf 5839052823) (lf 14093884496544902529118) (lf 126458065109076)) (node (lf 3288686629) (lf 7181475939) (lf 3522861) (lf 3288686629))) (node (node (lf 5167521805) (lf 1144019320927797406) (lf 69826572574767) (lf 3383707)) (node (lf 720660063086346376) (lf 15906480325) (lf 2040053) (lf 126456051843126)) (node (lf 1026913085091496068) (lf 104576584825608357357961242) (lf 17249018081) (lf 131956697071716)) (node (lf 8781505959783715651750) (lf 1099008066820260036) (lf 3227975) (lf 8781505959783715651750))) (node (node (lf 1187857) (lf 1613893) (lf 9372022478413690945710) (lf 704519)) (node (lf 1302559) (lf 12396644407632502292496) (lf 16712130791) (lf 14227767363)) (node (lf 127005875314855) (lf 123709890928845) (lf 3383707) (lf 127005875314855)) (node (lf 3959873587) (lf 1071983720075411622) (lf 3359067) (lf 3959873587))))) (node (node (node (node (lf 1204357) (lf 1466515) (lf 66527500755045) (lf 3514795)) (node (lf 5436088337) (lf 11953868503918561476612) (lf 13577312605488510992432) (lf 15301927012)) (node (lf 6375858207) (lf 15101206673) (lf 1144050661371723958) (lf 15033983072)) (node (lf 6715398561535624495238) (lf 1826911) (lf 3211535) (lf 6715398561535624495238))) (node (node (lf 13221568645) (lf 1107989974220161190) (lf 16846266603) (lf 3309935)) (node (lf 46730922074131) (lf 13289160840) (lf 1007735) (lf 125354526933016)) (node (lf 10805780625) (lf 12544200348022960848916) (lf 8523833403) (lf 15302516836)) (node (lf 97318121824393) (lf 6510338081) (lf 3309863) (lf 97318121824393))) (node (node (lf 84122371432581) (lf 69823216705567) (lf 132507057873125) (lf 3539321)) (node (lf 84023517438318590189256710) (lf 1925339) (lf 2023635) (lf 131952670539816)) (node (lf 2751766533) (lf 8120967255) (lf 9445881521099734106334) (lf 15301640278)) (node (lf 7449468971) (lf 15504023779) (lf 3391803) (lf 7449468971))) (node (node (lf 647185) (lf 2105521) (lf 132507192090855) (lf 11274616839)) (node (lf 1269787) (lf 647239) (lf 8523817079) (lf 1695802)) (node (lf 56628540153895) (lf 14967070931) (lf 3195139) (lf 139653412798566)) (node (lf 7583703081) (lf 1099008066820014244) (lf 3293515) (lf 7583703081)))) (node (node (node (lf 1335431) (lf 134152365310100) (lf 66527500754985) (lf 3424613)) (node (lf 14027071633) (lf 14295801989) (lf 13577312604388730732592) (lf 16643981319)) (node (lf 12819095703) (lf 1728595) (lf 140754200477940) (lf 16107044931)) (node (lf 57727112241189) (lf 69825498701855) (lf 3326223) (lf 57727112241189))) (node (node (lf 73735) (lf 9076653868811560468630) (lf 62129722712165) (lf 3441009)) (node (lf 5704425477) (lf 745549) (lf 1007715) (lf 139648178307096)) (node (lf 1008894837821472912) (lf 990909030104334484) (lf 208915397443676) (lf 16643981391)) (node (lf 96768366002312) (lf 1013431976714698912) (lf 3522857) (lf 96768366002312))) (node (node (lf 11342520453) (lf 12819292335) (lf 130307833233612) (lf 3391869)) (node (lf 711652314142883974) (lf 5436448781) (lf 2056371) (lf 12214362166)) (node (lf 11342749859) (lf 6510256153) (lf 9445881518900173848766) (lf 17046683734)) (node (lf 11879702699) (lf 15504007331) (lf 3547567) (lf 11879702699))) (node (node (lf 1187975) (lf 581699) (lf 140203907735727) (lf 475143)) (node (lf 50029859659795) (lf 1695943) (lf 8523800679) (lf 15301640250)) (node (lf 88859811084653856798556166) (lf 53332555817045) (lf 3326211) (lf 88859811084653856798556166)) (node (lf 132503030849705) (lf 108203214782563847118798886) (lf 3244369) (lf 132503030849705)))) (node (node (node (lf 873787397950718084) (lf 93696104730989123407855654) (lf 66528037642281) (lf 3408231)) (node (lf 5570207763) (lf 8412670172895966150788) (lf 132507191877809) (lf 100065759117336)) (node (lf 1318945) (lf 5839151123) (lf 17181909236) (lf 17047249022)) (node (lf 57728185999397) (lf 140202833862875) (lf 3227927) (lf 57728185999397))) (node (node (lf 1122439) (lf 66524279021593) (lf 893035) (lf 3391859)) (node (lf 10268876933) (lf 1695949) (lf 13651140118577370775602) (lf 13087604776)) (node (lf 11208532131) (lf 1098999269653250196) (lf 25502253148) (lf 14227783764)) (node (lf 7181131819) (lf 1153045214430625952) (lf 3326251) (lf 7181131819))) (node (node (lf 11342651529) (lf 17114325151) (lf 69826572574827) (lf 3506557)) (node (lf 1677910025) (lf 14832771277) (lf 9224480056518695862450) (lf 12214517814)) (node (lf 15369314469) (lf 6376104027) (lf 17249067249) (lf 136354475212896)) (node (lf 12819226791) (lf 13134550210374361710628) (lf 3293509) (lf 12819226791))) (node (node (lf 1695903) (lf 1630403) (lf 140203773452463) (lf 1695879)) (node (lf 6241345557) (lf 62128917192781) (lf 7986798647) (lf 17046683706)) (node (lf 127004935774371) (lf 761941) (lf 3490053) (lf 127004935774371)) (node (lf 132503030800529) (lf 135805189808295) (lf 3277139) (lf 132503030800529)))) (node (node (node (lf 4630814725) (lf 100617327796375) (lf 7449960491) (lf 3457387)) (node (lf 10403094675) (lf 13356277897) (lf 1085498367919390896) (lf 13892780056)) (node (lf 10625756950164884619280) (lf 14698569875) (lf 1007707) (lf 1695830)) (node (lf 89464347826477860678582280) (lf 1008928926708908190) (lf 3277089) (lf 89464347826477860678582280))) (node (node (lf 1122313) (lf 34638576148527) (lf 925805) (lf 3408249)) (node (lf 1237015) (lf 1794255) (lf 2007251) (lf 11274993704)) (node (lf 8338730055520019054755) (lf 103367511432038389123694614) (lf 14093884496544902529086) (lf 131955623329876)) (node (lf 1351139265060618276) (lf 6778806307) (lf 3359031) (lf 1351139265060618276))) (node (node (lf 106501) (lf 1564849) (lf 69826438291503) (lf 3408255)) (node (lf 87971199107220) (lf 15906611405) (lf 16443547861) (lf 131953610063926)) (node (lf 1368103) (lf 14967087323) (lf 17248952545) (lf 136354743648356)) (node (lf 1450033) (lf 1099008066820260004) (lf 3342663) (lf 1450033))) (node (node (lf 5435957261) (lf 55531042086981) (lf 1974385) (lf 1106006)) (node (lf 4228128799) (lf 15101206733) (lf 16712130743) (lf 14228676692)) (node (lf 100617059360931) (lf 123160135155924) (lf 3211529) (lf 100617059360931)) (node (lf 3691405331) (lf 1108012517094375590) (lf 3211615) (lf 3691405331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dbe20884070ec5 0x1dbc3ad840b0eb9 0x1dc6146832c8edf 0x1ce23b9c3470e6e) (w 0x1ce23b9c7730ee2 0x1a8a3bac737068e 0xfba3bbc34706a6 0x6ba0b5c16b08b6)) (q (w 0x194431f477982fa 0x142c3bec64f0ef7 0x14c23c0c5310eff 0xb1c1c147838a42) (w 0x17923c3c44f0f0b 0xc15a85690c76 0x1e2e31986108f13 0x15ae001856b0ad1))) (q (q (w 0x1b42b3864b0b0d 0x3ac074878d8006 0x1e3e07d80f900be 0x1e003801102b9) (w 0x18522dfc65d0b7d 0xfbc30587918cba 0xeec0a4816707aa 0x16fc31e479389ee)) (q (w 0x1e5e26d85108f2b 0x143a327c6510c9d 0x10b429a479989ba 0x1b42b8858e8f37) (w 0x86a2c7c5df0ae3 0x1e7627b83ef096a 0x1e7e0fa812104d5 0xc3c31ac635096d)))) (q (q (q (w 0x4a403d457d8afa 0x1e8e1bb85328f43 0x1e96059831d0661 0xfba3d3c65d0c99) (w 0x190c2e147a982ce 0x190632186408b87 0x19823d5c2030451 0x196a3d6c6190c86)) (q (w 0x190c30c465b8cba 0x1ebe32d862a8c33 0x18b23d8c4870a7a 0x13f428747b38c9e) (w 0x1ede27d850e8f6b 0x89c115810f019d 0x1eee16383808f73 0xad42c3864b0bc5))) (q (q (w 0x90c2a047bd80da 0x1f0632e862a8f7f 0x128a3e1c4ff0a21 0x55c0d647c583ea) (w 0x1f2609586c08f8f 0x19c63728671002d 0x282307c6430c1d 0x2cc00b46e5863a)) (q (w 0x1f3618283b68f97 0x142a3e7c4d10659 0x1bfc00b47d18816 0x16c632585b08dff) (w 0xcca3e9c0b50dc9 0x137c26883cb0f96 0xa9c16a82968f97 0xc6c19842978552))))) (q (q (q (q (w 0x1f56328860c85ab 0x7b403d47d78c5a 0x18363bd860c8fb3 0x16ee32a86330b75) (w 0xaa22bdc57b0b35 0x6ba2cdc2ed05de 0x8923bdc1ed02f2 0x42c03d47db849e)) (q (w 0x1324116410b83a6 0x1f6e3ed824f03a7 0x9dc15347dd82f2 0x1f8600b87df84ea) (w 0x1f8e12985030a91 0xaa415382890619 0x1f9e14683e28fcb 0x18cc32a47e989be))) (q (q (w 0x7042dd85308fd7 0x1f963f282968b77 0x14ca3f6c4fd0535 0xc7419947ef8a42) (w 0x146c22085308fe3 0x142c2ba86448fe7 0xa2c18647f58c22 0x1fde2cd82a70552)) (q (w 0x144a3fcc4d90a25 0x1ff63f687fb89b6 0x145a3ffc3c707b9 0x144a28ac5150972) (w 0x5e403d480189fe 0x18563e086149007 0x1f060d781370361 0x201612a825700f5)))) (q (q (q (w 0x1504403c65b0c99 0x202e1c685409013 0x83a406c5030451 0x178c15a480f82ae) (w 0x204e1e583de9023 0xf7240ac4590909 0x75c0d74817851a 0x13cc12182189033)) (q (w 0x17e632185f89037 0x20760ec81d5035d 0x207e23781ef0945 0x12b625684b10a81) (w 0x14c2410c5270471 0xbec24748238a36 0x209e1dd83d4904b 0x15962b285e10569))) (q (q (w 0x1ea2f0c4e70a15 0x7c403d48298612 0xa3c153482b83f2 0x2e4199482d809a) (w 0x111c1e483dc905f 0x20ce0f7807a9063 0x1ea3d3c7a70b89 0xa541f148358196)) (q (w 0x1f9a41bc4df02b2 0x23403d4839878e 0x5640d6483b821a 0x49c0f9826a907b) (w 0x17ee32e85fa907f 0x210620481670331 0x210e1ea84af0a61 0x14c2422c8070a65)))))) (q (q (q (q (q (w 0x148412184f31012 0x13dc0b382169013 0x1e8609187a0908f 0x212629a84af07a9) (w 0x85a425c29107c5 0x682426c163047e 0x5d4113484f828e 0x36e06d81a890a3)) (q (w 0x16aa429c3bb07a5 0x179415a48558faa 0x215e27686e28bcb 0x16b242cc17d044d) (w 0xeec1f645758aea 0x161e2c3806c8b5b 0x184242dc4390a61 0x1fae29786118fd6))) (q (q (w 0x217606284f90431 0x123a42fc1750f71 0x218e29888618f66 0x18ec2b480a50005) (w 0x219602b82a68ad3 0x14d4433c61107a9 0xcda434c4b1096a 0xcca197c32f097e)) (q (w 0x138c107833789aa 0x69425c820e90d7 0xcb2436c2250452 0x21541ea486f898e) (w 0x21061dd84091082 0x14ca2f4c5e90569 0x21c6290885586ea 0x135a439c7910c99)))) (q (q (q (w 0xfe243ac501079e 0x160243bc50108d6 0x15c0d745818c76 0x175631d85d490f3) (w 0x158e32485630005 0x6ba43dc51b0a81 0x21fe0fb887d80aa 0xdfa41ec04f1079)) (q (w 0xfe21bfc3850576 0x105c2854385878e 0x5ec23b83fa9103 0x110421f875c9107) (w 0xf9c25e83e0910b 0xbcc17684a287c3 0x1e1615e878487cf 0x15362a784c30a99))) (q (q (w 0x11e22a7c0510125 0x133c215822702fa 0x140c2a6854b05e6 0x1f660f987d8910f) (w 0x222613a82770541 0x222e128824f00f5 0x223616d82d70541 0x223e11e84530a7d)) (q (w 0x129416f84230591 0x32406e48918946 0x89c06588029127 0x28c19348038452) (w 0x11ac251489584fa 0x22264448890912f 0x224627584ed0dad 0x22661a683430e89))))) (q (q (q (q (w 0x226e1a683510d49 0x162a42bc4e710ad 0x2fc06f458b8c4a 0xadc15f8382913b) (w 0x228628d8532913f 0x228e17882ed0769 0x1b42c286490b39 0x155c235849c8b0b)) (q (w 0x192621684a08b3b 0xe461c983910f79 0x128209ec13d09ad 0x3921c9c2d705be) (w 0xd7c2a548a580ae 0x133c2a548a786c6 0xd0c1a886a29153 0xa601480629157))) (q (q (w 0x1442a780e505c2 0x153e32d863c85c3 0x11842f1864b0c41 0x173430445e3856a) (w 0xf1600183c50ade 0x1532304c65d0c69 0xf2c09f4635892e 0x236046810a827f)) (q (w 0x1d72085c65d0b89 0x1c8a2e2c415082e 0x1240d448ad875e 0x159e2b380028093) (w 0x1f320eec17b03b9 0x162c03647cd8abe 0x22be1dd83ee8b17 0x155c13548b188b2)))) (q (q (q (w 0xbb445648b384a6 0xbcc23e48ad85e2 0xa6e13b829a88fb 0xe821cfc2f1073d) (w 0xbcc23d43a185e2 0xc8613c832088f7 0x62a3bac8990ee9 0xec0c3418b8076)) (q (w 0x11e61798478830f 0x3420c4c03b0311 0xe406940d18072 0x33e01c80ce81a7) (w 0x162186c2ed0619 0x9dc3f64059806e 0xbc6178883a8fdb 0x1eaa41cc4df1071))) (q (q (w 0xc4063483b89fe 0xbf617282fc818f 0x11214cc0350531 0x9b41434045805e) (w 0xe561748394850f 0x1182232c2eb08c9 0xbac231446185d6 0xc66138831888c7)) (q (w 0x5b20b7c03302dd 0xcc0b8416d8066 0x145e26c851682e3 0x206a3e3c0570f8d) (w 0x101c413481b83fa 0x1f3609587cc904f 0x5aa441c5011105 0x10243c9416b89ee))))))) (q (q (q (q (q (q (w 0x1dce44c87728f27 0x1f2a14bc7df052d 0x9dc3fe47cb84f6 0x178e17585e28ffb) (w 0x1f921f3c3e71111 0x15bc00147df8fbe 0xe2b680028adf 0x822b6c5770041)) (q (w 0x15e401045738ae6 0x15de2c4806c8043 0x26a036c58d00d9 0x164404d45798b26) (w 0x26e2ca809a8b13 0xad209ac5a10269 0x17ac16942b58bce 0x16362fb831885a7))) (q (q (w 0xd7218cc5f50631 0x187c210435d8bfa 0x108630e84208b23 0x12da2c9c637096d) (w 0x19742c444b78c72 0x4d632e81348b13 0x10821aec65d06b9 0x18cc31844218cba)) (q (w 0xb4e31982d28b2b 0x15b22c8c6330b21 0x19442e3456d8c0e 0x164e32885928b43) (w 0x15e22b9c6430ae5 0x190c25b45798c86 0x16f62e785bc896f 0x822d7c5cf0b5d)))) (q (q (q (w 0x173c04d40218b9e 0x171e32585d28137 0x20422b3c64b0acd 0x18ec2ee45cf8c96) (w 0x165e31d85968ba7 0x186a2d2c63b0b49 0x18ec18c45dd8c76 0xe31280028633)) (q (w 0x175a2f3c6050be1 0x181403645d78c0a 0xad630282b480db 0x16622c1c5cd0b05) (w 0x17342d445998b9a 0x16de2e685b68b53 0x15ba2e5c5cd0b95 0x9ec00b456f8b9a))) (q (q (w 0x9d613a801684f7 0x5a15cc2b9002d 0xb1400b427984f2 0x9de13b8016858b) (w 0x5a161c2c3002d 0x1bec00b45cd8df2 0x17c635b80168bd7 0x5a2fac717002d)) (q (w 0x1c3400b45f78e16 0x181638180168bfb 0x5a303c6d1002d 0x1a6c00b461b8e2a) (w 0x187e38380168c3b 0xb2200bc711002d 0x2c16440138026 0x5600a82c88017))))) (q (q (q (q (w 0xa62164c6730591 0x17aa14cc2e704de 0xbbc14d45eb8cee 0x189617787ec8537) (w 0x173213bc03d04ed 0x19dc16445cd8cea 0x17c633485f08593 0x17da2fac6930be9)) (q (w 0x1a242fe45f78d0e 0x181633f86048bfb 0x181a318c67b0dfd 0x1a4430d46078cda) (w 0x1876332861c8c37 0x5a30fc6830c3d 0xbbc3fe40178d1a 0x18de3fb87de8c67))) (q (q (w 0x100231cc0130c61 0xcca1fec3fd098a 0x179231dc4bb099a 0x14c41b883790a3a) (w 0xb7419a46438a6e 0x137c3b8464b85be 0x14c18480928ca3 0x19a61a3871e8cbb)) (q (w 0x1ddc3a2834b0d49 0x18741a586048cdb 0x19a633487228ce7 0x12ee25d84cd0661) (w 0x19d63a884150d81 0x7ea33dc4f3042d 0x13f43a4468780e2 0x1a4e0f3848e8d1b)))) (q (q (q (w 0x186a34dc1b30f19 0x18e235bc0150026 0x4c3384639802a 0xbdc3de46d1802a) (w 0x79402d81c08df3 0xc5406085888df7 0xe241c787bc8b13 0x1ade00586b68dff)) (q (w 0x14fa368c00b0da1 0x202a381c4ef08b2 0x75423c470789e2 0xffc0ec847a88f3) (w 0xa441ee470b87f2 0x1c4629387028e1b 0x1c1a38ac3c707bd 0x75c0c447178a4e))) (q (q (w 0x1f5e3eb84868ee3 0x8ac0eb81370311 0x2c00986068fbf 0x33a303c6d3002a) (w 0x5241ea47e5813a 0x100e20187288fdb 0x121a31cc00b0c71 0x11643d847f78f5e)) (q (w 0xa2c1ee47b1881a 0x10bc1de83d48ffb 0x1164277853c885f 0x5400985f09017) (w 0x14fa408c6bb0016 0x2226293824508ba 0x9c613882730c11 0x226617582e90a79)))))) (q (q (q (q (q (w 0x3fe07f81010a81 0xc4c1b7838906b9 0xdbe0a385668203 0x135a45ac1e7033d) (w 0x1b3a45bc27904f6 0x67a138c27103fa 0xf5200cc1990032 0x9242c341438286)) (q (w 0x4c00b424b8496 0x22e639680150016 0x8a231cc71b0c71 0x22ee281820304a6) (w 0x140c1018253044d 0x22fe1208218917b 0xfb2021c043109d 0x1a143de484f88aa))) (q (q (w 0x50a460c7250e12 0xf143044143877e 0x231621f85309187 0x14fa406c2531019) (w 0x90c29f48c788ae 0x232e45586a09193 0x14141e7818307f5 0x7f406188be919b)) (q (w 0x21360fe884c8187 0x6623d1c5210f45 0x1cda0ccc1cb0386 0x188423041c38696) (w 0x233e1a881c2917f 0xef43f648d19196 0x90411f857691a7 0x1ede2a987b691ab)))) (q (q (q (w 0x466074811901f1 0x235e10382050c35 0x218a46cc203041d 0x1fb246dc43f03ce) (w 0x1ecc24248dd8882 0xe3429e48df8a62 0x195429848e189e2 0x237422088e38f16)) (q (w 0x1ece3d9848691cb 0x11d42a448e79046 0x14f43d7848491d3 0x12f426883328f5f) (w 0x137c14683e311d7 0x79c21d884091db 0x80c11548ef8292 0x234e21a88d291e3))) (q (q (w 0x89c11481851069 0x12c429f48359116 0x18ec16d84ba91e7 0x1f7e3ef883a8c77) (w 0xfb40b2858f0531 0x174c2f2458f87de 0x80c11348f58532 0x20ce0fb883291ef)) (q (w 0x1b3247cc4b70ca5 0xa3419948fb8a42 0x217e102885e91fb 0x121a30ac61507d9) (w 0x75423e48ff8876 0x1be20eac4a50936 0xa3c41746f985f6 0x2406292853c905f))))) (q (q (q (q (w 0x2e4199802701c1 0xf361e684d69207 0x2416072809d01a5 0x8242828183045d) (w 0x22a64548228845f 0x21aa483c27d07a5 0x184429b49098176 0x243626e85129217)) (q (w 0x16b2458c4051161 0x16b620284ef08b2 0xcb2439c8731045 0x115c3de490f86da) (w 0x1474298491188ba 0x136428744318862 0x218643085369227 0x22a6084810d1151))) (q (q (w 0x1e5a48ac4af07a5 0x1fe23cbc4fb0aa6 0x156c28a491789fa 0x147e28f85329233) (w 0x246e21f89190de5 0x137427d85510a21 0x247e4038702923b 0x1bb2490c55d0a29)) (q (w 0x2382491c92106ea 0x1bcc32684590cb6 0x146c48d855b0a5e 0x13f437b86f10dd6) (w 0x1bb4491890d09f6 0x1e6248dc5151242 0x1fda491c4fb0aa6 0x14fa492c70308b2)))) (q (q (q (w 0x5843c647f78fee 0x13f4486478d82c6 0x24a622086ee924f 0x14c2492c4051249) (w 0x145228ec51d086e 0x12d41f7492b84ce 0x142a496c84702ce 0x1522497c4e9081e)) (q (w 0x11ac28085470226 0x205e26f88169263 0x2060408083091d 0x20a644b89311051) (w 0x24ce2af83050945 0x15da49ac1f50355 0x42407049378b4a 0x32c071493981ca))) (q (q (w 0x11dc12a85489277 0x24fe3be8822927b 0x158e2b185d1050d 0x147a2e8c5051069) (w 0x140449e451f86e2 0x219e43387f2906b 0x222c03d80cb0459 0x6a2116c1f303da)) (q (w 0x27c1b5493d82be 0x74c112409f863e 0x89628d885483a7 0x38a42ac20904ed) (w 0x8aa4a0c0df0046 0x14f24a1c2090306 0x101422c8815074a 0x19542ca864d0cb6)))))))) (q (q (q (q (q (q (q (w 0x1be42408420874b 0x120602a81b08843 0x1b5a37cc0570361 0x1a5c49086d90692) (w 0x251e0668228928b 0x2526490855b0619 0x1a944a5c3410d45 0xd143a2494d8d42)) (q (w 0x1cda4a8c34f129f 0x25344a887390692 0x10141f7494d9242 0x23843d689518776) (w 0x1a9435584590a36 0x1aa435389210ab6 0x1eb628a86af0d46 0x25424a9c4391045))) (q (q (w 0x21ce21c845910e6 0x25560fe82430439 0x13f434683490ea5 0x19343c888b112af) (w 0x144c272892112a6 0xd24490875892b3 0xd243a5495b8e9e 0x2576490855b0eaa)) (q (w 0x1d1c49083490ea1 0x256c4ae895912bf 0x13ec27e87e70f5a 0x136c28984c509ca) (w 0x6ac0af8515129a 0x1e444a8496183be 0x1fca4b1c4590c9a 0x21cc3a849658c9e)))) (q (q (q (w 0x108c23e48738ea6 0x222c4a3807a92cf 0x258e2778962928f 0x1cfa4a3c20b128d) (w 0x156c3aa49698ab6 0x154c2ad876a92d7 0x22c627788b092db 0x1aaa4b7c7c10315)) (q (w 0x13fc48649718ab6 0x1eb4109870292e7 0x144c0ab84fd0d52 0x25d6279853909ba) (w 0x25de1dd840507a9 0x92c2c3838f0a81 0x196c4ba497989e6 0x146c21f852f0c9a))) (q (q (w 0x1a5c2ae86a506e6 0x25c44b0851512e6 0x10e44bb49758a2a 0xb64045894892f7) (w 0xa3440b82a1054e 0x156c355897b0d4e 0x258428a81410faa 0x1aa426286650c66)) (q (w 0x25d435087fb09fa 0x238422c897092fb 0x25fe49086a492e3 0x1a8c4be865f12e2) (w 0x1a843fd84fd0d52 0x25c628a851b12ea 0x25c64b889230d5d 0x25d612a846f0a91))))) (q (q (q (q (w 0x25f601b803b035d 0x1fca4c0c3231299 0x260e4bd860f0ca6 0x1d444b587590ea6) (w 0x9d24c2c4fd09f6 0x261e198832d016a 0xdb43a583a50a5d 0x261c220855b0a36)) (q (w 0x1cdc34687470e9e 0x139427d89850692 0x157426e8513098e 0x77c4be89710282) (w 0x55c0aa814f0a2a 0x2522346c98112c2 0xa9c15082df00aa 0x252614688170ca2))) (q (q (w 0x1aaa4b0c55b0e95 0x257628a855b12ba 0x1c5a4b8c43911cd 0xd243a347178486) (w 0x24844c289571306 0x255e0ab81410a2a 0x255e4ab87fb1299 0x21cc1a489590e8d)) (q (w 0x1f9c13381ab02be 0x1fec28a84c509fa 0x13cc4ab8921129a 0x25c2439c95d09ba) (w 0x25124abc459080a 0x13ec4ad487390e6 0x2004439894d0ff6 0x84c3fb487389ba)))) (q (q (q (w 0x116420287ad0872 0x1a5c4a486a90d4e 0x18cc26284c709fa 0x1a843fd85151002) (w 0x19944ae868d0682 0x146c26e86a309e2 0x18ce43989230d5e 0x199628d84391249)) (q (w 0x18ce439863312fd 0x2542346c1590361 0x18ac113879102be 0x10143328487047a) (w 0x1eb627784590872 0x21ce02782910549 0x6ba428c20910a1 0x25ea492c1ab004a))) (q (q (w 0x89a471c43911c6 0x8aa4a2c17904b2 0xf4a01dc0390076 0xcc413e836d1216) (w 0x55413c49498666 0x1354107494d829e 0x246a4a8c31d129a 0x185424249598a42)) (q (w 0x257619084d68c2b 0x89a4b8c51b0a79 0x6c24bec22b021e 0x13740aa88d90046) (w 0x217e008885e92ff 0x1c424b2c9650cbd 0x5044bd4981900e 0x26261318228930b)))))) (q (q (q (q (q (w 0x121a01dc03b0f71 0x23d23dcc43b03c6 0x12247ac38d0712 0x7cc240404983e6) (w 0x262e105861a83e7 0x263626284b907bd 0x17d2210c4830841 0x120e39a80150026)) (q (w 0x1c402880d301c5 0x2646483832c931f 0x264e05d83490d5d 0x26561dd87eb07b1) (w 0x26524b6c96d0a29 0x9f4199495992b2 0x131c25c8959132b 0x256627d84fd0ece))) (q (q (w 0x131c4ac88fd0ec1 0x264c107814106ea 0x13ec3a789210eb2 0x25b24acc4b90992) (w 0x1624acc959087e 0x13143f3496d8116 0x24e406947e78972 0x83a481c9031327)) (q (w 0xa5c4cbc0b702aa 0x1d0c1a0874e9333 0x15743ac84fb12b2 0x38a4acc4fb0a2a) (w 0xd7c1d0499b813a 0x17a414c884e933b 0xc4c18a856f0bbe 0x1cd400584828627)))) (q (q (q (w 0x1bd648d86f48907 0x189214dc03d0535 0x1cc435b4625807a 0x1b4637386d08d6f) (w 0x25aa427c4db0f69 0x11243fe496b8aba 0x1ff61e387fc933f 0x1002080c5250201)) (q (w 0x140c4a2440189fa 0x25d62ab8974928b 0x16224aac4f312a9 0x96c454458983fe) (w 0x217e007885e84b7 0x251a2b1c26d0ac5 0x138c4c348a9801a 0x23d617488f4928f))) (q (q (w 0x1bfa2cdc59b0c6d 0xba41c8463785d2 0x1bfe27787b08723 0x1e323d8c4f71259) (w 0xbac488478d8066 0x108617284209223 0x112e22582bd08a1 0x114617782f307f9)) (q (w 0x24b6294852b0da1 0x96a053c0a70b11 0x9bc47a425b8a06 0xe9627783a48b13) (w 0x23aa47ac05101b9 0x14b2475c817051a 0x14b645b82c50586 0xf7a44fc89f1159))))) (q (q (q (q (w 0x132c2a548ad888e 0x11040a485ba930f 0x128c16c849c9343 0x1f5e22c87d685b3) (w 0x19041ea84a91101 0x1eea4d1c4170c1e 0x90c33d42bd857a 0x1eee26e87b48cf7)) (q (w 0x1b124d2c43907b5 0x269e36186c7080a 0x26a620484130ec5 0x26a43ad840d0eb9) (w 0x146c38349a7934e 0x24fe49f85e09353 0x1af439d84150e81 0x52c14289a49357))) (q (q (w 0x1f5c4bb49a58826 0x1b1c2e287688faf 0x26be2d085c0935b 0x19ec3cac7950a15) (w 0x30410d49b183fa 0xa3415040c183fe 0x26d60ab89349367 0xbbc17984fd0709)) (q (w 0x8141fc818a870b 0x1e417984d30406 0x1fd441349b785de 0x148436847f5880e) (w 0x1b4615f82c1056e 0x61a4dcc27d0549 0x13f41fc8451079e 0x1e6177807905e6)))) (q (q (q (w 0x1e02228c9190e59 0x4ac45149bb8466 0x228e1a5869f0cd2 0x157c33449bd8e3e) (w 0x1144398872d137a 0x1cb6275871e88a3 0x19ea4dec34b0e3d 0x1dfc411467b83fa)) (q (w 0x8ae064822a937f 0x239a4e0c7b70e69 0x116420681e7087e 0x154c39a84511387) (w 0x1e439449c58a2a 0x1e6108818d138a 0x238c09b813b0805 0xbbc179872702ba))) (q (q (w 0x1b4a09dc14108a2 0x9e203cc07912e6 0x100e0a9815b063a 0x3ca3c6c78d0435) (w 0x1c6a03bc2bf00ee 0x1b9415fc71f0686 0x1a7c36980c90162 0x10fc3c082370466)) (q (w 0x105c10386e70a42 0x1cc4396807708a2 0xde429b407780f2 0x138c15f46e5887a) (w 0x227a38dc0790e62 0x19a419983a30256 0x1a7c20b83db04fa 0x83c0a0860f046e))))))) (q (q (q (q (q (q (w 0x10fc29886530e36 0x1b4c10186d108a2 0x271603c87310466 0x271e0ad81530bd5) (w 0x1c6c10789c50e4e 0x8cc369820300ee 0x39238dc0790e62 0x4ec01286690256)) (q (w 0x12fc263820f138e 0x1a7c03b818d0e36 0x1b4c10186d1046e 0x1de03c87310466) (w 0x1a7c03b80bb057d 0x1de03c8731046e 0x105c21f872d0f01 0x1dc22880790e62))) (q (q (w 0x148446240778da2 0x4ee274878080f3 0x81c4db883d0bd5 0x1aec0ab820f040a) (w 0x1dc35d42bf80ee 0x99c4bf852c80ef 0x20ec4288203013a 0x19dc11e82430da6)) (q (w 0x1dc26e86e70a72 0x17ae1ba8536897f 0xb0415b844d1319 0x1dc0ab845108fe) (w 0xb0621f85ea856f 0x1c0c2f5c65f0c9e 0x244c2ae84bf0e46 0x1cd428d82b7057e)))) (q (q (q (w 0x11441c287b70e52 0x1c1c38f42b789ba 0x1b9c290820f097e 0x157439187b70e6a) (w 0x199215fc4dd0a1e 0x1b4c39481df0486 0x26dc10183f90356 0x193432d82bf09a6)) (q (w 0xbcc3db87351046 0x1c9c228843905de 0x1dc26e86e7056e 0x208c121891e857f) (w 0x27021c2c5210872 0x1c9c26e84511306 0xf6225fc141056e 0x208c329860f1372))) (q (q (w 0x6943db83b90e6a 0x12fc394840107f2 0xbb417982bf0282 0x10e426e807705de) (w 0xafe15b872708a2 0x1ca436983850dcd 0xafc27e895909fe 0xade22882b70e4e)) (q (w 0x1c7c15b88a30e61 0x2292176c269057f 0x1a7c44f82ef8176 0xe8c03b82ed137a) (w 0x11fc29c82bf0ac2 0x1de22882b70e62 0x1cc43348559057d 0x1de03b8735056e))))) (q (q (q (q (w 0x164215bc0830919 0x13f428942bf88ae 0x10ec20987ec85db 0xe1620983d485e7) (w 0x135a179c4a905e5 0xa3c150436986d2 0x22c04881ae8803 0xcb4015833088a3)) (q (w 0x1ee03b807a8057 0x20aa22bc0770f41 0x1dc40144bf80ee 0x144e03b88048a1f) (w 0x222a046c0770119 0x1dc00a466580ee 0x4e03b8012802b 0x20ca005c0770015))) (q (q (w 0x1dc2e8466980ee 0x19de03b88288ba3 0x8b234fc0771151 0x1dc3ec422d80ee) (w 0x13dc27a86d680ef 0x1b4623583fa8d77 0x1d62369c4f70db1 0x262a373c55d0aa6)) (q (w 0x11ac24d471b8412 0x7e418483e68e3f 0x1c9e1e584d68e47 0x1ca6009801504e9) (w 0xa4e14a82930592 0x2c00980150c09 0x1cb61058854852b 0x134c0be83ff124a)))) (q (q (q (w 0x1d3427a87648e63 0x13a4275874889eb 0x215c3b644f589ea 0x1e863d985308e6b) (w 0x3923d9c05300f5 0x60c1ff4047808e 0x4c00a85f68fb3 0x4c30e48038016)) (q (w 0x5640a8861a900b 0x112422386b69053 0x49c090807a9057 0x186c0c182269067) (w 0x8b40d7483b8e36 0xc2444b422d82fa 0x20cc0c287da907b 0x14a429580148fb7))) (q (q (w 0x2c00a880490a3 0x2d405e88b6900b 0x9401682a490ab 0x1f661e787d8854b) (w 0x215e0a781550c35 0x222e35f83410d79 0x225e05880b70c35 0x1eca44fc5051285)) (q (w 0x1dc447847b3806e 0x56c0a9861e8ee3 0x22a605b820e9147 0x22de0a781550c09) (w 0x23c60a781550c3d 0x23f2231c62108c5 0x102446e48fd89be 0xc2415448dd8776)))))) (q (q (q (q (q (w 0x247e058861e9227 0x382492c03701c1 0x1d024a1c0b10192 0xcca4bfc3470682) (w 0xe40a7894d04ea 0x138c070820f132e 0x15c4a1898b8176 0x54c2f849978406)) (q (w 0xa141eb49b782b6 0x54c0ad85fc87af 0x6600c80449373 0x26f60a9815b0c35) (w 0xa9a0a5c14b07ad 0x85a14bc297005a 0x59c33d43d791e6 0x22be0b388ae91e7))) (q (q (w 0x142a1f0c29107c1 0x25bc22849c1882a 0x24618680730122 0x242228c3cb0fd1) (w 0x15c43282a90512 0x25be02b898a8123 0x83a4a8c4e312a1 0x240a4c5c2070162)) (q (w 0x81c102861f0096 0x1a0e34180bb12a2 0xa3441c84030665 0xd4c44d86a08807) (w 0x14941c485409137 0x240e2ea82868a4b 0x17ca18ac3150c11 0x7241f745838b06)))) (q (q (q (w 0x53c0aa861c938b 0x5540a78016938f 0x272e403852e9393 0x204a4e6c1fd0de9) (w 0x1140cd481382a6 0x21662828858939f 0x209a4dbc157136d 0x27463f984410c22)) (q (w 0x1f5a4e9c8570d91 0x239a3ebc1490876 0x275e21f89d588b2 0x9be137827307d9) (w 0x27660a9815b002d 0x5044e4843b104d 0x39406587b293b7 0x115e22b80df13bb))) (q (q (w 0x26624efc05101c9 0x243402b84c90c4a 0x5d40d5499989ba 0x19a4240807a93c3) (w 0x12040bc81aa8903 0x9cc1e949e38cd2 0x4cc0b749e584da 0x67a4f3c2390267)) (q (w 0x14143b2419f882e 0x27ae259832693d3 0x27b635684170d29 0x1f62176c4db05d9) (w 0x138440947d98a0a 0x226e1d1889a9027 0x244a47ac12711e9 0x13a43fa491380aa))))) (q (q (q (q (w 0x1cc626487308feb 0x2152457c409115d 0x141441d485589c6 0x100e26f84029077) (w 0x1f5a4d8c4f31361 0x130434147d78812 0xc4e25583128d07 0x268a255c4f7115d)) (q (w 0x141411648af8872 0x1f5e0f387d6845b 0xc4a341c2030d05 0x58c1eb43138622) (w 0xf5e32d85bf08ba 0x7f429389e70cf5 0x279e3d982a29347 0x268c23085a90c51))) (q (q (w 0x208429f81cb083e 0x16fc085865b0cf6 0xcc1f841cb83fa 0x56c1074035806a) (w 0x13fc4f443f1816e 0x2f405a861c8b53 0x25261dd89488c3b 0x9d2023c0b9008d)) (q (w 0xf743ec802d805a 0x74a4d1c3c70e2a 0x19a43e049e982fe 0xf261e488ac93df) (w 0x5a433c44110cd 0x251a456c0bd016a 0xf041f6402b8056 0x111421b85e8928f)))) (q (q (q (w 0x2f405a861a8bd3 0xe3c256823a93e3 0x1f9a256c52701d2 0xaa3f3c90d02ae) (w 0x23b2486c4d1079e 0x22c02c80250046 0x8e14682a70542 0x204c4de83e10c35)) (q (w 0x27ce05a89bc87c3 0x27d610081b51041 0x1ef244cc51b1131 0x27de38e87010cfa) (w 0x12921cec39d0a95 0x13843af49f98612 0xb7c22649fb89ba 0x27fe27487d093fb))) (q (q (w 0x4e609b8139044d 0xf6a500c0bb01c9 0x14a41e64a038c22 0x281629088e4879b) (w 0x9da084c109019d 0x281e41c815302b6 0x14cc29b85211251 0x282620385f69253)) (q (w 0x9e2505c34b0d7d 0x2492506c15b02a6 0x264c07040398072 0x210e220884281c3) (w 0x249615d82c7089d 0x7860d981e1037d 0x15ec2de86fb0f1e 0x110429085350cb2))))))))) (q (q (q (q (q (q (q (q (w 0x142a4c9c11d06ea 0x104c307864105e6 0x1b4628086d0941f 0x91411c81c70a7d) (w 0x2846208850a848b 0x257600883cf12b9 0x251a407c203101d 0x40c2a0445588aa)) (q (w 0x128a081c2470476 0x17542f749478612 0x285621f85369427 0x1e3250bc61111b9) (w 0x1f7a061c1fd0186 0x1484304478d8406 0x232629388c88fbf 0x59622d816507e5))) (q (q (w 0x110c0e082d107b5 0x9d413c832c85a3 0xb2400a800b0026 0x6e42db85d88593) (w 0x14a44744443850e 0xa3c144872888b7 0x176625c886e8b6f 0x86c10b8105018d)) (q (w 0x85e4b48514820b 0xbb426d88010121 0x156c2ae82ed0536 0x892048c2170a2a) (w 0x392394c65f0c9e 0x24843aa426984d2 0x1d7421688ea9003 0x1f5432788dd0a6e)))) (q (q (q (w 0x1dac4d483750cbe 0x2ec40087630f2e 0x1faa400c74b0d8e 0x20023f5c8dd0882) (w 0x26a2400c73f05da 0x2464400486f92ca 0x3ac34d40918122 0x149c11d882101d2)) (q (w 0x94c06482288d37 0x1cc639888589003 0xafe29381b7057d 0xf32474c0570359) (w 0x1df429b43cd8a02 0x1f5432788488efb 0x1f540a488429093 0x1e9c29848438c9e))) (q (q (w 0x13fc3fd47a78476 0x12b612384ac92cb 0x4406487710451 0x2c444947718406) (w 0x264e0a489929127 0x37250cc4410f01 0x2c402b87dd1066 0x114c4994a1b8192)) (q (w 0x9f450187f29267 0x131c28183330ece 0x1d6c09c84150882 0x32401289b90bfa) (w 0x280412786c50282 0x115c4cb820f01be 0x1aa427180bb0256 0xd0c1a587530e7a))))) (q (q (q (q (w 0x1d941018689068e 0x1e0222bc74912e6 0x4d22fec4ed046a 0x25ce1df8161036a) (w 0x217208dc11b01f5 0x18cc36249978b82 0xd2c3a449b98462 0x1fca501c9190eca)) (q (w 0x286420a81cb0c9a 0x72e27685210486 0xc2c289863504d5 0x261a31ac55f076a) (w 0xd1c3a44987898a 0x287e48c8764943b 0x24cc29f4a1d943a 0x1934362865b03ea))) (q (q (w 0x14840e587f30466 0x24ce12184ed08fe 0xed4510c35f0705 0xc143e6888d1366) (w 0x115c36e89330eb6 0x280c354812b0de2 0x287c50e87530abe 0xa4072475b8536)) (q (w 0x15143d9865d0726 0x12fc13582550a26 0x4ac3e686350736 0x1a243ad87670abe) (w 0x28743a98a030d52 0xe4e49187648053 0x217231ac7490696 0x208c32685bf1372)))) (q (q (q (w 0x1aa41a5876503fa 0x115c36e8243087e 0x1a261b68a148cbb 0x1aa431a865d0ecd) (w 0x1bc401487630e92 0x1b1411982188c6b 0x208c32680570b7e 0x37c05f89210eca)) (q (w 0x10fc0fe80bb1402 0x1d2427c80290ec6 0x115c36e86f10486 0x1d9210cc6350256) (w 0x86439e83431242 0x201c4d442198e92 0x90c10c87530582 0x1d8c37884570dba))) (q (q (w 0xe4a10cc7490052 0x8643b38749068e 0x8cc44043938ea6 0x1cf450080570d8a) (w 0x14c432986410686 0xe4c48e812b0eca 0x13e431a82190ece 0xa43b1843f0e92)) (q (w 0x115c36e86f10a42 0x29e07580a68053 0xf5a10cc5270f7d 0x79c02142498492) (w 0xe4e21f86928087 0x1a321ebc2070fa5 0x259c4fc44578096 0x18d618480730946)))))) (q (q (q (q (q (w 0x11f232ec3770f35 0x10e43c0468d83b6 0x4ee205813a8d27 0x19fa01cc0bb0071) (w 0x1400686310686 0x343398039001e 0x126a006c00f000a 0x2484348400f888e)) (q (w 0x2ec1974039801a 0x141e1f485068ce7 0x11f233fc7790051 0xfa414d447d87d2) (w 0xf1e1e380288537 0x1dba235c46b0051 0xfe401446a987d2 0xffe1ff802887f3))) (q (q (w 0xa21fdc3fb0051 0xfa40c543fd87fa 0x6261f481888317 0xa2282c5050051) (w 0x140401444fd89fa 0xfde1fb80288a03 0xa20bec17d0051 0x11cc01443cf879e)) (q (w 0x119e233802888e7 0xa2238c4710051 0x11b4014447788ee 0x60e0c1802888db) (w 0xa20bbc1770051 0x5ec01443f587ea 0x6160c2802882f7 0xa20c0c1810051)))) (q (q (q (w 0x21dc01446c59072 0x1bc643a80288dbb 0xa239ec8830051 0x233401441dd83ba) (w 0x16762ce80288e93 0xa23a9c7fd0051 0x245c01445d18ba2 0x1d8e49880288eb7)) (q (w 0xa23b2c84f0051 0x8bc01447158e2a 0x1c2e3858028845f 0x75233bc6770051) (w 0x20d401441d587d2 0x1dbe3dd80288ecf 0xa23bcc3e9134d 0x8b401442ed85da))) (q (q (w 0x1e6e3ec8028845b 0xa23ddc83b0051 0x1ffc014471f8e3e 0x1f363ed80288f7f) (w 0x13d23e9c83d0051 0x227c01444f587d2 0x100e20180288fb3 0xa23edc8590051)) (q (w 0x268c01447b58f6a 0x1ffe48680288ffb 0xa2368c6d10051 0x25740144807940e) (w 0x1cc63988028906b 0xa21e6c3cd0051 0xfa43c64029924e 0x1dc61f487708f1b))))) (q (q (q (q (w 0x18d223cc3e908f1 0xfa4346463587d2 0x36006869087d3 0x32346c44708f9) (w 0x142cd46918a2a 0xe4037803d006e 0x16348800d0ab6 0x3623782550a99)) (q (w 0xde26084b90075 0x1ea01cc1d1030d 0x143e5403b800a 0x1be00282f0807b) (w 0x143a03dc005097d 0x142894187800a 0x236002808c85e3 0xae225cc0050cc9))) (q (q (w 0x1413c42b9800a 0xb1600282c484f3 0xb0a25fc0050fc1 0x1413d42c3800a) (w 0x9d6002827484f7 0x1742287c0050cd1 0x1433b4513800a 0x166e002894c8ab7)) (q (w 0x1da296c0050a59 0x1442a4077800a 0x8b6002822c8ba3 0x20ca332c0050f99) (w 0x144a84669800a 0x100e00284028cef 0xaa348c00513c5 0x143fe402b800a)))) (q (q (q (w 0x120600284808f97 0x1ffa3e6c00513dd 0x1401647e1800a 0x16de00285b6805b) (w 0x286a3fec0051419 0x2443554005800a 0x2ec06f47ff8ed2 0x1d2444782269067)) (q (w 0x153c3e848398306 0x1f4606581d28a9f 0x9aa41dc2f10a95 0x14425c483d8972) (w 0x12e40c3484f8e62 0x21564fa869a830f 0xe76178839d0075 0xfc22a3c46b0a8d))) (q (q (w 0x2d420143f18406 0x81c30f4807900e 0x1f9c0114859840a 0x1f9e06a875b0536) (w 0x24da43ac96b0a29 0x2324405816d020e 0x1e4432d88b10e06 0x7a40f1864d028a)) (q (w 0x255c41188e31236 0x13bc28d86810e42 0x21d43eb84590872 0x1f9c3a889230eb2) (w 0x253c39c47e78052 0x3243c647e78fce 0x11643fb478d89fe 0x146c206843f03ce))))))) (q (q (q (q (q (q (w 0x256448d824310ea 0x1e3436c86d30ff2 0x56c360861f0052 0x1b4e3f386a502ae) (w 0x1b9e4ac86e70f31 0x1d4443a81411306 0x1e62369c0290da6 0x2dc264804d04d2)) (q (w 0x13744c5861f1152 0x9a63f386a50da6 0x79c4ea89230eb1 0x132643a840d087e) (w 0x1b04478892b0df1 0x1a9413480110992 0x9ea134c0290fce 0xb5c15543cb8796))) (q (q (w 0x12e439844c985b6 0x1a960be81f510fe 0x37a116c0570459 0x19943ec8941123e) (w 0x1b4e05d87748ccb 0x372398c2690eae 0x23d433484b910da 0x1bb23c6c2030fba)) (q (w 0x1b0447287e78a42 0x101c1dd87310f1a 0x1d4413487570cca 0x3cc1b287728ccb) (w 0x62430f80750142 0xfc43c6820f026e 0x9a43ab866509c2 0x8a428284c703a6)))) (q (q (q (w 0x9a43ab86d30406 0x3fc2c2811e8da7 0x15ec29f845f0f1e 0x1e8c32686590cb6) (w 0x1ce409887d906ee 0x28c05880bb0c3e 0x35439087050d02 0x9a43ab84e70a36)) (q (w 0x3fc02980dc81ff 0x12e4376866900fa 0xfc4369823d049e 0x20343ac866509c2) (w 0x210c31f40ff8406 0x1d5c27187748263 0x1ecc072445f84d2 0x23941dd851300e6))) (q (q (w 0xeec09385128b0b 0x1d4433a88e50b0a 0x83c47886c11146 0x324101845f0e62) (w 0x9a43ab80ff0196 0x11142f140ff8fce 0x231428f892f0a7e 0x198412288230a3a)) (q (w 0x170c2d0864f0c7a 0x14fe28d85c10b7e 0x1d4433a88430cbd 0x211c19d84030432) (w 0x7f4121853f1036 0x1c143ba80bb0dda 0x1b0411984ed0eb2 0x9a43ab80ff0db2))))) (q (q (q (q (w 0x1dd43ab453f8e8a 0x20740ee458584d2 0x98433482650376 0x25bc07282bd0022) (w 0x2ec33b86830662 0x14fc02b845f0b0a 0x55c4e887508377 0x77613487570282)) (q (w 0x6ec0ee898b01c1 0x117c29f80ff00ae 0x1dd2070c7590e62 0x19d41e386dd100e) (w 0x7763f385308377 0xaf61bb88eb0e71 0x1d4415e87e70a65 0x193c0ee842d0882))) (q (q (w 0x6ec3aa41dd8c7e 0x774440850b125e 0x1b0411980e109da 0x9a43ab80ff0db2) (w 0x77603d855a8377 0x14d215ec9750ec6 0x1e7c01d445f8fce 0x6bc3e9817b05e2)) (q (w 0x1d5402b855703ea 0x277a29fc4070822 0x5ec43c4585824e 0x187e0fe87de8bc7) (w 0x21ac39c86ed064a 0x209c1e9814104fa 0x19a403b85e30776 0x13b402b80e51272)))) (q (q (q (w 0x183c32682690eae 0x14fc07f86d90ca6 0x9a43ab80e10376 0x138c33b833081c3) (w 0x117c1b683770e72 0x2162070c1bb01c2 0x55c10784d31096 0x38207fc1bb09c2)) (q (w 0x1cc407f87510882 0x3fe0bb88e881c3 0x190c00f83771205 0xf4c1ea85370dca) (w 0x18fc25787d50c9e 0x7e208850b0f02 0xb2c1438a1305f9 0x9a433687568377))) (q (q (w 0x53c10740e181c2 0x155c2ad4269840a 0x117e0af8934864b 0x7763b1876703b9) (w 0x146c27484071431 0x8ae105822a8a7f 0xe722adc0bb041d 0x213c33f439d8a56)) (q (w 0x5e406d87dc8c87 0x59c4d840db8cd2 0xa3401e4665881e 0xc06180871e807b) (w 0xfb2336c31b0591 0x21e233ac2e705d6 0xeec30a467f83ea 0xb9428d87ae8d03)))))) (q (q (q (q (q (w 0x1732341c2e905d6 0x173600a80130016 0x3822a8c55101c1 0x157407045598ab2) (w 0x157e2af80e08abb 0x3822aac55501c1 0xdf407042ff85fe 0xc0e18180e086fb)) (q (w 0x3821cbc39701c1 0xe6c07043998732 0xea61d480e08737 0x382182c30501c1) (w 0xeac0704307860e 0xc2e18580e08757 0x382095c12b01c1 0x494070437b86f6))) (q (q (w 0x48e09180e0824b 0x382096c12d01c1 0xedc07041298252 0xeb61d680e0876f) (w 0x3821d8c3b101c1 0xebc07043b38766 0x3861da80e0875f 0xe7a1bfc3a306fd)) (q (w 0xe8c186439f8746 0xe061d18380861b 0x1582097c3a3025d 0x1cc33443a38746) (w 0x362ab800c876b 0x232210cc4f30431 0x10340b2456189e6 0x1b060a2897282cb)))) (q (q (q (w 0x40a124c4f30491 0x149c12241038a4e 0x1b4e28d8a18848b 0x7a36cc5210f4d) (w 0x8c4061401f8872 0x1b7609583b68187 0xec03d846d0945 0xedc086812d0ddb)) (q (w 0xc142524705875a 0xec404783ac8e3f 0x1c8621f87ae811f 0xb9c17284390d01) (w 0x2ec4b6468185d6 0xa9c150815702b6 0x201c14686c50806 0x1ce628b872e8e63))) (q (q (w 0x1cba3a2c7310816 0x1c9420884050eca 0x1a241d847458e8a 0x193c1a5869d0256) (w 0xbac17284850c5a 0x1cac21c87450e3a 0x1a0c49187328d13 0x1cbc3e187650d76)) (q (w 0x138c39284390d12 0x1212344c72b0e8a 0x1cac17582e5087e 0x4ac05d889c8d77) (w 0xd2c259869d067e 0x18ac2fd87910cea 0x1d1417482e70d76 0x145c397871d09d6))))) (q (q (q (q (w 0x1a24398872b0d12 0xc0c1be83ac8a2f 0x146c4e588988c57 0x1534275842d0e66) (w 0x119c046871d0936 0xdb41bd85cd07ce 0xc1439783ad01c2 0x1a2628b862b0eca)) (q (w 0x11a42a6808d0945 0xeb4070837b0b9a 0x1ccc28b862b060a 0x19d430c86611132) (w 0x13a439284070776 0x1454397408d8d12 0x1732046c08d08d3 0xa341d6883106f6))) (q (q (w 0x137c28b862b060a 0x5dc0d6408d811a 0x19c27589f68a2f 0xac4156806b00d2) (w 0xd9c19646198566 0x1f3c4cf462b86be 0x20c431585cd06fa 0x19d604684df051a)) (q (w 0x237a344c15307c9 0xb9421f8615095e 0x186439882eb05ce 0x19d439587450e72) (w 0x1e431d892c85cf 0x4ac07287b30ece 0x1c741a5869d0176 0x1ccc316839b0c9e)))) (q (q (q (w 0x10e434184850d02 0xb9c39282eb05ca 0xf9a30ac08d0c32 0xedc088837b00f6) (w 0xc1405d812b01be 0x18641a5869c8c33 0x185630a872b011a 0x9ac33ac05305e1)) (q (w 0x1a0e09580de8d03 0xff230ac6150e39 0x17321fec4a3034e 0x11b4233803b0732) (w 0xa84154828907fa 0xff6182808d1226 0x173435dc37d076d 0xa7c01d862b021a))) (q (q (w 0xaa086c08d00aa 0xd7c1b383990f9a 0x11b408682ab0b6e 0xff418284e3011a) (w 0x4342db82aa853f 0x128c28781ef0732 0xc14271808d053e 0x119c3e2408d87fa)) (q (w 0x1cac35c8305011a 0x18543a28415080e 0x23623482e70e4a 0x1cc2086c55d0e5d) (w 0x2304046810d0816 0x1ac03480670822 0x43415982b1055a 0x146c2738721011a)))))))) (q (q (q (q (q (q (q (w 0x15642af87330e56 0xbac172808d021a 0xd1c4fb408d85d2 0xab4035806900ce) (w 0x7be04682b30562 0x1c7214fc5d1041d 0x2112046c08d0692 0xcc428d897106da)) (q (w 0xbac26384e512b2 0x1a7405d84db05d2 0x1fec0f7872f011a 0x11a2046c1ef0e5e) (w 0xd0438e41ef8a12 0x23438c81ef021a 0xd0c4fb410d8a12 0x1ac03482ad0562))) (q (q (w 0x43439782b300ce 0x262a033c08d0e32 0x1532034c4e102ae 0x1ec12b806b8736) (w 0x185c3ea88dc811b 0xc1c09680e0821b 0x173c14c845483df 0x19c30085ff0ba6)) (q (w 0xac61b38368855b 0x202a159c3070545 0x2d415c42e5871a 0x1d434342b982a6) (w 0xba603d826a85cf 0x61e26184cf030d 0xbae11480c90f75 0x6221b4c303076d)))) (q (q (q (w 0x19c3c743fd826e 0x11a6033857688ab 0x1b2261c0670bc9 0x19c2c3406d80ce) (w 0x143e033858a89cb 0x173a2b8c0670ae1 0x19c2b2457780ce 0xad603382b48acb)) (q (w 0x92a2c3c0670f79 0x19c46a424b80ce 0x163e033858e8b17 0xc4a2e6c06712f1) (w 0x19c3c4431380ce 0x179603385e88b9f 0x264a2f4c0670d35 0x19c061461580ce))) (q (q (w 0x185e03388548187 0x181a00fc067003d 0x151a033c37d06f6 0x111c24145478a02) (w 0x120e1be881706f6 0x135a007c467001d 0xe82315c2030a0a 0x256428646878222)) (q (w 0x3e234dc4db0a1b 0x1d1a07cc0eb014a 0x1d3c2f0869d882a 0x24ba35cc2370696) (w 0xdec3284719846e 0x1c64398471d8636 0xd441a587370d72 0x4b409286ec8d73))))) (q (q (q (q (w 0x13844cf46ed8abe 0x1c8618286ec8e33 0x1942392c3470e9d 0x120c418899f0cda) (w 0xd0c3a1828d09be 0x10543b083c70e9e 0x8cc28487350a16 0x22043b587250dc6)) (q (w 0x142439a86e30466 0x194629087ea8907 0x1b8c119892f0905 0x39402985128907) (w 0x1abc09580bb0406 0x19b624187250d72 0x1d8420a8a050ded 0x19b63b0866d0776))) (q (q (w 0x1d0c395c3430e9d 0x1ff2336c66d0e5f 0x37c47683330192 0x1d0c26f828d0176) (w 0x1abc095874f0686 0x19b424187250d72 0x3841af82948cdb 0x18e214ac00f076e)) (q (w 0xedc070835f0e32 0xf1c095855f001e 0x1c0a38cc731060a 0x112431c454f8a9e) (w 0x1dfc4384449888e 0x1cd618580e08e67 0x1cda39cc3050551 0x14fc0e54745868e)))) (q (q (q (w 0x284430683848ea3 0x194c29784a7095e 0xea253c439115e 0x1b52306c125025a) (w 0x13b44dd47558466 0x1d66119850a8eaf 0xb6c1c1476389da 0x20400d81ba85b7)) (q (w 0x79c0d083db091e 0x16bc3ea843b0292 0x283c323863f0c5e 0x1d9e20885e10103) (w 0x142a3b9c5210ead 0x173a040c4110102 0x6c22e7c0eb01da 0x1a8402b80e5041a))) (q (q (w 0x1af4130825f0386 0xe6c10c87428363 0x218c17a80e1070e 0x4ac13581df00ee) (w 0x148420885fd0d42 0xe6c0c380ce8eeb 0x20343f1807d012a 0x1d0c0dd85630a9a)) (q (w 0x1e844ab82cb08a6 0x61e208867910c6 0x36c0e1c1c30d41 0x5140c381df04d6) (w 0x25ec1e98141029a 0x1b5410187db0776 0x194c32d860f0eea 0x6c429080790c9a)))))) (q (q (q (q (q (w 0x1cfc39d84110876 0x25fc39b41878d7a 0x18fc32780788363 0x61e3a281868ac7) (w 0x2fc106893d0439 0x98412f80e301ca 0x1dc1354775847a 0xf6c3a281ba8eff)) (q (w 0x194c02d805f0c1e 0x148403c89a111b6 0x79c0a484110876 0x61e39f873b030e) (w 0x12bc14385c70b99 0xf6c17b82fb0036 0x1f5424781a10fda 0x18bc33082490b5e))) (q (q (w 0x283c31e86470c7e 0x104421d87670bc2 0x92611981e70292 0x119414385d70c4d) (w 0x234c1ed82f70036 0x123c24381a10332 0x18fc31785af0faa 0x1d8c50780810c8e)) (q (w 0x52427684110876 0x6e11988ef03ce 0x1d020c3c1870dd1 0xd720ccc1871246) (w 0x17a42e783710a76 0x1fc00e81031222 0xf6c47384b50966 0xbcc469814305a2)))) (q (q (q (w 0x104c46d88e51342 0x146c21d814903ce 0x6ea00ec65b0216 0x5340f482cb0b12) (w 0x202c1e982bf11be 0x11644c189d50b5a 0x183c3b783bb080a 0x194c32a87910cb6)) (q (w 0x146c37480790c9a 0x1cfc21d81990e86 0x61e0c387410e76 0xb5c07041999232) (w 0x7d41f342f38762 0xdb432886e886e3 0x3841af83710d7a 0x61c182812b076e))) (q (q (w 0x6640d843718e76 0x226c3a0437186e2 0x1a4229dc3710332 0x9ac43381250282) (w 0x61c29d81f50972 0x1d0439d84070776 0x18d229dc7430332 0x14fc39d45ad83ee)) (q (w 0x14ec36a82350e86 0x6643a081870b5a 0x14ee35e83710d42 0x14fe35e81f5030d) (w 0x1d040c3889b0609 0x117a2e3c3710332 0x114c3fa83ef0282 0x171c25284a3085a))))) (q (q (q (q (w 0x13a4285863d0f22 0x1d0439d84070776 0x14fc0c386bd0332 0xec44d812c87df) (w 0x80c459894504b6 0x14fc1f782350daa 0x1d040c386bd0a76 0xfbe1b886a10332)) (q (w 0x1cec0a484410fe9 0x6643a083ef046e 0x1af21b8c3710d42 0x1a9435e43ef8eaa) (w 0x117e11a82370daa 0x264063838d0609 0x165c2d2816f12aa 0x114c23084a30c46))) (q (q (w 0x8642b08103036e 0x196c12289f50472 0x1b6432685bf0216 0x110423f82430fe6) (w 0x118629081fd09da 0x1094213873d0649 0x11ac2ce82d9089e 0x1ba423083258e86)) (q (w 0x6340fa86430daa 0x1d041b8845f0d42 0x118639d81870332 0xf6c1ad82830b0d) (w 0x40c36c85e9048a 0xefc085860f10f6 0x194c32f84b5077a 0x1fcc42188e50c9a)))) (q (q (q (w 0x1d0c11e852109ce 0x49c459826b0dd2 0x80c289807d03f2 0x26ac0a482330daa) (w 0x117c35084610d7a 0x1d040c386790dfa 0x1cec22083710332 0x117e27386d286b7)) (q (w 0x7e409388b30e86 0x61c39d82030a26 0xd6c1b881990e82 0x1b543b986e888c3) (w 0x1d0435e89ab08c2 0x118639d84410332 0x1b5437481cb0649 0x11fc23081f50c86))) (q (q (w 0x1cec0cc8741030e 0x1d040e1835b06e2 0x24643a041878332 0x25fc38c4199919e) (w 0x1a840c389190e6e 0xe5c2a341998332 0xd6e0bb8630864b 0x55c42588e91316)) (q (w 0x70a1b8c3c709c2 0x1d040ab81f50df2 0x1b52230c1871232 0x10b418587570972) (w 0x9ac1f4849d0946 0x103c28d85390256 0x1d040cc84610d7a 0xf2448c81b11232))))))) (q (q (q (q (q (q (w 0x14f20d8c18709c2 0x114c18283ed0b12 0xf7c24e84a50772 0x26fc28e842d088a) (w 0x196c327851b09de 0x1ae431e863f0f22 0x14e40d886a1046e 0x66423086bd081e)) (q (w 0x61c27089190e82 0xf2622488128363 0x1b5428ec2330cc9 0x6244be853b8dd2) (w 0xf7c4c6881309a6 0x38229fc6bd09c2 0x19a43a283998732 0x12644df82370d42))) (q (q (w 0x1ec29f842d0892 0x61c27781b103e2 0x66423086bd081e 0x74a0d8c9190e82) (w 0xff425c853f819a 0x151e0f881f900f6 0x128a29fc2510a7d 0x25fc18584a50d1a)) (q (w 0xff439b853f0076 0x10b438f43fd8a8e 0x4ac3508237137e 0x9ac3a086bd081e) (w 0x13bc48c83fd049e 0x54c31885470a72 0x11840d8818702b6 0x24643a087450332)))) (q (q (q (w 0x66423086bd0a76 0x4aa0d8c9190e82 0xdb41d943fd8e8a 0x6241ce83c888c3) (w 0x61c0fa81f103f2 0x94c28188f70332 0xc0a0c4c1b10e86 0x18e41fe84a1025e)) (q (w 0x116c4ba852b0892 0x140c3a0803b08de 0x9ac12d81871232 0x6c43a1818904a6) (w 0x4bc3a2812c825f 0x1d0c129818904d6 0x4be48c87410362 0x1d0409681271135))) (q (q (w 0x112425041899232 0x11bc00683970756 0x1ba439981250076 0x1d0c0c3818909d2) (w 0x8cc0cc840f0362 0x24643a0812f0daa 0x5cc318425b84ca 0x138422b86691316)) (q (w 0xeac40f430382ae 0x226c092803b001a 0x1af44da81f50606 0x6c43a1818904b6) (w 0x360c389190e82 0x9ac12a82570901 0xf9a0c4c15703ea 0xc2c0f783b7072e))))) (q (q (q (q (w 0x38212dc26b05e2 0xc0e046839b092e 0x1ccc12d839d80f6 0x62435e840f0466) (w 0x6c43a1800d0dd2 0x1d040c3819909d2 0x3609786d51232 0x236a097c5150e81)) (q (w 0x250c31841898a42 0x6c63a2812e8333 0x144c1f880530331 0x8dc10187490d42) (w 0x13843b188810daa 0x66639b84eb082e 0x189c17e806508c9 0x208c2b282b50bda))) (q (q (w 0x193c28f84310dca 0x121c22981990c7e 0x105c0f386fd0726 0x193c03c86e88333) (w 0x6c40c381990c5a 0x10fc097800d0e7e 0x70a0ccc00d0e7e 0x4bc0cc86bd06e2)) (q (w 0x14843744199830e 0x62417a83b684b7 0x1cfc0cc840b0dd2 0x1e020c4c12f001a) (w 0x4ac350823704b6 0x664274840b0312 0x3439f812f087e 0xb6c34486308313)))) (q (q (q (w 0x200426583f113fa 0x1f8c3508785114e 0x8dc10182530a06 0x1e0436a84530e86) (w 0x14843b987a113aa 0x79c0d881890dd2 0x13a4205818709c2 0x3439f843f0332)) (q (w 0x1ac03b4189825e 0x261c1ef406b88f2 0x27f4035826b0752 0x62435e81570f0a) (w 0x340c3819909c2 0x1a8402887748363 0xbc436a81fd0bfa 0x13a420581b104a6))) (q (q (w 0x19342df8521087e 0x62435e86e900f2 0x4bc006873f0332 0x3ec16782fc8363) (w 0x203c08b85f30146 0x91c36a826b0ae2 0x15840ef81e9047a 0x22244ea8711090a)) (q (w 0xdb40d8874308b2 0x196c21f84e90cf2 0x165432c857b0c9a 0x1af437480790caa) (w 0x66420584e10312 0x61c097800d0e7e 0xe1c17a83ac822f 0x61e22c880b090a)))))) (q (q (q (q (q (w 0x6261db812b0385 0xeac135830705e1 0x23c178854c8363 0x12140ef84530362) (w 0x1d0c0c482f5091e 0x10fc2058117030e 0x1654326865b0a42 0x66437480790caa)) (q (w 0x1d14097800d0e7e 0x6ec247408f825e 0x45e2ca878b07b6 0x17d2097c9590ff1) (w 0x83c2698205106e 0x1a40ab84e10176 0x4bc395876c830f 0x4bc0c38742825f))) (q (q (w 0x61e09580e4825f 0x3943a783470255 0x118a0c4c0570176 0x25643fd41998aee) (w 0x6260c4876d0363 0x4be0c4812f1331 0x24e407283b50075 0x1db40c4872e8387)) (q (w 0x25643cc412f825e 0x193c3d186f68313 0x1b9c3b6425b8c7e 0x1abc1a5874e86e3) (w 0xf9a1e4c12f076b 0x256c35743df860a 0xd4c3b643fd825e 0x4be09786af07fa)))) (q (q (q (w 0x4be09783c906e1 0xdc627180110055 0x2bc14289eb0295 0xf2623284888297) (w 0x24c25282e300c5 0x157c095826a80c7 0xb8e39489a88127 0x19a20acc1591095)) (q (w 0xc1424d43fd83da 0x112637683b28863 0x38222dc305076d 0xea231c129060e) (w 0xc7413c4479860e 0x4a4091803a8903 0x36c028883c8247 0x80c289448f8352))) (q (q (w 0x14ee13386f889d7 0xea06dc3fd01b5 0x8860658221107e 0xff603b825f0fa1) (w 0x882247c53b091e 0x88624781790a76 0x20f229fc05701c5 0x36c29d8051034e)) (q (w 0x36c11080e3091e 0x69e17083b681b7 0x3763ee866901b9 0x63406d800513a5) (w 0x1fe414d82968443 0x36c11680570ff6 0x372110c22109fe 0x36a14bc0c90166))))) (q (q (q (q (w 0x55406d42e1829e 0x12fc03b87c0891f 0x1dec334882d1276 0xa5e116829b052e) (w 0x1f0206ec20d01b9 0x83606d813707fa 0xa5c24780050c61 0x37406d420d841a)) (q (w 0x32401682a681bb 0x374116829b02ea 0x19fc4ed40dd81b6 0xa5e0c689b70bee) (w 0x14841bb88690c11 0xa5c30586710882 0x26dc2fb8a090776 0x63424786050622))) (q (q (w 0x8b427480db0282 0x1406e8221041a 0x1442002c05705c2 0x138c46c40db8aa2) (w 0x3b4074858681bb 0x8b602b8738841b 0x1d1a0d3c129034d 0x171214bc0bb0806)) (q (w 0x1b22170c40f0da2 0x56438d42218442 0x21f20acc4d30982 0xff612884b900ee) (w 0x100e282817d11ee 0x27c406e448f8d92 0xa2c214844c81bb 0x263430d83e3027e)))) (q (q (q (w 0x6b44be804f098a 0x255c3af882902b2 0xde0668769006e 0x18b432780790de9) (w 0x1d7c43982f50916 0x87c111861b0f5a 0x33414d803702ea 0x116421f807703be)) (q (w 0x1d0201bc1f50ed2 0x13143f4804f868a 0x33612881590452 0x1d320acc9570ed1) (w 0x68c0ac875f019a 0x77c356803703a6 0xde03b825103ea 0x1d3444383490ab1))) (q (q (w 0x7d445d82510222 0xdc3b6807703da 0x123c11086c90d5a 0xdc0d586c8806f) (w 0x5661a286ac819b 0xdc20d1c74d0442 0xf620d6c31d06da 0x14d4329860f132a)) (q (w 0x1bd42938441035a 0x1d0427189f1063a 0x53c3af83bb0346 0x3340a0815713a6) (w 0x1b2424788bd0eda 0x1db44c18768819b 0xfa20d1c5590abe 0x6b625184a50846)))))))))) (q (q (q (q (q (w 0x254a0e9c98100f1 0x42411441ed92c6 0x42626a84c7063a 0x87e25c82630b59) (w 0x157c111c60d04d5 0x88e2ac822286e3 0x1ab41ecc3490e99 0x88c245c2210853)) (q (w 0x94c01b80cd02f2 0x37402744a58d92 0x5d411086ad0e9a 0x18a06ec6c9019a) (w 0x9ac3b484b90616 0x5543af81a31306 0x3740a081a502ae 0x12943b6848b0c1a))) (q (q (w 0x123c01b80cd02f2 0x7f430b40378d92 0x33602f805b00c7 0xdc417885450e69) (w 0x3762af846f0c1a 0x194c2de860f0039 0x764a9864d0cb2 0xc14398829b1365)) (q (w 0x2ec42f85d082ab 0x138c101859b041e 0x88a0bac31d098e 0x157c38f41a380ee) (w 0x5f60be83fc834b 0x1ea20ffc1ff0629 0xe52110c4ed081e 0x169423442ad855a)))) (q (q (q (w 0xff618280e0862b 0x67a00cc019033d 0x1f5448a419f8b5e 0x10e4208863f0f02) (w 0x1c8422d448b9422 0xedc1cd8478891f 0x1efa23cc60d0762 0x2f419944a5851a)) (q (w 0xcb2147c4e3051e 0x14c0e1451186fa 0xc7406941c38176 0xde01b86e08a77) (w 0x20920a8c15108a1 0x92400d455183d2 0x9260e4816c8037 0x24020e6c1cd1389))) (q (q (w 0x9fc18943898712 0xe9c07d43138776 0x15960f7883a874f 0x11a2125c5670495) (w 0xbd443044698ba6 0xe6c0d1458783be 0xdce1b9852e8347 0x166e385842307f1)) (q (w 0x16760fe82431041 0x3822d6c63d0ec5 0x156413541238246 0x15641ce45c78256) (w 0x173621f8486873b 0x275a0c5c7c10315 0x2cc2c245d183ce 0xaa41868127131e))))) (q (q (q (q (w 0x2ce43280570512 0x16164c7899b0b09 0xa2c154830d024e 0x9ea2ebc86500ae) (w 0x248c3af427b879e 0x104c2ab87688bd3 0x132c0ee89230bd2 0x57c20987690da2)) (q (w 0x77649181670bd2 0x2172288c5110d6d 0xb7c35b45e9939a 0x137c252871d08f2) (w 0x11c41ec804f0ab2 0x14041e383fb08ee 0x57c0ee81670e9a 0x14ac1cb8564809f))) (q (q (w 0xe6c3d945658ab2 0x1adc17f84c901c2 0x14042ac84790aca 0x11e623b866908e2) (w 0xffc1a088070e81 0x13c35684790e9a 0x57c0ee83c707f6 0x1132027c1670a02)) (q (w 0x4c13b43ff8576 0x1eda13bc0150016 0x13e0ee804f09b2 0x3a0eec1670e61) (w 0x27ec4cf4479860a 0x1da42af84790d6e 0x37a23cc3c707a2 0x4ac05883af0d0e)))) (q (q (w 0xb7c4de83450d5a 0xa2c27087bf07c6 0x15021d7c3c705fe 0x196c1c8833f042a) (w 0x1934030805b0bf6 0xcc1bb8a150b76 0xce428d831109e6 0x1c4c37a843f1012)) (w 0xebc35b841b0eda 0x7743a084790e9a 0x6440c7816702c6 0x163809e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(2,12282306713),(3,125355601207443),(5,128657491853445),(6,140753663328340),(7,9445818462457472614502),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(12,402938189412703410889309539583886086045712),(13,36574175462412936437637126),(14,38387564191824984863481862),(15,4464643552722926714936),(16,130868728892618215167950853),(17,1031441425945133208),(20,2039910),(21,1098999269653364898),(22,108312969625746),(26,13208400238713586335751),(27,136347495350312),(28,819752450236145826),(29,11678236816),(30,1031449123533037700),(33,89464680084048367610699781),(34,1188963496839159812),(35,959354691828981893),(36,761199607497760901),(39,9408379967275207565351),(44,756688309946753156),(49,6368991072266166685358398306828292),(51,8634071639123921993782),(52,125905424031891),(53,5192928280499046281356188756795488),(54,1823983139865886726),(55,122607426191521),(59,11879653534),(60,25502294075),(61,16174686366),(64,299617156988159735089160716329),(70,9445881516151394410592),(71,17181605972),(72,1121480427371659326),(73,1085471975613341792),(77,130869245464505973024653331),(79,9224371956933029175443),(83,15237393443291700338707),(89,72543408381665943871496289),(96,93696104703966974746763283),(97,421969742433686649593598532539770254524420),(99,10256777031044749778962),(102,777464730501241050458788831238),(103,86871620378770),(104,100066162573463),(105,100066162565266),(109,1148554810687914080),(110,1148550412171083872),(112,1153043564357484640),(124,10478164997470484111379),(127,761198507919089766),(128,15237582615369187237914),(129,115464000900497403604779039),(130,51513223638715148482154902050486550546),(132,7859263339387531042968),(133,3383611),(134,197369250226217),(139,578498801301793609075912462252512865550340),(140,10478164997470417002516),(141,10478164978777981067276),(145,9445732879217454162016),(146,10805829728),(148,88520954880096),(149,10805780576),(150,10805715040),(151,17047036030),(152,207264921985065),(153,10847144907794861588519),(154,124825206662251983023669283),(156,1107989974220054691),(157,4501550551669697994808),(158,75566940623001156505100451),(159,8449410519962276364451),(161,13134568226422339739683),(165,881516070503235680685217095685),(168,125908376952995),(170,132506520821856),(172,1116976278525370453),(177,5030604624134491829810543555059751),(178,108203214796074094030086185),(181,108203030288100962167349295),(182,10846928735012546469922),(183,10847144907794660253730),(184,10847144912193109418018),(186,1126017018992451753),(187,92919941062758),(189,96218610196582),(190,105015642759270),(192,96218475946086),(193,100616522457190),(194,100617059360870),(195,84122572750944),(196,17181909118),(197,55012618830098828314607719),(204,311994743918519654298616873006),(207,1072092648196399049223698694152),(209,9408843884774057910368),(210,132506990280800),(211,77378927093597383773266016),(214,77380624486807583858229351),(216,16711852158),(221,3542153209055784599556),(225,117109666554001),(229,314473344117060027559140851767),(230,108203214755541699262930991),(233,572019281995743291),(234,77380624486822979906961511),(240,11068532865424234455076),(246,572019281996062758),(247,140752387711072),(249,11342741649),(255,124826092412243085223190547),(262,262466260354309251631188934662),(267,136903425654868),(268,1720444882952609847),(271,9372031461970291269735),(272,108203325463027739284398121),(273,1148522370396700768),(274,25502408801),(277,1107986124788408467),(278,1085476373190090848),(279,855784545454309478),(290,115464000900497403604779055),(292,10846969271807239315490),(293,2576029446791558767948389159059460),(301,207274988519509),(308,134151761322132),(311,13208400242012188368963),(312,15237830327094399754299),(314,108312768168068),(315,128657491853511),(316,116009349562500),(317,124804368728166),(323,1459212463857246212),(327,14295908485),(329,1053968221517553861),(330,5192893614852441119117472892190806),(331,959350840115363926),(332,21878194247),(333,1630311),(335,75566940622994007532011682),(338,114362498195589),(342,3991994022591623291395030579854962729551413278),(344,9076897086833958805682),(345,891820488090779744),(346,1824016129241743426),(347,111225344864159679268397065),(348,8449568165190620586116),(350,9445881521099734130790),(351,128453054316015210740858939),(352,25502294113),(353,120407396073604),(354,129203489095812),(356,9003065071243976417484),(360,107605466460576114031329316),(361,128452353245149422426816524),(362,1098999270056042644),(364,1153054011731583152),(365,121510666338501),(368,77077433733635004814925865),(369,69825498636350),(370,115457101795693092269727831),(371,131953274978463),(372,1153054008509989022),(373,5030646705635671413984887353311334),(374,16711852134),(375,117109331067033),(376,17114325136),(377,1153043564156158048),(382,1513262256791060496),(383,14027432032),(384,9445881516151260422246),(385,77380661380278686766588000),(386,16174948448),(387,14026940512),(389,132505178087520),(390,1080978823225409633),(393,3991987215448883090003042157713701515154210820),(394,1328587180855132166),(396,14647120165776485146642),(400,119860996235410),(402,77380661420846271743967328),(407,120960574849172),(411,1098995420221563028),(429,64079304191253671066779732),(430,124826092304153396034289690),(436,9445818454209524400224),(439,118779396932022974044848134),(440,1085471975613513824),(441,1711434935858634837),(445,121510733455456),(446,121510330736736),(447,14832795745),(448,121510666272865),(450,107598567396306946577735716),(452,14093884494345342296155),(457,1657386792259289129),(458,12913153249393756520478),(459,140202699612256),(460,9445719368417632575584),(461,140202699120736),(462,1148550408010203232),(463,122610177523809),(464,139652943790238),(465,1157564758855909473),(466,943348697831747054072993980513),(467,10478187535263856754700),(468,122610378874976),(469,122609573568608),(470,1153043565163184224),(472,1153043565162791008),(473,9445732885816805687392),(474,139648178307193),(475,1153042464845856864),(482,2150187987981889525463080228667396),(483,15369789542),(484,500956458844291995273170048441107347800110),(485,125909316288644),(486,9408938485107660308582),(487,15235047526),(491,117108324352147),(492,136347495702553),(495,9445818454760152760416),(496,1117022465329086584),(499,9445818454760153022640),(500,1144045712696664167),(503,7822239234752128909369),(504,1099004215441956997),(506,131404995551334),(507,135803042062438),(508,1108016365385072742),(509,1108016365384810598),(510,1153054010657472608),(511,131957302051035),(512,117111948624005),(513,12282306662),(528,37726371512884956802973384372658518878577282498566),(532,136349643374689),(535,13134590746069945851940),(536,1153054011731837024),(545,2150143414885813493418787967614980),(548,77380144785899872699859040),(549,16108069092),(552,125908376912035),(554,47189459995473967980527260616219557894),(555,1031421083033739397),(557,1153054010523254880),(559,572023680109682744),(560,9445732879216514170973),(561,1153043560666374240),(562,13503584176538450182190),(563,132507192090726),(564,1472702368930988038),(565,140203907735654),(566,132507191599206),(568,140203773485158),(569,131407411535974),(571,140203772993638),(573,1144046262788374702),(574,1144045712696524903),(576,117112149655684),(577,13873095557798949756969),(581,4464643552722926731320),(583,1153054010522779744),(594,1099008066820153446),(595,36574175462417334551257124),(597,13208364209366676987945),(598,14094726672422590177311),(603,15532708014095745040434),(604,12819292304),(605,138003474981012),(607,89070240858244),(609,1783483732595408962),(612,14832738440),(626,1765436344710070278),(629,100615582777446),(634,16643973223),(638,16712130662),(640,17114783846),(642,16577388646),(643,1144050661371330663),(646,140754200461438),(647,1805968741356404742),(648,5030641767174989717967195681521760),(649,824256598612508774),(650,2097401),(651,761198507918950502),(654,4686017986905946644521),(655,3113051),(658,14093884494344469831742),(662,76775866442589394179342468),(669,959382731321753751),(671,92919471218838),(675,72844532937341889567416423),(678,1153061708313116862),(679,314473646680628388737266991160),(680,13577312604388730871825),(682,141304358903904),(684,17249067104),(685,1098995419013480601),(686,17249017952),(687,17248952416),(688,1720444884026351671),(689,25300967483),(691,14499438098204019703812),(692,119988322720105807885680644),(693,14647012050793696116740),(694,129659803073003585993244677),(695,15089733908562725355524),(696,1841997538375368710),(697,127241951433774327643832325),(698,3481897),(699,1769972933713297474),(700,127242468005662085500534803),(701,3547421),(702,15237960931483593752626),(704,3252489),(705,2760969),(706,6715376039138501468296),(707,7711536222074292731996),(708,4685950429615417294919),(709,14610105065593773359110),(710,14757800630218742456338),(711,487303957775044286251988678975066149617670),(712,128452869835063674763231274),(713,15385134061506068627506),(714,3481969),(715,3252503),(716,3350807),(717,76775866424607435558273126),(718,1414200105942573098),(720,3416379),(722,3252519),(724,135801967935590),(726,1855549573909897257),(727,3547433),(728,3219755),(731,128657491927237),(733,549498531388620812),(734,3547437),(735,3383607),(737,3449143),(738,1080989263015518249),(739,1148522370396528736),(741,3350847),(742,1657386792662138928),(743,262466260354309245034119086084),(744,572019282063188009),(745,3252551),(746,3252549),(747,72543998677476302577148001),(748,135804451725508),(750,3252585),(752,1693423287000694840),(753,792729753027289190),(754,224307687669826),(755,3318097),(756,93696178630558707532357657),(757,25703620705),(760,756693807639068712),(763,1026909785281298532),(764,3449173),(765,3383639),(766,4501550548920650096665),(770,89070240825430),(771,1053962173263822902),(774,11678261344),(775,3449189),(776,3121509),(778,2048763550285893000700360017477638),(779,6368991072266166685355649527758852),(780,9445818455859328655456),(781,1116981777828708472),(782,959355791273533464),(783,15237542083521692524599),(786,16712130759),(789,9224471039422762508390),(792,954852191243370580),(793,136900540301369),(795,2576128492272046993798200480104454),(796,1053962173800874068),(797,138003005153428),(800,3449209),(804,9445818464105330507885),(805,9003078578194030895252),(807,3416445),(813,3383679),(814,208923115077717),(820,11678261401),(822,1693493106324742185),(825,120960574849177),(826,140200551587977),(827,117112149713044),(829,11437553315291949621286),(831,132502493905049),(832,9445881480412031819913),(833,84122707066976),(840,1085468126852972702),(841,36876702141798912956866616),(845,140754200207486),(846,1026887242541088809),(847,1107986125325230224),(850,132503433453670),(852,1080989263015518311),(859,1117021365079736440),(860,1693493105988542489),(861,9445692346822888259680),(864,124825317383255969558241315),(866,125908376911974),(872,1148550411298586726),(876,486422848576307226),(878,1153042464845799520),(883,16711139424),(886,1085481870210941024),(888,77078245471463234409357414),(890,983098),(892,96768365985945),(893,1351139264590807057),(895,314473646385435442063478226985),(897,14093884496544566927422),(898,9445818454209725251680),(899,14093884496543493054526),(902,1099008066820259973),(906,1099008066819752038),(907,14093884482798926389303),(909,1116993324915392632),(911,1153054011597127776),(912,132501956509792),(913,1153054010590838929),(914,139646433435745),(915,75566940623002805772632227),(918,109413689352324),(920,15369674854),(930,116556353511508),(932,130854165962854),(936,38387859389289001570992183),(937,1099008066820087910),(939,4501550548920650096681),(940,13872496543862660456489),(941,16711983206),(945,1693419987324559401),(946,140754200207462),(951,17181909094),(952,9076622335366153789543),(953,4464598511776032022569),(955,10201538657),(956,1080989266169634919),(958,25300926556),(959,1153025969554194590),(961,25502253115),(962,15772393684),(963,1067478470845169868),(968,3383655),(969,4058770141607484645417),(970,1400686012485402680),(971,17114800341),(972,17181909238),(973,108863933407334),(974,7261870194180952373614738944606230),(976,4501514521223411597360),(977,25502064699),(978,1098999269652897939),(981,135252682399894),(984,7261870194180952373618037546737705),(985,95668116070537),(986,140754200461414),(988,13577312605488242532399),(991,1099008066820014182),(995,125905424138393),(996,756693258352721960),(997,73753182891128349166551142),(1002,3416421),(1003,572019281996062761),(1006,100617059377302),(1008,1099003118413848678),(1010,86871620378773),(1012,125909249728676),(1013,549495786166779945),(1015,25502122043),(1016,1098995420221309075),(1017,25502408805),(1018,4464598511229094789156),(1020,16712122597),(1021,16712122581),(1022,125908242702482),(1023,8854977648914158043160),(1024,9408947463717465038995),(1025,1053967671761666148),(1026,1053962173263577112),(1027,125908377198694),(1028,572016532612669495),(1029,14093884496544566927454),(1032,1053962173263708200),(1033,15839568035),(1034,111225861386506744800010320),(1035,129757741859029),(1036,860284297596444808),(1037,11437553315291949621270),(1040,11585127269531094761514),(1043,13134626775416653520932),(1045,9150670558377631498360),(1047,1098995421160874117),(1049,117108727029910),(1050,619044377583589446393013756006),(1052,7748489590409190531459192141561958),(1056,267426182051991750787713015844),(1057,229255154540585),(1059,93695551328666912121307177),(1060,15385071003414905454628),(1061,1099004218327728261),(1062,93696104717478324525719593),(1064,140204578537635),(1065,13134568226422474448964),(1067,1116985627394588792),(1069,208915397484645),(1070,93694961032856553415655449),(1072,4169450606598893994032),(1073,4501514520123631337520),(1074,108864805871769),(1075,572014334059495460),(1076,3984965149814021316644),(1077,117111143039124),(1079,572012684523528254),(1080,25502163003),(1085,1720444884563509310),(1088,13872496543863264444457),(1090,16107995245),(1091,633902377990552192321987133609),(1092,14093884494345543311407),(1093,116559507628072),(1094,14832738502),(1096,12214804599),(1097,824246703007883400),(1098,12544673261168878067794),(1099,1116981778298609784),(1104,25502408796),(1106,92919471218836),(1109,10201538645),(1110,1080981019430133872),(1111,127243907135467845337817124),(1114,89464680084048367610806280),(1115,92919806705750),(1116,1080992568060772464),(1119,14462751817976563679278),(1121,37726371519691933470824745679074433960165406457860),(1123,115457101795695841719967806),(1125,116558434082840),(1127,14228070425),(1128,14228324473),(1129,1603340298196131881),(1131,136351455412344),(1132,134152700854420),(1133,549501283926147113),(1134,195719982784553),(1135,4501514521223411597392),(1136,14093884496544365551703),(1137,549501283859210276),(1138,549496335922642985),(1139,4685981961960507113520),(1142,125908376912020),(1145,93696436957031684236566569),(1147,135252682399910),(1148,14056968488198980911154),(1149,12214820918),(1150,125908377288852),(1151,13577312605488242532400),(1154,6715335505642343555208),(1155,13134969048988400787554),(1156,117111143039129),(1157,23958749276),(1159,1098995421161226333),(1164,2040049),(1169,2089209),(1170,15906668763),(1172,25503236188),(1180,87421443276936),(1183,572023680378142776),(1184,87971199107205),(1186,1148518522240229545),(1187,1153054011731345553),(1188,604179122219459156237796302949),(1189,83569393967128),(1194,11437553315291882373142),(1195,572019281996062768),(1196,16712130686),(1199,136904499298329),(1200,141303955193942),(1202,16711852215),(1204,1157562007659872340),(1205,141303955193952),(1211,13134590746619634556964),(1215,136353669718103),(1218,1603372184637333605),(1220,1157560356446814358),(1221,134151425695891),(1222,135805525598372),(1224,7221142000137945274094679464124514),(1227,125731495252644226545369113),(1228,1121521665769283737),(1230,139652943814814),(1231,1099010815599329485),(1232,549494683097964556),(1234,13134590742770135408645),(1236,1720444883154165822),(1237,9150611997834485768276),(1238,9150666049826107293801),(1239,2580791),(1246,1117018612743422072),(1248,13872496543862459138089),(1249,69826572509225),(1251,761199056936648728),(1252,1080956830375624816),(1255,49186790657683288132431426656669925380),(1256,572023680042573860),(1258,4685981960860727042096),(1259,572019282063188016),(1260,1080989815724458096),(1261,881485849756110304603473240165),(1262,6752292045284057473172),(1264,824255500174786723),(1266,1603340847951945795),(1267,7674737355153210589337),(1268,855784546259722390),(1270,9150341748867803717656),(1272,1117009816449097848),(1273,9150616501983667986552),(1274,1414200106143932451),(1277,16442654820),(1279,1693419987928932408),(1285,92367097233433),(1290,25502294108),(1291,209463878131753),(1296,122610379292876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395781,get4 s2395781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d040eec3410e99 0xe0219cc163042b 0x12044f883350c96 0xf1c3f4815302b6) (w 0x59c26f84a5051a 0x7020b1c1630672 0x42c2de8335819a 0x14dc19cc64d0cb2)) (q (w 0x177420c43918486 0x10dc1d7c4450986 0x1d3220cc3750722 0x1bd220dc65b0e2e) (w 0x6440c780330832 0xd540b383d10e26 0x11fc027876d02c6 0x1d0432e88128833))) (q (q (w 0x4ac06f80bb112e 0x1d3405f80c50d5a 0x90c38980cc886f 0x11e41d781c088f3) (w 0x17042d08821036e 0xcc2dc84371036 0x1c4c0c8818f0326 0x58c1aa816707a2)) (q (w 0x7f420c847f0a36 0xebe027876d0486 0x16fc40d851b086d 0x1db420c8193075e) (w 0x28c05043af809e 0x26f40108207063e 0x1efc38a856f04fa 0x11e40e0842d0bca)))) (q (q (q (w 0x138411d80e70132 0x42c2de881b017e 0xebc32686590b7e 0x58401981fd0486) (w 0x6540c8818f0326 0x58c1aa81670e26 0x1bd4027876d0a36 0xddc1c886f48043)) (q (w 0x113440b87410e26 0xb1c0108769087e 0xcc1e381630576 0x1db40c8818f02ce) (w 0x110429a4021809e 0x110419c80998a36 0x63c01986f50486 0x13c3b687130322))) (q (q (w 0x2861b680210ebe 0x8ea073c4670d6d 0x7f4121881b135e 0xd2424741618a36) (w 0xc1436e41638e9a 0x64c1ba83908327 0x1bd422081630d5a 0x58e3af876d0e26)) (q (w 0x1fcc37a841b0c99 0xce6121886e832b 0x2840b181950abd 0x63c0c884130ed2) (w 0x1db4010875f0066 0x59c0148167009e 0x13e2ae85148043 0x28639d83410e8d))))) (q (q (q (q (w 0x25ac0b1c3410e95 0xebe403802286ab 0x10660b387310e6d 0x106220dc1f9093d) (w 0x8434e802106a2 0x10de1a6812a8833 0xd342af83050529 0xa5c4cf8737086e)) (q (w 0x105420c86a309c2 0x8420b874b078e 0xa56010869d02ce 0x64c14bc35f01c1) (w 0xa5220cc3050dda 0x1cc400680210686 0xd1c2af443782ce 0x10de0108295086e))) (q (q (w 0x1cc423cc3430e7d 0xa5420b843702ce 0x155c15e44378042 0x1b4426582bd8a02) (w 0x10dc2e2816702be 0x157c22d449f8042 0xe4437744c3868e 0x200c233849b085a)) (q (w 0xd0c4d5837d06f6 0x157c37684c306da 0x127c3b08347060a 0xa5421b85c50e12) (w 0x6440108509082a 0x59c019818d031e 0x18dc2c481648043 0xe341c7858f0782)))) (q (q (q (w 0x103422c82fb05ee 0x143c2cf811e82cb 0x48e1828122823f 0x63e18480530555) (w 0x212a14ac4fd0e99 0x87c0be43c182b6 0x5c60b889ce82fb 0x12aa10fc1e711fd)) (q (w 0x554350410d821a 0x10de08686a71156 0x1e741f9833d0d45 0x220431e85bf0f22) (w 0x8cc27684370d56 0x10de3bb8167081e 0xa640ce836f0bb5 0xfcc01883c301ae))) (q (q (w 0x3043ce826f0442 0x191c2df87910b5e 0x103c11984ed0c7a 0x13b4285843702ce) (w 0x10dc1a5840f0466 0x8cc27687948063 0x103c2d640d7881e 0x21ac3fe8332833b)) (q (w 0xa341b7c4df0176 0x12ac1a687470e6e 0x177c2cc8105012a 0xc406a83f30532) (w 0xd1c11084b509da 0x8cc207819d0f22 0xf206bc0d702ce 0xf626f84d1105e)))))) (q (q (q (q (q (w 0x1bac28e83030e9d 0x8f4095826b00f6 0x16fc11987910f62 0x103c01880d70b5a) (w 0x4163a580d70abe 0x9ac05d8675030d 0x120c1a1839d001a 0x8443c8863d0bc2)) (q (w 0x4ac2af8233081e 0x14d2006c0d70062 0x157c1ce80dd0c92 0x22843b040dd860a) (w 0xcf43ce40dd81ba 0xdb406e864d0b7e 0x12ac1f984af0326 0x59c082800d0442))) (q (q (w 0x4ac2768233081e 0x3606b855f0062 0x36006810d0eb9 0x23b447e831d13b1) (w 0x37601884790176 0x384150835f05b5 0x157c182819302aa 0x37414d810d8256)) (q (w 0x3401880d7020a 0x3760f582b6801b 0x6617e85830031 0x142a082c1e70019) (w 0x8cc27685750c8a 0xb3400c419d881e 0x6606e8487091a 0x6206ec40f0ec5)))) (q (q (q (w 0x41406e86450b2a 0x3540b3840f0466 0x67400680d70062 0x103c119819d116a) (w 0x88a006c00d02ce 0x6603a825705ce 0xc6071809d01c9 0x14cc20e83790331)) (q (w 0x1e4290851f0a62 0x19ec426863f0c9e 0x18f413881670b7e 0x8cc00682110a42) (w 0x13b4285809d89da 0xb206bc233081e 0x148c46340dd82a6 0xa640b683f281c7))) (q (q (w 0xcca082c5d30b4a 0x1435f416d84ea 0x67602b81a88333 0x170c33089a9009d) (w 0x21720f5c2430e96 0x1ffc04881eb0c66 0x7f43a585090486 0x1b7a048c2170362)) (q (w 0x1bd410b809112ca 0x24628a83550a12 0x94c4a281a3110d 0x2441a887688347) (w 0x1cfc36f80050d56 0x68e2ac81a28363 0x171c1d8878500d5 0x4ac2ac81ef05e2))))) (q (q (q (q (w 0x1ac1cd80d280d7 0x4ac02b853f0062 0x1cfc3a583450d56 0x1cfc1a681b10422) (w 0x1da2035c0910ed2 0x7ae39f8091069a 0x85e04884790ed1 0x111407d808705a5)) (q (w 0x5a42b580af0502 0x143c063805d12aa 0x17fc30185970aee 0x3ac07683950c02) (w 0x15842a08351083e 0x167411d8103048a 0x16fc085865b0af6 0x1e8c32686590caa))) (q (q (w 0x1cfc387868b06ee 0x7f4048876909da 0x1ac3b582430a4e 0x17610b86f30362) (w 0x90c02e82e30e95 0x1bcc0d8806b0ed6 0x1ae09588a480bb 0x2dc4e480ff002d)) (q (w 0x7ac02e806b0162 0x1741a886aa80bb 0x17604887690e7e 0x170407b864f1141) (w 0x1d2a043c81b02c2 0x2fc34186ab018a 0x21e05186f3010e 0x1aaa057c15711d9)))) (q (q (q (w 0x28c043823500d6 0x172035c0910ed2 0x11444564087815e 0x21e02e8157010e) (w 0x81c00bc28f002d 0x17427182690cee 0x3ec042811e815f 0xe440818245046a)) (q (w 0x90c03581cb019a 0x183c41383cd0ed6 0x194c085865b0af6 0x16dc29a864d0cb2) (w 0xac199836d06f6 0x7f4276870f0d16 0x1bcc29080910ed2 0x19dc04388850eba))) (q (q (w 0x2bc107814104d2 0x1d2a035c05d09c6 0x2ec35580858696 0x174048876900d6) (w 0x244042876880d7 0x1b7c00286ab010f 0x5c02e406b80d6 0x5e102820709aa)) (q (w 0xbbc33482650bc5 0x1d744428827015f 0x2ec107814102ae 0x194c30780870d56) (w 0x2443b484e310e2 0x5c035805d0de6 0x1cfc1a1874a802f 0x1ae027876880bb))))))) (q (q (q (q (q (q (w 0x1cfc0b1808780ba 0x31e003898a8123 0x3de16e82df0659 0x164c29a830f121d) (w 0x10e448381fd0a42 0x58632787d50776 0x14b20b1c0bb0c39 0xc4a05ac0bd016a)) (q (w 0x5c36340bd850a 0x6b60d6826a82d3 0x6ba04bc0970b19 0x15c42f2418b8316) (w 0x52422088488363 0x216c30883848397 0x13ec06d41eb8872 0x81e2af819281b7))) (q (q (w 0x12e05b804b01c9 0xae210bc4e71111 0x1cc0e1415b82b6 0x88618e87fc8387) (w 0x88e26f88d90666 0x137c05d87f106dd 0x8143934265851a 0xa0628d82e484e3)) (q (w 0xa212dc25b0cd9 0xade09786cb11ba 0x183c15b87f90ec1 0x1dac4ac82c10ca6) (w 0x15743cc42b79232 0xade3b68959056e 0x1d8420a81310cd9 0x4c615b812f0d96)))) (q (q (q (w 0x1ff215cc725056d 0x2ec38a83310f4a 0x1fbc3a1842d06da 0x13843d1809d0f06) (w 0x19b431f864f0262 0x1bdc15b812f0d96 0x236406480dc813b 0x1d0c05d86830446)) (q (w 0x1b2c04e86e304b6 0x4c427082b7025e 0x27615b83b50572 0x146c1ba83a50a5d) (w 0xa6c05940dd8872 0x2ce17680051232 0x1e442ca81650919 0x1164277864d0caa))) (q (q (w 0x594242412f881a 0x193432a87910b2a 0x1c0421f83750a6e 0x103422c84ef0cfa) (w 0x17ac40541318eb6 0x1afc3a3875b0262 0xa2098c51b12c2 0x274326865b0502)) (q (w 0x5961ba843f0a6e 0xa84153808b0619 0xf440b84c701ee 0xa3426d89190ff2) (w 0x5943ae875b0536 0x2464059809d0262 0x27406e8028807b 0x1fac014408b807a))))) (q (q (q (q (w 0xdd401e808b02d2 0xf648c809d0a36 0x1b5422c85eb0ac1 0xb02045c0050052) (w 0x1cec3ad86ff025e 0x22c35e81e7003a 0x1bf433c851b087e 0x1bd404e803d12d2)) (q (w 0x38201ec5150a12 0x13a045c3b7133a 0x2464048403d807a 0x37619180908167) (w 0x2ca028c0510b09 0x4bc37f41318646 0x79c28d843f06e6 0x1a1438486c3025f))) (q (q (w 0xa409883231332 0xfc0a0819a82cb 0x1c0433e812e8447 0x18942eb83411116) (w 0xa40b287f909fe 0xf409883231232 0x1082097c04f013a 0xe2424381bd071e)) (q (w 0x1c0c01a826f039a 0x11644bb88151016 0xa43bc84ef0776 0x196c30785951332) (w 0x193432986550f22 0xc8c48c851b06e6 0x274027843b07a2 0xf2097c12f007a)))) (q (q (q (w 0xf648c812f01ba 0xf206ec3250139 0xd1435f412f9246 0x4c6364812f0d2a) (w 0x1afa06dc0db0079 0x3a40d841658686 0x8ec29a81b301da 0x14842e486530472)) (q (w 0x4c60b281308363 0x1a020b2c07b0125 0x2ec3e480e5073a 0xd1c2ab8a0b0d2a) (w 0x214a0e6c1310d7a 0x1b0c13e8441080e 0x138c05d82650666 0x7360e686be84b7))) (q (q (w 0x236405d8a0b0d29 0x101c1dd88670282 0x1af427181550d86 0xa060e6809d0262) (w 0x1a54307830f04b5 0xeec2fe8653096e 0x1af422087f3080e 0x27427385210262)) (q (w 0xade35981fd039a 0x1ac415b81550d85 0xa0609886bd0502 0xadc34a82650d85) (w 0xade09886bd06a6 0xd1c1a981990d29 0x66614082b70d62 0x1324140c3810609)))))) (q (q (q (q (q (w 0x94197831b0556 0x1c0ae802d051e 0x196c41c80b511b2 0x138c36187f30c9a) (w 0x1acc29081310d7a 0x80c0e6809d09ce 0xeba05ac1990a0a 0x1c84070415d84ca)) (q (w 0x1afc1a3855f060a 0x90c32d887b070e 0x2d43f986b10c9a 0x1af40cc815d0d86) (w 0x27427386b30262 0x4ec39840b5839a 0x1af41328695046a 0x1acc21f85210262))) (q (q (w 0x218209dc0b502d2 0x1b41bc82f903d2 0x3b42d185a70aee 0x1b644fa80e302de) (w 0x85c121810312aa 0x16fc21f86670d6a 0x1e4326865b0216 0x62081c1fd09da)) (q (w 0x6629d86bf068e 0xa2410288510de1 0x6414783330be2 0x2ec05f8103013a) (w 0x10442fe8695018e 0x1b0c21f86b30a42 0x1ac409d80b502d2 0x6609886bd09c6)))) (q (q (q (w 0x6434183470d7d 0x10442fe86950176 0x1acc290813b0d86 0x2d40b4843f0d62) (w 0x96a00cc1310d7a 0x1a5400c83bb0afa 0x4ec36184110bfa 0x1af435884ed03fa)) (q (w 0x193421f85210262 0x1acc03c86530c1e 0x1b0a00cc0b502d2 0x2ec13288d9130a) (w 0x40e271834b0d2a 0x4ee10181c30a25 0x40c09d834b0d29 0x4c435e80190d7e))) (q (q (w 0x1acc03c86530c1e 0x1d9200cc0b502d2 0x90c1c681d30aba 0xc5205ac43f1012) (w 0x9240e481e9048e 0x255c0a280b503a6 0x8c36188e303da 0xa429086670536)) (q (w 0x27435f891902d2 0x1af437a812f1246 0x6600c86c90262 0x8e411d81b30419) (w 0xef421a83d4816b 0x101c20786c28207 0x128c1fa81ae8263 0x666182822d00ae))))) (q (q (q (q (w 0x8ba0d7c34b0dad 0x1a4a008c011019e 0x41c15641c98822 0x2284137843d06ae) (w 0x153c22c893f1016 0x73620584e90a36 0x1afc36b82030345 0xd2c1a98237046a)) (q (w 0x68c2b189fe8347 0x68e1a5847f0dd6 0x41c17e82af0729 0x202c38185ef0c02) (w 0x19343c8865b020a 0x237c29881e903c6 0x116428d843f13aa 0x193c0e641058422))) (q (q (w 0x18f431f87910cb6 0x8d436b41cd93fe 0xd2c1a981cd0696 0xa640838468839b) (w 0x196c1f6880b0e06 0x193400083c30f22 0x14c408281e903c6 0x116421f85d113aa)) (q (w 0x620584e90a36 0x4082c1a30139 0x412000c34b06a6 0x18e2000c001039a) (w 0x4161d682ff0592 0x144c01384c1066d 0x9e05c804701ca 0x1054023c3470e8d)))) (q (q (q (w 0x1ae430c86a68173 0xdb445086530c82 0x1c842af845b01c2 0x41e04e875d060a) (w 0x1d1a0d1c3450d4d 0x41c4d581cd8686 0x103c284818d0172 0x43205cc417082a)) (q (w 0x13844cf841904ee 0x157c182800f078e 0x2e420788d1020f 0x106a086c41700ba) (w 0xd343a241e38612 0x85e0648988841b 0x2e40ae820d0219 0x1de205cc18d081e))) (q (q (w 0x1fec31284fd0046 0x4360c68919007a 0x1fa426389f311f9 0x434204875f098a) (w 0x90c19a422d8172 0x196437a810b0b7a 0x11040a485350c9a 0xdec28d83e703be)) (q (w 0x1c84182845b06da 0x1a3c389809d0abe 0x91e19c86f4845f 0x1d7c2d486e1052a) (w 0x1d7c2098769045e 0x8b42d486e10e62 0x8b605c810d013a 0x9261e383c111ad)))))))) (q (q (q (q (q (q (q (w 0x137c124822109ad 0x1d7c11686c5078e 0x43405c87690826 0x1adc0ad864a8443) (w 0x133421383ff09be 0x137c36284a50442 0x2e43b484130ebe 0x2e41ec415b821a)) (q (w 0x43405c86ad021a 0x91e12386e08443 0x31a124c2650ebd 0x1cb428940c789c6) (w 0x4ec123875e84b7 0x1c6c289424784ca 0x884123874c8513 0x88605c810d013a))) (q (q (w 0xa343b484130ebd 0x14c04582ab0abe 0x1c6c2898071060e 0x2e4086812b004e) (w 0x104c12440278442 0x91e08680b90ed2 0x8be398822f0ebd 0x43401386e1048e)) (q (w 0x1b82013c2210172 0xebc3af422f845e 0x8bc123c7690826 0x2e40138221031a) (w 0x4443d5422f821a 0x1c8404580e104a2 0x8b4117815b0abe 0x157c247415b8442)))) (q (q (q (w 0x56c1828246845b 0x4340c68221004e 0xd240aa40278172 0x1da413286ad0e9a) (w 0x9c204840d0ebe 0x1c6a013c0b9021a 0x852086c4d30e1a 0x88605c815b804e)) (q (w 0x20aa0acc12b02b1 0xf82117c3050732 0x1ec117898d0a8e 0x157c3a68159035a) (w 0x6341108507060a 0x10343b480270e82 0x23cc37a41598172 0x1b8432682310b7e))) (q (q (w 0xfa40ec88f70a6a 0x128c1bb842d088e 0x1834356807b0e3e 0x27428d812b024a) (w 0x22a0d6c3050abe 0xeda110c305045e 0x157c11081d50f0a 0x8543a081ad060a)) (q (w 0x10343b4802702b2 0x9c20680b30172 0x6b62ae87b482b3 0x7560ac84d9069e) (w 0x75426c894b0359 0x1a820eac159007a 0x6b40ea87370692 0x56401e84d9004e))))) (q (q (q (q (w 0x61423983fa83ab 0x14c01842218a0a 0xd144f685130256 0x1d040c687690682) (w 0x2e40ac874d004e 0x1122117c20b03aa 0x3c35b82b106c6 0xf1c4cf855f060a)) (q (w 0x8840f1869e801f 0x1414415801308ce 0x3a0f1c3c7133e 0x78c18f84d70682) (w 0x1d041e3820b045e 0x5643a68505004e 0x18aa0f1c1d50172 0x133c0074221878e))) (q (q (w 0x14143a083410442 0x119c3a4802c801f 0x20ac13b87150f7e 0x12441a08448845f) (w 0xa4414e861b0e92 0x91c4de83e2848f 0x3c1b0836707c2 0x267c3a68741045e)) (q (w 0xa94425400f878e 0x1e6c3e584930c36 0xf1c013800f07f2 0x2e40ac81d50a0a) (w 0x4fc30d400f83c6 0x2412d8010827f 0x46127807500e6 0x108c23d824f11ed)))) (q (q (q (w 0x1414007859b07ea 0x186a039c159078e 0xf1c03987490782 0x75405c81e302b2) (w 0xb1c215883480e7 0x1e6c3a4801108f6 0x1c543df810d005a 0x78c00780730a0a)) (q (w 0x56405c81d5004e 0xd143a6400f89c2 0x1d04016c6ad0023 0x1ce05c81d5004e) (w 0x1d343a08341020d 0x2e40ac802700e6 0x65c1c8407383aa 0x19342df86f50cf6))) (q (q (w 0x10fc1bb8a1503ce 0x1d043478713013a 0x3c3708021004e 0x75405c80730ed2) (w 0x235c4de813e801f 0x6b420980a080e7 0x24643bc80270166 0x28626e818d001e)) (q (w 0x9c059c0110e81 0x1152086c0b90142 0x28c0d981b5023e 0x16f406f81bf0df6) (w 0x3f408881df0af6 0x26404583e70cb2 0x106407081490882 0xd0439083050326)))))) (q (q (q (q (q (w 0x2741bb86f50e9a 0x9c3a0868f0e26 0x1d7c20989ad0812 0x434356818d001e) (w 0x157a013c0b90142 0x104c4d6802702b6 0x2e40c6800f0ebe 0x6d4461400f8142)) (q (w 0x7f4188805f036e 0x1d340e081bf09f2 0x25440081410dc2 0x1c4c44b861b041e) (w 0xf0446b85010d1e 0x1d0437a89fb078e 0x20d2013c75f04ca 0xa2c2268851058e))) (q (q (w 0x9c0a9881307c6 0x14d432686590b7a 0x79c21f852106ee 0x140413286f50e82) (w 0xf1c1e088d7001e 0x1da420989fb0ebe 0xb644bf808c804f 0xc8c15e855710a2)) (q (w 0x3c013846b0e9a 0x1d04271855a8117 0x81436881370116 0x22e0078027079e) (w 0x14ac35b82dd0601 0x23615e85570a52 0x256007852b0579 0x144c35b803905b1)))) (q (q (q (w 0x132c26785290da2 0x2542ab846b057a 0x3c045808d031e 0x12da013c027031a) (w 0x392045c4f903fa 0x9a046c0530252 0x6440df40278812 0x6d41008143026a)) (q (w 0x185a04ac149077e 0x2860fe80cd0236 0x62a05cc3510e75 0x19fc02b819903ae) (w 0x157c0fa80b90d4e 0x3f647c85308173 0xf7a086c5550139 0x46e271802b06f6))) (q (q (w 0x4a638989190e1d 0x4d635689190d55 0x1a2a09bc3970139 0xf209fc68f1232) (w 0x5c4d6403d8f2e 0x4ce0e2813282a7 0x5d20acc4e107e1 0x2464415415b899a)) (q (w 0xae271802a82eb 0x3a0c8c4bd0fc1 0x7d40d2400f85c2 0x65e0ab86f88327) (w 0x251a0ccc3c70781 0x138413841a583ee 0x71621982be835b 0x5f20eac2010d81))))) (q (q (q (q (w 0x104c10f417d84a6 0x78e20b877283af 0x20e20fbc2730789 0x10140b042018412) (w 0x816281809c82c3 0x272104c5290139 0x140404e421f8a56 0x91e2a9809c845f)) (q (w 0x272124c5570139 0x11ac04e425b8a8a 0xa56237809c84e3 0x27214cc5430139) (w 0x11dc04e425384a6 0x96612c809c853b 0x27212ac2550139 0x11d404e425784ae))) (q (q (w 0xab6238809c854b 0x272157c5590139 0x153404e42b18736 0xae62a4809c856f) (w 0xe8204ec54b0139 0x14e423e42bd8a72 0x97629c825c857f 0x74a164c5390745)) (q (w 0xdb40e541d38486 0xa8402a830c859b 0xdec16a42a1854e 0x6dc2b388be854f) (w 0x9142ce89f50ac2 0x916121810b0cb6 0xfe209ec3cf0279 0x132c10f820904ee)))) (q (q (q (w 0xa042514277845e 0x12740ae844e8503 0xc141bf8281058e 0xd1409a415d8946) (w 0x246423f82818e9a 0x11fc455828085a7 0x8d434a42d59232 0x8dc40242db8466)) (q (w 0x62170c8110d6e 0xc1415542e3846e 0xca410780250557 0x18ac3a4832b0902) (w 0xb9629087eb004b 0x1a9c10184e30d32 0xb6c17186970d2a 0xb9437a42db86da))) (q (q (w 0x138c11886e10406 0xb6c3af86c9026a 0x111c48c836d08fe 0xe0c2128423084e) (w 0xb6e48c82df05c2 0xb8610282530139 0x97c18582bf0945 0x1ab2127c4b9049e)) (q (w 0xb6c1bd89191196 0xb8c1698740857f 0x246416d837b057e 0x1d7c3f58288857f) (w 0xac40ba89410a36 0x126406580e106be 0xdb4049816503f2 0xa262af812b1232))))))) (q (q (q (q (q (q (w 0x944169c35f0579 0xc2c070828904a6 0x246437082890972 0xff2144c12b0abe) (w 0x34a16dc12b0abe 0xe0c41980c70222 0x84416d835f02ea 0xafc16f812b0512)) (q (w 0xb0a0bac9190d92 0x3740ac81ad0ee2 0x8141b18361124a 0x6b6270822081bb) (w 0x456095811502c9 0x452110c55f049d 0x6b411081650196 0xd8c1b2892501ba))) (q (q (w 0x157c16f8383058e 0x38206ec2df1442 0x12e4128830b057a 0x4ac2af811584a6) (w 0x5940658832835b 0x4ac06e837b035a 0x594065822881bb 0xd8408a84c709aa)) (q (w 0x3762af812b01ba 0xd7c08888330705 0x126408ac12b01c2 0x157c16f809302ca) (w 0x1d40898122835b 0x108c25142218abe 0xc14070835f0c0e 0x1ec095855f05be)))) (q (q (q (w 0x8cc06e81ad0442 0x37600c82bf02ea 0x5d610f82091005 0x128a0d6c9d10d4d) (w 0x46a110c1f50abe 0x7d42af815b029e 0xb7c163838301ba 0x56e0ab844e8237)) (q (w 0x46e06e82df0236 0x1a42127c295056d 0x7d42af826b024a 0x46e08d80dd02fa) (w 0x34a0bec3050945 0xc14110410f821e 0x95c12a803a8443 0xa2611080dc84ab))) (q (q (w 0x19c35b82351009 0xd7c09142bf86f6 0x183414b83828587 0x76448c86f9057e) (w 0x1254249815b0356 0x46c14484910846 0x4206ec2df01ba 0xb6c356411b9232)) (q (w 0xdec047835f0236 0x124416f84230d6e 0x76c161411b9232 0x124419180930706) (w 0xcca0adc2df092a 0x2c00a801304f2 0x23c1bd80bb0526 0x113c270849102b6))))) (q (q (q (q (w 0x113a0adc42305be 0x108c0aac2df02aa 0x23c455811a83b3 0x46e248815b03b2) (w 0x54009827902d9 0xdec05d84e30016 0x46c10180248017 0x554212842709c6)) (q (w 0x5601c815c8027 0xaac012c61900b1 0x1c8c004813d0652 0x1c8411080e1002a) (w 0x46c16f83fb060a 0x109c271837b0abe 0x560098155084a 0x1c8c07080250551))) (q (q (w 0x961bd855f060a 0xfdc00481810c1a 0x2401c817c8013 0x26009855f0236) (w 0x1d7c3a682cd132d 0x246423f893f026a 0x7f412180dd085a 0x170432780988073)) (q (w 0x84007867b0ebe 0x3741b689190072 0x3e007893e8043 0x37421680210dea) (w 0x8400786e08043 0x3e06e842d1232 0x1ac436187510d65 0x38430c800f0d92)))) (q (q (q (w 0x11fc00483050e42 0x111c2af80dd1232 0x8bc0098155084a 0x2608d8221002a) (w 0x24047810705a9 0x2416f87870abe 0x38408a82d28013 0x3e182855f0256)) (q (w 0x183414d84010049 0xc142af84a303e2 0x2608d80090442 0xe0c1af812305a9) (w 0x2404784a303e2 0x46c2af82df060a 0xea4127860c8027 0xae200ac2610abe))) (q (q (w 0x142a010c20504b2 0xac403d40258efa 0xa0c05a4039856e 0x96a02cc24300c6) (w 0x384250835f057a 0x4c0c940638026 0x4560a789e081bb 0x9aa09ec5e30cd1)) (q (w 0xae20aac253055e 0x7ea0adc2710492 0x56c15c826b053a 0x5b613882b882bb) (w 0x11520bec0130895 0x60611f858b0ad2 0x9c412a827702b5 0x81415c41d9845e)))))) (q (q (q (q (q (w 0x157c070424f84a6 0xdb41d842598256 0xc1413884a284c3 0x436086818d0262) (w 0x8ac44981850f65 0x36c0d187468263 0x4bc35340db89ba 0x36e39d80db069e)) (q (w 0x36c01e895f0d4d 0x434138803881b7 0x1d1a01cc5c5081e 0x43606d875f0696) (w 0x1aa42e284030d85 0x9c20d1c0db0ebe 0x251a115c453001a 0x2ec31d427783f2))) (q (q (w 0x193c29983770e76 0x43435387630c7e 0x9e629080db0ebe 0x5d413c80470071) (w 0x8ac13b825502b6 0x92437780d7045e 0x59201cc0db0ebe 0x35e12482b70562)) (q (w 0x1d1c065834702c9 0x80c12982050452 0x43435380db0ebe 0x1d7c023809282eb) (w 0x434353827781b6 0x1b6c01c86c303ea 0x11c3af427982ea 0xc2c0d3404781b6)))) (q (q (q (w 0x7d413c8255008e 0x5d436d80390d86 0xe608686a70492 0x1d7c41983430e75) (w 0x1a9c0f8866901b6 0x4440914175821a 0x1ec023874702ea 0x99c08686a703e2)) (q (w 0x5d608686a704ee 0x193432d87070e8d 0x8f401c851b10e2 0x20ca01cc6ef02ea) (w 0xd0c39d80c7021e 0x36c3af82110e8e 0x1a9c01c812b02ea 0xeda087c18d021a))) (q (q (w 0x69e185806380c6 0x1b6c25c825104be 0x4ac2af8175021e 0x43e08686a70072) (w 0x1b0c00282ef0171 0x5d406d875f021e 0x43435380390256 0x116410281388073)) (q (w 0x4ec2fb84b911b2 0x324046804d09c6 0x1e8406f80e50e76 0x1b0c3a381e70686) (w 0x1a9c09580050346 0x1bbc2908885021a 0xe43ae80db0ebe 0x78c45286c2809b))))) (q (q (q (q (w 0x2214377804d0db6 0x36c3af80390eba 0xe608686a70256 0x1cec06d81cd0ebd) (w 0x43435380390176 0x4dc1704039808e 0x13612a809c808f 0x48a05cc2af0d35)) (q (w 0x4c38240db8562 0xeb2086c3050862 0x82c06740138026 0x18340bc87dd044e) (w 0x94c0028205024a 0x251c16c81d8821f 0xddc25341238492 0x1d406d41398292))) (q (q (w 0x19404183c880eb 0x1962bf8621008a 0x2a013c0270071 0x4c38f400b86fa) (w 0x241429f4013860a 0x3dc227408380ae 0x122c136801e81b7 0x5d610486b6803f)) (q (w 0x1da40bcc2710219 0x15ac05484548347 0x9042c5823f023e 0x225c046411f83aa) (w 0x80c47b85130306 0x2d411e811f0dc2 0x52c08183db04fe 0x16f42fc860f0df6)))) (q (q (q (w 0x194c117810b0af6 0x14d43f5864d0cb2 0x9c43486f50a42 0xe435681490882) (w 0x441bb868f0e26 0x4637386c90e82 0x3143a6408d8172 0xf6c13e8672823f)) (q (w 0x11040a487d5059a 0x9ac12b80d28297 0x73609582af03be 0x2ec104800b0975) (w 0x8bc12a815c8017 0x66c00581c302ce 0xfc0a585ab039a 0x2ec063802701ca))) (q (q (w 0x52415782111066 0x1ab409580390d92 0x2ec0e889dc81cb 0x94c13588f71066) (w 0x4ac07286e1040a 0x23400882af0d5a 0x52e11e85e881cb 0x29418b80eb0135)) (q (w 0x10c37a81fd0186 0x16fc2de85af0df6 0x13e4118860b0c26 0x170416683b68087) (w 0x9540a5812d060e 0x1aea04dc231055e 0x183401d86b7060e 0xa7415682b1026e))))))))) (q (q (q (q (q (q (q (q (w 0x8bc15782b9013a 0x87c1048510814b 0x9f404d80a5099a 0x1c4c209804307b6) (w 0x1d3408f84410292 0xabc01c81a309c6 0x86c25888e48087 0x59c204860b0b7e)) (q (w 0x10c1dd84f711ba 0xe43648231023e 0xac413882b68087 0x9ac00380cf05ce) (w 0x6144f8860d11b2 0x23dc27182af0306 0x80c12982050452 0xeec20488e4800f))) (q (q (w 0x1b8437a8521000e 0x1b2407280d50086 0x1e01c8011011a 0x22e2008c3070db9) (w 0xdf41bd800d055a 0x3615b83b108a6 0xabc12b81a704a9 0xdf41b440438256)) (q (w 0x82415682b8811b 0x43402e409b845e 0x1704231884704b6 0xddc0e584a710d2) (w 0x52422082af011e 0x8cc20a823d04aa 0x95c03d8042814b 0x9540e180a48087)))) (q (q (q (w 0xeda052c039000e 0x1ec18584a102fa 0x1a640f186ab0456 0x95c12a812d014a) (w 0xe40038441055e 0x17403a807a814b 0x23c1bb826b094e 0xe40a48233055e)) (q (w 0xac406940758256 0xabc00680c71066 0x35a006c12b0422 0xc8c040800d0456) (w 0xe411984ed00ea 0xac4174400d800e 0x3da03ac2af056e 0x26c0ad8805099a))) (q (q (w 0xeac25087f5045e 0x4dc03d84e300ea 0x1aac11582b70562 0x3445586a10102) (w 0xabc1198149014a 0xe4220800709da 0x12a40f5400d8032 0x173c36c40758392)) (q (w 0xef41df805f00c2 0x79c0f589a1096a 0x19ac36780430dbe 0x8f412986cd11f6) (w 0xe40a48441001a 0x19c471809a8087 0xd0c1db88fb011e 0x18609582af0dae))))) (q (q (q (q (w 0x1bac05480eb0af1 0xd0c01780650ace 0x9cc1de83bf00be 0x66c32984b50966) (w 0x16ec471808f017e 0x8a40af885b03d6 0x80c47b85190016 0x114c0308205049e)) (q (w 0x18b41c9848705ea 0xabc0f388430b56 0x2e0a484150882 0x35c158849704b1) (w 0x18636f809302ca 0x22402e80bb030d 0x744065803b02ca 0x9ac10188f70452))) (q (q (w 0x10c0058061040a 0x3400382af0072 0x45a005c0190256 0x195402f805b1156) (w 0x1a6429080790b76 0x52420a844103ce 0x125c23087ea8087 0x1ec15882b704e2)) (q (w 0x1a8202dc2af04d6 0x13343f583770056 0xa54010818502fe 0x148402d860d002a) (w 0x10c35588f70d32 0x1a5434b820504a6 0x1c15780390016 0xc14031400b801a)))) (q (q (q (w 0x22e2006c34b0e96 0x6a00ac2d7060a 0x94c33786cd0272 0x8dc45786530f06) (w 0x1d2010c4410292 0x114c01082b90a32 0x1fd4317822f03ae 0x52422082af115e)) (q (w 0xabc0064021846e 0x95409682570042 0x3403d8084801b 0x162a006c2570042) (w 0x211c06083590632 0x182c0f285bf0c3e 0x23740b388410fd6 0x4340fe85210776))) (q (q (w 0xd2c1a886eb0cfa 0x8ac11b81490882 0x224404281af055e 0x5e2021c0390042) (w 0x82406d405b855e 0x138c12784a10212 0xdb422d860d052a 0xc14290805b0fd6)) (q (w 0xabc1a588cf0dd6 0x8404282b100f6 0x35401c800d0086 0x412030c0070016) (w 0x84042406386fa 0x116c00a80e080cb 0x82403282950c1a 0x18415b82e1043e)))))) (q (q (q (q (q (w 0xabc010800d0086 0x6401c800b000e 0x2e02786ac800f 0xabc129810f0efd) (w 0x2c0968082801b 0x1c158800d04aa 0x360c486ac8017 0xabc005877f0256)) (q (w 0x1d32005c2b1000e 0xd140474015809e 0xfea010c2af0172 0x6c2021c04904f6) (w 0x170c33b833106da 0x57c0bb821d13e2 0x1a3c389807d0086 0x138c0c6803703fa))) (q (q (w 0x170410e404390ae 0x5c0d4816102be 0x215c0d280550086 0xd143a084e307ae) (w 0x31427c81fd01e6 0x1bd400a8021006e 0x8f412a829904b6 0x4dc01c818d055e)) (q (w 0xac4068800700ee 0x88200ac00b01aa 0x5ec1fd4021852a 0x10e1178191053a) (w 0x5cc4f886770055 0x1d041eb88570356 0x1b9c3a680f3068a 0x54135860d0752)))) (q (q (q (w 0x1dc09b82af01a2 0x2c06a80070562 0x2c08781548017 0x2e00382b100ee) (w 0x159c0a680d90ad9 0x2d427280f504fe 0x6d40db81b308aa 0x15ec11c823b0232)) (q (w 0x196432b810b014e 0x2b41bb85350c9a 0x5622081fd0a42 0x6cc09980e90629) (w 0x952015c2390476 0x12600582af03de 0x27410f82f30d6d 0x187c1dd822f0136))) (q (q (w 0xc441bb85350c9a 0x1d0202ac52109f2 0x1d3437a805505de 0xabc356812b0882) (w 0xe4005804f006e 0x1560248007031a 0x1222030c1f50025 0x195404d8595080a)) (q (w 0xdec17a85350d6e 0xec407081df06da 0xadc229826b05e6 0x3c41b54065855e) (w 0xdec18d82a7013e 0x18c35b4067843e 0x49430682a500ce 0x138c030801700ca))))) (q (q (q (q (w 0x1bd429083450e82 0xadc02a874d0882 0xe4005804f0092 0x1a8a005c007055e) (w 0x142024c34300a2 0x271c0f94051825a 0x23c02880d107ae 0x1baa024c12d0092)) (q (w 0x6ba028c5210696 0x104402480510bfa 0x88400b40498882 0x4dc12d80f30092) (w 0x94c0058039055e 0x14612a800704ae 0x3cc1b283070765 0xabc01c812d0092))) (q (q (w 0x95c129800b000e 0xafa024c05104aa 0x5f40c9405586fa 0x12400b830b0766) (w 0xabc12a812d00a2 0x9844944049800e 0x114c2e6862d0c9e 0x77c03b82b1056e)) (q (w 0x12400382af04d6 0x14601c800b0822 0x194c187860f1321 0x7f4290878301fa) (w 0xeec00086970d32 0x22ac04784e30086 0x644884390822 0x183409582af0752)))) (q (q (q (w 0x23c02a801e8087 0x142415788ab0002 0xadc14e82a509d2 0x144095860d0086) (w 0x2c00382af0072 0x841b840018092 0x1c000801703ea 0x14400b40018092)) (q (w 0x4087815503ea 0x10440a94001800e 0x1b7a003c5090072 0x5b2005c6e11232) (w 0x20640c54017845e 0x7d4124826b003f 0x10e12385148043 0x127415b8925073d))) (q (q (w 0x7c0c58121052a 0x140fa82490042 0x1bd200fc00100ae 0x24243a080bd0c3e) (w 0xf4c0a0814504fa 0x194c3c8860f12ee 0x1a3c27b82c10c9a 0x141dd86e10e26)) (q (w 0x101421d80010086 0xe40c6801f02d2 0x183c32982c0800b 0x2010c43b12ee) (w 0x9d2002c005041a 0x24244c58269051e 0x1427180bb0cee 0x7c0b480210282))))))) (q (q (q (q (q (q (w 0x6401c8001031a 0xdd448588dc800b 0xe4002801f8882 0x14343b440058002) (w 0x24641ec80008043 0x1423f8049826a 0x1b6407484e480a3 0x3e42a881810ace)) (q (w 0x16540a2814d02d6 0x195447187910af6 0x14840fe864d0cb2 0x1a3c01b82c106ea) (w 0x101421d83bb0e26 0x1bd40c48055823a 0x15437a400d801a 0x5a400682470d5a))) (q (q (w 0x1da426e8020801b 0x15650b82c08043 0x14028800d0042 0x1da2010c0390002) (w 0x34010824700aa 0x14000803900a2 0x143bb8000801b 0x7740004005801a)) (q (w 0x24e403b813c801b 0x5a010c057114a 0x7e412b81d90c76 0x9c4124812300f6) (w 0x340578740802f 0x64002876f001b 0x144123800c80a3 0x872006c019000a)))) (q (q (q (w 0x10a2015c1fd0056 0x91c21440518ede 0x14000800d00a2 0x8405d8736801b) (w 0x41a3834d00a3 0x43bb8005001a 0x772006c019001a 0x2ec00b40559232)) (q (w 0x448c80550e82 0xf40484017800a 0x12400b803d8ed2 0x2441238764802f) (w 0x5e00280170ed2 0x37c05d834d011d 0xadc088806f0eee 0x48c03d81f104ae))) (q (q (w 0x5c002824904e2 0x18fc3ac40498002 0x4ec42188910dbe 0xe40068415000a) (w 0x15600b804900ba 0x154030c3530d55 0x5e00b80490002 0x6840cd82130499)) (q (w 0x8ec1ae80450716 0xa1c0dc80ed069e 0x16042d885770b96 0x188c31086290baa) (w 0x17c25784b308ca 0x10bc1ed8143038e 0x6fc0e089e5070a 0x42c2de860f03ae))))) (q (q (q (q (w 0x16ac31682fb05ee 0x218432686590ca6 0xdd4160884310d2 0x10ec0a480050002) (w 0x5c0f380390826 0x87c0ba4001801a 0xe448c8194800b 0x16401c400d8002)) (q (w 0x4ec3a040178002 0xdc00587eb03ba 0x246428d8375001a 0x3601e80010072) (w 0x4a437a81fd0489 0x4d201ec4f3027e 0x187a022c00d069e 0xf400183bb012e))) (q (q (w 0x3344fa80fb0156 0x1bd412180f90a4a 0x4a401b84f3008a 0xdd408e8919027e) (w 0x42c00681350692 0x19642bd864d0cb6 0xe01c80010fe6 0x2ac2b381e109c9)) (q (w 0x25425680f90c2a 0x196c0858375023a 0x194c307857b0c9a 0x16f422081490df6) (w 0xe400087f30cb2 0x4a4001803d8dea 0xe0068135027e 0x4d4001803d02d1)))) (q (q (q (w 0xe094813f001a 0x3605b80b10c09 0x1d8a01ec34d0005 0x209c0284045882a) (w 0x1a8437c83470282 0xe9a024c1f50072 0x1a5c1218219019a 0x1a640518163022a)) (q (w 0x50413e890910d6 0x209c01a89e507a6 0x139c22083bb080e 0x196c3c8810b06ea) (w 0x183c32c857b0c9a 0xe400082250ca6 0x144351405583ea 0x11040248055068e))) (q (q (w 0x411286530c1e 0x62024c3530072 0x11400c4051803e 0x4ec36b40558072) (w 0x1541a386a300b3 0x194c320874500a2 0x12401c8001044a 0xf6001803d06a6)) (q (w 0x7c3ab813b0dbd 0xe4220805d02d2 0xc00380010a36 0xc01e8061007a) (w 0x7e06e82068007 0x11b41d9811304b9 0x64c352826b0236 0x157c18287210442)))))) (q (q (q (q (q (w 0x49415e403d83ea 0x24492845b075a 0x157c00083050326 0xc00f40098006) (w 0x2c0c784ea803f 0x234c1ed827d002e 0x42c2de860f0df6 0x21a432686590ca6)) (q (w 0x11041bb80990fd6 0x4fc09480010a36 0x9c01c81490dea 0x5e00f89190032) (w 0x1d04046800f040d 0x4356812b002e 0x3e001855f1232 0x114c29e83870025))) (q (q (w 0x196c273851b0442 0x157c0fa87f30c9a 0xc01c8001001e 0x4343f580188027) (w 0xdb41c3853d08a6 0x146c182820701c2 0x193432d812b09ce 0xc009855f0fe6)) (q (w 0x5e01c8001001e 0x52400081ad001d 0xe400980170d2a 0x3c00b88aa8027) (w 0xdec2338804801f 0x23c22d810d011a 0xc2af8721001e 0xa02007c013002e)))) (q (q (q (w 0x4e00780d51232 0x76c3c989e90015 0x12844f887e508a6 0x1ec15e8925054e) (w 0x116c1d681250c1a 0xe422087eb06da 0x3c06a80010a36 0x2400c83050abe)) (q (w 0x2464009874109c6 0xdec073400b8006 0x1c84116810d011a 0x246400987410016) (w 0x3a005c0030abe 0x282a009c00b06a2 0x23c00482e31382 0x1fcc32986410026))) (q (q (w 0x401c800b09ce 0x26001855f001e 0x1aa005c18311ed 0x1aaa007c0090006) (w 0x1b7c1dd82370276 0x11043ab88e508be 0x21c0b4851b0072 0x3c00380010006)) (q (w 0x7a412540038012 0x1c0c0ff8145029a 0x196c1dd88e312ae 0xc01c885b0c9a) (w 0x2600084f30a36 0xc430d88570a2d 0x3e09580570096 0x53414280410ae5))))) (q (q (q (q (w 0x90c0508015019a 0x15ec326810b0ca6 0xc01c885b0cb2 0x2b41bb80010a36) (w 0x2400786ad0dea 0x1c4c3648037042a 0xbf2004c7410d1e 0x1b415a80ef0202)) (q (w 0x16cc2da856b0bce 0xb44081845d0372 0x26940a181d7037e 0x104c00e88db0df6) (w 0x1d04004814903ce 0x193434787130876 0x194c30786590b7a 0xe442d86550b2a))) (q (q (w 0x26000851b0006 0xdc00081950071 0x5340f481ba8027 0x238c4ab88df07a6) (w 0x10ec22c83bb080a 0xe442d86530c1e 0x56000851b0006 0x7042d1814d0acd)) (q (w 0xac4aa81e902de 0x27d4075874d018a 0x7f411d8889019a 0x3c35686f50486) (w 0xdc2798013002a 0x1a3c389843b0d92 0x193432d810b0b7e 0xe442d86590b7a)))) (q (q (q (w 0xc8c000851b0006 0x17c22140138012 0x234c1ed82d108ba 0x50c0eb89a1037e) (w 0x5240f38413003a 0x165400483230026 0x194c32a85bd0c1e 0x1a3c28d885b0cb2)) (q (w 0xc21d80010e26 0x18dc02740098072 0x7a40de82cb0b22 0x237c13787b907a6) (w 0x238c4ab880b006a 0x11641dd840509de 0x196c3c880090876 0x1654329860f0c9a))) (q (q (w 0xc01c885b0caa 0x2401480010a36 0x672009c34d0013 0x71200bc15f03be) (w 0xc0008039077a 0x24009801a803b 0x1ee2009c0390006 0xcc0cf401b88ba)) (q (w 0x1140098647005e 0x79c00480390466 0x6c01c40138006 0x4004847f000e) (w 0xb24047401b8006 0x5a00fc509069a 0x11fc0f6895713b6 0x2442d86530c1e)))))))) (q (q (q (q (q (w 0xe4000851b0006 0x3445b80fe802f 0x12fc0a780fe801b 0x15c018804b002e) (w 0x11fc004801f0256 0x5e00c80010006 0x10ec33b89490041 0x2423f80070072)) (q (w 0x6427180bb0006 0x22ac0044017802e 0x2400f8014804f 0x9c000800308fe) (w 0x100c2fe86d4805f 0x146c01386a1005e 0xe421d8009000e 0x64000800308fe))) (q (q (w 0x1ddc0044027802e 0xc8c00a402f802e 0x218c17c8576802b 0xac0b781e90b46) (w 0x1a8c076833b12aa 0x7f400e89f50db2 0x16fc27388090486 0x183c4f2864d0216)) (q (w 0x10ec23f80070ca6 0x216c32a85950036 0x428d80030012 0x1a5c34c86630072) (w 0xbc00b80150806 0x100c36b4017804e 0x10ec00b834b0bfa 0x2423f80070072)))) (q (q (q (w 0x54000851b0006 0x5600c8027005e 0x17bc2c085a502e1 0x17c1df845d05fa) (w 0x239c2d582cf00fe 0x1d5c4d088db11ca 0x11fc003843b1086 0x1f5c0f381490a36)) (q (w 0x240018001002a 0xd4404040078072 0x7c003c007046e 0x2400084e70072) (w 0x5e00a800308fe 0x4c00b87d700b1 0xe40018001002a 0x243bb8009068e))) (q (q (w 0x42738015000e 0x601c80030012 0xe35082350da9 0x2003c3d10001) (w 0x99400040098e62 0xabc10f80468027 0x5e1468000802b 0x200dc28b0001)) (q (w 0x55c000401d89c2 0x9e1f28000803f 0x2015c3dd0001 0xf8c000402f8522) (w 0xce3e380008063 0x2011c0230001 0xf1c00040358ea6 0x10638a80008073))))) (q (q (q (q (w 0x2022c1590001 0x1a4000404788ae 0x12e3f480008093 0x2028c1970001) (w 0x664000405582a2 0x1e00381f680b3 0x202fc1070001 0xf2c000406180e6)) (q (w 0x9e0a080268003 0x102031c71b05d5 0x832020c01d003e 0x8cc00c40658012) (w 0x194004821480cf 0x1a612a809a80cb 0x19340af85bf0cf5 0x99c02e80790356))) (q (q (w 0x7c047855f0dd2 0x124006802080d7 0x2403583431156 0x124023835a801b) (w 0x23c00182670066 0x5dc16240038012 0x16445580330092 0x8601e844d003a)) (q (w 0x7c01c803105ba 0x1040068003003a 0xc01086d48007 0xc416e80650012) (w 0x10400e801f0072 0x10fc20b893e8007 0xfbc35e855f00ba 0x17c048400d811e)))) (q (q (q (w 0x139c45580191102 0xddc45086530c82 0x240328003001a 0x1b5a001c00300ce) (w 0xc36a800d8686 0x1a422640038012 0xb7402d82af03e6 0x7401c801f0062)) (q (w 0x8603280030082 0x194c32087630019 0x17420b8377142a 0xabc04780190012) (w 0xc010800900b6 0x24059400380ca 0x1ab2010c003001b 0xc0328021001e))) (q (q (w 0x3600686ac801f 0x51c00340218006 0x22c1c889f501c6 0xddc075810b0cb6) (w 0x1b6432686530622 0x10fc0f380790e9a 0x1a3c032805f0ed2 0x243a084f30e26)) (w 0x7f400786c90a36 0x1b8401086f50486 0x78006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15234908292),(1,136351656648806),(2,1130539859603079288),(3,136351656697958),(4,1744998),(5,1107989974220038246),(6,136349643374694),(8,1153042461154746464),(9,1745049),(10,120408805195872),(11,1745093),(12,1376296),(13,1679557),(14,245),(15,1384613),(16,136351656902758),(17,117111277289624),(18,4464643549974349185080),(19,1099008066618687525),(20,2039910),(21,134156258132164),(22,136349643374677),(23,1613957),(26,134156257960038),(27,136347495350312),(29,11678236816),(33,2039934),(34,12282175621),(37,15168348324),(38,9445859000900962615422),(39,2039904),(40,11812544665),(42,14295572643),(44,16375652454),(48,9150350763765854666872),(49,614092615434041906907147337830),(50,16643833953),(67,131955623329888),(69,127243943961394303509946423),(71,17181605972),(72,16107864176),(77,1153050709974827110),(149,10805780576),(151,2039961),(152,74355690135293484007055462),(155,122610244370528),(170,824255499570495584),(193,100616522457190),(195,84122572750944),(233,572019281995718711),(256,945860545704179317261309231206),(258,16577388670),(259,132505916350560),(262,14228070497),(267,9482734440012303245459),(271,16846119038),(273,89466598694077209856253990),(279,16576921702),(297,12819292286),(298,12818972798),(300,1085489569946869856),(320,1116976278525575253),(333,1630311),(335,75566940622994007532011682),(336,8855355998569374228577),(343,17248010336),(345,891820488090779744),(352,25502294113),(371,131953274978463),(383,14027432032),(386,16174948448),(387,14026940512),(400,119860996235410),(472,1153043565162791008),(532,136349643374689),(561,1153043560666374240),(607,89070240858244),(634,16643973223),(642,16577388646),(649,824256598612508774),(707,7711536222074292731996),(714,3481969),(727,3547433),(748,135804451725508),(764,3449173),(765,3383639),(770,89070240825430),(792,954852191243370580),(813,3383679),(859,1117021365079736440),(878,1153042464845799520),(890,983098),(952,9076622335366153789543),(955,10201538657),(985,95668116070537),(1021,16712122581),(1074,108864805871769),(1094,14832738502),(1098,12544673261168878067794),(1106,92919471218836),(1128,14228324473),(1131,136351455412344),(1133,549501283926147113),(1136,14093884496544365551703),(1147,135252682399910),(1164,2040049),(1184,87971199107205),(1215,136353669718103),(1249,69826572509225),(1259,572019282063188016),(1267,7674737355153210589337),(1296,122610379292876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395781 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x95417f809b0d6d 0xabc00180110dba 0x132001c00700ca 0xabc10f813708c6) (w 0xe0c16f8034801f 0x1c117800e8023 0xa003c02100ca 0x8400e80090022)) (q (w 0x244684003800e 0x18c4131800a800f 0x1142828009011e 0x196c10084be8017) (w 0x2c1bb85330c9a 0x11428280530262 0x80c289812700e2 0x85c005400f8a36))) (q (q (w 0x80c2828009011e 0x46273800e8017 0x60c06483430c09 0x4412988f70452) (w 0x11410185050016 0x1d02003c003000e 0x1c006400b8502 0x1d34278800e801b)) (q (w 0x360018007001a 0x3412980630059 0xc00487410a0a 0xa400e8059000e) (w 0x1e00f804a8007 0x131426584d3053d 0x7c00e8055000e 0x263bb8428800f)))) (q (q (q (w 0x3600480130419 0x243a6801312fd 0x22342ec4009801a 0x5c48c82a10ff6) (w 0xd3c351400d8046 0x193432d88e10e6e 0x146c04884590582 0x246414d8043001a)) (q (w 0x2409780030012 0xa6c00380228013 0x234400540078006 0x74c37a400b800e) (w 0x3600189c3006e 0x2e00388d10016 0xabc04788d10059 0x1e00480070016))) (q (q (w 0xc144468a2104b1 0xa6c005c009040e 0x460018769001f 0xc009800f0121) (w 0x1440ef89d6801f 0x270c00c40178006 0xc007840b002e 0x3c0068010801f)) (q (w 0xaa2006c0070026 0x102c02b80510b0e 0x6c4f3400f8006 0x89c17381d10706) (w 0x81400a81550dba 0x1b5c17a820304a6 0x3c00c823311b6 0x941a186eb0a42))))) (q (q (q (q (w 0x23c1bb812b0816 0x2c043843f055e 0xc00480130536 0x229444a8864801f) (w 0xb1c226802a8023 0xa6c005801d0576 0x5e00180070026 0x37c4a080b100c1)) (q (w 0x7440e7833f017e 0xec4135838703f6 0x12241c1825507d6 0x17ec17a82ff060e) (w 0x103432a85950c9a 0x17e400886c903ce 0x1bd429085350ca6 0xddc3a68311087e))) (q (q (w 0x3c09582af011e 0xa6c005808709ea 0x24003800d0026 0x9c0cd40198006) (w 0xa8c1c1803f05be 0x7400b80190dba 0x79c20686590b5e 0x17e400886c902ce)) (q (w 0x194c188808b0772 0x23c1bb85210a6a 0xa6c0058087087e 0x13d400786f50e9a) (w 0xabc003812b0026 0x5e0018009001a 0x28c0c38223041d 0x9f4017832711ae)))) (q (q (q (w 0x16bc00e8167002e 0x1b240f3840d0cb2 0x14d432985f90022 0xc4421f86f50a42) (w 0xabc04783770e9a 0x21c27a800f0256 0x34009829b0016 0x5e0018009000e)) (q (w 0x135c159801b0009 0x419087b30076 0x23dc3b882e703a2 0x94c102801502aa) (w 0x5c3708203008a 0x14d432985f90022 0x1bd43a685210622 0x2c043843f001e))) (q (w 0x23c27a829b06ee 0x74009800d055e 0xc00480070256 0x9009e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h14 h22 h44 h58 h62 h64 h92 h93 h94 h100 h107 h116 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2395781 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z1253 57),(R Z2645 u116 116),Z3753⟩,⟨(R u7 Z340 7),Z1730,Z2869,Z3925⟩,⟨(R u7 Z714 7),(R u100 Z2049 100),(R u121 Z3036 121),(R Z4087 u107 107)⟩,⟨Z956,(R (R Z2379 u78 78) u126 126),Z3353,Z956⟩⟩,⟨⟨Z61,Z1384,Z2722,Z3820⟩,⟨Z436,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2909,Z3951⟩,⟨(R u96 Z790 96),(R Z2112 u107 107),(R u62 (R u57 Z3112 57) 62),Z4118⟩,⟨Z996,(R Z2434 u107 107),Z3477,Z996⟩⟩,⟨⟨Z152,Z1565,(R u62 (R u22 Z2771 22) 62),Z3860⟩,⟨Z496,(R u101 Z1896 101),(R u121 Z2934 121),Z3992⟩,⟨Z864,(R u44 Z2224 44),(R Z3234 u64 64),Z4137⟩,⟨(R (R u22 Z1102 22) u30 30),(R u57 Z2499 57),Z3574,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u96 (R u94 Z1635 94) 96),Z2829,Z3883⟩,⟨(R (R Z596 u92 92) u108 108),(R u101 Z1940 101),(R u121 (R u90 Z2981 90) 121),Z4047⟩,⟨Z919,(R u101 Z2307 101),(R Z3311 u126 126),Z4157⟩,⟨(R u22 Z1183 22),(R Z2590 u116 116),Z3661,(R u22 Z1183 22)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1276 121),Z2651,Z3774⟩,⟨(R u71 Z366 71),(R u100 Z1749 100),Z2882,Z3930⟩,⟨(R u71 Z736 71),(R u100 Z2056 100),Z3052,Z4091⟩,⟨Z966,Z2385,Z3385,Z966⟩⟩,⟨⟨(R u65 Z66 65),(R Z1390 u92 92),(R u101 Z2736 101),Z3825⟩,⟨(R u14 Z447 14),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2920 57),Z3955⟩,⟨Z802,Z2148,(R u121 Z3142 121),Z4123⟩,⟨(R Z1017 u92 92),Z2465,Z3506,(R Z1017 u92 92)⟩⟩,⟨⟨Z179,Z1571,Z2791,Z3866⟩,⟨Z522,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z3996⟩,⟨(R u22 Z877 22),(R u44 Z2230 44),Z3259,(R Z4142 u107 107)⟩,⟨(R u7 Z1146 7),(R u121 Z2519 121),Z3593,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z315 7),(R u96 (R u94 Z1648 94) 96),Z2834,Z3900⟩,⟨(R u14 Z602 14),(R u37 (R u7 Z1973 7) 37),(R u57 Z3001 57),(R Z4056 u93 93)⟩,⟨Z932,(R u101 Z2316 101),Z3321,Z4162⟩,⟨(R u22 Z1198 22),Z2594,Z3670,(R u22 Z1198 22)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,Z2658,Z3780⟩,⟨(R u71 Z370 71),(R u100 Z1754 100),Z2887,Z3934⟩,⟨(R u71 Z749 71),(R u57 Z2067 57),(R (R Z3101 u92 92) u108 108),Z4096⟩,⟨Z977,Z2394,Z3401,Z977⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1402,(R u62 Z2755 62),Z3829⟩,⟨(R u90 Z469 90),(R u37 Z1879 37),(R u57 Z2925 57),Z3982⟩,⟨Z811,(R Z2166 u108 108),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z4127⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z2484 u108 108),Z3519,(R (R Z1022 u92 92) u116 116)⟩⟩,⟨⟨Z184,(R u96 Z1585 96),(R (R Z2805 u86 86) u126 126),Z3875⟩,⟨(R Z544 u107 107),(R u37 Z1912 37),(R u121 Z2942 121),Z4037⟩,⟨Z894,(R u44 Z2239 44),Z3296,Z4147⟩,⟨(R u71 Z1161 71),Z2541,Z3632,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1677 1) 37),Z2843,(R Z3908 u93 93)⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R u101 (R u71 Z1999 71) 101),(R u57 Z3011 57),(R Z4060 u93 93)⟩,⟨Z943,(R u62 (R u14 Z2339 14) 62),Z3328,Z943⟩,⟨(R u96 Z1217 96),Z2618,Z3694,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1364,(R Z2668 u36 36),Z3787⟩,⟨(R u1 Z398 1),(R Z1787 u36 36),Z2901,(R Z3944 u93 93)⟩,⟨(R u14 Z759 14),Z2086,Z3105,Z4114⟩,⟨Z992,Z2412,Z3430,Z992⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1469 u30 30),(R u62 Z2764 62),Z3837⟩,⟨Z481,(R u101 Z1890 101),(R u121 Z2930 121),Z3988⟩,⟨(R u65 Z845 65),(R u44 Z2175 44),Z3211,Z4133⟩,⟨(R Z1049 u5 5),Z2488,Z3527,(R Z1049 u5 5)⟩⟩,⟨⟨Z188,Z1597,Z2811,Z3879⟩,⟨(R u44 Z564 44),(R u101 Z1934 101),(R u121 Z2974 121),Z4043⟩,⟨Z906,(R u37 Z2281 37),(R u96 Z3300 96),Z4152⟩,⟨(R u71 Z1174 71),(R Z2566 u58 58),Z3641,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u65 Z1703 65) 101),Z2855,Z3921⟩,⟨(R (R u14 Z675 14) u30 30),Z2027,(R u57 Z3015 57),Z4083⟩,⟨Z948,(R u62 (R u14 Z2349 14) 62),Z3338,Z948⟩,⟨(R u96 Z1228 96),(R Z2641 u116 116),Z3710,(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 (R u90 Z1265 90) 121),Z2646,Z3754⟩,⟨(R u7 Z341 7),Z1731,Z2875,Z3926⟩,⟨(R u7 Z720 7),Z2051,(R u121 Z3038 121),(R Z4088 u107 107)⟩,⟨Z958,(R (R Z2380 u78 78) u126 126),Z3359,Z958⟩⟩,⟨⟨(R u65 Z63 65),Z1387,(R u101 Z2729 101),Z3821⟩,⟨Z440,(R (R u100 Z1866 100) u108 108),(R Z2910 u116 116),(R Z3952 u107 107)⟩,⟨Z791,Z2117,(R u57 Z3116 57),Z4119⟩,⟨Z997,Z2435,Z3500,Z997⟩⟩,⟨⟨Z155,Z1566,(R u22 Z2772 22),Z3861⟩,⟨Z499,(R u101 Z1898 101),(R u121 Z2935 121),Z3993⟩,⟨Z868,(R u44 Z2226 44),Z3256,Z4139⟩,⟨(R u7 Z1139 7),(R u57 Z2503 57),Z3575,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u96 (R u94 Z1636 94) 96),Z2830,Z3895⟩,⟨(R (R Z597 u92 92) u108 108),(R u101 Z1941 101),(R u121 (R u90 Z2982 90) 121),Z4049⟩,⟨Z922,(R u101 Z2310 101),Z3317,Z4158⟩,⟨(R u22 Z1186 22),(R Z2591 u116 116),Z3663,(R u22 Z1186 22)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1277 121),Z2652,Z3775⟩,⟨(R u71 Z367 71),(R u100 Z1750 100),(R Z2883 u64 64),Z3931⟩,⟨(R u71 Z739 71),Z2057,(R (R Z3074 u58 58) u64 64),Z4092⟩,⟨Z969,Z2386,Z3386,Z969⟩⟩,⟨⟨(R u65 Z70 65),(R Z1391 u92 92),(R u101 Z2740 101),Z3826⟩,⟨(R u14 Z451 14),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u57 Z2921 57),Z3956⟩,⟨(R u96 Z803 96),Z2150,(R u121 Z3143 121),Z4124⟩,⟨(R (R Z1018 u92 92) u116 116),Z2470,Z3509,(R (R Z1018 u92 92) u116 116)⟩⟩,⟨⟨Z181,Z1572,(R (R Z2801 u86 86) u126 126),Z3868⟩,⟨Z525,(R u37 Z1906 37),(R u121 Z2939 121),Z3998⟩,⟨Z880,(R u44 Z2233 44),Z3260,(R Z4143 u107 107)⟩,⟨(R u7 Z1148 7),(R u121 Z2523 121),Z3612,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u96 (R Z1657 u92 92) 96),Z2837,Z3905⟩,⟨(R u14 Z605 14),(R u37 (R u7 Z1974 7) 37),(R u57 Z3002 57),(R (R Z4057 u93 93) u107 107)⟩,⟨Z935,Z2325,Z3322,Z4164⟩,⟨Z1201,Z2606,Z3675,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1346,Z2660,Z3783⟩,⟨Z386,Z1755,Z2888,Z3938⟩,⟨(R u71 Z751 71),(R u57 Z2070 57),(R (R (R Z3102 u92 92) u108 108) u116 116),Z4097⟩,⟨Z979,Z2401,Z3405,Z979⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1403,(R u22 Z2757 22),Z3830⟩,⟨Z470,(R u37 Z1880 37),(R u57 Z2926 57),(R Z3983 u93 93)⟩,⟨(R u1 Z823 1),(R Z2167 u108 108),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z4130⟩,⟨(R u22 Z1025 22),Z2485,Z3521,(R u22 Z1025 22)⟩⟩,⟨⟨(R u100 Z185 100),(R u96 Z1586 96),Z2806,Z3876⟩,⟨(R Z545 u107 107),Z1931,(R u121 Z2943 121),Z4040⟩,⟨(R u90 Z899 90),(R u44 Z2242 44),(R u96 Z3297 96),Z4148⟩,⟨(R u71 Z1163 71),(R Z2562 u58 58),Z3633,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u1 Z1678 1) 37),Z2845,Z3914⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u101 (R u71 Z2000 71) 101),(R u57 Z3012 57),(R Z4061 u93 93)⟩,⟨Z944,(R u62 Z2341 62),Z3332,Z944⟩,⟨(R u96 Z1225 96),Z2619,Z3696,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1365,Z2700,Z3795⟩,⟨Z410,(R Z1817 u107 107),(R Z2906 u116 116),Z3947⟩,⟨(R u14 Z769 14),(R u121 Z2096 121),(R u62 (R u57 Z3106 57) 62),Z4115⟩,⟨Z993,Z2418,Z3458,Z993⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1470 u30 30),(R u22 Z2766 22),Z3854⟩,⟨(R u90 Z482 90),(R u101 Z1891 101),(R u121 Z2931 121),Z3989⟩,⟨(R u65 Z847 65),(R u44 Z2177 44),Z3231,Z4134⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R u57 Z2490 57),Z3531,(R (R (R Z1074 u69 69) u86 86) u93 93)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1598,Z2813,Z3880⟩,⟨Z577,(R u101 Z1936 101),(R u121 Z2975 121),Z4044⟩,⟨(R u90 Z910 90),(R u37 Z2291 37),(R u96 Z3308 96),Z4153⟩,⟨(R u71 Z1175 71),(R Z2567 u58 58),Z3644,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1704 65) 101),Z2856,Z3922⟩,⟨(R (R u14 Z678 14) u30 30),Z2031,(R u121 Z3026 121),Z4084⟩,⟨Z950,Z2356,Z3339,Z950⟩,⟨(R Z1231 u86 86),(R Z2642 u116 116),Z3716,(R Z1231 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 (R u90 Z1270 90) 121),Z2648,Z3756⟩,⟨(R u7 Z342 7),Z1732,(R Z2880 u64 64),Z3927⟩,⟨(R u7 Z722 7),(R u100 Z2054 100),(R u121 Z3040 121),Z4089⟩,⟨Z961,(R (R Z2381 u78 78) u126 126),Z3382,Z961⟩⟩,⟨⟨(R u65 Z64 65),(R Z1388 u92 92),(R u101 Z2732 101),Z3823⟩,⟨(R u14 Z441 14),(R (R u100 Z1867 100) u116 116),(R Z2911 u116 116),Z3953⟩,⟨(R u96 Z794 96),(R u44 Z2119 44),(R u57 Z3117 57),Z4120⟩,⟨Z999,(R u44 Z2440 44),Z3501,Z999⟩⟩,⟨⟨(R Z163 u36 36),Z1568,(R u62 (R u22 Z2773 22) 62),Z3862⟩,⟨Z503,(R u101 Z1899 101),(R u121 Z2936 121),Z3994⟩,⟨(R u22 Z871 22),(R u44 Z2227 44),Z3257,(R Z4140 u107 107)⟩,⟨(R u7 Z1141 7),Z2511,Z3589,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z305 7),(R u96 (R u94 Z1646 94) 96),Z2832,Z3896⟩,⟨(R (R Z598 u92 92) u108 108),(R u37 (R u7 Z1962 7) 37),Z2999,(R Z4052 u93 93)⟩,⟨Z924,(R u101 Z2311 101),Z3318,Z4159⟩,⟨(R u22 Z1194 22),Z2592,Z3665,(R u22 Z1194 22)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u94 (R u90 Z1331 90) 94),Z2654,Z3776⟩,⟨(R u71 Z368 71),(R u100 Z1752 100),(R Z2884 u64 64),Z3932⟩,⟨(R u71 Z740 71),Z2061,(R (R Z3099 u108 108) u116 116),Z4094⟩,⟨Z970,Z2388,Z3388,Z970⟩⟩,⟨⟨(R u65 Z71 65),(R Z1392 u92 92),Z2753,Z3827⟩,⟨(R u14 Z453 14),(R u37 Z1873 37),(R u57 Z2922 57),Z3957⟩,⟨(R u96 Z804 96),(R Z2164 u108 108),(R (R Z3155 u93 93) u126 126),Z4125⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z2482 u108 108),Z3512,(R (R Z1020 u92 92) u116 116)⟩⟩,⟨⟨(R u100 Z182 100),(R Z1578 u32 32),(R (R Z2803 u86 86) u126 126),Z3873⟩,⟨Z531,(R u37 Z1908 37),(R u121 Z2940 121),(R Z4034 u93 93)⟩,⟨(R u22 Z883 22),(R u44 Z2235 44),Z3261,(R Z4144 u107 107)⟩,⟨(R u7 Z1149 7),(R u121 Z2525 121),Z3613,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1666 1) 37),Z2839,Z3906⟩,⟨(R u14 Z609 14),(R u101 (R u71 Z1988 71) 101),(R u57 Z3003 57),(R Z4058 u93 93)⟩,⟨Z938,Z2329,Z3323,Z4166⟩,⟨(R u96 Z1213 96),Z2615,Z3689,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1358,Z2662,Z3784⟩,⟨Z387,Z1758,Z2889,Z3940⟩,⟨Z754,(R u57 Z2074 57),(R (R (R Z3103 u92 92) u108 108) u116 116),Z4098⟩,⟨Z980,Z2404,Z3410,Z980⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1404,(R u22 Z2760 22),Z3833⟩,⟨(R u90 Z476 90),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z3985⟩,⟨Z833,Z2168,(R u62 (R (R Z3183 u30 30) u58 58) 62),Z4131⟩,⟨(R u22 Z1028 22),(R Z2486 u108 108),Z3524,(R u22 Z1028 22)⟩⟩,⟨⟨(R u100 Z186 100),(R u96 Z1588 96),Z2807,Z3877⟩,⟨Z546,(R u101 Z1932 101),(R u121 Z2944 121),Z4041⟩,⟨(R u90 Z904 90),Z2276,Z3298,Z4149⟩,⟨(R u71 Z1165 71),(R Z2563 u58 58),Z3635,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R u65 Z1692 65) 101),Z2847,Z3919⟩,⟨(R u14 Z654 14),Z2011,(R u57 Z3013 57),(R Z4062 u93 93)⟩,⟨Z945,(R u62 (R u14 Z2345 14) 62),Z3335,Z945⟩,⟨(R u96 Z1226 96),Z2639,Z3701,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1367,(R u37 Z2703 37),Z3801⟩,⟨(R u65 Z415 65),(R u100 Z1845 100),(R Z2907 u116 116),Z3949⟩,⟨(R u14 Z771 14),(R u121 Z2100 121),(R u62 (R u57 Z3110 57) 62),(R Z4116 u107 107)⟩,⟨Z994,Z2424,Z3469,Z994⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1553,(R u62 Z2767 62),Z3858⟩,⟨(R u90 Z486 90),(R u101 Z1892 101),(R u121 Z2932 121),Z3990⟩,⟨(R u65 Z851 65),(R u44 Z2179 44),(R Z3232 u64 64),Z4135⟩,⟨(R u22 Z1077 22),(R u57 Z2493 57),Z3534,(R u22 Z1077 22)⟩⟩,⟨⟨(R u14 Z262 14),(R Z1605 u93 93),Z2815,Z3881⟩,⟨(R Z593 u92 92),(R u101 Z1937 101),(R u121 (R u90 Z2976 90) 121),Z4045⟩,⟨(R Z913 u86 86),Z2299,(R u96 Z3309 96),Z4154⟩,⟨Z1177,(R Z2588 u116 116),Z3645,Z1177⟩⟩,⟨⟨Z334,Z1712,Z2858,(R Z3923 u107 107)⟩,⟨Z705,(R Z2033 u36 36),(R u121 Z3027 121),Z4085⟩,⟨Z952,Z2366,Z3341,Z952⟩,⟨(R u57 Z1248 57),(R Z2643 u116 116),Z3733,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u90 Z1271 90) 121),Z2649,Z3763⟩,⟨(R u7 Z343 7),(R Z1734 u36 36),(R Z2881 u64 64),Z3928⟩,⟨(R u7 Z725 7),(R u100 Z2055 100),(R Z3050 u107 107),Z4090⟩,⟨Z964,Z2382,Z3384,Z964⟩⟩,⟨⟨(R u65 Z65 65),(R Z1389 u92 92),(R u101 Z2734 101),Z3824⟩,⟨Z444,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z2919 57),Z3954⟩,⟨(R u96 Z801 96),(R Z2142 u58 58),(R u57 Z3118 57),Z4121⟩,⟨Z1002,(R u44 Z2442 44),Z3505,Z1002⟩⟩,⟨⟨Z178,Z1569,Z2780,Z3864⟩,⟨Z515,(R u101 Z1901 101),(R u121 Z2937 121),Z3995⟩,⟨(R u22 Z876 22),(R u44 Z2229 44),Z3258,(R Z4141 u107 107)⟩,⟨(R u7 Z1145 7),(R u121 Z2516 121),Z3591,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z306 7),(R u96 (R u94 Z1647 94) 96),Z2833,Z3899⟩,⟨Z599,(R u37 (R u7 Z1971 7) 37),(R u57 Z3000 57),(R Z4055 u93 93)⟩,⟨Z926,(R u101 Z2313 101),Z3319,Z4161⟩,⟨(R u22 Z1195 22),(R Z2593 u116 116),Z3668,(R u22 Z1195 22)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u90 Z1338 90) u92 92),Z2656,Z3778⟩,⟨(R u71 Z369 71),(R u100 Z1753 100),(R Z2885 u64 64),Z3933⟩,⟨(R u71 Z748 71),Z2064,(R (R Z3100 u92 92) u116 116),Z4095⟩,⟨Z974,Z2392,Z3390,Z974⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1393,Z2754,Z3828⟩,⟨(R u14 Z458 14),(R u37 Z1875 37),(R u57 Z2923 57),Z3959⟩,⟨(R Z806 u78 78),(R Z2165 u108 108),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4126⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z2483 u108 108),Z3515,(R (R Z1021 u92 92) u116 116)⟩⟩,⟨⟨(R u100 Z183 100),(R u96 Z1584 96),(R (R Z2804 u86 86) u126 126),Z3874⟩,⟨(R Z541 u107 107),(R u37 Z1909 37),(R u121 Z2941 121),Z4036⟩,⟨(R u90 Z892 90),(R u44 Z2236 44),Z3262,(R Z4146 u107 107)⟩,⟨(R u71 Z1158 71),(R u121 Z2529 121),Z3620,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z319 71),(R u37 (R u1 Z1672 1) 37),Z2841,(R Z3907 u93 93)⟩,⟨Z612,(R u101 (R u71 Z1997 71) 101),(R u57 Z3010 57),(R Z4059 u93 93)⟩,⟨Z940,Z2330,Z3327,Z940⟩,⟨Z1215,Z2616,Z3691,Z1215⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1363,Z2665,Z3786⟩,⟨(R u1 Z396 1),Z1763,Z2895,Z3943⟩,⟨Z758,(R u57 Z2080 57),(R (R (R Z3104 u92 92) u108 108) u116 116),Z4102⟩,⟨Z985,Z2411,Z3425,Z985⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1414,(R u62 (R u22 Z2762 22) 62),Z3835⟩,⟨(R u90 Z480 90),(R u101 Z1889 101),(R (R u57 Z2929 57) u58 58),Z3986⟩,⟨(R u65 Z840 65),(R Z2169 u108 108),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R Z4132 u107 107)⟩,⟨(R u22 Z1032 22),(R Z2487 u108 108),Z3525,(R u22 Z1032 22)⟩⟩,⟨⟨(R u100 Z187 100),(R u96 Z1589 96),Z2808,Z3878⟩,⟨(R u44 Z555 44),(R u101 Z1933 101),(R u121 Z2945 121),(R Z4042 u107 107)⟩,⟨(R u90 Z905 90),(R u37 Z2278 37),(R u96 Z3299 96),Z4150⟩,⟨(R u71 Z1172 71),(R Z2565 u58 58),Z3639,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 (R u65 Z1698 65) 101),Z2850,Z3920⟩,⟨(R u14 Z659 14),Z2025,(R u57 Z3014 57),(R Z4064 u93 93)⟩,⟨Z947,(R u62 (R u14 Z2348 14) 62),Z3336,Z947⟩,⟨Z1227,Z2640,Z3703,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1381,(R u37 Z2716 37),Z3806⟩,⟨(R u65 Z418 65),(R u100 Z1848 100),(R Z2908 u116 116),Z3950⟩,⟨(R Z783 u32 32),(R u121 Z2109 121),(R u62 (R u57 Z3111 57) 62),(R Z4117 u107 107)⟩,⟨Z995,(R Z2430 u107 107),Z3472,Z995⟩⟩,⟨⟨Z141,Z1564,(R u62 (R u22 Z2768 22) 62),Z3859⟩,⟨Z493,(R u101 Z1895 101),(R u121 Z2933 121),(R Z3991 u107 107)⟩,⟨Z859,Z2196,(R Z3233 u64 64),Z4136⟩,⟨(R (R u22 Z1098 22) u30 30),(R u57 Z2497 57),Z3572,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u96 (R u94 Z1634 94) 96),Z2824,Z3882⟩,⟨(R (R Z595 u92 92) u108 108),(R u101 Z1939 101),(R u121 Z2980 121),Z4046⟩,⟨Z917,(R u101 Z2304 101),(R u96 Z3310 96),Z4155⟩,⟨Z1182,(R Z2589 u116 116),Z3651,Z1182⟩⟩,⟨⟨(R u7 Z338 7),Z1729,Z2859,(R Z3924 u107 107)⟩,⟨(R u7 Z713 7),(R u100 Z2048 100),(R u121 Z3029 121),Z4086⟩,⟨Z954,(R (R Z2378 u78 78) u126 126),Z3352,Z954⟩,⟨(R u57 Z1251 57),(R Z2644 u116 116),Z3752,(R u57 Z1251 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
