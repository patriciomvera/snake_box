import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2366292 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1106044) (lf 155653) (lf 155653)) (lf 8265006124671490523280) (lf 1614019) (lf 62129722662957)) (node (node (lf 112709673787525) (lf 15436447788) (lf 112709673787525) (lf 112709673787525)) (lf 128104984289447) (lf 7315496973) (lf 3195139)) (node (node (lf 46732801122309) (lf 125357748158536) (lf 46732801122309) (lf 46732801122309)) (lf 62126769446957) (lf 123709622509721) (lf 3391797)) (node (lf 85837127663781805736230924) (lf 12953526425) (lf 9445746396616225063072) (lf 3195245))) (node (node (node (lf 2483134469) (lf 15436283928) (lf 2483134469) (lf 2483134469)) (lf 55528357437477) (lf 125908377247941) (lf 130307430383788)) (node (node (lf 9961593105864873607174) (lf 12080611380) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11678343330) (lf 1695943) (lf 3195149)) (node (node (lf 117110136348821) (lf 1015887) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 68725987057755) (lf 3178821)) (node (lf 4228112411) (lf 33539064504365) (lf 127558718357668) (lf 3449251))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (lf 125905692598437) (lf 12101532526851584983048) (lf 13577312604388730732592)) (node (node (lf 11879456909) (lf 109964048269376) (lf 11879456909) (lf 11879456909)) (lf 1062944631225090188) (lf 132505178579089) (lf 3424537)) (node (node (lf 1253401) (lf 15033401440) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 121510330736797) (lf 3293515)) (node (lf 53328528793625) (lf 1564735) (lf 7047258185) (lf 10469212167))) (node (node (node (lf 110510650499205) (lf 125355600674856) (lf 110510650499205) (lf 110510650499205)) (lf 11745419427) (lf 876621) (lf 1711436585126035516)) (node (node (lf 10403111059) (lf 1753155) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 120960776315028) (lf 3227943)) (node (lf 7969822190145161560200) (lf 12752044182) (lf 1585320401457250336) (lf 3211615)) (node (lf 106113677910169) (lf 11806208975238779568176) (lf 132506789159081) (lf 13422878792)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 1306066984232058915) (lf 55530236715013) (lf 68726792429645)) (node (node (lf 112710479093893) (lf 105565196386356) (lf 112710479093893) (lf 112710479093893)) (lf 8560081976655523119240) (lf 14027432077) (lf 3285391)) (node (node (lf 117108257235091) (lf 14227767375) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446929) (lf 119311307448473) (lf 3522869)) (node (lf 121506572181645) (lf 101716973658265) (lf 57731139018789) (lf 3285391))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (lf 55528894341157) (lf 8412634141899923931268) (lf 1648378493627121710)) (node (node (lf 1302663) (lf 13422362682) (lf 1302663) (lf 1302663)) (lf 59926672416805) (lf 62128917192781) (lf 3211535)) (node (node (lf 7822230220957683957892) (lf 125358553464916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132504104607913) (lf 68725987057749) (lf 3211591)) (node (lf 10805829787) (lf 68723570860077) (lf 131407277777063) (lf 3187075))) (node (node (node (lf 1368199) (lf 94569274638376) (lf 1368199) (lf 1368199)) (lf 99517413499013) (lf 119310502125765) (lf 9445818464107210014896)) (node (node (lf 14026940553) (lf 14362869824) (lf 14026940553) (lf 14026940553)) (lf 3288719399) (lf 132506252353681) (lf 3277083)) (node (node (lf 10330428900450345598996) (lf 16108011632) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101167217803412) (lf 121510263619740) (lf 3244369)) (node (lf 35736342732817) (lf 1432179320012783646) (lf 7584161833) (lf 11543085063))) (node (node (node (lf 92919001391241) (lf 98967589650476) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 12175328519692063703106) (lf 1958111)) (node (node (lf 29138736029715) (lf 15301640259) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 122610110881943) (lf 3424553)) (node (lf 50031738707987) (lf 4362543157) (lf 123710025179345) (lf 3408225)) (node (lf 123705863938201) (lf 11806208974138999439392) (lf 7315742763) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 93469629776035) (lf 97926681079912863791333380) (lf 110016824881924623630434348)) (node (node (lf 139271) (lf 12080242740) (lf 139271) (lf 139271)) (lf 1400875) (lf 15906611405) (lf 3416479)) (node (node (lf 86321931657349) (lf 15033172047) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783085) (lf 977398781112287384) (lf 3309887)) (node (lf 990879889489084556) (lf 1414164371881812010) (lf 13134568226422339960868) (lf 3441009))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 95119098552483) (lf 127008023060679) (lf 16040911023)) (node (node (lf 1187857) (lf 1753146) (lf 1187857) (lf 1187857)) (lf 90673421238059478307651620) (lf 101553310987325458780586000) (lf 3326223)) (node (node (lf 10268893331) (lf 15034138720) (lf 10268893331) (lf 10268893331)) (lf 8855301943827497320592) (lf 68725987057693) (lf 3424585)) (node (lf 10671579287) (lf 68723839311925) (lf 130857454854310) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 11274838056) (lf 22541666230281) (lf 22541666230281)) (lf 8412490009117514285188) (lf 8560262142083443769540) (lf 9445818463007429755056)) (node (node (lf 7674638256168252833928) (lf 131954281152576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 51132995510293) (lf 3277089)) (node (lf 88520954929301) (lf 12819308695) (lf 15101321431) (lf 3424597)) (node (lf 53330676293657) (lf 12953575599) (lf 128108608659657) (lf 475143))) (node (node (node (lf 6198790635083801870468) (lf 13087637548) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727649128485) (lf 1679437) (lf 140753462083774)) (node (node (lf 46732801122323) (lf 16107044931) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622125) (lf 122060287959190) (lf 3326251)) (node (lf 10604478619) (lf 35737953443865) (lf 141302345474209) (lf 3391845)) (node (lf 106113677861009) (lf 1153027620231119024) (lf 62129722712165) (lf 15033491552)))) (node (node (node (node (lf 873787397950718084) (lf 116558433779736) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528088969251) (lf 112713432342661) (lf 132507057627309)) (node (node (lf 253959) (lf 123157382692916) (lf 253959) (lf 253959)) (lf 58827831861283) (lf 647239) (lf 3547567)) (node (node (lf 117108257235077) (lf 1884239) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607919) (lf 6241869851) (lf 3440961)) (node (lf 2214846491) (lf 35738222026805) (lf 130307497435301) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 13892812828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 1646665) (lf 62129454063665)) (node (node (lf 3288604689) (lf 16107044922) (lf 3288604689) (lf 3288604689)) (lf 97318390243469) (lf 132505178579145) (lf 3211543)) (node (node (lf 10671546515) (lf 1753212) (lf 10671546515) (lf 10671546515)) (lf 1387141674337476644) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 1318945) (lf 68723570810925) (lf 1908841) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 13892911144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11342766243) (lf 8560262142083443769480) (lf 208915598770268)) (node (node (lf 1812127763) (lf 1597519) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 186922681532436) (lf 3457315)) (node (lf 7969714099905612644488) (lf 12752191654) (lf 1843297) (lf 3178845)) (node (lf 87046201075363972919820304) (lf 1581121) (lf 128108608430249) (lf 1597447))) (node (node (node (lf 24740957921293) (lf 116559775957036) (lf 24740957921293) (lf 24740957921293)) (lf 89464347826477860678582280) (lf 6241755205) (lf 141303419248833)) (node (node (lf 29138736029701) (lf 13422420040) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605737) (lf 123709622509781) (lf 3244337)) (node (lf 51131384602653) (lf 12953526453) (lf 8302034753247350751392) (lf 3539301)) (node (lf 7084274890716363292816) (lf 1153027619828400288) (lf 59930565189677) (lf 1884295))))) (node (node (node (node (node (lf 286739) (lf 85772107743256) (lf 286739) (lf 286739)) (lf 1335331) (lf 1630403) (lf 68727060930637)) (node (node (lf 95118293082253) (lf 131952938975276) (lf 95118293082253) (lf 95118293082253)) (lf 97318121808009) (lf 14027432133) (lf 3227907)) (node (node (lf 83418980732527781374738436) (lf 15436677192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416572945) (lf 119311441666201) (lf 3424565)) (node (lf 121506840682651) (lf 12416524441) (lf 1876069) (lf 3244397))) (node (node (node (lf 2483200005) (lf 131951596797976) (lf 2483200005) (lf 2483200005)) (lf 29139809902597) (lf 117111747289221) (lf 1957999)) (node (node (lf 1187975) (lf 12885426234) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 1827023) (lf 3244301)) (node (node (lf 117110136283269) (lf 1695868) (lf 117110136283269) (lf 117110136283269)) (lf 132504104607917) (lf 68725718605909) (lf 3195205)) (node (lf 4228112407) (lf 33539064504349) (lf 129757741613220) (lf 3473785))) (node (node (node (lf 581639) (lf 15436316700) (lf 581639) (lf 581639)) (lf 99517145063557) (lf 12101532530700077023240) (lf 132507192074417)) (node (node (lf 14026940557) (lf 12885549120) (lf 14026940557) (lf 14026940557)) (lf 1062946280693858444) (lf 132506252353737) (lf 3490073)) (node (node (lf 18143619768329) (lf 15436906596) (lf 18143619768329) (lf 18143619768329)) (lf 101716973625493) (lf 123160135106764) (lf 3342667)) (node (lf 53330676293663) (lf 35738356244527) (lf 7047258153) (lf 10470088732))) (node (node (node (lf 92919001325701) (lf 15436415016) (lf 92919001325701) (lf 92919001325701)) (lf 15503515811) (lf 745551) (lf 2105583)) (node (node (lf 84672462880915) (lf 1753283) (lf 84672462880915) (lf 84672462880915)) (lf 12819226795) (lf 118761551593620) (lf 3309863)) (node (lf 1269787) (lf 1515577) (lf 1585320401323032608) (lf 3277151)) (node (lf 123708011454623) (lf 11806208975238779568160) (lf 1049465172316979368) (lf 1105999)))) (node (node (node (node (lf 1335429) (lf 10201022488) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 55531042086981) (lf 68726792429613)) (node (node (lf 112711552966797) (lf 12080144436) (lf 112711552966797) (lf 112711552966797)) (lf 8560118005452542083208) (lf 14832738501) (lf 3293443)) (node (node (lf 99516339626131) (lf 14228774996) (lf 99516339626131) (lf 99516339626131)) (lf 91882494582086001678942224) (lf 123709622395033) (lf 3359035)) (node (lf 720662262378037388) (lf 106115288604825) (lf 59930162274341) (lf 3309935))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 55528894275589) (lf 8412670172895966150788) (lf 16175194343)) (node (node (lf 1433735) (lf 647226) (lf 1433735) (lf 1433735)) (lf 59927477755949) (lf 62128917192777) (lf 3244303)) (node (node (lf 1237015) (lf 15436775508) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 53332555767837) (lf 3227975)) (node (lf 10805829783) (lf 68723570860061) (lf 128108608413863) (lf 3219847))) (node (node (node (lf 1630343) (lf 98967321215016) (lf 1630343) (lf 1630343)) (lf 125906229502117) (lf 119311039013063) (lf 8892402629997261095088)) (node (node (lf 11879587985) (lf 123158187999296) (lf 11879587985) (lf 11879587985)) (lf 4228259887) (lf 8265082710607389065360) (lf 3522845)) (node (node (lf 10330428896601853558792) (lf 1884284) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12148048020) (lf 1826911) (lf 3293521)) (node (lf 53330676293661) (lf 12953575599) (lf 62129453998121) (lf 11543830572))) (node (node (node (lf 110511187435657) (lf 11543199788) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663433) (lf 1695949) (lf 1958079)) (node (node (lf 46730922074131) (lf 15302418532) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 119311441649815) (lf 3457321)) (node (lf 10404368998033204142098) (lf 31339638497305) (lf 123710025179297) (lf 3440993)) (node (lf 106113677893777) (lf 141300197695665) (lf 7449960491) (lf 1753095)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 97926681115943859833552900) (lf 110016824868412175078228012)) (node (node (lf 253969) (lf 13893009460) (lf 253969) (lf 253969)) (lf 32438747504683) (lf 14832738445) (lf 3449251)) (node (node (lf 99516339658901) (lf 15034081376) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 1008925627905540248) (lf 3326271)) (node (lf 990878240020267148) (lf 1414164371881811994) (lf 1603338648727093284) (lf 3457393))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (lf 99517145063587) (lf 7896134315035445444742) (lf 1080995317645164718)) (node (node (lf 2214731785) (lf 15033172026) (lf 2214731785) (lf 2214731785)) (lf 90673421238059478307651596) (lf 101553901283135817486237712) (lf 3490065)) (node (node (lf 118207768879251) (lf 15302574180) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497287824) (lf 68725718556749) (lf 3457353)) (node (lf 12819095707) (lf 35738221912093) (lf 127558852591782) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 13087604776) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 7969930299079227113608) (lf 860217)) (node (node (lf 1204243) (lf 12885917760) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 186923151433796) (lf 3326241)) (node (lf 84122774184073) (lf 12416508055) (lf 15101321375) (lf 3473749)) (node (lf 53330676293649) (lf 12953575583) (lf 128108608659625) (lf 1105978))) (node (node (node (lf 7379382255801213173892) (lf 109962706092076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 57727649128457) (lf 5436448837) (lf 17248952545)) (node (node (lf 15944596496389) (lf 16107724912) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622121) (lf 118761685827734) (lf 3440941)) (node (lf 10604470418) (lf 4362543145) (lf 123709622460577) (lf 3424613)) (node (lf 123705863905425) (lf 1153027620231119008) (lf 68727060930667) (lf 15301640199)))) (node (node (node (node (lf 1089541) (lf 14362542104) (lf 1089541) (lf 1089541)) (lf 55528894275619) (lf 125908377215173) (lf 130307497500845)) (node (node (lf 385055) (lf 125356405981236) (lf 385055) (lf 385055)) (lf 10994736874783114616866) (lf 778319) (lf 3178761)) (node (node (lf 117110136316053) (lf 1884367) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 6376087579) (lf 3506497)) (node (lf 2214846487) (lf 35738222026797) (lf 129757943210180) (lf 3375481))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 125906229436579) (lf 57729796874309) (lf 13577312605488510992464)) (node (node (lf 5436088337) (lf 1015866) (lf 5436088337) (lf 5436088337)) (lf 792728653582860428) (lf 114912724066449) (lf 3227927)) (node (node (lf 14429642899) (lf 125359358771296) (lf 14429642899) (lf 14429642899)) (lf 1387141674337476628) (lf 123709890928845) (lf 3195211)) (node (lf 18144022470681) (lf 68723570810909) (lf 7584161893) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 116559507521576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127004935774371) (lf 8560262142083443753096) (lf 208915598770236)) (node (node (lf 1234000593027235859) (lf 1695939) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11879702695) (lf 1531274456545656852) (lf 3178789)) (node (lf 7969822190145161576596) (lf 12752191638) (lf 53332555735073) (lf 3244381)) (node (lf 88521357631641) (lf 35738356260913) (lf 132506789388489) (lf 1105987))) (node (node (node (lf 24740957888517) (lf 14362705964) (lf 24740957888517) (lf 24740957888517)) (lf 89464347826477860678565896) (lf 7315497029) (lf 141303352131776)) (node (node (lf 46730922074117) (lf 116561655005256) (lf 46730922074117) (lf 46730922074117)) (lf 26941055115281) (lf 119311441764553) (lf 3309873)) (node (lf 85837127537679366701088780) (lf 12416622761) (lf 9445746397716005191840) (lf 3359083)) (node (lf 8264866511433774596240) (lf 1597507) (lf 68726792478765) (lf 16107044871))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369177608216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2617548835) (lf 1613893) (lf 68727060930605)) (node (node (lf 112710479126669) (lf 11543740460) (lf 112710479126669) (lf 112710479126669)) (lf 6789194545579406164104) (lf 14832771277) (lf 3252619)) (node (node (lf 86321931657363) (lf 131954818023496) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 123709622493385) (lf 3473717)) (node (lf 86322065875085) (lf 106115288703145) (lf 59930430971973) (lf 3309933))) (node (node (node (lf 4630683653) (lf 10201563160) (lf 4630683653) (lf 4630683653)) (lf 55528894308389) (lf 125908377182341) (lf 62129856929839)) (node (node (lf 1302673) (lf 548922) (lf 1302673) (lf 1302673)) (lf 26941055131661) (lf 1958095) (lf 3326221)) (node (node (lf 6641530511650192507012) (lf 14363033684) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833297) (lf 68725718605853) (lf 3227973)) (node (lf 6375596055) (lf 68723570860085) (lf 1062977070777794724) (lf 3506553))) (node (node (node (lf 1122439) (lf 131951865233436) (lf 1122439) (lf 1122439)) (lf 125906229469349) (lf 12101532530700077006856) (lf 141303419314353)) (node (node (lf 10805715081) (lf 13893107776) (lf 10805715081) (lf 10805715081)) (lf 1433647) (lf 123709085524113) (lf 3522841)) (node (node (lf 18143619751945) (lf 131956697071716) (lf 18143619751945) (lf 18143619751945)) (lf 12349513892) (lf 123160135106716) (lf 3178833)) (node (lf 35736342732825) (lf 35738356244511) (lf 57731139051561) (lf 11274616839))) (node (node (node (lf 110511187370117) (lf 131952670539816) (lf 110511187370117) (lf 110511187370117)) (lf 15503581351) (lf 876623) (lf 2105567)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 120960574849172) (lf 3326247)) (node (lf 32437673631771) (lf 35737953542185) (lf 123710025212121) (lf 3318163)) (node (lf 88521223381137) (lf 11806208975238779502624) (lf 1080992018976014504) (lf 1695879)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 11476967587) (lf 55531042021381) (lf 68726792233005)) (node (node (lf 918820095555379332) (lf 13087703092) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123400) (lf 15906480325) (lf 3326211)) (node (node (lf 117108525670547) (lf 1753167) (lf 117108525670547) (lf 117108525670547)) (lf 91882494649641645491191824) (lf 1008925627905638600) (lf 3178813)) (node (lf 8117288054694580748428) (lf 864792845361676440) (lf 1603340847951945796) (lf 3342703))) (node (node (node (lf 13221568645) (lf 10469457948) (lf 13221568645) (lf 13221568645)) (lf 88255274378863047984037892) (lf 1630279) (lf 132507192058031)) (node (node (lf 1433759) (lf 1695802) (lf 1433759) (lf 1433759)) (lf 59927477723173) (lf 53331750363153) (lf 3260687)) (node (node (lf 17044108140563) (lf 131955623329876) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607889) (lf 68725987057741) (lf 3342663)) (node (lf 12819112095) (lf 35738221977645) (lf 131407143297191) (lf 3375485))) (node (node (node (lf 1122313) (lf 11274764328) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 114912455614601) (lf 9445818464107209818288)) (node (node (lf 14027071633) (lf 125357211287616) (lf 14027071633) (lf 14027071633)) (lf 7449485359) (lf 8855378520966094717072) (lf 3178785)) (node (node (lf 10330428900450345598984) (lf 16107143280) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101167217803412) (lf 53332690034719) (lf 3342673)) (node (lf 35736342700049) (lf 12953575583) (lf 7047028777) (lf 12080021511))) (node (node (node (lf 110512261177481) (lf 105564659515436) (lf 110512261177481) (lf 110512261177481)) (lf 31339370061861) (lf 1679555) (lf 1827007)) (node (node (lf 29139004465171) (lf 1884227) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 122609976533143) (lf 3522857)) (node (lf 10404369013426501148690) (lf 3825639465) (lf 123710025113761) (lf 3490145)) (node (lf 123705863938193) (lf 141300197630113) (lf 1630363545496281130) (lf 1753223)))) (node (node (node (node (lf 1597587) (lf 10201194520) (lf 1597587) (lf 1597587)) (lf 24741763391523) (lf 117111747322053) (lf 132507057823949)) (node (node (lf 385041) (lf 116560312827956) (lf 385041) (lf 385041)) (lf 32438613270563) (lf 15906480269) (lf 3482023)) (node (node (lf 117108525703317) (lf 15301640271) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 1008925627771322520) (lf 3350935)) (node (lf 990879889489035404) (lf 1414163272302936090) (lf 13134568226422339960868) (lf 3482023))) (node (node (node (lf 13221666949) (lf 109961632350236) (lf 13221666949) (lf 13221666949)) (lf 125905424130211) (lf 8486430125394151096454) (lf 1974385)) (node (node (lf 3288473609) (lf 15301640250) (lf 3288473609) (lf 3288473609)) (lf 90673421238059478307602444) (lf 101553901350691461298487312) (lf 3391763)) (node (node (lf 10671562903) (lf 1884374) (lf 10671562903) (lf 10671562903)) (lf 1482805) (lf 68725718556701) (lf 3490121)) (node (lf 12819095703) (lf 68723839311917) (lf 1071984270166769830) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 109962437656616) (lf 40134926016521) (lf 40134926016521)) (lf 25841275035683) (lf 8560226109437932765320) (lf 25233784888)) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 1531274456545656852) (lf 3359011)) (node (lf 119307280507029) (lf 12819161239) (lf 14967038111) (lf 3490133)) (node (lf 87045020344130017658339344) (lf 1564847) (lf 132506789404873) (lf 12885426183))) (node (node (node (lf 7379454313395251101828) (lf 11543371820) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 89464347826477860678582308) (lf 6241787981) (lf 17248952513)) (node (node (lf 29139004497941) (lf 1015875) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 999917878962077846) (lf 3522861)) (node (lf 1286173) (lf 4362543129) (lf 141302345441441) (lf 3457381)) (node (lf 123708011454617) (lf 1153027620231053472) (lf 62129722712109) (lf 15301927012)))) (node (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (lf 29140078370853) (lf 117111478853765) (lf 131957302001868)) (node (node (lf 647199) (lf 15436513332) (lf 647199) (lf 647199)) (lf 96218878664867) (lf 909391) (lf 3227913)) (node (node (lf 99516339626117) (lf 16107044943) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 1810525) (lf 3522881)) (node (lf 4228128799) (lf 35738222026781) (lf 129757943210148) (lf 3408249))) (node (node (node (lf 73735) (lf 14362574876) (lf 73735) (lf 73735)) (lf 99517413531813) (lf 57729259970569) (lf 13577312605488510992432)) (node (node (lf 5436219409) (lf 12885450816) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907620) (lf 132506252353741) (lf 3277079)) (node (node (lf 14429708439) (lf 15436873824) (lf 14429708439) (lf 14429708439)) (lf 1387139475112755220) (lf 123709890928797) (lf 3244363)) (node (lf 35736342749213) (lf 68723570745373) (lf 62129454227529) (lf 10200743943))) (node (node (node (lf 79791760605864921497911300) (lf 14362673192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745435815) (lf 647245) (lf 208915598639164)) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 121510330671253) (lf 3227941)) (node (lf 7969822186296669536392) (lf 12349390998) (lf 1585320401457348688) (lf 3277149)) (node (lf 106113677910173) (lf 35738356260897) (lf 132506789388457) (lf 1597575))) (node (node (node (lf 9887797112474236461060) (lf 123156845821996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318121824421) (lf 5167947789) (lf 3162371)) (node (node (lf 46732801155093) (lf 14362935368) (lf 46732801155093) (lf 46732801155093)) (lf 62125695672361) (lf 119311441764505) (lf 3326257)) (node (lf 85837127663781805736280084) (lf 12416622745) (lf 9445746397716005126304) (lf 3457387)) (node (lf 8265006124671624773784) (lf 565315) (lf 68727060930661) (lf 16107233392))))) (node (node (node (node (node (lf 1106053) (lf 94568200896536) (lf 1106053) (lf 1106053)) (lf 2885984291) (lf 55531042054213) (lf 62129722466349)) (node (node (lf 95118293049477) (lf 12080070708) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123428) (lf 15906513101) (lf 3260675)) (node (node (lf 99516071190675) (lf 13422788680) (lf 99516071190675) (lf 99516071190675)) (lf 62125695639569) (lf 123709622493337) (lf 3506485)) (node (lf 88521223348365) (lf 106115288703129) (lf 59930430971941) (lf 3211631))) (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 55528088969221) (lf 7822338331541218279556) (lf 1648379043718479918)) (node (node (lf 1433745) (lf 1597498) (lf 1433745) (lf 1433745)) (lf 59926403964965) (lf 1712209) (lf 3162383)) (node (node (lf 7822122132367603810436) (lf 123159530176596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 53332555767885) (lf 3342661)) (node (lf 6375858207) (lf 33539064438813) (lf 131407277777095) (lf 3539321))) (node (node (node (lf 1237127) (lf 10469998620) (lf 1237127) (lf 1237127)) (lf 125905424130181) (lf 114912455614661) (lf 9445818464107210014928)) (node (node (lf 11879456905) (lf 116561118134336) (lf 11879456905) (lf 11879456905)) (lf 3288719403) (lf 132505178546321) (lf 3195163)) (node (node (lf 84626873552489231146975240) (lf 15301836900) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12349513876) (lf 123160135041180) (lf 3211601)) (node (lf 53328528777241) (lf 1432179870104141854) (lf 7584161865) (lf 11275395112))) (node (node (node (lf 110512261111941) (lf 11275305000) (lf 110512261111941) (lf 110512261111941)) (lf 8486285992611741450374) (lf 876635) (lf 2105535)) (node (node (lf 15944596496403) (lf 15033983072) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 990910679573102740) (lf 3408169)) (node (lf 32437539397651) (lf 35737953542169) (lf 123710025212113) (lf 3342687)) (node (lf 106113677893785) (lf 11806208975238511067168) (lf 7449976939) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 97926090784102505085681668) (lf 110016382146554406048989228)) (node (node (lf 918828891648401540) (lf 109963242962996) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034107016) (lf 13758931085) (lf 3350935)) (node (node (lf 117110136283283) (lf 1753295) (lf 117110136283283) (lf 117110136283283)) (lf 97318524526761) (lf 1008925627905638552) (lf 3277119)) (node (lf 990879889489084564) (lf 34638710399019) (lf 1603340847951945764) (lf 3408241))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (lf 88255274414894044026257412) (lf 1468216364241534982) (lf 16175194287)) (node (node (lf 927837191354318982) (lf 14227767354) (lf 927837191354318982) (lf 927837191354318982)) (lf 90671650296583557193433100) (lf 62128917192721) (lf 3293455)) (node (node (lf 1252017190627065862) (lf 14228095060) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 7084346957107568115856) (lf 53332555702301) (lf 3408201)) (node (lf 14966595743) (lf 35738221977629) (lf 130857454854342) (lf 3391869))) (node (node (node (lf 22541666164741) (lf 105564391079976) (lf 22541666164741) (lf 22541666164741)) (lf 6641602578041397330052) (lf 128107668906181) (lf 9445818464106941382832)) (node (node (lf 14027202705) (lf 15436611648) (lf 14027202705) (lf 14027202705)) (lf 4228243499) (lf 1744981) (lf 3211553)) (node (lf 10330428900450345582600) (lf 12819308711) (lf 1576312102422429726) (lf 3391829)) (node (lf 53328528744465) (lf 1581247) (lf 132506789404901) (lf 12080701492))) (node (node (node (lf 110512261243017) (lf 11543273516) (lf 110512261243017) (lf 110512261243017)) (lf 26940786647049) (lf 13826097346) (lf 16040845503)) (node (node (lf 46731190509587) (lf 1884355) (lf 46731190509587) (lf 46731190509587)) (lf 26941189365801) (lf 122060287959238) (lf 3309867)) (node (lf 87421711769747) (lf 3825639449) (lf 141302345474265) (lf 3514795)) (node (lf 123708011454621) (lf 869299194036617376) (lf 1941613) (lf 15033171975)))) (node (node (node (node (lf 1597603) (lf 13892780056) (lf 1597603) (lf 1597603)) (lf 29139809902627) (lf 125907840344261) (lf 132507057823917)) (node (node (lf 647185) (lf 14362771508) (lf 647185) (lf 647185)) (lf 58827831877675) (lf 663631) (lf 3514795)) (node (node (lf 99516071190661) (lf 15302516836) (lf 99516071190661) (lf 99516071190661)) (lf 132503030849705) (lf 6376104027) (lf 3408193)) (node (lf 1302559) (lf 1414164371814563866) (lf 130307766132933) (lf 3539313))) (node (node (node (lf 13221798021) (lf 10469629980) (lf 13221798021) (lf 13221798021)) (lf 99517413499043) (lf 8486466157489704943750) (lf 62129722499121)) (node (node (lf 5435957257) (lf 1884218) (lf 5435957257) (lf 5435957257)) (lf 97318390292621) (lf 123709085556937) (lf 3178773)) (node (node (lf 14429659287) (lf 16107880560) (lf 14429659287) (lf 14429659287)) (lf 31339638464533) (lf 68725718491165) (lf 3539273)) (node (lf 8191210140627843104918) (lf 68723839311901) (lf 130857387475110) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 11274936360) (lf 40134926082057) (lf 40134926082057)) (lf 1324083581831888902) (lf 8560262138234951729288) (lf 68726792364093)) (node (node (lf 1812111379) (lf 13423370312) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 186923151433748) (lf 3391779)) (node (lf 6789122479188201341064) (lf 104465954029718) (lf 1008928926440472734) (lf 3539285)) (node (lf 87046200935750735069642768) (lf 1564831) (lf 132506789404841) (lf 12886007872))) (node (node (node (lf 1155085) (lf 13892943916) (lf 1155085) (lf 1155085)) (lf 89464347826474012186542088) (lf 7315529805) (lf 17248821441)) (node (node (lf 46731190542357) (lf 1597564) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446959) (lf 122060220711062) (lf 3178801)) (node (lf 33537319477269) (lf 3825541145) (lf 9445746397716005191888) (lf 3506533)) (node (lf 123708011454609) (lf 9445602264933327044768) (lf 68726792478821) (lf 1884167)))) (node (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (lf 24741763391493) (lf 125907571875973) (lf 131957301805228)) (node (node (lf 647215) (lf 131953475846196) (lf 647215) (lf 647215)) (lf 11678351531) (lf 1712335) (lf 3178765)) (node (node (lf 117108525670533) (lf 16107823216) (lf 117108525670533) (lf 117108525670533)) (lf 132503030833321) (lf 53332555817045) (lf 3547567)) (node (lf 2080595991) (lf 68723839311931) (lf 1062977070777794724) (lf 3424633))) (node (node (node (lf 188423) (lf 123155772080156) (lf 188423) (lf 188423)) (lf 95119098552453) (lf 12101532530700077023300) (lf 13577312605488242360368)) (node (node (lf 82209907429036952849055752) (lf 13087801408) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1062946280693907596) (lf 123709085556881) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 131956428636256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674136010772) (lf 123709890863261) (lf 3260747)) (node (lf 35736342749209) (lf 95509714830349899516968988) (lf 62129454227497) (lf 10201653272))) (node (node (node (lf 84122371432581) (lf 123156577386536) (lf 84122371432581) (lf 84122371432581)) (lf 15503532199) (lf 745549) (lf 1711436585126035516)) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 120960776315076) (lf 3211559)) (node (lf 7969822190145161576584) (lf 104465954029718) (lf 1585320401457348640) (lf 3162463)) (node (lf 123705863954589) (lf 35738356162593) (lf 128108474212521) (lf 13422362631))) (node (node (node (lf 9887797121270329483268) (lf 125355869110316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121824393) (lf 7315628109) (lf 3187075)) (node (node (lf 46732801187861) (lf 123158724870216) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605713) (lf 123709622509769) (lf 3375413)) (node (lf 85837127663781805736280076) (lf 12953526441) (lf 9445746397715736690848) (lf 3178861)) (node (lf 8265006124671624741008) (lf 581699) (lf 62129722662989) (lf 1015815))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253e4a185bb1291 0x134a4a8c41b09bd 0x97c1464953880e 0x7bc1fa49558bae) (w 0x7b40ef80ae92af 0x8f412585e292b3 0x1ea437b45e38586 0x1ec4380495b8d4e)) (q (w 0x1e724afc79d12bb 0x258e3d789618f62 0x2596264832b0c9d 0x1cf24b3c6930e05) (w 0x1423486830f32 0x25ae3d8874e92d3 0x1dd238ec6990e39 0x25be382896d8f2a))) (q (q (w 0x1a1434149718b1e 0x1eac3544683800a 0x1a1600280a10d02 0x5f403d816702ca) (w 0x1e8438c407b8302 0xf8c0bec79f02cf 0x2400982508303 0xa3c064865092e7)) (q (w 0x15f24bac5dd0656 0x9144ba49778992 0x25e63d887ae92eb 0xf8c32e897b8e2e) (w 0x25fe4bd83e292fb 0xa824bec1d112f9 0x83616182bf041a 0x1eca34bc6970ea9)))) (q (q (q (w 0x185c2ce498192ce 0x185c125859c9307 0x261e20284d8930b 0x26260f181f7015d) (w 0x3424c5c32307e9 0x87419c498d8106 0x2646298855e931f 0x1a3e050868f0d61)) (q (w 0x4841a546b18e5a 0x1a9c3d4869a8e5b 0x197202ec0a100ba 0x1a5c383469b8a6a) (w 0xce42c484d29327 0x1ecc34987030ea2 0x1ec435f45898cba 0x265e0a589958e02))) (q (q (w 0xcec4ccc6990e11 0x267629f846e9337 0x16c24cfc1c507d1 0x1e843cf49a18ba6) (w 0x269608783469347 0x1da24d3c9790f1d 0x26ae3d789a98f62 0x1dbc3b649ad8abe)) (q (w 0x26be4bd83e88edb 0x4fa4d8c53d09c1 0x26ce1ac835d036a 0x11a435487ab0e75) (w 0x1f4c00c49b58142 0x1e843b949b7914e 0x1fa448580ae9373 0x237e46f80189377))))) (q (q (q (q (w 0x1e724dec23d10fd 0x105c2d149bf92d6 0x1424084815c9383 0x27164ae87169387) (w 0x271e43683291105 0x271c18d831f11a1 0x26a64d4874e938f 0x41c1a349c98ac6)) (q (w 0x273608780e29397 0x1ae4363c7ab0d8d 0x273e0be83e68d73 0x27462b186930ed5) (w 0x1dc24e9c2330689 0x275e3c789d58f62 0x1dc24ecc315015d 0x1a64365496192c2))) (q (q (w 0x276e34a87048d97 0x277618a825d0519 0xb744efc1ad015d 0x27863b787b685bb) (w 0x278e00c825906ad 0xf2e12e83cb06bd 0x27963ba87950ea5 0x164a4f3c3cf07dd)) (q (w 0x27ae19e89e992de 0x64200840308ad 0x27be12c835c93db 0x1ed24f8c41b0b41) (w 0x96400c49f38f2a 0x5f60be83e893eb 0x1e8a4fbc43109e5 0x18bc05749f98d2a)))) (q (q (q (w 0x27f612f828a93f7 0x27fe41084311035 0xd12500c3d706b5 0x10c442e4a03846e) (w 0x8dc1a54a0590c6 0x28264e283e8940f 0x1362505c3b11049 0x9740574a0d9326)) (q (w 0x28462948562941f 0x284e146820b051d 0xf461e883d3015d 0xd2250ac4b70b01) (w 0xed443e4a17848a 0xe6c45d4a199282 0x1cee39d84689437 0x166a50ec43109ed))) (q (q (w 0x14742724a1f8836 0x288e3d087509443 0x173432a4a258f66 0x164c4b78338944f) (w 0x28a607e833a92df 0x2de22080b7087d 0x802515c5e70b19 0x1eca0fec1fd014a)) (q (w 0x176421942018f42 0xe6419c4a2d886e 0x28c609b89f6945f 0x1ce633f873908d1) (w 0xb7e06582df015d 0xc661968319015d 0x210c315825f0b61 0x19542dc85cd104e)))))) (q (q (q (q (q (w 0x28d621885ae9467 0x210c41e8a378c56 0x4642714a398b72 0x28cc51c88349477) (w 0x97c2d94a338caa 0x210c41a883d0862 0x16e42e485c7104e 0x28cc4224a398caa)) (q (w 0xc5c0574a339472 0x28f60dc83e29473 0x19c251fc135015d 0xc641e98a418aa6) (w 0x16821e9c62b0c9e 0x1682521c247084a 0x291e20d8a458ba2 0x40c33e87a90d6d))) (q (q (w 0x91c1454103800a 0x29264b1865a8d6f 0xf2435687890e1d 0x15c258470f8142) (w 0x19fc366874503ae 0x9ec16980a10d4e 0xfda33fc0bb04ea 0x292e0f883270716)) (q (w 0xce2526c49108dd 0x257c19c4a4f8772 0x196a529ca3314a3 0xa1a52ac1d1135e) (w 0x257c19d4a578ba6 0x10c42e885b294b3 0x297609b835c94b7 0x172c52fc4ab0885)))) (q (q (q (w 0x1234016842694c3 0x91c145859d0b42 0xf041b04a639486 0xe861d0898e94cb) (w 0x1c0c34987b30cbd 0x59e0b386c08d27 0x1b0a20fc41f0b41 0x29a63d28a678ede)) (q (w 0x29b632a8a6b8292 0x15c32a8a690295 0x29c60d8817294df 0x29ce170820f0541) (w 0x1cfa53ac08b0585 0xf82344c4690d12 0x87c13d473f8736 0x29e621085a294ef))) (q (q (w 0xd6252cca590ca9 0x97c52e4a7b84b2 0x29fe3ce865494fb 0x28bc380c7010d22) (w 0x2a0e07e84d89503 0x1672542c08b0329 0x25c419c4a878ba6 0x2a2e02b814e9513)) (q (w 0x2a2a546c40509a9 0x4dc1ad4a8f838e 0x2a4e20384d49523 0x2a4a54ac6010b1d) (w 0x3845384a978a56 0x2a660e8814894e3 0x165254dc25304e9 0x1b9a54ec4070b7a))))) (q (q (q (q (w 0x1dc42c94a9f93aa 0x1a543ba85928ee3 0x1952550c4d90ea6 0xe42551c34506c6) (w 0x1a443b84aa58522 0x7141f147718f3a 0x1cf639e8468954f 0xd72554c39d154d)) (q (w 0x3941a54aab8276 0x2abe2558562955b 0x1a46348874f09ad 0x289a558c0f7151d) (w 0x1672559c37302fa 0x123c2d14ab58b9e 0x2ae6125834a956f 0xd1255dc37b0689))) (q (q (w 0x1ba255ec245070a 0x1e8c32a46e98f42 0x135a55fc6eb0d2a 0xde41a24ac18a56) (w 0x2b1611e8aba9587 0x72c0bec17d0ca9 0x2b2612f8358958f 0x1a9a565c4b90ca1)) (q (w 0x2b3605087450f52 0xf041ad4acf8966 0x1a5634a86ea95a3 0x9d24fcc9f90dd5) (w 0x22c1604abf957e 0x160424184de95a7 0x2b5e090834695ab 0xd1a56cc4050b25)))) (q (q (q (w 0xbe45594adb8236 0x2b7e0728a5895bb 0xdd4570c301158d 0x2b964ca814e95c7) (w 0x5f2354c6a90141 0x1b12573c30106ea 0x1e9c0a786998d32 0x1c06380833c8d8b)) (q (w 0x196a360c7a10d81 0x27843614ae98bfa 0x1dd64f987748d87 0x16324f0c1c70ac5) (w 0x256c05049f38eea 0xc8418880ae92b7 0x26ce12c89b295d7 0x2bb632d89a70c81))) (q (q (w 0x197c577ca2509ad 0x1bae4ed86ea95e3 0xd724edc3670681 0xe9419d4af384a6) (w 0x2bde29484d695eb 0x53a57cc06f08ad 0x1e7a57dc36f01fa 0x2746255865513a2)) (q (w 0x196a57ec2f902f9 0xe9432e4aff873e 0x2896512865c9603 0x1952581c39f0cb9) (w 0x16ec2fe8b059492 0xd6c17389de960f 0x12b422149df86ba 0x14f428284e6895b))))))) (q (q (q (q (q (q (w 0x2c2e27d84e09613 0xcea586c3990675 0x3f44cac14f132a 0x1d0e3a18468961f) (w 0xd32588c0f51329 0x14c432e4b13870a 0x2c5e4c984d6962b 0xdfc1e54b198676)) (q (w 0x2c6e31585ae8797 0x1e4234ec7990d39 0x1c9258ec79f0f42 0x19f400247258f32) (w 0xd54146467d8f52 0xcac0f2806902ae 0x2c7e1eb83d5015e 0x2c86195806d0519))) (q (q (w 0x1c0c591c2010cb9 0x2c5a593c33b164b 0xdbc19d851d01fa 0x2cae1dc80fd1653) (w 0x2ba596c8a708dd 0x97c1ae4b2f8fa6 0x2cce12f8a5a9663 0xd7a033c0670d6d)) (q (w 0x7841f946b784be 0x292c1ac825d015e 0x166a59ac38b079e 0x12142654b378bb6) (w 0x18bc324864d0bb6 0x13413b4b39815e 0xdb4592898e9677 0x2c9419c4b3d8772)))) (q (q (q (w 0x2d062558640967f 0xd7c0ab827f07dd 0x2d0e1e781e7026a 0x97c034891b015d) (w 0xf2c1af81570092 0x4dc56489348797 0x15140f38b430796 0x124430f43cb879e)) (q (w 0x1e843a884d29687 0x133c2a14b458f66 0x2d1c24585a2968f 0x21725a3c2a31686) (w 0x11b42a14b49848e 0x82c5a480189697 0xd6402381370262 0x2d2c28e8b3d06b6))) (q (q (w 0xd8c1e78b47099e 0x2d1e28e83b9167e 0x219443086050b1d 0x1dcc19f80e50796) (w 0x1ecc38f87a10e12 0xd8c59e865d0f72 0xf2e28e83b9167e 0x2d2630586051289)) (q (w 0x2cfc5a386530795 0xf2e28e83b9099e 0x97c480806f0515 0x25142dc894f0b8e) (w 0x195419b84d6968f 0x1d443d787b10f3a 0x2d1c19bc7b30f42 0x2d2443086610716))))) (q (q (q (q (w 0x8a41098b3d0772 0x2c8e591879e968f 0x21941ac828107dd 0x16e419b86610c0a) (w 0x122c2a142818772 0xf3c14085a51693 0xf2c1098b470702 0x147459e854503ce)) (q (w 0xa0626782a31686 0x16e42d2840509a5 0x84c1148337103e 0xf2e3d987a10ea2) (w 0x2d1e4108b331025 0x641ad813b1035 0x10142d28235048e 0x163a5a6c7bf09a6))) (q (q (w 0x174c4104b4f8b76 0xf3c5a7881f169a 0x1dcc1e58b3f06c6 0x19843d987a10ea2) (w 0xa0441188050c0a 0x147459e8b2b0772 0x133c1518b431696 0x10142e9859a8503)) (q (w 0x2cf442784d3119e 0x19843d987a10ea2 0x2d3a1e5c3b90c0a 0x1dcc1e588cd0452) (w 0x181433087b30f42 0x14745a1828111a2 0xd62140c3b90546 0xc5c05783cb87ae)))) (q (q (q (w 0x97c037828d1642 0x16e42e088cf1182 0x1dcc2c787d7118a 0x19841b187b30f42) (w 0x2334114860b167e 0x2cf41dc880d109e 0x1dcc329858e9643 0x1984329c7b30f42)) (q (w 0xee4114860b167e 0x1fd448b8b348ee7 0x147459e877310c2 0xf3c1f847738cea) (w 0x8a459f8363166b 0x1dcc402881f0652 0x2cac1dc8b210cea 0x1dce140851d167a))) (q (q (w 0xca459c86150a85 0x79c40287bf102e 0x19d42a281eb03ba 0xf3c1bf83f69643) (w 0x2ce633a88050652 0x2d0e252849f0c9d 0xf3c5a6c38107e5 0x19d45908b3916a3)) (q (w 0x2c86267851d167a 0xf5c59cc13506b5 0xcac18b80af16a7 0x2b2446743178706) (w 0x284c00c4b558706 0x2bc088810500d2 0x2d541ea83d7163e 0xe0c2ee87d7118a)))))) (q (q (q (q (q (w 0x213c3eb88c5062e 0xa043b98b21101a 0x133c2a28b3d1696 0x342140cb2b0a3a) (w 0x1140af431780d2 0x128c2a980af008e 0x29f446747738afe 0x57a509c3831192)) (q (w 0x284c4064a7d826e 0xf5c0574b1f8cee 0x4c44fa4b2187aa 0x18c590835b06b2) (w 0x18ca4fac38300d2 0x19c4252835904be 0x159c2b2877296ab 0xfdc194831516aa))) (q (q (w 0x284c0fa83cf1496 0xc9c4ec45658706 0x9744c483f28acf 0x205c1e7837f06b2) (w 0x2c7c2b2880d0f7e 0xe822b2c2811656 0xdb44058773964a 0x2cac1dc851d100a)) (q (w 0x7d45a849d98aca 0x1dcc4514a4b8cee 0x213c1b683b90a3a 0xa044ec8a4b0aca) (w 0x1f1c2e687e08503 0x1dce1e88a408acb 0x11424ecc5cd10c5 0x240a520c4010806)))) (q (q (q (w 0x267441349d993b2 0x12f42374a4b90a6 0x12420184a107a6 0x19dc2e785b11636) (w 0x12c2da4b1f8c56 0x4ac1af4b258092 0x12142284b2b8782 0x10c42a18b578916)) (q (w 0x171c4814b598a06 0x79c0fa854496b7 0x2936526865096bb 0x283a5afc13102ad) (w 0x283e1ad8359026a 0x13c22cfc2410b3d 0x10c427741338266 0x154427f84f096c3))) (q (q (w 0x2d96026845896c7 0xf44057831107e9 0x1754315864e96cf 0x229c4ce882c96d3) (w 0x10ae200842a914f 0x1932520ca411499 0x131c4c64a4d8c32 0x2dae2358542931b)) (q (w 0x150a100c2011601 0xcdc59f4b6d8922 0x2dbe2e483a51602 0x1c82356c7890d59) (w 0x11ac2a44b718e72 0x2dd621884f496e7 0x1c2451980ff15e9 0x1ee43d8871f0f3a))))) (q (q (q (q (w 0x15fa5bbcb010f5e 0x21725bcc4a3093e 0x188c31f4b7b8b92 0x3fc5934b7d894e) (w 0x1b325c0c3bb16ff 0x7545c1c6a70f52 0x2e0c05041d58142 0x19d431586489707)) (q (w 0x2e1e2f7864c970b 0x2e261dd83a51059 0x10145c5c6170b49 0x16e42c484d3119a) (w 0xe9459f86550426 0x1d443d787b10f3a 0x162658087b30f42 0x271c4fa8955119d))) (q (q (w 0xdbc1b6880d109e 0x1474451858906c6 0x133c5b58b4b0502 0x23023a8c8d10fae) (w 0x2324467880d16b2 0x195407e85b90b8e 0x1e741d284cf164e 0x147458087af0f62)) (q (w 0xc5c2428542938f 0x2dac590808303ca 0xc5e12f87d706b2 0xc74057813506b9) (w 0x233c12f8317061e 0xdbc1b6880d109e 0x1d4445189c706c6 0xc5e2678b6b0fae)))) (q (q (q (w 0x25123a8cb170679 0x3f459349c7844a 0x208c58bc3a513eb 0xe0433a8b599172) (w 0x19325c6c3f507de 0x11bc242c4850922 0x2bc5ac86750c5e 0x2e345ae81eb03ba)) (q (w 0x133c5b58b4b0a3a 0x16d25a5c317079e 0x1fe42dc8b8d8c56 0xe945808b3f066e) (w 0x12402587d30ffa 0x2cfe1c08b38866f 0xc8405783d116b2 0xcdc5a583230622))) (q (q (w 0xc5c2678b6b0a3a 0x2d2e33a8822866f 0xf3c1f783f116ba 0xc5c267836306de) (w 0xc6c4324b59866e 0xcdc1b68b590646 0x2dbc4024337862e 0x1d3c57b4b599016)) (q (w 0x172432a879d0f62 0x3f459383a5109a 0x172452c474f96b2 0x207442f83a501fa) (w 0xe045acc74f1166 0x9741ac4b6f86fe 0x7740578b59171f 0x2dbc1f78b5d03d6)))))))) (q (q (q (q (q (q (q (w 0x133c5b5851d079e 0xd7a5c8c337062e 0x11c0248b6f079e 0xcdc18b851d1722) (w 0x20145c780ae86bf 0xfbc5ae81eb03ba 0xc5c2678b6b079e 0xd7c1b6836f06c6)) (q (w 0x1efc5ae89e69723 0xd7c1b1836f1722 0x207a1afc317099e 0x2d625c8c805044a) (w 0x2bc1e88b6f1672 0xc6c2678b6b0a3a 0x1f4a5acc3210622 0x1e7c3d087b31602))) (q (q (w 0x2d643e385c90caa 0x2ce25acc31b0a3a 0x1f1c40280af07a2 0x2d641b1836f06da) (w 0xd7c18d83110642 0x133c5b58317066e 0xcde4b18658862f 0x213a100c2010e05)) (q (w 0x233c46488c11666 0x195446685c70b92 0x1ec43ce83a5160e 0x26721afcb010f5e) (w 0x1ebe18b88c5117e 0x255a4b1ca13109d 0x2cba4cec3cf0cee 0x1241ab4b2f915a)))) (q (q (q (w 0x19dc1f94b33808e 0x2d6629f8b2c9673 0x2d625c9c13709e9 0xe0459c4b59915a) (w 0x20442374b3983de 0x1c7c3848af501fa 0x20125cacb010f72 0x2e545cbc36f06da)) (q (w 0x2ce629f851d1672 0x129425186770ce1 0xc6c1e78b591672 0xc5e18b87af133a) (w 0x284c427836d1701 0xeec28e8b29101a 0x1ebe18b882f01fe 0x2ca24cecaef0cb9))) (q (q (w 0x55a594c3bb01fe 0x11c00380450252 0xe044f34129801e 0x2d662678b5d1673) (w 0xdfc1f7857107e1 0x15c61e784cf0a8a 0x2e56023804906c1 0x20b25ccc67707e9)) (q (w 0x2e5c5c48b7716fe 0x2d6428e85711737 0x2e7635f81488ae3 0x2ba5cfc38106b5) (w 0x2dcc1c08129167e 0xc445ae8321079e 0x4a619a84cf0ae2 0x2e6a188c13d06b5))))) (q (q (q (q (w 0x1ebc2b8831b0252 0xd5a094c51d062e 0x2bc09a815704fe 0x9fe1c08327062a) (w 0xf3c2678b5d1699 0x2c9c1d2886a862f 0xd5e40380fd06de 0x1e722b8c51d062e)) (q (w 0xd5a3d7c6550d22 0x278a59fc51d16b2 0x2bc0828111026a 0x416193831504fe) (w 0x1e843d98b0110d5 0x220c2e486550f3e 0x414424836d0cea 0x2cfc2b883ed07d6))) (q (q (w 0x1f2c43b851d079e 0x41628e835710e2 0xa04094831710d9 0x414594882884ff) (w 0xc5e140812910da 0xc5c403867704fd 0x4a443681050a8a 0x2632082c4cf0502)) (q (w 0xc4c057412980d6 0x14d45c0427f864a 0xc4e29a8b7e8503 0x14a42c4835f11a1) (w 0x14042a884f0862f 0x232c4648357826e 0xc5e451831706bf 0xc5e18b836d12c5)))) (q (q (q (w 0xfae1dd8535164d 0x23321f6c13b06b5 0x17bc20285850b36 0x1ecc3aa865b1506) (w 0x1c1c2dc87a10ede 0xe9457a8a590e06 0x20341b780fd1146 0x32c16e4317862e)) (q (w 0x15c6294875085bb 0x25122c4c7bb0e15 0xc5a381c5c30b92 0x1a04002470b9672) (w 0x1d4621888b08d03 0x22e43aac52916dd 0x1d54411479f9166 0x172449f4755903a))) (q (q (w 0x2c6452c852910be 0x1e7c1d2875501fa 0xfd41f7867506fe 0x1d563858317079e) (w 0x6440ca80df02e5 0x37e1e683d10106 0x41406f8b990ea9 0x16bc48d4755862e)) (q (w 0xe9452c85b90f3f 0x128440b80fd115a 0x1d563858755094a 0xdbc1f7881701bd) (w 0x414385875506c6 0x1ab4050470b862e 0x1d562188af88d5b 0xfdc07e83811005)))))) (q (q (q (q (q (w 0x20fc1e78af50cee 0x2ddc38f85290e12 0xc4c519882d0f4e 0x15442bd43139712) (w 0x210a4b1c6770e13 0xd8c41383cf1592 0x243a189c31306da 0x3fc4ce498d89ee)) (q (w 0xc4e5c483130a6a 0x278e1e7867507ed 0xc4a57cc4c5015d 0x15f2189c3170e16) (w 0x154c18bc67116fa 0x14a43a7470b8cee 0x1c2e1e8870a8e9f 0x10ca21ac4030869))) (q (q (w 0x100c21b44338806 0x155e2518556886f 0x18ca214c4010851 0x1241334633894a) (w 0x4fe023813e84cf 0x1332265c49f0995 0x114039449f893e 0x1c6022807080e7)) (q (w 0x109a03ac04500e9 0x129416f44278802 0x4be01f812e85bf 0x12c225ac4970969) (w 0x10c21744b1892e 0x16601e8058885f 0x103a02dc03d00b5 0xff4209440f87fa)))) (q (q (q (w 0x133624d854e8827 0x10422a7c49d0c51 0x125c259441187fa 0x95e02082568967) (w 0x2772313c49d0c4d 0xda4517462986fe 0x28b62018a2c93bb 0x167a453c8ad114d)) (q (w 0x2164525459f8ba6 0x292e29d8ad4945f 0x29ba02ec03d00b9 0xecc5714a6f86ee) (w 0x27462e389d095ab 0x298a1e9c67707a5 0x2d0c5204a63801a 0x283e1c18a0e9483))) (q (q (w 0x19fa03dc3a700f5 0x1a34002467f892e 0x1a1e34380048d1b 0x282002c68b0009) (w 0x1a9c050468b8d56 0x28635780a08d4f 0x36a05fc6b3017d 0x1b5c10440db8d6a)) (q (w 0x1abe36c82088d57 0x11a2104c6d50411 0x1df42f644698e82 0x17b63bd85ec8d67) (w 0x17b2104c7bb0411 0x1e5439945ed8f76 0x1b563ca87928d6b 0x1aca357c7950d5d))))) (q (q (q (q (w 0x1dbc39a46b38f2a 0x2fe3b780be8daf 0x1aaa06dc7b101b5 0x1e8439846ab8f62) (w 0x1bd638f86f48db3 0x1d7a376c71f0dd9 0x1ea4353471f8f52 0x1a863d586a08d4f)) (q (w 0x1e02391c7ab0e45 0x1eac34047318f56 0x1cce3d5873a8d03 0x1aea395c7990e55) (w 0x1e6436e46bb8f32 0x1b863cc86e08dbb 0x1d2a343c7890d0d 0x1d9400247358eca))) (q (q (w 0x2863b280a0800b 0x1a92234c76508d1 0x1c5436946a58e2a 0x1b9638a86e48da7) (w 0x1bf2378c7150de1 0x1c5438946fd8e2a 0x1a3638a868c8e27 0x62200c4010031)) (q (w 0xfec00c446d88da 0x100e201801887f7 0x6238ac7d90031 0x236c00c473b91b2) (w 0x1d2e46b80188e83 0x623afc8710031 0x23ac00c476590a6 0x1dee41980188edf)))) (q (q (q (w 0x623bec8ef0031 0x223400c478191c6 0x1e4e45f80188f13 0x623cac8110031) (w 0x239c00c479991ee 0x6647980188f43 0x11ba00ac01508dd 0x5c237400d801a)) (q (w 0x11be3ee846e802f 0x10be24c83ff085d 0x10d23a0c7e50e81 0x128421944358942) (w 0x10de25084368867 0x100a1fdc7db07f5 0xec38a44038096 0x1c563f1873a8077))) (q (q (w 0x28b2237c7e508dd 0x1f843a5473b8942 0x1d7e3e5875e8e97 0x1dba3b2c7c70ec9) (w 0x1f0c3bd476f8fea 0x1df63fc877c8ef7 0x237a3c0c7ed0f01 0x1f3c3c447a98fd2)) (q (w 0x1e4e3eb87928f13 0x1e623cac7bf0f29 0x1fc43d047999002 0x663fe80188f43) (w 0x19fa3d5c5cd14dd 0x1824116467f833a 0x19f434186db0e7a 0x1ec620084e4845b))))))) (q (q (q (q (q (q (w 0x21023ddc0150f51 0x13923e1c827044a 0xfd23ecc491091a 0x26d233cc3230cf2) (w 0x1a1217bc2f70be6 0x1f6e47289110fde 0x1f7649d85c310bd 0x1f861ce83b310d5)) (q (w 0x16842ce848d084d 0x20a41cd882c8fc7 0x1ac421747e18fc2 0xbf432046b18932) (w 0x158428f84cc8fcb 0x5c3dd47f18ac6 0x1fe602b8a608f77 0x204600b80150ef5))) (q (q (w 0x158a39fc2f90e7d 0x12ac545844509a2 0x1d7a419c0570b96 0x5ca429c015002e) (w 0x21c60ca81910216 0x1e4a446c10b068d 0x22fe00b8015001a 0x5c00a800d0f11)) (q (w 0x214e006885291af 0x1e617d80790569 0x9ea46cc04f04ed 0x53a46dc0570b96) (w 0x164a46fc051039e 0x9da471c5c5080e 0x1b643c848e784a6 0x23ae216843e8db3)))) (q (q (q (w 0x23be28f85270e85 0x2b02479c2e704cd 0x28b64b588f781ee 0x29be0e881c5107d) (w 0x6d4560c0dd027d 0x52a0dac35906ba 0xd740728ae38256 0x9e410982530692)) (q (w 0x8842c74b2984f6 0x235e44988d69673 0x2ca637686991651 0x164c59fc9d50e5d) (w 0x1d125a6c4411687 0x28225acc4b30e72 0x52a5aecb0d0732 0x20425b7c03f007a))) (q (q (w 0x27141f04811801a 0x22fe46288be96e7 0x94c5bbc12b06c1 0xfcc1e68aea96fb) (w 0x343dd4b7f87f2 0x2e064e283388f77 0x2b45ccc0a50665 0x2e8627f84ee9737)) (q (w 0x166a5d1c20f06c1 0x2cda5d2c4170ba2 0x147c26b4b37882e 0x2e9e2f8858e8a3f) (w 0xc625d4c6e104ad 0x543b243cd879a 0xd325d5c00d002e 0x21645d54bad8492))))) (q (q (q (q (w 0x165420587329757 0x12bc05f4baf974e 0x76205fc051060e 0x11e42084b839706) (w 0x1a9c39084d709b2 0x2fe0e780be9763 0x522586c0fd1619 0x2d725d9c1bf034a)) (q (w 0xf0c1f04bb584e6 0x4bc0a54bb785e6 0x1af42088001009e 0x2dbc35386ad0e42) (w 0x6fc1e283e28003 0x2eee1fe84d89773 0x13620bcc17909ad 0x9ea23cc4d708f2))) (q (q (w 0x18fa5dec04f004e 0x12ac13c8bbf85aa 0x1e9c37680571783 0x2f0e17a87a30daa) (w 0x149c320847b09a9 0x126c2b045278952 0xf0c1f34bc5892e 0xe5a5e4c2f3178f)) (q (w 0x1d1c34187330532 0x9d25e5c4b30e92 0x18fc32082d50b16 0x9bc0a54bcd85ea) (w 0xe4c2f580d90c7a 0x88434083bf0722 0x2dbc5d385f10432 0x104402b8a5e877f)))) (q (q (q (w 0x1c8438883c7077e 0x28435486b10e1a 0x15821dfcb6f0d4e 0x1d8c259870d899a) (w 0x297e35386ad0e8a 0x1c743b68bc99792 0x15825e7c7a70f4a 0x1c6c26684b30eda)) (q (w 0x1c8c1f3871f0e8e 0x420883c30e42 0x2f3c32a85c304e6 0x7441bb8a8b029e) (w 0x1dac5138bc88e3f 0x299c360871b0f4a 0x1c6e0e883770e3e 0x195238fc9a30ca9))) (q (q (w 0x2f262e48305139e 0x1d7435686250d11 0x1e2c2a7475d8a72 0x11cc26a4bcf8142) (w 0x2f4e3208bd188ea 0xddc1e281bf1791 0x125c24e863e97ab 0x2f66259856297af)) (q (w 0xd1a2a6c54d0abd 0x84c1a54bdb86f2 0x2f7e0a2827b17bb 0x2f8601f803d0299) (w 0xf9a5f1c05704ed 0x24ea5f2c27b028a 0x1cf25f3c87d0496 0x1a0434186a90c4a)))))) (q (q (q (q (q (w 0x42c08e879497d3 0x2fb61ce8ac697d7 0x2fbe13a801d04f1 0x5a5d4cba90d15) (w 0xf8a5f8c23714ea 0x9d25f9c39d0396 0x53a5fac2530426 0x29b25fbc051039a)) (q (w 0x26da5fcc1c10346 0x163a5fdc10b023a 0x29bc0be4bfd8432 0xbf4182886c97ff) (w 0x300e1e783f49803 0xc14602c1d102f9 0x1c5a603c5c906ee 0x130c2be4a2d945a))) (q (q (w 0x3400a80189813 0x2bca605c91f002e 0x12f42be4af38256 0x303e17d827a981b) (w 0x1eea608c1c502f9 0xccc5f847bb9216 0x5cc3d480ad014a 0x6540c8810b023a)) (q (w 0x304e3dd890b0116 0xaea608c39d1821 0x29411b83331746 0x29c40b98799015a) (w 0x6540c8811d0216 0x18d4333861d092a 0x3400a8798814b 0x135a30ec923002e)))) (q (q (q (w 0x18f43208bd10eba 0x13543ac85388ebb 0x17fc2f8858b0e72 0xd2c0728bf70eba) (w 0x1aa23acc3050426 0x1d7631e8baf05aa 0x1d1c35484b1177d 0x1443ae85ff0e66)) (q (w 0x2e9c46d827504f6 0x12c23acc3050eb2 0xb545e7475d959a 0x50c0b480da977f) (w 0x9541f38be50d06 0x1d243a286a70786 0x1445df863f0962 0x236c13a827b009e))) (q (q (w 0x119c22f830506ee 0xb645cc817282d3 0x22c53a8ad30322 0x42c3cc801705b3) (w 0x5a4109834b023a 0x23d43ff80a50eb2 0x1bb438e89231242 0x27544b587a70d32)) (q (w 0x19543d186d50f3a 0xf6433d855917aa 0xc1460888470c6a 0x209445d892f06ee) (w 0x3ac26c40a58b06 0x17c42c587430d1a 0x186c16c47598bfe 0x92c1a5810b0c3a))))) (q (q (q (q (w 0x304442380a5128e 0xddc45d83d9060a 0xd6a052c635104a 0x4ac1bc82d9879e) (w 0x156c5e7ca6d1733 0x12a45f480eb09ae 0x23d43ff863d0c82 0x1b543ce896b1242)) (q (w 0x12bc1bb86550f46 0x89c10c87590c82 0x25ac49088f50ffe 0x19543d186d50f3a) (w 0xf3c1ac44a986ee 0x94c5e8c3790eb3 0x1bb42548be584ea 0x12a61bb86550f4e))) (q (q (w 0x20c1e8837907dd 0x65c57582130586 0x153a60ac9231002 0x2e9c31e8baf0f0e) (w 0x3ac0968a6c8f0f 0x1e9c3768be4982f 0x5ea5f2c3770caa 0x59607b852b02ca)) (q (w 0x3054161884700ee 0x7045758be50426 0x200449184a9032e 0xddc32a87a70d96) (w 0x305633b894097cb 0x23dc0728a85108d 0x5944234a858a3e 0x1a0c351807f10e2)))) (q (q (q (w 0x1e1c60b82270432 0x26c04981970382 0x2f9425485ef092a 0x248447a87ff150a) (w 0x25ac3d386cb1176 0x1e8c36a879d13aa 0x11c415183770caa 0x596469861d182a)) (q (w 0x52c254c0d90729 0x17fc39946a381d6 0x2f6a2ffcba7175e 0x2e64536878781ca) (w 0x23dc1df4b998382 0x8642c6868301d6 0x1d0c2ff85f1044e 0x1aa430e8471150a))) (q (q (w 0x1ffc5cc868f0d16 0x1e6c2c4892111ea 0x27544b587a70d32 0x1b543d286d70f3a) (w 0xcd41bb86550f46 0x305418382f511a6 0x59646988bb02ca 0x25021dfc7870a3d)) (q (w 0x1fe2542c6771732 0x13640008b998d62 0x1b5c3ce896b08f2 0x1e9c34c88df0f4a) (w 0x10145224baf86ee 0x241c522c4d91296 0x24843ff8baf1786 0xddc32a879d12d6))))))))) (q (q (q (q (q (q (q (q (w 0x234c33b8941128e 0x5944a3824b155a 0x2944698377150a 0x153a052c825125e) (w 0x1804110863d174e 0x87c03e416585fa 0x17d414b82b10566 0x2f4a2fac2fd08c2)) (q (w 0x2df413c46078c0e 0x104402b87ab17a7 0x1d0c0b484d9043e 0x301c4b586ed0c0e) (w 0x1c84347873f0782 0x1b54050878b02ca 0x17d43ce89d50f46 0x2edc5ea86a70d3e))) (q (q (w 0x30440be81cd0e3a 0x1e9c37a839b05fa 0x2f7a0b2c3770caa 0x5f40b2816981ca) (w 0x248447a87ff0736 0xddc32a87a70dda 0x2ce22fac2fd104a 0x2a6c52d46078c02)) (q (w 0x291449c894b0426 0x2a6e312863c948b 0x29165e18a45120d 0x234c33b8941175e) (w 0x1bb44ea8607128e 0xbf43ff89210f4e 0xddc32a879d12d6 0x234c54288d30f0e)))) (q (q (q (w 0x22ec05288850bea 0x2964128377125e 0x1e744b58b991761 0x1ffc52287a50dae) (w 0x251c11186ed1242 0x237c4cc833d044a 0x25ac07e87a70d32 0x17d61bb86550f3a)) (q (w 0x2982522cc1511a5 0xbd41378bb10d62 0x1b5c49087ff0bea 0x237c3ce896b0f4a) (w 0xcf41118225148a 0x1a6407e8999161a 0x2a161bb86550f4e 0xe5c2f585e90c79))) (q (q (w 0x1a0c0cf85270e7a 0x2bec60b8a6d04de 0x147c54281c117f2 0xcf41118217148a) (w 0x29445080fd161a 0x22ec49088f50ffe 0x266434c879b0b12 0x1b543ce896b0f4e)) (q (w 0xddc49786550f46 0x19d446940a5904a 0x103438dc71b0a4f 0x24843ff847909b2) (w 0x1a6446f851f129a 0x19543ce896b0f4e 0x19cc4a04a4586ee 0x2bee4a68a45150b))))) (q (q (q (q (w 0x2e6612980e106c1 0x80c10c86ab0f32 0x2ebe12b82788d57 0x1a0434586df00a2) (w 0x221404386ab0d06 0xe6c1e083c3071e 0x234c0e883e907ce 0x248447a87ff0cea)) (q (w 0x7445e34bdf86ee 0x1bb438e8bde978f 0xddc32a879d0f4e 0x63c0ca80fb01d6) (w 0x39441280f7108e 0x25344128afb150a 0x13645de871a95f7 0x1bb449087ff08f2))) (q (q (w 0x1e744b5851f129a 0x19543d3869911be 0x71c536471b86ee 0x209438d8a8497bf) (w 0x2fd42d8471b929a 0x252c2e7862b0696 0x1c6c072882506ee 0x1e9c3768afb128e)) (q (w 0x253441283770caa 0x261417c88848e37 0x252c33a85cf11a6 0x2a145228afb928e) (w 0x102c3084a45929a 0x1aac2c785930532 0x1dfc3418b210432 0x1a9c3458083010e)))) (q (q (q (w 0xbe418182f3110a 0x23d43ff867511a6 0x275440089231242 0x22123bfc847129a) (w 0x2a1617c834b0496 0x63c0ca877f15f5 0x3dc07580fb108e 0x1e7438d8a4501ca)) (q (w 0x253441283770caa 0x228458685268e37 0x19543d389990e36 0x1c6e4a6882506ee) (w 0x1dfe1e281bf07cd 0x158402784751795 0x2a2c0a7819f0abe 0x2fe454c8bb3182e))) (q (q (w 0x250446981c10a3e 0x23d43ff86730cea 0x1a643cd85891242 0x1db43ce896b0f4e) (w 0x25341bb86550f4a 0x99417544758126 0x252c1488b210c5e 0x29164008923072e)) (q (w 0x102c20384d117b1 0x20c52280ae8817 0x1cfc1768885148b 0x200449183c50efe) (w 0x1e9c38e879b0b12 0x65c4a683770caa 0x211c0c78163032a 0x1c6c23a80e501ee)))))) (q (q (q (q (q (w 0x2944a68527104a 0x9e2052c92f1176 0x1a0c23ac27b040a 0x2c6c21889388a4f) (w 0x25342dc85cd120e 0x29438dc94b0b92 0x4740438038814b 0x4bc13180d30f32)) (q (w 0x13435e821306c2 0x42ff812b0782 0x2f240a786ad0d52 0x20cc5e3851f1532) (w 0x1b5c4ea871d03a2 0x211c5ea87a50eda 0x1a645fb83051822 0x1364202894b08f2))) (q (q (w 0x594442879d12d6 0x1e9c4cc8b0d1142 0x23d449083770caa 0x2efc13c40d38ffe) (w 0x190448385e700ae 0x15ec25384ff0c7e 0x34c4a085510afa 0x1bb449087ff1272)) (q (w 0xc145ea87a30daa 0x19543d3869917ee 0x89c13d40d386ee 0x34c4a64165809e) (w 0x1a0a069c8251176 0x2f241c7868b0d56 0x2fc0e88c07178e 0xddc49088f50ffe)))) (q (q (q (w 0x1e9c38e87a50f3a 0x127a05fc30517aa 0x15442be857b09fe 0x21c59080bf1282) (w 0x181c442808b0106 0x1e744ea88011246 0x25341828c11108e 0xddc32a893900ee)) (q (w 0x5141cd8ae6817f 0x84c125827b110a 0xc1441283770696 0x2fc4a3438f81ca) (w 0x3ec0c78195071e 0x1bb406980e501d6 0x1e9c4cc8b0d1142 0xc1460888470caa))) (q (q (w 0x209445d8377129a 0x241c2ea8a34817f 0x19c2069c62b1272 0xe3e2a889771642) (w 0x34c54581d11282 0x248c49c894b0c56 0x1e9c34c83771002 0x2bc041887081a7)) (q (w 0x120403e45ff8aa6 0x85414a82b1055e 0xddc0698654842b 0x24bc05280bf104a) (w 0xabe2a8857c81a7 0x654442808b0c39 0x164a240c3e90736 0x2a144a382190816))))) (q (q (q (q (w 0x1a9c34587450d06 0x744240830305e6 0x252c315838f1282 0x248447a87ff1272) (w 0x275438e88011246 0x22843d2876d0f3a 0x19543d38999161a 0x3ac072863506ee)) (q (w 0x209407b884701f6 0x12065e9814c8817 0x2912303c1cd0d15 0x22140c7819502c6) (w 0xf143bf873f05da 0x3dc423840b032e 0x248c05f80d301ca 0x162405288011176))) (q (q (w 0x19543d3871d0f36 0x2fe4128377125e 0x2284069c37907e5 0x154418b440b8bea) (w 0x1e8c36a840b1282 0xf3c49c83770caa 0xde41d088a0862f 0x65c57583f3110a)) (q (w 0xf3c1fa82ed062e 0x1e9c4cc88011246 0x2d9a18bc3770caa 0xf3c069440b8e16) (w 0x209418b892e81a7 0xc6218bc94d11a6 0xf3c1bc83f50622 0x17d640089231272)))) (q (q (q (w 0x252a355c04f14ed 0xc8c601470b8c56 0x17d445083a1110a 0xddc32a87a71332) (w 0xfca2fac8d3104a 0xde41e6c3f9079a 0x2fc2fa831687f3 0x29638d80a51176)) (q (w 0x15ea05fc1c515cd 0x294433431789fe 0x23a43f989b48beb 0x3944c3471b922a) (w 0x26d23bfc34b0b46 0x21be43a87c910de 0x261e5b78bbb1369 0x81434586dd045d))) (q (q (w 0x51413c827b0082 0x148c5eb898701f6 0x197430286030be6 0x25e436a8bb70cb6) (w 0x1c74376869912d6 0x1e9c3ce87a3039a 0x19545838bd502fa 0x8161cf830506ee)) (q (w 0x17bc3028c1310f1 0x1e7441d89790cb6 0x18d41bb86551822 0x8141cf830507b2) (w 0x17442ce46dd866a 0x4b431286a6948b 0x1d1c3a286830e66 0x190431e84b10e92))))))) (q (q (q (q (q (q (w 0x2a16137858e94ef 0x53c027805114ee 0x1e9c34c8a8b14da 0x1e8c36a879d13aa) (w 0x1cca57dc3770caa 0x7645c186cf0c4a 0x1d2406d8682961b 0x6643d584b116cf)) (q (w 0x18f405d8b0d0336 0x1bb43ce81650c82 0x19543d186d50f4e 0x2a140a54bb386ee) (w 0xbd41838b830336 0x80c57d8a859766 0x394085811d0f26 0x1e744ea87a70d32))) (q (q (w 0x22f446183770caa 0x2ece466882f0faa 0xd2c5dfc2130b1d 0x196429185331766) (w 0x25e44ea88cd0bfa 0xeac1bb86550f3a 0x2f1e20884d89767 0x2ec460b868d0e4e)) (q (w 0x14cc5d8ca7705ea 0x25e44b586590a46 0x230c3d186d50f3a 0x2a2c2ac87d5117a) (w 0x53c028804f14da 0xddc32a87a70d32 0x195c54685a29797 0x13c5b34a8d8bde)))) (q (q (q (w 0x6643d5814b0962 0x18f405d8b0d0336 0x1e9c34c879d0c82 0xddc32a87a30daa) (w 0x98414e82ea961b 0x18ec59080af0c46 0x13fc2bc84a7098a 0x1eac46088c90aa2)) (q (w 0xc1c5c181970336 0x14cc58682ed05ea 0x2a3432c8bcb0a46 0x42c08e87930406) (w 0x160c125834b01ca 0x19ec41785591766 0x1f5446287d710da 0x25ac31a88c3117a))) (q (q (w 0x1e8c36a879d12f2 0xeac1d483770caa 0x25ac5dd8afa832f 0x2ff43d3869917c2) (w 0xddc32a879d13aa 0x2bee268858c85d7 0x19543ce89d505d6 0x127431d42eb86ee)) (q (w 0x14cc1758b67892e 0x17f432c85290a46 0x1e8c36a879d12f2 0x24ea175c3770caa) (w 0x19642948bb38cee 0x19543ce89791797 0x10425e9c2eb06ee 0x2f560a784d5009e))))) (q (q (q (q (w 0xddc39c87210f0e 0x20cc1df88e9122a 0x1db436b879d12d6 0x19543d386990f4a) (w 0xefe2f9860306ee 0x2eca419ca8b17a9 0xbac5e98657077e 0x2dbc5dd8a84877f)) (q (w 0x2ff44b587a70d32 0xddc32a879d13aa 0x1e744ea8afb150b 0x14cc5b383770caa) (w 0x17f432c85290a46 0x1e8c36a879d12f2 0x2bee1d583770caa 0x135a5decbbd0821))) (q (q (w 0x2bec5e586570f0e 0x1e744bc896b077e 0x2f1a1dfc3770caa 0x25ac5d84afb8e42) (w 0x2f843d186d50f3a 0x1440278a6d1516 0x19543d38699029e 0x67c1cb4bb186ee)) (q (w 0x9ac104419f8346 0x1d14258864104de 0x1acc312819f0d4e 0x1e6c2c48bb10532) (w 0x2a2c5f087a30daa 0x1a640a7805114da 0x67e1bb86550f4e 0x67c135c73915f5)))) (q (q (q (w 0x13c545879d12d6 0x19543d38699029e 0x2dc4419419f86ee 0x134a359cbbb0a3e) (w 0x1c845de483387fa 0x26d439c82f51786 0x157257dc7a70dda 0x2bea5b8c4970936)) (q (w 0x1a645b784d50a3e 0x1e744b588330f4e 0x2bee3d2876d16e2 0x8ec3af810b1051) (w 0x2f6c1a2824d0496 0x2ec3204bb186f2 0x180c32c4bc7860e 0xefa5e9c5331797))) (q (q (w 0xeac1d481971762 0x1acc0e08afa832f 0x25ac3d3869911be 0x1e943b68b710f3a) (w 0xd3415c83ee877f 0x19642918a848d67 0x230c46685fd05d6 0x19543ce897917a6)) (q (w 0xbac0cf4a8586ee 0x2d9c4b58bbb17a6 0x196429187a30daa 0xddc32a879d12f2) (w 0xbae5d988cc833f 0x1dfa57dc58d1199 0x2f564368bb38496 0x20fc085811d0f41)))))) (q (q (q (q (q (w 0x13c5dd826a97cb 0x2f545d882ea84d7 0x19543ce896b05d6 0x181429a852906ee) (w 0x2c1c32d865d0bde 0x19543ce8979032e 0xddc5e7419786ee 0x3641e3839685d7)) (q (w 0x9bc050814b0e22 0x19045e685eb17d2 0xbac0e0855b0c76 0x1f9c5d382270b1a) (w 0x1624463890911ba 0x1e8c36a86ed0f36 0x2ff43d3869911be 0xddc32a879d13aa))) (q (q (w 0x26d417a8640878f 0xf1c17581c10ab6 0x237c32c852d0a42 0x1e8c34c89790daa) (w 0xddc32a87a70f3a 0x231c48488dd0fce 0x19dc49342eb8bfa 0xbae46382eb078f)) (q (w 0xbac2f5cbb11251 0xbae1d583a9118e 0x20c1bc83d10d65 0x21e441d80e50d67) (w 0x3940ca890b0fd2 0xea41d5883b05d6 0x17f42f542eb918e 0x1e744bc865b0c0a)))) (q (q (q (w 0xf1a2f5c3770caa 0x25e432e85eb0a62 0xbac1bb86550f3a 0x17d436e8197118e) (w 0x2514339893a832f 0x15c25a844285d7 0x1a9c00086b10e8a 0x2dbc1c884d9078a)) (q (w 0x109a000c37717ee 0x167432285db14ea 0x24fc1a5811d0b46 0xf1e41f887d17ce) (w 0xf1c3398bb31105 0x17bc2fd85f705d6 0x2444339891c8bd7 0x2e9e0e683e88e23))) (q (q (w 0x23944da4bcd8606 0x23c44da4bcf8fde 0x2f3c3398bd58ff6 0x17ac5dc8711179a) (w 0x14d4294847f0a46 0xe7c5db865b0cba 0x25ac3d3871d06ee 0x2bea2f5c79d12f2)) (q (w 0x1c4607284d11572 0x14a457dc6731195 0x1e744bc865917d3 0x2fd646883770caa) (w 0x92c1a580e51519 0x15740e084cc97f3 0x1d1c3b084b30ac6 0x147c46f8a930e66))))) (q (q (q (q (w 0x1e744b587a70d32 0xddc32a87a50eda 0x65404588be8ec3 0x230c3b08a9381ca) (w 0x17dc3048afb117a 0x2fd432b8bf9119a 0xea41d5886d105e 0xddc32a879d12d6)) (q (w 0x2fa432e476191a2 0x25e42f588d10ec2 0x17ae1bb86550f3a 0x14a433b8675127d) (w 0x1e744bc86590ec3 0x1eba57dc3770caa 0x1acc0ca4be986ee 0x247c422888317eb))) (q (q (w 0xea433a80e50ffa 0x11a43c24c078756 0x1bec1864c138c1e 0x301c5f44c158142) (w 0x24fa57dcafb0cae 0x1d8432e4be98cee 0x1e744bc85eb15f6 0x249a2f5c3770caa)) (q (w 0x4ac5d147618ce6 0x42c08e8a6d0f52 0xf041a582bd01ca 0x20ec1f483e305da) (w 0x19cc493853103a2 0x17dc43c89290496 0x19743d3871d0bf6 0x1e744bc865b0bde)))) (q (q (q (w 0x2bee463839f0caa 0x2bec3a185210ec1 0x196c32e868f08fe 0xe7c5db8bb9179a) (w 0x242446e87e7118e 0x1e744bc87a70e3a 0x24b433a83770caa 0x65e2fa81970bd6)) (q (w 0x17ae1cf83a51111 0x17ac51482051111 0xddc32a87a71332 0x2bee33b88988ec3) (w 0x301e32c8ba38a52 0x19543ce89790be6 0x305e1d2876106ee 0x19543ce8979180d))) (q (q (w 0x301e1d2876106ee 0x3940ca808b11ad 0x2bec1bb8655077e 0x305c60385fd0cae) (w 0xe941d588691056 0x1e744bc8bd30752 0x2bee3b083770caa 0x2bec5148ba30cb9)) (q (w 0x25e43d389990ec2 0x2bee1bb86550f3a 0xe942f58675113d 0x19cc44c4ba395f6) (w 0x28a432e889f0a52 0x26644bc8afb1746 0xddc32a87a70f3a 0x2e8e10b868095f7)))))))) (q (q (q (q (q (q (q (w 0x26645dc83390d52 0x3e418182f30e3a 0x29640be87a701d2 0x301e1bb81d10caa) (w 0x2c1260bc71f0f65 0xe941bb8c198be6 0x306c339892c9837 0x23743f38c07124e)) (q (w 0x24b2603c3a51212 0x301c4638c190cea 0x2e8a603c3a506ee 0xce435480e901f2) (w 0x2edc5dc8bcd15ea 0x30661d2871d1332 0x306460dc7a70ca9 0xb3c14d4c19918e))) (q (q (w 0x1cf428c83950726 0x11fc00286830dde 0x196c07480f9042e 0xe8457a83391602) (w 0x1e742c4899912f2 0x1bbe1d2879b0f4e 0x242444a8c070caa 0x65c57d87e711ba)) (q (w 0x2ba0cbc5f506ee 0xa7440d8afb827a 0x9e412983610422 0xd2c05880b317d6) (w 0xf041e2824b0d52 0xfa41f08807103e 0xc1430285fd0e66 0x1ef440787bf0be6)))) (q (q (q (w 0x2edc3768817102a 0x11fc1b987a70e3a 0x14d440185230cb6 0xe7c3ce89790cba) (w 0x19cc4114c07901a 0x14a440e8c07183b 0xe7c3ce89790cba 0x17cc60e4c07901a)) (q (w 0x148c346881d0e86 0x40410b852908fe 0x2774580865b01e2 0x26644bc880915ea) (w 0x19543d3879d180e 0x203c4068373073e 0x2072603c8150f7a 0x196460ec5290cee))) (q (q (w 0x135260fc79d12f2 0x168c202834b01ca 0x195c2fe881f0496 0xea44038c1f0bde) (w 0x197260fc79d12d6 0x1e744bc8c1f183a 0x89c2c94b4b9696 0x30864ea8c1f881a)) (q (w 0xf3c1ac82631041 0x205c5fa8beb1847 0x201c1d588030f7e 0x2d2c32a83630752) (w 0x9342c7881e97eb 0x3943ca834d0426 0x20741ad8af70276 0x206c33b83cf1846))))) (q (q (q (q (w 0x26e4511865506c6 0xd12611c65b0f66 0x207c4038c258496 0x308c2fe8605184f) (w 0xd8c33a882317ea 0x2d2e6038b4b0caa 0x1e744bc8c1d1601 0x2d2c4048b970caa)) (q (w 0x17d40cb8819180e 0x2d2e20384d8832f 0x6fc39986250d1d 0x12c453687470e9a) (w 0x1a645fb8b4b14ee 0x1b5431e864112d6 0x1bb418281650f46 0x1e744ea8bfd0f4e))) (q (q (w 0x1d0a312c3770caa 0x3ac268868d1456 0x1bb40b28bfd0c4a 0x18f43ce89d50f4e) (w 0x19543d186d5060a 0x199c1b0416586ee 0x17fc219857909d6 0x8442d8829d0ba2)) (q (w 0x22dc12582630b6e 0xd2c085811d136e 0x1f4c0b288b50496 0x22ac45287d1115a) (w 0x188c32084a70ab2 0x1b5445183050c7a 0x202c1bb86550f46 0x25e432c8bd30a46)))) (q (q (q (w 0x202c1bb86550f3a 0xedc41686350cf6 0x59645183b510d6 0x196a312c2d71369) (w 0x19543ce897902ca 0x16c20b2c80b06ee 0x22c596474d84c6 0x28ae4568bfb032a)) (q (w 0x22ca53bc5d50e99 0x19645fac5290ce6 0x1e740b288b912f2 0x22bc40583770caa) (w 0x21aa0b2c1970bea 0x2fe645183b517f2 0x22c603c8ad1659 0x307634880e5032a))) (q (q (w 0xed432b882d10d6 0x19543ce85f5076e 0x228c40588af06ee 0x1972611c165032e) (w 0x25e42fe88b917ea 0x30a61bb86550f3a 0x22e43028bb310d5 0x2fd44574c2b8bde)) (q (w 0x30a445a8c2b0cba 0x25e44b585f51846 0x22bc1bb86550f3a 0x5960b281971016) (w 0x14a45fac6771165 0x19543ce89790cb2 0x2ab426b4c2386ee 0x181445a886b0496)))))) (q (q (q (q (q (w 0x195c3ce896b0bfa 0x30a633a88b8955b 0x308c1bb8655155a 0x22d429a8bb0955b) (w 0x25e432e86050bfa 0x308c1bb86550f3a 0x17d40b28c29155a 0x5960cb880b115e)) (q (w 0x1e9c4cc83b11451 0x2fd2556c3770caa 0xddc33a88b90e9e 0x221c4058aad1146) (w 0x17d40cb88af02ca 0x65e2a8831682cb 0x66c3d588c11192 0x80c58682f51706))) (q (q (w 0xd2c085811d0f26 0x2a140cf824b178e 0x22f446187a30daa 0x232c1d5882f0faa) (w 0x21b429187110a52 0xe7c32c85330752 0x1e744ea89790cb6 0x21c20cfc3770caa)) (q (w 0xc5e2a988bf0116 0xc5c2be84bd117d 0x232c0cf88d1062f 0xeac294886d105e) (w 0x196c32c839f0752 0x1e744bc85f502ca 0x1dfa0cfc3770caa 0xddc32a879d12d6)))) (q (q (q (w 0x17f4466824b0bde 0xcd4102860510da 0x24ec5f3877e840b 0x17bc4888bcf0bee) (w 0x1c4629985230a52 0xe52000c5890001 0x2ae4420818f02c6 0x17a42fb800101ca)) (q (w 0x14d432b858908ca 0x2432542c5330a52 0x101c47c84c3055e 0xe3a586c96b09b2) (w 0x2c343ce4bc78c56 0x1c6a586c3770caa 0x261c48e8b0d1766 0x1e744b587a70d32))) (q (q (w 0x2c362f783770caa 0x26d25e7cbdd0b25 0x1c6a5eec7c11062 0x3942688ab9179e) (w 0x275434c8a85161a 0x148c10287a50dae 0x2edc5dc87110a66 0x195c3d3871d179a)) (q (w 0x19543cd879d12d6 0x5ac1ca471186ee 0x1b24000c00101d6 0x21bc35685e90bee) (w 0x195c2c488750f92 0x14cc29185290a6a 0x2f345db8bb90e22 0x1e9c34c871d0f36))))) (q (q (q (q (w 0x1e9436b879d12d6 0x195c10283770caa 0x232c18b886c8d93 0x59436488d1105e) (w 0x14a429a819f040a 0x10fc47c43178bea 0x168c2ce84050bb6 0x1b2624c84970476)) (q (w 0x1c46085811d0e29 0x93413a8b990e29 0x1c440c7834b0426 0x261c48e88370d92) (w 0x1c6c1f483c102d2 0x2edc5dc82f90e7e 0x1a64376871d179a 0x1b5c3ce896b0f4e))) (q (q (w 0x1b261bb86550f4a 0xddc0a78a8b04d5 0x3ec10a868284d7 0x764177826b01d6) (w 0x1b4c352873d0d1e 0x6641c946a58e86 0x1b4e135819d0333 0xa541ca81a10721)) (q (w 0x1b4c07580fb0d06 0x1a8c34641a18e7a 0x11d413d82a7043e 0x684352805105f6) (w 0x230c45e87d50e86 0xc5c30585fb0d92 0x14d429485230a66 0x1bd43cd85890cae)))) (q (q (q (w 0x25ac3d386990dda 0x17bc1bb86550f3a 0x67e2fa819f040a 0x20bc4368a9309ad) (w 0x19741cf83a90756 0x25e44b585f5033e 0x67e1bb86550f3a 0x2102102c2f51535)) (q (w 0x66c54543179762 0x2522351c3770f56 0x1b26482893714b6 0x1042369c4c316d1) (w 0x1b3c39081d90d46 0x2eec399873904d6 0x7640cd814a8d47 0xddc13586a3009e))) (q (q (w 0x13645dd87330d9e 0x1c4612585a28d47 0x2f823e4c3ab0d35 0x9d204cc09903b2) (w 0x1a0a0ecc2d5059a 0x52c153821f0952 0x2e4028847504f6 0x162439e826b0d46)) (q (w 0x1a645b786ed0f36 0x1e744b58bbb0f4e 0x1a9210fc3770caa 0x1b3c1bb80990342) (w 0xbec29340998e66 0x1cf404c809100a2 0x34c0cf409186ee 0x2f1c495409982ca))))))) (q (q (q (q (w 0x249c3f4890b124a 0x17dc4da8521033f 0x1f9c484847f11ba 0x53c02b8a5e8343) (w 0x24243f3837703a2 0x1e943b68699033e 0x1c745e68bb9176e 0xddc49686550f4e)) (q (w 0x67c0728ab8833f 0x11fc43c860f08ce 0x2f345db80a10f0a 0x1c745dc87e71212) (w 0xddc46386550f4e 0x42c3d4419f9252 0xa9c13d426b823a 0x36c1ca8143054f))) (q (q (w 0x50e10a868081b7 0x36c1ca8145054d 0x304428c86ab0286 0x17ec17c89b507d2) (w 0x162446e81a1033e 0x1aa437686f50f36 0x25e432d865d08fe 0x2edc353869f0f3a)) (q (w 0x2ee43f38909179a 0x24b432a87a70e3a 0x1b741bb88c7073e 0x2640b285f5118e) (w 0x67e1bc8b7e81b7 0x196c1d481a190f2 0xddc32a879d12f2 0x68210ac90b0fd2)))) (q (q (q (w 0x85448587e90c0a 0x21e41e0898a8343 0x8562f485fb0722 0x24b43f4890b07f1) (w 0x17d404c80db0342 0x2ecc403409982ca 0x2c1c30280db903e 0x17bc4068373073e)) (q (w 0x17dc2fd80da8343 0xf8a06dc5ef1032 0x27ea0ccc3c50332 0xd8440d838f027a) (w 0x9e412988170f7e 0xfa41f080b30782 0x1ef44da80b10606 0x203c40e8373176e))) (q (q (w 0x36c1b98199102a 0x1e6c2c481a11046 0x25ac3d386ed0e3a 0x14cc29185290cb6) (w 0x19543ce89790cba 0x2064406839f06e6 0xbb4190840a8167 0x66c0d2855e81b7)) (w 0x26406980b28343 0x4cc5f502ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51353784981303350616164336740181384258101019897350009242035828550929700804356135912177689),(2,14942159955973048942596),(6,13826097285),(10,13826097299),(11,13826097315),(12,1080952980809744496),(29,89070240825351),(44,9740061028098951421956),(45,9740205143287027277828),(46,193140408490553001469529890820),(51,70126147051758942621581445),(56,756688309946753156),(57,900803498022609028),(58,900812294115631236),(60,742796666782169733297973993489),(61,25942680003081725013854013281011702741382419578886),(72,42277241260327084195855822343001876060280532751724554796013679116744111594601827696525316),(76,4462655054090116658735199319187497),(80,14942214005766452543494),(82,66498742254984565988753449),(91,12101532526851584983057),(95,34155991619647569920237593),(105,140750441848992),(109,4103685603062361720682354337977842528175399016),(111,544755884086580969457321222278),(129,1703885825068828578298268649308164),(130,995364242830393397),(148,596747853952022052270171693201),(151,152834129715218),(153,999917878961709203),(159,963857191877664914),(161,294104919601264617137366344519923808780810638799716356),(178,636367678934940445864138440745),(179,2629913),(180,6004041408409253314659838192721941),(188,12544168809628141068308),(190,3837215534296473141280),(192,13909137799641668452384),(203,9445746396616157896864),(204,96725650417215588662706207),(207,77378853383188881012424838),(208,1585320401322631191),(218,963871486468358293),(234,1582186419313723367543556622385158),(236,89464606297072073175277604),(254,1008911880453062808),(256,1391681010508718133),(258,111225344855154133039439913),(260,1860009738398629923),(262,1062946280761041036),(266,3501565485360328595957475898879208289636679739),(271,44845322806867455208065223508920728282927050759773355033017655316),(278,11419197076555677939049360733958707010131013451780),(299,161631296610338),(307,1035923583082487970),(309,7822234727856383107156),(319,8892258482369632387206),(320,562996686424023069),(343,9445746396616157954208),(364,12953518230),(366,927846538478362758),(367,1076457628526428294),(373,1157550456076796000),(379,1393950400650569263106893410370587686361759750),(392,118210252177567),(393,435807185773713844138603446325),(395,7121258449753059196956),(396,8892258491165993844870),(411,207266331328604),(427,15101255833),(431,105563384709184),(455,5192893617573151474636732247572614),(464,11363460092572981370921),(479,34437892466010122557286081594996952427339322695700),(483,349849490065826855912178801583380750499868),(485,12349391007),(486,77380144713827433644818566),(488,927847638929375366),(489,596757225156500127326517338246),(501,4612068855185596981268),(502,118210252177555),(508,77380144713827433443491974),(509,89070240825411),(512,887298196832829572),(513,109412279795844),(517,33617392460286867215829845527308978972673207762992),(519,11953868503918762827780),(520,11953940561512800755716),(521,11953940565911115702276),(527,1044961021121560709),(531,954875284611965060),(532,1026932878649892996),(533,1026937276964839556),(535,2670663),(537,117661167575174),(538,126457260597382),(539,126458200121478),(564,14942340130748496445506),(566,923326993851793540),(567,1671303),(570,89464347826477860678557704),(572,186922681606164),(576,49187115389179558831165582860662022152),(578,9445818464106203160752),(591,1080978823225868432),(598,99135754568056224639754248),(600,12396644407632368042000),(601,12396716465226405969936),(602,12396716473473078755344),(613,1008921229187940496),(614,192420910940190),(655,1531277205727518740),(678,12986944727639021322271),(679,201218077835310),(683,123160269340830),(690,109962438172777),(691,7600927850414539522182),(696,37782510914144219571716116),(708,3383611),(719,8707903660212067082409),(753,584378126958095135251296002188),(757,864790092890742843),(758,1860047126492176426),(762,8117522247922920652924),(767,37389060903548256891706664302048157830),(771,980472087565787576298069237766),(782,1671292),(786,18445188599786478742658567536663199750),(787,201218144985134),(788,1044941228167471240),(793,131957436235950),(809,1715930838434521124),(828,8892344059559786422432),(830,14351864145614343290884),(831,27038940060053916451888348754959870716608491257862),(832,14499438098204019703812),(833,14647012050793696116740),(834,1582191371073917402547305542893572),(835,14794586003383372529668),(836,14794766178158820032578),(837,14610172612439680614406),(838,15089733908562725355524),(839,15089787958356128956422),(840,229254349103124),(841,1391681011582730300),(842,3481897),(843,3514709),(844,3547417),(845,1711436583582269469),(846,3252489),(848,3219725),(851,14351918195407746891782),(852,14462598659850004201478),(854,14794640053176776130566),(855,1914052933927075875),(856,319780864324141062),(857,4178654277917684895792980462510214),(858,3481929),(859,1040435979876638870),(860,2318615),(861,3252503),(864,3449113),(865,3121433),(866,13909097250749998596104),(867,3219739),(868,1080989815791288392),(869,3547421),(873,9445818460258180866224),(874,3481969),(875,3514697),(876,3023177),(880,3252519),(882,3350823),(884,3449129),(885,2531625),(886,3547433),(887,513166580654337898795941605926514295250950),(888,3350827),(890,3547437),(894,3350833),(896,468405151129174036),(897,131956697014313),(900,9445746396616225120416),(901,16175194236),(902,106398385283837611307434014),(903,23576378033472625478598662),(904,1062975419295637677),(905,3350847),(906,89070240825423),(909,564532698138107373520033136656),(910,3547457),(911,28253683768),(913,3219781),(914,3252549),(917,3252551),(918,117110136406173),(920,3219821),(922,3318097),(924,14352044320389790793794),(925,1049456374277546118),(926,14610298737421724516418),(927,96716463925155532466659369),(928,113810326306948),(929,15053020595190753755202),(933,900808995714924616),(934,130857454854307),(935,415993796993228106792044003381),(936,127007083520058),(938,574474001664461016664517189785),(940,12953518246),(942,1947311891813782304172406491709446),(943,774708206148550700),(944,3894668340098364753835750450339865),(946,756693807639068712),(950,3514721),(951,1026909785281298532),(952,1697914240901873700),(953,633897239502344451990326739078),(954,3121509),(957,729668911339962396),(958,126454710026372),(959,12544848945540783964245),(960,117658617004164),(963,12953493525),(964,810737003167514676),(969,864780198695960640),(970,729666712316706840),(972,89070240825468),(975,130857454657734),(976,1008895386771816544),(980,954852191243370580),(981,328785314464317460),(983,468424944486121492),(984,66498779121444518171295876),(989,14228750420),(993,8412471988114417819676),(996,1711436583582261277),(1004,130306423758996),(1005,554626153516774707917492453380),(1006,1026943871617933408),(1008,94568469504061),(1009,8560320691077555454084),(1010,111225344855152482161369129),(1016,106398385283834862528364574),(1020,99136086609449551411879961),(1032,113263389147164),(1049,186923151433795),(1065,113263389278252),(1079,425883413369146834369548369936),(1080,8117382631936291479692),(1094,101167217746067),(1107,123709889658908),(1119,13691781184),(1131,13691682868),(1132,732891937394475107832152924165),(1133,732894658104826098746225098777),(1135,84628386293598462681448465),(1137,13134536690777708634148),(1139,89466672332408328242364424),(1141,12101960385859286540356),(1143,123314344747336099095494722),(1145,1035932928931324066),(1147,1531277205324406809),(1191,131956832239721),(1192,1031445275444158665),(1193,1531279404817883209),(1194,8892371076208808763528),(1195,9445746381771072995485),(1196,8301962670360853979270),(1197,11252865191024542220294),(1198,3416373),(1199,3088693),(1200,3088741),(1201,8302025743849005523104),(1202,77380144857964064948953233),(1203,3449141),(1204,2150158270771006118228631549427716),(1205,3416405),(1206,3481957),(1207,31435797858561011640344612),(1208,1391671665465532452),(1209,1026915284316102803),(1210,633898146602641110428921700497),(1211,77380144799411771899379857),(1212,3416445),(1213,3121473),(1214,309514329666964401109491712025),(1215,14056711752231344865312),(1216,3121461),(1217,1085495068914458788),(1218,1085495068914524333),(1220,8301962680807086891142),(1221,9445818439365110898848),(1222,122059683840150),(1223,11363464596172608741417),(1224,12987070831177568092189),(1225,2793781),(1226,18135953568264067204939784),(1227,11400340052877007552520),(1228,3547445),(1229,1950091627758788628),(1230,563000536660934676),(1231,96716463916146683407474713),(1232,1071983720276500646),(1233,3449209),(1234,117110337872019),(1235,3121521),(1236,2892117),(1237,3121505),(1238,1715924790651093024),(1239,14056711751131564736544),(1240,1013428677709635732),(1241,64684320512399743386796166),(1242,2150158270771006118235229424582662),(1243,89070240825402),(1244,3449189),(1245,954858789118541908),(1246,8412530542063915925548),(1247,3088725),(1248,1062975419899781284),(1249,64382716314343088936083592),(1250,2629941),(1251,8855464037671833509925),(1252,1535780805421957152),(1253,101167217713299),(1254,959366236768223379),(1255,13909137799641399951392),(1256,4169401060404647886880),(1257,101167217844387),(1258,3416421),(1259,3023205),(1260,126457260343401),(1261,93089686457301145810575380),(1262,1387144423317872676),(1263,7600887309220524982406),(1264,12986944727638283100185),(1265,1085473625417842848),(1266,2924885),(1267,106115221553312),(1268,1391669466240679972),(1269,31435797858558812415623188),(1270,574469467638996418572978274436),(1271,101166412488854),(1272,1044961021927170212),(1273,1715930838636208196),(1274,37782326446705681700921369),(1275,1040450275608436886),(1276,3088681),(1278,8560329682881567031432),(1279,110514274500632),(1280,12349333654),(1281,101167217877155),(1282,110514274631720),(1283,99517413482644),(1284,11400380604517389303840),(1285,684582881582293016),(1286,169880251301908),(1287,7600914335216537043078),(1288,12987070831176964505632),(1289,105564458917952),(1290,77379554481080115515695264),(1291,1031425481885687956),(1292,1008900880973963325),(1293,68174083498029),(1294,1040453574143320214),(1295,1062977070777934025),(1296,117111142907997),(1297,3449173),(1298,187475121897532),(1299,206713085427753),(1300,11363577188362517651481),(1301,66497598579371094182174778),(1302,1445708812404367385),(1303,1013431423467847708),(1304,1040450275608436889),(1305,206718655463452),(1306,1071984270166909129),(1307,1085495069049020617),(1308,72845381487569829492818054),(1309,972894630654976133),(1310,11806641322452408827960),(1311,7600842268826271875206),(1312,633898146455031146636224569520),(1313,1044961021926908037),(1314,1062976521022021796),(1315,1040457422299799716),(1316,207266331328572),(1317,9445746394417000456352),(1318,77380144857950869467300013),(1319,11363757330148387823652),(1320,1697890048626040868),(1321,5755654397764904976412),(1322,309517654397435780977037541401),(1323,69823915520289693616095396),(1324,468407350353895444),(1325,1040457422434017446),(1326,118209849376921),(1328,99136086609449551411879944),(1329,70126147047255342994210949),(1330,11141300287),(1331,3514649),(1332,3088665),(1333,13909097250749998612500),(1334,3837174986504583430164),(1335,1008892082800304153),(1336,1269911),(1337,1400999),(1338,8707786537483153735837),(1339,1085498367583789219),(1340,1062975420436684964),(1341,104465954054307),(1342,7969961814928219381896),(1343,27918139448),(1344,3837215533746717368356),(1345,1531270607113986073),(1347,1062976521021759652),(1348,32644834507258870775586852),(1349,84627500849882925092773908),(1350,841868443768326590510899109908),(1351,693275741144415467583658205204),(1352,118210252177561),(1354,13134590744420476624932),(1355,102762421346442267177754644),(1356,84628386334139105665007636),(1358,107598567396306945705582628),(1359,2924841),(1360,3837377677627759034388),(1361,206720334069864),(1362,1414224295399751739),(1363,96716463925156082222342169),(1364,96716463925155532466528281),(1365,118209849376915),(1366,37782769168566199307804697),(1367,12987016787981905764384),(1368,693275741587213894793495289881),(1369,2693517401725944012832),(1370,1085497268072390820),(1371,1062975419899478157),(1372,125906229502100),(1373,12148088996),(1374,125907034874025),(1375,3837174995301750325284),(1376,963857191877664917),(1377,12953493668),(1378,12148121769),(1379,31435650271097623081779229),(1380,127006345199785),(1381,77380144848956864352297136),(1382,12433456811741953523718),(1383,2271830445472209030955562512285702),(1384,12349259839),(1385,8707786535833684967581),(1386,34155991763765506775162905),(1387,117110337872029),(1388,1603389776219381796),(1389,117110337872025),(1390,2693517401725742686240),(1391,671093523109838901),(1392,279805884528767039750283829277),(1393,10330856755609085313032),(1394,11400340056725499576328),(1395,34155991619647569920262169),(1396,1711436585461653564),(1397,7600927850414807957638),(1398,37783101313563759798091824),(1399,209463139803156),(1400,4612172457770383540244),(1401,12348350487),(1402,11363757331797856657428),(1403,1531292599292960788),(1404,68009789020197737504948358),(1405,7933027788885991751814),(1406,31434469656956707772112928),(1407,1711436585125814331),(1408,1711436584052023349),(1409,1711436584052072507),(1410,563009334029025336),(1411,563012082606768184),(1412,8301994210404001357972),(1413,990910129817329812),(1415,25691887528330433447272456),(1416,18135953568264067473416200),(1417,869294245227561108),(1418,1711436584387575837),(1419,37782326446705131945107481),(1420,3394583748519991353364),(1421,132506722296006),(1422,3088753),(1423,1085494519159070913),(1424,113262516633734),(1425,207266331197500),(1426,130857454854279),(1427,4612100382582213353492),(1428,8782738975023360826067594590232584),(1429,101166210342935),(1430,13826097210),(1431,95668115996730),(1432,127005942423702),(1433,12752191623),(1434,140750441873584),(1435,1085497267937976521),(1436,13134568226422339772457),(1437,89465565527763905669283876),(1438,563000534513328169),(1439,2924873),(1440,111225344855152483302449200),(1441,1481741458788089892),(1442,209463139803204),(1443,8449577152597792981016),(1444,123160135106757),(1445,1531279404348022804),(1446,31435797881084508140503048),(1447,1603343596999450660),(1448,140750441676953),(1449,12349333657),(1450,77380107892395230996316329),(1451,8560284664479895593158),(1452,2271892346101135253292025345753104),(1453,126457259892841),(1454,19647221536769141228437524),(1455,6789122479188067115144),(1456,1040453574210543817),(1457,123709488177302),(1458,8560262142083443769353),(1459,1657386792527921231),(1460,9445818460257040015536),(1461,123160135106767),(1462,130307162087636),(1463,1261038683667202055),(1464,193520556802127),(1465,11400380605617169432624),(1466,8523395679932774949014),(1467,12752044055),(1468,1153045214162182304),(1469,117659019386985),(1470,12751003671),(1471,77378853383190530279866502),(1472,1445688469493293092),(1473,1947304459941199242945950717706246),(1474,8892393620598915866800),(1475,9445818464105330507885),(1476,85770296074293),(1477,8892375604548789969060),(1478,1085495069048881318),(1479,104465954103465),(1480,8412471985915394564120),(1481,999917878962077849),(1482,1556615),(1483,92369177747509),(1485,1080969475564830879),(1486,15347943288499343638548),(1487,106115624018070),(1488,1013431976379097286),(1489,973040820109872077192202076164),(1490,1062976521022054601),(1491,96716463916146683407441937),(1492,23575750758599129364037638),(1493,13691584552),(1494,828761848849531013),(1495,6004321182858131810604714710810632),(1498,2129813958422254607315556454531081),(1499,96716463916148333211934761),(1500,96716463916148333211803673),(1502,441055131074998500295708946842028263940121),(1503,1603372184301797477),(1504,500944827835635266165339582521501240598536),(1505,7646748226461208552894461410353177),(1506,193520556695584),(1507,5192893615457531290311131191836806),(1508,4169256928722756640800),(1509,1711436585461579853),(1510,96716463916146682937679889),(1512,12953493670),(1513,1711436585461522509),(1514,4868055635485055811972414025482256),(1515,1657386792259280944),(1516,7140240110045289796707033200984080),(1517,12953493652),(1518,3164318368661698062457567396986896),(1519,31435650230548181924626452),(1520,1261038684137005063),(1521,732891938021731961982089986073),(1522,8264956585624875040796),(1523,8264956587270854148140),(1524,1157557058582478944),(1525,6678451024144356253720),(1526,31435650271097073325965341),(1527,89464347826477860678582277),(1528,71334224231069790831403165),(1529,96717644530288698228932637),(1531,84627205701977745270145041),(1532,6896586299814678274174734989500474),(1533,815240603533221946),(1534,13134568226422339739683),(1535,554644289544030867989094334489),(1536,864785694038827049),(1537,140750441808032),(1538,31435650271097623081779225),(1539,1671226),(1540,77380144799411771899715744),(1541,16107798640),(1542,77380144799411771899748512),(1543,732891937394493123879929782280),(1545,2271899778577775274351287710793772),(1546,2271823013599736708748040867020806),(1547,25569329208),(1548,19367037736331987734350392402801804068064854220806),(1549,28991881272),(1550,1032508490067380065632200073274),(1551,13134550210373489074181),(1552,15385052987366054371333),(1554,125906430894253),(1555,6789217054227264012312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2366292,get4 s2366292 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2366292 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c2f485f70001 0x2edc5dc86a9136a 0x14a42918533179a 0x1f3444588911112) (w 0x28a43e4865d0cb6 0x26644b589790dae 0x1e942c4871d0d32 0x19543cd87a70f3a)) (q (w 0x62f583770ec2 0x23744848c191129 0x61bb80010fce 0x94c059c22f04e9) (w 0x80c33e82110db6 0xadc15c816f0f12 0xf441fa82ed15d6 0x6540c780870106))) (q (q (w 0xefc07280eb01f6 0x14a432c85f30bfa 0x1f3443487a70dda 0x2f4c44987cf1116) (w 0x255a117c79d12f2 0x226406dc3cf01b6 0x21a43d186d5045e 0x20ac44987cf0752)) (q (w 0x1e744bc87c9074a 0xfd2117c3770caa 0x8bc44f832301be 0x21a43e788931056) (w 0x26400083a9074a 0x1e744bc87c902ca 0x37e2fa83770caa 0x1b5430280db10d1)))) (q (q (q (w 0x224c3e7865b0f46 0x14a444c87c91056 0x28a43ce89790cba 0xddc32a87a71332) (w 0x8be1e7867881b7 0x87c07580fb0121 0x1e6c2c4860b0bf6 0x1e9c34c86ed0dea)) (q (w 0x14a432d87c912d6 0x25e432e85330a46 0x2461bb86550f3a 0x227c048822f10d1) (w 0x2244294889901b6 0x37c514865d1116 0x1e9c3ce899912f2 0x41ec83770caa))) (q (q (w 0x2462fa81650132 0x25e406dc5f30cb5 0x19541d2879d0dde 0x242446e87e706ee) (w 0x25e410a865a81bf 0x1e6c3ce86ef0b12 0xe9406f892d0caa 0x1f9c46e8909112a)) (q (w 0x5941bb80010122 0x208a000c0990bea 0x206c41085f3178e 0x14cc341881d0e7a) (w 0x40410b85290a46 0xce4580865b01e2 0x1e744cc897915ea 0x2e5c1d286550f4e))))) (q (q (q (q (w 0x1ef440a88171012 0x43df8819101e 0x60b285f50132 0x2462fe8bf91169) (w 0x26645985511161 0x196429488b30afa 0x1e744bc81650bea 0x228c1828641094e)) (q (w 0x22bc32a87a30daa 0x244000880b06ee 0x22bc32a879d12d6 0x42fa880b06ee) (w 0x1e742948c1c8123 0x20b440583770caa 0x228c1da886b076e 0xf54130836081bf))) (q (q (w 0x15442a985ff027e 0x85600988ad0fa6 0x8542be84bd1659 0x185c3bf4215915a) (w 0x28aa10fc237115e 0x44168165042a 0x2ae410f8bfa842b 0x410a886a843f)) (q (w 0xedc45780df1166 0x22e42fa88a3076a 0x652048c0010122 0x296c45440df8106) (w 0x1f4c0cf422f916a 0xfe445c419f915a 0x5940698090854f 0x22e410f88b48123)))) (q (q (q (w 0x2ca10fc5f30bee 0x2fec169820317de 0x22d40df8ab9136a 0xc14583817d07c2) (w 0x1ce436d82151172 0x22943e882a3043e 0xcd44b586ed1156 0x1e9c38e88a3179a)) (q (w 0x20b429985230cb6 0x197429488b30a6a 0x19543ce89790122 0x17d4457880b06ee) (w 0x2ef426c40b38002 0x5a4169827900ae 0x1ce40df8721136a 0x17ec305817d07c2))) (q (q (w 0x1f44059886b05f2 0x25ac37688ab114a 0x1e9c38e88a3179a 0x197429985230cb6) (w 0x19543ce89790122 0x22bc2fa880b06ee 0x181415340b38002 0x1f4c32d819f10d6)) (q (w 0x19543ce8979115a 0x17d404880b306ee 0x246000880b02ca 0x22e43a7840b1165) (w 0xc4c17683230642 0x22b43e983b910d6 0xddc32a87a30daa 0x2ce4058aad1146)))))) (q (q (q (q (q (w 0x2cc0b4c3771451 0x1e9c4cc8091110e 0x22bc40583770caa 0x62fa81650002) (w 0x185c048c24b1489 0x230446788d110da 0x2ce1cf83a9119a 0x39426c84050b41)) (q (w 0x12ca0b2c24b1572 0x14a42b184d308e6 0x19cc1c7419f83a2 0x1d140cf87dd042b) (w 0x2edc5dc862b0d4e 0x1fcc4a18933179a 0x24544a289170fea 0x288c3b68165119a))) (q (q (w 0x1ee43d987b70e3a 0x17342e480b30b72 0x25220b2c3770b86 0x2464a289050122) (w 0xa8c33983c705d5 0x130c3158646843f 0x16e448089430fba 0x210c085877c854f)) (q (w 0x87c4c282a6856f 0x196c29485ef0122 0x16e40b287c90cba 0x170c2e685c90166) (w 0x13d42628afa82cb 0x154427f84310af2 0x2524364893704ca 0x247c33d8945120a)))) (q (q (q (w 0x28dc49e421f8ffa 0x19cc153c93111fe 0x295217dc52905ab 0x2f84566431385f2) (w 0x2f345dc81d1033e 0x233c51b88c8833f 0xc865b8819f1182 0x17242e685b905aa)) (q (w 0x288c3dc86990e3a 0x196c3d987b70eda 0xe541c982cf06ee 0x3dc519818f02c6) (w 0x268c17d8af101ca 0x196c3d687b30b12 0x17342e480b30b72 0x87a17dc3770b86))) (q (q (w 0x1f5434643b985aa 0xb3c307819f052a 0xe541c987830bd2 0x10440b187270e4a) (w 0x3ac07d847b031e 0x2bdc2698a3301ca 0x1db44198b7111ee 0x1c7434c8a231346)) (q (w 0x1ee43d987b70b12 0xddc294865d0f5a 0x16e410f82fb0772 0x170c2e685c90166) (w 0x17b20cfc5f50002 0x2f543c582970c4e 0x2f345db8bb90142 0x196c3d687b90e3a))))) (q (q (q (q (w 0x87e1bb891d0ff6 0x93411d80150801 0x17bc522859b174a 0x1ff42918533043e) (w 0x50a10fc949123e 0x1a7c26b80eb01f6 0xfa435386a9038a 0x288c5e68bb71772)) (q (w 0x1ee43d9871d0dea 0x241417c821f0cba 0x24744688883128a 0xddc05987fb11e2) (w 0x1f745e389328287 0x87e48b87f51286 0x21f44408bc710f5 0x24c217dc7cb10ee))) (q (q (w 0xaca1dcc8ff0862 0x21c44da8077052e 0x154c470890d0fd6 0x2c6c33883b90aa2) (w 0x154460443bf8c56 0x24f4205c935078f 0x1cfc1e083bf13b2 0x17342dc82fb05f2)) (q (w 0xddc5e68bb9176e 0x232c1e388c8877f 0x268c51983bf1182 0x1ee43d9871d0dea) (w 0x17342e480b30cb6 0xcba1dfc3770b86 0x191c32484c905b6 0x2762197c62b0b62)))) (q (q (q (w 0x17bc153832f0816 0x14a42918533077e 0x17342e481430a6a 0xc821dfc5b90b86) (w 0x1c742e485cd0b72 0x1edc3b687b90d32 0x58c1c98395059e 0x39407b8a33031e)) (q (w 0x1ecc4d18a2309ae 0x19743d6858906ee 0x230436988ce82c7 0x166a167c2ed05f2) (w 0xb3c15a83218bde 0xbec153834b0426 0x16e40a18163043e 0x134c20287b90dea))) (q (q (w 0x3dc519819500ee 0x268c51184d701ca 0x2cc32e83770f66 0xefc2e185cd0b92) (w 0x17d40008165033e 0x2ce4ff8b1a80ef 0x208a0a1c3c10ce1 0x1dc40988210166)) (q (w 0x42e485cd0b72 0x58e5a2865880ef 0x17bc2028be90a52 0x251412580910b42) (w 0x288c3c38af68123 0x2fa4294865d0f66 0x34c04888830752 0x170c2e685c90cea))))))) (q (q (q (q (q (q (w 0x403b80d30b72 0x10c449240778bea 0x24b449588fb1636 0x17342dc80770123) (w 0x87a03bc0010b92 0x34201416585d6 0x18540cfc4a1002a 0x18ac1978b1b0e9a)) (q (w 0x27640cb8934843f 0x16e4153821f056b 0x14d457787c8843f 0x2cc40942cf81ee) (w 0x208c2dc88210b9a 0x101419040b38b92 0x1a5c3d98a830cb6 0x2bd417dc70712ce))) (q (q (w 0x227c4a280fd074a 0x130c1c788fc8643 0x2c6c59286470942 0x87c30b82b50c56) (w 0x5942dc82d5054e 0xad62948b16843f 0x223c44e8a37112d 0x2c7c4ec42b5856a)) (q (w 0xc8415a821e85ab 0x17241bb85b90b9a 0x1fb41e9421f8b86 0x30240cb84a3126a) (w 0xa9c16a86750986 0xad40b2821f0b72 0x170c2dc83770642 0x24405985c90b9a)))) (q (q (q (w 0x17342dc85f500ee 0x2c6a03bc0010b92 0x185459640918ea2 0x22dc04888b88167) (w 0x17342e480771152 0x25f2000c0010b72 0x19dc15740778a52 0x12bc0e78a108123)) (q (w 0x87e182899e82cb 0x27da157c10b0695 0x47415b42b58276 0x39457b42b79086) (w 0x181417e8aec85ab 0xcbe3058b388643 0x5a61d2820102d1 0x19743d98a2312a5))) (q (q (w 0x260419c42018a52 0x8941dfc65b071f 0x269c31d43c78bfa 0x1ed432d440b8cb6) (w 0xcbc30584a992da 0x8dc5fd83468a33 0x221c435882d068a 0x149e1d883b5076e)) (q (w 0x19822f6c9a70c79 0x154427745ff935e 0xc942608a4c8c1f 0x189e253864a8983) (w 0x2ce233cc37d06b9 0x99451f45f98bf2 0xe041e8835906b6 0x3d41d1833a8d1b))))) (q (q (q (q (w 0x13c079814e8d3f 0x16042a98af881e7 0x130c22d46a38af6 0x1aae11289ea8d4b) (w 0x1aaa364ca0d0679 0x8f41a246ab86d6 0xcae1958a388da7 0x7600e801f0d91)) (q (w 0x25ac19e80271505 0x740a786bf12ba 0x25ec32d401d81f2 0x7441b38b0e804f) (w 0x1b6e4c9833a8d93 0x221a293c39f0a4d 0xf8a36ec3b1073e 0xdec4d946ef8386))) (q (q (w 0x2fe3f080be8e4f 0x134a355c0fd0d55 0xcea399c58d13ca 0x172c31f474f938a) (w 0xdc21347518956 0x138c016815c8ec3 0x134221402d8232 0x221c11288b48eff)) (q (w 0x1efe4d484d28f0b 0x10aa3b0c7610b35 0x12ac2b0442b8916 0x1f4e2038a828f97) (w 0x16da3f4caeb07e1 0x98c1b047f58c56 0x255e1da83e09067 0x157219bc3370ca9)))) (q (q (q (w 0x1da24bec6591356 0x59c0a646918d22 0x266419c498187c6 0xf8c595814c930f) (w 0x19724cfc71d0d32 0xbdc32d49a9935a 0x1aae20386aa85ef 0x7ac0ee83d10fd1)) (q (w 0x26b60d5835a8fd3 0xcea4e2c2e90ce1 0x1aa434089e581d2 0x27fe28e84e093f7) (w 0x2b944ed4a0d81ca 0x276e1b380f5038a 0x284618181d307d1 0x196c23f85210e79))) (q (q (w 0x148432e4a2b8cba 0x163459f843e9473 0x3ac07d8680947f 0x297e072814e949b) (w 0x25a2542c1211361 0x157a549c5f70432 0x84c2d04a9b8a52 0xcec506865c955b)) (q (w 0x1b6636c8640941b 0x1a2634487630999 0x196a566c1d107d1 0xc7c3244ae58bf6) (w 0xc64321877295f3 0x22b40594643865a 0x13242a980ae8167 0x2c6a3b9c64d0ce2)))))) (q (q (q (q (q (w 0x26b416f4afb8b9e 0xb7e1e783f307e2 0x63c0c58493011d 0x2c360ee80ae811f) (w 0x8be2e385bb045d 0x1724117825f1099 0x97c2e6884c845f 0x16e451a85b11152)) (q (w 0x22c411788b90c56 0x7ac586422f916e 0x2c3e2e78984961b 0x1a0a58bc2290615) (w 0x89458b4b2b8436 0x3b6076833a962f 0x2992596c38314b9 0xd62532c3e30256))) (q (q (w 0x195259fc25f0706 0x69c3454b4594a2 0xb2c2b1855f017a 0x10144f483409733) (w 0xd0627084df01ca 0x164c2c7847b081d 0x2ec60d3856093d3 0x27f25d9c4310c1d)) (q (w 0x25842c749fd8706 0x2f1e2fe8bbb8caa 0x19f633e8721081d 0x2f3e11285c31689) (w 0x1972380c5c30e01 0x3d459345258a4a 0x2f5629883bb06de 0x2fa609b84fd09e5)))) (q (q (q (w 0x8a432a895f149d 0x293e2fb865a92bf 0x2fbe00a800d0249 0xd125fac3871395) (w 0x125455b4bf98476 0x128425184f6892b 0x176421885b4956f 0xc141b283e097f7)) (q (w 0x1572608c3b11813 0x20e440847bf8f7e 0x20e64ae83389023 0x91c11a84030b65) (w 0x30761b383e29833 0x308e1dd83af11a5 0x2062614c5311351 0xa2a615c0ff01ea))) (q (q (w 0x1aaa616c287018e 0x14a432e46ab8b8a 0x30c62d58434985f 0x4fa619c26306b9) (w 0x2240c6413f8362 0xb1c34240898222 0x74c1ef8391040e 0xf7e036828e8363)) (q (w 0x157a342c9790f91 0x146c0b646918d22 0x114024828c82db 0x137c0878400986b) (w 0x10c422b4c3789c2 0x231c18088789873 0x1dbc08588409877 0x3dc29a8af0987b))))) (q (q (q (q (w 0x275e4eb858e95e3 0x1a4261fc11d0f25 0xa3a348c1cb0a56 0x4e4500428f848e) (w 0xa3403683d09403 0x4fa620cc3506b2 0x374272413f81c2 0x311610983489887)) (q (w 0x311e12e83d506b1 0xcc61438c2d0661 0xd72624c3ab105d 0x10a2625c0470092) (w 0x313627184e10916 0x1634627c7750cc1 0x1384202851d18a3 0x15040064c5389c6))) (q (q (w 0x315e4bc865c98ab 0x30f6420811d1879 0x13da62cca4f1455 0x4c4d94c5b8276) (w 0x272407b8a969367 0xa2a4e4c1c70a56 0x2ba145cc2d00e6 0x18a254bc3d10622)) (q (w 0x10ca039c0a700e6 0xac14344338096 0x18a412e831500e6 0x18a61b7884a80e7) (w 0x1e2262ec5d30b65 0x310262fc11f021a 0x19a620c25f0bb2 0xc5454b40678bbe)))) (q (q (q (w 0x317218acc41064e 0x13a42294c4184be 0x120c24f44e989da 0x87e1b8821e98c3) (w 0x27d629483b113e9 0x318e204822b0b25 0x1c2632c53b002d 0x31403a4c678192)) (q (w 0x31a6121834880eb 0x1bac19c4c6b822e 0x99e10782668dd7 0x10da21ac04b0869) (w 0x12c39d44378096 0x30c60248c308e77 0x2faa429c87710a5 0x4841354beb8226))) (q (q (w 0x18a61bb862884d7 0x2cda021c0430d61 0xdc45fb46b18c2a 0x2f361b88bcc966f) (w 0x2c524d6c3d71359 0xdfc0394bf78756 0x26ce00889b280e7 0x28c260cc5d31831)) (q (w 0x19c5314c6d8a06 0x277e62589de80cf 0x2f72052c2690149 0xdcc5e44a63906e) (w 0x1c9e00987269793 0x190a4edc3af13b5 0xff433e46438c8a 0xc561bf83148c8b)))))))) (q (q (q (q (q (q (q (w 0x1a8a2e5c5cb1785 0x5d405f467d96f2 0x1a8e3398772817f 0xbda3b9cbc51731) (w 0xdbc34f42f78612 0x1c9e00887268d3f 0x187205fc2a3017d 0x31546264b798c32)) (q (w 0x9243cc4b9989c2 0x185430e4bc3846e 0x88c10b868297bb 0x31be1b9865498ab) (w 0x26d241cc3b11071 0xdc419c4c718a42 0xf144574c73844a 0x19743048521136a))) (q (q (w 0x259c3d98a4f0cb6 0x2b345e682f318e6 0x24243f388390e2e 0x8941d8837111ba) (w 0x1824296866098e7 0x31de1d8833898eb 0x31e635686bd025d 0x19643d98a2315ed)) (q (w 0x31f64bc865898f7 0x3146305840718a1 0x31fe0e780510299 0x1352640c0870585) (w 0x10d427b44d58a52 0x193c24386489907 0x5a62948168990b 0x1724643c9b90b1d)))) (q (q (q (w 0x322e36f82569913 0x2ff417a84090d02 0x275446d82770b2a 0x19543d3879d0dda) (w 0x1632204c5c900ae 0x236a646c79d13aa 0x236e2e4865513f2 0x135a647c0eb09ad)) (q (w 0x1542564c9181fa 0x107408f84e2895b 0x16562fe85949927 0x1cb264ac61b002d) (w 0xc1449f4c97846e 0x186c53c4c9990be 0xc1442542398472 0x14f42bc4a79913e))) (q (q (w 0x21944e3889e9937 0x22741128942938f 0xaec2f78bbe993b 0xdb44444bbf857e) (w 0x172432a4c9f86e6 0x328e06380709943 0x29b2652c3b1078d 0x170c4944ca78256)) (q (w 0x321c3d94ca990b6 0x196a643c51d0cb2 0xb6c1994cab8f66 0xafa199c2bb0422) (w 0x24fa656c27f0c32 0x24b444f882313ea 0x24a407e881e995f 0x2e065c083e89963))))) (q (q (q (q (w 0x2192659c1a30291 0xdd41f04cb58e06 0x128457d891a996f 0x32ee2eb891a9973) (w 0x26d265ec25f1235 0x25e432d4cbf85fe 0x330e1e786709983 0x13da662c4a3094a)) (q (w 0xd542db4cc78256 0x246c4878671156e 0x2ade25084a3094a 0x2f6a664c91f0cea) (w 0x33244624ccb8226 0x33360908bda9993 0x16da661c6751985 0x3202667c4a1094a))) (q (q (w 0x14a4591423f847e 0x32ee65d891e9903 0x3346235839f180d 0x2eb2669c2f91599) (w 0x1d0428a8cd58246 0x98c09b835310ee 0x316c27b84ef0a32 0x243c48b85d5199e)) (q (w 0x12842518cb91236 0x216466885590b72 0x1466664891f1976 0x14644898673156d) (w 0x20e43ce4519923e 0x216465dc22518de 0x32e448d89170bae 0x224c48f83690b72)))) (q (q (q (w 0x243a28cccc90a32 0x13e4277491f98b6 0x248a65cc4a10946 0xdf41a345198a32) (w 0x1284252879e9993 0x1e7e098835c894b 0xd22252c5190949 0x71c588451986fa)) (q (w 0x28ac0748c549623 0x334619c80db1457 0x58e20385fd02c5 0x332266bc1170699) (w 0x128c5c94cd98226 0x5e266dc90f0942 0xe8c52c417782ee 0xe1c56d417986da))) (q (q (w 0x3376302865a95b7 0x263625084a31319 0x128c48f4cdf94e2 0x14dc330491f8942) (w 0xc141f045378c06 0x224c1b1834699c3 0x26e45a74ce386da 0x19643d98213169f)) (q (w 0x46c48585350bfa 0x205c67181131022 0x11ac1b6889306ee 0xd8c1a284a51246) (w 0x336a485c36d1126 0x16742d18427089e 0x245c11d8c250c3e 0xd8c25286351216)))))) (q (q (q (q (q (w 0x46c48f81170e82 0x224c1bb881719c6 0x1e72227c46b06da 0x26641d046858d0a) (w 0x181432d88ad0f72 0x242e22784a51246 0x248bc71f0e31 0x13bc65c856f0aea)) (q (w 0x2634487867b026e 0x128425183d9156e 0x128625282690c6a 0x47c0c6803109c9) (w 0x21da0c6c2690002 0x224c04383a51216 0x29b40728bdb0326 0x204466f818d0372))) (q (q (w 0x19543ce897917ee 0x244c45685c9089e 0x12844628cc50cee 0x4ac23584a51246) (w 0x243c4c68137102e 0x246c66782630e82 0x3334449418d923e 0x204428e8b6b1602)) (q (w 0x19543ce897917ee 0x244c45685c9089e 0x12844628cc50cee 0x63423584a51246) (w 0xa6e14d8394831b 0x113e08e80870325 0x163a235c6030cc1 0x9141a244a1988a)))) (q (q (q (w 0x6360c688588947 0x63465e8ccf1235 0x129601b8428831b 0x15be0e9830907d1) (w 0x2ab23a0c1d115cd 0x2a0c19e8817880a 0x1e9c4cc80fd10b3 0x187243bc79d12d6)) (q (w 0x24bc449c8470a82 0x221430b894c915b 0x242e1128986918b 0x3d41d7874f043d) (w 0x1bac13d490f86d6 0x244e355892c8dd7 0x246e52d835316e9 0x3640b586b9025d))) (q (q (w 0x18042df8b3882d7 0x251448989048d73 0x249435589329227 0x1a5c57b491f91fa) (w 0xcf448388ff0e0e 0x8941b580fd0d56 0x26644b5885886d7 0xcf239bc7370e5e)) (q (w 0x8942df85fd12e2 0x1cde07e873690b3 0x27aa491c4fb12a1 0x137c27080e5080a) (w 0x66c05c8c1492a3 0xa320cdc14b029e 0x28a2067c0c9019e 0x19c14549879412))))) (q (q (q (q (w 0x17f420540679832 0x137c01a84e0931b 0x264e4c987d293d7 0x139a033c5d300cd) (w 0xd9c54c4a098052 0x86c1164aad81fa 0x264c514422d949e 0x2ade20284e69327)) (q (w 0x308c42383b1105d 0x8942fe858e9673 0x58e294816296d7 0x30564a583b1119d) (w 0x256260cc617143d 0x6340574959831a 0xf4e0c683d2815f 0xc624c4c18d1311))) (q (q (w 0x6344ef4319831a 0x9fe0c6827e93bf 0xf42507c18d141d 0x63459043d1831a) (w 0xb760c682dc9643 0x2baa00bc18d002d 0x63400a4aeb831a 0x360c6800c802b)) (q (w 0xfe25bfc18d16fd 0x63410a43f9831a 0x1ace0c686b2842b 0xcaa5f8c18d17e1) (w 0x634346432b831a 0x2c360c68b0c8d1b 0x190a351c18d0d45 0x6343f44643831a)))) (q (q (q (w 0x2a5e0c68a968fd3 0x31925f7c18d17dd 0x6341e64c23831a 0x31160c68c94879b) (w 0xc522b3c18d0acd 0x6345cc4315831a 0x6360c68cac9733 0x260a632c53d1245)) (q (w 0x17bc2ce49838482 0x24bc1828986992b 0x28ac19d4987929a 0x17cc38b895d12f2) (w 0x237452a8acd1702 0x27d418289090fce 0xcd40e88987195e 0x27d442d49878282))) (q (q (w 0x261e4c38a2b90ce 0x28364ae89791419 0x314c3dc80e51335 0x18d42ac89869337) (w 0x68c165805c98a7 0xf8c2b783e9195b 0x7443648a99003a 0x1c643838a6701fa)) (q (w 0x16c254cca2912ce 0xbe43754caf8c56 0x84c64a4cb9843a 0x32f612085a0992b) (w 0x4ac35f80e50291 0x333e0d387ca998b 0x28346624cdb93f6 0xf8c41c8716998b))))))) (q (q (q (q (q (q (w 0x216c4948c73044a 0x23e454c890498e7 0x10a54cc36711f6 0x14a458c4cdf8382) (w 0x338e46988c701fa 0x241c4a386ab125d 0x264c48346ab90ce 0x31ca4c9c947125e)) (q (w 0x27d61d889f503a2 0x13ce023804b09e5 0x1c02639c52918f5 0x28343ce4701844a) (w 0x5f2672ca2718f7 0x17244824ce78b92 0x2a044544ce98b9a 0x2a0648082250b86))) (q (q (w 0x287c10985ef077d 0x2c9a1dfc5d1148e 0x33ae271851d01ca 0xec4676c3991175) (w 0xc1417c88c499df 0x84c67783bf1702 0x33c62e88a47143e 0x13ec675cceb1245)) (q (w 0x33c44a58c15126a 0x10c2204c158836 0x30740a684050346 0x1c7434c86d709ca) (w 0xbcc3d387a501ca 0x2acc5138a590606 0x2652678c5cd00ae 0x1d2a5daca59176a)))) (q (q (q (w 0x10942108015002e 0x22a45da80e509ca 0x19525dac1d119e2 0x2b34138c33904e2) (w 0x1ecc38e89991346 0x22b2678c65d0f72 0x33c448380571622 0x133c6778bb50a3a)) (q (w 0x319a5dac1d1182a 0x10c422b84511926 0x305620d85d109f6 0x1cf455a80db11a1) (w 0x3a41098c550bde 0xce432d852d0a42 0x228c2f58b0115ea 0x1e9c3ce899912f2))) (q (q (w 0x20bc60a88c1144e 0x234c46788c917aa 0x2ed446188bd0faa 0x1f6a5dac141066a) (w 0x2f345db8339042e 0x162438e89990332 0x1e6c3d380f901d2 0x22cc2e68a2714b2)) (q (w 0x24f41d883bf11fe 0x1f6e5da89411196 0x13ec07a88ad0681 0x24e411285c30e02) (w 0x29fa1a0c4cf128e 0x8945dac5c31072 0x138267ac93319e7 0x33d427d89f7198a))))) (q (q (q (q (w 0x7441a08cf10a3a 0x28de2ea8a368683 0x1d3c4ca82731599 0x1c0a662c1d114b2) (w 0x2c6a678c5b91636 0x2ed44a14cf58baa 0x2ed619a894b193a 0xd065da8cef0681)) (q (w 0x241c1128a51144d 0x33cc4804a51928e 0x68c47489fa976b 0x5345e28225042e) (w 0x1db460e833917c2 0xbcc38e89990d32 0x2acc3d387a50606 0x3e45da8057144e))) (q (q (w 0xd046778a51198a 0x8945a2434183a2 0x24ec3ee8cba93f7 0xd063ed83411282) (w 0xce45dac3a51145 0x170c32a87a71332 0x32ee46988cd044a 0x1d921a0c7db0682)) (q (w 0x2ad42cd803707da 0x307432d83c10bde 0x218c1d887190f66 0x1f645d547db90ba) (w 0xcec10980e5156a 0x1d343ed89670672 0x16e42e388650c56 0x7440a08335071a)))) (q (q (q (w 0x213c1d883bf10aa 0x2ad443247db90c6 0x14b429085ef05ee 0xce432e865b0426) (w 0x1c744cc89790332 0x1e6c3d3879d0b12 0x21343ed865502fa 0xec43e2885110ae)) (q (w 0x1f6e431884f03a2 0x29dc15a8c930ec9 0x2cac62c4c1d89f6 0x3a441cc9791072) (w 0x195452c879d01f2 0x18ac60e88550b82 0x1f6c4308b0710ca 0xec4431885d104e))) (q (q (w 0x1f14433885f17aa 0xd04427885710a2 0x1f6e1828ce68683 0x24b460ec43115f5) (w 0x9cc1f44cc5924a 0x1b2452c874f19cf 0x1c02679c1d101fa 0x24ac4a18cf781fa)) (q (w 0x185c313844299f3 0x1e9443c82ed0dae 0x15c5138add1566 0x331421688fb0b9a) (w 0x24ac57d862b0b9e 0x33bc4c38c5319e6 0x24ba313c1d10682 0x189c4fa894719ee)))))) (q (q (q (q (q (w 0x189e1a08a2b0682 0x189c4698bb519c5 0xa9c49f46278682 0x16e42e689878b92) (w 0x3f44a083b114b2 0x189c493885f1196 0x175432343418682 0x129c22146278c56)) (q (w 0x173c57d8647085a 0xac65149f58c56 0x492515ca4716d2 0x138c278802901ba) (w 0x28ac21b855118ca 0x130c2ed845b08a2 0x2b7c27040298836 0x211c27c853d19de))) (q (q (w 0x1724487892f1272 0xb4c5d441258682 0x85c21bc2790082 0x2f3419c819d028a) (w 0xec4608817d14b2 0x1bb436a8bd7024a 0x1e9c3d1871d1332 0x49618285c90caa)) (q (w 0xa2515c6731299 0x2b7649289370a0a 0x253256fccc51255 0x2b7427f8adf0052) (w 0x2bec49b40299456 0x16c25d4c433126a 0x13c4629c67106aa 0x253427c85cf0c56)))) (q (q (q (w 0x2ea42a8892f1296 0x2eca014ca2b0052 0x252c49c8bb38a0a 0x22b44a84ca3925e) (w 0x173402b822513b6 0x24e4483894709f2 0xcd40148ca3125e 0xa609283410282)) (q (w 0x24dc4968bb31291 0x8942e18a8892a3 0x2b7431389330bde 0x130c3398335126a) (w 0x9c41f449db92a2 0x1ecc38e89991346 0x14740dc865d0f72 0x154427f85770afe))) (q (q (w 0x254433984c313b6 0x13e467242718762 0x254649b892d120a 0x24cc485c90b0f4d) (w 0x276e47e8ba9144e 0x10d431585cf18a5 0x19cc27c84ef09e2 0x13043dd4add8aa2)) (q (w 0x32e459088791767 0x173402b804b0ce2 0x24ac47d8afb0c56 0x154433983b115ba) (w 0x328e3ce8a2695bb 0xec427c8ce51501 0x32a44fd89289503 0x25444ed8add1502))))) (q (q (q (q (w 0x49401483b104e2 0x184a014c3410282 0x12c429c864108ce 0x1c943a3875b0f06) (w 0x9e2092cbbd0e46 0x49402b87ab15e6 0x2cdc6488a8308f2 0x1a64376896b0daa)) (q (w 0x1e743d183b1075a 0x1c0432a8a590f4e 0x3f418285c9121e 0x252c51b894c824b) (w 0x156401481251272 0xd040a08335071a 0xeb65d4891e84e3 0x15c39b8bdd13e9))) (q (q (w 0x252c48385cf0b9a 0x9c43558a2b129a 0x15640148125099e 0x50419a838d0682) (w 0x119e27f8b6084e3 0x19cc49b89490aa2 0x184e26186268a73 0x265239bc935126e)) (q (w 0x65c39b475b99ce 0x18ac10a45398a72 0xeb467489d90aca 0x17bc3ad81b90a72) (w 0x14744b387b30cb6 0x2c9c3a78a2914b2 0x3f409282710762 0xcd41c68029099e)))) (q (q (q (w 0xa61a085590282 0x1b5c29e8ab70881 0x39407a87a5105e 0x15c2e687ab144e) (w 0x85629d8576824b 0x10c409581251181 0x13e427784f1085a 0x4964648551119e)) (q (w 0x23242a88467119d 0x17345da8a5884e3 0x3f446982711182 0xd040148125118e) (w 0x49663d86548053 0x213c43383b10b8e 0x13e42778a0510aa 0xa41a0885d0aa2))) (q (q (w 0x2eac264821484e3 0x19cc31586711642 0x13e4279827110ca 0xa442e855110c6) (w 0xa443342158682 0x21745028ba084e3 0x17bc2cd88608683 0x2a0c32d84050b0a)) (q (w 0x1c1c4b386970f66 0xec452c8a290b72 0x85442d80fd04e2 0x2a2a014c029109e) (w 0x196210ac8df19be 0x1394209851d08f6 0x1c8c10a80e501f2 0x111421784050e52))))))))) (q (q (q (q (q (q (q (q (w 0x173425585cb0ff2 0x25e43d3869900ae 0x289c3d286d70f3a 0x5c006877c84e3) (w 0x1392209c015075b 0x27542c98405115a 0x1954380879d01ca 0x5d44a385c3044a)) (q (w 0x14e61d288b088f7 0x1fe23a7cc15077e 0x1e9c34c85cb042a 0x22a410ac7a50dae) (w 0x172e3d3899915ea 0x10023adc51d1601 0x11bc3c1c015002e 0x5e2237c4250842))) (q (q (w 0x12cc2ae490f8b92 0x1c8c30486570e8e 0xce463f89e90b1e 0x266434c89d50eda) (w 0x1e9c3ce87a501f2 0x4ac2a586550e02 0x13bc3818945138e 0x13ec2188a3713ee)) (q (w 0x29fa48fc3350872 0x276e5b5895193aa 0x21043ce89d516d5 0x27a62e48bd50caa) (w 0x20fc49d83bb078d 0x2f5442149e993d2 0x1d6c00049fb927a 0x265c1d0475b915e)))) (q (q (q (w 0x8e441988850256 0x47c08680570f32 0x3054272890701ca 0x22ec30e88ad079e) (w 0x11bc0ba81411272 0x26644bc8cd0821b 0x1e9c3ce85cb074a 0x1f7c46a88f91152)) (q (w 0x47e2e482710caa 0x185c3a6800d049d 0x16842cd862b0c2a 0x2882138c5b919d2) (w 0x266457a8b0101ca 0x172e3ce89790f4e 0x19d4059805713e9 0x1b5c2e588b91152))) (q (q (w 0x47c13886550f4a 0x11bc2c18029066a 0x1d3e0a0874f0167 0x9c42e5c5cb0ca9) (w 0x24c44598c1504e3 0x50419a810d0e9e 0x93a086c46f0052 0x185430b8c93002e)) (q (w 0x27c450f894909f6 0x172c2dc85c913b2 0x4344a58935116e 0x11ec086c33508de) (w 0x13ec1d28a0c849f 0x27545b58933116a 0x11ee2e486550f3a 0x8942e183a51689))))) (q (q (q (q (w 0x247a3a7c9331162 0x47a23dc74f08f6 0x240208fc5c913b6 0x19323efc5cd0b86) (w 0x17bc2228323094e 0x15c32d840510fe 0x172c1d086750c56 0x22d44a28901074a)) (q (w 0x1e744bc87a71332 0x1f7c32a87a50dae 0x13942a08c0690ff 0xce40728405074a) (w 0x266411287010b26 0x19543ce89d50f4e 0x22b408f887e915b 0x47e014847b0fbe))) (q (q (w 0x15c0a6826516ed 0x262c47f81b9161a 0x24fc43e8675146e 0x299c4b68b6b065e) (w 0x2e5419c87070e0a 0x22cc1e78225074a 0x47c498893b0fba 0x47e0868029049e)) (q (w 0x252c4a185c31159 0x30e2086c10d023e 0x15c48385d109f6 0x211c1d18b11009a) (w 0x47e4a089391176 0x2ce5c483bf0165 0x13ec2188b570a8d 0x23fa127c5d11246)))) (q (q (q (w 0x25743ce824f144e 0x24c441f88b30d3e 0x11bc086811f0166 0x47e4fd894a8167) (w 0x211c2e180f502f1 0x47c05988bb128e 0x1f0c5294179821a 0x9dc164819a849f)) (q (w 0x25b402b832f0dd6 0x1c1447f8a670d2a 0x2bd41128a370e0e 0x24ec3ee88b3127e) (w 0x3d448887ef1262 0x27a45c4824f17aa 0x43408f80b302f2 0x2059c02907b2))) (q (q (w 0x2e941328b6d161a 0x2bac53a410d94b6 0x21e410981dd0bde 0xe8419c875b0cb6) (w 0x1e9c3ce899912f2 0x23ea0bcc8af074a 0x19545138ca9021a 0xf3c41d8b9502f2)) (q (w 0x24ac49787bb17aa 0x5040598927124a 0x200408640b38052 0x8542e7894c821b) (w 0x252c07e8a2710ee 0x24e430e810d120e 0xa40a089411296 0x251a086c0b3099e)))))) (q (q (q (q (q (w 0x2cc07e810d0e02 0x21ac30d8ba4821b 0x5a410e8c07116e 0x24fa0bcc0fd0ae2) (w 0x174451b88771942 0x4340bc893d1262 0x328c45441798166 0x3f457b816912d6)) (q (w 0x17341d28a5882d3 0x5e40b488ff1166 0x5e6059810d01fa 0x1e7451b87030ca9) (w 0x1c0467c896b1266 0x43407e84cf15ee 0x24fa0cdc1790166 0x24c449d8a3710b2))) (q (q (w 0x43407e819b127a 0x24ea0cdc1790166 0x5e40cd836b02d2 0x2c62086c0b3021a) (w 0x211c45d852b0746 0x5a608680b301fa 0x5400680170f41 0x5a60b4894082f3)) (q (w 0x2f5457b89bf1465 0xfac41f419b81fa 0x3f408681690336 0x5c3c040b38166) (w 0x137a086c00d002a 0x187423784f90a76 0xd820b4c92f1272 0x2bc2cd813d0b52)))) (q (q (q (w 0x66e25f84870906 0x14fc58c83a3108d 0x26240cd80910a3a 0xf3c2a886710c62) (w 0x24e440088bb0c3a 0x19dc0b480fd1296 0x5a627c8a4a8123 0x26240b484670d55)) (q (w 0x154433886310c3a 0x252c49c8801079e 0x2cc01480910cee 0x131413280ae8123) (w 0x141450a421594b6 0x12dc21a436b8a76 0x13da1d0c4ef0aee 0x24921d1c05715c6))) (q (q (w 0x33a452c44678a76 0x139428280e5163e 0x11ee49a846f09be 0xfac41e81ef0001) (w 0x50423d892501fa 0x22c41d280290166 0x414233447b8122 0xa41ec810d08f6)) (q (w 0x137a233c0910166 0x15f223dc4f908de 0x18c45ca819b1312 0x1544338892b0f76) (w 0x2243c47b0cee 0x19c431884c59312 0x15c623d86770aa2 0x10d44818a670745))))) (q (q (q (q (w 0x7bc57a81970e0e 0x154433b8843116e 0xe8c5ca85708747 0x50424380fd07d6) (w 0xa405984670122 0x11bc5f784e2890f 0x15c629d853d09f2 0x19c4315890f1259)) (q (w 0x3d449586770aa2 0x22bc3dd853f1076 0x119c24381050ae2 0xa41ec8141066a) (w 0xa41e780910166 0x10262fe840888cf 0x5a41d086311311 0xe862a8867709f2))) (q (q (w 0xf4c2c78643170d 0x18ac25e896d172a 0x216419e89370e0a 0x24d408685c3044a) (w 0x994351433d8cee 0x1fd45ca87d90c86 0x102449b862b1636 0x7bc1b5843311fa)) (q (w 0x39407a80e9107a 0x24cc112810d067a 0x19dc3f588e1126a 0x7bc1d08bee86d7) (w 0x19c44b184f309c2 0xcd41b5855109f2 0xcf21d0c6770282 0xcf6499892501fa)))) (q (q (q (w 0x250c3188b950989 0x2e544c4819687a7 0x19c4318862b1226 0x119c1d0833d0aa2) (w 0x2cc01486770122 0x24ac1f583a2832f 0x19c41e98859032e 0xe8433b833d0aa2)) (q (w 0xa4059809108ce 0xe941e343a38282 0x3f449588af032e 0x154433883d30746) (w 0x2440a083a1067a 0xa4059867708ce 0x24920cbc029079e 0x100c277433d86d6))) (q (q (w 0x13e4611800d002a 0xf1c496436b8a76 0x24ac457862b074a 0x1544338836b1252) (w 0xf640828677067a 0x2442338197079e 0x219c048c0290166 0x1014217843e8167)) (q (w 0x148439e84e50e56 0x65e06d851d0a5a 0x3944bc86d71602 0x195452c879d0f4a) (w 0x214442b84ab0b8e 0xe94048885510be 0xc64642433d8166 0x19c402585551756))))))) (q (q (q (q (q (q (w 0x19d43158afb0b9e 0xcf442643a1879e 0x2f544138141182a 0xe84432885f0166) (w 0x244014886310ba 0xe861d2884c867b 0x2cc07e85291632 0x2c1a1d1c09110be)) (q (w 0x120c32643a18742 0x2eac18c85cb091a 0x15542e08b95109a 0x18ac51b867110aa) (w 0x21841d088650cea 0x2cc1d1885b067a 0xa41e7885d10c6 0x3f442d40b38122))) (q (q (w 0xe940b485c714b2 0x2134432898910aa 0x18c45ca834110ce 0x15443388bab0c56) (w 0x21741e780b30cee 0xa6014809110c6 0x24611483011701 0x299c38c8a650291)) (q (w 0x2ce19d870712ce 0x4bc0b580030535 0x24c05a83c9028e 0x1bc437e87130616) (w 0x182c29086bb0e86 0x316452782cb08fe 0xf8c32d865d162a 0x299c38c87b3159a)))) (q (q (q (w 0x1bfc38389670b12 0x74401482690676 0x27fc32e40038762 0xe5214dc4fb0f66) (w 0x26d40b5833d8bd2 0xb2c23f85210e1e 0x196c32e8b150346 0x1ecc0a48acd07c6)) (q (w 0x14c2c48a670e32 0x265437f870712ce 0x14e1d881d10676 0x5ae2e385bb1201) (w 0x3d4237889309c9 0xa412f80b301ca 0x10c42ec85b28743 0xa41e4c25f0747))) (q (q (w 0x25142e0890487a7 0x18dc2c6416b82d6 0xfae3e585611202 0x145c0a68aaf00b9) (w 0x1d8c35e84cd025e 0xc241f581a70d5a 0x1a645f0879d13aa 0x1e943b68bc50f4e)) (q (w 0x4be16581d10caa 0x241c184821b19b5 0x2f1447a894d128e 0xce45f082cb03a2) (w 0x266434c876d07c6 0x3e43d387a50e3a 0x5ac52c817d0caa 0x25040e883a107a6))))) (q (q (q (q (w 0xc2649c8ced1296 0x97c1d0c5d7195d 0x252c1f5c02907a7 0x3172184c8d30612) (w 0x1392204c3bf0866 0x432224c4e10892 0xe8449b44678a82 0x97c2048933160e)) (q (w 0x121e18483b10052 0xd8407284eb09c5 0x16c433580b308de 0xa412f85d318ba) (w 0x2514478822c8167 0x14842728405025e 0x19745e282a90a3a 0xf8c19c8be10cb6))) (q (q (w 0x266434c89790eda 0x1e9c3ce87a50e3a 0x5f407280f901d2 0x2cc0b58a590caa) (w 0xf241d8826903a2 0x13ac1b040b38052 0x1e742d8866b141a 0x24ec32a85d318ba)) (q (w 0x24fc47f8b070b8e 0x97c18483b10166 0x2ce01484870792 0x1db417b8ccf07c5) (w 0x14b4290871d12f2 0x5f43d3879d0f4a 0x2ca097c65513a2 0x20e43ce40b387d6)))) (q (q (q (w 0x8b61d885c10caa 0xfae27d841b19d5 0xfac4818b5b025d 0x1fdc1d88b071286) (w 0x4be49a891911da 0x148404980bd0e19 0xf8c1658773162e 0x1ee43db871d0eda)) (q (w 0x196c52a86fb0ec6 0x161c00286870d06 0x268c19c86550436 0x3e4074829b12ce) (w 0xfac4a1800301ca 0x246447687f70762 0xe0e8812f126a 0x1474002c46f09c9))) (q (q (w 0x86e62d854b1352 0x1df411a846f0b41 0x250c2ee8a430436 0x39407c80e9045a) (w 0xc21a890300a6 0x24d40e8812f1292 0x1fdc49e88ed1232 0xc2401483b10166)) (q (w 0x23442e385ca8007 0x16c4451862b08de 0x2c1a059c25f0ba6 0x23341d088d1176a) (w 0x97c1e488c10166 0xc2400188cf1192 0xdfc1ac40038052 0x4be12f80b3879e)))))) (q (q (q (q (q (w 0xa6e001821b8052 0x25e419c8c950cb5 0xc263d3879d1332 0x25e436b81970cb9) (w 0x29643ce87a501ca 0x23b45ad84ab0caa 0xe941f589031232 0x24f44a58935116e)) (q (w 0x1cc58641978536 0xca44f185dd186a 0xe941f581971292 0x5044a5811f116e) (w 0xa4001837f126a 0xca41f840738536 0xe9458389490cea 0x1cc4a1894b116e))) (q (q (w 0xc14d83cf06fe 0x17ac45140038052 0x1ce19a8cef11a6 0x2a6208fc1a70e1d) (w 0x65e2e3892914b6 0xa41348ae70122 0x744001892d124a 0x24942dd81968123)) (q (w 0x2d46564197925a 0x745e283e3087a 0x1b245568a5907d2 0x3f4014826903a2) (w 0x259c38c876d14ce 0x28a438386971506 0x18ac583892c803b 0xa6e52d8bfb1252)))) (q (q (q (w 0xbb436b877f0511 0x19540be82410f4a 0x2440cb84ab10f2 0x16c4216862b125a) (w 0x8b449485d318ba 0x23ec02980f901d2 0x242446e87e70536 0x74400e892f124a)) (q (w 0xa4134825f19c6 0x233a029c0730006 0x1cc029892b003a 0x296c47f401d8006) (w 0x29642dd85c71276 0x3f403983a1127e 0x24f4498892704be 0x760018029003a))) (q (q (w 0x72029c5391271 0x1c3be401d8436 0xe9445b4091801e 0x14a44a540e99296) (w 0x24f407e80e91632 0xe001801d1256 0x266a00ecc2308f5 0x3a62dd8ae90bfa)) (q (w 0x24da07cc5d90b61 0x141407c862b01d2 0x2e32074c4091266 0x2c1c49b80f98bae) (w 0x24cc0748433032f 0x211a074c9390812 0x13e407280f51362 0x28ac2e3843e845b))))) (q (q (q (q (w 0x137c2bd84a7080a 0x714423853d1936 0x299c36b81490372 0x241c116833b0e0e) (w 0x13bc21684f10256 0x8b6001855109f2 0x16c4144c5b90ca9 0x28343ce802904be)) (q (w 0x100a14dc00309f2 0x4ec2778a43003a 0x7627c855109e2 0x169c00e816b0ca9) (w 0x28343ce829b0c56 0x13e41e484ef045a 0x97c00180e90aa2 0x2c1c46840e98052))) (q (q (w 0x26842d888cd0bae 0x2c1c466422d84be 0x18ac2d388d1003a 0x154427c84ef045a) (w 0xa407488c911a6 0x16c2074c0730006 0x24da116c5b70e76 0x167c315887b0c0a)) (q (w 0x17bc2c289331342 0x1ecc541865b080a 0x296438389670d2e 0x24e449280fd1452) (w 0x16e42d8429b8052 0x5046588a588793 0x10262eb85b087d7 0x296458380fd1259)))) (q (q (q (w 0x264c1e483eb87d6 0xa6c1d189a10812 0x171c52c43c98052 0x24bc4a680fd0813) (w 0x167c439447b920e 0x196c20285ef0c0a 0x259c34b87b31506 0xa447d8a290e0e)) (q (w 0x51431b83e8890f 0x16942028441087e 0xce432d82130bde 0x1c744cc89790dae) (w 0x29643d3879d0f4a 0x174c24385c70caa 0xbec51444878052 0x31742168487125a))) (q (q (w 0xbee014825f0ba6 0x11ec17d816b07d5 0xa6c1d183c90c56 0x23420b5c02904be) (w 0x23344d0862b0812 0xe8c34b88c10fa6 0x232407e8a290e0e 0x97c074816b118e)) (q (w 0x1942074c0730052 0x17bc2d286a50506 0x147426d865f080a 0x177427f84c30aee) (w 0x138c29d8bee82d7 0x10d420d8c651246 0x5aa141c4f909de 0x316c4a484350ce6)))))))) (q (q (q (q (q (q (w 0x8d4440877d0c0a 0x17bc2d282470482 0x1ecc541865b080a 0x1c1c4b385b90d2e) (w 0x24ac07e8a2914b2 0x50419a894b0506 0x24d42a880730052 0x210a0b5c0e90006)) (q (w 0x39407a84051612 0x26644dc833b0b1a 0x2ba42fe87b90f66 0x250c0398949129e) (w 0x13bc21a894b02d6 0xc49a855109f2 0x29042bb423581d2 0x19cc2f084c30656))) (q (q (w 0x13c421a813d046a 0xa427c84ef09e6 0x3a400189350aa2 0x29642c2865a846b) (w 0x1a5c3d98a831296 0x3f4514870712ce 0x5ac4a182351256 0x278a074c07301d2)) (q (w 0x2a5c3198989064e 0x86c07440fd988e 0x29ec04880fc82d7 0x15441e7837f0ce2) (w 0x3a433b816b126a 0xe1b780290006 0x25ba014ca0b1019 0x241c11284070b8a)))) (q (q (q (w 0x2e02048c92f128e 0x134a074c3af0396 0x26645118339102e 0x14a432e87b90f66) (w 0x23fc47d890701fb 0x86e182875082d7 0x241a11ac5ed0cb5 0x91e42a8901078e)) (q (w 0x582141c09110cd 0x1ac057429b83ca 0x6c60e181b085f7 0x2ba14dc06b0535) (w 0xd641ad8265026a 0x25ba09acc4b1642 0x31c2193c225080e 0x3c45d143c985ae))) (q (q (w 0x8e19d83390046 0xcee6258b21141d 0xc421f5c3b10401 0x16ca204c0af1642) (w 0x14940eb447b84c6 0x180c35689b50da2 0x196c06d82d3033a 0x1c643d982751822)) (q (w 0x1c144b380550d2a 0xc19c86eb1702 0x121e1d8830506ca 0x131606d8bd30e79) (w 0x4a619281e50251 0x255219dc3830675 0x19b427844db8656 0x2a7c47144f386b6))))) (q (q (q (q (w 0x5400b876e8a2f 0x26bc58a4539801a 0x79405745718396 0x161e00a87948b0b) (w 0x167e32e85230989 0x2ba2d3c5d715f1 0xafa0f0c1f103c2 0x42420145e98542)) (q (w 0xe941c78b008bd7 0x17b61318358871f 0x115a31bc46f09c5 0x190e2e88431082e) (w 0xfdc18c85550ce1 0x1a7e2128a3a8d0f 0x31ba351c3830d6d 0x2c8c32a46a58b9a))) (q (q (w 0xe9435bc5290d57 0x206a35dc5cd06da 0x3a235ec00309e6 0x305452388030426) (w 0xc40d836d04d2 0x1e74506882481d3 0xc140748813144e 0x202c1cc881d06da)) (q (w 0x172c41240e98006 0x204c3ca85cd084a 0x18ac2e78a350e9a 0x1af409d80e91046) (w 0xc40d836d1016 0x109601186a881d3 0xe640cc8bb70ade 0x266440586bd86da)))) (q (q (q (w 0x1e6c3d385890e3a 0x20541b685c90caa 0x1b2600187bd101e 0xe640cc8bb70849) (w 0x1b5c256880b06da 0x1e942c4871d1332 0x1734637879b0f4e 0x2bec51a842d1026)) (q (w 0x1b24411862b0b9e 0x205440e80e91032 0xc40d87bd101e 0x10962f6879481d3) (w 0xf04212836b13d5 0x1544278813b1812 0x3a44128a0d0e2e 0x10961b680031036))) (q (q (w 0x18ac2e7867318a5 0x33bc27884251046 0xe3407485511032 0x206c4068269066a) (w 0xc2441244258006 0xe641ae85ab144e 0x2dd427a880b1026 0x206c074855106da)) (q (w 0x1843ca44ad8006 0x9941318459015e 0x10c42e88a5b042a 0x85609e813b008e) (w 0x75c05d80550885 0x67439486cf085e 0x30240118c2b0177 0x266436b8a590fb6)))))) (q (q (q (q (q (w 0x289c3d387a50e3a 0x172425682151026 0x206c3de880f06da 0x133c07485590006) (w 0x19c41aa84f2842b 0x18ac2e786730b62 0x109403982151046 0xe3440680e90aa2)) (q (w 0xc40d8269066a 0x2664014833881d3 0x195210ac00306da 0x8543d385c306da) (w 0x3a440f82691722 0x49449c40e98006 0x496039836d0b92 0x4945d483bf1271))) (q (q (w 0x4961b6892500e6 0x19b431b88330bd5 0x1a7c09b8be909e2 0x2982221c0e9084b) (w 0x56416b804d0086 0x70c0e98c090ea2 0x1b5c36a80e50372 0x1e8c52c817d0e3a)) (q (w 0x172463787a70f4a 0x24b2256c36d060a 0x31bc25683090b9e 0xdb463688fb0b9a) (w 0x249c039892f026e 0x49607481250886 0x4944648425118d 0x2e2c49b412581d2)))) (q (q (q (w 0x84c20285b90b92 0x268c19c84d30caa 0x1ecc43d89991446 0x14a46178b3d0f72) (w 0xdb449880731272 0x13ce0f281588887 0x30245eb8475086d 0x1c7437686d5009a)) (q (w 0x1e9c3d180e502b2 0x29640dc81c303a6 0xc142e487db0caa 0xb4c645443786da) (w 0x3024011847504f2 0x1c744cc86ed009a 0x6e43d380e502b2 0x17243ed865514b2))) (q (q (w 0x5aa0acc36d060a 0x5ae1b685b90b9a 0x84c4628ab51299 0x25e419c898f185e) (w 0x19543d3879d1332 0x5ae267836d02d6 0x13d66368137086e 0x24fc32a85cf0611)) (q (w 0x1fbc4a081590b9a 0x31b427a88ff11ca 0x3a41b6813700e6 0x234a0acc1250886) (w 0x23042e680730d6e 0x110c0ac88cb18da 0x496074836d024a 0x1e9c4cc80730671))))) (q (q (q (w 0x170c11281598caa 0x13d6092836d1266 0x16ae494890b18dd 0x24bc6528cf51259) (w 0xdb42188be91252 0x9a425682468bd7 0xcf445a424786da 0x23a40818c1301ae)) (q (w 0x148429689150fe6 0x19741128223042e 0x25e419c898f0cb6 0x1e9c3ce85891332) (w 0x31bc52c8a510f36 0x91c3ef836d0006 0x16aa123c175026e 0x294219ec7df06da))) (w 0x93c2a581cb1852 0x9a42f5824709e2 0x123c13706da 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522247922920652841),(1,434201),(2,125908847075476),(6,1671301),(10,1671315),(11,1671331),(12,1080952980809744496),(14,8560320698225388069033),(17,7971749570991415178135974764158982),(19,176480005750844),(20,864774695432921112),(22,7969952807728494854277),(29,89070240825351),(33,39035750039568),(41,14361796661),(44,9740061028098951421956),(45,9740205143287027277828),(46,193140408490553001469529890820),(51,571997516532545009258778001554),(56,756688309946753156),(57,12885401653),(58,900812295256481924),(59,309514329408709984077557989401),(60,742796666782169733297973993489),(61,25942680003081725013854013281011702741382419578886),(68,66498483964537087903080581),(71,51989713908682455394680964),(72,564564738361829089526982025257),(76,14966063162),(80,14942214005766452543494),(82,8117522243524337041449),(87,95668115996806),(89,12953395366),(91,12101532526851584983057),(93,65138824681331420604723833011691552792),(95,4169432570756753235993),(103,8560230603689764896913),(105,140750441848992),(109,1711436585461702716),(111,8117346603139205333137),(116,8523368645136642121769),(118,11363464596172608610323),(121,84626873593025476553809925),(124,1085494517078237350),(126,574473393843712299397959581749),(129,1703885825068828578298268649308164),(130,995364242830393397),(134,1753292),(143,28714866191681607038009350),(146,69823915700455670486048809),(148,8892235962171398496401),(151,15503728809),(153,999917878961709203),(154,127005942292624),(159,117658147291287),(161,140753462083647),(172,864748306818310180),(177,4612194980717128228937),(178,106390084321065884673318929),(179,2629913),(180,9445746393867244642464),(181,38386103604746270085963175807748055081),(182,10404391531424638001170),(187,1531270606644060189),(188,15034056800),(190,3837215534296473141280),(192,13909137799641668452384),(198,72845344576067833320013958),(203,4685766516628413828776794247364664),(204,96725650417215588662706207),(205,39715372177737353241967973265720066182),(207,13691838626),(208,1585320401322631191),(216,28683051324940164433772900356454221709132165070852),(218,963871486468358293),(234,1582186419313723367543556622385158),(236,89464606297072073175277604),(240,869290396399902854),(254,1008911880453062808),(256,4612140935321771122748),(258,111225344855154133039439913),(260,1860009738398629923),(262,1062946280761041036),(266,15975745142527367651364),(269,111225344864155832655814697),(271,96718234826097956214775833),(278,1071983719269867686),(279,860218),(282,37783101322573159686701104),(284,1031441426414936227),(287,8707655931444424056965),(291,314458794414359845193181067806957157916713),(299,161631296610338),(307,1035923583283822759),(309,815240603533221972),(312,2576047804473138907500926622200662916344487977),(319,1085464828586475654),(320,562996686424023069),(321,564564738362027283095226875957),(324,25234841656),(325,574464631308560197744541761668),(327,70126146975193350909526149),(333,65289410679056260041703569),(339,1085495068578283592),(343,99516809453715),(346,1040450275608436883),(347,1035927430970384412),(359,562996686625153049),(362,1531305795311640661),(364,12953518230),(366,105015240040582),(367,1153052909199884422),(373,1157550456076796000),(379,4237311747681449916591401668566320081977720838),(381,7416374830838089588870),(388,113949818819322039119577141),(392,118210252177567),(393,2535568624823793917763891337961497),(394,8523364146487569490054),(395,7121258449753059196956),(396,1085473624947933318),(400,37783101295536165806776361),(403,257522056684579654858208354345),(405,1085464828318040198),(407,13134644787616005070889),(408,4868352767089857845237123508388004),(409,4868253726143800835785582917582988),(411,563009334029287480),(413,11342651536),(414,564564738361648948290934710313),(416,1013431975439302696),(427,15101255833),(431,105563384709184),(437,1013431976781865173),(455,4612100382032457539620),(464,132506654679206),(465,1040449724912836774),(470,15436710034),(476,1040454672580345928),(479,571997517012236892172521504821),(483,37783101282014371540017193),(484,1393947677893315411185873823138376547330818054),(485,12349391007),(486,9445818439364708139142),(488,106115691053190),(489,16175128745),(495,70125113957525223174865041),(501,37782658542155949037592629),(502,118210252177555),(508,9445818439364506812550),(509,89070240825411),(512,887298196832829572),(513,109412279795844),(516,968375086632534150),(517,37783101322573159686864956),(519,11953868503918762827780),(520,11953940561512800755716),(521,1884364),(527,1044961021121560709),(530,8523427205130166640793),(531,954875284611965060),(532,1026932878649892996),(533,1026942225304035460),(535,2670663),(537,14362935495),(538,15436677319),(539,4381379329379669774530879829745705),(545,69219268278158421209292841),(548,990909029500379284),(551,8117382639083049926789),(563,121510397911197),(564,14942340130748496445506),(565,14020088508101262155836),(566,923326993851793540),(567,15369674949),(570,89464347826477860678557704),(572,186922681606164),(573,127558852591779),(576,49187115389179558831165582860662022152),(578,9445818464106203160752),(579,1393950399819923460198036205463543185074847750),(586,125907840041101),(591,1080978823225868432),(592,107601187162754025326968933),(593,125906430894249),(594,1026932878649893029),(596,196271215050812),(600,12396644407632368042000),(601,12396716465226405969936),(602,12396716473473078755344),(608,9445818464105129156753),(610,8032775075259019609380555854463036),(613,1008921229187940496),(614,192420910940190),(618,12544348973407935168532),(621,72846303856298712361926790),(628,67405547480326508163293320),(633,65287787225962336526409864),(634,69823731196985036859940905),(651,10957820890079981543460),(652,99516809420948),(655,1531277205727518740),(658,1711436583984922653),(659,101163458895933),(667,14020088508100255383581),(668,15302492260),(678,12986944727639021322271),(679,201218077835310),(683,123160269340830),(690,109962438172777),(691,869292046204256390),(695,96718234970215894344990737),(696,37782510824074426248986653),(706,6420192104062886551686),(707,918823394627059736),(708,3383611),(714,107599010140684363212816420),(719,980563363679079539411463454780),(723,77380144857966264374894761),(741,64382531581163029683175477),(753,584378126958095135251296002188),(756,8707655931994448347276),(762,8117522247922920652924),(764,13134563722822712401961),(767,309517654212968340239942025248),(771,980472087565787576298069237766),(775,123709555400902),(777,9445818463007362785481),(782,1671292),(786,18445188599786478742658567536663199750),(787,9445818463007362646217),(788,98967321255961),(793,131957436235950),(795,125908578640020),(801,69823915664426324584898696),(802,207996898847158477818741964804),(809,1715930838434521124),(828,99516943638678),(830,633893310309008304103740407942),(831,27038940060053916451888348754959870716608491257862),(832,14499438098204019703812),(833,14647012050793696116740),(834,1697925784700149789),(835,5192893617572782418144322745794694),(836,32040039506528530462162974),(837,14610172612439680614406),(838,1040437627063500934),(839,15089787958356128956422),(840,3579091735398232334356),(841,1391681011582730300),(842,3481897),(843,3514709),(844,3547417),(845,1711436583582269469),(846,3252489),(848,3219725),(849,1040435978869874838),(850,206713085501481),(851,14351918195407746891782),(852,14462598659850004201478),(853,563007134200463416),(854,14794640053176776130566),(855,1914052933927075875),(856,132506520756425),(857,477899565440788459846697590918),(858,3481929),(859,4612154446120653127736),(860,1603343596529229865),(861,37782510914153565823344681),(862,29233534382860881031547771623056040055569708818438),(864,3449113),(865,3121433),(866,13909097250749998596104),(867,3219739),(868,45943350546412464459128873),(869,3547421),(873,101167217877161),(874,3481969),(875,3514697),(876,12138466566639385706544),(877,1535760462040702996),(878,98964435640381),(880,3252519),(882,3350823),(884,3449129),(886,3547433),(887,96717644530288698296041503),(890,3547437),(897,131956697014313),(900,9445746396616225120416),(901,16175194236),(903,23576378033472625478598662),(904,1062975419295637677),(906,89070240825423),(909,564532698138107373520033136656),(910,3547457),(911,28253683768),(913,3219781),(914,3252549),(915,963869837402333336),(917,3252551),(918,117110136406173),(920,3219821),(921,3984965149814021595204),(922,3318097),(923,9445795938960770932848),(924,14352044320389790793794),(926,14610298737421724516418),(927,96716463925155532466659369),(928,34155991763765507781926937),(929,15053020595190753755202),(933,900808995714924616),(934,130857454854307),(935,8412679136655048089641),(936,111225344864155832655675433),(938,574474001664461016664517189785),(940,12953518246),(942,1947311891813782304172406491709446),(943,774708206148550700),(944,71335183677954199131848869),(946,756693807639068712),(950,3514721),(951,1026909785281298532),(952,1697914240901873700),(953,980554900165229981190756499462),(954,3121509),(957,729668911339962396),(958,126454710026372),(960,117658617004164),(961,112163407577220),(962,1026919674979622949),(963,12953493525),(964,810737003167514676),(969,864780198695960640),(970,729666712316706840),(972,89070240825468),(975,101166211080339),(976,1008895386771816544),(980,954852191243370580),(981,328785314464317460),(983,468424944486121492),(984,66498779121444518171295876),(989,14228750420),(991,3579091739247865626692),(996,1711436583582261277),(997,12987016787982039982112),(1004,130306423758996),(1005,4169256927623245013024),(1006,1026943871617933408),(1007,125357748199465),(1008,94568469504061),(1009,8560320691077555454084),(1010,111225344855152482161369129),(1012,77378373727306169065906310),(1016,106398385283834862528364574),(1020,99136086609449551411879961),(1032,13691486236),(1049,127006345027734),(1065,13691617324),(1079,425883413369146834369548369936),(1080,8117382631936291479692),(1094,101167217746067),(1097,121510330073116),(1107,123709889658908),(1119,13691781184),(1131,13691682868),(1132,732891937394475107832152924165),(1133,34154847880976005943558169),(1135,84628386293598462681448465),(1137,13134536690777708634148),(1139,89466672332408328242364424),(1141,12101960385859286540356),(1143,123314344747336099095494722),(1145,1035932928931324066),(1147,1531277205324406809),(1163,21542797368),(1165,69823915691448472776024249),(1191,131956832239721),(1192,23958716472),(1193,1531279404817883209),(1195,96718677547956825762431021),(1196,1013405584475791494),(1197,11252865191024542220294),(1198,3416373),(1199,4612154448317730168877),(1200,3088741),(1202,77380144857964064948953233),(1203,3449141),(1204,2150158270771006118228631549427716),(1205,3416405),(1206,3481957),(1207,31435797858561011640344612),(1208,1391671665465532452),(1209,1026915284316102803),(1210,633898146602641110428921700497),(1211,77380144799411771899379857),(1212,3416445),(1213,3121473),(1214,4612172460519766851664),(1215,14056711752231344865312),(1216,160950945671164970507236982792),(1217,1085495068914458793),(1218,1085495068914524333),(1219,8560298114248566439977),(1220,1013416030708703366),(1222,37783101322570960462282812),(1224,12987070831177568092189),(1228,3547445),(1230,563000536660934676),(1231,8782738970488450174493781792071688),(1232,1071983720276500646),(1233,3449209),(1234,117110337872019),(1235,3121521),(1236,4612122919274463854624),(1237,3121505),(1238,12349350047),(1241,963871486669775000),(1242,2150158270771006118235229424582662),(1243,89070240825402),(1244,3449189),(1245,954858789118541908),(1246,8412530542063915925548),(1248,1062975419899781284),(1249,64382716314343088936083592),(1250,1153043563149648039),(1251,8855464075062946955301),(1252,30528955996469640005132313),(1253,101167217713299),(1254,959366236768223379),(1255,13909137799641399951392),(1256,4169401060404647886880),(1257,101167217844387),(1258,3416421),(1259,1661887643107762212),(1262,1387144423317872676),(1263,101165875511440),(1264,12986944727638283100185),(1265,1085473625417842848),(1266,11363464596172608577555),(1267,106115221553312),(1269,120960776315013),(1270,574469467638996418572978274436),(1271,101166412488854),(1272,1044961021927170212),(1273,1715930838636208196),(1275,1040450275608436886),(1276,3088681),(1278,8560329674634894188680),(1280,12349333651),(1281,101167217877155),(1282,110514274631720),(1283,99517413482644),(1284,8117540287062857556101),(1288,96717644530287598515855377),(1289,105564458917952),(1291,1031425481885687956),(1292,1008900880973963325),(1293,68174083498029),(1294,1040453574143320214),(1295,1062977070777934025),(1297,3449173),(1298,187475121897532),(1299,206713085427753),(1301,141302344679536),(1302,1445708812404367385),(1303,1013431423467847708),(1304,1040450275608436889),(1305,206718655463452),(1306,1071984270166909129),(1307,132506655056073),(1308,1711436584387829820),(1310,11806641322452408827960),(1311,32644834507269867032854596),(1314,1062976521022021796),(1315,1040457422299799716),(1316,207266331328572),(1318,118780098020886115820675078),(1319,1711436585059000380),(1322,309517654397435780977037541401),(1323,69823915520289693616095396),(1324,468407350353895444),(1325,1040457422434017446),(1326,118209849376921),(1327,10330847748410300375048),(1329,386269332112014665571836854288),(1331,3514649),(1332,3088665),(1333,13909097250749998612500),(1334,3837174986504583430164),(1335,1008892082800304153),(1336,1269911),(1337,1400999),(1338,8707786537483153735837),(1339,1085498367583789219),(1340,8855247895676850700337),(1341,104465954054307),(1342,7969961814928219381896),(1343,27918139448),(1346,1013428677709832349),(1347,1062976521021759652),(1348,32644834507258870775586852),(1349,84627500849882925092773908),(1350,841868443768326590510899109908),(1351,693275741144415467583658205204),(1352,118210252177561),(1353,1393944954803470532306562123364968728857985028),(1354,13134590744420476624932),(1357,12987070831177568526368),(1358,107598567396306945705582628),(1360,3837377677627759034388),(1361,206720334069864),(1362,1414224295399751739),(1363,96716463925156082222342169),(1364,96716463925155532466528281),(1365,118209849376915),(1367,12987016787981905764384),(1368,693275741587213894793495289881),(1369,2693517401725944012832),(1370,1085497268072390820),(1372,125906229502100),(1373,12148088996),(1374,125907034874025),(1375,3837174995301750325284),(1376,963857191877664917),(1377,12953493668),(1378,12148121769),(1379,31435650271097623081779229),(1380,127006345199785),(1381,77380144848956864352297136),(1382,96717644530287598515912729),(1383,2271830445472209030955562512285702),(1384,12349259839),(1385,8707786535833684967581),(1386,34155991763765506775162905),(1387,117110337872029),(1388,1603389776219381796),(1389,117110941851801),(1391,1031440876390187092),(1392,279805884528767039750283829277),(1394,1711436585058664493),(1395,34155991619647569920262169),(1396,1711436585461653564),(1397,869292046472691846),(1398,37783101313563759798091824),(1399,209463139803156),(1400,4612172453920414867481),(1403,1531292599292960788),(1405,132506655170758),(1406,31434469656956707772112928),(1407,1711436585125814331),(1409,1711436584052072507),(1410,563009334029025336),(1411,563012082606768184),(1413,990910129817329812),(1414,869290396399935622),(1415,1085494519158710445),(1417,869294245227561108),(1418,1711436584387575837),(1420,3394583748519991353364),(1421,132506722296006),(1422,3088753),(1424,12818972806),(1425,207266331197500),(1426,130857454854279),(1428,8782738975023360826067594590232584),(1429,982954919004746136508650536964),(1430,118208842743961),(1431,95668115996730),(1432,127005942423702),(1433,12752191623),(1434,140750441873584),(1436,105563585749045),(1437,89465565527763905669283876),(1438,563000534513328169),(1439,127006345076889),(1440,111225344855152483302449200),(1441,1481741458788089892),(1442,468407350353895460),(1443,8449577152597792981016),(1444,123160135106757),(1445,1531279404348022804),(1446,31435797881084508140503048),(1447,1896077572778532900),(1448,140750441676953),(1449,12349333657),(1450,77380107892395230996316329),(1451,8560284664479895593158),(1452,2271892346101135253292025345753104),(1454,19647221536769141228437524),(1455,6789122479188067115144),(1457,123709488177302),(1458,8560262142083443769353),(1459,1657386792527921231),(1460,9445818460257040015536),(1463,1261038683667202055),(1464,193520556802127),(1465,11400380605617169432624),(1466,8523395679932774949014),(1468,132507057365116),(1469,117659019386985),(1470,12751003671),(1471,9445602261634053832838),(1472,19647258430257288647573536),(1473,1947304459941199242945950717706246),(1474,8892393620598915866800),(1477,8892375604548789969060),(1479,104465954103465),(1480,8412471985915394564120),(1481,999917878962077849),(1482,1556615),(1483,92369177747509),(1484,8412688192242478981268),(1485,1080969475564830879),(1486,15347943288499343638548),(1487,106115624018070),(1490,1062976521022054601),(1491,96716463916146683407441937),(1492,125908444315760),(1493,13691584552),(1494,828761848849531013),(1495,6004321182858131810604714710810632),(1496,12986944721040072507423),(1497,77380144857953066342817876),(1499,96716463916148333211934761),(1500,96716463916148333211803673),(1501,486445941139111972),(1503,107600891978832145730568293),(1504,500944827835635266165339582521501240598536),(1505,815246651384021116),(1507,4612194982366663868452),(1508,508942496181854240),(1509,1711436585461579853),(1510,11806208974137992618001),(1511,454896551471783977),(1512,12953493670),(1513,1711436585461522509),(1514,563003283292266521),(1515,1657386792259280944),(1516,7140240110045289796707033200984080),(1517,12953493652),(1519,31435650230548181924626452),(1520,1261038684137005063),(1521,732891938021731961982089986073),(1522,8264956585624875040796),(1523,8264956587270854148140),(1524,118211795796121),(1525,815240603533221912),(1526,31435650271097073325965341),(1528,8707678451092096835741),(1529,96717644530288698228932637),(1530,106115020038291),(1531,1711436584387567645),(1532,125906430894243),(1534,13134568226422339739683),(1535,554644289544030867989094334489),(1536,864785694038827049),(1537,140750441808032),(1538,31435650271097623081779225),(1539,1671226),(1540,96718234826099057001668649),(1541,16107798640),(1542,77380144799411771899748512),(1543,732891937394493123879929782280),(1547,25569329208),(1548,8892375604549931049133),(1549,28991881272),(1550,1085494519158989001),(1551,13134550210373489074181),(1552,15385052987366054371333),(1553,123709890928803),(1554,125906430894253),(1555,6789217054227264012312),(1556,4612122919272316141597),(1558,8560118005452542083217),(1559,1711436584387780668),(1560,128106528039079),(1561,127005942374550),(1563,66498890031610684440100996),(1565,7822284272946888998961),(1566,8412530538214551486492),(1567,58035117792526344540799040),(1568,127008962560169),(1569,990909029164441747),(1570,130307497238691),(1571,12349464745),(1572,7084252354570109820987),(1573,1507463),(1574,8412688192242478907524),(1575,1607853793696514108),(1576,309516445619311729872514547757),(1578,119988322805682997972582406),(1579,229256563753020),(1580,980563363679025502813004775484),(1581,122060220711059),(1582,1040457421292904614),(1583,7859123712404174839860),(1584,1080978822957408400),(1585,13134550210372683866117),(1587,941344691298836612),(1588,828761848581095557),(1589,828761848581136517),(1590,127008023060633),(1591,206715165876265),(1593,563009333559468052),(1594,14020088501504527933500),(1595,11363757335096391540772),(1596,23575750718060684598444038),(1598,229256563884124),(1600,1697925785505669180),(1601,1035949974515941526),(1602,9445818464106941358256),(1603,8154023889913651175460),(1604,15532667476201741557796),(1606,1697916440126726212),(1607,1531274456545304595),(1611,959366238043398301),(1612,8855446054062535483441),(1614,1035953270700711973),(1615,105565196329001),(1618,37783101282017120319086633),(1619,5571385115410004385812),(1620,1026937274548166740),(1621,230905831325756),(1623,132506722295974),(1625,84627131914996503032307732),(1626,1080989266169692265),(1627,11806208975238779502617),(1629,8412580023928141291561),(1630,1044961020786090153),(1631,144294678971646624732516993322805295824902),(1632,229256563884092),(1633,132507124875457),(1635,122060220710935),(1636,12147957908),(1637,106115020071065),(1638,117110941851805),(1641,792310943992116007042155880473),(1642,959367887847792773),(1643,828761848245592197),(1644,12147990681),(1646,1711436585461317677),(1648,96718234826099057001693225),(1652,131954817966121),(1656,1040456871536566313),(1658,132506654941382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2366292 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ecc32e851d09bd 0xce44b78967080a 0x250449d8927044a 0xdb413482470fba) (w 0x13d409280e900e6 0x44608884f2848f 0x266419c8cf5138d 0x10c467886550f4e)) (q (w 0x93e1b68269066a 0x93c3ef86b70121 0x4dc267836d086e 0x23fc1dc8cf48123) (w 0x89449f896f080e 0x1f744a0893b078e 0xdb413480730122 0x91c27a812501d2))) (q (q (w 0x2461b681251976 0x11bc086861b0b45 0x121c109821d10f6 0xefc47e8ba90b9a) (w 0x24343f5855906da 0x24ca092c3b111c2 0xdb40928247979e 0x172413a41258762)) (q (w 0x19cc49b8305049f 0x16c412982650cfa 0x19fc31f43c7964a 0xc142e48c091702) (w 0x1fac311862b126e 0x1c6438286d50d2a 0x10de1b6833912ce 0x23f21e3c5d1078d)))) (q (q (q (w 0x14cc21b83c7144e 0x1ecc3ce865d0a3a 0x1c144b3895d0d2a 0xa041d885590672) (w 0x186c08643c786da 0x1a0c2cf4437948a 0x29643ce80f112f2 0x23f45d485cd0caa)) (q (w 0x88c10b887b086e 0x1fac1e38213043a 0x7a41d888e1121a 0x4944928281107a) (w 0x1cdc47e421786da 0x25c420386730bde 0x329419c896f126e 0x85c49985c3044a))) (q (q (w 0x24e41d88125124a 0x4dc278412586da 0x49410ec551042f 0x2322092c0e90122) (w 0x3a40488125043a 0x19741e4821a8123 0x1b542f986031812 0x70c0e9871d12f2)) (q (w 0x1e9c3ce87a315da 0x195425583050fb6 0x142447e8ba90b9a 0x2441b68443124a) (w 0x24343f580031036 0x24e41d8893111c2 0x24e41d882471192 0x24e2074c8c906da))))) (q (q (q (q (w 0xdb419341258762 0x8c05d421d8b9a 0x1c744cc86d71812 0x29643d387a501fe) (w 0x24cc5d487db144e 0x23f42e68125043a 0x1564283850b124a 0x206c3f588e101d2)) (q (w 0x2441b680031192 0x170c10a8c1a8177 0x9a4001881f1722 0x87447f40e986da) (w 0x24ec27e8503124e 0x26d2092c003103a 0x17cc30185210ade 0x2edc32d865d1046))) (q (q (w 0x1c744bc85cf0332 0x1e9c3ce83090b12 0x1734637880b0f36 0x2441b684fb1026) (w 0x1ef440788150176 0x33d441141998006 0x145436482158862 0x207441281991032)) (q (w 0x1cc05d80910006 0x36c0e186248333 0x1f6c604856f0436 0x25e43d3871d06da) (w 0x31bc3d186d50f3a 0x2ad4496421d8b9a 0x17bc290852d043a 0xce432d865d0426)))) (q (q (q (w 0x1e9c3ce899912f2 0x1f9c47d85cd18de 0x249c497890911ba 0xb5c387421d86da) (w 0x1ffc48386bd0436 0x1b546178bd711ea 0x30242c4899912f2 0x1e6c3d3879d0f46)) (q (w 0x195448b81c303a6 0xdb418285c90fb6 0x13f4281821d02d6 0x24403981990176) (w 0x10fc05b84b482d7 0x148c26884c5085e 0x3154394874708fe 0xce4011865b0cba))) (q (q (w 0x3c44cc89790dae 0x29643d3879d0f4a 0x23fc2e68023944e 0x244447287ef1282) (w 0x13f4281821d02d6 0x2ec048836d0332 0x1adc19e416b80e6 0x13f428182830fbe)) (q (w 0x1cc0b5812501d2 0x2ec048836d04d2 0x234c35d88a281d3 0x13f428188c71182) (w 0xc074880d1196 0x2092074c0bb0122 0x204c2e680290046 0x205440787bd1032)))))) (q (q (q (q (q (w 0x156428084f909fe 0xc04880bb01d2 0x5c2c3402386da 0xd42d04091801a) (w 0x3a61d2880a8177 0x172a092c6b71031 0x494001880b08de 0x204a092c003103a)) (q (w 0x5ae2e685c9042a 0x5ac0928b911689 0xc40d882501d2 0x1092074c36d04d2) (w 0x4dc5cf416b89fa 0xf3c07480530333 0xefc13840538046 0x22c41b68269066a))) (q (q (w 0xa04044883c8387 0x70c3a74089820a 0x11b404489250846 0x4c453881f104c6) (w 0x2e7c3468359021a 0x2ccc1ec836d1272 0x8c1e780e90702 0x8c1e7819900a6)) (q (w 0x414000405381d2 0x2e544c481691032 0x2442a886710c62 0xf64134881b104a) (w 0xfca044c677079e 0x19dc044838103ea 0x8c1e7800300a6 0x8c59f885c8047)))) (q (q (q (w 0xbb45b989dc80a7 0x17644fe828d0426 0x97c1c1836900de 0x3fc34840898732) (w 0x9940578111104e 0x15545ca836100ca 0x2dd442d87650a96 0x28142818be9056a)) (q (w 0x4dc41986a30046 0x2fa4016840281d3 0x206a016c13709fa 0x24ca029c00300a6) (w 0x2242198c5d032e 0xec402983c11162 0xc40d88c906d2 0x8c42e825f1272))) (q (q (w 0x21741c1825f0eb2 0x14e01180031036 0x5ac4bc8c2f10b5 0x2c1c32a88610f3a) (w 0x3f442d40898b8e 0x224432816b0b9e 0xda41d880e910aa 0x2260118003100a)) (q (w 0x1a7422080b700b1 0x318c32d8c590b16 0x27544bc86d70672 0x1e743d2842d1332) (w 0x216c32a8be90f4e 0x22443083eb0b82 0xc40280e910aa 0xda4011885110ae))))) (q (q (q (q (w 0x6c41f140898762 0x1c7408080f107c2 0x1ee458c838f0b12 0xda461785290f5a) (w 0x81c08140e98762 0x2fcc19c8c6301ae 0x26644ea83930722 0x1e9c3ce85890e3a)) (q (w 0x170432a8a590f36 0x5ac636886110aa 0xf0442680e910b6 0x20141b483b10112) (w 0x1f1442888570006 0xf3c5cf40898046 0x4dc044884f01fb 0xc402886710be))) (q (q (w 0x492044c0530046 0x204c31588230b8e 0xc4128a5b1342 0x13b41b0410386d2) (w 0x2c1c1d08822820b 0xa41b48103103e 0x14c0018825101a 0x14c596808904be)) (q (w 0x97c059808904be 0xd5c42e40898112 0x2240118003100a 0x762e9801c8167) (w 0x2dc262869d00b1 0x197426885230882 0x1e743d289790dae 0x206452c86550202)))) (q (q (q (w 0x31742168825003a 0x203c40a802300e6 0xe8c40985c706d2 0x2cc12f808900a6) (w 0x2c1a00ec003101a 0x7440f88250052 0x208c001880d06d2 0x4bc12f83a10006)) (q (w 0x97c0298b2d0166 0x72c5ae401d8166 0x39408a8843116e 0x2fa421a841b09c6) (w 0xc410893509fa 0x22da011c369003a 0x162438e89990d7a 0x1fdc32a879b0f4e))) (q (q (w 0x17241b4891911da 0x252a014c01d10c6 0x24ac0118943194a 0x218c1b483050052) (w 0x185c2cd4029803a 0xbe420d85db1102 0x24d45f48023086a 0x252443180031042)) (q (w 0x2e2a011c01d0052 0x195410984050b72 0x288c4d1833909a6 0x1ee43d988811332) (w 0x1cc2948c2f167a 0x252443183691296 0x233c011892b0052 0x170c0ac4023803a))))))) (q (q (q (q (q (q (w 0x218c0118943193a 0x744678369066a 0x4644f7877c8047 0x10d403789c302ba) (w 0xe0c09b84fd17d2 0x252c56880e88053 0x22dc48c88ed0fee 0x24ac46781370706)) (q (w 0xc41080230052 0x4dc07e801d126a 0x7449a80031042 0xa61ab89348047) (w 0x8c49e80031042 0xdc22a4003803a 0x1c741f0401d8056 0x14e08387a88047))) (q (q (w 0xd1412482371992 0x1b7403988a080b3 0x2264b584d280e7 0xec443340b3880e) (w 0xdcc42540b79096 0x315419c40e986d2 0x6f40e4868a81fb 0xdcc17c83e88203)) (q (w 0x72c1db8c288207 0x45612487a08223 0x46608381170f25 0xbea092cb39110d) (w 0xb841334045808a 0x5a613f82c282b3 0x1e820b5c8f30cf1 0x16120cbc24d0476)))) (q (q (q (w 0x7940ab419983b6 0x90c3d4406980d2 0x90c3c941578466 0x90c3d041b18466) (w 0xc7405741c38466 0x74e1188285061e 0x40a103c3030d15 0x3144ef42158766)) (q (w 0x4dc10ec15d02b6 0x4961ce81248447 0x572076c0ed01f9 0x138a07ec1070262) (w 0x31ac02382330802 0x8c608d815d0692 0x1104123c6b50f45 0xd241228c4c84cf))) (q (q (w 0x9c603780630236 0xe0c13880fd0461 0x93411d87648463 0x6545a4803884e3) (w 0xbe44ab4281810e 0xc601884288507 0xa3617c83b307c1 0x2eb2170c2490695)) (q (w 0xe7c43542fb822e 0xedc1f14309910a 0x4541a643278396 0x72c1d983e2822b) (w 0xd5e07884d8867b 0x335a1c7c3890945 0x274c4e587a902ae 0x2f42b143938712))))) (q (q (q (q (w 0xe8e072834c8733 0xd221d2c9cb0f41 0x3b410343bf820e 0x81e38e899907d2) (w 0x3c607886db06ad 0xd321abc41b09c5 0xd321e3c117049a 0x256c18543c98226)) (q (w 0xfae027814e8617 0x1e52211cae5197d 0xd1a212c2330486 0x47400c443786f6) (w 0x12ac4e444438216 0x90c1198018890f 0x274c5f283468947 0xb9410644ad86f6))) (q (q (w 0x131623b856285cb 0x134602b85cd04f5 0x13c2279c11d0f31 0x3ec1f544f58276) (w 0x15be0c382c287d7 0x1e6201fc03f18f1 0xd1c4468033046e 0xdec4334585868a)) (q (w 0x13ce27988468b0f 0x1aa22cfc23b0b39 0x4c41ad45ab839a 0x92411b87648b97) (w 0x90c3af45eb9092 0x17ae2f5823d0466 0x1dea138c24504e1 0x19722f6c8270486)))) (q (q (q (w 0x84c1d146258a46 0x8ec12680188747 0x19fe1db869a8cfb 0x1e62348c23d0791) (w 0x272c2f546958466 0xcac1ef80ae8d37 0x5bc07143df8bc2 0x97414341398272)) (q (w 0x9762f0832b07be 0x5221efc97b0cfd 0x2fe415b45e18d86 0x1d7215bc24b069a) (w 0x163234fc05100ae 0x42c27946a387fa 0x11d45d744f3908e 0x181e0df860688eb))) (q (q (w 0x71407b85e10cfd 0x1ad608e87808bc3 0x16aa35dc4070b19 0x16f42c645ab837e) (w 0x1af62f786468b7b 0x235a361c6d310f5 0x19fc42246c98c36 0x14cc30486588d9f)) (q (w 0x1b4e1cf88b88da3 0x1a4236dcb7d0299 0x3dc0a446918712 0x7241f446eb838a) (w 0x11c09e80ae8393 0x18fc23b84b08de3 0x172413c44b18c7a 0xf402087c5060a)))))) (q (q (q (q (q (w 0x1bf62e488048083 0x1ca018c48f0061 0x173c60c407387b2 0x1bfe2e98cbc891f) (w 0x260a309c6730c25 0xedc58a47018b9e 0x1c1e27d8a308e0b 0x492386c38918d5)) (q (w 0xdf407e412582ea 0x172e1be85ca81fb 0x1d521e6c6750799 0x440e947138a06) (w 0x1ca61be834483a7 0x236a000c2690001 0xedc2b8473786ee 0x1cee1b38c768ae3))) (q (q (w 0x1a7a343c6750d0d 0xebc103403d807a 0x108e1da8422840f 0x1c4a092c3d90249) (w 0xdcc3ed469f8bb2 0x1d3e2fe8c888e27 0x81a01ec4970079 0xbc4211420786ca)) (q (w 0x108e182802285e3 0x1a6e1be869b0689 0x2274447813716e9 0x2ec3f14755912e) (w 0x13fc21a40bb8696 0x1d7611e834a8eb7 0x2cc23bfc37b06b5 0xdec56447c386f6)))) (q (q (q (w 0x24e409b88248fa7 0xaa615485928fb7 0x1a52372c6e50f19 0x43c3ca46958486) (w 0xdc200478d8246 0x1fd618181c88fe7 0xdc41da860b0625 0x84c4b688e28627)) (q (w 0x48c0878018902f 0x48c087877c9073 0x21de091877a90b3 0x221243fc9eb186d) (w 0x15045d548ad9786 0x1cec4f28c54918b 0x127e064849e8e77 0xd9e1d883670e75))) (q (q (w 0x1cee091810f0f41 0x12d246dc6150b35 0x2672474c6a70e8a 0x17ec3a148f38a46) (w 0x3640a445fb8c1a 0x243e00188949217 0x324038802b13e1 0xae20d845708a2)) (q (w 0x1682038c4311295 0x32620d85df048a 0x21322efc37d1521 0x24aa45bc8b70fa6) (w 0x1c3ca49138fa6 0x148c269491f801e 0x227421888968a47 0x255609887a89247))))) (q (q (q (q (w 0x256e412839f1015 0x286a3b0c7610b39 0xc261848963876a 0x9240b44967930a) (w 0x9ea0b4c007010e 0x16324b7c0510606 0x25c629185931526 0xd3212ec37b04b9)) (q (w 0x1f4c440497b86f6 0x11ae299846a9307 0x117e266845f0965 0x11e647984791369) (w 0x26d429986090cc1 0x1982479c625149e 0x47c54d460d8c1a 0x1edc34c876d17c2))) (q (q (w 0x8403e411f8f72 0x134a010c2b30562 0x183203ec53308fa 0x1fac4da447d8a66) (w 0x289c4c3460d91c2 0x16e449e87d310be 0x268c14447eb8caa 0x17ac4bd87648513)) (q (w 0xb8608e82e0930f 0x11e24c4ccc10f1d 0xa5614b8295149a 0xa54159807d0041) (w 0x1bd40e685ab0d42 0x196c3d98a230f72 0xdc46694021873e 0xfa40e2802080fb)))) (q (q (q (w 0x181432d87b90e3a 0x861cf83750602 0x11ac4da82f7174d 0x1c744bc862501b6) (w 0xa561ba87a70f3a 0x2b941788ba71369 0xe64566429786ea 0x1c3c62b87170ed2)) (q (w 0xace29481d106ea 0x2b3438b8979185d 0x47c617439986ea 0xe6416582b30126) (w 0x253a049c1d106ea 0x1f4c1bd8983056e 0xace09d8986823f 0x29ec11e84430699))) (q (q (w 0x92c2b742b786f6 0x447989451572 0x220c15b88650606 0x2474478884505e2) (w 0xade31282ed099e 0x23b448c87f70041 0xdd432a87d3023e 0x47c1a08854823f)) (q (w 0xdd432a85c90b8e 0x195408f8b7a8683 0x2f4567447986ea 0x134c2b184730876) (w 0x288c3b6849b17c2 0x1ecc3db89a90d32 0x74429483990f72 0xdd432a87eb185e)))))))) (q (q (q (q (q (q (q (w 0x8fc5f282b28fd7 0x9a41bd8a7b0efe 0x2ae211fc87d107e 0x23cc49d8be70ade) (w 0x8fc42f83030002 0x239448884cf05da 0xace43e883f0fde 0x442f831f047d)) (q (w 0x21f415983e90372 0x244447287ef052e 0x147429485330bde 0x1f24312865d0cb6) (w 0x1e9c3ce871d12f2 0xdd426781410fd6 0x24c211fc635073e 0x1e744bc865d0a52))) (q (q (w 0xe7c31a823f0fd6 0x15445b18c82847f 0x256429f89768567 0x15f431789588adf) (w 0x1fde25e853f0ce2 0x1fdc31580470565 0x220e33985510ce2 0x18ac2f0812b0565)) (q (w 0x23c613f864c91db 0x220c33888ed1059 0x22c460386730aa2 0x220c42148ed86ea) (w 0x18ac159812b0bc2 0xdd433985510ce2 0x18ac159813b075a 0xeb633985510ce2)))) (q (q (q (w 0x24d248cc7d31269 0x2174000895904ca 0x9cc32a494f8a7e 0x1a644d183e9029a) (w 0xdd43dc87b30e3a 0x16e4176817c9307 0x196c2f786470c9a 0x217400081b91306)) (q (w 0x19a44a783610256 0x133c0a0853f0fee 0x24643398b9506ea 0x253e25e88ed073e) (w 0x23c2167c2cf1465 0x23c633985530cd2 0x23c435885110aed 0x17bc52788291082))) (q (q (w 0x1f0441b82970a3a 0x197432d8a631062 0x25e45e687c90c4a 0xb3c3d3879d0e3a) (w 0x11c425e894f10ba 0x2e541ba84cf0282 0xe7c1d689190ce6 0xf141d6810d11da)) (q (w 0xa5e1e088ed0786 0x128c422811d0691 0x4ac09d85e108da 0xdd41bd8a7b0efe) (w 0x18c44a443ad972a 0x33a451a89488a23 0x17bc15b817d0b72 0x13c409589830cb6))))) (q (q (q (q (w 0x256428886710aea 0x5d429f80010372 0x2e541ba84cf0282 0xade23885510ff6) (w 0x2114342c685059d 0xeb415b88648eff 0xdd445c877f0da6 0xeb60dc8000856f)) (q (w 0xf1460582b7126d 0xf0414b88b90786 0x9d410c88b4852f 0x1d2416986b10d06) (w 0x69c259870f1152 0x2a6c2b1805100ae 0x1db424083eb191e 0x213434c86ed12d6))) (q (q (w 0xdec3d3879d0f4a 0xf6c11785270caa 0x24c23881d10a52 0x22ac4528c071166) (w 0xa5c1ba83c10fa2 0xf0c1e2823e8127 0x24e14b83c10126 0xf0c1e28c810fd5)) (q (w 0x24c45c893f073e 0xb0a049c3c1052e 0x2134435808b047a 0x2b9c176882d0bde) (w 0xfa433f865b0e26 0xa5438e8979033a 0xdd432a87a70f3a 0x229445587d10126)))) (q (q (q (w 0x172445b423f980e 0x92c55d884c852f 0x18140dc886b0002 0xb5c165823502fa) (w 0x50458388b5047e 0xf040498297099e 0x29c4278423f86ea 0x22c40c9855109fe)) (q (w 0x1c3c0d1814901ca 0x15c4ac88a9058a 0x2134240800100a2 0xc24293808b06f6) (w 0x229c11f83db07ba 0x1bb44bc867f105a 0x19543d3879d0d32 0x1f444558c07052e))) (q (q (w 0x24c1ba84cf0282 0x21ba0d1c3c1172a 0x2c42368a63089e 0x168a11fc4090276) (w 0x17ac00685390802 0x1814361813b047e 0x197432d851d0bde 0x25e406d846b0c4a)) (q (w 0x29c42f0811f0f3a 0x29ec1ad8c470256 0x2e5431a826906f6 0x47e1ba839f160e) (w 0x10442b88510529 0x1061ba87a70dda 0x411fc1b90e25 0x25e432e851d0082)))))) (q (q (q (q (q (w 0x10626781410f3a 0x5d423c85510681 0xf1408f8041059e 0xf040d1839f0786) (w 0x68e049863506ea 0x1c3c5d282c50c65 0x152c0d388b50ce2 0x2a6c0b285ef0bfa)) (q (w 0x1e944bc876d0cb2 0x274432a88a90f3a 0x22cc14b81d10a52 0xf043e888ab180e) (w 0xf640d1867b06ea 0x21220b2c0930c6a 0x21540108ba50c36 0x21443e28bab10c2))) (q (q (w 0x17242e3886310ae 0x2c1c08f80410caa 0x5941cf83c3078a 0x861e083750126) (w 0x246a020c90d0c19 0x248c620409389fe 0x2274425889b111e 0x19542e485bb0b8e)) (q (w 0x596342882a823f 0x68e46b8883112d 0x68c44f8295023d 0x221c1e183c502ca) (w 0x222c3e688910782 0x8436e83750042 0x68e0ce8cb282cb 0x5320b2c00302c9)))) (q (q (q (w 0x3ec21d898300ba 0x2f44ce84d3007e 0x1a641ba83990caa 0x288c64789a30f72) (w 0x1edc3b685630f66 0xf140e885290cba 0x224444c88870786 0xc010807302ca)) (q (w 0x252c60e89468043 0x5f455985c3120e 0x5963e9894a80bb 0xaf214ac71310bd) (w 0xd84419815916f2 0x170c4c2894682b3 0x5640958a6d0b72 0xb841a5879901ca))) (q (q (w 0x17d20accbc310ce 0xaca14bc1fd0a8a 0x18ac07b85b9194e 0x28ac33888470ca2) (w 0x18742a884bd1106 0x29cc1b042b3929a 0x4ec09c818d056f 0x5640458bf109e6)) (q (w 0x2de4159829702ea 0x17417682f9110a 0xf0426783d90282 0x219c4a6861d1002) (w 0x14fc4a0405d8042 0x7442fa884702b3 0x1740c6c1b9038a 0xf04267814102ca))))) (q (q (q (q (w 0x251a02ec0210c3a 0x63438942978d62 0x187402e816510ce 0x133c0a088a11272) (w 0x9d202ec0210782 0x252a0b2c5bf0442 0x289c2dc8907146a 0xa74569418d8caa)) (q (w 0x17bc27a8bc30f32 0xf4483864109fe 0x1bb436a848100ae 0x19543d387a30d32) (w 0x25342fa85c912b2 0x15642a888830a7e 0x187423888010282 0xf62c2837b05c2))) (q (q (w 0x241c27482b7177d 0x12343e585c9128e 0x1304106894d0c36 0x7fc06280cb014e) (w 0x158428e84a70bea 0x1e944ea876d0abe 0x6342a585550f3a 0x3164a084cf0ce2)) (q (w 0x170c48382971299 0xa5e32a8a270b92 0x316a159c24b1381 0x1a04101879900e2) (w 0x251c2f888ef191e 0x17bc34786a90566 0x18fc31e8907095e 0x1c2c4a687510b92)))) (q (q (q (w 0x24843ff86230cd2 0xf44a082e111ea 0xf041ed83c3078a 0x1b543ce896b099e) (w 0x1e9c34c83eb0f46 0x16142c3861d052e 0x22ec184839d108e 0x251a038c3dd0042)) (q (w 0xace2dc85c312ce 0x1d143b384b30fe1 0x15c02886a70d1e 0x19ec31a82b30902) (w 0x1bb43b68071018a 0xa5c3d387a50d32 0x161c1bd803d1282 0x11c442385850116))) (q (q (w 0x18741ce83c3078a 0x50449c88bb0612 0xf6c1e084cf07b2 0x24843ff805d07ba) (w 0xc1ba80211142 0xf62e187ae8043 0x17623e862505e1 0x1c6235862505ed)) (q (w 0x178a062c53f1819 0x15f42bf849309fe 0xf82159c4bd0ca2 0xc043028027804e) (w 0xb16441861c856f 0x25e41f08bb900e1 0x843d3879d0e3a 0xf840df8070859f))))))) (q (q (q (q (q (q (w 0x21443842d387c6 0x253c08640858a7e 0x18ac20942f18aa2 0x2e5417886710fee) (w 0x1c9c44686b485e3 0x193a1a0c37b086e 0xf8432a82ed0b72 0x1ee43d9871d1346)) (q (w 0x2174000851d0cba 0x2c844ac84c90682 0xf542a8866f0fda 0x1ecc14489648733) (w 0x1474335865d145e 0xf54590895912ee 0x312c1bd87c68513 0x289a144c28907bb))) (q (q (w 0x343d9874b1346 0x13fc00b865d002a 0x15bc4bb857f0a3a 0xf5459089590992) (w 0x11c02584f68877 0x15bc086443b8876 0xa2421d87ed1642 0x50417883d50732)) (q (w 0xf82144c021099e 0xbc618285c9122e 0xd061a0893710ba 0xba41ac837b10c5) (w 0x66c43042e98c62 0x28bc432857d160e 0x18cc4ac87d31756 0x15443388b9505d2)))) (q (q (q (w 0x302c21187b88337 0xba628e853f0cba 0x6e45e4851112b1 0x19c40cd82e90002) (w 0x842678141172a 0x274c221419b8aa2 0xe66432837b086e 0x2144298ac51755)) (q (w 0xadc1ee8b2112b2 0x2161ea83d70732 0x1ff44ac82e90001 0x66c1ea808505e2) (w 0x133c0a082890682 0x24c1a240858042 0x16e4431824b0176 0xb3c583865510c2))) (q (q (w 0x214442b8849109a 0x8415b84cf0f8a 0x2ee2f583448127 0xadc049837b111a) (w 0x2522049c0210732 0x13467487030c86 0x4ac4d189810caa 0x15d41f184f10e32)) (q (w 0xba460580010372 0x154433984cf0282 0x1544049802105e2 0x50404286730682) (w 0x4c15040858042 0xbc0468127014e 0x2ae415982bd0586 0x210430b8b0f0496))))) (q (q (q (q (w 0x2b1441382f311e6 0x1c441488450ce6 0x6fc0e682ed00ba 0x25e41f183e10372) (w 0x15443d3879d0e3a 0x20c43e088371466 0x133c0a08085107a 0x12b442f402f8042)) (q (w 0x1c6010807680bb 0x2ae453a801717c9 0x23cc49d8be70c2e 0x6fc17682f310fa) (w 0xf8c1f08bcd0506 0x1e9c3ce871d12f2 0x1fbc48888e50042 0x16e41534077907e))) (q (q (w 0x24fc03b8655144e 0x84017805d05e2 0x1a541a2402f80e2 0x1762c38867111a) (w 0xf54590856f0c39 0xbc44a68a2b058a 0x63203bc5511002 0x253438c89a30e16)) (q (w 0x25040e882f107c6 0x17449c802100ee 0x196a017c02f108e 0x176c323407792fe) (w 0xc44e40858c2a 0x1c744bc82d2811b 0x235a049c7a70f3a 0x225c3398551018a)))) (q (q (q (w 0xf4c42540c58372 0xf8c38c89a3144e 0x316010888f018a 0x17bc5b482ed004d) (w 0x20ac06286130986 0x23400186730042 0x47c0108092804f 0x22443e6888b113e)) (q (w 0x9e01780270006 0x1c4049c0031131 0x2282013c02f004e 0xbc01380718006) (w 0xf7c1f1402786ea 0xf8a017c1c50042 0x7140108941145a 0x13fc4fb40c5805e))) (q (q (w 0x3144a58939120e 0x53c32a812b087a 0x1b044d184d90dd6 0xf8c38b871912d6) (w 0x7140108375005e 0x31f2013c02701ee 0x68401f402f8a3a 0xedc1cf882c818b)) (q (w 0x7fc070818a823f 0x29cc23688ed06c2 0x2ac05380ad05c6 0x83415f8bf10686) (w 0xbb445c861914ea 0xf640a083e71792 0x22c17085270042 0x19543d3871d023e)))))) (q (q (q (q (q (w 0x301c562884d045e 0x9c1cf80730612 0x429f88b2831b 0x21340c681b903a2) (w 0xe7c08f8c07158a 0xc2403984cf0282 0x14fc0ff418d804e 0xd8407081930316)) (q (w 0x29c05682e314e6 0x83415f8bc30686 0xa5a0cdc08b14ea 0x18640cd82ed139e) (w 0x18741ec8bc9129a 0x2920cdc05d0b0a 0x66c0dc81d102b2 0x18741ce884700ba))) (q (q (w 0x1cc184818d1176 0x9c01084cf0282 0x9e00188688043 0x2ba02ec003110d) (w 0x82052c20d0106 0x8ac595402186ea 0x63627c860e82b3 0x66e497860b1251)) (q (w 0x3e20dfc0cd03f1 0x11bc46d40f984be 0x8ae27c8708839b 0x17aa117c5fd1251) (w 0x7441f14289934a 0x316c3e1875a852f 0xd12153c13b09ea 0xdec2a882a702ae)))) (q (q (q (w 0x66a153c021124a 0x244a159c5ef12ea 0x1c7414b82b78782 0x24b214bc0210f72) (w 0xa5c32d86050566 0x311c20482a7124e 0x21e41da837b07ba 0x844878021125e)) (q (w 0x255a153c021124a 0x196c3dc871d056e 0x18141ec8c3b076a 0x844878879125a) (w 0x167c13542b38ce6 0x66c12285dd0692 0x2fdc32d883b0bde 0xed41bd8297115e))) (q (q (w 0xc44a8021125e 0xa9c15989270cf6 0x841ec8879125e 0x15dc0d581be8337) (w 0x13e42a884f10456 0xc043028a54837f 0xa5e27c8a848457 0x3260c680c90869)) (q (w 0xd62153c22504f5 0x82c1ac42b386f2 0xb163ba8590856f 0x1c4a167c121086d) (w 0x22fc30e8c0b073e 0x112420a8c0719ea 0x217423381b909ca 0xb4e1678121199a))))) (q (q (q (q (w 0x48416985131731 0x1002169cad706fa 0x24d209cc0a90272 0x150400642d385a6) (w 0xb86090803709ca 0x9442728541002d 0xba617082cf0242 0x38c201866d09ed)) (q (w 0x48427282d30306 0xba464b82e106a2 0xe7c0c086548307 0x20043eb85650303) (w 0x60c0f68959165e 0xd8c16781b9199a 0x60e1eb83d50782 0x4c16e85e904a1))) (q (q (w 0x12340c98173001e 0x60c01884290a82 0xf54167812105c2 0xdcc402418387ae) (w 0xddc40642cf86ea 0x100a170c2cf109e 0xba6523823b049a 0x19742a58cc71305)) (q (w 0xe7c0e884031352 0x5e445f8091001a 0x5d46038893118a 0x33342a0853d0a3a) (w 0x5c09084371992 0x150400a854108ce 0x16ec58d8c0a8683 0x3400b85390806)))) (q (q (q (w 0x31a21a8c5b9002a 0xc4c40d439986f6 0x24cc49c887b10ba 0xdf41bd88c91262) (w 0x21b41d488a28627 0x5ca184c30911a6 0xb4c09c818f002a 0xd0409084e5192e)) (q (w 0x144c20e84150626 0xd0409084e509c2 0x292169cccd06fa 0x7fc5ca80a70196) (w 0x4840ca82510306 0xdf41bd8341199a 0x10a409c87d90696 0x139427084fb0062))) (q (q (w 0x29616983410242 0x139405280370695 0x5ca01bc3410242 0x4c0c981950352) (w 0x138427d8031006e 0xd0409082d309ca 0x2962828a84806f 0x25e432d860b1265)) (q (w 0x21743ef86550f3a 0xa5c1bd8363014a 0xc2401b82971272 0xdc14b887b199a) (w 0x2bc4e283608353 0x60c2ba856b001e 0x65409f817303da 0x2a1401881390326))))))))) (q (q (q (q (q (q (q (q (w 0xdf41a0812109ca 0x1cb412480a5052e 0xde01b81a9192e 0xdc1a081210009) (w 0xde0908347000b 0x196a052c60b0b1d 0x234c43681398c16 0xa245614183919a)) (q (w 0x1c5c4bc87048353 0x314073814e8513 0x212405e82731306 0x1a643b687d30ac6) (w 0x1c1444087b90f6e 0x2b3429881d10caa 0x21d41ba83b70512 0xf045918bd510d2))) (q (q (w 0xa2456682cb0a62 0x5fa062c375076e 0x133428d8395054a 0x2f84356870f0ec6) (w 0x69c2c486990d96 0x4443d687b90936 0x74406282ff0e0a 0xa2456682cb0a62)) (q (w 0x117a062c375076e 0x1a9c51387630e8a 0x2f431c830b0d5a 0x1a643b68be10ac6) (w 0x1ee43db849b034e 0x74432a87050222 0xa2456682cb0a62 0x3141518375076e)))) (q (q (q (w 0x3161db85311646 0xcba073c25903a5 0xbf40b2417f8b8a 0x69e08781b082cb) (w 0x16420e9c4f909bd 0x23240e984050952 0x2334305884f0b86 0xcba0e9c82f077a)) (q (w 0x147432f87b31372 0x182c1de85c303a6 0x2334427882f11a6 0xa4c17782b083a7) (w 0x1b2c37a807900f6 0xe9c305865f0f72 0x71c45188d30a62 0x230c45e81d31196))) (q (q (w 0x46c40680e50faa 0x80c4278121105e 0x1e6466810f0f26 0x1ecc03dc9b90d71) (w 0x8dc03c886c83a7 0xcc08787930476 0x222203cc213034e 0x1e603c81a78006)) (q (w 0xac2101c9f904e9 0x9ce300807b0de6 0xfa2149c37b142d 0x2022152c1cb0766) (w 0x289447b42b18006 0x17dc32c42d38a6a 0x18141de866085df 0xc1c17a89b485ff))))) (q (q (q (q (w 0xc4e12583c88617 0xd064468bf90f25 0xe5641783ab05a5 0xd061a3811d0681) (w 0x225a1d3c0030f9d 0x10543c143dd8006 0xbdc0e443df883a 0x36c2928537136a)) (q (w 0x5fc3058c4e8393 0xf3c0988b9e82ff 0x102629882fe85ef 0x232220ac3cf0bbd) (w 0x222220ec8cf146e 0x25c2211c003006e 0x9ea21ac6d1080e 0x73c0288563017a))) (q (q (w 0x1d240a28bd8817b 0x9544b486830a3e 0x2f4647827504f6 0x51428f868884ab) (w 0x1e744b5855d0ac6 0x1a0a21dc7a50eda 0x10ec25987490d5e 0x95416382c904ee)) (q (w 0x25ac64787a30136 0x1e943b680bd0f3a 0x14a432a87a70dda 0x1cd40e08bd88137) (w 0x95637b86fb0d4e 0x1db42b181c10875 0x5142a642c78f4a 0x2d643a2851f0d4e)))) (q (q (q (w 0xc3413d82c70966 0x162c05e809b04aa 0x27543b68c8f12e2 0x1e743d286ed12d6) (w 0x14a42e186550f4e 0xabc2cf8c3e8137 0x233412585db0696 0x2034170809b017b)) (q (w 0x9a43ea88c3117a 0x17bc21188c711a6 0x230400188890546 0x76c140409b91a2) (w 0x44c032824902d2 0x51659085ca80cb 0x5141e482b70f25 0x5163eb837d1642))) (q (q (w 0x156404d812900ca 0xc44485ef0846 0x2a82032c8d11182 0x26e206880d01f6) (w 0x89c04d81290289 0x231c00188890036 0x19200dc5c30846 0x2f42fb801b0c12)) (q (w 0xc44488d311a2 0x233a00dc8c10bde 0x17f4466824b148a 0x17bc46988c10036) (w 0xd2a00dc0031112 0x19543ce896b05aa 0x234c1a0824b06c6 0xc4448423118e)))))) (q (q (q (q (q (w 0x205c1e440658b9a 0x19544a983630ea6 0x173429480b30f3a 0x308464784348137) (w 0x1e744b589d512f2 0x26c40682e10caa 0x6c2e68065119a 0x9a43ea88c3117a)) (q (w 0x231c29480031112 0x134200dc8d30846 0x1bb459182ab055a 0x203417086550f4e) (w 0x108c463852904d2 0x1734469801b10da 0x196001888919b2 0x2344032841d1181))) (q (q (w 0x234c00d886d0c0a 0x233457d88d08037 0x23042e185c90862 0x23244d18a270caa) (w 0x14a432c87b3119e 0x108c463826905c2 0x222466c801b11a6 0x17f42de401b8006)) (q (w 0x210c14b893480cb 0xa433981be8137 0x252404d8175126a 0x292014c08d07b2) (w 0x88410a871713aa 0x15441b5409b8b86 0x24f2014c029126a 0xedc57480290e0a)))) (q (q (q (w 0x19fc49540299286 0x170c60b40298052 0xa601483731286 0xcea05ec9d5065d) (w 0x1a61c1813100d2 0x51638682330ef9 0x252a0b4c9b900c9 0x210c4318bf90052)) (q (w 0x336401981450efa 0x233c1a283471396 0x516010882106fa 0x5ac1ad41bf919e) (w 0x5ae1be80130262 0x76e2e180bd14fd 0x8cc12189a50ef9 0xa24193425586f6))) (q (q (w 0xdd4062c0c504f7 0xd2408d88210503 0x233c1bd894b04aa 0x6fc49580371086) (w 0x2084062894a8513 0xdc421834506fa 0x5ac3be429786e6 0x314126823b1042)) (q (w 0xdcc14b894b0052 0xdc421828910c6 0x5ae46781bf1256 0x16420dfc11b1991) (w 0x289c4814289880a 0x108420942978a0a 0x43c3be8c2309be 0x24f414b86370246))))) (q (q (q (q (w 0x233c431837302d6 0x220411c8412852f 0x1df441081c5042a 0x210c091811b021e) (w 0x1c744678863006e 0x24d214bc2970f4e 0x24f414b863709f2 0x26cc42c429782d6)) (q (w 0xdec14980c9071e 0x3260b5893d052e 0x218c1bd82550689 0x210c064894b0052) (w 0x24aa014c8cf006e 0xa64678029028a 0x4e2064c10716bd 0xf3c15b4139876a))) (q (q (w 0xa40a2c379068a 0x956091839882d7 0xcc3be83cf07d9 0x2b0c0b5802906f2) (w 0x24d40148bdb0052 0x5ae091834c8053 0x1f9214bc3a919b9 0x148432c42ab8c0a)) (q (w 0xb1e2ed8a1e855b 0xa3a16ac4fd09c1 0xa4046406380c6 0x2361828acc8053) (w 0x1902147c50314f9 0x1cf2193c4af060e 0x36c29b895d01da 0x1b942a7433b8a4a)))) (q (q (q (w 0xa8600b82a08683 0xdc3d0827b0ef5 0x1e4c01089bb031a 0x247c1e0836306f2) (w 0x3c33c83611896 0x1240088007008e 0x2ac05480a30096 0x1e3f68801074e)) (q (w 0xe42007c62b0051 0x173c01440118b12 0x1262d78028808f 0xa2025c5b30051) (w 0x16d401440a38b62 0x2ae2db80288153 0xa20c6c5d50051 0x1764014427b8ba2))) (q (q (w 0xe3e2e9802886d7 0xa21c8c5d70051 0x18c4014425f84be 0xe9e2d480288733) (w 0xa2206c62d0051 0x98c01444138862 0x96e12d802884c7 0xa220ec5ad0051)) (q (w 0x27dc014426584ca 0x10c652d80288847 0xa221dca570051 0x2da4014443d948e) (w 0x117e3a68028889f 0xa2233ca770051 0x29140144479970a 0x12065d2802888fb))))))) (q (q (q (q (q (q (w 0xa21dcc3b90051 0x1a3401442b5856a 0x12a657d80288927 0xa2256cab50051) (w 0x2c6c01444af9066 0x136651a8028899b 0xa2274cb0f0051 0x2874014451198da)) (q (w 0xc5618a80288a37 0xa2033c0670051 0x8b4014448f891e 0x149e34f8028845b) (w 0xa223dc47b0051 0x28dc01445378dfe 0x159667a80288abf 0xa22b5c6270051))) (q (q (w 0x136c014412f825e 0x15be380802889b7 0xa22c2c5a70051 0x4d4014459f9342) (w 0x169e6198028826b 0xa22d4c7070051 0x2b2401445ad9882 0x16c63e980288b5f)) (q (w 0xa22d9c7c30051 0x32bc01440f981f2 0xe861d080288b6b 0xa21e9c3d30051) (w 0x2a1c01442e985d2 0xa61a880288b6f 0x3fc1dd8693067d 0x13ec01540ff8a6a)))) (q (q (q (w 0x16e401485ad0f02 0x50423684030caa 0x1c1ba80210f52 0x26dc28e8b028057) (w 0x1c01087a90f62 0x29cc1a182bc867f 0x17ec1b0835b0ebe 0x4ac347865b0bde)) (q (w 0xb2c1e081a3016a 0xf8c0a7814905da 0x7141db852507d2 0xcfc072826b0ef6) (w 0x1e7438e869912f2 0x1c5401d83fb0f4e 0xdd400187890042 0x16b451387648077))) (q (q (w 0x1954015874b0052 0x11b420183750076 0x13ba014c799000e 0x8bc496402b89f6) (w 0x68e001889e8077 0xc62057c007015d 0x1c13f422f800e 0xb2e00383d084ff)) (q (w 0xb7218cc0071641 0x1c23642dd800e 0xd0e00389ec867f 0x2baa1a8c0070801) (w 0x1c5bf43bb800e 0xfe600383f887a3 0xcaa1fdc0070d65 0x1c249432b800e))))) (q (q (q (q (w 0x11b60038b0c8803 0x1fa216fc00705bd 0x1c61b4493800e 0xf3600383cc8b7b) (w 0xc522b3c0070acd 0x1c3434315800e 0x136e00384da8b8b 0x1ec20f0c00703c1)) (q (w 0x1c43f45cf800e 0x976003825c8ba3 0x6622e9c0070fe5 0x1c1ef4199800e) (w 0x6ac06580ae800f 0xb5216dc3f305b6 0x3b408042d58236 0x3b61d78999040e))) (q (q (w 0x16ba080c3830b5d 0x6f41f14207879e 0x70c0b541bd878a 0x108a1d7c9a50f42) (w 0xe4405443df89f6 0x29bc1d98ae68b5f 0x4dc49845d5907e 0x176603d87188baf)) (q (w 0x176e41f8a6f0429 0x9d22eec4fd0445 0x140c12988ff0a2e 0x170c09b822306ba) (w 0xdf41e345179262 0xf9c0bb83e0878f 0x1e744b587a70e3a 0x299c3d28a2682ef)))) (q (q (q (w 0xba4087835687cf 0xef456b883e85d3 0x14d462845e19282 0x17a61e085de8bc7) (w 0x5e22dac0470b69 0x10ca2f8c62f190a 0xe0c07c84db00de 0x22641be82d88beb)) (q (w 0xa0a2fdc5d70006 0x1ee438e89310bd2 0x250443e83b50cb6 0x232c001889906e6) (w 0x1c64141460d8bf6 0x9d41ad86e90782 0x16743d082130262 0x24fc49d83c7008e))) (q (q (w 0x18342f786050c16 0x22641b9837d1282 0x232c43e82f90006 0xf1c1d245fb8bf6) (w 0xdf413185fb0fba 0x217c12980031132 0x175c1ae43a584be 0xc44c837d074a)) (q (w 0x175e32d8940874b 0xf341f881f10595 0x27c4093834a879b 0x5d40058013074a) (w 0x49e13d80031132 0x8422fdc37703b5 0xbf4139829104c6 0x24fc1b5885f0442)))))) (q (q (q (q (q (w 0x24ec43e8941077a 0x1ec6554273824e 0xee4025460d8c0a 0x9cc306885f04b6) (w 0x24fc1de81271276 0x49e21c894110fa 0x232c139c2590eb1 0xe9440e836306ea)) (q (w 0x845e888ca8773 0x20fc01b8263124e 0x20740018899024e 0xea44594127874a) (w 0x70c49d885f0c1a 0x24fc43e8127032e 0xc44c80131282 0x8456188ca824f))) (q (q (w 0x1cdc109872d124e 0x22641d2881d05fa 0x196a0cbc87d0006 0x25e40cb883f077a) (w 0x20741bb8a270f3a 0x250443e8605074a 0x232c1c28272832f 0xe9440e81750baa)) (q (w 0x65c42f85c710fa 0x24ea139c0031132 0x2c4c55e80e51696 0x1cb449380211196) (w 0xee432a879d12d6 0x217c0e18273107e 0x49c47f85c7032e 0x24fc1d2881d0026)))) (q (q (q (w 0xd32093c0031132 0x84465819786f2 0xc44c83a5103a 0x70c01b89268387) (w 0x20fc5f280031132 0x70e09380031132 0xd241bc85d51195 0x22641d2881d0e76)) (q (w 0x70c0ba81270006 0xcda139c93f10fa 0x181413989270a6a 0x70c4a0893f10fa) (w 0xf2c2188ac08387 0xdec12f85b30526 0x16ec42f88ff1276 0x22640e185c90b8e))) (q (q (w 0x70e49f83a50006 0x2264139c3cf0b61 0xdd442f88cb0006 0xe9440e81c306ee) (w 0x24ec329865a8387 0x20741bb885f048a 0x24fc43e8605074a 0x84c4a080031132)) (q (w 0x172442f43378386 0x24ec4d182450caa 0x250432d8b070f66 0x24fc43e8605066e) (w 0xc44c81c31282 0xef45f28bda866f 0x207401088cb066e 0xc44c887d074a))))) (q (q (q (q (w 0x249a19bc1271282 0xc44c8337199a 0x147460b86608773 0x183449d841b09ca) (w 0xcdc493873b0c0a 0x23fc2e48377024e 0x84c43e82fd0e6e 0x22641d2881d0386)) (q (w 0x49e49f89410006 0x286441f83b91195 0x250442f8127077a 0xe14465412790fa) (w 0x249c43e8a190bc2 0xc44c8127066e 0x175c5a787b2866f 0x49c122893b066e))) (q (q (w 0x24fc30281c30426 0xc44c887d1282 0x17ec097885e824f 0x21f44a083a5103a) (w 0xf3c27686708387 0x19d4007837905b2 0xc44c84a91262 0x70e0e1893b024e)) (q (w 0x226219bc25b0741 0x24ea1d0c00317b6 0x17bc30588ff058e 0x25e44d1865b144e) (w 0xed409387170e32 0x84493837510fa 0xe9440e81c31196 0xdc2ed42c79282)))) (q (q (q (w 0xc44c887d058e 0x70c4658021124e 0xeba163c3a5103a 0xb1c42f833706f6) (w 0x70c4658021124e 0x22641d2881d024e 0x24c56281278006 0x6a615181a88387)) (q (w 0x2ba163c4890995 0x452187c31d061e 0xb64159815104c2 0x279c0f083cf0b96) (w 0xeea08ac8cb024e 0x2264465811516a6 0xddc1b68373103a 0xd8c0e1885f024e))) (q (q (w 0x30e06182c6822b 0x23fc130c5cd0d55 0x250408a81c310be 0xe1c33a83cc858f) (w 0x14d462b431d8646 0x1f721d2c941066f 0xe943ce865509d2 0x226408a81c3024e)) (q (w 0x22ca1d2c9270006 0xe964a083a50756 0x232c19186751805 0x249c093881d0042) (w 0x25ac4ea8970875f 0x2a8439780fb01d6 0x129c02b8407088a 0x193410988ff1276)))))))) (q (q (q (q (q (q (w 0x29d42dc818d008e 0x5e42f884710c32 0x244447287ef0cea 0xc8c4a081c310be) (w 0x103409380211196 0x2a2c075843482f3 0x5e423640eb87d6 0x84465883f075e)) (q (w 0x5e61d28927103a 0x5e4049831d024d 0x37c28e82c6863b 0xdf409a81e50252) (w 0x226408988b3073e 0x5e418e88cb0006 0x49c4a083a5107e 0x24ec109851681bf))) (q (q (w 0x49c08983130792 0xdf408a81c310be 0x1f22094c021103a 0x3264094883f182e) (w 0x17244a08927022a 0x70c42f80df127e 0x14741fd81948253 0x20fc5f2865908da)) (q (w 0x2c1c3ce83ab12f2 0x24ec13285fd0caa 0xf3c0a28c250566 0x17244a0811506f2) (w 0x70c42f80df127e 0x24c09381291196 0x4a608a865481bf 0x31f20bcc38705f5)))) (q (q (q (w 0x1724163ca7f0bfa 0x37e06f88b28627 0x72218ec9790675 0x2edc0de80ed0f72) (w 0x3b61cf831d0e2e 0xa520e4c1bf01bd 0x22640e4881d14de 0x23943f7883f01da)) (q (w 0x4540e1885f1222 0x3b64a088b3073e 0x3b4049803701bd 0xa56216804a81db) (w 0xc7632a89610b29 0x49c39d82371585 0x226406f80ed1196 0xc44c8bdb0006))) (q (q (w 0x22ca076c0ed1196 0xcee4658941073e 0x2e437c86070619 0x24fc27480928173) (w 0x15aa049c12701da 0x2ffc465430d8972 0x45409382ed0646 0x24c3ee80ed127e)) (q (w 0x30c16143a58386 0x186418683a50c9a 0x3b449f800f002e 0x1cec11b811b103a) (w 0x48441f83ab024e 0x250406f80031132 0x15c36286548187 0x232c537846711fe))))) (q (q (q (q (w 0x1f7400780c30cea 0x46c39d8121103a 0x70c42f80031132 0x3b449f80df022a) (w 0x30e45980e50126 0x72444c43a18742 0x1453741c98006 0x4ec1b083c107c6)) (q (w 0x1e841298c4d0a26 0x84c124833b04ee 0x49c1a38a070696 0x217c02b80c301be) (w 0x19543d386ed0e3a 0x70c04987dd103a 0x16465811511fe 0xbcc12980b9133d))) (q (q (w 0xec41b382a704ee 0x1444c838d044a 0x19543d389990dda 0x232c0e4881d00ae) (w 0x23943f788ff0742 0x217c09382a31222 0x250449d80ed022a 0x160e180930fba)) (q (w 0x70c04987dd0251 0xdc08f865c8127 0x37c26684490a3a 0x3b449f8005031a) (w 0x232c4a0879d12f2 0x30c00188990126 0x84c5dd40058742 0x30ec49640938696)))) (q (q (q (w 0x30e2948b708173 0x16da06fc247087d 0x104c02540ed8482 0x5400687148097) (w 0x14140024115802e 0x4a60f78004824f 0x120e1c6770009 0x7b400241c98a0e)) (q (w 0x7a60f4800483db 0x120f7c53d0009 0x12dc00242418ce6 0xa9e29f800484ef) (w 0x1219dc53b0009 0x15440024367897a 0xe962a980048743 0x121d7c4c30009))) (q (q (w 0x132400243b18ada 0xf2625f80048773 0x121e6c5730009 0x142c00243eb8ad2) (w 0x10d627f800487f7 0x12224c5010009 0x13e400244b78aea 0x7d60fa8004897b)) (q (w 0x120f1c1e30009 0x7dc00241df83be 0x7ce0f9800483ef 0x1225fc5810009) (w 0x15ec00244c38aee 0x132e2be80048993 0x12276c5790009 0x15642a240058afe)))))) (q (q (q (q (q (w 0x13fe2ac855689f3 0x19ea0fec55903f9 0x15642a145018ab2 0x141e2ac85468a0b) (w 0x7ea0ffc55903fd 0x156428741fb8ab2 0x143e2ac85148a17 0x212286c5590a19)) (q (w 0xde40d440858972 0x1f61da807c8353 0x81a0dec39d0379 0xdc4046438b8716) (w 0x8ae1da822a811b 0x193a0c1c3090305 0xc26057822f081a 0x224225cc71f0f21))) (q (q (w 0x8c440a45138006 0x8440a423190ae 0xc1439b45159186 0x14ee1d080408a2f) (w 0x8c61b983750461 0x126424b80df0ca9 0x13240f7883681bf 0x22aa29ec1b9038a)) (q (w 0x1e5c38e83e9073e 0x248424e84970c7e 0x1c6c11c85d08a7f 0x102c08a85fd0676) (w 0x25c24e849707b6 0x118c22e809f013a 0x21d449084bd08ca 0x60445543db8602)))) (q (q (q (w 0x33426141819242 0xf6c0c040cd8992 0x12f429e82310a7e 0x171c20988f88303) (w 0x60409b88148463 0x12f4277823109e2 0x104c01541818a26 0x58419d849e8057)) (q (w 0x7d408d84c9000a 0xddc097885687b7 0x12f41b183db102a 0x60446180031122) (w 0xcec08a4181923a 0x101406f43db89be 0x104c47c818107b6 0x13bc48e8231097a))) (q (q (w 0x9ec50f40df897a 0x93408d8c668303 0xd5c22b8451048a 0x49c174841b087a) (w 0x8c42e388f88463 0xba62dc80031122 0xba617485bb1229 0x2432118c27b0461)) (q (w 0x12f448640df81be 0xd9c19d84c286af 0x37c1ab81150817 0x106e1bb8a8a81bf) (w 0x27c04e80970a75 0x127e232846308ba 0x16ec31d40df81be 0x248424e84970bfa))))) (q (q (q (w 0xedc4c689148a27 0xdc1ed8a6308de 0xc448835705d2 0x125c4618241123a) (w 0x27c04e8097093a 0x37c232846308ba 0x37e06f81c31242 0x215c174c377144d)) (q (w 0xf3c4d188150b62 0x2dc4461876b082a 0x2484298849b0222 0x26a41d588aa86af) (w 0x23e42888815038e 0xdc531853106ae 0x126c00188910082 0x117404f809d012e))) (q (w 0x37c490846508c6 0x230c20a804081bf 0x25c17486a5102a 0x118c22e809f013a) (w 0x268c001889108ca 0x242449080c30ed6 0x35781be 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990908476992716841),(1,53),(2,9445732883617782431840),(3,14295834821),(6,1671301),(7,1974511),(8,1860020734991491114),(10,1671315),(11,1671331),(12,1080952980809744496),(13,864777446627999785),(14,8560226109437932511365),(16,5704785945),(17,15975173135897138233392),(19,12081004588),(20,729663412841750553),(21,122060220833993),(22,7933059319581679755410),(23,229263006474348),(24,125357748953229),(27,14295670941),(29,8855464092652247294036),(30,3726656680788050124820),(31,2877899257575767162896),(32,64681442464492038264176656),(33,39035750039568),(34,905319193217540233),(35,16175145189),(36,15973810374),(37,127557778874534),(41,64079746890597291390959700),(44,7822248249101699457108),(45,9740205143287027277828),(46,1474618),(49,70126146975193350909665413),(50,13134644792563807625284),(51,69218382699322255382610066),(52,761194658957262995),(56,1474684),(57,12080128061),(58,900812295256481924),(59,37782916652445147639250976),(60,959372284820365376),(61,1896077572308312105),(62,96718677692073662367473689),(66,9445818464106740031689),(68,229254349103172),(70,96718234970215894344867865),(71,51989713908682455394680964),(72,13691453464),(73,6678387946808316567608),(76,14966063162),(77,37782658398018768581427229),(80,14942214005766452543494),(81,15973810342),(82,13134644787616005070884),(84,130857454583974),(85,15973531814),(87,11678236816),(89,1878056576125411401),(91,810740296265998376),(92,8855392024066247000113),(93,828761847036739624),(94,15385147564608570368041),(95,4169432570756753235993),(97,1585335794821406799),(98,4612122903329129078809),(100,6789217058628868137096),(102,9445732885817342435424),(103,8560230603689764896913),(105,140750441848992),(109,1711436585461702716),(111,1744975),(115,6789181034780322676872),(116,98967321321529),(117,19084571803669485246950122090714689597419619873774949999255558),(118,129757741424809),(120,3136252770294392332307),(121,84626873593025476553809925),(124,16174858409),(126,972877035583201416),(127,4612172453919945162781),(128,12752068761),(129,11806208974138261184544),(130,1004420927759827110),(134,1753292),(136,563003286044024861),(138,1671247),(140,7084364964907732607040),(143,85770296107069),(146,98960409075741),(147,119311307448416),(148,106113677893728),(151,1581225),(153,999917878961709203),(154,12349284496),(156,1711436584656052269),(159,117658147291287),(161,140753462083647),(162,12953493667),(171,7822234731705210650708),(172,119989614136321549866778630),(177,4612194980717128228937),(178,89464680070537568997154854),(179,2629913),(180,15532721522146049335364),(181,959367887847719045),(182,10404391531424638001170),(187,113944394737939394737864733),(188,869294245495906437),(190,3837215534296473141280),(191,37782658519631352958394409),(192,129757741752521),(193,1711493215612665920),(198,16175145161),(203,106115020128404),(204,95668317429913),(205,64079414880680777257123865),(207,13691838626),(208,1585320401322631191),(209,16107602032),(211,12886376512),(212,959372835650117672),(216,7084364968756828586048),(218,963871486468358293),(222,11806208973589243486237),(223,14295670937),(225,17248559200),(228,119311307055200),(230,1085495068914786509),(233,1715933587213492265),(234,1582186419313723367543556622385158),(236,89464606297072073175277604),(237,563005482516979753),(239,88521357631584),(240,106114550341785),(241,106113677910112),(244,88521223381088),(246,88521223315552),(247,121510330343520),(249,88520954880096),(250,106113677860960),(251,106113677795424),(253,5940563246247708852321),(254,864779649611399265),(255,7084274890716094791777),(256,4612140935321771122748),(257,113945095673674101466382372),(258,111225344855154133039439913),(259,12953518249),(260,1860009738398629923),(262,1062946280761041036),(266,11806208965891655467037),(267,122060287959193),(269,111225344864155832655814697),(270,972878684850667668),(271,96718234826097956214775833),(273,972895729361297556),(277,37783101264002721809539097),(278,130856246386854),(279,132504104607902),(280,1031441426146566240),(282,37783101322573159686701104),(284,1031441426414936227),(287,725141666776186921),(288,17248952416),(291,3088713),(295,89464679867871187450511396),(298,117110136447109),(299,161631296610338),(301,11342766243),(302,8892235966570250403998),(303,1384615),(304,4612100389729307394089),(305,1368227),(306,1433767),(307,13909313446075121041416),(309,815240603533221972),(312,1031423831544315944),(313,12953493673),(315,114912724066400),(317,15638241481),(319,132503030833310),(320,563003284097572889),(321,96718677547956825762406441),(324,13134969048988400787492),(325,574464631308560197744541761668),(326,96716463925153882460987421),(327,7933005276386017091720),(329,125906229469332),(330,15570616391),(331,1711436585461309485),(333,65289410679056260041703569),(336,13691633835),(338,96717644530285398955761693),(339,121509793472608),(340,107598419804339956378640429),(341,111225787599528249327460393),(342,1711436585126076507),(343,99516809453715),(344,12080840728),(345,106115624247462),(346,118761685852307),(347,104465954021539),(354,14056905430107817541668),(355,4612194982366664163384),(357,12953575568),(359,92369177813049),(361,4612122914324513792025),(362,990910129817165977),(364,12953518230),(365,77378373754333815217905815),(366,12819243169),(367,140753528955064),(368,105564391800889),(370,8818606613513859588236),(372,206713085304857),(373,1157550456076796000),(375,1711436585059000412),(376,4169256928723025199145),(379,12953264275),(381,828761848849571973),(383,14020088508101261893661),(388,77380144830929270897623184),(389,18777495598732707710884511605890203654),(390,1153054011597365449),(391,97318390276254),(392,118210252177567),(393,4612194980716792447017),(394,118210990448809),(395,7121258449753059196956),(396,1564816),(398,37783101295547711215829028),(400,37783101295536165806776361),(403,111225344855152483302187025),(405,132503030800542),(407,13134644787616005070889),(408,4868352767089857845237123508388004),(409,4868253726143800835785582917582988),(411,1878069769794977821),(413,121510330736736),(414,96717644530288698027515933),(415,112710814679172),(416,162185415049262),(417,70125667436400930001584260),(424,108312768168068),(427,53331616145449),(431,105563384709184),(435,132505178579040),(437,15638012073),(453,12953395353),(455,15638241449),(456,16175145129),(457,954862638147510356),(458,475416127804673910423859716121),(460,1958063),(464,14967038048),(465,101167216762901),(466,14966579296),(467,16040927399),(470,990908476454936609),(471,132505178546272),(472,122609573568608),(476,132505178087520),(477,106114751766686),(479,828761848245592211),(483,125906229338245),(484,114912723607648),(485,12349391007),(486,119311038685280),(488,1153027619828375712),(489,1974441),(494,1753268),(495,118211795820694),(499,154486283108393),(501,122610110832736),(502,118210252177555),(508,1153054008711487648),(509,119310501748832),(512,12953264272),(513,109412279795844),(516,14020088508101597437981),(517,77380144785897674012991584),(518,16175194287),(519,11953868503918762827780),(520,11953940561512800755716),(521,14430052551),(522,118210453479577),(525,10330505466592283009044),(526,16040648871),(527,1044961021121560709),(529,118761685852310),(530,6678482553739794333720),(531,954875284611965060),(532,1026932878649892996),(533,1026942225304035460),(535,2670663),(536,125908511432870),(537,14362935495),(538,119311441666144),(539,12148088980),(541,8449437544858776813732),(542,125908377215140),(545,8855252395984117997680),(548,119311441272928),(551,1153054009718284464),(559,15973810339),(563,132507124703395),(564,14942340130748496445506),(565,14020088508100792393788),(566,106114550341789),(567,15369674949),(570,732949363141861793286708338696),(572,1085497268139204784),(573,15570878627),(574,129757741654180),(576,129757741686985),(578,9445818464106203160752),(579,34155881083312061513179161),(583,1085493418573504685),(585,9445602261634053841053),(586,125907840041101),(591,14966063183),(592,107601187162754025326968933),(593,8855252399832945541232),(594,1026932878649893029),(596,16175112390),(598,132506990715044),(599,12752019606),(600,7464758664006427647793953608433680),(601,12396716465226405969936),(602,12396716473473078755344),(603,141301808111712),(604,24764022840),(606,119311441764448),(607,9445723876418527690848),(608,9445818464105129156753),(609,9445732885817342951520),(610,12986998773583396315168),(612,9445732885817342558304),(613,9445732885816805687392),(614,16175136966),(616,89463204128345290686365721),(618,12544348973407935168532),(620,130857454723273),(621,1085468676608737416),(628,132506520559789),(630,8191345279406278180960),(633,815240602996146204),(634,122060287959187),(636,121510263226465),(639,122609909088353),(640,141303351869537),(642,121510263619681),(643,121509726355553),(645,977398781111894113),(646,977398781112287329),(647,977397680794959969),(648,14430052505),(649,202317723639887),(650,105563317510223),(651,4169292959168036372505),(652,99516809420948),(653,122060220735638),(655,1531277205727518740),(657,1531292598890307652),(658,1711436583984922653),(659,968384433957970073),(667,125907236135081),(668,15302492260),(678,12986944727639021322271),(679,201218077835310),(687,16174997705),(690,16174883014),(691,106114751733918),(693,1153054011597390025),(695,132506520494249),(696,4612122903329129234461),(706,9445818464107209531561),(707,101716973289512),(708,3383611),(719,130857253019814),(723,12349366422),(724,118211795820697),(725,118477608307068424572575750),(726,15369552041),(727,1085498365368934566),(728,12752167081),(729,12148088982),(730,16175112358),(731,129757741392036),(734,8117540287061851127940),(738,72846562250340529031544992),(743,8117526748223207784580),(744,990910679572979874),(745,108312969625746),(748,1445717609571262505),(750,968391030222299284),(751,118210252152985),(753,309516445619280198077180649501),(756,118209647943743),(757,815242252061605928),(758,54709981492775205646696476),(762,1085485169283154073),(764,13134563722822712401961),(765,563005481778749465),(767,309517654212968340239942025248),(771,119686534126683053747281926),(786,1711436583985127484),(788,98967321255961),(802,207996898847158477818741964804),(830,8855468579212129091696),(831,1711436583582310429),(833,14647012050793696116740),(837,14610172612439680614406),(839,15089787958356128956422),(840,815246651652546713),(843,3514709),(844,3547417),(845,99516070330408),(846,3252489),(848,3219725),(849,1603340847951945795),(850,206713085501481),(851,14351918195407746891782),(852,14462598659850004201478),(853,563007134200463416),(856,132506520756425),(859,4612154446120653127736),(860,1603343596529229865),(861,13134568226422340100169),(862,9445818464106941382765),(864,3449113),(867,3219739),(868,1067479017849200692),(869,3547421),(871,114856808003175421045284929),(872,1711436584656216141),(873,1080932637562380349),(874,3481969),(875,3514697),(876,12138466566639385706544),(877,84631817387995073616224264),(878,98964435640381),(880,3252519),(886,3547433),(887,96717644530288698296041503),(888,118209178165392),(894,756688307866116120),(897,131956697014313),(902,99517144965253),(904,1062975419295637677),(905,508942496047636512),(906,89070240825423),(909,564532698138107373520033136656),(910,3547457),(913,3219781),(914,3252549),(915,963869837402333336),(916,12148048025),(917,3252551),(920,3219821),(921,3984965149814021595204),(923,4169292949822187536409),(924,14352044320389790793794),(926,14610298737421724516418),(927,96716463925155532466659369),(928,34155991763765507781926937),(929,15053020595190753755202),(935,15532721522146049073188),(938,8191327245212867690548),(942,99517413531796),(943,774708206148550700),(944,8707908163812768448712),(946,756693807639068712),(950,3514721),(951,1026909785281298532),(952,1697914240901873700),(953,980554900165229981190756499462),(957,729668911339962396),(960,117658617004164),(962,1026919674979622949),(963,12953493525),(964,810737003167514676),(966,7859128216003466666008),(969,864780198695960640),(970,729666712316706840),(972,89070240825468),(975,101166211080339),(980,954852191243370580),(981,328785314464317460),(983,468424944486121492),(989,14228750420),(991,3579091739247865626692),(996,1711436583582261277),(1004,130306423758996),(1005,10134454296),(1007,125357748199465),(1008,94568469504061),(1009,8560320691077555454084),(1018,96716463916146682937712657),(1020,99136086609449551411879961),(1032,13691486236),(1052,8855396521617889861744),(1083,64381978345502597952192540),(1110,815242252062261292),(1119,13691781184),(1131,13691682868),(1132,732891937394475107832152924165),(1135,84628386293598462681448465),(1137,13134536690777708634148),(1139,89466672332408328242364424),(1140,2271867584580155762065474714730502),(1141,12101960385859286540356),(1157,84626873552490330859929619),(1159,14228553812),(1163,21542797368),(1169,110514274730036),(1192,23958716472),(1193,1531279404817883209),(1194,7822149154515257950292),(1195,96718677547956825762431021),(1197,83567246286872),(1199,4612154448317730168877),(1200,3088741),(1201,4362575917),(1204,2150158270771006118228631549427716),(1205,3416405),(1206,3481957),(1207,732891937726584056802602852369),(1209,1026915284316102803),(1212,3416445),(1213,99517145055380),(1214,4612172460519766851664),(1220,202868284817468),(1224,12987070831177568092189),(1228,3547445),(1230,563000536660934676),(1233,3449209),(1234,117110337872019),(1235,3121521),(1236,4612122919274463854624),(1237,3121505),(1238,12349350047),(1242,2150158270771006118235229424582662),(1243,89070240825402),(1244,3449189),(1246,8412530542063915925548),(1253,101167217713299),(1254,959366236768223379),(1256,4169401060404647886880),(1257,101167217844387),(1258,3416421),(1259,1661887643107762212),(1263,101165875511440),(1264,12986944727638283100185),(1265,1085473625417842848),(1267,106115221553312),(1269,120960776315013),(1272,1044961021927170212),(1273,1715930838636208196),(1280,12349333651),(1281,101167217877155),(1282,110514274631720),(1283,99517413482644),(1284,8117540287062857556101),(1288,96717644530287598515855377),(1289,105564458917952),(1297,3449173),(1299,206713085427753),(1305,206718655463452),(1308,1711436584387829820),(1310,11806641322452408827960),(1311,32644834507269867032854596),(1316,207266331328572),(1319,1711436585059000380),(1326,118209849376921),(1327,10330847748410300375048),(1329,386269332112014665571836854288),(1332,3088665),(1333,13909097250749998612500),(1334,3837174986504583430164),(1337,1400999),(1340,8855247895676850700337),(1341,104465954054307),(1348,32644834507258870775586852),(1349,84627500849882925092773908),(1350,841868443768326590510899109908),(1351,693275741144415467583658205204),(1352,118210252177561),(1354,13134590744420476624932),(1358,107598567396306945705582628),(1360,3837377677627759034388),(1361,206720334069864),(1362,1414224295399751739),(1363,96716463925156082222342169),(1364,96716463925155532466528281),(1365,118209849376915),(1367,12987016787981905764384),(1368,693275741587213894793495289881),(1372,125906229502100),(1374,125907034874025),(1375,3837174995301750325284),(1377,12953493668),(1378,12148121769),(1379,31435650271097623081779229),(1381,77380144848956864352297136),(1382,96717644530287598515912729),(1385,8707786535833684967581),(1386,34155991763765506775162905),(1387,117110337872029),(1388,1603389776219381796),(1389,117110941851801),(1391,1031440876390187092),(1392,279805884528767039750283829277),(1396,1711436585461653564),(1399,209463139803156),(1400,4612172453920414867481),(1403,1531292599292960788),(1406,31434469656956707772112928),(1407,1711436585125814331),(1410,563009334029025336),(1411,563012082606768184),(1413,990910129817329812),(1422,3088753),(1428,8782738975023360826067594590232584),(1434,140750441873584),(1437,89465565527763905669283876),(1440,111225344855152483302449200),(1441,1481741458788089892),(1443,8449577152597792981016),(1445,1531279404348022804),(1446,31435797881084508140503048),(1448,140750441676953),(1449,12349333657),(1450,77380107892395230996316329),(1451,8560284664479895593158),(1452,2271892346101135253292025345753104),(1458,8560262142083443769353),(1459,1657386792527921231),(1463,1261038683667202055),(1473,1947304459941199242945950717706246),(1479,104465954103465),(1481,999917878962077849),(1483,92369177747509),(1485,1080969475564830879),(1486,15347943288499343638548),(1487,106115624018070),(1494,828761848849531013),(1496,12986944721040072507423),(1497,77380144857953066342817876),(1499,96716463916148333211934761),(1500,96716463916148333211803673),(1501,486445941139111972),(1504,500944827835635266165339582521501240598536),(1507,4612194982366663868452),(1508,508942496181854240),(1509,1711436585461579853),(1510,11806208974137992618001),(1512,12953493670),(1513,1711436585461522509),(1514,563003283292266521),(1517,12953493652),(1519,31435650230548181924626452),(1520,1261038684137005063),(1521,732891938021731961982089986073),(1524,118211795796121),(1525,815240603533221912),(1526,31435650271097073325965341),(1528,8707678451092096835741),(1529,96717644530288698228932637),(1530,106115020038291),(1531,1711436584387567645),(1532,125906430894243),(1534,13134568226422339739683),(1536,864785694038827049),(1538,31435650271097623081779225),(1541,16107798640),(1543,732891937394493123879929782280),(1551,13134550210373489074181),(1554,125906430894253),(1555,6789217054227264012312),(1558,8560118005452542083217),(1559,1711436584387780668),(1560,128106528039079),(1566,8412530538214551486492),(1569,990909029164441747),(1570,130307497238691),(1571,12349464745),(1572,7084252354570109820987),(1574,8412688192242478907524),(1581,122060220711059),(1583,7859123712404174839860),(1584,1080978822957408400),(1589,828761848581136517),(1591,206715165876265),(1593,563009333559468052),(1594,14020088501504527933500),(1598,229256563884124),(1600,1697925785505669180),(1602,9445818464106941358256),(1603,8154023889913651175460),(1606,1697916440126726212),(1615,105565196329001),(1620,1026937274548166740),(1626,1080989266169692265),(1627,11806208975238779502617),(1633,132507124875457),(1636,12147957908),(1637,106115020071065),(1638,117110941851805),(1642,959367887847792773),(1644,12147990681),(1646,1711436585461317677),(1648,96718234826099057001693225),(1652,131954817966121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2366292 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6c2f782450b6d 0x126c24b895312fa 0x117404f809d012e 0xc448846508c6) (w 0x30c3b4896b0a52 0x215c06f89091242 0x45c38a435786ae 0x4dc09982230b4e)) (q (w 0x8440a844906fa 0x127c02081c31186 0x25c001889106ae 0x118c22e809f013a) (w 0x4ce06f890908ca 0x127c0e18b930a29 0x104c06f8909086a 0x27422e84630082))) (q (q (w 0xd5e2328097013e 0x10420985650a01 0x27c04e845d08c6 0x2f6c1ab8465012e) (w 0x1da44b58af701ca 0xc44883570186 0x23e449080df1212 0xf1c38a41338266)) (q (w 0xdcc44888c305ee 0x144448642f786da 0xdb61d084ee86af 0x1e943b680c3086a) (w 0x157c48e85c90caa 0x104c06f89091242 0xd5c40a83770082 0x27c04e845d08c6)))) (q (q (q (w 0x102061c465012e 0x27c04e8097062a 0x230c232846308ba 0x24241ab88150042) (w 0x30e061885701be 0xddc40a814505ed 0xc4488abd10ae 0xe3c12287e285ef)) (q (w 0xdcc40a88570e1a 0x242417b88c30042 0x30c001889101be 0x168401a829285ef) (w 0x37c1c782450fc6 0xa4e06180031122 0x101443a85ef0e21 0x1b5421f82ab16ce))) (q (q (w 0x289c3d287a30dae 0x22444908499092e 0x145218ac5cd0006 0x1f8c01a83c7032e) (w 0x224406f89090b42 0x3c32343578006 0x4cc2cc84270906 0x11c1ab824d01be)) (q (w 0xa4c42b8315123a 0x23e4001889105ee 0x185408a43578186 0x247402383570b36) (w 0xbdc1498857062a 0x10fa061c0c311f2 0x125c2e084071686 0xa4e06f89090932))))) (q (q (q (q (w 0xbde209843508a1 0x25c02084130999 0x118c22e809f013a 0x23e4020c18d08ca) (w 0x30c48a82130526 0x17f42dd89d6812f 0x247204ec9210a26 0x2454109809d012e)) (q (w 0x14a43df40978186 0x37c484849b092e 0xb74338409d9242 0x147400784cb0c9a) (w 0x127c51f84d30bde 0x10fc04e872f12d6 0x16e40c688f9080e 0x37c4848499092e))) (q (q (w 0x27e06189150266 0x170420386bd147d 0x125c02088f9001e 0x4cc06f89090932) (w 0x27e04f80c3122a 0x27c04e83670229 0x23e406f8909080e 0x10606189150082)) (q (w 0xc4d18aa31121 0x247428985bb0f22 0x30c48a80970082 0x25e12289bc8083) (w 0x276403802110d9 0x62456280011009 0x8dc26782c3030e 0x8408e810b0f2a)))) (q (q (q (w 0xa74057409f8226 0x84406581df0187 0x30bc28e82630002 0x133c38b89790cba) (w 0x37e010880b073e 0xc9441186fd0ca9 0x268c1b0881b0de2 0xb043d9820f053a)) (q (w 0x428e81890cba 0xf841f483c10372 0x202c11b839f01be 0xbb408e810b0f2a) (w 0x133c4028373013e 0x44c41280210226 0x204a04fcac50042 0x207c0738b4b00da))) (q (q (w 0x29ec5fc83cb0632 0x1ecc511837b04b2 0x37e1cf80210cb6 0xe7c32d80110f59) (w 0xc1402d84748023 0x1a743708b4b183e 0x186434585c31046 0x311415080b1103e)) (q (w 0xf141b0881b0de2 0xa745db80110782 0x1bb451189b90522 0x1ee43d982110e3a) (w 0x20141b9865b04c6 0x1ef4072839f01be 0x42c3ca880b046e 0x17bc0898021023a)))))) (q (q (q (q (q (w 0x844128041013e 0x272008c113013a 0x30a02dc113158a 0x64404fcb9b0196) (w 0x5cc00b849515a6 0x30e11b8bf11736 0x168c061848b002d 0x18d446985fd119a)) (q (w 0x42c08e8793046e 0x15540db40c38bde 0x61c0c28353069e 0xaf4160821104fe) (w 0x6c15340df8bde 0x6cc0d6819101cf 0x22c13f813d06c2 0x83c14e82a117e2))) (q (q (w 0x8dc06188d101be 0x213c085811d0f26 0x77c00040c38bde 0x30e06188c881bf) (w 0x61c161809f0581 0x2bc14e8332813f 0x9fc0c381df03da 0x7b4057829d0576)) (q (w 0x4743c9823703be 0x213a08ac1870216 0x37a08ac1150036 0x2b416082a101ce) (w 0x37c0c4800081bf 0x8dc0898bf104fe 0x37e085811d0f26 0x6c06f8619117d)))) (q (q (q (w 0xbc3ce40df909e 0x133c2e486550002 0x2e6c0b98190805f 0x22e00b8bf10116) (w 0x234c06f802f11a1 0x133c1b180c3022a 0x16c1a2884f0226 0x2740088793046e)) (q (w 0xbe085811d0226 0x1e9a02dc49307a1 0x171c42a40c39652 0x39e12f859e81bf) (w 0x16b412f8aab0865 0x4ce1b384be822b 0x1cf209ec0410d15 0x10435341738082))) (q (q (w 0x28602080a0830b 0x1a3a0c3c0410d51 0x1043a141898082 0x6b602087388323) (w 0x26d20dbc04108d1 0x1045c1420f8082 0x75602081d48523 0x181a01fc041007d)) (q (w 0x1042d542938082 0xa8602088e8853b 0x2d6215dc04112d1 0x10418542bd8082) (w 0x10602080ea8583 0x2b7a075c6230091 0xb0e35288fb011a 0x140c09b819902b5))))) (q (q (q (q (w 0x9ac161881906fa 0x23ec218826304ca 0x1ee438e86a5124a 0xe7c32e87b31346) (w 0x66415387ba8333 0x66649788950a3a 0x103a161c30507d1 0x181452442dd8e46)) (q (w 0xe940a1430b876a 0x904176827f07c2 0x103c39281728287 0xc9623b8610862b) (w 0x19d40fb81e30611 0xcce13282b28613 0xd3e492862309b1 0xc621a9c6150f75))) (q (q (w 0x1eea1abc6711766 0x2fe43d443db8c32 0x109e1c389cb078e 0x2252228c5fb1031) (w 0xda442d88190d22 0x196222ec37306ea 0x118e2fe874f0f66 0x11960f181f7015d)) (q (w 0x2a9a234c27f0c99 0xde402d4493876e 0x125612f8a5c80b7 0xdd442d89251032) (w 0x16ec5838c6f06c6 0x1ecc4d184979252 0xe7c1ed892d0cb6 0x2b0c4634499915e)))) (q (q (q (w 0x16c41d449b8932 0x1d3c3d98ae90756 0x126c109823d10b6 0x24b424c88c7115e) (w 0x1eea1edc92907b6 0x1621edc3db0c36 0xf6c497405986fa 0x23ec18f8aca87b7)) (q (w 0x12662c185c11952 0x1264494824b0959 0x1ecc4d18c6e8933 0x216c463839f0cb6) (w 0x126e496831f0646 0x194424482e5057d 0x22bc24c849b0c92 0xb96496892f07b6))) (q (q (w 0x19c427f81050155 0xafc0568a7305c6 0x19342448367041a 0xb942dc849b001e) (w 0x24b449783db115e 0x24a411e85b6815b 0x4162e485bb10b6 0xf2c187843b092d)) (q (w 0x216c11e837b04be 0x268c1ed810518de 0x2b41d5865b0f66 0xeea15fc8af125e) (w 0xde459a83d1135a 0xafe15f88c705c7 0x231c1cf845d1609 0x41449788af00b6))))))) (q (q (q (q (q (q (w 0xafc41d83db015a 0xb2c1f8405b8f76 0x2b60f181f70776 0x1bba15fc3ab0a49) (w 0x18bc05742e5878a 0xbb40f681df0c9a 0x6e410783e90a42 0x20640008bb9179a)) (q (w 0xdcc5db87e711ba 0xf6e28e88af073e 0x97c1c8831f050d 0x1eea143c23d06f6) (w 0x4441d2846906ce 0x17bc00783570a96 0x8fc265431f80b6 0x9941cc80aa847f))) (q (q (w 0xe841d28433015e 0x31843dd848b047e 0x122c2a4443b925a 0xf3422480008913) (w 0xe8424480cd047e 0xc14563843b124a 0x16dc2d1885b06e6 0x24b401d81050496)) (q (w 0xe7c02d85ef063e 0x11f2082c83b115e 0xbb42b8431f8496 0x15ac00783af0c92) (w 0x216a21dc18d06e6 0xc7c01d843b050e 0x16c2f7883b020a 0xc3618687ba820b)))) (q (q (q (w 0x41b381af03fd 0x1aac38e851d07b6 0x206426082e90f4e 0x11741cf8cd90f76) (w 0x24a42fb8609020a 0x3c1ab8ca910b6 0x22bc143830d11f6 0x16c2f788c70076)) (q (w 0x27c0cc808a8077 0x16dc157826b10b6 0xec12584e91572 0x22bc19a88c7020a) (w 0x24bc171805b0bde 0xfc406581fa8077 0xde406983cf135a 0x21e40ba8ad5118e))) (q (q (w 0x24b449485bb0076 0xccc236405b9032 0x1d02045c0d3079e 0x22c463409f8736) (w 0x206402d883b013e 0x24a42dd803b10f2 0x1054492405b925a 0x55a069c05b0197)) (q (w 0x44c1c4834d00d2 0x177c1e0873e80d3 0xdcc03d89250e32 0x1a641d806910b6) (w 0x216a082c5d90429 0x72c08281578726 0x16c06988c700d2 0x24b4494803b10f2))))) (q (q (q (q (w 0x34e2dd80be80b7 0xa341e085df1249 0x216c1b9807b0e32 0x21e406988190726) (w 0x24a2069c9290076 0x66c42d406980d2 0x21e41ba871900f6 0x16c442d41058076)) (q (w 0xa5c497407b80f6 0x32dc1e0807b0f66 0x34c0348819020a 0x21e446380b90736) (w 0x1a6494892d0076 0xfc41f981e30acd 0x1eca069c38500f7 0x88449782970e9e))) (q (q (w 0xec43c80d310b6 0x24b402d8069079e 0x2aa02dc8af1252 0x2972034c253085a) (w 0xea432d40d384a6 0x16cc09b85f4820b 0x216c40c81af96a6 0x7ee1b1837306ea)) (q (w 0x278a0ffc27310b5 0xa36200832d03e2 0x1882157c38700b6 0x216c1c88479190a) (w 0x3c494887908a2 0xca4228885a85c7 0x24a401d887905c6 0xabe157892f00b6)))) (q (q (q (w 0x2494293848d0c41 0x66c47d8819061a 0x24a42e18ca90b82 0xec15788c703f6) (w 0xdf406942e380b6 0x2f43738275124a 0x7ec0ab822105f2 0xb8c01d887900b6)) (q (w 0x24a415788c7125e 0x55e134819a81a7 0x20640ab85fb10b5 0xabc46381fb01a6) (w 0x21e4494805b125e 0x120c3b0405b8076 0x11c186859b0c8e 0x231a069c00f00b6))) (q (q (w 0xd4c069419b957a 0x120c32340d380b6 0x2fe413541fb8b36 0x27c457426b97b6) (w 0xa9441d8cd91032 0xdcc32a87a70e3a 0x24b42e4887905fa 0x84c2f7847c854b)) (q (w 0x1bb436a82750c7a 0x94c31187a70f46 0x9ec21884d90caa 0x172440c850f06ee) (w 0x3243d442af882a 0x9ec0f8806b08f6 0x142c2868401078e 0xa944638379055e)))))) (q (q (q (q (q (w 0x16c01d887905fa 0x1eea0f8c0d3125a 0xe3c157c5a1091a 0x216c171c2450b6e) (w 0xc820f8c05b03e2 0x109c463430d8752 0xbb436c42a5854a 0x17bc2028063087e)) (q (w 0xe242db85a10fc6 0xa9442d8245071e 0x23ec28785c70956 0x7c421689250826) (w 0x34c496805b0076 0x7c6171805a80c7 0xa9613d84d91249 0x20ec4638ccb1031))) (q (q (w 0x268c2048c6f05d2 0x19043c7879112f2 0x18142e482fd0956 0x9ae1bc826a85c7) (w 0xdf4089829b0269 0xdcc1da8c051032 0xbf4031808b118e 0x24bc17188fb0b92)) (q (w 0x34c49681f110b6 0x18f2045c03b10f2 0x10243da86d5069e 0x23ec13d808b1076) (w 0x1724497860505c6 0x21e40f8885b05fa 0x16c069892d0076 0x18f431182a48117)))) (q (q (q (w 0xef44c485c905fa 0x24b402d803b10f2 0x7c641d892f01a6 0x21e40f88605125d) (w 0x7c6069892d0076 0x9142db827b055d 0x7c602d81f110b6 0x2974111826300a5)) (q (w 0x16c224837d078e 0x21e2029c9250116 0x34c496803b19ba 0xdd40cd885a8537) (w 0x1ecc4d1865505d2 0xec43c83bd0536 0x24b42e3883b00b6 0x23ec029881901a6))) (q (q (w 0x187a029c92f03e2 0x9142db85a1091a 0x24b42dc85c910b6 0x216c31180e68337) (w 0x231c05c8199046a 0x22bc1d4819b04d6 0x24b443c8605066a 0x31bc42d4199925e)) (q (w 0x188c3d989a301ce 0x2e41da82350cb6 0x24b443c8605118e 0x16c069819b125e) (w 0x442d419b8076 0x66c0948ccb157a 0xec04580530332 0x243c01dc0d300b6))))) (q (q (q (q (w 0x16e1cf88ae80a7 0x22e22c848308ad 0x136a069c5c10d75 0x10a20ccc25f0796) (w 0x43c2e884e5024e 0x582009c0090026 0x3745ed419b83c2 0x269466a877a83c3)) (q (w 0x48c19f41f19406 0x6c4174235821e 0x206456b88028037 0x9ae1d78646848b) (w 0x49c14dc3af097d 0x96e12d804a854b 0x8b2157c4bd06d9 0x40612f81010cd6))) (q (q (w 0x1252071c10901c5 0x7cc0af422d8706 0x406116810082bf 0x2aaa116c0031055) (w 0x94c3cf42e384be 0xcb61be8b528643 0x57a10ec37d0439 0xd5417380af008a)) (q (w 0xbc61b982f082bf 0x88a1a7c1370b4d 0x24e21a9c37d0892 0xd561be811b0bba) (w 0xfda1abc4330155 0xe0e33a836d88ca 0x1d7a1b6c1c306d9 0x72c5574393822e)))) (q (q (q (w 0x2694091875e8737 0x272c1c98cc887b7 0xdf443d8a5d0416 0x21a404e837d068a) (w 0x57e1fd815e813b 0x21ea105c1171991 0xe4e1be811b0bba 0xdc434442790d2)) (q (w 0x13ba214c09d10f2 0x49c1d0842d8826 0x10a441480c510f6 0x21e4213880706ea) (w 0x109e4368885013a 0xdec4e983db086d 0x96e1b5825a87b7 0x21a404e839310f1))) (q (q (w 0xd8410988e68727 0xf04072812b0696 0x1bb4249841b029a 0x15c3d3871d0d32) (w 0xf6c42485cd18de 0x109c4398375110a 0x21a401b8829038a 0x201c436809d10f2)) (q (w 0x904227409d8726 0xf6e25e84de8727 0xdb204ec0030139 0x2b0c04e436d8ace) (w 0x78e0f1822e884f 0xfc20d5c1ab015d 0x109c01342db85b6 0xfcc0f183f0884f)))))))) (q (q (q (q (q (q (q (w 0x11414741e38cea 0xcc06e875e851f 0x17341bb8be287e3 0xb641f88bda8853) (w 0xf3c15b800310d2 0x9a1f8c427013a 0x9e04e83f106f2 0x18ea04bc0970b6d)) (q (w 0x2762f7859701d6 0x13943ec84a50695 0xfc60e0854c81d7 0x103c012801f029d) (w 0x9625e84e0803f 0xe1c08d806b0335 0x109e29889e08337 0x10ee131846706ad))) (q (q (w 0x1d60ad807502b9 0x206a0adc2451011 0x216a0aec819097a 0x91642e880517d2) (w 0x1dea21fc60b0209 0x5ae4d285ed02d6 0x5aa228c2730459 0x31f20b5c26913a6)) (q (w 0xc641ac44578a52 0x117662f882a88b3 0x2022191c323004d 0x11e644a84678042) (w 0x1eca1b6c3a506d9 0x14a432c416982d2 0x45412f806688fb 0x4562968bca80cf)))) (q (q (q (w 0x11e61fd812708f1 0x18f2244c51d0049 0xef4578448b8c0a 0xbfc4d3848a891b) (w 0x2eb400c44938b92 0xcfc28244958886 0xaac4d38660892f 0x8440f44998c0a)) (q (w 0x67e00b819e8937 0x24ca18fc31f004d 0x12762e187df0826 0x62c1dd80c1011d) (w 0x202408080e8811f 0x62e32a80c186ea 0x173444f83d31095 0x2824045449f8b8e))) (q (q (w 0x235c003878916ae 0x248c27d847b056a 0x16e41ee849f111e 0x1444404408b8316) (w 0x225424f8021111e 0x30432a83dd0116 0x131c035845a8117 0x1904166863a80d7)) (q (w 0xd1403c83468317 0xb3630b802680f3 0x209222dc0371005 0x30bc412449f873e) (w 0x20643ce8979093e 0x25e4368445b88b6 0x207c2e18804893f 0x2012252c4a901f2))))) (q (q (q (q (w 0x17042e6881f01ce 0x3c25284131026 0x2d1c40f44a59036 0x208c2dd86fd0b8e) (w 0x1e52252c81b094a 0x33c5558c2d003a 0x97c12d836b08b2 0x209200ec41306f6)) (q (w 0x2fac21a88030ae2 0x12ec20c803908a6 0x1bc403080910102 0x20245e8880d06c2) (w 0x72c5e440cf8006 0x114c5f584351006 0x20425d84190072 0x206c20980031012))) (q (q (w 0xf0418c809100c2 0xb842098399019e 0x20145e8880d060a 0xc404881b003a) (w 0xe640d84130156 0x206432a817708b5 0xf7c21a880b0782 0x129409d82b506c2)) (q (w 0x2f44406830505c2 0x202440d801d100a 0x254435c40818006 0xe41248027019f) (w 0x207c17084a50f2a 0x744028bd10862 0x20400188091036 0x2062fe88248073)))) (q (q (q (w 0x207c04084b90c79 0xb8413d8623060a 0x11ec13180ab101a 0x129415a8795028a) (w 0x206c00e88050826 0x18f20bbc0031012 0x188c3d186d50102 0xb8405583050caa)) (q (w 0x12940a28263101a 0x202400e88050826 0xb82040c81b0006 0x268c32a836305b2) (w 0x14a42fe86590f66 0x2043ca813b104a 0xc404801d094a 0x5dc21a84fb1032))) (q (q (w 0x65c17040819036 0x163c32a80e50426 0x288c4dc89a315ee 0x14a42fe86590f66) (w 0x1e543348c5a82ef 0x10c413d826309b2 0x206c2098081103e 0x18425d84548103)) (q (w 0xe9c334851b0de2 0x3420c82650826 0x20640bb843484b7 0x104c252802b09de) (w 0xc404881b003a 0x13ec0bb8062856b 0x2bc03084bb08a6 0xad41d085550cca)))))) (q (q (q (q (q (w 0x96c26c827b103e 0x1294412800d0832 0x202440d801d0826 0x2c01c82650006) (w 0x9ec20f400b8102 0x1094616401d849a 0x4455c881e8073 0x18f440180270bfa)) (q (w 0x25e436a867f0916 0x31bc182879d0f46 0x460e18825101a 0xe7c11f851d0d55) (w 0xde416f4061859e 0x1bc41e48061101a 0x13dc40588250122 0x129415788190022))) (q (q (w 0x20242d888051036 0x461cc86230006 0x1474405839f0d55 0x13ac3318825019a) (w 0xd8440682e10de2 0x1294008841d17a2 0xc40485b11036 0x2c7410d40118732)) (q (w 0x17f461340618d4a 0x2b0a031c63b0556 0x514040c7950492 0xc404837907da) (w 0x14a40ad41779036 0x9c30284090cb2 0x18c3c7897902ee 0x1844068379104a)))) (q (q (q (w 0x129431180110956 0x16c4402800b1026 0x202008c0031012 0xde40a2802707da) (w 0x12942558501061a 0x2c40986351036 0xc40485b1100a 0x14741d64061904a)) (q (w 0x133c031c6ab0e26 0x117c21085e48103 0xcec4f585bd07b6 0xe7c040881902ba) (w 0x1840e1880d05c2 0x19c44058091104a 0x12942d888050022 0x18d400188091036))) (q (q (w 0x101c0b440118016 0xe41c7881f15d2 0x20141bd825f1556 0x206c001880905e2) (w 0xc641e0800b1026 0x202c1e7880d073e 0x162455282108073 0x2ba44bd87ad0f1a)) (q (w 0x39c555881f084a 0xe7c1e0837b04be 0x19ac40583cf101a 0x202440d80391032) (w 0xbc440240398006 0x202c1e0839f0072 0x209400883cf101a 0xe612580268023))))) (q (q (q (q (w 0x10142f786050b46 0x58c3df897d103e 0x12ac00188090a52 0x15744d58bf680c3) (w 0xdc40185311016 0x12ac41280611032 0x204c008854b0742 0x206c00188090016)) (q (w 0xde40dc85c48017 0x444298880d1352 0x20242a583a10cda 0x208c007881b0006) (w 0x14c435540118016 0x9040ae840a80c3 0x4466182e100c2 0xf4c267800f094a))) (q (q (w 0xeac048800b1046 0x202401b88031016 0x63426c40118006 0x9041d0867080c3) (w 0x4464ad8c2e8103 0x1cfc0adc4c1004d 0xf0418c880b0122 0x25e408882410102)) (q (w 0x31bc3d3879d0e3a 0xf4c40284a5059e 0x206c0058823001e 0xd6a008c0111032) (w 0xacc33a809185b6 0x2034088c3cf06f2 0x208c00188090022 0x7ea005c8250016)))) (q (q (q (w 0x57602380118c2a 0x5a612f836b1859 0x5de1d7818d0611 0xf420fdc03b1129) (w 0xd44271421b870e 0x92e251834c847f 0x31ac4e989cb0031 0x20e4125425b8712)) (q (w 0x24b41bd89d3134a 0x227c12d88230042 0x2d52125c8d10006 0xdfc1e78c4706da) (w 0x1124264425b8386 0x92e097824a8557 0xad61d084350859 0x110c42283bd066d))) (q (q (w 0x23441bc8bf9068e 0x17ec4a242cf8042 0xb3e1258865059e 0x24da16dc44317b5) (w 0xb6c42281c7056a 0x52c0a48057120a 0x51409582cf0d7e 0x92c432837705b2)) (q (w 0x1e1c01088d106f2 0xfba0a5c02111a2 0x2450080e1011e 0x99424a844308da) (w 0xf3c16c8bd1028a 0x23440a5802706f2 0x2f7a047c92d0042 0x241416c82b50256))))))) (q (q (q (q (q (q (w 0x3dc29a80b3126e 0xddc3ce808f108a 0x9c6128703128a 0x8446883790296) (w 0x19541258865125a 0x52c0138c250e06 0x92c432837706f2 0x23e496802111a2)) (q (w 0x25320a5c051181d 0x144449b408f811e 0x5e45018018856b 0x33a200cc38717ea) (w 0x92c4328179856a 0xb3e55c8026856b 0x76a16cc1130d9d 0x1b4c64042db86e6))) (q (q (w 0x92c43282b518de 0x22215ac94d1046 0x105449b40898a52 0x226044879c85bf) (w 0x2344178c2df1045 0x5e463742b5856a 0x23420bcc24b10ca 0x24da0bcc17905be)) (q (w 0x23444bc82d906a6 0x208c0bc879d05e2 0x57a0bcc2b5129a 0x57e2ef8a5d065a) (w 0x23e496808f02f1 0x9a0bcc23d004d 0x8dc013423d8492 0x92630c8026846f)))) (q (q (q (w 0x9a15ac61b004d 0xa8c14f420d841a 0x9461518250853f 0x9a16cc31b004d) (w 0xa8c30f4087810e 0xae615c802685bf 0x9a041c083004d 0x9fc01342f1940e)) (q (w 0xc2615187e084ff 0x3002186c3bb004d 0x3094013431b8546 0xcc6151833086a3) (w 0x9a11cc239004d 0x2b14013436d8ade 0xe9e3ae8026871f 0x25ca0c1c2a30305))) (q (q (w 0x161401343ad8546 0xf2624780268777 0x9a1e8c4e9004d 0x3b401343df8a6e) (w 0x6a60d4802681db 0x2e2187c30f004d 0xbec01340b98546 0x55e151815685f7)) (q (w 0x9a0a1c143004d 0x7c40134287850e 0xa8e234802683e3 0x9a02cc059004d) (w 0x1b2401340ad815a 0x86e10d80268833 0xefa00cc019004d 0x8dc2e94027875a))))) (q (q (q (q (w 0xefe1cf8c48875b 0xbe3e4802f105d 0x1e5220fc49b1199 0x5400684218052) (w 0x107e20f8928884b 0x135a1cac0210729 0xd421540ef81de 0x5c212403589ba)) (q (w 0x10ae1258864884b 0x10b6409802111f5 0x110e4128021125d 0x40a07fc60b01fd) (w 0x541a14103876a 0x5c225844d001a 0x6342278049190a 0x57a1a1c00f0cea))) (q (q (w 0xdf4064415f86fa 0x8408088028193 0x113608088268897 0x75602187f903a9) (w 0x3c41a80611079 0x10e42ef8432889f 0xa0c1e084a9089e 0x28cc3d3871d07a2)) (q (w 0xa0e0108803108e 0xe841e08a3d0991 0x113e12080810892 0xe9412483670545) (w 0x90400786711022 0x113c242881088a7 0x32041208143107a 0x8440187a70e3a)))) (q (q (q (w 0x21042e180bd001e 0x2114001882b0506 0x47c4238a330f3a 0x20d20a1c82f108e) (w 0x211c29483430166 0x50c3ce88450646 0x2754423832f1466 0x2ce2e18a330f3a)) (q (w 0xe1c0dc80411005 0x20c43e081e307ea 0x25ac3d38699108e 0x28cc3ce897913aa) (w 0xfd2020c6750b86 0x19d4020883502ee 0x10405e83228083 0x211c2e18a330f3a))) (q (q (w 0x2f633a83f88083 0x10405e81f70595 0xc41588450166 0x57440840418286) (w 0x104420800f0cea 0x200a020c8450286 0xdcc1bb882f051a 0x106422804106c6)) (q (w 0x3c33a8c851021 0x10441383910652 0x112c41740b3908a 0x10602088270166) (w 0x1044bc82971059 0x2ce519879d108e 0x11f405ec5fd062d 0x25e405980031056)))))) (q (q (q (q (q (w 0x211c0208a330f3a 0xc05e882a8287 0x2f642380410166 0x5760e181f50435) (w 0x209c00083790159 0x5740e184cf08a2 0xc41580b30286 0x25e405e86590a3a)) (q (w 0x2b64238a330f3a 0x33845db83c50311 0xdf409a88270162 0x17bc0c88841012e) (w 0x2f4c31280db15d2 0x20c43e0839f15fe 0xc41588470082 0x1e744bc87a70e3a))) (q (q (w 0x8440180b31466 0x25e41680ad105e 0xc41584151079 0x20bc1b9844c815b) (w 0x209a056c097015a 0x841bb882f04b6 0x10431a80ad1006 0x11444134041812e)) (q (w 0x2b4401839506ee 0x20b404b88470082 0x1040b5883a8083 0x48c014878c812f) (w 0xd1c014c11b021e 0x20bc020883b04c6 0x28cc01187a6815b 0xd62011c2f906e6)))) (q (q (q (w 0xc2401183c1015a 0x8e04b8827105e 0x25e51c8a11041d 0x1f041e083c508a6) (w 0x11fc3d3871d176e 0x1e744bc865d15fe 0x2b641883731466 0x1c741728a3914c5)) (q (w 0x197457f847f0f4e 0x2c6519879d12f2 0xf5c18c83b90545 0xc0c05884530482) (w 0x210452780ad07c2 0x1c745db83d1001e 0x25e457f85ef0f4e 0x2b61b98a330f3a))) (q (q (w 0x10441d802303e1 0x179c207858c8047 0x8c42a7884108c2 0x15c02788350962) (w 0x1b843c5874508ea 0xa4c05081850e46 0x200c5668bcd053a 0xf845db83c506fa)) (q (w 0x10441d87c10586 0x27543d386ed0e3a 0x28cc3d186d50f3a 0x13e18285c906c6) (w 0x20b402783bf108d 0x13e422882f0046 0x13c050c37b104d 0x170c052404f8046))))) (q (q (q (q (w 0x74441a82311082 0xd2c401821309a2 0xbe4423810306fa 0x1bb438e837b104e) (w 0x28cc3ce89d50f4e 0x20bc014802306c6 0x2b2052c0411076 0x20bc056c82d023e)) (q (w 0x28442380a5009e 0x2b442340a18046 0x8c417837b104e 0x16d442040a5809e) (w 0x211c57f860b04c6 0x1e744bc882f105a 0x13c01183631466 0x12b2011c0a50142))) (q (q (w 0x8c116404f859a 0x25402a84748047 0x256255844480ab 0x66a050c7270051) (w 0x43c43b40a5814e 0x532020c0411076 0x1045ed40a7834a 0x8c001882b028a)) (q (w 0x1b5c475809c8047 0x10143d186d50f4a 0x2761d5865a8083 0x10aa056c3ab0cb9) (w 0x95a058c5bb001e 0x7642fc8bfd0682 0x1e7437689d502ca 0x195430082210f4e)))) (q (q (q (w 0x2f609480228167 0x8a081c4ab0931 0x7a4011411f83de 0x3fe11480fe8253) (w 0x21720a1c3af0725 0x219c4ab83c10102 0x12fc01a81608103 0xfec0f980c700d6)) (q (w 0x2041b182e1026a 0xbb421f87b90e3a 0x9040588143109a 0x10ac42a83af10ce) (w 0x160c2dc85bb0b82 0x169c3b2403587b2 0x206083815300d7 0x204058c22310b9))) (q (q (w 0xf64170836300be 0xb841b1813501d2 0x4dc42e405f87b2 0x2c2040c7650b4e) (w 0x17c07e8081022e 0x3a41ec82e106c6 0x129c333864e80bf 0xe6c2b182ed0856)) (q (w 0x1edc38e876d07ca 0xe7443387c90f72 0x30c41e0841d109a 0x216c0e5852b10aa) (w 0x112452e85031522 0xf64170836309fa 0x17aa040c85d00be 0x10aa058c213152a))))))))) (q (q (q (q (q (q (q (q (w 0x17042e388610952 0x55403540c790aa 0xd8c1e38cc9020e 0x17c1ec82e101d2) (w 0x1a6c15483e480d7 0x1d5c3a9871d12da 0x218420389530e66 0x31c426839d00d6)) (q (w 0x72c29588550782 0x11242818a91048a 0xdd41b1808110ba 0x17c07483d905c2) (w 0x1ae66c802280bf 0x3a41ec82e100be 0x20620a885c80bf 0x1d2063c5e910b9))) (q (q (w 0x29420040758262 0x216c01b8022814b 0x20141b18021018a 0x3161d48c2e806f) (w 0x219c01b8379109d 0x3a60908022806f 0x234207ec01b109d 0x2302090c2f90636)) (q (w 0x8442d4135885a 0xc4254143909e 0x54e1298b3a828b 0x6aa0aac3531191) (w 0x5761ac835b04ca 0x22520b0c3af0c9d 0x193207ac0f701ea 0x110c4694165881a)))) (q (q (q (w 0x5de04781a282d7 0x942052c5090149 0x333401141858246 0x64611d89f08313) (w 0x2a620682e70151 0x8a0cdc39f185d 0x10544994195832a 0x2d920d2c0031136)) (q (w 0x4ac2b0814d094e 0xac20984230a96 0x16420d5c4fb031a 0xfa0ecc47308ee) (w 0x15c545814d01aa 0x9bc52f834a807f 0xa1c65440d58426 0x3941d341e38caa))) (q (q (w 0x2f3405a885b029e 0x293c51c8c75041e 0x1c7434c8979159a 0xf0c0f187a70f3a) (w 0x74446e87e7078a 0x22541ba81fb0482 0x2d61cf89290006 0xf8c38c89a303c5)) (q (w 0x22541ba839f016a 0xc0fd824103a2 0x25e457440b5915e 0x78e10f8717029f) (w 0x5dc457839f160d 0x24bc1ba8929016a 0x7a60808818816b 0x25e5db82e5012d))))) (q (q (q (q (w 0x2d440c8059121d 0x2d60ab81e880b3 0x16405a837503d1 0xdcc0ed892e816b) (w 0x16449480b510b6 0xd6c131895480b3 0x18c1be83c706b2 0x216c1b98003112a)) (q (w 0x24bc02d85c701ce 0x5dc331866700b2 0x93a02dc0530482 0x1bb4073885b06e6) (w 0x2bfc05c82130f72 0x17bc15a85a104a6 0x9ec24084170146 0x9040bb805b11f6))) (q (q (w 0x16449787bb115e 0x16e1ec80530cc6 0xdcc35285cd0405 0x192c176827d10b6) (w 0x166c47d82130906 0x1ac430a82530b3a 0x16c28085b5008e 0xf6402987bb0cc6)) (q (w 0xda4060405380b2 0x25e436e8c2e80b3 0x14c001808b0f3a 0xa8a031c8a100b7) (w 0xc03140a3894e 0xde404882b280c7 0x2d628b89068123 0x109205cc0210015)))) (q (q (q (w 0x181448340e7856a 0x55e31f863d0956 0xd5a03ac10900e9 0x8d43ec41098462) (w 0x7be1b1807883d3 0x17a029c053118d 0x92c65a405f86e6 0x7ce1bb84d083e3)) (q (w 0xd20ccc37b0331 0xff418a40358b86 0x2562e3809483ef 0x19a101c3750455) (w 0xbf424940678202 0x2600480748437 0x35203ac3bd0bc5 0x75414840d584da))) (q (q (w 0x5be0b7802283ab 0x8a10fc5410045 0x42c01141138226 0x79e0f380228217) (w 0x8a0f2c1e50045 0x47401141eb83d6 0x21e0438022823b 0x8a041c0830045)) (q (w 0xa9c01141dd83ba 0x7b60f680228453 0x8a0efc1df0045 0x64c011418f831e) (w 0x5c60ba81708047 0x7f20c9c17509f1 0x5d40fc41fd82ea 0x5d60ba850683f3)))))) (q (q (q (q (q (w 0x8ae1f5800f0c99 0x132406681df015d 0x8d61de82d2845b 0x47608e810b0f25) (w 0x19c2068c08301a1 0x63413542458c46 0x12f41d084f0849f 0x1704646865484a3)) (q (w 0x95e46684070bfa 0xd3417082e30361 0x1a5c5a580e506a6 0x232403288890eee) (w 0x101c12b83630006 0x2222032c8cd02c6 0x1220b1c00303de 0x44c0aa41ef833e))) (q (q (w 0x95e21288be82ab 0x96e40f83751199 0x3400b8015047d 0x1cca006c1c90236) (w 0x5600181fb080e 0x95a11fc00f03dd 0x13bc2248671079e 0x3c086819f0742)) (q (w 0xa2086c2410922 0x6520cfc34713a6 0x7c2c9426b8062 0x3a408f84e0803f) (w 0x9f63ef8afc84db 0x652141c12b095d 0x13942708031096e 0x7de23981f6850f)))) (q (q (q (w 0xa462e4825f10cd 0x16e4148804b1271 0x24e2148c5c7120e 0x1952149c3cf0bbe) (w 0x22b41a6429d80be 0x25412382e8854f 0x29a432a409580ae 0x44c1a640f381e6)) (q (w 0xaa61d083dc848f 0x3a420f42c38ce2 0x272c3b742cb8226 0x107c1be82fb046e) (w 0xd3c49942d387b2 0xb4c1a681070ede 0xf6420f837d05f6 0xdf42ee8932820f))) (q (q (w 0xb8e08382d38236 0x29b435580e50911 0xabc128849d0256 0x714140893305cf) (w 0x17c0838947076e 0xc26171881f10c2 0x596057827f02c9 0x145c0b781ed128a)) (q (w 0x24041438023032a 0x49c01887d90906 0x47c13684e50026 0x1084109881f10c2) (w 0xb2c178834b047a 0xb8c083830907b2 0xe7c5dc803e8027 0x7cc45a82f30606))))) (q (q (q (q (w 0x1e9c38e86990dda 0x218402f890105d2 0x24ca143c81f03a2 0x84c4a3828709f6) (w 0xc241ec82cb0696 0x4e1718013020e 0x4c27180071899 0xf64165834b047a)) (q (w 0xc3a009c1070612 0x59c554423d8796 0x29ec09583c1028e 0x8f4142804d06ba) (w 0x207c12d8259038a 0x25ec072811b0052 0x41c1ec88b506f6 0xd2a026c01302f2))) (q (q (w 0x4c0bc804d0596 0xf540ae401387b2 0x112026c1e5015e 0xdf43cf80c904ca) (w 0xf641658cc8820f 0x90c119876e828f 0x59e012893282bb 0xdec12f8aab1265)) (q (w 0xf64165897b02ba 0x9f458589328467 0xb2c0b3837103a2 0xf640a3881f083e) (w 0x4c1da823310c2 0x87c29c4167928e 0xf640a3841f02ce 0x59e1408946828f)))) (q (q (q (w 0x51c0b382d3103d 0x5c60d981708467 0x6ce119833b0a71 0x4c4071817106b5) (w 0x96c08d851902ba 0x51c1ec836300be 0x6cc16a893281c7 0xbac205853882bb)) (q (w 0xfa41808167128a 0x4ac0a486c10e32 0x5260e283b309e2 0x3940a481670979) (w 0x57440f80e30026 0x59c01240e3828e 0x57440f81b301c6 0x59c1d040e3828e))) (q (q (w 0x57440f814701c6 0x140c13e40e39266 0x45c1a982230396 0x218401382630ede) (w 0xecc499810114ba 0x107c1be8013028e 0x107a009c3d901c6 0x17c07183d90202)) (q (w 0xf3c46640138026 0x4c46680910026 0x2461e78090804f 0x8fa071c5b110c1) (w 0x233208bc00f190a 0x21820a3c01317b6 0x19d41e785b10e06 0x9c00988cd0caa))))))) (q (q (q (q (q (q (w 0xadc06e876e8293 0x51c01983cf06b6 0x522019c013119a 0xddc07140dd94d6) (w 0x4ac61e81c701ba 0x23341e7835b01ca 0xf3c15982630026 0xcc1a48013119a)) (q (w 0x4c46680270386 0x1394093826a804f 0xce074826d023e 0x9a06ec3b10c99) (w 0x9e00988cd06f2 0x233401381a5103d 0x73c0ea40138026 0x9e3b686d7155e))) (q (q (w 0x4e00980031135 0x38e16c837f07dd 0x94208bc1c3022d 0x5544444147826e) (w 0x323463741498006 0xc2e1888f080e 0x31ba0aec0130bfa 0x17f42e18a9d12c2)) (q (w 0x1d3c3d98aff1152 0x84c28c41678bfa 0x574089816702e3 0xe843aa415d8026) (w 0x10e4001816787ba 0x5dc0ae81a587f6 0x13b20d9c149099e 0x2bfc32084a70132)))) (q (q (q (w 0x1d3c28e87b30f22 0x17f418285c308c6 0xfec0d9811302e2 0x524094817702ba) (w 0x2bfa04cc013099e 0x223c4438407058a 0x221a0aec0731512 0x6ce3ce897915fe)) (q (w 0x57411281cb98de 0x31ba0aec0130b86 0x223c0eac4070ee2 0xaaa112c5c30006) (w 0x134c28e83dd0742 0x162c637879d12d6 0x170c094815d044a 0x23f20aec2410026))) (q (q (w 0x170c0ea422586a6 0x5740898013044a 0x5760ae811302e2 0x103402280d1015d) (w 0x4341d2827f0546 0xfec1d784bf000a 0x4a404c824102ba 0x3c40ac40058292)) (q (w 0x214405b884b0672 0x17dc0b9806b0f8a 0x275424f852301a6 0x1e9c3ce899912d6) (w 0x21542e084070caa 0x1442881490026 0xd3408385ea808b 0x514089837d065a))))) (q (q (q (q (w 0x1600280450252 0x9b4022c14707b9 0x1402980998392 0x2de4bc8138800b) (w 0xd432a80d18f3a 0x160098149000a 0x1e744ea817111c5 0x4c2e18907053a)) (q (w 0x57c49c40358226 0x1446988a1006a 0x219c04c80530006 0x3ac0b24005800a) (w 0x2662e18bc6806b 0xbe451802f0695 0x1e744bc80990426 0x26644485c30caa))) (q (q (w 0xd2c20282130639 0x14c08f80e909ca 0x234400188890132 0x22fa04cc0130b86) (w 0x2bc20682a30492 0xa941d781df03da 0x95a069c11f0482 0x9941b040eb8452)) (q (w 0x38405780f187aa 0x21c178879302de 0x21e0ca818f0106 0x23241d083d50ce1) (w 0x77c0f680af0253 0x2a8400780e5010e 0x170c0758241080e 0x12fc21a88c8810f)))) (q (q (q (w 0x23041d780eb0482 0x6343274139810e 0x7b413f80af081a 0x23041d7813903be) (w 0x5a043c241010e 0x10ec1d084cb06ce 0xd2c08e8241001e 0x21e043821301d6)) (q (w 0x7b4057840d0251 0x21e120808703be 0xf340ef81ed0069 0x13840698033006b) (w 0x21c029811f01d2 0x26412080031112 0x21e002801311a6 0x170c0d185fd0395))) (q (q (w 0x38407840998006 0xc41d680af0046 0xd2c09381df03da 0x3a4270803309ca) (w 0x2e4029811f0132 0x8e0098005010e 0xd2c09382130169 0x253445080e909c2)) (q (w 0xc0058053023e 0x1404380b90046 0xcc09380348047 0x90408f80e909c2) (w 0x12f409f835c8067 0x63c0ca803109ce 0x9440da4031823e 0x94c07287ab0256)))))) (q (q (q (q (q (w 0x94c01888090852 0x31bc3d386ed0852 0x223c00985c31012 0xc608f8241054a) (w 0x18242c582a10889 0x2f3457f8bb71772 0x15c01880730f0a 0x14c08f82a5111e)) (q (w 0x1c743e682410c6a 0x1b5c3ce89790f4e 0xc4048c6f0f4a 0xc600985c30172) (w 0xf042f780dd0ce1 0x1cc44383e315fe 0x7b413f80af081a 0x90401881b903be))) (q (q (w 0x1e744bc87a70e3a 0x4c2e1800318de 0x8c019838d00e2 0x1404380b900a6) (w 0x1e44059848a8047 0x23442e182210e9e 0x1d2425a40318242 0x10bc0a584450e56)) (q (w 0x2d3429986ed0dae 0x164400a87790eee 0x170c1108057080e 0x136446440338c16) (w 0x3c01988c1031a 0xce120863500a6 0x222407480251191 0xcc08f8003006b)))) (q (q (q (w 0x4c011880d0062 0x223a018c8d3000a 0xce00181a30a2e 0x228407480251271) (w 0xc0108053023e 0x8c01882db0016 0x2172011c0050026 0x212c08f80e9004a)) (q (w 0x8c40280030286 0x5541704005800a 0x8e0028c9f00be 0x213a018c3fb0535) (w 0x16002802300be 0x297411182630231 0x14d407b803c8047 0x21e1898012807b))) (q (q (w 0x130c066844718c1 0xe8415784bd07b6 0x2344043851d1192 0xd7c406803d00a6) (w 0x95a04cc013000a 0xe9413f822b0492 0x2d60ad82568167 0xe8425e840b04ad)) (q (w 0x14c04c88c9019b 0x141af880d007a 0xac46040998026 0x9409580e50f56) (w 0x147446483a104a2 0x26412088d1010e 0xd7c406803d00a6 0xae4698013000a))))) (q (q (q (q (w 0xb8446484490045 0x8e0d3802b06c6 0x1aaa015c3d7015d 0xf61db85350b86) (w 0xc2043c3650181 0x43417685ff0372 0x634127864f0bde 0x12018c3af001e)) (q (w 0x4c0298023007a 0xe842248216807b 0x8c1b9803d1272 0x8c02980210016) (w 0x3619d800c807b 0x83a04cc0450079 0x6fc04c40c1976e 0xcec2734099807a))) (q (q (w 0x1e0938425000e 0xf541eb80b5015d 0x2c1db81e2816b 0xb9c49b40d38026) (w 0x3860e283b701bb 0xcec099815b03f1 0x19c421283a50166 0x26401e8023000a)) (q (w 0x2c070800f016a 0xf404c837301a6 0x2a059c0050046 0x4c059809b038a) (w 0x26e00280230132 0x90441181c501b9 0x141db80d30136 0x8c01e809906e6)))) (q (q (q (w 0x22ec1ce87128137 0x33449c40b3838a 0xf400280b3129a 0x26404d800b0046) (w 0x904059894c807b 0x2c0118005007a 0x2c1a011c0990136 0x2661db803d80be)) (q (w 0x1aaa018c03110a9 0x1704018409b80be 0x17c04c842b0136 0xc629a83b70026) (w 0xc412080990855 0x51c42e40318026 0x213c002803100a6 0xc601188670046))) (q (q (w 0xf421580cd10b9 0xc440281430026 0x8c4278005076e 0x904583842a8063) (w 0x17c00983b70062 0x219c011884f000a 0x3c1dd40058046 0x3dc57786588047)) (q (w 0x12018c5fd0a6a 0x584460403d9426 0x9042dc85c1001e 0x26e1c781a68133) (w 0x8a445f40b3800a 0x1e744bc8182816b 0x16ec05980d38caa 0xf5419840dd8026)))))))) (q (q (q (q (q (q (w 0x6c41b5825f0b62 0x23241d0843509ea 0x3741b1836f1112 0x1431a80651182) (w 0x234c01e880d0166 0x13ac1ea822c81bb 0x16c4007851d0b5e 0x54444825f0b66)) (q (w 0xe8430585c10006 0x10d405a84c2802b 0xe8400a88c1075e 0x2cc00280131192) (w 0x14c06e88d111a6 0x2d61eb8310802b 0x2d46238169015d 0xd8c1b788890362))) (q (q (w 0xe8421a84f501a6 0x16ec03288c11192 0x234c00a82410496 0x14c05980050026) (w 0x19c200ac03d101a 0x12f411683d50732 0x5408f88c90742 0x47c4af803481a7)) (q (w 0x234c12585bb02c6 0x4c00a80d30482 0x6c200ac0b3000a 0x230421a825d09ea) (w 0x2d4195809900ea 0xc446888c90742 0x203407f888906f6 0x14009805311a6)))) (q (q (q (w 0x5600a803d0166 0x140d3837b00f1 0x27cc32d4015802a 0xed430585c1080e) (w 0xf6080800a806b 0x1400a80530042 0x46c00684e080f3 0x11403c800d8392)) (q (w 0x67a04cc00b00f2 0x6cc04540b386f6 0x92c1208022816b 0xe3c05a85ef0bfa) (w 0x540018013000a 0x4c068808a8047 0x34601180150006 0x255c069c3c10b61))) (q (q (w 0x4c18080b70e2e 0x3a400340b786ea 0x1c21980f8800f 0x3a401280b70496) (w 0x1408f802301a2 0x2640a08079002a 0x22c0a7879c800f 0x225a011c3b70006)) (q (w 0x8c1258241019a 0x2c1a011c0030282 0x25ea012c3b706ea 0x3340a081790142) (w 0x8c012824b0482 0x34c03b40258282 0x714012860b0046 0x1e40028007076e))))) (q (q (q (q (w 0x5404c83750026 0x1c05988a0800f 0x1e400a80050006 0x70c0fa8b50800b) (w 0x18f41d28244800f 0xfd200ac2ed061a 0x1c0024023817a 0x14d416340078016)) (q (w 0x52012c3770b86 0x27402e40158386 0x25e436a80150046 0x24432a879d0f46) (w 0x140e185fd079e 0x1c1bb80130b86 0x70c04882a8800f 0x3c44f4015800a))) (q (q (w 0xf3c33880910006 0x1c00a80050386 0x560488144800f 0x1e00380050386) (w 0x1ecc0828091110d 0x182c0e180030e9e 0xde416140238442 0x10cc05582650706)) (q (w 0x8bc08b800f031a 0x70c1d283a1126e 0x4c00283cf0046 0x1074157405d800e) (w 0xc44f808f0566 0xf3c3388023126e 0x174338800f0386 0x1c00281c3079e)))) (q (q (q (w 0x140e180150026 0x70c0488070800f 0x1ea003c007000a 0x70c00383cf06fe) (w 0x16ec0f84005800a 0x2fdc45140078026 0x5632a879d12f2 0x170c00288d301fa)) (q (w 0x872011c84f0026 0x232407281370a06 0x80451188c115ee 0x228c3e483ab0f66) (w 0x234c4068023193e 0x1400980fd109e 0x41c4db402380a6 0xbec089834d046e))) (q (q (w 0x101c4548c81076e 0xb6c1be832d0112 0x19543ce89790336 0x66c40580630b86) (w 0x170c32a879d12f2 0x22b4190827480bb 0x91a03cc37d0426 0xc1445d807917da)) (q (w 0x19543d386ed02ee 0x1e6031816b06fa 0x22b406481530f3d 0x1bb4394837d0426) (w 0x1ee2e186550f4e 0xd641e0896307c1 0xbe4110827504a6 0x1740b5837d00f6)))))) (q (q (q (q (q (w 0x19543d3871d0dda 0x1400980630b86 0xa3a02ec02300a6 0x16e400385df0152) (w 0x215450286b710ba 0xcb434d83b5006a 0x219c402806306fa 0x14c002801300ba)) (q (w 0xd6011805f0046 0x1760f283b70d55 0x1744ef81511991 0x66c405852906fa) (w 0x170c32a879d12f2 0x1202ec05300b6 0xdf4026406380c6 0x82414c832480f7))) (q (q (w 0x1cc4129821917fa 0x1dcc0c383590d06 0x158c5638bb70782 0x3bc60f87f5037a) (w 0x1ec295839d17e6 0x6e403c86351176 0xcb41be88f50ffe 0x1e9c38e879b02d6)) (q (w 0x1db43ce89d512d6 0x170c02986550f4a 0x1e410a804c80f3 0x170c32a87a70e3a) (w 0x5ac031837d065a 0x6e4002801300ba 0x8c02f8023006a 0x219c02d80048047)))) (q (q (q (w 0xed40638076809b 0x13402f869b0c16 0x8c4278867100a 0x8e00980350372) (w 0xdf408d85dd1191 0xd6011880d034e 0x1a9444b85a9111d 0x2edc172820e809b)) (q (w 0x28445278c751472 0x1c744bc8073110e 0x1f3402687a70f3a 0x1400980031116) (w 0xd401182b1010e 0xd40df8022806b 0x6fc03840358016 0xd60118035104a))) (q (q (w 0xd440281bf028a 0xb8400a40238046 0x50400280fd0b86 0x163200ac0130046) (w 0xab42b182ef03ee 0x31d45dc80c0806b 0x221c5e68a39149e 0x1c74001888b00e6)) (q (w 0x1a645f0879d12f2 0x7442e186550f4e 0xa24272405d86e2 0xf8c0d0851d0cae) (w 0x4ac1b083c1007e 0x53412982c90606 0x74402b842903e6 0x1e9c37686990e3a))))) (w 0x1e943b6879d13aa 0x4c2e183710caa 0x1fc34b0426 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990908476992716841),(1,53),(2,1867872),(3,16107995241),(4,65289853472986467522519187),(5,1245208),(6,117110136316000),(7,1974511),(8,9445818464106941554893),(9,1867876),(10,8412580081107376537641),(11,1671331),(12,8855306449624738168876),(13,864744459064385564),(14,125907571744901),(15,3969973697811069928602119893468089451668570137),(16,5704785945),(17,125357211844632),(18,37783101282028114428534809),(19,4783663668833422539379128173507769517903912966),(20,959366237305086017),(21,12819218576),(22,7933059319581679755410),(23,940892464974690524870648266796),(24,4612194980716322463769),(25,72542928685190904109367321),(26,34714633898392626761129963253317615254941494149124),(27,6826110551174266232872),(28,125906229436460),(29,140751716917332),(30,1384472),(31,37887318481294709272315110503240507417),(32,933478426925484951067494580297),(33,39035750039568),(34,117110069207136),(35,16175145189),(36,15973810374),(37,127557778874534),(38,113646886167482592620085289),(39,132506520420396),(41,14228652116),(42,732949363141938358878554365969),(44,12080128057),(45,954862085438447681),(46,54406274023593633290461209),(47,11274821689),(48,132507124818121),(50,68915855830770248959205440),(51,125907504660649),(52,15972491303),(53,12147957788),(56,1474684),(57,12080128061),(58,37782769240634789804220445),(62,96718677692073662367473689),(64,869294245160362024),(65,79724055724060),(66,9445818464106740031689),(69,206720266149940),(70,96718234970215894344867865),(71,131955623895152),(72,17181450421),(73,6678387946808316567608),(74,4169401049958951755801),(75,34714232175999506906035460748796404158150834724870),(77,105564458188844),(78,1711436585125765149),(79,34155991763765507714818073),(81,77380144857966259475193900),(82,959377234502000793),(83,84628312506617220443611144),(86,1711436584052023325),(87,11678236816),(88,881468017952611449697467146280),(90,810716659651715124),(92,10201243713),(93,828761847036739624),(94,106113677393948),(95,4169432570756753235993),(97,7646924037218867282326548518215688),(98,14020088499304699224109),(101,954869236022583380),(103,4169432590548700864553),(105,12148088895),(106,84631485315077649299931161),(109,1711436585461702716),(111,900812292034994216),(113,869299193029853228),(115,1067479015969267756),(116,117110136283164),(118,129757741391916),(121,31434137529981792866738181),(122,954862078995406869),(126,864783493941952540),(128,1384601),(129,2535581006340987691637493727600681),(132,71939535839743625263366240),(133,99515802738716),(136,16174817461),(137,99516071190556),(138,1711436585461620813),(143,121510329843740),(146,98960409075741),(151,1581225),(154,954873085051469896),(158,1783450743219552262),(161,954868685393428505),(171,911184319374480227582974754861),(177,117110873784377),(179,7969804171894535553076),(181,116561118691452),(182,10404391531424638001170),(183,87421577486364),(185,1783483732595408962),(186,121509725872157),(187,16107864176),(190,3837215534296473141280),(191,37782658519631352958394409),(192,129757741752521),(194,564565039892505934498391826477),(195,1765436344710070278),(196,117110941851676),(197,13577312604388730732591),(200,8560320691627378516131),(201,121510262743069),(202,990879888884989980),(203,106115020128404),(204,132503299235976),(207,959367887847759937),(208,1585320401322631191),(209,16107602032),(210,110512999440480),(212,959372835649060904),(213,58491711485977407433062046957656342553),(214,1751958535203815490),(215,1085468677414133913),(218,963871486468358293),(219,1824016129241743426),(222,11806208973589243486237),(223,14295670937),(225,17248559200),(230,1085495068914786509),(233,1715933587213492265),(236,13134550210373220933668),(237,563005482516979753),(238,106113677910044),(240,106115020021907),(243,106113677860892),(244,1067470223433965730),(245,106113677795356),(247,15973810380),(249,10920801280799883427865),(253,140751716122676),(254,864779649342513181),(255,954869236022018088),(257,4612194978515957162009),(258,111225344855154133039439913),(259,12953518249),(261,12147957893),(262,1062946280760770604),(263,262470491963644309505084358662),(269,37783101322564359634100253),(271,121510330736668),(276,121509792972828),(280,1031441426146566240),(282,4612122914323507159065),(284,1031441426414854188),(287,16175136972),(288,17248952416),(291,828761848245592092),(292,132507057627180),(293,16107511920),(298,117110136447109),(299,13691781272),(303,1384615),(304,4612100389729307394089),(305,1368227),(306,1433767),(307,13909313446075121041416),(312,1031423831544315944),(313,12953493673),(315,114912724066400),(317,15638241481),(320,563003284097572889),(321,12752019479),(325,574464631308560197744541761668),(326,132504104665241),(328,8322424937),(329,106115020038268),(330,15570616391),(331,1711436585461309485),(335,11678343213),(339,6789217052031328419884),(342,1711436585126076507),(344,12080840728),(345,106115624247462),(346,130307497500716),(348,97317853175852),(349,262470491963644302907209203716),(350,277330608654923735874344075280),(351,1711436583984914461),(352,2292174755704602402217194485432326),(358,132507057823788),(359,125906229297196),(366,14499519186090680950788),(367,131957301805101),(368,105564391800889),(372,206713085304857),(379,8560257638483816382560),(383,14020088508101261893661),(389,1697925786579247149),(399,1062975419631181868),(401,132504104607788),(403,111225344855152483302187025),(409,106115624247471),(411,1878069769794977821),(413,121510330736736),(414,96717644530288698027515933),(415,112710814679172),(424,125906430894124),(426,117110136316028),(437,15638012073),(438,132506520461356),(453,12953395353),(455,12148088876),(456,16175145129),(460,1958063),(465,101167216762901),(484,1085493418573504556),(488,132506520559660),(489,1974441),(493,990910129817288800),(494,1753268),(495,125907236102188),(499,154486283108393),(502,118210252177555),(504,12986944727639021314073),(513,109412279795844),(516,14020088508101597437981),(518,16175194287),(520,11953940561512800755716),(524,1067479017848209452),(525,10330505466592283009044),(531,12987070831176628543513),(532,10920801276951391404057),(533,16107044904),(536,125908511432870),(539,12148088980),(542,125908377215140),(555,1878069771338784853),(558,7859123712403637174300),(559,15973810339),(562,106114550341728),(563,810731501515186228),(565,14020088508100792393788),(567,15369674949),(570,732949363141861793286708338696),(572,8006792250477536354356),(574,1711436585126076501),(579,34155881083312061513179161),(582,4612172453919408234521),(587,8154415732770865184865),(592,107601187162754025326968933),(601,12396716465226405969936),(610,12986998773583396315168),(618,12544348973407935168532),(633,815240602996146204),(652,99516809420948),(655,1531277205727518740),(691,106114751733918),(707,101716973289512),(708,3383611),(723,12349366422),(724,118211795820697),(728,12752167081),(743,8117526748223207784580),(750,968391030222299284),(751,118210252152985),(786,1711436583985127484),(788,98967321255961),(802,207996898847158477818741964804),(830,8855468579212129091696),(844,3547417),(848,3219725),(849,1603340847951945795),(850,206713085501481),(853,563007134200463416),(856,132506520756425),(859,4612154446120653127736),(867,3219739),(869,3547421),(874,3481969),(875,3514697),(877,84631817387995073616224264),(878,98964435640381),(886,3547433),(905,508942496047636512),(910,3547457),(913,3219781),(914,3252549),(923,4169292949822187536409),(946,756693807639068712),(950,3514721),(960,117658617004164),(963,12953493525),(969,864780198695960640),(972,89070240825468),(981,328785314464317460),(983,468424944486121492),(996,1711436583582261277),(1005,10134454296),(1020,99136086609449551411879961),(1052,8855396521617889861744),(1110,815242252062261292),(1131,13691682868),(1132,732891937394475107832152924165),(1135,84628386293598462681448465),(1157,84626873552490330859929619),(1159,14228553812),(1163,21542797368),(1201,4362575917),(1205,3416405),(1207,732891937726584056802602852369),(1212,3416445),(1224,12987070831177568092189),(1230,563000536660934676),(1233,3449209),(1234,117110337872019),(1244,3449189),(1253,101167217713299),(1254,959366236768223379),(1256,4169401060404647886880),(1258,3416421),(1267,106115221553312),(1289,105564458917952),(1297,3449173),(1299,206713085427753),(1308,1711436584387829820),(1334,3837174986504583430164),(1340,8855247895676850700337),(1350,841868443768326590510899109908),(1351,693275741144415467583658205204),(1352,118210252177561),(1367,12987016787981905764384),(1368,693275741587213894793495289881),(1375,3837174995301750325284),(1377,12953493668),(1386,34155991763765506775162905),(1388,1603389776219381796),(1389,117110941851801),(1392,279805884528767039750283829277),(1428,8782738975023360826067594590232584),(1434,140750441873584),(1440,111225344855152483302449200),(1463,1261038683667202055),(1479,104465954103465),(1483,92369177747509),(1486,15347943288499343638548),(1487,106115624018070),(1496,12986944721040072507423),(1499,96716463916148333211934761),(1501,486445941139111972),(1504,500944827835635266165339582521501240598536),(1508,508942496181854240),(1510,11806208974137992618001),(1513,1711436585461522509),(1514,563003283292266521),(1517,12953493652),(1520,1261038684137005063),(1529,96717644530288698228932637),(1531,1711436584387567645),(1532,125906430894243),(1534,13134568226422339739683),(1541,16107798640),(1569,990909029164441747),(1571,12349464745),(1591,206715165876265),(1593,563009333559468052),(1598,229256563884124),(1603,8154023889913651175460),(1646,1711436585461317677),(1652,131954817966121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2366292 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x22e445481ab1161 0x1db43d38699073e 0x2eec2fe86550f4a 0x18e0e883710b86) (w 0xbcc15e8bb1041d 0x5f41f18bcd1472 0x17f42fb860900c6 0x1e744bc871d1776)) (q (w 0x1a645f087a50eda 0x7442e186550f4e 0xff42c9406386e2 0xd2c109803f00c6) (w 0x1e744ea805d01d2 0xdc400985c30caa 0x540108053000a 0xa04002403f8046))) (q (q (w 0x560118015007e 0xf5405780830419 0x4ac4e6836102de 0x10a40a682ed04a6) (w 0x84c0e8805703e6 0x19543d386ed0d32 0x1400985c306e2 0xd8409d8938807f)) (q (w 0x2f2413a83c104a6 0x19543d386ed060a 0x1c9400f405d8b86 0x76402e84b30e92) (w 0x1a640e880210ac6 0x1db43ce89d50f4e 0x170c1b886550f4a 0x147456c84e480bb)))) (q (q (q (w 0x17bc456803f00ba 0x19543ce89d50b1e 0xd2c109800506e2 0xc45085c301d2) (w 0x1e9c376896f0026 0xd2c2e182130caa 0x5ac07483710026 0x234c00188a10282)) (q (w 0x170c4b1817c807f 0x744009803f05f2 0x8c4698371000a 0x170c5dd403f802a) (w 0x15c36d842880bb 0x7c29784c480c7 0x354392805d00c6 0x2f345db83c1027a))) (q (q (w 0xe745f981bd02fa 0x74401087ff1176 0x1e9c37686990e3a 0x1e943b6879d13aa) (w 0x4c2e183710caa 0x234c00188a1000a 0x5601f80150046 0xdc1a3828101d1)) (q (w 0x219c0a180031096 0x8c0a08015109e 0x7e04d8015800a 0x2d2011c03d0029) (w 0xc00a85fd071e 0x92a01fc01f0026 0x5401f805d87a6 0x9a42c3819e807f))))) (q (q (q (q (w 0x228400a802100a6 0x8c01f801f0006 0x860808014803f 0x232412f836b0095) (w 0xfe02980651182 0xfc0b180e90125 0x5446980031112 0x4c2dd801f0c02)) (q (w 0x12e101800a807f 0x12c412809f1175 0x142dd8021007e 0x2a01fc013003e) (w 0x1b4015404b86ea 0xd8c0cc85b1188e 0x5401f805c8057 0xecc2dd8ae0807f))) (q (q (w 0x14009805d00b2 0x17601f801f002a 0x17403781990495 0xa0440d4063802a) (w 0x18c00780611272 0x1401f80150496 0x16ec56a802280c3 0x4c01f801f00c2)) (q (w 0xe240d74023800a 0x204a030c05d002a 0xcf2031c9070502 0x19543d3871d01a6) (w 0x184031804b0b82 0x7c00a80130496 0x8c002805d007e 0x16ec56a803c8047)))) (q (q (q (w 0x5400280130046 0x234a011c03f003e 0xf6406888917aa 0x1a643b681ab1191) (w 0x8d43dc87b700a6 0x182c1de85310cc2 0x71c01e802b11a6 0x141258021101a)) (q (w 0x8c01f801f002a 0x58c029402b8026 0x284c40682350caa 0x234c20487b31346) (w 0x14009802b0b76 0x8c01f801f002a 0x954109828a8057 0x1aac2c7836304be))) (q (q (w 0x1d43d980531372 0x182c1de85310cc2 0xc444839111a6 0x7c00a824b0042) (w 0x230400985c1007e 0x8600280230056 0xf62e081630ca9 0x1e744bc840911a5)) (q (w 0x20342438053007a 0xac46080211426 0x5400f803f0046 0xfca00ac0050026) (w 0x2cd42b383cf03ba 0x4bc425401f870a 0x2282010c003002a 0xc009802103b6)))))) (q (q (q (q (q (w 0xf3c54888968047 0x841bb802b9012 0x54001802306c6 0xf600a82730047) (w 0xfe00a80230102 0x26e41a683ed0161 0x31cc3d980e5079e 0x612025c85d08fa)) (q (w 0xacc5ed8ac304c6 0xdc025885b079e 0x4442158007007e 0x4c01e88670c16) (w 0xf60118015000a 0x5433a80910045 0x52025c94d007f 0x8c01f808f014a))) (q (q (w 0x208c1bb8bba80bb 0xf42e1822100ba 0xfc02580130c16 0xef4298817e80bb) (w 0x23c02e89050312 0x54002804b007e 0xfe009803d0046 0x541c38113068d)) (q (w 0xddc067404b8046 0x4c01e85bf0016 0x2afa025c04b007e 0xa4c129882506ee) (w 0x8c00a83cf0566 0xbf400985bf0442 0x1022011c03f007a 0xfc011804b03a6)))) (q (q (q (w 0x8e0028013007a 0x1c400a827310cd 0xf3c3ed8b9e807b 0x13ca01fc015104a) (w 0xfb449c404b84c6 0xde402582a700bb 0xd1a025c3cf0566 0x12c0e38a6d01ca)) (q (w 0xde41e7835b0256 0xf42e1803f06ee 0x54002801300e2 0xe0400a403d8046) (w 0xc8c59a403f8562 0xc015404b8cea 0x212a015c015007e 0xfe44f804b06fe))) (q (q (w 0x235c2b082490145 0x2bc20686710a96 0x1db40dc81dd03d6 0x19541e787a507ea) (w 0x12c1b1803f0b86 0xfe44f86750646 0x1862fe85bb1775 0x7740f58b8f015d)) (q (w 0x212c1e7837f01c6 0x18e00a80230006 0x1960c382dd0b19 0x1b60e7855b0316) (w 0xb5c1cb80d71215 0x81431e82bb05a2 0x89c036806505ea 0x1a643cd858900c2))))) (q (q (q (q (w 0x27545fe84570f4e 0x1e8c36a8327055a 0x25e42fe8659022a 0x16ec1bb86550f3a) (w 0x158413780a680c3 0xf72032c1c10c82 0x29b407284e709f6 0x16342028645025a)) (q (w 0x1840e08bbb044e 0x115c08a86590a3a 0x1e744bc89d517fa 0x17f42dd83770caa) (w 0x115c44a888f110e 0x17f41bb86550f3a 0xfc2dd87cd1116 0x17f4032858e80db))) (q (q (w 0x1e744ea87a70d32 0x1e8c36a87a50eda 0x12ac2dd83770caa 0x12ac3fc818b0086) (w 0x1b5c36a832700da 0xddc32a87a50f46 0xfc2dd85fd00c6 0xac0098023002a)) (q (w 0xfe002803d0006 0x1e744bc80ad110d 0x841bb85c30caa 0xac001803f0a62) (w 0x86009803d000a 0x5400582730101 0x64411402b8042 0x8400a81110033)))) (q (q (q (w 0xae44f3403f8046 0x10c64381948087 0x44c12381e70426 0xfc2fe800b070e) (w 0x54009802b0b86 0xfe01e80230042 0x163a021cadb0195 0x288c4dc84d70746)) (q (w 0x10c031c6590f66 0xe1c14680190bfa 0xac00585c30a62 0x4c01e8005007e) (w 0x6600a80230042 0x19d4025801f006d 0xae1c28036803f 0x7fa01fc52900c5))) (q (q (w 0x10ac2fe803f0352 0x8c009801f000e 0x8400c81410056 0x1e0028015007a) (w 0x444215803103fd 0x7c4d280ba803f 0x14009802b000e 0x540118021007a)) (q (w 0x23a003c0190282 0x8404886750312 0x704030401f802a 0x4ac45787ab14da) (w 0x2dbc1e7837906b6 0x1e9c34c80e501d2 0x17f422b89d50d46 0x170c1bb86550f3a))))))) (q (q (q (q (q (q (w 0x27541bc84a08057 0xddc32a879d0bfa 0x8400f802b0b86 0x1c009803d002a) (w 0x23a00fc019000a 0x3640b6402b8222 0x1a84363807f02f6 0xd430484b30e8e)) (q (w 0x2a3c46f8a6d0342 0x27543d386cb0d32 0x1e744bc80ad01e6 0x109c0e389910a62) (w 0xddc32a87a50eda 0xac26787870b86 0x9455780348057 0x71c079802b0bfa))) (q (q (w 0x25e43b6801f0a62 0x19543ce87a513aa 0x6400383770b86 0x54011803d0042) (w 0x1e4a002c013000a 0xc1c23a40078052 0x4e36f818700a2 0x7ac1e78333015d)) (q (w 0x169c016401583ba 0x13f42d481370012 0x12004c38b0702 0xf4442540198b06) (w 0x7e00282cd01da 0xf7c2e384ab0081 0x14425888f01da 0x60411884188043)))) (q (q (q (w 0x1f400d4023800a 0x14c44e888c08037 0xa044688281038e 0x188c0348278804b) (w 0x241c0ab80570ff2 0x7340f7402985fa 0xae0028047001e 0xb600284190301)) (q (w 0x9a41b680210345 0xc600288890116 0x10a422082530529 0x84c02b85cd080a) (w 0xb34027888f0b36 0x1bb402388090792 0x143d286d70f4e 0x1474056811e806b))) (q (q (w 0xfe10f88d6807b 0x39422e82830f55 0x254202803f09ca 0x20245fb802d111e) (w 0xf601e84e4807f 0x1cdc0dd85f30581 0x84c20d809d057e 0x11c42d180e508ba)) (q (w 0x11bc11c803d0832 0xfc011888f11ae 0x1e9c34c87cd110e 0x172432a879d12f2) (w 0x18a4015889f1096 0x141e78809025e 0xf414b8886807b 0x172432a879d12f2))))) (q (q (q (q (w 0x2024314802b113e 0x225a01ec12f1096 0x26450803d0012 0x190200fc035003d) (w 0x274453c808d0cae 0xc401085cd0956 0x1640e8802d111e 0x1b543d3871d1012)) (q (w 0x22c00f81a30f46 0x11bc2d140219112 0x3b442580330426 0x7c010802301ce) (w 0x14444808b1012 0x11c0e688d6803f 0x33740d14021800a 0x25e400f83b50042))) (q (q (w 0x7e444808b0f3a 0x1cc30185f3012d 0x25e436a8b41110e 0x1e9c3ce87a30e3a) (w 0x16445087cd0d4a 0x1140d185cd1112 0xb4447802114f2 0x228400f81011096)) (q (w 0x132011c0091112 0x8c01081a30616 0x222400f81011096 0x9c2004c8a10012) (w 0x2b0c00fc005134a 0x105c002402186f2 0xb616680048047 0x12018c5a50009)))) (q (q (q (w 0xad400240338b46 0x6600c8410806b 0x1201ec23b0009 0x1ac4002403f849a) (w 0x10e54680048083 0x12022cbf90009 0x11bc002404b859e 0x13e1388004809b)) (q (w 0x12028c0850009 0x10c40024047808e 0x18e21e800480c3 0x12032c27b0009) (w 0xc7c00240698cfa 0x46008800480db 0x12037c1810009 0x19c002401d803a))) (q (q (w 0x1ce1a8800480cf 0x1201cc0390009 0x42400240758322 0x1de0f482de800b) (w 0x1aaa03cc02b00de 0xde403983bd06ee 0x40c411407b8a62 0xef4298807b1026)) (q (w 0x1f6674837900e6 0x65c19d8c4300d1 0x1a602688391816 0x25e402b82971151) (w 0x19543d3879d1652 0xbb4034800b06ee 0x1f40e1846507ee 0x840c4807319d2)))))) (q (q (q (q (q (w 0x9941bc835b0056 0x1a61e782b304c6 0xcfc2e781750019 0x1a408d820b0262) (w 0xacc1ad826300f2 0x6241bc8073079e 0x30c174400d8012 0xa44412837700ae)) (q (w 0x84015894d05fa 0xacc1318079120e 0x861bc8073079e 0x8410581310f31) (w 0xf3c159835b04c6 0x360048379001a 0xd12010c37b006d 0xe200fc021003e))) (q (q (w 0x18c032807500ee 0x43c003402180de 0xd8c03382e0800f 0x95c01a8032806f) (w 0x18e01c8033809a 0x9467489170035 0x6e0108037003e 0x47c00fc04d09c9)) (q (w 0x48c003402581d2 0x7c19d8256800f 0x1c01580630036 0xdec03340078016) (w 0x141cc829e803f 0x5c026833b07b6 0x6c131803d0422 0x2c01e80330056)))) (q (q (q (w 0x1462002c1bf000e 0x1e01c80630236 0x1b5c36a80290049 0x1e9c3d287a30dda) (w 0xa4441282e9017e 0x2534433805f120e 0xac010801f000e 0x34002835511a6)) (q (w 0x33a406f40058012 0x12003cce90856 0x99c17440098006 0x7c003885100ae) (w 0xffc015802111aa 0xc445400d87fa 0x26004880f001a 0x2382006c88b0009))) (q (q (w 0x341be811b0bba 0x160018009000a 0x20244478ab11095 0xc8c3244009912a) (w 0x3c0238675005a 0x19d4028823e801b 0x1ada00bc065001e 0x119c444401b8b92)) (q (w 0x90400881ee8043 0x12a008c047001e 0x1814036402581ca 0x2e5c40440298bde) (w 0xd8c103802b8c52 0xce002890e805b 0x84c00c825311b1 0x225c018872500c2))))) (q (q (q (q (w 0x135428f840502e6 0x1bb444580650872 0x19543ce896b0f4e 0xfc417a8012806f) (w 0x1c8c10981ad04ea 0x6412980310e42 0xf742698061080a 0x17bc2f9803701f6)) (q (w 0x25e43b68bd308fa 0x1e743d286ed12d6 0x227c2e486550f4e 0x222c3e688091096) (w 0x4bc00b80650872 0x2009c0030a52 0x1442588d70452 0x4c0018019817a))) (q (q (w 0x4e097802b0066 0x70401382f51781 0xf64006889f13a2 0x225429480570f9a) (w 0x1e9c37687a5000a 0x173432a87a30daa 0x340628886801b 0x225432a879d12f2)) (q (w 0x212c00c85cd000a 0xc0978809111e 0x1eba006c013005a 0x227c015884b0b92) (w 0x3d444a8017025e 0x22009c809000a 0x4bc447884b07ce 0x225429a8013005a)))) (q (q (q (w 0xbdc44b4009800a 0x4e032802304ee 0x1e744bc87c9110d 0xb409780070caa) (w 0x2400888d70026 0x340018005112a 0x50c402400980e2 0x14c0018020801b)) (q (w 0xf72004c0050012 0x241e783811522 0x10e423c81668027 0x75a00cc00500b6) (w 0x6dc36686e300aa 0x1894235819d035a 0x17241f0871301b6 0x25e43d386ed0e3a))) (q (q (w 0x223c36e8a270f3a 0x212c44581410032 0x16c0088a7900b2 0x440bb8101000a) (w 0x14c450888900b6 0x240098003000a 0x694130888e8033 0x14d402d812500b2)) (q (w 0x14c45088891096 0x640018101000a 0x6d2001c0090026 0x7c21b837b00c2) (w 0xe4017400984be 0x2009c00500a6 0x42c0e1804f092e 0x2f6c0488045007e)))))))) (q (q (q (q (q (w 0x141bc80151586 0x14c05c80fc802b 0xc0048015000a 0x4c14b88a28033) (w 0xb8432a879d12f2 0x14004800d0b92 0x4404780530172 0xc00a801902d6)) (q (w 0x4e001806b000a 0x206442d85c900f5 0x660f08764802b 0x6400d83770015) (w 0x7400b808f002a 0xd6c03983bd0012 0xf3c159826306f2 0xfc5614015800a))) (q (q (w 0x19d403e40178032 0x2e7200cc33503f6 0x3dc0e38377066e 0x1400a80190016) (w 0x5c0958073077a 0xf3c1ad82b304c6 0x2a00ac00906f2 0xec302800b891a)) (q (w 0x5400881c3011e 0x56002837900e6 0x340c981fd0001 0xc0048013002a) (w 0xd412b4001800a 0x14c014800b00da 0x10c19b400b800a 0x944b5853518fa)))) (q (q (q (w 0x1e744bc82ff0072 0x23c0058135144e 0x3429a80010022 0x1400a805305c2) (w 0x600180130012 0x98c00e805d0f31 0x2e1e7837906b2 0x4ac00587ab120d)) (q (w 0xde41e780f706b6 0x24bc0b5882510ce 0xc00280090002 0x4c43c040018026) (w 0x177c1598b9f04c6 0x1ca004c20b079e 0x13c1a2400b86fa 0xdf44e5400d9396))) (q (q (w 0x3c02081ee8023 0x100c024401580ca 0x86c311801788be 0x2c0088015011e) (w 0xdf4006820b00ca 0x1400480530a6a 0x14c29a899c802b 0x11c00b4019800a)) (q (w 0xf428c400f801e 0x6463780e50f26 0x268c1be800d0416 0x23c00382ff0f66) (w 0x2c1de8011001e 0x82c0808535002a 0x16002800900a6 0xdf400880450f31))))) (w 0x4c00080050416 0x6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h59 h60 h64 h89 h91 h94 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2366292 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3936 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,Z810,(R u101 (R u65 Z1692 65) 101),Z2766⟩,⟨⟨Z286,(R Z4012 u51 51),Z286,Z286⟩,Z1003,(R u37 Z1915 37),Z3319⟩,⟨⟨Z460,Z4108,Z460,Z460⟩,Z1197,Z2256,Z3564⟩,⟨Z678,(R u91 Z1426 91),Z2487,Z3811⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3955 u51 51),(R u1 Z41 1),(R u1 Z41 1)⟩,Z877,Z1755,(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4032 u126 126),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R u101 (R u71 Z1997 71) 101),Z3373⟩,⟨⟨Z485,(R Z4128 u126 126),Z485,Z485⟩,Z1222,Z2332,Z3632⟩,⟨(R u7 Z719 7),Z1505,(R (R Z2591 u113 113) u122 122),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3974,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z903,(R Z1842 u44 44),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z363 71),Z4067,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1127 u94 94),Z2053,Z3434⟩,⟨⟨Z546,(R Z4151 u126 126),Z546,Z546⟩,(R Z1314 u58 58),Z2373,Z3668⟩,⟨Z765,Z1553,(R u60 Z2661 60),Z3897⟩⟩,⟨⟨⟨Z180,Z3993,Z180,Z180⟩,(R u91 Z954 91),(R u37 Z1876 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4087 u43 43),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),(R (R Z2166 u105 105) u122 122),Z3501⟩,⟨Z598,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2460 u44 44) u64 64),Z3752⟩,⟨Z790,(R Z1628 u64 64),Z2692,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3942,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z833 u25 25) u49 49),Z1728,Z2770⟩,⟨⟨Z291,Z4019,Z291,Z291⟩,Z1019,(R u101 Z1935 101),Z3324⟩,⟨⟨Z470,Z4114,Z470,Z470⟩,Z1202,Z2264,Z3570⟩,⟨Z696,Z1434,Z2557,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3961,(R u65 Z63 65),(R u65 Z63 65)⟩,Z882,Z1761,(R (R Z2832 u51 51) u63 63)⟩,⟨⟨(R u71 Z327 71),(R Z4053 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1089,Z2025,Z3384⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,Z1226,Z2341,Z3644⟩,⟨(R u71 Z733 71),Z1509,Z2627,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3980,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z907,Z1846,Z2907⟩,⟨⟨(R u71 Z367 71),(R Z4071 u43 43),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1135 7),Z2057,Z3446⟩,⟨⟨(R Z569 u44 44),(R Z4158 u51 51),(R Z569 u44 44),(R Z569 u44 44)⟩,(R (R Z1338 u89 89) u122 122),(R (R Z2380 u109 109) u126 126),Z3691⟩,⟨Z772,(R (R Z1579 u27 27) u63 63),(R u60 Z2665 60),Z3901⟩⟩,⟨⟨⟨Z184,Z3999,Z184,Z184⟩,Z970,(R u37 (R Z1888 u5 5) 37),(R u127 (R u125 Z3251 125) 127)⟩,⟨⟨Z443,Z4091,Z443,Z443⟩,(R u71 Z1174 71),Z2203,Z3510⟩,⟨Z618,(R u60 Z1407 60),Z2466,Z3759⟩,⟨Z797,(R Z1632 u64 64),(R u37 Z2710 37),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z859 u89 89) u113 113),Z1735,Z2777⟩,⟨⟨(R u7 Z303 7),Z4023,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1023,(R u101 Z1939 101),Z3331⟩,⟨⟨Z477,Z4118,Z477,Z477⟩,Z1210,(R Z2273 u124 124),Z3611⟩,⟨(R Z702 u94 94),(R (R Z1469 u25 25) u61 61),(R Z2564 u49 49),Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R u65 Z68 65),(R u65 Z68 65)⟩,Z891,Z1799,(R u127 Z2850 127)⟩,⟨⟨Z334,(R (R Z4057 u43 43) u93 93),Z334,Z334⟩,Z1098,Z2033,Z3390⟩,⟨⟨(R u91 Z522 91),(R Z4140 u43 43),(R u91 Z522 91),(R u91 Z522 91)⟩,Z1232,Z2345,Z3654⟩,⟨(R u71 Z742 71),Z1513,(R (R Z2642 u113 113) u123 123),Z3875⟩⟩,⟨⟨⟨Z158,Z3985,Z158,Z158⟩,Z913,Z1865,Z2911⟩,⟨⟨Z386,Z4075,Z386,Z386⟩,(R u7 Z1145 7),Z2135,Z3472⟩,⟨Z573,(R u91 Z1373 91),(R u127 Z2414 127),Z3710⟩,⟨Z777,(R u127 Z1588 127),Z2676,(R Z3907 u93 93)⟩⟩,⟨⟨⟨Z188,Z4004,Z188,Z188⟩,Z983,Z1905,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z450,Z4095,Z450,Z450⟩,Z1184,(R (R Z2219 u105 105) u123 123),Z3525⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z1411,Z2477,Z3776⟩,⟨Z801,(R Z1654 u94 94),Z2754,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z868,Z1751,Z2795⟩,⟨⟨(R u7 Z311 7),Z4027,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1041,(R u37 (R u7 Z1971 7) 37),Z3339⟩,⟨⟨Z481,(R Z4122 u51 51),Z481,Z481⟩,Z1217,(R u37 Z2285 37),Z3616⟩,⟨(R u7 Z707 7),Z1501,Z2586,Z3854⟩⟩,⟨⟨⟨Z87,Z3970,Z87,Z87⟩,Z897,Z1818,Z2878⟩,⟨⟨(R u7 Z342 7),(R Z4061 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1114,Z2049,Z3424⟩,⟨⟨(R u91 Z531 91),(R (R Z4145 u43 43) u126 126),(R u91 Z531 91),(R u91 Z531 91)⟩,(R (R Z1310 u25 25) u58 58),Z2353,Z3661⟩,⟨Z758,Z1518,Z2647,Z3879⟩⟩,⟨⟨⟨Z162,Z3989,Z162,Z162⟩,(R u91 Z945 91),Z1869,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4083,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1158 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3483⟩,⟨Z594,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2435,Z3742⟩,⟨Z782,Z1606,Z2683,Z3912⟩⟩,⟨⟨⟨Z261,Z4008,Z261,Z261⟩,Z995,(R u37 Z1910 37),Z3310⟩,⟨⟨Z454,Z4103,Z454,Z454⟩,Z1193,Z2250,Z3547⟩,⟨Z668,(R u91 Z1421 91),Z2483,Z3783⟩,⟨Z805,(R Z1658 u94 94),Z2760,(R Z3930 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,Z811,(R u101 (R u65 Z1698 65) 101),Z2767⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,Z1008,(R u101 Z1932 101),Z3321⟩,⟨⟨Z462,(R Z4109 u51 51),Z462,Z462⟩,Z1199,Z2258,Z3566⟩,⟨Z682,(R u91 Z1428 91),Z2541,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3956,(R u1 Z43 1),(R u1 Z43 1)⟩,Z878,Z1756,Z2806⟩,⟨⟨(R u71 Z319 71),(R Z4050 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,(R u101 (R u71 Z1999 71) 101),Z3375⟩,⟨⟨Z486,(R Z4129 u126 126),Z486,Z486⟩,Z1223,Z2335,Z3633⟩,⟨(R u7 Z722 7),Z1506,(R (R Z2592 u113 113) u122 122),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3975 u51 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z904,(R Z1843 u44 44),Z2892⟩,⟨⟨(R u71 Z364 71),Z4068,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1128 u94 94),Z2054,Z3437⟩,⟨⟨Z551,(R Z4153 u51 51),Z551,Z551⟩,Z1328,(R (R Z2376 u109 109) u126 126),Z3670⟩,⟨Z768,Z1555,(R u60 Z2662 60),Z3898⟩⟩,⟨⟨⟨Z181,(R Z3994 u51 51),Z181,Z181⟩,(R u91 Z958 91),(R u37 Z1879 37),(R u127 (R u125 Z3239 125) 127)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4088 u43 43),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1169 71),(R (R Z2167 u105 105) u122 122),Z3505⟩,⟨Z599,Z1394,(R (R Z2461 u44 44) u64 64),Z3754⟩,⟨Z794,(R Z1629 u64 64),(R Z2697 u124 124),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3944 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),Z1729,Z2771⟩,⟨⟨Z293,Z4020,Z293,Z293⟩,Z1020,(R u101 Z1936 101),Z3325⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,Z1205,Z2267,Z3589⟩,⟨(R Z699 u94 94),Z1437,Z2560,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3962,(R u65 Z64 65),(R u65 Z64 65)⟩,Z884,Z1763,(R u127 Z2837 127)⟩,⟨⟨(R u71 Z328 71),(R Z4054 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1091,Z2028,Z3385⟩,⟨⟨Z493,(R Z4135 u51 51),Z493,Z493⟩,Z1227,Z2342,Z3645⟩,⟨(R u71 Z736 71),Z1510,Z2630,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3981,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z908,Z1849,Z2908⟩,⟨⟨(R u71 Z368 71),Z4072,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1137 7),Z2059,Z3458⟩,⟨⟨(R Z570 u44 44),(R (R Z4160 u51 51) u126 126),(R Z570 u44 44),(R Z570 u44 44)⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2382,Z3694⟩,⟨Z774,(R u91 Z1584 91),Z2666,Z3902⟩⟩,⟨⟨⟨Z185,(R Z4001 u93 93),Z185,Z185⟩,Z976,(R u101 Z1889 101),(R u127 (R u125 Z3252 125) 127)⟩,⟨⟨Z444,Z4092,Z444,Z444⟩,Z1177,Z2205,Z3512⟩,⟨(R Z621 u5 5),Z1408,Z2468,Z3760⟩,⟨Z798,Z1650,(R u37 Z2716 37),(R Z3923 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,Z1737,Z2778⟩,⟨⟨(R u7 Z304 7),Z4024,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1025,(R u101 Z1940 101),Z3333⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,Z1212,(R Z2274 u124 124),Z3612⟩,⟨(R Z703 u94 94),(R (R Z1470 u25 25) u61 61),(R (R Z2565 u49 49) u58 58),Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,Z892,Z1813,(R Z2855 u117 117)⟩,⟨⟨(R u7 Z339 7),(R Z4058 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1100,Z2034,Z3397⟩,⟨⟨Z523,(R Z4141 u43 43),Z523,Z523⟩,Z1233,Z2346,Z3656⟩,⟨(R u71 Z745 71),Z1514,(R (R Z2644 u113 113) u123 123),Z3876⟩⟩,⟨⟨⟨Z159,Z3986,Z159,Z159⟩,Z917,Z1866,(R u60 (R u59 Z3061 59) 60)⟩,⟨⟨Z387,(R Z4077 u126 126),Z387,Z387⟩,(R u7 Z1146 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3475⟩,⟨Z574,(R u91 Z1375 91),(R u127 Z2418 127),Z3712⟩,⟨Z778,(R u127 Z1589 127),Z2677,(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z189,Z4005,Z189,Z189⟩,Z989,(R u37 Z1906 37),(R u127 Z3298 127)⟩,⟨⟨Z451,Z4096,Z451,Z451⟩,Z1187,(R (R Z2220 u105 105) u123 123),Z3530⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u60 Z1412 60),Z2479,Z3778⟩,⟨Z802,(R Z1655 u94 94),Z2755,Z3927⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3952 u43 43),Z35,Z35⟩,Z873,Z1752,Z2798⟩,⟨⟨(R u7 Z314 7),Z4028,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),Z3351⟩,⟨⟨Z482,(R Z4123 u51 51),Z482,Z482⟩,Z1219,(R u37 Z2291 37),Z3618⟩,⟨(R u7 Z710 7),Z1502,(R (R Z2588 u113 113) u122 122),Z3858⟩⟩,⟨⟨⟨Z88,Z3971,Z88,Z88⟩,Z899,Z1830,(R Z2880 u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z4063 u93 93) u126 126),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1123 u94 94),Z2050,Z3425⟩,⟨⟨(R u91 Z535 91),Z4147,(R u91 Z535 91),(R u91 Z535 91)⟩,(R (R Z1311 u25 25) u58 58),Z2366,Z3663⟩,⟨Z759,Z1519,(R u60 Z2658 60),Z3881⟩⟩,⟨⟨⟨Z163,Z3990,Z163,Z163⟩,Z947,Z1870,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4084,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u71 Z1161 71),(R (R Z2142 u41 41) u58 58),Z3488⟩,⟨Z595,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2450,Z3745⟩,⟨Z785,Z1608,Z2685,Z3913⟩⟩,⟨⟨⟨Z264,(R Z4009 u43 43),Z264,Z264⟩,Z996,(R u37 Z1911 37),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z455,Z4105,Z455,Z455⟩,Z1194,Z2251,Z3550⟩,⟨Z674,(R u91 Z1422 91),Z2484,Z3801⟩,⟨Z806,Z1659,Z2762,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z814 1),Z1712,Z2768⟩,⟨⟨Z288,(R Z4015 u126 126),Z288,Z288⟩,Z1017,(R u101 Z1933 101),Z3322⟩,⟨⟨Z467,Z4110,Z467,Z467⟩,Z1200,Z2260,Z3568⟩,⟨Z683,Z1431,Z2553,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3958 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,Z879,Z1758,Z2810⟩,⟨⟨(R u71 Z320 71),(R Z4051 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1079,(R u101 (R u71 Z2000 71) 101),Z3380⟩,⟨⟨Z487,(R Z4132 u43 43),Z487,Z487⟩,Z1224,Z2339,Z3635⟩,⟨(R u7 Z723 7),Z1507,(R Z2593 u122 122),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3976,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z905,(R Z1844 u44 44),Z2903⟩,⟨⟨(R u71 Z365 71),Z4069,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1129,Z2055,Z3439⟩,⟨⟨Z557,Z4154,Z557,Z557⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R Z2378 u109 109) u126 126),Z3689⟩,⟨Z770,Z1556,Z2663,Z3899⟩⟩,⟨⟨⟨Z182,Z3995,Z182,Z182⟩,(R u91 Z961 91),(R u37 Z1880 37),(R u127 (R u125 Z3240 125) 127)⟩,⟨⟨Z440,Z4089,Z440,Z440⟩,(R u71 Z1171 71),(R (R Z2168 u105 105) u122 122),Z3506⟩,⟨Z602,Z1405,Z2462,Z3756⟩,⟨Z795,(R Z1630 u64 64),(R Z2699 u124 124),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z843 65),Z1732,Z2773⟩,⟨⟨(R Z295 u69 69),Z4021,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1021,(R u101 Z1937 101),Z3327⟩,⟨⟨Z473,(R Z4116 u43 43),Z473,Z473⟩,Z1206,(R Z2270 u124 124),Z3598⟩,⟨Z700,(R Z1446 u124 124),(R (R Z2562 u49 49) u58 58),Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3964 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,Z887,Z1765,Z2839⟩,⟨⟨(R u71 Z330 71),(R Z4055 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1094,Z2029,Z3386⟩,⟨⟨Z494,Z4136,Z494,Z494⟩,Z1228,Z2343,Z3651⟩,⟨(R u71 Z739 71),Z1511,Z2639,Z3873⟩⟩,⟨⟨⟨Z141,(R Z3983 u93 93),Z141,Z141⟩,Z910,Z1851,Z2909⟩,⟨⟨(R u71 Z369 71),Z4073,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1139 7),Z2060,Z3469⟩,⟨⟨(R Z571 u44 44),(R Z4163 u126 126),(R Z571 u44 44),(R Z571 u44 44)⟩,(R (R Z1340 u94 94) u122 122),Z2386,Z3696⟩,⟨Z775,(R u91 Z1585 91),(R u60 Z2667 60),Z3903⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,Z981,(R u101 Z1890 101),(R u127 (R u125 Z3253 125) 127)⟩,⟨⟨Z446,(R Z4093 u51 51),Z446,Z446⟩,Z1182,Z2214,Z3515⟩,⟨(R Z625 u5 5),(R u60 Z1409 60),Z2470,Z3762⟩,⟨Z799,Z1652,(R (R Z2722 u49 49) u61 61),(R Z3924 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,Z865,Z1749,Z2791⟩,⟨⟨(R u7 Z305 7),Z4025,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1028,(R u101 Z1941 101),Z3335⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,Z1213,(R Z2275 u124 124),Z3613⟩,⟨(R Z704 u94 94),(R (R Z1472 u25 25) u61 61),(R Z2567 u58 58),Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3968,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,Z1814,Z2859⟩,⟨⟨(R u7 Z340 7),(R Z4059 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1102,Z2035,Z3403⟩,⟨⟨(R u91 Z525 91),(R (R Z4142 u43 43) u51 51),(R u91 Z525 91),(R u91 Z525 91)⟩,Z1288,Z2348,Z3658⟩,⟨(R u71 Z748 71),Z1515,(R Z2645 u123 123),Z3877⟩⟩,⟨⟨⟨Z160,Z3987,Z160,Z160⟩,Z918,Z1867,(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4079,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1148 7),(R (R Z2139 u41 41) u44 44),Z3477⟩,⟨Z576,(R u91 Z1384 91),(R u127 Z2427 127),Z3713⟩,⟨Z779,(R u127 (R u91 Z1597 91) 127),Z2679,Z3909⟩⟩,⟨⟨⟨Z190,Z4006,Z190,Z190⟩,Z992,(R u37 Z1907 37),(R u127 Z3299 127)⟩,⟨⟨Z452,(R Z4099 u126 126),Z452,Z452⟩,Z1189,(R Z2221 u123 123),Z3534⟩,⟨Z652,(R u60 Z1413 60),Z2480,Z3780⟩,⟨Z803,(R Z1656 u94 94),Z2757,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3953,(R u1 Z38 1),(R u1 Z38 1)⟩,Z875,Z1753,(R (R Z2800 u117 117) u126 126)⟩,⟨⟨(R u7 Z315 7),(R Z4029 u51 51),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1050,(R u37 (R u7 Z1974 7) 37),Z3353⟩,⟨⟨Z483,Z4124,Z483,Z483⟩,Z1220,Z2329,Z3619⟩,⟨(R u7 Z713 7),Z1503,(R (R Z2589 u113 113) u122 122),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3972 u43 43),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z901,Z1834,(R Z2881 u64 64)⟩,⟨⟨(R u7 Z344 7),Z4065,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1124 u94 94),Z2051,Z3427⟩,⟨⟨(R u91 Z538 91),(R Z4148 u51 51),(R u91 Z538 91),(R u91 Z538 91)⟩,(R (R Z1312 u25 25) u58 58),Z2368,Z3665⟩,⟨Z761,Z1520,Z2659,Z3895⟩⟩,⟨⟨⟨Z164,(R Z3991 u43 43),Z164,Z164⟩,(R u91 Z948 91),(R u37 Z1873 37),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4085,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),Z2161,Z3491⟩,⟨Z596,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z2456 u44 44) u64 64),Z3746⟩,⟨Z787,Z1609,Z2686,Z3914⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4010,(R Z269 u5 5),(R Z269 u5 5)⟩,Z997,(R u37 Z1912 37),Z3317⟩,⟨⟨Z456,(R Z4106 u43 43),Z456,Z456⟩,Z1195,Z2253,Z3551⟩,⟨Z675,(R u91 Z1423 91),Z2485,Z3806⟩,⟨Z807,(R u37 (R u1 Z1666 1) 37),Z2764,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3941,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z817 1),Z1726,Z2769⟩,⟨⟨Z290,(R Z4018 u93 93),Z290,Z290⟩,Z1018,(R u101 Z1934 101),Z3323⟩,⟨⟨Z469,(R Z4112 u126 126),Z469,Z469⟩,Z1201,Z2262,Z3569⟩,⟨Z689,Z1432,Z2554,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,Z880,Z1760,(R (R Z2831 u51 51) u63 63)⟩,⟨⟨(R u71 Z321 71),(R Z4052 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1083,Z2011,Z3382⟩,⟨⟨Z488,Z4133,Z488,Z488⟩,Z1225,Z2340,Z3641⟩,⟨(R u7 Z725 7),Z1508,Z2626,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3978 u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z906,Z1845,Z2906⟩,⟨⟨(R u71 Z366 71),Z4070,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1132 7),Z2056,Z3443⟩,⟨⟨Z567,(R Z4156 u126 126),Z567,Z567⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z2379 u109 109) u126 126),Z3690⟩,⟨Z771,(R (R Z1578 u27 27) u63 63),(R u60 Z2664 60),Z3900⟩⟩,⟨⟨⟨Z183,(R Z3997 u126 126),Z183,Z183⟩,Z966,(R u37 Z1885 37),(R u127 (R u125 Z3241 125) 127)⟩,⟨⟨Z441,Z4090,Z441,Z441⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z3509⟩,⟨Z605,Z1406,Z2463,Z3757⟩,⟨Z796,(R Z1631 u64 64),(R u37 Z2703 37),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),Z1734,Z2776⟩,⟨⟨(R Z296 u69 69),Z4022,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1022,(R u101 Z1938 101),Z3328⟩,⟨⟨Z476,(R Z4117 u43 43),Z476,Z476⟩,Z1209,(R Z2272 u124 124),Z3610⟩,⟨(R Z701 u94 94),Z1449,(R (R Z2563 u49 49) u58 58),Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3965,(R u65 Z66 65),(R u65 Z66 65)⟩,Z889,(R (R Z1791 u43 43) u51 51),(R u127 Z2841 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4056 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1097,Z2031,Z3388⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4138 u126 126),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,Z1229,Z2344,Z3653⟩,⟨(R u71 Z740 71),Z1512,(R (R Z2641 u113 113) u123 123),Z3874⟩⟩,⟨⟨⟨Z155,Z3984,Z155,Z155⟩,Z911,Z1858,Z2910⟩,⟨⟨(R u71 Z370 71),(R Z4074 u51 51),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1143 7),Z2117,Z3470⟩,⟨(R Z572 u44 44),(R u91 Z1372 91),(R (R Z2408 u43 43) u63 63),Z3708⟩,⟨Z776,(R u127 (R u91 Z1586 91) 127),Z2674,Z3904⟩⟩,⟨⟨⟨Z187,Z4003,Z187,Z187⟩,Z982,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u127 Z3257 127)⟩,⟨⟨Z447,(R Z4094 u51 51),Z447,Z447⟩,Z1183,(R (R Z2217 u105 105) u123 123),Z3524⟩,⟨Z626,(R u60 Z1410 60),Z2473,Z3763⟩,⟨Z800,(R Z1653 u94 94),Z2753,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3950,(R u65 Z33 65),(R u65 Z33 65)⟩,Z866,Z1750,Z2792⟩,⟨⟨(R u7 Z306 7),(R Z4026 u43 43),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1032,(R u37 (R u7 Z1962 7) 37),Z3337⟩,⟨⟨Z480,Z4121,Z480,Z480⟩,Z1215,(R u37 Z2278 37),Z3615⟩,⟨Z705,(R (R Z1473 u25 25) u61 61),Z2579,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3969,(R u65 Z71 65),(R u65 Z71 65)⟩,Z895,Z1817,Z2875⟩,⟨⟨(R u7 Z341 7),(R (R Z4060 u51 51) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1105,Z2048,Z3412⟩,⟨⟨(R u91 Z529 91),(R Z4143 u43 43),(R u91 Z529 91),(R u91 Z529 91)⟩,Z1302,Z2349,Z3660⟩,⟨Z754,Z1516,(R (R Z2646 u113 113) u123 123),Z3878⟩⟩,⟨⟨⟨Z161,Z3988,Z161,Z161⟩,(R (R Z943 u27 27) u51 51),Z1868,Z3178⟩,⟨⟨(R u1 Z392 1),Z4080,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1149 7),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3479⟩,⟨Z593,(R u91 (R Z1388 u89 89) 91),(R Z2430 u109 109),Z3715⟩,⟨Z780,(R u127 (R u91 Z1598 91) 127),Z2680,Z3910⟩⟩,⟨⟨⟨Z247,Z4007,Z247,Z247⟩,Z994,(R u37 Z1908 37),(R u127 Z3300 127)⟩,⟨⟨Z453,(R Z4100 u126 126),Z453,Z453⟩,Z1191,(R (R Z2222 u105 105) u123 123),Z3545⟩,⟨Z664,(R u60 Z1414 60),Z2482,Z3782⟩,⟨Z804,Z1657,Z2758,(R Z3929 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,Z876,Z1754,(R (R Z2803 u117 117) u126 126)⟩,⟨⟨(R u7 Z316 7),Z4030,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R u101 (R u71 Z1988 71) 101),Z3372⟩,⟨⟨Z484,Z4125,Z484,Z484⟩,Z1221,Z2330,Z3620⟩,⟨(R u7 Z716 7),Z1504,(R Z2590 u113 113),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3973,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z902,(R Z1839 u44 44),(R Z2884 u64 64)⟩,⟨⟨Z360,Z4066,Z360,Z360⟩,(R Z1126 u94 94),Z2052,Z3433⟩,⟨⟨Z541,Z4149,Z541,Z541⟩,(R (R Z1313 u25 25) u58 58),Z2370,Z3666⟩,⟨Z764,Z1526,Z2660,Z3896⟩⟩,⟨⟨⟨Z178,Z3992,Z178,Z178⟩,(R u91 Z952 91),(R u37 Z1875 37),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z418 65),Z4086,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1165 71),(R (R Z2164 u105 105) u122 122),Z3500⟩,⟨Z597,(R (R u91 Z1392 91) u123 123),(R (R Z2458 u44 44) u64 64),Z3750⟩,⟨Z788,Z1614,Z2689,Z3915⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4011,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1002,(R u37 Z1913 37),Z3318⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,Z1196,Z2254,Z3563⟩,⟨Z676,(R u91 Z1425 91),Z2486,Z3810⟩,⟨Z809,(R u37 (R u1 Z1672 1) 37),Z2765,(R Z3935 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
