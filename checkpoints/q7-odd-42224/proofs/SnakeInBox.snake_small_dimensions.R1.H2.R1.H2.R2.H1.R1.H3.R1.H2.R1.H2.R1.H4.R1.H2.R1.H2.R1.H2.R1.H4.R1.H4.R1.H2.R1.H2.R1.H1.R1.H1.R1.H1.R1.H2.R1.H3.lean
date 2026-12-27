import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (lf 100616656707747) (lf 9445602264933327044768) (lf 1639378441399468076)) (node (node (lf 14027071633) (lf 131956697071716) (lf 14027071633) (lf 14027071633)) (lf 130304007577741) (lf 123709085556937) (lf 9445818463007429755056)) (node (lf 101715094446217) (lf 3959873587) (lf 139103053766869) (lf 1157564759124345056)) (node (lf 53330676293663) (lf 68723570860061) (lf 6980149284) (lf 139648178307096))) (node (node (node (lf 22541666230281) (lf 138550948364346) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 1026937276964839556) (lf 139104127393965)) (node (lf 117108525670547) (lf 11879702699) (lf 6174711828) (lf 8523800679)) (node (lf 120407060603027) (lf 279253416822489110) (lf 69825498701911) (lf 3277089)) (node (lf 123708011454623) (lf 69823350956091) (lf 130857454854342) (lf 139648446742556))) (node (node (node (lf 1155085) (lf 1867876) (lf 1155085) (lf 1155085)) (lf 6789194545579406164104) (lf 119310502125705) (lf 132507192058031)) (node (lf 47832447000599) (lf 62125695672361) (lf 122609976533143) (lf 68727664771132)) (node (lf 121506840682651) (lf 106115288719541) (lf 1144037465621479582) (lf 3277117)) (node (lf 93469629776035) (lf 106115691372719) (lf 62129454227529) (lf 98967589650476))) (node (node (node (lf 11678236816) (lf 126458065109076) (lf 11678236816) (lf 11678236816)) (lf 129205167022243) (lf 14027432133) (lf 508967238012370992)) (node (lf 963870386419851410) (lf 97318390276241) (lf 123709622395033) (lf 140203773386943)) (node (lf 6375596055) (lf 4501284810151336230938) (lf 123710025113761) (lf 85772107743256)) (node (lf 125905692598437) (lf 1581121) (lf 132506789388457) (lf 105565196386356)))) (node (node (node (node (lf 9463472261) (lf 131953610063926) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 112713432342661) (lf 139104127639781)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 8707655931444491223180) (lf 132505178579089) (lf 8188248114)) (node (lf 119309428007049) (lf 29140480991253) (lf 139103322218709) (lf 3227913)) (node (lf 53328528777233) (lf 35738221912093) (lf 1062977070777794724) (lf 100066027552796))) (node (node (node (lf 84122371432581) (lf 116561118134336) (lf 84122371432581) (lf 84122371432581)) (lf 468396903785332744) (lf 15436792007) (lf 9298240007367613317292)) (node (lf 99516071190661) (lf 11745452199) (lf 14832836821) (lf 7986798647)) (node (lf 120409073868947) (lf 531458844581478422) (lf 1576329145188270110) (lf 3309861)) (node (lf 106113677893777) (lf 69823350956079) (lf 1908841) (lf 102265856147496))) (node (node (node (lf 112710479126669) (lf 2080894) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123400) (lf 119310502109321) (lf 140203773452463)) (node (lf 87421443301523) (lf 62126769446953) (lf 118761685827734) (lf 140754468831452)) (node (lf 121506840682637) (lf 106115288719513) (lf 53332690051153) (lf 3162463)) (node (lf 55528894308389) (lf 140200686117023) (lf 57731139051561) (lf 1409068))) (node (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 1053944579064422562) (lf 14832738501) (lf 132507192107217)) (node (lf 18143619751945) (lf 132503030833297) (lf 14967087323) (lf 1153061708313116862)) (node (lf 12819112095) (lf 12752216218) (lf 123709622460577) (lf 100065759117336)) (node (lf 125905692565637) (lf 35738289143840) (lf 1080992019110461608) (lf 117659824472116)))) (node (node (node (node (lf 10000375941) (lf 1523770) (lf 10000375941) (lf 10000375941)) (lf 127005875364007) (lf 125908377247941) (lf 132507057823949)) (node (node (lf 29139004497941) (lf 139654889193596) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 132506252353681) (lf 1876181)) (node (lf 7969822186296669536392) (lf 29140413874196) (lf 139103322218653) (lf 3211535)) (node (lf 53330676293649) (lf 68723570810925) (lf 531485236149411878) (lf 109961632350236))) (node (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 92919941079177) (lf 6979919880) (lf 69826572574767)) (node (lf 117108525670533) (lf 16040452263) (lf 1761367) (lf 8523833403)) (node (lf 1286173) (lf 101717107859607) (lf 140202833862871) (lf 3309863)) (node (lf 123705863905425) (lf 69823216705591) (lf 57731273498665) (lf 116559507521576))) (node (node (node (lf 918820095555379332) (lf 125357748158536) (lf 918820095555379332) (lf 918820095555379332)) (lf 96218878664867) (lf 8560226109437932765320) (lf 1144046262788341934)) (node (lf 118208171548823) (lf 91882494649641645491191824) (lf 119311441764553) (lf 69826438225983)) (node (lf 990879889489084556) (lf 101716973658265) (lf 53332622934096) (lf 3195245)) (node (lf 1315106070263595045) (lf 140200551866543) (lf 7047028777) (lf 123156845821996))) (node (node (node (lf 9731940489) (lf 138552827412566) (lf 9731940489) (lf 9731940489)) (lf 2213825486369090469900) (lf 14832738445) (lf 141303419347153)) (node (lf 17593863929864) (lf 132504104607889) (lf 1810525) (lf 141304359002305)) (node (lf 14966579355) (lf 35738222026797) (lf 9445746397716005126304) (lf 109961363914776)) (node (lf 8412526040113556504708) (lf 106115691389089) (lf 15906726059) (lf 131953475846196)))) (node (node (node (node (lf 13221666949) (lf 123157785346106) (lf 13221666949) (lf 13221666949)) (lf 1035927981531652258) (lf 1026937276964864197) (lf 132507057627309)) (node (lf 86321931657363) (lf 4228243499) (lf 1080987069898653840) (lf 1040503)) (node (lf 87421711769747) (lf 12148056213) (lf 139103053652125) (lf 3326223)) (node (lf 106113677910173) (lf 1564735) (lf 131407277777095) (lf 125354795368476))) (node (node (node (lf 756688309946753156) (lf 1638472) (lf 756688309946753156) (lf 756688309946753156)) (lf 101716168335497) (lf 110514274869385) (lf 132507192090855)) (node (lf 7822230220957683957892) (lf 35737416622125) (lf 64877494984726) (lf 68727732019261)) (node (lf 51131384602653) (lf 104465954168982) (lf 122610245099679) (lf 3260721)) (node (lf 8265006124671624741008) (lf 106115691405495) (lf 7047274569) (lf 126455112319016))) (node (node (node (lf 148437157003280) (lf 139651399532616) (lf 148437157003280) (lf 148437157003280)) (lf 129204227498147) (lf 1794253) (lf 62129856946225)) (node (lf 118209782210711) (lf 106114751783081) (lf 119311441666201) (lf 572024230268092478)) (node (lf 2214846487) (lf 864792845495894168) (lf 123710025212121) (lf 3252619)) (node (lf 99517413499043) (lf 7084410014100092207262) (lf 132506789404873) (lf 138550008840236))) (node (node (node (lf 10805715081) (lf 131956428636256) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 62128917192777) (lf 9445818464107210014896)) (node (lf 88520954929289) (lf 8855301943827497287824) (lf 68725718556701) (lf 141304224686305)) (node (lf 1318945) (lf 33539064504349) (lf 59930430971941) (lf 125354526933016)) (node (lf 56628540153895) (lf 869299194036617376) (lf 68727060930661) (lf 105565330604086))))) (node (node (node (node (node (lf 1335429) (lf 123157516910646) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 1153027619828400288) (lf 132507057873125)) (node (node (lf 14027202705) (lf 138553766936676) (lf 14027202705) (lf 14027202705)) (lf 130303739076749) (lf 132505178579145) (lf 1007735)) (node (lf 119307280490633) (lf 1378133375436881971) (lf 121510733455517) (lf 1157564759124345024)) (node (lf 35736342732825) (lf 35738221977645) (lf 7248584740) (lf 92369446043676))) (node (node (node (lf 40133852274697) (lf 139650460008506) (lf 40133852274697) (lf 40133852274697)) (lf 57727649128457) (lf 127008023060679) (lf 9298240007368016167116)) (node (lf 86321931657349) (lf 11879702695) (lf 696340) (lf 8523800663)) (node (lf 120409073885339) (lf 531458844581576742) (lf 69825364418591) (lf 3178789)) (node (lf 88521223381137) (lf 35738356211759) (lf 130857454854310) (lf 94569274638376))) (node (node (node (lf 86321394720901) (lf 1884262) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123428) (lf 128106595147913) (lf 140203907735727)) (node (lf 47832447049751) (lf 35737416605713) (lf 122060287959238) (lf 563017030879117372)) (node (lf 86322065875085) (lf 101717107974313) (lf 1144037465621446814) (lf 3277119)) (node (lf 1351717) (lf 106115691372703) (lf 62129454227497) (lf 100067101294636))) (node (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 837765199746654370) (lf 14832771277) (lf 508966138500743216)) (node (lf 1253401) (lf 132503030833321) (lf 1008925627905638600) (lf 140754603065566)) (node (lf 6375858207) (lf 105015911211163) (lf 123709890961617) (lf 92369177608216)) (node (lf 99517145063557) (lf 35738356260913) (lf 128108474212521) (lf 1474612)))) (node (node (node (node (lf 10000343173) (lf 138550679928886) (lf 10000343173) (lf 10000343173)) (lf 100617059360931) (lf 125908377215173) (lf 130307900350637)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 1062946280693907596) (lf 132506252353737) (lf 2072805)) (node (lf 6789122479188201341064) (lf 33538661720085) (lf 123709890928797) (lf 3293449)) (node (lf 53330676293661) (lf 68723839311917) (lf 1892455) (lf 102265050841116))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277372936) (lf 1646665) (lf 1957999)) (node (lf 117108257235077) (lf 12819226795) (lf 14564368533) (lf 7986667575)) (node (lf 981871590655615122) (lf 4353710854812276670486) (lf 123710025195735) (lf 3211559)) (node (lf 123705863938193) (lf 69823350956063) (lf 62129454243941) (lf 105564391079976))) (node (node (node (lf 95118293049477) (lf 116561655005256) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 128107668971721) (lf 1144046262788374758)) (node (lf 100615582834835) (lf 62126769446929) (lf 999917878962077846) (lf 2089087)) (node (lf 121506572181645) (lf 101717107875993) (lf 53332690051105) (lf 3277151)) (node (lf 55528894341157) (lf 105015911309487) (lf 7584161865) (lf 109962706092076))) (node (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (lf 1417261) (lf 15906480325) (lf 132507192107185)) (node (lf 144128933447761928) (lf 106114751733905) (lf 14832853147) (lf 140203706269886)) (node (lf 14966595743) (lf 104466155389082) (lf 9445746397716005191888) (lf 102264782405656)) (node (lf 8412526040113757855906) (lf 35738289045536) (lf 1049465172316979368) (lf 123157382692916)))) (node (node (node (node (lf 11074117765) (lf 109963645616186) (lf 11074117765) (lf 11074117765)) (lf 819750800968704162) (lf 117111747289221) (lf 132507057823917)) (node (lf 46731190542357) (lf 3288719399) (lf 1080987069898653896) (lf 1876149)) (node (lf 7969822190145161576584) (lf 270245118056103956) (lf 139103053717709) (lf 3244303)) (node (lf 87045020344130017658339344) (lf 68723570810909) (lf 64878166204454) (lf 116558702215196))) (node (node (node (lf 110511187435657) (lf 131954281152576) (lf 110511187435657) (lf 110511187435657)) (lf 128104447402149) (lf 57179973951496) (lf 69826438291503)) (node (lf 117110136348821) (lf 16040583343) (lf 7919616087) (lf 1702429936701104186)) (node (lf 51129237069845) (lf 105015642742935) (lf 123710025162911) (lf 3326247)) (node (lf 123708011454617) (lf 69823216705583) (lf 7584161895) (lf 117659019165736))) (node (node (node (lf 918828891648401540) (lf 126457259802696) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082665643) (lf 8560262138234951729288) (lf 1144045712696983726)) (node (lf 118209782161559) (lf 97318524526761) (lf 119311441764505) (lf 572024230805094494)) (node (lf 990878240020267148) (lf 106115288604825) (lf 53332622934048) (lf 3285391)) (node (lf 95119098552483) (lf 140200551866527) (lf 132506789404901) (lf 125355869110316))) (node (node (node (lf 10805715085) (lf 139652339056726) (lf 10805715085) (lf 10805715085)) (lf 97318390292645) (lf 15906480269) (lf 132507057660081)) (node (lf 84122774184073) (lf 7084346957107568115856) (lf 68725987057749) (lf 141304358904033)) (node (lf 12819095703) (lf 35738222026781) (lf 9445746397715736690848) (lf 116558433779736)) (node (lf 8412526040113757855876) (lf 141300197744817) (lf 16040943787) (lf 138550545711156)))) (node (node (node (node (lf 13221798021) (lf 125356808634426) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 954875284611965060) (lf 139104127590605)) (node (lf 99516071190675) (lf 4228243495) (lf 1744981) (lf 974951)) (node (lf 102815008792731) (lf 101167217803412) (lf 9298167940976811344076) (lf 3227927)) (node (lf 123705863954589) (lf 35738356244535) (lf 131407277777063) (lf 126454307012636))) (node (node (node (lf 900803498022609028) (lf 1736788) (lf 900803498022609028) (lf 900803498022609028)) (lf 128104984289445) (lf 128107132035271) (lf 140203907735787)) (node (lf 7822230220957885309060) (lf 35737416622121) (lf 122610110881991) (lf 68726792364093)) (node (lf 51131384569877) (lf 101167352037526) (lf 140202699612319) (lf 3309873)) (node (lf 11208532131) (lf 106115691405487) (lf 7047274537) (lf 131952670539816))) (node (node (node (lf 1302673) (lf 117661971955796) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 1925325) (lf 62129722499121)) (node (lf 819742003801809042) (lf 132503030849705) (lf 123709622493385) (lf 572022031244836926)) (node (lf 4228128799) (lf 864792845361676440) (lf 123710025212113) (lf 3187075)) (node (lf 125905692565667) (lf 9371810785588751483038) (lf 132506789404841) (lf 139649520484396))) (node (node (node (lf 11879456905) (lf 138553498501216) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 53331750363153) (lf 8892402629997261095088)) (node (lf 119307817394327) (lf 8855301943827363070096) (lf 123709890978005) (lf 141304224686273)) (node (lf 35736342749213) (lf 68723570860085) (lf 7248609381) (lf 126454038577176)) (node (lf 56628540203047) (lf 1153027620231119024) (lf 62129722662957) (lf 1490998))))) (node (node (node (node (node (lf 1335443) (lf 125356540198966) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 117111747322053) (lf 139104396091627)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 792728653582860428) (lf 132506252353741) (lf 974899)) (node (lf 119309428007061) (lf 1482805) (lf 139103053766813) (lf 1157563658807279808)) (node (lf 53328528777241) (lf 35738221977629) (lf 59380608049188) (lf 94568469331996))) (node (node (node (lf 40134926082057) (lf 1572928) (lf 40134926082057) (lf 40134926082057)) (lf 216195324652584968) (lf 14362935495) (lf 9298240007368016167084)) (node (lf 99516339658901) (lf 12819243183) (lf 6174711828) (lf 8523800631)) (node (lf 102815008776339) (lf 531458844581576726) (lf 1576312652513853470) (lf 3195173)) (node (lf 106113677893785) (lf 35738356211743) (lf 127558852591782) (lf 98967321215016))) (node (node (node (lf 95117487743109) (lf 1966192) (lf 95117487743109) (lf 95117487743109)) (lf 8560081976655523119240) (lf 128107132035269) (lf 140203773485287)) (node (lf 1252030385236410391) (lf 62126769446957) (lf 999917878962077846) (lf 68726725247036)) (node (lf 121506572230805) (lf 101717107974297) (lf 1144036915530088606) (lf 3350935)) (node (lf 29140078370853) (lf 140200686117047) (lf 7047258185) (lf 102266124582956))) (node (node (node (lf 2214731785) (lf 138552693194836) (lf 2214731785) (lf 2214731785)) (lf 1053937981860438178) (lf 15906513101) (lf 132507192107241)) (node (lf 18143619768341) (lf 106114751766673) (lf 1008925627905638552) (lf 140754603065534)) (node (lf 10805829787) (lf 104466155389082) (lf 123709890896033) (lf 94568200896536)) (node (lf 125905424130181) (lf 35738356260897) (lf 132506789159081) (lf 109963242962996)))) (node (node (node (node (lf 11074084997) (lf 139650191573046) (lf 11074084997) (lf 11074084997)) (lf 127005338427555) (lf 117111478853765) (lf 139104127639725)) (node (node (lf 84672462880915) (lf 138554572243056) (lf 84672462880915) (lf 84672462880915)) (lf 1062944631225090188) (lf 123709085524113) (lf 2072789)) (node (lf 7969714099905612644488) (lf 32988906012708) (lf 139103322218701) (lf 3326217)) (node (lf 35736342700049) (lf 68723839311901) (lf 61029942616103) (lf 105563585773596))) (node (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277356552) (lf 6979977289) (lf 69826572574823)) (node (lf 117110136316053) (lf 16040452267) (lf 121510330671253) (lf 8523849851)) (node (lf 981886983952629915) (lf 105015777091751) (lf 140202833862875) (lf 3227943)) (node (lf 123708011454621) (lf 34638576148527) (lf 7047274597) (lf 1376296))) (node (node (node (lf 112710479093893) (lf 117661166649416) (lf 112710479093893) (lf 112710479093893)) (lf 1400875) (lf 8560262142083443769540) (lf 1080995317913796782)) (node (lf 118207768879251) (lf 91880723694654925561987088) (lf 122060220711062) (lf 69827243663455)) (node (lf 720662262378037388) (lf 106115288703145) (lf 53332689952801) (lf 3318163)) (node (lf 1315079681447624741) (lf 105015911309471) (lf 7584161833) (lf 116559775957036))) (node (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 59926672416805) (lf 13758931085) (lf 132507191877809)) (node (lf 17593863946260) (lf 132504104607913) (lf 14967070875) (lf 141304359002353)) (node (lf 10671579287) (lf 12550750362) (lf 8302034753247350751392) (lf 105563317338136)) (node (lf 8412490009117514285188) (lf 35738154827808) (lf 1080992018976014504) (lf 125356405981236)))) (node (node (node (node (lf 13221601413) (lf 116560715481146) (lf 13221601413) (lf 13221601413)) (lf 1035923583082487970) (lf 125907840311429) (lf 139104396091597)) (node (lf 46732801155093) (lf 4228259887) (lf 1008921229187940496) (lf 1745077)) (node (lf 7969822190145161560200) (lf 32988905898004) (lf 121510330736797) (lf 3260687)) (node (lf 87046200935750735069642768) (lf 68723570745373) (lf 531485236149411878) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 138551351017536) (lf 110512261177481) (lf 110512261177481)) (lf 101716705222823) (lf 57179973951496) (lf 1648379043718676526)) (node (lf 7822230220957885309074) (lf 8781505959783715651750) (lf 64877494984726) (lf 2072701)) (node (lf 33537319477269) (lf 855785096552431766) (lf 140202833862815) (lf 3309867)) (node (lf 123708011454609) (lf 96111964126363120197550110) (lf 62129454243913) (lf 123156577386536))) (node (node (node (lf 918828892453707908) (lf 131954818023496) (lf 918828892453707908) (lf 918828892453707908)) (lf 129204361732267) (lf 8560262142083443769480) (lf 1974385)) (node (lf 100615985488019) (lf 106114751783085) (lf 123709622509769) (lf 572024230805094462)) (node (lf 990879889489035404) (lf 864792845495992488) (lf 53332622835744) (lf 3309935)) (node (lf 99517145063587) (lf 140200551833775) (lf 128108608659657) (lf 126455380754476))) (node (node (node (lf 11879456909) (lf 125359358771296) (lf 11879456909) (lf 11879456909)) (lf 97318390292621) (lf 8707854109071898083468) (lf 141303419314385)) (node (lf 101715094462613) (lf 8855301943827497320616) (lf 53332555767837) (lf 141304358904001)) (node (lf 14966841503) (lf 68723839311931) (lf 9445746396616225063072) (lf 117657945423896)) (node (lf 1368103) (lf 106115288670369) (lf 130857723322538) (lf 139650057355316)))) (node (node (node (node (lf 7231862348606289805445) (lf 126456320278586) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663461) (lf 1026932878649892996) (lf 139104127590573)) (node (lf 117108257235091) (lf 7449468967) (lf 753749) (lf 974935)) (node (lf 120407194837147) (lf 1499191) (lf 8265136760400524181660) (lf 3277079)) (node (lf 106113677910169) (lf 35738356244527) (lf 128108608413863) (lf 131951865233436))) (node (node (node (lf 900812294115631236) (lf 1753174) (lf 900812294115631236) (lf 900812294115631236)) (lf 101716168319113) (lf 114912455614601) (lf 132507192090799)) (node (lf 1237015) (lf 62126769446959) (lf 122610110881943) (lf 68727664902236)) (node (lf 88521223397525) (lf 855785096552431766) (lf 140202699579551) (lf 3195187)) (node (lf 11476967587) (lf 106115691405471) (lf 57731273269289) (lf 138549740404776))) (node (node (node (lf 1433745) (lf 123159530176596) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 1925339) (lf 508967238281003088)) (node (lf 963857191877664914) (lf 132504104607919) (lf 123709622493337) (lf 141304358887615)) (node (lf 6375612447) (lf 1531963) (lf 141302345490653) (lf 3195259)) (node (lf 99517413531813) (lf 9371810785588483047582) (lf 128108608430249) (lf 100067638165556))) (node (node (node (lf 14026940553) (lf 139653010145376) (lf 14026940553) (lf 14026940553)) (lf 97318390243469) (lf 1513262256791027728) (lf 9445818464107209818288)) (node (lf 119307280507017) (lf 3691421747) (lf 139103322218715) (lf 141304224555201)) (node (lf 53328528793629) (lf 33539064438813) (lf 59380608049188) (lf 131951596797976)) (node (lf 1324087980348211239) (lf 1153027620231119008) (lf 68727060930605) (lf 109963377180726))))) (node (node (node (node (node (lf 10872832132) (lf 126456051843126) (lf 10872832132) (lf 10872832132)) (lf 127005338443943) (lf 125907840344261) (lf 132507057873069)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 1062946280693907620) (lf 123709085556881) (lf 1007667)) (node (lf 119309428072601) (lf 33538661834773) (lf 123709890928845) (lf 3350935)) (node (lf 35736342732817) (lf 68723839311925) (lf 15906709733) (lf 98966515908636))) (node (node (node (lf 1188972293469110281) (lf 109964048269376) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 468400752277372964) (lf 15436677319) (lf 8855504637150434525356)) (node (lf 117108525703317) (lf 16040468655) (lf 121510599237829) (lf 7986798679)) (node (lf 120409073901723) (lf 531454995955236886) (lf 1576329145255452702) (lf 3227941)) (node (lf 123705863938201) (lf 69823350956087) (lf 130857387475110) (lf 100066832859176))) (node (node (node (lf 95118293082253) (lf 2064508) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 114912455598217) (lf 140203773485231)) (node (lf 1252047977422454807) (lf 35737416572945) (lf 122060287959190) (lf 16980484317)) (node (lf 121506572230797) (lf 106115288719529) (lf 1843297) (lf 3178833)) (node (lf 55528357437477) (lf 140200686117039) (lf 7047258153) (lf 105564659515436))) (node (node (node (lf 3288473609) (lf 139652204838996) (lf 3288473609) (lf 3288473609)) (lf 1053944578930204834) (lf 14027432077) (lf 141303419363565)) (node (lf 18143619768329) (lf 132504104607917) (lf 977398781112287384) (lf 140754602934462)) (node (lf 10805829783) (lf 12752216234) (lf 141302345441489) (lf 98966247473176)) (node (lf 99517413499013) (lf 35738289143856) (lf 1080992019110461640) (lf 116560312827956)))) (node (node (node (node (lf 13221568645) (lf 105565599039546) (lf 13221568645) (lf 13221568645)) (lf 127005875298467) (lf 125907571875973) (lf 139104396091621)) (node (node (lf 1220629) (lf 139654083887216) (lf 1220629) (lf 1220629)) (lf 1062946280693858444) (lf 132505178546321) (lf 2072757)) (node (lf 7969822190145161576596) (lf 32988906012692) (lf 123709890863261) (lf 3162383)) (node (lf 53330676293657) (lf 33538661785629) (lf 64878568865895) (lf 1277980))) (node (node (node (lf 110511187370117) (lf 125357211287616) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824421) (lf 57179973951496) (lf 62129856897071)) (node (lf 99516339626117) (lf 12819226791) (lf 990910679573102740) (lf 8389615675)) (node (lf 981886983952621714) (lf 105015777091735) (lf 123710025195679) (lf 3260711)) (node (lf 106113677861009) (lf 34638576148511) (lf 57731273498697) (lf 109962437656616))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 163831125229611) (lf 7969930299079227113608) (lf 1144046262788374702)) (node (lf 100615985504407) (lf 91882494582086001678942224) (lf 123709622509781) (lf 69827243532351)) (node (lf 990879889489084564) (lf 106115288703129) (lf 53332555735073) (lf 3342687)) (node (lf 1315106069726691365) (lf 140200551866551) (lf 62129453998121) (lf 117659287601196))) (node (node (node (lf 5436219409) (lf 131955757547606) (lf 5436219409) (lf 5436219409)) (lf 59927477723173) (lf 15906611405) (lf 132507057856721)) (node (lf 17593863946248) (lf 132503030800529) (lf 122060556427418) (lf 141304359002337)) (node (lf 12819095707) (lf 35738222026805) (lf 9445746397716005191840) (lf 1245208)) (node (lf 8412526037914533249156) (lf 106115691389105) (lf 16040960235) (lf 126455917625396)))) (node (node (node (node (lf 11074183301) (lf 117660227125306) (lf 11074183301) (lf 11074183301)) (lf 1035927981531660455) (lf 125908377182341) (lf 139104396091565)) (node (lf 46732801187861) (lf 7449485359) (lf 1080978823225868432) (lf 138553767657652)) (node (lf 1269787) (lf 12416622757) (lf 139103053717661) (lf 3293455)) (node (lf 88521357631641) (lf 95509714816837451367415836) (lf 64878568857638) (lf 123155772080156))) (node (node (node (lf 110512261243017) (lf 139650862661696) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824393) (lf 128106595147973) (lf 1648386740367253550)) (node (lf 7822230218758660702340) (lf 1450033) (lf 7919558678) (lf 68727732019293)) (node (lf 51129505521685) (lf 104465954168998) (lf 140202699612375) (lf 3178801)) (node (lf 8265006124671624773776) (lf 96114251522628260181950494) (lf 62129454243881) (lf 125355600674856))) (node (node (node (lf 385055) (lf 138551887888456) (lf 385055) (lf 385055)) (lf 102815948431523) (lf 8560262142083443753096) (lf 62129856946257)) (node (lf 118209782145171) (lf 132503030849709) (lf 123709622509721) (lf 572024230804963390)) (node (lf 1302559) (lf 833265998702641304) (lf 53332488618016) (lf 3342703)) (node (lf 125905424130211) (lf 140200551833759) (lf 128108608659625) (lf 131952938975276))) (node (node (node (lf 14026940557) (lf 126458870415456) (lf 14026940557) (lf 14026940557)) (lf 95119232770189) (lf 1712209) (lf 9445818464107210014928)) (node (lf 119307280507029) (lf 8855234388183685070992) (lf 68725987057693) (lf 141304358772929)) (node (lf 8191210140627843104918) (lf 33539064504365) (lf 1876069) (lf 123155503644696)) (node (lf 30239724216359) (lf 141300197695649) (lf 1941613) (lf 102266795671606)))) (node (node (node (node (lf 1122313) (lf 131953878499386) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 1026937276696404100) (lf 130307497500845)) (node (lf 99516339626131) (lf 7449600047) (lf 6174711828) (lf 974903)) (node (lf 102814874558611) (lf 34638307581975) (lf 1826911) (lf 3178785)) (node (lf 123705863954585) (lf 35738356244511) (lf 131407143297191) (lf 138548935098396))) (node (node (node (lf 900812294652502148) (lf 1835104) (lf 900812294652502148) (lf 900812294652502148)) (lf 128105521160357) (lf 128107668906183) (lf 140203907735783)) (node (lf 30238650343447) (lf 35737416605737) (lf 119311441649815) (lf 68727664902204)) (node (lf 88521223397517) (lf 104465886920854) (lf 1008928926708973726) (lf 3178813)) (node (lf 11476983971) (lf 140200686117051) (lf 7584161893) (lf 139649252048936))) (node (node (node (lf 1433759) (lf 125358553464916) (lf 1433759) (lf 1433759)) (lf 129205167055019) (lf 15705260236) (lf 508967238281003056)) (node (lf 963870386419859607) (lf 106114751766697) (lf 119311307448473) (lf 141304358756543)) (node (lf 4228112407) (lf 4501284810151336230954) (lf 123710025212065) (lf 3219847)) (node (lf 95119098552453) (lf 9371806279240076607646) (lf 132506789388489) (lf 102266661453876))) (node (node (node (lf 11879587985) (lf 126459138850916) (lf 11879587985) (lf 11879587985)) (lf 130304007577765) (lf 1513271053890756624) (lf 9445818464106941382832)) (node (lf 119309428007063) (lf 3959857203) (lf 123709890977949) (lf 141303419248833)) (node (lf 35736342749209) (lf 68723570860077) (lf 59380608049188) (lf 138548666662936)) (node (lf 1324114369164197927) (lf 1153027620231053472) (lf 68726792429613) (lf 116560447045686))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a6e17e830c9533072c0e287b693671bdc2e989b2952f0bf44674a958d3e201a549c50f08bd2a4646d878291ab23542e885b90f712a3e237845e91ab23543d7490b85d6242a546c3d507ae0182545c08f09412a260698112949b016c0188a4c950f0bac2014a858c8a117a541c35308052a06018808494ff025c1874a7d89e2127253dc5fd108929e62ff85fd110129de22e851a94eb042c018806094e711e43314a7183ca001a537c97b061929b61c8897b119d29ae342830e94d31ab43604a6785da1002532c97b061d298e05e8a618a3e131a52fc5f304c9297612d845e94b7074c12b828494b3095c0e04a57823e053a52ac2070c82168a529c6ad0dad29460238a5092ff25e44bf8a5183460552527c293064529360898115010e0382525c209149300dc1244a47817a12da384c7590e11291631f85a0921f0d1c4874a43812e1282520c6af147f13dc3604a3d869a0c6a51dc387106d28e63498884946f17bc33f4a358392170c1164a3385fe0dbc1874a3185fa0c9a488c33b06720abc4884441898e11042664a2f86f62482516c375115d28ae0518a298132001a513c03708a5289627984a0943b007c50e4a238392246a510c37b117d287e0fa833a943b07d41154a1b81821aac1924a1982360d9250bc1a912291cde17282d500c10b36166873700b12856315867c94270b141f647118e220162508c2bf07d9283e0ba8544941b02240974a0b82e204ba504c62113bd281e1048336940b062c1f64a0387320ce2500c0d7067527fe34f880c93fb034c26449db8116276a4fdc097094927e6069833893ef0e6419b49f5830a27ce01280f093e31a6c44549ef81a60d2c19c49ed811e05524f5c04f02a927a6176868081f303e412049e78196001a4f2c201066d278e1b883e693c307d42c949df809e0a3a1d6c1f7075a0c8a4eec2a9037e09a24edc16d025d275e1bb89d693b3096c14649d785fe233a484c1e51211235e0cf88d693ab173c23c843293a7034c19d49d1884617542d249cf8d5207e419149cd87f6100c1e488c69397175c12149c98b6207e411349c7812a0c520f9c3b906d107ae0f5800303e527161c8830c93870224275812a938306bc1758353080126fe02c83b7137b1c543a98742937717e435f49b982d626de03f8060936b07a40ed8006936718fc2d086e30a621092068c0d1098d26c631f867f13360f2429a86e8935f101c22f49ad8c7626ae3028676935318e42d049a78a56130a4d2c0cf00c1268e0bc83e893430e9c1f3499f85b601824cec2090b49266e17882dd00c126663028994932f123c03049958c2a117a4c9c07f054e01824c8c0d31249263e31685210db1263617f836f0619262e21485dd0849262635686be8c9f199c36e864e913f1a9431685b7113d261e033806507d526160b884ed0a8101a621880690859260e0cb80608db7025425146d98db61a0c36c49818d0a1a1c36b497f808e25e24bec2d30481255e270895692f71a1c360497992d225de030897582360f341b4496984a625a24b9c25312b925c6316865c92df108c266496d823e02324b5c30107360d824b4c3cb06cd259e1b8882092cb21ec1c587d092c71fdc1bb87c292c30f441e9806092bf14c4373495d823601824adc1d30481256612b836c92af069c08649558246117a48ac3bb1229254e29086d692a30da41b6893382d224ca4a7c2d300c125361e78338929708141e58334849f093c13849498a22069c4a3c48b09c215d24a2c38306de1f124a1c3c7079201824a0c2490376092a49fc3b9067124f6102806092770e1c3bf493984ae0a1a49bc383070e1f6249ac2e303c2092a499c2ab00c124c60eb8246925f0b8c30b8680925b0774171824a9257082412349298c860182493c63f0dc9249621184c892471ab42ff86be92431abc360491f880605a41fd491d84020cea48dc2fd062124662d68580922f0f143724915877a0182487c205121d244e152891182d20182487c3c10669243616c82050491242e16c80609213075c00341f1849609240dd81f0920f115422984610841241630982e709161bfc340490388461692252c4f50949240616f81dd069a090247fc8ff05be0b8c41948ff8f8e0bb43eb48fd89be027408848fb86a20d4c3f048f98916115247bc48b0ae923d604e800691e71bbc41648f1869e0d443d548ef8d1e1a5443248ed85da19fa397c7530e5d1826304861a91d70ec436b48e9866e0cec0b980dc91cf13d4472c18b0aa5238e2eb85a291c3148425a48df83060fb246ec51f0da5186e30d845e91b7143c27f845e91b313e436048d78362018246ac5bb10a51c66023828e8e0f0164383871891a706740d7806091a313dc2a948cf838a0c32466c0470109232e0e5830c919306fc10c48c783520182462c1a1036a0182461c2ef00620922460c1c9061922fe17f830e917b0a3c14581bd04d122ee283845e9173063c1f448b7892215c245ac1e703b2001a459c34d07f522c62f082ef049601f4340451385fa0c3a280c5010a26117a457c6af0d7d22b627e845e9157016416787378e1e1d6c39b48a986c60a2a453c1ab03360182452c1ad07fd228e0ea81e3000d22862ed82090491227e0fc8590913b1aac44dc0c1096d2266282851908bd225e44b887f0b66220244bc5bf0b5a221a44ac8050b7e2022449c2c507cd) (ReplayFast.packedGroup 6 0x28d25c4cb8909912e361d483ab0e252e2e35883a112a52e2606c854109852e1e1578214970b1ac44a94b838d621d4a5c0c2a70c992dfe315865e96fb0e841f34b7b88ee15c24a9c6a312a51d4e35087528d531aa40fc85b10b252de62e4858096ef05bc0ba84ee96eb185c3644b738bee1b225b8c04102a92dbe01285cf04592db64ca87d696d71884306845e96d301643aa863496cf02bc0aa4b6582aa054404f812e93c70afc4f14b63804a27525b0c1c70af92d7e160866296bb016c17b4b5b8d4a0c8a5acc6450b412d5e43a85c70f6903860b6808b01c12d56023828496a712443798574864f07d419380bd021a08e4087452594a60fa41f3815d0a4a01ac383874e96a319142fa46df8aea1b7c2b6494f85c2253a5a7c25703a608040e04b4d87720d241fc8737019e0ce25a5c2df06a60fe25a4cb0708bd2d1e09181f2968b049c0f947498e920da2599c11b079a0daa50cc3cf06cd1d7e01580848ebb0b5417287588eb71edc2fc87ba81930324092808c8eb3245450c80608ea31e0c0e487988e9b0bf419247498252001a3a2c60708bd161e35585868e671d14399470d8e8a1c3202cc74d00b11c2e3a6870a8e5b1d6439647278eb21c9a38dc7590e351ace3af86b286071d7c181473d8ebe1d42387c75b0e1d1c5e3ad87488d671d7435943038e7a0c0a02cc71700b11c3e38780588e271c4c02c4aa38baa2a8a49ec34b127926c637b89b0956f175c55b49d98c1a27624d6c6ed13592cc62d6857c926b178449a490d868e2432482c5df120929562ed8a5495db0f3c37548c98552232252fc2ad14bd270e0a289c2944f00c454f49bd8dee14c42b7410382061c561c984f915d9040e081878e8ce3108c2d04587818212d21b2c423144d09de38e82518e2a0162081c277104a0c1424d8a7d02060d9433883f9068e161c1ff86f716621ab440882ff06f6288435f830d011e02542fb81c3160605540a789df050e011c0258250876b26f41da4b3190461e0458ec095144119c61e083c3153e011c0a88155011202dc0978003002e1174338458786ca040c2c348a9812a29aa2c3c811145e288427980950eed0d9613b8103104a29f424d830507720d9213bc2770206204451080950edd09de081882514fa126c182858707f20d5c58e8b3103be074c13b8007023e0daa338c2690509193e01582408b0f2ccc48a4103904a29f435a81030692100c1fc8399078a0ee41e083c3153e011c52881510132028c097845908ba22f400385f70c9e19c437f8623136a0a140df858713e222a4411881f103a1ab43a9c62d0da9161e2c385a28ce32094081834907f22a7c02383c1077229f40a883c314a20264097845d117a17dc1e284030d6a1c043388613150222a43a94103904a040c1ff8b410dee1fec4ff82fd10922cfe356868884a32cfc12880609687171c2e6888096832cec41f4b3f823a046422f8007136a2cf612c828684a30954128845f0242001a59dc4f309392ce63158590966f13cc35e4103904a29f41cc810305fe1abc1bd8b2b1441040e08188109657023c0a7811706c12c7e23b842c91531abc1bd86be8ea71ea440d81c90e73171c2be4103922a011c528873902a2023c04c80a3115217dc58f8a2516561d4c37f81028ea7011c39c8b37008e1ce40e18753101226d42e6857d10092cde0e1891b0f4d2cd62df87b69657070c48d8802963f296c003491380fe244a1b2cb07163a2cc4027827708be048c1b24b1d96562c7c58e4b33808e1ce4598c15502a2005c08f80b6965f14b43734b2d85c2018258ecb1d02aa05441428123023e17c405b845f001611940424b2b850e0a3c12b804b1653001c593c11f06d12c9629a85710cda1ba216bc2e905ae0182591c0071643095c1b34b1f84f60d9a58ec15112e60a12466c03311992c6e12c81c09633187c305845e8207011c52884910aea040c0424b1789c2122c2b64753808e294439c808f0386246a39cc15106c60a12390c7390ea61c8258ac03115020454238801100a92c4e17582d907fa06640304b1181b20ce2587c46f08e20a2a586c6430cf9131606984c493b7276c0874b0b806e04524c5c98b0b452c262788a2e960f096c1b34b058d5a1af2581c76303921de2580c095061d2bfe107800695fb00cc54f4afb88c611bc33e4af986f62bde04a8a6495eb07244404af38c261622578c39306f61e2a577c35708052bb604b8a648e3f1c7c02c4aeb8c56169a574c7530e71064e02c81930e3f1c3c3ad871e95cf184c55b4ae58c5619e2571c05d00b60f7a570c39314fd2b7e521878e8b2b18b42ca4add872629a2392c75f0e49132e21184ca95b7007c08649bd937a016238ac7530e290c7e18f84b695b3070c2fb828e93ff1a644ff4ad78386091256ac1c90fa52b4e17e89ce95a31a7434f8800959f20644118521102d233624788cc959b0bf41914acb80c2011c0a64ac98c3219f2563c39907fd2b1646d878a9587176431f867e958307242be4abf85fa230255ec01f08a92aee21184c2957305cc0464ab783c2162255ac03115672a7c1fc493d86720cdc067893c9563034c0874aaf8a4212ca556c205066d2aae33f8681155311bc2f7845e954f16cc2e5885293e31a644f84aa588d2118c2264aa38846168426588dd8c562372550c08f148e043a54fc3c30782018254ec399139d)) (q (ReplayFast.packedGroup 6 0x24be37c892e996f18e43384cb58c72168a659c2e313bd231e0cc88c69963053c0a6847100a532be1c886930fbd32b630981e1156e0a3c00a869108da106a4cbcac3194a265a655c1a5150532361e283fd07f632344c94ca98ba62912653c5310de61b8a652c63f0dc605d43724ca38d3a12ca650c1f90b25327e1718678993b063c1f64c9b831e32662798552992b0bf464a83e6992f1a942d281f515993256191821d0619324e163819107d932460488314991f17e45604c8d82ce0ce22cbc1f50b2d322e1648c898b86321e0e48226990b077c025828f050a17c41344c83830a2342640c4c706760abc0ba83da98ff16ac63ec6a118f131ee2d5859498f318b42c74c778a3e130a63ac4f10d8131ce0f3800698e30e2c1f34c6f841e0cfa636c38507d131ae234842098d302a40034c678a3e1552632c33707321b624fac09113e9318e23c85cf0cc131862fd865e8177063c1f540b5816a000405d4c5f83522a1a62ec50508bd316e05588f498b306140764c578fee1abc4054c55874a314e0c083e898a30e1c1ba87de8173044c08881a30171313e2418474989b0aa46264b23964e2c8a626c1bf04c9267e177899e98970bf41d38324989307242c04c478916115a622c507090a15d2621c4fb0a5a15ba620c091187f0de41874c3d8d0e1b5261dc349153e0cdc19c8211134930e61a2833a986f09840e04c35953e1002619c1c705822722616c0c106512b2617484891591308e29884c297cb191c3724bc785ce0ffa592c6a30a421b4a57cc2e7080526ce2ff8b60936317f435f49af97921e2246fc2c911bd241618083b1139d09f6408827d17d22f1c41d876f0b9a211435785cd0b7617442e385a918462be44208905135e2f5c35f87e50fde1fac2fb848b0dfe19dc2b889b10c56147c36987f4935f16a434c869d136626bc2d48be5078a1bd4592490586fe0dec3e087e5120a1faa57cc7e309e62be2611cc09184526be43e86990d3a27c442c88730916135421185a1134e113431c89ae983b13e45344bfd89e629a25e3cbc704f9237634c88dd0ced2fee3578bf989e61b025f2c869109e21dc2118a44978f171c6064bb985ca1c6213ec27d102128e631e867c8e770d6418d427d8ede20ec13e8c2317d2307413ec27d0edd149627b879284fb20ec5f4873b0a4a2f1c13e8bb9093a1abc279884514722ff45e24a398d3226cc5fd8a3897730ebc2518bc70bfe1abc5dc43af8d5e0e0446c427d8d5e17f4251808f012609f21d6c301075902fe18080bf075d26ce34f869b17ca27fc40288091006201c21589b2978f1abc35f838106fe128c5dcc08f04fb1f243c7827d178a278e34f87fa8a4b149424e47278c761b8a292cbe9185a1c9c35d8525104a30645db8bb9057e2f1c4f183ed07362fe2618c22703ea0cda5fcc4a301d208ac02c87310eaa07fc31b8bf28a4b2fa46168bf9104a1aec5db84f30a4a128a5fccbe90e761f2461784f90e4e128c0478693108221143c7858103860554023831b06b22a3437386e50c862fe2617c4f3107d1c9e1828727104930b65f486af0d7e0dd44124c2b85ce040a39dc73b102130a615d83a907cd309e003804b02a91cee39d876e984b0364030473b97d21cec41d8c1d18472f5c3f14c1d86f61f8a604c37506f61f8239dcbe918121cec41d4c1b8742294a39dc6af18361cec60e86c098431bfc41f4c1f87621b5239dcc05183d0b4602c873b05a109f613e8154983f1abc35e8c1d89e620fc37f8844983720943578375176e1b0427984a3107e2114379852590921a641d083e901ca12dc2924c19858e06341f64c17910221d43798884981330245f4427d808e0d0454f827c982b0adc32f4c13804a10c2608c3c50671303e4dd8c0d8d262102605cbcb0f2d30263498c02980f17e4420427d863609f41fc4c058d7612725f2c69f15a227fc4018be50ff9300e4208bbd8bf215ea24fc6bb093d1c9e1ba82c90d5e26ec5de83ed031a2edc35f85fd094603a411687130e4e0742600c08f09452ffe1e2895e97fb0d045d2c403174a0ff2592c3ff164a266a5fdc3c506820ff25c9cb9301dd2fe629a852d00c2011c5b24bf7809600725f4cbe9108d2fd6027847497272e4c1154bf38d36163a5f8c04b000d0ebe1d7832497df07fc1134bed8c5617d25f4cbe910752fae1d082c906de0f9a5f4cbdd0edd2f9e0e385cd0af9186e30d899511012f9626a89bc8c1f1fc430787ec8c3b185c30e4be38d3a12d25f0c7d70c1e1f4a5eecbdd09452f7e5e387c097bb02545edc68f0fc52f6605e833897af0bfc5804bd596d61f025e9c69f0fb92f460af80ec979f0dcc0c583e8979b0554027845e9797027c5e4c0af000d2f1e1d089e28dfb1bf441f447d8e1e1d1c23e4bc58d120c043fd4bc38c2e1f225e0c6f110912efe37886fd10f923ce4798836977b0e7c0bf8bba8c3b18744404bbb85920faa09cc13909412ee60bf839f07d12ede15d839d07cd2ed63fa86f10fc12ece34c86b117630bfc3444baf82b6057436b43b38d620ecc31886d4975b18ac2d14bab83ce0c6a5d4c3a117052e9e10e8580974b0f0c4cd4ba3800602da5d0c62d0d421b4a5cfc089016d2e7605e80ec973719842a686d8973318b432f4b9780be016c17c4b9588060ff41e18736972707d45c8c0bd067d2b560e28ad488c3118422f4b8f804a) (ReplayFast.packedGroup 6 0xe646ef87ed11061edc6f1ccf1105d377e6d682570506373c6e285ab0b01376628a84749b8f1a346dd87371bb136ee1cc8dbb079e371c6e5c7b70f7634643dc4dc79b8e372c6e988329b97372c2788155011e37846ef87f1123620226f0c7ef1236201a6efccf11a321fb26e3cdc70f7936ee6eb8dbb1bbe220459888869bbf376c3f78cf11061376e69d8de09bb316ac34683b91b5624542018357014e29442788d1f1b7722344418d191111347e35e86ad0afa221250bcdad04ae0a0c6e78695122636ec1428da50386285c0bc83991bb60f3c68f87a50f7a1eac6ec87a69a3f377c68f87f1106620246ecc3871535347e6ec8ddf1776347a6edc1790732375c6ef8ddb111e378641b8cf10fe9377e41a8ddd977622326edcdd7108a34ec6eccbbb1061375e3db87bd0f76346c3dc4dd58a1615b26e9c8311a3f1f8468f882e9b8f20d444682c91b8d37463dd87bf1a761ee221dc43b0b4610a26e7c1db16320a326e5cdcb1b9a373c3de82c91119373e1c386c49b9b1fc416487a49b97371c6e487ed0fba1e944e487ee9b930e1c1f34dc78f7a202c44189c91111371612b836706da05bc1418dad05ae36926e1c7b5059221e26e0c7670fe21f945b787a49b7f1ab44a94dbd87d6063c1f3893b0ecd0a0e12b8dad009e011c22f891512c20db40b7897907ba33ac15982830be936ee12b81d316aa0db46758db982de01822e4c2a50b9116ae2d58db910fe16dc4404db98b62170c44345ab8f6e1eec2d587b88b9f095c67582850b931d741ee45c18b921ebc3db87bb0b8216122e4cdb90b92170c2e788508b9322042e488549b7336e46db87f09b7316143f68db7870e0c522c2c5f90b0936d6419876d104e2dbc3d54db38d061afa6d8c5bd03f21aac2c94daf87622d6a53bc45b14ed36b609189589b570efc1b34da987760daa6d3c67f08ca19e26d2c7450515368e130836c9b43048c0a84d9f8c0a1b226cec04b051d366e36b829f0da51d5602c87549b330eec12f83669b2f08fc33c4d9582460da26c9c5f106cd36460d48d8f8086055252bc09b034e295a6c6c3a70ff5362e44283a7100936266aa833703820aac1ed4d8786920ce238fc71f0329361628584db0dbd360e0e98a589b0316c46244c4b8d4a312a6b8c36d02ea35c25d6c1f517591d1630c87449aff096c30386390be932b609184ee8c530d4c018810a8c4b0b8c65642fb8c4a116c31442f585ea017417d4cc18bb633026bec6a3155d30b63558c2c9acb1a9c25b416d868e05b2589c3471625347e2db8c8e990b000c642499189b2264265bc3471ac929061c08a40995f0dfc6574cb38c3232ca620c2ff1881193e170864e8b5f16bc2bd4be18dea347a5b6cb6b16d92efe2ec8cb691e72efc479461d8c3a2f826bdc6fb16e9032604e80c89af305540a7804b023e001a1cec3e707da0e740c887129aef13846234d75837e08526b9c2c9044d35c615583dc9a47094c1b34af78b5e16023a4c25b06d916d623c85b5085909e648a836684e713cc1c38af682830114000801b001a09cc13c8369010a11d40a0812a825304a4002800108ba1d24691836c9ad308246b44d6f85d6344a6b6c3b9066d193e0ef864e9ad717dc2bd4c5f8412240e2ee890296272c4c62f8a9e9ad3175c2d24d6787322e126b2c90d040a0b646b2800d0485359602e803b1219358e54f8b1100c1358610283cb066d357e28c86c89abb17ec68c4b1396260fea6adc0d7099911ee23d81910aad35662d785929aaf248c3bf4d55867605cc19b4d538efe1d9c1c3876c9a631e640578d309aa30f3c3724d4f88060fec1e388c69a9b17ec0e58d189a971454281845e9a9308141ea83369a8f090c00682489a8b077c1254d4384120cea6a0cd410fe60ddc3ec4d4186f60dfc3e04d298bfa2622688c08b1a2105b61dc8339066e081469482eb00c205b40f94d3f8c5a17e42d5865e9a7b17e432f46338d420ea431986d49a771ab43a94d3989e6148435686bd0aa2195c5924d378bf2262269aca5f0dd534ce0498d029a63001c04f87989a5f0e2c4914d2d88d61082693c5211a4e18b40fa8c649a5720bc16287d29a53231c1fc4d278c5a1a8c68b4d2587f20ad44634d2385560992690c4770aa1347e1e38d1d8c861b9268dc5f91a3316ac2be4c7b8d4231ea68bc5ab0b21345601b824a9a2700d41254d1182da0372687c5a3087e169a686c6390b4d342e107833a9a1300f40894d07821e002c089459d8b3a109a682c00f0841340e27c84a09a0317246244cff86de0fa20f7c001000a07ba67ec24300f6091a67dc45d0be60db4045812a99f3025c0488772965b0a945964cf787260e1441a4cf58d5a28fa679c091061d33c61c38cef85920f9a676c699074e1b5a0b2c165136d33ae15582af038133a60e287a691ef136c47b4b3d8c0e2cf2673c5ff19cb072c2be4ce385fa33861c788ca99bf07d41204cdd88f2154266dc35319b30bac16c8a9f00c20cf6067833c99af032c47e4cd581a6134c2644a6589ee0e4c0488a6499a706bc54f4cd1839617fc667c9c50d0e1afa666c4f10d91332e2fd87c4999319241e386e492570d2c4954c238846308a663c0ab000d33161a580cf0225330e08a8167022133061a58209049204540888167133d32fe0478314997b1cb43894cbb805a001a65cc20906960cda493c6ed124d))) (q (q (ReplayFast.packedGroup 6 0x19445908dc11226298c0e98db9051a046c4744a6396420a0c6d682571b9e12ac2e486511b820adc1cc87ab14c6186414681d91b921e926e0c25714b60a2c30c8a639bde1eea4e4c2d71ba1194612b865114c627241b5811b05ae2112531c6510b9212ac6d682570506373c14582850c32070c0ec88331b821fc24e4c651043617246d682570506373c15b891314c63714146846f0c32055444088871012029457a89c89b8b0adc3288dad04ae0a0c6e781c31b8a3802531c913056e19442e4820d000636b412b82831b9e0014531828d0386076405b8e011ba7053408d82d694c70adc1cc821b0c3216ac419888710121df40fc80e68ca3086c12b82830ca2076414281c10546085a328cdad04ae0a0c6e78651095637e410d82c90d6a377c1b346519b5a095c1418dcf0956374c1648a631bf917262558dad04ae0a0c6e7845f16420db41cc811b1bea0a3414585f50386076415b875d05ae0a946fd85c90ca228647008dff1ba538064438809139222026ffccf11bfb1fb43f789c90fb917266fa825706da046c5f685c89bf7095c6d6836d02360a0c6fa828b05ae0a340ec8db9164212ac6e787bb1bde36d43d24df983860a143ae882f03921f826fbcd1b100d37d66d6845f0c0e21146f9c28304ae0db408d8db91bd61eb26f8c0a5063537be3db87b91bde070c68d4def8732095c0e08ceb042e28646e84ded9bb633c469d87f49bb721fc0e487ee91170f846ed8cf10fdd0ca62b885750a3e151452984d5111616bc42c40e787d60c84073822a86430ca4342832085f30a140e082a305f137ae2558dbd1b6d379e251883a9b7b17e42e1857a9b6f36b412b82831b9e21026dacb89095636b412b82831b9e36dc6de81c3039220bc1c389591b6936f612b8dad0506373c2558bed1b6e37146de8dc1870e2d0c54d8809191e20126decb89104936ee53e88289b6f37843d64db5850a0adc1f34bed9b5a095c10781c103b20a0c25586b5041a373c34b4b9b841e31bc07a833697132e241dc8b2097132e6c12b8283041a12ac3ae828503b22e240e183e10fc6246c08187fe9737095c1418dad1b9e12ac6f0875d1b4a2e6c5c48bec9a3f29f43d84bed811e0554278828b0bee1af25cdcdab0d5a223c44287bf0b862cb2406cb89000636b412b875d1bc20a0c14281d9041a373c6d584ab0d6a00145cd8155011e02dc5a68bed0d5a22143fa87bf144620325f6cb89041a000c002825705061d7414281d91b5a12ac35a8b9b02aa02dc5a6808f03860a2c2fb83e117d9321e3d885c710bd2fb65f68b3702061faa5f6c7e712361ffa5cdcb0f0a352e2646383bb1641298e678895987322c822e4c25705060a2c6d6845f16422d442e448e988de054236fca630dad12ae2558dc5108912ae6d682570506373c4208257050636b44238b6b051a070c13fc5bf0b01083634688471b5a095c141827f1b4a211434a87e31b5a095c1418dcf0dbe37846dd827f1b4a2c8410681c103860a2c2fb8b430956371c58284f1104a0ee448a81a902aa023c48d8b2d100912ae36f8de1050636ec12b8dad1b9e2c8410681c1038609fc6d2828b0bee2d0c1cc84ab19e22092255cdab0772245440681a91a3e246c04784f102a909fe12b86df041a07045908de1050636ec34686951b5a373c15b875d04fe244c152895902de018416b808317362d0c1cc84ab02aa13c428a88e916a2117a474c8e917da2e2467887ec97db37243f84b898bf22c146e487f491d320dc41788330b8317e458244ab82de07040e18005011e029c4e184ab16a2117c23a84050b8236d2255c35b011e0f7438188e9095615d45c4842317da1fb46db882e97db37042be83150bf20e1c4194b9b96420a94141891312b205bc030808305ae095c36f820d038209fc3ae82b7073237846dd868d0d2a36b46e78005110620d444685c7190e2864381889107d62e6c0aa80a706b636f4474887b099e15d25cdc50b0a2a21ec22f8bed1735321e346825716420a0c489895902de1b7c6d686950fe608340e0827f038617244058b511236117c047851502a9083659083990dbe37841418dbb0d1a1a546d682571b9e07d40dd820d041e0a1414682b70eba17dc4ac816f00c20b5c64387f3110632244464c879bce321c41788051bd30e1c34f8c94990f171c6434de78fda1f743f085c70d3e0fac191832904561a1c07386bd0ece13c40538a509bcb15c441f4de3870e1fe2141c283164137861018d829b77095c34686950f4a1ef46dd8dad04ae373c3db8da50f7616fc5964dc7870e26226ddc2b70eba1eac1c3836707320f9a36fc6df164136e64a78a5a965b0a2c14285f7142f070c2be46df85061a3450b8db9165a36b412b8dcf0d2a1b7c14582851b4a17dc0e18dbb077236ac380850b02aa023c6f08dc71016202468d88049b8f246c3f687f11a361fca36fcb2d04ae0a0c3468913054a1d744ac816f1b8a018404187050e06142c36f84ab02a936e61418a5b05c20a946dc8958965b0a0c4ac816f1b8e2cb452d4dc78d2a0a0c3468dc51b5a095c6e78dc703860a1415b875d15ea377e1cc8ddf0f4a1ef46e487aa9bbf0e643f181c91bc6220a57ac7bb15ea1fc26e3c69505061a3450b89591b8a05bc6d682571b9e0e646e385f705160adc3ae8ddf111a1fc46e488329bbf36b412b82831b9e1a542fb828b0eba) (ReplayFast.packedGroup 6 0x21aa46fc86f10c62b0c4434509841a1a7c34e869b173a38c446f8b8f0a1223dc4448871111a308e31f8ca691ef1a6c47b869d1bbd142646f869d0d361424432888910e22b0e26d8c228a131a6c28488f78a621b8c3468d848a131a7434d885b15a221b443784db0a12249c24588f707aa2b0c4dc856a971f237c5c78ca90a621a2c432880b1112223426785d30c7e131c37483330b453616430863f10c532a6212886d195221ba5c7c6911c9221825b7c69110b5237e37786f31119083634f869b0d0a0b242e6820d070e33c41f6830f1832056c074813984560a6c09c420d85921a7c34e869b173a38c4071830506b608346f688df0dde394c4af83991c7633bc5b7836f1bb61a3472548df91062e3c42b420d8b9a237c164869d0d362e747188ded041a1bbc729853112be1b8c1cc862b17763944330817910c21e6c23b8d849ca71a3442d420d8d0a2194441820d118137b63458dec9ca313546114ded8d22219267bc63f0bb219da5cec68519ee2e7442e882d012a37b443d8e4d870e0c3a6f6c85d012a1ed43458df510e92e7667b8b9d10521eac04a8ded1c37289441a4ded812a1a2c6fa882e973b1a7c67b8e3101c60c141ad818f1bda1ec43d38095173a28cc3d44ded9bda063c67b8e1b0d3e33dc71880e3060a0d6c1c3836f1bc621944108095173937b60c7869f19ee38c4071830506b61a143458ded1c9a2c0442f8e4b1c9f07244c64ded8d3621846f6887e9c9b0dbc718869f19ee038c182835b1c9602546fa880510362e761e78b9d0671392e42f87ff102a0f3c493833710c6322e0fa8c8a9c93216c43184231951391e3ff87930f9a20541e785190a0a2d2267bc7ad0d2233dc722c82f1c870724720c5c70b0133de348868d0d0a33dc43d8875070e230267bce3101c60c141ad8685031e33dc70a869f070e0dbc6f18857104200941e78339017a03ba67bce31041a385a522c5d91489083634f869d093633dc6ff838706de24dc6f1888310e220846fa84d1041a0f3c5938b07011e001c6a5840d881a12ba609c5d1182538fe1b787a89c7b32b422f4e3b8ffa21441e781c9131a204a71cc5d10b9a215271bc615090619da71ac383142138ce202845e9c631a644244e2f8d0a3862715ce2b10ad38b634189ba991b323448b4e2b9a02220a714c6db10b9389e42e85110f25389643e85110f41388e17089789c43071415f822c9c3f18fc2d14e1d95322b543d14e1b8d0a3864139883a9c332c044324e178d0a385618681c91081384e16483ec9c2322241c388309bc7378c4054e0f8fb60e444484e0d829a0554275812e9c171e9c4028ded0ffd38264c284c69c0f24dc41a83910f8d381630f8e009c0702c420984ae9c0307a420a85889bff33dc3cf83870f1928ee51d8890939724244e5400f83be0914007800b095d37f648583f301b20cd26fdc07d010609226fcc37b137537de19683fe9beb1a140e483109be713fc6564def817a24fa6f6c1c90d0a37ae04a83109bbf2134680886a97cf17ec5f34dd780f200e26e8c40f000d237e1c288de9b9f22243ec8d7f1119372e20584ae9b931a2c42f4dc5843e03ba6a5c8651a961e7a67fc3a119fd370605e833a91270e0c4494db983220b2c1f64daf871e144a6d6c1f5017a0cd26d5c2df020536760578cbd8096054a01ec38d11bd00260a68009007930fe17f8c3e827332f40ff4135826a04e2692c3010645346602580a302a932c60df821294c713c45314bed89ee2e5e1ca8a689713032c19d4b5b838a0c5259ac5110d912cce08f8b27065e0232531c1790ae1296e0ef8d9c947b0e4c67a49c983ba28f2474c3011b5d222e1dc83fc8ca30bf41d38b5a8b9335546b0806085f3039c0018061023632c2141c4f30d89039e0808db517da2e246f082570506172417c836707320f4c194888b0f5a37cc40488330fe20764142828d03820adc489846f03ea039c328488b84ae0a0c2e4836707a60ca40808de11b5a373c4458b351b5a095c1418dcf020237842e4836707a60ca46f5888a85f304046da8bed171237842e48dad04ae0a0c6e782f90b9e0764142828d038218641518b9707ba2c82445cb430f75173e3f685c70f490be60808bed17123784141825705f2195444581d9050a2e5c2e78b20911704046da8de11bd61e9217cc1011b6a2fb45c48de104ae0a0c2e487e303b20a1414681c1056e11bc30c81f510121eec447883305f20e9c073807f0ca31df405281548203095c14185c90ca22ccc194895902011d6642f80950ef10ca616b86190515040614182570ca22ccc6dc8a190b92116c25586b5041a36b46e7864b02021d640ec8285051a0adc2fb846f08ca1c0c474888b1102218c443888f0d421ab459b8879065205e41f5488b9116221443389f107d605e40aa8329011e289443e488b8d5a1d4c43f886113e20fac59b8179065221da3acc6b50eb2375c44588e9906220dc69d88329117222c422475983862bd414289c91bda37e2080c3b9020119462e4845b095636b412b82831b9e19443ae8dab14b60a2c1428b0f0bee18640e181d90c96040448a81a902aa023c3ac88091bee20123accdcb0eb2246c3f6475994461fc468c87ee8203095c141875d050a07640dd85c905161194587820d0006001469282b50eb2231c0428155020202da328c5c9095636b412b82831b9e)) (q (ReplayFast.packedGroup 6 0x1a0c3428061102a0c3c04780911c4e1e4c1b081ab022e053a535c68514d52a5634e816d0dde09cc342895f0d1a29ae580885a92b719142d348318d3209cc342868d1602219a139c27310621a6c54a483184e627c4725816d0d3620c4708836f0dde20741e7895e84e709cc4ad869f1bc5256e13989ff02da083407186ef0d3e31d43fc8531070a0e0c1b786e30f121f0c3fb86450a222cd43108e3c84e705b4106869901c629ac51d8c750b320f3c1394599860a16646048387101d166670d883484e737fc703832f1caa14c418286eb0c8a1924453827318120e1c0818e23101d09ce7038dff106a0dbc4108b2312f20da4025802b05c2048c1398084865f14c426784c30412131c06b80d9001e1bac1ea8a8d065e229c170864f1baa001c03e895a801f142c324859900c2229c1708dd5001e01f400381d3048929ae0b6820d0d32038c1828a6b0dde31d4298868d12be1b8c1e786450c7e32741ea83cf0dde2e3c5464c9d9ca632161c2836f0f152e3e28888a70d921a2c2b88487010601dc313815502a232145cf4a6b8a8e20dc1c2838306de1e8471287db104637844bc81ab05c2011c0a88123023e001c0ef875f13b209ce243845e82db08347188c9d0d361a7c1398e0b10c2201c04a8a6b068e38a44448b8f06f605b440e4e298de23232705c69f041a38c41398e0b0ff52e46438837b102d2976432837b102909ce64e82731c512826504897884e709cc4548c9d107509ce34f869b193a38c41068a5d10c220c44038e1104e60e141c1836f0f361f5440e84ab079e2c1c5938369000e25e40918a0983be0b84504845e94bb1a7c1068a5d1bc608245c84e1b86de20825c8cc9d1caa025434f8de31c62386c04a818f04e60dbc5c888209cab20a41c3886494bb1a7c64e8e55193a38c452e83cf0db6395e414836f1029297634f8c9d14ba395636d87fe94bb38c41068c9d0db62972729c80f06f21e3263ac69d18ea20aa52ec829070a0e0c1b787930f9a205450c8de1164e0da4003812312f2077c52e82e10c421c6264ecc9d1ca31a6c4214e4b8d361a744364c9d8d3e327471887fb1c160832724cad11c1708241e28347066d3276412869b10861a7c3fd8e31193a18fc10685db1c15383e00f8430993b380c35a8705070e38c434186910d7e327443c89bb10e932761c3818f193a0fa41cc86e70a3e155432d88449c1708242d14e059b4e117a63ac69d0d362b44436820918e9380e34688469bdb364444085c510a937ae346880a9bb70f3c19f4b91879e2e440764d918b9616fc4284501893614046a54c7586de205c1e78c7506d1323e0a7815302ce01cc0dc4c759a220cfa584c0b10a2a3642106c20d0f59245e6208810841b08345848e310dee245c34d869f14fa31d41e28ad1100e1ffc29884fb117722ec32286e2922f08345848e310dee245c64783c5078e1a7c5688531118a15bc2678e0a991f08345848e3118eb1bdc4af8a858d3a20f248bc69f041a2c2464786f7150a29f448b8deb12bd245e34e89170a0e216a542c20d1612323c0718ddb09362a141df83c7118a09f2542ca85041a2c246478ddb012a31d434e86f70d0a257c37387950a6a06b4187839107fe1cdc3e74ddb8d3e376c6f5c3c50d221ffa6edc69d0dee257c5b74d5f8092055263ac68518e9323e5848a85041a1a644ff86b507c21a143488867012a2b8418787a106f6383c0d6882302060b944bc4a85961208345428c8f0dee1a7434f8d5f0d3e1bdc6ed853112be0f141e483c7100a340446280610ffa12346efc4d50ae5376e34e868510d607243468deb10b5323e1068b09150a1a647218884950b2a146474d8586f21e7a542c6f70d3e1a743458d5e922f1bdc34e869b15a221b41e28917165e2a126afc80b17fe21c2647c6990d16224263ac393061d2c2636d8b08971f376c4444b638ba2171c4284b5986f60c32584ce31171e2174584879314ca02444328df51b912c26106869b10c21a7c3ff8b9d10c61734584885f0392323c2be88650bee1bc43648d5f122e14145424b09841a1a6c430869f0ffe2e74431869d10b6038c345886516122d8c4254b09878a17544e884230ce208441078b59118e2c245938b471432001c22f8e0514bd2c2640a8b0904f92e3e34d8b8f1b0a31d46edc87714ca1e6a6c2c691171e38c434f869b041a31d4403887f078a171c67387d5191e221c37a8be1118e2f1a63ace310d3e31d43fd820d173a2112654c69d15a22e744374c75971e1a442e68c8f10812e3e348868d171d2e7637a863f122d2e3e7218882958706140784abb8c8a245a208c4110c3e162246fc5151c050836342820d0f562b0c3d88abb041a2b0c3d88095173a38c434e87b30d3e1e9c3d587bd0dde257c1e788df0f512b0e5ce8e310d3a08343d9869b0f722b0c61187ba958708343d5868d0f7a0e1c34189bb0d221eda106cb9d1c62083456186db10512b0e34e882b0a621a6c41884cf0986108c609882695770e1c58048f789aa2aea46fc36f14d5083636d820c8a131a2c402420d973a38c4342820d0a120e1c46f8ac311ee2e3c63a88c19182217a63ac531099e130c6118426971f1a6c3488c2310c123de34e869b0d0a32a447b4ac3860a1a14431830d0d222bd246fc3870d3a1a6c34188df0de6122c561853109aa31d42b54ac38d3a1a145b788f79182) (q (ReplayFast.packedGroup 6 0x48c014804b0146117c528846308d2050400e44bd950a04e40b684d90d161a7c25e88051a021ff225eca85027205b434584d306de38c40698c63097a072456a830b10be206c250894d09e204144bf44bd950a04e40b684d90d160dbc718869f0b36201c49383cf097a38ea2cdc16d150a034c09c84d916c60dbc71882c9044e07d46ed8813097b2de440d416d86de0e0c1c2869f1c622a1409c821b001e0c141ad876902da1d843b2876b129a0f3c5838b2106d2035c25e8337000e048c576845f0b361884700877916062fda09cc69f171e04e43fd8e31150a14c406984c682732754722869f1182196c09c88031bc631d209cc65b118231144ea8b8f043638c40698c091916034c34f869b0d0a04e452289031c55196e4608c4513aa2e3c10d8e310d3e0c143428af5100a0d540e48df5011e025c3c4830d131a2de41c187f70ffa1f0c32d896106ce25cc1b44af597fe385a522c21b1c620c143428423061a291457a4bff81a638c45ff8c63870a086c64287990ea20f3c6ed85c7124e07d46b9879c97ff0dbc1c180d31c621a7c4c88b6317fe07245bc88131c76376c49381f51ae621525ffc6b50fa6206c1e784ab164e2ffc00348c193aa2e3c718869f1182385c1c383851caa378c6ff85991c0e029c1e78b071a9625fa460c9d518c62302645cb57189221d2460c6850d1a2302631c6b5188a275434f8c631bd61ffa631cb8f070a38c41c1836f1916318c642879d079e249a645ce31171e0e141c1836f01a60b246318799190a32240fa8dda98c71a7c346885f1c8e395c3e68df5011e25fa622c9d50d3a390c43549d593aa1a7c622880318c61a2c63ac9031015318e3458de2988b2754622883f0d16317e481884682730b242e68e13061e05e40c08191011e043400f813919dd31165c78a8501a638c43458c098b3237fc70383cf16462ffe4bc80a300522dbe0d1810c93ab2754348882893ab15dc5c78e310d3e1a0c3428b6f0d221ffc42e80d317fe1a2c4328991098e212c29e85d113aa218c31f85d3119e1afc3e685f705ae2c7c33d49d585920c3c1f6808f02f2043400f89d497ff372472a4b6f8d3a2dba5fbc00f0d3e1da410d830506b61db47188685061a26340b6876b079e249c19b8c8b0ef92e3e007876e919b23344bc4a958696082419a4a798412336a535c2f10d0127fe234851a927f034c49f49f1806604524e5c6e3097616824c5c5db193d24ee0518bf692630e8c15e83e692071a0c5fc48f3933e2282466c2e903462332462c0a3000d22a610785a4914b01845468b1090672a3449e4831840224c2403c88116f2215232dc0330cb51bfe01980608cb7068c08a432f8592318a139c34b1a8508360168d070222244c00b824082db24ec3b640d98a6e1b9a007c16d001e1a6c34f80d90dee08347258bff100d0836007816d01b21bdc34f820d01c61a14724853104e6196c418869f041a003c06c816d0dee038c724853104e6196c342832f19e61e2232dc6f70a6209cc32d880b06f60e441c987f70f861e241df82df1149196e37b853104e61bfc182865b12be3324322863f077e250c3fb8b8f06f21e2237fc68d065e202c1c9878881b31a74007816d041a1a64071868313fe27c44398209068e317c6b688230dfe20cc44288f31152219c2678903112226ec44785db196a32dc46280d9188a14ac22f40d998be176c65b88c5068e082426380d9121622846a3803b00fa15ca481c69911521a3443348a98d32083400789ff068e27c41048d6d104605b437f88a911e70de458987a090670d1c1048a0118be175c4848cb719fa358a37fc9ff068e27c41048d6d10461a744398a0107c2151c34186ff11e637f4447889113960dec4dd8884865f133c0d6850b137909ce1e286e6801f1a14139800f0d360cbc007869b0d3e201c0b689f11c9614c410684cf0986131c21380d910661bcc2f2848b133e15ac27d8aaa9067003c34d868d111220cc43f82731c5a221a419c00f0d3609cc3428691065f2c04430400f84e61a14007832f0d3e20c658087fe8cb71bbc371432f801e27fc139816d0d061a7c568868d10161a4440289bb18462022074c1c3056e090a007c2730d0a20c4718800f01d22c0441440e9841a0824342832f120620cc31f8e19108a1a144c585cb061e36cc218842d01d2196c1f6498b8d0a2c044254833841a05b4197868511c6329c71788330d061a1418789bb012a218a419c0e30eb20c3a197c69d14d5003e718883104e608343418691001e20d44178c09137618fc419400f8d2238c4418820d041209cc0b68685131614c42678c5f098e130c06b80d9152a18fc6f68c75001e38b4197400f8c7e05b41068685061e02443cc8db3001e29e43e94c7582da08343428883061e02443cf830d001e072c3ec4a95841a38c4139820910621a444c5816d0a621a142d18ca70dd616a41cc8a9518ea2204197cce7061e1f5c048832f0f3931d613988311c6208341048691131605b465385310dd60e6454a8683137605b47188273041a08244188691131614c437583990d0a0c3c048879907ce0cbc6954a95841a05b4342888d061e02443cf8893065e1f624c5c69d041a21c44358a951316169a604c2090d06238c2d1882f0bb626ec4194a958c7e38b4437483184e61a144188a9507320f5c1e783d50d1a2c04139816d0a8e) (ReplayFast.packedGroup 6 0x1ab427b8a41183a20ac2908dbf11a2366c0be818907693076269849d105128fe34780408f2f20fc3cb884892ef0e3451f452592ee14941c6879517ef14845f1452592ee29a45fe852492ef23844384797988a0024020834501a60ce41cc879710fa1e840c583e9071a1a3c44847978082034c1a28d0b09b2134c00489770f2e2174347887b159f0e3460e49778d1e25da50cc3e90316318c3c94977868a034c19c8399187207d43df831b038625dc3de8b3b0f6125de3498b630452007c085817907d225dc1c68b3b0f2525de477879f120713d424e482387ce0fa415f818b0f091efe04d8c688013209441f8d0f041e07d4020868f00121efc44889031432137c4338823014a0d1418d89770d26070c003888503ce171c5fb87da92071a3c44884d31676219a004cd0f008200246d984df0d1e0d14481824f1b820e641d08339159e34ac40b4dc18d5a294c6df8acf10b60dd45fc4903841e1a3c0528345063625dc48180bd11c2216c4388bfd10e2001c1c581e70f9d36ce0048a1900810026687820f00820d1440380a501a613640048903868a201c05289029a1f0104347834518720cdc06983991b6621f443d86ad0daa18ac34a8d0f09c536ce0208c3901a602f46d984b710e5208e411837517f536ce0208c391b07034c6224d73905614846a5c2091a8f370425a4d2b817a2f8a020c041107d04e61a5820907120dcc3e087df0676360c09c85c8808301044248d2b188927de1a58209006e177412482b713ee0f9a65dccbb021504e606581389a570d2c10489d280832094020883e99bb05ec0c3871299b70e1c42340418082322c4244cc9955e1eca654c3ab18a5327e557883c99171364622cd7d1079010618e8041188a322c3fa87f30f0e323627b838d14d1322e6ff8c8b0f7e21643d088910316234427b8a0507d2058c23d82bb148226fa645c78f147a211a63ac9fb18c72ff43cf4c5f8f2a2e2c3c54c4580821f8c4ad8bfe981317142be4bf7857e089a51dc3850f1d256e4fd878e8083256c604804115a228ec62f87f49477212441d84d30eef093c5348735902212a61d08cff0a96294a127c87117162082020c7e31812256c3d6835d063a010442c8867147617442548bf70fb60afc0e28a1107ce089c0c08191053626fa020c35d0eee30a441d80a709522fdc3e482bf038a0fb40bc818103220554020824f00b21cd25fbc0a712fd1dde098858b1caa24dc1c3838309a6029c4bb84ab10ae21c4003852100962fdc528815501f61dda5fbc4f11a9633746e74b47968e31143df4b47968e20ec2698bf70f9e2e2c3e24c5f8fbe1f9c2698b8b0fd131163d887a909a6310e5c587b29813256c5ffc68d10752fde4eb881097bf1a343f34b478fb6275c4114ad595aa1e945ef87de95ab2ffc408495b9092126c27180d312b62fdc5a38ad497ff1ac41d08b9199fe2e3c36b4b479722256e4ad868b0fc62cce4de8b510f59002619d83390216084400449bd86de20424adc49b09c6034c4068bf70d16034c4de80e703d6256a4dec0d31666240e08589bd12052cce5998b47000d2fde082809901462bfe57f833a926f24dc3f9838b0f812e4655d849b09c6034c5c84b9d8f4a0e1c3de4b9197222cec3f94b919c0e240c53e8a50971f152c24e4945928a1f7c1b887c096f3185c1454b5196c6385417f8c49103501360268154968f240c584c04315eb29f40aa4ad595762b4662885990fe52aee5fe8846805300a40034a859c7e1e92004c3db00b605bc00449bd805201c44de8006948b24ac2ee8a198d2a138a4f1c2090bb616924eacbfd0f61201e07d8806937b047c0a64977819625b24b9c1c51319256e10781c118de30dc1b188ba920723044bb441982aa007428c8418918308441e5833e917722640a7480d820e201e0d189108eef041c488477581ae02344c28d5a8e13035c704808c8d0b0d0c10481d51b11003e0078e508d0723f408880ab0cb72474003400f801e278a25fc4bf0866007c085453d8e12009e2188069004d003e5c78a8501a609cc007416d8bf615ea09cc64f000d003e00787ac81b316fc2fd8ce4801f05b409c8e3101b21bdc34f800f15a21da429884d7036626f453e87ff188622ea0b6c1391c620f14007869d01b21bdc0b6834903660ff20b6c6f7078a257c3ba40d993c605b409c8e31078a196c34e80d910e221a429e86830d0a2fe442d46858d3a036443886830a7a04e47188ca913761a44435453d9c6204e41e2816d01b21a7429e865b81a6361a29ec87117220e4c1c887950f9e06945a6416d801e38c409c869f0ed203643bf816d0eee1a0c5ce877d13761de43488bf90ee505b61e283e106f60e4c1c8876b0ec21d945a381f3101a2c1c593896908be046c0038979118e1cdc0818b090ee503660b68e3102721bc4664821b0d3e036425e868b100a171c0e4868d0ffe37d404b878916f215f43fe85f708461b2444c8b511962256a25ec3491c5103660b68e3102721bc4664869f001e1da41e28abb0dce036429e845f0d1a1a2c3bc80611bea023c67c8761118e14646af416d9c6204e4378869d001e2b443ba8349191904e60078139150a05b426b876e82db209441f813902da12f45c78a8509a6317c41d459b8ba220e225ec68b1c2e05b6718869f02da12f42cc8e071bfe378c1e78a19160e0da459189790236))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc48c81e90f3108a62f480091c5e38c471380d31c5a162c069801f179e38fc0048e25067e07d44fe84390452110442085398b5a164a220c589163214e4220422992e61a2c70e822892e71f643de8973104138fe02f83cd067e2b5410a4e318012162c7128e2f005e389c38480d31c621bfa717ce270012162c712870901a60d140868197034601847178e31800e082c675833e9c5f01840bc8cff1c620cfc0fa82a3055238bc3d48e3d8b76164a717c1791c7a38bc70e8e3f12321eda71fce3512321f4a71ec40f003a04fc4a84e3b8c2e0a3a718c1790732244c15583cb07d22514717c04b0509389e004858b1c4a1c2406981c31c4e00bc715800703760cfc716c175098d38ae01780d30012132437f843d000e082c19f8399054a0acc1e58bcf131a1ea441085bb01fa31e43e2881f0c2e19ea713c58b1c4a1c240698345021a05e40cb81a300c2070c67f8e27000e082c19f839907960fa44a281db1232206a713c01b08ae11dc53085548453263411487a90b62206a2f4c0090b1638942f4844313f908a64c682290f5117a6004858b1c4a1c240698345021a05e40cb81a300c217a4003820b067e0e6448982ab079616a41f4836f128a166463c881f0c2e177c143861d103517a62648061086e05e42f485770c3a00740258e1d123118760e189188bd3132421b85e9003a012c30e87b71c6a1f4a30ec5a90bbe389a2f4c58b002638ac0f585e9179e09ac16b86551106187467f828b04a6206a715c5a90bbe07a4713cc790f7638d43eb4e25884e27f2004c009109138560e9894f048137d64478d4d0fb530de2908c3693070dcc1b7878685a700b440682d303be08141204009801220fa4a5c3e907ce01ac15c871e8eeb2b644c14101905614844a540098eea040400480cb01ee0d2c6f5c8a30635360e6e488889a57239c61b879e80131dd464f81010696002426c8339084e38541cc868f100f294c423477580121dd4403851f0a4220ac06984d9084e1332403c775100e02f406984b51055201e3ba87e11296134c4038828929712cc415480782020d2c5018806901b00b40518ad91306042a403c00909b2109c08086d70d62203c40389fb0f19201e1a5894b13de0f34030891d15b2203451447758eea37ac6c18775020200242138c45100e34aa6f5c4df107534ae26987e70f26062c1c283e9073227ba56cc0310346042a403c34b123a28ac6f5477595b21dd426c8df51c46148469588069c471fa45e788709beb386c4fd8df49c371e1c5e7879e900f040401b834b123a201a3bac49b0012109c27180d30eea385628f84cc9c231e1c6fac7f31b930e3427a8a68901b028c6f5477582020d2c24d84e301a6247456c8009084e20345688dc90eea127427984f51c221e7a406c0d313de386c1cc8179101a294c6fa85529b93034c1a58e171c2a0e84410878b1b921f7a70dc0d30696252c4f7833b079a01841cc82010062294c08587f3145637fc63a4e1594a6239c3cf4ad999162b62403c8071456042a56ccc0102020d2c24d84e301a60ce419d82010732002421387751c2a001c016810b02f2244448980731c322b643f289fb0f2138663f789fb0f352b6624e84f50f0e0fa43458799070624642d78ad90f09385624d84e301a60d2c70a8e178132196e051865a9c2b126c27184271bd53846003834b005a042c0bc81a3032e018410283351c1b0e641f44deb81a60d2c19d88070eea080465d41019bd60404706869510cd38366f5887d02021a3c59d88909bd720fc5578dea9c171e4c3e68e01814a25fa6f5c83d020200246f54dfd8a960fa26fac4f50f3d37ae1a280d309b230e419c8427055e35d4266898502ea0db41ed4de38da2163a61bcbfd09e630da6eac6131b9f0b5c1474b8786762e1c19c4dc9870e33d26d9c367066e366e1548d749a1f096c2fa4101820220920c9cd9b0aa615445d7806d03250406080883e98c70f9c1f482c70e3d310e3c98a3d10c9040608087e282fb13cc0be4c3794a60f942a9410190923114269883b1092040460ec847179f0e1c5fe4101904a20fc4248d83020220fa5c8c383057e03f40e28a1118520eac116806580ca1c7a080c1011091010656a804095971fa43ca89fb10b5291662187a891771fa442d88170d622e42411c3cb066a0aa41b34101820231120c4c11f159505f61d5852117c6154c06281910e362e32080c1010676002419c82af1aea1364213817d07b605d4266417d89b2109c0c441018f5a002426c842709a605f4080895b15aa0e644118257031329141b6410182fa041c082800909b2109c0808189099a147c4c2814f11761b1c12c85f50c561b64196c3a110210406213810115aa0cb434584cd03d6261461b88ba95ab0cfc0df8366947f012422f417d8012134c0be8a3f12b72b545e783a10fbe256c40a4bcf83162f3c1f48b47993a1f7a56ac78712b61e4a522c985099928fe02083990f1e062c63689030fcd208e41188370f820e243c3483781fa1e5e1c2878482fb041400484d9084e1dd4083817d12ea13344c28541076b14140a7417d820e04140be8bf10313134c56a8b470fcd05f60be8e0d067e017c10a417d9c1a05bc0a640fd87060afc1f34041867e0d9c15482148013010400482091872032c4518209187203f40698a4480131e5c416883700121e3418e8a3f106a) (ReplayFast.packedGroup 6 0xbbc0678911198905f622187950d1e05f2221c34b014a10e46f5420d840238520dbc83f036e083441a87e108861e346ff8cf4888700a4004844302010836014800910620834292883c906306dc4188c449177215c5e7884a906300a41a5800901a617a44fe8443123a109c01b8831117638443f348bb9bfe31d4621483191fa331a29cc5d7121224aa292c52100520d2c6a541b7801200a40db820d04120d2c41e85211a8d0836104834b01a6280454a891d041a001a0dbc68b0d1a00a41a58525104614e4069833b03ea06da411c85f0fda27ec3cc4443869617a404c84428eef21fc2f184530e6b20c46e84539955e2b2a0dbc539036d14960148525006e0d2c004843908860d2c01b8439107a14845f180bd123a231408847098396246232dc0370696178c418845508a6103c00380cb0226020448845258012109c4fe8c4488870d2c069865b0bd110e606580990221093e1648d3e8417287408940b985922df2056c0e7000d00a641f8029104901c61a280d3087217a2014c7ad00e200a405c83450136029405480ad0d1e093c1058525017a10e668587be849f1e6c6c188608417034c57f40b980e200a405c824f15a2082c55d87090f1d093e1058229014e02ac04e879f10861e1c003838714d22e6c1cc8dfd117508a610582291c361e4a114c0a3013208a43f3800701ce1622114c83b011e2f3c51584ab088506de70c886081731a34038808f1bcd01c63d68071001202e41a285e90d1e093c0db8bfd0d2a37041d08814836f0dd434a8229102902e664f80710012034c05c8ad1157620ec263851f036e1f7c60d87f2836f06dc348873512a506de5348846817301c4069800901721f7c35883a114c21b5a05cc0710012034c01489bd108624943458b5080e3002405c807082fb04c4438838d02f902e61a280b880e301c40db820b841632343f9420b870a256a0dbc1b712062f7a0dbc9fb17fd01c6557878f001201c203fc19702a901c641e897501a610e44608061034604340388e09029900a641f8825036e00a403f80090416023c05680a70eee317c41b88e7148a2dbc41148e7902e28cc3f4483786e62d1a3bbc0d319020ce2105c1b7005201fc004820b0bd21a5456887770fc5082e3468028836f01fc2c58009193e034c19d8b87098e082c6ba89e082fb21c467a8794817317a464f4029805202e40db8c01102a21940be83a106ea029450c41b7817206dc014482397161f7a0dbcc010d1e05f625487e6817302e4014807f00120c7441181b71076038c0be80a5106e1484695483790e237243ca48238b16034c264833b06722e1c21381f504160f3403086ff0226068c4118865191a1e4a411ce3d0f7a37243c140b98012162c03f80b9188910de1c18b5a8173034c2648b8706760ce421380050006082c1e680610dfe1a3c05c4229849e30dc1148dc08053002403f80290bd206dc41d85e9063a038c0be85e90b162abc4388bfd07160c6c3e781e703b2279c5c3417d8fd21fcc0be8dbe836f20ec1828aaf1c4500a603f8009005206dc34780090fbe2e2c2f487e8836f1a3c3f385e90fd2148425a88e7017a1e1c0878197036d00a603f8029060a00242f48aaf086d00a6004807f005106de088810f104601e403040298bd233242f483050d6a16ec5578acb036e043c08a80cb003e00a471087ce805325e425580288bd3034c088810f00f2244203fc07f104912a60478a33102101fe2f4807f068a002425487e70fbe0e845c587e901a6131c346851f14a61fca254c5e900fe20dc3d6859910761a444a98a690952360440d49539042393c441483780fe2ffa2f4c3450fc617a43d6475180de15522f4c07f001217a407a870912e6162c384808f0ea220dc18783150d0e07143e48b6f0f261e54055809d12a6256400348378e1220da3a8cadb0ea2062c1f4839900812dbe18a85bb140a08742c94adb87060e143c287930156027400384c704ae27864c2836c8e13029c41d45e98bd2034c64f45e98e1217a44b9cdff0f1e256e67a88469177294c1f4818b0f3d17a638480090b7617a403f8c9f0b161f244b4804107320f3426484270dfe04340bc83e9106f0e143a8c68d0f251c262c580090872327a2f4c2bf038a38d4116817915b510e67128439008116263f9893717f901fe600807e88871f6449b8b5a80ff01fc4124441906a16645fe4439879a0f2c03086ff16dd01fe557807f107910de45d82298742205a0dbc179034638d467f87cf12f2205a03fc3450fc6034c1a282290886110403f83cd13c20cfa03fc4370872034c0048709179e27ec220879f0f0631e43ce8589021a05e40db8e3500fe01cc71d87848b1327ec5e7879f0b16034c00484c9084e38ac34587508873162c06980090992109c38481c31c5604340bc81b700ba01fc0398439088327ec2dd8782886f034c2c58009086e162422044438936256a220c00913f910de1a2844100121c24069858b0992109c21b8443021a05e40db807f00e6007400385a9093627ec3c18c7912b61e7471a85df0f0a1e6412b8b2c88830024069858b088227f42c4c427088604340b584c6888316a4004870901a6162c2648427088604340bc81b700ba01fc03984398872001c0de81bb067e0e645e789fb07d21e7c1c18c790f0a2de43ce44398b16000c10a833f0732070c4fd83e90f06)) (q (ReplayFast.packedGroup 6 0x3a45ed41078856001a074c83b104a311426c87eb01d201fc004868b020e20e41d38841093a128c2e2830b07d2153c21641078ca207d462580bd13f6136417e8305131a0c4404788230d6a1e4440984ab097e001c01681df036e041c4be8774904707d435a89530b5217146f6881110460b8c25584bf000e00b40ef824492a7160442040e98fd601fc3e48825188a03a413bc3831536072c42040e98962038c4a9895907060e9c13b897301d125664a983830bc203a61d3865107ce2a6c0fa80e892a70e0c071810912a6256c1c183a712b225ce2eb8893110d256e2f08959874e19441f38a9b03ea0adc56b4953896209de1c183a707d206040c88c4b0ca2031c0fd827692771a3c3ee4819874e206203fc07f107d1b7e36f874c80ff01fc4124939967e211a462c367118a0db2495c68b0fa524260c5838d07d1241e28a85030a91145e28b878e865f006c003407f80fe0cbc47ec6950fc5239e3ec83750f890cbe004830511ce0cbc3d38b9d0f7a23be35683a714d237f4676432f8ff6211c1d3832e91cf1a3403f48c582de04aa43bc0a9175520663a98687139d12fe04c811f164e0db412d8253097e05340a7804f18b9201e3028b6c8a93047c3a4845e80ff01fc41240ff906a1ab459b85f717fa110453e8e0701fe039c462443385260a5c114cc3d0645087e0ec893880ff20ec481878f188a1eb441d82290fd601fc2a4869310320e9c403851f043e10cc421421f96c620e428f83a7043e0c8405e84c6900f0e9c40345498d1e08a2219c423099602f4473421f893a152c2a483eb043e10ca114cc4510ee08a43d887a5179e1ef2114c8770fd6002403f8229107620641d3807f11de2d8c3f18bcf1892220a114c355074e08a43f3832f10c908a63f183a7179e03f464a8c4b0fb2166405e80e7085608a4003810f009607a40bc81971baa377243bc7ad0fd60e9c03f881910ee23be421842311ce02f449248e786420c940fa868715d61b5243bc7eb0d1620ec03f8b6310ee1f8c599842b074e312462580fd0fa602f46da84c7093a001c4c284f10a4b028c65e4029805e00a2215c099085501fe41f852500fe20fa163c2c7030e0faa416c2bf07120f9a03fc82500fe20b43c189030f61238604b8512905b01fc004882d0f1e23841d3880b071a196a470ca1911770e34423482d80fe1a3c416486d89e2217624e883a905b1fac3f183a7147632523f5c0090ff501fe004807f10ba200c3da882d074e21b443d832f0d2a1faa436c68d00fd217603f852589a6311220ec015083901fe03f883e865f0e1c64a407f80fe1eb207fc0e70856001c0f4804b051a0a3c0aa815304a6059203fc82500fe00246c6407f81fe0024197807e885703344b6432f99160294271832f0ffe1a3c43286ad0ea21f3418d81e703b2001c066896d011a205408b830106ea0d82197c7fb0d1e20e4052831b0d262d8c19787c903ce076400380a50636079c066885d11cd0cbe3a8884680ff2094645883b00fe2d8c2e887e50d1622ea03fc00908561fec27180ff0a4a1a5c3f18bcf117632543a68acd0b3224dc05e81f50452039c24e896d065e13c4003888d03d2012c03f8dd48a4b1f8c3458c49108112fe0b483dc865f2eec23c832f02f212fc575442b8012238421584d9155e149443648e191aa00243fd88779942210a07fc0ff107d1d4615f8c70876b048c1da406d80da1c7a07fc0ff10491066035875081ff1eb46be80091b1a03fa0dbc04b083103fe0db800906aa1a4c07f883d09b220ec5b18c290b160fa40c88ca907ce0b245fe88770d1e217442b487796d21b6207fc83d0ff603fc0848107020a1364347831710ee23bc1ba838b102a1f344b680e71182001a43bcb6310ee2304473885d10ae0dd4470881291cf33b452986b1104223864b680ac9183012c0aa814d003a13ac4ff48778f920e2c4234869838e160242ec49d0a9210b2418c01315e906de557800906aa06dc430849d09e620c20dbc009036e149629284d910021ecc40cc5bb194114963fe87af11aa32820dbc00906aa06dc292465b8ffe2ff440545bd874e0e843fb45258f621274279868f0f7906de2de8ca10ffe1274279868f101505f60e5858082032bdc442407183960c52004c009109100a620781e9127500260be882d00520d2c0db8009020201c46b9410182fa20b40148009020200dc2138aaf13fa20aa080c00900520d2c0db852502fa20b4460810082fb00a40be8031036e0d2c004865b0136032c488810e8cb700a40be81b7005a0d2c003891d01e637aa0bec1b70052002434a817d0696082419b85250d2a196c42e88a30482244c39acc010229196e1a5820900e230e405e83370a4a1a54470885b114609044898115011e0294252879488870d2c2928453120e0d2c39a417d82fa0024014834b036e149446084290cb6110c434887510f221dc45185b30c5a345c5d481f5103209042e482b705c2197c2fd87d090d320f4473886110d2221a473c5210696239c47e8d2710c523f61a58d27186e1a3c44648e78696220444b862d18ca07d42c844438cb60d2c2f28443120e078c12548c18696034c46085e890d334e4418417d884e0024014834b036e14944fe817d10d212dc05e811111832474634417d801200a421389fd036e2abc0be48318d1e2222292c09b01960442221c34b133e) (ReplayFast.packedGroup 6 0x34c46ca845f0a1e013c4b488a702a904664bb81190f4a1d8c34986ad0eb61afc582838b06ea0e3427887a30f521e0c52b8985034e16de0738c2682331ab436583e10e0625dc16481190aee17345a88b690b6e1b5436b83e707d618ac28f837502f220642fb86930ece1f7c3e087871b6e28ac61884ff0a1e343c22f45b796d21ab45a8857707320e8434987670fbe1f043c38db7160e069c515843f9b2a10ee5498c3083a308ac11681ff0e561c940e8411985921ab405c8b4316a2046421d8bbd0fd910ee3568b5105922d0c36583e10e0625dc2a385b70daa1b5c1f5862b0c62147c0bc8baf103217e443f871f130e08ac0fa85a70b4617b421f8423087615ca40ccb050cc613c45bd45b786ea1b2c5de87791036362c2d5c399068a2bdc0e1842a82332da435686bf134229a41f385f9100a13c41d087ed0ef21e643e98e01103502e605c884502321a4c3d241198c5a16dc2c740b98b1616ac05c884713b6211408c87b7103220124edc8450d5a162c2d589770a8e18b44ed8375177a1edc40d82c90ea60e641d483ab07ca010433080bd004203ba4edcd37108102e605c89db0f7a2fe444649db8b1616ac420884502331ab43168d3702320f8c36a41198bf22e6205cc0b9110631fc44640b992ee02e41c689db02321fc43be879d068a135c06981a7014a043a08cc58b0b5618b450181190fda373469e4119868a0462501c7630592314208cc6ad0b1604640698a030671276e1c683750716162c2d5897713b622043f8886f0efa1f5c40f879d068a029450f8969173621524edc6ad0c5a276c6288bdf1a7a1fb25efc34517bd314669e877897bf1ab44ed83750b1634fc40d8db314070e643a949db87c61d4a08cc1190ec502e635689770172276c3f8877d09ae0d142f480a516a21e724edcd370f6e1fb43bc8cef068a034c50140b98d5a162c4bb849b18a21a5c05c87bb11022f7c3be8acf14d21f5c1a2879d09e2287c6f881a7014a21540f381d9029e25fc27080070242276a05cc6ad18ba2da469b87d30f6e02e440d8c5f159e29a43cc84f112fd317e05286ad0d8213e469b879898bb26ec3bc4c5190d626ec4374a1f948e287a625c2fd1601311e60e8006988b143431086c8883f107c0cd801b05ae277a181cc1918520c0c3884c4386c6053261ec38d18a21e1c07381a7145630c427f850f1836117c003825b0096374c6d2415d82ba1c7a565c79f013e2b2a61bc65907cd30c60738d78983b047c60d814e88fb07d411240218042009423e4c1b89fe143c2a44bf99032202a5f6cc2907d205746314bdf8b5626cc4404bd9859230a467783ed07561c7a5e7c0bd01a612dc438424f8a1e055208cc77f0efa1dec127877881ab035408c808c975b17944cf8d1300c1278e26b842513c523e6270803711f2044406984289757069c052811497531ab45b48b510f86208c3c44b9d885223e2397c03102291c761628c608a470c742918d590c661c7439781fc8d9b1b342594a1f943e3562291c31d096612dc29180c49737138446b810f022a033c37f43db84220f6a5c5c4d701a617a448e87be8d9b1b342c748f98bca23e25c3ce0f02152df64358b799232070c6f84b6f8f32208c3e94b69871634a25a8c38d11b12d1e00b8006966f12cc2dc86d10b21049609280609667071c6ae4b0f806e17946bb45b18b622d8257fc9e5000d002e0058019188d2bee45188b50f452bde57a831b01520cdc1b381bf000d2bd6065833895d711ac00e48e991d22eb436a4ae1823e323c0464adb817a25b24bbc977107d2b5e34587ec95972f243cf4abb90160d0c3de4aaf8d1e211a54ac015083529866ca845e87bb26bc1ee87c292ef1b2c1f0849b12ed29160f48dd49477184c3404a1992fa0c6a4bbc9771431287601285d10459286659d884693ff2c3c2388afb13c30ab445e49cf86862f624c2c7830f4625f60738bca8b07160c42049778d1e196c3f14973853616424adc97905d21c6247fc60d04b60a1a477c5051b411dd610488e28cb700242c4c83b08831b6c3b7442b87320f8c618400980122122074c6ad062101fe1f4806b052e2ebc38f4009907e01fc34a87e3001203a4083c7fb01ff0bf449c40e98d1a01fe03f800901d203fc3ff882910ca32343c988ef070e0e2c3f389530f9903fe074807f001211040838835085603fa1eec25716420db4675816f07b9041e4818c45020e30743f183510b11041e60e810688831fe440586ad088225dc3c4444190162f3c3ee8775014a0c6c0ee87c30716196a215c42b0fc223ec5f687c703ba0c6c04784a488570bf45704193811e0c6a07fc8350f1a1ab407f88fb0fc20294349831b105e07743f587c681ff20d427986ad0f1a038c2208bfd166e381c1c885f701ce064c290882b0856001c07f804b03be20bc14785f911fd25660ee831a92a70d44411c1dd1be116263f181dd0636023c0528a250f3d041e083879f0f0a1ab41c58bf8820f162441180a5063616240f181d5108e2ff41c5810711cd208e1a88588815b10ac05647eb8bfe2cda3bac351179e1f72074c83b01d22092292c5ad0b1d03a634780e90fc50c4617e868881d331143f58c4b017a0e9c4fd80e90d6a002434586df098e09dc35889850eea1274278878f1022149418847758f8a35c41b4465180de155a2a7c6b5062312ac25f800681d3))) (q (q (ReplayFast.packedGroup 6 0x1cb24f5c46308ca1b224f1c69d096d1b7e00786de8283016c0a044438d2a110a4d0c3450eb5208e1c68822927f13844f14895868a2e2a351c6a10b2903a635180e882730e1409c427d843609f241bc34515ed0d9626c83648ef30d1457a47778d4e12ca3a6c6a71ab11cb609888368cb30d2449f4629835e18a22c8c00f0e9912ae0078acc883b0f8456843dd88da107212fc2a9196107fe02c80210d6a25dc3b78bdb03fe0c1c624825f0f050c1e35a835b04bf1444255872c83ff00840268bdb11261f220c9ca2b18610166010805903260e140ff887f0d1e16cc09c87ee83ff173434787a48327016402680210e7a064c1f382b70d160d2c2d48897149637b20c9c5bf03fd0166010804d0ede064c02c83850d1e04e463c87ee80b30084026819307ce2f6c04b830f0d0e1b5432c8097062a0fa40bd83e7057a0b2c162821b00b21ca42bd81ce832700840c9838517b504d609a83ea83270f9c16487ac809b00844bb85470d960e641d083a707520eac4d0804d0ed21fdc3c48511034e1a3c3ee80f50f86064c345889481eb2c9c59080f483270e0c16283ed00da198c2fd868b1b150136196804d13420e640108977032616cc2df81ff069627bc5038429154e1e6c2708037164e1dda0ffc68b0ef1064e1cc81ff12ee097c1c1842b07ba10ec4f5839907ba0d2c50381930faa16443448307094510ee1a58a070f3631fc1ad43dd8ec21d945938d9516422c1c504800684bf0e641d583a912ee151c12f83dd058a10ac3c7843b13d72d3c396c9790e5728ac528443b858a1f221eec54704be0fb438f80631279097e3b08b271b2a25d412f876512d22c84583800708be077c310806105c2277a12fc2c507da01b433086630c5618b42fd83dc83ff25dc43f834b0d1e281c3f7862d0b6610ec38e8ad6809b013419640f59a32001a026c9a1073200844bb873d03fe01341c1842b01ea1d8c3c187a3164e1caa07ac97707321cf402683e307c2097c4bb8399070603d4215c5110a1a13f45a4878481eb0e0c1cc80f506b62c9c395892a86b71a2c3cc40f587060f8c1cc81c9191207d43c787c908560cfc07a897e84bf0c141ad83370d1607d46448778809b0e641b386b510fe1a3c3c387a50a22069c6ca8b2712ea1a2c3f6872d00c6018412e825f1456001c026845e8e5b0f8c1d583a9074e0e845c682510e5a1d041cb8b33038e2fba0ffc97700420e644d0873d07560ea41d3854713d607fc501473d8b9a16fc300c68b0f6d07fe35a854703fe1e0c2888369023e180416287a30e572c8400380a312fd18063c183ed0e3e01b403186630d161edc2fd822b92f21e8a0ffc2c907da2e4403680650cc2198c51a822b0c5a07fc395873d0c01280e18283e10ec21d8c1ad8369066e046c1b382a900c2018c5ec49eb93420eac1d4802112ee151c3478dcd0f4a0fb42e687870e3e01b4031866312f21f042fd8ad693b701b433149a19b1a20641c289a10ef60e6410d83a9074e2e3439681fd13b616cc3ba49db8b261dd24d0c021070a025c18a89878f5a07244a9c68b108121fe347876690332f6c010477b8596061c1f64703830631b2367c4e10e05008601088468b2318b41cc86cf0b2236b425a402180422112014c253114d00860148387103200a424d802101c61622010c3a700421fec1cc808b0eeb1dbc338ccb910850f763bd87750ef1064e3b289ef0f9d022e31685b30b1d00a63f1802101162da401486ad0daa128c04781930c561a4c60185a90b7e225c6c88895113619c4435419386860c6c076c1dd0f91022e010839907422b3c5b4808b0b7a1f7c3c587c50686077418d89e51795022e01080290fc62da456783a7073225dc36583e110fe0f9404587c30f1207740738d9506ce2c9c129825b07ba001c453845f0096093a045c21b06860ce41b480bd011603b457d819290ff1ab45b48acf07321b2c4dd87c9087e1a4c6c5443f83ba0d0c18d869313ca34c2014c021087e2b3c3b78b690052208c40cc6ad10321b52411c3e106ea2b4447389530f1500a65b48977159e208c2df85cb10fe1e1c3e087ed0fca069c07380291456311a43fc3510d262dba411c977159e1ab436a8b690c56208c3c387c1034e039c5158c3109e213fc28786bd08be17dc6874823959e2da41a88693177a2dba40ccc370d7d10fe010839907420e9c567843e8e0700dc5d5443f92ee2da4381843f0e4b0f8421d8ad10ed61e2c4738343104510ee10d872506961d6c3c387c1034e36545a78b07145610ea3adcaf715ea2bea392c7670ec21d941a181dd143110fe35689bb087d1c0e3b487dd06a22ea221fc84104df1a4c3f14021908e0084422826f19e21eb2137c7ad0db60b241d583a9074e0e841c386ad12ee151c4c485fd07da2d4438f80630ff61e3c3e4897910210086010884683a309bc11641198f3e039c5838acb087d02e628789ea80430084422403d97da1b5a010c7ad02321ab405c86cb07c21c0c4bb854705921c942e6802117761b5c1f381790a3e301440c402196d217342bb82c9074e0ea41d5803d03a20b240108c050cc500f65b4803d01c6126c7098a6902f213c4251827d0f1e1f240478c308e4b1b2c1f0870312ee1d6c6de87250fd91d6e35682c90b9a25dc5dd86d702f2147c60388188e4b2da401e86cb07320e846de87990fa6362c40d8db7160e) (ReplayFast.packedGroup 6 0x1d962d685c70b8a214c65c87ae883f0e9c32788f907160e3420f87690b6f16f42db87c2883f23e41c6838b060a0e841cc8725083e1dcc3b0ce0b1029107e1d083990d32008420f83450c63002c0ec875b0f51107e3b587650ec2039c3188bcb009e1de430c841f02a923e61d383990efe2194405834500160764483464f874e23e432787690ffe16f440587c3159e16de3c481a7014a295c2db464f91f20e841cc892b0ee6205432787cc92570e841cc876f103b0d1400581d91342207425f87a891f30e9c47c8d5711d2248c40548e9873223a41a281d91a5e241e44484bf0f7923e6491886491d3002c1a28d5691af070c47f48958be20db241bc84b009a21523a3c04718862d5223fc70f0e8e11fa181c3030d11206635288e88cb7003c32d47d587161f0a3cdcd9514c21d144ef4799816205523bcc4850c322fd239ec5e5125d1036055840c8da313841a5803713de281c5ce46cd8bbe00bc2078d768b2f0e6425b8777017a1b442cb83348d0b378c3bb46338c2e2cd2291c00f0d9a148a318cb0714c118764838ae0896b0bec2fa43db87c21b2c1ed869912ee1eb449f84b5198200b434289e688fb0f8436583db08861a4c3994443927e0824660843b806217221edc0a5013602a43c180070bb6082434281d519fa17220ecc8470d261a643b78acf0d5a25dc2a3847d03b2110c40d41d98d5a1a6436583e11a5e10ec30e86310c6637c40ec81e7000e1de406580d507b630e2319c6ad08861e2a318c8e70e7a1f1230ec0a5013602a43c28007041e07646c4443b903a0e841ba8bb7087511f6567869912ee151c30e8799014a069c18d81c312561f4c1c582bf0ea2284461483990756019423e83368c3b2b3c34c89771a5e1874318863309ae17a2319c6991a5e18c410d89770c66069c18d892b06361f3c3cd81ed1a1602f44f1479b8636069c41846338d3234bc35689770a8e1e1418d81c303ce07644b4800717361de43c883991812301401e4631814a026c0548785000e083c0ec8a588c3b1f543cd8df101ce02940d3883688870e841ba803c80171a644bb876f0c62187400587bd0f3e02940d386cf10ae16e45e78b8680171dbc40c86930c621a644bb8021088618742c587ad10462254214800b0c6622ee2dc85ad10a118ce34c89770a8e18cc3c78b7d0eee378c0ae48198ede18c430e86930d3225dc399878f014a0c6c24e81e303aa13c452b80068e671e0c3db80a5034e34bc18d87a3183a2bea221c58b0d321ab43de8895085221c400588570b721b32005c8f909c2179400584428c3b1a4c567861d110518c631888bb0d26086c399884706ea206c5bc878a8e671ccc2c5869912ee0e2c6d983cb11ae20643cc87d3014a37c4495c0e7106f3074639481996f21e3a318c6930e5618c4356873391062de43cf46318e561a642dd89770a8e1ccc318881b0e7b0e8401e4631807a0e641d088210f1626cc3e286311be11cce34c872b0436162c4bb8547007a0e646d9472b8d321cac34389388e572d44423461d9802187418d464f906e18c63bc88b4836f1ccc3ab404d809a038c24d8589036e1f8a284c8110d622f120dbc68f036d09fe13f8840897f0d0c50344b58686350a1d9c4d509950d6e26a8426845329f413e41ff8126128a0dbc65501af1a64010405981ae25b2026c699036e01341d98810809b25dc32a804d036e01642a381ff0e7a26f41f383e90596056438f41d195f60c6a02cc655004201344bb854700b207fc0db87f70d620ecc36b815d06de24ea0dbc76f0d9625dc32a8021009a01641f084b5034e14440db85bf03a2153c49541d1912614220dbc655004212d44bb85110ede069c11486cb009a01640ff81d10a8e126c1f0835b0c62164405e864f0f9212fc073868b036d193e2a787a28c63069c347872a836f001c0d3802d0146077c4ab81b686b70b1444983eb0c9e0d6c318865e8c9f17ec284c68b0d1e1fb225ac1ff0f1d0d6e0ac89da84531b2c4bb86550042013402c81ff07c21e243b481a70a2224ec449854f0f85074632a802103a2173434787e317d628620e8c2c9043607fc02c89770a8e195402680210d960f8425a85cd04520f9c1f5817902b201940e8822d0d1e14243958c491256193c1ad472b8f0e1f04327c5110a9f153c0518c308a131d9c3458b0282b305645d7868706490746036806503a2198a25ac655004201642e6868f0fba31242844439812e0e1428942298c6207dc11441ff83fe1cf2183c687061d07fe1c2809700b2144c3fd4059860e1cf44de8655009a25dc2a38059060e1cf41f382cb057a0fa40bc876f03fe0d2c01084390a2212d435882ff165628ca25ac9770a8e0fa40bc815d0e3e26040ac84b5061e205c04784d7156110ee40c881c887320643c543b5811e0ed2183c9770caa00843b7805903fe013439e889308760d2c2d985bf0b960c1c3e987cb0f0a1f542708037087214e221dcc79087614444ba87c901ce25a4395806088770d2c3c2843b0f3637844b483cd00c2082432789e7067507fe0ff805912ee151c32a804d00421cf41828a0906de2a142e68a1998921a2c40d4a0987ce33bc15e87a91033057435886d68e7b195440c41ff8caa008439e81fe80b3195402c415d87d20f9c035815c828311640a04443806e110a501c39119a1208e1c5882286cb17741b2472d87c2)) (q (ReplayFast.packedGroup 6 0x1a6402683e707d201ac0ca81590d0e293c38f43b58df21e8c3198782857704d40fb80f503b2151c34c83e902b2252a09ac26d009a076409a8385071205ec37c868f14fa16f20bdc68f0fe104d60fb80f5001601fc026817b0d0a09b407a800b00fe1dbc0ec87ad026a0aea163c7ef08461fa215dc6f907ce0fa415b81791072122c2f2894709fa2aaa09ac13508560fa2136c0f5001601fc3b781d90e56211c136869900420e2c1ba8387057616b42e282c7076a1e943d187b90f521e0c6bf8985034e039c548893e876b0e1c1c58823076a1e1c3e0892f0fde13fc2878d7f08bd0aee15d826c876b00dc2f283510d9e24b43c2426d908e151c0c3419580d61b545d782970329061e356869914a61b541e583e682f71a641f383e9030e05ec21988aa83ef002c3fd407f8ede01340ec854704da01fc1da81f7108a1e3c3e486f90c6507de2e38699038e0afc11383eb045a07dc0ac8064876b013440487890e4a1ff4680893a80ff1fec354807e84db1cac3fd88470b8e151c15d826c858f1e443f288130f96214c0d380a501ce30746bf80070096236c0aa42bb893a1aec2bd426d8d3230a41f4815918c501fe34c85c7058e013409a82bb00fe1a1c5d3832280ff1a642e386d50dae18d43ab870702c22e9c190400b90821dbc00580f503b21a1403f8e43097e055c13683830272122c39287830e7a1e12136c04d076a09b409c43b587ce151c0e582b9061a05744c041578b8a1be40ab86330f1d087662288ff0c61055e2c081cb0f9104e637c87910c661f2a03fc6f90a8e087409c868f0f4a1e1c0d385110e4a2dd43f287c100fe25143648d9f0c2a117c1da84a280ff0d2c34c83e707d2252c03f8157175e1fbc358820911e610ec3ef4139843a1a3c3d286f9026a0adc1ed83e90e5a0e2409c85bd0f821fbc28684fd1232235c22f447d8bca1eb2215c5c5057214f466e421d8df2171c10e868f0f0e14445ba87c1038e15fc2fb8b34843b086c37c804d026220b434787c10c2e0874136872d188a1b242d583cd09fa0b5c22f825b11fe07bc462421d905a1f0430b86f90a8e1a643f28135043a1fbc215872d188a1b246bf88ac88570aec16385c7009a0fa40bd847f08590f6e25181370939087610d858b0bd6087209ac13507cd09b624584e10df20f9c1f482b702f2251c2b984fd0a3e1b6431588070cf9087615b85c70b5e24642fb821d167219e20bec5e50cfd01fe2d7826d1231002e420872b0ede1a6407a81d90a8e0f840be800b0b320f9c721847d10421ac403f86d487970a5c0ae400b8d3200843f183450326002c1a283db108505f6395876f0d3203d40ec854708560c14721847d0f3e1ef40d3834b02fa24dc0738a2b183a001c0168bcf021505f63de83e7056e05f42d685c5111227dc42b417d8f7a069c18286990042148c1e583cd00c21244540804702fa1f62291c7bd06961a6401089ef0da2281c43888570a46222223ec699009a1ab41c3892308871b541f383e9052e01ac5d78195859e1c840ca442b8fc61cac3b781d9068a002c0c983450d320084215847d0f3e2224052844288fb0d1423e442b8e661ef207ac83b074e1fec1d08811108207641cc80f50ede1a3c026842b0b9e107c34286d10c9e1c9472087828e4b1be44a44685809a21122e7c04d0732173c04b8385108a1b4418a864f8df2387430b8b07188a18c645686c88b9f0e64347804d0fe21b443d285cf10d216ae37c864e885701341cc81d90b56107c3b2804d03b218c437c8581039610ac6cf86c90c2e2db46ca87848c631d94026883718921eec1a589ef140e21bc2918886883f1fc420f87868b5707642d584bf0df21a641cc87650c621e94434864f8f8216f46228b07115918c61cc834b13de281c3f486850fdd16f65ba87c08b5701343f884bf812e128a20fc6f9166a365430a845f0a22367a07ac1d907c203d4278841f10ca1ab425f87e71caa1b0225fc3a7083e1ffc1d0881510ca217c3b781d901ea13c41cc8345103a34bc53485ab0eb5107e0ec80f5074e107c40585bd09e20e9c1cc8acf14d21e241c584ff0a1e2d243e1441f8ede076407a84f1083e220c25f87ed070e29a225fc399068a064c0058843097e1eda20fc3a110221dbc0ec80f5083e211c2788630883f1dbc1cc88f9083e0d140c9838b0eb518c634c802114d224dc1c38c3c8b6f002c23ec47d1085076634c86cb07c200244bb877281eb03d44204193868a002c0ec40f587320f843b785b703261074497893701ea37fa0c9c5b703261dbc41d83a7073218c42de880b12461f0c567878901eb069c07a46318d3200843188847074220441cc86d10c9e2b3c39285c70f4623343c14725959e0e6436887c9160e31243c181a701ce365422f804f0ef205542048a288c9f1ab45a8892a8c63248c42345b78ede0e8447c864f07160e342db86310ec116de1d385b68c630c141d08399068a1c94318481d8b5a321c25f8860883f0e841cc88e91039064e42083e1083e241c20e89371aa624bc0c98dfe927f055460e8bf0925f24dc135841d0fe60e344954907883e0e9c34c89070ffa1ffc3ee880b0b8a1ab449749079076107c48383a10ede2044423869907321d943568b51125624be251868906121602495c7c10f0e064e0d380e70325241e1d383991aae05f42e287650ff905f6697817d0fe5) (q (ReplayFast.packedGroup 6 0x26bc05c417f82361f4411587cf0f86195429886eb00c206542f98a5f066e117c00183430a1e121c02482f50ada021426a803e80d705fc035839902f2060c0c787c90f1e36541b3825b107e117c287804f044505fe035818d02fe0d741cc802104421a7444d89bf05220084424818f03061e3c07184b106d234441b3826b02f21ad424d8b2702360a5c401806115aa09b214bc36902362c9c07184b11a220d9c13581790ff6010e56a8a5f000e018457686e5015e010c2ae815484db0994605800714ee363a111cc0102a90886035818f030605e41cc8021107e1e3c424883d1b2a0da41b3811b0a621bac15685f308be143c03084a3009227b210fc45f000e0746287804f16cd06562f98c4c80d706541f6806b00420b14161821f093a0d741cc89bf02be058c5f184f3107e212441e81d11089087e1cc83a5093a0b0c383874f058a0084279883f0a4e2124422858703a220f2035cd3300d5073627c849c80d701ac0cac29507d901ae251839900d60e940af81630042038c1f68be301de32640ca849d011e0f8427881cd0442088c2c08e130d2621ac4428c1712be21d20e6c783043e1ed40d582ba832b023c0ca826f04d906560e6819484df17e42df857a84db08ac0ee831b06861fea115c7db0fa21f5c3e781d18de6257a0e6c693087e2012035c1d1011e0d741cc802107c2038c1f689bf063a073410d8e1306b20c6c24e8367037a09443a584f30a4e161c03581e716521e3a0e6c70f0e4622ac1828693039a09fa10fc7830f462c9c4bc8afb0e75074601083ed05961274031839909e620fc422878f10920da4379811b0dca0d9c1568060832b1a4c3e9406b8fb61f443eb87cf14be329a010c26f02ba065434c81d107d205fc0bc83e700d60084026849b01c61ab453486d509e20a5c13e830311550746196802182ba2f7442381950d3200841f4817f030605e41f3806b056e01343568a6913121b5427885f7052e128c3c7808f02aa053c08f81d1043e1f2415f87ac843f087c5f841d18606086c455402182ba0e9c1cc8bdd045607fc10d80210f3e202c55d81d113ca2b2a0e8c31b164e228a010c30303fe1a645ee822b074e0e64010819512ee07440bc8119131217dc3e48c0103ba0b8c1d0831b0e320d0c3c441d183fe1a645ee822b04360ea41d583a7073200840ca804d07da128c15b88ab011e018c13689890bee0e843c287c3164e0d0c0e843a183ba0c6c143834306d2094c4ae8788845708ac13783039a5e3032137cbdd108d08ae34c897717ba0d740ff8399045605e408c819514d213c435683050946023c13782bb8f061e8c6ca8b071799046608c87d8845706540ff83a70576018c60c878304561e9a15dc1950d322f7401081ff07320fb415b826d0d5a0ea41d5804d11560c141ae826f87560e9c34c830284db1e7c3ec8b27160e22d43cd419583fe05743478195108d089601a8084832b065410ec375102106560ae868f108e06540fbc38b0f9106563c78699004205744bb81950c0e18640fb821c80cf019c455421d81ce2b2c22f84ff024607620fbc9550bee2c1427880e703ee05720cac69902ba25dc0ca84ff0a1e306c073845f116a001c12d804b051906560738699004205740ca80e703ef1a644bb8d9d000e04e604f813883b3054c0a7804712a1065608d811f0327001c0c3c04b03ce373a0bdc0e70236047c003894f14b5057624d80e302b316243f14139986206ac4a840f591ce0e2c4b340ad88da2a5203fc68b001500f6005868b108e2b3c03f803d00fe02b407a413585ae1f2207ac83907520eac02681d90a8e1744216806908fd01fe03f81350d3200843b7800b03b2151c3c187a3034e29a407a84f107320e843d480e7160e365422f877908da1054003809902a901fe56781d90a8e01fc0ec8547015a04d43d6813904de002a09cc1c507520eac15f83ed00ca166c11640ad8d3200843b781d9015a04e20abc0e70f8500f6356869903b2151c01e41398d3229a42788a5307d2147c0bc8b16815b2b3c1d383a1073204e43b781d900161a6401086cd026a29a4278815902ae20441d3839909c21ab441e815d0f8602b43c4415d8d32034c551833f03ea38f442141578f4e055c3d441598d3200843b781d90f1e12cc0d3851f162d04e60ec854700fe0e8409c881082af1ecc4c880d3008104e61d3876f03b2002c09c81570d261f720abcacf0fc61a640108193068a16da09cc6990d5a29a42788acf026a008434c83a907561dbc00581d90a8e1e3c34487ad0946069c18482bf1c6a2c5c032851f044a08b425986d303ea163441e89d1108503d6356804d159e03d209ac847026a07642a38acf030d01fe34c8acf00fe294a09ac76f074e0e6434c87fb069627bc3ba8597107903d634c844280ff057402b894a801720ec420800b009a076436583e10ede09b409a815902f607dc37c868f05760dbc03f851116ea367c36487c516da048c6568d711b2901fe0ac81d904da04d4365804d001603d43b7807f02f607dc0ca86f90d1e0aec1b787850f16185c1718c45043a055c0ef813908422c3a15dc6f90f0e18cc3e041f782f60f843ce87d7034e144434787f106de153c40f4195876a1eea0bdc3e104d60e0c0bd86f90d1e1e1c4a28511166a367c30a841f08be048c6b88cac82b304d40fb80f5001601fc0ec85470576) (ReplayFast.packedGroup 6 0x39401280210436077401483d107a62d04405887b072e2b2c030818f0e821cfc03182e10e322d5457487170be20d8c0ec83eb09e211bc2a986230caa0b3c02b8293185a14a2014c0e702620da41b38d950236094c12d811900522c8c565802a82330d9c12d825306d2046c6ca8b2701ce04c460580070057117c030804b005611ac0bd402987c2326c28f8028815f00fc42380e516762592024c1f701c900fe0b2803f01ce04e40248969079e2c1c09e40498272039c1f080e300872f2c45a873a807f05942a3869301ca00841f080e3007e0c741e7804304420e2c29887bd11060afc08c403f81ca059434983e101c60eac1ac83b5055a229c1108961007e0c6c05781ed037a0db40918a7d02aa012403b845f0ae21bcc36e84b4815f038c1f0835910620c6a01fc0e501c60f84349822112c20f4c15688a70756009418c80af013e001c06d814504c207041b681f5042e050c19080c10742133426383b3184616742cf803f05ea272c2b3808484c30d8c1308151195a28fa110c2ad114e0d9c6ca836907c61b9c130811b00061bcc22f806105ea0bec2878049090e15b40428475089200fa0b2c16503ba25f411083d107a6018445382e10e8d08860b2897d06d20d9c6ca811b04a6096c03088a7008e08820b2c0e302ca0d0c4a683cf12ea2c9c4f280dd0a620f8a0b2c0e507560ed415688a702ca027c08f8a7d029d059607283ab076a0ab4453802501c6228c60083cb05f2016c06d83e506b60e84060832103ea07041b1816509fe054a1adcdf306b6059410181c087cb0d9c6ca816487970ab4453800707960f8e69a836687972c244b043b581ca147c29885870741054e0a98073029d0eae3ea880a828b143c27f80af013e05140038da308bd0ab61e88367055a1baa1d0c87107161f3a015c02b03be0072072c02101ca212215dc3cf1021093e493884281cb093c34e83a101ca128a14bcbdb108d093e127883c84db11dc32e425d80c2258468e424f82ba00943478693049e0c74136825d111a33bc3de8abb1a92229402d83e907ce05e40c1818f056e0b143cf887b0fb2011c0ee831b050a0a3c56585f10c46095c15d425d8d1e09b43498883052e097443d42979846329c444862b0d361492136c26d052e1a4c29888410756210c47b8ded05ad0eae2d682d7977a211214bc26d049e14c4611835b0de6257c1e78ca70c8614c43938c2507560e840bc88b709e22484562424f84ba20fc34788470a620b5c34983b511ee37b4601802507d20f9c127817907561e7440487d7052e204424e80e709e22f2c61843b585ae1a4c44b8c0310890b5e136802518461bcc653895f076a268c16b43b58c8614c43798427099a05cc030849107d2298c24e435b86b613321d5c18307410d6e1ad84c687530bf417f87f6874300941f4432d8c12186c3028880865305a41ec4303806a114216bc6f3091614c46ef4139823e306c09c40e581ca12da165c6110bbe19da15dc4590a1e01245b242978d5e1a7c5e24291922619f2136c83f04bb009445c424f858a2112115c2fd0ff508963768b7482f705ec1b440258db6009208cc80b02620d9c1b48d1106720cfc55d81f50552171c11388a7038e0462111c5f3055a1932012cbdb0049087e0e3822683a31e7c287887a804b009442341b990e21a3c3f441418092122407382e90652186459389df0282001a012c6db004906360ad8bd0804b00943f1418785ae19f2012c02500422122012c025073206340c381b90d5e0dd461786c0837306e43578375181e21120dcc6af06ea126c07186f30372257c37386e5165e147c31d83af0d821afc27885f703a20fb40bc827d16a6139c10f87950f06273c5f1421f82f21244651805b08be1ecc024817e83a3124437982b70d02126c0e881ab0f1d074613e8b5308fa139a0dcc6f30dce1b9429a892883271abc5e2418d830e0e6c3fd4187804a20420bfc99f0449059612e826108be229c030850f1abd009659d802481730d9c12d8369023636542a386b507c22c8c22f806b0e0a1b9c28f8c9a80d718640c3402996420da408d8b270d6a1bac37387050cce064a012c06b07160e341cc802106ce009443e87db0f422c8412d82531b2a2c9c003845f114e0742012c39900d60e341f283e300521e3c1b3836907160e346ca8b27023602e43e888031642096c12980611816001c22f80470d26079c18d83430f6a2d5c5c9801f004a0074204884e81732c9c6ca836707160e3435a802101c6010c590825b04a602e409ec979008e229c6ca818c8173229c05c404386ce0da43e1813d096234446ed82a9114e010a09ec7c31b2a0d9c1b483e104461f3c0bf8531055a2bb2014c06b071a1e3c071839900d60da41b3838b0d6a0f846ca8b270236087c09e813f037203041158b2104b6094c0b2806b0732087c07186b5071606e4060822b00520d9a115c6b507160da40dc811b06ce25940d58be30a3e34d412e806083730da409f813d02362c9c6ca836707c2088c590825b04a6229c0b2c00708be06e40b281e700f22bac38c422392ca1f3c29886eb055a229a10fc39900d60da408d8b271b2a038c18e836707160e3435a849b07c21f24590825b04a6087c605800700c2079c460831b00560d62021c36902362c9c1b387d100861f0a110ca9302a90636003845f015e093a05cc80308be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3432d4009801e00243b7865b107e003c0048825070e063c1f682b711720e643c088491766327c6e388110bee028450184138d222102050c7c901ce02845838d95000e117c0258a5b0fa6104c4ef87ad09a211dc0f48b63085a20e23c0c6b51bfe003c004883f0f1e299467a87808fa7039c05088df000d1f4617f830c8f9f0d3c43b41778a3e05da07cc8d3040a03e4487474b8e9616323e5c2df1165054e0a98951029d1f16065894c8f87179468a425b84b6182c14642478406091a397c1af0e5d18fe2de84248c632f84318899b0c7d1f060d7862e8f770d143148a9f06711ee61c889228e6717fc39947b5853e18da3d1cbe100c11e6e1c880248f330d4c524475d8b3a1b92072c75d0e6e09d408d80e48f2f1d3c0cec19d1335033621180cc8f13134c2f447858b3a1b8a3c1c5d90be91de62eb86fb05da18142ec86788eeb00c4089476591a6044a1d0c3a1084e33523b0c2ff0eb70de41864757817a35920b9cccd0941059e06d817302ce0ffa3aac91506d11d3e3a38cd307f51d2e51386d288570f142154071871e01c23a3c34917491d0e1a983f3067a242a170c62d001e0b82032c38307da0714032431386f20c4a3a0c3fd0546059c4db473f88d60d6c0ce87368e7b0bac540473b800a095c07388c485f709ac17d473383962cc2396c2a304251cae532877c8e4b13dc3624723838e3022390c38f16b5104e2098dd882af1fdc0ab87888e3f134426147198122316238bc2c10cbd0c0e2f2848f06051c3e2dc8c7c8e1b0e4c28947078c860f1c374458b8b162e02111c58b04450ece1d98842848f091c42147059c3e210a02bc58b00ad1b7640c88428db326a442146d3940e210a368cd69108514e629c88428083162c02046cf9a16210a366ca7910851aa62c58e4a8d0b238c42146839316210a333ccf71085194e454884286cb0d94421427384e6210a327c58b1b35132e26588428c9b35fc421464b92de210a324c9911085191668688428c4b18944214641992e210a31fc997108518e663788428c6b2efc4214633996a210a318cca5108518be61d88428c3b2954421461b8b16235230bcab7108518264ce88428bd7249442142118422210a103c2071085167e2cf88428407080c421420f841e210a211c4231085179e32088428bbb192442145db8c8a210a2ecc6391085082610488428baf176c42145d58bae210a2e9c5dd1085173e2c585ea8b83175442145bd8bb2210a2dbc58b119108562c582148b6b162c32642198b1608622d3c5a71085168e2d188428b4b169442145a18b42210a2d5c58b0c95167631f88428853162c214459b8b16194a2cbc58b0bcd109e2c584268b1b228442145858ba6210a2bfc6030ced15c617685e10d0115761ff83fd05be0d5a24bc37911c1119e23384968a9f02241c4452986a60d6c1fe82eb1229149e1a4888a8a4b01941f643e38d5e0f8a291c3911a51132601b80d308da243c46944b9969a25a446944a7894e12b408a44b587720d9a243c4f30bf228942be830b0d8903ee46980fb121d11fe01b8353049511f60698e1688db1364544446b88060ff4172891488930bfc5ac4443922a018421fc11b06d110ee178891488670d4c1ad442b8dea2704419406b840201aa09fc8c703ce094c09f828a883f1c343ab441588a2042422643eb8bfa2d7a1f2c6b111d50f8e1bf89b0879713e42e043bb88060ff41e1890a876f243c469810a876b17fc2bd429b8696032c56c8832845b012c3cc40e583ce054201ec0e5007901961f38227045a056c14d80648767176431c867887570e440e285fd199d091e01b85dd048d0e8601b84d30696034c3414397801e130c4d3853700110e262768a0a802b00542368420819b0334264436389ee09821adc40307f606bc48a43599a0e34221a1c1af08050c861908af11b090c863f983810f0d0c66060859085f3003c34e87e885eb2dac3e342e18d62307a167c6e505730aac2fa42ad8d5e1a2212ec96104ba1b9c0b8836884c317f4128c3950d890886247867e843b056c03242178776348a0fbc65f0cc618bc03641ed85fe072c1bb830c83cf231c1298da88143028430e41dd8bc228ea0ecc18f0aa6058c12887430e9614a434e81dd06ea07620eec2510e861b0435781d991360eda0e0c5c50b0105ee2ff85c716c103d607a88350f8e0dfc40741658b7e16120aec1b111a600220a2c69d0b72164a0a0c341066d04f63aa863682730e8c15c8c708233008441d40bb8c221a0205cc39b07d102be28f84b880d7075c1214057907216d4421402583962a6a010c021004a2122024c34312b1010e1b7881e807f296c003402b80561e5c3e0402b87120e0c3c3402981261282012c15d0d1e009442380e5071a1e3a012c025108e0874072402581ca336c3f18025007e00a41e7897500862c1c01580490f7a21ec5918a61031e01ac6ee4049879e1a4c6ca8043005625e4583897500920f3c05c404987c221d45ab845f02821c146e188790dca17e45bf404381ca00944b2802b00921f643de82bf017500ae1e78b270686228c4f28bc9063500a601f80af0052211c01583d107a6010c59d88028087039c098802507c2038c021873b03ce2cec07387b5000e2b6c0c4832102f237141f54043811e2894605402b81ce0f840718b27008500a605780e704d600fc349835d0262) (ReplayFast.packedGroup 6 0xc466f42d981f61a741a582d90dee308427084dd0dfa0fcc1fc8a9f006209041258201066616a4085808f112228ac351884b10c61c3c43346a39a061e8463e879c8d2f21bc4398b83102d0fce16c86fd09c2308407d869d0696242c3a183f3019e08dc0858c0110050b6607d834b05b21a5c48582eb0e86033c32b8201046e042c62d84e28d2f1a5c34e82d901f60d2c1fc8a9f078a00c42a3824b0d16165a34bc0fb06960bb449786fb153e00c4120824b04020ccc2f0867502162a0400888f50d2e18a629c800685b30d2c16c82ed0f850b6626f803701f60d2c314890b05b20bac3a180cf106607d4100810b0a8e1a3c04780cf0d3a0f841a586a30b66128c43146a38a8e2594351880d145118a626f84c9006e1a7407d83e10696038c10d83f908fe09041cc8a9f078a0ee419985a90bc607d410086290a8e1a3c4af89650d46263c5c28131125125965da8867145625924afc86f12be21ca4b2c9fb0f41257e63d886a8d471a8c431879d13f61fc24aec5b318f92566274853e900727e460883350a8e07d426e886710ca212c431885b0d5a200c3a94891911a2244366c70f10ad1a761a582090d9a1a744ac82408d3b1a744acc0310c5d223e36a857d0d62332a3a5c34b07f11a760e182730d9a1d2c13f869d0696082447f86cd103e19c4317833b078a00c4065888f04821ac44518bb10fe11a761a5869b0d3a08244e9886e833f06c40cf806092af13e43ce494b804201fa194c6e30dce2a344b082b3065125260d8848d0ae5062604c8b2712c20f441e981a303111b7614988aa8407080c36e44cb8dba132c0fa80bd11e501fe346807e928f37942b7848b09cd24fe26d848b0ae924ee22c8485141e3792499c76706f61dfa3ebc4e1161503963ce87d701ca207a497c35305da0fe2496c2d911a524ae0a7801102a11db6478876d069a1d8a494c7a90ed6203c40f878b05da1bec6554927806e137c08a492589621a7c64f4921984206cc20048d5868e1bf41dd88d50342242c1fd4907868e0bb44838c2107f5241e61088d491ff0d1c1048d6c8837121420d48f98c261a0a092c1250ea923de1c98a6e91e7003c51848eb812a246a3a6c03710b1195e54f8aad1ac515a66108568885b17fc362416198422be209ec777096e1d342c785af00d210b40b0829d0cae04f2474c5e50916115a430c46d01a6057448847bb90c215f229cc09b01961eea06ac0cb01322b6406a806084e709cc065853891cf16e42c748e583560182427c4d5109d214e2968784909f122c298884f0e0e214c2b948e3854a2f9246fc5e505da2aaa46dc56f08c615ca46bc51f11ca14c2290c5210fdd235654f81b5077522be1bf88ae919b10942d0439f873e314a464c28f050e01cc499428b93c20a2a463c45908ba188a462c34f0e7d23060d081b500c114762ff8b308887367c28e8d99088522de2458454916b12442b948b383f216ec34d85928ad312442b48c34915b06b427f8de49047179441148a9806a0912453c99f0cfd11ae23583fb036a24520a9c12302a5229627e88a18a1a117a44dc6ed09fa117a44bc0d3069206cc0898033153e27e22a0c4ed0a81206661081b50342206244ac09502e515fe2ec857e9117096430682868e4f14c437987269113141c443c4fb08bd21f6296845e90f700f441d42158376085243cc4850ae921d6186831505fe21d243bc5cb0f5d20b637e882c90eb205404b878a8f2f017c5ae4043807a013402187f08e8f1e5c3a340b78286004423980b70252225422f486980421dba430c1c30635214e0d08060909f12340da85729087266c555483f890a141c2b548378922250a38fc4230e3d20c62b780810ad520b628686c89047122c340446188aa1184229481d8ad615d40b581b5103301844cd85e70cfd201e27081b30ae9200e3508b368fdf1a8425947d587c230aa3e9c3e11b5503e61a980f88e970d4c3a5479786921e5a3a7c3490e9d05fe02d817e8cb7179432d472f86a61cba066c4d901991cf60d7873c87cb1a941f244c9869213221ddc34707750b2e24182ca804b0e0c01247818d6a208a383c6f50e0d140e2818cac82bb01740ae432186ba0c82380c5e115cd103626f840c80131bec00445478a8e1c02271c54709c513962a384e48a3b151c28e451b8a8e146a24ac547092912662a384988927151c24945418a8e150229fc5470a7d150e2a385428ae715cc41f456d8ada20fa2b7c56f107d15ae2b5883e8aeb15d441f41b1836220fa0dac1b5107d066e0cd883e833f067c41f41a1834220fa295c52b107d13fe27f883e89fb13f441f44fb89f620fa0d9c1b3107d133e267883e89af135c41f44d589aa20fa270c4e1107d15962b2883e8ac7158c41f45698ad220fa248c491107d15862b0883e8acf159c41f448d891a20fa245c48b107d157e2af883e8ab7156c41f45338a6620fa29ac535107d14be297883e8a5b14b441f45318a6220fa242c485107d141e283883e8a1f143c41f450d8a1a20fa240c481107d1bce379883e8a17142c41f41a7834e20fa0d5c1ab107d1446288883e8ab3156441f44dd89ba20fa37cc6f9107d1bbe377883e8def1bdc41f41ad835a20fa26dc4db107d1bb62ec89aa80131bb437c80088dbb108c2d2465b85da1e6201fc78f08ba116c3e480e70a92181c01f40a187621b72004c009108e)) (q (ReplayFast.packedGroup 6 0x25343478781104100ae1a580d3123a00ac3ef8945190a027603582d3000d00ae1a580d3123a038c4f7894d1ac20cec1e68061041200c41d0802b013a0e1c07c402b82620e1401587f50fce002c02689350fe103e61a580d3067608241d089ef079a35840308031129a247404e800f02ba042c07c879f0f26252c3d040f9869611f204ec78714562b6202ac9fb1075006e02a801a80d70d2c4e9820501a901561a5803110921f1425480cb06960ce41cc87c50536042c64289a2803720cc4244013805a3512008c34b040201ac6aa899e801b1a740088013006e00340eb88bb0d3a004c11b80bd01a6004400681d701f500360088013046e032c0068006802700441a580550026034c50082d9123a2d1a009c01100260c4c0658101168e04040098313019600445388013069604540d281010036027418980cb017a015434e8011038606bc32d842b000e078c07c87e913f61e520d7c0130e5e0d2c08a81a502f21d0c008831301960404197801b013a1a74214805501e6242c1248597089e11dc24c845908b6001c09581df035e1d5c378855709ea13cc3cf41af878216ac15a875504cd040600881d700260c4c05e8055069603cc48582490b521a7407dc69b038612dc2c0886a81f303e4290810081f32fdc42c409d8026006c1a581b30e69004e02a834b013a2e24009409d80aa006c24d809d0cb6138c483409d802207540eb81d301f601541a580f31216092434e859709c20fe41cc83c50772129c34b809d170a263c40f409d9bea1fd2009c0fb00aa0d2c079890b0492006c24d869d0022001c55981e50026112c27184910b2d01561a58011045e0154199820511a60fe2009c0130ebd015610288d30402006c16c808f00aa0eec0d78a2b07720e640fa869d037603e437d809c81f31a740fa8399077206ec07c82330476223207cc69b01f108ee57886ad14d21d4c4ab4233877206ec483823315e22ff2119c01103861e7c125882083770f1442441af8022005c1008a2b0c520ee41e283990d3a1fd43ef86b10ea61fc448386fb06422fec3f9409d8d36027407c881e813b1ac43a9884480ab004410288d30375006e1a58055121a234c0d7809d0036001c29c80cb0fce0b6404780990f2608ec1198334847700440e183b904962052119c011037708bc3a5401b80aa027448688d300221a741a581e50036005c00982d90e86033c069890b00c210a4124875f066627042b384e30606103204ec1af121a234c008834b013a005c16c80cf121619d412441af80220d2c0dd8cd9128103ce1e1833c813b027400340558d3a00441a585a9047603cc26485e50bc610a4206846309be335c02a844f08ee08cc1db80070e5e029c04786950022070c34e81d3035e0e641dc8445094e15a42fd84b90fb515a600881c30fe2207c125879c89731a6c316888e894f22144408b8310351116598888512e222020d7c1af0e950ede54f8afe86270d2c189423386960f1457f40558696335c26f85e30bca1324008823304760cbc2228405037a074c1db8055078a279202ac4c90d3a00440e18055035e234c54f82b50c560d9c48c888510d6206c3588b2480ab0d2c49380a700aa1cf455943b78d3a0d2c0d983b7198a129c05385750ada015437b85450e7a117454f80610b560ad2231c34b0d3a004407984c90bca178c206823310b6218c42f84b908c512f62a2856c897300440e1869d06962cc468d85fb10ca1f3425c81d3102a001c25e80cb10ce359c19a446386961a7400880f3099217942f1840d036602ac06588a3000e074c2b4440d8852078c00d801703be15a426f840d076e1cbc2278463093115a6431885f0fce35343e640f3802208cc11d869d0696165435180f303ca005c009859705b210ac069886710b614840d98921022a2a7c2b48a8081e70044119823b0d3a0d2c00381d303ae274c2cb885b0856219c29081b31242308454f8b13092203cc39e46a38d3a0d2c0658a01066a304442d83990772219c40a85210d62241c3a988628b2b02742ca874d0d46001a3abc3c506961b9c200853f03651a8e34e801103ae1a8c2cb474d8b2a1a742138cd5107a02741a5874d09ba0edc05380070366004411d869d0696074c0eb85971242308454f8491162a15d23a6c5210d391656008834b002e0edc34e801103ca165c2ca86a3885621222cac69d002207942138cd50386148448c886a876f06cc26e8114813b032c04e82d88627243c3b242d986960eda125c2ff062508de008834b046200c454f833481f316cc2ca40f380aa11c449d40ab806e1384089401180220eec49680f880231a7416c86a3040a234c11b84290e86080400880f3015621ca11bc34b01a61dd432b40ab811e0d2c60886f70de227f40658871000e2894055885a81e70b64351820511a6004407982370696033c125467586660fe211bc34b18221d3408940f38d3a1a8c0fa8144802303cc34e8757002103ce351820511a60d2c16c8113046e2ad2008c01105b21a8c10288d3069603cc0898cc504970ccc48583f881e70d2c01b80310cae2132008c2d90d460814469834b0022044c01886571079004634e85b90d360b6435182050e86234c10081f50696032c06780d301e6242c0308007049600443af86750b2a21ba3a1c8d306961cbc4d2810e8d470d2c3a1824100622a7c07c83f887e7) (ReplayFast.packedGroup 6 0x320c28f87848d3b167437a847d06420b9c10d81a90d3a27342b483570d2a117c13e84e90f091d7637a875c8f3f15d46f2852b09cd02ee24280ba895b094c1434023852a27cc078818d004622aa21dc4270c3908060e2838f1921030e061820087430e8421d835a87430ff40ce835a802b005404242498742092212cc2590be90066256801918d5134e3fc87ff00421da2169c4d30f9107860f087c88027004c3e4426b84d60b4a04dc09b0f911e764ff87c88f3309ac6a0479791f21f220c3c1870f9106260c487c888d711ac3e4428b85161f223cac88b0f911e4e46287c88f1b23243e4478784d61e5a12dc25b0f911cfe39f87c88f031f3c3e4473b8e761f223bac94f0f9102de13580b68ecb1f2c3e446178c2e1f2209fc13f0f91193632687c88ebf1f543e446838d061f222aec55d0f9108b611687c88c4b18943e44217842e1f22106c20d0f91079e0f387c88eaf2c6c3e441dd83ba1f2207ac26b01e91c0638087c8844b08943e447498e921f220cac26b03291d4e4ad87c88e9b29143e4474b84d624da2a4c5490f911d161358e06882310443e4474392fe1f22073c0e70f911d064e487c88e6f1d143e4473596d61f22398cb190f911cbe59687c88e232c843e4412984d604a2383cb3d0f911c1665987c88de309ac62646d7936a1f22351cbc70f911a765dc87c88d2f2d2c3e446758e6e1f22318cd7b0f9118a65a687c88207040c3e4462784d6297a310cb070f91187e52887c88c3327643e44613926a1f22306c26b12c5182e48087c883e309ac0f84047808e1f22022c0450f91095612a87c884f709ec3e4428185021f2213ac2750f910ba617487c885ab0b543e4425984b21f22303c60d0f9117a630587c88b5709ac313404b80961f2212bc2570f910b7e16f87c880a709ac02942f384d60bca17bc26b05ed0996135826484c709ac1314597917a1f22146c28d0f910a2614487c8809f013c3e445958c3e1f222b6c6210f9107ae13581ea850f0a1c3e4428f851e1f222b4c6070f91159e30c87c883bf077c3e441d383a61f220f4c1e90f910b8e17187c885cb0b943e4454195161eea29cc50502a514a626b856e8a4308fc2d144338fa61f22129c2530f9108ce1198432853b0a7414f84aa850b0a143e444e38ff2006c3d541af9842147c29981af0dad134e39b83fe810f044c0438114899306cc1a7816182c21f22262c48b0bbe1a0225cc7c90e8a061a254c5bb0d3e163a1cec5fb16bd0af66dc839f073a0af438944a7953e0fea24cc52b0add11fe24684e688fb2b243e4446d8c261f221b8c48b06e107862f181e108fd118e286889a88971bd431841d189fe0742222c48b09c2206421584e90ae510ae2458806883713842b741db83b61f22206c38f14fd0ab600782ac879b0bfc1bc8a7e878b07843e443b78cfe369c24a8dfb00ba01f41d0c9410431074622f850d03a10dd62fe865e86e7172c539431f8d3e0c7c0a2430389c2136c1814371833e15ca1aec0d30692361c6088afd10c10cf657987c8866b2e543e44321877e1b92189cd250fbd0c0e3f380210ecd0b9e17387c885b30f441b342a5854a1b92169ca5f04c60aa42d142cd868e38a44244071812201c2161c4cf09850ad63d9876319aa1ec20c8c19107da31541618710832306040c8871085370a7c4b940d581aa009c385873084cf066c472424b8916106a11dc8cf0f59028635880a0846f0ddc45f4233925a14a2117c2070f31080e27081b3022905c627681710a7d08061d2832483cb008400541e38dfa1b22085c10b017a16420eac59d0dd501be32f806f0cb906be4cd8ac6802b005422b417f8dfe11b2024c4e100ba01220aec74107f50406610882281f717b4466406f80de0b3207cc6f50e0e23046f240d58b1e164c14e81fc8157174c10140a9891e05fa04ec52f1bc900b62f2802c81370b8c3e1406b8a5a13f46f240598e0a16742de84250b4d012603086ff0362291c089402d806e138445b402b89de117a00dc34b107a035426c801b084e08244e9401b907a0354269802d013a0d2c50082050092026c04780d3099a147c1cc8059005601ac054801b13020c3a054c7e7007a1fd2035c02d107a02741a58a01040a012404d806b01aa134c02c86cb003620ec07d8786805b20f4069834b123a001c41e80d301aa134c055805900560d2c0168101101a03e40bc818b02161e4c04780a9007a1e1c3d0894d061e0bfc3c54101907a00b406a84d3013a01641a580e3040a0f54152824103ca002c42440f980b220f407c809c81f702ac27a8059107a00ac06a84d3007a034c26688d71091035641e80d5013a05e402c80f98056383206ac09d107a034c1a58113006e00c44e98205041203e403040ab813a20f4069834b09ae274c102820901aa244403080ab01f305d421384c481ab00c40d88112813b27bc41e4059801a2092024c34b0bd2135c06980d5011a356c0b784ed0a822534096402b8696034c48e800d0056027434788350f7e012418d87c701ea228c1ca80590f19027601580d3001a0d2c3f0800f013a203c4f7894d1ac20cec1e6820900c20e84018815d10523004085409d80560d2c069891d001a0d741bb8c9d013a1f1a015c34b01a62474015835d06e60dd41b880f9130602744a240f98d1e1f6456580488057034c1a580e300561a4c34a800b1092))) (q (q (ReplayFast.packedGroup 6 0x27612a85f4812714ac29440198d1a034400c878f0ede1a3c01584a317fd014e01584a30fce1c843d8402b812602443f340298fce0ae442f40198032212434c80d10ede00a437c84fd00561a3c34686310d1611640d68bff0d9217dc04e848b0aea379426a851f0a5e13b44cd8053029e05441ff80b715c6241c420812109661fa2090c1cb0e721ea406dc37717ad027637c802909fa00ac0d6809d0d920344346868f0c62116400c879f092219cc02983ff09da048c08e8121153e251c1ef80db06ae10ec26640d180521be427e802b0d1e18c43458655036610ac06884d7084a08cc36487470ff602742fb8353020a053c276811d115a266c337866907fe16841cc82a50c1e2b4c3db42a58b6216bc3d7423384661e3a04ec02b005213f437c86c90806266c339809c84671a3c3f186f9005213f4015842b0c621a2c1c78953039608cc3e888108467072c11986c90bee0a942be40d18df200a427e802b085606cc347868d0c621a2c22c80191092103c2ba856f084a124429784ed13360184029878f0d9207fc3a783ff0cde245415785a50fc60e3c19480d10f6d0ca60e5887480a70544495805280571a3401541e583ca1b6c3f042cf9a2213ba15ccc8719c904660f2883a80571a2c01540298d1600a207cc795107500a6014868d005720ec34680190f2a2122014c02901f200ac345820e80571a2c07c80290056143415c85c70b8a117c08c87ae857316a437c84630f6e122c5b1402b8df21954015832d0d9100ae07c80290b8e17143d7811900550a965b187af0b8a1eda107c5ad0b761eda07cc99901f21de417680290b521be4340848508bd03e601486f90caa16e42d6832d01f21a2c4284029805200aa0b7c1c71231046637c811881a303440b78a970fcd05be0b789050fbd05be04b81c51235034610d80338fba0ea4674830c805305bc3c786f90c0a1a3c34680190d161b2427882b9059e0ca410783ff054a00a43e4876f0e8e034401983df02ea0dc42128533089e0ef43ff45338c0a1e0c12f8644889f12a42e78ae4877b290c3ee40d18ac6138433e86810b9e1762014c3290df21814364820f08060ffc15c84f102de1e3c347868d01a21dbc1ab83b90052245c3f340d18c0a1be4364820f07fe0a94345816f00321d1c26b803301a20f7a194c2cf0c0a1be436484f10d1605bc3c7868d0d1e0adc4cd82e706521dbc3a38bff077a1fb43ee81c7089e135c068444f844e07d40fc86450c7e18ca1dec0970e41034629980d086530b9c07180290fce33e439042cf8c0a1a3415c87b10df21a3c3d286c909e205bc56f4033841e0ffc48a83bd092219f434085d90be633ec2e7836d0066270c08642b98d1a20ec17686f90c0a1b240ff876f09e205bc014878e854b18f415c420f9182159451c41ff83662a0a0b7c6f90a22367a08cc48b0b7a1bb207cc2ed104501ae14e89208057117c4cc882c80330064035861510fa07fc01586f901f220dc373406b82de006445286f900560464035868b01f210ac29a899b00c219f4340859d0dc227042e741ff803222920b7c02b0922250c37c816e80d700ac37c806b0922250c0b7c6e70a6a1e8a035c06b00561a3400c86f90232230445280f90aea14c4273406b89161be401581190cce213c354806b05e219f4340862b0b52163a035c6f900562304035801900c214d445080f882330b74586402b8df200ac0ff868d02de14342428879041e1a3c0cf81190edd083e32182a50cf907fe30a816f8056006437c845f0a5a13f42b78831065100ae00c802b0a5a26540b7411982321f8444a882882df00ac2ac86f90d9100ae00c86f903fe121424885630dce1b8c321806102de00aa0ffc82503fe1be400c8bff00421dbc0d888a51bc907fe00c88a50df20ca46f240198df218ec37186050c7600642fa405983fe1dba00cc5350df218ec30282cf0cfa267c47181870e4e006402c825f041e354413140198d161a3c3e385110f1e156427886f90c761814167867d0a6a238c030807b1372267c4cd89ad030e1a3439384290b9e113c00c8c6b0006098c6a88355022a1dbc3e4c02910751f1e37c8d9e859f14d430286f909220b3c03042a1854209920e8c13103a11f16651883c8f831fec3dfc391152e1eb2352c00f0d4a1f723ddc77503be0a123d0c00f17a502ce059878e86ff0dfc5fd446190a621221cbc4d9006e179431a8423072e11823cac1e510491e4635687ea8f17280c42341a7834e1e3a3aec2df08051d5e27884f7095e1266053878e881f13f424c4365881e0d92285c50b0f1d11e62a78de487d711e41f5469d835a1e3a32fc81103921d8214ec3e106a623c43d24293853a197c14982950955112e2f28220885b0e2c21642358f2a08d43ab41e185be0782066c2e507f102ae05580cd000d106617188228093016c02443c1984210aa1d6c399182a0fe2190c349066a234c1e082d507f50c5e159819e83cf0e4c3c7413f87220b9c1bd875f034a04fc3b585690ace25540f3413f834a04fc3b542d18f8218a2031c31d0436212407186f505ce22cc3dd80631a9e0d5c3ae8943078e0c5c34e40638896167437a832107c21a7c32a806312861ba428f8c830f221e2c50e80bf075a106416840638d3e195403187a10f221e2c50e80bf075a0b423ddc6f5063a038c0e1875d12860f1c34e878f0f43) (ReplayFast.packedGroup 6 0x50c3c74147828e1e3a08ec11d0f1d046e08d878e823f047c3c743df8d96151a1ecc6cb07bd0f5e365854287ab1b2c2cd43d38d9615121e8c6eb10910f3e371884887931b9c42443c78dca21221dfc6e910910e7e29a8848873b1bdc424439b8bb621221c3c53b10910e16323884887070f44424437187a621221b7c3c910910c561e3884886170f54424430987ae2122177c53710910b662ee8848857b0efc42442bb8c86212215cc63b10910ab62ce8848853f1b844244299879e2122138c6f51091099e2218018827b1a9c09e40658046019212ec4630ae908d622d879c83a7074c11a424f98421112116c5cd0e2d089635388e681871aac061420f8b8e1eb20fec5c3073907ee270837081cb0b9c07241df8d5a1b520eec00b19dd0766076843a83ab0bbc22540118bc20042080c2ed020106de2708896832313844a441898b0a15fa0c1c9130f19060617181dc82bf002c54d4157801a32da079c34901e50506302878281fb01dc23340f780322112073ca7313b5031e00d86d10962109203fc2670f1d008e011807e814f14b4424407f8042380c41d400b99b6002c346804390d220ea005ccdb070a1e3c1c1830501c6031c02381a30086039c477807f08b618642a4868d0dae001c00580a3109203f40c4407f99b6038c03f8cdb060a0e0c1c2878f018e010c1c380f70a02029c0c440f7860a0e143c78cdb01ee03f601e851081ef0c141c183850f1e336c063804301ce28ac0c440438346011c02d805d01c60f8402188990c3e05440518099014e0e24003803d0d16006400588490dde15bc37186e7020a03dc2da86cf07b103be2b6845e818f0dbc06388108087181c346883b007a006428880430d9203263778848818f038c66d8383018e18844b0807e818f0e143c78cdb01c60e0c063811b00c2060c03fc07f1091031e1c2878f19b60e0c07380e3070e0da41b6895112c2094c424868b00c2002c064850101dd02e61a0814102ba0ce201ec7e3018a055c01e81cb12a500f60ab80fd0fc6031401e883b017227ec3c780210ede128c24e87fb1946023c18584f118aa08940c4884510220af41cd871b018e16420abc0fd10761f8c06280b913f61e3c010898d02ae1fec48d808f093a204427881890edd055e1c18a9b0ff503f641d87e3018a00f44fd878f00421dbc07e815f131a055a0afc0c50fc600f44c3883b00421dbc651801a81fb20ec01080b90ede0e0c07e81811c6a284c1f488450732057c345824f17c6006c3db820f1532160207ec383004202e43b7831d0d9627ec3c784a3093a328c04784f100361eb407e8e35057e275c0e28c93137e05e414c8b7104e103160db8846807b06dc42381b70fc600f428f883b017203140c8884500120aec3734191907600843f180b9018a1dbc18e86cb036e00f40c880d90706224c50982c51b720e640b189bf053e153433085cd0b6619c430041918fc606dc01e80c5107627ec3c780210ede055e251849d1022023c2788742818b20ec3f180b9036e00f44fd878f0042031442281570ede128c24e8811011e13c40c4c1830c3e07520abc383171e284a062c83b017200f428f89fb02ae064425583a30189055e004878f07c21fdc269815703be0e0c18a808f0a7226640ec86c882af1e3c3fb80090d1620140e581c91786055c0c487a704ba011400341918172147c004878503f6031606282fd001e02e428f86890322144c250838309e208920c8c00901721b2c4fd878f0616077c3598190818b2a6c1c18a7d044902e64a58848807b147c41d836f007a031424e87fb0a9602e2062c00f06de0e7c010831d0ede07f400d82bd0e36031425b41fd893a1eb42a58e12807b20ec1b7803d10922114423836f05fe27ec3c7800903be232c4a941df844a0766371863b1131011602d8775008a077c14741d580c2258421f41b7967620ea0c7c5b7051106363b98a650fcd019615f80648307094c16c41538de62122011c0230042104c41d40ef845a001a01fc2ff0559008e1c3800f0d6a008441d826f108a00fc45c818f07da0adc14a8a0302a603bc41c85c5004601a42c0857b061224e434486b703b1054e1cc8845001e20f464f84b3113a212428f81d5001e16b42c7859318921ed40db81fc81df003c26880ef0b5a24642c785930af631240e1862b03ea17dc3d685e50cf6091423b843d18ee1552077c4d10b7a1c7c21185eb0a3e02f42aa80ef01e311dc55e4067801e2cfa01fc38701c6280c2c4826f108a00fc34382fd05fe25ec35f87fb102213c42fb8153062a070c0e482b903061c0c1f680f1031a0a5403342b98ea61e3a0a9c2ff1022023c04883090f1e160448c81530b8a193422f82b9107100fe007838704de2114071858914061ad4726830d12721a2404881c303922124357878f0f5a2044171803f0e0a117c29685028a3712dc41e45058a62212225ec2ed184207fa231c6ef0979113e22d845d0a3510ee16f8284882b36543c744058cd2199420a415582aa1e3a0a7c14f0f1d079e2478a6a827f038c09f81e68573101415c442b84be17d2196c5751bca1354196440f87222622196c51f0f890b1e3ee8925058d0ca6282878e857314540278c4e83a307443c742a58c160b7c4ee828484670d1c32b42118422168a0d6c26f108104863478c410fb903463ff8d330ed102de00280dd0c71)) (q (ReplayFast.packedGroup 6 0x8dc01c8423003a117434686fb0d1600643a383470ede0d0401484b5168a04a437880dd07720cfa014c6b5005235f40dc80db102d03c611b80390846007437d868d0b7a00640f385470d921a3c275875501e21d1c135876e828308dc01c8423003a1a342de80190df605040f385470d921a3c275875502ba266c0788ba5122209946aa415d8cf2100c1fd85e702d22a7c1ec41418d8e1a3c5e182370072108c00e845d0d1a16f437d81410b461bc40ae840307f608840b482af153e24541ec415d80321bec178899b04f22ddc0ae83fd067203c40cc41418d8e1a3c5e182370072108c00e80190df6179c2cf866b08060fec469816907ae018416781a906761bec1fd8399046e00e4211868d003203c448a835b044218ac1638263071e33e41834109811e128441d40f181e224943ff87f7079a1f72078c85b1002205c24b87e88073007422c868d046e1bec34585bd0d1e16942d0862b0bce03c401c816706a6097c1098003084210140f3854704f20424336814082130614084845082cf08dc2de85a10bce00e446980f10c561a3c00e86fb0d1a00641d0840307fa19ac1cc854704c61ac440a89fb0fbd00e607882370b7a16842f385a50d1e007434686fb00720bb40b382390462247c5d641678d1a006411b85bd0df61a2c00e84590b4207ac334818509ca169422e8bc30de21a3c078803905da1a942288d2d0002059c26684ed06da14220f5c2370b7a1694346801d0d1e168407880390df600642a386c90a7613c40f540398bce116437d868b0b7a00641098357000a000c210826703ce1b2401c84e908a61144272866d02ce192a133c66b0cd2100c6eb845081e308dc2de85a10bce1694347801d08b21bec345868d00321d1c3b780f10d9219ac334818509ca099413384cd02d601840d4826b8056129441d42679bee2e92132c333066205720c2c44d1a0a1152078c68f0df61d1c3b782370b7a16842f3801d0d1a006427883290d8e13a40c281e704ce139413280f10aad099e612864a83d711dc2ab81850edd06fe23b8556828303ac1cc82630d621ea440d865f0fbd03ae1fd83ff11a60d5a00ec2370b7a1bec0df801d000203ac36c845f0906185471b81e70d9214ec2f3846908a200e43a382130b4903ae0df868d046e16f437d80eb0b3e38dc22f86050282079c1d9826704d60b9a075c1bf003a08dc2de863308be1bec11b84830b7a185433b868105ba0b9c36484690a76079c29a84230d160064347812501d607ac34382a8837f08dc37d868b0b7a00641508423037e18cc22f84830c2a14d40f386c90a761a04347846905ce03ac154822b058d0aa6163838f15320c320dfc5bd037e167c0a08e3708bd0a8611b85bd0b4208dc2de865300061bec346862b0bb2179c22f84830c2a14d40f386c90a761a043478469154a0b9c2d28451037e00e413c88d302120ff41cc82630d0e1ac440a840d0fbd098e35286d483d718ac11b86fb0b7a0064211859f03d5007634682370df616f400384f504c618cc22f84830c2a1a0417382a1003907ae0f58a9f017203aa0f5cb25100200be0508816803b08dc24185bd0df6185434082e70d9211c429d81e7081214d4345868d00321a3c0f582790b4a03ac154802f003a023c163838f07520c3a154c2c7071e0ea467c830e81d708dc37d868d0b7a00643a38a9f0ede0cfc2728185005602f422b801f01d5098e2de86fb0a72123c241845f0bb218140a082670cf20aa413182e68a7316f400c86fb0dda117c30a84090a761a0433b872d0b3e1d1c272844c89eb08dc37d868d0b7a006431a842308be120c30a85350812114400f802f0d1e09963b7802b158508de346868b0a7220e427a8bdb0a9217dc5e1883b00321bec4fd8329046e17146724237860a1edc176861d0a8609943ac82371035099622e812302521d541b681a904ca2e8c0a744f5907214e4345801916c6151441d854b09ea21722a5c6fb0caa0ca42a386310d1e17dc5b0860e8a8b15142a4c6fb0a6e20ea2a3c3290d91151610d85f717862a6460488408a870d4c0d284028a7314e441d41ef829a0a3c0f7812e8a731bec29c86050a6d14e629c845e8a77175c4f4453990761bec30a8537999a127229ac3e90d9108862de8220899f008c3f144c78d2a20ea0dec4cf0a0a131a0cac19504ca06f44544531808e0542297c3830532084a296c299078d14ae24c850b095d14a62f8828e8a33095c39d812306d9145608f80068a23047c3a4450f805e028c08a450387360f3c2d385050849140614c867089ff00d424684d3808e0212268c0a308cf02640034463927a0c2c030445b86120f220cdc56f1062066c030444b81fa0552222c43d08bd06ae0d5843b1bc905f64cf817c888715a40c342ab85760f1a112c62b044a0ab2148c2b90bea0f1c155806109220a442ba4131891624fc2f2856b02d6029c4cf8a371c6501460988050825704c4095412d826204b205ac131016905360a6878e82a305443c7419b83361e3a0d5c1ab0f1d10fe288878e887b143c3c7443b89fe1e3a0cbc1970f1d06660cc878e808f011c3c7414982921e3a0a5c14b0f1d012e025878e8147028c3c740b181621e3a0d4c1a90f1d068e0d1878e834b06943c7409981321e3a04fc09f0f1d0296052878e809f013c3c744138a2a1e3a1f4c5190f1d048e091878e8287) (q (ReplayFast.packedGroup 6 0x1e9405384ef024615bc6f287a909c203f4204420f826a05a44208135041e171c0d388450592211c064843f0d9217dc303856d08be029c6f284770cc5083e0d38835019210fc364868f0bee0bd43f080a7039215bc60484e1104d04d642080e3104a04d410787ad0716071c15f8524826b210409a883b055e142c0d38153127e079a0dec2f9037a1e8209ac7ad104a069c24481530636138424585750ae601f41cf8135030e0aec37f84d300c10c6e0d3848f014a12d40e1831b068a11bc2fb84a70ff6127427886bb0d6e053c08b896b102112d67208840894f054c25384690b9e12441748680894f0ab40a9864d08d21184252c47d08bd123e4208e430fc511be2378840891311c442244838a321452238cdbd108111be2e3857a88d30944189806085f70c4c12882fb02a903862b7810d0a0a03821c1c383055508861388221058511660dd8347155a230219bc299066d10de03e856a8263106401b807d026223a209bc2bf07260fb421b813711ed115e1cf81fa837b034c0de42cf873a1a740dd8347059d115617685d706e30e741b842758d3a0e7415e83fc84af0a64310414d834a0fe433a811b06d6095c13a84d10299114e201845187fa11361b7867488430b7c1a383f883cf142c26e849903cd104e1e483ff073e19d2206c43f01921b240d3801909c215bc2ba839f13d612342d580610706364a204c155011e28ca13dc1230a62054448a827b06d5101615e841487cf135428284ca84d3000c13487ba870f0af41e3409389fa06cc049426d870e13b433a853104ab049c1ff40a18bda109405085a1014e18ac1368de482970af41e4414785ce1c1c143828f04aa05240a58147008e012c03083ff1572001a1a1c43f0d91085e053805a813f027c0aa412593360d0a066c34f0f26085c1ef88d3024a0af406641b9837215d21eec271069e06941fe840306de266a1ecc29f1bc90f5e6f2807d0cf90f561ff85610cf90f4e31584a905590f36209804f02a90ece0258006874316cc316837486e30ab433f8491058502e60dd80b886db0cd40cc81a90cea129a1b2c1a900c10d6e1fd83fd05aa230219dc1b5150d0cce1758126813f1a7404f8de507120542198c30b066d0c4e1b8831284a30e0c128431382360da2183c00b1bd212ac36e83e685f7011c03042f38732049c15e81bb09221f7c3ee8de50aea0c0428284dd0fd2286c3b342f1836630842b942dd873a06cc0188127059f1004485839f07910b1e0dd83c68587049c13242b3814a0c6a157c26f10890aa61cf890a854701f417d42a18a0a0f2213cc529050907560ea86c084d717dc14742678b4207ac2124265855a09c41e3426383760e74200425f8096028c0aa425184a60d9a117c00d068e1dfc62087191bde2082055c3650155080e11788d282230034405891b011e0bf41a980370406249443884d9022a04440d280bd0ec23384479882103ea1cfc32d83de8493011c02589150e22001c08f875483cf079c295423981b2210211bc4cf0edd087e10f8846846316fc422421f8d1a04620f3c3dd02a906e603e85730cfa13a41e9829e82bb1ee442040f5871a21ea03ec15d007300e427d886c80732aa4278803909f6217201cc1e701e2122c0a98a8f046219fc01c82f11336049c1cf83be807315a400c85f700fa00e40dc85f709e208dc412403981e2122c0a9867f056e15a400c85a3078e07d41cc80390b8e220c3a8882e807315a400c8039043e220a01cc21b0ad20064078815308de17dc27886c507220e2c07a80390fc101f607885f709e200642458153047205f41cf807c84731ef43d5823787161b12118c0f10b7a1794547856903ce17dc3d685b11081084e18583c681e303c4301846f08be03c423685f709e2006421d8251108d03c642081531ad622ec2e28b63055a03c43d741eb8a0a0f3a03dc505058500e624585bd0cfe0f3c1e385a30546156429782f3000601ec01c86950841079e3018a8e83ab1abc40841b98b62220a0cac3b1143506161ca898882d300644234167871a1b120aec0190bee13c4582884682830acc1ea82490062049a094c69d0805049e1b7831500c104262f2848b184223b2078c5d7079e0f1c2ad8175114d03760a980db88c2117a03ec153079d0176610874680b706ec1e44039891616f422b402f855a09c44cd836f078d00a634786fb002a0ab41e3836f13360c5403082210d1606ec15e8399079e00a427482ef0c621b2421285f70b42169c2eb81f5005e1e8401984ab062500be01787e50fda00d639187a4805f12ac30640298df6005415683c706de266c18a80610052117c00c80150df60ab41e3836f079e14fc0dd899b062a018434687790c0a367c299867d09e212ec260807d0102100c1ab8109021900a630a84890cf900763ee87ff0db61da200ac015005208dc01c84230b7a00643fd8925005d00560788bc3028208dc01c8423003a1a3400c868f00b60d4c27282ed08ba1bec34585bd00ba049c30e8061091e075401a8195002a0fc41b3405d85da1d541b6805d032a075202dc01d01b6016c093875481b703c45e18039003a117411b86fb1336036c2cf86f1044209e206dc019046e00e421183d7133600a40788bc3003a1bec34585bd01b60e6448a82210c561b1c277812305521a1c13140db8df603ac2f385a2805303c45e185f70282) (ReplayFast.packedGroup 6 0x211c04f87ac82eb16a42d68370813f0c7c04f40e1857a204204fc7ad01c211c40ba8043073a016c04f417580860e740708471013e02e43f1884100860384238809f073a06ec1cf867506b607241c98c90813f2104021839d013e05d41df8193118206f20c9c62b05760b64254880882eb0e741cf80a70cea0ffc4608561032605d44044193873a0e7c33a835b03261f8c34a81cd839a20ea0c9c2db06b5027e021839d057a0dbc0938675036a0c1404f81931012124411b83d71bca13c41a887c8846f1244053829f0689064e09381b506de19d415e839d032621141e9849107ad064e34f819306d9027e02181b50cea0e7402387fb046e21141e98491030e00e404f4305824e06d41b7867501c60e741828aee84f309e422f436d8a3e14142c3881681c3211c3d680e1063f05ec4204131873a1e9c3b18349036604c2070c0e1063e1dba1adc69d07fd0d4640482b911110c7e021839d063e0d6c1a487fa863f06ec3fd40e1908e1eb4420817b01c10a461b7899b04ed038607088468337117c07ec39b078d0386021884101c2066c07e82910ed60e043578763073a26ec3be83d305ce079c460831506370efc1ea80a70e6d079e173839d07fe0dbc0f3812685230e740d9834f08a5066e021839d1082066c18f876304de06cc26e884505ce09dc1a88291077e15bc15c88868523010c1ce8351073e029c22f831b0ad20a421a8c50710f109de0d9839d06de09dc093431f81c2210416d87e283fb0e6c22f419b81c2066c3d887150f49066e0708043108207f46de835103360c7a1a8c1b30ee61c543b3431f873a0ffa0fec84100860af40fe42db83920e4c54d4277892206c428281b8846f1fc41e981e6841b123440341fd8cbe20ec0fdc3af0fbd038602180e1073a07f40fd835a83fb0e741b78675025207ee1a7876e83cf124423e844307ae05f6053845e81c3010c18e80e110821a741ce817d0f621d8c53e81e707fe0b9c15741e78d3a0e7415e836f024e0c5433a813d080505f634e839d1b7a05f40dec3ff03370b9c422417d8d3a0c741ce82bd06de049c18a867508060d5c09e843b087a21141e984910886117a09ec04702aa14c404c81050712066a09dc39d03660d240dd83fc8263098c33a839f00b503f61ce82bd04a2230420940e180861a7434a839d01c20d5c2ae844d0805038628580430d3a0e7426e849903ce14ac2ba814f088e038206dc2e715dd01a61a4836c8087010c346806881b303643f14069904a01a40518042818716b42bd40a3804623f2034c76f008603f442080c300d21f8c05180d9108a054c06d880b003607f429681ed1021036e06c884502a6072c673851d0b8a08da051c0c300d2010c0de8847008603f4420826f108a054c051815305c6086c064813b094a11942b480da819316b406a883881871a540214069904a01a413b87e280d3211c42084a70fc6209402184dd01fa21041378845014601a4282807b081220fc21380da814713740984069908a0b8c212883d01460bf42d680c310720c7c03483068147118415685d70db23812021c0430032211442085bf02da03f40218825107600843b7813d0d1e1f8c25f834b0192069c21f845b08c600c40238531041a055404480a3000d04f642088251076010c00c884517b603243fd85bf087210fc052cb730af5010e4128043027a20ec42080a502d221142df816c81cf0e9407340a581fa05f426b850510820cc4052884502a620e421b82db03f50296420833101fa05f425c8351107212d405244b98fc603643998331108a0e5c41c44b589f20982052c1a7014a1f5a0bec847108203f425a884502a605f41988838846f0ab441c848b046d12d62df83b482fb122c02f802d02fa10a415644a5855a175c33f413d827a010c412413d908203f4423813d094a129e0a982ae894b20ec0e6850509ae069c53e856e836306c445a4437891610dc411413d827a054c422826f108d116e1cf845a827b04f442344198bf21b1209ec26f108a04f42d6813b0ad2159c06d413d84de21142bd85f7083204ec41e813d1071127e0768351056512260d3831304a21dd40308047091a2a02237c3091621115e0e588ea866317141da423780be05f2060c205066102be00782fd143603041cc80af077d04ee156868281fb1eb4412813b01fa08da112c62b0a5903f607e8e03027507f60a9801905720aec112819f10ae222449f40fd82761a54412813b01fa2104137884502a6210423784dd08ae1fec2968383033e0ae444481fc88df197c3f14457871a2afc3f1413b9076209407e845702760f6e07b8846827704ec1ed8e128277128c09d849c88af20ec0e680fc84730aec11c4409857207aa1a2c44309490c6e15c839f0ab6110a02fc05f08ad05ce2e381730bee2b0218bc0c90a0a07ac2b783170791084e1c2821281fb03f4181c82505eb21a4164c83b046f1a5411b423986160efa107c25100c107f60a985750ade12441cf838300c105d615d84b8826b02544e3849f0af903f6420813501fa05d43de8019108a1a3c06c87a482eb04d40b480fd041e032421f868f1082071c2e381a7108a17ec11c80d90e3a18ac0f583c7079e07f40ba80a708ee302412e83030fc908e634782390fc1083e07e8135111a2f9c42040fd826a069c10787ab0f7a032400c843f0d92181c2b6868f08be))))) (q (q (q (ReplayFast.packedGroup 6 0xdc2f2828f016a09140a4832681ab1dbc10d80df093e035206fc4f703160e34502890911a211ec14a8163115503562bd884505c6086c3f1800f01be04843fd843101aa0d2c00f858c82431adc08bc00f062103ee023846881bf11ec10d800f145e037c3fd881101aa1402077c51907660a3a06fc00b18aa0c1c1d1853d0e25036627b8166816b126402140a989be00dc2f287c319ae1d5c051c941065d025604a8172811b1a3401e401d803a2ffc00e868f0936209401e800481070a6420a404380860bea03bc021014620ea00ec01d0f59014e24c84df008627c4234401d891e1a5400e4043834611a201ac9f908de0c2c0bf401d818a00160218005003a0e7419d8127006900ce16c83c6803b001400e8043006a1a3c0194035873a06841e3403380860e7400e82bd024e06d40028403010601d401981bb00860b94420817519c61f8a019c43f02aa11e40a8402b873a064c154835a800b010c002834d003a00ac00c884501b22102015c01d008600141a9876f069a0e7434680330a0a0a8415e836f024e0c541f880350d923794303807704d201140158de6808b14c45cf8154806b0e7401982a1024e0dbc15e83990d1a0d4c3b78347069a10fc27e850d102202d409686c7008a1e840908301064a02f4046845e80670e741a98347069a00cc2ae88c1006a1b242b6860702fa0f2201ac39d006a0efc1c288a480670e743468353068e0d3415e836f024e0fc406f8053016a02a40198353073a1a341a682bd024e0fc402980b5068e0dbc06f84fd025a22943038045011b02340e980068153049c1b782bd073a029c14f812d015202de39a86c881531b1c0468045114a09640034053887e079c019c83108fe3792002c043000a0d241a0801d00860e743b7868d0376085c16382a100b60e7c01980a900a600ca054c019087e1a741a183ff0bde162c2d580b708e6189c0aa815106ce2832019c043073a00740dd82c7042e016c07d803511821b241c280ee800b0074021839d00660a8400280a8806b0e741cf855f05a500160198043073a0f24053839f00860d3c019801d003206cc07d839d10820f1c01a87a702ea20243ee81c9000a17ec604840d0ff900d60218033073a0f1c053839f00860d3c019801d003206cc07d839d10820ffc15382f7010601d408b813301fa229410686c90bee20e46718034800b0da41b3812b000a189a08bc43f02aa041412e40fb80860e742094033803a00cc054c68f06ad00ce00e8043073a0fc415e8841069e02a407d81170126135c0f5831711b610fc408837d006604cc0fe41178152010c1a782bd022e05d601987f706ee1f7208bc043024e0e7407d8191084a007400c85ed01520d3c34683f1057a0e6442081330b4218ac1cd811702ea204208bc019087e0d0c6f289eb0b5503ee0548043069e00741ce8127057a210428f8505053e03ec21f881106fa045c01940fb8032210410680fb026605bc3d3413381ee30cc6a6829c8153010c1a780e3003a00641ce83ef07e20c5409382bd073221040548811026606442f681ab0372135c0f583170ae601dc36384c30516109c2cf850283731a341e7862b02e906ae0988e430fb905d621287a110760c04191849703ea1e9425485a482671a3428f8505014e045c3ff8735199a0ef2097c2311081045e3d084b310220c043d987e903921d6a054c43f0279007600e8846813f0b7c1ad401d813e010c420801d068e116413182ed055d007600e809f00860e740d6884505da0fec4208043013e06b4422801d015217fc1a684551662072c3f140a980860bb41ce80a911820aec18d40a980860d341a9839d0ab902261ce8401056e242c1cf83bf0c560dd201cc2df08d50076420809f00860dbc485801d007221140ba83b4807300740218127013e0e7442080a90675007604480390086049c0da809f06de242c0dd82bd073a045c24883d71bca0ae403e8681067601f41cc834d06a6204411f82350d5e0e04143824d08be0d7c27d83010039045e0448043057a210442288110d5e0e044dd40898072010c09381b5013e0dbc485839d1082022408b884509220f5c6f281ab0572111208bc90b025202a62df834d19ce1f8a044c0390086049c0da809f06de242c18a81bb057a0e740238089015212442048de500fa165a054c043073a027c1b7812700720cec0da890b108221142df85f9015211dc32e862b079d02a60238de5010a10f411e828f050a17c4311408986760d3448581ff008e06d41cc8089092202a40dc8de50a16139a044c0471216210442285f9022e04cc35e84f10a620554044812f08ba231c2cb41178ece1dac1d4811682671a1c3578c571436205a084c1b509ba04ca01cc043024e0e7404f833b008606ec282829f024e06d404f836f12160af4420839d069a0d4c0de827910221abc1c089bb108a1244084867d0372139c01c82f3075233ca13cc8410086027c1a9834d0376141414f80a7024e06d41b7890b057a0e7413c82db108a1fec24881090cfa1e6c0dc84e705460bca16dc5ff0b7e22bc67387de84f3011c0f3855b087a021411e827883cf011c298854f02a906f61a9834d03760a7c09381b5057a1da43b5876712661abc4dd88450f36079a0d0c3fd07f606844c94193873a0f22099c3531499045e1bd86af14420d84361808f022e04cc278814e813f) (ReplayFast.packedGroup 6 0x2560028029004a014c00783e110821db405f812f108a17e40b980950ec61dcc0598740812b127c34a87b080a7014c3f1408382aa053c025848280a7014c041802914ca0012041c841005200940078083017e04bc05f82d681072104002802900a6003c012826f01c602bc10d81c90b8e0d5c2248135010606640d483f700c20254076881e812b0aec1634083816206ec1ff8271103e218c28c81f30106095c08f845f012a001a058c2e505ce11a440f40af908a09c401f80b102f206640d483f100c20aec1df851f0aaa11dc05783470a5a1ea2057c1a90332018415d82e704e219f42b3844307e20efc3fd812b08be0bbc057881681630b9c13880e107fd02960b182e502d619d204ac0b10799014e0148025001e00144208053014a1f8c0e4809509ee23da04ac1c9012a02fc0b2877c817f09c41738162812b07242248165012a09c440f82bd029902963b787e31082014c2e3800f06921e84115857b108200a402981c9061a1ae4344405380a602fc3b78029004a003c0028841014a1e9406c8811057a1a5c089c25111a503660148841000a003c08e884509ee02a61c08418814b13dc1c98419108a0e4c27b82710e7e0752042c4010732049c01882410152044a029c0290d6a009400780051082021405f80a504e22114029876305be03643b586af126626ea06cc2bd01da0fe2029c8450bf2045402986af1bf1014e0d28845024203643d482bd00a60fe43d782b706e503660d280d882431ec440a82bd0d2d04560d287a50fce036634b849901b2049c1e68493008e1cf205fc0bf0edd03b60cc81a9041d02fe00783530f5902164208029004a003c0028085017e02941388845090e1f8a05fc4f3017e1d9c3b18a2f090e0b7c3b5812b108902fe27983e1053a06940818a7d145e121c07240858052009400788410b5a17140978175010a1d7c3f240a5812a058c16f8762812b058c0d2845080f3049c1fe407381da0b7c1a6876508060af4093818300e601e40ec85f1054900a65578028811b013c23a40558736168a014ce0300521f8c02a8004805300a44234085855a0b9c110406f85be150a014c06f005220ec420800f17821f8c04a876e80df00a410d800f1782009442081a50642021403787e70ffe288c047808d014a0ca41f4819a80df003c5e08025034a086c05f832907d2117c30380fd073601bc12c84d0817f003c0d280251802023205ac1c904fd02960078025011a0ca4363806e811b2f043648155008e0a0412a4085801e2f040128321005222cc3fd406f804a003c15e836f024e19d402381ee8053003c0128841016a0214014812f0f5a00a44228bc105be0b340b187a1011a1f9c3b987ff00de1b1c19483e908be03f41cd8399024e12ac02381f50a420a3a037cbc107c21b242fb856d0c0e0a4c22f8405102a02fc037862b078e0f3c1f8826c811b29f45e080a4810b001405a800f004a21043d682cd011a19542d68bc105be058c08a84f10d8e048428f85510aa611dc0bc855d024e011c042823d051d04865e083cf0792088c09380470e5d04565e085ad0149023616f8bc1108a2f0c3188121025602342cb80470292049c2ae408d85be02340b140b5801e02d43d6408d828e0ae46cb4025811a21045f3802481f70fe41e8878702e225640a7408d811a21040bd8024817302e43fd408d908a02340078029108d009601287ac810303ec3b1402582fe02044228025000a0d8c423408182ce003c1a6808d04e20ab42eb82ed0cfe0b0c0408402818700dc2e980c3022900960078167108205b4138802482ff1a3c0b3417d83320d920b3c7e302ce1e2c420417583520b0a0b3c08d001e00a40978841039621142fd857c82671ec400687fe823b09c407d40c39986242c101408d9082059c08e80051082003c0998167011a21142fd80c3108105ce2798540811b09c4046816f8f5a05b61a6816305d6242c0b5c12703320ff20b1c3fb02c6100a0b3c68f0265058e0d4812682bf0bb4095413390821c243f1412d857a0e1c1e483fd07f605ac4c9412b84e20af41c183ff079205ac1b24125812236ba090cbc1062a0aaa08ec1c70a3a211a07dc0fb07f606741fe411782de210207dc36f024a049a06fc2710e8d02a605e80a8811b023442340d98932249a06ac391050502d60d2835317820ff41998542811b17fc1ca8724801f003c412401d966217dc44a400f801e1a3c00e4025908a04bc0b6401d800a0234007c82505ea211c00e8841000a003c4128025098e13cc21640258fc6072c5018709004a202c1a58209131a0cdc4104025804a1f8a054c1f50655003e4128005001e1a34347803c80ef065c08e814e801f209403b8847104a00740028841035a0314007876f0b5a16a4054818b09ee211415682e301b217dc0df867a8153211424f87e30b8a0b8c00580d50af2057c186898d12f613c405a834b015220e205ac0b50fed03560058a2d0d8a13c405a8810801f03143b7884501aa003c47e838d09ee21144bd830d038603ec41c80df0ff503ee1c684f703160fb448482950436315432888aa801f15ec171849f0fc6003c35b811710721fec1a580a8801f15ec2fb849f0fc6002c1718a2f12f60c340e1800f024203ec14741218fee204c06fc34b0135003e2bd85f7093e1f8c007800b12f60c340e18a2f09320b8c41c881109be)) (q (ReplayFast.packedGroup 6 0x170400241119b96001207fc585000903e6312800481ef1cc400240ed83020012074c2cb00090396380800481c31d3400240d9995e0012066c33d0009032630980048187180c00240b98bd2001205bc1d7000902d62ef8004801300240e740b18c220012057c595000902a620b8004814711b400240a18bc2001204dc68b0009024e203800480e3102c00240678bc60012029c8b1000900ae349800480471a44002401d8f4a1f7c00ac2bd005500262bb8005802a20ec00280230d2a1f8c0048a3d1c05002600a8023000a2104004883b0d32209410f801d0932014c3f18e4300ce1eb417e87fb06961e2464f4053802a131a00ec009104a00541644009802a20ec34680151076210442386950fc601c40048d810f59002600480151076014c34a87e3003a020601f881080e3005441d884700a61a543f18841000a2ecc40888ff1c861eb2029c0050d5a014a02cc249051d014e3fd80050d32005441d868905fa23f200ec3470772014c2104015800a126c08c882500b200540048847003a211200ac01501c6016424d8be8802b008c481800509360464412801500b201c443f877e80e30054038865500460024002806917b60f7a00ac00509360464412876f00e2020400a407180e22f6c002849b0232209400286990102002413f81c30ff61eb4284876f034a02c2040c0b5108101c642380599676008a012c0e50205008e011883b000a008c08c8825004a02040388845000a016434e869900120b9c61083ff00e60e6424881df14a618ac28f83d6804b0204420802500e2016434e8009012607243af8449103d024e00480590d3a020404987e3069e05844224093804a016434e80230451020603888411b7a0092024c349036e1fa4024862e80e30f6c4208025016a0a5a014c2490cea046c0a84025810200a402c869d004a1eb400484330fc500960148025108a02bc00c87bd0012308417381ff0881009602c869d001200a44208023000a19542df80250f4a1ef437e843f03c617dc39a827b17d21ea4054809b01260b841f280a10a3e106a012c02511aa211a012c0590d3a0024012835300e2211a012c029004a127402c8023001213c42c4869d0fe6078c13d8bd48053020402c80a3108a00a43d640a3835a2aba02cc0231076016404080051082002405184c9108a0f2c55780a2816718ac0c340af81ee1fca051c0a30fc6210404081b30012025c32f8a230c521fea051c0af01461f8c56e8004814702040028023023200240518009010202a404d80970366144c48d8379038620443d680b186a60b7c34b8399122a0fcc25540af810200140118119001213e425f80a2815306cc00683490f7a1bf419a40a383661e943f988fb00e1026e0d987a710160d4c03840938f7a1bf404980b68103001401180f880e72454351402391fa2104721802280e31bf43ae40239c0606b43d6807300460f6c0388695010200143f187fb01d220f2040c00509ba1ab43f187fb074e1b7a039c02309ba002442282e3069601cc2f280370136335c05188e880e7008c00d84b1108a109403985d70c1101ce18e80e3000a1a64064884080e301c4412402380e223f43b78023104901c647e884500e2241c3fd4071800a1a6400c80fe80c718ac0ef401d97861bec29b401780c2094c1b54015801a1eb2004c841001217ec32a812f0af500264228841002a17fc002818500c6005400b8009003a00a442085ff00e2071c2c1407186621eba031c841002a001403183951245018e00a8005002e122c00e8c21108217fc34e8b0509e20cb2014cc21069a0bb409440178012005c2634025800a1a64284401d802a21040028d2f1049005e00288410f220056423868f00131f8c01483db0fc6002400a88410bfe0e3c3924015801221044fd8015108e01c400e4015908a002401289fb1082072c2c08005108216a42d685c50b8e005442b87bd10ca00dc26f82ed06a6030c0f880170f85014e6b0817c80131f8c004802982ba0012004c009108a009408b8053000900763468772801300240148845000a210400e8063002a1fec3de88ff03da2082031c005043e20d43b7868d03ca20ea00ec005108a0074029c015108d0076002821f108220d43b7845717fd00264208029108a072c0048441166217dc42386fb0d92145c41d4009800a210410f88350ede002400e8bfe805321140b48029108a001442081cb00a600543de800510820704088885680a7001410f87ab0bae014c3fc84e304120d2c46185c9101e359c36940539082072c002892510560e5c0e0882680531c244204025800a087c412400f87fe0da408d899a800b2104002800f004a00a4029808100e6171c5de8063108a09c405c406380c6211204ac127062a0fc40238597089e0552039c00f004a014c014800510820254039812f05ae01ce054827105ce01cc1fd82bd14821ea204ac00f0052014c4208095025e0b5a054c34d0f590256138816e8103003c0128053108200a4002809501021dbc2e384f70d6a0d3c3c0811d108a17e40b980a90d2a205415e8711019a001a040c029000a025401280531082003c1f0876d010204bc422876f09ee02c405480ae816317e40b940af8d2a0484089881481030f843b6827100e6020204ac02900a6003c42080950b8e02bc2fc876f069e285c15940af80a6003c42283dd0edd) (ReplayFast.packedGroup 6 0x35c083807f034e193405780828053056400280290092211c036800d0fe61e9401787e50ba200d409d80df07d61fc2017c0230fce13e401787f1075e1f7c13082d0809300a40ac8005001a008c024804f10ca1ef404b872105a230fc410404f80921ab41c9802311b220ea024c0230fce1fcc27c8b97006b008c3f382d103f500a600281590692069401481bb006a0e741fe403582b200140068029006a008c0278049108e0e4406d84f314f61b12027c00502b200a401a80230fce1fcc07d8049800a06ec073403583760992014c159000a1f8c0148847006a0e4402e8166806b008c07f883a8053211c3f1802902b200d41c88bfd0722001418e80230266233c07482ff0cb2205201ac1a5000a008c168806907be1d7c02a881514ba070c3e8402982b2001401488470226037401781bb034a0d240068035073a098c03480fd05ee02bc1064035805e0d240d280350092013c42280d501ff069408a404f801a008c06d82d10246013a024c349034a00d417c802f0376008c3f380e7009203ee27987f10bfa00343d281bb034a0d24250837f011e08b43ef862b0cb203ea073c1a5069204141fc4029908e05640d2800501ce03fc014818b108a148c08ac3e102060416172862e81ff039c0ac81a5000a03fc279810507be01a41c88a68820b13cc0068023027e1d7c53689d481ff1a64002835d01d30014011885b1b7e0e645fb80bd1b0d039e34c8159000a01240ac80050c9235f43f440dd85b2084205cc9fb0199005e00b812304f9024e53e827d0ec6023658e87a8802f02e41dc80170c42117c057809309020232066c18d10c902e61dc84148157029c21d856e800b026c002407f871621ea002c02b000901d615680ff02a601fc24580e902520372036c715031500163f18005108e1fec02cc39311c2062a02ac02301fe0b9c019c0a30199008667c870c800b064400280590fc600cc1aa8055020a211405587ad0ff6008c41d88250042002c0ee8e1312620e9441c821d00da10ba02ac7a10ff6044c01183e70b12069c270882505fa002c1878aa1107900ce3f18059000a06441ce869d0172039c08280ab022a202c3de888d05fa071416088cf044e1e640fa882100aa246c15e835b03a2023c019815500ea0bda08ac3910f5a0eac07cc1c515362022073c847005e05ea06dc7b10756218a05cc1910d3a0e740cb817f014a0d5c05c80af01ce04346f284e101f102e61cd80b901b5043634e839d01ce15ba041c5190106097c233410581fe01fa07cc1050895039e34e839d073e079c33a812706b5036e215805481b3308406d40af88761112043c3910ffe2a5c3d84029822630841e0848b049e04a4222401d94fa00a408140099842122c17380a30d0100160c88117000a016400e80af01c61f8c0048745108e01fc42288250ff60b142fe88390b96284c09c80e7112501fe156815304cd00264238087108a1f8c071821b00fe16641d488390b960022043c2ad02a604ba03fc7e3022a01fc043800b01f22114071821b1072172c06c8009861a0024013870b0e51021e0118087107503660b08687062611a435f8775008e09aa057c01d0605021e6dd80d8803b064402c839d002a1154422801d00de211c022c3e3102100760c8805908aa211400a80050436008c022801d0752211c00a8086803b1fcc1f1801c808b064400a839d022a01fc011855d030a0dbc09380af0172011c134845f08760112083c41d10f5036601181030eea046c0a880ad05020532043c0d9032a20ea02cc7a1020e1f8a002c7a10322016408a807f010e1f8c0cc830309c200dc0028599075204320ccc7e3022a05642708037000a12243a287a10ff601fc17e810d861e023c08680bd0a35021e0c88059022a01fc0438847002a05c406c87e30752062c0cacb010edd05c61ce82df013e13fc0934059804601643f1816d904a02de005887a80b3008c0c8869d010e01643f183a902da1ffc405876908660e4458040878d3a0d4c2708037010e143c00380b7048d05b617e811702da2114610848b020203b42fb807d103a135420788710ede0654410416d822e05b44238523086505b601188150ee60ec418c885b0846190202cc19100b205c40b687e282e3064402c8101108a211c2fe840f0fc5016602c801781ee10ec00b40778046064a017c2ad005e0882027c1a50046097c027808f0132288400385191029013e0d2814f02aa05c40278047024e0f441cd82d908be01dc0304197855a03fc13880a305ce19e208ac2d9022903562fe80d4832700f441241918136031601180c48317008c41d41858046058416f8185029906261c88bfc824713c453e8a2f102901660b082df00b1005e091827b0352066448a801682b3008c0ac40cd819a0616056828e830708ac46741818f7a275c4104115840e045202ac5030226015203cc1b3073a0d4c19d807882ff0e7415e841282f721140bac3ab0f5905ce1d5884482df304c41c416d8bee103c42340a1814221120b5c39d014905a61c8816794f62622055c8451c7221da002c0ab0009031e063800482cb15c400240bb817600120b1c1e9000905861e2800482bb0784002414d8c2e00120a4c4c50009051e2088004826b076c002401180220012097c797000904a60c48004824309cc002411984b6001208bc5d50009045634280048227))) (q (q (ReplayFast.packedGroup 6 0xd4c0b08013017612441218051031d000e01980030136001400486cc800700cc0018523006100ce00f88450f5a003c4838019009e1d9c44e87dc8007001434d808b000500c600280090e1e1f92001c00f108a000c018803b0f5a003c4838021804600840684003800a211400487e50f4a16e40018028803f00144ae87e3001e007c0ac883d09ae06cc4228c210032002425e87bd00461ec453e87c10aea0d24069849106b1007e007884500321f8c1f082e7003e06cc01988710206008c42d4033800a06cc071884505ce308400c869b0012109c1f084d700661ef43568103056a142403981af036100ce006802300a9007e00287e3006221140078009003e213401987b28077001442280190012215c3de80338b72000a00fc0050062003c42280330b721eb4001c00505ce028c61080a101da058433c80bb08ee124421a801f019209141a385b705620864144800300a100ce61080190012215c3b887af012203b4386849104661ff2018c845001e1eb4014cc2101da1244050806f013e2a7c01d400f801e00140048056803b06941f0801d0085009600282df02c20d4c0d28697024e00c402382410b6e0a12007c09b001d005e002827105ce0ffc1cc8ad2801f0094007801701be211200bc00f004a00a43f18845002e00cc1c7803f00a7202c54b87bc807f0e3c27b897b047500ce012800f0fc600a4138801701460b9c4238025072613dc4bd830d0386020415e84ad01d5005e002827100120d4c05082ed002e0edc15d88d2805321140148033034a005c01f8081030100ce42281a504e2028c17380bf07fe0af41b78127008e0a3c0708135000e02640118094805306943f8802f002f0014138800906a602841768401076e0ae40a0400f804a005c014800f108a021c019877f040208bc0334033871e09c427b8a6d0d8a019c2fb805b02ca147c690400f804a00a40dd80170fc6014c4468271001e00cc0c04053908a0094040800f84e206ec095800f025900ce004834701420bb4200815702f900a600b80250066021c014877f024a202a019c8450fc6005c012884704560e44467808102be1eb200bc009004a014c24d80170066017404380670e2a02344fa877e80bb126c0dd858900fd005e029849b002e0172029c02500ea021c029872b1119014e0048075004a01c4043808d019a09c4029806713ea1dba046c85714ca1dc2029c0a300120d1c050816101da014c0a38494810f1fcc3f8876704e2290464187df0a3e052a03ac02500e221140dd807480ff1fc403ac27101460b9c1ff817902fa0aec33e83bf08ee319a038c05d00460332033c7bd14ca1d8a02ec025108a02fc1ab80a1007700ec019402581360014350808b031600943f18189108d00960c581590fc6211c1f08a3d09e629f40d28a2f00490156002800906a6211405082ed02c203940518243015a063a019c009108a0bb40b08845014200ca027c00504561a8449c403b800a0bb400480a301ca058414780a9050e011c2db803b04890126278802310b901064ae80048013026c4238023039a002201ac041000900a6532876e802f02e43f140098056211c062800909c21a7400b8029006a01241ce80ab009e1f8c1c883ab14fa201c106856f09020e7c22f8061042603e2027c39d0782122c05a805f1085012600b804902e600143f882c10741012635684e10782122c61080b505e201f446e4035802e086c02780350091013e27084990a16044201ac01704361a740118c21009e1f9c2938086805300140628009002e16ec270869d07c2008c014834910761f8c08182b70cea03cc067820a80531fec0628009002e22cc00240178052005c4228035008a00543d640358052005c34e8005108a18b42fe85b302d234ec14e83ac8053001400b884509c21a741f0815d00461e943d88103003a29f416a82e50cea1ea4086837b0d5e0b844c487a70bee0d2454f80f3019e193c10a810f051a2e840a18176802f008c1e0848b184210ec46f8d1e801300ac42380c5006a086c00487e307560e440e280170efa271c06d84db0a1632fc0884017838a0e4400b89c70edd005e6108023002e1a74014804e802f0e440c140098d3a008c3f1800907c229f400e827c80130024011869d10c6005c002821b06ae1ffc44f816a806b03143f18055006a0e443d682cf120e059a01ac0550d3a0f8401a80230ec61ec400e808c801302d4004405580aa0e440338071108a01743b18c4b0f4d01c61c885fd0d7e1a1c0ca405d94fa1a74080848b184217dc02e40678722019c3d887a700e2136c28584af011e144a033c3910d3a019c42285fd13121afc00a86af00462052033c101091630842fb807d00bb030c0588de508be103c05340558d3a0f840118055003a10cc049405580461ec4002869d00aa21142d9869b18f205c202ac0d90146040201fc03f0239013e3f389d71029012606d87e68087008c3d8403f825609c415e800f87ea003a01ac06705be05841a382431ade081454f817d084100be00287dd11661e92014c3b9001d001604d802b004620ec00287e30e2a211a002c02f000a0564011802910761f8c0c98075108a211c01a87ad007e128c24e8811011e13c41d58042805f00a4011802f02da00de3f980f50fc100be0ac8029004605b40174035818e00dc090402f804620ec3f987e1018a) (ReplayFast.packedGroup 5 0x21140a9802107322b4c3f1401d834e012c12f8119015d00660018076802f00140e285bb026e019200ac0270027038c006400f800a16cc16285fd142631c40ad81f6801b00ac0ac4009904a000e015800f0006003409d8005001e00340018009084e005400c8013002e0072009c01500250076004809b000a215c3de8db110e10066007800300f2003200bc50509ae130a00ac00f001a000c00a8017003205d400e82bd0101007600c87fb00b200142d981b3073a0d6c01182b70cea0e7c1df862b0952198400e84770246379200cc019003e0af4022401f800a0d4c2d98032803300141a982dd043606cc1ce8009084e009421982df072610041cc8127003200c409940198a26023c0854017802a006400b8391003e060c3d3401f802a00643df801783660e7400b801f06de049c33a8029101208dc248802f07ad00a6002801f06de19d41cc801707262b4c00c884504ee238426e87b0803f001400b8393001206cc1ce801f004220241738029005e147c2828777100100be38a87ff09ba0d442b7402981460efc33e80a7073e00a2010c00503f212a431583bf014e14141cf80f7005e2154010886e805f061c014c491090a018404e845e803f0064071813111c2010a00bc01903660e7405287fb003e0af40938315027a29f42858863002e1ec200fc39d003e211200cc1b3073a02841a988450032299a00ac015005e0e741a9802900720cec0934039800a0d4c00487e50b7200ce0d98088805300141a987dd073a1a6c01282df02c200e401487de806301ec084402986020d4c0d9839d010a0ebc26e87e6802b00143ee80090fca0e743f880150f4a07e41e980210fd2141426b8291077d00860a28004802b06cc10d80a105da006403540138136202a006c013001e000c1ce8015001a11641dd400d801200343d640158fc600843f180030102003c00a835704e9007e173835a80330bb41ce8009024e12440b2867f01e20f62001c0030027026c42340038032000c0078005002618b42dd8bf28027004c3f181c5138a211461087470455004e00987e3072621144c485f70366020400282e718421a6c35180730732124450a81de80270014356869b003e21140028c2105ce004c1ad822b153a1fea00fc21b0fe23084034802e8033000c004800c80273084173835b014630841cc83c3153e1b5424880b2801b05bc3b74003800a003c00f800312ba211400c800d097a1ef2006c005108a1f8c610800d036600241c880130c361ebc53484f10fde147c58f8de48027308405082ed06a624841cc80050d36103c2fb80630cf1003602088450f5a001417380a3184202840768029001a)) (q (ReplayFast.packedGroup 4 0x2401e81a70105000e42380810fc5000604d8023000a00340038009007a005406580010e961f8c43d8003002e1ef42dd82bf038a233c11382ff03ea0094410400383160034008834b011e025c0608339034e0c2453a400180460054004803d000e000c3f18847001a211400081530032032c0408299006900560118009007a006c3a580150fc5006e0118007001200f400188450002054c00c87ad003e1fea00cc02301ca092c07640038006008c00680b7020e00dc08f8511034e0264057814e800f001c04780118946062a003c09b0046001400388450d360064004803d0e9621ec0a980110fc6005c3de85bb119e0bfc2c78225104100460118005001a00f43a5887b02a61a6c00d834b00221ddc28f8239096e067c05e8cba8033008c00180070fc61d14004803d002b00540298017802e1eb200ac023016e211400a800d02a6017c00c899f00fa052200ac8470046001410d80b70d3620e43fd85b90b1e04e400a841f0c6d0066006800502a6122c270802d0ad6141421440078136002400381350042000c01180b7020e00dc28c4007801200640038163003a00863f188470316211438a80210101009614c833e8043028c07782e908d100760018023001a058c05b8107006e007200fc84502a6028c1e9801f091602d433b401f800a) (q (ReplayFast.packedGroup 2 0x240008011002a005c3f1800b00060b1444983ed02b6001c00680190ef628cc00289be800f0004004801b0fc6000c005800f108d000e3f1800300da211a001c0030092001a007c013001d006e011803c800b0a6c00240198872062a00bc04d0315005634d8004802316cc002400d812e062a003c023001a) (ReplayFast.packedGroup 0 0x2b0136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h33 h44 h58 h64 h94 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,Z1657,(R (R Z2778 u38 38) u53 53)⟩,⟨⟨(R u71 Z369 71),Z4154,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1118,Z2048,Z2911⟩,⟨Z586,(R u57 Z1248 57),Z2361,(R Z3311 u124 124)⟩,⟨Z768,Z1510,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z3959⟩⟩,⟨⟨⟨Z158,Z4063,Z158,Z158⟩,Z982,(R Z1763 u97 97),Z2799⟩,⟨Z473,(R u71 Z1158 71),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u57 Z3010 57)⟩,⟨Z632,(R (R Z1362 u28 28) u155 155),Z2388,Z3472⟩,⟨Z794,Z1557,(R (R Z2641 u113 113) u123 123),Z3979⟩⟩,⟨⟨⟨Z247,(R u33 Z4091 33),Z247,Z247⟩,Z1017,Z1853,Z2839⟩,⟨Z503,Z1195,Z2214,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z682,Z1421,(R Z2432 u103 103),Z3602⟩,⟨(R (R Z859 u89 89) u113 113),Z1584,Z2659,Z3999⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4135,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1067,(R u101 Z1932 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R Z545 u67 67),Z1220,Z2267,Z3257⟩,⟨(R u7 Z723 7),(R Z1470 u157 157),Z2470,Z3939⟩,⟨Z903,Z1606,Z2686,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4046,(R u65 Z62 65),(R u65 Z62 65)⟩,Z952,Z1751,Z2784⟩,⟨⟨(R u65 Z418 65),Z4160,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1125,Z2053,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185)⟩,⟨Z592,Z1296,Z2367,Z3353⟩,⟨Z773,Z1514,(R Z2590 u113 113),Z3963⟩⟩,⟨⟨⟨Z178,Z4070,Z178,Z178⟩,(R (R Z994 u28 28) u148 148),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2805⟩,⟨Z480,(R u71 Z1167 71),(R u122 Z2155 122),(R u57 Z3014 57)⟩,⟨Z644,(R (R Z1366 u28 28) u155 155),(R (R Z2408 u39 39) u45 45),Z3495⟩,⟨Z798,Z1562,Z2647,Z3983⟩⟩,⟨⟨⟨Z288,(R u33 Z4101 33),Z288,Z288⟩,Z1021,Z1859,Z2850⟩,⟨Z520,Z1200,(R (R Z2220 u105 105) u123 123),(R (R Z3208 u94 94) u125 125)⟩,⟨Z693,Z1426,Z2437,Z3750⟩,⟨Z879,Z1589,Z2663,(R u33 Z4003 33)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1075 u69 69),(R u101 Z1936 101),Z2888⟩,⟨Z557,Z1224,(R u101 Z2304 101),(R Z3262 u123 123)⟩,⟨(R u71 Z739 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2479,Z3943⟩,⟨Z909,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2695 u124 124),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u33 Z4051 33),(R u65 Z66 65),(R u65 Z66 65)⟩,Z961,Z1755,Z2791⟩,⟨⟨Z452,Z4167,Z452,Z452⟩,Z1129,Z2057,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z596,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2371,Z3384⟩,⟨Z778,Z1518,(R (R Z2616 u49 49) u179 179),Z3968⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,Z999,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z2815⟩,⟨Z484,(R u71 Z1174 71),Z2170,(R u57 Z3118 57)⟩,⟨Z652,Z1375,Z2414,Z3505⟩,⟨Z802,Z1566,Z2651,Z3990⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4108,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1050,Z1867,(R Z2857 u103 103)⟩,⟨Z526,Z1206,Z2251,Z3231⟩,⟨(R Z702 u94 94),Z1434,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3811⟩,⟨(R (R Z889 u2 2) u17 17),Z1594,(R u60 Z2667 60),Z4010⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4145,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1097 u150 150),(R u101 Z1940 101),Z2899⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1228,Z2329,Z3294⟩,⟨(R u71 Z746 71),Z1502,Z2485,Z3948⟩,⟨Z915,Z1638,(R u101 Z2736 101),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4058,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z969 u67 67),(R Z1759 u97 97),Z2795⟩,⟨Z467,(R u7 Z1143 7),(R Z2061 u103 103),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z626,(R u122 Z1334 122),Z2375,Z3390⟩,⟨Z787,Z1553,Z2626,Z3974⟩⟩,⟨⟨⟨(R Z188 u67 67),(R u33 Z4079 33),(R Z188 u67 67),(R Z188 u67 67)⟩,Z1004,Z1848,Z2833⟩,⟨Z491,Z1184,(R (R (R Z2195 u35 35) u44 44) u171 171),Z3167⟩,⟨Z668,(R (R Z1390 u89 89) u123 123),Z2421,Z3548⟩,⟨Z809,Z1580,(R u60 Z2655 60),Z3994⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4113,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1056,(R u101 Z1891 101),Z2863⟩,⟨Z538,Z1213,Z2258,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z710 7),(R Z1445 u124 124),Z2462,Z3854⟩,⟨Z895,Z1600,Z2679,Z4015⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4149,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,Z2028,Z2907⟩,⟨Z577,Z1233,Z2348,Z3304⟩,⟨Z758,Z1506,Z2554,Z3954⟩,⟨Z926,(R Z1653 u94 94),Z2764,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,(R Z1658 u94 94),Z2780⟩,⟨⟨(R u71 Z370 71),Z4156,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1121,Z2049,(R u57 Z2919 57)⟩,⟨Z587,(R (R Z1256 u9 9) u17 17),Z2362,(R Z3312 u124 124)⟩,⟨Z770,Z1511,(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),Z3960⟩⟩,⟨⟨⟨Z159,Z4064,Z159,Z159⟩,Z989,Z1799,Z2800⟩,⟨Z477,(R u71 Z1161 71),(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨Z635,(R (R Z1363 u28 28) u155 155),Z2401,Z3488⟩,⟨Z795,Z1558,(R (R Z2642 u113 113) u123 123),Z3980⟩⟩,⟨⟨⟨Z284,(R u33 Z4093 33),Z284,Z284⟩,Z1018,Z1854,Z2841⟩,⟨Z512,Z1196,(R (R Z2217 u105 105) u123 123),(R (R Z3183 u58 58) u190 190)⟩,⟨Z683,Z1422,(R Z2433 u103 103),Z3610⟩,⟨Z864,Z1585,Z2660,Z4000⟩⟩,⟨⟨⟨Z334,Z4136,Z334,Z334⟩,(R Z1070 u69 69),(R u101 Z1933 101),(R (R Z2885 u64 64) u184 184)⟩,⟨Z546,Z1221,(R Z2270 u124 124),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z725 7),Z1487,Z2472,Z3940⟩,⟨Z904,Z1608,Z2689,(R u33 Z4020 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,Z954,Z1752,Z2786⟩,⟨⟨(R u65 Z424 65),Z4161,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1126 u94 94),Z2054,(R u122 (R u121 Z2977 121) 122)⟩,⟨Z593,Z1305,Z2368,Z3357⟩,⟨Z774,Z1515,Z2594,Z3964⟩⟩,⟨⟨⟨Z179,Z4071,Z179,Z179⟩,(R (R Z995 u28 28) u148 148),Z1818,Z2806⟩,⟨Z481,(R u71 Z1169 71),(R u122 Z2159 122),(R u57 Z3015 57)⟩,⟨(R Z647 u69 69),(R Z1367 u155 155),Z2409,Z3500⟩,⟨Z799,Z1563,Z2648,Z3984⟩⟩,⟨⟨⟨Z290,Z4105,Z290,Z290⟩,Z1022,Z1861,(R Z2853 u103 103)⟩,⟨Z522,Z1202,(R Z2221 u123 123),Z3211⟩,⟨Z696,Z1428,Z2439,Z3754⟩,⟨Z882,Z1590,(R u60 Z2664 60),Z4005⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4141,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1076,(R u101 Z1937 101),Z2889⟩,⟨(R (R Z567 u28 28) u140 140),Z1225,(R u101 Z2311 101),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z740 71),(R (R Z1497 u94 94) u125 125),Z2482,Z3944⟩,⟨Z912,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2697 u124 124),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4053,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z964 u67 67),Z1756,Z2792⟩,⟨Z453,(R u7 Z1135 7),(R Z2058 u103 103),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z597,(R (R Z1313 u58 58) u154 154),Z2372,Z3385⟩,⟨Z779,Z1519,(R (R (R Z2618 u35 35) u49 49) u179 179),Z3971⟩⟩,⟨⟨⟨Z185,Z4075,Z185,Z185⟩,Z1000,(R (R (R Z1843 u35 35) u44 44) u164 164),Z2824⟩,⟨Z485,(R u71 Z1175 71),(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),(R (R Z3129 u45 45) u53 53)⟩,⟨Z659,Z1384,Z2415,Z3506⟩,⟨Z803,Z1568,(R u60 Z2652 60),Z3991⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4109,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1051,Z1868,(R Z2858 u103 103)⟩,⟨Z529,Z1209,Z2253,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z703 u94 94),Z1437,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823⟩,⟨Z891,Z1595,Z2674,Z4011⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4146,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1103,(R u101 Z1941 101),Z2901⟩,⟨Z574,Z1229,Z2341,Z3298⟩,⟨(R u71 Z748 71),Z1503,Z2486,Z3951⟩,⟨Z916,Z1641,(R u101 Z2742 101),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4059,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R Z1760 u97 97),Z2796⟩,⟨Z469,(R u7 Z1146 7),Z2117,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z628,(R (R Z1335 u89 89) u94 94),Z2376,Z3425⟩,⟨Z788,Z1554,Z2627,Z3975⟩⟩,⟨⟨⟨(R Z189 u67 67),(R u33 Z4085 33),(R Z189 u67 67),(R Z189 u67 67)⟩,Z1009,Z1850,Z2834⟩,⟨Z492,Z1187,Z2201,Z3178⟩,⟨Z671,(R (R Z1391 u89 89) u123 123),Z2424,Z3550⟩,⟨(R u65 Z840 65),Z1581,(R u60 Z2656 60),Z3995⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4132,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R u101 Z1892 101),Z2875⟩,⟨(R Z540 u67 67),Z1215,Z2260,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z713 7),(R Z1446 u124 124),Z2463,Z3866⟩,⟨Z897,Z1603,Z2680,Z4016⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4151,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,Z2029,Z2908⟩,⟨Z579,Z1234,Z2356,Z3305⟩,⟨Z761,Z1507,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z3955⟩,⟨Z935,(R Z1654 u94 94),Z2766,(R u33 Z4036 33)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,Z1749,Z2781⟩,⟨⟨Z386,Z4157,Z386,Z386⟩,(R Z1123 u94 94),Z2051,(R u57 Z2922 57)⟩,⟨Z588,Z1288,Z2365,(R Z3316 u124 124)⟩,⟨Z771,Z1512,(R (R (R Z2567 u34 34) u58 58) u178 178),Z3961⟩⟩,⟨⟨⟨Z161,(R u33 Z4065 33),Z161,Z161⟩,(R (R Z991 u28 28) u148 148),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2801⟩,⟨Z478,(R u71 Z1163 71),(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),(R u57 Z3012 57)⟩,⟨Z637,(R (R Z1364 u28 28) u155 155),(R (R Z2404 u39 39) u45 45),Z3489⟩,⟨Z796,Z1559,(R (R Z2644 u113 113) u123 123),Z3981⟩⟩,⟨⟨⟨Z285,(R u33 Z4095 33),Z285,Z285⟩,Z1019,Z1856,Z2843⟩,⟨(R (R Z514 u3 3) u9 9),Z1197,(R Z2218 u105 105),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z685,Z1423,(R Z2434 u103 103),Z3613⟩,⟨Z875,Z1586,(R u60 Z2661 60),Z4001⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4138,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1072 u69 69),(R u101 Z1934 101),Z2886⟩,⟨Z547,Z1222,(R Z2272 u124 124),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z733 71),(R (R Z1494 u89 89) u94 94),Z2476,Z3941⟩,⟨Z906,Z1609,Z2692,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,Z1753,Z2788⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4163,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1127 u94 94),Z2055,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z594,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2369,Z3359⟩,⟨Z775,Z1516,Z2601,Z3965⟩⟩,⟨⟨⟨Z181,Z4072,Z181,Z181⟩,(R (R Z996 u28 28) u148 148),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z2811⟩,⟨Z482,(R u71 Z1171 71),Z2161,(R u57 Z3106 57)⟩,⟨(R Z649 u69 69),Z1372,Z2411,Z3501⟩,⟨Z800,Z1564,(R u60 Z2649 60),(R u33 Z3985 33)⟩⟩,⟨⟨⟨Z291,Z4106,Z291,Z291⟩,Z1023,Z1865,(R Z2855 u103 103)⟩,⟨Z523,Z1203,(R (R Z2222 u105 105) u123 123),Z3225⟩,⟨(R Z699 u94 94),Z1431,Z2444,Z3756⟩,⟨(R (R Z885 u2 2) u17 17),Z1591,(R u60 Z2665 60),Z4008⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1089,(R u101 Z1938 101),Z2895⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1226,(R u101 Z2317 101),Z3292⟩,⟨(R u71 Z742 71),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2483,Z3945⟩,⟨Z913,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2699 u124 124),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4056,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z966 u67 67),Z1757,Z2793⟩,⟨Z456,(R u7 Z1137 7),(R Z2059 u103 103),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z598,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2373,Z3386⟩,⟨Z780,Z1520,(R (R Z2619 u35 35) u179 179),Z3972⟩⟩,⟨⟨⟨Z186,Z4077,Z186,Z186⟩,Z1001,(R (R (R Z1844 u34 34) u44 44) u164 164),(R (R Z2829 u39 39) u53 53)⟩,⟨Z489,Z1177,(R (R (R Z2193 u41 41) u44 44) u171 171),Z3158⟩,⟨Z664,(R Z1388 u89 89),Z2418,Z3524⟩,⟨Z804,Z1574,Z2653,Z3992⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4110,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1053,Z1869,Z2859⟩,⟨Z531,Z1210,Z2254,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z704 u94 94),(R Z1442 u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3824⟩,⟨Z892,Z1597,Z2676,Z4012⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4147,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1105,Z1957,Z2902⟩,⟨Z575,Z1230,Z2342,Z3299⟩,⟨(R u71 Z751 71),Z1504,Z2487,Z3952⟩,⟨Z917,Z1649,(R (R Z2748 u113 113) u125 125),Z4033⟩⟩⟩,⟨⟨⟨⟨Z87,Z4060,Z87,Z87⟩,Z971,(R Z1761 u97 97),Z2797⟩,⟨Z470,(R u7 Z1148 7),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z629,Z1341,Z2377,Z3427⟩,⟨Z790,Z1555,Z2630,Z3976⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u33 Z4087 33),(R Z190 u67 67),(R Z190 u67 67)⟩,Z1010,Z1851,Z2836⟩,⟨Z493,Z1191,Z2203,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z679,(R Z1392 u123 123),Z2427,Z3555⟩,⟨(R u65 Z843 65),Z1582,Z2657,Z3997⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4133,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1060,(R u101 Z1901 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z541 u67 67),Z1217,Z2262,Z3246⟩,⟨(R u7 Z714 7),Z1447,Z2464,Z3867⟩,⟨Z901,Z1604,Z2683,Z4017⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4152,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1114,(R (R Z2033 u38 38) u39 39),Z2909⟩,⟨Z581,(R u57 Z1239 57),Z2358,Z3306⟩,⟨Z762,Z1508,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3956⟩,⟨(R (R Z938 u3 3) u17 17),(R Z1655 u94 94),Z2768,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4045,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z950,Z1750,Z2783⟩,⟨⟨(R u65 Z415 65),Z4158,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1124 u94 94),Z2052,(R u57 Z2925 57)⟩,⟨Z591,Z1294,Z2366,Z3328⟩,⟨Z772,Z1513,(R u122 Z2578 122),Z3962⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4067,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R (R Z992 u28 28) u148 148),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2802⟩,⟨Z479,(R u71 Z1165 71),Z2154,(R u57 Z3013 57)⟩,⟨Z641,(R (R Z1365 u28 28) u155 155),(R (R Z2406 u39 39) u45 45),Z3491⟩,⟨Z797,Z1560,(R (R Z2646 u113 113) u123 123),Z3982⟩⟩,⟨⟨⟨Z287,(R u33 Z4099 33),Z287,Z287⟩,Z1020,Z1857,Z2847⟩,⟨(R (R Z515 u3 3) u9 9),Z1199,(R (R Z2219 u105 105) u123 123),(R u122 Z3201 122)⟩,⟨Z687,Z1425,Z2435,Z3689⟩,⟨Z877,Z1588,(R u60 Z2662 60),Z4002⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4139,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1074 u69 69),(R u101 Z1935 101),Z2887⟩,⟨Z551,Z1223,(R Z2273 u124 124),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z736 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2478,Z3942⟩,⟨Z907,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2694 u124 124),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4050,(R u65 Z65 65),(R u65 Z65 65)⟩,Z958,Z1754,Z2790⟩,⟨⟨Z440,Z4164,Z440,Z440⟩,(R Z1128 u94 94),Z2056,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z595,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2370,Z3382⟩,⟨Z777,Z1517,(R (R (R Z2615 u35 35) u49 49) u179 179),(R u33 Z3966 33)⟩⟩,⟨⟨⟨Z182,Z4073,Z182,Z182⟩,Z997,(R (R (R Z1841 u34 34) u35 35) u164 164),Z2813⟩,⟨Z483,(R u71 Z1172 71),(R Z2165 u105 105),(R u57 Z3112 57)⟩,⟨(R Z651 u69 69),Z1373,Z2412,Z3503⟩,⟨Z801,Z1565,Z2650,Z3987⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,(R (R (R Z1049 u5 5) u17 17) u53 53),Z1866,(R Z2856 u103 103)⟩,⟨Z525,Z1205,Z2250,Z3227⟩,⟨(R Z701 u94 94),Z1432,Z2450,Z3757⟩,⟨(R (R Z887 u2 2) u17 17),Z1592,Z2666,Z4009⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4143,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1094,(R u101 Z1939 101),Z2897⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1227,(R (R Z2325 u105 105) u125 125),Z3293⟩,⟨(R u71 Z745 71),Z1501,Z2484,(R u33 Z3946 33)⟩,⟨Z914,Z1637,(R u101 Z2729 101),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4057,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z968 u67 67),Z1758,Z2794⟩,⟨Z459,(R u7 Z1139 7),(R Z2060 u103 103),(R (R u122 Z2998 122) u124 124)⟩,⟨Z599,(R u122 Z1329 122),Z2374,Z3388⟩,⟨Z785,Z1525,(R (R (R Z2620 u35 35) u49 49) u179 179),Z3973⟩⟩,⟨⟨⟨Z187,Z4078,Z187,Z187⟩,Z1002,Z1847,(R (R Z2830 u39 39) u53 53)⟩,⟨Z490,Z1182,(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),Z3166⟩,⟨Z665,(R (R Z1389 u89 89) u123 123),Z2420,Z3545⟩,⟨Z808,Z1579,Z2654,Z3993⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4112,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1054,Z1870,Z2862⟩,⟨Z535,Z1212,Z2256,(R (R Z3234 u64 64) u191 191)⟩,⟨Z705,(R Z1444 u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3825⟩,⟨Z894,Z1598,Z2677,Z4013⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4148,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1108,Z2011,Z2906⟩,⟨Z576,Z1231,Z2345,Z3300⟩,⟨Z754,Z1505,Z2541,Z3953⟩,⟨Z922,Z1651,Z2753,Z4034⟩⟩⟩,⟨⟨⟨⟨Z141,Z4061,Z141,Z141⟩,Z976,(R Z1762 u97 97),Z2798⟩,⟨Z472,(R u7 Z1149 7),(R (R (R (R Z2139 u34 34) u41 41) u44 44) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z631,Z1358,Z2382,Z3469⟩,⟨Z791,Z1556,Z2639,Z3978⟩⟩,⟨⟨⟨(R Z191 u67 67),(R u33 Z4089 33),(R Z191 u67 67),(R Z191 u67 67)⟩,Z1011,Z1852,Z2837⟩,⟨Z499,Z1193,Z2205,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z680,(R (R Z1393 u89 89) u123 123),(R Z2430 u103 103),Z3598⟩,⟨(R u65 Z849 65),Z1583,(R u60 Z2658 60),Z3998⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4134,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1064,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z544 u67 67),Z1219,Z2264,Z3247⟩,⟨(R u7 Z722 7),(R Z1469 u157 157),Z2465,Z3868⟩,⟨Z902,Z1605,Z2685,Z4018⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4153,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1115,(R (R Z2035 u38 38) u39 39),Z2910⟩,⟨Z582,(R u57 Z1242 57),Z2359,Z3310⟩,⟨Z764,Z1509,(R (R (R Z2564 u34 34) u49 49) u178 178),Z3958⟩,⟨(R (R Z943 u3 3) u17 17),(R Z1656 u94 94),Z2771,Z4041⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
