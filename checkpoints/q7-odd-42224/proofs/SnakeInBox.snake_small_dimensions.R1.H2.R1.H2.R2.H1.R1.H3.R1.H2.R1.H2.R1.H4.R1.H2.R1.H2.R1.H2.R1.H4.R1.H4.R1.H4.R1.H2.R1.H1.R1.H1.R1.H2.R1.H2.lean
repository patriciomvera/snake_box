import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2470875 : Store4 := (node (node (node (node (node (lf 286739) (lf 62126769446953) (lf 15504007331) (lf 3219847)) (node (lf 1243008891927830546) (lf 69823216672799) (lf 15906726061) (lf 1243008891927830546)) (node (lf 10805829787) (lf 876621) (lf 1153061708849987774) (lf 10805829787)) (node (lf 1384489) (lf 5973401673) (lf 3424567) (lf 1384489))) (node (node (lf 1122313) (lf 34638441930791) (lf 13208364209916567142438) (lf 139648178307096)) (node (lf 10256777044239291965458) (lf 7084410014100092207262) (lf 69826438324327) (lf 10256777044239291965458)) (node (lf 35736342732817) (lf 53331750395977) (lf 17249067201) (lf 35736342732817)) (node (lf 8560118005452542083208) (lf 1558297154291458074) (lf 3342663) (lf 8560118005452542083208))) (node (node (lf 42332338626565) (lf 3825655833) (lf 62129453998121) (lf 1572928)) (node (lf 84628054252200188107210760) (lf 178125984563269) (lf 111225898279995991999184944) (lf 84628054252200188107210760)) (node (lf 1335331) (lf 1728659) (lf 3383707) (lf 1335331)) (node (lf 90673421238057828838834188) (lf 15101305037) (lf 3391835) (lf 90673421238057828838834188))) (node (node (lf 5436219409) (lf 35738222026797) (lf 7449960491) (lf 139651399532616)) (node (lf 87421711769747) (lf 15436792007) (lf 16577781943) (lf 87421711769747)) (node (lf 11342749829) (lf 120960776175764) (lf 3522841) (lf 11342749829)) (node (lf 12819226791) (lf 140202699612375) (lf 3457387) (lf 12819226791)))) (node (node (node (lf 10872832132) (lf 106114751783081) (lf 15906414757) (lf 3408255)) (node (lf 86321931657349) (lf 106115691372719) (lf 16175177933) (lf 86321931657349)) (node (lf 10671579287) (lf 1925339) (lf 8658083953) (lf 10671579287)) (node (lf 57727112241161) (lf 53332287234073) (lf 3440955) (lf 57727112241161))) (node (node (lf 9740205143287027277828) (lf 1396149973103861782) (lf 9076843046387410583718) (lf 117658213859356)) (node (lf 100615985504407) (lf 96718788228421268288241712) (lf 140203907735787) (lf 100615985504407)) (node (lf 53330676293657) (lf 62128917192777) (lf 17248821441) (lf 53330676293657)) (node (lf 58827831877675) (lf 14967070931) (lf 3490121) (lf 58827831877675))) (node (node (lf 148437157003280) (lf 3825541145) (lf 15638257865) (lf 1884262)) (node (lf 119307280507017) (lf 13490495621) (lf 9445818464107210014928) (lf 119307280507017)) (node (lf 11476983971) (lf 14832836819) (lf 3326217) (lf 11476983971)) (node (lf 1062946280693858444) (lf 1810589) (lf 3318163) (lf 1062946280693858444))) (node (node (lf 11879456905) (lf 1564735) (lf 16040943787) (lf 139654083887216)) (node (lf 120409073868947) (lf 48933703852041) (lf 860217) (lf 120409073868947)) (node (lf 30239724216359) (lf 1540279456911376406) (lf 3326241) (lf 30239724216359)) (node (lf 26941189365801) (lf 1144037465621446814) (lf 3375473) (lf 26941189365801)))) (node (node (node (lf 4630585349) (lf 97318390276241) (lf 129757540286628) (lf 3539327)) (node (lf 1237015) (lf 140200686117023) (lf 15906480301) (lf 1237015)) (node (lf 14966579351) (lf 6241755205) (lf 70927023743041) (lf 14966579351)) (node (lf 89464347826477860678565896) (lf 14564384969) (lf 3440961) (lf 89464347826477860678565896))) (node (node (lf 110512261111941) (lf 1107989974287311014) (lf 7584161895) (lf 117659019165736)) (node (lf 118209782210711) (lf 96718788228420168508112928) (lf 1080995317913796782) (lf 118209782210711)) (node (lf 106113677910169) (lf 12396644407632368042000) (lf 3227907) (lf 106113677910169)) (node (lf 129204227498147) (lf 53332555816989) (lf 3342667) (lf 129204227498147))) (node (node (lf 11678236816) (lf 106115288604825) (lf 16175145161) (lf 109964048269376)) (node (lf 7969822190145161576596) (lf 1630279) (lf 2023651) (lf 7969822190145161576596)) (node (lf 24741763391523) (lf 14161584277) (lf 3260687) (lf 24741763391523)) (node (lf 4228259887) (lf 69825498701915) (lf 3514795) (lf 4228259887))) (node (node (lf 14027202705) (lf 35738356211743) (lf 62129722466349) (lf 14027202705)) (node (lf 51129237069845) (lf 99135754527527676485861384) (lf 2097372) (lf 51129237069845)) (node (lf 100616656707747) (lf 9076798002144061571222) (lf 3375401) (lf 100616656707747)) (node (lf 62125695688745) (lf 106390194929471083827036192) (lf 3252619) (lf 62125695688745)))) (node (node (node (lf 13221568645) (lf 132503030800529) (lf 57731273252903) (lf 105563317338136)) (node (lf 47832446984211) (lf 140200551866543) (lf 69826572574827) (lf 47832446984211)) (node (lf 53328528793625) (lf 14832738501) (lf 8657838145) (lf 53328528793625)) (node (lf 128104984289447) (lf 14564270233) (lf 3227973) (lf 128104984289447))) (node (node (lf 110512261243017) (lf 1515577) (lf 7047274537) (lf 117659287601196)) (node (lf 1253401) (lf 1153027620231119008) (lf 1974385) (lf 1253401)) (node (lf 106113677861009) (lf 1080978823225868432) (lf 3449251) (lf 106113677861009)) (node (lf 1053937981860438178) (lf 1810651) (lf 3359063) (lf 1053937981860438178))) (node (node (lf 2214731785) (lf 12752216234) (lf 1080992019110232232) (lf 117661166649416)) (node (lf 1269787) (lf 179227241136199) (lf 17114783975) (lf 1269787)) (node (lf 11342749859) (lf 120960776290500) (lf 3227927) (lf 11342749859)) (node (lf 12819243183) (lf 12913288357382577635358) (lf 3506535) (lf 12819243183))) (node (node (lf 10403094675) (lf 34638576148527) (lf 16175177963) (lf 10403094675)) (node (lf 4228128799) (lf 8560262138234951729288) (lf 1720445434923434046) (lf 4228128799)) (node (lf 127005875298467) (lf 1777753) (lf 3195179) (lf 127005875298467)) (node (lf 35737416605713) (lf 1892579) (lf 3473785) (lf 35737416605713))))) (node (node (node (node (lf 141839281831940) (lf 62125695639569) (lf 15772442787) (lf 3416479)) (node (lf 86321931657363) (lf 106115691405487) (lf 1974509) (lf 86321931657363)) (node (lf 10805829783) (lf 181426532859980) (lf 1153061708313116862) (lf 10805829783)) (node (lf 57727112241189) (lf 48934106505241) (lf 3473719) (lf 57727112241189))) (node (node (lf 22541666230281) (lf 34638441930775) (lf 9076870068535266394310) (lf 92369446043676)) (node (lf 87421443301523) (lf 9371810785588751483038) (lf 69826438291503) (lf 87421443301523)) (node (lf 53328528777233) (lf 62127843418185) (lf 141304358904001) (lf 53328528777233)) (node (lf 8560118009301034123400) (lf 14967087323) (lf 3375433) (lf 8560118009301034123400))) (node (node (lf 86321394720901) (lf 35737953443865) (lf 7047028777) (lf 1638472)) (node (lf 101715094462613) (lf 178125984538628) (lf 111225898279995991998988336) (lf 101715094462613)) (node (lf 1306066984232058915) (lf 14698602707) (lf 3178761) (lf 1306066984232058915)) (node (lf 90673421238059478307602444) (lf 15101304989) (lf 3178845) (lf 90673421238059478307602444))) (node (node (lf 10805715085) (lf 35738222026781) (lf 1630363545496281130) (lf 123159664394326)) (node (lf 102815008792731) (lf 1646665) (lf 16577650871) (lf 102815008792731)) (node (lf 11611185285) (lf 1761367) (lf 3440927) (lf 11611185285)) (node (lf 16040452263) (lf 140202699579551) (lf 3195245) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 132503030849705) (lf 129757943185604) (lf 3441023)) (node (lf 10537345173) (lf 106115691372703) (lf 16175177901) (lf 10537345173)) (node (lf 12819095707) (lf 15705260236) (lf 8658083937) (lf 12819095707)) (node (lf 89464347826477860678582308) (lf 6510288921) (lf 3522875) (lf 89464347826477860678582308))) (node (node (lf 84122371432581) (lf 1396146674501730326) (lf 9076870068535266164902) (lf 1376296)) (node (lf 118209782161559) (lf 96718788228421268288241696) (lf 140203907735783) (lf 118209782161559)) (node (lf 53330676293649) (lf 53331750363153) (lf 1157564758318907584) (lf 53330676293649)) (node (lf 10994520702001000833058) (lf 14967070875) (lf 3162443) (lf 10994520702001000833058))) (node (node (lf 1302673) (lf 106115288719529) (lf 15638257833) (lf 1966192)) (node (lf 101715094446217) (lf 13490495621) (lf 9445818464107210014896) (lf 101715094446217)) (node (lf 15235080355) (lf 14564352197) (lf 3162383) (lf 15235080355)) (node (lf 1433647) (lf 14832738461) (lf 3375457) (lf 1433647))) (node (node (lf 14026940553) (lf 35738356244535) (lf 1071986469458690218) (lf 14026940553)) (node (lf 981871590655615122) (lf 99135754527527676485877828) (lf 1693423835615526968) (lf 981871590655615122)) (node (lf 56628003282983) (lf 12617996333166656798742) (lf 3359011) (lf 56628003282983)) (node (lf 35737416622125) (lf 1843297) (lf 3441009) (lf 35737416622125)))) (node (node (node (lf 78582687194285503361908741) (lf 132503030833321) (lf 129757942939812) (lf 85772107743256)) (node (lf 30238247673875) (lf 105015911309487) (lf 15906480301) (lf 30238247673875)) (node (lf 14966841503) (lf 7315497029) (lf 70927023611969) (lf 14966841503)) (node (lf 97318121824421) (lf 14564384921) (lf 3522881) (lf 97318121824421))) (node (node (lf 92919001391241) (lf 1107989974287310998) (lf 62129454243913) (lf 126455112319016)) (node (lf 819742003801809042) (lf 141300197744817) (lf 1144046262788374702) (lf 819742003801809042)) (node (lf 123705863954585) (lf 12396716465226405969936) (lf 3252619) (lf 123705863954585)) (node (lf 129205167038635) (lf 53332555702301) (lf 3178833) (lf 129205167038635))) (node (node (lf 1187857) (lf 105565532897432) (lf 16175145129) (lf 117660629778496)) (node (lf 7969822186296669536392) (lf 56630687899719) (lf 2023635) (lf 7969822186296669536392)) (node (lf 24741763391493) (lf 14832836805) (lf 3293455) (lf 24741763391493)) (node (lf 3154468903) (lf 69825498701911) (lf 3359079) (lf 3154468903))) (node (node (lf 7674638256168252833928) (lf 69823350956087) (lf 1639371844329750572) (lf 7674638256168252833928)) (node (lf 33537319477269) (lf 110514274869385) (lf 1933532) (lf 33537319477269)) (node (lf 127004935774371) (lf 9076770979996205891734) (lf 3424553) (lf 127004935774371)) (node (lf 35737416605737) (lf 106390194929469984315408416) (lf 3375481) (lf 35737416605737)))) (node (node (node (lf 10000375941) (lf 132504104607889) (lf 1612349146718330950) (lf 109961363914776)) (node (lf 47832447049751) (lf 140200551866527) (lf 69826572574823) (lf 47832447049751)) (node (lf 53330676293663) (lf 15906480325) (lf 70926084087873) (lf 53330676293663)) (node (lf 128104984289445) (lf 1008925627905540248) (lf 3162439) (lf 128104984289445))) (node (node (lf 900803498022609028) (lf 35737953558569) (lf 57731273269289) (lf 131952938975276)) (node (lf 31338296188937) (lf 9445602264933327044768) (lf 62129856913489) (lf 31338296188937)) (node (lf 123705863905425) (lf 1080987069898653840) (lf 3457285) (lf 123705863905425)) (node (lf 1053944579064430763) (lf 14832853149) (lf 3424599) (lf 1053944579064430763))) (node (node (lf 5435957257) (lf 12752216218) (lf 1925227) (lf 123158724870216)) (node (lf 32437673631771) (lf 127008023060679) (lf 17114783959) (lf 32437673631771)) (node (lf 11611185315) (lf 120960776290452) (lf 3277079) (lf 11611185315)) (node (lf 16040468655) (lf 123710025195735) (lf 3539303) (lf 16040468655))) (node (node (lf 10403111059) (lf 34638576148511) (lf 132507057873069) (lf 10403111059)) (node (lf 6375612447) (lf 8560262142083443769480) (lf 1720445434923302974) (lf 6375612447)) (node (lf 127005875364007) (lf 53332287348809) (lf 3522861) (lf 127005875364007)) (node (lf 62126769446957) (lf 1925347) (lf 3506553) (lf 62126769446957))))) (node (node (node (node (lf 1204357) (lf 91882494649641645491191824) (lf 15906660549) (lf 3359103)) (node (lf 10268876947) (lf 106115691405471) (lf 16175177933) (lf 10268876947)) (node (lf 12819112095) (lf 1794253) (lf 1148553160883421374) (lf 12819112095)) (node (lf 31339370061863) (lf 5973401625) (lf 3506487) (lf 31339370061863))) (node (node (lf 40134926082057) (lf 31339772698647) (lf 9076870068535266394278) (lf 94568469331996)) (node (lf 100615582834835) (lf 9371810785588483047582) (lf 13503584177088541573166) (lf 100615582834835)) (node (lf 53330676293661) (lf 62128917192781) (lf 17248952545) (lf 53330676293661)) (node (lf 8560118009301034107016) (lf 14832853203) (lf 3424585) (lf 8560118009301034107016))) (node (node (lf 918820095555379332) (lf 4362543145) (lf 13282160193960348811304) (lf 1753174)) (node (lf 88520954929289) (lf 13758963909) (lf 111225898279995991730552880) (lf 88520954929289)) (node (lf 11208532131) (lf 14430134419) (lf 3227913) (lf 11208532131)) (node (lf 1062946280693907620) (lf 1810637) (lf 3195229) (lf 1062946280693907620))) (node (node (lf 11879456909) (lf 33539064438813) (lf 16040960235) (lf 131955757547606)) (node (lf 120409073885339) (lf 57729796874311) (lf 1144050110474928310) (lf 120409073885339)) (node (lf 1368103) (lf 1540282755513507910) (lf 3522847) (lf 1368103)) (node (lf 16040583343) (lf 1008928926708973726) (lf 3285391) (lf 16040583343)))) (node (node (node (lf 872488965) (lf 132504104607919) (lf 129757943185572) (lf 3473791)) (node (lf 10268876933) (lf 140200686117047) (lf 1941709) (lf 10268876933)) (node (lf 14966579355) (lf 6241787981) (lf 8658083905) (lf 14966579355)) (node (lf 89464347826474012186542088) (lf 5973286937) (lf 3350935) (lf 89464347826474012186542088))) (node (node (lf 92918464454789) (lf 105015642742935) (lf 9076870067985174806694) (lf 105564391079976)) (node (lf 100615985488019) (lf 96718788228421268288176160) (lf 140203773485287) (lf 100615985488019)) (node (lf 87045020344130017658339344) (lf 62127843385361) (lf 3187075) (lf 87045020344130017658339344)) (node (lf 10994736881380318601250) (lf 999920078253867162) (lf 3195211) (lf 10994736881380318601250))) (node (node (lf 1433745) (lf 106115288719513) (lf 132506789404841) (lf 2080894)) (node (lf 6789122479188201341064) (lf 1679557) (lf 8892402629997261095088) (lf 6789122479188201341064)) (node (lf 1017906985415508131) (lf 14832787653) (lf 3211535) (lf 1017906985415508131)) (node (lf 3288719403) (lf 1826911) (lf 3440993) (lf 3288719403))) (node (node (lf 11879587985) (lf 69823350956091) (lf 1941613) (lf 11879587985)) (node (lf 981886983952629915) (lf 99135754527523827993837576) (lf 17181802716) (lf 981886983952629915)) (node (lf 56628540153895) (lf 9076798002144061571270) (lf 3195173) (lf 56628540153895)) (node (lf 62125695688749) (lf 106390194929471084095537232) (lf 3457393) (lf 62125695688749)))) (node (node (node (lf 10000343173) (lf 106114751733905) (lf 1892455) (lf 92369177608216)) (node (lf 30238650343447) (lf 105015911309471) (lf 1957999) (lf 30238650343447)) (node (lf 1318945) (lf 14832771277) (lf 8657969249) (lf 1318945)) (node (lf 92919941079177) (lf 15101272265) (lf 3547567) (lf 92919941079177))) (node (node (lf 110511187435657) (lf 1107986675685179542) (lf 62129454243881) (lf 1409068)) (node (lf 963857191877664914) (lf 869299194036617376) (lf 1144046262788341934) (lf 963857191877664914)) (node (lf 88521223381137) (lf 1080987069898653896) (lf 3350935) (lf 88521223381137)) (node (lf 129205167022243) (lf 1567303803656044572) (lf 3244369) (lf 129205167022243))) (node (node (lf 2214731789) (lf 11584834534455803985946) (lf 15638012073) (lf 131954281152576)) (node (lf 7969822190145161576584) (lf 179226167279687) (lf 1859795) (lf 7969822190145161576584)) (node (lf 1315075282931302404) (lf 14564237461) (lf 3326223) (lf 1315075282931302404)) (node (lf 11879702699) (lf 53332690001951) (lf 3424615) (lf 11879702699))) (node (node (lf 1204243) (lf 69823350956079) (lf 1639371844329504812) (lf 1204243)) (node (lf 51131384569877) (lf 7969930299079227113608) (lf 2089087) (lf 51131384569877)) (node (lf 100617059377319) (lf 9076798002144061472918) (lf 3457321) (lf 100617059377319)) (node (lf 26941055115281) (lf 9445746397716005191888) (lf 3424633) (lf 26941055115281)))) (node (node (node (lf 11074183301) (lf 8855234388183685070992) (lf 1612349146718330918) (lf 117657945423896)) (node (lf 10256632915856673923090) (lf 140200551833775) (lf 62129856897071) (lf 10256632915856673923090)) (node (lf 35736342732825) (lf 15906611405) (lf 17249067249) (lf 35736342732825)) (node (lf 6789194545579406164104) (lf 1794139) (lf 3211591) (lf 6789194545579406164104))) (node (node (lf 900812294115631236) (lf 4362543159) (lf 7584161865) (lf 1490998)) (node (lf 84628054252200188107210772) (lf 1153027619828400288) (lf 62129722695761) (lf 84628054252200188107210772)) (node (lf 123708011454617) (lf 1761491) (lf 3482023) (lf 123708011454617)) (node (lf 1417261) (lf 14832853149) (lf 3490135) (lf 1417261))) (node (node (lf 3288604689) (lf 12550750362) (lf 7449976939) (lf 126457259802696)) (node (lf 32437539397651) (lf 14362935495) (lf 17114783927) (lf 32437539397651)) (node (lf 95119098552453) (lf 118761350267028) (lf 3326231) (lf 95119098552453)) (node (lf 11745452199) (lf 140202833862875) (lf 3178857) (lf 11745452199))) (node (node (lf 945840594210685075) (lf 69823216705591) (lf 1941739) (lf 945840594210685075)) (node (lf 2080595991) (lf 8560262142083443753096) (lf 1153061708850118878) (lf 2080595991)) (node (lf 819750800968704162) (lf 6510288983) (lf 3309873) (lf 819750800968704162)) (node (lf 62125695672337) (lf 1859747) (lf 3539321) (lf 62125695672337))))) (node (node (node (node (lf 1335443) (lf 97318524526761) (lf 15906709701) (lf 3383707)) (node (lf 10537312403) (lf 140200686117051) (lf 16175177901) (lf 10537312403)) (node (lf 14966595743) (lf 1925325) (lf 2105473) (lf 14966595743)) (node (lf 57727649128487) (lf 6510288969) (lf 3522871) (lf 57727649128487))) (node (node (lf 9740061028098951421956) (lf 1396149973103861798) (lf 8781695141208057757862) (lf 1277980)) (node (lf 118207768879251) (lf 1581121) (lf 132507192090855) (lf 118207768879251)) (node (lf 53328528744465) (lf 53331750395921) (lf 17248952513) (lf 53328528744465)) (node (lf 32438613270563) (lf 14832853147) (lf 3457353) (lf 32438613270563))) (node (node (lf 918828892453732493) (lf 4362543129) (lf 16175145191) (lf 1835104)) (node (lf 119307817394327) (lf 1646789) (lf 111225898279994892218925104) (lf 119307817394327)) (node (lf 11476967587) (lf 14698569875) (lf 3260681) (lf 11476967587)) (node (lf 1062946280693907596) (lf 14832738461) (lf 3244383) (lf 1062946280693907596))) (node (node (lf 10805715081) (lf 35738221912093) (lf 15906726059) (lf 139652339056726)) (node (lf 102815008776339) (lf 44535120453641) (lf 1056857) (lf 102815008776339)) (node (lf 30239321546787) (lf 1540282755513507862) (lf 3178785) (lf 30239321546787)) (node (lf 1450033) (lf 1144037465621479582) (lf 3309935) (lf 1450033)))) (node (node (node (lf 2483101701) (lf 106114751766697) (lf 127558517031076) (lf 3506559)) (node (lf 10537312389) (lf 140200686117039) (lf 1941677) (lf 10537312389)) (node (lf 12819095703) (lf 7315529805) (lf 70927023743073) (lf 12819095703)) (node (lf 89464347826477860678582280) (lf 15101272279) (lf 3375425) (lf 89464347826477860678582280))) (node (node (lf 92919001325701) (lf 855785096552431766) (lf 1908841) (lf 109962437656616)) (node (lf 118209782145171) (lf 96718788228421268019740704) (lf 140203773485231) (lf 118209782145171)) (node (lf 88521357631641) (lf 62128917192721) (lf 3195139) (lf 88521357631641)) (node (lf 102815948431523) (lf 1810525) (lf 3244363) (lf 102815948431523))) (node (node (lf 1433759) (lf 101717107875993) (lf 128108608430249) (lf 105565330604086)) (node (lf 7969714099905612644488) (lf 1613957) (lf 9445818463007429755056) (lf 7969714099905612644488)) (node (lf 1351717) (lf 14832787605) (lf 3244303) (lf 1351717)) (node (lf 3288719399) (lf 53332690034775) (lf 3490145) (lf 3288719399))) (node (node (lf 14027071633) (lf 35738356211759) (lf 62129722712109) (lf 14027071633)) (node (lf 1286173) (lf 99135754527527676485877768) (lf 2097388) (lf 1286173)) (node (lf 10847144907794660253730) (lf 8191327264458147414166) (lf 3309863) (lf 10847144907794660253730)) (node (lf 35737416622121) (lf 106390194929471084095537184) (lf 3482023) (lf 35737416622121)))) (node (node (node (lf 11074084997) (lf 132504104607913) (lf 61029942616103) (lf 1245208)) (node (lf 47832447000599) (lf 140200551866551) (lf 62129856929895) (lf 47832447000599)) (node (lf 53328528793629) (lf 15906513101) (lf 8657969217) (lf 53328528793629)) (node (lf 97318121824393) (lf 15101272217) (lf 3195205) (lf 97318121824393))) (node (node (lf 110512261177481) (lf 1107989974220062870) (lf 7047274569) (lf 102266124582956)) (node (lf 963870386419851410) (lf 1153027620231119024) (lf 1144045712696983726) (lf 963870386419851410)) (node (lf 123705863938201) (lf 1008921229187940496) (lf 3375365) (lf 123705863938201)) (node (lf 837765199746654370) (lf 15101305051) (lf 3342673) (lf 837765199746654370))) (node (node (lf 5435957261) (lf 1414164371881811994) (lf 132506789159081) (lf 139650862661696)) (node (lf 7969822190145161560200) (lf 179227241021511) (lf 16510632146) (lf 7969822190145161560200)) (node (lf 95119098552483) (lf 14832672917) (lf 3195157) (lf 95119098552483)) (node (lf 11879702695) (lf 69825498701855) (lf 3457383) (lf 11879702695))) (node (node (lf 10134659219) (lf 69823350956063) (lf 16175177963) (lf 10134659219)) (node (lf 1302559) (lf 8560226109437932765320) (lf 1720445434923434078) (lf 1302559)) (node (lf 127005875314855) (lf 9076798001593970114710) (lf 3522857) (lf 127005875314855)) (node (lf 62125695672361) (lf 9445746397716005191840) (lf 3449251) (lf 62125695672361)))) (node (node (node (lf 7231862348606289805445) (lf 1499191) (lf 1612345848116068390) (lf 131951596797976)) (node (lf 10256777031044749778962) (lf 140200551833759) (lf 69826572574767) (lf 10256777031044749778962)) (node (lf 53328528777241) (lf 1712209) (lf 17249067233) (lf 53328528777241)) (node (lf 8560118009301034123428) (lf 6376104027) (lf 3227975) (lf 8560118009301034123428))) (node (node (lf 15944059559941) (lf 3825655849) (lf 7584161833) (lf 1523770)) (node (lf 84628054252196339615170568) (lf 1613893) (lf 111225898279995991999184976) (lf 84628054252196339615170568)) (node (lf 8264866511433774596240) (lf 1794259) (lf 3547567) (lf 8264866511433774596240)) (node (lf 90671650296583557193433100) (lf 1843421) (lf 3539287) (lf 90671650296583557193433100))) (node (node (lf 5436088337) (lf 104466155389082) (lf 7315742763) (lf 131954818023496)) (node (lf 50031738724379) (lf 15436677319) (lf 16577781975) (lf 50031738724379)) (node (lf 11611218085) (lf 120960373522580) (lf 3490073) (lf 11611218085)) (node (lf 12819226795) (lf 140202833862871) (lf 3441003) (lf 12819226795))) (node (node (lf 1220629) (lf 69823216672815) (lf 15906726061) (lf 1220629)) (node (lf 86441664369572614550798358) (lf 745549) (lf 1153061708850118846) (lf 86441664369572614550798358)) (node (lf 1035927981531652258) (lf 53332287348761) (lf 3359031) (lf 1035927981531652258)) (node (lf 35737416572945) (lf 15772475619) (lf 3187075) (lf 35737416572945))))))
set_option maxRecDepth 524288 in
private def p2470875 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x123c27940f981f203ec27d4601898e130419286008ea7126c27b42c5858a112420547518d4213023a7c47d09e51d3613a82770a751c5e246871188fa0c2a385c26d0a811a0e23284b08d0301dc05a467f884610a40f184b28c3b0b6c1fc870b0846078c259817d08ca0514206461b8d060d920edc1db0961181e13682a90d0217da301c32b064217ba300c4990b5917fe16882ea8bef126c27c45f18a76167c16b45ef87a20f5c35441a7804a11040c84143834e050a2f6c63b09120c2a2f2c46d098d178e0f98716871300941c487108bc316a41b445df82ce05440c6421d8aaa0b620d7c4650965012e025821c829b06bc0ab8171029a134411a823101520a4c0288033042206722ebc085014a028c06681bf006601422e8c73f061517262e4867f0c3517261c0838d0c3917161c583870c3517061b7837109be0b7a2c6c3fb09ad10ae2c6825a80e700b403940a38682028c073807c816f035c0668393016d109e21384d10855163607480088a670e1c29945698b1a15a22aec58d0ab915262c685488093172402445478bca151a2acc5f10ab1167e2f8859e8b5b18042d640038c02000a2dec6010bc5166e30085c48b2f18042cb45578c02155a2a5c5ff0a9516562ff859a81ff165407f45778b2a15da2bdc5950af516962fb85a48743180c1d045a98ba216f22d3c5d10b51154e2f78552802717bc009456b8bde17b22b2c5ef0bad158e2f785a68287181c0a144638bbe118a2a9c5e108c50e862e083a0828715ac0a140ff8aca03fa2a7c56301fd01262a980488a97152c024453b8a9e0122009c53b002514de29b80128e73093c39c4533887a14ca361c33f0d851b6622986d88d7f092c35f45518aa20122297c4d10821000e29780028e9700b40ce474982da06322c5c5950b151b1603686c48e8f0ff40a64745815e08ca0e1c3cd03851d0e0d78258836306c40a647418d3a17ca058c4e3016208ca39fc1b304b11cf624384128297052c26b4567809204b42a585ff0acd0dd6243815f08250dbe1b784d306e915b6300856c8aa317942a8473b874e096a39cc233046202a436d4737851208c232ec17504610e961d283a306d90a26145828900a118ce32e8443086e18ca32ec62f0872197235ec2150d791cd614e829f00a11cce04883cd06e11cc60b0840c8e5f0f3c1b245998be2166205fc097017d17d62fa85f70bd515162f885448e5b122427646c984961b221a1c37306ea0d0c1f345b187920d7c1b0833d07350c0e2d883028e57134c1ac472987920d6a361c3b9075914e611a823303c21b0a299c515065213ac29c85f48127025404985328e47025c114456187121c8a29fc53f0ac115d60fd82470e5115362a680488a7b14f42ba45b3866601242d985ff0a951ca628b86988e4f146409286988ae717dc2b94725888e1032391c32907e51c8605782348b5f16bc181471f8156093c119471d88961032062c0c503391c6e0b882308e330b34208471784c20aa238ac16904f2089a2afc5d10abd1bd61fc844b0de91c4e1c384ea8e23110419482ee8e1f02ac11a470d871a13aa385c3f909be0b6c22484288e1305b411347078896067a380c3b90e0116e630385b88e0b05840d04703859a0d62380c33f06bd1bfe1fc82c70892103a37ec4df067a135a37dc161059e103a37cc0a900a11bde19f83588deb0564206420b84160142379c4770de30fec205421b811a0d72106c21b041a01422d5c06d03b60142296c52d0b560c0a377c2e1089e0b72376c49b086a19c2375c10d07560f9a374c27d04511b9e163840a8dcb126c25f46e38a4213ba2d6c5ad06050a6e26e823285330a6414d80508dc3120c32a460584fa195a142c08b07920cf41ad40e381c60a5412d428385060a122a0c3d309f5117e14b82328387150430284fa837f05d4149822e835b06fc0e1845f03591b7e26a835a8dbb068c0a281a48db705d402846d98426057c0d246d782b2068236ac3f908151b4e247840c8637120c206431986360c6427646d182ee068229ec53d0bf11b3e163840e8d9b05c411a46cb851a137427f4285850a0142364c1750d811b1e0b8822e8d8b0764361c10500a11b06144822e8d7f08240ba81a28d7b082402846bb891613ba29cc3f30a72173235cc4d507fa1ac41ae46758cea0aba35bc39901a91ad624784ee8d670e6404280d28af318042bc46b1810a0022357c34100f91ab6228864a8d3f1a7c15446ab8d3a172a354c0490606153430085ac8d4f13541a5840e8d4b0f2427845cf8ba2173a351c33d06e51a8634e85e88d3f13e4340c6810c0917562fb85d48b0f14fc2c3469d8c0e181234cc69905611a6e15486998cea13aa34bc5f70be915fe2c785910a8214e42bf86050bea089c27c841709d51a560b6849b09d61a4e20e85d30be51a461fc84d68d1f042403d80b28d1b15042dc83668d170f4c1f74689823a0ac2343c3c909e51a1630585818bee1602341c60b0b7717dc2dd46818c0e163a33fc3850cb119f619e836c8cf702141a0835a8aab168429ac0490a6a15522e9c6070ba519e62c786778c0e15fa33ac5f50bee1642299c003009214bc300854c8a63000c29985308b2714fc2c94673890613ba338c16d083919be19283b307e5198e1d883cf07dd196e32d837d070e196232dc6630702196a336c37d07161872335c2c706b1) (q (ReplayFast.packedGroup 6 0xff426b4491859a1244209469984021a623f0c443087e197a365c51d0ec91a6621f86988b5716ac36547df857e0bc20bec14502f91f7626a834d08210f661f9839f07b11f6e19e84748fb30fe424386e68dd71bac1b841a188960fe43d386fb0341068e035807103451f5e1ff847a88eb0e443354473858e0d82186c3ef061a0fc2180c473060211d22c2c3d30b091f5611e826b05511f4e09485748fa3049429947cf85a606e202dc05b09891f360b28091045d1f2e04b822a8f930b4c1b240f587a60d9a079c0f501e60fba3e3c341001105260a4817c8f671e142c747af8a4e13ba3cac0a504691e4619484be8f0f126c326477589c205e43c880c304611dc6320823b0c791dbe12286408ec7192c100862a8e33056c24887188e97192c2fb8648863b13bc18e84f08a7b09f411341a7887e1c3429e81a68e6f1d042a045238a4612a428145e78092179a23bc47708191c96072825a8e4311e427740a18aa2156c0504713848a1c4a23dc1b308f6129c235471b8dce0b1c1cc87748e170ee4276470784a200cc06646758a2e19d22a6c50f0a99175e12785d6806305840184675848a19d20a6c24f029901e610880788de311543d746bf89ba1eca343c3f90e490b161fc82c48c03144c38545ed867617b22d8c4e30e4110ae124862a86ef120c3ca433b89021d8a184c48f0c01028e04280a285ef10d4100818a807b019c01e4243858e0d720e4c09706fe1e1a0dcc32908660baa0c9c643075a1912074c2430ee1001e0748007000a0c2421581b904b902ee268840c8063115416580310676104a03dc48f039101e60ae874a806f092431587b50472091c32080bb0c8602e41bb82c708da0fac27a871707720cfc380866b072200dc19f866b0722115436786fb02b2002403c807b07d20a2c083822f03260ad201bc64507a6115428784d107f21924170843109361dcc350860d063e159417b841d006e059439b4377811e1f0c27941af88aa102a047c2c708aa1bc2043c08f010e002205dc2470c820e2c124862b0f6a02e411c8707023e02ec31381af06ee11b43434377875a191427182e3082a0b7c24d843d0652143c1f586e50d4217a42f583cd0d3a16941bb85f705e209a415f871b0012023c2d841af85c612e427a864902ee138422583f90f8e1afc0d784248e0f0e2c3b787068f8f13840bb844b07f21dfc37a86fb05ba1c8400447078c9213840bb82e301721efc22583f90df61c1c39082dc8e0f1e9c38380088f7f192427081770efd1dbe21e832905c6143c20a849b075a0b7c32284e30f7e17dc27b8269079a1c6c1bb800902c21f1423686e50bd2174c3b7841c8f8b0b3c20884f307f61f0e1dc87c1878a0c2a3dfc50f0c1e18342e7856b07e61b943dec3af0f7711b427947b982c200223bfc44b0efd1ede23e84ee8d7f1afc0ba82090f6e005c0cf47b7809a00ec35f40b1851202c402841a180d200ec0d047b5848218f21d6c4330936181a03dc07b015a0fa41d647b18b720d921bbc345015e0dda195c32b02560fca231c32b07e10f1e19582f0821f08d408782308353125c0d4846287771bec16787b107f60f1c1dd830a8f6705d414e82308f071e0c1b447b18df6023c26a835e806300c416582f6816b05dc11a407b80f602d23d7c0310f5b05840d2433b862e0cea0efc3af0d5506e60ef81b88213144c2a040b5821202d23d5c08b07320d823d4c17904690056068801501a901a60cf806903411e9e0b0878982b20022303c2d306f60f4c3c443478a22181a03cc34700f20eb2383c44b0dfe05cc38381a1042a00ea3d2c3b107a20fba3d1c32907d91e8605286b28f3f02ac27183930d451e761d883d107d91dee270877a8da3093c368410381ae040c0694795888e1b521e5c3cb091213ca2d5c28d09ba0ae415b87950b551de616d87788f3712ac26c84fd022613fa02cc05b00b20fc23ccc11505751e5e026803a8d5713ec35583ee8ea31d4427c43cf87aa0f3c3544795820e140224fc27504ee1aa224cc49f09321aa23c9c32908661b922afc3af00fe157a177c43305a60bba0f0c371046a078408982a28f2313840bc82368f1f0ca41f840b380fe0d7203bc37306da044403b80b285fb0b1c17e434386de0d0c08980b08f1b0ffc26b4019811a0d7400c80d28f170b2410d4441865211042624789883617642d483648dcb143c3724787823e02f23c2c69d0a811e0e2d485d88f03056c0b180088eff0fe421445c181220f342e0477d870e1c9a399c5270ce51556163839106b910261af840909e50c6e229831a84330e641ae411b82360aaa105c219041505ae20e841b02d615522afc55f0b9e02f439983ee8aab155416a477b849a0a24118823302f61be23bcc4e301561a8a2c2c5850b520d9a3bbc2c7081e1dd626a835c8d4313dc35084be8ee70f4c27b41e383c605f23b8c2010d111a1638486850bed09e613d82790a751dbe0b282308afb07bc13a82a8840b15f4102476d82320254060476b851a0a6a3b4c3fd08211d9e24184f28ecb120c276476389260c2a3b0c48d06151d7e241864a8c03120c31d454d898e1804197854c8ebb098c09282aa801f062c007818e8eb709b42f14759804a063233ac43f040219d4275465784d217da30ec4df0892187232ac7590cae147432a47598a42149c33447578c9a1d56290864081f7) (ReplayFast.packedGroup 6 0x13ec2318277020d00c6065804304ea093c01c808308aa1b5c004806701120b8408180308107029404180d280cf019c0448083001109d602180cb049e0b7c07282c904ea022c1e483bb06b61b7c1a0878906350b2602180cb049e0b7c072845304eb0fa432441c384020d1a072c0ab0685032e32386410c56070c0728513019609d4389808b011a021431381250c92002432286430eea0df4163837704d219d432542758386091407280cb0bfa17ec2c985cf0116023404286490a26189c0048645024a1dd41e9837d07de09a41d7848b0555070e07280cb09c60234042833d03860022136c5130bfa189c2c9875c8387135c084c4010c91039631580e50196144c38986490c860b1c1fc84490e021c5c20540e58bfa164c07282450a2620142f9869d01ca189c084863f0c021912084c0430509039612285130196010c07281090c921c4c32187790c8a0df4275842f087e1d7c38d4109824a144c02185fd0bf6164c2e781c307a60df41f783af09160d6c404833f021218d20e1c5fb0b9e049428986490c8a138405586a30ffa0b6c1c3864281cb091428980e503860df4275842f088610fc3af871b0c85039631381c306c603920e1c62700860a1432240cb8c8e032c3204107861a198c35440cf83ea1d6a065c0cf0196010c40181c3020d0786131863e8387138c055833d03c208ca083c6450c7e18ac21c8106819f18ac28980cf0116023404280cb023619141be83d3100610e427585fd0b26070c313812510120aac004863504d21d0a0e1c5130872070c275411b89c602ac19e823502960022067c62b0196010c03380cf06fa1912067c4390196200c02180670a2613ac2fe85fb01ca164c2e7864507a609b42be811b0c4e033c09285b30e4d09b606588030086019c21c851309d6039432283d3038717ec2e78627024a1fec245406789c602ac06980d100ce14e2065c0cb0c81042619d84f2819f0dec13a40cb8a2608e402180cb019e030c315863f0872022c13681070c4e19143ae84e3067a163c0e18370819f032c11c8415008618ac31f8439020e191405580ce820f144c1be86010e8213aa067c4e30d460cf416f837106b60d741d182f307ce041c06740cb8472010c31581090196022c04680850c4e002409284390a26105416482e10c8a0f4c1be84eb0bf6173c1f783f1075e0c7c24582750d32190c35682fa8917099c27884f3091618d2164c4e3067a1f8a084c62b0872144c11c8109012202ac32283d306fa13ac34685f2821318ac21c85130472105402182c90c8a0df427585fd01ca04242c986270c6a049413388088593138c37586a3067a135c16f837106b60d741d183c505920024201830a80c301841f841098c8a042439f87c30c710426134810884230ebc1e541b9857e06e2021c0430c99081e0ab819d040e084402843e98326192a064c2630c4d010e064864680630b2c021803104161bc2181c5cf0bf503260648640825f00bc0448135019a04bc028427587a60b4c30d83d305a60d9409283d30a2616fc2dc85930b960aac08d87a508c60c3413a86a909421dca071c2d30c350326181824f07d2038c05580a5015203241cc86490326192c229820b034a1b5c3dc40e38732038c1e983930c89038e289830307d20de43248643086e0e4c322880f05a6181c071861b06ca1284251862709f616e409282770b960c343d284630d51038e127808b026a038a407c6430c7e1914169861b0c01038e0df80e300a104d6019813501991b6e36d822e8eb701640c84303860619021e5c4f309e2120c29543038c8e19341e583930a32200c1f48379073218cc27585f30bf616e42e7864507a6042413b82750c92190c313860705a6118c09284a10e5e14d41868302821317cc34e81088c6f099c0f9872687970e4c28c880307d20de41cc863309d618dc31585fd0b2617cc34e80e5079518de1e48638879714643ad863681cb0f2427984f10a560f2c23c880f04d2096c072830a901f17cc34e880e8eb71d6c31f480f82121912406c48308a21032405c48f0ed12016402875d8eba18fa312c6250ddf18d4133862683cb07943774809848a07cc158462585520aac0f981250c490fa61f4817709c20e4c1cc880785ba1dfa1f4c3e90c81118e091846287d3191c1cc83e88b671a6418683f103fe16ca08dc27702352016136863e87d30fa440184e10c56190c3138443100a18d413381f30ef920163c686388e9b14ec3a681ef83de0aba3c6c3b9078a0d243c6830a8c73201427846378c72180431b43e98c9a1464401837907d218ac321863f08860e4c27586450be61a7430043e981c60e4c1e486a507d213cc295847909120c2c07286c2900b13cc245c48b0a55200e122862a8f5313843d4480186ee11f429584ee8f47143c3d147ff8b1e1d72375c345015e1bac03e401981560e4c00c80088ffb0cf41b883cd06b61fee1d783ee8ff301ac266471388861c4a3fbc24f02ee08ba10dc2cf04351fd6167816382c610423f9c13902620142053c0a701a51b4e0af86d28fe30e4c14247ef899201c603884ca8fdb1cd439c46d782e21b5a021c1610086007a3f5c58d0fcd00ae01580d6806b00d402840b58402110200ec24f01690056017801501a61b1400e819c8ddf10b437784248b5714842d547e988fa10423f3c2cd06151f9629086a48fc7))) (q (ReplayFast.packedGroup 6 0xbde17b86488d171e343244043808619221a1c3430c911a1e3d486488d0b1fdc32443498692192200ec01d0c910c6e18d864883430684324467f8fae192232dc4150e9518ee3bf86488c7319fc32446338daa1922318c6870c910dde1bb86488c5b1e6c32446258ef61922162c2c50c91188e20a86328c3b1bd4324461b8dfe19220bdc17b0c9105ce0b9864882f305e432442db85b61922256c4ad0c91129e253864882ef05dc32444d989b2192226fc4df0c91113622686488897112c324444f889e1922270c4e10c911126224864889631054258417f882a05fa216c42d0c91109e2138648884b1094324442988521922211c4230c9112ae2558648896b105425a43ff87fe19221fcc3f90c910b8620a82e0896f105425b42df882a0b7a223c4470c91116620a84588c2b085c22984ce857300943a440c1824e030215bc52109e10a0e12882b70572085414140f586fa03d224cc21d07110ece194879d01960f4c1d983f108c6045c24c84f6818f1fcc06386c881cb0e6407245f784a20ada2f6c02f0f59067e0b8819e8bcf0cf41c9835a8ba3147427645c188a21b9a1b7c68f06dd16de26d84fe857b0af415c828b0d790bce127817105e60dc22d9c2c707921eaa030c3590ed2018419f87608b0b0fe438e408980720e4c12784e301110ade15e82b702720a0a2c0c4530da515f608384550df61e222b1c1fb0a2e13ac2fa84c68a9f080c0c7408384fa020a1b5c3d501b60dac2dd854e81c310ec070453987f21bfc33586fb02b21f1a245c4dd0915144e24b841a8563049413382b08a230d9c1b2809b0be113ee2e986ec840f05c410344e584d61c22196c32d0c5a092430c432d848e091430a41a588a60692118c1450461005609d87f300290c8e1698437083d08d6191832d046912962f384a489270cfc18541af88fe06ba22bc45702be0b1c39e44018fce10020cfc159033d00b615f802c82bb0cec2f684790c7500b6016815d003d122e14b82308913080421f869a86330c6424686d4890b10c420e447b865e0fca23bc14f034d11d632482db0c890dfe1bf868a88bf025c1bf85850e4510ce1dc830a8803121420540838d3a19dc04186e887970fec23b4107858e115436781070eed0eee167808d06c10bd624d8433083500ae046802a806b00d417a40fd8cee03f411442f788960bda071c38101c50076270801c835311bc0d4437189ba1fb21a9c15b10150d26270869080330cf400c41a78492069a051c23b014502d628d80b4868f0e643c543458a321c4a1a1c3910ef10c6e22387d885f704e438342f987fa1c62057c4e3015d077626e845e829307740a442f787f21b4a179c03303390aae38b84f2854b10fc0c7428589821314187833084eb138c387411b8a22046a070c025031d02b605680e100f909b63b8862a83bf00cc06b40af868a02bc1b84191804a110c0c841c78a9216da060c059018106be1fd840c82af124c2794015802a1932083c08d0d71028e0b682f6802b0054323406f8d3a17da030c3fb0fd10056320801500de041c05185130c7a08f413980610c4e049413682ab0c8a164419e869702ae190c3c582c708ea1ae40d781c587721c5a0abc33d0a260e1c27584370c920fe426f84d680c3041c03040a380c2189c0f082670c6a122c1dc83c5061612040d984ef0a56084c0e381c502ae0574004804501460a942e84107802a0e4c31e8645020e04940ef826d847a09b20efc107072600541bc863d0c8a04941e982730a26077c2454107820e189a136c2730a261ecc15541e382be02ea090c12504ce0aaa037c06f0c8d046e11d82730d09032e1e9837b0f4501be03786408107170427d406f8106144c0f180cb04e6046c31883d306fa018431181250241018603783c9067e13c4279852b0912018208dc0cb010600543b882730a2619141be85410c22182c2c386970e121c4c27586490c8610bc21f82c70ebe1b52065c0150c79020e31581e3050a0d8c00a87710c7a09cc04182750a2609b438980ca810709cc289816d0872020c38487130c4e160c33b8581024a15942c7860b083e046c27d82d507ae167c3a642a5809a0a92065c6490196190a136c125050a144c2fe8593055e17f42c985130c9209b4312876307f203ec1bb847b05930ee43f34275850a189a018c49b006108d624c84f8842305b421c841c83cb003c01440cb85b6137c22483f90c3a032c40641e3872600541e5835306920ee41e2830b100213942c6412184221aaa08dc1ff02420aba087c1f304ce0aa2083c3c90795040e380830a819710a4211814503c5018623c830a80bb0174030408384e617cc33b8708802b005432640678ac617e2018c5d3083900563238641002a00c2021c44b00cd005602180cb002a05dc270824f046a043c11880a5010600bc019800900a210040f24083849e13840bb8235014a201c22780678f4e1b4200ac17709c2093c05585b10fee1b3400a80088063020c01884e305c2032c021806701cb00e4163845505f1019e27180668107010c01884d300df022c39440318196010c018808301ca0b8401c824f08aa1b5c17d82f90596002405280d500de14e2072c043049e00e4044c0ab01aa1c7c36286f10d66046a041c0cb049e010c16f80e500cf19141e985130c92190c313865b086e0b4c07181250c0e1ec425084a30b96) (q (ReplayFast.packedGroup 6 0x189206fc38f067a136c1ef40cb88aa1a9a060c313061e0baa044c03901120394170804280ab0e5c02a833907e902060fc81eb0a75017e1cb83bf0cf500c602f856707dd004e12882170569001e10487f28007000c13f828104e60f4c1be850b002602041fc80070482025c1b385bf0b7216ec29f85870b9617cc30580c1045613ac3b9804902ca10bc21f843d092a12ec2b784250c860fb41f8816f09a6186c1d7811f028210240438626800f000c13e863f04e6142c1be8013010209fc14083d306c6185c01883af09e60aac07d846d073a0cfc003863500aa0b74321843d06521a8424a80cb0c5608fc0fb84eb0bea1532065c3f908961bec20a800880ab0e6433540318c2e000c139850b06fa004c040827f05020f4c018862b0896032c02a84eb04460d9c2dc85cb07da1e8c18f864300720e6417e405580aa10f432140cb87a617cc2fd85b90b9e0d9402f87a30be100c6285837d000609cc009808104fe0a041e9823f087e13ac01885fb0b9e017a02ac3f9085e01540e286e680bf017c1f7403187a617cc2dc851107a617cc2fd85cf0d3a0ecc2b3878e8027004c120809707a60df428583670b7e16e42dd85870be6182c11584eb082e1dca009c00304e60df42858013047e05b421c84eb0be600c4040c64100bb1ccc3254013800609f4139863f0c560d8c17086170c8200fc37583ad0c95000e1e9850b06c6000c11f824100260b842a0805781c600fe30b862b01ca190a009c003047a08fc1208012804300e41cc80d6802708e41e9837d0a1613a42a0860f0c1a169c2d485cf0ad60d9c1b2809105a2185c315864107f2112c07286fb0c86004c0048341010a190c22583f905f60084325875f089a0c142938217066e133a010c3d30f1e032c1948115075e03341af80210fbd004e225861d082a11b43af84950f21000e1e9837d0a16004c2e585e90be613ac21785410c22183c2c385a9044e0d940b282d10832000c078805d075e109c24a84f3007e11b419784c28007142c22f80130be60df42a086110b0e089c275800307a6183c2d483650832015c04082ff0a16117c00985f306fa15043088587044e059427583d30c1e16a41b282d1083210bc2138229013618242e584f50d560fb41d082e50a220b5c0e585a10b3e15a42da8333097212cc232846901b213bc12e852b0c7e0a9c06f812c8103142c1be80130be615043088587044e0594275842f07a6183c2d4836508320b442138495000618342e5808107da0b9428882d703a616742ca85dd088a12f419285530b590206285845f002617cc1be85410c22161c11384eb00060f4c30785a906ca106402bc3af00ab185c31581d90c861d9c21e864a8083149c3b2403f8ece192a009c50b0f09000e0b3816902da0594285823f08be0f4c1be842f087e110c0c3818303121504308860f0c1a1a742c5857b0b52173c1b380990a220d9416882d7084e167424a85970aae000c02082c101e200fc1d880810026015402b83f0807f166c2bc85bd007e16b2078c6ab00bf017c1f6403f876a00fc29b80f301e2095c0d681ab0602154a020c327061a01041f681230622020429b405d8a160f4c02e467989d6153e28386d0883f025c04a853b0b3e107a011c0230a9d197601c86608bc7115436740b189c60a2432e80b08b8700540284043803a0294021423b847609ac27286790bc5098613087d287bf0f7c1b64303860613aa296c3b50a5a170a2efc51d0d4907a628f86d0812705b401282b901c2177c0a981e903ea024a37ac04d066d19a619f83b70cd516be33486550ce516662cc85ae8de30c741df86918d220c2a2f0c2d30bc1108e24a84228b631efc0bb85b105b91ab621e862e834f07dc0d3404b809e012a0d3c509034d0ea6236879283db12740f684c486070c0c1f743a384921ab21acc3a307520d62376c44907f21b9a323c3bf09d910ee29486d0880316e43e443eb8a2e08040d3436b822e0daa15cc43b05710c161828400818b094406241078732041a0efc25103bd0af612582bc802b013400a437588a60dd209fc3eb027d0e6e1f5839a8a570fac295433787d60cda19ac3eb06690f9e1f583e687cb0fac1f243f787ee191a1fac3f50c8d04ee09d8646826704cc32343db87b6191a1dbc3b70c8d04f609e8646871f0e3c32343dd87ba191a1efc3df0c8d0f061e08646826f04dc32343c38786191a1cbc3970c8d0efe1df86468a4b1494323451f8a3e191a294c5290c8d0e561ca8646889f11f437342c5891a0b120ecc44f03b11bae29382170bed1ba60af85848dbf114435c86e68daf0e043e44639884618e423286328d730b1c1cc86b888530b4421440c58fe605d406286c885b7137c16d807683bf04e40ef41d783ae05f2083c2c7020e03940ac816105c2002419e835d810a0d7236ac3fd00111a9e16387770d4e0d7a369c3f909ad1b4627886b3838a13ba131c2630fa91ab6221870c8d47120c318457584ce15d234dc47d011d11362268527042e11e425384ca8d3300cc06a457d873215f229cc5270e59042608482a189c2135a14cc08905be1e7a0ecc3990a71044e27f84fd09961fbc089829903b21cd4150469188fa13b2347c25105661af4324c0a9045d107e16a841e882b05cc21341db882a076a29cc5390c9116162c286488d1b1bf43244683882a1a0a18cc3190c91) (ReplayFast.packedGroup 6 0x36421e86430dda1c5c19f812e82b719e40a6c2470c2e08f44018141801618f209bc3c50ba10366325875f0a3a036209ac45303c504ce24d850f0ba61a7427b843509360ca419783d307ae05aa097c4d90da504b63b282c906ed04ae0ad86348247057c31a406b866e068c026806b0dba05fa080c2c70c8a11d426f810082330e2c1c2838d0c8a044e32183bf0fb5043627184df0c7a09cc037410b82c618d2082c5b102ee0682080c3f90c7103fe2e9867081fb025c2f040f7878a14e2079c24b0b561932078c599058503b61c7867c81b7036c1f940dd87a213da06dc39f07e1036631684d90956132c106811281a70f0c07d407180e20cda01ec0d1007a034a06bc235098d035627084930da503360ac802081931ed430b40c58c8a1d5c056c0030c7902a631e80030c8902762158616811318f400180878d1a1912040c35f06c20cf41cd4007800e0a0a02fc1190502017a03ec241023e14ca03cc677045501ce1d5810d07c901b619e838f06b501a61ca866880cb04ac23d406383ca0a9202fc09501fa0f5c07f40578a3e0c72023c46d080e101421184be8087110c1248758807f0ee43b3403989c61f8a017c3bf005b1494278402187fa178a00fc73709d500761dc86f6802f0ffc2354015848a145c244400b8016093c00a802f02c20e5c046821b0776035c00f833f0fba0f041e1813b061611fc0234015802e029405480150c96006c0104015802e024400a80c706c6022416e86430f7e0e04169878305e9005e00a850d0016031c1b1824f0172060400e82e1002e00fc16982f500be1754004860b0cae1b1a00bc02d0016093c325801b002e00241cb808506821abc068835b00fa04dc09983b701d900b6005824f00590056005824f0c9a00540b88009014a0dc4016c39701e10056005824f0c9a13743ca80090d9a05641fe86bf06e2122c3a38033027600540dd8467072e163402184108017031c1b1824f0016024405280a901120b7432187bf01e60594016845307d2193426e8039001205641fe86bf06e2122c17987470066005403681bb08ce1634039841080870d4406b4039849e00bc0468161003e06740328370805b031c1b182dd0f7e093c01083e90c9a00b4004802f0e0900b6127815900d20dc2010c24f0416005c2f68008802b02a4052824f006601e410380088017093c00586c7045e05d401680c700161a1412786c70072002404286af0466137432683d3002a1b6c03e81010c7e008430080e30c8500560198015019900e609280c700161a14127822f02ca00bc04680cd01a60de41cc8643086e146409185cd053600e200fc2cf02c2007a01cc0c70cc61a14127864d002a0f4c30386db061a118c25184a101ee1aa2005c24f007205d40b8800b005a03bc0f086ef03ba03240028056805b093c31380c5025e021c0288009068202b2005c24f007205c406a8735018a0494019805303ba18fc0bb816504d2031c05c821f03020364004800b011a0334069806306f20e6432182d30a32010c07981230b220ab408280db01ba02742ad85590646151c04085d9004e18d42d3802d05d90416091858904ad0366127803901aa1cd4062812501de00cc02981dd0c7e0a7c063817702ca09a405c821f00ea021435787a101a60364076864306f20e9c28c80f3020a0f5404e855b0aa2042c091c5d50645042e2c88589055a073412a41058f42190c16980850d96192c3c785cd0b4a06e438040d5807205d4009810b00af00e40bb817102ea093c0048105005e023414a85c3019900e60638363049e02e40c0812301aa0a4c14e863f0c9a18041e9803900121a1c17080568073031c127879509c2038c32180390f4103560918013049e0354004879509ba042e04286af0216014409682a281ab09a4063824f0d9a1a1c26e864d0a320f4c082829500a200cc00a80d50732190c0718540820b031c32683d30026093c31f82a30c020414071864300721ada064c24f019218fc0ee814d052a0024028812d802a175a091c24f005e023406686c502c20672063c24f0c8a031c13a40f1806604ec06a40e7822a1e3a063c29902ed0316313808b026901f60df80c500a201f414a84d30465031607381bf00a101ce1a8834b01ad010e21b8642802f093c0b881590e8e067c0ea820b042602a41178295079606ea009c01302b2004c0398043014a005c00440b185161922039c0b100e600240ac8012816305840094073814a021412786c90fe60332021c013049e06540198289045d006e229864a8027004c15e80070189004e009807302ea1fcc058801b0086148433340b1849e02ac34c80b08087006c009807302ea031c3f98171008603c4127876b0cba0352021c01b008601cc0b2824f01e602443b5864c81e70b4c1c087830645006e03981750036004c079401b80e605d43f9824f0026035401c812306c6006c0214123802601cc0ba87f3049e048c06a803301621912091c01300e605d4079c0c702e203c605280e5811a0022063c7f3049e077c37c80d080e7010c127868f04ea067401c803306e2193400dc52707d214a2009c529018e093c00986bd042a1a3c15980a90e7206640cb80cd09a20d54207401380260e64063824f056a0a24019819d02e208b406686b1003601cc19a8317062a13ca009c0c7049e085c009828900660692021c0430066)))) (q (q (ReplayFast.packedGroup 6 0xae126802b0c49020e04185f283130f04381410b8596042a0c3c1e70f31060e194856282ff07f435440a5814a00f20bbc33d0aa9022e045862682eb0b1c2be808506820862010c7bf08960fe41a486fb004105c61e1862682df0dec3e74047857e17e42b585fb0b4e17fc023416b86520e1c17841678f7613020b1c1010c61057e37a84cc82b7114c1e5405780ae18d209ac1350c69055e19d863480f701ec31a415582ae18d20a9c7f50c69012e0de804a82a31ba431a41438cfe18d209ec31b0c6904be2c08634806300c431a411b835e18d2089c3750c6903fe22b863481c30bdc31a40df86a618d206ac4910c69034e17c8634819f1b6431a40bb836618d204cc4810c6901de107863480b706f40db4059891e18d2024c2130c6900c620181b0805b09e41b5853a801f1ad431a4007800e17da000c49b0001003600683bf001e08fc0c0864109ca08ec01686770c6a1d8c2c780d304c6189a006c031001e08fc21c800d09d60e1c320864309ca09ac2d986770ffe189a018c439047e0034018400f847e10e400684eb001e10e411f803189d6008e08c8616801f0de4000800f027a14a41df84ed0de20fdc3af83dd0f0d003e1c3837d0c86191402e87db09360ee432687170dc5003611f85f30bf619dc2e784e50e2a1c24134827b00ee003c011800d0092016405c8001092a148428183cd00620ebc27840598be608fc33b870904d2000424a837d0a4216dc3f28628801b008c00680490a421ad2024c5f3047e19dc2728640801b17cc11f867709ca18d41328641004610e40b685f300ee08fc33b870904f609a4115853d0e2a17ec2e785fd0aee15ec00084950a42140c2db83cd0c8a0df404c8049031606340a180cf00b609e4230845d0a6200340e0404984f6054c0a8853100b207d413c40238be608fc0b686770a7a1932007c16d047e17cc33b853d0c9a003c0b685f3047e19dc38482690456000424a80230b6e1a940244023847e17cc33b84e50ea9003e03b823f0be619dc384827b04d205b4115853d0e2a13942fd85cf0bfa15dc2e98001092a10e405d8619001e025c1c586530b6e008c32a40bb817601dc11f85f30cee1c2413485fb0b9e000424a85210b6e140c33683cd01aa047c1f783af056d03563368162817708fc21c80770be619dc384827b02da08ac29e871509ca17ec2e785fd0aee174c0008621071616bc011c11f02da125c011866f083e1aa419480da80ef08fc2f9867702da14f4031c1e90c99016e0fb81f50949012630980970c51003e13586048003153c007816d087208fc07f80010176063a000c0ff001e000402480b902da10e411f80d500ee17cc2fc85d30ad6108402d84c505ce018c0e3828480ef03fc0008049017205b421c823f09d619c42e985e900b61304262830f05d201da06ac00f017700040fb80ad8c6a123c06c409f8a5213ba03bc331038e018a02dc20300b5015e163806906761042014c4d5068e1ae2007c64b090604bc000c05709ce057c000805706fa0e1c1bc804902da10e411f85710bd2003c322864b0c860cf410d806d058e090c35c8411010a053c3c0815b0315003e25c805d0ca2194c370833d04361b7a000c23f00ee1c2428c8057070e012405c816d087208fc139827104de000421085db0ba6164c2bb85e9001e027c325400f84021314007818f065e00a42a2853a813f027c0f98635012a1aea04fc0950a321aec35286350562189a04ac51d0c99000603b816d087208fc338822b0bb615dc00040778872160c2b286708003015c1c3837d05aa16842ae8271009202e404f800104de14d411f843902da07fc007818b0b3a15b413985190422176c2e985930bd201dc0aa82b10c4e1fc433285df0ccd0166007818f0a62016429d409387b20fc203bc5150882131416a832f0b421524031406d88da123c0ad84c080af05ac21c823f09d619c428385190a2a142c2ed85d90b0e16a438482690c9a192c06a875f0c820fec25485230b8216dc1e686430dae1912024c16d087208fc30b806d00ae0e2c07f816b09d619c428385190a2a176c2ec85870b4e1c2411580490ce6199432f86b30fb5012604a816d01c20ae40e8814f012600941848049078e0afc20883fb015901b60b68439047e059c20e40498092081202bc61700ee0e3403683bf0226172406f80690cce147c02b869080ef01b430b80ff077e01dc05d80690fb6037c333851f0de1037e08d843b0ca502ee21c823f05be196406f86610a121a5203bc16d047e03840fb80fa80db185c11f8181043e03fc0b782e305720b7c0a783bf005a199422c833d071e01b403b80bb0e2e0f6c1b786c281ff10e407f857082df0efc01686650fb6197a0b5c16d08721a4a0b3c5db0b0e1f2a0b1c439047e1b4428385270a4213ac30f862109f617ca0afc5d30421056e0fb8634826f0ea427940b5868a17d405a40fb81f618d2010c33d06821f1c16e87a700410406243863481b30efc27940d58ebe02b618e870b0615023e0ad808f085e193406c864b087a10c432183f90dda0b14080844f0e2e0354056806881b3120c06c812f8a4a191a06cc4830c9a10bc06c8643086e110c1fc86a30c561cc40ac87c701130d2404440d9885e0b1c37980d9007e0c2a06cc3c50ecd023e06c8431087210dc325875f0c56190c28e870b011e04dc18540d9885e) (q (ReplayFast.packedGroup 6 0x27c153868d0189010e0d083b707ed00960238063004a138405f8025008e185c0a8802107f21bb4038864302c618ac320864b057e010c1f54047804a138402380bf01b1011e01283f9008e123423e818d0615011e0128617071600c401086ed008e031c31586430c82110c043c6370235011e30b83f90e6618ac32181630c960afc0d38043829e1042018c04301a605e4095803109260422021c3f900b2054c09e40258086018c30b81b9024e057428a84b9004a057c1fc80c90c860ca421e84eb0bf215ac023862b010e07dc23b404783720fe422586fb008e05640b8c7c70da505760dc81270c9601c604a807082a306ec36841278dda02fe38b80b3867e1b4a049c1bb001d009602c86ed01c2049c0ae83f90192057c325851509d617ec2e785a70bfa15dc29f81530c7a190c3158163065200941c482bf0eda054404980df06c602fc3e3839b0165011e22583f9008d010e02f804302e201a63768069058a1c420b8c3bf015600fc15541698e9e1f9a055c43b0c81021e0ae81630c86192c31582bf03ee0ca42f2841080bf18f400183f9010d010e02c80d902d203240a7861700b21bb4070850b0c7a18ac3218003074619142f985fd0bf6137c02f85770b4e02ac02181910c96073c101849882d3016406c83f900b2104435180e100b21bb415f81638c56185c32180670c95057e1bc866d0b8a0cf416d817682bb057432540478b0a011c207415d8fc21ab20abc3f90319031e11c80c7065904f63e38348815702ac2fd85a70bfa15dc22380230c2e0fe409e810102c6190c319814f004a110c15f804305da0594214412783720fe42238101037e058c0cc815f0849024e16c821d0b3e049c2e3809282a305a40f882a482230fe434640ab8202054431540a5802609341c98343015602943438018814f0e4c05b80a70011043e1d2811106d9012e02582ba81a30de41be80d101561912072c1b7039a077205bc08501c90016002808d016d038e0d485d50a2502c6265870b03820c2a04cc1b70376085435e80510396077200bc099002d0226194878f03c612fa032c3ed00ca0f3a041c64b0202025438584ed01060f140b5830a810713bc278818f02b9005e0eb801680af0cf41c98082806b0254278401f806a007c0118381041a190a01ac035005e192c284849b09f2182c34b860d0aca10c404786410836027c169871700d2190a01ac01f06fa142c1e9854101c6183c30586430b9e1a5c106808f0c2e190404483af07de047c103401f8872015c01a86170492043c285801e806b015c21c836305c2043c001850b07a618f42a080e30c1e183430586430b5215942b5869709d608e43b783670e660e6416380910c96126c2428165030a02c436084c5063e00d2087c439005e192c24d850909f21834305856b0d2e01b4275809f0edd015e1bc802306fa0e043218189058e192c0b8849b0a1213e4308859300ae19043b7810f0415015e0c4864b0a12126c21c805703ee1d44236809e80af0b1c014806900ae04ac0ab81530347068c004420d820e18aa0f7c6070c8905ae0b584790f5d07460e2810503b105ae23c83af08b619043b78519024a0fec2e08643070e0d142fe85fb0b26173c19583f307de0c8439080950f4a180c24f81ee82cf0d343f541498a2a047c18141198232023c2fe8593029a099c3444067804a14540b58067074504b60dc81d7029210b208dc20709e504362798101023503e61338121055200bc0fd864a81db09cc286857e80a3074c0e8805081af04140e281dc80e300bc0968483088e0c6425380708113142c020864b086200dc275403f8c8600fc1fc80d70c9600bc19f808881af00fc1fc839d029a0cfc1dc82a10c7a03b404785f90ad6035a076c3f90702021a06bc273087a07ec28685f30bfa1a742c982af01f21eec06b403f8a1a083432182df086e00fc24d81fb0772059c28685e90bd61a7434b808f070e0e043a98645079a0434076420d841a00fe01f864a841b0a9c25c83b900d2046e10284f081ab048c06a811b06160ee407d411d823207ec08e84c1040e1eea105c2a7001e03ec10283be8413022c2f34171811605c41b040bf870602fa039c07304b507960de81e483c712541e681e282230dcc08881fe827f143c1d940ef81de04fa022c0ef008903ae07780ea840f0f24313420589ea14aa0ffc4f507cd07d627a84b483d313d425b41e58a0a19320f1c4fd0c990776280864c83b313fc32641d7895a19320eac4af0c99074e148864c83a30a3c32641cd87c219320e5c3e30c99071e143864c838b0a3432641c1895219320dfc4ab0c9906f614b864c8377148432641b989b219320dbc4db0c99041626e864c80df142403740a5800a0292063c0c7020906ce1c58260823b04742ba41b18a1a1a7a0b5c43d02d5019628d8064835f04042794191849206420d6c14d0c8106ae1fd844e826b040409a40b1849a02c20d2c4e30e89025e12382410c9d01e604b807882eb00a40ba40c7818e1efc1b182dc814b021405241a38f8e0d720d0c3dd0c9905561e28154833f147c3264199860e0c1200bc0bb002d065e1d784f2831301a41ca82c708a21bcc185830509aa0622038c0710991065619f8397076e0d6a0bec7250c4d057e0eb815f02f905260a4846a831f0ef4313418d867e0a820c5c02f0c9500ae01581390c49) (ReplayFast.packedGroup 6 0x18ac1c3832903ee13142f4803d0f3e1912003c00f000a007c0dd81d1092a04140e281dd079a01742188515003217140578617023e03cc04e84eb029217ec2fc83af0b9e15ac276878f00da18ba002c05d0a2a007c006800f0302007c04981bb00ba10c428a80190c8618f400a8387065200dc05c8251000e18fc01d804103a6014435e8053006604e400280470c8a0b4c02285a30bd205bc17781ed0022009c2a185450a96026c0164047836e0cf4053815902960672020c00f0376001c31f82510032190c1948387002a024c21885150082191416980e3008a168c2e585e902de0bbc15f8011008e0aec08a866f01b603c2023c1e7098a131c24a846d03b21344297819b0815011600782d30b72174c1b482250645010612881bb036e026407281d905761c5c3f984ed03aa1f0201dc00f0c7a007c0dd805d0032190c00a8037000e18fc1288387012610c428a84eb0be61a5c33b81a9007609a40e98051044e08a435e803302ca02440ce82fb02b202da01dc00f0bf6173c2d385f30b7200643218329070e06ec00a8515007619140b782ef05a6004439780f1001e17e42b585fb0b9e169c194838708621454060866f030e131a01dc1bb036e02640ee82bb079a039a01bc00f070e18f421885150192185c386807d023e17ec2fc83af0b9e03f42b584ed0c8a11b40db8088803f007c01d8036807b1004007403b801e006416f879f001e00640c9805c806f003c28580190b8a007c01b8623013a13ac2fc856b0be6190c30b862b00ba12e424d8067009a116403682bf01f6102c0aa8070806f003c125850b0032190c30b8437007612e41948193006e0cf401c84eb0be617e434e856b0cb61b94134846d034a00240b087c48077003c00c86430c96006c3af85270082085c02d84cb0e16059c24a84e303dd00c61fe812b0819008600781230226033c080815b059e00ec0f487f8803f007c00780190c7a190c05480210a160e1c21b805f04a200c424d8329007a011402385cb0bd21e743c984c503da11c423781fd0bde1aa408b878e808f003c24d84b9086e142c2e9869d0cb6088420e4045801e0ca424d8437070e142c27585f30bf21a74037856b01ba0a0413f8793098a11c4237817e807b003c19e83930436017c00c82df00b203ec0aa80770246043c03d852f008a0d5c0ef4031801e00643af864b0036149c10b80f700d61852010c00100b9007e064801f001e006431e86430c2e008c285843709d617e42b5805d00fa1ef43c9401f80ba003c28780c90032171421884eb0bf215ac0078643040e04da00cc43b004200f4009824d006212e400f81bb0126071406b8047058e0e641ac801907c9011e098804a8033093419e80470072006200fc031004200f4055800f09361454218824d0c8a0f4c3a9801f0c1e183413485a90aca03d43e6841c806301e4325400d8376003401881c70e7613c2026c00f0936029201ec151001e008403c8107013d008621d8617001e01cc05780790c960b1c0dd806906c600840e281d101ae0f3401e8239013a1a6c0ed84b10576013402780ee807b003c24a838b0a2a10c427581490bf20ebc2b584ed091a11f403686830206013c34086c90c5500860078069071601cc05780790c96145421880c909d617cc2fe853f06c60b1c31e803d03921a6c03f87010f820082034c00f00e602bc03c864b0a2a10c40dd80b501ae0f34322800f071610c43ed8069075e02740a440b58716047c06484eb0bf6191419e87db02ee06dc1c8855e815f06ec00a40a5826607dc262407380e601e405280ab001e192c28784310cda027427585f30bf617e42e7856b015d02ce1d780fa815f003c287849b0c2e1914315813307a601b41f8811f023502ae19e87db09c60ee41e2802b09ad029603c8073013f192c000c001001d01e6163845100b501ce163845500b6192c0348073006e185a039c00f0cda10c4287849b09d617cc34e87730c8901c61dc802a80d31a6c3e187da80b7149c24180f708161c2c01540018c56000431e4047834a02bc14581c506b207fa006c00f0c7a18ac006863e807b003c31e86170c5619140b6807880570fec1854021819a0b1c065835f02c21f1a00ac31d0f6e13c40c7830a801f011c0ab8069008e044400a8021013e0b741e2811102ae138400783f90da61c5c18587dd03ae11ac216814702f6016c0de807303c9008600a804702ae138404f83af040e059c1bb80210c9619040d687d10c8500963208643016a18aa010c015004a011c052824d0042055c270809f02ce0ddc10386250d161b4c09c802b069e00f4048864b01a201c204fc04702ae0aaa038c6450c8603d42dc85bb0b96182c09f40478222011c00a82dd00e2027c05583c506160fe423e812c81570aac04fc047037202ca038c047002a044416e81b907f2112c37d863b02e605c202fc2070411011e02f804700d31c5c06c404780be01a40078043807e02aa018c71709dd005e02186f0802b0094163839908920b140d5801d0615003e01880590dda011c0078071002e018c07080590dda192c320863d0c56190c31f826b070e00540f08057840e03ea00bc00f002e1f0c07d400f80b20364023800f01c2016437680250a1609b4320863d0c56190c31f8003068a015c322400f80b2003c07d815501b208141dc81430615011e00783f900b2))) (q (q (ReplayFast.packedGroup 5 0x3400183bf032a0e5c0b4836080070014006800f00061dbc0058515002600640fb8011002e0ac41bc837d070e16442b986430c8a0b1c19e8177003a02dc38b87690072053c051863c80330014009800b00061dbc0088019002a190a00cc125003500560068059058e0e64014810b01be068a009c00d000a003c008808b00161454001876f0872060402b805f040e191400c837d0c860094047832905a6127424b85f30bf6158c2dc85cf08e21cbc296806480170014001876f0c9600440098015002e0df41c386450c86002c3ed4015802a192a009c64b00ae06bc005c0130007003c0068003001610c4008814d004207ec133877d0c8605d43154021801a003c0018011024a0534005862b020e190c00dc0b30a65002e006800f0c96120c001800b0022099c0a685190c56007c083801b0c8610dc1c3877d09d6079c2fe8593024209cc010400b801a192c00883090c56002c00d8113025e00c4166802b016e0ee42f380a90069000e007800d011600440a680030862015c10380190f76190c1c38182803f00340a0862a803300341cc84728007192c006801100be081c01a862b0c8a000c0a04017802e003a006c011029a00640068062803300640088519003e185c008800d0232079c0f981fb0c56192c3af801b0043025401a83c50161007e0088019001a081c01a864b0c2e003c0fd84310a320e2c094808f0bfa164c0d982af0c7e09a40be82aa8033003400c819f00b2191a00cc0570022146409280590c2e008c04785fd0b26007c0108643003218ac074867503c209a40aa80fb04b20ee405d830a8033048c00c4021802214640118125011e17ec2e780b30ac100661638018803f0164006864b0106025431587650e16048c08981350fba1faa00cc4550825003630b800d0032007c3258509002207ec08c401f802200341054019801e003432584310a12126c02b86170022091c01184eb0bf215ac08e4017887218da00ac2070ecd00360078617005e120c1c58011048e00343158439010e00140178057021a004e0b587c2801b185c017838b0022023c2fd85cf0252142c241800d0972006c0098645032e0dfa009c6170716023c2fe859301aa14fc12381290a16087c1b180ab09c60cf408d87e309ae046407c81eb03f209dc01f87eb0056104c1e281610102002403f8075014202f2006c02f001e001430b80110c7a09cc2418253012e142c1c580ed02360484006810d0c5605540b5843280230014320400d8972006c0898049019e03fc16787970041001e1cb8016800b10ec02e801f003200140e281050376024c0ee81d1079a12540038013001e10c428a82df0c86) (ReplayFast.packedGroup 2 0x3aa00ac00d00060efc1cb872b00c2051411880c3046d004e0078059002a1164018400b8006062a003c00d001e0044001802f0c96145c1df8005010a0234045814d072e18ac00f800902b201841668351000e09cc037858f01f2002a003c00d00060efc017819f0de2001c0d0813b00a9002e00180ac800b)) (q (ReplayFast.packedGroup 1 0x22c00880070302002c25c8085011a0024009826704021b540a68003093600040e181b10c7e09a400a82c7059a010c1858717036a11ac12f81f5009e) (ReplayFast.packedGroup 0 0x6018c006800f000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470875 : (runProg 6 (evenMask 217) (s2470875,get4 s2470875 0) p2470875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h60 h89 h90 h94 h106 h114 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u126 := (R (R (R Z4032 u26 26) u62 62) u90 90)
  have good : Claims4 f s2470875 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1200,(R u121 Z2529 121),Z3868⟩,⟨(R (R Z463 u26 26) u42 42),Z1572,(R u126 Z2788 126),(R (R Z463 u26 26) u42 42)⟩,⟨(R u71 Z733 71),(R u37 Z1876 37),(R Z3260 u125 125),(R u71 Z733 71)⟩,⟨Z970,(R u60 Z2231 60),Z3575,Z970⟩⟩,⟨⟨Z141,Z1346,(R Z2619 u59 59),Z3959⟩,⟨(R Z519 u3 3),Z1600,Z2817,(R Z519 u3 3)⟩,⟨Z772,Z2022,(R u126 Z3294 126),Z772⟩,⟨Z1020,(R (R Z2299 u41 41) u61 61),Z3651,Z1020⟩⟩,⟨⟨Z260,(R u60 Z1404 60),Z2666,(R (R Z4019 u26 26) u90 90)⟩,⟨Z571,(R (R (R Z1733 u33 33) u42 42) u50 50),Z2881,Z571⟩,⟨Z811,(R u121 (R u106 Z2100 106) 121),Z3341,Z811⟩,⟨Z1101,(R u126 Z2369 126),Z3735,Z1101⟩⟩,⟨⟨(R u7 Z344 7),Z1502,(R u37 Z2716 37),Z4113⟩,⟨Z626,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3040 121),Z626⟩,⟨(R u114 Z906 114),(R (R u106 Z2169 106) u122 122),Z3439,(R u114 Z906 114)⟩,⟨(R u71 Z1172 71),Z2420,Z3806,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1213,(R u114 Z2586 114),Z3882⟩,⟨Z477,Z1584,(R u126 Z2793 126),Z477⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),(R u60 Z3269 60),(R u71 Z742 71)⟩,⟨Z980,Z2241,Z3593,Z980⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1364 u25 25) u59 59),Z2644,Z3972⟩,⟨Z525,Z1628,Z2834,Z525⟩,⟨Z777,Z2028,(R u126 Z3306 126),Z777⟩,⟨Z1032,(R u101 Z2313 101),Z3658,Z1032⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u60 Z1414 60),(R u114 Z2676 114),(R (R Z4029 u26 26) u90 90)⟩,⟨Z581,(R u106 Z1753 106),Z2906,Z581⟩,⟨(R u65 Z849 65),(R u106 Z2144 106),Z3359,(R u65 Z849 65)⟩,⟨(R Z1128 u94 94),(R u126 (R u106 Z2374 106) 126),Z3756,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z366 71),Z1553,(R u101 Z2742 101),Z4164⟩,⟨Z644,Z1836,(R u60 (R u58 Z3067 58) 60),Z644⟩,⟨Z922,(R (R Z2194 u41 41) u59 59),Z3475,Z922⟩,⟨Z1183,(R Z2433 u103 103),Z3826,Z1183⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1220,(R (R u114 Z2592 114) u122 122),Z3886⟩,⟨Z493,Z1589,(R u114 Z2798 114),Z493⟩,⟨(R u71 Z749 71),(R u37 Z1910 37),Z3273,(R u71 Z749 71)⟩,⟨Z996,(R u106 Z2251 106),Z3616,Z996⟩⟩,⟨⟨Z183,(R Z1389 u89 89),(R u60 Z2652 60),Z3991⟩,⟨Z538,Z1632,(R Z2855 u103 103),Z538⟩,⟨Z790,(R Z2033 u39 39),Z3321,Z790⟩,⟨Z1056,Z2333,Z3670,Z1056⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1437,(R u114 Z2685 114),Z4067⟩,⟨Z595,Z1765,(R u121 Z2936 121),Z595⟩,⟨Z865,(R u106 Z2152 106),Z3386,Z865⟩,⟨(R u7 Z1137 7),Z2385,Z3763,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z370 71),Z1559,Z2769,(R u71 Z370 71)⟩,⟨Z659,Z1844,(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),Z659⟩,⟨Z945,Z2219,Z3508,Z945⟩,⟨Z1189,Z2460,Z3854,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1227,Z2604,Z3945⟩,⟨Z509,Z1594,Z2808,Z509⟩,⟨Z765,(R u101 Z1936 101),(R u60 Z3283 60),Z765⟩,⟨Z1003,(R u106 Z2264 106),Z3635,Z1003⟩⟩,⟨⟨Z187,Z1394,(R u60 Z2656 60),Z4009⟩,⟨Z546,(R Z1655 u94 94),Z2859,Z546⟩,⟨Z801,(R Z2060 u103 103),Z3333,Z801⟩,⟨(R Z1072 u69 69),(R u126 (R u106 Z2361 106) 126),Z3716,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2698 u124 124),Z4106⟩,⟨Z599,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u121 Z3036 121),Z599⟩,⟨(R u114 Z894 114),(R (R u106 Z2164 106) u122 122),Z3425,(R u114 Z894 114)⟩,⟨(R u71 Z1163 71),(R Z2408 u39 39),Z3791,(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z418 65),Z1564,(R u126 Z2781 126),(R u65 Z418 65)⟩,⟨(R u7 Z713 7),Z1868,(R (R Z3233 u59 59) u61 61),(R u7 Z713 7)⟩,⟨Z958,Z2223,Z3519,Z958⟩,⟨Z1196,(R u121 (R u114 Z2516 114) 121),Z3862,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1201,(R u121 Z2532 121),Z3875⟩,⟨Z467,Z1581,(R u126 (R u114 Z2790 114) 126),Z467⟩,⟨(R u71 Z736 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z3261 u125 125),(R u71 Z736 71)⟩,⟨Z974,Z2232,Z3577,Z974⟩⟩,⟨⟨Z158,Z1347,Z2641,Z3960⟩,⟨Z520,Z1603,Z2824,Z520⟩,⟨Z773,Z2023,Z3299,Z773⟩,⟨Z1021,(R u101 Z2304 101),Z3652,Z1021⟩⟩,⟨⟨Z284,Z1411,(R u60 Z2667 60),(R (R Z4022 u26 26) u90 90)⟩,⟨Z575,(R (R (R Z1737 u33 33) u42 42) u50 50),Z2883,Z575⟩,⟨(R (R Z833 u25 25) u49 49),(R u121 Z2102 121),Z3351,(R (R Z833 u25 25) u49 49)⟩,⟨Z1102,(R u126 Z2371 126),Z3742,Z1102⟩⟩,⟨⟨(R u71 Z362 71),Z1503,(R (R Z2722 u49 49) u61 61),Z4140⟩,⟨Z628,Z1818,(R u121 Z3041 121),Z628⟩,⟨(R u114 Z909 114),Z2170,Z3463,(R u114 Z909 114)⟩,⟨(R u71 Z1174 71),Z2427,Z3811,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨Z35,Z1215,(R (R u114 Z2588 114) u122 122),Z3883⟩,⟨(R u106 Z479 106),Z1585,(R u126 Z2794 126),(R u106 Z479 106)⟩,⟨(R u71 Z745 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z3270 60),(R u71 Z745 71)⟩,⟨Z992,(R u60 Z2242 60),Z3596,Z992⟩⟩,⟨⟨Z178,(R (R Z1365 u25 25) u59 59),Z2645,(R (R Z3981 u26 26) u90 90)⟩,⟨Z529,Z1629,Z2837,Z529⟩,⟨Z778,Z2029,(R Z3315 u124 124),Z778⟩,⟨(R Z1044 u5 5),(R u101 Z2317 101),Z3661,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 Z320 71),Z1425,(R u114 Z2677 114),(R (R Z4030 u26 26) u90 90)⟩,⟨Z586,(R u114 Z1754 114),Z2907,Z586⟩,⟨(R u65 Z853 65),(R u106 Z2145 106),Z3382,(R u65 Z853 65)⟩,⟨Z1129,(R u126 Z2375 126),Z3758,Z1129⟩⟩,⟨⟨(R u71 Z367 71),Z1554,(R Z2748 u125 125),(R u71 Z367 71)⟩,⟨(R Z647 u69 69),Z1839,(R u60 (R Z3077 u59 59) 60),(R Z647 u69 69)⟩,⟨Z924,(R Z2195 u59 59),Z3477,Z924⟩,⟨Z1184,Z2435,Z3828,Z1184⟩⟩⟩,⟨⟨⟨Z61,Z1221,(R (R u114 Z2593 114) u122 122),Z3939⟩,⟨Z496,Z1590,(R u126 Z2799 126),Z496⟩,⟨(R u71 Z751 71),(R u37 Z1911 37),Z3274,(R u71 Z751 71)⟩,⟨Z997,(R u106 Z2253 106),Z3619,Z997⟩⟩,⟨⟨Z184,(R Z1390 u89 89),Z2653,Z3994⟩,⟨(R Z540 u67 67),Z1641,(R Z2856 u103 103),(R Z540 u67 67)⟩,⟨Z791,(R Z2034 u39 39),Z3322,Z791⟩,⟨Z1058,Z2344,Z3689,Z1058⟩⟩,⟨⟨Z334,(R (R Z1443 u90 90) u124 124),(R u114 Z2686 114),Z4071⟩,⟨Z596,Z1773,(R u121 Z2937 121),Z596⟩,⟨Z876,(R u106 Z2154 106),Z3388,Z876⟩,⟨(R u7 Z1141 7),Z2388,Z3784,(R u7 Z1141 7)⟩⟩,⟨⟨Z386,Z1560,(R (R Z2775 u50 50) u62 62),Z386⟩,⟨Z664,Z1848,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),Z664⟩,⟨Z947,Z2220,Z3510,Z947⟩,⟨Z1193,Z2461,Z3858,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1228,(R (R Z2615 u49 49) u59 59),Z3948⟩,⟨Z512,Z1595,Z2811,Z512⟩,⟨Z768,(R u101 Z1937 101),Z3284,Z768⟩,⟨Z1009,(R Z2274 u124 124),Z3642,Z1009⟩⟩,⟨⟨(R Z189 u67 67),Z1399,Z2657,Z4013⟩,⟨Z563,Z1657,Z2865,Z563⟩,⟨Z802,(R Z2061 u103 103),Z3334,Z802⟩,⟨(R Z1073 u69 69),(R u106 Z2362 106),Z3719,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2700,Z4107⟩,⟨Z602,Z1799,(R u121 Z3037 121),Z602⟩,⟨(R u114 Z897 114),(R (R u106 Z2166 106) u122 122),Z3427,(R u114 Z897 114)⟩,⟨(R u71 Z1165 71),Z2409,Z3792,(R u71 Z1165 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1565,Z2783,(R u65 Z424 65)⟩,⟨(R u7 Z714 7),Z1869,(R (R Z3234 u59 59) u61 61),(R u7 Z714 7)⟩,⟨Z961,Z2228,Z3534,Z961⟩,⟨Z1197,(R u121 (R u114 Z2519 114) 121),Z3863,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1206,(R u114 Z2573 114),Z3880⟩,⟨(R u106 Z470 106),Z1582,(R u114 Z2791 114),(R u106 Z470 106)⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),(R Z3263 u125 125),(R u71 Z739 71)⟩,⟨Z975,(R u60 Z2233 60),Z3578,Z975⟩⟩,⟨⟨Z161,Z1349,Z2642,Z3961⟩,⟨Z522,Z1604,(R Z2830 u39 39),Z522⟩,⟨Z774,Z2025,(R u126 Z3304 126),Z774⟩,⟨Z1022,(R u101 Z2307 101),Z3654,Z1022⟩⟩,⟨⟨(R Z295 u69 69),(R u60 Z1412 60),(R Z2670 u50 50),(R (R Z4026 u26 26) u90 90)⟩,⟨Z577,(R u114 Z1750 114),Z2884,Z577⟩,⟨(R u65 Z840 65),(R u121 Z2106 121),Z3353,(R u65 Z840 65)⟩,⟨(R Z1124 u94 94),(R u126 (R u106 Z2372 106) 126),Z3743,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z363 71),Z1508,(R u101 Z2729 101),Z4143⟩,⟨Z635,Z1824,(R Z3050 u124 124),Z635⟩,⟨Z917,(R (R Z2191 u41 41) u59 59),Z3467,Z917⟩,⟨(R u71 Z1175 71),(R Z2430 u103 103),Z3823,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1217,(R (R u114 Z2589 114) u122 122),Z3884⟩,⟨(R u106 Z481 106),Z1586,(R u126 (R u114 Z2796 114) 126),(R u106 Z481 106)⟩,⟨(R u71 Z746 71),(R u37 Z1907 37),(R u60 Z3271 60),(R u71 Z746 71)⟩,⟨Z994,(R u60 Z2243 60),Z3613,Z994⟩⟩,⟨⟨Z179,Z1384,Z2646,Z3984⟩,⟨Z531,Z1630,Z2843,Z531⟩,⟨Z779,Z2030,Z3318,Z779⟩,⟨(R Z1049 u5 5),(R Z2325 u125 125),Z3663,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z321 71),Z1426,Z2680,(R (R Z4033 u26 26) u90 90)⟩,⟨Z593,(R u114 (R u106 Z1755 106) 114),Z2908,Z593⟩,⟨(R Z859 u89 89),(R u106 Z2148 106),Z3384,(R Z859 u89 89)⟩,⟨(R u7 Z1132 7),Z2382,Z3760,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1557,Z2753,(R u71 Z368 71)⟩,⟨(R Z649 u69 69),Z1842,(R u126 (R (R Z3205 u122 122) u125 125) 126),(R Z649 u69 69)⟩,⟨Z926,Z2217,Z3489,Z926⟩,⟨Z1186,Z2456,Z3829,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1225,Z2594,Z3940⟩,⟨Z499,Z1591,Z2806,Z499⟩,⟨Z758,(R u101 Z1933 101),(R u60 Z3281 60),Z758⟩,⟨Z999,(R u106 Z2260 106),Z3620,Z999⟩⟩,⟨⟨Z185,(R Z1391 u89 89),Z2654,(R (R Z3999 u26 26) u90 90)⟩,⟨(R Z541 u67 67),(R Z1653 u94 94),(R Z2857 u103 103),(R Z541 u67 67)⟩,⟨Z795,(R Z2058 u103 103),Z3328,Z795⟩,⟨Z1067,(R (R Z2354 u42 42) u62 62),Z3691,Z1067⟩⟩,⟨⟨(R u7 Z336 7),(R Z1468 u25 25),(R u114 Z2689 114),Z4075⟩,⟨Z597,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2942 121),Z597⟩,⟨(R (R Z889 u26 26) u50 50),(R u106 Z2158 106),Z3390,(R (R Z889 u26 26) u50 50)⟩,⟨(R u71 Z1158 71),Z2389,Z3787,(R u71 Z1158 71)⟩⟩,⟨⟨Z387,Z1562,(R (R Z2779 u50 50) u62 62),Z387⟩,⟨Z671,Z1866,Z3211,Z671⟩,⟨Z948,Z2221,Z3512,Z948⟩,⟨Z1194,Z2482,Z3860,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1231,(R (R Z2616 u49 49) u59 59),Z3952⟩,⟨(R Z514 u3 3),Z1597,Z2813,(R Z514 u3 3)⟩,⟨Z770,(R u101 Z1939 101),(R u126 Z3292 126),Z770⟩,⟨Z1017,Z2276,Z3644,Z1017⟩⟩,⟨⟨(R Z190 u67 67),(R u60 Z1401 60),(R u60 Z2664 60),(R (R Z4017 u26 26) u90 90)⟩,⟨Z569,(R Z1658 u94 94),Z2871,Z569⟩,⟨Z803,(R u121 (R u106 Z2093 106) 121),Z3335,Z803⟩,⟨Z1076,(R u126 Z2365 126),Z3722,Z1076⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u37 Z2703 37),Z4109⟩,⟨Z605,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z3038 121),Z605⟩,⟨Z902,(R (R u106 Z2167 106) u122 122),Z3430,Z902⟩,⟨(R u71 Z1167 71),Z2411,Z3793,(R u71 Z1167 71)⟩⟩,⟨⟨(R Z436 u89 89),Z1566,(R u126 (R u114 Z2784 114) 126),(R Z436 u89 89)⟩,⟨(R u7 Z716 7),Z1870,(R Z3258 u125 125),(R u7 Z716 7)⟩,⟨(R Z964 u67 67),(R u60 Z2229 60),Z3550,(R Z964 u67 67)⟩,⟨Z1198,(R u121 (R u114 Z2523 114) 121),Z3864,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1209,(R u114 Z2579 114),Z3881⟩,⟨(R u106 Z473 106),Z1583,(R u114 Z2792 114),(R u106 Z473 106)⟩,⟨(R u71 Z740 71),(R u101 Z1892 101),Z3264,(R u71 Z740 71)⟩,⟨Z977,(R u60 Z2240 60),Z3579,Z977⟩⟩,⟨⟨(R Z162 u3 3),(R (R Z1363 u25 25) u59 59),Z2643,(R (R Z3962 u26 26) u90 90)⟩,⟨Z523,Z1606,Z2833,Z523⟩,⟨Z776,Z2026,(R u126 Z3305 126),Z776⟩,⟨Z1028,(R u101 Z2311 101),Z3656,Z1028⟩⟩,⟨⟨(R Z297 u69 69),(R u60 Z1413 60),(R u114 Z2674 114),(R (R Z4027 u26 26) u90 90)⟩,⟨Z579,(R u114 (R u106 Z1752 106) 114),Z2885,Z579⟩,⟨(R u65 Z843 65),(R u121 Z2109 121),Z3355,(R u65 Z843 65)⟩,⟨(R Z1126 u94 94),(R u106 Z2373 106),Z3753,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),Z1514,(R u101 Z2736 101),Z4146⟩,⟨Z637,Z1825,(R u60 (R u58 Z3064 58) 60),Z637⟩,⟨Z919,(R (R Z2193 u41 41) u59 59),Z3469,Z919⟩,⟨Z1182,(R Z2432 u103 103),Z3824,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1219,(R (R u114 Z2591 114) u122 122),Z3885⟩,⟨(R u106 Z484 106),Z1588,(R u126 (R u114 Z2797 114) 126),(R u106 Z484 106)⟩,⟨(R u71 Z748 71),(R u37 Z1908 37),Z3272,(R u71 Z748 71)⟩,⟨Z995,(R u106 Z2250 106),Z3614,Z995⟩⟩,⟨⟨Z181,(R Z1388 u89 89),Z2647,Z3987⟩,⟨Z535,Z1631,Z2847,Z535⟩,⟨Z785,Z2031,Z3319,Z785⟩,⟨Z1054,Z2329,Z3665,Z1054⟩⟩,⟨⟨(R u71 Z330 71),Z1428,Z2683,Z4035⟩,⟨Z594,(R u114 (R u106 Z1758 106) 114),Z2911,Z594⟩,⟨Z864,(R u106 Z2150 106),Z3385,Z864⟩,⟨(R u7 Z1135 7),Z2383,Z3762,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1558,Z2757,(R u71 Z369 71)⟩,⟨Z652,Z1843,(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),Z652⟩,⟨(R Z940 u3 3),Z2218,Z3505,(R Z940 u3 3)⟩,⟨Z1187,Z2458,Z3830,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1226,Z2601,(R (R Z3942 u26 26) u90 90)⟩,⟨Z503,Z1592,Z2807,Z503⟩,⟨Z762,(R u101 Z1934 101),(R u60 Z3282 60),Z762⟩,⟨Z1002,(R u106 Z2262 106),Z3633,Z1002⟩⟩,⟨⟨Z186,(R Z1393 u89 89),(R u60 Z2655 60),Z4001⟩,⟨(R Z545 u67 67),(R Z1654 u94 94),(R Z2858 u103 103),(R Z545 u67 67)⟩,⟨Z797,(R Z2059 u103 103),Z3329,Z797⟩,⟨(R Z1070 u69 69),(R u106 Z2356 106),Z3696,(R Z1070 u69 69)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1470 u25 25) u61 61),Z2692,Z4078⟩,⟨Z598,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z598⟩,⟨Z891,(R u106 Z2161 106),Z3413,Z891⟩,⟨(R u71 Z1161 71),Z2392,Z3789,(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1563,(R u114 Z2780 114),(R u65 Z415 65)⟩,⟨Z705,Z1867,(R (R Z3232 u59 59) u61 61),Z705⟩,⟨Z952,Z2222,Z3515,Z952⟩,⟨Z1195,Z2484,Z3861,Z1195⟩⟩⟩,⟨⟨⟨Z87,Z1341,(R (R Z2618 u49 49) u59 59),Z3956⟩,⟨(R Z515 u3 3),Z1598,Z2815,(R Z515 u3 3)⟩,⟨Z771,Z2011,(R u126 Z3293 126),Z771⟩,⟨Z1018,(R u37 Z2278 37),Z3645,Z1018⟩⟩,⟨⟨Z258,(R u60 Z1403 60),(R u60 Z2665 60),(R (R Z4018 u26 26) u90 90)⟩,⟨Z570,Z1712,Z2880,Z570⟩,⟨Z806,(R u121 (R u106 Z2096 106) 121),Z3339,Z806⟩,⟨Z1097,(R u126 (R u106 Z2367 106) 126),Z3724,Z1097⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1499 u89 89) u125 125),(R u37 Z2710 37),Z4110⟩,⟨Z609,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z3039 121),Z609⟩,⟨(R u114 Z903 114),(R (R u106 Z2168 106) u122 122),Z3437,(R u114 Z903 114)⟩,⟨(R u71 Z1169 71),Z2414,Z3805,(R u71 Z1169 71)⟩⟩,⟨⟨Z440,Z1571,(R u114 Z2786 114),Z440⟩,⟨Z728,(R u37 Z1875 37),(R Z3259 u125 125),Z728⟩,⟨(R Z969 u67 67),Z2230,Z3572,(R Z969 u67 67)⟩,⟨Z1199,(R u121 Z2525 121),Z3866,Z1199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470875 ok2470875)
