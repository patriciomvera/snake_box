import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2374563 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125358553464916) (lf 286725) (lf 286725)) (lf 62126769446953) (lf 68725987057755) (lf 3285391)) (node (lf 10805715085) (lf 35738356260913) (lf 9445746397715736690848) (lf 3408201)) (node (lf 1286173) (lf 876621) (lf 68726792478821) (lf 3391859)) (node (lf 95119098552483) (lf 51132995510293) (lf 811059) (lf 125355600674856))) (node (node (node (lf 10000343173) (lf 131956831289446) (lf 10000343173) (lf 10000343173)) (lf 12617810068) (lf 123709890977949) (lf 3326223)) (node (lf 15944596496403) (lf 1613893) (lf 127558718357668) (lf 3473749)) (node (lf 4228112411) (lf 15906513101) (lf 139104396091565) (lf 3441023)) (node (lf 127005875298467) (lf 52232641470487) (lf 2089195) (lf 16107536496))) (node (node (lf 1122313) (lf 11584825526706189451290) (lf 53332690034775) (lf 3522845)) (node (lf 47830433718291) (lf 7822338331541218279556) (lf 62129454243941) (lf 3375457)) (node (lf 53330676293663) (lf 1712209) (lf 132507192090855) (lf 14362001415)) (node (lf 1400875) (lf 48934106603545) (lf 141304224522429) (lf 2031798))) (node (node (lf 385041) (lf 16980091037) (lf 53332690051153) (lf 3440955)) (node (lf 10330573015638421454868) (lf 99135754491495030974873608) (lf 136905372803301) (lf 3506535)) (node (lf 8265006124671490523280) (lf 132505178579089) (lf 141303419314385) (lf 10469629980)) (node (lf 7449468971) (lf 136904298930389) (lf 141304358969585) (lf 117661166649416)))) (node (node (node (node (lf 1204357) (lf 139652204838996) (lf 1204357) (lf 1204357)) (lf 132503030849709) (lf 53332555767885) (lf 3449251)) (node (lf 14026940553) (lf 1441187619047702576) (lf 6778806307) (lf 3539273)) (node (lf 85837127663781805736280076) (lf 1925325) (lf 68726792429645) (lf 3187075)) (node (lf 15369281699) (lf 102762974726248130400632852) (lf 8389566549) (lf 139649252048936))) (node (node (node (lf 11074117765) (lf 139654083887216) (lf 11074117765) (lf 11074117765)) (lf 1499305) (lf 123709890928845) (lf 3277079)) (node (lf 46730922074117) (lf 55531042086981) (lf 108203214782563847118798918) (lf 3408215)) (node (lf 10805829787) (lf 15906611405) (lf 130307497500845) (lf 10469212167)) (node (lf 1384489) (lf 103366625961301253300994070) (lf 1794235) (lf 12886392896))) (node (node (lf 40134926016521) (lf 35738222026781) (lf 69825498701855) (lf 3309863)) (node (lf 118208171532435) (lf 56630687899719) (lf 62129454243881) (lf 3490145)) (node (lf 35736342732817) (lf 62128917192781) (lf 140203907735727) (lf 15436144742)) (node (lf 102815948431523) (lf 53332287332425) (lf 69826438225983) (lf 16644571200))) (node (node (lf 1302673) (lf 35738356244511) (lf 12986944728738332016672) (lf 3375425)) (node (lf 88520954929301) (lf 114912455614661) (lf 9150634525732254580904) (lf 3211631)) (node (lf 3422855203) (lf 8265082710607389065360) (lf 8892402629997261095088) (lf 125354795368476)) (node (lf 11879702699) (lf 9150593986187843240088) (lf 141304224751841) (lf 131954818023496)))) (node (node (node (node (lf 1335443) (lf 16644751446) (lf 1335443) (lf 1335443)) (lf 132503030833297) (lf 68725987057693) (lf 3326217)) (node (lf 1204243) (lf 1441187618913386528) (lf 107598678076773038304280644) (lf 3260747)) (node (lf 8117288054694580748428) (lf 5436448837) (lf 132507057873069) (lf 3416479)) (node (lf 15369347237) (lf 121510599237829) (lf 7986798679) (lf 13423181896))) (node (node (lf 73735) (lf 2040001) (lf 123709890863261) (lf 3473689)) (node (lf 10537345173) (lf 117111747322053) (lf 108203214782563297027211302) (lf 3227993)) (node (lf 10671579287) (lf 663631) (lf 69826572574827) (lf 1490951)) (node (lf 26940786647049) (lf 122060287959238) (lf 1711436585663037532) (lf 1491023))) (node (node (lf 1155085) (lf 1423205656064114716) (lf 105785658228184424664121374) (lf 3424553)) (node (lf 7895918115861830975622) (lf 127008023060679) (lf 57731139051561) (lf 3391845)) (node (lf 53330676293657) (lf 62127843385361) (lf 62129856946281) (lf 12215058456)) (node (lf 8707709976289488486564) (lf 12691792317210438565960) (lf 1720444884026638398) (lf 14362894422))) (node (node (lf 1187857) (lf 69823216705567) (lf 141302345490593) (lf 3506497)) (node (lf 32437539397651) (lf 128107668906183) (lf 7315742763) (lf 3375473)) (node (lf 6644129827) (lf 5704933395) (lf 974965) (lf 138548935098396)) (node (lf 11745452199) (lf 6376104027) (lf 141303419248833) (lf 14362001487)))) (node (node (node (node (lf 872488965) (lf 16644833376) (lf 872488965) (lf 872488965)) (lf 1378133375235407890) (lf 68725718491165) (lf 3211535)) (node (lf 10134659219) (lf 680003) (lf 107598678076771388835266596) (lf 3211601)) (node (lf 8117414157133615890572) (lf 5167947789) (lf 139104396091621) (lf 3539325)) (node (lf 56628003282983) (lf 118761551593620) (lf 2089213) (lf 14362706006))) (node (node (lf 1122439) (lf 1531963) (lf 139103053717661) (lf 3244315)) (node (lf 14295408773) (lf 117111478853765) (lf 1071984270166769830) (lf 3244383)) (node (lf 14966579351) (lf 1712335) (lf 69826438324271) (lf 13422878792)) (node (lf 10920940888539839889416) (lf 122060220711062) (lf 14020088509751603462204) (lf 15033876576))) (node (node (lf 112711552966797) (lf 16980091067) (lf 123710025162911) (lf 3309867)) (node (lf 18143619768329) (lf 1646665) (lf 128108608659657) (lf 3539301)) (node (lf 123705863938193) (lf 101553901350691461298487312) (lf 13577312605488510795824) (lf 12215091228)) (node (lf 1433647) (lf 123709622509769) (lf 140203773386943) (lf 16107724912))) (node (node (lf 5435957257) (lf 140200551833775) (lf 9445746397716005191888) (lf 3227973)) (node (lf 87421711769747) (lf 8560262138234951729288) (lf 16040960235) (lf 3482023)) (node (lf 93469629776035) (lf 51132995624981) (lf 974947) (lf 109962437656616)) (node (lf 35737416622121) (lf 1810651) (lf 3187075) (lf 2031695))))) (node (node (node (node (node (lf 286739) (lf 126458065109076) (lf 286739) (lf 286739)) (lf 62126769446929) (lf 68725718605909) (lf 3293443)) (node (lf 11879456909) (lf 35738356260897) (lf 9445746396616225063072) (lf 3424585)) (node (lf 15944730714125) (lf 876635) (lf 68727060930661) (lf 3424627)) (node (lf 11342749859) (lf 64327672045589) (lf 679987) (lf 126455112319016))) (node (node (node (lf 11074084997) (lf 16644882534) (lf 11074084997) (lf 11074084997)) (lf 12282290327) (lf 139103053766869) (lf 3490065)) (node (lf 46730922074131) (lf 55530505183301) (lf 129757741613220) (lf 3490133)) (node (lf 4228112407) (lf 14832738501) (lf 132507057627309) (lf 3473791)) (node (lf 127005875364007) (lf 47834326425623) (lf 2089179) (lf 2031788))) (node (node (lf 22541666164741) (lf 11584834533905444192282) (lf 69825498701915) (lf 3178785)) (node (lf 47830836387863) (lf 8412634141899923931268) (lf 57731273498697) (lf 3408225)) (node (lf 18143888220177) (lf 53331750395977) (lf 140203907735787) (lf 14362402902)) (node (lf 1342130966160039970) (lf 53332287348809) (lf 1153060608667254972) (lf 16912924796))) (node (node (lf 647185) (lf 139100905906333) (lf 12986944728738600517712) (lf 3195197)) (node (lf 10330573011789929414664) (lf 99135754527523827993837576) (lf 132506789388489) (lf 3539303)) (node (lf 1335331) (lf 132506252353737) (lf 141303419314353) (lf 13892812828)) (node (lf 4228243495) (lf 136903762026697) (lf 141304358969569) (lf 123158724870216)))) (node (node (node (node (lf 1335429) (lf 123159664394326) (lf 1335429) (lf 1335429)) (lf 97318390276241) (lf 68725987057749) (lf 3514795)) (node (lf 11879587985) (lf 1441187619047702560) (lf 59930430971973) (lf 3162443)) (node (lf 85837127663781805736230924) (lf 1794243) (lf 13429734148749317144652) (lf 3219847)) (node (lf 11611218085) (lf 102762974708232082422267924) (lf 7852564565) (lf 1491116))) (node (node (node (lf 13221601413) (lf 16913465468) (lf 13221601413) (lf 13221601413)) (lf 1499289) (lf 139103322218709) (lf 3375385)) (node (lf 10537312403) (lf 55531042021381) (lf 108203214782563847118798886) (lf 3424599)) (node (lf 10805829783) (lf 14832738445) (lf 139104127393965) (lf 10470088732)) (node (lf 26940786663461) (lf 103367511432038939215151126) (lf 1144052859522465978) (lf 1491011))) (node (node (lf 40134926082057) (lf 68723839311931) (lf 69825364451415) (lf 3326247)) (node (lf 118209782145171) (lf 98530627489893313900199942) (lf 57731273269289) (lf 3514795)) (node (lf 53330676293661) (lf 53331750395921) (lf 9372026984762365821102) (lf 16107233392)) (node (lf 1053944579064422562) (lf 53332287332377) (lf 1720444884563640414) (lf 13423370312))) (node (node (lf 1433745) (lf 69823350956091) (lf 12986944727638820388896) (lf 3408193)) (node (lf 88520954912905) (lf 119310502125765) (lf 9150666052578913616040) (lf 3285391)) (node (lf 2886000675) (lf 8855378520966094717072) (lf 9445818464107209818288) (lf 126454307012636)) (node (lf 11879702695) (lf 9150562459341049888920) (lf 141304224751809) (lf 16644636744)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 8855301943827497287824) (lf 68725718556749) (lf 3178765)) (node (lf 1543675923) (lf 1597507) (lf 107598678076773038304280612) (lf 3293515)) (node (lf 8117414157133615939732) (lf 6241787981) (lf 139104127639781) (lf 3441021)) (node (lf 15369281669) (lf 119311307415701) (lf 17249018089) (lf 1409103))) (node (node (lf 188423) (lf 2039977) (lf 139103322218653) (lf 3490073)) (node (lf 10537312389) (lf 125907840344261) (lf 131407277777095) (lf 3359067)) (node (lf 12819095707) (lf 647239) (lf 69826572574823) (lf 1491079)) (node (lf 57727649128457) (lf 122060287959190) (lf 1711436585663037500) (lf 1695926))) (node (node (lf 1207006482650996740) (lf 106115557187757) (lf 123710025195735) (lf 3522857)) (node (lf 1253401) (lf 7896134315035445444742) (lf 62129453998121) (lf 3424613)) (node (lf 53330676293649) (lf 62128917192721) (lf 62129856946257) (lf 16644243480)) (node (lf 8707709976289488486540) (lf 123709622509781) (lf 17249067247) (lf 15033983072))) (node (node (lf 3288473613) (lf 106115691405487) (lf 123709622460577) (lf 3522881)) (node (lf 50031738724379) (lf 8560262142083443769540) (lf 7449960547) (lf 3408241)) (node (lf 11208532131) (lf 6107619411) (lf 958563) (lf 11544100904)) (node (lf 12819226795) (lf 6376087579) (lf 9482770506747171569856) (lf 15033172047)))) (node (node (node (node (lf 4630585349) (lf 126459138850916) (lf 4630585349) (lf 4630585349)) (lf 1548453) (lf 105181121531399715726917660) (lf 3244303)) (node (lf 10403111059) (lf 811075) (lf 107598678076773038304034852) (lf 3342673)) (node (lf 1302559) (lf 7315628109) (lf 132507057823949) (lf 3359103)) (node (lf 10846892702916925472774) (lf 120960574849172) (lf 2072811) (lf 15033794656))) (node (node (lf 1237127) (lf 11584834534455804051498) (lf 139103053652125) (lf 3277083)) (node (lf 7822122132367603810436) (lf 125908377247941) (lf 127558852591782) (lf 3277151)) (node (lf 1318945) (lf 1695943) (lf 69826438291503) (lf 1695879)) (node (lf 10920940892388331929608) (lf 1777753) (lf 14020088509751603462204) (lf 15302312036))) (node (node (lf 918820095555379332) (lf 103916399599773) (lf 140202833862815) (lf 3195187)) (node (lf 18143619751945) (lf 44535120453701) (lf 136905372803303) (lf 3359079)) (node (lf 7084274890716363292816) (lf 123709085556937) (lf 13577312605488242360368) (lf 102265050841116)) (node (lf 3288719399) (lf 136904298930391) (lf 1153061708313116862) (lf 2031683))) (node (node (lf 5436088337) (lf 140200551833759) (lf 8302034753247350751392) (lf 3227975)) (node (lf 102815008792731) (lf 8560262142083443769480) (lf 1941613) (lf 3506545)) (node (lf 1351717) (lf 46734814781461) (lf 974931) (lf 116559507521576)) (node (lf 62125695688745) (lf 14967070875) (lf 3195139) (lf 2031823))))) (node (node (node (node (node (lf 548899) (lf 131955623329876) (lf 548899) (lf 548899)) (lf 97318524526761) (lf 51133398294557) (lf 3326211)) (node (lf 10805715081) (lf 35738356162593) (lf 6913040483) (lf 3457353)) (node (lf 51129237069845) (lf 12175328519692063703106) (lf 62129722662989) (lf 3252619)) (node (lf 11611185315) (lf 102762974726248130400632900) (lf 13651122103079349665842) (lf 131952670539816))) (node (node (node (lf 13221568645) (lf 139653412798566) (lf 13221568645) (lf 13221568645)) (lf 104465886920854) (lf 121510733455517) (lf 3211543)) (node (lf 15944596496389) (lf 55531042054213) (lf 1062977070777794724) (lf 3539285)) (node (lf 6375596055) (lf 15906480325) (lf 139104127590605) (lf 3506559)) (node (lf 6715398561535624495238) (lf 52232641372183) (lf 2089147) (lf 16912842876))) (node (node (lf 22541666230281) (lf 855787295844155546) (lf 69825498701911) (lf 3211559)) (node (lf 10256777031044682629126) (lf 8412670172895966150788) (lf 57731273498665) (lf 3440993)) (node (lf 35736342732825) (lf 62127843418185) (lf 140203907735783) (lf 15033491552)) (node (lf 96218878664867) (lf 53332287348761) (lf 2089087) (lf 17047142526))) (node (node (lf 385055) (lf 1564735) (lf 12986944728738600517664) (lf 3277117)) (node (lf 10330573015638421454856) (lf 99135754527527676485877768) (lf 136904835899593) (lf 3359083)) (node (lf 2617548835) (lf 132505178546321) (lf 9445818464107210014928) (lf 117658213859356)) (node (lf 7449468967) (lf 136904298930377) (lf 141304358904033) (lf 125357748158536)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 132503030833321) (lf 53332555767837) (lf 3547567)) (node (lf 14027071633) (lf 11806208975238779502624) (lf 64328745918501) (lf 3195211)) (node (lf 88521223348365) (lf 1053962173398220994) (lf 132507057873125) (lf 3375485)) (node (lf 11342749829) (lf 102762974726246480931749908) (lf 8523800679) (lf 12483657786))) (node (node (node (lf 13221666949) (lf 17047683198) (lf 13221666949) (lf 13221666949)) (lf 2039991) (lf 123709890928797) (lf 3408153)) (node (lf 117108525670547) (lf 97926090784102505085681668) (lf 108203214755541699262988326) (lf 3473751)) (node (lf 12819112095) (lf 15906480269) (lf 1957999) (lf 11275395112)) (node (lf 22542605918217) (lf 103367511405016791359471638) (lf 2072701) (lf 1597622))) (node (node (lf 79791760605864921497911300) (lf 68723570860061) (lf 69825364418591) (lf 3375401)) (node (lf 118209782210711) (lf 98531217785703672605851654) (lf 62129454227529) (lf 3539297)) (node (lf 35736342700049) (lf 62128917192777) (lf 9372022478413690945710) (lf 2031623)) (node (lf 130304007577765) (lf 48933972287513) (lf 1720444884563640382) (lf 14227767363))) (node (node (lf 1433759) (lf 69823350956079) (lf 141302345490653) (lf 3440961)) (node (lf 1269787) (lf 128106595147973) (lf 1925227) (lf 3309935)) (node (lf 3422871587) (lf 5839167571) (lf 9445818464106941382832) (lf 131951865233436)) (node (lf 12819243183) (lf 9150593986187843141784) (lf 141304224686305) (lf 139651399532616)))) (node (node (node (node (lf 1597603) (lf 126458870415456) (lf 1597603) (lf 1597603)) (lf 3959840803) (lf 51132995575837) (lf 3195149)) (node (lf 1812127763) (lf 565315) (lf 107598382910851810972958756) (lf 3342667)) (node (lf 8117414157133615939724) (lf 7315529805) (lf 130307900350637) (lf 3473789)) (node (lf 1368103) (lf 120960776315076) (lf 17249018073) (lf 1695916))) (node (node (lf 319495) (lf 2039961) (lf 139103053717709) (lf 3522841)) (node (lf 117108525670533) (lf 112713432342661) (lf 130857454854342) (lf 3277149)) (node (lf 14966579355) (lf 778319) (lf 69826572574767) (lf 1105987)) (node (lf 10920688686960707141640) (lf 118761685827734) (lf 1711436585662906428) (lf 14228570196))) (node (node (lf 95118293082253) (lf 12685107373) (lf 140202833862875) (lf 3195179)) (node (lf 18143619768341) (lf 8486430125394151096454) (lf 132506789404901) (lf 3457381)) (node (lf 87046200935750735069642768) (lf 101553310987325458780586000) (lf 13577312605488510992464) (lf 92369446043676)) (node (lf 8707709974640019669132) (lf 119311441764553) (lf 17114718431) (lf 15302418532))) (node (node (lf 2214731785) (lf 106115691405471) (lf 141302345441441) (lf 3547567)) (node (lf 10404224882845128286226) (lf 7969930299079227113608) (lf 7449960491) (lf 3441009)) (node (lf 11476967587) (lf 5839151123) (lf 958547) (lf 12215189544)) (node (lf 16040452263) (lf 12765570287955625000986) (lf 9482770506746634698944) (lf 15301640271)))) (node (node (node (node (lf 1409392645) (lf 131956697071716) (lf 1409392645) (lf 1409392645)) (lf 1548437) (lf 123709890978005) (lf 3260687)) (node (lf 84672462880915) (lf 1614019) (lf 129757943210180) (lf 3391829)) (node (lf 4228128799) (lf 14027432133) (lf 132507057823917) (lf 3383707)) (node (lf 10847144907794593103878) (lf 990910679573102740) (lf 2072795) (lf 15302230116))) (node (node (lf 1368199) (lf 11584834534455804051482) (lf 9298167940976811278492) (lf 3326235)) (node (lf 1237015) (lf 117111747289221) (lf 130857387475110) (lf 3318163)) (node (lf 35736342749213) (lf 1827023) (lf 110620845065368920025317422) (lf 14227767303)) (node (lf 10920940892388331913224) (lf 53332287348821) (lf 17249050861) (lf 15436529766))) (node (node (lf 139271) (lf 12684992669) (lf 9371954918371161129118) (lf 3227955)) (node (lf 48930482233353) (lf 44535120437257) (lf 132506789404873) (lf 3424615)) (node (lf 8265006124671624773784) (lf 132505178579145) (lf 13577312604388730732592) (lf 10469531676)) (node (lf 4228259887) (lf 136903762043081) (lf 141304359002361) (lf 2031811))) (node (node (lf 5436219409) (lf 7084410014100092207262) (lf 9445746397716005191840) (lf 3342663)) (node (lf 102814874558611) (lf 8560262142083443753096) (lf 62129722712165) (lf 3539313)) (node (lf 55528088969251) (lf 51133264076869) (lf 974899) (lf 117659019165736)) (node (lf 62126769446959) (lf 1810525) (lf 3227907) (lf 117661971955796))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644735060) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751783085) (lf 68725718605853) (lf 3350935)) (node (lf 11879456905) (lf 11806208975238779502624) (lf 7181475939) (lf 3490121)) (node (lf 85837127663781805736280084) (lf 1794253) (lf 68727060930637) (lf 3449251)) (node (lf 125905692565667) (lf 102762089264516544363790356) (lf 8389566565) (lf 16644374568))) (node (node (node (lf 10000375941) (lf 16644964464) (lf 10000375941) (lf 10000375941)) (lf 1581239) (lf 139103053766813) (lf 3227927)) (node (lf 46731190542357) (lf 55530236715013) (lf 1892455) (lf 3359063)) (node (lf 6375858207) (lf 13758931085) (lf 139104127590573) (lf 3539327)) (node (lf 8486322024707362447494) (lf 103367511432038939215151174) (lf 1925307) (lf 12483739706))) (node (node (lf 40133852274697) (lf 1548349) (lf 53332690001951) (lf 3227943)) (node (lf 100615985488019) (lf 1630279) (lf 62129454243913) (lf 3473761)) (node (lf 53328528777241) (lf 44535388905489) (lf 132507192058031) (lf 15301927012)) (node (lf 102816082665643) (lf 48934106505241) (lf 69826975096895) (lf 16644522042))) (node (node (lf 9961593105864873607174) (lf 35738356244527) (lf 12986944728738600452128) (lf 3350935)) (node (lf 10330573015638421438472) (lf 99135754527527676485861384) (lf 136905372803273) (lf 3309933)) (node (lf 2885984291) (lf 132506252353681) (lf 9445818464107210014896) (lf 123155772080156)) (node (lf 7449600047) (lf 8265118743802991411352) (lf 141304224751857) (lf 126457259802696)))) (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 106114751766673) (lf 68725987057741) (lf 3178761)) (node (lf 14027202705) (lf 1441187619047604256) (lf 59930162274341) (lf 3244363)) (node (lf 6936696433977169445004) (lf 1679437) (lf 139104396091627) (lf 3391869)) (node (lf 11611185285) (lf 102762974726248130400518164) (lf 8523800663) (lf 1597612))) (node (node (lf 13221798021) (lf 16711606441) (lf 139103322218701) (lf 3424537)) (node (lf 14295408787) (lf 97926681079912863791333380) (lf 108203214782563847118569510) (lf 3539287)) (node (lf 14966595743) (lf 8707854109071898083468) (lf 62129856929895) (lf 1409159)) (node (lf 26940786663433) (lf 103367511432038939215052822) (lf 68726792364093) (lf 13423263816))) (node (node (lf 6198790635083801870468) (lf 68723839311901) (lf 105784551419033653416149022) (lf 3408169)) (node (lf 6715326495144419672198) (lf 98531217821735768159698950) (lf 62129454227497) (lf 3375461)) (node (lf 53328528744465) (lf 53331750363153) (lf 1974385) (lf 2031751)) (node (lf 6936768500368374268044) (lf 53332287234073) (lf 1720444884563509310) (lf 14228676692))) (node (node (lf 927837191354318982) (lf 69823350956063) (lf 123710025179345) (lf 3473729)) (node (lf 32437673631771) (lf 128107132035271) (lf 7449976939) (lf 3342703)) (node (lf 3422904355) (lf 6107603027) (lf 9445818463007429755056) (lf 16644276252)) (node (lf 16040468655) (lf 9150593986187708924056) (lf 141303956250849) (lf 14228774996)))) (node (node (node (node (lf 873787397950718084) (lf 131956428636256) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959840787) (lf 68725718556701) (lf 3162383)) (node (lf 3422740499) (lf 581699) (lf 107598678058756990325784612) (lf 3178833)) (node (lf 8117414155484147122316) (lf 6241755205) (lf 139104127639725) (lf 3506557)) (node (lf 56627600613411) (lf 120960776315028) (lf 140754200363224) (lf 14228488276))) (node (node (lf 581639) (lf 1116998272919339160) (lf 121510330736797) (lf 3195163)) (node (lf 14295474325) (lf 125908377215173) (lf 130857454854310) (lf 3211615)) (node (lf 12819095703) (lf 909391) (lf 69826438324327) (lf 1597575)) (node (lf 10920940892388331929636) (lf 999917878962077846) (lf 1711436585126035516) (lf 14362787926))) (node (node (lf 95118293049477) (lf 12685107357) (lf 140202833862871) (lf 3244331)) (node (lf 13745439023113) (lf 8486466157489704943750) (lf 136904835916005) (lf 3506533)) (node (lf 123705863954589) (lf 101553901283135817486237712) (lf 13577312605488510992432) (lf 11544002588)) (node (lf 8707709976289488437388) (lf 136903762043093) (lf 17114718399) (lf 15436636262))) (node (node (lf 3288473609) (lf 105015911309471) (lf 141302345375905) (lf 3178821)) (node (lf 10404368998033204142098) (lf 8560226109437932765320) (lf 13355938164705535475754) (lf 3457393)) (node (lf 11476983971) (lf 1744981) (lf 958515) (lf 13087604776)) (node (lf 1450033) (lf 14967087323) (lf 9482770504547611443392) (lf 16107823216)))) (node (node (node (node (lf 4630618117) (lf 16644866148) (lf 4630618117) (lf 4630618117)) (lf 1351829) (lf 139103322218715) (lf 3293455)) (node (lf 1220629) (lf 1630403) (lf 129757943210148) (lf 3424597)) (node (lf 2080595991) (lf 14832771277) (lf 139104396091597) (lf 3408255)) (node (lf 127004935774371) (lf 1761367) (lf 2072763) (lf 15436447846))) (node (node (lf 1630343) (lf 11584834534455803985946) (lf 1826911) (lf 3391773)) (node (lf 17044108140563) (lf 125908377182341) (lf 1908841) (lf 3342687)) (node (lf 35736342749209) (lf 1958095) (lf 110621361578709332567638062) (lf 14228185172)) (node (lf 15637815465) (lf 48934106603593) (lf 141304224653533) (lf 16107618416))) (node (node (lf 253969) (lf 16980091053) (lf 1843297) (lf 3359035)) (node (lf 10330320810210796666888) (lf 99135754527527676485877828) (lf 136904835915977) (lf 3457383)) (node (lf 8265006124671624741008) (lf 132506252353741) (lf 141303419363565) (lf 13087506460)) (node (lf 7449485359) (lf 123709622493385) (lf 141304359002353) (lf 116561655005256))) (node (node (lf 82209907429036952849055752) (lf 1581121) (lf 9445746397716005126304) (lf 3375433)) (node (lf 981886983952621714) (lf 630851) (lf 68727060930667) (lf 3359091)) (node (lf 55528088969221) (lf 51133264076821) (lf 811091) (lf 123156577386536)) (node (lf 35737416572945) (lf 53332555817045) (lf 3252619) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p2374563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198e38586628c2b1c2c30a46178e12185a329c6750ca5161638385848d071c1c341461f8e22187a03fc6cb00fd1a1636586868cbb1be437b465b8df21b7a311c6f90d0913de38e84f687eb1c741fa45858e06161230fc7010b0913de37284f687eb1acc1fa43058d260c1210cc65d0431186e32d821880ff188c03f40678c3e019a30bc61700cd180e30d8066800f180c00346058c0a001a0aac33102a90b6e1e182da914f248c493468d8b16233a307c3370d19152e1e488c482c30a740b0453f8062183a1bdc57506f514f62c588d088bb1624453419d806a06720cdc0350335114619b853e86af0cc41ab42af852a0aba227c3370a790dae19a844e86b30cd422842ad852a0ab2026c03100990b3e01b82ce859b00dc16642cb806e0b2a1aac33106a90cfe1988358818b00cc06242c1867e22ba027c29d058100e601c804e86730ce41b5436986720da2068c03b01a1033e01d80ce834f00f40d341a5807a069219ec33d08b90b0e14e82c285af0cfc2a5429f853e0b5a169c29f05a5153619f854c85ab0a7c16a40218072008209ac33d0269218601d8860927f14cc24284aa915b0b4425a461d8c3a019a429c007115a18922fdc5fb000d197e38e865e825b022c09646398e3a214a104c211041201ba2fec0f7000e17f431c468d860a14f4346870b0dd124f6194832b03a524ee01d803d044924e645485b4894b14742524937889a112c43c46eb86f60e1216dc46305b60e9a1dbc2d1076d1876375861c925b148c2b54927924e24b2162c29d058915b626e85450ad924d62a185110ad524ce22b83d9076524c616883b086f715fc1bd8496925f0db41c4492d8ada15bc19484f9061924ae29685cc92530c8c18f82f2924f0a7414f82f2924b09e413d806e92470cfc19c856c92430db41d6491f89c6127248ec0bd087e0eca48dc1810392073a48cc1c902f1245e1b98441074d245638985b08cf31c1433c46ab8a8a12d2304c1e30cfd03ae23286090d550086042802101d6013a489c6db0c99244620885b48d2b1a54182490f84aa0882486c0e511760a42485c34f05c9242612585b2920f1b1423545b98b0e16042dc86d509251a7634e82e30e221a02469c2a511a522a64548388920b065c25649038b6621a42ae488d859212b20a3c14708d51b5644686d4910f0f3c46d4633910e18ca480c5870c6b140c2d9462f8e0e18ba306c60d0c69186630c806691ff0b2447ec485095123ee15082e291f3137c2cb48f780b2075247ac0670d2e1c2430b48f380d605d2478c83b03791946383865091df064411048ed864e128a475c4d5093d231605388c491d321ac23548e7837a0a3c41dc83b0ca123962cc88e3905a238611687c491bf0d340a882e7051e237641d868291b70d3423548d987fa0e1a46bc24911ad1a3e347830491af0514145485790ae1a7246ac6d10c9d234e242849091a30a94266849a82630f2c0a880e08137026c09848cf892e15fc1c548cd87920a941c348c5828e2312465c3e5119313942cb48c7879a231602580e68d230aec2514601860a180434848c380b2075a460c2b107aa0e5245fc1f102ee072a098c13101fd22f63658632917720ec31748b98ab60b7c29682c7097922de269834d05c9227616884d909751a9e421828882c30584191889c8c87054443685b28bf310ac1f0839c83c71c74353415580f606dc0de81e300ce185c2fc86430d2e05540258354916b0adc26c84a09167150425a445388a60ec2458c2b1072922be04581ef00dd1a2e2fc868b060922b638585fa9137080c1a9855c82c3170c287851f113505760ae806902c101d603b8075051d0fee27784f3092104d609a83fb08b90eae1b683aa915715f42e748a98e261a7e383869e914f0dbc201838c914b0b441dc48a38d1a0c1213ac439072d09ce1398274914311142e74205840a01ba44fc4e70b2d22762cd889b8b3a0c3244cc8670e19225e0e481d0912b061411048938322149c24f463f8e2218fa448c479090604bc0ad488f85a20ed2446c6f90e29222e15b84a084eb09d403748898daa1be435048878d961c5a096c1ed025a01ba320c60d0c81221637986d18e221b42304c6090d89220e1b6838a9103189431bc70b0c6d1956385865490ff0acc25147cf8f9e005a369c7070da521f626b8596851b1c6c146487b90ce1b0243cc067060a1864385868c90ef0a841cc4875885a0e5a439c4e10b2d21c619285c290df10ac1cb486d90860a42435c6710d931b2c364470f88ca1c3c38886c290d32104379485990ce1bc238dc8590e351b7638386dc90cf1c7438d48658dba1c1c3904863845a1eba425c84b0f5d2186098809b019d217e0a2829090bb1c8438386aa90b7054414748598e3a19a242bc7110c591bfe2c285b50dfe1c743864855882e16d2429c6ff0b09183e033804d0c2e1c243074851816e0882310c67d0c0f019c3038620909f1474426c191093d212e11687ea8d470544145460b8c161a8a0bac1d703a605d40e5484982a22112423c8430515211614585b5108719ac420c7110e1d20fe1b3847e8db71c7436d483d84be1e4241dc7070cd920e600380670bf61c2c30c45ff800e17f62ff85fc906f1be436a46738c1a19ca41ac7110d3920ce04f82209063001c18285fd0e0a1a3a1c7c15902ae01ba1c3c3870aea0e3a417c2b70729) (ReplayFast.packedGroup 6 0x18141b880a3071523d610b85fe8fdf23d41aa41558b3a1fbc0aa498d8542128a4c5c35f08fd050e022814301cd2626290852b002d1fde28c8525002f1fdc00a800d0026005a4c3c17d09252616022814d01cd260e0b2819c930306540bd81b692ff09240a5828a92e306144618014883725c41c48317083525f61ff846492f700cc01880e492f30cc419b855a8d970c4c18883868d17097c130875683f707ec2ad855d03ca123c0db46778d2a1a2c3028677042a1b2c15746b586620cd4234431787120c5c1c5441b8c021ad420d497785320a541c5489d89b222724bac13f04d20a2a4b9c1f904ce0a224b8c36f07e20e221fac36f07fe110c1fa485390a603124b7c6170c3219dc2fd837107120e2c18b82ae92db0cdc19a85ca83a311240e8495382fa12241bd86388023004448fc7870ee308b43ba45df84d62312008c0110bbb1f0c116882a8a3f08b43e1450f8ee209743d242f18c8e0672008c5dd002109c6299858d0b9507a629884fd0aad074613885ce83970acc48f41338ff6170c287851f0b3a1cd2008c06d00221cec3d1406d84be1e8a008c7c10022089c3e440518566136424e40118f821f1c3a988070022209c2f685df103220b413587a3079605443e387fb0a42166c2ce873500da1dbc12480a7081a235c33586710c7e20d4364810b070e11ac02882a106820cba036c25f0b361fec2ce873500b2046408a821f0f9602ac04d80ff11ee04cc0bb822480231f043d18011103e133c100854f0ea609fc3e387fb100e097c036876f0492051405382910cd219b4433862f0ca2231c3f585990b36167447285bd0bee1cd4135835b03d2072c4b681d1097a14b42e685d10b1e10fc40883d90761074617882d108f6204421f8952839706540d181a1036e072c0bd81d103aa020c109496d896e12ec29682d10b9a1f562c7881080db153c13f825f0ff6166c2ce85bd0e6a016408c8115043e02ac07f87d500da01a4109496b90b2155a008c54f04fe00443d141e991aa208a008c7fb04be064429382210b3616742518735005a0c9c0ea81d703d2072c109801100d203fc08a80ba8bbb17744b4c22d0f690556006815492cf09ac46b4965832a02f411246b1801a1ac24b1c0330062038a4b0c0c10bfd257e163895d8a5a12d24adc66910ce17424acc26d04de180a4a6c1ab0521152e053840d129a152a4abc2e3092e25563688680929b18b441a88cc8bbb1774116894c92a7163c2e7495184d622824a7c09901a11d9e0a881450ecd25364a5825f0f15252e2e1859b0b3a2524295878a92931ecc00a800d00261b7a3a1c20102a21d0c14745dd8bce17744a3c22d0f7d17762ee85eb845a1e9a2eec5eb0bba251611687a8910b22142ab46fb8d921bea4a0c3cb014e10341c445dd91a208b42ee474789ae127a3a1c6710d9219b4341862f0e8d177610085dd0bd21ee43e2815104d60a3c334866d0ce2219c31786830d9223143a187bd0f5e25044a1c8a10f6d250626f85e70bba0b442cd893d896a12ec0fa82d6913b0b4444e84b503ea0b5c0d284f902e6127a42ec5cb10ba0e9a493c2a5092d248e1ff84090d29237e27d852d0aad235613582890e362312468c22d0ea1233e1a0847e9143163c45048c58b1a14cc2e648b78c0619ec16646f58d061bd2457c3dd1191228e29085c28e6b003439a473b8ff61d2c39d463b80ce187432c863b038603dc12148338886112443c47dd808a053c07347d98096134c0de47d7897e134c25a82d10fd51f563fd8221118600543e547d3808606e23e8c7950f42147c3a2c00d0e891f3e1b883888f9702cc05586e48f5b137c3c7c3dd0b2d1e36025820109a6237a3bbc6230c611d7e1a48878800f001c32c81c28e97170c2cd859d0a5600323a4c119022a02ac07f474782a21d0a3a2c013002a0cea3a1c3cb0096134c1a688c705ce0e04235453d8096134c100853d11aa06f239fc17b10651cee2e1859b0b3a14ac39a473985a20bd2358c01500261ac239bc04b079e22da0aac01502a91cd600a80130dc91cbe1998621052d1c7638e87568e5b135c395c4a1093e0c94027471d84921e32388c5e70e17136c2cb47098822052c083470789fe21e2382c6070d7d1c0e2d380148e030fe421b82778b4e004a139c253127a074c193839a84a70ca4192839a841f03ec13b8244840f094c103820f04e51be624386388d97122431c427384e601bc07d824482ab004c365405b8056016a08ec11d02a9005e3a580168def1d1437c46e58e9e1bda36fc7330dc91b2e39f87ce8d7b1d0c36f46b38e921b2a358c72b0d791a4e3a386b28ccf1cb4358433b8e5e1a4a186c7390ccd0b5639d830c85271cd4149429f86760a7a169c33b05a50b3e19d82d4852f0ccc14b42cd86660b32165c33305950a5e14b82ce859b0a5c16642cb852e0b2a186c7370619005600a830c801b0034186401380260c3200bc7d9002d1be63e980168def1f7400b46e58f5a005a36fc7d1002d1b2e3eb80168d7b1d7c00b46b38faa005a358c777002d1a4e3c780168ccf1f2c00b430b8616005a149c293002d0a7614e80168c0b199c302464b8cce192a31ec6670c7918463338610860b1af418240678d7a019a003c6bd000d086638282188d0f1c1435846478e0a191a313c7050c4d19ee382867a8c371c2c30d46758e16228a2fdc70b0bf5)) (q (ReplayFast.packedGroup 6 0x42531c24d122123fe26088fe841b148c10648a789ce229a4f1c03f13c5268e2c489a28e13093c3844a5d8b0e298a469c4c311a528a62f789f08fef136c51441cb8a36072a397c0370e5d1f463fb87d08a8313742a049898a3229723fbc51713111e5628987f68e8b1e543a247358ff61cd202dc32700b50a7e01f829e859f00fc167454d8326153424e47778eee039243bc09f10ed2a2e15b8398951322ec0704a878cda0a3a542c4850986124a541c2630a2e170a500c4b5127a0c2427c8a0085a700fc16944c7898e14cc42e4a8181960ee253fc34f02a611aa032c065038529f612d80fd022d22362618485111928962c38a63144929ee15182a7106129ae3b480b314d5234e2c588d294f303f404e4a77886e10940064a7587320e5c19182c290d3015408a44f78a06102c2ab88690b6112c6242858d0db621e430185010a6e13dc32384b102d6066a539c58d04da14ec2e649f9829610344fc4a518a062942538c5870a06277a527c587149d29be0538417127129ae34980ab0ed124e62c48938858b0c941624a4f8a06293c5354a6d872e0e54057829c94d7161c2818a69890a130424949f993f211924d8c5891361299e24284c1095527de0a888ec90df0f4c4374025804a0b123b1c4110e1d1ac63b186b090bb0b242c783c3088a27dc2bf885c90db0f4c215886c91db012c1e780e6865b0cb44764a6584ba2142531c5010b6529861c5857f092126b624389ac83bb101c2da412783ba11ac232807d024e180a52fc6470c05297626a849c94b7135442745418a8222b252cc541096d083610688c28f8f17ac3e34a57913217322a6c04f0612153252ac3d7072d294e0a8829094a313045154a4f8daa16ca526c841081616d2525c53710f1292638d86a2948f136c3554a4588ae0ec2236ca0d08da0e5a51bc1510796102c23249d187ca28da453c3e50bde0d8c17982fb004a00e4042808713a212041fb88a69487054445080e50c1a1c9a520c5cf10f6119251fc3d713ca0ed45068139072e28f61fb833c947717bc4eb4a3983221d1a4b5c96b0b9928de2f18596946b038c519c0a3015217ea518c40310f11bd62ae86f505cd28be05b8874945b027c06f4a2b918a14cc4b54a298bc2165a4aac8410c9d0b7e248895505bd111e48b84470b69289e20085b4944b16d42d9831b08021a3a511c1ff02a60a42223c8410d511106223844110f1227e1f1889e944309b41378878943f13fc2d94a1d8a6a14c443c470f8e1e16d250dc8670b9d28662808878942f0a2c45d80e493f327e436144cd8a06133448144af8a6609b40cc88c510ca12ba50ac4c705920b9247ec4c10b1a14cc47e493f898224fa47fc58f0a6623fa4f8c4e713e1284e27084a09423151425e4a0f869a11a2506c3b5076204e404c80ce94031d1c500849c94170db41d34a0984da07f4147475f86a61d7a503c57f09311536270849d063a15bc2b281ef0a992816273878e94071c6c42d4a01805e013a32dc4c3090a196a4ffc2c9095127f6435828e93f70f8c47c49f9906a0e2232dc6a90d5a1b44311865b092e0b8c0d684ac93ef12a436e872113a527d636c86530fb127ce272849c93e30f942cb49ef8bd2275a0b0c51902c212723c6c3cf0f191b1e31186c693db08043ec48f191e20a424f5c6730d45007600e805293d3050414549e78cba19ba454c589014e105c45489b093cb0f5c1d8435d86ba0cba444c58b054a134446688890935278e2f7859709b6139c1674121820e042c09080530c2a1862310c4ab0952066431048bd917a1b24070891d08c927862bd89408c431884165492d8256033a436c395072e00b4161483987320c8c1cb40a580860294073437586e60dd441847498186030441c436184220d8449645bb90da16ea041c0830e91277e2d988690aad182630482e493bb18bc36249db89960b2417182a10939274e2c784450b9515562d988690aa926ee2c385031375257e2c781e310ce0e9c4af85ca92a70f2420585890b6a1c4c369869f0e1a0a9426888cd13a6272c1c285090a02160c2bd837106f61a544a9817f0c09276625d84b503eb07d40d249d787b6165a4eac38b10ae038a252c1910949274e15284d1092215fc1c249d18bde0d8c1f28482939f08f404a84f1847608f427880f70c7a1a524e6c0a7028a231a4e5c58906de100c4e4c9b70b6926d63b580b31369271e3ac80b30dbd2716065888e91070f0444149c38bc6232a4e0c25d015608824dcc5890796102c4dc85b090bf080442f492f878224ba4dec589081626f24dfc6830e2521262c4840b109126f61258151040221b42da49bb8496080432149b98e261a7c1c349b78e261a7c1c249b58ed602ac35949b3813e23ba30fc2150912187a0f2c21706e2187a0efc1e503be06da4d8c24d10a926be2438490935b1a3c24485fe8e531ca43ae8878935707e413682888cab195430c49a989ba23d60d084b68d1b1b4441a82ab02fe1a32373c8f50475142e28583050dcd269e29c85cc934b07fc0a682908487047c11e41718c7205c412149a38826141c2d849a185320a541c249878912261a4cfc4d9093d258e4b1897710f126760a6860293371414072499989c6013a4cbc04302fe06f24cac1bd02ca06ea4c9c4f5038526064c084b6932301144c7c19d037514164b281ba89fb141427e848f0d2a) (ReplayFast.packedGroup 6 0x1cec20fc42f083e166c39a4781812a03dc44080c48e73138451d47038e1e16d42e388468873201c3b7843910550c4e232831308d10ede1ee83b68df7189c062453f8b3e20aa102c205051d0ebe00d853e8653191c4ac4321805e0b0a17ac2c9074d0bc628385b680af02cc02b811685af080414442c5862621e2146c24f10bd084e52f819c8043008417a420f851a2312103c55d0df6283a0d2c177034908164f3855a839f02f41d741cd8322243a0cfc02703ad061e3fd822d0f6503ee42185b281630f941ed82d2810f003c0cf8a7b0eea003c1038a7b0f520614058890f013e096c11a81c9143a073c007819f040e1c0c07d82d70a46084c0438179032a07dc190800b0b52061c50d82c509f629ec3da87bf0ea2133c0e685a514061f143d78a8f030301cc3dc40fb9522003a058c00f14f6081c0cf8703143a072412d80fb0a9e06140e781d504260ca404580b1023103ee12d81c9143a1c0c0c281d50a46209a007c25b001e16a40e48a1d030e1c0c07d85a5041e08140c0881b128607dc0c281d5045a05e427d8195104e1ce417886f10db6208c416881f0b1a299a39cc55705e3208c299882c83d7140c0d3c88514d10606104852303a503ee381873904b6003c2d481c9143a061c0f58a4d0f0204b40d38181040a075407d82f08f03072448d81d30a461e02526c1eb04b6072450e824501f608143ba494384b6072450e894283d706a40d3c25b039228740c281cf02f207ac0d349d38a061eea381c5a90e051e060c282650392073c0fb85a50f0107362d281cc816302c411b441b899e161c0bf82ab13a50736103819f143a072412d81cd030a084e0e7817903d6084a0e6c00b04b616a40e48a1d030e286c1628739152229ec103819f0e060ca419089430a06080426781cd0116021c0bc8119032a027c3da87c501621d4411b841b0f5e280e02583cd054a06ec32788350da2293220dc41b151e208450187b8952329ec12d85a9039228740c387ba951f0f9426f82fc94f707240d0818502f1081e50e81c9001e096c1038943830a073a39cc5a905ae145c2ee42f18652045216bc25b0392287417841ef83de0b5a20dc3dd0e710bc60c281d484170bc44ac419f833e106a102c00f1236082c1024789903e209c281882a8f031e043c2878914a21e0a0c3c18712860752348c1870a521a42266c34d099929de3bf8201102d250e28a8942943b16a402c87028a2f14ac28b80149437061453249438a520052410c9430f71206e50d88211036132440e4821898a133c4104a1b8f021e14260878293e727cc26784d30fc927ce40e84d10fd1274e281849a93330ac421b839492bf0ae405a8398921715c42d948c18f8a178c3dc48bd905a20642f2882680930124485468d81521a323e7c0a30f9d221629988848cef01640e943b9859e0ee22bac19114c9079e2e781e70b95053e0a7804501c912c602587ae863f210450e42b38946127c1918998810b10dc212894880e709ac3d3859f0f86169c2d4894900e60ff420584110f6a1d64158831e80e709ac3d3859f0f860acc3dd8587010a11142c7807302a2169c2d4894908ca1c3c36086cd0d860a0412781e30ca620d442087590b621f04119877509621ed41588437063d12c61b6892f07560e1406b848f091606f2159c085088a01cc0a8826b0f4e167c3e185a70b5225240e582b30f7e12c423286c10d86219c42082710f7a1364028895f09f615d42d844b187fa102c20887b50eb20c7e05b839a810b09ac3d3859f0b4e16a44a485c504fe117c3db80850f76072c2fa88af0f8102163db80850f81032604980c4810b09ac3d3859f0f86161c2d385a9129219dc039815101a60f7425882470502093c3ac878b010a027c05980ab117a1b7c38b81c9030a16c427d88f6810b09ac3d385a70b52252402c83dd0b3e1f0c2e2827f08be20e43da890f031e061436f80fd14fa0274064810f06460c7c19e815f010a0ec417e82d1097e139c3de87bf0a66048a258c3dd04d61e9c2cf87c30b0e169c2d489490cee01cc0a8830f0f621cc43d5826f04da16d4387870d0e321c5c21f84430b8e172436d86730d920ec423582c705a21ef424284a9098a12c403e8a528cef0ff420588c10f6901ce069826b0f4e167c3e185a70b5225243d8873104de09b42e2845f07760f141e783cb0f821edc3d787b5147e0ac446082d110720b1c1fe843706520c7c3de809f0eb201cc4f987ba80e7093c1e283bb02a2161c2da870d0e321b6c339860d0c8223f4083810b0cee0bf40208a5301be01cc04a89778c3a18a406249198d46286c334467789ce251a27bca5d0b6616d4284840110f1106e0c08918877b0e5c53b8a7480130ec4506813914ea002406742db8b161a9436c838b0e7e125a166c9770835048e2c584f6807b00f401f84b880f7102c2c485b50e1a219c4e983bd03c60db42c78445074e1c4c34f83850e2e1b2416d88a103ce0eac091833700661194231807b0c0619ec16683110c2e1a5c299835689fb0a5433b448d891a13f24b7c97712dd106e19a841a824f1ad409344af8b1a12ba0fdc4cf03f5298614a8a7a949b162c5304a1d8b1216c24b8c33714391d7e198875e899b161c2664441866a11023a4c0330e9124de19a8936906709744b84761866a20ca1bac58914990a6614c83748e531d843944a8d8352))) (q (q (ReplayFast.packedGroup 6 0xda6568811b0cda0f2c0a88465088a10fc33488670c5e0b7c55c834a85ff0d5c34c86970cea269c30b42df82a2074e1e58ab905b2012c1f780e5017a173c21f84450766204208dcad102a20f2c35a874d020216b455c86a3051e07dc0fc81ff05fe0ff420482df0236112430e866504a208e43ed87a30ec21484276859d10661cd43e58059022e05d40e9809b046e07c40f9822486cb1374456434b8b3616741a584e30396213c3a2434b87de1e443f08a5b1049046e35a854f0b5a11a41ab86990d2e198c30b8251023608e4546815f00d602043ed87a3116e1484276817485bf2b4417f840907fa054414781ff03f20f2c3a6834b06ca173c224844508c217343ed8aad103e1d8455784d1054a13bc279872f05bd0d9620481510796198435a87270e3e183436889f70152028c1c083830fb6207c4d684d1092d0d2e55c82d9009616b428c8ad50b86167c2e78365151a1584046836885ff054414781ff03f20f2c33086b50e9a153c422846508d6180c30b8619088a0d0433d869715660d5c16582ff06020c4418a84d50ad20d2c2e68721155a281c40f45698796207c2628485092a1b3c36b86db0c1612b41c38197146513560fb85190fd6138c2b4852d0b9a1c7c41a84d5070d2ace0a8874d051e07fc0fc86030c4e0d0422283cb00960d0c1b28ab30e4e183407380e501460312559c7db0b9a14b41a1804b0e9a07fc0fc8341088a07dc1e58aaf0e5e1e8c2908569097e2ab440f82a50dd62aca1b2c151051e07fc0fb851906ca2b560a883cb0e4e183407384d5813e2ada1b2c74d0b9a14b42b484d50fb62abc411401f814e18b4317863f106a19b40858387051626ac4d2801e82430c64090402991a21842011c0290046045c08c83650252057a568c61112df2ae4468461195721d4a026c3cb070e11ac07380790d960b741ab804d0c221a6a189c5cd15a2173a157c4171585000e1e5896f00060314222888306260aba569c04301cd0d26204834908d52b462248970915711244554aa588862a942e74acf90ce231219ec12f0679131e3de87bf0f6e131c3d74acd8f4609743b74a9d8e26281e369869f140e0e12422c4491539054e0a9828f00fa11aa3afc59b14bd15ce19b83350ba1126e52a8399056e0b3c4f283b5027228f224ac4950ae6126a27bc58709ed0d2e3af844f0c1e1bbc1a586068297052c20888448a27135c0b9893d0a261d1a565c9710b990f261e488da92b70804299895b051d2b262f388728e5b0b4c39641618bce05820e3c1c700dd225e0c28896958f092c3e387a3121e021c0c786e4957705fc55d4ac580f211aa551c2d109b222740b98aa293fb08044fe8a0e82c313840b04ac38b122116127884486d3127418e83689583063c36f4abf8b36167415d839a805700ac16145af8b5e0e12396c4d70e5912ee4d1897083eb208c26587ea82e712ec25a817303e92af60bd8496957308d455c472d93b212ec00581730e5912e6296819509712aee15584968f4f09ac3d34aad955a201a55cc22b0f81064e0c981890dc92ade47787a2956b29d4017839895671a041714aa1801a013a266c20109992a7e10088d48f4b09543d2497d93562a7c1458aa105211986221897c8b0b16143304ab18a42075a557c5cd14e614dc3b04aa98b162aa2556c58b103d2aae40b8a7711a92aa6152865a88c7147410481d6828311142da870f088e1c5c0a081530d9221e41a18462954f166c4f34aa585061192551c51909c6127a3b1c14b049e1d8a35ec6bd031e1e62120c65f0c7208f4120848704ce195632a81c2954307fc4ac4a9f827a052430148b788ca0c4c1ff867486670ccc45b48cd8c0625640fc828e8dd70a9436888350dd6233254ec14108c92a6e4c48519009e00bc4754a998c1e26ac41d81de83cf079c30785ca9403135c50049cf92fe1c6c4a841358196027409a8a808487090c4e747038ae21c0a483c1510ae20f2c20588490b8e1c3a15ec0cb057a027217bc69f0682241a011c023005e0bda13ac0b704e92026404858f0ff91fb63f6858f0fc11f563ea882c952f16842d18014842700d410948299052163c4074a958f46148c2888734803f0c6400f8120952714a428a87349523003400980150d252a3e214873494f7128c29485150e6a10741ca4a69834212ea533c2bb073121ae4358290924f1f142c687bc90271f142c787b6901b15e42b884d1124d10ee409858d0b1e2032213c427087625223c0c11f0f01297e213843b0e692936408859110450bae1cb82eb073528762d182bb0941280e0898117025602040af499987aa26624f3c00d0026005435e42bb857e0aec16ac2d51287004c00a829c926b072c39a40b5886e02d2494c9350e690c3600a830c904b0b3c1d846358ae218d2409c8250b22204a492c1870f791f9e3f383c71019130e492877909861e0a492c4d1098a1f9a0c3c5910f6d002600483b4810f061c043400f830e003a1dec1870779145e0c3851682c3061c0b04833830e20ca006c1870019004e0c380128e97061c3a54701830e1c0213bc18704ed00560c38014825b061c096491b830e2492104c187041101be0c3806e871f061c1c742bd826a0eca05ac0b5057a0e72442c5a70b521cd2440c395005a0e5a1fbc54109ba0b441d8892907ee1cd2417c2c707691fee1ea882e8f67166c2ce87348f53) (ReplayFast.packedGroup 6 0x290422483351092092c561804d10b6054c03cc1f9041901361e5840b02a211ac0d98a41088a112422183350b1219a4335866d009a219c42081b50c5e028c2d882ff00c201e2140c003000a147a0dac58b036909460548ad2809b19b4317866b106a19a443381510796017402642459572234400141c781960eca098c0870f95000e16f800280f30f2c205807880eb290422183530a060c4c44c85b080072ae400280750ea6000c3c340798cc211ac0db85090a0201e434786fb01c9000e0a8874d079609b413781c7014e20ac2c4824f12220dd438987f90fb619ac31686c30d3e25f4511885f014a273409886790c4e06dc00141c782a21d341e5826d04de09ac415840b0b121fe43ed876f0f461f1c12b80870f9623bc40f81c70b6a1c6438b86730d92294c5118201036d071e3e0826b0f8e1dbc12b80870f9623bc40f874f0fb61fe40a8826d04de09941408123041a01c456380fd14f2091406381c6841b162420583cb0c3218dc0db86c10d8620d442087cf0b6203d4284850107ea21e20dbc6070d361624205866108d606cc43c83570a020a9454e85b08367162428484611229048e2c4840b0a06133c2d881230e2e17243648a3680eb2ae400285f30ea605443c38075081a2b0c415407580ea05443a683cb036619a4335866d0ce2219c41a88410ca21b242b986610fb620ac413840b0b1217342d887cf08d614b427784fb06820c542b58565060a1a5428581f7097e1bb44cb81df036e113c0cb860483671dbc03a86a3036620ac12587c68367216c0fc81ff0d46091c0a8874d079606cc38f872510821b2435a86610fb61e8c4158087081616243e585b1108a11ac55b83151432207a0d9c23910b607e40ff86a30e9a15cc2e784490c3a199412887db02a21d3442d81f903fe15cc2e784490c3a18a430c85cd11421a8c12387a30366021c3e58ab7103e083420585cf0892110c2b983cb13720c7c44482a90d860bfc23541b38b12102c22481f903fe05441e5809f014628cc0628ab7103e06cc106c4ef0a121d820d9c5b10e321c4c30686d301ca06cc4c340758f0e05443a683cb04021f6c415885b081619a43358a4106a6219c420844313460c4a002c00501ee01d20b8ca89051d03de11687b880eb001440c40638e0a0daa002cad1000a096403185eb0d16017e20680a704d605441e5805f11ad018e036800480bf13b400dc6710d9205441e582dd0419001600d8005008f09ac03a400580362b44002840d075e01d4023837a80bb05443ee81ff0c5e2a1a023c05f00c601740a883cb04060a3c334866d10ce18bc45085cd0bbe173c298843f01ee039c07087dd008e02f411987790f060edc3be40f78cbe0ffc204840d0152028c1bc8383045a1eac491868f0bfe18f410a80f702e10ebe568801b000a103420483ff00ea0ebc1bd460b845a15a61198774884f1d7405580b305250ebe0a883cb045a08cc1d786690cda219c31781d112f61eac56543658eaa1dcc04380ab0166199a03ac59f0bd500160a883cb000a109c276807506ca054a276c66d0ce218bc3648ac501cd109e1e5815106a6029c1bd435384060d4c474828e879308b43984005846605442cf85eb000a08b41d78151000a259c1b443af82a20a3c1008774800b0f2c52084490cd219ac33686710cbe219c41a862f0d9225ec10680a7014600141bdc22d06d316742cd87d10eb21efc21385e70b8500162e68a410892110c19a8535069214c41898005134215dc31d436593ba039a16ec449148108361e5846b0cc219a4335866d10ce20d4317804d879625ec2b980e7070e1b2c14a804c8037006c08dc26b0695013616e831305fd006e08d876f081a2b4405387f902a20f2c00d8827009a1c9c38f87250ce6183441a86c9051e28240738387108a054c1e48201075d013600d882702361dbc2068ad1014e1d343ed81510796013433686710c5e1b240738661108a11ac1a485cd00f225c2026c3650edd006e08d876f081a2b44053874d0ff205441e5854f041a1c9c38f87250ce6183441a86c9051e039c1c3884508d6054c00d86cb05ba0d5c026869703f2185a106c54f02361dbc2068ad1014e1d343ed87f902a20f2c1b4866b0cda19c441a862f0d920e1c0738661108a11ac03c86cb04190da608d876f15a20d964b3834b8b3e1f1a180c78705bf08a43e0420d85ba0bfa08dc11b0bee1e8c0e9c75f0e75046e08d87a3037b062c10687b282371e1c56881510e9a046c36086cd0d86219c33988350da20a3c0fc81ff037a1fac0e9840909d9074e3f5857315a205443a6854f07962ae40e983010b9e10fc224844500ce0d2c3768aad103e0aa41c383850b9a0dec262844e83a70d9452041bd95a2054408d86cd0d82219c30681d2836b1344375411b95a21d3408d86690cda219c317865105be1fac1b4840909aa207c2b081ff008a06f40da84bf098a0654411892b096d15863f584ed8b9e0d9622288110fb61734557852d06ca208a26ac59b0b3a24d21b4cad1023619a4433866d0c5e0b7c3ed81510796198435a874d0a9e2ae4422846508d610fc222836903fe0d2c17f8aad08c2207a1b4cad1023619b41e5815108ca1114408843f08d6211433488670c5e194416f87eb0fb6198435a874d0a9e0da4556881f08c20bfc022814f037a02f426288a5104511861888315140d)) (q (ReplayFast.packedGroup 6 0xa6c25d84030b610a4e17a805f052a140c14942958ed21e740438a6b121e063c194869285270bd41008589099e25ac29885350f160a6c4d185b107fa100c14a828f027604fc0a6872905261cc425d4293810e109c4878113031e03f41494295899e162433586d1052a1cc4026c201099e19bc32e855d0b1219ac3688987083619b4328896b0a6a0a6c2d88403134614c402f845f009a1a5433a864b0d3226441aa429b899e080402f845f0e321c4c38a86730ca61a7c369865d051e261c2ae813f029a00c410981ba852b0a5414d8490809b0804267896b0a6a14c42c483cd00960a9429e86f502fa0d141a883b70b62100c34788790bfe04fc02643b78e1a1c6438988670ce61a0c2e7828f05c624dc09f872e86fb08042c482890cd219ac3368867108219442e685b30a5a154427d850306fa0ebe11687ba871b25bc17a805f04d60d2e2f5822d06271d643c585a90553021c18f818f0dbe02ac189827700b229f20cec4cf0b121c6438982a90c1a1b4c0ca8987044a067405e86450c9228cc033804501bd0aa626785890e321c4c38a86530d3e1b4c32e89970376261c2ae80450696186420982a9146617ec1b8838c841702c450040dd8a0608042c485b30e3219cc14889a50e261b4c34f865304de09b42678987120600c40dd8035041500c601880dd01b61b2c1a5438381fa0c4c089437d89ae26043a34379846a1d420f5c1eb0a3d0dd602581ba86a705344d280450cda18bc328850501bd07ae3b881eb128d0d2e022804b0fdd06b624885b1035a0df41c080e6866b25b442c897883d708d411681eb0f79003e00789b5121e063c3598329862629f402c85a904ed0c4e210843104ed07ae100858909921d4417a878b0eb20c4c12585eb001e0c7c0bd819103d61eea18fc7591382271c48743138eb2080454f81830bd61eec00781cd0156271a188c63301c10abe0a282ae85ff273445d885e85eb093c42f820f908606d20cdc329033503e61358249041d031e06380f9013904ce20f8132848b0db41df824485bb1e8c140c18f030a1b92122c589082e26dc0da420d8da22af20dec5890b661c4c36988d3103d06d62c4824f10a906ce1b683bf05e906362d788d28313100c2da41838a66130453841318262062c0c1818d067504c63b9818f030a199a086c14d0c3102fe0c4849e80f703f4501809c80bf000c02ec7b9045a2062026c0a3017e05c2001c07b036a0834415800301ea09843e3805f0edd000e02685c504fe01ec0da800310561e1c3b787a303a606f42fb404d841a01ec0da805f00370d2c4154003836a01ec415806d04fe0ddc001807b026206d41068ab9105605443a683cb02f6088404f805d00360ff41ff8409009a2a340ae810d036619a433688670c5e23b43ed85610626209a0d9c17b10b607dc10087a31562209a026c003026206d4106817b0442027c0d9801b879601740a8874d009a0b7400d80e70d46216c315862d0c5e080443388350d8a15cc552838708d6119414a86cb05fe1e8c4138aaf054a208c52d881e841b18440dac60b12de01ec10680f50bd6017c0da420d800605ec110896f048a17ac02f820d045a04c404f83cb00ba1cc43d583690402216c334801b10ce0ffc2048312848b167c106c22d00f61f0a0dbc87b141d06d6345850e826309ac3e3807b026214fa0d9c40d00f106c636486b4826309ac2f5822d0b3e1f0a07ac2590f4901ee2c4800302f62b44098807b02962124123824b01e9054e3e5876e829f08a43c3407b800605ec568813100f6091c127826b01eb03d4110407b84de09b409887c10ff208a403d878682630f2c0a8840b0b1205ec119822d0262052c4248a41048e092c19a84430bd6088404f8365009a0174073801b0c5618b4317885b10ce20d418f86c5040217344d0838708d613bc24783110a1504c60bd826d04de1e9c3d8877500f6091c12782210f161d640558087138d01ee1e581510816162403d85b50e321c4c339860d0d3e269452987cf0362001407240f58f8e01e63d181310edd01361e5805d0362006c42d40038b8a09fc1bb80030501001601989768007171413f8377048a171413f83770006013400283cb04d61f1c2058589046608b43ba80790d821b34361860d106a21043e785b5048e093c3c58759010e03d40a787dd017a027c1108a79158103d620585890b6a1e2c12785b10f621eac398826f04da09ac30c863701ea0fd40a989a30e0d054e3d887ab0e620544135826f04da1efc106815280f308b41198775079605442058a3708d611143db81b5036601e453f80730f5d01e603c878a8367171413f854f069a048c2fa81b280f31ec43d5873107960544137826d00f106d61e58151045a1ec43d5873104661dd4137826d03fe08043c58079836e054c3df404d8b8a09fc1bb82450b8a09fc1bb8005000608cc1e581510816290422483351092092c5618589045a1dd439887ab00f2013436086cd0d86219c33988410b9a216c2d8852d03ee07fc10081f909f61efc106856700eb13843dd404d879605442058a41088a1edc3d587310b1201343df8743069201d40d9c7af115e1eea026c78b0f561cc42a7804d02a71eec270884e80f308b40a8840b15861e2c3d587311092092c1e58a4108920cd42fa85930a9e213c3dd804d0d9a19cc42d81ff00f101361e581510816) (q (ReplayFast.packedGroup 6 0x16341168823105615f42b88ad106ee080417a876f077e1f1c135824b05121e8c334866b04ba197c420823d0476242c2da80ed038213ec3c483fd0322015c4cf84a311ee013a1dfc22d0a9e0134568882b05ea1dbc2e287d50f4601e41db8281121d0ede0658a78871b101420a8aca82830f0c0a0438387aa0fda0a0c58f02810df61e28a42866710042234263899212ba12dc25b070504ce2f6813283a7098c0e9429584d6273a141c58b157506ce2c881b2806f00dc19941f18b2222320d2c255112d015e12e8056816302c44f1402b864e00aa0cdc1f10349060e26c82d2829300ec066806e81bb0524148404d809a003c16f404d801e20ac0078827001e1e1c0cd818301ba01320cec96501c9037617a820101a61624007827f10461dbc06e819d0cd219ac336866f10ce2104341865d0b9a1e8c101819104ba092c11085b30f9613ec2a98551133e128c11b87eb054206841e688b8833b0a24125820281bb0bd41358202809b08042c4800f00be117c3ed874d0ff2207c3c484cf01ba013414a40dd85ea1dbc3fc874d0fb608042c4826504d609b413780dd0f8e1f0414180790b521e8c0ce85a70b621cd41fe805914fa2b1a198c24b049e080a0c1c00f0306066c415800f104e003c3c3800f05ea06b4101422b8b12269451885b484071e8c3e38079039906b61258a9e8307066c0c1800f1055060e0078183104d069e2c484130a1216c20c1c4a71036060c007881f001e1e1c28184850a6616241008a510aae069c14186f10dfa1bcc36d860d0da221040d6893e8337066c00787c08337003c115875283071624007881f006b14cc53882010069059624f872b0a521454006410d827e043201ac4c10a66140c2d98a4f03061554386820303fa0cc436d8867127e173401a81650335003e119800f0ee10c36462886511fd003e02f800f0bd20c34465800f00be17a418683e511f225bc069802f1036167c2f5826b06fa091c124833b0866170c2cd859d09f61f441008a2b0f3e0cd43a5851700261aca1bec05f0bd20f9447c822d0f7e2a7c3de430d92de017c007830d041717141bb83450616082c431430b8bd20c2a1a2c5e9048e0e342cf871d0866166c2e1859d0a4a1d12105c3770b8a17a4105837d0b3e17ac19583450866166c2e1859d0a4a1e54009800d002a080446a86b2871b149c0c883350946166c2ce8aa086fb098412c85eb06560d163b68a9f0ed50c364b7805f001e0d141be883d0bd21e442cd859d066a004c006830c86fb017c00783af0a9e0df41bd82a5079a17a405389cd06aa18b4290883511b2170a1bec25f06ab08b43c5434590c625bc00782ff00bd0cee123871d066a166c2ce86b0866b10bc29585c28657273445d896685ff17a411687bf05fe091c2cf85eb04921d643c584331506170c2ce852b12910ca62cf87a685ff17a417f8759086609844a5430b89c2146439c822d0e5a153424f420b841621f2106c72d07b621f2007c51f001e1dc2017c3e513c6229a007c02f12de083400742e98bfe17f432b823f03c2264a0b6c6890e4e0b8c1d285ce82d319cc32989a51356186430d816902da06e2106c4db00be17bc1168a291476165c1dd820d0496093c18985ea841b0ddc39687bb041a13443d7420d80be083416987af054a272c157858900be1ec439887ab062617ac162886712ba1732154c17f0bfd08363d387b10e621ebc00f8312801f017c01785ef13e200bc007822d03d71384427878a831b19cc3068653134a265430c87491469003e4b7822d00be083400787bb00be0f6c1678453055e07ac12585eb031a1d620f5c2cf0f5e1ef402f83db08a60abc3ac87b10e621eac0c683290bd50636154878a801f1eec157805f098607ac12585eb001e1ebc1e6804b031a1eda007c76b001e1e7a0f5c7af0f6e1ef42c482a500960f041b682c90f621eac3c58aa905c607ac490867f0d121a042f588670ce61a3430f8a730615083616787a70f761ef43d887310f5e130c1e6804b0f1607ac1ed845305d20aa43ac41eb8f5e0a9424285890f6e07ac12282c9010e0b8c18f820d0d010636152858906da0b241718681106a1b440c64329879a0a944e584c50b120ca4162c04b0cd219fc38689a512ea26ac17385b514ba0b12194c8670623173c21f83b0861726943a442e9849e007e1e6801e852705140538311036907ae3dd87af0f6e1d641528244821f04fc4ce4063932a263a017c02f0a3d00fe3a388df096d00be0178946803f051420b801f139900be0178770807b1dcc1b2890e805f08040178331066e25b419a8723097e133c32e87f50ab21e4c27d884c805f25bc17a820103d6129c1c6837d048e092c2f5822d0526135c01f84fb093a1d1c05f8191005e087c19d87570b5203f401e828f0276043c089832b0b4e1d1201ec2f5007900fe1bb85c500be135c17a82010b12117c01e828f027604fc0a6878b032207343a384a1013e14a428a82a1005a013c49e83e5113a0ba401f80630b620ff423d843f0b9e1c7c41a88830615018e2c4870d0e26219c34f85cd0b9e117444185350e82018a01ec4d70b1217141bb86690cd6219c41a85cd0a5a00f43c58191039a1d1c250809f0a521454150802d1106013c44e830b8eca279c04389c106150a6e38c87130e2a194c34f865d037600c42ae429592d60a3c29a813f029a) (ReplayFast.packedGroup 6 0xb8a01ec51f075e0b34568804904961f1c04280d3049e091c13f82330eaa0d9401e813101fa2ad404e83e10e02280a042c04904961f1c1278247059a2b44116808507ae1d6405b819a86532204536431f84021cdc46e885a840f0c940c281c903a90216169824f048e034c19b83490eb20ca43d7844502a2214405b80d304fe0f1c18f82070f161ef43df8087031e136c45986df010a01ea194c24710a202dc13f879b010e063c04a86f6863f1eac268831f0e620ca43dc4349848e09fc3cc8765010e299405b80950d790cde1278312840f13442818201069a081a194c04b078a11140a8858f098a0b2442e85370a76098c1a1834f01d6288443c80c306f903ae48b840101d5098e23486c705c9050e16484c50402098c0a188fc83372ad44284049845a15a4431804915a20b34069822d066e0f5c00482cf06920e34194819a86e7054448c891d142d066e0d487bf0eb2136c05b878b077a0e6455a825d0a222964015819b03a90ca602585870f621eac39887b9079e0ca43b1434987ae02c41a480fb0f7d0cde2e282d310260cdc1b9838502f61edc3dc87590f16111405b890f0f4e24621c6c4cd0f710e1617f87bd0f7e136c0d487590f16286c4ec4373866e0f841a4ca2f0eb10cde07d87bf0f7a048c18c85870f6e0a643dc4329923a0c4217fc5870a0627b44aa85b2853311143b1412387c2048a07dc5870a0603ec42f404995a20b3406984a7059e08b400480490f5d00261eb800880932b442c387b10f560a643db87310eb2012405b87b907c221d214cc2ff0b1a1edc398829885ff1ec43d5873105fe1eda188c1450b0e285c48680e503fe18b442083110b650a6616483c702fa05fc2c38145065216cc52e81dd091e142434782990cb617fc06083ac86531c3438c86db0ce625340f840498b1a01242228918863f0cdc3f8885d0fe50c661e783c71015018e2c380630b6a0a8438c83990c1a28b2188ca5d03ba1424510430387e20dcc1d342ff85920f1c02584c5090a051447881f903fe0bfc2038419060618ac32680a501ca06e40cb87488607163436d8867095214dc49b8a210b9d0bfe0a283c70096161c03185b5054e1c3438c86db0ce618340f8897d01ca065c4b042cd846609c40e289690a3e15ec2b88ad1045a1eec3ba87af0f720f3415289070816152c1c2824b0f161d6435087c7106e021c406817b063d09c60f485c504b707140fdc5ef045a249c40983db0e1507a64b481d98042251a0e2c00f12d107062e28809004220a20d1c41d151d03760ff80dc83070aec1ca41798b5200520a1c5330db61b7437887210aae156c13884ff0a0e0d4449b414183fe1952091c5ef0e1501261e1804881af17bc439404984da132c164885d009214dc207814080930b2442e83330a6e288402488dd144502ee12f828104410256380807a80c7161c2628485092e1b542da405780be0084413804d80da04ca020c5cd0b9e113c18184f509e60dac11d836d0b0900b612d8280804f047c04a80048043009c3e080210ad1009e116814f004300845688201035201342e2802700be15c42bc858d124e204c3d587310f621f043dc8151079600b43a1885b0f5e19ac336866f0ce2137c55183dd05a220d4368862f0ca2197436487bb04a20d2433084cf03d219d432280410922125c0be848c8083133c15082f905e601041a081fb00c500b602680210651009e0108ad1009a153c2e28027124e204c3e089ef09be0bfc3d7402780422b440d480d304fe003c11b402184020134568854f0b8a09fc11680570ae215ec0918021103217dc42d866b106a25043b781d30f45008611680570b1a208c2e287d515a201342d680d306ee167c0108433151a1e8c3a7838f034609843d4847508e2071c14082210f9607140bc402180ae1714568804d045a1f542c688230246167c3e3857d035216b406983770ede235c124832b0cd21fac32f82d107b2271411d81c10f46097c3d48281044202ec0168027004207542df8010804311dc01040578246017c1168ad1040201342d680d306ee1d3c1df805701ae050c3b7826108662a3409d838f051e068c334866d10ce18bc32885cd0a5a05c43f588c70e7e1f620b8c2d1097905961e6804b02c9050e1168123077e015c06b87c700be2b4446b832b0cd21fac43382d107b20c4206bc7c7094e1f6c3a7874d00be117c5688201009a16b4069837710220f041b681430ede10cc546813b071e0a3c0ec81a30cd219ac33681e310ce18bc32885cf0b9a1134296853102e2035c25e8183096d035e41a87db0e9a0ddc556881f059a133c30f80d714661914031417187822484072804b008a00da0a1cad1078208040a288d70492029c0b886690cd619b406188670c7e20d431785cf0b9a050c225838d12e20e1c18c810a877f048c02f822d15a2080402685ad01a60ddc41180570f8e177c46a8727049219cc3b7828f086604ec54641659336018c323810e824709ac3e380578b3e013602b87c10ad2015c2a7804d0f82171449387c30402048c3d387c704961e2c144866b1082242c31a84fb14721eea091cad10a9e013402b87c305ea1f0413f85c51026249c09183130bea1ee43d687430f5d048e0d487c10b8a204c493854f06ee16a409187bb09ae22743c5819102c9048e56882f50402048c18987b880af08b40a7854f009a))))) (q (q (q (ReplayFast.packedGroup 6 0x92c04b814b0d46285c1cf86690cd619b432f8867108218bc51285b30b6a27dc31385090802024c12188ab018901e601e882b103e000440c87870fd6161c05a80c902961dbc03c8ad10b0e052c3b787a30ff21d343ed89530d46201c336862f13ee027c1db828114c903261cf8ad10f0e1fe43a687db0192093c089c76f00f301e407ec3b7158d0326136826f04ca012c26883cf02a20324335866d108218bc32884f703fe266a064c26d04de012c1e781511446233427b86270e3218344fb80c901c902d601e8ad11056207c00088190f461fac1e7858701a6171440887d507da0a6402f876f100e019e4428087086e016405a8066800300f43e08229000102161b685870cd219ac32f8867106a187c2e785cd1106113405180a905d1000601e8787007a00043e3826b103e20ac56887a30fd6092c2c385c5010a201c056828b0cd621042da83fd012e0f4c1ca888105860c1c18485aa812f1fe43a68ad10b8a20443ea8096815b04ec0a2876f04ba10b405b81eb0231025e1e3804b049609ac2c3828b142e19a433588671082173c52e85b507e20e8430f81ce810b00f400087c704d6207c4158ad10f461fac02584d10496117c2c387f90e9a1f6c1e6832b054a1dbc4e5825d058a197c4338085015a0e7c04b813b027e053407e857d0af608f44e480ed0f020ff4089809f13a903f62e785cd06d61ae435d867b0c3a0a5c29c82450c01025e125828b142e19ac3c088410d1a08f40d38a5d012e085441840ad95a200f43f583cd1056092c3fc84d1054a161c3a687db13960b144338377009609ac06985c510221f541f5836d0b9e17344e4843f089a0ff420980ad027611ec1a082e70d121a0433986d1108226ac1fd822a815b092c135828b142e19cc0b64085879a0a944e5804b09a216340de8a730b9e142428086750d6e04341458a170ce605b4092836a800300f43e082290001019e37280ad14f90006000803d0fd61e1c415874f00ce201c1e987a304aa169c0d183950652220401582070585019e18187f90e9a2b4400f80ea800300f4568878701a609fc11b803d0fd620ac40f80fd100e048c0008ad1005a0c0c145871b102217143ea85cf0896173456883c7009613442c387db0516285c17f866b0ce60e94420816d048a29742d9848f1531000640f85870ff21d343ed8ad106060004334870d134a29742d985090b4e019c5104001810a0c0c17f8ad110220f1c2e287d5009613440f18001028502160168ad08003219c1818ad10b0e1f6c000866b0cda21043178a5d0b66039428483a50b4e079c033c1dd01090006433830304da09bc56882390b0e1fe43a687db134a256403386ed0b4e021418880c1074a0e8c0b485cb0002113c10c86f8810b1e8c3b78079010905a6136826f00ce1bb4433858701821d241d283a30912172c31c844f02d21c6452e42ff95a203ec17f876f02f60c6612b885082870c0c56888110b8a1f5422f87f90e9a1f6c01681428607093c075414384da09bc13283c7009613442c38245028619ac33688410c5e194434185b313360b9428183188287134402583c7048a26941488201028509162c382a30a120b8c4df85b2828709b4137858702e60b94340884114ba16d41818a20824700f43f5881f01fa201c5688811078e012c268845f10561fe43a687db02860b2409182450c5619a433f82e305ca0a8c01680e5051e030c0fc831983fe05ca122c03d10221fac415881f08be048c2e287d510ce173c22584850592134436d84a90a6e07c40cb87a301fa201c3fc874d15a200b40e7824f0ede01e42168ac714fa07ae015839a839f0f1c02584d10516285c33980c114c205b2016c7a3027605143b78079005a2992091c8110e9a1f6c0a18ad10b8a1f543fc826d04de099416483c700961344091862b0c9a19fc17182e5054605cc0ff814d133505ce30b8697067d048e13282c9090a078c36d81f1095206542e481cf044903f6408882b054a0914075c76f00f21e8c2d380858b521cd4487843100b229f4140403d8a3e08cc09180fd007a2b4406985c504fe02140b987c704d6092c11680eb147e0b3c43e85f514b61e6c0a886a30cda18bc3ba87af13ee012c04f839707fa0f3c381837282e7034c2e2822d02e628fc16784d70b4e16a415d8399043e12820b9c22d0b8a09fc16981eb09ae21f425a81730bea157c3a341eb8f7207ac263426386321f8c18c83c50fc1021609180fd007a2b441eb80850f8e08b4075c5c51026092c13587b9123211143db4085845a02141eb85c510261ee407584451232091c12787590f1602dc47740eb87ae08b43db408587760f5c2e28813010a0b4c137826d0eea1ebc3d587310f6e1ee4025815101d61ef426b84b502e61d1c25084f90b520aea075c4450592132c075826310ba0d0c1a78a4a835b0f844f2846d13ad048e11980fd007a2b441a487c7045a1dd4125826b035a048c3df8201051219b433786510cba1ebc01fc20109ae012c269803f13d906b606b87bd035a1efa06bc3e101ad00fe0dd817b032a00fa1a4c0fd007a08b43c581cd017202bc36f86910b4e16a44a440fd81fa00f219bc969001e08b4166c9070f7103f64b4800f0b1a08b43de80fd14b61e2a0d8c8130337003c3da41318f6a03f601087be810b25b43f9872502a206c2024c3cf009618bc34189f710ee) (ReplayFast.packedGroup 6 0x285c334866d017a197c433862f0ca223b404f80a1044205ec14081b911ce02740ed81ff01da001411e857d03a1013e0038049007e000400187eb0b5a2b4406985c5100e0fbc010805f104e15e42bd858d10461f04027881f0a32262454d88eb060e0c8c0c981c70b3e0cf4008404f8f0e20641e7815109a20a9416d860d118e027c11082bd05b900fe0008003000e012409988270042201c21583d300fe2b440038049000204cc4138021100e000c1e98a2f0ede10ac1ca874f06521714436802b06120c942cf87c704d6235c3348867118a208c3d1818503aa075c0bb81ef096e06fc275401f84d60232001c03f0f8e007c2e280070faa204400085ad009e20640018295100e015e3b78439016e2afa027c001003e001c0248133104e0084403842b0f46149c0c8822109460e4c03f4049800e01b4000401f803e011e00382de803f2b4400380471032034c1f680010b8a1f5400f8377102216b401f87c7052a1dbc21c80b7072d011e00085c5000e1f5400f842b008e17b407187a2808f00fc3e3826b0b8a001c3ea801f103e1fac3c384d115a2012c1698811104e13ac100830d1046011c14780ad0f45011e334866d10ce19442e684b9037500fe2cf8000803f001c0008057100d001e1198771008e007c000804907ae2b24568800701a6171413a804f0b3e08b451f82cf09ae224c3cd871d0d4619b433786510cba1ebc01f87be809f0f5c215807e8093007c00085c5009214640b0822d04be086c3a38927001e1e5a024cad10002007c02480070b8a013c0ec88050ffe0804269834d063e054410282c70a6628044014049841625a200fc77101660004024804715a2034c2e280c907ae1c44116801e819301240008ad10b3e1f1c43189690a9e0cac116836904c21d62059c001008e01241ed85e70b8a07ec06480b280932b4402380070002035c2cf87c713e603bc43183d704ea1d9c02580f9102e1db41e7824912fe285c33680bd105e012207cc0d30b8a03dc18f822d058e28fa077c9f3009e03bc0ec880481df012c010820110021cf43e687ff10b605441e7834d0f1a19bc47389fd040a0a8c247865d0892110c44d897081af011c00083db0bd208b409880c990de21b42158395043a21c2027c7df00421fa2023c00700022b44023859f0f8e013c3b8407f8b3616740c1404f809e01fc0b0822d048e09843b3828b0cd2219c410407f81de013e2e2804f01ae0c2a027c20b05a6171403f822d0192144c3d785c51026012c3df87590402051407c87e7009d01fe16985c500fe28041a28a9f100503be16985c5045a144c26387b8808f001c0008ad10b3e011c3e3408d94922542023c863008e023407781030a9e0404130837a820708b40818759052a1ee2081c5e70f32038c21a8423154d03be046826301de1df43c2877f088a25440a881b681df0234023804b13e603bc0808261045a040c0bd810511ce05443dc410584020da2081c0b704c20882077c76701de0a3c3348867045a2082077c20114ee203c14a876c81c7097c451408d808e0324116859f0eea012c3ac8145011a17a4071828b11ae0cea071c42b07c219b431780e7013e0e5a064c3e1145d02361e387b6809f10ac1f085e9051e19a433688670c5e173c073843f013e11f423c85f9063a023419c404781a60324027826307ce1714023871108760712023c1c100fe003c3bd87fd008e1ffa064c5c50fda003c3ef40b3801e1e5c2f4825f066a166c0aa407f8382003c402404f8b8a096c0e081c4808f11140a889fc807b171411681b0803f0b3c51f4007808e000601e87c10452000401e8787003e1f1c02780070f4602cc1cf803d1056092c13587eb15a2012c3fc874d0fb6051446b86690cd619b4338865f10ce21043178683019215c42bb85cf0b9a08f411d843f01e203bc07981e109ea038c1dd83cf07660dac05e86b70d76037c33a861d02060d1c0ff807e81c7051450b80e7000a0314082810303fe01fc31285b7062a19d2064cad1028a000401e882b0fd61d3c0a585b30b6a206427d83fd07a60e541948397054202fc04f84bf01be02f41da83b3058e0b3c21f82e114b617442a98826800f013c01e882b003e1f1c3f587870002171440887d50f46001c059c5750edd001e3d18ad1078e092c135804b0ff21d343ed814511ae285c334866b0cda02f4060865f10ce210431786510b9e173405280e70896027c0598577047a08ec07681e109ea0274003816302ce05ac37289ed03720afc41384bf094902ce2d985b5063613bc0828695047e08f40b78604809f00f4415801f0f8e092c1358ad10f0e00043f5880700420cac42488270ede206406487a30a3a1d3c0c8825d04421f2c05980bf0566128c0278327063a230c231856308b2055c23f40c9807a007c3e38ad10f0e1fac415880706561dbc0108827079a1624025800110221e8c28e836d0f0e1fac0c8825d14b6088441181f5013e0b2425182a10d3a0e2a00fc01f000200f405ac7a3039a02e405785a70dca1a440bc401f807a00044038021104e007c40c80030b1a208c52d87a2803f00f43f58ad1100e20ac11c878700021fe43a68303003e080a04bc60d0ca61414071407988060dbc49c4001807a1f04114803d15a2034c13f8237007a1fac56887870096000440c83cf02a220ac40f85870ff21f6c03c87c704d6)) (q (ReplayFast.packedGroup 6 0x1f1c3b1870f0ede1f2c07e4011800e201c40f882b00221f04013800107b20e7c00388070042209c1b1881f004a208c0a78ad10b1a0abc242845f000e16243fc874d0fb6000416c84c501d61f1c125802f0cd219ac36d86d11082079414181a70b6a2974201868f0cf617fc1658904805f092c262848515a226944d5828912ea00f43868a5d005d00f600082d9000e1d343fc86070cfa0b2c35f824b0b1a197c36d88670c4212b42e78537032e0dac0a083f3047d009e00083d9073e001c4038021104e0d8c40f826b04da1f1c3e080251046053c242858d000e0c0c3fc874d00020b6456884c501d605140da80a7082e1c3438c86db0ce6183432089a5052225f4083867b004e0b2c06f81af0959009616889c509ba29a417982fb0dca0ad40124011800e20ac0088037800e1f02008c007029e0044003845f15a20abc07587c70496171400387d515a20abc408858900421d343ed803d006e19a4335866d10ce210432885cf0b9a069c2d98a5d08960214307848b091e077a01bc5c5000e1f54408858900421fe43a687db00020b6456889a513560a2c4ba86070c0600dc35f86ef0082069c52e822a80830f04386871303c6219c34f89210082030406a82150bfe0aac441403d800e17143ea8ad1055e1dbc3d1825d10220db41e087f90e9a1f6c00082d9090a00f44d289ab12ea181c30c804f0806104c34a8a5d0a6e295a027c58912721bfc10a8a32807b1214262836d07821624334866b0ce6219c420868d03ca0b6c2e781a714ba112c27e402f800e1fe43a687db15a2069c1154011800e20441b68ad1078209ac3e3830314de03aa003c233045a1dd45688011000e00f40008057005e08b406985c5147e0b443dc804f0f7e080442d8669159e1ef202bc001007a0f8c003822d0eea015c388804f00c62b443db87bf0402216c33488671141018e11680110f71015e01e8007000201b4000803d07c6001c13a8ad1045a00443b387b900ae1edc3df87bd088a256a027c01100022b4403980f6807b08b40008007007a04c4017c5e714090046003800115a2034c01781e907ca10ac2cd859d11020e5415882d4800f001c28f400f8b1a131424284ad032a06ac0d78225017a018a003c00f0002004456880d30b8a09fc1168007147e0224027824b049e1f1c00083dd0eb202dc4cc895f14aa10943c5808704ee1b7a044c2d107ba22bc15b849b0bea087c509404f801e08b40278011001e08b45688007016e29541fe87b902a2015c145866b108216d42c387ba80af00040398ad0809f1d643dd8587009e052c3dc404f80020604568400784fe1714000801107ba003c116800715a2034c027824f00ae1d64168888f076228344308139147a280a02bc5c5045a249c0cd404f95a20cdc007c00f0496093c1a5400f8002004456880d304e2003c26f82d1045a06b2007cad101a6000401f801104e2013c116800e809f0f742728a8b043e222a01ac9a510f100460038001007a0f8c008822d006a015c02780890f8500d6000803d07c600441168ad1000e034c14f87c3011200d4027408995a2092c12787c701a609fc3c58759016e0c6450d818f012a1b7a027c7c30f76161c56887b90e661edc0a883c5088a0a64387878b0eb20ff450d83288023000401e83e3009e004402bc8b5043e2a2a008c057045a004202bc22d0eea1f0c56880d3000200fc3df820100ae1e9c03fc2890cd6210448087ba80af2b443dd80fb0625013e56880d3000208b401f803d07c60a7c008800f006b139415b82f905e6022454580b9007100463e1824b049e0c4c3e3400f903600d43df400784660004027800f000e091c56880d30b8a09643e3826b00ae08b4351866910ce004451f82d1124e17343de85330f7e01b62f3889e802308b413f800715a2034c007826102ba096402785ad000200442e08a050261015e13f800715a2034c007826102ba09643e38001009e16b4123877f00ae1e3c2e0821d14aa2a3202bc4e709be2aac40a404f801e001c1238ad104b2097c3e3879b003e1e62007c51f0002013c1f1800f043a2a2a027c007048e0cdc568400f8a3e001c11680570b8a2b440008007001e034c51f821d05d60ff43dc87bb048e161c02785b50f4e27ac38c4057848e2b443dc804f0f8e007c3db404f84aa1e2a007cad1000e08b43e182470f6a0b3400740358b8a249c3dd87c30f7a161c01a400784e2000400385e913f6091c56880d30466096412f803f0f8e1e843cf8a9f0ee5001e1388001000e086c024c4e51115001e56880d3000200fc0038946808f0ab424b817d03861b9a003c0070f8e147c119826b048e011c0248201051219ac42089010f3a09743b440498eaa09743b9404795a2259c335884112020eba003c00704aa091c56880d3000200fc07a879d0f4203ec3b9822f0f1500fe119802e800f095c12a8756800708b43ac4001808e001c024803f10322b440a887eb00021e1c02780030b3e1f1c135805711ae19b431787a3136623b202bc3770b5a015a001c04f06ee001c3f58ad10f0e012c024803f1032054400085ad01a609fc40f84d10f46167c3e3826b00061dbc21c80b703a60e6c110859b0b7a00ac0bd8281046e046447380c702be07dc479400395a200040038003007e012440c81510f0e1fac02584d10f46167c3e3826b079e0e7c3fc824912ce) (q (ReplayFast.packedGroup 6 0xee201cc229004b00bc3e3826904ce092c2d085a30b121f044a487b10f561cc418780250f7205441e5840b0b6a1c6438b86730d920a4423581f7068201f430b869704661dd44de87bf06ae1e2c2f089530a461eec270856e804b16842d18949061e1cc43d587b104d2099c125858904ca117c1198775007a1edc1b683c111521d642188025027605340208039008e002c50f8878808f099c0878647050a0f041b688a904d2092c38c8045004602a406d818c808b1c64329858909fe277c481829b0a5e260c08e404187821dd42f1845f061e1cc43d880d30f7e05cc01f80b106be1ebc523847f00961ef421f84cb059218240d9402587821dd418787310f561ec42c48041007208040128291014602a4335866d108219440058a1f106221e4022899480830f043ba85e308be0c3c39887b10b12034c3df803f01620d7c3d78a4700961ef426582c9008216d42d984fb008e0a44336862f0d06231c1c082e2808f1cc43d587b103ee07fc2b7802700e9010602587190e2619cc34189a502e60b9201ec5e307b6115c4eb8a450bb612fc05884b30a5a1efc16782011196274c4ef40398eea12fc26989d10f5d00c610085890b661c6433982910e261a7c1e089030062025c054818c806f153c3fc874d0fb616b43c4850709fe23bc04f8023804601e443c402f800200b2001c0030edd00b62d288e280330064107829080330a4c0198417014e06d438c87130c1a190434f80e702160e1c03b80190241009e0058a5d10f2104c28485b6804b008c2c48201052219ac3368835108218bc0058a1f000e258a011c98511762692010c3c90e99007e008801b86aa1e8a008c8ef001f0ebc40f400b8b120622003c41305e10006005800f06ee16b400380010b8a09fc008876f0872007c3d181d30bee16f43d982b100b20d72008c01f000e2064005800f0002006c01080108037001c005800f0b5a00041ea8811052a006a010c4350f65007e003800b001e00041ef842b002322c43d9400f8002001c4038021104e003c26a800a801f00dc0078007100e0084413800b00022b4406985c504fe00443b782610266017c2c687d5104613744e282d10a8229a452f87cb004500460078007155a201c010882700022b440a280a70022206402f83cb081a15ec00f82f7071100460038011100d007e2e2858d0faa009441140118042209c026800a801f0eec0038807155a0084413800b00022b4406985c504fe007c12380110266017c1f4857b0b1a208c26e82d10a8229a400780270edd003e1238133103205444a0800f0f461a9421f85210ce62a0414786e501760a040fb819e803f001c556881f100e0084413800b00022b4406985c504fe004400f876f04c204cc02f83e90b1a208c26e82d10a8229a4013ca5f0f9604d4011c22100461b9200fc3bb000e0084413800b00022b440a280a7051619a4335866d106a18bc07380e1003e20644f0805e803f20d443380a707761fe43a687db05b217141ec813310221f542e6825906da24bc44180c10f8e0c5c20282ab09fa187c29c8749008a053a008c11b0015003e05389f880170044000800f056e001c4158331001620645688027003e1a8c334866b10ce210445088110ff60e641fe80af0b6e064c27d84a2804f0044007800710560cc4568800b103200042e283d510221f542228919003f0044007800704d602d43e3400f800e207c00387c1003e0044003882b0f46003c125824f0f8e019c3b7400f800e1e8c00f882b0b0e002c40c801115a21714007814b0d461dbc33480b714ca219c14088a1057a2042007c0070f46007c008882b0b0e2b44005881902a21fe43a6800105b2099413587c700ce1dbc11485a70822244401687870e1a1c6440880fb0db619cc413897d14a619ec0fb82cb004e003c0178383104500b61e28298803f004400383bb00162064415858700020f5440882990ede02dc56880d304fe1e8c12e8a650502007c12580950f8d007e003800b103220ac14c876f088a2b440a880d304fe1c3c00f83fd00f61f1a005c011000e00041ef800b056e1e8c0c88a7a8017001c3e08007103e053c003801100020f7c0058a2f0edd002e003882b002200f400587c7049600b42c3800107be117c1bb87f90e9a1f6c16c8ad1028a259c334866b0cda197c43386d1108218bc01c85b503ba29741fe84190d1e0c1433c86870cb2013c2c68485098a29cc02085cf008e07fc49b83d10149013e29688270e9e208c4d483288083001c415858704962b444b3866b108216d420c87db0ff229740ee83050cb21a3c33c866d0ca21b4433488670cbe00441bb874d00020b6424284c514e6265c02340398b8a17342e8858d0faa10fc4988822805b080435389008017004400387a3007a20ac2c3800107be2b44069827f06060954075802d0452040414587870cd603ec42088270b6a16cc1b183fd09f600bc0d2800b030a072410881d50072224402d856305f900f600083df000e09ac3e385a7034616a41ca82b10e6900be3a78328804f06942d485230e69004600388070022001c01088270002138c42787a28023001c403882b15a2004440c805f004e00bc3e3824b120d00be00385c50faa1f045688589120e052c0894027800e017c2c688230f820004010882709ba17143ea82d114d22b4440c840b079605442c4826b0b8e) (ReplayFast.packedGroup 6 0xe628a849e804b0aec2514009913e0f5c439870b059e0022003c007004900de0ba805500dd00d6127824b0eb5001e00088e5000d00c611982de800f001c415822d0f86001e003824b004f16943e340258002238a011c0010f89001e0008007105a08b400080070f8900664ca81bb03321d22008c5030b75002e47287c2800f00e4008851f0032001c0a2800a8023000400388e5028a0064415800b841e0a2a003c00111ca004411687c3002208b43ac8037004600d40d48001002200641bb85e3004a1efc16b86690cd6078c4208007120200f43dd4007800e002c3d887ab0b12287c30086bb08be0f041b6839f124a1ef448087bb13861ebc16481b3075a04941ac40258bc60f04069854f007e1ccc3d7804b004a168c2d089490062175c02185230f1500960588a470f7a0b241cf8925087e115450586ad004e2aa431189490f7614340124023804600de00c88490f71008e008803700461eda01ec9c30419008e008803506ee06a4011803d00321efc100807e80831ddc171403d8bc6270c10682ce806f02c401187b6806b0044116856900232b34008402f908e16ca008c82b0f821dbc0a78019007a00d42d280110bca1d3c2c4802f04f609e448d838f00820d9c22a85d9006e19ac42085b30b6a13ec1fe80830ad500de14481f7008a24a43d140118b1200644138201051219ac41a88410b66240427d87890f460644008809f131a220a017c5a30e9e16242d08735005e0d7c2ea8045051219ac42085b309f600dc3d1403d8032212440c40358f821dbc0a7874f0b120064000845f006a22f42f28201051219ac42085a50f8e16cc2da878907fa1e8c477809f0f9602ac2d1803d04f609e448d80ff071e21a201ec58900320804144866b108216cc27d87a30322128c15080bf097e001c3ed87f9001619b431788350cd2197c1a98047079a1fac01e8a96808f162400c8047071603842c18371027e13c201ac81108ae1dbc0a7874f006a09e448d838f0082209c10082890cd621042d985b509f61e241fe87a3032211fc02a808f03ad011e2c48019008e085c10a804d0cd621040058007143e0c1430087810cb218a411f806501890136144897503fa0012023c019047a1e0408f807901aa0132020c74f071e20fc02084210b421cd201ac76f1022115c2d2874f006a176c2d1814f0b42153c1008735051210c4335866d108219442d9804709f61e2406680cb01361e8c0c9805911860b0408a404380860d7c096856a809b162400c828b0cd219ac336865f108218bc00585b30b6a0c6c278824301460382021c431131500f60c8887e807723942ee4019803200e600088e4803300642ee40358b42168c41388110ede00d439a40198002006447140378bca116c2ea82090ad500d62f284570bb600bc2a2803b007900c62c480d312921ccc3df803f01621ebc52383cd00961ef401187b7124a009c0d9843f005e1d640538417139a215c497402f86be10c4029402785921ab455486230f76146c012c4e113b5008e1ed8a44803300bc3e380250072008c00c822d103226f43c34019804a08b40118039005e1f1c1348267049616842d185890fb61d343fc873510321e1c18781510796102c2da87190e261c5c339860d0d3e1b2452989a504a21f3c23581270c2e1e8c00c85ff0d2e1dbc0b1835704ba054c4a98010804700941168265005e1f1c1338269004a00e401a802708be092c2d085a30fb61d343fc873510221e1c18783c1006e00c401184cf09a6208c40f87eb00a22a4c3d14027845a117c000893b0f8e092c2d085a301a61f6c3a687f90e6a20443c38827117a0db41e0835f11521dbc2188053087e116c2ea8043044a02f404d894f008a013435786a90ce621044d28291004e04ec40f81110f460644196404d86da0eac1d48a4d058e2842022c1f70ad6148c3d1404388b620441b687c7078222a43b785a30b421cd41258589032a22fc0218045009e16ca022c5a30b421cd4408836d078222a43b7843106be092c1bb80d30e3219cc148813b09060fac022804d0ad901164118a4d0089014e2ed847f0a920e3a027c4fb0b46168439a835f08b617542b5804d84121e8a022c35f10220f041bb80d30e1a1c640f186730ca60a4409d847f090610fc1f583ab0396036440f84c50375010e0fb87a30a46097433b40358072009401787c704d2099c12585a10b46099422b822d0fb61d343fc87350f0e010c1878201006a011c02682230089013617a876f0862080418787f90e9a1f6c2c483bb079a0ec43f5835b05a211ec411813b09920a443358841001616d450f837f06a621e2022c02f0f8e092c1338269004a08b43ed874d0ff200e43c382650086168c2d08735061e00d417a876f0862080422b845f0b1200dc2d987190e2a19cc306865d052204ec01180450a5a174c4678558808b208c10087f90e9a05c43eb81650fd5008e133824b040216242d987190ce60a440878647021a0bd413484c9053601140cb8a33004500de17a876f0f46097401b404788ae08941d9819507b21fac2698374806b16243278651108219b40058a1f0069010e22b845f000224ec12585a10b461d343fc8735104e1e1c45e830f0bb615142a4803d017a052403886170c2601043b78145014e26c420b87190c1a190406f810b0086014a020c38f086220fa01ec4571266)))) (q (q (ReplayFast.packedGroup 6 0x8b405b85a5003d00d611a85a30b3200d404d814104a61694116803d016e007a01ac5a1152e00ce009800d0085005e3e38235002e02ac119803d0eb2009e0138759030e1f0c06e812312e61cc43d587b70ea21eec3d783c5010a13142c382c9048a0ccc01940278cd621043dd87c30b0e244200bc235002d007e3e1803500f5005e3e1807b0079002e1168019001616b400f8049002e04d404b839100fd005e00f8039002e1da421284370b422a4200bc00b003208d43a8803d002e26ec01340178072006400f800b0b5a0124023876d084a10dc2d080168073002c2d68019003e012411a8751007a0544023808d07fa093c01c87bf0023161c1008010803f007c01340398fca015c40e40238b0e125a00fc2350072002c00c801f004604d405183d700821d4201cc01f0016006409f8235004700e43a88023008100e603a80391439010601885ad007a093c080812500f60b4c0444023807a093c0808009008a029c03d401f803e052c3ac401f86f2008c005803d01460f5c16980890082010c057802700321d643df813d1376007a020c0b900b60104110402387c6028a005c0010015006601180b104620194123813b027a08d404f80b3045a251401e8019010e01fc03d87c2808304f43ac401980ca04f4116875900ca04ec11687c3004602c404f8233046a08c40328247027a08744a2803d0b8a02cc2cb84bf0b4608b405a80510ea21cc43d587bb00f605142c3854f01561ebc042801905420e742d0811a80330b241e384850b220b8c02089570cfe1a04060817d02fe006436d86d10bf6018425486e907f6114205ac0b30b42299a04fc231128a08d407f811e80cb008c2e288e5045a1f0c0118027004608d4093803d0162055c08f8153016608b41258065010e01fc03dc7510eb21efc07d87ba80cb049c1258065004608cc11a803d0162055c08f80b30b2e12fc0a9822d0ea21d643d58145013e0804146866b0cda210431786510d0624043dd88c90f5e02141e3807b142a24344ca80a506a2044204fc127046a08b401180b10466055c08f80b302a601943a88759028a165c25f87bf09c202ac3d78085078e0b2404a8221013e039c2d086310236188c47d8394812b087c55a407781860a8c08a40658046055c08f807700a308b403280b10166165c3db80b501920bbc176805d0766014404a406580ca04843db40778046169401180b102ae047c0598597046a08b411887b7016a01dc06485a30bb616841d9813704fa033c0f981ed015e051c0094157846205564b780071289008e1168023024d054e05f80b701660e5a08ec22d1181006e08e801a829f225400d4037806e006a01cc03900350536477801a8297286c00d41498d22006a0a3c2730035026604c801a80b3016400d41438a22006a0a0c523003504fe0c2801a827b097400d413b84be006a09cc361003504d60c8801a813714a400d40498092006a02dc18f0035015e1e7815100b50126093809b0bc216942f5803d12de251c28f815107fa092c4dd80570ce21b24443884b00920eba093c2311289026e118818b031e06140c88235045a087c2ca81350732026c38085eb128a049c53a413587320c8c1fc80f4824f1d44092c0010eea1f0c3e287bb137602ac3df405b8402016a042c4b10ee900ce019810e80f707e40cc812712e500ce0a883cf009613442808a5d0e321c4c30686d313ee03944d78a85130e024c15380330033012c265817d02fe044400c81990249006606085ff0186040c0fc801880db01ec042806c826710440a34063857202e41cc40558736094c1908220808f018c023805480db0b4c03641318b0208f2090c0df024103a605680d501d104b606a8564825705fc3e940b5819202d41d8412790760132092c91303e1048e13489e8824303241d8411f8f6a08b4403411d813215aa083c0f10142041a08dc0c501c2252207cc0f90425006607c8018822b03e40b9400581f20012089c0f90481044607c8748821f03e443c410d81f21a52085c0f90c0d041607c8618820703e430140ff845a001c3a840a78b42029a07ec0c7018a03aa07cc7f9045a1ec202fc24900bd03de22f815e81eb117c21e40ef88be0fb202ec48100b903ae23c805c81d3120c02e40e382ae0172070c41d00b9037e1e9805c81b711bc02e40d988e6017206bc36700b903561b1805c81a3116c02e40cd88aa0172064c45700b9031e1af805c818b10a402e40bf885a017205ec15900b902ee2f8805c816b0f6c02e40b387c20172058c5e300b902b61ef805c8157178444f4047811a011c2cb407d88d6119403e844081530d0c207846a814f168c15d405f84d204f4145404f80be013a01bc05f006d028e02f83288137017c14e409980be0822037c05f00dd025e03a84a0806700cc429409587c60e62021c0430dbd023e2538a4c80ab1aac02a408d93f60152044ca4700a9021e3fb8054810b26a402a408391ea015203fc87d00a901ee0d0805480f3151c02a40778966015203ac4d700a901ce25384e880e3137402a406d897a0152033c54500a9019625382ce80c7136c02a405f8e6608b43a7405b90d6236a02bc20114a501563de822d1045014e4a287c880a303a404c892c809f0ae41588942809b132c1ba404787ae0b4a022c3d70729010e11686e4807f04ac06840098bc2002201ec60b0601) (ReplayFast.packedGroup 5 0x6c296807b00f2004c3f580ad01fa015c075401b810a01fc03780d70056016400d4017801201cc4138041102200a40a280150a5a01ec00b86e30c1a194c00f87eb006702b401b80fd006500de02c805b0091007e02583c7033a013200bc08f1022209c039801309561fac0ca80ad01aa089400b80af129e00fc043805c802f02b401b800b009e03141ce4015811201d4035808700ca0054005400d80aa01cc00488270082011c033807100da005c006807f010a0264022806e801b0154004808900d6007c0064073823a22f200cc5030b0e00243a9828d0cd6210400c802d0f8d0156029811f000e2b42024c0e901aa04bc0498059010200ac03d800b009e050419740418092037c07e803580d600ce03a800a8057025c09c800a8037022403a806b00fe006a00fc08700b2026403280728037006c0a0800a8003247c55c88e50066010408f8001003e00940018397005602b406c808d0116015401a4041801e00cc08f801f00a600940018009072e08841cd8753104e1e24056817b0542133c100849513ea1faa015c0250082007c1cd80ad005502c64ba8004806b01bc04c80348157121c24c4041804a007c1cb402b80560102053c80701462ae4019c009006600a2051c22700121f02038c0710259027e16483c705c5025e0a1801a80e702b406d856b0ade01cc03340938202056a001c13d000502360718002811702f400140898bb6238a043c0d111c5021613c88e280ff09ec471407b8a86238a033c06711c501e62ec88e280eb168c471406b8b42238a002c3cf000901a6004823680271644009406580122a52030c00905b900361cb8a7510720384006405b818a002a02cc0cd11c5015e070800a80a300243ed4005809623b407280930009012606488e2808f238c41385a315290116413806911c622f406b801b0ade01cc03340418232000a01ec2270f8100e600487eb09a2207a01bc0e1072d0006004854f0176000445e4035801215bc2b5807300f100ce00387c8804f0024000c0010f91009605b8002803f02fc0014019849a16ca00bc0af0172010a00ac0c70035004e26589fe8017005401940098462055408f8231128a000447080350b4616840048013043a002a009c1350049002e00c85990b46002409e8013048e1694005822d002d004e52a83d701ea0c8c1cc40098b4a1f1c2d08035046a168c2cc800b04fe0064004814d029e08b4110805b0086004c41c83d70f86092c00b843700b2046408b812901ee01ac0458036801316943e382350016006405c80af016e010c54b8233045a052401e801f001202ac3ac8249004d007e05782350172010c01e8a970292)) (q (ReplayFast.packedGroup 4 0x342dc85790afe03c40894005820a10442c384d1079e02a44768005014a028403e85fb0a02261a001cad100a6001c08f8025001e161c06980010012000c034822102f6018401687c71376004c01c84d10036142400b401b84961d343ed81510b0e190c484802f03f207fc38982690da6042c00d83fd081e10041cd810d054202aa00dc5871376005400cc30f0069004e007800113760184048817b00121d343ed8587001a142400987eb002f00541fe839b056200d200ac24b0e9a05442da87190e2e19cc364897512e62694085869b06ae11ac23383bb078a10fc0e388108027003c0bd8091001a1424280824b001205442c380d305b2012c04a88f101de07e40ff839f0196027407680130db21c6451385b5021e0ff41cd812304d20a8433480230cbe04c2009c1510ce61834058400d849605442c38643121200bc0fc81ff0e321c4c13481030ca61b4c4c384930bfe121407c812a8003003401e8000801b08c4000c031123e00ec0008053049e003c55c801900e600040298ab9005205140108055001e00243e08827008220440068485002a14b403d8033098a1fac00b801303f207fc37186e10c1a1a1402583c70592027c072807705c9005600d8014802f00240398827008220440148145002e099403f8085050e01bc33480d70db6) (q (ReplayFast.packedGroup 3 0xaec000400581360002001c4a30003000405180268003028c01888e5123e177456880530006001c08f800108220544007824f00220084028858701a600244138069005a1f1c53187190e261c5c339860d0da61b2452989a500be25cc0028013001a12fc2628067010600643f58021049e298c38c8673134a25cc02f810b0d361c5c3648411002a0d5c02181330776018a009c1050c2a161c53187190c82093c20885010a12043c0798109003a1c22006c1510822093c2c38a630e321904083867312e600844d2805f02061c4c3698051130e0aa42c38a630e261b4c4c387190ce6017c12789a50e1a104401080510926) (ReplayFast.packedGroup 0 0x240538009007a009c000807500d6001c00580050005000609a8000800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374563 : (runProg 6 (evenMask 217) (s2374563,get4 s2374563 0) p2374563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h27 h60 h64 h90 h92 h122 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374563 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4134,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1200,Z2332,Z3324⟩,⟨(R u71 Z362 71),Z1608,Z2486,Z3653⟩,⟨Z652,(R u37 Z1876 37),Z2758,Z3835⟩,⟨Z891,Z2135,(R u57 Z2927 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4158,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2359,Z3390⟩,⟨Z441,Z1712,(R (R Z2591 u113 113) u122 122),Z3712⟩,⟨(R u7 Z719 7),(R u101 Z1934 101),Z2794,Z3883⟩,⟨Z958,Z2183,(R u125 (R u121 Z3142 121) 125),(R Z4013 u22 22)⟩⟩,⟨⟨Z141,(R Z1472 u61 61),Z2383,Z3458⟩,⟨Z497,Z1760,Z2648,Z3758⟩,⟨Z768,Z2011,Z2833,Z3923⟩,⟨Z1023,Z2227,Z3200,(R (R Z4047 u27 27) u60 60)⟩⟩,⟨⟨(R u7 Z305 7),(R u90 Z1545 90),Z2437,Z3593⟩,⟨(R Z569 u28 28),Z1841,Z2684,Z3791⟩,⟨Z810,Z2053,Z2902,Z3969⟩,⟨(R u7 Z1145 7),Z2261,Z3295,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1212,Z2340,Z3333⟩,⟨(R u71 Z367 71),(R (R Z1628 u28 28) u64 64),(R u57 Z2497 57),Z3660⟩,⟨Z676,(R u101 Z1892 101),Z2770,Z3866⟩,⟨(R u90 Z899 90),Z2140,(R u57 Z2952 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4164,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 (R u90 Z1422 90) 92),Z2366,Z3427⟩,⟨Z455,Z1729,Z2615,Z3718⟩,⟨(R u71 Z733 71),(R u101 Z1939 101),Z2798,Z3897⟩,⟨Z970,Z2192,(R u125 (R u121 Z3150 121) 125),(R Z4035 u27 27)⟩⟩,⟨⟨Z160,Z1503,Z2392,Z3505⟩,⟨Z532,Z1773,Z2654,Z3762⟩,⟨Z772,Z2025,Z2841,Z3930⟩,⟨Z1054,Z2234,Z3231,(R Z4076 u60 60)⟩⟩,⟨⟨(R u71 Z320 71),Z1556,(R Z2460 u64 64),Z3614⟩,⟨Z573,Z1845,Z2697,Z3820⟩,⟨(R u1 Z819 1),Z2059,Z2908,Z3974⟩,⟨(R u71 Z1158 71),Z2272,Z3302,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4144 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1224,Z2345,Z3359⟩,⟨Z387,(R (R Z1632 u28 28) u64 64),Z2562,Z3666⟩,⟨Z700,(R u37 Z1906 37),Z2783,Z3875⟩,⟨(R u90 Z908 90),Z2154,(R u57 Z3013 57),(R Z4005 u22 22)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 (R u90 Z1433 90) 92),Z2370,Z3436⟩,⟨(R u90 Z478 90),Z1749,Z2620,Z3727⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1962 7) 37),Z2808,(R Z3905 u27 27)⟩,⟨Z982,(R (R Z2217 u105 105) u123 123),(R (R Z3179 u61 61) u64 64),(R Z4039 u27 27)⟩⟩,⟨⟨Z247,(R (R Z1525 u22 22) u26 26),Z2406,Z3510⟩,⟨Z541,Z1799,Z2663,Z3776⟩,⟨Z777,Z2030,Z2860,(R Z3943 u27 27)⟩,⟨Z1124,(R Z2244 u60 60),(R (R Z3235 u61 61) u64 64),Z4088⟩⟩,⟨⟨Z334,Z1569,Z2471,Z3618⟩,⟨Z605,Z1852,(R u37 Z2710 37),Z3826⟩,⟨(R u1 Z830 1),(R u57 Z2074 57),(R u57 Z2914 57),Z3978⟩,⟨(R u71 Z1167 71),(R u37 Z2278 37),Z3310,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4150 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1256 u26 26) u27 27),Z2349,Z3384⟩,⟨(R u65 Z415 65),(R u37 (R u1 Z1677 1) 37),Z2566,Z3690⟩,⟨Z704,(R u37 Z1912 37),Z2790,Z3879⟩,⟨Z924,(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3132 121) 125),(R Z4009 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1447,Z2374,Z3445⟩,⟨(R u90 Z486 90),Z1753,(R Z2643 u113 113),Z3753⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1988 71) 101),Z2821,Z3916⟩,⟨(R Z994 u28 28),(R (R Z2222 u105 105) u123 123),(R Z3183 u61 61),(R Z4043 u27 27)⟩⟩,⟨⟨Z293,(R u90 Z1533 90),Z2415,Z3524⟩,⟨Z551,Z1818,Z2676,Z3783⟩,⟨Z799,Z2035,(R Z2883 u64 64),(R Z3963 u27 27)⟩,⟨Z1129,Z2254,Z3257,Z4096⟩⟩,⟨⟨(R u7 Z341 7),Z1597,Z2482,Z3635⟩,⟨Z626,Z1868,(R u101 Z2729 101),Z3830⟩,⟨(R (R Z859 u89 89) u113 113),Z2124,(R u57 Z2920 57),Z3987⟩,⟨Z1187,(R u125 (R u101 Z2310 101) 125),Z3318,(R Z4126 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4135,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1202,Z2335,Z3325⟩,⟨(R u71 Z363 71),Z1609,Z2487,Z3654⟩,⟨Z657,(R u37 Z1885 37),Z2764,Z3837⟩,⟨(R u90 Z892 90),Z2136,(R u57 Z2928 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4159 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1375 92),Z2361,Z3397⟩,⟨Z444,Z1724,(R (R Z2592 u113 113) u122 122),Z3713⟩,⟨(R u7 Z722 7),(R u101 Z1936 101),Z2795,Z3884⟩,⟨Z961,Z2185,(R u125 (R u121 Z3143 121) 125),(R (R Z4014 u22 22) u60 60)⟩⟩,⟨⟨Z155,(R Z1473 u61 61),Z2385,Z3469⟩,⟨Z500,Z1761,Z2650,Z3759⟩,⟨Z769,Z2022,Z2834,Z3924⟩,⟨(R (R Z1046 u5 5) u22 22),Z2228,(R Z3210 u122 122),(R Z4048 u27 27)⟩⟩,⟨⟨(R u7 Z306 7),Z1546,(R Z2456 u64 64),Z3599⟩,⟨(R Z570 u28 28),Z1842,Z2685,Z3792⟩,⟨Z811,Z2054,Z2903,Z3970⟩,⟨(R u7 Z1146 7),Z2263,Z3296,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1220,Z2341,Z3337⟩,⟨(R u71 Z368 71),(R (R Z1629 u28 28) u64 64),Z2553,Z3661⟩,⟨Z678,(R u101 Z1898 101),(R Z2776 u22 22),Z3868⟩,⟨(R u90 Z901 90),Z2141,(R u57 Z2954 57),(R (R Z4000 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4165 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 (R u90 Z1423 90) 92),Z2367,Z3432⟩,⟨(R u90 Z472 90),Z1732,Z2616,Z3719⟩,⟨(R u71 Z736 71),(R u101 Z1940 101),Z2799,Z3898⟩,⟨Z971,Z2193,(R u125 Z3155 125),(R Z4036 u27 27)⟩⟩,⟨⟨Z161,Z1504,Z2394,Z3506⟩,⟨Z535,Z1787,Z2657,Z3763⟩,⟨Z774,Z2026,Z2856,Z3932⟩,⟨(R Z1075 u69 69),Z2236,(R (R Z3232 u61 61) u64 64),Z4080⟩⟩,⟨⟨(R u71 Z321 71),Z1557,(R Z2461 u64 64),Z3615⟩,⟨Z583,Z1846,Z2699,Z3823⟩,⟨(R u1 Z823 1),Z2060,Z2909,Z3975⟩,⟨(R u71 Z1161 71),Z2273,Z3303,(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1233,Z2346,Z3372⟩,⟨(R u1 Z389 1),Z1659,Z2563,Z3668⟩,⟨Z701,(R u37 Z1907 37),Z2784,Z3876⟩,⟨(R u90 Z910 90),Z2158,(R u92 Z3096 92),(R Z4006 u22 22)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u92 (R u90 Z1435 90) 92),Z2371,Z3437⟩,⟨(R u90 Z483 90),Z1750,Z2626,Z3733⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1971 7) 37),Z2811,(R Z3906 u27 27)⟩,⟨Z989,(R (R Z2219 u105 105) u123 123),(R (R Z3180 u61 61) u64 64),(R Z4040 u27 27)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1528,Z2409,Z3515⟩,⟨Z546,Z1813,Z2666,Z3778⟩,⟨Z778,Z2031,Z2862,(R Z3957 u60 60)⟩,⟨Z1126,Z2250,(R u125 Z3239 125),Z4090⟩⟩,⟨⟨(R u7 Z337 7),Z1581,Z2479,Z3619⟩,⟨Z609,Z1865,(R u37 Z2712 37),Z3827⟩,⟨(R u65 Z840 65),(R u57 Z2076 57),(R u57 Z2916 57),(R Z3980 u22 22)⟩,⟨(R u71 Z1169 71),(R u37 Z2291 37),Z3313,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4153,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 (R u90 Z1325 90) 92),Z2353,Z3385⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1678 1) 37),Z2567,Z3696⟩,⟨Z705,(R u37 Z1913 37),Z2791,Z3880⟩,⟨(R Z938 u27 27),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3136 121) 125),(R Z4010 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1469 u61 61),Z2375,Z3446⟩,⟨Z488,Z1755,(R (R Z2644 u113 113) u123 123),Z3754⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),Z2824,Z3920⟩,⟨(R Z995 u28 28),Z2223,(R Z3184 u64 64),(R Z4044 u27 27)⟩⟩,⟨⟨(R Z295 u69 69),Z1534,Z2418,Z3555⟩,⟨Z557,Z1819,Z2678,Z3784⟩,⟨Z805,Z2048,(R Z2884 u64 64),Z3964⟩,⟨(R u7 Z1135 7),Z2255,(R Z3262 u123 123),(R Z4097 u60 60)⟩⟩,⟨⟨(R u7 Z343 7),Z1598,Z2483,Z3645⟩,⟨Z628,Z1869,Z2753,Z3831⟩,⟨Z864,Z2126,(R u57 Z2921 57),Z3990⟩,⟨Z1189,(R u101 Z2317 101),Z3319,(R Z4127 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4136,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1209,Z2336,Z3327⟩,⟨(R u71 Z365 71),Z1614,(R u57 Z2490 57),Z3656⟩,⟨Z659,(R u37 (R Z1888 u5 5) 37),Z2765,Z3854⟩,⟨(R u90 Z895 90),Z2138,(R (R u57 Z2929 57) u61 61),Z3995⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4161,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1393 u89 89) u123 123),Z2362,Z3424⟩,⟨Z451,Z1726,(R Z2593 u122 122),Z3715⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),Z2796,Z3885⟩,⟨Z964,Z2188,(R u125 (R u121 Z3144 121) 125),(R Z4015 u22 22)⟩⟩,⟨⟨Z158,(R Z1494 u89 89),Z2388,Z3500⟩,⟨(R Z519 u27 27),Z1763,Z2651,Z3760⟩,⟨Z770,Z2023,Z2837,Z3926⟩,⟨Z1050,Z2230,Z3211,(R Z4049 u27 27)⟩⟩,⟨⟨(R u7 Z314 7),Z1553,(R Z2458 u64 64),Z3602⟩,⟨(R Z571 u28 28),Z1843,Z2687,Z3801⟩,⟨(R u1 Z814 1),Z2056,Z2906,Z3972⟩,⟨(R u7 Z1148 7),Z2266,Z3298,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1221,Z2342,Z3339⟩,⟨(R u71 Z369 71),(R Z1630 u64 64),Z2559,Z3663⟩,⟨Z689,(R u101 (R Z1904 u69 69) 101),Z2780,Z3873⟩,⟨(R u90 Z904 90),Z2142,(R u57 Z3010 57),(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4166 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 (R u90 Z1424 90) 92),Z2368,Z3433⟩,⟨Z473,Z1734,Z2618,Z3721⟩,⟨(R u71 Z739 71),(R u101 Z1941 101),Z2806,Z3900⟩,⟨Z973,Z2194,Z3158,(R Z4037 u27 27)⟩⟩,⟨⟨Z164,Z1510,Z2401,Z3508⟩,⟨Z538,Z1788,Z2659,Z3764⟩,⟨Z775,Z2028,Z2858,(R Z3933 u60 60)⟩,⟨Z1115,Z2238,(R (R Z3233 u61 61) u64 64),Z4085⟩⟩,⟨⟨(R u71 Z330 71),Z1562,Z2464,Z3616⟩,⟨Z599,Z1847,Z2700,Z3824⟩,⟨(R u1 Z825 1),(R u57 Z2067 57),Z2910,Z3976⟩,⟨(R u71 Z1163 71),Z2274,Z3304,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4148,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1253 57),Z2347,Z3373⟩,⟨(R u1 Z398 1),(R u37 (R u1 Z1666 1) 37),Z2564,Z3670⟩,⟨Z702,(R u37 Z1908 37),Z2786,Z3877⟩,⟨Z917,(R (R Z2164 u105 105) u122 122),(R u92 Z3097 92),(R Z4007 u22 22)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 (R u90 Z1436 90) 92),Z2372,Z3439⟩,⟨Z484,Z1751,(R (R Z2641 u113 113) u123 123),Z3746⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1973 7) 37),Z2815,Z3913⟩,⟨(R Z991 u28 28),(R (R Z2220 u105 105) u123 123),(R (R Z3181 u61 61) u64 64),(R Z4041 u27 27)⟩⟩,⟨⟨Z287,(R u90 Z1531 90),Z2411,Z3519⟩,⟨Z547,Z1814,Z2674,Z3780⟩,⟨Z780,Z2033,(R Z2880 u64 64),Z3960⟩,⟨Z1127,Z2251,(R u125 Z3251 125),Z4092⟩⟩,⟨⟨(R u7 Z339 7),Z1582,Z2480,Z3620⟩,⟨(R Z620 u5 5),Z1866,(R u37 Z2716 37),Z3828⟩,⟨(R u65 Z843 65),(R u57 Z2080 57),(R u57 Z2917 57),(R Z3982 u27 27)⟩,⟨(R u71 Z1174 71),(R Z2299 u61 61),Z3314,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4154,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u92 (R u90 Z1326 90) 92),Z2356,Z3386⟩,⟨(R (R Z436 u89 89) u105 105),(R u101 (R u65 Z1692 65) 101),(R (R Z2588 u113 113) u122 122),Z3708⟩,⟨(R u7 Z713 7),(R u101 Z1932 101),Z2792,Z3881⟩,⟨(R Z943 u27 27),(R Z2169 u122 122),(R u125 (R u121 Z3137 121) 125),(R Z4011 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1470 u61 61),Z2379,Z3449⟩,⟨Z493,Z1756,(R (R Z2646 u113 113) u123 123),Z3756⟩,⟨Z761,(R u101 (R u71 Z1999 71) 101),Z2829,Z3921⟩,⟨(R Z996 u28 28),Z2224,(R u125 Z3186 125),(R Z4045 u27 27)⟩⟩,⟨⟨(R u7 Z303 7),(R u90 Z1543 90),Z2432,Z3557⟩,⟨Z564,Z1831,Z2679,Z3787⟩,⟨Z807,Z2049,(R Z2885 u64 64),Z3966⟩,⟨(R u7 Z1137 7),Z2257,Z3291,(R Z4098 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),Z1600,Z2484,Z3651⟩,⟨Z631,Z1870,Z2754,Z3832⟩,⟨Z868,Z2128,(R u57 Z2922 57),Z3991⟩,⟨Z1191,Z2329,Z3321,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4137 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1210,Z2339,Z3328⟩,⟨(R u71 Z366 71),(R Z1627 u28 28),(R u57 Z2493 57),Z3658⟩,⟨Z675,(R u101 Z1891 101),Z2767,Z3861⟩,⟨Z897,Z2139,(R u57 Z2951 57),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4162 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 (R u90 Z1421 90) 92),Z2365,Z3425⟩,⟨Z453,Z1728,Z2594,Z3716⟩,⟨(R u7 Z725 7),(R u101 Z1938 101),Z2797,Z3886⟩,⟨Z968,Z2191,(R u125 (R u121 Z3149 121) 125),(R Z4034 u27 27)⟩⟩,⟨⟨Z159,Z1500,Z2389,Z3501⟩,⟨Z531,Z1765,Z2653,Z3761⟩,⟨Z771,Z2024,Z2839,Z3928⟩,⟨Z1051,Z2232,Z3230,(R Z4062 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1555,(R Z2459 u64 64),Z3613⟩,⟨(R Z572 u28 28),Z1844,Z2690,Z3816⟩,⟨(R u1 Z817 1),Z2057,Z2907,Z3973⟩,⟨(R u7 Z1149 7),Z2271,Z3301,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1222,Z2343,Z3351⟩,⟨(R u71 Z370 71),(R (R Z1631 u28 28) u64 64),Z2560,Z3665⟩,⟨Z699,Z1905,Z2781,Z3874⟩,⟨(R u90 Z907 90),Z2143,(R u57 Z3011 57),(R Z4004 u22 22)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1429 92),Z2369,Z3434⟩,⟨(R u90 Z476 90),Z1735,Z2619,Z3724⟩,⟨(R u71 Z740 71),Z1957,Z2807,(R Z3902 u22 22)⟩,⟨Z976,Z2195,Z3178,(R Z4038 u27 27)⟩⟩,⟨⟨Z188,Z1516,Z2404,Z3509⟩,⟨Z540,Z1791,Z2660,Z3775⟩,⟨Z776,Z2029,Z2859,(R Z3934 u60 60)⟩,⟨Z1123,Z2241,(R (R Z3234 u61 61) u64 64),Z4086⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1563,Z2466,Z3617⟩,⟨Z602,Z1850,(R u37 Z2703 37),Z3825⟩,⟨(R u1 Z828 1),(R u57 Z2070 57),Z2911,(R Z3977 u60 60)⟩,⟨(R u71 Z1165 71),Z2275,Z3307,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4149,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1254 57),Z2348,Z3382⟩,⟨(R u1 Z401 1),(R u37 (R u1 Z1672 1) 37),Z2565,Z3689⟩,⟨Z703,(R u37 Z1910 37),Z2788,Z3878⟩,⟨Z921,(R (R Z2166 u105 105) u122 122),(R (R Z3099 u122 122) u123 123),(R Z4008 u22 22)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 Z1445 92),Z2373,Z3443⟩,⟨(R u90 Z485 90),Z1752,(R (R Z2642 u113 113) u123 123),Z3752⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1974 7) 37),Z2817,Z3914⟩,⟨(R Z992 u28 28),(R Z2221 u123 123),(R (R Z3182 u61 61) u64 64),(R Z4042 u27 27)⟩⟩,⟨⟨Z290,(R u90 Z1532 90),Z2414,Z3521⟩,⟨Z548,Z1817,Z2675,Z3782⟩,⟨Z788,Z2034,(R Z2881 u64 64),(R Z3961 u22 22)⟩,⟨Z1128,Z2252,(R u125 Z3252 125),Z4094⟩⟩,⟨⟨(R u7 Z340 7),Z1591,Z2481,Z3632⟩,⟨(R Z621 u5 5),Z1867,(R Z2722 u61 61),Z3829⟩,⟨(R u65 Z849 65),Z2117,(R u57 Z2918 57),Z3986⟩,⟨Z1182,(R u101 Z2304 101),Z3315,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4155 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 (R u90 Z1328 90) 92),Z2358,Z3388⟩,⟨Z440,(R u101 (R u65 Z1698 65) 101),(R (R Z2589 u113 113) u122 122),Z3710⟩,⟨(R u7 Z716 7),(R u101 Z1933 101),Z2793,Z3882⟩,⟨Z947,Z2170,(R u125 (R u121 Z3138 121) 125),(R Z4012 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1471 u61 61),Z2382,Z3452⟩,⟨Z494,Z1758,Z2647,Z3757⟩,⟨Z764,(R u101 (R u71 Z2000 71) 101),Z2830,Z3922⟩,⟨(R u92 Z1014 92),Z2225,Z3198,(R Z4046 u27 27)⟩⟩,⟨⟨(R u7 Z304 7),(R u90 Z1544 90),Z2435,Z3589⟩,⟨(R Z567 u28 28),Z1839,Z2681,Z3789⟩,⟨Z809,Z2051,Z2887,Z3967⟩,⟨(R u7 Z1139 7),Z2260,Z3292,Z4105⟩⟩,⟨⟨Z360,Z1606,Z2485,Z3652⟩,⟨(R Z651 u69 69),(R u37 Z1874 37),Z2755,Z3833⟩,⟨Z880,Z2130,(R u57 Z2926 57),Z3992⟩,⟨Z1199,Z2330,Z3322,Z4133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2374563 ok2374563)
