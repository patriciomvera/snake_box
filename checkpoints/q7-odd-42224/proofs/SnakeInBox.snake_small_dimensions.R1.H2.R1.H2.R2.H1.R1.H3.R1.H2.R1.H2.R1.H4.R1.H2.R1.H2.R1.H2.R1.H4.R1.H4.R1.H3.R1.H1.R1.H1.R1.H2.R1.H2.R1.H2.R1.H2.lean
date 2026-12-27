import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1717922 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (lf 55528894341157) (lf 106115624206496) (lf 15638257833)) (node (node (lf 1302673) (lf 15301640199) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 5167947789) (lf 974965)) (node (node (lf 1237015) (lf 13892943916) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 1761433) (lf 16980476124)) (node (node (lf 2214846487) (lf 15033172035) (lf 2214846487) (lf 2214846487)) (lf 35737953542169) (lf 53332690051105) (lf 3440941))) (node (node (node (lf 78582687194285503361908741) (lf 3359091) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229502117) (lf 55531042086981) (lf 109412288176133265261609002)) (node (node (lf 14026940553) (lf 10201194520) (lf 14026940553) (lf 14026940553)) (lf 33538393350181) (lf 1712335) (lf 2023651)) (node (node (lf 13745439023113) (lf 117659824472116) (lf 13745439023113) (lf 13745439023113)) (lf 3691405331) (lf 16846151899) (lf 3285391)) (node (node (lf 53328528793625) (lf 14227767375) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3359035))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (lf 88858040197222780681601030) (lf 8486430125394151096454) (lf 13429720636300764741676)) (node (node (lf 29138736029715) (lf 109961632350236) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 6107603027) (lf 2023543)) (node (node (lf 10805780617) (lf 126456051843126) (lf 10805780617) (lf 10805780617)) (lf 93091568025196665124454420) (lf 139103053766869) (lf 3293455)) (node (node (lf 123708011454621) (lf 138552693194836) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244535) (lf 107598678076773038304034852) (lf 3408201))) (node (node (node (lf 110512261177481) (lf 12482723847) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678582308) (lf 876623) (lf 139104127393965)) (node (node (lf 99516339626131) (lf 109962437656616) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 102762974726246480931749908) (lf 1007723)) (node (node (lf 85837127663781805736280084) (lf 109964048269376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 93696104703966975552176150) (lf 9298167940976408625308) (lf 3522845)) (node (lf 12013887651) (lf 106115691372703) (lf 9076870068535266394310) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (lf 99517145063587) (lf 680003) (lf 15638241481)) (node (node (lf 1433735) (lf 16912449543) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 15906513101) (lf 958515)) (node (node (lf 47830836387863) (lf 125355869110316) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 1843401) (lf 909375)) (node (node (lf 6375858207) (lf 15435874371) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665754) (lf 123710025212065) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3539315) (lf 10000375941) (lf 10000375941)) (lf 8412526040113757855906) (lf 125908377247941) (lf 15906726059)) (node (node (lf 7674638256168252833928) (lf 123155503644696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304007577771) (lf 1712209) (lf 2056403)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (lf 12148170915) (lf 68725718605909) (lf 3449251)) (node (node (lf 35736342732817) (lf 15033172047) (lf 35736342732817) (lf 35736342732817)) (lf 33539064438813) (lf 15772475619) (lf 3375425))) (node (node (node (lf 22541666164741) (lf 3539327) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 57729259970569) (lf 139104127639781)) (node (node (lf 29139004497941) (lf 117658213859356) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 14698586323) (lf 7986798679)) (node (node (lf 32437539397651) (lf 13087752250) (lf 32437539397651) (lf 32437539397651)) (lf 12148162708) (lf 123709890928797) (lf 3227927)) (node (node (lf 8264866511433774596240) (lf 138552827412566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362592287) (lf 130307497435301) (lf 3539273))) (node (node (node (lf 24740957921293) (lf 1105987) (lf 24740957921293) (lf 24740957921293)) (lf 89464347826477860678565896) (lf 1794253) (lf 7449927727)) (node (node (lf 99516339658901) (lf 117659019165736) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 14295802005) (lf 16980599019)) (node (node (lf 86322065875085) (lf 117660629778496) (lf 86322065875085) (lf 86322065875085)) (lf 1107989974220161190) (lf 6510338135) (lf 3522851)) (node (lf 29139809902627) (lf 864796144030826654) (lf 9076870068535266164902) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (lf 125906229436579) (lf 1728707) (lf 15638012073)) (node (node (lf 927837191354318982) (lf 94568200896536) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 15906611405) (lf 1007715)) (node (node (lf 84023517546408279781031942) (lf 102266661453876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7084346957107568115856) (lf 1794139) (lf 1024097)) (node (node (lf 14966595743) (lf 13422420040) (lf 14966595743) (lf 14966595743)) (lf 855786745484361882) (lf 15101206689) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 8412634141899923931268) (lf 1941613)) (node (node (lf 1812127763) (lf 92369446043676) (lf 1812127763) (lf 1812127763)) (lf 130303739076749) (lf 14027432137) (lf 1728691)) (node (node (lf 10330428900450345598984) (lf 13087719478) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12282388627) (lf 53332555767837) (lf 3547567)) (node (node (lf 87046201075363972919820304) (lf 15435874383) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738221977629) (lf 1876069) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 10470088732) (lf 40133852274697) (lf 40133852274697)) (lf 8486285992611741450374) (lf 12101532530700077006856) (lf 15906676941)) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 14698569875) (lf 2023639)) (node (node (lf 102814874558611) (lf 116560715481146) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 139103053717709) (lf 3424537)) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 1062975421309026468) (lf 3293515))) (node (node (node (lf 95118293049477) (lf 1105999) (lf 95118293049477) (lf 95118293049477)) (lf 128104984289445) (lf 1794243) (lf 1076488969238724782)) (node (node (lf 99516339626117) (lf 138549740404776) (lf 99516339626117) (lf 99516339626117)) (lf 97318524526761) (lf 12618104422856248672326) (lf 16846119099)) (node (node (lf 121506572181645) (lf 138551351017536) (lf 121506572181645) (lf 121506572181645)) (lf 9076653868811560468630) (lf 6376054815) (lf 3375401)) (node (lf 55528894275619) (lf 4362592305) (lf 57731273498665) (lf 3359067)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 55530505183301) (lf 7315742763)) (node (node (lf 5436088337) (lf 105563317338136) (lf 5436088337) (lf 5436088337)) (lf 26941055131685) (lf 663631) (lf 811059)) (node (node (lf 6715326495144419672198) (lf 109963242962996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187619) (lf 14967087323) (lf 3162371)) (node (node (lf 14966841503) (lf 123158724870216) (lf 14966841503) (lf 14966841503)) (lf 1126002723126591642) (lf 7181475939) (lf 3424567))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (lf 56628003282983) (lf 98530627489893313900199942) (lf 68726792429645)) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (lf 1062944631225090188) (lf 123709085524113) (lf 8389566517)) (node (node (lf 10805780631) (lf 116560447045686) (lf 10805780631) (lf 10805780631)) (lf 93089501971846011145191444) (lf 68725718556701) (lf 3162383)) (node (node (lf 123708011454623) (lf 117661971955796) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810925) (lf 107598678076773038304280612) (lf 3227975))) (node (node (node (lf 79791760605864921497911300) (lf 12080021511) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663461) (lf 14027399305) (lf 15906480301)) (node (node (lf 46732801122309) (lf 102265856147496) (lf 46732801122309) (lf 46732801122309)) (lf 12819226795) (lf 12544308438262509879364) (lf 2015464)) (node (node (lf 981886983952621714) (lf 126456320278586) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307581975) (lf 9298167940976811344076) (lf 3244315)) (node (lf 11476967587) (lf 106115691405495) (lf 108203214782563847118798918) (lf 3375445))) (node (node (node (lf 647199) (lf 14362001415) (lf 647199) (lf 647199)) (lf 1044931881915957384) (lf 7315529805) (lf 130857723297968)) (node (node (lf 7822122132367603810436) (lf 105564659515436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702697) (lf 9076798001593970114710) (lf 139105000063196)) (node (node (lf 990878240020267148) (lf 14227767363) (lf 990878240020267148) (lf 990878240020267148)) (lf 35737953558569) (lf 1004422578034032798) (lf 3506473)) (node (lf 29139809902597) (lf 106115624206496) (lf 15638257893) (lf 3342687))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357404677) (lf 12953452704) (lf 1908965)) (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 7315628109) (lf 1007733)) (node (node (lf 30238247673875) (lf 116559775957036) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 1843413) (lf 1007711)) (node (node (lf 4228128799) (lf 15033983072) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 6510321697) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 55531042021381) (lf 16040960235)) (node (node (lf 11879587985) (lf 13892780056) (lf 11879587985) (lf 11879587985)) (lf 90673421238059478307651620) (lf 1695943) (lf 2023635)) (node (node (lf 31337759301653) (lf 123157382692916) (lf 31337759301653) (lf 31337759301653)) (lf 3959840803) (lf 9224371956933029675162) (lf 3293443)) (node (node (lf 18143888220177) (lf 14228774996) (lf 18143888220177) (lf 18143888220177)) (lf 33539064504365) (lf 15504023779) (lf 3391803))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 15906726117)) (node (node (lf 46730922074131) (lf 10469629980) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 5704933395) (lf 974951)) (node (node (lf 720660063086346376) (lf 138550679928886) (lf 720660063086346376) (lf 720660063086346376)) (lf 93091568025198314593222676) (lf 121510733455517) (lf 3326223)) (node (node (lf 106113677861009) (lf 123159664394326) (lf 106113677861009) (lf 106113677861009)) (lf 4362592315) (lf 130307766132963) (lf 3424585))) (node (node (node (lf 6198790635083801870468) (lf 12483354682) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 89464347790445215167578120) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 117108525670547) (lf 11274936360) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 12544308438262509764628) (lf 1007675)) (node (node (lf 85837127663781805736230924) (lf 12885549120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 93696104730989123407757334) (lf 1826911) (lf 3178785)) (node (lf 8338730055520019054755) (lf 105015911309487) (lf 9076870068535266394278) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (lf 125905424130211) (lf 811075) (lf 15638241449)) (node (node (lf 1433759) (lf 16912539772) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 14027432077) (lf 974947)) (node (node (lf 47832447000599) (lf 126455380754476) (lf 47832447000599) (lf 47832447000599)) (lf 12953460905) (lf 1843353) (lf 778303)) (node (node (lf 10805829787) (lf 15436636262) (lf 10805829787) (lf 10805829787)) (lf 94905178115550791936065562) (lf 15101321425) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 125908377182341) (lf 16846282987)) (node (node (lf 1204243) (lf 125354526933016) (lf 1204243) (lf 1204243)) (lf 130303739125925) (lf 53331750395977) (lf 2056371)) (node (node (lf 10330320810210796666888) (lf 102266795671606) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148170899) (lf 51133398294557) (lf 3482023)) (node (node (lf 35736342700049) (lf 15034081376) (lf 35736342700049) (lf 35736342700049)) (lf 68723570860077) (lf 15504007331) (lf 3408193))) (node (node (node (lf 40133852209157) (lf 10200743943) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 12101532530700077023300) (lf 130307900350637)) (node (node (lf 46731190542357) (lf 123155772080156) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 14295916691) (lf 7986798647)) (node (node (lf 50031738724379) (lf 109963645616186) (lf 50031738724379) (lf 50031738724379)) (lf 99517749035156) (lf 139103322218701) (lf 3277079)) (node (node (lf 8265006124671624741008) (lf 125359358771296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 34638576148527) (lf 1062977070778040516) (lf 3195211))) (node (node (node (lf 24740957888517) (lf 1597575) (lf 24740957888517) (lf 24740957888517)) (lf 97318121824421) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 117108525703317) (lf 123156577386536) (lf 117108525703317) (lf 117108525703317)) (lf 26941055115281) (lf 121510330671253) (lf 16980599003)) (node (node (lf 121506572230805) (lf 123158187999296) (lf 121506572230805) (lf 121506572230805)) (lf 1107989974220161174) (lf 53332690001951) (lf 3211559)) (node (lf 55528088969251) (lf 860289795624386718) (lf 9076870067985174806694) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 1859779) (lf 15638012073)) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (lf 1053944579064430763) (lf 14832738445) (lf 1007699)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 6376104027) (lf 1024065)) (node (node (lf 10671579287) (lf 13893173320) (lf 10671579287) (lf 10671579287)) (lf 1126004372998078634) (lf 1013431976714698912) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239321546787) (lf 8412670170696942895236) (lf 68726792478821)) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (lf 792728653582860428) (lf 15101206733) (lf 1126035161941164210)) (node (node (lf 10330428900450345582600) (lf 109963377180726) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12550824099) (lf 68725987057693) (lf 3383707)) (node (node (lf 88521357631641) (lf 15436734566) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311925) (lf 59930162520101) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 11274616839) (lf 40134926016521) (lf 40134926016521)) (lf 8486322024707362447494) (lf 14027399367) (lf 15906676909)) (node (node (lf 29139004465157) (lf 94569274638376) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 1744981) (lf 2023607)) (node (node (lf 120409073885339) (lf 117660227125306) (lf 120409073885339) (lf 120409073885339)) (lf 31339772698647) (lf 121510330736797) (lf 3473689)) (node (node (lf 2886000675) (lf 138553766936676) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 1062977070777794724) (lf 3342667))) (node (node (node (lf 112711552966797) (lf 1695879) (lf 112711552966797) (lf 112711552966797)) (lf 792726454291169416) (lf 1925339) (lf 16040960209)) (node (node (lf 117108525670533) (lf 98967589650476) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783085) (lf 12618104422856248672278) (lf 2072701)) (node (node (lf 720662262378037388) (lf 13422362691) (lf 720662262378037388) (lf 720662262378037388)) (lf 35737953558581) (lf 105784551419033653416149022) (lf 3408169)) (node (lf 29140078370853) (lf 4362592289) (lf 57731273269289) (lf 3277149)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 55531042054213) (lf 8255299691)) (node (node (lf 10805715085) (lf 10201096216) (lf 10805715085) (lf 10805715085)) (lf 33538393350187) (lf 647239) (lf 679987)) (node (node (lf 7895918115861830975622) (lf 12080242740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187603) (lf 14832853203) (lf 3195139)) (node (node (lf 1318945) (lf 125357748158536) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 6778806307) (lf 3473719))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 98531217785703672605851654) (lf 68726792429613)) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (lf 1062946280693858444) (lf 15101206673) (lf 7852564565)) (node (node (lf 88520954912905) (lf 117659958689846) (lf 88520954912905) (lf 88520954912905)) (lf 93091568025198314593337380) (lf 105181121531399715726917660) (lf 3211535)) (node (node (lf 88521223381137) (lf 123159530176596) (lf 88521223381137) (lf 88521223381137)) (lf 68723570810909) (lf 107598382910851810972958756) (lf 3260743))) (node (node (node (lf 92918464454789) (lf 12080701492) (lf 92918464454789) (lf 92918464454789)) (lf 31338833174565) (lf 8560226109437932765320) (lf 139104127590605)) (node (node (lf 83418980732527781374738436) (lf 105564391079976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 12544200348022960848916) (lf 2056315)) (node (node (lf 1286173) (lf 138550948364346) (lf 1286173) (lf 1286173)) (lf 93694038668630720082395158) (lf 8265136760400524181660) (lf 3277083)) (node (lf 12013838499) (lf 106115691405487) (lf 108203214782563847118798886) (lf 3391829))) (node (node (node (lf 647215) (lf 14362402902) (lf 647215) (lf 647215)) (lf 1044931881915941000) (lf 5436448781) (lf 130857723101360)) (node (node (lf 7822230220957885309074) (lf 13087637548) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953460911) (lf 1761493) (lf 16980590828)) (node (node (lf 990879889489035404) (lf 14228676692) (lf 990879889489035404) (lf 990879889489035404)) (lf 35737953558553) (lf 1843297) (lf 3522857)) (node (lf 55528894308389) (lf 12953567408) (lf 1908967) (lf 3408225))))) (node (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 565315) (lf 15638241481)) (node (node (lf 1695889) (lf 15435874311) (lf 1695889) (lf 1695889)) (lf 58827831861283) (lf 14027432133) (lf 958563)) (node (node (lf 47830433718291) (lf 117659287601196) (lf 47830433718291) (lf 47830433718291)) (lf 12953460909) (lf 1745097) (lf 974911)) (node (node (lf 2080595991) (lf 15301640259) (lf 2080595991) (lf 2080595991)) (lf 35737953443865) (lf 6510223393) (lf 3522861))) (node (node (node (lf 11074084997) (lf 3473779) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 97926090784102505085681668) (lf 15906726115)) (node (node (lf 14027071633) (lf 116558433779736) (lf 14027071633) (lf 14027071633)) (lf 90673421238059478307602444) (lf 1827023) (lf 2023603)) (node (node (lf 18143619768329) (lf 125356405981236) (lf 18143619768329) (lf 18143619768329)) (lf 12282405043) (lf 1810525) (lf 3326211)) (node (node (lf 35736342732825) (lf 14362001487) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504349) (lf 15772459235) (lf 3522875))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (lf 88859811120685952352403462) (lf 1646665) (lf 16980484331)) (node (node (lf 46732801122323) (lf 13892812828) (lf 46732801122323) (lf 46732801122323)) (lf 3154468903) (lf 6107619411) (lf 974935)) (node (node (lf 1269787) (lf 105565599039546) (lf 1269787) (lf 1269787)) (lf 99517816152213) (lf 139103053766813) (lf 3178773)) (node (node (lf 123708011454617) (lf 125358687682646) (lf 123708011454617) (lf 123708011454617)) (lf 4362592311) (lf 128108474425509) (lf 3457353))) (node (node (node (lf 7379382255801213173892) (lf 12885426183) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 89464347826474012186542088) (lf 1695949) (lf 1957999)) (node (node (lf 117110136283283) (lf 13892911144) (lf 117110136283283) (lf 117110136283283)) (lf 26941189365801) (lf 14832804037) (lf 8255266875)) (node (node (lf 88521223397525) (lf 13893107776) (lf 88521223397525) (lf 88521223397525)) (lf 93696104730988573316399126) (lf 53332690034775) (lf 3359011)) (node (lf 1351717) (lf 105015911309471) (lf 8781695141208057757862) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 99517413499043) (lf 1614019) (lf 1908937)) (node (node (lf 1695903) (lf 85772107743256) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 14832738501) (lf 974931)) (node (node (lf 47832446984211) (lf 138550008840236) (lf 47832446984211) (lf 47832446984211)) (lf 11879653521) (lf 1646745) (lf 7449862207)) (node (node (lf 10805829783) (lf 16912449603) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 15101305041) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 8412526037914533249156) (lf 8412670172896167502018) (lf 16040943787)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 97318390243469) (lf 53331750363153) (lf 1859795)) (node (node (lf 10330428900450345598996) (lf 105565330604086) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550856883) (lf 53332555767885) (lf 3514795)) (node (node (lf 53328528744465) (lf 15301640271) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860061) (lf 15772442787) (lf 3440961))) (node (node (node (lf 40134925950981) (lf 10201653272) (lf 40134925950981) (lf 40134925950981)) (lf 127005875364007) (lf 12101532526851584983048) (lf 139104127639725)) (node (node (lf 29138736029701) (lf 125354795368476) (lf 29138736029701) (lf 29138736029701)) (lf 91277957943850287122169894) (lf 14698602707) (lf 7986667575)) (node (node (lf 10404368998033204142098) (lf 12482895930) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517749035156) (lf 123709890863261) (lf 3375385)) (node (node (lf 1335331) (lf 126458870415456) (lf 1335331) (lf 1335331)) (lf 34638576148511) (lf 1062977070778040484) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 13422362631) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 1794255) (lf 16040943847)) (node (node (lf 99516071190661) (lf 125355600674856) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605713) (lf 990909030104334484) (lf 16980598971)) (node (node (lf 88521223348365) (lf 125357211287616) (lf 88521223348365) (lf 88521223348365)) (lf 1107986125593821334) (lf 6376087639) (lf 3227943)) (node (lf 29140078338083) (lf 1581121) (lf 1908841) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (lf 95119098552453) (lf 1613893) (lf 1925227)) (node (node (lf 2214731785) (lf 100065759117336) (lf 2214731785) (lf 2214731785)) (lf 1053944579064422562) (lf 15906480269) (lf 1007667)) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 6241869851) (lf 794689)) (node (node (lf 12819095707) (lf 116561655005256) (lf 12819095707) (lf 12819095707)) (lf 1126004372998078618) (lf 1859683) (lf 3359031))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 56627600613411) (lf 8412670172895966150788) (lf 59930565189677)) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (lf 1062946280693907620) (lf 14027432081) (lf 8389566565)) (node (node (lf 88520954929301) (lf 12214460470) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 68725718556749) (lf 3178761)) (node (node (lf 106113677910173) (lf 16912449615) (lf 106113677910173) (lf 106113677910173)) (lf 35738221912093) (lf 59930430971973) (lf 3342661))) (node (node (node (lf 40134926082057) (lf 11275395112) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 15638012103) (lf 16980484301)) (node (node (lf 46731190509573) (lf 98967321215016) (lf 46731190509573) (lf 46731190509573)) (lf 16040468655) (lf 46734814781461) (lf 16577650871)) (node (node (lf 120409073868947) (lf 123157785346106) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680279) (lf 139103053717661) (lf 3490073)) (node (node (lf 87650737709102135901454371) (lf 138553901154406) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228309039) (lf 1892455) (lf 3178833))) (node (node (node (lf 918828891648401540) (lf 14227767303) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957412) (lf 1053962173398220994) (lf 15906709681)) (node (node (lf 117110136348821) (lf 100067101294636) (lf 117110136348821) (lf 117110136348821)) (lf 11879702701) (lf 12618104419007622332438) (lf 114852565098911132447113276)) (node (node (lf 990879889489084564) (lf 13423370312) (lf 990879889489084564) (lf 990879889489084564)) (lf 31339772813353) (lf 123710025195735) (lf 3424553)) (node (lf 24741763391493) (lf 4362477601) (lf 57731139051561) (lf 3342685)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 46734143692805) (lf 7449960491)) (node (node (lf 14026940557) (lf 13087473688) (lf 14026940557) (lf 14026940557)) (lf 59926672416811) (lf 778319) (lf 111830139851395718072385586)) (node (node (lf 1253401) (lf 13893009460) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 16846135515) (lf 3227907)) (node (node (lf 35736342749213) (lf 126457259802696) (lf 35736342749213) (lf 35736342749213)) (lf 35738222026797) (lf 7181492323) (lf 3506487))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (lf 56628540137507) (lf 98531217821735768159698950) (lf 59930162339885)) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 8265082710607389065360) (lf 7852564533)) (node (node (lf 10805780629) (lf 123157516910646) (lf 10805780629) (lf 10805780629)) (lf 93091568025198314593337364) (lf 139103322218715) (lf 3244303)) (node (node (lf 106113677893785) (lf 125358553464916) (lf 106113677893785) (lf 106113677893785)) (lf 68723570745373) (lf 107598678058756990325784612) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 12214255623) (lf 92919001325701) (lf 92919001325701)) (lf 22542605918217) (lf 647245) (lf 139104127590573)) (node (node (lf 86321931657363) (lf 11274838056) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 12544308438262509879316) (lf 1024123)) (node (node (lf 51129505521691) (lf 12885450816) (lf 51129505521691) (lf 51129505521691)) (lf 93696104730989123407855654) (lf 9298167940976811344028) (lf 3326235)) (node (lf 15235063971) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3424597))) (node (node (node (lf 9961593105864873607174) (lf 15033171975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 6241755205) (lf 130857454665904)) (node (node (lf 7822230218758660702340) (lf 109962706092076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751766697) (lf 1843415) (lf 16980590812)) (node (node (lf 1302559) (lf 14362001475) (lf 1302559) (lf 1302559)) (lf 31339772715033) (lf 53332690051153) (lf 3309867)) (node (lf 55528088969221) (lf 12953567392) (lf 15638257833) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 581699) (lf 15638241449)) (node (node (lf 1302663) (lf 15436144742) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 14832771277) (lf 958547)) (node (node (lf 30238650343447) (lf 123156845821996) (lf 30238650343447) (lf 30238650343447)) (lf 11879686289) (lf 1745049) (lf 909407)) (node (node (lf 4228112407) (lf 15302418532) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665770) (lf 12986944728738600452128) (lf 3359023))) (node (node (node (lf 13221568645) (lf 3506547) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 97926681079912863791333380) (lf 16846266603)) (node (node (lf 14027202705) (lf 117657945423896) (lf 14027202705) (lf 14027202705)) (lf 97318390292645) (lf 1958095) (lf 2056419)) (node (node (lf 31337759301641) (lf 126455917625396) (lf 31337759301641) (lf 31337759301641)) (lf 12550840499) (lf 53332555817045) (lf 3350935)) (node (node (lf 53328528777241) (lf 14362992726) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860085) (lf 15369789603) (lf 3350935))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 40136939708425) (lf 15906726061)) (node (node (lf 15944596496389) (lf 116558702215196) (lf 15944596496389) (lf 15944596496389)) (lf 4228243495) (lf 5839151123) (lf 974903)) (node (node (lf 32437673631771) (lf 12482797626) (lf 32437673631771) (lf 32437673631771)) (lf 12148162724) (lf 139103322218709) (lf 3211543)) (node (node (lf 123708011454609) (lf 126458199326806) (lf 123708011454609) (lf 123708011454609)) (lf 4362592303) (lf 130307766132901) (lf 3490121))) (node (node (node (lf 7379454313395251101828) (lf 12886007872) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 89464347826477860678582280) (lf 1679555) (lf 7449960551)) (node (node (lf 86321931657349) (lf 116559507521576) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622121) (lf 14832803989) (lf 8255135803)) (node (node (lf 88521223397517) (lf 116561118134336) (lf 88521223397517) (lf 88521223397517)) (lf 855784546461073558) (lf 6510338139) (lf 3391779)) (node (lf 24741763391523) (lf 864796144299262110) (lf 9076843046387410583718) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (lf 125905692565667) (lf 1630403) (lf 1908905)) (node (node (lf 1695919) (lf 92369177608216) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 15906480325) (lf 974899)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (lf 12953460881) (lf 1008923978503880856) (lf 14093861976347205419070)) (node (node (lf 12819112095) (lf 16913031292) (lf 12819112095) (lf 12819112095)) (lf 138001528610971) (lf 15101304993) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 8412526040113757855876) (lf 7822338331541218279556) (lf 9224444023324234498218)) (node (node (lf 1812111379) (lf 138548666662936) (lf 1812111379) (lf 1812111379)) (lf 130304007577765) (lf 12396644407632502292496) (lf 1859763)) (node (node (lf 10330428896601853558792) (lf 12214362166) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12282388643) (lf 68725987057749) (lf 3522821)) (node (node (lf 53330676293657) (lf 15302516836) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 8634112179769926238370) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 10469212167) (lf 22541666230281) (lf 22541666230281)) (lf 6715398561535624495238) (lf 12101532530700077023240) (lf 16980484325)) (node (node (lf 46730922074117) (lf 126454307012636) (lf 46730922074117) (lf 46730922074117)) (lf 11879702699) (lf 14430134419) (lf 2023655)) (node (node (lf 102815008792731) (lf 13893058618) (lf 102815008792731) (lf 102815008792731)) (lf 12148048020) (lf 139103322218653) (lf 3408153)) (node (node (lf 2617548835) (lf 138553498501216) (lf 2617548835) (lf 2617548835)) (lf 4228341815) (lf 1044961022799544484) (lf 3260747))) (node (node (node (lf 112711552868493) (lf 13422878792) (lf 112711552868493) (lf 112711552868493)) (lf 97318121808009) (lf 1925327) (lf 16040911023)) (node (node (lf 117110136316053) (lf 126455112319016) (lf 117110136316053) (lf 117110136316053)) (lf 35737416572945) (lf 1761367) (lf 16846250171)) (node (node (lf 121506840682645) (lf 126456722931776) (lf 121506840682645) (lf 121506840682645)) (lf 1107989974220062870) (lf 52232909938719) (lf 3309863)) (node (lf 55528357404707) (lf 4362592317) (lf 57731273498697) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3539307) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 46734412161093) (lf 7449976939)) (node (node (lf 5435957257) (lf 102264782405656) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 104576584825608357357961242) (lf 8389402689)) (node (node (lf 12819095703) (lf 117661166649416) (lf 12819095703) (lf 12819095703)) (lf 1126004372998013082) (lf 6913040483) (lf 3408183))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 30239724216359) (lf 56630687899719) (lf 68726792478765)) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (lf 1062946280693907596) (lf 15101206729) (lf 8389566549)) (node (node (lf 10268893333) (lf 13893025846) (lf 10268893333) (lf 10268893333)) (lf 1482805) (lf 51132995575837) (lf 3293449)) (node (node (lf 106113677910169) (lf 16913129596) (lf 106113677910169) (lf 106113677910169)) (lf 33538661785629) (lf 107598678076773038304280644) (lf 3211591))) (node (node (node (lf 79790579942186610048679940) (lf 11543830572) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1384489) (lf 14027399365) (lf 16980484269)) (node (node (lf 46732801187861) (lf 100066832859176) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 51132995510293) (lf 2023657)) (node (node (lf 981871590655615122) (lf 125356808634426) (lf 981871590655615122) (lf 981871590655615122)) (lf 30239992635415) (lf 139103053652125) (lf 3522841)) (node (lf 11208532131) (lf 4228309023) (lf 57731273252903) (lf 3211601))) (node (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 1044928033423917192) (lf 1679437) (lf 130857723298000)) (node (node (lf 117110136283269) (lf 102266124582956) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783081) (lf 12618104422856248573974) (lf 139105067180253)) (node (node (lf 990879889489084556) (lf 1695939) (lf 990879889489084556) (lf 990879889489084556)) (lf 31339772813337) (lf 1008928926708908190) (lf 3457321)) (node (lf 55528357437477) (lf 96716463925156082222497824) (lf 15638257893) (lf 3318163)))) (node (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 55530236715013) (lf 7181459499)) (node (node (lf 10805715081) (lf 109961363914776) (lf 10805715081) (lf 10805715081)) (lf 59926403964965) (lf 909391) (lf 2056439)) (node (node (lf 18143619768341) (lf 116560312827956) (lf 18143619768341) (lf 18143619768341)) (lf 3691405347) (lf 14832853147) (lf 3252619)) (node (node (lf 35736342749209) (lf 138551887888456) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026781) (lf 6913024035) (lf 3522871))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (lf 56628540203047) (lf 7896134315035445444742) (lf 68726792233005)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 5839167571) (lf 7852433461)) (node (node (lf 10268876937) (lf 125356540198966) (lf 10268876937) (lf 10268876937)) (lf 93091568007182266614972436) (lf 123709890977949) (lf 3260687)) (node (node (lf 106113677893777) (lf 126458065109076) (lf 106113677893777) (lf 106113677893777)) (lf 1564735) (lf 107598678076771388835266596) (lf 3375433))) (node (node (node (lf 92919001391241) (lf 12214919222) (lf 92919001391241) (lf 92919001391241)) (lf 89462576903014139050622984) (lf 745551) (lf 130307497500845)) (node (node (lf 99516071190675) (lf 13087604776) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 12544308434414017740820) (lf 8389615675)) (node (node (lf 51129237069845) (lf 13087801408) (lf 51129237069845) (lf 51129237069845)) (lf 93696104730989123407855638) (lf 9298167940976811278492) (lf 3490077)) (node (lf 11476983971) (lf 106115691372719) (lf 108203214782563847118569510) (lf 3473749))) (node (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (lf 32438747504683) (lf 7315497029) (lf 129757943038128)) (node (node (lf 7822230220957885309060) (lf 11543371820) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 97318390276241) (lf 1761481) (lf 139105000063196)) (node (node (lf 2214846491) (lf 14362894422) (lf 2214846491) (lf 2214846491)) (lf 35737953542185) (lf 6510338141) (lf 3326251)) (node (lf 29140078338053) (lf 106115624206496) (lf 15638257865) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p1717922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118a59ac50501f12cce2cb85f115d22c042dc4b3182661e2c19e4b2f862e0e6c19e47cf8d7e1f3a596c31506c112b6256844e965712fc20d84df14ee16da594c59d0b3e27824ffc6b70a5e13721e0c37b07820c741fb89ff162d2c9e34984dc964b041c08189f2964707ec590c315067d28261d38a08963f08c41b64b1d87020d0a52bc41b14ad2c6e19f8a738d3613723bbca730eed2b0635b86f51582137258cc69f13ed2c5e08586cd06bd20ee21b85dc900f0c0c17980908eaf20ec4034751905a1d42398c7310ead1cee39d807c962b0c5c0fd838306722c4e3c58132962303d41a4472b8e561dda587c66115e527ee355869f002202cc4fd836d05ba0daa586c19b077e0ff23bac82d0ee92c2e10d83469613032c57b4b078d3e1b62582c52509b5045e08b836c8f9b1f342314a278eee207c3a947db944e1f6a581c5c1160329bc3b94a578b2e16da410c597097e1b2426f8a570fb2210441045818b0204b257fc0d715fb14c457c4a6794ce16f257dc41b14a12be620d84da95ef069c57ac05502651f3e06884de8e43118c39087ce95e701cc15d4af1846e0f2c1ae47558ffa1d524f2c6a70b4a279437c4aed87462bb2577c28d05712bb618b8a1a95d71b2c11d835c95d317c411d8260955f08ec2f98264955b2ab437d848d155d13262a084c895cf1afc06883428fcb21043f2422f865a0f641ca4229845200241174ae58d720ee419d4ae3816a2b8628f815695bf070c18484008e8b182c10e82768e33028c04840db8006036c38c882f0e89132626484ec95bb087421585ce95b719b433b4ad98cda16a42f04ad785f2024256ac6430b4a172a569c30f05f60242568c31707360cea567c35f06ba043411f823d13e52b36418871a955b1c0437e86450caa2ab2565c4bf09e5025e226809708952b26068833d0d36137a563c6e3070d2b1634886950b7a27be4f7833a95870b7c16a8278958320e43eec82d0fb92afe36383cf06bd1d7e3af8091029e0f941ca475f85121d7a55ec7cb08c51d7e1f183928e5b1cb43af4a8387362a0a55dc92b074623d255cc64f12d91cce39987a107112ade14583988e4f1c9c3e94a7987b629e254ec18b072a0e640c78a9c956b0bc40484ab3837a050a558c71511d52abe3748aad8dd611d2555c50d12312aa613c81d704f52a9e1ec836a954b289426f4aa385f209e2550c3af0766243254fca2506812a16542891f0d76249254ec2d901212a6e2d185ca953308341a64a978cba173254ac20d068d2a4e32785cc952318c429286f8951f0c0432b867e951b0c0413d4a8b891e123437c4a898a122a1e38a88a8950b1af435f89bc8f7720743dd4a8387820fda540ca010bb929fe35085cc94fb0dac34f83949077207c41d4a7b93de16f253cc3dd012129de403881f0fbd0dbe352836e94eb0b4c0c7809094e71cac3c747618e621d823c1c81f0f0529c617b809094df20dc4014a6d84120d1a535c329068d29a632b86fa94cb0eec29c86f48f1b29943c64a678d2e137a532c82d0f01298e19580df06912986180830b11f129761d88a5d0672297e4ee87aa94bb0ec41fb4a5b8dda0c9c1cc4a59864e0d1a4bdc97b002d295e25f86bb0d39295628488a894a721dc4d1809094a312fc26f4805905a20124a4c94910c6005a51ec30b04f128be185867c93b728bc4ed89950d76266c51ac6030db128be4ed89950d76266c35b899f10de264c4ba869f0d4a1b4437e86fb06920d1c3248a2f13ca037c2874a3193fa1dc22d3c5a70b9d276e27d899713b628f24f4c6a50691276e08e8a3910de25d42778a351266042c4f480f501ee230400b832913b623841be80bf0d0e1a042818999034e04b4518874c93d328e4437899312ea0d3c1a48a2f03b61aac358899b002e1ad4018899f09da1bec32289e8946b0c943698a49068e0d240eb8a34949f140c4cc4a4d825a1e563ca88410e99292e03e84630e7620c43e54a4986d20db40cb811a948f1a941a54a458dda290e2aa86fc9483140c51fc715133128f6283889e94771b3c2fc86d894730cac07283488f3f1cc43cf483f908220fa51bc0f7069d276e1a3834901ca276a51ac02d002d28ce192836a946315a439987e509e528be1088225002d1e664168798945b21143f4c82d0fd128ae11d85da813b194c18382bb013a19fa3c9c7310f25175e1b085d709e928a6097878b8f16289e41b874e944b1f843c84a2390421a7239ac30b036e100202cc07d00b21ce44178734944303d41a64a1f80da0aea50ec7bd0e8701f43938742943707cc19d4a198772285e100833a942b06e40e380909427180c32985cc942302fc1a44a0f83f60cea506c3170dea0cf4505c72910711f8639687e094130c5c19e4a0789fa137425f8996940b0aec15b81d9052920d641b883494071b2c2cb81f7047616e42ed8a0190022036420880c93ff1ea44fec8410f2927ee00b825101660db24fcc007002208aa4fbc60f0db127d60b1816100d605240a389f3800601f438d88310e751c7e001871d8e3e1c724f8c5b913df1e3c4f6c81f100d27ae18a833c93d315042a8847493cf20dc3ed49e58a7a152c23a49e3817e0d324f0c00308c61c7441587cc8e531ca43c649df89760c3433e49dd906e1e2a4edc2090432005a4ecc94b12ae2544271c41b09b1136e26d868709c5275e1b9837b1125) (q (ReplayFast.packedGroup 6 0x2c40b4ba5802a004c005881e9727253c5c94ba38d7e034419e4b93973e2e4a5d0c017170f0cac07083488efb17d45c3400380061df41434b9f8dfa1c0437486eb0cc2002a5cec5fb0db12e6e00980150fd92e664fe8aea93c707944f14b9795d628c41304b95802a004c4124b938dfa1c0437486eb0cc22e4600a801312912e3600a80130ff920de00a883696a308dc5a84b7f821628725b3c27f13e52d461198b24957b107426d4a9d8f3a1f1c27a4a1d825e1d344fe8abe83cf08cc0f38264887b126c50e843c93f70de41bd888e9307260c459839d1171263e36786d1138d262e2fc85a30b9e17344c3c48f085d260e1cf83b511ed25fe1408ac692f71c0437e8b070cea100a4bbc1f704d125d6363835c92bf01b41594931930226a443e89f2922f0a2c3e5801489730cd45bf801281530c0c25c80a891f70c54428833d11bf27743cb45758de2148a0aac6f102aa15d429148bf866a0ccc238431986320c6c38f489d8922123c27643e5829e0f941c842f385e60c0c43bca790122053c1c845e98a3e1bc42f4887386660e62435c8b103f62332428c31506bd210618a835c8bd31bc42388841066a0e622f2c5e50d4217a2420c15508e120de0098828845b0adc15986470ca60054005822c90632594146800b12ca0a2c1468013103d20be00689fa905b021c54e482b8d9a2e3200bc87f002d209e4458826904b2134412482390be208a40fc867103d205e42d8816905321dc4bd481190f620423ffc8870ffd1ff642887fc8fef220c3fb47f190aa1fc23f6c8570fd91f4643787d088eb21cc23a440f808a103a221c4a3088510fe251843e8883128c22047a790e61e9a21ec49b087910ee24d843a8873126c21c443d880e10f221dc407087510e6203843888eb21ac23a4015802a11d2005c00b08e9004e0098474802f260c00b4827931e005a412c89d002d208e4988016903f257c00b4817922e005a408c97f002d1ffe4c580168ffb22fc00b47f7930e005a3f8c8df002d1fb647d80168fa325d400b47a792ee005a238c471002d103e20780168823104400b446788ce005a206c40d002d104e20980168e4b1e9c392475d8f4e1d72231c7f708c501f63fb807c80071fdc00147378fee1cda2d0c82b0b411db6415876c8e9320ac3a447b990561ee23d7c83115791c6e418871a8e5f20bc39741d58f5e0752010c7af00411dee3d7877a8f0b1ebc3c247c3905a1f0a3a0c8370e811ce641b87388f4720dc3d147c78ffa1fb23e2c7fd0f8d1e1e40f88108ed3207c3e245179082145a166c84105991cf6420873c8d3b209434e4767904e1a723b2c8290d391d06411869c8c43205c31045a18ffe168228bc7f10a2d118e3e88462859b1e1c16641d58ed2075239ec76503a91ce63b381d480fb1d0403e472f8e7201f2391c73d00f90086397802080071c8c00147258e4a000a567c6c9159d27d61d489f493f7004c4fd4b2580722c92410c6bb1041299e35d8a6695931afc564475f865a1d7a503c509140d2d2e1818b668cd7127c3354b2988162ca2595c6bb16552ab62068aac958b1a0c5624a9d811a2a72501c5f11405016601b805889ab1a1c26a49e588262792541c373150529f61968a7c94331ad450c4aef8d722d2a504c6b914112b8e3268aee95330ca454c4abf863a2afa122c03b0489090601d8240848700ec12145a188161682213c405084d15ce24e8572884b10142124057806e015a21ec03d087910ee01e843a887300f421c44af893212ba088c03902212a562538b5094671b4c519457786522a52217c40d085d019e01f806680c700fc0314065807e019225ec4a10979046e020811a8233010408c42538086094a128c04304a1093e021824e84ab010c12a44a5894a15da216c40d085910c620684308867103421945af882616ba2bcc4a50af1110e2078442887f103c21f4671894e19c2220c40f088104ee01f813a82d705ac5714b8f8b2e176a5c6c4bf159b042c2794397872e01f23a3c003159a1d1a5c5c45b13252e2608589528e371c6c0014b87883611325c2c23b04c91e963d787a48f4321043d04a75814629d2511c84114450bd618382f50121206e11883608f971bbc1c9471d829a000c38e87588cd7118c33587cb1062206a3bfc38d05651c9e23187270efd29ce539833c9707124424982b690c7253c4314b81865a2dfe377828d07252df644781fb11552dee24384910cf52de632985d296ef0c3c25d867a96eb0eec1d388b8900720dc40185c096e715c42b68a4a96e3135426c476380fa1ce44178762903b199433c473f810602041f54397903a1cfa1c8c3970d560e425b7c1fb12112db618a8aea8a3b147428f839496d725542b4895296d3196433d4b67838e100a21ac40d08691dde19f877704c12d965748777067d2d8e171867a89ab1a5c26a85bc96c312fc26e4b5f8cca19f25aec3e107be02425adc20103e623b25acc31514352d5e1848a7096ab129c250867c96a712fc27a45618b4617822aec56108d21572431c86301212d462d185a50ce12d3e10e85cc969b081c14582b296970c5c1d383408acb13142b284f08f6720ac3d94b49820213d25a3c44b168b13c45a1c7e50f7d2d0634f8b3f8caa1be259ec2fd07f504ee04f80230276019259dc025069d20ce4068832967320343b84b37867a289426e47d38fa6) (ReplayFast.packedGroup 6 0x29dc2e042d785ae3322660c6bd040a0cfa00ec01b003a3302668c33502a20e52667cb17199b32644154ccb8d8e0dcc06b8cc69993077c1484ad7861a2b5a663c3b1078a23ea662c19702312b264ee89e71591330e01680f8954f0cb45534c198d760e0c0fd8c190d321a5c660caa5067d307e085812c896f330406585ed0bf6183c306860313aa23c44cf89d300aa106c2cb8c1f12861b2c11d837d096e04bc0858b6389fa272225bc5970d761d343a78753101a29bc39587690bb616dc13384b70cca18c45b14c1f8836032c6618c1f18331aec0fd8c18983f1aec60f4cc38d760e0c60fc92909fa307c4e485bd14ee2942660ccc1139d2f765ee8a3299831b5c29880cb0bda27dc2fd860d0c0623c44ea899f13a6165c57c841b0d762fd43ef837d070627b44a18929183e16f264dcc9b197f063408c4cbd84762bac2ef8cbb8f0e1e6a65cc049018e04ca65bc32506d91f3626284c713c115be27a84f7098e1c7c3e6856f0e4532d6084810513e52e6618f83210e352da60fb8ae916661dc43448b98896b1b2c2f984b50d321a5c5758c9909e112d6365823b06f2177440a88130f3e1f1c575869b09e10c1e18384b516d132be1be8cae9967286c0f9878f0e562aba658c30507fd32be02a85f30d9608ec55781e706c2099c0fa82eb164932062e585cd006210bc23584b3190132b6368850e99570c142014ca98c762fb2653c6cf0bce178416f824e994b137c3ed812e9947106c2fa8ca18b6e1a5c26c4c9f871202c41c383890c3205343ae87d2993b0e1406581a515e9326e36884f90232065c1fe4a9d953a0d8264cc7c70f39325e1a4834f06560ca411082250fd932564e68c9389fa271a2e2c3250da617e45e78c35044a171407c882f0d65324648284fd120d31fe46780f118fd323e45b80f11045323607887d099170c941a54c898ed21f7a643c37d070a24b25ecc325179e0d24016820d17b132165ae83fc990702fc26f45178296145a640c67f0cee0bec3384c7f919e03843ff4c7d8986137a054c06d015131ee07880e1105131e616482c304c12bc618e8af0879b0c7408383cc98ef1a5c2ee4c758f9a166c38f4c39868e0d3c1958329187131ce1108346903329bc4f3842303fa299a320c32b10490e861d083a71225118e3208463103131c626084d898df0684083813098db06141c44c6b91960384078801698d30cac4114c678812101426c4c3d8b3630f23dcc7b91866292a632c9ad130a22045254c638dfa318638086550c8a317e3758c2698bb1f9427a4c21880630841fe4b5186ba2d441af4c5b83561c8a5f2c4390bb912de25484b7133e01545f24c59809207f4134449780e6125a62bc2c706c10f361e6835e98ab26dc00a800b0026209a629c6eb106f268c41b47b18dd61ba4451800b0f61314632786f8989f1ba43758ba49757193c5d54c4d85d609a2625c655174931260808b1e975726bc32a801500162eaa623c64f12493116327890898871ba43758ba698830c5c5d14c3f87ae0f5439d4c3d83d616e261dc0e1187303c44a44b95809e06ac09947b191461ba43758b948e431ec426e847d0e4130de07080f1104930d619283488fe7104420986b288fb137423e84de8e431c843f9853a9867102420284de965f197437f47b18982144c26e456781a22cba28bc4c10a4e159c28b47478e8e04423b1c72f0e761ec438d84c309ba137c23e842683631d8c0d84c318812102c5114c2f864607ac2cd84d51445309e4728c26908f211c3c385d8985b087c1a74c2b89be136c25f88e909fa14c44754c298da61b6430183250e022f3c37e83490cae191432a86eb005a00541154c278016005400987f0984b1b8c5114c23824e13d2610c3e115a5307e0f28bce983b130429384dc80df01bc5024c1b8dd2192437f4837801620da60cc5bd101620243c987e1067e1a6c3e74c1788060ff41f088069817273460589c6982b304447a4c139266304636986d8974b25945d24c0f89fa25a2606cae70f162bd2605c4bf17ad2e360058b8c98131cac1344b6f83e62dba3dcc039006e04ba18cc7b9063210e419f85d9180f1e1c3c74c05878e0f243914c038b2e17c42dc4bf5819614c45fa8b089803106c5ffc44d0b7a2ff653787c097f71f7c4f685bc97f32fac5fbc80b0b792fd63a789e715f12fce37e86450caa1bac5f14beb8ef61cc45f54bf18cb619245d34bef8c622fb25d3c91d174d2fb60fb85b897d70c94134826703ca08c41a5836d017e04040974be986d20db40cb8be78166046a5f2c41b08a106be0d781a511952f8e49b80150016004c4114be189e62f7e3f2874c97bb0db416e8bdb83ae09425ecc0e1103d2f5e065853109b92f5602a896097a70b741284bd1938a07dc4824bcf864a0d1a5e6c0c501b22782516ca2d09e12f2e293852d0fa52f2608586cd063a0df43c4879113fa1f943aa8b1706c213d409783cd079608ec02a804f178f1c8c3dc843a978b1b2c11d85f11785160608584bf0f121e443f287550fc216025e1c5970bb91606415858109b92f062fa841b14cd2efe30186789723002c5c84bbd8dd61bf25ddc6570e012ee646f833e976f18c43804bb5809e06b40994bb38502167c39e4bb1809209925d7c2eb00d20a925d6c9010caa2e6e0058b9a9757004c3fb4ba9923a1c0437e86450caa1bac5d3c0150026))) (q (ReplayFast.packedGroup 6 0x180436c44cb862a283a0fcc10b06fa3394134819b0ee21dcc1fe89fd14de0efc2dc8699162d03fe0fc812101fe2c34306850f129e3404322865515ba2ef45c840ff81fe255c3018b0c81ff2c34690850712a214344a5841b01fe23640fc8953097e2c342f6820b0d9210dc2cb84cb09e213363f387eb14de1da43c385bd089a09742ee44cb83f204845b541f983f2140444b41f983f213ec266863101fe047458688d906fa0e0c4958911179e30d437d84cb005a03e42fd882e899b07e427f894b09f6254408e8b0d099a170c4ab860b11b20df41c1892b12222e4c2e286a90df5170e2e18b0c899b07e427f894b09f6254458684cd12ae170e307894f11b20df41c1892b12220b045e781e51992149461444cd8da2182c67385c311b21bac266837d07061acc4958325122107e658681f90c1e2362265c94f0e021bec2a28557099503fe3078b0c81f703ec00380fe90070c246428b5d036a29c41fd4309837e0c2420142c1817e034461a891083f307e449584ff09f6252c4a8880301a20b04488480384ae2c342f6894f100622e466f8957083630644888bcf129230a266fccdf0dfa1c043758ce699bf253c2a2855719c530ee37486fa97272f3c66f82111875200e5868121172625520fccb0d024225540fc891109f613fc4a8894b100622e45c9cbf51a09200e1608b0d0bda082c61c81e5129225ec380819b0c62171c57a89570e9e106c401494983ca2c344a785250a8a155c5c886e90df618c42e38cc912ad0b064a780bf01960d2445c86ab06560ca437e86fb129215142ab8645001507e60fc80d109f625420fccb0d03f218344a541f98242255458685fb12b217b41058947129a07a45918d0483d30c5411d86cb00aa34943c487910f1e27f43aa872b15d62ed4557826703d207e41608b24961b345c608892b1a3e244418a81210d962e4c286889706ee13fc4a9810b0a0a25445b580d1097e333c5868a9c9a4b0d843ca812e9727252c608892b0d96347c4888121160e1b64368895316d610dc5c94d078a62348a5c9c6fd0df614945c98d2512a2035c25f88b909e215143f38ce713ce341a692c5070aaa225c06488b89727149418a820b1a46254428385411726225c67388f706ee042c4ab8201067e347427b4d23897e137468184f09a3f3044495812104162c1c36c86fd0d4a1b0436786d10a4a0d244ac895316d602fc2738951097e13743ec87e5105613c444b84370a1a252a681c9e70fcd33ce06885811645048609086d90a12347a090ccf312ae13f44a9850312a214244a58d03024234862fd89589a3f1b3c4ac8cf312ae140c4a884fd12a6252c0908d038c62340a68ec7c70f21346e32a87009a3301540974d1792b2345636786d89a271f843ce41218bde0482688c0d111f5343e2db8cfb94ee1362090c4370d9212fc105859708362cac2db880110121f943e284f5089a048467d4d0d81a23062685c7db0259342651187889a0f12fc269820b13b1340e4a786fb0e021bac374854b1721132e3748b908417253c10589510d6e1aec4ad89570c062ab2105c20b12221ae435e895b12ae193c680420b8416132c07280f71291082e1058d0312b61ad4682c60312ad2e4e6808b930c9a2b72681c20b0c06255c35d8951129e340432a864515ba2ef400a4d018df61c043748adc8417082c44b850712a21afc35d891112ae2b361948211068d2a762798bdf0259082e10588d90d121a0436c86d30d9e1b44495895912a60df4085823b153a0d844a5879d0a121f1c566420b8996082c30589570d7a1aec4888d0112a1082e10589570d76254435e89110996340607b80e519d229ac4a44ce18e2a255256ec94f0a823382105c6d90d4a082c4a886bf16162442105c6d90da2254c369892b0d42132c05f850309d2141c56e89550b9e225c10d820b02162b3448889490fde0ddc0718731117233fe0d3812c896b10dc25a4aad8c9e1bec55686a70b9533f63e388128997132c4a886bf12221aec4ab8cdf86920cac1948cdf069d2f4e5e98a3299f7142c44b4cf98436182c1a586a50db133de3d683f699e7253c67986eb0dd2339c5c88cf58a961c02679c6fd0df614f46734cf18bea0154672c269144e04c2265c4cb12ae1af44888ce50d620d22674c21904122522672cce511b227dc26589570d7a27a44884ce58996255c35e891119ca30d44954ce599d2141c44b85051296015426589570d6a256c276850312aa155445c81a709f6254c085837d19c933a626589570d6a256c2728bbd09ca132c4ab86b512b6253c6748b9119df1ba437e4ce98996255c35a895b0d7a244454586ab0691132e26589110d72256c674854119db1bac6284ce9899633a44a784291722244435c895b0dd2339c27286f899d3132c48886b912b613246738ce919d7180c2e54ce98992253c35685a519c213b2673c94f0c92196c5c84a9d8d121a1c340823b086e2a72672c1310e9a1f9456644cb89960d3a60dc5a30bcd132e265895b0a061c444aa44cb844a08444a484cb129e306c2a0855119c72e443748cdd8c921bea60dc94f1836337427686eb08522e42670c5511721337e1128948959b1a1c340895316d62b3266ec4ed0b921bfa66dc6071525336649586df1285335e512833c99ab1a3425f84c30bba1c6c3db843899a72e9c1bf8c2699931aec20d85f515f2) (q (ReplayFast.packedGroup 6 0x184c451884d0e2a226418586d90da61b3c030c0611ad519061a78349041208643204a6d865229b261cc0f11871323e239855a918b1bb44624c3984320d3a544c8b7170e0d1c1a48209191d123e309848f0a123044544837b0e2a24f2549c21b1525123e30986d90d3e1a9435085090a0a304427f8d7f1872123c4b4896b12e2259c496856910561f9c4f38d010d7636046c1c5250df934064b68ab91a0136065088b609aff123c44c4c398a1235e4247c6130b863044185848f041230e413c84590cfa19fc311867105c20fea247c6130db21a941a34435891e10d26bec92306ee24f26bdc63b158135e6388896a9aef1c4449e4d75807e010c13c4d738c2630426b8c38112cd35be1ec83fa9a0b1f643f2856910550d961bb861309fe1424282885b123e24846af8923116a12fc085856900c2032c0d384f3013a1fbc1e7831d0e621e7c1b2812b046234126b6c6130dfa0fec201830902de0d2442d8d5f14f235ae1fd84030e7e063c04882dd05c209e422c867c80c30fec53c83db00c235a613c8d67955209524ebc9d71129045619881149acb24ec1bb89209abf24741bb8936822b2d7408a4d5d9aba357c4964d5d8702357208ac1150121358e33f867d05be188c3384d61863a0f3c1b24d5f92260ddc44c4115822a0daa6aec9d7121d1b961cb875b1496053437283888327064c08d40cd819a012c0994d5b9ab6236c1c0888e9ab70dfc1c188989ab3355c46d837311ad355e1bf83751259355629c8b609a5317d46944d5381ae03244524b8d87760ec44b841178662045a462c32707290dbe4628b8c86cf0dbc1b3471983161c626a8c6ed0de231520f1c2d905ba078a6a7c08d011e0faa6a6c3a90711352e47a8d4983e6235a59bc6bf166d121624283609a6307ec18d80c1067d34ae26f86970b6d31d62cc8c749a4f18c429287009a431db439142c385860afc2ed4c8586761a642de4be18bee2a6a5b5c1fb0b812bce2ab8b3e92a70aec1598647052923660df88d88bc70c2c13a45a98cda16a42f1494b86022bca46cc1b501210b060de8402841731dc27840ff8d261bd204ec2c112563214105837712220dec4a2809d11b203fc4ad871117c2170c4aa895909fa140c284895312a2252c5b58d179a063512689c34b00460192105c0ff12b6082c6934ce9885e11ac56e420b813a23643078be1013a23642e182c10416011c13c8aa91873095416e83fa97c3027418588d8841703fc4ad8d27013a2364185820b1a612e4e01280648417321407f895b04162dd420188b90336140c4a880cb0a7204cc3a789e716c213f44a94b6b96d612fc07f895b04162d844ff853912aa22e45bac1c108052dae04e88d9017e0d3c1a4832b19d128a6085831501a228a45d1456b834215ac5f08130928f10dc27b409d813a25642fd809d1a2d135611b823313e5121612e812e83d30c1432985cb0b9a19fc1118485085d027664282c112560df407f895b0d9608ec04e85090a0a13fc4aa895112a612fc297810b03d224444a3836106262dac3ec87e509a92dae1058a1109b9251e160892b190a1b2c04e85090a0a254427f8953021612fc3ce87c709ab2dac27941e982160c546908d1306c10276160892b190a0df411d894b0be6328c4a986d109f613f44aa81e912220c5404e41e992a2321402a82c112560df451a8b9309aa22e43b9826503ca30e204ec2c1125632141be823b129617cc651895309fa255427d89511a56251407f895b0416251c4a68d2901a2255c0f4860317460cfc1dc8b7503ca23dc1828653013a2bcc25e867e99471b2c0858437194613d434d869706c232ec2ee4ca38d961fbc3f5879f0f0e0d8434c85dc93b3340c5b0486197321cea26ac0ff12b6254429789570bea3214222820b10c2251c4a689e714de2be44ec8ca3019e030c26084d50c72351e31981eb13c13516365810b086e2d4a6a1c26714620d8a6a0c12f1a7f030c067871a9a7b2e641b04bfd8b6e2ff42254d3b846234e60f282749a6f203c4f384d89a6b1b2c11d8aaf088e1772642cc85112d34ae07f871312b5339620d8b4699131c242ef4c858a1634c24a4c7870fbd0b0610586d3182227dc3068a350bf623644a5895712b20b0444b85070a02142c642894912a10b0660885fb12b21b4c51a89570c1a252c4fb88d90bda0154672895509fa140c4a98951086e106c160844d191234aa699c381019206945898b1c9a6333944aa4ce1837e06d45ae8ce09a5f1b4c696c60b0db134ae07f895b0416294426d89530a5e13f44aa4d2988363432693c7131289349655283429a4312fc06889fe9a3f008c01682769a0b011c13c4d0184361732645c0bf191533ce644845099cf0df46794c85946a255c2838c8499cb03fc388895a8b4f180c2d34ce399fa13da670c80707f52936526885099bf084c1a34443888613fc22040318062172a58fc313163d321620d8950985312fc2784c198896176440687be981b03a41a44c038d2e17625e6c10b162e1a6c2794b938db227dc30188d90c1a255c5fa894a97231b4c4fb4b0d81a2303256ec6030b96121416ac67f0cee0b543384a9581922bda538c67f0cee0b5454a412183f6300a07fc0ff128a04846704a0f8a4e14b45e64031806210ba4a4c9530d9210dc25f84cd16d613c2266c5ef0b2e13322e2c31501a216045d145c38d9e) (ReplayFast.packedGroup 6 0xdcc66345c586ee1712090c6bd024134c635e8d3089970dd42654b238d7a2c8a2b3c3810acd35b625184a70bc91d8e61987628e431274390448586fa1212679c6c919e5335634b8cd4985f1aec6174b5186fa2d42650c6b7194134d62f98d3499670c546594861806e2182202c4051b412c6e35f8b1a9a571aec6954a4d86ee293226ac03b09a92f363668bcc9a231afc6884cb5807232d265ec6cb1979007606c801c96e712745b94cc78d8e331a5dcc37717712f0e3648bc2822b003408a4ce78d76339a586c383161934ce1d88d328b8b1afc2e247cd88121f3248bc333122d34c61c18d3099971ae46b944e99a5e13a2514c3771451252e32c894a89971af42654ca98d6a32a2591c37516452e5635f8cca8dcf0e145ca45678d7e159a054c1c70151145e373851697670c8c5d9482f800e20ba67cc37d19f135862f78d6c975b1b1c6b044cf823a049a21ec03d087905562678154905b195c5d646d5810220b208bc6d5022d2f863278be098f703d463d4c3781d230da622c65718892e6e4808b9a9aa31bbc6a84443808a110a220c04508812186027804910c12ee618a86bf01a22ee41b04da3962e1d963cf876494af106c34f86fb0dfa18c42928cfb14ad25262cb86bb097e10dc20d85dd1292137a674c22519d2172a3a2c05d0e8a09ec16882549b3b288c4004d9b81da08641a54d99901a0d4a6c9c37519f1362614683989b0b237c58b4d698c9a1bea6aec10b19fd1d5e3ab86f499f308ec67c4d1f80a627ce02689f29a271af420f82050b7933e62f98ca299e710dc096874d0e9e1f944ee84f50d0e0cf263bc7310259308e2cb85ef0b71300e1ed839903b20a42524c569199d0d0e192834906da02fc524433986721a241a14bc38fca203460184f4968b0f64196836888ab115427c4a898a4a2be2524c1010255261e1ec86ed130d10fe6af8a4887c7011421f4249865a09241f1836893af33cc26c4987865a08bc05d836a9077155c38047e98a8a2fc23e1c3fb07fa0bdc46c47818f02243c1be88d48f030ddc1c188d689d3182c696821b19f21a843c085cf0b9a13a44c347818012008c68f802f04f6173c16885a304a91dae0658afc8ce7165411885e686a717bc5e1430d8fca13c217cc15102f109de2f785971075049e6b4860f00c219cc171830d06022e444eb86d90b861a9436086d11a26366456b817d05f208c413b81e50412086410d8127113e229c4568899112a22ac21b83530bde165c3b58a870a06229435d8d9d16a51dae20d847b9aba2292093c60f0db21b442e18c771b12364c6cd8da3125a23d4093841b1b0a140c3f441278c1e1b64352892d0f86170c6c98d9b0b2e17bc3688d89086e1b043b585d90cce049c31e85bb101620243c287c5054a11ec225476b901e204c53787c50f8e16f422686871845049e30786d90d4a24b43e1892f126a170c6c98d9b0bde1b446c4843700761b0434f82570cca19a43b58241024e074c3c082a30c6218ec33b89430df216343f4c7151b0d1f0e1da8a88824f1f0c3f48097089a2dcc093476b8ed61dbc3d7807d0ada13145a280969b470dec40f8d9f147236126d0c419083e27826cfc5970bde106c35d8d451b3b36042de4d9990ce217c1bd884c9a272594451837b126d0be63078d691722275c36c86d10d821a942e18673061a018417c827703ca086c68988ab113e229c45688990bde165c21b85dd101e29bc38a88a90a0622946b1c41b0d7616f2689cc771b12364c21b8d9b0bde165c09185dd1b0a204c28187c71b0e15a427b810b0e2a24b2091c43708361aec2f78597024509de689827685f335a45c889d70b8619cc17c8a6d04a935762818a86903b1c4c45741238bba203c40989e70f8e29440918b528ce7170c3078d6900c2358c2818673095212cc40e8d2f146a1a846cc89d79aba275c44c4d99843633e42e7802f085d19ce33f86730cf920763078d6309fa140c6b480610db230443608d9918ee36246c28d93103a366e4b6837b127d207620d86bb086e17bc2cb8bfd183218c440e4d99913e229445588a7115a366435d841b086e17bc2cb866517fa18c433c4d99913e229445588a7115a106c36284370bde165c60c4d638c1e01845c88d629ad3183c030830b0b862e444ef8d639ad219e433e8489097a020c6b14d698ce619fc6b4808305be36626b4c67108d612f46b1c0a11ad119ce31186730ce2358c0418d9995862e4e5c982749b2f19e433e8489014a12f24efc30b1b2e09d413c802500ca020c4ef84bb0ce2188c33f4d978616358c2c884bb08020b7412a800900ca2aa26caca010bb1364e4b7837b1281364618e85970d9608f414081ef0bba1ce44074d8f89ea36363e387669b1712fc29c80cb158136264b4837b1275361e49e837b12d5361649c837b12cd323e2358c8e824f049c27b4d818f8e20226bfc6cb086e042c67185d899431bd441c87dd100a32826b9c3b904020d026b8cc75144535b635d8a569abf0104021836c98ef25841bd893294ab09d40128278891f31dc27a436583160ff2030ca55091e35cc6ae806106c9340627f893a80c30ddc42f8d5f0c261b64367830b00c10d9652a848f1ae63574680890f0d8e184c38889290db22c1c2e186a5061635b41b241938746243205dc0bb032535ae6b8891e9a03184c6088a55091e14246be4a5594aa)))) (q (q (ReplayFast.packedGroup 6 0x35bc4b243e591ca0f9449b83750bef296448e43e588da11bc2328d6f12ca2f3c66942ff93660bfc23784650cc60aa42fd8b5485ff11bc32985f705ae35b20efc27d011e11bc4a78295052607840ec81df05520f9417f89b287cb194c1f28491868e24721f2c9b7135e1ad43188317074e124418483e511c912464db83a7062e26bc36f863107ca23941ba8121126e200436987a11b7a0da21f2c60f04e90e3e25084a70c1e19f2184c1fb13de048217fc5fb1ad90bd64ec882a8563153c37e428b861229e43e1422d862a0dcc19d420f8a1213f41f141e3969a078a103c1870259078e007828b03c61a3c10383e50561081e347800f0516078c10382f30459081e347800f0516078c17a838f14ea083c10382ff0572053c248420f8666083c5a2438f851608b217ac68f001e0a2c0f18391029e0ac617a822c841f0a2c00782b1041e21cc1c842b18d1e0a2c0f1822d8cb20ada107c68f0516078c10786590571083e0078a7505c61a3c199822d00121ccc14581e3041e07941068a8512be0ac41c7817702e6153405f8ab70e2e244c4b6896f125a0c545b24ab78e2625aa439c14f05e91a3e00780090e660a2c0f1801510e6053c34782f5056d1a3e00780090e66191c00a436386ea2ada1adc3630d1e0d6a5a6c6cf17392d1638988da956b1e2c0964a218d8a24824afcd5712260de4487433383c60a2c00780090e660ccc15c82b7041a0bcc17a82b1029e1bb46a8839112e229d40bb854d122f1c544e7475f8da62d12248c49102ed0c66361859706fe09a462c804f0632301232fca25164516b637686fa86672fcc6b941e3801e0024399807303c6245a17fc00f169a0bfc55a420f841e197c15c42b186660a2c1c98399032a078c00780090e660bd4158422d86662884145800f00121ccc2d68917072201cc0a782f5169a08b22d6c5ad001e078c53a875f032a0bd23afc28b001e0024399817710e6154c00a465f8c96197a317c315162d16b60f1833314420a2c00780090e660ac64af822c83c70a2c00780090e660ccc039806d002a29e42d688730dde06543af83e903c60b84158862e92bf0a2c00780090e660ccc1038b4d12be01cc00a85ad10e6078c0ca809097e719843268014845b0adc32c822c94430834510465f8cbe00525bbc71113a92ade18a8da115d529c6280850d07c525d637d84910df9014e02984ac917f0f3c4ba4877864e0d2240cc5410aa22f8a399c1530de222fc55b448b81a213721edc0cf103101d61ed8390805701d40e0893d00561ccc49e8bf30915179633e84890cf1114e2fd85e50cfa114c6cb47338e02122e388894280eb32ac246807488e719545f1407580ea100a0eec317199501d649b885f03ba00ac56983fd032a06640bb802900ea1254245883b0b2635dc4a1428f8c0629c42e541dd805605d40ee819507f9077642f893715a6100a015c85f126e0774147890f08e615340e0873315a60c14187802b07f91cce5ba84728c5b0ca463445a7835a013c09844eb80aa24ca246c30f080500ae0ca834f02e600ac03a428f8b4e0a3c6808473927a1c442464145828a1cca147c28f091a24e466c88d70de611ac239855909d618b43068603126624fc694866d8a162252316c46b0de611cc2ac85090a16225466c88d7127224cc694893f0b4a13f431683e30cda1782275c46b091a1bcc2398559051e13ac292887716e92aee694893e90ef1b3c4a086dd0d4224e4185830511ae23d42848933157617cc301887695770c1447a830b11ae250449c89330be618b443bc93f104718ec20d8ca08c5b190c64045a7891a15246bb44eb90be24dc1d383b9125623d41828cb10c8e0a346d58a78851f12340e08d7683bb36bc4a18d4b08e611ac4a18abb121e21dc6dd88f5017e14940ee855901e6038c275882303b20a3c2d3892b1b8624fa0eec8770c5a18a45bb8abb121e36ec47a83b902de217c49b840307fa0c2c53c81dd1255352e388893d1a0314fc2a68be29637279c58d4cd98616100a55dcdbb11ea05bc05f8525157521de6dd88f502de02fc2928877157703c407a80e1104636bc4a1893910be24dc20183fd15a60f744958cd907562aec6bb4ceb8616235a55dc4fd159a24ec49f84bf1af521de6dd885f126e243c6dc830b05f60c3c43b892b15760774246cdaf128507764878d4b11ea02fc29286b91b862bbc6df893f0f2218c43f08ceb0c0612342e985cb005a0774113448d927202fc2928415005e1234270842f097e3402675c4eb1b8216946754dc3877218ec1008dbe90e71bbc4394daf8a8a155c6d78c3b17c537062a9854317c536be2488dae9b7f1b7c35c8aef14161bd26dec3bf070d36ee1828db982de100a6dbc289056536d60a983948f9718a43e54db38a8a1bf26d8c6fd0df62bcc6d7c5450c8a2f8a6d6c6450df536ae03682b68ca319443218c5499ef1dd467b4da9841a087c4134da7896e23424bbc5f512ed3696098879506c534d61ba81fb0d7a165c18a86cb04760d843cb879b14de1cac3c38d350b79301e2f88c069b431e7c4054c078b2e1b2c11d8b23180e17724f1c6bb0fc6202c26f89e30b7935ce32c864718a9335629880d7097e2cda2bac1530ae930ce02f81428e4330cc39044098812335256ec65115b932ce1ba8cb2896b0de425a41238d92048a688c3771a21007635f801c998f) (q (ReplayFast.packedGroup 6 0x129e03184a70ac224cc49c85fb155a2aea2b0c5fb1821129e2ff84ff0947304449d44a1960216f2248cb63139d11be6228653121911b6196836c88cb106c3e7426b843209aa22dc10b1a2110d621b84f087f3300c1ca43e5837a0fe214dcd21048909ae076834e811f1aec57d4085930e0272031c08f13560a6c25384a100c602144b286770c1a264c2fd89b3011e26ac27e89a7086e183c47283e5135e19ec182890103ee165c2f680550a06268c35d8c00811f129c2508063010a259433b860f11ca0f944d7867b060a24040fb85fb1366165c306899305c617b404788a300aa09ac4d386d109f6268c35d841b1a5216f448e880b10121cc43bd87e104c608c411d8937064a30d41b680bf02022be42c1812a84d71c444db84ef011e129c2508063010a259433b860d0af6183c47289930bf626cc4518cf9126e143c36980550cf60c1448083e5135e11b42378465130e253c37d87010d561554273836f0692069c1d4891d01922c52047c4a70942018c33b85fb13661b0c30689930c1e23941f289af0a0e268c28086bb0869021603184a1094e02143078676810b0fb403184a1094e239438989b70cee17ec0478937010a247413589d8886b269c20d84bf0ad210dc26684f084d7129c25080630cee18344c983e5135e140c28589a31a52228a047c4a70942018c33b85fb136618344c988e50e2a26ac27e89a719f20a6a042c063011e021425084a70cf60c4413586fa87cb018c25084a70c0619da1b1c1f306710aa611d835a84a715a44a3424f847a1c6a114c31d117d078607a8c3483bf2f3c6618c3480c70784236846f00c626bc5d58651011a24dc30183e513661b6436889a70e2226ac284850b114633e44c9408d8c063042031c1e103be18c4046846f08ca16c415489010cc6018c2f686750bf618344d989930452093c19282530da60c942d88257011e02345e78349005a08ac0eb836906da0f9c09b840311462f9c0cd805509f60d0c4d1874f14de3582129c6ed0bed093e4d986c30b2e07dc12b846d08de119448e86bd0242200440587930ef6093c04e825307b225941748cd304d21c5402a89ab0537142c4514253865a1bb41c9424f8dc62bb418b8a230706228c2838501134612fc4d342298bf626cc480893706c608a44a7831d049e247435e837507460c22127c901049e0ba41fd89648453095c2fd808f04a624dc3068993136617b404684350d9624040fb85b104ae247411486bd02420dd418a845b06120a6c2fe4363926e17ec4d9808d077e353c21a891d06c6048221ac6ed10e5093e49b8901049e25941bc878c849f24dc480846d011a100c1fd83bf16d20df44518a63037a055c52d8d4e80c716c423784650cc624040fb82570c62128c04284a1094e19f41718c11126e093c4d985f104761b2c58386d90d4a1b444d3845b123a1bf41a4834709ce00b403189a3086a0bfc5c5445b8d7a0dd4599424f8946023c25386cf0bc235b42d5824e8553078412b84a308da023c25386571ae60aa44d985fb0d9e17846b685ab1822093a154c63105510e3e0fd837504c90bfe2cb843715023582154c7170b2e17c4236846f0942119425383050cfa18344c9871113562dd428584fd0a060dbc45189a71346032c595426f86ea2db2135c6ab179e087c1068349105e1e9a0f0c8e503c20c041c741e191ca09bc48081df0c6211b423784a1094e183c17f89b7175628bc5aa896504d627dc2e186a513660aa44a781e109210bfe23784650de60bfa1f2c4a3094e1b3c2b0426f920209bc4db846f08ca0bfe331868f0e2d09be17f89b303be18c4236846f17560aa44a783e512ca257c49b831d13ee1a9434f86fd0c1e1b443718b55134e27bc307864f094612841a3834904de086405f84e7134610d4410845b0836264a4afc94f07ca259417f89b30c621b4c4af89ef83c224724afc325069229b41a3836d005a257a4ecc71513550a4e0d283c083c30e742cb86bd040207842dc880b0f260a4a1f2c4a1094e0f924afc0b30f4d0aa6318808d0dda0aa448e8873864e17de1cc86fd02d60d22154c4a1094e0aa44b283e58c1e28ba154c59704021af40f085b910161e4c1d78293845a2e4449b41e184021af425084a70bda17bc517899312ca2e4428684ff075e24dc09388a3134e0c5411683c51b09077e236808f08de09f40ef8657105a2eac149829105ae07840ec8631055223940fb83e51ada26cc2fb880b0ef621cc5aa82e30ebe24dc5748375092121ce04780850942129c4af45f791ca048424843e591ca18c42f686750bf626cc30686c313260f942fe85f68f1b0f145b445fd8b2e07dc400880b101a1dec2fe89650ebe24dc11d8aaf0bba015421b88a30a02269a2fec77b0f0a07dc1748ae9054624dc1d78bcf12390bfe2fe8d6c8553183c31884a1094e28bc4b28b5517220b8c49b8a6d123a1af410083af045a1e3415141df88de11944db81df05fe0aa4331846f011e0a4416b88730e2d257e188867c90e71a3c472871113561d7c56685090a1613f449b891d1326228c6c989a68e670dd45ac468f8c0e0c2c5aa42a985521a3c5aa4063827e008c031468f936e077c34782fe8e2f1c4c4b2468f8c620aac15486530d1e24dc30786cb0bda26bc2cb88e5047618344c985f7100220342ee8437134e1c4427e89aa8bef04842fb468f8e26) (ReplayFast.packedGroup 6 0x32f60fe8dbe96db087c3ff4b45842208943ff43798a0e0de2289c541168912d611d827686f332dc289893d11d625ac4dd85010a1a270c4cc8379078a1c4c4e78b4d139a12d411d84370be61c1c65e85df063a203c4aa8a6f0dda1bec5388631150129c630189d88a27144c65b8715125a236c4b388bb0a021434538896912c22db434286bb12da262c4b7823b086e17cc6808cfd0bb92db625f85310e2225c45a6896f047610dc2f98d010fce1fac26689e70f0e25b455c84d90bba180c20a85950b951e9e06b89ea8a27141c65b87a712d614344cc8501138624f44758379078a2d344e684b5086e17cc3838cbd06260c5460689228907120c2898c748f4f32dc3d38d590e2a244c0748dc919611e9e3d387151962143465b87150a0224b45b6891301d237261a486ab0dfa322637d854515ad2db64b0896912ce2d344b78c8916d9262e36785f913150fa60c783e89b8f155c6214dc59ada241a339c31d0dc608a43398740991308ec21b85f31a021fac3c38c8896db10dc5b68c991a01329e37e89750df615143228c269317168c65385e70012075c4c54dc38cba16b26e0c35d06be043426a4c9f80e2327a6dfc4230b7936f6484841b11f936ee11282110fe136e61e283c3125531760808c5c9b5f080419c4dab8afa112a6b9c0bf011d2a363078a8c936f183c4db446d959611b24dbc9b704f12aee5a7842f0b9511b627b843713290f9e0208043010e022455d846d07cd251e18b8d728d231af434a8691128d338e13b843719c536862cb85f11951364e26380ad09e91a763c3869c996f1b4c4fb8cb69a0f1afc06b8d069b0b0e7c1cd88b49af7082410c80168377037c0768016836706ec0d94d77841208644144d4f8412086440841b3836602420ddc05f0376050a65bc561196e236c4b5896f0a021b4c286850712d225844b38569097e10dc2788d77099b1aec2664cb79a9e1c5465b4cfb8b2e106c67d85bc996f1b4c5e78c3501be03b409b801703ae32da6a7c5611a9e244c4b1895d10ca236c4b5896f0a021b4c286850712d225844b38569097e10dc2f986bf09e21f9c5078d77946a25b26a7c5610e2a248c424850713761afc28089c3097e23ac1bf86d3139a353c04e86e3062e28d44e581fb0b2e35ce6848ad09adb29a432b86e90dd61c042ab842a9a9f23ac28689990a02270c28389bb097e0dfc3698d4f1aae232c06b8ccb146a272a6abc6ed1aa31bec37e89750c8a15142154d4f8dda0ebc5348906899b106c2664a738d7e27744f38a7282b305640ca81729a97087c00b4d258a62035c5b04d2181ce205a680c56918512f1e24d8bc699c300e401e8b5310f1334e0f5871e941f106c53789e703f616f45b88bc10b32166c5074b71883629bc4f38b7115f1332e35f81fb08363492642c7151245212638989ce90872124421879314de3212658c71112e1327e0bd80330aae10b2636cc6d193d31a636289b898971b144cb4c4592d20e144744a218946288202bc44d012e015a610c5511807002c00a8c02853700ec14d44b988ea12e260bc1c3036e0242251c4a3173b2e745aecb5d07652e763608b9c980b1b144e14a97842e2a5a601c01310491a360058013002a1fda345c5f918351a06346868b0d0216dc53b84e089c71a3434084e2980313f45c54bf38d861b1c4a04b9f8d8e24b25c5c6c70d8a24ea5b7c6c50a0225a25b4c7a1158d2d9636288a696bb14045aa4b598e2a270a5aac6c30d8a271a1d9c6c311590e8619b8b5507420ecc4a24b5596b225c245ccb5507620e6c45c4b598736256a5abc5450aae2f8a5aac945074a22ea5a2c5510855072e0a9842a82f305d40bc818d0136072a599c00b00260054408442b8026002c00a8016844f002c1134429885610a423a8013002a103258ac013002a002c3ff4afb802a1f4256bc64518952b4e4e98d2913812aee020804306cd27964f289ae955b358453b8464954326ec23289ca9503272c6b089cc94f326ec2a788c694eb267c53488fc945f061c0984a0b941628ba52dca5b11c217bc4774a5b8bea17c44ce4a0b8d96282a517c9410d9a271a50ac9050d92242a505c6c912750a2e5ad8b6f11a5018e031828a83c7018c0f149f180c62d5a4f7c06317e50cce03183328e33018c38c47c380c61f0a08ac0630229200e031880293cb018c67048d980c623624ecc063155926de0318ad69367018c61049af80c6305a005c0630015004e03180129357018c5cf480780c6201a179c06305e500560318014934f018c5ae49a380c629d24c9c06315a5259603189e492bf018c50a494f80c629e2048c0630121251e4f8833a926f27541d9896e923b24b4365896e920324b4366896882b305cc0bd851f02b123964a186cd139122fe5508971077223e2451cb8d11a20ecc45d48738dfa25d437d82b10a7a0dbc32688b28973018c5c084b900161fca3e7c3a30681128e3e786c70d86250425185c311ad1f3e3618561094623bc30786c10db11e9e38a88da8f1b1c4c4a1471794162e8a253c7931745029e05080a704f1128e25386c50d8e1b0c32885fb09451a3e27d8968894713ec25146778eaa04ba328c4fb138d17f65128ba2894f1b1436186c10bfa1b0436186c70d8a129c2b086508cc7265c4dc8d29138919464a1893b09fa35da253c4a70bfb271c4df8a3509fe27442fbcd291339))) (q (q (ReplayFast.packedGroup 6 0x195c38086eb0dd2155c613475994da0d3c1a4821904260cac3f64749916e2d5c38046e597322d42356c32519bd1a0e3418b268c8317d45b8461d85b619c22f4c0b119090fa66e383e8822f02cc5e981168b8b045c07c45a58dda02722c1cacf084f1ec4206c5571a350f4e3208a6d186d0e36376800d0df61bf44ba82ab0c9a17a40094171877e0f141e18895112e0cb437688c50df61bf44ba851f0f96300a058caa112d602c465841039296183c0f188670ca62de42e682b50576287c08186ad0d5e0a2441880710122065c0cc838d0aea10340b880bc8207183c10b85cd12961a9c35785a51b6a2e92058c033154225ac1478967113202c4081875d0a4a335c4a283cf125a2e4430e88da83a30b1c2ed410380662a844b5889912ce040c46d88b9172224b42e28969029b1b444fb4103954202c4019896b051e259c35f889901a221944ae8963029a22ec08189450dc60c5c1e783d107a60cfc3c487910eaa1f845da8c1d0e861c8c3da874911720744296858315ea04b40998961009213fc4b484bf14a2041421341d18d7e03445878b61022225a409784ff17a9053635f80d10a622adc3a78af712c222e427f8ae712d21e443f08b6082071bb45508c8919ad02c60198aa112d60a3c44c896710ca25744b180b111721d7429285310a5a149c66b89450dc60c5c62087890f2227f43d08755158e0e2430e81d111b62e444968d110b8a0d7408183cd12d20b140a684ff0dca1d644b081ad16391d7645c81e50d7e034430e88db0c1e2e4449685c513d625a43c884ff0fc2258426d841b082a25b455c85d28c3b07ec538896c8aff155c2a28ba4851f049c6ad40b19542259c35f8033113225ac068895d12c622e457387890f221e8441f87550fc2307414785250b0614c42bf812d19ae25143718317158e0e24387861d030a02c43ae428f8066226445c8ae70f221f843c489fd0d7e03444ae896309ba136c5b0869b082a25a427f8961083a330420d88db12da2ae43078b9117c2172c147892d12de1a9c688835d047e08f46288b25090e024c25e4cc195ce1e443f080d10d7e2d8466089689173349c37686eb0dd222e456b883b1749349e37e8a690df623e46e58ad699af1bb437e4cc194e225b469484ff12c12a86550871510912a1e0198a86993f1e1c3a94aa1954231b638a89ba97031bb46e44b1d819a1c7a213cd71084d297e1c082e903e60fdc52f8b1c95771304261814c954300cc38a88a907022c6c55089071ada29a432b81af0dda1bac374870112aa10ac2b383c3062e1e2439487a10f5a2b1c1fb827d05c62e0a550ca7111522e040d78aa1077e0f141e1893d013a0cb437686fd12ea2aea550c6bf163603444e58201163a1ca43d6878f13da1e443f0838107ee0ba44758b91127a116c4e184ff13322a8420d869709b6349c2df4b8182b6355c4aa83c3062e1b8c35f88a9163603444e58201163a1e3c4f687910fc21e243d08389158e09fc6368b8111d531b618b89cb040226044d486bf172224f4688845b138613fc4cc8aa108361a5c26085bf0c7a31b25c0c6bf163603441008b1d0e521eb43c887e10eaa0e0443e89a90de60ba469486e707ee26640cf874309fe1fd44e184bf16c211f428a853a96370ec41d78af39b8a232a0a9c6ed1b621bb419684b9072a054c5798dad17352aee28e855a89731bb455d81e30da60cb45c0839502a612e2567caf30dfa1bec2a2864518052aee2ab86610dfd2ade4ee8b1a86370c6c58746e18d261b8439045ab844a0d3a062c6bf018a335c178424794f608b2073c6010b56091a019c0e700662ada0b9c00902e500ce28380e706f200cc34e89228e8b363c06a87970f82043c04b8ace8ce727f4339469d94da09ac53180168067039c4dd8501138612fc286837912d632dc49e86bf062a0dcc2e189cd0c1e1b64350869f00662554371839b0d3a232c06b833d13b21e244e5859714451a7630789bb0d7e35b4483869d1396165c10089468d3b3144327855715750cce5a7842e8067183c36c869f127a25ac1b9831513761afc28089c30a1a26640198d511196035c19e89d90f22272c3f0808e8447165c34e41738c161d12019c96b07620ebc01988cb02e6241a019c6f307620ebc1cd88cb120e25541998017044600ca073c50701cd2a960c884a48ebb05343ae8bca81cf039c38a8cb08487078c40f41b3817e0d3a073c0e70e2a259a09cc5c312dd039e38a83790366244c35f85010a1a25a44b084bf048500ce0738c9f027200ca121c60f169a29c436c896f12da17bc52b403381ce00ca0e7c1cf048510b606c8423154a10b264fc05d042a327a63ec0d9084610b451284da961f03146ac442d81b233020d9ca6d14c609ac40f4033842a01740388033000a06cc64f42f18d7e031463e41b3836610b41788b0e848f091c2f34db785e236da55bcab7139d374653785bc9a9731ac5c38d4b069d082e2f98437041516ee2dd86850b81373e4c686dd1861373635e8b6a9b9715141db88ba96db15dc5b683469b931bf44ba86fb0a8a191441b4dc79b8e2ea26dfca6912112cbe1f1898a87d32bcc37e86fb0a8a19145d341738dda037419a815119a20e64146828907d205cc0ba80730a8a004a571c33502a2362400942238dda2cbc2a2855700e2088c571800a9ab3130c59b4b8f84762e3a67ec23b0451) (ReplayFast.packedGroup 6 0x8a45e0825907ed0c461df8db90dda0c9c46283930dfa1bec4ba851f0c522f8a0cec11f0a1612440ce8a71113e228444d884b023e12441cd86bf0246134c4558b7d0bea106c4218ac506221e443c787e10e5627b45b585bd0b2a1a6434b8597115a1b3c2fd820f018a136421685e70bc2120c118866504c20fc4387431187360ce45688d53152602720cec11f0a1606720d4c6fb0dfa25d4322853d0d19067608f849109a6224c0ce86030c9e13f46088965165e33a42e6419d823e12444498749112e160c446864111220ed41748171113e228444d812307da22ac35d85f5083614ec44a81f70b4a22b436785fb041e13f445384bf063a19cc1fb819b0352067418886310b82200440589fd0f0a370403582a486230c442a5853d0b1a2b6c60143118df21a9c3d885e1096619bc4fd867f01020c42339c7a90ce61eaa3a4c6ed0df61bf44ba86450a7a300a320c65714d21c042a587b08b4b165c17481f709422ba229dc8ab113e224c36985610a760c9445684fd0c82229c080874887370e6c2d283b1075e21ca569c64d0a7a0dba549c6e51119278e45a86e58a9e335a248c11f0a12124408f871316c613bc54988af11e2134c4cf8ad30dca250c5978cf913a91b96269899f011a2b4a2b8c05515ce2c343c783f51811124608f871316c612fc2778a93115e26d44c6888911e2048c26989290a12267c02a83e30922250c1e28cf90216275436785fb165e274c35d85f50836329406180cf0ae2369409882310e62179c2ca86af13c515c60cf81ab09aa350c173857119a611f22b8c4d50e761b9413244919822124430189d28923106c2fa80550af61b4c2b08c11064a275425b88d1092215c421b890d089a0ba45f587c895bb11ac56e4ae399f224fa29dc53b0a16224a29dc6d30a1628cc45681010c8111f60cf8c5a824b1fbc3f184bf09e211f42b6853a81c32344070812482eb054450881748ae70154133453b8a762d842b94aa18d2e176a508c53f0a9a20c657186ef00251ed65c38179068e0d3c19487b4840719f433f86450ce1012e0358203009600845fb41239062048c1adc381023a0d6a091c831023a049c08f83ed10620e141bd88670a1213f41928a11188a238425f86d3169a28d447788ed086e048c04782310fb231741b64a8b8836165c3d18a6f15160e1a4fdc6f90b261bac2bc4831823e20c428589fa9527142c08f49fb824e27ea418c3ed0a161b4c2848127169a28d427e889f1ab6223c45688ab114e224c3208325020220c2545cd61053e16f24fdc9fb11290cce34f86a10c0e193c5438a8b06652a1e303864f12ca172a50ec80d0b2e0d4c58f8a2281bb03746904a058412209a4a4c4bf086924c6327896519b5212604882e10cf906ce0f281b2906328cc3a4c36d05ba08c412884d103ae322a320c50909fa28d444f88a7115610dc2668b5289a317bc4a4421b843636ea17cc5970be22fb20bcc1790426082410c87ec82f3234c10f820d0fe1047e38a817911d60fb426980b112461c4c4e7811f03ca28141a342b989fe270a0bcc71502f20ae40fb89cb0e2629c44e742b98e2a0fb426980b1124605e40f28bcf127a190401988a9070a241c38989cf1ada195c53488cb035e20c42d687010dd602742ad831d073e124c1fb82b90f5209f45b4417987da134c38a811f109102f60a8817905f202f403986a909a22b8a320c3ed09a602c438a89230786255419383c5127a0efc2f4cbcf0da628cc61a8369005a02cc0eb8016824b04944684571868e0d245c3802d041a209a26fc6bb0c810d6e1c2812711a904960788826823f00cc54385e90e2a047c3a481251b0e0e14190c6d305db27dc4754125819606940928b91127a28741da85c3139a27dc30786a10da22a4c4e189cb097e042c35d8597025a2a743a6874f0ea21d54381857113fa279c3d6876706b6137c1fb8321063e08fc21182ed126128764838cdf140b1a944fb4749877e0f141e1893d0783027419286ed118a1d241c9412591d6032c0d28125127a0f0448383b505d20fdc3d6875115ea266427f8c1f13850f0647581a502b620c453486ed12aa0e7c1e0483185c629a432b86ed0dd61ba438087218ab60b6e5c1849316f60b6c502412591d6032c0d2815b024a0ed417483f70f5a1d4457a8999025318346084125864a1b4c48383470aee30d401680f9016628cc1b682dd169a094208fc7150bd22a1c4658125025223ac1c2811e825329b461c8ba0824b0efc1e283c3127a02741928c350dda33444188392823f1c5447585e9119626044d48a870de600cc57982e9025224f46ab8a7112aa272c1ce831d0d760f040d5819f023e28740928055157e26643cb84ff0f46279c4e18ac7097e333c1418720943b21f44c089a9143a042c4e184ff133217d44bb87710dca27f4578873a87830fdc1e087ad13861d443ba84ff154201544cc46e58ee21dcc4fe83db0dc92c3e5a98bdf025d2a8609882690216270c27f89990bea29c44e5412991d60ba446586d3064a30d45e78b8718d6075c108843f13961aec60885ed0bf613fc4e689990b2e015420d8bf8823f033c0618129023e13541ad8a3104bd287e68d801490cf133c46b4749986a02d4418447390ce1bac37484730e91252e65388b090cf36c445b48318da62f3c1f3802d03b21fca3dac0f10fe11d7645888d314d2)) (q (ReplayFast.packedGroup 6 0x804482439781a224ec04787e30f26159c573809d040223d4123c6570b5908fe08f812509fa2e441fa850b0736048c33683d3018a035c2c1888c818b1aec4f58a25011d025e08f8259024a183c27e8b910a1605c41cd80970a120e5c44f40978b2e1aec09185ef083611940688ac90f2e203c3f387c119c2025c1e283151a8a3444123835d018a26944be820503e208fc38f8b2508fa0144598409799c2106c2f78597125e24ec21b8b2b1292176404b844b0cce19a423c8b7288cb106c2f785970d7622544538247086e0804448865706022a3c33c84a90cca30621fac11f0a160fd41cd8509072d0fd6284889e87a7142c4534171823e0964092812302e20fd41e943f787d222d21facb910a1627dc2e1869f131e22b44a082b10216233c0d280cb1a16023a1e9c5c3078f14244ce41718d76047c12c8125024605c427e83d3078e2e444fb85090d3e24cc158810b11820694065812d0e9e279c6c18b6087a7047c09284fd1722048c1e9890f1242042c6a287ef0fce1e7c4f38abf011e027406589e287a717bc09286bb13ee0f4c25f8a5687a7047c09289f70d3e0ac43528cdf083617bc27e8b910b2e1aec09189a512fa24ec48283c507a60274371831d073a2a2c3cb874f06be0d7411e823f11920694065804b0266014459243d394b21bec37e89751a9e191429e8012879318942d743c78a12265a0b8c5970d76047c12c812502462e4428484fd0a16212c44d88a111262254453889f0e9219040b883d3097e17bc20d8437013a224444689830dc60c7454587451041096612c871313a50966092871304b2170c4ea4259823e04941e38b63097e142c45786bb024615ec2cb83c912860f1418a82591b450f2628588af078e03445b184bf0da614244cf846505de1f643f2870312910f1e28588af16c6183c49486d90b86304428486a513aa250c4cf8d451b3e1f9c0f289e71ae60d2a1cbc933132e0c661e2845a85df12fc35d808f0fb20b9e21b87e51692287212cc315078a333c18a80d102162c5c5ca879713ce1b82122ca771ac106ae18a8ba2824b12445388125023e124409188ed0356091446a80d104b21e443f0850911c2023c27e88e884b30e6c2b38ae7013a067c1454245824a047c2488259116206ac28488e111da048c27e824511d109662a78c610561091620d86bb034a032c61587e30e6204b4080810b11ae1b4c192856106da23bc11884d08357049408f850b111d067e37685ad0a3e193437e853d184d049608f8509024906762cb8244824b124453883f5023e124412c819d06320274173858d023e0e6c091899b03f62b9c3c487a10dc60f0c18b838707121e4c436899101a21afc379857b09a6297c13f819f03561d0c1cb87f90fea1d6c55d89470b2e2f1c09284fd0cc50b9e08f849104b20e6c091819d07ea266c0fd8ae70f121e8418c809d0dc60f0c18b838707121e443f0875510da25cc4c880d10d7e06940a4814b028e297417382ef0e76281c65c85370e360a143dc431987ea047c248819d0de61bb437288c1034a29d41fa811f024612440ce8259133607ec1cd8ae70f1e1cac3c887550f121f9443680d10d7e134c1748a5f078e0f2438587090632175427e86e70cc62f1c6144319878e07ec43689731322034435f8123133a296c62c826904c20c640278235097e32d427943f5823e124412c839b033a034435f81231a52015453881a9013a0c5c59881a5119a153c5dd819d0246047c24882590736034402a86bf1a52134c53881a9013a0c5c59881a507ea1b8c1e18c410f121e841c383890f1e1cac0d5819f135a220414589090ae2097c13f8281050617cc23e839709fa1db42d0875b0cc6091455d8da283531bb40d44259892229c412c42938cb62e6a12cc19d023a047c24884d304b224641a6809d05260e742c6429389a60a4c460854f05621c0467786eb0caa14ea149c58d023a0d3404e815b05260fdc499458d8de629d447e86e90dd6147c29dc01300162bea149c2e905250fde36983250ac230d45e784fd17d200b40eb822b01f220bc5344293852613f44cb4259823e124409184d304b22a14492853b013a0fdc1f48d8487ef047c29d809d10b224541fb88f314d2147c62143f787861b8c20d85f500aa048c08f857b05d207dc4bb87710ee61de43ba89e714de1f143d68bc10b8211441fb8c2f1a7e18f40d587d7095d14ee20d85f50dda1b9445a80cb193a1d3c4f38a6f09b62a446954259823a134c1a6809d04b20e7c1ce858d0a9e0ac4241c70119de11ce375882c84b3134c08e834d013a11cc12c81a90dd21bac5d58cf50d19096618e83c300aa1aec2fa841b04b214ec2a782b10e0233bc241453b8b4a14ec45945a580aa0ba44bb877113fa13f458b88c888e70474239893f0da60c942b084fd035230d45e7882f17d200b40eb87f688e7015408e86bb0bea106c2d284730da60c9461a8bcf0ac213f45f481e50462075c1328c7f0ee6165c6e845a58836032c64e85a50e9e195c4f38b050e01169620d85f5019632743a789e714de023c53384fd17a10d3637683270dca29a437e86fb12ea14f432280130016005411580f9069916364c1853b8a3e0dbc37e8ad30df50dbe37486eb06dd147e2a586610e01120e3758631105a0ba40fb8b0312ed09661e281a5019632743a6874f0ea227f44f38a6f0f5a) (ReplayFast.packedGroup 6 0xc5c1c089c3139624f46b686bd162e241c3cb820113ba08b21d7c4d3172215c464283818e2a270c49e838111950e6e28182588703042c0d2437b84b213ec0d784e906f219b40d782590a0602ec08e8127172227dc5a6869f06f6027451f8b8b0e2a270c4e5893d139a0c7408585970bde10dc58b879b0f3a1e1c3e385d90e0e13da1bdc8770603139c37e42b18d0e13c212cc1af029a0dec0d780bb0cda0fb451080970562096418041a5834a03242d0430187da288404b82b1123e0e6c1bc8d6b13722a144de8381118e1b9404e831702a62c5c3cb89dd0f462b4456381e5040209f448183010cae0ad21c0c0c902a6042c663437b835e13a40d7837b029a0de408e850e86f706bc05d866d06f213f42e1838116aa025c4dc89bd137e165c2f78437075e02740a9837b063a042c58b879b0f3a1e1c3e385d90e0e11b21d7c6ed064e296443b86fd12ea1bec6bb853d016a004c1cfc62907310e164e589bb1a52248a0d7c1af09f60e1438a89bb012e1b0c36389cd0ac224f21c2c4fd035f19b453881ae85d3180c3678be115b21394676842885af1a9c37486eb15ba10aa0d7c0bb0cda0de416b81af01390ac6058891e835f0ac452082b1075e2ac41c28055076206bc38a89cb11960e7c1748907177629a43748124876315545218cef0e021bac32a871508550ebe28182b0873b232445b8cf9119d0ac61c082b1071b1c54602809713750e06625809713290ac62bd8673012e239c4de838500aa0e04481839d05d206944638a79069a0ac21c0c51f14d21ba462942e985d233dc4bb434d8dd21bac3808655106d0c4606483b485af0b5c37686fb0dfa191438a812485af0b5c510809711ce247c1d8899485af04741f682d71716025c636811d06990b5e19386ed0da62f3c61a83e717d200b40eb87f3071a08aa0cfc4e50d42172a05dc3790cda0f0c04e8a71017605341e280bb0622288404b871502a6140c5c8893c82a72e4449c40bb81760c440a989190946025c27d899482a702ec18883810e2a1c141f783f109f6025c48f89bd11ce26ec0fd85f500aa1b9413488c70ee603244ee833881771c5438280970176293c4ca40bb81760c44382809707e61c541c086ed078a0efc1d783c1033e054c02a83b105ae03241da81fb1b7d0ec64de81fb07610f0605d87150e0a0c441d7809707e60e045ad83b1148a0f0428188ea878301541da80c905ad0ed6589833887630fb44738a85016201543728d33118d0ebe04b8395923e140c49140bb878a0efc188811d1442025c05d839502a60ec43768a6911650e5608e80bb0dda29a447940bb875e0ed4487891f017622d2188c3c507820c4205dc6d3097202ea0cfc8eb033e234a16bc503119502ee19686ed0aaa0e5437f839301761f2c16b8370870304741fa83c1024e0e0231bc63f0c6e1f4a257c72f0faa12ba072c0f701ca005a3a4c999138624f467c89cc8e8b085c50943f587da0dec1fa4713894602c2384c0f302f51c0e6d4890c8cdb1c4c48b85030cd91b9e3f2856e892f12cc32c84968cdb19b436386c30e2627542b089428dc30d3c1a3832918f519ce600856109fa2d52336c0970cd919be18b809c8cdb1c4c4e0462d8a02142c51080328aa7038c07988248a87165c3b28aea88f719543d840bd817a154c2a1883086f311ec283862d08f60de41f689390d8e19b21bcc47b06f218b41f6850711ce170c28589bf0d8632da1bcc47b04ae18b41f6850b06f2141c2808c688cdb142c019447b8c5a11ea331c2250695190610c8a048c5b2e7404b45e98c7216da2f0c8df16450e061c2838111a90f061f683bf07860f02081c301020516be35d85e8818f17bc2f0404b818e012a10ec5ef0b5d05ce10e81728c4b128c68342ff8d920bfa289c6cb0a25040e10b81028bd317d450745e18d76295a2e0c6cd1b45012e20f804a84171b2410545bf8d762dc22d7c6bb19f515ae084856a885b1aec216446d8d9211b2205c40b18e916963648ce286131af418442ff8bde0bfa2d0c4a31499163625188fa8ae329145c04567864a17a22a3c6bb1979144e2f88b8e89a31afc69244b58d8a3402248c6cd0969116e366845a891717cc69a447d8d921342237c4a31771119635f848a87eb321c43343d38d9225221cbc03d178d09de3648276872b1bb41ca4319838630ca11fc4a310a106a6251884081bb03a406e40e78d9e039a092c5470a25048e2d8846e823f0c943164097823e134c0928097024613f45c88171035208fc1fa844504b30ccc4fb423f9476249a0d4c097147606a411f8125023e2e4427e812307da271c4a08937063108fe08f80970a16048c51d88ac8247025c092811f09a6175409189310c9e2a1c10e8965047d048e08f84fd0a16096440e839702461c4c284899e82470c541e281230e26272458b8c991a890e5e0928b910f1909662ea8125012e182c2d8811f09a605c40d48c47150e25945a7823f95ba142421741a9824a047c04b81710e2624a20b8c50909d1025e0928123023e096404b817113a2142c5c888ab09fa24fc4e2810b0a12266c6a287ef0f3e2afc0d4809c82e3170c0924097823e096409281230d7605c41cd860f172213f404b83f5088a106c1f1823f01a22b243cb8397078a0c544f580c506ba1e443c789c7131e08c43f089ed0bce136c2ca86a70a4a1be431886570b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x17d405b896b06a200bc05f886512c625744b481391226061c0fd87f9067206840d381ad0f221e3c45d87550e5627b4071812f04d2099440f82bf039a1c8c65a876d033a344a09cc96901ce2e4446d850711321b4c05b896b017e304419280f50bf62fa445d896f04622bdc64f827681cf02dc4b580bf125a039c4898841113205544b489010d1e042c4b380f5117635743a687e50272236c2e1825312dd04e64208899125a33e409c415589f6259c36889f711b6210444c80b712d602fc0aa8af90a4a14bc3dc4155883601542fa87e30fbe1cc43b48af50b0a1142073c6bd01ce25bc251892d016e25ac05f88410e2613ec44c818712d227ac21b810b0f121f9441e40e7817e02dc0aa86bd094624b44b58445005e00cc44c8713030e27ac27d879112d20f8c3aa8d5d01ce1e3445d4155925a236c0818139969a25ba05bc50b016d040e591878f13da1cac2fa81fb0d7a165c6038aaf088e16f205bc10312da02fc44c850312ce02dc14784cf12261b4c2b0832512de13f44b4818917d102de05b8c0f0a06259c081896d017e13bc34786d30ac22e445e7832504b102de222802f0206140c2198967113225b405f891301fa03ec69480b911b602dc45c83a102e2284424b883102aa15d44b48563097204e205bc50312ce2264081896d122634a446d802f01fa02dc05f84fd12d2031449686d30b862fa40c4896e830f00bc45c83a1114605c40718242813310dc02a81fb094617bc2cb83b506721e243c8878f101a1d543e2872b0bb204bc226844f0212106404c8c79095d05c645c88be820723ec27e89690af602fc432896309a612fc10781710a16049c5c889130d8a226407d892d0d7e042c0ad8315020628a44f583f508b601443c4818713fa315c0d84103917222fc08183a0841f134c27e8969041e180c22288db1082304444c892d13162142017c02d005e0fc44b686030b9e1a8451a45d389fa25a40b88b91122624b445f81ab1a3a35121f8c3f112d614244b080bf0ba6244c07b8967118a2e443c548c587e225ac27e85d3122603dc4b3884107e225ac2848961001202fc4b488df0d1d174e1f8896b0a12258447d85d312e20fc44b58023005a02fc28584fd113225a4694808f11b61f7c2e18a8d13da25bc47c863b1ac1174e1f8896b005e00b405f85d3118a244c45c8917125a140c4958966925f1af453d83409257142c28484fd051e25840628968922f142c5c885091132236c4b08d2911f7140c4b348c5805a00bc2e983f112d6002442080f712ce231427e8b9111bf15840d748c58a12258405f878b981e1a3e4208899099e24b420d86bb097e042c0478ca50fb201543f288db1a8a04e21f8c02f005a02fc38889710ba61a3c42080f701e222644b388bb0d7614c45e7892d099e1e2c1f889688f17210444c86d109fe27dc4b08bf511b51a3e2bd8913094600cc3888971122600b401785d30af6231445d89130d7a22e405f8899051e03ec0d387f9125a1a3c3c589ea918b03cc389468f925a244c1478899017e22ec07d8d5d0d1d174e4b68ab90c06174a3fccb910a0a236c4b081fb0ff121ce47c852f0c1e180c30688db12da1dc44b0863b1991219e26987128dff1bfc3fa44cf899e321c46d485199f225ba421cb9f006521062858b6f006520f62b484f6906f1504610482d862e08041d1833a903b0a3417982b680eb2364144807483270e9c0c947f980aa0ed20d7c3250da606bc5f447f5819635723f9c7010dfa1bac4f7439b816a02dc1cd47d7834e1f523e5c50309ce1f2a3eac5330ec11f2e4b587110f731eac4b8476187521ad431d86df0dea20f43b08785175e27d413f82e505451eb63228c3a8f571c0437e86eb15ad1e36071881e8eeb17d4654477192da23e40fb88da8237063408d41db83ae076c1b4426983f609a20c1c183145d1d962a08c26866b36643df40bd866a02f20e9c6b90d7a274a001c61903a60b14001475b93761d4627d89c28a5b0804611452785320e1a1fac3f513d5135e296852709ae0f02397c2dd04a91c56322882c8b43042c2d047059822183428745218a4215e2314c629138d0fc61f88d5c8dff1d3c4f3867381961adc6aa44558c622b02220c4f908aa1102336c9cb133234a44754663862a0c5c49542cd84fe0b3231fc64517550e0636f83808c53249c22d8940835f06bc12845cd95d632ec5e245b7862e2cda2b8c20103e6272c69788ea8adf152c5a04567898213720b0c53102c10626118847c830f06240c342078306081a25cc08f1a060f4a23dc367065e09420c3c183030e2a721e2c9a5078911b606881ab07eb042c55a43f3897e2a721f8c7db16c10fbe24d8c2913490f9e0788662878b25f443c8a4a8787159c49e43c1881616f21d8c32312fd0ebe3758012873f1bbc1cf437986f2102c2de8d470b6d0e6e3778d88871b10742264031806217321c0c3171a1228221bdc6e90d190de62948c7086b711ec38042e9801a001441241178022045a16bc90b03c620c43ff425997d22f6c0d7c6d3064a2fa404582dd17ce28ca05dc0bb09fe02ec28281af071908b6085858c835f142405d41a5996a15ba05dc25909f60dec12c81af017619b41bc83e3045a0e6c1748b91190a2d6438a893d05ae042c62881a50aaa232a116c37b04b206bc05d866d06f20e6c1ad83af013a2e4438a89231636) (q (ReplayFast.packedGroup 6 0x27f43f287930e6218bc1b08b53067e04bc0968207058e121400d809500b201f421b876f03591016251831718490d3635a84a11b410ac620183fb0386253a131c4050e1e1a5c51641478dc60e24563814702922d9a089c3a10a0e143408989bd1476180c51a850b0d4226ec56e80310c9e1202089c8e70226247c5a689bf16ba098c28589bb090214344ca8b4d137e14044dc8437137615a41fd8403069a06dc0e1813d090e294c61a834f05c224e40f2867b047612443188813092e1f1c15843e18c620be2131c30f05f6294c0db817d010e0c1448182e311ce14344ca89b307fa24e44a789510dc608ec2cb86c303ee17d443a89791342142c28089bb1372082c2b4843709222eb42028d91102a204c08686690ef61f14131805313e5044e473850d132a044c49c8375062a0f842fd89bf06d614044dc43e1862a0dd428689950a0226e41b58d15137d0dae21b85cc82271b4c5a68112869b0d3437e41138226070c246411382260bec1ef83fa8227294c08983e108f60daa243c4870979128631d875682070dd4081420b8ad21e6c3ce87870f8e082a24bc2771402308a240c71113810e86286830b0c1e142c6ba83a0886317946cb867d08021cfc25e4405908e1c3a1d0c3fb0806305c1708d96861b1af410083b7125e0d0420c841f0f121f341864333821631da09ac135016632fa152c8330de90a3e331833a84bb18f415284810b75094e2aa81cf94861c0435486eb0dd213b444e800b086106b612e81ce82e31f8426d41398ad2042c2fa8055034e33c409882eb0e9a1d4c4fe87e50e562f34279826507ae1a1c34b84c700961352062c59708361aec2fa84a1155d02de02881ad026100be05b860f05aa02dc4b4802f11322e44062402f805e18b2062c969005e244c4968315094605c44b080b7023a133c085825312ce143c35f80d10af603141478a3512da24ac5c68138851f25c425f86a10d9e1b744b784371b1e165c4b687450ba503164b3802f122605c44b080b713ee22e419980c512d9094e085802f1226128c0b88961016e140c2e1896b12de15a421b84f70fde1cc43cf8abf128a1c444b88a45117606260648d5c805f05c44b080b70c1e00bc42089f709d230442e18899024e1b04523896d125a25bc0f2810b086e367c4b3850312d620f43f7879f157e21dc4a24171816e00bc28485050e26244c4f489f6816f02dc27f8188816f25845a6896f11b621944b182530c0625b405b884111320a3c27d84fd12ce25ac0b8892d190e111c1d08770851f2d344b080b711b625bc420889912d233e44968171805e30d205ec32517b902de129860312da1b5c5a6896f11b600bc432896312ba244c24b86bd03f625a42578899051e01546948cf912ce24b4281896b034a12c411884050d360cec45c8171016e228c05e832d087d10160fd8055096208d411c81a51a6210dc35e84a30b2e17cc2b584d70bb2137c40088090fca0b9c3e285650c36101422644df886e07ec35e84a30b2e17cc0908d130b7a185c38f84050e4615945a1805289af128c407881314de1f143e38d1300a632d427a44b18be609dc59c8264895f10dc0fd84a30be621944b1895d0a0e142c4b3896b097e106c26685af043a13c43e08daa84a72d344b788db04a621046088c87113106265a6896f11b61834284850d04a622642828189099d125e27d896711b6244c6948501113110ce35e8a16874315ec1d0843310ce244c6088bd90c0622ec5fa896c886710cc1d0892d005e21944b186030bf625b44b78d291226111c0f2834e888f015455783f10ee50e864b0860d07410fc62fa83db0d7629bc4f383f08867210444c8c11099e0e821f8c4df1782030c26b43a184a634544b74253982224b4420889904a6258467c896905ab1b4436c4259819e2af2129c253182224b411d85d5123a210444c85050a1213fc4b3896b12d209641a988bb05aa32c21a9c4bf02161fd43a6874f13fa279c1b0868917ad0b562bf86fc84b317543888971189e1bac56b84b105a9094e608892d0476210444c82590dd21bbc313862b12e2251433c822905c61e6c395825304d317cc2b942599b5a25c4608892d1082226412c84fd1af109664b48cf904a725842848d78834b165c35e8055086e17cc25187890f221e3c3f2880d0f8a27b41a985d900a6113c6118d13046a08e430b84ab0349061e21b85f304760c54251833b0f121e3c4fe880d0e562bac1b085dd155e0f5c1ea810d0b3e347a09cc3150946106c068886512c612fc047810b194a1f643f1805113fa1cc43178361025a081c16381b081cf128c2cb85f11b2a048205bc8b9074100be01789610a0a259c27f89690a1225ac28688990c1a02fc608892d1202042c05b896d0ad212fc56587e713ce27fc4ec8970816f00bc4b084ff12d2143444c860d182224b428289670a1225ac05f86bb1a0a12fc4ff8b6112e214943d5402f805e02fc22280b712d6039c09c8a3512da1f2c4b386bb08361b644fb85ed0bf625bc2cb884111320a3c28784cf1226045c0c3424397f6023a09cc6d31082133c44c40e78f9602dc09c8843016e039c4b6844502ab32b451a413981ce02344b640e7816e039c09c81550311083e2518032833b1114287418990821c120c3c0f917b21dc443985bd12e220243f08a890f5504e627d80e70a0e22645c888db00aa) (ReplayFast.packedGroup 6 0x7e465282e301962dd4467417780ce04d44e68509133a04dc4a08c9502161bcc0bb88cf0196023c3f18731027227dc477837d1a3104e634f856f0dfa1bec29e8208826b00442d88067023a04dc4a0871113aa04e4352869f0da20d1c1a486fd0df625d40168645162a15142a088cf137e03e409a812713f104e638889d50022242c0338137128226c444286d913ee17b430688ef133a0df40fb8055027213bc27d89bf07e21d3c3b987c118de25dc132877d05d60afc21e413983ee04dc4a0837d133a15ec2d8811d136226244e38a0b0a1e04e446780f504a504d635d826c802304d44df8291039a275429c80110dba1aec14b8067077e04dc4a089b11312221c106857b09fa32545058b4b021612fc339894f0fb21f744ac89fd0f421f9441c831d075a2eb44158a23070e1bd42b6859b0b320b1414386390e4d083606586bb026e25044e6825d034e1b4436c84ff133a1dac3f187310c1e23bc1be8af4839b019c09a89bf0d760a440ad85770b6204740088137128226c444281cd139a069c12e86d10db217b427f899d08361dac3ec87e30fbe1cc44f6820d0d561bb40ca834719be2db44ac847703ca23bc055851707820df465c420d8dfa1bec4ba855b0792146428d820c84bb273409b8941138e3414605420d8da21b643598441065633120e6c51f032a1bf437d853d0c9a2c520cac6eb0dd22c520b5c32710ee29641ee816b073e0fe20bbc9d5002204dc0e086e50a9e100c37e870105a61bac37483eb162a065424a8176826b28e4106857701d312bc1a74067910e00444568a63054e073428589cd026a242c47781f7077e141c2868113133a296c03389a3037a0ac446789590a620ea437185bf10461f9c3fd89d5110e00444d182b112b21b8c09b8941063a2fcc531850b139a06f44678531033604d420d86bb1362221409e85010692271c35583290ad212fc37e89750ffe2b2c2c384d90ab6006408684ab0fb214442058a2280cf04d435d8a63039a143452d899d110e04dc00882a70a16273448588ef03ee0efc4a0898908060b8c4c9830f17e60f740cb8959063a1b8c28089c70ad212fc0338143017e03a404788cf0fb21f8c3ef83a90a2e1e8441f8a230f0a27b41c3825d0e1e166413f866a80cf019c09f8b3a839b29b413587fe826b04d44e84011839a274400888ad026b298c09a4011910e09c400889bf039a055c065811d13a20ff40cd813712820d9427f8609138e282c36c810b097e1a94585856911de12161be8a9c86cb15ec0aa41cd839a0b3e18583fa854f298c2bb820d09190a4624288ce839b221c13888ef039a22b400889bf026e25041be86bb07fa221c1fd82fb11b2233c5fa899d09fe09b62bd89c718161f6c3fa41cd87fa221c60b81c585f60fea008c3fd026e250451c81c511de00441a78b45041a242c10c8505039a0df413641cd933a066c4a082910ef21d540e6826c85232744477897700aa09b628388ac84330b8c1fd41cd91de267402a837d0262042c32840ef8b3608cc140873c802307144778a39002226c44c48887110a02fc07b80f501de1ffc46788ad039a0ca45668577068e274448581d90726256410c89d504da09c626789cc84331bf437d89750a8208263228b14838b28e453687ff043228da0abc9d1119e121c5c38b44826b2d14566848c80230ff409b89410022256418e86ab06920d1c34f86a9026a0fec13881c513aa1bac1e78209115a0a444678b11036a07044df84a502ae2732148c15b07f600444ac81c513aa082437486eb162a04dc4a0869f0d560d1c1a482710d52221c26788ad026e25041e78135063a27345528291147226fc0abca4902ad0a4601680f90aa2346a104c6ab027a0d220e2c19b0d560d1c1a4802d017e07944d88989110a0a444568a6301d207145a2820d0ffe082446789cd13a2242c0e687d511dd0a4609b89410d3e1aac1a3834904e204d401680bf0d52221c18588ef1326066c0f28137128226c44c48885036a06440dc88cf139a14cc14889bf14722d1410687ff13a2242c0e6876085231bfc0abc157138d09c614888ef04e21b62148c37d027a22b20abc44309f100463558349068e1bbc0ab8011016a0e441fd82a7059e0a420abc6f10d560d1c1a4802d0ffe07641c8815702ca0ff20abc36502ad133e1fd83fd05f6257a257c0f70ffd09b60fb87d6826f12042578325068e0d2401686d30db204dc267815b01f202cc1b6826d0179133e369832506920d1c44388cf18fe076c4d381bf136512be1928347069200b43698a3901de1ffc250c1d709f610fa24bc503137d08266cd82090ffd04de3698325068e0d24531802d026e1ffc53680bc891b0d3c07687fe890f0d3c1a3832918fd083610f820d0ffd12165c3857718fe30b43ff417593aa0ee41dd83a7126e242c4678959038215240f184850ffe038c0ba448580e21c22240c0bb12dd0b7e03a817680bb1bc43778b1480b71aac60640278282008e5618d9680131a8c44386d10da602ec017830b08f627340118009004e017c0a08401129e1c4421889d505c2080c338846b0979009e05d802f0616019404180a10e22080c4ea402386162aa413c825515860b746cb840080130024011802700b6017452a850f04aa13b416f84870cf911ee28589de835b069c188407d897e332a00dc10b01a20c5425187d90fc6))) (q (q (ReplayFast.packedGroup 6 0x3760de803f001e010406e814282af01545c240a990be1b4c054414f817e035c0a181bd0ff903ee007800d000a03a2054c00f001a00140ab882901f6216c35f8165029e02a442f8b9114d2304451a8855169a17b43068883051600244378597083634a42de884d1002140420284bf10f5059642f86ab1abd055e0ab850310fd055e007885f0a0e0ba40a780a9008621a44388035008203ec42d836d09f6141418b86ab10f621bc5a68a69172228d4004885710aa220c14583a307060694219414f90be0224043807f111603ec42d814f02ae294c0078005001a140c3888016829f1c440a74157801e0ba4608871110fe14243078a3510de21546948882829f142c43f40fb90be001408f8d5e8153217c044808700fe010c007800500820034431832d01520dc41ec80e98176207a054c6d310bd004600a829480130044004850b139901761708670804b0eec29c8a72802303a44568009139a00444938887029e275435c802511de02ec4b7805d02ca233c0ab89bf01f614e44ac80a90fc61e4c0d58ae712821b4c1ec8d2f049227444af820114c210020b2c02511de02ec4b78009139a221c0318959092e03ee0a789d5004a23bc45680e9017625bc02e8009139a14244ce8011124e034462087910fc203ec4e8808f192503ee00489cd002234bc27e8165128102a6008892701a200244e68b61192501760088927110e0eec1d388cf00c62562012c14f13aa22b400489cd0022249c443816902ea0eec1d383b9126e26fc46789591216070402e80fb0a9a14fc58a82d7051a2074179864b07fe0acc4e8894f004a02a42fb40fb82f603ec16f4169915a00244e68157137e0f1c00489cd0022249c694805513a2180c27e8c11138e28a44a041578012140c4e6414f890200244e68497029e002428489cc829f22b44ce8011124e034400489cd01d2053c4778d2913a2055c0b489410da613f44c389c712b212fc2db852502ed05a600489cd133a22b40a788ef00aa05a46494157801227340ab819482d322b4008892701a21afc07489b1110a006c5148b610a4a06520a7c8ad0022249c06886bf0012273407489b1110a13f464a814f1282006c5b0852519ae06544ac8165879e18a20a7c009192a273427e88ad0022249c06880e9110e1b4c4018d2f130e233c4e88959011e0c5c1d285fc81d322b40088927070603a202ec1e3110e017207ec2151b6d03ee07d8165016a053c0b480fd100e00b43bf83fe82cb059403a420d88060ff4181894e832b004449386fd19ae1c040ca89590cc20e8c485417782ee1bf2104c317074e0cea004c011124e002413588ef03f608344ac83170412233c1d286bd04fa0cec3c8875504fe2674306850d09fe304445689c70312250213fc011124e002413588ef03f608344ac83170412233c1d286bd04fa0cec3c887e10eaa2a5457f88ad0a0e26fa13ec20d12b200444938209119e0e9418b800904d623bc0fd86bd070609f4456899d0a0e26fc06b8a9f15fd082638889d5081a065410486fc838b09c40df88d9129e0712138c3fd04fe100a106c271041a2dda13fc30f129d09f60088927070614344564271919e09c40088927017625bc182890b076e221c4c983dd05f60b8c004826b11de07ec1fe8719182e06341c888ad14fa09f4064894116461e3c3c182a30c6218ec2d689d484e3233c0088927001209ac47781fb0d7a02ec4b788871ade0fec1588941077e22b418a837501920cfc3c4879113fa1d543178a95138e13fc4ce426b817625bc2bd88871722019a106c6ed041a335a104c6fb0a8a0822039c61106160fec201807315521cbc13c4073831e027c22c884880cf0c2c3078cd907f6019c0c7894f01220b7417089b70cfa116421840678106020404f8d67136d00264e8807300ce09ac4778607001230444a0426b8022249c1ba808d12810026008892706ee22b4286800880e70044493807313aa193c13585ad119e0e944ac4073817625bc0088927110e0eec1dc83a7119e242c4ac81e304e20176036807100e6253c3ff805d19a109c6443896f0ca60c1440e82b70c3a2efa136c8d900ea0a240b382b680cf274403388cf16ee09ae327883b032a1bea12ec317071508de327870080cf2744033899d0c0a00444938c1109fe25044e3831519aa14144df4067888a019c47780098c0e002451a40678022249c12e89bf01ae14c4539874f152a180c4568c11128208dc033425d8022249c3018c1112820c5428388ad00aa069c0648011124e2cc435c89d913a9094e02a8310846f0c5466a420d8a8a155c10486fa8023004424041cd8106022c0e441778e02196c0ca41578a9614f40ca8cdd162904de21d83970f6e08dc69e41358a72208a033c501138d004609b894100ce0474008837d01d3049c47740118022274407489bf02ae019c09b8941026a27340bb8a7113a905de4e886b704da04e63688a34826b00444e8813913aa1b7409a8a348273193c37d87010a96065209ac0670022055c4e880e9137e032c352813918e6275448583bd0a721a844df898f0c06142425f8455190103a65668a39168a03a2008c135139a125c0338135139a14244ce8c950022242c09b8941083605dc4ea863b039a1a941a3834903ca02fc04787df13da16ec2f6847b14b5073620d84bf0d76042c36c89f70bda23bc1be81f700aa) (ReplayFast.packedGroup 6 0x26ec538896b054622a4008899901a2272c35f833710fa26a427f89c3025224f46be801b05da2d8447585250c262c1c37e42ed870612fc06886bf1646006c5e48b61013a149466b401181a2272c4b586bf088a106c33682950b2e17bc176852509b61f7c4f683030b7a18c40f282010b5a241c17e8b3d0df60aec15a86eb0dd2124c16c801085db1afc66b809d062e1c0437e86310dd23584176880b120e1e4c10087ce85470a8c190c7010dfa1bac374865508550a8e14489cb0a4a0a8c4838267013a14044e184bf0d7e106c26c87d9080a165c18842f1874a0d02151c501138612fc100850d1332087418842898a1a266204cc69f1469012e4e784d30096049417689070546141c45482f10a0a266462886a70dd610ac214865b1076172c465809905110bc6025812505461a7c62842a39396141c05d896b05e223ac14a804b024a0bb44838cd7013a134c19b88a9054635f403086d302ee266404c88ca854713ec4e186bd105a1e244fe8b91054624f2178c04b024a335c04e82ed120e0e8c18b831105e22edc18442f1870608f2176c7f313561c0437e80170cc20eba151c10b157d012e37485050096191437c404b8dd235a44838a431196266415186a10da60a1c368804b047b141c454404b9332270c21b893d062a0edc30a84a3066e21f44c089a9019235f41b2810b11d633cc0d182ed13961af410085ef0b2e10cc2c68ca3009624bc3c483d5047a106437342ed8c92182c27285ca85471ba46b489071486232c1db84d30a0e22a4064809905da0a5447580550546272c324828909ca0a9a151c20106721e3c39585f504ca08c40d282a285db0e0c14a88ea813303241db8337146a272c04c8383064235f204cc2ed10fa26a404c875a81b30bc406c840a873f13f4491439d886e1b245a98d811ac10e5e35e852c84c71b8c1e8866904c50b4602884ac85871f94406848e85430f646b780a387fa0b440c680a30121041e11d859706ea0c5435f84a301a211bc5908c070eee042c08387890f1e10e4406872b0f7a0b0c1c7804f0e85099e00282b1036e053a106c2650542099a002c00504190e4600289e4838b00140e24271800a09c2039c00500e5019e002806684db00141364075800a01d2158c00505610e2e00289b686c7001460b4063800a018a135c00513e106760028718832b00143e14177800a200a0bac00511b105b600289b282d300144d7414f800a201a0a3c00508e1050e002846681f700144d340e9800a268a06ec005132502a6002894e8123001404840898752051a043c3b706c500e601c874680ff24b4021c02b116d01060648cfe807f001437183cf063a1044209840f13fa20fc1148abf15d62c5c118810104d6204427c86650ac61c3a007c5390d6e035c1dd800906821e4439487e11072003634186f480131a5434d8ac0800b03a4002800f001a002401f85050fa100fe007800d000a002401f8507104900fe007800d000a002427d88110fe202a401accf90621002607d800f000a0034021801700fe02240438a53006a209428687d10fe202a401f8041029e1fdc00485011022037440b8375062a1afc0b48143037a1ff466a83bb074a0edc413809d1b861fb20b4c0a9032a08ec1ba80bf027a05dc20140dd801e00140068043002e0cdc06e87fd0a62180c21b80a90d96003c002800d0086005c36c86a5069215a405f8d2313b21adc413414f801e0014006807f0112021c529850d0fa21404408814f02d2205a0a7c0a9007e003c0028041001a053c32f808e82d3003c00680050a02204425f841b0d76010c00b80a9066e03743fe853109b21f64406815989220c420aac711104d00d6002800f001a1fc40ac8811006a13fc08e804302a900d6007800d000a01fc044808714a602ec40f80a906fa010c00b8871006a1fdc27f87d11a522fd440b87fd0622111c0f281f714b20d3c3f68cab060a05b44a94159801e001400681590fa202a4366807f0112021c52987f106fa010c00b81750c12011436c823b0d3e0d4c38887fd104e1bec37e864902d105d60078005001a05643e8807f0112021c52980a90fe2010c00b87f719ce205c30686d90d4a1a7c388882714d208ac1a3415989de04740ce804381520224043807f001e001400684fd0a061424285881114a61f44412810b017612fc40f80e90fe205d402a837d0fee106c35d8d29194a205c05f80cb0ffa0d3c0e0822b06922dd41fe8327055a0562004c8830086002202ec5d500b901ce2ea807280cf175403340bd8baa02f20d7c5d5035d0dc62ea8440822f175408b43658baa1d2219dc5d50739080e2ea820282e717540b9432d965e0022188cb4d00110c0e2ea8a8085e7175452d42e98baa285216fc5d517e50b5e2ea8b5485a717541d942c588a6002215bc5d508850a9e54d8008854716a400442958b860022148c5d515b90a362ea882e849b0934004424b84960022144c5f900110a1e367800884ff1804004427d8bfe0022128c5d504a109562ea825484d717ac00442498bce002210ac5a3001106962fd8008808b28ec0044043808a010c367868a82eb11140548351008a095c67c898b110d03a60078005001a05d407441958bda011402185f30bea221c44186cf183505de054831505c60c1442b81f30eed05d63078043007e28f20b4c5450aae11d20b2c5290acd)) (q (ReplayFast.packedGroup 6 0x441dc802711d60dd400e83150a0e26ec28089c3097e02c405c88ca8163035c29c8b36804f00741df860f0a1a02c41b9896b06161cd456f8401004e0242058c01d0a02270c28389bb097e0c5400883b901b62cdc29c80b081b7007428389bb01ae02c64658507094602c405cc3cf004707144aa401d877e00441dc86b911520ddc0118603003a02ec4b583cf0616255409c8401038a270c0cd88cb01920fd200ec5b111520ddc18a801107721ae425189a910fa23ac0f987330f121e443c789fd0eaa1f8439580b91376034406d844509fe270c08584bf1452081c237801d009e0b1c119876281b7034405d801107721ae4399878f0e561e443f0875503e60ddc4d4898110fa2664586805503060594097835904be0bac1728743036218dc00740b991d622a42698505133201545578287042a13ec3ad83e30216206c124402391520ddc1df831500220ee44e5863b040228643c7872b13da008c4758da1050e069405c8505133213ec2fa877500aa0f8c2ca838f0462092205cc9cb062a22a41bb801114321e3c4f683b9077e18ec100802311d636843c887550f121f944fe833713760e1433680d106ee0c5400886b90946260443e84ff040e270c08584bf16a60fd4514842d012a04da011c37700221ae405d860f12d60c2c200819b017226ec23680d1001e270c1da88cb09fe011c0118174817314141888c23133102be057837511d60ddc4548373074225aa057c0bb120e0c5405781a901721e3c4f680110d7225ac06d89cb0c7608041888c231332143427f88a90c5e270a07fc337115218bc4e184ff133213ec1c240db81b623ac18a8aeb0089036e18a84a306be06a411881010c1634b414a830b02721a8413c89c305222c5c454850d0a0e04fc18c8141006212f4200864300ba19f205cc23100220ee435c843315ca286c4e581e511d6182c05d85e312d502be05c80af12aa0c5400886b9120e0ee43cb89dd143623ac18a80110d720cf403188cb0f4e032408988a8815f004448383b9062a1ae43cb89dd067a286c4758ae503da07fc0f28433139627f43d4879d0eaa20d43d189a9130221f436f838707120a7c1418299015e1bd4392851502be1f4c38e853502fa06140bf80db150625ac13586070262011c13d40ed8d72299205ec41b104102ce05988a9017a0d1c1a780ed024902f605988a90a0e26ec34e88eb14c600440f280bd024a005c6068349159a15dc46580bf1396241c29c83bd0c760a2435b841b0bea16ec40488050fc220e407f84e0817b02cc454850713761a74475801110fa26044d480ed044a30d44e5893d0a02270c28686cd133202f418840e580221adc2808b61138502f635b823b086e17cc2cb8491099a0bfc23e841b101e18e46c989e714de151c1bc40b5897e088c24840b3816a272c022822f016624f41be80b5139603944dd8acd002228d409c86a513860d240858c6b0ce61f644fe87e5032e0aa2059c0b513962b3411782570da630d45e780bd005a02cc00b40b5817625ac08e81bf120e15dc17b80b514b20d1c1a78125005232ac18281cd12a502d607280bb12d608bc18881bf120e087c09283490aee005c05a82f704ae04746558305039a0fec0c78091014a045c1f5839b00ba0c1c33d842b05561bc41cc4117822e1c1217bc57702b6352a0dfc0e5137602ec4b5822f0622004436e8da1100227f417b85391196071404e81bf06430df467e41bf927a05b40df80fb07850bde008834d077a0eac46582b7838a0272117c8eb052a23ac07280bb045e184c4b58c1100cd08be08e814d0a1d0396072822f11d50396188850509f604741b286d3064a28e41a48347087e075c072422f94da08ba0fcc2870db106ee1a781e503f10496194832b002d004600880b9817625aa008c311139e004449180b90a02270c0dd89cb0d3a23ac1908525078e141c28689bb05ee266425f890703ee087205cc9cf14e222a409280b904fe23ac27f89c31376272c30683210a4a0f1c46580cb0d762d843ec880d0fca27f460886d9127a0a1c085837d1056144c38682a884ff0a543098c1100e502e61e388cb115204944dd80cb064214940088923139e266428786d10db217b405c860b04fe272c2cb86bb0836136c3ef89ed1ac216f4099c63103ca1bec35583468173273c00889231152049428786d10db217b44cc89bb064214941e388cb130226a447583d101720d1c52c8bcf0d561ac4195809d127a1bec4ba80f90c62156c00c85190266272c02282b719360dc2099c37d00aa032c35d841b09b61a043ec87e30fbe27f439889ed15e230f409940b9915204944cc89cf0a1e1b4436c88eb07a20f1c190802d01f202cc05c840b05ee27e2205c6d10db201141b88519154a12941fcc19907f90f4602a89bb0022248c4e78c3506920d3c49e86ab03ca0df437d85c71396031418841258642273c3d6812486430c844e743c9868e0d2401689f9045612840ef43c7939e0c844e785570a8a1eb421543c185da0ece0db80dc85ef323c32b83050df616b43758720837700444918a63159a005c2d580110376248a117ca39002e35ec51b419d8dda35bc1ec822f07fa0bdc0ce430387620222099c133025e068c59241978e1620aa08cc119032e06341ff42ed82da0fec1ef8362854703ec200404b876e36ba008c04b1376128c04b804b139e) (ReplayFast.packedGroup 6 0x15ec2af41978af6156a0c5c57b0ab105fe2bd850e82e315ec25e41678af612920afc57b0ab9000e2c9800282a3071c001413f8372000a09bc53f0005049629e8002822f163c00140ff8b16000a07ec5910005039625d800281b7162400140d98966000a05cc54b000502ce2a78002815f13f4001409f8a06000a04bc1c1000501c618582b0803b007414380710db101f6284800280e300740d2406d897e339200ec01d00e201b44d6401d803a22841c1812711c501c600e807111420e0c1bb88e31a5e24d2038c06714e226d2036c4a30a1a141c4c880651341019e3888032804f01944d6401d804e0074019c50b00050076388801c804f007401387110005009e450801d0d72127424d84a309fa140c28489a51342264405d80d107a6008c4b18d230fde238c29c879311862824012c063013900764da849d093600944d0802711c60074309850d114202ec4b18c110a1213fc49a8003134a0c546678625077e0654461401d936a00944d0802711c61274251899100ca26b43058033114234b460886a10da224d42878a9707de0c5447f87ef003a129a032c49f093612642cb85ef08363062019c9b5004a268401388e3002234bc2858066804f127424d84a3004e0fbc0198991099a29c44d640338946127401383ef0fce279c3f78793134a12fc35f850d11420344232852519ae253418b8aed067e23fc0fd87010cba26b2013c4ff0d7e127c24d8499094626442f980270a0222840688055089e1efc3e4880d0f261cc42ef801715ea1a640cd833f047607cc49a816911fd009e251809712c5009628184a30022141c28284fb114226444d2802311c62e440334023893a126c24c80550be6113c3df87e5101a13c434b8016803b0ee41d183b7136a253437288c2802f126c24f85d8802302ec01740038622005c00e85050022180c277801d000623ac28388a918220d92008c01d000623ac0128999002224f400b8cf90479005e3a8801c8023007401285071152266400188eb00aa1b4c4e580b3124607ec25185970be2004435a801d002e26a443e84fb0dba02ec4e1896b086e12c45ff8023046a106420f8955074e0c5c10483090f1218cc3e682e6804b141400e4023800623ac118823b0ebe24f200ec023004a02cc49184a30066232c00e83050581008e01288cb1376005c001801d002222a405d896b004601944aa80b3034a009c491839100e2066c1d3866d127a11b415c4065803a02ec4b58305004a232c0368027804600744dd88a9017625ac1828017000623ac05981a502d2248c1ff8071127a03441df89cb0bc203fa011c01d004a26ec45480bb12d6232c05989230722034449e80230166248c00188eb0476005c0088a090f1227f41144025815e26ec03288a9004a000c30686030cd9009604f80271376005c06b8011004a203c1dd80651152007405d896b060a128c00188eb00fa3044329893d0cf20c5411d8665154202c203ec9bb01ae00441dd8017000601f4475409f9376005c06b80110776019445480bb12d6000c475801d034a01c403ec9cb0cda07ec19c879109fe1f8433989c2804f26ec00b80d7002200943f387970a720eec03288a9017625ac00188eb003a17b40138071139607ec19c800f0f2216d40b84071860a194c10a82a70cfe115c0f440278bda128c00b800311d617cc4cc8c1109fe24f44e18315004d019600b80110d6e0eec032893d0f4e1e443f080d70a720392032c0d700220eec00b800311d61b4c2868501146a26644e1807d1395005e00188eb0166248c1ba838306fe24f4454896b05da000c47580b312460dfc4b583050039000e00180170172232a00bcb91062224f400b80b312460c5400880030dba14344cc85070a0226ec4e180d70179000e0938003002f272c00e82170ca6181c53f8a34800702cc4918017119600440328955075a1b7c00e8297130221f435a8b91127a0c741e78071137602c429c87a7098631f43c4872913fa1e8441c81a9070e000c07640718a0e22a4064858d09f6042c4e14065815e01c40324075831a062c53e4071817625ac00e82fd1add01960328011002e232c1dd86b9094602ec4b5801d05fa24f418a8071115203244f5878913fa01d4040809f07f60efc1ae8231071501d605d896b003a0bf405483fa80e302ec4b5801d05fa0ac2032c0bb12d6007417e8402802f007405d896b05fa01944aa8403003a078c0ba807502a2059c07e801680db007413680750cb2191c0e54065817625ac0ca80bb12d600740bb893d063a0bf400883bf0166248c25186b900ca0794104878913fa0d74118840302ea0b8420180670589019606c80bb12d6007405c82fd056601c4036840302ea0b7413a82730c26019206cc0bb12d6007417e82d902ea100a05cc01d017625ac17e82c0803b0074057c0b31245003641a89e7077a14e4006401d815e007449e89070ae2141c4dd80110da628d44e5863b0a02270c2868999001e232c25f841b07721ae425189a910fa1b7465b81c512aa0c5c05c829511d617d46e688231002202c40485290a6a10143c987e101b2077205cc5971b3a308a057c907003a24f44548c110ae21b4c00883b90d72128c2f686030c1e069430689cb11d636844cc866d0c760e0c400875b0d220c2434d82e6803b241c00e80ae804f12fc08585d6803b009c107801c804f)))) (q (q (ReplayFast.packedGroup 6 0x26c0e0406f88d60fec1ef806f01f507060c782b8836f03a40db4091827e054404841b78176259a0a9c23b00aa055c13481e703ea0b94175822281d30c440748113077e0fec0748113077e03740db83fc81d3029445282c102a60efc45280a50382239c0748939079e0f544a881c5118e354c14e823b062a128c4bc80870f121e3c4fe872b06c209b408582ab132903a60a983bf01d2231c1fd83fd036a0372074c153077e070447381d701d2270404689bd014a354c0fd83bb06721e3c4f68da1053b240c18283fa81d31b4c05286d90c1a02bc4ca898701d20e944a841d7814a054c0e088e7011a26f40fd86d3114a0fb40d386d90c1a26540f183a5054225420e0c3bf059d054e0e088e703ae054c1a8807283af070447381d7118e27dc368817f04df025c66c41d78382239c45280a51aa627dc0a986d1137216840cd8cd881cb039407e82a28383029445283830946070430684ff18221b644dc89390d3e01f42b4826f02161c443cb879d138227743aa87c714d206242798903118e1a1c0e28aed12a1070645280a507da26540e089bd03f601ec49c86d30542254437181d7118e0e94074407b870601ec13741c1811a04e449c89b902fe07020ebc31700aa0e0c25186bd03f6063449c839112060e8c57683090f121e3c3d0872b070e0a744bb40e9914a015405283831aa603a44dc8139137a02bc0fd81ac81d301542f980a507060cdc4bc843719f224e404689bd150a07ec2cb8bff067212c41da841f0f2208e411a81a304ea19da052c2c712a2029430689950c1e239c48f83110d8603a41fd8403077e063c08988a502ea24e439f8cf9031a26e40f280af0dc206e20bac3df01f62f3c61a817502a200b40eb85c502fd063611d831d06fa055c518835c81d30b1c4a880a50c0626f430788e70bda247c18882e3060a037448181f701d20ff40b683bf1272044c10b88a481d30b8c07481b7031a2294519821712710b1e052860d132a183c4738603123e0c4452c8327038a09c41a481e5005a02fc163830501ba27e40db80f8858f066c1588d6f114a24e41be8af5144e055a052c2c705da0b9c4a880a904e20c3c052867c85cf1b643688c1105da0efc08982c706220b9c473830b0cfa3364039817f01f90bb636c82ed12a20b9c16788e685cf1b6436889b9182224e41e78113114a042c34f83110d8607041be82a90ad21e5c3ce871114de1f1c4e084f314d229c437d868712060f844de42c78db21b444dc8c1112720c4433282e7059e239c1768951079e044c16388a485db1a7c352827107f61b5406e41c1806601f40e088a485cf199448f86d90da226e4608893906221b0c1df805d0226188c452810b058e239c18581270cfe0b9c4ca84e902fe10dc4de80e50b2e17bc05485d912a220543cf8abe85cf30440398310858f042c3618cf906fa0aa44ca879d0f3201f43e388450ad213cc349870e858b1b7c50642c1824e0e0c47342b985b20242155c4ff1371001600283fb02a202a2150c9670ebe0a845534209812e05b20e0ccf91329025625186bf062e0cf43c489fd079a160458b81c114520f2c04a81b0802f005c1044107802e041a0c3c017030d0a6e00b829a8037005c00d4089802e0222153c01707e1083e00b820e853f005c31b4299802e2782146c01710c10a2600b8bca84f7005c3e64275802e32d2136c017195d06c600b81b084c7005c61f425f802e292a129c01708c5094600b87ae8493005c3e9423d802e1d0a119c0170e7508be00b8722844f005c5944223802e2c9202cc01700b1075e0eb8250842f0c741e7823b06fa2e5a03dca3102ad01e611483611712225a03bc6eb0dd21aac353842900f2174403b834717e101e610b855100f201ea10bc6e90dd601ec2e386ab00ee2e9c380819189ce0d2203dc6e90dd610a4353864f0b9501e62e3870080ef1ba437584290d4e16c45d585cb0c0e0cdc37586e90852180c37586e90d4e172c2e7865b0cba00541134065986a0a340ef4027878205b200ec0bb11f1005e00b89b50e22007403e8990803b009c36889a50da624d414386c10322268424e849f09360f4c00e87eb11c61e1c2f9823b0bbd009e0c889a1002e26d4230845f08ba01ec03c80770936126436c85ed146a26b403689910836009c22583c50f8202bc4f3852f09c601940d2406d8c1a1b62013c191134201b43648310803b111400e891b0322268414a84e9004d064600b89b50e22027a011c0b90e01005e188801709fe26443688a3509f626b44d086c300c9005e53881910622269436489ad0b2e005c40987c7042e2684117860d0c1e26444718023044508be6088935134a0c443648191135a165c00b88130f8e085c4d0849d093613dc08582238a0e228210bc49d093630a20c8c3110bda304453889ad0bde17c44c888e3017601cc4b140db81b61bf4290819107f1036e09280db07f215e2036c49d093612640364215803a0c32107c6b506f1061e1ba818684130ea418142078d920b9a083c5f1020d00fe363803e83ff1b24177401b86ee006a0f7c6cb0a8507b6364826283c70e0c12940b1877602c20abc5f302ad03be0f780ee83bb1b341a941cd89460e020e5c6c9086907261c18a9483130ddc0c44113823a044a0e3c6c5107907061bb846c80eb063c03a41bf8d7a20b20d5c377035506e62bd81c88353) (q (ReplayFast.packedGroup 6 0x1dba01fc3a90dc635341d88148802b03ac00a803e81c72384184899a807f141401f80f301c605343e84015802a03ae0748966802b111400a817714861a7c4fb803f01d6290c37586e90aaa1c0432a87b10706309a0bbc44501e90056222801501eb15545d480f5007d00562228015007f155411b81ce802b027c2aa8cd7013a08dc3808a430d3e1ba43758015007d05362aa8a430e021ba437580158caa005201fc631062e001c1d180e301e603ac05f855302861fdc35e8201086627dc3c487910f1e309c01f87550e5627b417c80550bea2bd45da826512ee30f40d082bf053504fe376809912ad048e34b84c30bd2083a078c0970805036e1fe80db07f5028e05183fa81b704fc06e407188fe11e422840238bb217741648240803b05d40ed4007800e24343888022800f0074011807101b6242409188f301e222cc00388d3052a29b43ac814d120604cc13f88fc82671dac3ef89ed058e04cc6b0414d947203dc3f64007829a05dc0038071004603c445981a7024623cc06d8909023a13fc48285051206077c29880cb0d762d8447a87e306fa0cca0bbc25701e2048c47980db00e204740a681770df61bf40ca85410e29065609188f300e2047406d80f104ae05340bb86fd0a4a13fc48288b31212008c48180cb0d762d843f187310c1a30541be87f482ef1aac1a4834713f22cd20a6c8fd01e222cc06d8909004601c4188814d0df61bf431887150a82240c122876a829b095c078812311e6036c038811d0d561a7c376834705c60b7c47b81e511ea0f3c0c640f1824623cc06d8909170e05dc47e814d017e03d407889030fda0ca41a381e506220b1c40487e115f214940c4c4830df9053609188f306921aac0a6417780da1a7c0a6c6fb1b661c52091c0db121201c408e84a30d7a048c47a8c150da60534469828b070605dc47e84ff0a0a09f448289871206165c47b80d1097e0c5c3718d09067d05de0bb814d11a6036c48480711a5206ea0bbc071029a234c1c180db0516048c47a86d3182a2424011811d1166069c30688fd17ea078c48183a509f602120a6c12311ea036c484807102ee067445988f7074a08b2091c07106ee0c5409188b3031205340ca83bf004601c452489031632290a0c4c123116601c406d89090046234c0c4890519ce06ee4818a430aaa120a0c4c8d3121201c427f88fd1a5213ec481412380e2036c48480230192048c4698b230f221d540e4818911fa13fc4824123824605360a68904824701c40648023034e0fb42d083bf14c20fea06dc6f30132048c37d40238526011406d809f120602bc48280230c620ba4486801d05260a54469807100fa23f402a8287023a24246de85f50d7634a447986fd037602cc47a82e3864a0f2206dc09f120602bc011801d05d22434149807d11fa0a544698071023a1aac04c86e90dd61bdc4848b9b1a5212244798349068e036c01689f90006025c07c402385d2243401182e90df62432149c2e9121a0a4c37d82e9121a0a4c011c6e90dd6008c5cd429385d2243414986e908e50a4e31880af120a027c48184bf00fa23f403882e311ea30542f682931212165c5958aad017e30d4479429385d20a4c48642e38c62027c481807d11fa02bc48282e9121a01c4085839d12120a4e14981250df90a4e3248292837723cc25f837d0216329405f80cb1166025c20182e303750ba664882e911a6183c03e88fd06720a5404f890300e2351460a4339803a027c48180710fce279c339826f11650ba603882e91212180c0468c1506720cb612b84ef088a33e404f832c85d300740388311067a183417488fd11ea1b4c1048075013e22cc47b89030dbe032c0ff433d80e2305467c833980fa23f2174c071034a183467c88fc80e30ba41a68339067a224403880bb11f20d04022850d06310d0648183530a02241447a88d312121aec188850d06810d4e2928531116606f44bd42e9869a0cf4481889100e2234c36986d9034a1404369850d11fa241421b82e9096a28d42668908869b00cc448433986722242161c5f3086e08ec36684bf09b21f643ef87e5101a0b0c3b485650bba0434225844d0b3e1674255804d05310d0625f88fd121236f469b8490867b141c44840718c1e0a54019833901761b0c2868501182a23e447e8507120a01c421b8903097e0c6447b84b512120c7437187c70b2e1aec3b3433980ce2432116c0c90d7a27dc36986d111ea24141e7837704590c663278a350c061a841488030861b01ac0348199863a0662141c667050618843d28ac6860f17bc09a43038746080449742f7883624ba178c67d0cfe188c02e42ef8c76362a176c27710261f1c4078a6f102a1e4c2f784370b2e080418b86bd072e344c1a0863d0c6a364c124872505020752009c0b9024a004a173c4190c7a2ff216cc2cf080a1e22167c31705e10b1e2cb85ef1ac50b0638889d283330ec404440d988d2036400181990af10ae6263810d09e50ad666b85ad0a3a18fa159c69b06aa13ca155c6450ec90a8e322883685431b7437188af14c623c43208a5912b50a76182895305660b641fd426d86fa07dc6d08b0102ad09ae1c9839907ba2b820fec1fd176109862518b2c84971cfc0dc422384962a8a03ac16d1ade01d406e414b84c22ce413b41498292052c14c41d787f60ff409f826a8383100c04dc2bb056a) (ReplayFast.packedGroup 6 0x27dc60882d3011a22ac2cb860d113e17b4447884b1136229c0bf8987086e15a45218897111a0b8c37183a911261af418b81bf098a0bb411a80d3000218d433380e68003000413d40d389560b9a000c00101a608520dfcd8d09e106e6262827b046a0bb20d4c1e516fa2f3c449408b8106022c0dc418b831606761ad86fc8317062c32280b90f621bea0c9cc11011a183445582c7113d062e092818a831b0c5c181418b8172300a0b9c221000d057e2bb800682871f6426e413193a6249419382b482570edc66a4129821603445874123824623c4095894309f600d44e44123852e047447880bb12e21b4c27d809f139204ac02a812913a6048c0fb88d1034e0c4425882310ebe02741d481e300060c9421f8be913f20d2a094c4fb025204ae282899e82532724478808d128633e40224123800e141c4578505133e015444489d30bea07dc01a89430da60784001838303a60c440e284370b2e12c404e8bff046a1b8c0df8193062e107c20c87890612081c31a827a82370c2c03088af09a600944cf860f0ad22e4421b83d30fce1fac53787870236274c4fb84e902e61a8400182910c4a10bc05088d115aa19f402e83e4823709dc69d82c680c3134c01284ef023a05fa012c4ef172223944a1850d115e0184282810b138215a456587ef0e621e7c3fa8abf004a234208ac6b913b6000a088c665014f19f42f280a182e2029c04180a101872aa412a406389d6235a01cccab00c600e40af8116807315dc04b8b8702de0d3c10f803880c732ac2698a3900c6025c37087111b51018e2738a390aee0d3c10f8143028e06a404f40398286051c0c54019822200e43a5859f046a1eec5f24003862200641ca81230c1e2354001892500c607dc06140638252000c492841b0d76063444980190246183c46a80550b2e17bc5ff843700c5030e05d8913000e0c140c6889302520064091860f11aa000c49280c301960e7c0028921122233e4371890f0da607fa061c0bb1226001c182801901e222d200cc0191242063444981230c1e235400189250b2e04a42f786c30176244c42c84fb123e0454407874f0236001c06186650a26176c4878391116a2c243b5825b0fbe27b4163411b831a224c091860f11aa000c49281290e2207dc0ce8928818704a400189250bde006449084fb123e106c091860f11aa0634449805510b202ec48981150f82114425483050cf6195c061411594de0a9c6b081e503ee18c4003830503820fea07dc3350ef900660c688930252048c30788d500aa000c49285970bde1b0c05d8913122a21642b48cf9086e243c36980fb039615940e3869b098e04040848019154e09dc4888815102607b43e282d1089a08f4119841f0832092438d828503d6075207dc18d025213bc05d89131126048c30788d519f2243c3698003124a1fac3c38277046204ac18782fb01f604541b3811b07f904ae05d89130252063444981230c1e235467c890f000624943f5878704ee1b0c21b85970bde176433286d3003201543b4844f0952113420a87e714de1fbc398844509de05fc33d86310b0a04c4095825b017e308c35a89290c8a19542648ba6831b048c30788d50d86000c4928129006614042838921123e05a621b84cd0969048e00189250b2e04a42f786c30176244c0918893006614042838921123e15a421b841b097e12d45a387eb099a12a43c388d50bb20c2c5af41238176244c608890f0252000c49285ef023a048c057892119f223541858127013e328c48f82311a72367a091c0bb122630444878003124a165c09485ef0d86245442c816912421b4427d89f7123e2a1446a878117ea015445a80c503ee001c18283e9125214bc0e48123101a12a45af8a2a82d302ec4898c11121e000c4928597025217bc222856919f2042c6bf88d50b4a199418582310cfa179405381708007000c30189d90185033e11d85f300aa1b1c371831d079e33f40c687970f3607943d1872b16f209a4003820d0a4d000e046890f025200cc057809f1126248448f832d0216235409382951a8a1fbc001879f157e2442049c169000d00660808915046208d411c836d06ce0cc419780fb102e024c00c827481871c444944063873e2482001c0bb1226074409486c706a2245442c87ef0fce1cc44f381df125219cc45a809700c6235402a832d025e249406780c30bea000a0efc1290b5a335c09280b317e222d449280cb011d07462b48711105624a43f787310fea0fda094c9191556141427f807d1126247c490856903a22494094890f0e22042c41589290fde1cc43cf81db0fea2afc45a809d19ae1fa42d641db80c21e020e8c1d112522464282891f0d7613fc49084bf00fa15a455588930252243c41587e713ce2f5c1fb4129825224620e8c919039f1c4403e412380aa17d420d89d708a21f044f38a6f07b6048a0e4c5f508361f64400825902461362001c41b0d6e12fc26c85250a6a083c40088090fca1f1427984510ac612a400141bb860a001a0d0c0550189067616388090fc21dac1fb41958aa22cfa05ac6cb016905de3f781498e621e7c2d38148829b17c42b4810b04760d8415482b30fde1cc43bd85a703fa2e64131414984761b2c1b082a9063e0f541eb8263051a3502011c7690f0e008a079c6350c7a0942075c4c309820a6202bc2cb03a1008e01180570e6e))) (q (q (ReplayFast.packedGroup 6 0x20344f6806d0da60a1c44a85970be2144c2dc86650c6206ec3068678805300e4008815f03aa00a452c824881bf024406f86a501c228d445540e1802200e409e819c81bf02440af8039068e08540ea88ab01be1fda048c011012213fc00580bd036e00e405f87110622067430686c3033603f460880731392250c4788569097e042c24240918016047405e801101c21b640db815f0072067404880fd80ca091c0c4821f000e05bc375819681c302f4005811d016b1b440bf40918e22024204ccb87191900e61a781d506920cac11680b5104e1d643f8811f013220941be8c970fee02f4414800b00721ff45fa86ff0fa213fc4084039802202d401c834f01c208340a781b502f50386008822d0eb20d24195834f03aa1fc408f8099104a0df42078147017a20a435886a5062630d4005840307f604640da83bf02ce292427c8810816b0d24355821e81330044116834f03aa325c1a4832b0fee051c08f87590fe21aac1898877013a02f400580b501321bec0de8205080502d641486bb104e1b7c188850d0a021f4405a8810817b02f410f81890d56064205ec00b017a28e43888702817b002c5358a39069e03dc0aa40939286024c45740b991820cec446409b886e12fc20d859709b21f643f2880d040e288c5a9827706ae2252049c9c919f2267a026c5f5083608ec248843705fe11f440780fb099a18e46c989e714de01341074091915e12dc0704013913e265c470837d097e1702005c15f017a01f400586a5050e0d1c1a4802d03a60bcc04987d1002602444cf409380161a941a381d303ca0d24143809f036e00cc03e8093015e02f404d88a711d200d61be81a08017027c0db803300fa024c008815f015e02f436c8035027603f4005809b114e23a44e4837d0622015400980c5102206ec0ef81e50052079a005c6d9015e024c03e8033006a03f40af899f00ca004c3e88213024a02e4005401380ca00cc04f8b87002606ba01ac15f069e0d240ea832b02f220943e88035102103f62f680918dba027c0db807d002202bc05e81bb033a036c00280f1012203f404e82e10cf618c40ac89971192106c29c83ad1941056604980110376001404e831d01e202f418885970dba027c0db86bb006601f40578351171612fc04d8a23113e23043ec8672812702bc04f807d0066024c49d893301360d241a781d5023d024e00880af186a08ac04940bd817600bc0af80bd0692325c1a7832b03aa1fda05ec07d015e04ec05e89c511da266c019809f02b102f60b982150d5e088204dc0bb005e02bc0db80bf02b202f404d813b01261ed445888ed03d6235c02288f11a8a340c339413b83a6075c0f88403012204ec16e8272813702fc04d41eb80ca1ed40d781250172309a0d7c2130e021bf407c81eb03ea0eba04dc311036e023c3ef89ed1ac20b1c31881e50376067404d80da817b062c44782a103a60a54274834711560c4c05e415982be1b1405781b7017e095c04981af031622bc44a8c370d6e223429c8b610fb220340ac88ab008a17cc11d81d0835f02bc12b809302be02fc02a8237064e0d1404e81af023e00a41244237836e02fc10a834703ca090c14385f3046d090e1a381e5042a06dc05f86d90bda0c4411bccf9127e165c0ab41af86fa2dfa0abc6bb0836090a049c15f064a1b4c04981af02ae2fa2032c6e9046d001e0328006807300e40034015852e0052037c06f000d0016002800684970e440034247848e001a124c29d000d026e04d8006848b099c0034241852e0b8a0b5c29702d508de6b48006846b0a5c4fc422d9532001a115c6ad000d08865098006843f29a400341e983d2001a10acc73000d084e4d58006829f053c003420d855a001a102c2af000d07d6326800683e30bf400341ed852e08aa0f5c661000d079e15d800683bf195c00341d5843e001a0e9c213000d074621b87e5101a0f4c38385de8397279c53784dd0d2e2fb20c1c04f1899055e126809080af203463c82e50472015c1664153847601540ab815304d2079c0fa82a905d60b9438f8183045d07263c489fd04c103ae35f86df0a72136c3f187dd0f2620e407582ce83831bac6d940eb81d616cc07640eb8fba20e43ec81f1040a1afc25186df062e03b451186330c7203aa043c383010d06a602a8cb2833b32ac00341318262255a0c7c3630801039e00086d900421bec37e818b14d2160c33a83fb0806063c0b5824a80431a7c01040998dfa25d40cb403f833a0a8c37d40218dd200844528837033900860c58427111a14c407380070dda225c1d48001112a0c741e787b108ee026445586ab1096226c4fb888f03ee01b444f841b0326332426d86350fb21f8c3d0830d007e01340104193817e035c1a4889281cf1bb43d886e900cb198418282db1775000618889f7182202342f6860d115606a444f859701ce1bb43d888970caa20ec446806511260c5c1d28001114a354c17b400181ce1bb444b87b10caa20ec44689f700ca224c1d28317011a22ac35e84770dd21b6c355818b18220b4c2cb860d113e17b4447884b113613ec41b88a7177610dc2b48007037e13141768231046a0da400083bf0c6a0a0a032c7b10caa20ec61a819d09ce0192073cc110c1a227c4fb808d035222ac0c58a6901ce13ec452819310121f84567888d05c62bfc44940e78176226453480070316) (ReplayFast.packedGroup 6 0x8ec1be814d079e085c18e87970f360bac3d1872b03fa005a033c6d90d4a1a7c282899f06020d2202fc03b02b602ec01783110be2002c19b802304ae16c400880a501961aec298805300be08ec1be81dd1392265c09e860d013a2c1c67e86fb0f2e18c40e5405f8d760c442f885970016250c499893b0c1a2d84583805b8fbe1bec4f68bee80a7056c0058011007900ee05d802f0622002c19b8023002200ec052805300863044306817e80a71aec36185f10b2e0df402981c5013a1b8c67e83cf063a1e5c2e68a490e8229bc203843909822fb407987b680a70df4361884f117a23240a68569199900ee0058257017600bc269805300860df409180150075014e0f0803b8a0a2302011c2570b62004422280230006002c188803b00a6016c02f80f5007a02e202fc44500bb00440bf405b812623440f0817e80a7000c00581f7017600bc1888055088a095c36884fb014a00d4163804310161cc405d802f062200440b6819b02ea0d0c0518a32807702ec01780230622000c0ad803b0da213ec36c80a50266369a01dc15b0046000c00582570b62004401d803d8da6090201dc0bb005e008c18880030016111412b85b10022024c09980e900761aac37486eb06920d1c07b84e7143e07b201dc9750df61bf43228541103233e4599403384ae01d41938a5910ee024c11a802d19ae1bb40f681d904d5008e22280bb005e00440fd8d2901d213ec1888023037600ec01981a703c60e941fd809d07b2091c049403b817600bc0e2824b013a00ac1e7807a806702ec01781bb0622004446880b9048e087c0ef806f06dd008e2cb84fb1a520e0c35e81fb0bea015422282570246005400f80b9109e22f44648569086e034c5ff841f00461b4c0424023886e165c35e84a3062e1b8c1d18309037e18d40dc401f834e0edc0f140118022007c301850d0a0e03a42808311011a1b6418c82d700661a8414880310c86008c01d80dd02fa019c47889430296267c444898d18aa17cc11d8569086e14441e987eb0ed21e1c02985df0bba19a43338685047a097c1448417058500ee00f86030db21a842868311052200cc046803b02e2020c04081c3031e09c41f5403b803e180c28683110db21a8414885070062190c33e805d07f5008e18580a1007219f41b181411585007e00f83510046183c05d802f0a1a0c2c01d82950066063c1b1830b018600e402f817108d601742f2403b804600cc185850d0c1e007c1a8803b080205041118ac3014d00ee011803306161434307801f06a20b8405381f8804714340114027874e0eac00580028047008c01982c1004e027401180110066007c01d800300160c441798711133e052c4788107079e044a01dc023002200cc00f8711133e052c47880df0621009e008803d05620c3c05440238a0e007c00883110d96140401980e90046266c440898511da27142f9823b0ad210dc10583d30fd61da43c380530bba177c342859f0b3a19a40138037175a043c0868233047a1c6c144841d058500de001800b0de6027409f813119ae05ac2d640278ad20dd43128229056e2332011c01101d214041888033003e0bcc35d802300060c540138375006e265c25f803b013a0714122812b118100ee1e786e303dd00de0fd8375023e122c08180c5020202fc070402785e623a44708569086e03f43128b5b0eb9008e18882f301d2140401188e911c215a425c81b301f9008e00580e90d760c442cb85010d9600dc11d81f7004625cc4cb8569097e009c37e86fb12ea149431886450a7616e45018d0f0a2220044048667084610843f287e10572137414c80bf176621dc04e40278d561b6c376805b0692027446080bf063a14c451181428047002c0fb850106220b1c08388090fc2008c355805b0692232405f8afc804707dc16388090fc2202c3c288010f4225f437e86fb12ea14943188645043a2be4599869b017e36cc43b88c9013a035407783a9079e2ebc044401f80660c4408e803b01f60274008850d004e0b7c49f89330dc6165c2f785070a0203a449d86bb083612fc2b4843701fa0f4c25c81bf003e1fac191802281f7004401d802719d60ac201ec3fd07660ac201dc50d00761b0436986d1127e24cc49d81690a0e24e201dc03d000600ec008850701d100ee0a7803b017600bc28080fa807710dc25180bb096a00bc266803a829f143449980bb004e00ba01ec5070176143428086d9036e00bc2f6803d004e24ca01ec0bb005e00f407dc027127500f605d802f0016041c01dc027127d00de01e8037007603ec436414b8a0227220a3c9331336265c085823b0392132a09eca5910ee08d4661413b8232266a092c6030c1e23b208fc1fb01f902461f6809100fe250c1db821e8233271457188aa820f07dc07ec2c710121f1440087e5083610dc25f83d30066112c2be821c81c3035c0238ab31191037e11d8375062a17d40fd836b02960efc10c40c3818609e205ec0d1180e00f40fd810681230eec03f406d862e128c3d08a230c3e097201cc2f1080100a661887d918cd002e01c800b027a0674008400b81be00e40af8091186e02f40db80bf00162234014882506560d1c0f2806d113e2bf43ef89ed058e0c42036c0910022057c014882506560d1c0e9888f03ca02f40db800b007230dc446853101be1aec05f84ff114e12fc26e87d90fbe)) (q (ReplayFast.packedGroup 6 0x235c68b808e804b0c4420d8b1913ee087c3528025058e20243f08d8309b500960f28201068e000a011c8af139223c44a180cb011e1f643f28d450529008600080210da6000400f80bb005e001c04f80e9015e005c008818b062227dc4c380cb11d2027437181fe8003007c05d802f000e027c07480170022008c3698025000222ba012c2570b6234a402980028047005c2fa801f017600bc003809f01d202bc008802303160c4469480cb0b2e000c00581f7006a055c49d4023800e02bc03e80110059007e05d802f000e027c07480af002e01f4008801f00460094016c0930621009605d802f000e005c011801103160c4469480030086002c0fb80348047095c2d880110da6008c0c58d290006002c104824080470824468401f803e0c42010cb9111e1007e05d802f000e007c01088b10166318a010c007017600bc04f80e9015e005c18589f7004203c44644021897e031a00fc8d104de23c200bc00700fa02ec01780110622005c3018a35011a04e435086c1013e07a40748319115e22244cf8093128627244788d45086e042c09384e90fde000c3c987310f3e0344094823f035604b402883d707aa0edc0d84017800e01f44cd80bb005e0c444e98025119a00542f980111156015412b86c3013e02bc07489c50232032c25f84370da6014c4c38003150a02741c183a5062e1b8c58785b718822cc408485370a5605743c481a300da319411c81d0802b02ec01783110d86004445588ed024a049c1858b9100fa02bc04f893f13362714074810b1a8a10dc06587ef161e1cc4023812d04f2030c0cd82dd0801001e05d802f0022005418886c3002e03a40108a711156009446681a70196001c476812713ee2e44368893f138a042c2b483f2800f005400b802114e202ec0178025119a004445580e90622095c011899b000e077c00f8003006e014c016893e800f0044455805504ae009446685ad0df6027437486eb0d1a001c1d4802d127e014c00181f3070606b2016c37d06421e545844025838218fc37d883b06f5008e00888ab130a2204188860d09fe30444e2893f0ad2042c1be81771055008605d802f002e03a400a83110d86004445789d311122634046813912862724085856902362b2c47887ef06fa052200bc0bb005e0054188801109f6005c45789d3111226344e48603146a023435089430a0a0a44085899f012610dc47881c7024e13a418580a10fde000c01c87310f3e08fc0cd80b7025a098413180cd0182093a00bc015002e1c045de863e802f141400a8023002e13ec18880110aa21504272863f004228d461d868c803f07cc00f40218d421b4c36b85cb0275005e4768125146a01dc628864f033d005600a8021002e02ec01780e9004600942a88c62804b00943748c5e804b1bf415586fa804702ec01783110022183c1858b19172214145218195014200e40458202802f02ec017802101d20c442cb84fb002e005447889c90c1e0c2c5c880250ad2250c4cf85ef022235fa010c017002a02ec017802111e2183c03082d51391008626980bb005e0044188802113ee2e4403980b48043005400b802100060c4435d84d30b62004463185250046252c09980cb00a6238446b84ff11d215a417a402380161aac37486eb0dee0d241a38c27046a00b441d80f8804302ec0178021048e087c0328b190dd6001c613402181a20c442cb80bb005e080401080230da21b644fb85ed11c2106c163818d101202743f081c50ed622c2011c4d300b9008619b8311017600bc00884450c1a13fc6088b0703b60084039894a8043080406881a70a62012c1db83b514e61e44023874f0e5a1f84020816102c613440c2806b00d223a402c830b057a030a00bc015017600bc00888af111e0c444fb8b910da2005c269807302fd005e0088032802b02ec0178011002a22bc0108acf0622087c44681f7002e227c0118033914a008401f40238d8605a416388a710121b443f080e715fe000a00bc3110be2165c00880bb005e0084567888d043e183427f86d90a0a229c35288a5097e064c35d853100b6137200ac2570b6202ec0178023002a13bc36884fb09fe267c1888017118207140e0809d003a0e0c01d83170746038c318883b0df61ba429d401d817600bc46081c5013a0c4443680e904ae0044001800b0032010c5e78c3502da007404c401983ee1b8c2f885970d7608ec1be8cfd079e0c743cb879b03de0f6c3c3840905021ce200bc3110d8617c405d802f01d225cc43682570b6200440ad80170006002c120813d03ee24cc04e837d19fa085c1d483cf0f2e0bac3d183db0331005e0658531034e17c44b981fb070602f401d8d0d156e012c1db8423101e1d3c3c8831b00821cb400c818502c1005600b800307061af40fd8023017600bc1888597002a183436c8c110a0a1a7c07480bd012224ec57384bf0f121e4420287e1013a13440e288b6802b02ec0178311002e288400180230022267c01d803311820054269817e8077091c10f80650dd6001c29d40338192265c43685f10b2e0e0c35e81fb0b62012c1db87890f221e3c0d681470eaa1f8439589ed0092013c36989870082134409085bd013a042431e842500ae1ecc11740178046095c2d880bb005e004400583110076056c02f80670c1a21b44b989970066027400b803d1265005e36185f103ee) (ReplayFast.packedGroup 6 0x180af0e220002001c0010e2200140088003013e2292001c021000a0044003888f16ca229c44d884b00021b740098445017600bc26986b7062210dc2f980091156180c51a808d0d421a9444a81e9052208ec01886310c86300c288800b082a105c20e85cf03ca061c0018225042220940558b87044e22342ee85390549002e11d85f3097e1adc0e887d919061adc3c487330692000a004c5f3086e12fc35b889b1096106c2cb804d099a22545a986d303fe081c04d80ad0fb2200429a8547041d001e0088005114e02ec017800500220004388809f01d212fc003826f1119001e05d802f000a00040088711013e03a4010830b024e183c36e8013088a001c001800b052a13a418388aa800f14e406b80b115820c543188019112900160008711017600bc00f80010dba004c05d802f001e02bc00480050c76304418885ef1ac2005c40080430fca09b46a288e904de2322002c0130012106c2d880bb005e02bc00086b700421bcc008800b0376001c00e800314420014068809d001a023c3ec87e30fca373c3c98ce115de3104075812710d5003643c897d01d62322004c00f09a6004c22280bb005e00240068a350d4207a2006c0090016000c00e8007017600bc0dd800f015e008400086dd138a233425f8d8b016218c400c8028801302ec017800f015e00840068881138a00540048024802b003c05780130022008c608831102320052006c00d001e02bc00984d30042000436e8445146a011435085f3052200c4318801b0006008c2748d8b11d1006e009800d008a17cc04680af00021adc01080d10012009c46b885311d2006c514844914a1009e05d802f011a0cdc01480d1008a28d43508291001e134c00984450062190c34f86a30042000436e802c801b02ec017800f015e134c01080010dba004c222800d066e03440048027146a023402286a10d461a7c14880310c62190c014802b005b0c2c01688b717c6071404b8137013a198c1fd803914120efc07f8789028a148a016c0bb005e0c2c19b80290946003c05780210026111400881ab062a1e244fe87e51a8a23240e2807907f608c439f8b9304f100ae35b802b03561e243f28d45035223a2015c0d109461adc222885d127622dc6a4806317c612fc21b81c5051e2c3c2888ac1013a1e440828535039a1f141c68226805300440938780804f003400480bb005e003c057802111022714012c8cd038a02740128c11127d009606883770129002606880bb005e003c05780010d6e008436e8009110227143398d8b0fc6006c3188793127e0064185808711d90026000853901a20cdc00984d30dba111451a808d008a1a8414880310c62362c07680091aca1c5a006c0030046032c0064023817600bc00780030db21a943508311182202bc2698013088a00440218023023202e41be82910062071404e83470b92033a011c013088a02ec0178023119a09bc476402389d222c45c3821b068d003600786d90d420c44057801309a6008400086dd088a003400a84e9052200c447486311b15003600085390db21a846088b8b0622004c35b84d30dba11140088119052200c43188009158200346c5802909861e5c3a7877310f224ec1be8152801f004c00086b7004202ec01780110bda180c30781a50d86008c4768881130a0154012800f000602bc08c89c50da608241928437119a14e406586731a461f6438381d118922f0a007c6b701a20e0c5ad83b515ce1e443c787550fc21cac097816504ca060c0c08239047a06c414f800e804b004c3078603004623b402a89850bda000435b8021017600bc00581bb000e00740018005119a03441c1809d0a7202c45398ba316620b1426087c10f12066c03882530f42100430c83bf158d008e0d2860f0bda004c0108001017600bc20d80231a52034446e8853004a06ec00e8005116203ac04e402581a2165c20d82010c7624bc34d8aac8047004c20d81a50c1e17b400086dd017600bc001800b015e18ec6b0880110121f943e28017004623a44588d45041200aa011c05504da1134021843704122322010c001017600bc01380db013a02a40a88270802f0ef409a40138002073c0008711015e004444f8001017600bc4cb8017038a027401380131336180c51a8c130d4a027c1e780e908b6000c5c383e7159a1f42009c0bb005e004c00fc09f01d1004e1888597017600bc00b81c5013a025c0ad80010dba0454008820901b6336403f83bf063a004a00ec0bb005e06ec078401981ca19fa00bc8c1132e312c00086dd022a004444f80bb005e0c4404f80e9097e032c29c80171336180c51a86a1052207a401883bd08a9005e00086730fb212fc2cb8a23000e0ef41774007817600bc00581bb000a19bc0014001817600bc003807d0002267c057801f11820004003807d003a24cc008815b133e0c4400b80bb005e027c074801906162c6420181170df90066436889f0b62238405e8003001604f400c809c803b005c003807d0002267c1888597002216c405d802f0da62e4404f80af11c203a44cb89870d7612fc04e801d003e2304029800303f60b6200fc0970166070406d8cef01b214ea00ec0bb005e001c369809f01d2000403e8b9111c2004444f80170196034400e4001802e001c05d802f0022027c05780e9003e0004010802303160c44065802511d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717922 : (runProg 6 (evenMask 217) (s1717922,get4 s1717922 0) p1717922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h60 h63 h64 h92 h94 h108 h120 h122 h124
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717922 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,Z882,(R (R Z1657 u92 92) u128 128),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z320 71),Z3927,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,(R u37 Z1912 37),(R u57 Z2914 57)⟩,⟨⟨Z493,Z4007,Z493,Z493⟩,(R u120 Z1221 120),(R u124 (R u108 Z2259 108) 124),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u7 Z710 7),Z4089,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1406,Z2439,Z3530⟩⟩,⟨⟨⟨Z61,Z3833,Z61,Z61⟩,Z908,Z1729,Z2722⟩,⟨⟨(R u71 Z367 71),Z3949,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1087,(R u101 (R u71 Z1988 71) 101),(R u121 Z2936 121)⟩,⟨⟨Z548,Z4026,Z548,Z548⟩,(R u57 Z1251 57),(R u101 Z2316 101),Z3324⟩,⟨⟨Z765,Z4114,Z765,Z765⟩,Z1504,Z2511,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z938,Z1814,(R Z2776 u56 56)⟩,⟨⟨Z443,Z3968,Z443,Z443⟩,(R u7 Z1137 7),(R u57 Z2070 57),Z2999⟩,⟨⟨(R u108 Z590 108),Z4045,(R u108 Z590 108),(R u108 Z590 108)⟩,Z1313,Z2361,Z3388⟩,⟨⟨Z800,Z4138,Z800,Z800⟩,Z1554,Z2567,Z3653⟩⟩,⟨⟨⟨Z186,Z3907,Z186,Z186⟩,Z992,(R u37 Z1880 37),Z2799⟩,⟨⟨Z472,Z3987,Z472,Z472⟩,(R u71 Z1175 71),Z2142,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z675,Z4067,Z675,Z675⟩,Z1365,Z2381,Z3458⟩,⟨(R u65 Z854 65),Z1585,Z2641,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,Z892,(R u37 (R u1 Z1677 1) 37),(R u124 Z2687 124)⟩,⟨⟨(R u71 Z328 71),Z3935,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1051,(R u101 Z1934 101),(R u57 Z2918 57)⟩,⟨⟨Z500,Z4011,Z500,Z500⟩,Z1225,(R u124 (R u108 Z2266 108) 124),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u7 Z725 7),Z4093,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1470,Z2465,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R u65 Z66 65),(R u65 Z66 65)⟩,Z912,Z1755,(R u101 Z2736 101)⟩,⟨⟨Z386,Z3953,Z386,Z386⟩,Z1106,Z2011,(R u121 Z2940 121)⟩,⟨⟨Z557,Z4032,Z557,Z557⟩,(R u121 Z1270 121),Z2335,Z3333⟩,⟨⟨Z772,Z4118,Z772,Z772⟩,Z1508,(R u121 Z2525 121),Z3614⟩⟩,⟨⟨⟨Z155,Z3886,Z155,Z155⟩,Z948,Z1834,Z2784⟩,⟨⟨Z452,Z3972,Z452,Z452⟩,(R u7 Z1148 7),(R u121 Z2096 121),(R u57 Z3013 57)⟩,⟨⟨Z605,Z4052,Z605,Z605⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2368,Z3425⟩,⟨⟨Z806,Z4145,Z806,Z806⟩,(R u63 Z1563 63),Z2586,Z3660⟩⟩,⟨⟨⟨Z261,Z3913,Z261,Z261⟩,Z996,(R u101 Z1891 101),(R u63 Z2824 63)⟩,⟨⟨Z478,Z3991,Z478,Z478⟩,Z1193,(R u108 Z2158 108),(R u121 Z3136 121)⟩,⟨⟨Z683,Z4071,Z683,Z683⟩,(R Z1389 u92 92),(R u63 Z2388 63),Z3486⟩,⟨Z866,(R Z1604 u127 127),Z2645,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,(R u101 (R u65 Z1703 65) 101),(R u120 Z2692 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3941,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z519,Z4018,Z519,Z519⟩,Z1229,Z2276,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u71 Z740 71),Z4103,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1494 u94 94),(R u108 Z2479 108),Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,Z1761,Z2753⟩,⟨⟨(R u1 Z398 1),Z3960,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1121,(R u120 Z2049 120),(R u121 Z2944 121)⟩,⟨⟨(R Z571 u44 44),Z4037,(R Z571 u44 44),(R Z571 u44 44)⟩,(R u121 Z1277 121),Z2342,Z3339⟩,⟨⟨Z782,Z4122,Z782,Z782⟩,Z1512,Z2541,Z3632⟩⟩,⟨⟨⟨Z159,Z3898,Z159,Z159⟩,Z966,(R Z1844 u44 44),(R u120 Z2791 120)⟩,⟨⟨Z456,Z3978,Z456,Z456⟩,(R u71 Z1161 71),(R u121 Z2109 121),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z631,Z4056,Z631,Z631⟩,Z1341,Z2372,Z3434⟩,⟨⟨(R u1 Z817 1),Z4153,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u63 Z1568 63),(R Z2592 u122 122),Z3668⟩⟩,⟨⟨⟨Z290,Z3919,Z290,Z290⟩,Z1009,(R u101 Z1898 101),(R Z2858 u127 127)⟩,⟨⟨Z483,Z3997,Z483,Z483⟩,Z1209,(R Z2191 u44 44),(R u121 Z3150 121)⟩,⟨⟨Z696,Z4077,Z696,Z696⟩,Z1393,(R u63 Z2401 63),Z3508⟩,⟨Z873,(R u64 Z1615 64),Z2651,Z3733⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z904,Z1724,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z343 7),Z3945,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1077,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z540,Z4022,Z540,Z540⟩,(R u57 Z1244 57),(R u101 Z2304 101),Z3317⟩,⟨⟨(R u71 Z751 71),Z4107,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1498 u94 94),(R u57 Z2493 57),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z924,Z1787,Z2770⟩,⟨⟨(R u65 Z422 65),Z3964,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1127 u94 94),Z2055,(R u57 Z2953 57)⟩,⟨⟨(R u108 Z579 108),Z4041,(R u108 Z579 108),(R u108 Z579 108)⟩,Z1309,Z2348,Z3382⟩,⟨⟨Z794,Z4132,Z794,Z794⟩,Z1518,Z2563,Z3645⟩⟩,⟨⟨⟨Z164,Z3903,Z164,Z164⟩,Z971,(R u108 Z1862 108),(R u120 Z2795 120)⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,(R u71 Z1169 71),(R Z2138 u44 44),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4060,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1358,Z2376,Z3445⟩,⟨(R u65 Z843 65),Z1580,Z2615,Z3707⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3923,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1021 u92 92),(R u37 Z1908 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z488,Z4002,Z488,Z488⟩,(R u120 Z1215 120),Z2222,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z703 u94 94),Z4085,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1399,(R Z2434 u127 127),Z3514⟩,⟨Z878,(R (R Z1653 u92 92) u94 94),(R u124 Z2675 124),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3776,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z883,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨(R u71 Z321 71),Z3928,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u37 Z1913 37),(R u57 Z2915 57)⟩,⟨⟨Z496,Z4008,Z496,Z496⟩,Z1222,(R u124 (R u108 Z2261 108) 124),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨(R u7 Z713 7),Z4090,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1408,(R u64 Z2451 64),Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,Z1732,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z368 71),Z3950,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1098,(R u101 (R u71 Z1997 71) 101),(R u121 Z2937 121)⟩,⟨⟨Z549,Z4027,Z549,Z549⟩,(R u57 Z1253 57),Z2325,Z3325⟩,⟨⟨Z769,Z4115,Z769,Z769⟩,Z1505,(R u121 Z2516 121),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z940,Z1817,(R u120 Z2780 120)⟩,⟨⟨Z444,Z3969,Z444,Z444⟩,(R u7 Z1139 7),(R u57 Z2074 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z593 u92 92),Z4048,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1314,Z2362,Z3390⟩,⟨⟨Z801,Z4140,Z801,Z801⟩,(R u63 Z1557 63),Z2568,Z3654⟩⟩,⟨⟨⟨Z188,Z3908,Z188,Z188⟩,Z993,(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨Z473,Z3988,Z473,Z473⟩,Z1182,(R Z2143 u44 44),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z678,Z4068,Z678,Z678⟩,Z1366,Z2382,Z3469⟩,⟨Z859,Z1590,Z2642,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,(R u37 (R u1 Z1678 1) 37),(R u124 Z2688 124)⟩,⟨⟨(R u71 Z330 71),Z3936,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,(R u101 Z1935 101),(R u57 Z2920 57)⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,(R u120 Z1226 120),(R u124 (R u108 Z2268 108) 124),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u71 Z733 71),Z4094,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1472,(R u108 Z2466 108),Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,Z913,Z1758,(R u101 Z2740 101)⟩,⟨⟨Z387,Z3954,Z387,Z387⟩,Z1109,Z2022,(R u121 Z2941 121)⟩,⟨⟨(R Z568 u44 44),Z4034,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u121 Z1271 121),Z2336,Z3335⟩,⟨⟨Z775,Z4119,Z775,Z775⟩,Z1509,(R u121 Z2529 121),Z3615⟩⟩,⟨⟨⟨Z156,Z3895,Z156,Z156⟩,Z950,(R Z1839 u44 44),Z2786⟩,⟨⟨Z453,Z3973,Z453,Z453⟩,(R u7 Z1149 7),(R u121 Z2100 121),(R u57 Z3014 57)⟩,⟨⟨Z609,Z4053,Z609,Z609⟩,(R (R Z1338 u92 92) u122 122),Z2369,Z3427⟩,⟨⟨Z809,Z4147,Z809,Z809⟩,Z1564,(R Z2588 u122 122),Z3663⟩⟩,⟨⟨⟨Z264,Z3914,Z264,Z264⟩,Z997,(R u101 Z1892 101),(R Z2829 u56 56)⟩,⟨⟨Z479,Z3992,Z479,Z479⟩,Z1194,Z2161,(R u121 Z3137 121)⟩,⟨⟨Z685,Z4072,Z685,Z685⟩,(R Z1390 u92 92),Z2389,Z3500⟩,⟨Z868,(R Z1605 u127 127),Z2646,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,Z901,(R u101 (R u65 Z1704 65) 101),(R u124 Z2693 124)⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,(R Z1073 u69 69),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨Z525,Z4019,Z525,Z525⟩,Z1235,(R u37 Z2278 37),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u71 Z742 71),Z4104,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1495 u94 94),(R Z2485 u128 128),Z3570⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,Z919,Z1762,Z2758⟩,⟨⟨(R u65 Z415 65),Z3961,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1123 u94 94),(R u120 Z2051 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z572 u44 44),Z4038,(R Z572 u44 44),(R Z572 u44 44)⟩,(R u121 Z1279 121),Z2345,Z3341⟩,⟨⟨Z785,Z4123,Z785,Z785⟩,Z1513,Z2548,Z3635⟩⟩,⟨⟨⟨Z160,Z3899,Z160,Z160⟩,Z968,(R u108 Z1849 108),(R u120 Z2792 120)⟩,⟨⟨Z457,Z3980,Z457,Z457⟩,(R u71 Z1163 71),Z2117,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z635,Z4057,Z635,Z635⟩,Z1349,Z2373,Z3436⟩,⟨⟨(R u1 Z823 1),Z4156,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u63 Z1569 63),(R Z2593 u122 122),Z3670⟩⟩,⟨⟨⟨Z293,Z3920,Z293,Z293⟩,(R Z1017 u92 92),(R u101 Z1901 101),(R u120 Z2888 120)⟩,⟨⟨Z484,Z3999,Z484,Z484⟩,Z1210,(R Z2193 u44 44),Z3158⟩,⟨⟨(R Z699 u94 94),Z4079,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1395,Z2404,Z3509⟩,⟨Z875,(R u64 Z1616 64),Z2657,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,Z905,Z1726,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z362 71),Z3946,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1078,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z541,Z4023,Z541,Z541⟩,(R u57 Z1245 57),(R u101 Z2307 101),Z3319⟩,⟨⟨Z758,Z4108,Z758,Z758⟩,Z1501,(R u57 Z2497 57),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,Z1788,Z2771⟩,⟨⟨(R u65 Z424 65),Z3965,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1128 u94 94),(R u120 Z2057 120),(R u57 Z2954 57)⟩,⟨⟨Z583,Z4042,Z583,Z583⟩,Z1310,Z2353,Z3384⟩,⟨⟨Z795,Z4133,Z795,Z795⟩,Z1519,Z2564,Z3647⟩⟩,⟨⟨⟨Z179,Z3904,Z179,Z179⟩,Z972,Z1867,Z2796⟩,⟨⟨Z462,Z3984,Z462,Z462⟩,(R u71 Z1171 71),(R Z2139 u44 44),Z3105⟩,⟨⟨Z652,Z4063,Z652,Z652⟩,Z1362,Z2377,Z3446⟩,⟨(R u65 Z845 65),Z1581,Z2616,Z3708⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3924,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1022 u92 92),(R u37 Z1909 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z489,Z4004,Z489,Z489⟩,(R u120 Z1217 120),(R u124 (R u108 Z2252 108) 124),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z704 u94 94),Z4086,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1400,Z2435,Z3515⟩,⟨Z879,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u124 (R u120 Z2678 120) 124),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,Z884,(R u37 (R u1 Z1666 1) 37),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z322 71),Z3929,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1041,(R u101 Z1932 101),(R u57 Z2916 57)⟩,⟨⟨Z497,Z4009,Z497,Z497⟩,(R u120 Z1223 120),(R u124 (R u108 Z2263 108) 124),(R u64 (R u63 Z3218 63) 64)⟩,⟨⟨(R u7 Z716 7),Z4091,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1411,(R u64 Z2455 64),Z3534⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3839,(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,Z1734,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z369 71),Z3951,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1102,(R u101 (R u71 Z1999 71) 101),(R u121 Z2938 121)⟩,⟨⟨Z551,Z4028,Z551,Z551⟩,(R u121 Z1265 121),Z2329,Z3327⟩,⟨⟨Z770,Z4116,Z770,Z770⟩,Z1506,(R u121 Z2519 121),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z943,Z1818,(R u120 Z2781 120)⟩,⟨⟨Z450,Z3970,Z450,Z450⟩,(R u7 Z1141 7),(R u57 Z2076 57),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z599,Z4050,Z599,Z599⟩,Z1322,Z2365,Z3412⟩,⟨⟨Z803,Z4141,Z803,Z803⟩,(R u63 Z1560 63),Z2571,Z3656⟩⟩,⟨⟨⟨Z189,Z3909,Z189,Z189⟩,Z994,(R u101 Z1889 101),Z2806⟩,⟨⟨Z476,Z3989,Z476,Z476⟩,Z1183,(R u108 Z2154 108),(R u57 Z3123 57)⟩,⟨⟨Z679,Z4069,Z679,Z679⟩,Z1367,Z2383,Z3477⟩,⟨Z864,Z1591,Z2643,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,Z895,(R u101 (R u65 Z1692 65) 101),(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨(R u71 Z331 71),Z3939,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1058,(R u101 Z1936 101),(R u57 Z2921 57)⟩,⟨⟨Z509,Z4015,Z509,Z509⟩,(R u120 Z1227 120),(R u124 (R u108 Z2269 108) 124),(R u63 Z3231 63)⟩,⟨⟨(R u71 Z736 71),Z4099,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1487,(R u108 Z2472 108),Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,Z914,Z1759,(R u101 Z2742 101)⟩,⟨⟨(R u1 Z389 1),Z3955,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1114,Z2029,(R u121 Z2942 121)⟩,⟨⟨(R Z569 u44 44),Z4035,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u121 Z1274 121),Z2340,Z3337⟩,⟨⟨Z776,Z4120,Z776,Z776⟩,Z1510,(R u121 Z2532 121),Z3616⟩⟩,⟨⟨⟨Z157,Z3896,Z157,Z157⟩,Z961,(R Z1842 u44 44),Z2788⟩,⟨⟨Z454,Z3974,Z454,Z454⟩,Z1151,(R u121 Z2102 121),(R u57 Z3015 57)⟩,⟨⟨(R Z621 u5 5),Z4054,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1339 u94 94) u122 122),Z2370,Z3432⟩,⟨⟨Z811,Z4148,Z811,Z811⟩,Z1565,(R Z2589 u122 122),Z3665⟩⟩,⟨⟨⟨Z287,Z3915,Z287,Z287⟩,Z1000,(R u101 Z1895 101),(R u120 Z2833 120)⟩,⟨⟨Z480,Z3993,Z480,Z480⟩,Z1196,(R Z2168 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z689,Z4073,Z689,Z689⟩,(R Z1391 u92 92),(R u63 Z2394 63),Z3501⟩,⟨Z869,Z1606,Z2647,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,Z902,Z1712,Z2700⟩,⟨⟨(R u7 Z339 7),Z3943,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1075 u69 69),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨Z531,Z4020,Z531,Z531⟩,(R u57 Z1239 57),(R u37 Z2285 37),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u71 Z745 71),Z4105,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1496 u94 94),Z2488,Z3572⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,Z921,Z1763,Z2760⟩,⟨⟨(R u65 Z418 65),Z3962,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1124 u94 94),(R u120 Z2053 120),(R u57 Z2951 57)⟩,⟨⟨Z573,Z4039,Z573,Z573⟩,(R u121 Z1280 121),Z2346,Z3351⟩,⟨⟨Z787,Z4128,Z787,Z787⟩,Z1514,Z2553,Z3641⟩⟩,⟨⟨⟨Z161,Z3900,Z161,Z161⟩,Z969,(R u108 Z1852 108),(R u120 Z2793 120)⟩,⟨⟨Z458,Z3981,Z458,Z458⟩,(R u71 Z1165 71),Z2126,(R u121 Z3041 121)⟩,⟨⟨Z644,Z4058,Z644,Z644⟩,Z1353,Z2374,Z3437⟩,⟨⟨Z833,Z4160,Z833,Z833⟩,(R u63 Z1571 63),Z2594,Z3689⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3921,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1018 u92 92),(R u101 (R Z1904 u69 69) 101),(R u120 Z2898 120)⟩,⟨⟨Z485,Z4000,Z485,Z485⟩,(R u120 Z1212 120),(R Z2194 u44 44),Z3183⟩,⟨⟨(R Z701 u94 94),Z4080,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1396,Z2409,Z3510⟩,⟨Z876,(R u64 Z1626 64),Z2663,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1727,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z364 71),Z3947,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1080,(R u37 (R u7 Z1973 7) 37),(R u57 Z2929 57)⟩,⟨⟨Z546,Z4024,Z546,Z546⟩,(R u57 Z1248 57),(R u101 Z2310 101),Z3321⟩,⟨⟨Z761,Z4109,Z761,Z761⟩,Z1502,(R u57 Z2499 57),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z932,Z1791,Z2772⟩,⟨⟨Z436,Z3966,Z436,Z436⟩,Z1129,Z2059,(R u57 Z2955 57)⟩,⟨⟨(R u108 Z585 108),Z4043,(R u108 Z585 108),(R u108 Z585 108)⟩,Z1311,Z2358,Z3385⟩,⟨⟨Z796,Z4134,Z796,Z796⟩,Z1520,Z2565,Z3651⟩⟩,⟨⟨⟨Z181,Z3905,Z181,Z181⟩,Z973,(R u37 Z1873 37),Z2797⟩,⟨⟨Z467,Z3985,Z467,Z467⟩,(R u71 Z1172 71),(R Z2140 u44 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z656,Z4065,Z656,Z656⟩,Z1363,Z2378,Z3449⟩,⟨(R u65 Z847 65),Z1582,Z2618,Z3710⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3925,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1023,(R u37 Z1910 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z490,Z4005,Z490,Z490⟩,Z1219,(R u124 (R u108 Z2255 108) 124),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z705,Z4087,Z705,Z705⟩,Z1402,Z2437,Z3524⟩,⟨Z880,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u120 Z2680 120),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,(R u37 (R u1 Z1672 1) 37),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z327 71),Z3930,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1046 u5 5),(R u101 Z1933 101),(R u57 Z2917 57)⟩,⟨⟨Z499,Z4010,Z499,Z499⟩,(R u120 Z1224 120),(R u124 (R u108 Z2265 108) 124),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u7 Z722 7),Z4092,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1469,(R Z2457 u44 44),Z3536⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R u65 Z65 65),(R u65 Z65 65)⟩,Z911,Z1735,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z370 71),Z3952,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1103,(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z554,Z4029,Z554,Z554⟩,(R u121 Z1268 121),Z2330,Z3328⟩,⟨⟨Z771,Z4117,Z771,Z771⟩,Z1507,(R u121 Z2523 121),Z3613⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,Z947,Z1822,(R u120 Z2783 120)⟩,⟨⟨Z451,Z3971,Z451,Z451⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z602,Z4051,Z602,Z602⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2367,Z3424⟩,⟨⟨Z804,Z4142,Z804,Z804⟩,(R u63 Z1562 63),Z2580,Z3658⟩⟩,⟨⟨⟨Z190,Z3910,Z190,Z190⟩,Z995,(R u101 Z1890 101),(R u63 Z2817 63)⟩,⟨⟨Z477,Z3990,Z477,Z477⟩,Z1187,(R u108 Z2156 108),(R u57 Z3124 57)⟩,⟨⟨Z680,Z4070,Z680,Z680⟩,(R Z1388 u92 92),(R u63 Z2385 63),Z3479⟩,⟨Z865,(R Z1603 u127 127),Z2644,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R u101 (R u65 Z1698 65) 101),(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨(R u71 Z332 71),Z3940,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,(R u101 Z1937 101),(R u57 Z2922 57)⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R u120 Z1228 120),(R u108 Z2271 108),(R u63 Z3237 63)⟩,⟨⟨(R u71 Z739 71),Z4100,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1489,(R u108 Z2474 108),Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,Z916,Z1760,Z2748⟩,⟨⟨(R u1 Z392 1),Z3958,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1115,(R Z2035 u56 56),(R u121 Z2943 121)⟩,⟨⟨(R Z570 u44 44),Z4036,(R Z570 u44 44),(R Z570 u44 44)⟩,(R u121 Z1276 121),Z2341,Z3338⟩,⟨⟨Z777,Z4121,Z777,Z777⟩,Z1511,Z2537,Z3620⟩⟩,⟨⟨⟨Z158,Z3897,Z158,Z158⟩,Z964,(R Z1843 u44 44),(R u120 Z2790 120)⟩,⟨⟨Z455,Z3975,Z455,Z455⟩,(R u71 Z1158 71),(R u121 Z2106 121),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z628,Z4055,Z628,Z628⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2371,Z3433⟩,⟨⟨(R u1 Z814 1),Z4151,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u63 Z1566 63),(R Z2591 u122 122),Z3666⟩⟩,⟨⟨⟨Z289,Z3916,Z289,Z289⟩,Z1008,(R u101 Z1896 101),(R u120 Z2839 120)⟩,⟨⟨Z482,Z3994,Z482,Z482⟩,Z1199,Z2170,(R u121 Z3149 121)⟩,⟨⟨Z691,Z4074,Z691,Z691⟩,(R Z1392 u92 92),Z2395,Z3505⟩,⟨Z871,(R u64 Z1610 64),Z2650,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3809,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z903,Z1723,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z341 7),Z3944,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,Z1957,(R u57 Z2926 57)⟩,⟨⟨Z535,Z4021,Z535,Z535⟩,(R u57 Z1242 57),Z2299,(R u64 Z3280 64)⟩,⟨⟨(R u71 Z748 71),Z4106,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1497 u94 94),(R u57 Z2490 57),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z922,Z1773,Z2762⟩,⟨⟨(R u65 Z421 65),Z3963,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1126 u94 94),(R u120 Z2054 120),(R u57 Z2952 57)⟩,⟨⟨(R u108 Z576 108),Z4040,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1288,Z2347,Z3357⟩,⟨⟨Z790,Z4129,Z790,Z790⟩,Z1517,Z2562,Z3644⟩⟩,⟨⟨⟨Z162,Z3902,Z162,Z162⟩,Z970,(R u108 Z1855 108),(R u120 Z2794 120)⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,(R u71 Z1167 71),Z2135,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R Z647 u69 69),Z4059,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1355,Z2375,Z3439⟩,⟨(R u65 Z840 65),(R u63 Z1572 63),Z2604,Z3690⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3922,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1020 u92 92),Z1905,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z486,Z4001,Z486,Z486⟩,Z1213,(R Z2195 u44 44),Z3192⟩,⟨⟨(R Z702 u94 94),Z4084,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1397,(R Z2432 u127 127),Z3512⟩,⟨Z877,Z1627,(R u120 Z2674 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,Z1728,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z365 71),Z3948,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1083,(R u37 (R u7 Z1974 7) 37),(R u121 Z2935 121)⟩,⟨⟨Z547,Z4025,Z547,Z547⟩,(R u57 Z1250 57),(R u101 Z2311 101),Z3322⟩,⟨⟨Z764,Z4112,Z764,Z764⟩,Z1503,(R u57 Z2503 57),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z935,Z1813,Z2773⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R u57 Z2956 57)⟩,⟨⟨(R u108 Z587 108),Z4044,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1312,Z2359,Z3386⟩,⟨⟨Z798,Z4135,Z798,Z798⟩,Z1553,Z2566,Z3652⟩⟩,⟨⟨⟨Z184,Z3906,Z184,Z184⟩,Z991,(R u37 Z1879 37),Z2798⟩,⟨⟨Z469,Z3986,Z469,Z469⟩,(R u71 Z1174 71),(R Z2141 u44 44),(R u57 Z3112 57)⟩,⟨⟨Z659,Z4066,Z659,Z659⟩,Z1364,Z2379,Z3456⟩,⟨(R u65 Z849 65),Z1584,Z2619,Z3712⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3926,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1025,(R u37 Z1911 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z492,Z4006,Z492,Z492⟩,Z1220,(R u124 (R u108 Z2257 108) 124),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u7 Z707 7),Z4088,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1405,(R u64 Z2438 64),Z3525⟩,⟨Z881,(R (R Z1656 u94 94) u128 128),(R u124 Z2681 124),Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717922 ok1717922)
