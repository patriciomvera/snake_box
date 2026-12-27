import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478369 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139650862661696) (lf 155653) (lf 155653)) (lf 7449468971) (lf 9003002018649834406084) (lf 1007699)) (node (lf 3025491222364862709779) (lf 855787295844155546) (lf 68725718556701) (lf 9445872513900345131196)) (node (lf 414348759850450956) (lf 106115557105825) (lf 8302034753247350751392) (lf 3326247)) (node (lf 1400997) (lf 128657491869900) (lf 15906726115) (lf 138548666662936))) (node (node (node (lf 13490069641) (lf 138551887888456) (lf 13490069641) (lf 13490069641)) (lf 106114751783085) (lf 9076770979996205891734) (lf 1126035163149254866)) (node (lf 99516339658901) (lf 106115557138589) (lf 139103053717709) (lf 9445881521099734106334)) (node (lf 4228128799) (lf 55531042021381) (lf 59930162274341) (lf 3293515)) (node (lf 15369412773) (lf 8707854109071898083468) (lf 13429720636300764741676) (lf 139648446742556))) (node (node (node (lf 647215) (lf 117661971955796) (lf 647215) (lf 647215)) (lf 3959840787) (lf 1794139) (lf 8389615723)) (node (lf 144128933447761928) (lf 69823350956091) (lf 69825364418591) (lf 1157564759124213952)) (node (lf 14966841503) (lf 117661570236615) (lf 495452590436827174) (lf 3342703)) (node (lf 102816082665643) (lf 123709085556881) (lf 69826438324327) (lf 109963242962996))) (node (node (node (lf 10805715085) (lf 138553766936676) (lf 10805715085) (lf 10805715085)) (lf 2015382) (lf 9224371956933029675162) (lf 16846119099)) (node (lf 32437673631771) (lf 12819325087) (lf 53332555735073) (lf 3211535)) (node (lf 106113677910169) (lf 7969930299079227113608) (lf 15638257893) (lf 16912449543)) (node (lf 486415151055323148) (lf 14698602707) (lf 16040960177) (lf 117660227125306)))) (node (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (lf 11879702699) (lf 9003002017000365523092) (lf 679987)) (node (lf 29139004465171) (lf 1126004372998013082) (lf 123709890978005) (lf 9445872510601273245884)) (node (lf 88521223348365) (lf 1153027620231151776) (lf 9445746396616225063072) (lf 3309873)) (node (lf 1351717) (lf 7315628109) (lf 16846282987) (lf 102265050841116))) (node (node (node (lf 24740957921293) (lf 14362001487) (lf 24740957921293) (lf 24740957921293)) (lf 12953460909) (lf 119311441764553) (lf 16443547861)) (node (lf 98966516727957) (lf 139101174472861) (lf 9298167940976811344076) (lf 9445881518900173848766)) (node (lf 4228112407) (lf 125907840344261) (lf 486445941139210276) (lf 3227987)) (node (lf 15637815461) (lf 778319) (lf 139104127639781) (lf 109962706092076))) (node (node (node (lf 1695889) (lf 138552693194836) (lf 1695889) (lf 1695889)) (lf 103915996881045) (lf 6241869851) (lf 8523833435)) (node (lf 88520954929289) (lf 69823216705567) (lf 123710025195679) (lf 3227907)) (node (lf 53330676293663) (lf 44535120453701) (lf 1108016365787996386) (lf 10200743943)) (node (lf 12550791339) (lf 15101206673) (lf 16040943847) (lf 117659824472116))) (node (node (node (lf 14026940553) (lf 139654889193596) (lf 14026940553) (lf 14026940553)) (lf 532533) (lf 53332555816989) (lf 8389607532)) (node (lf 10404369013426501148690) (lf 17114325167) (lf 53332488618016) (lf 3326223)) (node (lf 106113677893785) (lf 8560262142083443753096) (lf 15638241481) (lf 98966247473176)) (node (lf 103915460010125) (lf 51132995624981) (lf 17248919785) (lf 138550948364346)))) (node (node (node (node (lf 319495) (lf 17046683715) (lf 319495) (lf 319495)) (lf 16040583343) (lf 51682885648406) (lf 2007267)) (node (lf 29139004497941) (lf 139101174472891) (lf 121510733455517) (lf 69827176546398)) (node (lf 103914386137229) (lf 581699) (lf 7181492323) (lf 3350935)) (node (lf 1315079681447600132) (lf 15906513101) (lf 1941613) (lf 10469629980))) (node (node (node (lf 95118293082253) (lf 15301640271) (lf 95118293082253) (lf 95118293082253)) (lf 12953460909) (lf 119311441666201) (lf 17114783975)) (node (lf 1237015) (lf 139100905906333) (lf 1826911) (lf 141304359002305)) (node (lf 10805829783) (lf 125358017413317) (lf 8707908163813707907236) (lf 3277149)) (node (lf 15570600072) (lf 1827023) (lf 15906676909) (lf 123156845821996))) (node (node (node (lf 113261375897744) (lf 126458199326806) (lf 113261375897744) (lf 113261375897744)) (lf 134153036538020) (lf 4501428942933745877018) (lf 17114833147)) (node (lf 119307817394325) (lf 106115691405487) (lf 140202699612375) (lf 3326211)) (node (lf 53330676293661) (lf 468418346611163144) (lf 1108016365720846534) (lf 12885426183)) (node (lf 1417261) (lf 6107603027) (lf 16040911023) (lf 138550545711156))) (node (node (lf 7674638256168252833928) (lf 1531963) (lf 53332555767885) (lf 141304224768189)) (node (lf 120409073901723) (lf 4362592305) (lf 123710025179297) (lf 3326231)) (node (lf 123708011454621) (lf 876635) (lf 1925227) (lf 109961363914776)) (node (lf 6936768500368374268044) (lf 46734747664404) (lf 17248886961) (lf 12885549120)))) (node (node (node (node (lf 40133852209157) (lf 117661166649416) (lf 40133852209157) (lf 40133852209157)) (lf 35737416605713) (lf 122610110881943) (lf 2023635)) (node (lf 46731190509573) (lf 103916399599773) (lf 123709890928797) (lf 141304358985919)) (node (lf 8117288054694580748428) (lf 55530505183301) (lf 15772475619) (lf 3162443)) (node (lf 12148121765) (lf 13758931085) (lf 68726792429645) (lf 123155772080156))) (node (node (node (lf 112161730035853) (lf 16912449615) (lf 112161730035853) (lf 112161730035853)) (lf 1450129) (lf 123709622395033) (lf 2023655)) (node (lf 14429659287) (lf 9298023808193998979228) (lf 69825498701911) (lf 17249050849)) (node (lf 12819095707) (lf 56630687899719) (lf 1892455) (lf 3211631)) (node (lf 32438747504683) (lf 53331750363153) (lf 139104127590605) (lf 139649520484396))) (node (node (node (lf 5436088337) (lf 126458870415456) (lf 5436088337) (lf 5436088337)) (lf 16577454231) (lf 14832853147) (lf 17114816747)) (node (lf 972865490711134344) (lf 17114341567) (lf 8265145767599913156766) (lf 3293449)) (node (lf 87045020344130017658339344) (lf 110514274869385) (lf 7047274569) (lf 14362001415)) (node (lf 26941055082509) (lf 6107586579) (lf 9372022478413690945710) (lf 109963645616186))) (node (node (lf 5570207763) (lf 549473243359428634) (lf 53332555702301) (lf 141304224522429)) (node (lf 1286173) (lf 106115691421857) (lf 123709890961569) (lf 3309861)) (node (lf 123708011454609) (lf 1925325) (lf 8255299691) (lf 117657945423896)) (node (lf 8707709974640019669132) (lf 121510330785941) (lf 1153052362329948336) (lf 123158187999296))))) (node (node (node (node (node (lf 1161964988953313284) (lf 13422362691) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 4228243495) (lf 8117540287063797563540) (lf 1007667)) (node (lf 1220629) (lf 1126004373065261226) (lf 68725718491165) (lf 9445872513900345000124)) (node (lf 103914654638235) (lf 141300197728433) (lf 9445746397716005191840) (lf 3309867)) (node (lf 1859749) (lf 1679437) (lf 16846266603) (lf 139648178307096))) (node (node (node (lf 13490135177) (lf 139651399532616) (lf 13490135177) (lf 13490135177)) (lf 12953460911) (lf 9076798002144061472918) (lf 16980549861)) (node (lf 117108525703317) (lf 139101174472885) (lf 121510330736797) (lf 9445881521099734106302)) (node (lf 6375612447) (lf 97926090784102505085681668) (lf 486445941139456068) (lf 3342667)) (node (lf 125906229502117) (lf 1695823) (lf 15906726117) (lf 98967589650476))) (node (node (node (lf 9961593105864873607174) (lf 123159530176596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482805) (lf 6376104027) (lf 8389615707)) (node (lf 88520954929301) (lf 69823350956079) (lf 105785658223678075989245982) (lf 3162371)) (node (lf 1318945) (lf 126457663258823) (lf 131407143526599) (lf 3252619)) (node (lf 12550774955) (lf 15101206729) (lf 69826438291503) (lf 12080242740))) (node (node (node (lf 14026940557) (lf 139653278580836) (lf 14026940557) (lf 14026940557)) (lf 16510337174) (lf 1810525) (lf 9372081034554964132026)) (node (lf 32437539397651) (lf 17114325179) (lf 53332622934096) (lf 3244303)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 15638257865) (lf 17046683655)) (node (lf 103915728511147) (lf 119861130461395) (lf 17248936169) (lf 123157785346106)))) (node (node (node (node (lf 2508919334607006007301) (lf 15301640259) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12819243183) (lf 9003002018649834291348) (lf 67076786634802)) (node (lf 46731190509587) (lf 106115557187765) (lf 139103322218715) (lf 2089087)) (node (lf 103914654638229) (lf 1153027620231053472) (lf 1859683) (lf 3227961)) (node (lf 55528894341157) (lf 3984911095072614285324) (lf 16040943787) (lf 105563585773596))) (node (node (node (lf 24740957888517) (lf 14362992726) (lf 24740957888517) (lf 24740957888517)) (lf 11879686289) (lf 119311441764505) (lf 16443547829)) (node (lf 116558702772373) (lf 103915996946589) (lf 9298167940976811344028) (lf 9408965512754617893054)) (node (lf 6375596055) (lf 125908377215173) (lf 130307497435301) (lf 3277139)) (node (lf 15637717129) (lf 909391) (lf 139104127639725) (lf 13892943916))) (node (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (lf 134702859460773) (lf 6376087635) (lf 8523833403)) (node (lf 119307817394327) (lf 11732417495893935505438) (lf 140202833862871) (lf 3252619)) (node (lf 53328528777241) (lf 40136939708425) (lf 1071984270166999238) (lf 10469212167)) (node (lf 15772016811) (lf 8265082710607389065360) (lf 17114718443) (lf 123157382692916))) (node (node (lf 11879587985) (lf 434201) (lf 68725718605909) (lf 8389607516)) (node (lf 102815008792731) (lf 17114325151) (lf 123710025212121) (lf 3195157)) (node (lf 123705863938201) (lf 647245) (lf 1908965) (lf 102264782405656)) (node (lf 130304812884133) (lf 46734814781461) (lf 15906709713) (lf 139650460008506)))) (node (node (node (node (lf 581639) (lf 13422420040) (lf 581639) (lf 581639)) (lf 1071961176731410602) (lf 47834259308566) (lf 2007251)) (node (lf 46731190542357) (lf 103916399665325) (lf 139103053766813) (lf 69827176546366)) (node (lf 121506572181645) (lf 680003) (lf 15504023779) (lf 3178821)) (node (lf 1417381) (lf 14027432077) (lf 68726792478821) (lf 13892812828))) (node (node (node (lf 112711552966797) (lf 15302516836) (lf 112711552966797) (lf 112711552966797)) (lf 11879686289) (lf 123709622493385) (lf 17114783959)) (node (lf 47830433718291) (lf 7084401006900703232156) (lf 53332690034775) (lf 17249067233)) (node (lf 12819112095) (lf 125358554284229) (lf 9003056068993060733092) (lf 3318163)) (node (lf 15570698376) (lf 1958095) (lf 16980484301) (lf 125355869110316))) (node (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 134153036538004) (lf 14967087323) (lf 16980599019)) (node (lf 720660063086346376) (lf 106115691405471) (lf 122610245099679) (lf 3350935)) (node (lf 53328528744465) (lf 468418346611146760) (lf 1908841) (lf 13422362631)) (node (lf 26941055131685) (lf 5704933395) (lf 17114718383) (lf 139650057355316))) (node (node (lf 1543675923) (lf 279255615845777434) (lf 68725987057749) (lf 139105067180221)) (node (lf 102265185861787) (lf 4362592289) (lf 123710025113761) (lf 3244315)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 7449976939) (lf 10201194520)) (node (lf 8707709976289488486564) (lf 50583239688212) (lf 1153052362330144976) (lf 13893107776)))) (node (node (node (node (lf 40133852274697) (lf 123158724870216) (lf 40133852274697) (lf 40133852274697)) (lf 1369129474381430828) (lf 9076798002144061571270) (lf 2056419)) (node (lf 46732801187861) (lf 139100906021037) (lf 139103322218701) (lf 141304358756543)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 1892579) (lf 3195211)) (node (lf 15369412773) (lf 15906611405) (lf 68726792429613) (lf 125354795368476))) (node (node (node (lf 253969) (lf 16913129596) (lf 253969) (lf 253969)) (lf 12953460881) (lf 1008925627905638600) (lf 2023639)) (node (lf 14429708439) (lf 1564735) (lf 53332690001951) (lf 17249050817)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 495453140528414790) (lf 3244399)) (node (lf 58827831877675) (lf 12396576851988690042896) (lf 139104127393965) (lf 102266661453876))) (node (node (node (lf 5436219409) (lf 138553498501216) (lf 5436219409) (lf 5436219409)) (lf 1556630) (lf 14967070931) (lf 17114816731)) (node (lf 972865490711117960) (lf 140200686117039) (lf 9371954918371161129118) (lf 3326217)) (node (lf 88521357631641) (lf 128107668906183) (lf 7047258185) (lf 15033171975)) (node (lf 59926672416805) (lf 102157552558725185994768402) (lf 16040960233) (lf 12482895930))) (node (node (lf 1812127763) (lf 549471593488007194) (lf 68725987057693) (lf 139104664395965)) (node (lf 144131132739452940) (lf 141300197744829) (lf 123709890896033) (lf 3211559)) (node (lf 7084274890716363292816) (lf 1794255) (lf 7449960491) (lf 123155503644696)) (node (lf 8707709976289488437388) (lf 121510599237829) (lf 1153052362061512880) (lf 125357211287616))))) (node (node (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 9003002018649834406036) (lf 811091)) (node (lf 15944596496403) (lf 1126004373065261210) (lf 105181121531399715726917660) (lf 9445872513899808129212)) (node (lf 121506840682651) (lf 869299194305052832) (lf 9445746397716005126304) (lf 3326251)) (node (lf 1859755) (lf 6241787981) (lf 15906726059) (lf 94568469331996))) (node (node (node (lf 109961364504713) (lf 14227767375) (lf 109961364504713) (lf 109961364504713)) (lf 1450159) (lf 9076798001593970114710) (lf 16980549845)) (node (lf 117110136316053) (lf 106115557073053) (lf 139103053717661) (lf 9445881521099733975230)) (node (lf 4228112411) (lf 97926681115943859833552900) (lf 486445941139456036) (lf 3178833)) (node (lf 161631296610310) (lf 663631) (lf 16980484331) (lf 102266124582956))) (node (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (lf 3557072917) (lf 6241869907) (lf 8389615675)) (node (lf 84122774184073) (lf 69823350956063) (lf 123710025195735) (lf 3187075)) (node (lf 35736342749213) (lf 126458200178887) (lf 135805726941383) (lf 3187075)) (node (lf 15772000427) (lf 123709085524113) (lf 13503516619794991923246) (lf 13893009460))) (node (node (node (lf 10805715081) (lf 138553901154406) (lf 10805715081) (lf 10805715081)) (lf 16510337174) (lf 53332555817045) (lf 2072701)) (node (lf 50031738724379) (lf 140200551866543) (lf 53332622934048) (lf 3260687)) (node (lf 123708011454623) (lf 8560262138234951729288) (lf 1908967) (lf 85772107743256)) (node (lf 95119232770189) (lf 1744981) (lf 16040927409) (lf 125356808634426)))) (node (node (node (node (lf 73735) (lf 15435874371) (lf 73735) (lf 73735)) (lf 16040468655) (lf 1761367) (lf 2023669)) (node (lf 46732801122323) (lf 106115557187757) (lf 123709890977949) (lf 69827243663455)) (node (lf 121506840682645) (lf 1153027620096835744) (lf 6913040483) (lf 3244351)) (node (lf 55528357404677) (lf 14027432133) (lf 16846250155) (lf 10469531676))) (node (node (node (lf 42334217805837) (lf 15033172047) (lf 42334217805837) (lf 42334217805837)) (lf 1450157) (lf 123709622509769) (lf 16443416757)) (node (lf 116560313385109) (lf 139100905971885) (lf 9298154428528259072156) (lf 17249067261)) (node (lf 6375858207) (lf 125908377247941) (lf 9003074085041039229124) (lf 3195229)) (node (lf 11812503688) (lf 1712335) (lf 16980484325) (lf 116559775957036))) (node (node (node (lf 1695903) (lf 123159664394326) (lf 1695903) (lf 1695903)) (lf 134702859460757) (lf 8255168603) (lf 8255266875)) (node (lf 119307280507017) (lf 11732696719620923834398) (lf 123710025162911) (lf 3285391)) (node (lf 35736342732817) (lf 468418346611163204) (lf 1108013067185963206) (lf 12080021511)) (node (lf 15772115115) (lf 1728595) (lf 16040943791) (lf 125356405981236))) (node (node (lf 14027071633) (lf 532505) (lf 51133398294557) (lf 68727664902236)) (node (lf 120407194837147) (lf 9371810785588751483038) (lf 123710025212113) (lf 3211543)) (node (lf 106113677893777) (lf 745551) (lf 15638241481) (lf 105563317338136)) (node (lf 130303739076749) (lf 50583239802948) (lf 17248919761) (lf 12885450816)))) (node (node (node (node (lf 1122313) (lf 13893173320) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 51682885550102) (lf 2056439)) (node (lf 46732801155093) (lf 103916399665309) (lf 123709890928845) (lf 69827176415294)) (node (lf 121508719730829) (lf 811075) (lf 15772459235) (lf 3227973)) (node (lf 1482917) (lf 14832738501) (lf 59930565189677) (lf 116558702215196))) (node (node (node (lf 94568470151309) (lf 15435874383) (lf 94568470151309) (lf 94568470151309)) (lf 12953460881) (lf 123709622493337) (lf 2089207)) (node (lf 10256524826167014998022) (lf 9298023808194401697964) (lf 69825498701915) (lf 17249067201)) (node (lf 14966595743) (lf 125358554316997) (lf 9003074083391570215076) (lf 3342687)) (node (lf 127555161325704) (lf 1712209) (lf 16980484269) (lf 126455380754476))) (node (node (node (lf 3288473609) (lf 139652339056726) (lf 3288473609) (lf 3288473609)) (lf 134152566636692) (lf 14832853203) (lf 16980599003)) (node (lf 972865490711134356) (lf 12953575599) (lf 140202699612319) (lf 3211529)) (node (lf 53330676293657) (lf 114912455614661) (lf 7047274597) (lf 1695751)) (node (lf 24741897609229) (lf 6107619411) (lf 140203773485287) (lf 105565599039546))) (node (node (lf 1812111379) (lf 549473243359494186) (lf 53332555767837) (lf 141304224653533)) (node (lf 119857371906203) (lf 35738289045536) (lf 123709890961617) (lf 3178785)) (node (lf 123705863905425) (lf 1695949) (lf 7315742763) (lf 13892780056)) (node (lf 8707655931444491223180) (lf 121510599237843) (lf 1153052362330144944) (lf 116561118134336)))) (node (node (node (node (lf 9739988966106397196292) (lf 125357748158536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1369129474381430800) (lf 8191327264458147414166) (lf 2056403)) (node (lf 46732801122309) (lf 139100906021021) (lf 123709890863261) (lf 140204578824415)) (node (lf 8117414155484147122316) (lf 55530236715013) (lf 1925347) (lf 3244363)) (node (lf 12148121765) (lf 14832738445) (lf 59930162339885) (lf 126454307012636))) (node (node (node (lf 647185) (lf 17046683727) (lf 647185) (lf 647185)) (lf 3959857203) (lf 977398781112287384) (lf 2056315)) (node (lf 117658348617879) (lf 35738356244527) (lf 69825498701855) (lf 141304224555201)) (node (lf 12819095703) (lf 98531217821735768159698950) (lf 495453140528414758) (lf 3285391)) (node (lf 1342130966160048171) (lf 14027432137) (lf 9298226494919463764140) (lf 105565196386356))) (node (node (node (lf 2951695242168969035784) (lf 139653010145376) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 2015422) (lf 16846151899) (lf 17114816699)) (node (lf 1269787) (lf 140200686117023) (lf 9371950412022486253726) (lf 3178765)) (node (lf 106113677910173) (lf 128106595147913) (lf 15638257893) (lf 15301640199)) (node (lf 59926403915789) (lf 14430150867) (lf 17248936173) (lf 13893058618))) (node (node (lf 3422740499) (lf 105016045559979) (lf 68725718556749) (lf 139104127525053)) (node (lf 414348759850500108) (lf 141300197744817) (lf 123709622460577) (lf 3227943)) (node (lf 8264866511433774596240) (lf 1925327) (lf 4501501009324950700074) (lf 125354526933016)) (node (lf 1433647) (lf 121510599237781) (lf 1153051262549885104) (lf 126456722931776))))) (node (node (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 9002984002601856041108) (lf 811059)) (node (lf 46730922074131) (lf 1126003273486385306) (lf 105181121517887267174711324) (lf 9335178535360133824700)) (node (lf 86322065875085) (lf 1153027620231151792) (lf 9445746397715736690848) (lf 3178801)) (node (lf 15167996068) (lf 6241755205) (lf 16040943843) (lf 98966515908636))) (node (node (node (lf 1155085) (lf 14228774996) (lf 1155085) (lf 1155085)) (lf 12953460911) (lf 123709622509781) (lf 16980549813)) (node (lf 117110136348821) (lf 139101174472877) (lf 139103053652125) (lf 9445881521099197104318)) (node (lf 6375596059) (lf 117111747322053) (lf 468429893160960036) (lf 3342673)) (node (lf 11879620745) (lf 647239) (lf 15906726061) (lf 105564659515436))) (node (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (lf 29140413874196) (lf 8255152219) (lf 8523833451)) (node (lf 119307280507029) (lf 69823216705583) (lf 140202833862875) (lf 3195139)) (node (lf 53328528793629) (lf 1646665) (lf 9076870068535266394310) (lf 3219847)) (node (lf 129205167038635) (lf 14027399313) (lf 13503584176538449985582) (lf 116560312827956))) (node (node (node (lf 11879456905) (lf 139653412798566) (lf 11879456905) (lf 11879456905)) (lf 4362510361) (lf 68725987057755) (lf 68727664902236)) (node (lf 50031738707987) (lf 140200551866527) (lf 53332622835744) (lf 3293455)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 15638257865) (lf 94568200896536)) (node (lf 130303739125901) (lf 51132995625029) (lf 17248936113) (lf 126456320278586)))) (node (node (node (node (lf 188423) (lf 16912449603) (lf 188423) (lf 188423)) (lf 12819226795) (lf 51682885648454) (lf 2056437)) (node (lf 15944596496389) (lf 106115557187741) (lf 139103053766869) (lf 69826438225983)) (node (lf 121508719763613) (lf 565315) (lf 7181475939) (lf 3277119)) (node (lf 55528894275589) (lf 14832771277) (lf 9224444023324234498218) (lf 109961632350236))) (node (node (node (lf 9887797121271134789636) (lf 15034081376) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751766673) (lf 123709622509721) (lf 1135041811574325428)) (node (lf 116560313417877) (lf 139100905971869) (lf 9298167940976408625308) (lf 141304359002337)) (node (lf 10805829787) (lf 116561924391109) (lf 9003074085041039229092) (lf 3244381)) (node (lf 15570698404) (lf 1695943) (lf 15906676941) (lf 117659287601196))) (node (node (node (lf 1695919) (lf 125358687682646) (lf 1695919) (lf 1695919)) (lf 103366241058964) (lf 6376087579) (lf 8255135803)) (node (lf 88520954912905) (lf 12953575611) (lf 140202833862815) (lf 3293443)) (node (lf 53328528777233) (lf 468414498119122952) (lf 1108016365787996358) (lf 12482723847)) (node (lf 1053944579064430763) (lf 5839167571) (lf 17114718439) (lf 126455917625396))) (node (node (lf 14027202705) (lf 171528109326360) (lf 68725718605853) (lf 8389492828)) (node (lf 120409073885339) (lf 1581121) (lf 123710025212065) (lf 3277079)) (node (lf 123705863938193) (lf 876623) (lf 1908937) (lf 10201096216)) (node (lf 130304812884109) (lf 50583239802900) (lf 15906513073) (lf 109964048269376)))) (node (node (node (node (lf 13745036271621) (lf 116561655005256) (lf 13745036271621) (lf 13745036271621)) (lf 35737416622125) (lf 122610110881991) (lf 2023651)) (node (lf 29139004465157) (lf 139100906021045) (lf 139103322218709) (lf 69826371108926)) (node (lf 6936696433977169445004) (lf 1613893) (lf 1876195) (lf 3227975)) (node (lf 1876133) (lf 15906480325) (lf 68726792478765) (lf 117658213859356))) (node (node (node (lf 112160656195725) (lf 15436734566) (lf 112160656195725) (lf 112160656195725)) (lf 1581233) (lf 119311307448473) (lf 16577781975)) (node (lf 10671562903) (lf 9298023808194401632412) (lf 53332690034719) (lf 141304358772929)) (node (lf 10671579287) (lf 1630279) (lf 9003074085041038983332) (lf 3178861)) (node (lf 1400875) (lf 53331750395977) (lf 15906480301) (lf 138550008840236))) (node (node (node (lf 5435957257) (lf 125359358771296) (lf 5435957257) (lf 5435957257)) (lf 1098981675319459988) (lf 16846135515) (lf 16980598971)) (node (lf 972861642219094152) (lf 12953575583) (lf 140202699579551) (lf 3227913)) (node (lf 53330676293649) (lf 119310502125765) (lf 57731273498697) (lf 14227767303)) (node (lf 59926403964965) (lf 5839151123) (lf 140203773485231) (lf 12482797626))) (node (node (lf 3422724115) (lf 549473243359494170) (lf 68725987057741) (lf 141304224653501)) (node (lf 119859250970779) (lf 106115691421873) (lf 141302345474265) (lf 3178789)) (node (lf 123708011454617) (lf 1794253) (lf 7449960547) (lf 116558433779736)) (node (lf 8707709976289488486540) (lf 121510330785989) (lf 1071986469257216176) (lf 117660629778496)))) (node (node (node (node (lf 10268844169) (lf 126457259802696) (lf 10268844169) (lf 10268844169)) (lf 11879702701) (lf 9076798002144061571222) (lf 1859795)) (node (lf 83417800140907063963435012) (lf 106115557138605) (lf 139103322218653) (lf 140203773386943)) (node (lf 8117414157133615890572) (lf 55531042086981) (lf 1876069) (lf 3260747)) (node (lf 15369347237) (lf 15906480269) (lf 68726792233005) (lf 138548935098396))) (node (node (node (lf 647199) (lf 17047347326) (lf 647199) (lf 647199)) (lf 3557187603) (lf 1008925627771322520) (lf 8523849851)) (node (lf 1253401) (lf 35738356244511) (lf 69825364451415) (lf 17248821441)) (node (lf 14966579351) (lf 127008023060679) (lf 468430992672604198) (lf 3309935)) (node (lf 11745468587) (lf 15101206733) (lf 1957999) (lf 12080144436))) (node (node (node (lf 9731940489) (lf 126459138850916) (lf 9731940489) (lf 9731940489)) (lf 16510337174) (lf 14967070875) (lf 16846250171)) (node (lf 17044376608787) (lf 12819325103) (lf 1843297) (lf 3162383)) (node (lf 123705863954589) (lf 8560262142083443769540) (lf 128108608659657) (lf 15435874311)) (node (lf 486415151055323172) (lf 14698586323) (lf 16040960209) (lf 116560715481146))) (node (node (lf 5570256915) (lf 138001528627387) (lf 51132995575837) (lf 9445872513900345131228)) (node (lf 414347110381682700) (lf 141300197744801) (lf 9445746397716005191888) (lf 3309863)) (node (lf 8265006124671624773776) (lf 1925339) (lf 16040960235) (lf 126454038577176)) (node (lf 7449485359) (lf 121510330671253) (lf 1007715) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p2478369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x252432889ed0fa623d43c182a3117927b632888f504d61e0a47ac651107e194c1cf884b110a252c47a8863065a27da47ac6510c1e20fc4a5839f109627b440088f50f72194c44289f50fa6062c4f789f693f3143429d49f78c3a183c4f9c40113e6102247ac5bb11e927b632889ed13eb19441cf884b0c1e249a4f9c61513e3031c13049ef862e0e5c1c6891710ce159444e49ed84d21f4a4f4c2af1267029c12948bd84da200209dc26b0fa503de09d80f687cf08240e7439f8ca222f440083e710460e7c32b861504da1e0c0ca802304c209740d680b704160bb245ec39f0546183c43546c9879e0fba1f3c651107e252c1f388630b720e7c30d860f11790f9e2ad839f032a0c6c1cf8651107e252c1c188110ec620f431e860f12d6095449987a101061ee436483f107e60634302860907a20f4c4f483e68d97062412a46c993ba149c04c808b0c0a143c00183ed0d9211b436589eb8e3a0dca4f4c59510fd279e0db827493cb0f3c1f649e38a1a148a4f0c09b13bf11d44ec49dd8a4e18141f849db863623ca4ecc31b07e5275e05c825e93ab0aec12e49d38ada14ba1cfc651073e1f4a1dec56f06d10e7e328839f077a21524e4c6b910b90ef6328861504d627221cfc39f0ca21aec38f439f8ca220fc4a58653077a020c04d80950f421e0c438839f0e3f09a4400439f855205a4342839f023d0ef6328883f129616cc328871f077a218a44ec2370bf91c7e1e7889d0e3d0ef61e783bd07e1274606481ac877b194441f894b04d2200418d8823077a08dc4cc471f8c36183c0cb85348d9b0dcc366871e939f00cc0fd49cd826e03da440c6230c361454440867e9397065c0d748a982c622a24e4c783138f02e4130455f8a2618dc19f855f0a9927162b081ae938714942ff86688513188414483df026e03d24dac48f136927061678284937f05cc11a830a937b0a2c128470f8dca1cf438749bb826a26e60358050936f0cb420049b587be10224bcc2a312f126ce15186829363157c46a49af8c6a1a924d6c6230b5a19fa4d5c5cb135316942f949a78d7e05dc28449a587be10024d1c5a30a2a14b24d0c51b0a99267e19f854e933b173c2a4499b804606ca497c651125d26662b785fc920f08ec48349978b660e024cac3c90a0d264e035820d00a11b16362871906e50f9e30583e70a4526462868524931f0d142b38340931b18fc334498b847a091a4c4c13901e5252634286830b4a16cc4a449878ae615dc2914985879e104202bc34f00ae0d324c1c60907e1260632582748d13180c34a46858d0a183c344496f92de01444bfc0eb05c20a124b1c1c112c525f6316886a92f7070c14149798d62231a4bbc28102ba07040284257832a095a4bac5170a5d25ce38d837292e31834130496f83820b7c14141e783ce046a4b6c2e100a125ae3138969855e21aa4b3c63504bd246e0ca891a92cb08dc186496381d601424b0c1c3050d257e252862507ba101248fc0ef07010b4e07582e1123d0b4616882d292bb12e434a495b843e01424acc63505c6097a4abc2df04b5255615d825a92a718b4053888c92a30aec17a494f926a0cd24a6c195049d252e32989498caa0e024a3c625094a0aa43414945878610e428442dd85b60b740284943859e097a4a0c1c303e523d615388f4927f066412b493d8b5a14ba49dc59108c619fa49cc22d0b6a17f249bc63505d6097a49ac397072a19fa499c627055a0942498c6510cfd24be2e786a2925b15bc3e0492b8c4e0ab443549298c5a249e052888c924b18fc491c59b0cd12486322866a923f097c48ec6150509246e2b781b0923306740d849138452244a48bc50d0aaa149a48ac2d90c6a1a8a489c19303590b4e169805092230b5c12d490f841604cc028490d844a0142485c2d504b5242631388e291ab18a419588d4920f088c02849058c4e21aa481c56f036524062b688ff832e06c2299c1970a6523f611181b291f716d434048f987be101247bc36706ca0e3419a48f58d021a24329888491e70f3c1f848f1832a1e8a477c195036123b6114819d035923ae11682370f4d23a61e1836691cf187c20048e5886e0d92471c2a310d5238635e850891bf15ac40e48dd846e06ca46dc6270c5a212246cc56d034206c246bc2370bf5235628b853291a7147431048d1827603d2467c0a504a5233602183730dc21d1c38d48cb84ba098409e80bc9193129434148c78ca21a02462c3dd0841230e0cd8250918311d445fc15109c922f60d0856b0a5d22ee25c84e491730f7420f48b78272118245ac49d091a0e02459c3dd083522c62c88668915f18ac0528517115714cc455852e915b120433548ab872e0cba454c17500a1229e11b81610615229605382568dd300c40fd46d380861b4c37448a388f61392450c7a9054a1e3a44fc16502f2014244ec31707e1068e2d881a30a5d226e11c801f036522660fd818103ed225e2448495070122560d0825491270f242824891832a06b2447c1a10ad608e40da80690bf922360ca82549117000c02186c70e8e1b82444c003110f1b2c3644885891e12841c04883865e14b2440c48b09360e0243fc00306e61b243a1871c90fb0a8c340487b8c8a19a243cc6350d4121de0ce825090eb196432d838090e715940d948718926129c1c0486f88d212cc272486d86561002435c19504a1) (q (ReplayFast.packedGroup 6 0x17b615285ec8e4711cc490471d8a0220ba38cc01f122517b61828a2d0062226418685ed0d511c160e281f28b4311cc333457580d6243a08dc11b03a223aa29ac517030d046e08d851184d61db21f4c63f0ccd02b601880ac836f008c3f7411b82361f540db878b03cf120449041b782361f54322823d0fe21fb43a8866b0cd211f40db846b03ce027404683e90c16144453941e782361f540f3898a8893007c0d641e78312164412e86170c1a185451c83170a4214d43fd41b78c8a19ac23e8669047a1fc43f68751057609dc13a84490aea0dcc0db871d013a023444441b78576191411e87f30fe21fb40e882750cd2262c0db85910aea06240fa837300621c8c524871110021c1434982010379071e1b987190e8a1cdc2d0411b8fe6046c0f3878b090222d40e3488785be09720e3c7f3038e079e0b3897682371fcc086811b0f16120445a81c784ba1e2c24081c682370a640f382df05c201440188887023616dc2d3891e815b02b408f471b8a12141421784dc8de708cc4ad41e783ce0a64379888712c600cc0f2871a92c70a644b1811a910f0a6401881c303ed1c6e140828301de29920f3c2990b6e169c1c080ef03ce0a02379c299128113d600188870de512ae1b985c50e361d1c39c410d89ea043425587a694c31aa41ce8038895712ac35a8a610f7129ee11a82230612294e0ae8050895712ac13587668957118c25583e50cca294c18587ab046a088c53cc0510e7b02dc12d44ab859e24843d2410d821a1cf411884aa94ef18ec05d825e94eb115c22986a494cf18ec12e44ab94c212aa387c4630cd512ae387866507ca12b425584630d7e0c1c185828d14ce297a387c2cf05b21c3a0f7c01f05aa0b6435f83c910e60c3435485d903de17e2531c5d30bf11cf623188b50e7a097245ac63514c51cf639e8463038f0b8c531410d821a071c11888b494e302e420e4a5b859e1f743b58a5b145922d60b882a50d7e0c320e3c1c709ea23aa36fc02301b5071e08687f3116a1b7c0e3873d8faa118c49041c78532197c0e382828dbf1fcc45a846314c61acc36f8a48821b1cf4118873d0cca0f94135810d054a118c538830514a624843b54a718cca0f9413582a514e20b64516816d00620c3453a8a7714c21e0a53bc66507ca29c4516816d0d5129d62f68898821b0a94167810d060925ee1c7839b0bf125de14c897a8e7b118c4bb873c94e71ff4534c63904b925de33283e514e213d414c88eb12ee25ee4b7861512db097416f896c92ef0a640188a348e7b24843ea46f58cba0b8c4bd46df879229a21f5c4c1097e233208bc3eb07d904360b6810d022d056602181590dbe1d1437a44238b62067c298441d883a1864211470f88c6248451e87ea895b0dd41bd84ac8dcb02c406a44a98e1e010a22cc73d0dc9045e25582a514e2045c0828976822f116408b839b0951045e53884ab08b212a41ce811712c7258c0fb445988ae11641424a7186ea0dec2544a6f8fc61fac25c87e094db158c2e785fa94d703e42564a698b96169c2fc4a6789de05e444f82dd0ba61a9a532c65f07010fae30283eb0a4d296e01886a889eb09ac27a8a5b08c6298e51e880094b7296c530c4631479296e3c1866507ca294c23182370cd6248430087eb07de0b3c04d8a5b0609297e49087ea94bb15ac2984a5b851e1e8252cca2d04b9295e2b7802311b929562fd85fd073615fc1c04a5382d205dc2554a518c6e271a526c2bb149716fc349445588aa114c20d4a4381621042516c2d705aa014227aca2d04d618d435984f50eda21d616c825c89eb13d40bb8a4a89eb1fcc0e884f509de05d452844f58fe6293431a8463148613d42758a5104721aa41ce88750d42172c1c0848d0071294631a8a490d4e174c131c26300a1293631a801f04ba292617482eb00a1290e06d80d9010602e436487f68d53007c03846a78d5218543534a2d84d62924521876d0c6a15ac3f98a2d04b9098e05b8262948719941f28a431499293e1d983ad0bf5293635a8a4a94871ad4255816d02ba05a43ba823700a2290c16d85d30b5e12a443a84530d4d2926231866507ca12ac52486b5046e0b64185810f060d292e11b82d9061529263fd8a478b3619ba29bc66b0c020fb2298c5370c2214c2522c3cf0825290e02885d30bea17e42b4838f079512be2b4852c895712bc1bb84aa94830b6451fc63504b928f631f866a9477144c5124a3991e60fc43fb83cd146f18ec3104a358326070c0f84a338c1a18442e88548946308e4517c021036528b617582e911360142259c3d50966103a515c63f0d291b0e3a286c300051c563a18714945302c420946d78e861b5a513c2eb0d45289631885cf0a8d288e30a860d144316cc33f4a1f8842108c1f084da943b08a418340cf80ca033c0124a1b826604c412d4a19832a285250bc61904c9285631382548b17162c2fc4a138c8a284623d866a941f1c8c1b94a0d8c1a2232505c619080128262528404940f123c2304a0584aa280e306825c93eb16442cd89f4940318b412a440b8542093a201c4030c26102a4ffc31b07e11446288887e93fb18041f748c38c56230a4f1c31b13c527ee19c853e844308bc110805093ef052c27449f583f61ee24f7c10b015127b60e7818691eb15942a648bd81620982370c6e100852216328883f0ca60e7c42588850c1e) (ReplayFast.packedGroup 6 0x10d43f087d9169e1f7a5afc01f01b6036405c80af0c4a125c2848503078a0f0426e8331134929e63ee8235044628b453c4b2988de2ca25aec4630d09296631c8a5896b7172c48a46c38d861c4c00e4b59804606c25abc0b701b12d5606d813101ad2d4e0d980db01ae04c44864ae388562b8a497c6ad0c6224ba5a8c5b505652d362ae8b4c969f026c4ed4b4d8a26188c2964b4b894e16cc3434a5382da294a5a4c237035d14662e485190a912d1e3118682964305a4186471d85b218d4184830716421c7251dc55d14752d165918668944f173c3188a2681db03b42304b438d8e2d0637d81a4967f15bc2fd4b3d80420d8a59dc22d0be92ce632085970cd12cde3d2859b0fc92cd6023802496670ce420a4b31871a0cba597c0a308052cb60c481ae9657119c594c6430cd52c9e15d814306092c9618d834c964717fc2914b218262097a58bc16d02ba28b458b42c5858a233258fc07301692c760528a0092a3050c4a84b1b853e094258cc6830bd21a1a58bc221060d2c561ca8334943f107450f814114ed2c3e3238b0e96270f3c2074b1187ba1002587c64911992c36302853a961714643104b09891e1012106c5fd0be608340f74935926a0cba583c3390a752c1632a848f0d052c0e25c84e2960318743404aff82da08d41864afd8b661a1257dc5ab07012be609a84dc95ef0a8c4614af587ba1882579c405072a0cc2578c93506612bbe289854c95db22144d64aeb8ad624f2486c23912192ba60ce829304a10cee19d871713d52b9e198840095cb0f541eb887e95c718ec05c88c4839b07340c34ae1899622ca56fc6110c3e101a56ec2a10f11175e2eb86a295b712e43484547881e151c3484ad984620a7c1864ad78a4618141f64ad58a2e068a569c7b1054a1e62568c787054a1e8a2bbc5770c15048e0728122959f120451e4acd88e619aa55bc82d156d2b2e1e983f0959311ec3ca4ac784820f4c3054ac58a1e148a561c6050a7d2b062e586590d412afe3a5878d11992af611880ac957718e428d85488dd31ba41824ab987a20fb255bc75b101223324b3c2d912cd2ad6150829f0f092ace1d283a909c52ac6189830f07d91d76418880b0eba2332557c3e10c4126ce31389b28dd31ba45164aad857628b434a84b111252aae3158860955320ec1c04aa789621a52552c8270701265e2d68996954716cc4d549979066265a550c5ad0f992a7e329865514c926d64da87a6953b1e8c2dd85ab14c9252e3ba894a951706644e78380890b2a2c1f7873109092a6e23284e495330a8c157878a952f12dc27249c98d5a272254ac2ad055e1e12549c3a50752139a398c3ef070e0fc2242c6cd0e621212228c3d101ca11b4545845095230c4c18783f0951f1ae44164a8d8d761ab44004a8b87a2110c1f7412387a2119425a845082430484091869495130eac1d48690950f0c4c18a860a895f192c25e84ae950b0b0434a4a7f854e29fa541c3d108ca0fba257c2c90d290ca619484ae95030abc3414a7f861a0c2416b82208a8f0cdc2df854694fb0b0c16286ce8e4b0eec362872494e7192c160895c94cb1f141c04a5b8126295623a83ee949f192c4ae4a3988ca11c45074a3387720edc4dd4a318a1a14fa503c31b13b9222e153888a93fb0a9c4ebc5b50d0926ee25a84bd119925263e28948936b1a0c32a86850b7616ac4d5c7f30701222e3ee888a932715ec021873f0985222e34186850ca619542dd8380837306e4445498f80520ee402e49778c1e1874202497385321ba24b7c1c30326061c30b826104ba02dc16f8051003e08ac0d64963883a107c31b8342923f18a428a862090db18a44364747847e22223a1c39b072e1022140c0eb05c20a02399c2e30cba0a0a396c4b510fd153e337866908de120c32089ea8a97152c30b854e8e570a644b747298caa247a388c3af131d0d161d7834486830ebc1a04343875e0d0a19ec3a706790cee1d3833a867b0c4419e433b86220cea368c7110da11c0638887008de31c4437846db8e221b6a1b9c73306e5010e399804280071ccc00146d98e661b621edc74307b51c2e3a1870a8dfb1d0c37e47178e861c5a390c74712e51b1e3a386c68dd71d1c39646e78e8e1baa1edc72907b51b8e39583da86e71c841b940438dce010a367c6e30085000e36780028da31b44001495b949e2952255c3ab095524862b78a308bdb05dc2f6491f87be281a489c6ad135523662aa89908b8f008c46c41a58022069205ac00f01690f6e18983da8b8b0eac2e343bb874a0eea261c3ab0b890c961d484c286470c3c192401d861e0c8a006c00d00390cf6009833c8677004c19d41a38c56068a487c565146512a617184a88e3b0ecc4c946ab876226ea2ecc62513690f2e1d683ca89b70ec426d44dd8762137226cc3b109b107be1d985d882370ec41d6871c815b046c08680ad0d5607bc240809b116b27f433541ef84d61e243b281ef12411d1616c86b5061507be3c9847303de1e6238dc63b13ad07be35b86bf06160b5c51681ef07920dfc38d46b785b21adc18546ab82360a3435547378c6e0cfc2a3445988b2010a2f6c6bf128902b608d810d07ca090c15285ed04d60c143ba80ac8d570b3c18244a98c6a197435542cb89520b2a056c2a5015a28b2363c6c7000517b608d82a5017e0c3418285ed075a296c39186bf105d))) (q (q (ReplayFast.packedGroup 6 0x2fde14f8bf5924a1eaa5f9c19d049d2fc6053862d16f12fbe31382a30156094a5f6c60d0d012f8e31f895d05762c9c5f18304964f12e44ae8b2709c92fa63168252978f0b3c1844997863614a21d1c3a306f616d44cb8bcc97870dec1be83b106ea0ecc322863f178612a441f4b6d8312236232fc0a5170d0e8e3d583a30cbd265e2c8837b06fa0ec41ba83b3131a19a441f864509522f0a339c56b03422d221d1cbc7106e0dec1be899717d20e8c5f68bc7106e1644027804d0ce62644176825c932319443568b6c8ce7183446c8189031609443e243a397da2f1c41b8591009e013433b86730aaa1d5441f82ed0746097412d88150c7615bc5f7818913212fbe0d8802301791d5631a8b6c8747155428687550746013c026868b05da097412d863b016220ac19c8b0d0826170429183d507ae2e5a5f6cbc7106e14342c883ad07662ab42a98bef05462fb43e24bef97d614345f6c18b0a492fa62c88be917ce2fae48287c497d3164414b87c517cf062c46c4be58c4e2e8a32fc59107620ecc41d865f0952263441f4be386f60df41ba817702d220bc23d87928cbf197c41d4bc78aca2f1a32fc7dd0503191445840338532070c01982810cbd28d608687f49193195c330c6251191197e3798a348067198401980310702197c3954afb8b762bea35bc1990d6d2586340839b0d05198614c80ef0cc225820f8c1bf03e12f862fd83910be92f7e2ad8bdd8636098a5edc5a50d092f6634a82070d211cfe021873e97af166c336452f8b4614ba5eac66101de0a125e9c5a50d0112b631f83f1131a19ac2cc84671199046e256811a97a32e4412e8187041e0bb25bfc0a116fd2f3e2d785a315512f362db85a715512f2e4428625091e19fa5e4c01f01a51cb6543872c890b2a442424bc181262f0219dc3110675073628e81cc978f0ebc1d9854a978b11cc51e472d87521cb2242c3a909092d4e2b28b52972f0c3c5cb4a33875228ca58bc2a5162d0fae1d483ea95170aac54544518c9e11424ddc3a913750cee1d4833a8d870c3c3614ae586262b925c3c62904a92afe3c88abe931f053c4c74a1b80ca286a091c64f0245278e2ab89e296e31ad45b84b4d8c6a2e1a575c62315d50ca62d7832895a316b45a64ab5956a2b424fec6bb13f92f0e3ee8380978312041f74bbf88a613725dec50d0aae0c6c2934bbb8106035a5dcc60d0c2e22aa50dca1b02fd16ae2d58680976f08b42fb4bb58672208a5d9c31d031e149a5d8c50d0aae1492374c2a50dd12c3658684128ac318e42b04aff8c760982577c63b16c90d6e212835b083d0cee25c84b5067529ee53d8aff145915862b08aee975f118c4ec4bad868215325d5c047004a23f25d4ca2d14ee01425d3c2a9094e1a1250ec2a7143929ee53d8306974b024c4ef4ba3852e21aa518c5571461179e2a585e7035d2e860dd857c9727019c5c94b9f832a06ba5cec3b902ae13a25cdc3b909cd2e6611681ae93f7155c28689fa972f0c6418e887e972b12e44ae8601081d2e4e01281b09723098409e825c971f18fc3484b8d883209825c5c65d05c61a8a5c4c4810cd92bce5798406970f0ba412e4ac39586104a5c2c23d012a091a2a0c50d119a1b3c2e086fd034a1502161c2c30b861a4a5c1c3970bf92e0623a84e496ff0a54129493d834224f25bec36316f70e5c19a4b798542094a5bbc2e304b92dd6167825c96e70b3c1834b7185b6174c3514b6f8556093a5b6c3b307621a825b5c57f03dd2da601181b496cf00840da4b65826e02f25b1c1c9030d019e0d780670361024604d80910eed2d7e31f8a108f271e4c1c04aaf867212e429d85ff0d212ab635d88d69503189c54049b9825e26e24cfc6370ace267a53cc20f030d27ce32d8633155d228e04d86c88e0b169c382488b8d6a0b6418346b78c5a0aac45243f18c82164c334426387e21814291424588d212d427240e9831206b204bc63904c1009e13487d504d61dac45187e90d6e1f8c01384750fbe189423c846908c603a404b8245048e181c29285270b220c5c13187a5054e1a1c30e89f28e9f10244f8840084c70c5c2c888a30fd2189413487d50e9e1f5c3ed859513d61aec3a3867f063a18743ec84370801091613487d51146098c3f440978d6e1f8c23a87df08f211a423188a30fd209a43ea874f0fae1f6c0418089012e091435d888b1207143c43f40e98ab615543ec80e90fcd222e31285250a4e164418b867f0c3a1022131c18b0f4a1aec4454223846a088c516826281d3159c0118a790365009e135876b004e1c6c13487d50d6e1f8c01388a30fd203a40a184e5096229bc3588651135d03a613487d5004e08dc07444f58106091a074c2690faa228c3f486bb0615009e13487d50d6e1f8c135876b0fba1d3c3eb82bb145a0b6411a8173003e1fac48187e114de2574272868909c618043248147076a104435480b1004e034c041824701fe063c03d84f501d1240e05c80d301b2020c218842b0fb227643ef48a384d21f5411b82690faa1adc3f1847b0cd618f431f87eb0d6a1d1416c863502861a9425888a28d6f09a43ea826b0ed62d7c35b87e88e1f008c48146b782ee29e435b87eb0c7e1f7435f830b0e1e2ab25b0c31b090214da5afc2690faa09ac3b580f90486147c5b086bd02ee1f7453c86b7061628b416b8b5e96c309ac3b5842f0872) (ReplayFast.packedGroup 6 0x30f4621c2690f9e1f0459987c898832d4c57f843b187a2abe6188aaf187f028c22c8c3b92ae30ea557caaf184d2a165428c3d89721bba542ca85187a1a5416087d916661f8261ec6010c9610443f04b95886e3092557c269058b1d343df87c30f821e1c3e483390ab2054455785c10b862e54259814f070a0b1261dc05105c2096a612c2690f8d116600f816701a50bce1798c25086230e425c84590162261261ccbc510a530de5e287d088b310c422c80230ade06c447f8193173530d60ad8ba885e730941798c33816e30b60118c298ade2a2e41581b288b3096c4ab82e115150bce612843116a602fc61686ef184e11641798c290ddd11661e784b9185205240ab81510f1a1d2c3c884110d2a1a5c2e18458985312e42728475185130b66128431185a30c61348c2f8f7629cc3e44c2d984a255c14e82d3151530ae176820b036530a61348786984f09a43e74c2587ca308c21d4a858fce192c5424c2381722bfa467c62d119d0a6e32b829a98431e545af8848961f1e7419c878e8ddf09a43e44459961e116439886ef163d307e2d98a6493a716b44e94c1b842215425cdcc1d183624944278a730fc9228e23a88a294871fdc25c863913aa1804521826093ab18e44ea895c829f053c5cd4145828a0534367400f801e004c522875898331e5c5398788872b0e5460c4c1d90a629cc3f44c1b8f5e29cc3d241178636045c4ec4c19865e2b4235bc6270d6d305e32b8680982b12e4609cbc511821e7a5a9c63904c22e445a944ab97b212ac3484c118c5a2bca607c51b032a2f424afc0a712bd30361a780570019302e2b2854a9813062c3d84c078cb2196c1c04afb8d5a2bea602c6bd0fe524de05b89369807088c0d94c01803e1f125ffc01f01b12ff60b9816100a12fee3ba830a928702e44a14b3b8aca2cea5f5c65b09a21a825e1c01f00a12ea60b3805085370a6c3404b53819a2cbe4158872962f1294597406f8be601bc2fa4afb947616b4568834106aa287a578c0510f5629da577c04702fd2b3625886a695471eac12e4a8b92420142388c7650ece00cc3b545518aa21c442a4490d8aca243253fc6b10ca21c7253dc2a9113d296620283570811294e3568682949312841c043bb8776138a516c32d0701289628b8620943f173c2b185f293db158c51249c58b4a2a8a4dcc6ad1359135e3d586a50d46135c4c8c5d300a125be1a1841a92db08dc183471d8e3a24524a0c85713c62162499c4a1135524362e7854a90e31cd4192458d8b1a061a024c04910e1241e024896c8067012401948c980922bea44bc049112d1ba602486e8915301244dc42238092088a452c0491751227e0248a7a9103012458b483f8092287a41dc04916a520ce0248a52905f012452c482b80922432413c04915151fce0248a7e8443012411047dd809225ba1c0c04907011f160248a2c8aeb01242ba47ab8092292216ec04905b91bce02486f28eeb0124483475580922202395c04911511be6024889e8953012439542d180920b42028c04900a10ece0cb89c487630a7446443af95e210021d6c06900de06ca1c2c4e5070a139a001c0030df206421d1c0c503590df619c840e86f718b4452437584ba2bbc12d430382d20c1215ac4b91309013e050840a809b02c420a404987460eb41d980490bee01343ba826d009d046e3168932809f08dc3f9404d809a20ec1d983ad074601242f985f7009e1afc35987f3107e046c21a843907660eb41d185f706ea08b43d582690f8a249441981a1065e14c208dc83b107e18fc3f984df06f60df41ba82690f8a0ad43c9811b060602944568826860723bc0d380c912e2095208dc11b0c5a029412a81a701b50ad60b580a101b6069c1278255052a18443068bd0809f01341d983ad074601242f985f7105e0ec41d9804f06061b0425483af045a0ad21d7c30310762f0c11687ab056e02840ca82550c5618b441988270b361682027c83b178620bc02787c510d618b45668826809f08dc13487f2809b0ecc1d683a3009217cc2fb86bb0d5a1ae43f9804d04d22faa026c82f042a20fc3f9837b06fa0dd413487c5052e0abc3ee87930582054417a40498746013c026837d075a0ecc1d782ef009220ec3aa86b90bf209a43e2822d035220ac3138251052e0bb40e7825d106f185c0c3482b8c6a264240ac19912811d5641b83af009220ec13487c5105e0dec1be837504da1dd42b788151432020c05080a50f26277c41346b7852e094a024c3af009209a43e240498d6e20bc1bd804906fa0dd42b5856f106620543aa883f105624943d5819d13da2fec3c98b61104e02945f14bfb833a01240508be3804a06b24f6c37b06fa0dd41278255055618b43c98b61104d1d561d1804f06fa0eb41d883b30d6612a42fc8755035208b430d89ec8d6f2f8c35b4bf982ae1b4a35bc83f0ad61adc4194bf788e62fd618d85368d6f0dec1be83b106ea0ecc5e184a90fba284c334866b0f26166c23987ab0d6e209a5f1c4df075e199417783a3075a0ecc34586c1105617e241bc56b106520ae2b5822d17ea20ca1d7c3a3075a0ecc3f9856b0aca15bc11b8833106e20542fc86b50d7e1aec41f882f10760ebc3e28bf717f2209c239831b13b2245c0418189049d0ebe1d7837b06fa0dd41358775124a28f43d5847b08e61e4c41382a515c62f8c4154bf992fa)) (q (ReplayFast.packedGroup 6 0x20c37246e7820a0734063885d058a1e8423a8c2310aa0f3c373808307dd1b9e08281cd0fa6031c0ca885d058a1e8406d8b5504aa05fc313862b00d621a443181b516c215bc41142c58fa602fc07c896b184621a442a8473058a007c011882300e6027e480886680e70f3c19c8413081e0fbc1f6812b00e6001c58f809f0dce1bb2162c0a113a9073638f8105820a24a40e687f9148607343fc80c70ffa0b1401187ef0686311c3fb863b107d0b1606381cd0ffa1fe461183450fee12e462282c50fdd073608281cd003e24a446089018c72241c60748c1839a0414460863b0c1a008c00a890112fe31244c28aaf108e06544358255166602844958c14930b210440c819504aa020c05089df0f2d2406306861700462a12460c0c7039a008c1a1883f002a041448088c112ff2164421881b109a215c2aa833906360d3a460c023003e25fc25c88c1108e311440b48c184ba0aec4608907149e1f9a460c4b9188a23044c28b9b0f1d25fe13080c517363072480c1a10c5609f412841cd820a24a44bf81cc85e7171c47b41cd839a031c6118345058b240462741cd818e0414162860d0c76073442c8843103621340ca83cf0672095412880a10f322b3c209885b01620a5c17980d8930b0284460878e839b183430b81cd09722a14557885f108e261440f4aaf988e12e440b8a7311821f645bf8b0e950b06842b588aa839b18ec0ca81cd109e15ac5dc48bd917a2912162c2c50209073642885550a1a073213ec25d0a2e2f4413e8186942b20ac05b8260930b0c6c4c288f301622eea162c261016e0b124eacb55058b20ac44841cd9082206418d8527031207343cb89df1826020c50a41cd81422e6a082c10515fd043e13487f8820b0b140828a430ffe043c5af878a821f1ff461187f709722e5462280b7185a1fba082c10514a218e413080b113aa1bba082c2c5020a09a43c38b5f0fa104161628c23018e30cc30686191752028c202840708c61244082802315e628b408780b1150a065c0e6410f955e12e460c41058c321834051840501ae2d5406d80b104b2043c082891d186d2ea61628c231752007c0118c31187202c461d4ba9858a308c61784b9175202c413489850f8d30e661784b918852ea66118c33018e035c06c810b175230c2619c2c51846031c6198261016202dc61c801f004601444438a849873098405b80b10146036c0b38051110e30de6168a84986709a461b87c6985f30e442042c5858a30bc521ca51148530be06387fd18461fdc25c8c450fde30cc01180d904b604cc6164b95897231145ca87ee9413189450442c5985e0b124eac4b9082218044ea4c2f94a2306e31c8b9104ba25fc00f80510a36306a4bfc63917222cba162c97f189a18ec1a280c7185e12e41348787058a05440118c50985f313431d86ee86cb008c195856d06c92c3e5878c4092ff3134625863b04d230bc0118615053a25fc6144c4b8c76312a504c0a31411314e4c284150672205a5d4c61512fe03644ab8ba898a3139c1da856f06cd31365c08c4c987b15bc61e4b8180462e0413042f385e6096a627c56f11ed31360638343107e312e13487cf0f82311c3e442c589720b143e7490180462402624c84f10be2074623c4b9188b0ce4620c04d188130fe1e6840e987b0f1c1b3483f817220fa499c48f1265308614987b6982703e44298b5f0f2d2a6e313829704a1295632b86250c41283625a8a9a818f031c5a98c2310aa219c42e8c210fa630f421b884b079e283404180a114aa1e82506c0c718421f4c5a98867184630f40118a0d016e06546094a0d818e30843e98a0d04c130f642a885d107a2044411843b0ab20ce431680a504aa06240ce81a10f72218c28684b313f614ec29388d9040a0c642ca872118571ce42e24c21818e1c7a5c0c0b718512bbe0c986f303590bce0998aef05d9031e1798b81017202dc06380cd032a0954316843b182715bc41581b497030bcc61e891b8046246a179c2f315ff1fe413487ca92ab20ac0d642f385e6255457f80b10172031c3fb84b9187e29bc3fa4aff92aa2d4c3fe82f318461fdc25c8aff086e1fd41e78b810106028452a878a970310dc3fa80230972034c0a18c1317021e2a609c023189215bc6094aff988a1fda4aac2f312aa02c405c80c715fe10dc5cd8c1d056a06543ca825516be236a60ec841032a1e5c12a84750c4e30625cdc96b032a0954127862b052a0aac5cd4aff887629be316888c92ab0bcc6238023086e2d4c57f834512aa12e44208c1d14de15bc609879702a211d4160864b0d260bd427485bf042a0ed40da85f706c606845bd4c1d886e2104624879708ea2f9460cca3d10a5255621b895498270284069815b1856096a4aacc1312aa312c60c8a7311821f7a4aac96b183a25545154c1398922f946098c20989721044608796989325c45bf4c4785e630f657f892908752cce42887b510be29cc49287e7052e2192179c2f3166612e461187f696670bcc5a987fd187a02c405c87f7187e1fd421b8b330fdd30fe4c287f6987b0bcc3de8b530ffa30f43c58aff0fee30fc3fa8437188b1fbc19c8c41881e18044aa8694987f228c3fb4c3d85e630f43fa842b187e1fdc3ea8955149d30f617983e515fe1fdc21d8b9592aa008c5278a2b0faa1ffc14e856f05a62a2a179c2f316a62e5462080b10172) (ReplayFast.packedGroup 6 0x1efc3a683610e4e0f941a38559067231142a082c30d26170403987d10a661f3418d89e307da0e240a2407384d2003c3e783610ab2121431d86ef0672150434985c10586311430686170f7e1d34456807308fa051418d87cd0ad60412242c00f04d208cc24287c1138e008c393843914a91216134800f0f9e08cc24289c70ddd14ce30a860d0d7224d429945418bfe1a3462045338c461ae42b585ad0eaa14b2242c3391179051602b83ea820b0c5c299400f84660d8400781051846306c3938c23103e0d1402d410587ca0d1c515834718460d040a281050c72146c47a41058ebe20d4406885f10a2219418d855b0c4e25ac082879c828b308c31f81450c72146c5258550828b18fc42f88ad0f3a249452e87b4820b0f3c47983ed01060264045847f08da09544818104801f08cc1b0872707ca14e42a0800f028a18ac61181a1068a09544578439004615b417941458e4e14e46118345090a192c0a2805b0c4e2e8c3ec41458a72308c0a244858a721c9c1a2848512d624ac02d88030ea6207440c878f0f520f3c34982c30d2a17040a683eb08fe0c7c1f6414d829a2a12242c539028b0d14410805b8872008c47440558c2e163a007c54104660d842ac8c23001e05140d0862b04aa020c5f283cf188a0ce425f84c1182a1cc454886970e4e137c34982c30b822334242814d05ea016c02a835097cb068442989718a2e2baa0a2c559028a0f3c6228339082602c44b88be5182b17fc346c68d0a752f9626084bf0e4e137c34982c30b820f3c0ca8255010612141e7808313b61cc4430875d125605343d98a8584320bd20a2c00f0d2e214c5f2884f100e25ac49587e10a1a0c6c48b89e30f2e1ebc3258ac7031a076c1618889028a0bd22a0c2330a822a140d0862b04aa171c457c51f11be22ba542c63f0a721c9c4568c1508722a1260ac81d0f1e249452e87a8950b008c6118a55868a23a62b788e88a830f941a38541145718ac28b8a848a8314e41a383430c7e090c11983610e4e156434b8a2b0d260b0c45684b10b823054007854102d6028452a83cf0672104c03980b108fa034c00a834f06a20c3c18d83eb176e086402c82f494ab213c18d8917124a062452a87ae8a831e6c3c687970636278c19c84bf0982166402b8540982b10bc5384bb78f361ecc52ec19d14a9260e18883150a7511461e7837c846709a43b482330efe18e45c882610aca297405e423384661e0413487690e4e1ae4228877d034225562d6875515d5114639382690ed208cc1b087810c4e24ac3b389550ee20f0c2b786b91242260c30a84510b2217cc34085bf052e1a4c325876a88a3155428682690ed21e0449587670c4e1dcc3b7874906c214942918189031a0c7c5dc825104aa192c56382af01061a4c444876508a217044f5498384ba2e444158051042217ea4aac31b122e278c0c481d7177209544c08083130508ce134876904661dfc31c8b910aca20ac0d781a1033a1df44928766846709a43b4836112aa1844306860f0c561df460a8bb70d160bbc18d89e3122e24942c881890ece08cc5b08764846708cc5e84c1592aa281630688ca92ab0bbc5028954976f1dc42b78a5d8c762e444158b9e940b18ec31f868b0cd612043b2819504a20aac3b3827d1821255631f872712aa1dc42b783c3140a1df40d082510cd612043b282950556145c46481af030e168c1f34a058c7e1a4c33489250b7e16445db876692ab1de431f876f0e9231142ac83390d260b0c33586690b8211f42c883eb00ae0c5c18d877d032a29721b0ca0517f209a415d871b04ba18e41a2825b01621bbc39387cf182a1f0421c802312aa06241e1836706c215b418b89170f992556011825b016e255260acc450ab20ce43478b0c982709a43dd4bf984d21da2502c19517f20b0415d8c150576304c5024c158ed61e0414b8a0297f3065415d8bf9140a0aec609c25b016e03144aa4bf98c7e2fe4160876b18260a54456876498270aec50181a1182324943be4bf985820aec5fc8bbb18221fa415687a498230a5c6104bf985822fe460882c10576304c3d2819d140a096c05b80c515dd304e31f8293052a22b43c24c118ed60a4c3b34bf985762eee0ca8a0394060942393c7270d160bbc04f897584da1dea464c19b12e907e61f280aa8093044c2498049119207140fc4bb997522a6c136876a975309b43c047278d160bbc1f28726959716c42fe47278e4e09b404f8aca97370a541274b95873a22625bfcb9112a92dbe07c80aa8e4f09b404f8b330ed22864313886b055e02aa1ddc6d313761c9c1dd4b33813e2c3e134851092e7080c29e44a9894e124c4d54233895208cc4b946e78cae0a743734395935a0e545684b09805203ea57fc5a507012b2e5e28780955f192425a869494ab02845b74a438c4a0f7c5844a1b84aa0684608493d8aca24f24fcc331162124f6289893c93ab15544fc49858ab6045a046c08d15951a5e1d583a90d2d25fe48b87fc81eb0a0c07a82869203146c52a48c1891e28b241fc14305e91bb615889d681eb04e407a46e78d06258434084930dcb1694552435d891e2922162c14917f104160c48526813f041404f89290e3e1f4a04fc105013e212a0e6c35d0685031e5de8862813f041442e80c7039a1f4c16287a108ea1b9c00f80231436208c04f8c2310aa0f3c19c83ef148a)))) (q (q (ReplayFast.packedGroup 6 0x2ecc1eb83d515ca2e5c5ac4a0b8c1a282a2ebc6590bad326e28e8585030d326630e8c9788121d0c1984753879a1d4a64ac6a3041e163a5c5c5cf1715105e20b83409927171429e44a98f1616942544c91852a1e2a647c6410b26199a642c63715e9319e09a8c66982f12e420a4c1380321dda5d6c2c904ee049c34a49458522305a1bdc2af06f51cce337847713d50ae631a825d12421eaa144cc850e6606543de8197032625141448511014610d415c82b30cae125c35c856f0cfe0ebc1ef89c4851306540c181810326321439982890eda06544acc26b0f7925160ca81830302064c6428733128a137c3de826b0eda0a26051809f056619744ac863505c60a224a2c195032e060c0c98c850e6606243fc8c8d01460ae41598657092e10d43fd86b90cfe164446c87fd128a0ebc30c83dd175925160118c131289323628887bc990b189439981950f7a064c15c80a30a211cce64286250c521fec0ca87bd010606240c981810f4e1ccc6458800990b321440081950f7a020c0c481810e671ccc4c587d4990b065c3fd81950f7a1a2c288809f03261e9c6428c8b924a1ffa100c2c704ea08043494c898cae1a0a643c37706fe16f2642c6b9092e1a1434186551389224e263848b11252b2e2b58aca809b18d40268264933b18d42b2899c9907166c4e14c8187e22ce43d94b378cd619bc3228b3698ff04c405e497f92fe1fea63ec9170fc92c2e32c8b0a98f7196c2304c79834215ac0da46f9846e1d145a686f898ef05d45fe809e98eb0ce42ac853e98e70e1c291473f87561cfc2e24c7186220c4c2094b778c6a2dda02ec01b00b9087e033821f035d14b6516852c98df1ab449849b98ca226e2636c59b1763062c5d84ae1884e2b820c7c18f1111135644c803100a103b626a80ec950b132c5424c6b905617e2634c45d09b9319e22d84dc92df10fc4b74c658b662bfa631c8650c4e1f3a555c85f0c561f3a047c08f15561f42542c6130c1a2a12630c3c71331264631a87ab13212a16542842486b710941ad8342846716cc1194a85950a107a62fc083111924ee2ad831b17ba24ec1f94c5d835601c262dc0930d91316635686ec98af118c57e4c558b66129c4984c5187a20fba626c3a918910f8e41483e28d3b1a74625c6f30bf131261d38c43962620a24c8c6b30d4a1a8c267899097d7055454948d188be23425eac62b11550f8e40387591199061632e8bd505060f8c0c28620978322b43008bc08f27166433746978c5622522f3ca890c7e20e21b0c5a50f2504e609c826485e7062448b42c3832e14ba007c00f05861e54179896b18490bce00782c30f2a1ddc17987ad14ba3092179c00f18850b0e007877706c230e42f388450eae209434582ef04d21f1c4958c230c4e1eb4420886b052e1f7c32586e7108e0d14179881717d61a54161814d0dfa1a5a2f3c8451092310c2f387ac923315bc48c45e78c7e201441282690f8e308c1168693131a0fc459485bf0b22166450785e7078615bc2fb45e78e021a4c2df8841033a205c1a085e717d6211a2f3c5e71675310e4248c41924a211248dc91b102d30f63298380957311ac55c4be597ca1a1261dc9e303b62ef21b0c36118731a2c177809f0e4e1dda48cc0231231302e3b5871b0fc12956492884886c30aec1b08777108a1c6c5348841108e14342aa8a55102e0ce46058c44986f09242994c338cae0a5c3434c318ade0d8a617c569119130b60ce856f173130862b78b9e9363065c4d84c1d8802306e19383808d13192c07084bd0d1209da4b8c1a112e11ade14b86b707fa1a0a60cc65306b9275e15689d6982b15ac5c945978b3e165c50748d5817a096a296c5af0a59046e14a811a8a5f145429741f5915e0cc41cb81f48adb15b446a4c1382c630a2607c0b7178523fe01188fe94ab10e4011871b14d22952605c68f0a75300e457811897d727ec16181a497cb16cc4a54bcf80462bca4f4c62d13d12f360ca8388979315642aa881c974716445b3c56b11910bce21c856f05e5004e00980110a7d2d662cc85229523214c05c8780950b10b41a1408f8c46189c3e6400b811e002a13ec19704f90bce01182f294a718e460149978ab6265a528c6351545250e31d894294370e3c1c8868487772acc1dd400b863a002a179c92905e5240e3168a1a875f18941d74315862a240a373c639181d135e31a84d68bcf15942f34049856201221d8c3b10dcd292e31c8222927b188c49e4a2b804230f24e9c62313a520561498814938f194452949a182e62f22464c62b119125563198bea926b18e44d048f5853e2fca474c5b5179922f62d68bce915f0e64198480392561da23aac0bb00a1087e10f8050853716d414d475394520982398c5b307011cae32986550f251a5e26086ce8d1b0c3c18a85228a8317ec2fe85a503dd0066136800e801700ac0c68019001514ce5c883898ade0e22242c56f10562d9c0284389905606ba119c49b0cfd05160b580a101b501ce35c895480b715bc5ac400f86c21c9c119800f04d2016c03987c10872159c01181b3028a02dc0118a8a828b096c2ba80d880e729445a983470c7209a439386ef068215843e689db010601cc3258c13110e241c3958105803e036a039c6930b7e302a02dc00f04d208cc39384850c760d14039805b0f8101ce00784850c761bbc1e782690f9e) (q (ReplayFast.packedGroup 6 0x146c03946318c6201ca31bc63700e515962b280728c7318e403945638ac601ca2a5c54b00e515262a480728a9b153403945cf8b9e01ca2a2c54500e5144e2898072868b14e41a241ef8a7207ba1a1c5390685198e43980728abb157403943918c4e21f20a2c62712f104a630a860d0d7623ea039c073072204a442c86630ffa1be435e814514f602ba10ec77505ee1cf2039c6f9025221643da848b0cc61ff435e8073043a05dc06a80db0fce141c05c80b70e1213723f3c12910b2198c3fe86f90d7a01cc10e817701aa036c05b80690f8a2fea3dac0730252216433187b48f9f0e042f6c5a50cfd0e4609488590cc61ff437c821d092e17b433187fd0df21894039812910b208740bb849711c21af43e784010c3a0f7c33f839115fd1f3e09488590cc61ff410e80730df2125c0bb88e10d7a0e3412689ad06611be610e812910b2198c3fe81770d7e1be403989a7079208dc5ac46f9825221643e78847091201cc33187fd0252216410e81770d7e08dc18586f905ae308c3e284dd10a11f3e4328663028a1f3c0868073025221643dac21d0ffa1ed44d386bf079204a442c821d0cc61ff40bb8b588f6b198c11b87fc8f3b08a418640738f3a05143e786630ffa04a442c821d086a211c0bb807310ca2af43da818b13211e760a287cf0cc61ff40948859043a10d4423817700e6219455e87b50f3a320c4c8479d8252216410e8439103e198c3fe85530ab6217c11dc237139501ce0948859043a05143e78435108e198c3fe81770d7a08ec3f3823d14f61e7404d82470252216410e81450f9e198c3fe8177180a1ed40c4818b00e6217a11dc291037208ec18448678cba1a94468828490a305d44ca4835842207ba406c56b035d1dfe3e2825c8d6318d432882d90d621a923afc3fb07fe036a2d5c2a70b551d0619180070012091a065cbfd0196242a1b2c43706c91c2631a801f1545063e0c789ea845f0c34184822f05a112ae358891486070b3c1ba89c0847708ec16842cb85522c82094c129043b1dfc0a2826b0f9d077e1e380470ade17ec5b58c608253198c3fe812905b2219c16787e70c9605143e7823d0f8a014c15d88350ebe09d41008bad13261a4a0a3c7c5003e2372094c6630ffa051c43381290cc6295c3fe41478d6a26fc52841299322207c2ad83030f3a198c3fe8237106a20343af8c2310a212e40a781df0fce04a431f88650d760a445b941298972053c4ae8adb17b20b2c0a3812909ce21bc1c28c1709560d244c341df828a1f3c4c886630ffa20d43af823d1426192c257820110ca2b6c36980430d7628743a087090f6a130c10e818b0ae606ec0ef43038cc61ff411b899102d20a3c3a287e710ce192c18182bb12ba308c428430386060aa41528865124a1ed24c8c6630ffa25bc42f428f851e0b3c181496f846e225e2b589ca88570f74215840490eb08f413d4663828a309a321c1a10a61163632184670ccd093632a8c3c846711d44fb4145828a08cc3f3828b059e2eea119c233028a2194151824318c621aa119c645046606740d087b51246217a119c64504661e740f388470c5a0932119c233028a0a840278a0504a109360a28b1b0f6a19a42cd859116ce217a119c63b04ba090c2c68c630466211c0a282cf0fce0654126840b03ce1e72126c1450486163463182d910ce0b3c3f386450576198c553824c8cc708cc6118b6e849b1634126814505ae1dd40ca87c50c2608cc611863b0f3a227c0d680210d7e25ba2c6c233108e05142c6825316f20a8c3ce88650902299c16c8b0a8b1b308c119814501561166150886a8467051431684590fce08cc471886488b318ec5ba8144846708cc2138859028a2fc4509879c846718ec4be826114de05145f8879d07ba18b431d828b054609243f3886504662c445098859112e0cb628e858d0c4108ce0a282a310ca0a2c3f38645053e1ed45f8879d0c7608cc193832d0686217c492886715c2284442c42338c760514119887510cd08ce0a282a3051629bc12480bb0c5a08cc1c4833084671a2c1ee863b0a2e0cac3108343116611742c68662828b1ff422c8859195209b43bf8233028a02e454241458ffa090c1198c631556329c423826d0efe116442c8851079e051421c881f0ab60c6c1f684810f3a29743da88938b362d120a2cca7108e1ff4121823318c62aac136877f1952116442c8a51003e224c0a2881f16c21e72449c345145508ce3fe826d0efe32a422c885918be1abc328823313220f24022817511260e042d285cb18d5317e3fe826d0efe317c050888c98bf1ff44328ca7108e09b43bf8ca90f3a120465782e30e36214462f86c8995f21ac15b87fd04da1dfc6548cad94a232ae022801f15dd32a643387fd194e00644234ca38b220c5c29444598ffa137c22c868b013e328a22cc45910cd30d60ca8b7e924f189c49344598ffa328c26f8ca90f3a254c0508b4d14a2065461a8045003e116406d80b9071210ea654c1950ffa054431a825d194a0aec10a82f4994f18b43fe819504aa0294651468994a2007c11c889085930b243444ca588922942651c26d0efd2c2e51e88668acf18c4585445f8046159c0d840f788be03da650c3990669327e11e864b0c15260617c825901a906e6186830702e60b42070c64b04ee260407080e3037132761c783ca96b31f1418543d58c16) (ReplayFast.packedGroup 6 0x2ca41f8848313d620cc2868c23176621343a383d49067289c33147e3800208a438787b18ef603e4000826b04da1f2c3fc819d053e0a3a3a0c229053e0c1a2cfc29f12f907c62a985550ab6217c40d4109854a20cc08481f088d715bc5b4407d88321182000c07d0ef6000413687f8815718e45ba400180021f2c378846b0156000446187ca88d700043e5819510ae043c3d8859b08d6210c5a4856f11f6206a055c46b00021f2c150807d0156167c00087cb021e1ec43a0862b10ae166c235884311f6236440d81890ade2d223a0c001111a1f2a235c46b021e1ec42cd88570b2200045b387ca8b3f000437887ca88d711ac2cf885c8de306542b28b488b3f2634087446b80021f2c3168195111a08dc0d68b490ade033c3a243998a3624f2191c5ff0a490a3e12782510c5a02aa082c173020901f603e809f00021a243e540b5803e30d203ec10f00fa191431f87e316ee217203ec0010f9602d4446810f00fa1e6400087cb014a22b442140b58f62043c03e879900021f2c316862b10861f3c42b407d80021f2c0ca804e80f71f1412d40018f62043c487885d0002249442b40018f620e64487885d013e262448887b10732243c00085691342027a000c51f10ba027c4c4809700020b5c4c4825a8003217404f8989021e18fc1a1800112862b8c3f188430cd608f423e846b175a080459c8ab7121627b2000c81b021e18fc05f882d10121d6c42683390cd6311425f84c10eea26342cb86f1000229142408b1f016a1e6403e807b051e091c3f181d704f5000625f8559167226342cf89eb0e2a165c37886db09820ce43a080b500020c8c606474186722c3420985c30c121d041f54989821e20b4404875b016202dc05c884d1312249442b89f71036156419c8c45097e2c342098a450b82170c4c686090b3e27ac1f587150e831d0402b49f78ad226863ba89ca931302e44c4856310bf008c42f4989821e0d04492856110ad25d64ba8981921a2344011834092eb02e404b490f84d229043fc47e792421f9a161c56b0585229e4f98a2c90b72dc402847cf89022f5a2d4ca4d02c305843ba41cb8b9e1a82087c10f0f96065408787cb10b616a405f81cb0ff2189c12a80a5187221743afc6350e9f285465246758aca152a2d4c1cb12ea1fe20e5c85b021e24243e5410f90b6043c13487f91496072c32a848f04d61dec2d488570f62062c24786550c4a1aec33f859111b217362b28a3a8b531fe435d89ac87eb262435241cb83960e66135877a86cb18941ae8c1c8397292c134885b021e1ec43fc83f503960e045168399071a215c0c58317122e0d921fdc2370bf10d9648787e702e61aa20e5c7f907f20fd43fc87cf0d760ffc1fd83f70b52194c312868106ca2f3c2e6875f03962ff21b2c3f707f60ffc61183450a2a0d943108981137e32743a745cd87ee0fec1ff8bcf0ebe2ff417c83010b9a084a2d4c6250b5215fc2c286750cfa2f3c4b28b5517fa1dd416a82128f9f194c1bc87f90c4a1f3a3a7c9bf046e229c4d085f887eb1fe43a783f514d90fe62b283f89343173402843f98d7608dc2d285c90be90fd654280cb07ea27dc1fc43f587fa0fd41ae86250f8a268412c88d2950b0fd41ae8625080e14743108a8505aa1f1412c8bfd17fd2a1612d80b701861dd41fcc3050cf20c2a1fac61907ea0fe454280db003e1dfa542c61917fa0b5412e4a6d8ff21d3c3128a6d0f9f1aec3e74a6d8ff21d3c3128a208447097411182d50f8a06cc5fe805f00d21aa2534cbfd01b1288635d8a208e9f189430e86150ca60d743a74a4b84d21fe442d8a4b021d299e28d8a538c721882525c2a70c4a1aec2da89fd18321a024e0c6ad136319440a3c631028d22a619f8864828f173c2b288a8821f051c08748a98d4601bc3d5414784d6051a393c65705220b3c14189c112ca2dcc10488a8828f1c9c42d877b108608dc0a389bf114e0c2c42c825b00a2032447e81ad0ad615bc0c48857177a206a0a3c237149a292c3f1823d05961e6404d81470ad626c442b4a4d92ca0c1c16a8bfc94970a440dc4a3b90be289e60088588e4f216c39386bb0ff1287e17e89f78e7a1dd2393c84310b61c9c4e449ed80a601424d8c2a71812091a3dac7b5149a09724d3c08d013a0c524cfc0a50855267611a86a881eb070c01980f4932b11cc337499388f619ba4c8c3391819048625e812109c925fe14b8c88878f15bc1e38b3c8a9b159431c854c809b2b34026497985460c3216dc5d305b61a9a41ac4810136091c301866c8a7314e441a41df8a72077a039c9b100e525765c580729283321403945678ace01ca22fc45f00e524f64ce8072926b14e44bf435b8a720d6a486c90d00e5150629c85408ac315840394901920201ca1cac39500e524be49e8072922b2d4c03941cd8a720732373c6e700e5243e525807291f714e44a048e1967601ca468cb2f00e521f650f807290e727b4039486f95f601ca432c93500e5217e5298072812f025c03945518aa201ca42cca6900e50ece1d9807290a3267c039420d8a72083239bc73700e520ee41d80728a3314640394847925e01ca417cad100e5207e51380728ffb28ec03945478a8e01ca3f3c82f00e51ed655d80728e13243c03946f994da01ca2afc55f00e50cfe19f80728ba3174403945d58baa01ca2e4c5c900e5150e2a180728a37))) (q (q (ReplayFast.packedGroup 6 0xca441883c30bce20f4267819f10561be2194c3e30652158440943298c5210cc1958569134620b41c0849511ce0ca2416c45308b610022b0c56b0e321f0c0d08347170e02945c943e38ac21ba41f18629105a1c643e1884d07020f7c244850309fe1014067856b18f217bc464484d83362134399485f834214ba426c635158120b61f186290ac21ba41e1832b0ad213fc4d1881f89120e022f3c19b0bcd0f8e1f188310c8715540cfc50d033d0f8e0cd85610dd20f8c2b183c309fe0004244838112b617242ba86a70e650f8e40988310ac21c643e1862d03361ba41b7836d06d6010401f803d0c860f8c31b89f909120e0456087338bce20f2374c3bf092a13fa321c5610ab6071a2f6c3c905b9071e38c87c30c5a066c1d483a7074a103c2f3834d079a071c41e45618336109c219882910260d042b08831045708ac2f3890d107908ae2ad822a8ac3207c2b041c7862e100424a84890ace0e02036c50300da13fa0cdc82d0fe221343218a8f0336125c42f81c7107a107631984cb1581066e426882d0fe2190c20e84cb107a071c4268643083a13145478733033607c43e1862707ba2c4418b836510261564374436586ca1e642f6441d909a2a3c399882d0c86066c0f887c30c4e140c27f806d07860d0c20e813110ce0f744af8405014a05ea433c84d151e1ccc27f83c31026066c41687f106de0db41b58041007e00f4412823b0eba071c5764733905a1fc44268643085e1cca42fc84d10bb126c419484d833607c43e1884d12121fc2426c19b03e21f0c3138a9302a22132321c19b03e21f0c1b7836d06d6010401f803d189a209442e85530ab21554409875d065616b4321485d905208ac0cd484d92d21e4240fc55904570ea41d3822a8fb70f0c2fe419b8e321f0c3ed883d0d5a194431885cf0d4221341b7803d008200fc1b5836d055e2afc15187f10336132c0a88a928337066c40987190f861f6c41e86ad0ca218c42e786a1103e21743b9862710de20c42ad885f104a029443383cd0c0a23ec18b85230b2219fc5e584d9092d23ee2ec840709b210d2433c2291051217e1d383a51649217638c87c3109a0a8c13687f0909b1f6c41e86510e321f0c313885d10be2584340884d0d05217e3ed86ad107921763ed883d0d5a0dbc01e804106d60db401f819b10262094205875d0fb620f4328839488170e9c1d2840a909b123c57f47db9512180432587db109a066c409855b06de0db41b58041007e00f41d483a7074a0d34207831b07c6209431b83dd1201215e3e28306909b0dbc1b6836b008200fc01e875d0e3224bc3e1419b8336211e38c87c2833718e42b18847115220a4426882d0fe2189c0cd88251086215c494877290af0ea41d38beb092e30fc202484d915220a4423819b104a189c41687f107520e9c05287730a362fac3cc8c3f0c41066e41687f107ca09b400785130336274a423c3991079210e21b843317d61dca416c3a9105a0e9438c87c30c4e0a8c35d88430d06118c271484387520e9432986550702315c271482d8d761c643e182a30c4e20b442186550702126c57e48438d062584419c48b070120b635d87190f860a8c313865317a5206e3cc880d892e1a0a404c43902ee14220c2c18510cd08063258200802300445a1452d86ee14b21b2c43306c91fe60b9899c8f971ab462a479988661e6216dc6b505b51b060238c76884715ac21145078d761f2a26fc4df0d8110ee26f843a887f137c21f417d89be05f20bfc4df02fd0f2e26f83ca89b7137c26d44d989be1362000c5070001140628080008a0b141400045038a06000227fc4ff00011426284800082eb05d4000417982f200020afc15f0001058e0b1800082cb059400044c5898a0002246c48d0001122e24580008913122400044f989f200020bbc177000113c62788000884f109c000442f885e0002216c42d000110e621c800089f713ec00044fd89fa00021e0c3c100010f261e4800089e713cc00043c5878a00021e1c3c3000113be277800089db13b400044cd899a0002267c4cf000113262648000898f131c00044cb899600021dfc3bf0001125624a8000893b1274000449b89360002359c6b30001126624c800082d705ac000416f82de000224fc49f000113ae27580008d7f1afc00044f789ee000221ac4350001125e24b80008d731ae400046af8d5e00020b8c17100011af635e8000886710cc00047e38b9226a23e5c6ad0d722cca2afc48f070101ce1d483a700e62094589855f105106e614886bb046e06e23d8c2e3108d1e6630e86530caa0d923bdc3410a951cce13687728e3307c413582690ee617343f846e9874e0e941a6440b8ab62c921eac473156508ee1d383a50aae2c92115c40f0c0a067a114c3a9074e103a0f8c2290a1a07c4418422983e220c42aa819e83e315ac134823b0fe1071e00c8824833f0e9c1d5853a831f0fc4399405d87720172087c18f038d04260c189f2813f18442a440018002043c3cc809f0ef609ac13687cb0ff20674155840b0452227c0d781090bd21ba204fc1f1021e1e64000809f03a22b4c0b483050e321f1204fc001045608a4528809e821f00041ea8229021e215c0cf880c8eb72ff44e8890a87ab1ec40f8c001195a027a087c7e310361ec40f880010452043c41688090eb6290442e863f159e210c2cf87cb0cd6) (ReplayFast.packedGroup 6 0x246a02ac20b041201542eb4063908a00cc3d680630b362494334884b0c8a2ddc3ef40638e421fd403188410c760d1c1a1884911b61c94425888509ae042415782970f2a0fd433f84630b8e19f45608aa5071e0e7413687770472065412a8a7101a21aa233ec4b1117e132a2e3c63b0916114c1f08455084a02e421f43f58c76171c33e84d107c20fd4230410984a21a0408485c68e4b1c8432187f48e43018c4208721109616a44228033124a1eb2390c96701761dd4445874505160a8c15087df10921e543228a11099605e416d88a480c7018c42280330f5a212c31a8339068e1554286875713f62ddc130825d0fbe02c415d87ab0a76314c2098053040a1824300827704ea049c0dd873e80c71c84031810784da1fd2031c721017e211401987ad188e249442482a312ca041c0314721908a00cc3d68777001e1fd402486f985462952367c18d063a149a211c7c502f22592072c0e301ca0ea2184c307061205943ba4063861205c45f740338066212446d82ad0d9e164437c403380c600cc147406380c61fd21c9c5d10b9e0bb2197c19d0aca2e62031c6cf0b22108c616819d045a07ec136872100c60e4c1e5832e8d9b08b44cc442385561e5436687df0c8a09b40ce872114220cbe3bb8919077e0f24528884b001e0cbc2114721845a1ddc565800f194a212a38cc4cb0835153e15688c680c307ec0f98061026704cc2a746cf8d9a1f7c367887b10911b3e15686cf0c4e1be634086850ca61954552822d17291b3e36785b510911bd629288d90a16294a367c6cd10f61f7a147c19d053e01241474033855600ca366c6cf0d9a1fd2372c42d09fd1b8615d88588d9f1b3c4258ae90c56190a369c98d10911b3e14986f48d9b0b3c3a046c582ca05e4028464384da003a2f3c0731359171e2d986e48b53212446d88e28b2f144c0d0862b0aba171c455436787860d9a2b3c3c9000113f61e484fd16b115861e485f88a9f083c02845458ade1f6a2a1c63309961a9226ac4cf0d3e20ac2fd44d38b4616bc552422f851a08bc183817905a1130e39d84c2895b126c1c0440f87be122443641cb8c62072a205c2a3049d0f8e00e871503e10f562638380831f011c0f785f8807b00f40c7410f807a043a1e2c03d134d038601e80e0878300f439243ab807a165a1d4c03d10fd0c5601e8314858b00f41624159807a05621d3c03d09590e6601e8b96871b00f451c4373807a2b921b7c03d14f90db601e88cc86d700f41b94359807a1b121abc03d0d99098e01e8720847700f4507422b807a1b4a114c03d0dc1010e01e804283e300f44f541c7807a1b3a0e2c03d0a9d067e02283c10a0a142421784dc833713342824199877e1422039c19700e5041e0bc87c481db0a8c12840738c362baa024c5a912c900ce440879c800701240508041000600cc2c88199055621ac307861311d61c1441381fb03e6041c0188113037e118426980508067028402082ab140a21aa001c0a100920104041807300661f543ff864503361fec07686e70fda1d44121800281db066c3fd80330faa19143f6875104860e64001c0ed0a1a23641318ac70012000a0cdc56b15a903b62a9855515aa1fea039c0a112560102024c0a100820f941368c130f060664039878100923162039c0730b220284136803310f61daa039c22d014209b40cc83e518261e0c15581f303f6273c0df81c502260e0460384d501da184c43b40418ece09b43d3403f88e622d201ec229074e0ea40cf88251886066c0e3822b10260d5c3f8836f007a01041b5836d007e067c412807304761d740f886730f850d5e039822b068609b43b9842f14e108ae216822b0c76308c3b9826d0fe21dfc1e2817900010cd60ca825d17221f143ba8021035901ce03988310456067c0cd883907520eac1ab881306b20cd45bd838d10fa0f8a1d2c6ab09fd0d66039883106ae204c0cf8825033620e41ac83d507850d660cf882507523124039883106ae204c2b18229067e10b41af4357833e102c412407380e61c643e1862b0a26067c2ae81a111550ca62ae81a11186216417b81ae84570ca4114c19b1072067c1ea8824833f067c11588310c86146a0cfc84706b208ac418819f0452154c2ad855510260d5c559862d033e066c41c846308f61e440538bf1080a210c3f843578c320f7c28c8c1a845318b41ac8317045620c40cd8839033e0ea41d583a7074a190c5c7834d09c620f4409846308f6173c2b188730f221cdc1ab80a7105210141e6822886b3103c0f887c30c5a0d62207c5e7127a20f21f1cb8f107908ae423862904560d660cd8839033e0ea41d383a509c6118c23d8791014e10241e683dd081e20a2115c3a7074a0c5c19588130bce20f41a6832b102618a42ac822b06821ff20cfc19f0653179c359883c84570f742b38513114d067e42383e3065220c40cd819f0aa6156c2aa8813078608ac2e485fb1056133c399422b84560f0c219862d07c6150c2fd882b044a13241ac8c1b06d1150e11583c3086618b41f185450ba2150c1ac83691836117622e845b0c410d6621983e300420d64028882d026a0e0424a850884570f0c21983e314560d7c193854b0ba2172402884c90701067e1f1819b033e071e2658732833f0f8c1948831033620a40cf8433082e08ac409419f90520ca4418819f1026190c0e3419f87c6)) (q (ReplayFast.packedGroup 6 0x13d4082475b949e10d211ac90b14d107a64858bfd01a504463e2823502c2242c5fe807b01a60bf435f83ef0d5207a4088874480f7007c03d474580721d061ce8588843b15ac3e641618e8a05844b2821d0e8105860b0875a8ebb008c00f832910311d162e680bf143e06bc61181ad0aa6008c00f8a510f8a097412d8617016202dc028875d0ec61d140c381bf0f5e24942b5884e8e8b17346118a1f035e154c0d68023003e29443e2825d0c2e096c05880b700a202fc3ae87630e8a061c0df87a9124a237a3a2c7450b991d8e0fe88551022208c19c8b63030e1fac0df86450f722b0c3358415034a21ec221870107551d76177875d151a21a23aec7570d762a423abc7450d7620823a2cc470d7d1d0e22984d88e8306b43ad801f16b11c6621383dd0c661c6239bc17502c601421cfc26d07ca0e7c039800e8e67074415947258c4a2032390c60d0dcf1eac35246df994619fa368c6250c46003a336c5050a060f0c21e45c789ba14122d0c4330b170f0c284458986ee0efc282814109b9161e312868289fb10e436f411b8eee1dac08d876488ff11fc1458c9088ff2b743ea405980b2139222cc76b0faa1e2411b86bb0595108e14b82a30fa9016602c84e288171afc0bb830a874724a43b243038c5a21da14dc50705350bf611b82fd0d7e0c1a17ec6bf08450a3e5d9800c849715ac441405f878605ac21c8508809f013c3c1826d009e20041258bf108b20a84425860d0c4e18ac44f8b7510d2218c3f58645051e232c12e832905fa06b402f89f50b421afa147c801049611643068b750fd618ac431862710d20674336424b90020a3c434824b0606183c0ca89bc86070a2c0278302851f2424400424b90021e843f58a130c8a08dc35f828f0f720e8c42a863b04960ca40bc888f07920c2c43185fd0bf2159429c87cf0b0e1624425862d15e90ca631d877e8497092c0278329079217ac5d588a48653092c35f8237009e102c315856b10be0ca45d581ef0bf5102e31d87b90cca218c3e7884b12fa109c0ca825d05f2142424a8c9b0b790e8e3f58a130d7e19141258237081a06541d143ef8d7e13f21d1c04f1196185c0d68187004a011c1e481cf0b0a162a125c6bf046e19942b787e7078615142fd85910afe14e40f7830700960e2412e86730492092c30c85bd0e862e244254323832a102a06bc6bf15b1013e494884b01ae18ec42a83cf0c1a013c41185c710d2242443582970dce25ac3d083a310c60c6c1f686d113c505fe19c850d0636114452289fb0a76015c0958205130e1cfa027c3a310c624a4425802302fe10e42188855079e0fbc2aa83450646013c3d0880108ea05441f684e9062e0ed461843ef8c72035a0bfc0d70c7224a40bf802307460d14627417f8c76035e23f88230046035c18b872102fe0ef62b783c306d105fe23f88230e421c94494884b0746218c06b8321063e008c19187a108ea0ef44348c8f07de2d5406d866f0d82166c0bf88f50f710fbe4088763010631441f783d307510ef6494884b08fe208c390872506461e8423a80d7062e008c484880102a213a41da83bc8e4311fc4118929109610e421888550e660c8c3d084750d92020c3908a1910d11c86494884b06461e8423a83a310c619bc2cd89190f710c8e494884b0746218c050872112d621a42d0864506461fac0c48b9a8e6711fc41180230746218c2aa81b081af11fc41180d70e4b0e8c4318555032a117a0d8cb9111a1035e23f882301ae008c1d188630a4614a428681890ac606c206bc72101ae1e82390c3a310c629743dc859b12d621a206bc0231252212c36883ed07e60f3c0418855086202e406b46f98b3a16541d446d18b2224a44258463090211d44348627073e272433f447f9252212c1d1886310221d8c18d86f910d2189c1cf886b055a0abc3dc87a108da16442ce85950132118c23a86b90cfd11b62ad831b0a462f742948ac50c0a001404583ed0da211b423f823a8df324a442583a310c6156c18d853709021e8452e88930f71013e027819510d203b631380ec8da7159428c467d840a1cfa04cc3ed07e60f441e980990751171e43583a310c6171c3d0829505561fac336c7b90baf191449145c79252212c1d188630ab60c6c24085c70f721f3c2cd8b228b8f2ba452f44d784c630aa1d1c1a10746197c42543a38ad60f940d0862b0a2e23fc455404f832a013c3d084d7016e1dd41d188f504aa093c3dc862d0c560a2c42588630fd612042cd85978c8a19b21d1c1950745135e0ca825b0f8a08d422444d38c4a125c33f41df8ab22c1a0c2c033184905be0b78050820f124c54040338066135c2d6884909a616442cb81df020e212c31a862b0cd219143ef82e3030a19bc35282951592131a26bc4d70065165e083884b0066196c26984d789ae23220efc1df0fea041c425803303422d345788239194a14c6136877689af15ac01943f58c7e19ac508846307922a9c28241df8ce600ca083c1df006630bc083803303be1a2c31581a10ad614c42978b310419077e01985910b5a1b4a084c4c70395041e08387770b2e00ca083c03304da0ca43fa40338066042408387f4821300cc378410784da1ddc007884b00c724dc4ba40338066018c15c88168067018c40b803301a308e40ef4033909603443bb8107108a00cc3d682370f8a1be418340d180c6) (ReplayFast.packedGroup 6 0x18ec05e428d89ee13e418542758152101212cc28d16ea08d61ba891c843b096c63f830a841302f448541f5826e11820dcc2d70f8a1dd451741a78bb2321a08cc56f04390416263848b0a09036654a879e811318b4315800e80e3046465581b9023205d400f8045020a022405f80d9001e1f4c31a81970f8e0f3c206898110560f241a2807119420f1c3e08339034e27c451480d2834f05d400f807101b61dcc08985088233022405f80d9001e29443e94105811202fc06c800f0fa606e435940d981121f340dc8197081a10d408c80a303ea036405b80c315de1e8c08283c9034e097431a87d3124a1f4424b86b90a11069e1e48435047201c45308773007214041bb869b09b9041606c80b7032e103402881050c72146c42c82110aa104160dc80890f9a07d408c80d9016e2bbc3d180a314a21f4c0288a8b124a1f4424b8625010610d403d81a7110e0974159820b035a062408283170802187458c41a7837202243e681f501b202dc57787a314a21f4c02889250fa2125c21a861714160c5c17981ad0412061a06cc1f50232028c0dc843501121f3403d81a701b2098452881630c2a1f4c0288aef12ae1e8c49282b30fa21ae439241f5823202243e687bf032e0054011801f018a1f0452880970fa614342ab8339188a12fc518853b069e170c2e08319029f0694380823a823306e421a8235003e046402880b702c6035208cc235004606e421a80890232096402586f3032606fc0c381f515bd0466011843502d6126406a8403115e0cc408c814f06ee273212cc7a3046a2d343e980890f9a06e412c8273924a1f4212cc023086a01ec312849712ee100c0a7833105660e5c3434235837210d404487cd00f62d5406d816b02ea01445778a510f461f4c54589250fa2189424b8977080a186444382b316310876011843906cd022628f821d011106e60dc82238ad602220dcc1b9016e08d4028889b032e088c3e984b9037202c420886010d2a0aec12c4235832e088c3e981b9016e08d453987bb05be096642c8c47125908d60cb840d1516008c1a087c1188e2192111ca51113615bc0cb85530d161f340dc80b701621d3420687c1130220ac19c8b0d082a12ec5288053003e19f40d6857316d906e60dc825a83d3181c2ff8276839309cc30182788373065c0e482df05d206e20e4c19704c2025c31a81ab0fa607241708051003e1b0406c8437188e1f020e4c19703731f4c53987ba83571f1c00c87d2834f007c0ba80d8824b1c6c092419798460496092807b0fee1d7c0ca86ee830318d40cb874e824b01ec3fb8855017e06043e481251252003a092c07b0fee18ac44a80a50249060603d82690fed05862b28864829f221c0e486170c1a18640c38197179d049600c8840822315ac26a40c780f61fbc06380cb84d21f02063c195018e15ac065807b0fde02fc08880a5001e013c08ac63516fd044612a860d16fd032e03d87ef017e007c0d58a510195031e03d87ef017e031c3e088ef003e022452881950197208c58e800e818f01ec13487ee8113065c29a89cb041220ac11680b71722096c30682e10a5e073a03dc5cd02c20224011819717921734044802300f602c405c80c502c2069c064801f0f8a0c2c0c98197024a01445a681ab04461864066860d15e6032c0c082130b7e0624063875d177a213a063cb0d0672208c3d480c71039032e420884510961eb4063c9250ead022661181250eea06cc2b78161032e06040448111019608d405881250eea06cc2a985cd0312290406385e3022a036c041814f148a0ad45da414f909e281c40c411597fa0bfc10940c7824a1dd40b081970b9a29040ca80890222032c11a80b10312045406d8169018e1f2442a8797109e206404d814f06361c9c08240c78372311c06341b9856a208a08ac195032e0f940c48083015e00fc1658861177a2082088c0cb024a1dd40bb8a410ace102c35f84dd08a61f141e485088197032c092877501120f940b08193032e06540c18a57148210ec20583ef02221afc17e87c504b21aa43a0803905960454317850508ba13720a7c475147a228c429408981122372092c2d70e7902262b78088820b245c63e898b0f990226082808902c206a42e68193032e308c3d68845108229044258c47124a05dc20586bf10921f1453d83c90e8a1fe2044c105011217341a18ae3029e154c0b082ef0326065c0ca8a410f72218c3e9875b037204943f541b982c2065c0d482cf16ea096c185860d0c32032c0618af2824b08f4286833913f614ec10281a50dfa1c3439d85c50c9a06ec13a8875024a0b320a7ca4110a902262e6834315c604142a98161031207a43ac8807032a1f240c981970f5e213c492850d10a606e435d8a7b0fc21e5c11e864b0ec608041648247122e23645d98089063216543968889029e071a3b1c4350f2107a63b1843503d2028c3c8456782ee102c35f85670f891e460bb81610352064c20586bf0f8a0f243b9ca610a111d8e62385cc8eb71aec63688688cfb2b0c33e8b0c83d305dc21a80da820b205c0b08197032a1f042e6834315c620640b081a9103a290441181050c1a18643ad81e915e609640658435060a0c2c3ab89250c7e2844450475b8312020c0c987a9124a20840dc898b0fb104162e68a4110460d0c571881902c206245ba87d9047a097415d87c50eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x143401e815105ea076c006831d06320c3c0098075031214840d286fd0e02071401d81c70052263c1dc81e1069608ec2bd853a80770aec136826900760afc07e831102490556038876880eb00f40a882f5001a0c6418788d90b2a01d40a4c2630df6080a01ec00d063600f41ec855b001a0c6c01e8149042e14340ed82f502aa31b42cd887b03b90526286855b082614f45a0855b001a1434209853b069200f418e831906360c3c00982c5088e1bf438084450c161b1c11f827b047610240a48157038d102620484e884f714342ca827b0af91116286844504c616542be826904f706ec13d44478ab6143420981a50a790b16375844704c61904323848709d2138c0a482c510e11116225844509c5111e226844709c5104e006830f063204ac01e831b07b309a413681970f021ddc3b489e90ec90dbe2ad83b906e21434009836f0dfa0f6439f868f06990f662ad850d07b10dbe39d836f0b890ee65ce83b90813110c27343d9825a0d361a684e686f708ac438434d8692117213dc26d03b904ae0e8851f0b3624942c68c8109ad00f6006830f0a1a156c19c84b30256166c01e86fd08b904ae2ad850d001a0c3c18d8319067214ec25989fb063a12ec3758487173a03f619c853b040a004c22e80110dfe0f5c021841301cf04ac1be400d8a1a156c00985270a4606240c5818d0b2a167407e80e702a2055400682630d8e0f6415e827b067212ca15ec46507d900360aa815702a2004c36a8c0d001a0ce41a984e1040e09ee0cb87770ed21d940538a00840f0fb41e983d1075107760cb811b82361da20edc20712e5039e286855b0a4616542cd852703b606340c5818905ea09b415d81dd0672049407386fb0e7209ec1a642038406069213dc2c1057a069464940e78ab6143429385230b36076c17a82bb031a09b40ee8339024a03f42ce859503ae062c0c4801304c61b1c1a6864f0482039c13d407588d201d2092c12517510d361368311862204943b443119536302a0eec45d181a1b6437f40fd8b3616442ad850d06220c3c4078527069a062c0ed87bf0c4e03f423184e118de30cc17a804f05821f5a07ec55b0a1a0c3c293818b0f7e06242cd880f00ea2ac43c6837b100901d62ad8b9d0b2a1434009815109d2139403a8311061e260c5188527040a076c17a812d0d1e1cfa03ac59d0b2a14342ad801306120d24293818d03ba03f4080844f00ea1be2184c50d002628c429d82051376171439f8739096e098a12bc59d0b2a0c6c558809882df057c0b7418383061fec4b8862e830719c433c85070f7a108c12b8625151a1ae436581830fee192c28f8adb0b7e0b8449a831708221022170c51b0c7215420c1c3dd0c7618840c1825484af03dc28387bd08461e2c04180a5032a2a3435c876d0296095c00a80c10162096c13082bb0c76293c3fb425791de17c40d640f781ee0b8412b82a90fde0aa431284a5055e1ef41848607076219fc15482af0f7a18942528b0f086e23e44e2460785520abc317430981462c3a12bc2e101ee095c3f786bb0611105603d877086130c2405380a3064f1f04135877084af0b841938257049a198212bc2570d7618ba1d8c6250c3a194c32a8c1b0811095e12b82e0864f0b8419383b1082a181c317c5070f79181e31284a5014e102430e8b4a882b0ddc25289c50d090ec635d84a515f903de07b82e185c21fd207bc0f705c31aec53d40f781ee27a43de40f78c4a12941a38507082a0ec458780a3032e03dc1708915188e20043e58c6f138a0cc42ec42e18c4a0e5c4bb89c50cfd03de05184a505c205ac21a80f718062c5a184c625094a0c243428c99128d180e0c5852884af029c31282568c032ebc34245e391d615bc2fa457787ba109c202441d8d661072207c433081d159e2bc85768a03323c33385990475105628385e6861301cc5a340418082140447842ff8d7e0c22020c4150082159c16787a505fe14043d18ab501da079c3db42ff8ace178c02082ff00821f140bc81730ece05b43c2841508ea024c128862b0c01178e02085e312ca01042b384150d761edc28084730f460944127862b010618063d9804105ae10541c489d90f51178e02086bf12ca01022b3c56700820bfe17f87a28acf280c02080ed0f6e0a2c3d28645082a090c4568ab4882b010417788eb008214043d187ad12fa0a8c3db828b0f4a2fc43c28a13082a01ec16680470096242c19480bc882b01043d685010f462fc43c282d9059e1f143dc87a5082a0aec325869509620a8c17c82fb0f6e19ac50984630acd173617d87c505b203440dc44158a0210522b9c5650bf5159e1e485048373158c0dc45578d7e15122a3c6bd0e490b6e35a82db0d8a141229fc61b127914d635a865916b5140617f80408763141c1d844f9884e2c4222ec53b08ba14fa26ac53b0a7e12ee37d845d840a0692020c04104d21e9a21dc189071110563d6897d0f4510461ee86190c5a065412a80a51195102e31a88ca875f158c45440418f4e01043d683af04da1d9a1d7c9290f4501063d180410f4e006434487b882b312d43248a0d17b20164090815885ff09ac17f4397891e19541ef83ae86eb123c4d24367892e0eba1a7c3cf0972151a17fc07b0ecd0b860b584350932140a166c6bf0d8a0c2a165c7c505f60342164c61907ba31fc12f42478316091a159c25b04ba) (q (ReplayFast.packedGroup 6 0x454026885d0b4a172c48985f500de13b402a805105d61a9a026c1110b6616941c084c7028e1ae427f81050ca2072c4d6877d022a18d402686a50ee21eac219842d00ca0d145be41478b6616941c084c70ca21ae42ef887882231ae432889ad0efa051c1e18110828f1ae43288115126218342fe882b099e1a942ba8504822b194435c82b3022a16942e589310c2218342c78ac10d46083c26780511056158208ac6350d72194415989ad022a1a842f285db028d045635c8651056626b43be84c7099e0e042d982c10bca0452160c3bf18d50ace2b7877110ba172c32886b90c6a01d435141d386d210b41a241478efa04562a28111809a1dc203ac2d90f5601343be80750f0216b4447811480eb0b64171876b0f5601343be81d3079201d42ba8065161e31e43b440758c8a19ac23181110a090136159878100ea051c026876d001a01041348802856701d451f81d385c60b643b58a130eca1c8c3bb8953022b2c3c3b440fb8eca254c3b440758c6a051c03a8781022a0acc32e876b050218d40a381150566196432d8381077e18f403a87810cd619a42cd804103a6118c28284ff0d4e16fc2e989d502de0ce43b2848101f5045603a878105c60b643b5876d0c8a19a42c882690ed21eac1e482eb0cd619a4231859b0082312c34f819d0a0a019408a42b38d46150c2df82bf0ef101d60a38651009a1db403a84d30eee0c6c1598bf880eb01343b68651028e18d42da85a50b6601041c084c709161a842df85df0a0a050c03a82bf86722752159c6270a9e31bc020848b0936010c1c0841d0ef1013632881470c6a0b643588535095616fc026838109a229d43bc89b9067227543be404d8b662e9c0a282bf0eca1da4048804d137227f4342877d00820a443b58247847a091a026c5b3057e2e9c3b281450ed202443bb804d0ca20e3c159862313be1df2159c5b312c22514153876b008208f411b85fd0ad6091c3be404d8d6214d40a384b10996131c267877907021dd41df804d0efa16bc2fc82b30c0a0df2026c33905b2143402682b38b7e077a0a3c53f0c6a25743b582b30f021914458814685670d1c159834112190ace2e7895518ca26c20ffc62d128102260ff82690ed202243c086d110d507fe134876901121e0407e868b055e1d940ff82f10ef9022631f80fd18260bbc587876901120acc1608040856721dc1558a110ec903f634582ef01fa0104587876901120674574822d035e06b42b78025008e011417682b281fb03f43c08c1305de2c3c3b482c1982206842b68c1481fb03f44a585b301fa195c3b58c13058218f434985bf0d2a12c44a584970d720efc2fc8505042a20fa07ecc13092e03f43be814d8d7226b207ecc130da21ae426985a50b660e041ef8a670aaa143428f8c130da20f943b786b909a616442d285b50b66236429180410702002418b8be7034e0dd43b480a7086603ec35b87650ee21dac63a82c1029a03f217ac9d7008107fe3c182ef161e1da414b876b0582192c156804102a21b4460987490ede293c34a869305ea05343bc84b10b7e07fc10a8309061e169433b85b30bf60e041da872909d2037423c8279037626ea187c63b07ba16fc2fa85f70ce20ed431084e908f226ec2e0851a861315bc2b2800d0ee10bc64b88bf8858b16c402042538c5a094414482528117022c37c423b878608ea0aac26d02a90afe31284a118dd09ee41785e711820782030c231054e16d4030830684e30f0c40442638a32172431b877a849b09b43be41a38346010211fc26d0ef108ee39b800084331f342ad87c0842f0f0c27f84c506c9082e3128497162218cc26586af11660d5427f42038c76106a0f0c073072907763f9804083b7021c23e831483b308c402041d3899e1a720e2c5a5183d055e2508a20829f082c351405980b22f641dd413b854e0102096c26b00f61d92095c04f02761e0a073c6bb0e4d010e286803b0672156c02b89fb0ab6143419c853b040a004c22e80fd0dfe0c4c63880e70085049612684d280ef1434009801902fd01d6006850d0ab601dc18d826d0032004c01d8bbd1876278c0c582f50b22166c2ca859d057601d40928207073e2724231867f0c4e055203bc00d068e01da093c427116501de134826d00ee065c07dc777084e1de203bc343032e037c3bc863b16fe0094023807681bf065c0ca876880ef0bbc0cb87770ef21da431d83dd084222cc05d84cb04ba013c176892504e2037a03ac1970edd00f62ca859d04c500ee2ad86ce801b156c006830f063200f40a8803b042e086403a807701f60dc42048349061103ee286855b0026071c37e822b0e6a0db40d289fb0a7a170419240778a1a156c00981c70dfa0d3203ac03d02a201d42348a9680eb156c01e807704da09a401d821702a2003418c830f0a1a01d429d853d06720d2427484e708f6049c0a7859511b206240e981c901bd01d601e80770076085c0a8800d06320c3c095807506720d2427384bd024e135c13682690b2a15e42bd88d904f2062406fc19701f501d62ad800d061e0c6401d8217007a054418e850d146204b42ca88d900ea037c008412d84c6135207dcbb90ed101de178803a80eb07640d2801101f61bec03b80790ace098a01dc03d02a2156c006850d00260bd40ed803b146227ec29e834906960dbc273898f025a1a3c1bd403b8ab6) (ReplayFast.packedGroup 6 0x322a137c59b031620d212cc5070a3e013c1f2864300f6322a10bc16b00c5082e2848bbf0001028e0518062825709bc031404f8256013c3e9807b0e3d036e24c806281ab1cdc06d8c0f01a905c60b88062837b1af4269412d8d7e0b4417f40ab837a21d2031c0ab025a1e1c17780630f2a18b44358a990f3e0ea410582170bae1e6a10bc0ab025a19cc3c3420b815604b43c380630f2a2ad418140ab8f1609a405541f3870e00741f187150e5e2ce424341458e32109c1058342815702ac3c341158a4a148c0c686c281b302940ce8a008157018c3ca826d0745021635784d280c702ac3c5826d0eca021400c80630f4102ae06c879f046e02142b280ab00f61f9c3c487650f1e198c0d78025075a045435f82810bf904560c480d90f3e11cc5c28985022a1e1a06cc08501b2051406c808500321ec43d0414581561e2a06cc665010a05140f987871532036413680190eca1e843188197081a146c2a88195194a061c2ea82b683e704b40f94145842e189c3c381f3042e189c0a24217842e1e2c0a282170f161aec02483e517dd085e042839f00321e8435681cb138e1a044b0845306c107e61168544810b02143c580190f4207e413687650ebe06543c341f9810a07ce134878a82b30f1c028411583421e6a06bc2cf04b1021604281150f3e26342234085810a04b43c381150f3e08a42cd8ba30f3502160968787010a230c3cd4085810a04543cf812d0f0e166c0fc8312810b164408a879f088e18fc096878705de1e343a580bf11861e6c286859b0b2616640ec819d010a07cc3c481bf17fa035c2398217158e0c840ac444794821e8208ac115028b04b43c3411595ee1aec177823700f61d94227826b0f0e2a6408a81450d0a0c1c32984470e55113e03d87650b661cac08a826b0f0d045611b86bb0f360bbc54c80ed13661c74183818908c61f144c281150f1d0ea623f886a82b305641d442f58526019431386810ca6195417a8381045a0eea226c5090a0a131421e444b846e15ac5d582cc880310041988377077e1ba457c850885a30b440bc8bc6888f14e44bd444584da1dc220ecc6116f60f1a209c74900f61d4203cc0790dc510262b5852e87ff0ffc58a43f78c4616e424d893087cf122c4d543d98aaa0cba1bec28f04521f520e8c24d0ff501d6329837c8007079c001878a808301d4020406180c201020d3c1d1034d096612c804087772e54020422f845e0102181c30300810ee6366804085370a6c020432f865e010207ac0f500810e563ce8040871f167c020437d8b560102094c12900810dee470804086eb0744643437183a22cda1b7c93f00810d565f9804086a721dc020421f843e01021a6c6ed00810d2e48c8040869324ac020432595de0102189c8f500810c464748040861f1c140204309943a0102178cad900810b2e57480408443088402042c993fa0102160c7dd008102b60568040856f07441f342b392720102158c8ed008100c6018804083cb079402041bf837e01020f1c1e3008100e60e8803883db07b402042ad83a216f20e1c1c300810aae1588040806b074401a41cf83a2073a153c899008107de0fb804083e707cc02041fb83f60102152c1d1056d0a7e2d38040853316dc02042938b6a01020f5c1eb00810a3e14980408327064c020422d845a01020cec19d008109be1528040848f0a64020423185560102114c29f0081085e2398536810b205402040818482038c04283d7010107060e08040841f02942bb41c782ee035e06b8040821b04343c5805f0fdd058e1e184390d72125c05285a109fe290c0b184dc837300cc3e3417d892e18941ee821681fb185401e40e98c7200f2048c55b0636026412b8ac480eb16ec1538231172a27f2039c0890ed901961568040807b03f43be80910eda1aec01e877700aa08dc53d876508ea01cc4b28a7f060e1f1408a80650ee203a44c2407381221db435d8a7b0eca039c3b580fd0efa00f43bb82a3054e1da4020809b048d00f6048876d007a01cc35d856b0bce01d41ae83f7123d01d631286bb0bce268c1ae403d81221db43bf80910eda01d401e8771022b1aec06887e6807b02443b680e70ed601d43c1864b00aa1df42ad82370d7629ec3b2811500a600f40a3c5650f6900f602a84af0c961db43a4876f0a1a00f415d8aaf0d2a1a4c2e185c11466071c1b686d70e160c64137828f06a500f602a84af0e921dbc50e83070616010415181430ed2091411e8bb1007a08041144115846e0d1c3e2830b10b20b240be8343188e04c409a84250ef103f6048896f0ed90246044878300eb0974356807505721dc2037c4c507c21184281816501e50156026878301fa1db411b86b9012201bc185805502230b2c0dc406f809a1e0c07e876d01221ae408840558ee201343c180fd0eda015435c8115046e1414284830b05ae01bc20b816080df1ae4026878301fa1db402a806f0ed227f402085e70efa062c5de8bb10eee16442138c6909a5044611b817905f2044208ac2370d720f243e2811186520872048c04d0f0603f417e876c80df26cc1518be480ab21742d2804d0f0603f43b686b9046e151402a867b05f901563b8885d0b4a125c3bb849f0eca126c4a58463009a1e0c07e876d0d721a0415187690122276402a85150ef90156151876901221dc43bb89d904961df2026c6b90ca2))) (q (q (ReplayFast.packedGroup 6 0xe0442e814d0d7201ac02a8685055e0bd41df8239044a00d40be83a108720cca035c6b90d0a0abc1df80f70aca17f4035882b03360962035c085017e03dc035817b0262025a12cc04d01ee1ae40d4858910b106a62ba885882fb0efc1d28198829b1ae40428361010a053c026804f0c861ef435c814507020efc08280f70aca0534159414581ee159407b814504c5053e07b86b90bce188c2d685130aba126c24b885d028a220a07bc6b901ee179c31182c310b903de02686b901ee0f0c0a786270352125c2d0843306ca13fc0be8c668353053c35c80f70786013402780850c8627140d4804d009e1ae40198643020a14342aa86270ca619fc340846315320adc62d87f7085a1ae41e1856f0be616fc12c83370a750ade02a82b7068a046215bc6b908721514112882b099a08ea133c7510fda14342aa89350a4608360c686f8829f013402780850d7208341bc85a5024a053c10685a50d7207e407b42278d7207e40c7c04d0d72063c1b0420d81ee0f0c02686b9070216cc0d4c56f0419053e0c7814f0fe9063e02781050c8605343de410b8f32134a07bc04d010a1ae41a18267070221742d98a230d0a063c1b0862509a618740d4810b080210d411380f704eb09b402a42278d720d0c042804d04ce0e0442e8a230b661a140c783610c4a134c30e81a90216195c1df8733045a17e40f780470096089a085c4270aee23140cc810b018609d20d4c085009a099c1c085b30d72063c1b084d30cae187430d8625077e083442e868505ea0abc0d485f903de011c0258227133e109c16d42278c4a021402686b9080210d40bd85c6835306a40cfc2b7030d063e35c8085009a013c13383810b660efc42e868507ca190c08287ef044e1ef417a82af031e103416e8333074200d4360819e85bb10f416d418f8b661ae4026885d0d0a0abc51183bf0fee065c16d818f0a0a133420c882b0bf214e4132418f8d72013442e86270cfe187434282af041a13c41ad8131031d0b6e1df85b3009a217435c819909fe04d40c7c82b031e05ea133c04d009e1ae41bc85a50ca6049408283610c861fbc11387bd0c4e19fc340846315320c0c04980550497065c18d89e4844f01340a6817700c6077e04d831b04d60154479819682ef1ae424f834c829f1f1c133800e829b017c58741058c861fea042c6b9010a169432981bd029e018c03d8055020a053413581bd0d7204141c881b90f821f3404989d908c619fc30689db0f920ca41e481790a0a2e3428441458d7205120bac1770619053e35c849f05522f6a0a6c5a506f21454311824a828b0f0c2b187e2820b08dc2a240cb8a1e165429240858e62013435c838109360efc51182370bfa17e42b2853904b9013619080850b660f54065804d0d720b6c2f68174819702142d98321106502160268085029a13b43584085809a02140bb83210d72041425686b9009a032c04282db099e1dd402885f90d3e26fa042c04d0ca2021435c814f01961b140ef82db028a133c3ba855683bf053c35c804d01961b1408283210959053e190885d029b01341e482dd0ca21ae463781750c1a133c42d414585b61424265843c8197089c531404d8ca21ae40268145010a032c24d83f7077e288c0cc814d05fe053c09a86ab099616fc2e7873700a217f41a28a2b0aa607441c3850d0d16077c3a887f502fe1fda0efc1df047d053e2e9814f0bf105360a2804d0ca21ae4036872118dd05162d980cb809a0c8432886b90702131c245806d029901361908145098e1cc40a284eb18de189c065804d039709b464640cb938205142758c6f0c4e132c06586ef0fed032e35c8651010a0d840a2843909d631bc31384b108a2032c3f741458ca21ae40a283c9029905d632886a50d4e18342ef8930829b18d437341458ca21ae44d786510d72072c19087ab008e0e8c1cf850502ea15d40b7814505c60f9402686510d72072c0a68321073e011413587bd0c4e24c44e283a907c203cc63d43a9868a107421e43a38f561ae4190826d00aa05d442e8504828b0d840a2840a873f122c24d89aa829b0c8432886b9029a0fdc1f343218ca21ae42e5832110f10e1e22287ee86c306143fa43218b4a172c35c84cf18d6133c2d286510d7213b41e48c6f00a218443068c94860727643fd42ff8d7216cc24d85f90332288c0a786aa85a71ef451a87fe85a3029c031428186722b0a045cb291672166c5238c830cd2120c0c685ff07c6148a01dc46d127600ec0454259929e0d7a12bc25708d9056604180a113be018a084c08301421b2423a8062815f1ae4312881b16a2134a046c109009d017e027805f0a3e0f94321809b011a03e41f28243032e10344518023087204641a280af107502363f789db032d017e28f804f07ca190c12c805f011a1fbc0ac850d0ac617fc285804f075e1fdc25c86390a9216fc34841598a3e013c1f2864304b2017c04687ef0502062c0cb8023081a05641a282b58c7206c20acc0230ade0f9428f80bf02b2155448a88f682b30f3c031851f07ca190c64f82b508b2149c058829d062e255c169815880bf018c28f83e50c860a040c5849f00be1fbc2ad831b032e10341a08527013b142c286854c811b0c6c2ad851f07ca190c3a887ed031602345de860313ba149c2ca859d013a0f142ff8207088622243488bd909850a0628f83e50c86) (ReplayFast.packedGroup 6 0x9fc0e7805100420c920a6c42707ba02ec12986150c1e186c481828904ba0cb453c827f029a0bb4028849509961a64036414f832e2c3c3de827d04a5053630e860f1356115c573414582de018a09cc4c7009d02ee31d80bb099a107a09bc3bf17050406049814b0201003e1348154801314c4007804f0302002209acb77009d04b6123806281170a5403140098012065c2984009801e013c2068009121a0ae41a04009908a04d4007804f100a155409b800d025a166c44989c3148e2cac045800903e504de007804f0d66061209ac26d0eee003c0278a51008a007c192412d90921ab40c2400f825a003c620826d04460222007c26d05de0d8442485070f8e25c4007412d84da003c1168896824b1acc027411f8c52103c219832b0ad2268c1c0852d0c3e0132088c645047a2a1a085c4cb009d041e11b86bf02e9040e082810305fa2f144224103820a2114150828b00c603de0f387e481e318b41b740dd823e018a068c5d10a95030e2ca8ba0817b1f1417b83c90bf902e62498062813f1244031406f851604b202fc1a1081101363148495136d00ee5d487fe806b013401a82fd0075013604f80dd0172017c21e803b009a1ae402283c902f2082a01ac05f006a00ec3e2806e806b02e404f803b006a122c35c877506021324336406f80be02e435c821d0075017e01d80e7017a00ec02f85ef006a122c32a80d10d720fbc037405f81ba034401a84c507c2122c32a84610d7219fc306803b0d0a0a4402f8343017a0f243848051018604dc13240bd81e2037401a848b07c21954262846101a215941a180bd00bd03c601d86b901ba00d4245809f017211345d586c481bb00d424586b90786037426286e481bb02e435c803b009a08dc17e81110439034601d82a905f9030e26488b6817b00ec148812c817301ec01d40a98ba219d204fc03b0d7200d424585e7013e09c421a8396813f1ae401a848b0caa00ec4d98055128e189404f8433015223e204fc6b9006a122c2f38655007626cc026804f0a8e0a440de859105920e5c21380b904d61f343dd87c10ab61d3403582bb007608dc48582cc810b0904005888880d7192c220869509621ca406e827703d209e4120852303760e6201dc6b9006a122c2f3804d009e0214321804d009e1ae401a848b0bce0214082806b00761ef43fa87f7017a0a4c0bb80d1013e018a05ec0c3010b021401d843500aa2564042843504e902e621a8b650172132439440b9886a02f2042c6b9006a122c2f3803b0caa021405f80b90c4a1c941cb88f913de1682061c03b0d7200d424585e7031d02e601a804d009e1ae424585e7010a00ec3218958815f09ac3e340858076013435c80350916179c02a808508b602bc1a68a0901e102be01a808509920154035803b009a1ae424585e70caa018c05c83c304161cdc068829301e2189405788f905be030c12d40f181ee013a068c03b0d7200d424585e706ee049411340b9809e179c1cb8105001e1ef43fa87f7013f2d3c3f7408580aa00ec026804f0d7200d424585e70a0613fc0b583c300c60e5c082800f0f7a1fd40ef87ee80d700d426283e10c7601ac02a80b9085e107a035c03b009a01ac04280350916131432a83e108c218ec35c850309fe106c0b7810307860d0c2e886850d0617ac04f406b809a034431280bf00762c3c03540d1817e00d424584c50caa0f84230803b009a1ae433f868305261ccc07880850a0601b40bd4085884e09ac035c1ab0f7900ee35c803509161954083803b098a0f84230863b00d602ec09c406b8c4e25fc079405f8c76109405d80f2807701ac35c80350916179c026804f0066190c3fb86550076041c0318093020a02fc02f810b0cda31fc4ed87ef078615bc04b854101a20212085c04d006a1ae424585e7009e189c03581050c8613244bf805f0216154c2aa855b10b21fbc1c983c30bf5042e02680350caa1ae424585e7009e189c33f8591007601ac08280330c861fdc22d84c9020e018c04989db0dea10ec3f7406b807602fc35c80350916195431386830cfe1644083897f05ea017c2f3806b0786168421984ff11f21324124817b008e1212035c06b04da1fea035c26d017e0f7c31386550fde156c37a837f0312232c30b8187035a2cd40e7403b8c4e1ae401a848b0bce013402a803b07be10d41078163080100ee02a80350caa1ae42458627020e018c4bf82f500be013402785e70882041400780330fda1d44085806b031211ac3f7803b025f15940d7403b8a1a00ea085c4c507c210bc2308503025e03ca035c6b9006a122c32a86270cfe164402f89970fde04641a285651335017e35c803509161954035805f0c4e042c33f405f809a1ae401a848b0bce04d402f80bf191a190c02741358d7200d4245806b06ee0494085c5ef0a0a1324415405f80d61ae401a848b0bce195402a805f07be10d42d0836680bf0154026804f0d7200d424585e7020a003c3de87f500be08b207bc105001e1ef402f87f480d71ae401a848b0caa01ac415812f026a13fc23085ef0c2619fa035c03509161954278882b0aea04bc0988a1708c100d6035803501ee06a2042c04b02f500d663286b9006a134c30d8497024a0efc08580f70a12141420b854c80d71ae46328035024a0efc07b806a806b03dc35c814507020efc01a806b8aca17f201ac14f028a)) (q (ReplayFast.packedGroup 6 0xa7c06482eb011309b404440c98352049400c85830afe013c08588ca803f062400c839b0b2200d4064819d03420ab40e888d90299006601a807b003e03240ca8018803f033400f807b073600d42448929001e1ffc02d89ab01aa168c14f82e90475006600f807b08c6029c03d8591006a0062066c01f00f60e6c2c88463006a13ac27b84350872029c0648915018e033400cc11300320fa43ff4113847608e4028882b089103360538189033a06845de82ad020a160c2bf81a9009d007e03d80350e7a20ac00f84350192096c06688908193003c169401f837e1cf4415839b01921cdc02880d50792007c3548113000217a401c81ed0369032612d80b110b2065c20683450232031c19c807b0192122452280a6819306fc39e882b0736118c01a80c9038a17740d98124838b00d400085df04b206ce1098585147a2aa2064c73d04b620ac03d839b006a085c0648a6b036624a42ed800f042616144d541bf8e7a065c206845304ea05a60d4825c82af081c0bd413f8f8a0b5417b83c903de17ea048c6bb0082073c0c2820f044e098a035c13f03e901063f3804080c3189458240418d760184312806b160a319435d8061008201ac03a83910d0a194c52440758c4a2524250848f153e0714340406b80c2010435d829105461eec03581c500e900b62ce8479005a0c641c540758c96159411b85f50b7e1b8434940418d7601843128091059201d4020855e812301840ab809104fd055e35d83f904f6021a048c0910d76156c0c581690522009c135898b01060fe40f08157037e0e020f0c07b01f906fe312848f0dbe17620b4c6250d760fe403d816906ba1a0a0b4c26b01f9024631286bb05520acc341861504d600f411b816880c306fc030408784d601ec3be406180c200d417286bb037202440f080870f9a277c173859117bd021e35d82370581018635d81b905ca02440f0808300c20c8c10c4061806a195422086bb00c20aa405c82e7136625242c88aa10e9a1efc308860d063615942948ac50a4600142ff8605069e0fb4238838d062a07c436d80870e2e0cf46064061810600d435d847515620c8c3a687cd046e261412b81890276018418642e785520b9a08bc187022d0b9e05c868485cb1aec11b827f0f820b064bc8323019e198a0b4c169061902461fc809107021aec15185b31436159444e40498d76012213fc26b0829024635d81e1012206fe135807b01d106b6154827f0d09061e231847505521a12048c0350e9a1efc3e38a650f821f340e28383030e04ec15484750121061e1c186bb0d0a118c1ce827f130a02440c481d903f501ae24786550c4a1aec34182910f760b2433f8591030e1f343a687c104321b8403541878d76179a022c28900b608b40228c8d0c5a0b2c0d6825d172200940238278808b08b4144805b0c2e18ec0c381c3037e06b4012804504f2235202dc289014a065c3de805b05ca0b9c3f78261012e06a462382c1018b00d43ff405b8512031402d87ee818b065c2068347068203141768160818b0a240d48261018a2dfa176c197188e00d411182eb8ffe0ba649287fa85830a2416087d50c8a08f4173825b04c20aec30b89e7030d0b9e05b80c506490b9621b8023064a06b405b8b570aea096a032c06512b10b8e1078674831f0f7421381ab0216063c4b142df88620d1216ec0a308550a1e04f88f881eb028c06d840281df04b40e180f501de0a1a13bc421027e09da16dc27f017226aa16cc60d04ba08ec02842bf857e191431f87d50c1a0b0e103825c857f18b43de855b07e22ca41a386110fda1d44508866b0cd2118c24181f10dae2c3c1358435032e0afc2068341013a15345d98990857f0c5c18e852108061d1c27a41d38a0601b40af8050826f15bc1e1805110560afc010813703a50afe415856f026e0f1a15ec82b167d0a962df82bf041d03e607c873282f703e4152411d81f205ea01cc0f9007100de07c803681e703e40794063823a018a118c23100c50aae155806282bf057c03142b9893a018a15bc48d00c5056e0ad806282bb057403140318062018a089c11300c505b60b6806282cf059c031416982d2018a159c4a500c50a7614e8062855f0abc03142a98552018a150c2a100c502860508062852b128c031427f894e018a077c0ef00c503ae075806284fb1a2c26f42798d160bb213bc68b09b507be34581ee84eb1a2c26e404f8d42013a138c6a5009d098e351804e84b31a9c0274249899e013a123c2e5009d0906173804e84770ba4027423985d6013a113c2d9009d08962e9804e843b172c027420f8b9e013a105c69f009d081e171804e83e71ad402741e98d32013a0efc6ad009d073e318804e837b196c02741bb8cb2013a0d5c633009d06a631a804e83371974027418f885222e20c2c651009d060e5588206830308e420e417d8c5a325a0bbc6190ea502f617d80bc816701ec2254081816602020bac3e50305040623a81008187193406140618d7601820b7c439047505ae1e882bc82c718fc34941578c4a055a0aac2370aad053e2d480a6825304ec094414d8c721b4a053c0090fe9013612986150512029405388cb029e0534026414f8c2a186c12e827f17a10536031863d0ca228443ff404d8c2a0f742068427017605540a6804d180e053a0aaca6f04a61854307861b05120974196818714f2) (ReplayFast.packedGroup 6 0x3aa035c19d009708c40ff4019806a033400c806b00961ef4129813502f5012e0258b0e819b00640358009014e03143e78645026a1f5200cc1250032036c089810b084e074c11d80cc8227012c10f4019806a049400c4103847229da07bc1a901ed00663ff804b0eda01ac00481130216040c3f7856f078610b400c84fe8207029c3a881028227029c025806b0fee04c42b783c30032043441582bd0a8a0874112820f026e0ab2086c15f049219b200cc2b7057200644d5821d0be5040e18d855b0b362ae44cb8bdf15ae148c0c681da8097040c06280a7024a065c03580090262043413787bd00962f32086c347014e044c08687bc8263103400487510fde0d042ad817f054a19d2035c0c5031e04e40988929024a01ac10f418f827203c4098416f85a2280209cc7bd02622c3c081c1a900b610d408141318012029c0c78139033a04940d4816f0fde0f0c0fc83890032092411c8265026214120b7cb61014d04e63de8215013623ac09c89db0fdd04e609283c30ade07e42fd829f053208944d5813904d605bc3b6418f814e063c052c19d04620294127418f814e1ef408ecb0f042e23ac05640a5800602943ea4113842e028427e410789061e4a036c019062204e427f406b8216063c1ee84270dd2041c1c081bd091201ac281806d0239041e0dd821d020d012e0258112834b10e42c5405580aa1e020cdc627055e1a0a0c8c31b0ab62f7c2948523158a00141e283590dee0642075c1c101d6014206ec0eb0382086406e408d837a02320b6c01909fd044e124816e820703dc06a40a5833603ba043c1d90609002604387fb0012003a043c009010e1f32047c1d9061d0026052886100121fec1518243011e21aa05ac1130a11029600487fb014a1afc0ca81a502da02d408141a5814a00240f987fa82d318ec19a40a582d2074405280090ff606942a98237173d069600487fb054208a44058a3d08de26342c883ab046e1514380881d034a0aec17c83f50f89069600487fb046e216418582cd02f207f448583290162213c0d2828083a300243fd80a505161f943228a11054105b600487fb16be0a82052c1d100121fec3e281690c7e02944b28a1102d90746004896d0ff505a600487fb0213089c0b44105872a05740b6822110ad02de0b68050816b18b412840a580120bf43fd4009814a02d405b800902122184240837105de02dc0828134821300d405b800905de07443138197032a042412a421f8352232a103c0bb071102de494824c816b0bbc0e882ef046a29bc1778235020a081c4468261016e02d416c420785de24a408281a881ef08ec12e40a5833a03dc31682ef04aa02940e841e3833a18b41a98b9f043e078c41b8b9083cf18b416540f784b200240f38231051e03da0f3c2ef020a002412c8241033a079c3f28207140509061778bb703a103ae0cd824101d507060cd82470381096643081bf045508d605081d08457077c17a40eb825a03ac14242198062014210ac197161d02ce3e080350fa20ce44ea81630f9a0aec0594037806e07da00dc5590d7e1da400d8351076a0fea105c4c1097e0fac115859918e61402090c07b0f790166090805881a7034c34b821481a7008c10582550c1a086412f895101a5086605b8388842b208400688608417085423541ff8142093a016c3b7005907d610782628383070414141ed846a221a0f0c28b12f9075603d8780838f01ec3ff41bf801e190c177826d036905f630e817c836b24a403940f185a208c407841b392522ea2089c019000217e422982750415041e08581ab009d03fe2c8866e8067042c0d58126803f007c0e3839b046e041c01a837f06ea06cc2b581b4803f164423183e9006a06fc35f8243003e06e424480db0c5a0e6c2c887810ec2203c45e886110422aa41888bc90a1a2364005857100de1fa4291831901ca062423182550226020c15d80ff03aa072200fc03303c21afc11b856b0342007a0f0c1bf0b22118c01a83e903c221820dfc565037d0716019813e837f06fc35f8033073600d411b813f035e17ec53584fb06fe0bc40d982ad036a007a0dfc1c50b02160c01981ff05c100ce2bf8035073600cc15681bf03da0e0415b862b16de22520f6c57f038b0e6c40f41bf873615fc01a8033055a17842bf85db006a06cc0da40338066032611482fc806706fc01980a50c5a233c0f582548067071416281bf006a17742c880330c86089410780c910c20c44229816f03c3278c41041c58b22118c01a866f0ffd06fe01a857f0bba0e6c2c884630702114c22b81bf0ffe0fa40d48271040e165c3ea41bf8cde2ea20dac46b0cbe145c5ea41b383420ab40ce41af82e20a841864107806a041c150892914d504fe2b783c30d7e235a08cc439004613f41ff83bc803f17ec0da83c90049006601a8019003e00ec2c880c988c619ba00fc2fd0032007c08982f90d7e00d411b80c90736118c11b81af0ad628f43c0826b0fa20bc464d82ac822708dc35f830b02f205941c48be281931afc089401f803e1afc11b80c90227089c18582cd09de033611282588193007c17e81eb046e0e6c01a80c9055a14ac1d9856b05fa08dc35f813f051a0c2c059817909f60d7c1948344819300d400c801f05fa07ac2d180c904d6118c51e8035032a1f42064cc110f01007e00c839b006a007c24483810b46)))) (q (q (ReplayFast.packedGroup 6 0x1f60048061161e062c46c859100fa0266135878080fb0aa435d81ad04d6252c5f6803c80c300040df806100ef00d40e3406180c201ec034c001037e15940cb86391136241c3ea88590576293a030c07b000206fc004818b0ffe00d42838061014e189415980a305ba1fdc46c8591188e19fc1d887ee80c3000401a8507001214340c588d90b2224d45de83170fde15bc011806b076a065c1e78b03193e118c3ea829d0d09013e1688312808704ac082403f953a06b4532403382ba02da000c10900010036159858680030004006803f0012010c01980610132083c2b281cf030a077c075804f028220ac03b8be1079601a40d84061814a087c0068009000200cc021803f0fde02343ff81df00c21644052876d174a029c58787bd0c4e061433f893303560f744694061801a00240198043007e1fbc0528001011a1ffc3b68ba5014e087c58787bd07ba06ac0ef818500c20a5c313850d0ab6148c18b8103146e1474130893301e619fc588807d13890296000800d0012010c019808d0ffe00340218033030a077c05280a700c2249c09a80f8814b003401f87ef0fda1d4402180330002002404dc47504ad02663ff808d8b36264a01fc00d01a61db413587bd021a087a006c001008600cc004800d007e02342cd803a811b264c01d403f814a003601f8001001200cc00681cf0362216407b82391785003600680c6807f0004004800f008600cc0468099007e166c5d4403f807e029c4c981b2807f0f9401f803a8133002400080330086003c2b78151004624a4053809b0b3a165404c80da8137008c2b7815108ea026c06dc1cf036102360a8808d014b09b406f408d811a24a4053408d8046077c31381850ade11d405285910b3a165433f8099039e083c428808c813311d4286855500262ac42748099076a0c5c03540a58046077c0c2856f0e1e20ac04d81cf041e03ac0a0804e8137155456b831709d20ed4035c36905be0d8a021c043014a026c03587bc8137026c05285108137010c05080a50086036c31282b30066028c0c281df0cfe27142d985a50136069a06dc0a7001200cc05287bd0316065c20680d30fde0d045de82e281a706a45c040a58086003c050c2af1209026e19880a3086e0a1c60d40438066000400480a5008600ec2cd800f007e0f94136824310f6046a021c0a5001e24a404d8009000200cc052800f0142029c0d48197081a010c410802303620654069409b8012000401980a5001e028404d80dc814b00cc0008009014a1db413587bd019e1ffc2cd803e814b00040048033014a028406d80dd94de029a06dc09b0ffd02963ff80090066166c3de818b032e10344e185550149026e2cd8994806700cc04d822b001d02b618d816b15ae11c40c8409b80660004004822b0f7a2c3c11587bd05262a344758185032e06a420680ad0136029c31280da8137026c4ed80cd8e1e1fba056c1a905260614155868505b602e406e409f8326117a025c31f15ad00ce019826d0066027c3c0804b01b2003a052c20f05c1012e04f87810066000400480a7001e067402584750696092c410409f80660004004809f001e18b4165819d01b205bc509876a80e30364038409f814e003c1168bf7013e30843b8409f8696031a01fc995014d00ce00080090ffe00cc01f809f0c5a03c4509837d06a5027e4ac8032807f029c5e080a704d602943de40338eda00fc05380d90ffe00cc23d81a90cd6191416187d4806723ac3de876d007e029c3ff80330faa08f43228215013e15542ad81b70cc5027e206876d0ea219ac23b83f10e1e1fbc1a0809d0c162ecc1b9403391d604b40198295013e26ac0e1829f03ee00c40664033825a028c019403f8ffe11cc01f834b17ea1fba01fc7ff0f7a02b404d803e815b1ffc47587bd015a059c0ad80f700a10186312868100c22712046c20f011a03ae0e781f481bf06a401e40dd843a098c027823909b1036e33f8933043a098c046c04f04721d0a035ca990c4e0614546819b09521a02019c0dd02ce0332000c1090001009e0ec822e8043009c3dd4019892a0662000c035000209b400c400180d6006404681a9000200843b48411006610cc06d897d058605ea06dc62d01b60b442024033811a00843b4801900d600040d480fb119618b4206803301be0d0c128815710b1033e1688a6e804309a400c4001835209a43b4862d033a10440f18a0101ee097413088cb1722042c01984270eaa0c9401080cf00d2073400081e914cd023600c800f125201ae01a8019014e09b4004806b01d609a402a8769011a111407f810d82062f3207fc01901d60024053806b04da015404684450b3603dc09283c301fe0d14337818108c61204086805081ff06a41078b91057903ae03580a718460024075885301ee1cdc02188210872008c5ab8c2880870d1c18d834100860582075c009011a03dc39b8125018e04640d2408d8ab60c6c4494077841e15ca035c019014e09b4004806b021601dc02a8125001e067408180f7090a014422283c917ea118c24081450a0901de0048019184601aa036c3c302da1512035c125014e09b40358749047e06a4007819d07b20cbc0bf8533088901ae053819700d601b4410855b00ed01ae035848117ea03fc0fc80c680d701ac007406d845a10e41e1806d0a8901de152807706f6023418840cd825a) (q (ReplayFast.packedGroup 6 0x5442480a702760a4c16481290d760104231800d00320d0c21f802b004a210445d814303b9009622a80248057184c580402584ee106a00cc0a70d76002c1648463052604ec01c400d83b2003200ac0010c860054005800911d600f41a3802b006e00fc3b087810fa200645d28229033a16440fd8031004a0ac201fc0090636156c005813b05260b2435d811708c60bd40c483f30ed2024c05c808f007d00ae0058009005600343e88159062500f60058037007a20843e8856f033a2d2201ec00b02760a4c16486bb08c60bd43e0803987720ed4274814312c900de005802a801b04ec149800c80571ffc011c3490f79005600080090c86002c00a89e1004600ac09581050a0e0262016c4b10d2100ae005800100121ffc03980650526141c04a8600804700244f0831b001602fc20980190b2201ec3ff81970a0e0aac5ae89e4802b002c000864311d6007c587826b0029007e03d80cc803300242ad800b0d1a02b200ac00b0f02004e094803c801b0b2435d83bb00860c240ee8173026600da005c00900c2003400081bf018a0164378800d000206fc06280590016236c2d48015002602fc1a18019003e059410486c4803f016400682fd0d7e08dc0d7803500020c2c3e282d705aa0f2405a802304ea141400f849507fa02f401c8c5d1401008e000837f06ea07bc635401988221afc01a84270c76049c19484c502f2065400c832d1551005600686bf006a016400083c3027e05540e2843306ea15fc2d084ff1836059427c82748017003402c8001037e031411b800b032a04ba005c00d000206fc06280590d7e08dc0d78013006a01bc3f4880f0ec2002400a88210016008c19487c510a60b344fd81fd01020042011c0090636011c16682bb001215542868523122e16742ca81d701ca072200ac2fd0d7e08dc0d780930ade1734166830b121623f40a180b1002a0302009c001001a06fc062807b00a900360068023002500a603d877680472d7c000401380520164011800d00561bc40a58001001214342aa8013048a2424407884903c21fa4257804b005a2082025c237184100ae01480bf00b2008c46d8001037e003405387ff0822094c14b842302ea00ac31c8859029a06c45c8893310560e4c13c812f0cea011c1448a59004900ae3a887ed02960004004850d095e0914015802d0fdd00ae00080090aaa14343258751014e052c1a3856f00561fdc25c8adb09ce0e142df83b50be6164404081148057104431d8429005609542038189062e24d2015cc3704a500a602c802912120752014c00100b2008c0da814e804700340008b5f0012003400080290126277c011802b00821f9c410402b80520024006802b029611d404986c913be02fc01183e514b608cc27283cd0962012c21f834304062062025c3b5000215bc02589210652214a025c2370d762ab42fe83070afe08440f7402b80120034014809313be008c02c82a3104211d404986c9054605a44294029801201840118059001200a43c080fd0c4e0a8c35d80910d02164446c818904a100a603d802380020f94321800919160164313802310d60162011c00107ca190c004800d0fda1d4404d87ef0ade008c23a80930d921fdc02c8297084600a419f809710b204f406882788053052c004800107ca190c3f68751013611d428685550246012c0808a5b0466139401580290c1203841e0868f0185008e02c8627000201cc435800107ca190c0068059084600041f2864300121fb43a8809b0fde15bc01182b50002192c1f2864300121fb43a8809b0fde11d42868123158e099c18b806b076a2c0c0cb400d814a0032030c9250001003602c8061054201a4006884905a22fa2006c2a104861aec0dc82d10566003434283b102f901a603080690de20162034c06900b20184150894c80d301a440780090aaa1434009805900c20a840418a8300ee0624128860d066a20844f189ff07a6083203bc05900120a845de882110d6183419a406980b200240308069031203b2034c6bb0c4e0a8446c85910d020b9c0d68c3c80c3016400081bf01421ffa02cc00100120164030803504e50186052806100b2028a030c0a500b200040df807680b30004004892500b21efc3a6800100c200240df87d10f7a024428680690ed2052c0738021095e09140638ba5005b311c016808d0002192c00481f106ae0214305820107b601e41b680e31611031e04882370d761f042b78b2d000200242aa88d9019616442ce85fd0bea0ed42df80c709cd02362e080c280d3016400081bf024101660308059011a002202cc0610012062c00081bf04d6104c0348b0f01321dbc07e80e901ce00f435d88d90042183431d85910b3a1654325867f0ef2118c25c8c4700b101a603d8001037e00240c5819700d2103462383450fde15bc01188a3122e029c18b88e480fb09ac0394061800201f4030403383da00ca02ec15300b901860308001037e1ef43e886bb0552002401a80910aaa01d43e3804b0e9a034c0c480db0f8225940ae838881b7063418d89e30b2216540c38182809711c42ce804a81a708dc00080090122155401a86bb11b22ef406585910b3a1f040c3856f0bfa17d41da85bf09c6031e19d89d4816f18e40a34061800201f403040a5800201f6492800880930aa4024406180fa01840008b0f00820262051c26b00a9) (ReplayFast.packedGroup 5 0x2bc005812b020a07641a9860d173e232c19485e900620a9a002c02504d6002c1c780010c7e00940018009017e04ac01481d9005600b43dd84af003600cc00283e9164e16643e4863b000e0db4029877e800f000c0058001096a2abc27282bb0286021a002c00100120094001800b017e00b43dd8033003612bc09582ef0022119c23b836d06b2014c0a986dd0e0e1c4c3e2821b010e057412d80b1000a00bc02e8327003a0bcc1c44005802e03040038005122d00ce1f88008805b04ac1678033010d00ae05b80008053013c3a64025801600940248012804b000401280090a1a002c0958011000601ec3bb87490f0218fc1c7876903b21c4451e846308ce11dc64f801b095e21ec1f883a706ae0dac02987030f8a021c0ae825b00a200ac08786e31316020c014402b80fe02aa014c003001600042068c4715b62d943b885bf00c60e240f28212804b002c0ec8015832604ba008c3e5002a000e0018011004a00a40534003804a000400886430016000c01587bd023a00040088643018a00ae012802982e2002c09586bf12c9000e00080110c8600b4062802500160674118824f000621ac3ea860f01dd00960158025002200d43e3826b005100d6012802d80160322015c025001603240158acf000100ae015805504d600d43e8402b80f6009600880010c8603140008011159e029a00dc2c70b86058a008c01b001608b4387801b001603640088025001e00240cb840d0682027421a87ef00b603540fe80a9000200242ad87510fda10d431f8339188a14ec0bb85c10416015c18b8407057e03d200dc001002201cc13680250022006c015856f08660f0c005822d0fda1fdc016832f191900b6000863f001214342aa834506be0c5c29185910b2616642fb85bf02c614f434884bf029100ae219800b07ba00ac0ce820680570004013c1cb00e5006e008800100e62c3c00d826d001606743168255008a000200dc00f0f79004603d86bf001608b400080250c7e0044219813f00da16fc0164011804a0044000800900160e3c3e087bf0e9a08b431f82fd005604ac083866907e2164401387c9067227ec0598c450b7e081400d83ea804f0d0c00086bf084e0f7431d841b017612c434886950b7e0aec01b4011804a000435f8009001609ac3b787710ab6009c3b5823d0056143401c8779193e08044fd83d71766004201cc00b0d7e00ac1a180270ed608b421383dd0c76106c05d84b100021afc31f86910d2a21ec2df82bb0b2200de63584f3061500ae17e822d0aca216409781eb0179009600081bf018a01ec01a8781006a002c1c7801984d61f4200ac00d178a0002006c0010016))) (q (q (ReplayFast.packedGroup 4 0x6e51280008033088c000401780be000200ac9710001004e4e5800080231a5c000400d91920002005c517000100260d18000800f15ac000400583420002001c62b0003000c0df800080070044004800300f6029a001c009000600040058005032e311c475801e800b004c00480170f7a000c000800b000a00343ea81970c960052002c001000a000c5af8006802f002c06c401380f60022006c62500160a6a004c009000201f4006800b04d6004a006c0050002000c5af80988013004400480a700161f1c114800516de0d52004c0090f7a002c00683490ffd003600180050016284c0f387d48013002c004813b071e0032004c00900060014005838f0fa2284c06b8020801b1aec03a400580220014053800b0002003415582b30c4a06fc4da85070045005604f840d09720d0434885bf0ce900360068005000e2634000400d801a09a40028007001a1644000863f000609f40058015161e065c25c8c470d221fbc2df85e2802b002c1168014801b00340028011014e002c038800d01120002006c0050022029c00580f10f79001e00081bf0ffd00160088005100a002c0038005101e00140058011100a013c3df807b005a04443eb4005800a1994001800b001a001e15982c8800b0094002800b002221240278018800b00440028025017e) (ReplayFast.packedGroup 2 0xc12880170012022c005819f173d0006009801d000e0224000800d0189002600580088003004c000803b002a0072000c01300022f140534001803e000400e8005000e2e4a006c98d0b22003200fc01300e609b4009801f003a008600a87fe803f00745af80ce803b009c009c007046e004a000c11f0001)) (q (ReplayFast.packedGroup 1 0xc07b8005035209844658755000e019a001c00f00261db458787bd000206a400180a7000e00245e080208007004c00180110822013400d4009800a) (ReplayFast.packedGroup 0 0x190002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478369 : (runProg 6 (evenMask 217) (s2478369,get4 s2478369 0) p2478369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h81 h84 h91 h120 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2478369 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4078,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1145 7),Z2164,(R u57 Z2924 57)⟩,⟨(R Z410 u137 137),(R Z1494 u89 89),Z2348,Z3206⟩,⟨(R (R Z678 u30 30) u142 142),Z1646,Z2483,Z3506⟩,⟨(R u81 (R u65 Z843 65) 81),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2732 101),Z3958⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4112,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1210,Z2220,(R u121 (R Z2945 u89 89) 121)⟩,⟨Z478,Z1538,Z2372,Z3258⟩,⟨(R u7 Z713 7),Z1732,Z2560,Z3668⟩,⟨(R u84 Z905 84),Z1957,(R Z2776 u56 56),Z3979⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4132,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1254 57),Z2276,(R u57 Z3110 57)⟩,⟨(R (R Z568 u44 44) u140 140),Z1557,Z2401,(R Z3313 u124 124)⟩,⟨(R u71 Z751 71),(R (R Z1813 u67 67) u97 97),(R (R Z2620 u59 59) u179 179),Z3825⟩,⟨Z1051,Z2052,Z2817,Z4022⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4156,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),Z2325,(R u121 Z3150 121)⟩,⟨Z602,(R u91 Z1591 91),Z2450,Z3384⟩,⟨Z790,Z1866,(R u84 Z2677 84),Z3935⟩,⟨(R (R Z1100 u30 30) u150 150),(R u121 Z2102 121),(R u120 Z2889 120),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1158 71),Z2168,(R u57 Z2928 57)⟩,⟨Z446,(R Z1499 u89 89),Z2356,Z3210⟩,⟨Z689,(R Z1655 u92 92),Z2487,Z3550⟩,⟨Z864,(R u37 Z1913 37),(R u101 Z2740 101),Z3964⟩⟩,⟨⟨⟨Z261,Z4116,Z261,Z261⟩,(R u84 Z1219 84),Z2251,(R u121 Z2980 121)⟩,⟨(R (R Z487 u66 66) u73 73),Z1542,Z2376,Z3262⟩,⟨(R u7 Z722 7),Z1750,(R (R Z2567 u58 58) u178 178),Z3701⟩,⟨(R u84 Z1009 84),(R u37 (R u7 Z1973 7) 37),Z2784,Z4005⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4138,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1331,(R u37 Z2285 37),(R u57 Z3117 57)⟩,⟨Z577,Z1569,Z2412,Z3321⟩,⟨Z768,Z1819,(R Z2642 u83 83),Z3895⟩,⟨(R u81 Z1060 81),(R u120 Z2057 120),(R u120 Z2833 120),Z4026⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4167,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u60 (R u28 Z1407 28) 60),Z2333,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z625 u5 5),(R u91 Z1597 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3390⟩,⟨Z796,Z1870,(R u120 Z2685 120),Z3942⟩,⟨Z1119,Z2124,(R u120 Z2896 120),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4101,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2932 121)⟩,⟨Z452,Z1530,Z2362,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z695,(R u37 (R u1 Z1672 1) 37),(R u57 Z2499 57),Z3613⟩,⟨(R (R Z885 u17 17) u20 20),(R u101 Z1934 101),Z2753,Z3969⟩⟩,⟨⟨⟨Z287,Z4120,Z287,Z287⟩,(R u120 Z1223 120),Z2258,(R u121 Z3036 121)⟩,⟨Z493,Z1546,Z2382,Z3294⟩,⟨(R u71 Z736 71),(R (R Z1761 u66 66) u97 97),Z2590,Z3746⟩,⟨(R (R u84 (R Z1020 u83 83) 84) u92 92),(R u101 (R u71 Z1999 71) 101),(R u120 Z2792 120),Z4010⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4142,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1336 u89 89) u92 92),(R Z2299 u173 173),(R u121 Z3132 121)⟩,⟨Z585,Z1581,Z2420,Z3327⟩,⟨Z774,(R (R Z1843 u44 44) u164 164),(R Z2646 u83 83),Z3909⟩,⟨Z1076,(R u57 Z2070 57),(R u120 Z2839 120),Z4032⟩⟩,⟨⟨Z386,Z1447,Z2340,Z3188⟩,⟨Z641,(R u28 Z1611 28),Z2468,Z3430⟩,⟨Z800,(R u37 Z1885 37),Z2700,Z3948⟩,⟨Z1123,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2903 120),Z4068⟩⟩⟩,⟨⟨⟨⟨Z156,Z4106,Z156,Z156⟩,Z1196,Z2203,(R u121 Z2937 121)⟩,⟨Z458,Z1534,Z2368,Z3241⟩,⟨Z700,Z1724,(R u121 Z2525 121),Z3661⟩,⟨(R u81 Z895 81),(R u101 Z1938 101),Z2770,Z3973⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4128,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u120 (R u84 Z1227 84) 120),Z2267,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u91 Z529 91),Z1552,Z2388,(R u120 Z3304 120)⟩,⟨(R u71 Z745 71),Z1773,Z2594,Z3820⟩,⟨Z1025,Z2029,Z2796,Z4016⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4148,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1386 91),(R u101 Z2311 101),(R u121 Z3142 121)⟩,⟨(R Z597 u92 92),(R u91 Z1586 91),Z2430,Z3357⟩,⟨Z779,Z1848,(R u60 Z2655 60),Z3923⟩,⟨Z1088,(R u57 Z2083 57),Z2858,Z4053⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z1471 u30 30) u157 157),Z2344,Z3200⟩,⟨Z652,Z1635,Z2474,Z3495⟩,⟨Z804,(R u101 Z1892 101),(R u37 Z2714 37),Z3952⟩,⟨Z1127,Z2150,(R u120 Z2909 120),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4079,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u7 Z1146 7),Z2165,(R u57 Z2925 57)⟩,⟨Z440,(R Z1495 u89 89),Z2349,Z3207⟩,⟨Z681,Z1647,Z2484,Z3524⟩,⟨(R u81 (R u65 Z847 65) 81),Z1905,(R u101 Z2734 101),Z3959⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4113,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1213 84),Z2221,(R u121 Z2977 121)⟩,⟨Z479,Z1539,Z2373,Z3259⟩,⟨(R u7 Z714 7),Z1734,(R (R Z2562 u58 58) u178 178),Z3670⟩,⟨Z908,Z1958,(R u120 Z2780 120),Z3999⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4133,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1288,(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨Z573,Z1562,Z2408,Z3317⟩,⟨Z758,(R (R Z1814 u67 67) u97 97),Z2632,Z3854⟩,⟨(R u81 Z1054 81),(R u120 Z2054 120),Z2824,Z4023⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4157,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R u91 (R Z1392 u83 83) 91) u92 92),Z2329,Z3155⟩,⟨Z605,(R u91 Z1592 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3385⟩,⟨Z791,Z1867,(R u120 Z2679 120),Z3937⟩,⟨Z1104,(R (R Z2112 u73 73) u97 97),(R u120 Z2890 120),Z4058⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4091,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u71 Z1163 71),Z2169,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z447,Z1527,Z2358,Z3211⟩,⟨Z690,(R Z1657 u92 92),Z2488,Z3583⟩,⟨Z882,(R Z1931 u166 166),(R u101 Z2742 101),Z3965⟩⟩,⟨⟨⟨Z264,Z4117,Z264,Z264⟩,(R u84 Z1220 84),Z2253,(R u121 Z2981 121)⟩,⟨(R (R Z488 u66 66) u73 73),Z1543,Z2378,Z3263⟩,⟨(R u7 Z723 7),Z1752,Z2586,Z3703⟩,⟨(R u84 Z1012 84),(R u37 (R u7 Z1974 7) 37),Z2788,Z4007⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4139,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1332,(R u37 Z2287 37),(R u57 Z3118 57)⟩,⟨Z579,(R Z1574 u27 27),Z2414,Z3322⟩,⟨Z771,Z1822,(R Z2643 u83 83),Z3897⟩,⟨(R u81 Z1062 81),Z2059,(R u120 Z2834 120),Z4027⟩⟩,⟨⟨(R u71 Z368 71),(R u60 (R u28 Z1410 28) 60),Z2335,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z628,(R u91 Z1598 91),Z2462,Z3413⟩,⟨Z797,(R u37 Z1873 37),(R u120 (R u84 Z2686 84) 120),Z3944⟩,⟨Z1120,Z2126,(R u120 Z2897 120),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4103,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1177 u83 83),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨Z453,Z1531,Z2365,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z696,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3632⟩,⟨(R u84 (R u81 Z891 81) 84),(R u101 Z1935 101),Z2758,Z3970⟩⟩,⟨⟨⟨Z293,Z4121,Z293,Z293⟩,(R u120 Z1224 120),Z2260,(R u121 Z3037 121)⟩,⟨Z497,Z1547,Z2383,(R u120 Z3298 120)⟩,⟨(R u71 Z739 71),(R (R Z1762 u66 66) u97 97),Z2591,Z3756⟩,⟨(R (R u84 (R Z1021 u83 83) 84) u92 92),(R u101 (R u71 Z2000 71) 101),(R u120 Z2793 120),Z4011⟩⟩,⟨⟨⟨Z334,Z4145,Z334,Z334⟩,(R (R Z1337 u89 89) u92 92),(R u101 Z2304 101),(R u121 Z3136 121)⟩,⟨(R Z593 u92 92),Z1582,Z2421,Z3328⟩,⟨Z776,(R (R Z1844 u44 44) u164 164),Z2647,Z3915⟩,⟨Z1077,(R u57 Z2074 57),(R u120 Z2841 120),Z4033⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1468 u30 30) u157 157),Z2341,Z3193⟩,⟨(R (R Z646 u69 69) u73 73),(R u28 Z1612 28),Z2470,Z3445⟩,⟨Z801,(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37),Z3949⟩,⟨Z1124,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2906 120),Z4069⟩⟩⟩,⟨⟨⟨⟨Z159,Z4107,Z159,Z159⟩,(R (R Z1204 u20 20) u56 56),Z2217,(R u121 Z2939 121)⟩,⟨Z459,Z1535,Z2369,Z3247⟩,⟨Z702,Z1726,(R u121 (R u81 Z2529 81) 121),Z3663⟩,⟨(R u81 Z899 81),(R u101 Z1939 101),Z2771,Z3974⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4129,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u120 Z1228 120),(R Z2270 u124 124),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u91 Z538 91),Z1553,Z2389,(R u120 Z3305 120)⟩,⟨(R u71 Z746 71),Z1787,(R (R Z2615 u59 59) u179 179),Z3821⟩,⟨Z1032,(R Z2034 u56 56),Z2799,Z4018⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4151,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R u101 Z2313 101),(R u121 Z3143 121)⟩,⟨(R Z598 u92 92),Z1588,Z2432,Z3359⟩,⟨Z785,Z1852,(R u60 Z2661 60),Z3925⟩,⟨Z1089,Z2086,(R u120 Z2886 120),Z4054⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1472 u30 30) u157 157),Z2345,Z3203⟩,⟨(R (R Z673 u30 30) u142 142),Z1636,Z2476,Z3500⟩,⟨Z805,(R u101 Z1895 101),(R u37 Z2716 37),Z3953⟩,⟨Z1128,Z2154,(R u120 Z2910 120),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z43 1),Z4085,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1148 7),Z2166,(R u57 Z2926 57)⟩,⟨Z441,(R Z1496 u89 89),Z2353,Z3208⟩,⟨Z682,(R Z1653 u92 92),Z2485,Z3525⟩,⟨(R u81 (R u65 Z856 65) 81),(R u37 Z1907 37),(R u101 Z2736 101),Z3961⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4114,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u120 (R u84 Z1215 84) 120),Z2222,(R u121 Z2978 121)⟩,⟨Z482,Z1540,Z2374,Z3260⟩,⟨(R u7 Z719 7),Z1737,(R (R Z2563 u58 58) u178 178),Z3689⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),(R u37 (R u7 Z1962 7) 37),(R u120 Z2781 120),Z4001⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4134,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 Z1302 28),(R u37 Z2281 37),(R u57 Z3112 57)⟩,⟨Z574,Z1563,Z2409,Z3318⟩,⟨Z761,(R (R Z1817 u67 67) u97 97),Z2637,Z3866⟩,⟨(R u81 Z1056 81),Z2055,(R Z2829 u56 56),Z4024⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4160,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2330,Z3158⟩,⟨Z609,Z1594,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3386⟩,⟨Z794,Z1868,(R u120 (R u84 Z2680 84) 120),Z3939⟩,⟨Z1108,Z2117,(R u120 Z2892 120),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4093,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1165 71),Z2170,(R u121 Z2930 121)⟩,⟨Z450,Z1528,Z2359,Z3225⟩,⟨Z691,(R Z1658 u92 92),(R u57 Z2490 57),Z3609⟩,⟨Z883,(R u101 Z1932 101),(R u101 Z2746 101),Z3966⟩⟩,⟨⟨⟨Z267,Z4118,Z267,Z267⟩,(R u120 (R u84 Z1221 84) 120),Z2254,(R u121 Z2982 121)⟩,⟨(R (R Z490 u66 66) u73 73),Z1544,Z2380,(R u120 Z3292 120)⟩,⟨(R u7 Z725 7),Z1755,Z2588,Z3743⟩,⟨(R (R u84 (R Z1017 u83 83) 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R u120 Z2790 120),Z4008⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4140,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1333,(R u37 Z2290 37),(R u57 Z3123 57)⟩,⟨Z581,(R Z1578 u27 27),Z2415,Z3324⟩,⟨Z772,(R (R Z1839 u44 44) u164 164),(R Z2644 u83 83),Z3903⟩,⟨(R u81 Z1067 81),Z2064,(R u120 Z2836 120),Z4028⟩⟩,⟨⟨(R u71 Z369 71),(R u60 (R u28 Z1413 28) 60),Z2336,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z629,Z1603,Z2463,Z3424⟩,⟨Z798,(R u37 Z1879 37),(R u84 Z2689 84),Z3945⟩,⟨Z1121,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2899 120),Z4065⟩⟩⟩,⟨⟨⟨⟨Z141,Z4104,Z141,Z141⟩,Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨Z456,Z1532,Z2366,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z698,(R u37 (R u1 Z1678 1) 37),(R u121 Z2519 121),Z3635⟩,⟨(R u84 (R u81 Z892 81) 84),(R u101 Z1936 101),Z2760,Z3971⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4122,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u84 Z1225 84),Z2262,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R Z514 u27 27),Z1548,Z2385,(R u120 Z3299 120)⟩,⟨(R u71 Z740 71),(R (R Z1763 u66 66) u97 97),Z2592,Z3757⟩,⟨(R (R u84 Z1022 84) u92 92),Z2011,(R u120 Z2794 120),Z4012⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4146,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1338 u89 89) u92 92),(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨(R Z595 u92 92),(R u91 Z1584 91),Z2424,Z3352⟩,⟨Z777,Z1845,(R u60 Z2649 60),Z3918⟩,⟨Z1082,(R u57 Z2076 57),Z2843,Z4050⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1469 u30 30) u157 157),Z2342,Z3198⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2472,Z3469⟩,⟨Z802,(R u101 Z1889 101),(R u37 Z2710 37),Z3950⟩,⟨Z1125,Z2144,(R u120 Z2907 120),Z4070⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z4108,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1207 u20 20) u56 56),Z2218,(R u121 Z2940 121)⟩,⟨Z460,Z1536,Z2370,Z3251⟩,⟨Z703,Z1728,(R u121 (R u81 Z2532 81) 121),Z3665⟩,⟨(R u84 Z901 84),(R u101 Z1940 101),Z2772,Z3975⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4130,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1242 57),(R Z2273 u124 124),Z3105⟩,⟨(R (R Z541 u67 67) u73 73),Z1555,Z2392,Z3306⟩,⟨(R u71 Z748 71),Z1791,(R (R Z2616 u59 59) u179 179),Z3823⟩,⟨(R (R Z1046 u5 5) u17 17),(R u120 Z2049 120),Z2804,Z4019⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4152,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),(R u101 Z2316 101),(R u121 Z3144 121)⟩,⟨Z599,Z1589,Z2434,Z3372⟩,⟨Z787,Z1854,(R u120 Z2674 120),Z3927⟩,⟨Z1095,(R u121 Z2093 121),(R u120 Z2887 120),Z4055⟩⟩,⟨⟨(R u1 Z401 1),Z1475,Z2346,Z3204⟩,⟨(R (R Z676 u30 30) u142 142),Z1641,Z2479,Z3501⟩,⟨Z806,(R u101 Z1896 101),(R Z2722 u181 181),Z3954⟩,⟨Z1129,Z2156,(R u120 Z2911 120),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z44 1),Z4087,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1149 7),Z2167,(R u57 Z2927 57)⟩,⟨Z444,(R Z1498 u89 89),Z2354,Z3209⟩,⟨Z683,(R Z1654 u92 92),Z2486,Z3545⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),(R u37 Z1910 37),(R u101 Z2738 101),Z3962⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,(R u120 Z1217 120),Z2250,(R u121 Z2979 121)⟩,⟨Z485,Z1541,Z2375,Z3261⟩,⟨(R u7 Z720 7),Z1749,(R (R Z2565 u58 58) u178 178),Z3696⟩,⟨(R u84 Z1008 84),(R u37 (R u7 Z1971 7) 37),(R u120 Z2783 120),Z4002⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4135,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2284 37),(R u57 Z3116 57)⟩,⟨Z576,Z1568,Z2411,Z3319⟩,⟨Z762,Z1818,Z2641,Z3868⟩,⟨Z1058,(R u120 Z2056 120),(R Z2830 u56 56),Z4025⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4161,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1406 28),Z2332,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z618,Z1595,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3388⟩,⟨Z795,Z1869,(R u84 Z2683 84),Z3941⟩,⟨Z1112,Z2122,(R u120 Z2894 120),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4099,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2931 121)⟩,⟨Z451,Z1529,Z2361,Z3231⟩,⟨Z694,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3610⟩,⟨Z884,(R u101 Z1933 101),Z2748,Z3968⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4119,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1222,Z2256,(R Z2998 u124 124)⟩,⟨(R (R Z491 u66 66) u73 73),Z1545,Z2381,Z3293⟩,⟨(R u71 Z733 71),(R (R Z1760 u66 66) u97 97),Z2589,Z3745⟩,⟨(R (R u84 (R Z1018 u83 83) 84) u92 92),(R u101 (R u71 Z1997 71) 101),(R u120 Z2791 120),Z4009⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4141,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1335 u89 89) u92 92),(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨Z583,(R u91 Z1580 91),Z2418,Z3325⟩,⟨Z773,(R (R Z1842 u44 44) u164 164),(R Z2645 u83 83),Z3907⟩,⟨(R Z1073 u69 69),(R u57 Z2067 57),(R u120 Z2837 120),Z4029⟩⟩,⟨⟨(R u71 Z370 71),(R u28 (R (R Z1415 u20 20) u27 27) 28),Z2339,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z635,Z1606,Z2465,Z3427⟩,⟨Z799,(R u37 Z1880 37),(R u120 (R u84 Z2692 84) 120),Z3946⟩,⟨Z1122,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2901 120),Z4067⟩⟩⟩,⟨⟨⟨⟨Z152,Z4105,Z152,Z152⟩,Z1184,Z2201,(R u121 Z2936 121)⟩,⟨Z457,Z1533,Z2367,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z699,Z1712,(R u121 (R u81 Z2523 81) 121),Z3645⟩,⟨(R u84 (R u81 Z894 81) 84),(R u101 Z1937 101),Z2762,Z3972⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4123,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u120 (R u84 Z1226 84) 120),Z2264,(R u121 Z3039 121)⟩,⟨(R u91 Z525 91),Z1550,Z2386,Z3300⟩,⟨(R u71 Z742 71),Z1765,Z2593,Z3810⟩,⟨Z1023,Z2022,(R u120 Z2795 120),Z4015⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4147,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1339 u89 89),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨(R Z596 u92 92),(R u91 Z1585 91),Z2427,Z3353⟩,⟨Z778,Z1846,Z2650,Z3921⟩,⟨Z1083,(R u57 Z2080 57),Z2847,Z4051⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z1470 u30 30) u157 157),Z2343,Z3199⟩,⟨(R (R Z651 u69 69) u73 73),Z1634,Z2473,Z3488⟩,⟨Z803,(R u101 Z1891 101),(R u37 Z2712 37),Z3951⟩,⟨Z1126,Z2148,(R u120 Z2908 120),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u84 Z184 84),Z4109,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1209 84),Z2219,(R u121 Z2942 121)⟩,⟨Z461,Z1537,Z2371,Z3257⟩,⟨Z704,Z1729,Z2541,Z3666⟩,⟨(R u84 Z903 84),(R u101 Z1941 101),Z2773,Z3978⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4131,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1245 57),(R Z2275 u124 124),(R u57 Z3106 57)⟩,⟨Z546,Z1556,Z2394,(R u120 Z3310 120)⟩,⟨(R u71 Z749 71),Z1799,(R (R Z2618 u59 59) u179 179),Z3824⟩,⟨(R u81 Z1050 81),(R u120 Z2051 120),Z2806,Z4020⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4153,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R u91 (R Z1390 u89 89) 91) u92 92),(R u101 Z2317 101),(R u121 Z3149 121)⟩,⟨Z600,(R u91 Z1590 91),Z2435,Z3382⟩,⟨Z788,Z1865,Z2676,Z3929⟩,⟨(R (R Z1098 u30 30) u150 150),(R u121 Z2096 121),(R u120 Z2888 120),Z4056⟩⟩,⟨⟨(R u1 Z405 1),Z1477,Z2347,Z3205⟩,⟨(R (R Z677 u30 30) u142 142),Z1642,Z2482,Z3505⟩,⟨Z808,(R u101 Z1901 101),(R u101 Z2729 101),Z3955⟩,⟨(R u7 Z1139 7),Z2161,(R u57 Z2923 57),Z4077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478369 ok2478369)
