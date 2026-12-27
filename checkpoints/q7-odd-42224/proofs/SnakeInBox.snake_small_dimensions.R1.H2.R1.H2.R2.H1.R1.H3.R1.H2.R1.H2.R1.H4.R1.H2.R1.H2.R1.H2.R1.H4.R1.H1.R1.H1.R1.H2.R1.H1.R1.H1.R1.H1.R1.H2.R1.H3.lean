import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2331718 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116560715481146) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959775267) (lf 794711) (lf 8389615675)) (node (lf 1187857) (lf 12148170899) (lf 53332690051105) (lf 3457297)) (node (lf 2214797321) (lf 139100906021045) (lf 8121098345) (lf 3490145)) (node (lf 2617548835) (lf 1925339) (lf 13577312605488510992464) (lf 16107044871))) (node (node (node (lf 4630814725) (lf 15301640259) (lf 4630814725) (lf 4630814725)) (lf 1351139265060569100) (lf 1794139) (lf 1711436586065690716)) (node (lf 10134659219) (lf 103915996995733) (lf 1153045214430625952) (lf 3227943)) (node (lf 3959644179) (lf 105015911309487) (lf 7449976939) (lf 3482023)) (node (lf 29139809902597) (lf 1712335) (lf 1007735) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 16107044943) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 68725718605909) (lf 1720442135784439870)) (node (lf 5704687637) (lf 101717107957927) (lf 13134568224772871192612) (lf 3473717)) (node (lf 1302559) (lf 1728707) (lf 62129722662989) (lf 3441021)) (node (lf 30239321546787) (lf 5704933395) (lf 2056371) (lf 131952670539816))) (node (node (node (lf 106501) (lf 138552827412566) (lf 106501) (lf 106501)) (lf 132503030800529) (lf 139103053717709) (lf 3318163)) (node (lf 84023517438318590189256710) (lf 101716973658265) (lf 15637995687) (lf 3506497)) (node (lf 14966579351) (lf 663561) (lf 1080994218402152652) (lf 12482723847)) (node (lf 10920940892388331929636) (lf 990909030104334484) (lf 2023607) (lf 102266795671606)))) (node (node (node (node (lf 1597573) (lf 131953878499386) (lf 1597573) (lf 1597573)) (lf 102816082649251) (lf 712729) (lf 8255135803)) (node (lf 3288604689) (lf 12550824099) (lf 12986944728738600452128) (lf 3211543)) (node (lf 101715094462613) (lf 4228341815) (lf 16175145189) (lf 3424613)) (node (lf 15235063971) (lf 7315628109) (lf 13577312604388730732592) (lf 16912449543))) (node (node (node (lf 13221568645) (lf 16643981379) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 104576584825608357357961242) (lf 141304224768189)) (node (lf 14161240211) (lf 103915996881045) (lf 13060772240729089523746) (lf 3408169)) (node (lf 120409073868947) (lf 175926021586976) (lf 16040960235) (lf 3424627)) (node (lf 6778298373) (lf 1712209) (lf 1007699) (lf 138548666662936))) (node (node (node (lf 2751602697) (lf 16912449615) (lf 2751602697) (lf 2751602697)) (lf 401455) (lf 6510321741) (lf 141304224751857)) (node (lf 117110136283283) (lf 7010591510958326464662) (lf 130307766132933) (lf 3408183)) (node (lf 6375612447) (lf 6778691653) (lf 7584194637) (lf 3383707)) (node (lf 100616656707747) (lf 14295916691) (lf 1126035161941164210) (lf 102266661453876))) (node (node (node (lf 647199) (lf 138553498501216) (lf 647199) (lf 647199)) (lf 131953274978448) (lf 1826911) (lf 3416479)) (node (lf 100615985504407) (lf 833265998702641304) (lf 1108016365787955366) (lf 3195211)) (node (lf 2214846489) (lf 745551) (lf 7584211051) (lf 1597575)) (node (lf 10920940892388331913224) (lf 6376054807) (lf 141303956299961) (lf 13893025846)))) (node (node (node (node (lf 1597587) (lf 1597519) (lf 1597587) (lf 1597587)) (lf 128655344124075) (lf 6510256153) (lf 16846250171)) (node (lf 14026940553) (lf 1387137825643986964) (lf 141302345474257) (lf 3424537)) (node (lf 6789122479188201341064) (lf 516151) (lf 16175145129) (lf 3244399)) (node (lf 2751766563) (lf 15906513101) (lf 141303419347121) (lf 100065759117336))) (node (node (node (lf 1105927) (lf 14227767375) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 16846151899) (lf 1153060609606910140)) (node (lf 3556941843) (lf 846776247694688404) (lf 1925347) (lf 3244331)) (node (lf 6241394715) (lf 175926021586976) (lf 9224444023324234498218) (lf 3424633)) (node (lf 125906229436579) (lf 7584096337) (lf 679987) (lf 11274838056))) (node (node (node (lf 92918464454789) (lf 125358553464916) (lf 92918464454789) (lf 92918464454789)) (lf 3288670225) (lf 8389369941) (lf 141304157634800)) (node (lf 117110136283269) (lf 9076653869361651826838) (lf 1062977070778040484) (lf 3391803)) (node (lf 86441664369572614550798358) (lf 125908377182341) (lf 8389501005) (lf 10200743943)) (node (lf 12282290339) (lf 8043744303020015894674) (lf 8121147447) (lf 13893009460))) (node (node (node (lf 1433745) (lf 136355548954736) (lf 1433745) (lf 1433745)) (lf 3557187619) (lf 6376087639) (lf 3547567)) (node (lf 118209782210711) (lf 1531963) (lf 1108016365385072806) (lf 3424597)) (node (lf 2214797329) (lf 1695949) (lf 16175194287) (lf 14227767303)) (node (lf 6789194545579406164104) (lf 999917328870719638) (lf 1153058410315186360) (lf 125356540198966)))) (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 7315267621) (lf 991329) (lf 68727732019293)) (node (lf 1543675923) (lf 169328347742228) (lf 1013431976714698912) (lf 3391773)) (node (lf 828750302635278472) (lf 4228341815) (lf 136904835899561) (lf 3375473)) (node (lf 55528894275619) (lf 1695823) (lf 8892402629997261095088) (lf 10201194520))) (node (node (node (lf 1122439) (lf 15033172047) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 9224371956933029675162) (lf 7986864191)) (node (lf 29138736029701) (lf 11437512784544503578662) (lf 59930162520133) (lf 3522861)) (node (lf 1279072873855795220) (lf 680003) (lf 68726792478821) (lf 3219847)) (node (lf 125906229436549) (lf 132506252353681) (lf 2023635) (lf 116559507521576))) (node (node (node (lf 756683911430455428) (lf 123159664394326) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288670225) (lf 139103053766869) (lf 3195139)) (node (lf 47832447000599) (lf 136901614297269) (lf 15638225095) (lf 3375425)) (node (lf 10671579287) (lf 663623) (lf 139104396091621) (lf 12080021511)) (node (lf 26940786663461) (lf 117112149942421) (lf 2040055) (lf 125356405981236))) (node (node (lf 1433759) (lf 3691405331) (lf 123710025162911) (lf 3244303)) (node (lf 7896026205551422750854) (lf 9224227824150620029098) (lf 62129454227497) (lf 3359067)) (node (lf 123705863905425) (lf 1794255) (lf 62129856946225) (lf 15033171975)) (node (lf 8560118009301034123400) (lf 6510272597) (lf 2056315) (lf 12482797626))))) (node (node (node (node (node (lf 1106053) (lf 117660227125306) (lf 1106053) (lf 1106053)) (lf 7181131819) (lf 8120967255) (lf 1007723)) (node (lf 2214731789) (lf 12550856883) (lf 6510338129) (lf 3490065)) (node (lf 10330320810210796666888) (lf 12685099188) (lf 66528037642281) (lf 3514795)) (node (lf 2886000675) (lf 1053962173398220994) (lf 13577312605488510992432) (lf 16107233392))) (node (node (node (lf 78582687194285503361908741) (lf 15302418532) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1433647) (lf 6376104027) (lf 208915598770268)) (node (lf 10403094675) (lf 103916265447589) (lf 1859683) (lf 3309863)) (node (lf 6107389979) (lf 105015911309471) (lf 7315742763) (lf 3539313)) (node (lf 55528894308389) (lf 1695943) (lf 974947) (lf 125354526933016))) (node (node (node (lf 22541129293829) (lf 16107823216) (lf 22541129293829) (lf 22541129293829)) (lf 16040452263) (lf 6241869909) (lf 1720442135247568958)) (node (lf 46732801122309) (lf 105015777091751) (lf 13134568226422339960868) (lf 3506485)) (node (lf 2214846491) (lf 1859779) (lf 7584194661) (lf 3473789)) (node (lf 30239724216359) (lf 6107619411) (lf 1859795) (lf 136350717116456))) (node (node (node (lf 630797) (lf 125359358771296) (lf 630797) (lf 630797)) (lf 97318457376912) (lf 1008927827197329612) (lf 3326211)) (node (lf 84023517546408279848181766) (lf 136901614280873) (lf 15235342503) (lf 3522881)) (node (lf 14966841503) (lf 12101532530699875680264) (lf 1135039063399416012) (lf 12483354682)) (node (lf 89464347790445215167578120) (lf 120960574849172) (lf 16577650871) (lf 12214362166)))) (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 8120885273) (lf 16980599019)) (node (lf 82209907429036952849055752) (lf 12550824083) (lf 141302345490653) (lf 3227927)) (node (lf 88520954929289) (lf 4228341791) (lf 16712016101) (lf 3457381)) (node (lf 11476983971) (lf 7315496973) (lf 141303419363565) (lf 16912539772))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (lf 3154468903) (lf 14967087323) (lf 141304224653533)) (node (lf 7748434236364146507923) (lf 846777897163571364) (lf 1876195) (lf 3424553)) (node (lf 102265185853586) (lf 21475344432) (lf 15906726059) (lf 3252619)) (node (lf 55528894275589) (lf 7583965261) (lf 1007667) (lf 98967321215016))) (node (node (node (lf 2751668233) (lf 16913129596) (lf 2751668233) (lf 2751668233)) (lf 3288719401) (lf 8389402717) (lf 141304224751841)) (node (lf 99516071190661) (lf 9076653869361651925158) (lf 130307766132901) (lf 3424567)) (node (lf 2080595991) (lf 5704818693) (lf 68726792429645) (lf 3408255)) (node (lf 11342766243) (lf 14698602707) (lf 2023543) (lf 12080144436))) (node (node (node (lf 647215) (lf 131956697071716) (lf 647215) (lf 647215)) (lf 1466419) (lf 6510338139) (lf 3449251)) (node (lf 118208171548823) (lf 1116994424628740264) (lf 1071984269831225510) (lf 3244363)) (node (lf 270361) (lf 876623) (lf 7584210991) (lf 1695751)) (node (lf 97318121824421) (lf 103367511432038389123694614) (lf 136905775456441) (lf 116560447045686)))) (node (node (node (node (lf 1597603) (lf 1695939) (lf 1597603) (lf 1597603)) (lf 128655344099490) (lf 991317) (lf 16846119099)) (node (lf 11879587985) (lf 169328347856932) (lf 123709890896033) (lf 3490073)) (node (lf 720660063086346376) (lf 516143) (lf 16712016041) (lf 3285391)) (node (lf 29139809902627) (lf 14832738501) (lf 132507057660081) (lf 102264782405656))) (node (node (node (lf 73735) (lf 14228774996) (lf 73735) (lf 73735)) (lf 7449600047) (lf 14967070875) (lf 1153060609606779068)) (node (lf 5704425491) (lf 846777897163456660) (lf 1859747) (lf 3309867)) (node (lf 2214764557) (lf 21475229728) (lf 1941613) (lf 3449251)) (node (lf 99517145063557) (lf 7583965201) (lf 13651140118577370775602) (lf 13087604776))) (node (node (node (lf 92919001325701) (lf 131955623329876) (lf 92919001325701) (lf 92919001325701)) (lf 7583703081) (lf 8389369933) (lf 141304157634784)) (node (lf 810731505810817156) (lf 9076653868811560468630) (lf 1044961022799544484) (lf 3440955)) (node (lf 10805829783) (lf 954875284410613892) (lf 132507057873125) (lf 10201653272)) (node (lf 12282355879) (lf 1744981) (lf 974935) (lf 116560312827956))) (node (node (node (lf 1695889) (lf 138554572243056) (lf 1695889) (lf 1695889)) (lf 3557187603) (lf 6376054815) (lf 3383707)) (node (lf 6715326495144419672198) (lf 11585104751532957909034) (lf 1908841) (lf 3490133)) (node (lf 6509830169) (lf 1679555) (lf 1080995317913600174) (lf 14228185172)) (node (lf 8560118009301034123428) (lf 1108007568553951382) (lf 140754200477880) (lf 131953610063926)))) (node (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 1351106279309082636) (lf 794649) (lf 1711436586065690716)) (node (lf 3422724115) (lf 101716973740197) (lf 1153045214564941984) (lf 3522845)) (node (lf 828750302635262088) (lf 4228341807) (lf 136905372803241) (lf 3408241)) (node (lf 3557105701) (lf 663631) (lf 9445818464107209818288) (lf 13892780056))) (node (node (node (lf 1237127) (lf 15034081376) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 1810525) (lf 7449862207)) (node (lf 46732801155093) (lf 11437512784544503578646) (lf 13134568226422340206660) (lf 3375413)) (node (lf 1279072873855795212) (lf 811075) (lf 7315742821) (lf 3375485)) (node (lf 810740302977712260) (lf 1728595) (lf 2023603) (lf 117659019165736))) (node (node (node (lf 1140957189) (lf 125358687682646) (lf 1140957189) (lf 1140957189)) (lf 7583703081) (lf 123709890928845) (lf 3227907)) (node (lf 30238650327059) (lf 101717107875993) (lf 15638225063) (lf 3408193)) (node (lf 12819095707) (lf 663621) (lf 132507057823949) (lf 12080701492)) (node (lf 57727112241189) (lf 120960574963908) (lf 16712130775) (lf 131953475846196))) (node (node (lf 1695903) (lf 12282405043) (lf 1008928926708908190) (lf 3260687)) (node (lf 1253401) (lf 9224227824150620029082) (lf 8121032805) (lf 3277151)) (node (lf 88521290481808) (lf 1925327) (lf 62129856913457) (lf 15033491552)) (node (lf 8560118009301034107016) (lf 712789) (lf 1024123) (lf 13087752250))))) (node (node (node (node (node (lf 1204357) (lf 123157785346106) (lf 1204357) (lf 1204357)) (lf 58827831894059) (lf 6510272537) (lf 1007707)) (node (lf 5435957261) (lf 12282388643) (lf 6510338081) (lf 3358995)) (node (lf 88520954929301) (lf 16912982202) (lf 7584161833) (lf 3228003)) (node (lf 11208532131) (lf 1679437) (lf 13577312605488510795824) (lf 16643981319))) (node (node (node (lf 10000343173) (lf 16107044931) (lf 10000343173) (lf 10000343173)) (lf 3288719403) (lf 6241869851) (lf 141304224768237)) (node (lf 12013707411) (lf 103916265447573) (lf 7181475939) (lf 3326247)) (node (lf 10404369013426501148690) (lf 105015844126878) (lf 7449960547) (lf 3359091)) (node (lf 3557072901) (lf 1827023) (lf 974899) (lf 131951596797976))) (node (node (node (lf 1140924421) (lf 16643981391) (lf 1140924421) (lf 1140924421)) (lf 16040583343) (lf 8389369947) (lf 1720439936224313406)) (node (lf 99516071190675) (lf 101717107859607) (lf 130307766132963) (lf 3522869)) (node (lf 2214846487) (lf 1613893) (lf 68727060930637) (lf 3539325)) (node (lf 10846892702916925472774) (lf 14430150867) (lf 1859763) (lf 138549740404776))) (node (node (node (lf 13691363460) (lf 131956428636256) (lf 13691363460) (lf 13691363460)) (lf 131953275027624) (lf 1135030266232520908) (lf 3350935)) (node (lf 100615582834835) (lf 136901614280857) (lf 16040648871) (lf 3547567)) (node (lf 1318945) (lf 647245) (lf 1135037413930598604) (lf 1597447)) (node (lf 10920940888539839889416) (lf 1761367) (lf 2039929) (lf 13087719478)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 794709) (lf 16980599003)) (node (lf 10805715081) (lf 6863008549520194945170) (lf 123710025212065) (lf 3277079)) (node (lf 101715631349909) (lf 516155) (lf 15638241449) (lf 3539301)) (node (lf 8338730055520019054755) (lf 14027432133) (lf 132507192107217) (lf 92369177608216))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (lf 4228243499) (lf 14832853147) (lf 141304224522429)) (node (lf 1220629) (lf 846777897163571348) (lf 15772459235) (lf 3457321)) (node (lf 119857371898002) (lf 21475344416) (lf 16846282987) (lf 3375481)) (node (lf 99517145063587) (lf 62128917192781) (lf 811091) (lf 100066832859176))) (node (node (node (lf 79790579942186610048679940) (lf 117661971955796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703087) (lf 68725718556749) (lf 141304224686305)) (node (lf 117108257235077) (lf 9076653869361651925142) (lf 128108474179749) (lf 3522871)) (node (lf 6375596059) (lf 6778560517) (lf 8389501029) (lf 3441023)) (node (lf 100617059377319) (lf 14430134419) (lf 991351) (lf 13087703092))) (node (node (node (lf 9961593105864873607174) (lf 136354743648356) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691421747) (lf 6510338135) (lf 3482023)) (node (lf 118209782161559) (lf 1116994424628641944) (lf 1108013066850189478) (lf 3342667)) (node (lf 270353) (lf 876635) (lf 13503521126143666798638) (lf 1105999)) (node (lf 101716705222823) (lf 122609976533143) (lf 141303956185273) (lf 117659958689846)))) (node (node (node (node (lf 873787397950718084) (lf 14227767363) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288686629) (lf 696345) (lf 1135045110511911098)) (node (lf 7674638256168252833928) (lf 169328347856916) (lf 141302345474209) (lf 3244315)) (node (lf 828750302635278484) (lf 516127) (lf 136905372803301) (lf 3309935)) (node (lf 55528088969251) (lf 15906480325) (lf 9445818464107210014928) (lf 10201096216))) (node (node (node (lf 188423) (lf 14362001487) (lf 188423) (lf 188423)) (lf 11879702699) (lf 14698569883) (lf 1139548160517701820)) (node (lf 46732801122323) (lf 1499191) (lf 15772442787) (lf 3391789)) (node (lf 6241394709) (lf 1597507) (lf 62129722712165) (lf 3473785)) (node (lf 125906229469349) (lf 62128917192721) (lf 2056439) (lf 11274936360))) (node (node (node (lf 92919001391241) (lf 136353669906516) (lf 92919001391241) (lf 92919001391241)) (lf 401425) (lf 123709890978005) (lf 141304157569248)) (node (lf 954846693886673028) (lf 101717107974313) (lf 1062975421309026468) (lf 3522875)) (node (lf 12819112095) (lf 1026932878448541828) (lf 139104396091627) (lf 11274616839)) (node (lf 6715398561535624495238) (lf 12544200348022960848916) (lf 974903) (lf 117659824472116))) (node (node (node (lf 1302663) (lf 138555109113976) (lf 1302663) (lf 1302663)) (lf 3959873587) (lf 105784551419033653416149022) (lf 3227913)) (node (lf 7895918115861830975622) (lf 11585104751532957909018) (lf 66528037642341) (lf 3539285)) (node (lf 6509830161) (lf 1794253) (lf 1974385) (lf 14362001415)) (node (lf 8560081976655523119240) (lf 1108003719927611542) (lf 136905708339384) (lf 136351656640566)))) (node (node (node (node (lf 4630618117) (lf 15033172035) (lf 4630618117) (lf 4630618117)) (lf 1351139265060618276) (lf 8120967193) (lf 208915598884972)) (node (lf 1812127763) (lf 101716973740181) (lf 9445746397716005126304) (lf 3359007)) (node (lf 1269787) (lf 4228341791) (lf 1117024664621449384) (lf 3441009)) (node (lf 2751766533) (lf 778319) (lf 9445818464106941382832) (lf 116558433779736))) (node (node (node (lf 1368199) (lf 15301640271) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 53332555817045) (lf 1720442135784570974)) (node (lf 3556941829) (lf 11437512780695877238806) (lf 13134568226422340206628) (lf 3391797)) (node (lf 1279072873453092876) (lf 1614019) (lf 8389501035) (lf 3391869)) (node (lf 1026913085091496068) (lf 5839167571) (lf 2056419) (lf 123156577386536))) (node (node (node (lf 139277) (lf 131955757547606) (lf 139277) (lf 139277)) (lf 7583703057) (lf 139103322218709) (lf 3252619)) (node (lf 47832446984211) (lf 136901614297257) (lf 16040927431) (lf 3440961)) (node (lf 14966579355) (lf 5436383241) (lf 139104396091597) (lf 12214255623)) (node (lf 57727649128487) (lf 120960574963860) (lf 16712130743) (lf 136351522422836))) (node (node (lf 1695919) (lf 12550840499) (lf 1004422578034032798) (lf 3293455)) (node (lf 2214797333) (lf 9224218816401005428890) (lf 66527500738601) (lf 3318163)) (node (lf 123156108132496) (lf 1794243) (lf 62129856716849) (lf 15301640199)) (node (lf 1400875) (lf 8120885333) (lf 8389615723) (lf 12482895930))))) (node (node (node (node (node (lf 1335429) (lf 125356808634426) (lf 1335429) (lf 1335429)) (lf 10994736881380318601250) (lf 991319) (lf 1007675)) (node (lf 2214731785) (lf 12282388627) (lf 6510321697) (lf 3424531)) (node (lf 84122774184073) (lf 1564735) (lf 8121032745) (lf 3391845)) (node (lf 11476967587) (lf 5436448781) (lf 13577312605488242360368) (lf 16644104312))) (node (node (node (lf 11074084997) (lf 16107724912) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 6376087579) (lf 141304224768221)) (node (lf 10403111059) (lf 101716973625493) (lf 6778806307) (lf 3375401)) (node (lf 102815008776339) (lf 4228259873) (lf 7449960491) (lf 3391859)) (node (lf 6778429477) (lf 1958095) (lf 1007715) (lf 136349643374616))) (node (node (node (lf 2751537157) (lf 16644694136) (lf 2751537157) (lf 2751537157)) (lf 1450033) (lf 68725987057749) (lf 14093861976347205419070)) (node (lf 117108257235091) (lf 105015642841255) (lf 130307497681093) (lf 3359031)) (node (lf 4228128799) (lf 6778626117) (lf 8389533805) (lf 3359103)) (node (lf 10846928735012479320070) (lf 14698586323) (lf 1728691) (lf 100067638165556))) (node (node (node (lf 647185) (lf 136354475212896) (lf 647185) (lf 647185)) (lf 131953275027600) (lf 1135028616763703500) (lf 3391749)) (node (lf 118207768879251) (lf 136901614182553) (lf 1108016365787955398) (lf 3424585)) (node (lf 270367) (lf 876621) (lf 1957999) (lf 1105987)) (node (lf 10920940892388331929608) (lf 6376054855) (lf 206716307161192) (lf 12214460470)))) (node (node (node (node (lf 1335443) (lf 1695811) (lf 1335443) (lf 1335443)) (lf 128654538793122) (lf 8120967253) (lf 16980598971)) (node (lf 11879456905) (lf 1482805) (lf 141302345490593) (lf 3293463)) (node (lf 101715094446217) (lf 4228309039) (lf 16712081641) (lf 3211631)) (node (lf 1351717) (lf 14832771277) (lf 132507192107185) (lf 98966247473176))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 7449468971) (lf 14967070931) (lf 1153060609606910172)) (node (lf 29138736029715) (lf 828761849185206420) (lf 15369789603) (lf 3522857)) (node (lf 2214813717) (lf 175926021586976) (lf 16040943787) (lf 3408249)) (node (lf 125905424130211) (lf 53331750395921) (lf 811059) (lf 102265856147496))) (node (node (node (lf 84122371432581) (lf 123159530176596) (lf 84122371432581) (lf 84122371432581)) (lf 401449) (lf 6241820749) (lf 141303956250849)) (node (lf 117110136316053) (lf 9076626847213796245654) (lf 1062977070778040516) (lf 3359035)) (node (lf 6375596055) (lf 125908377247941) (lf 7315693645) (lf 3539327)) (node (lf 12282306727) (lf 14698569875) (lf 8121147479) (lf 12080242740))) (node (node (node (lf 1302673) (lf 138553766936676) (lf 1302673) (lf 1302673)) (lf 3959857203) (lf 6510338079) (lf 3514795)) (node (lf 118209782145171) (lf 1116994424494424216) (lf 1108016365787725990) (lf 3391829)) (node (lf 794657) (lf 12175328519692063703106) (lf 16175194347) (lf 1695879)) (node (lf 128105521160359) (lf 1108007568553951430) (lf 140754200477928) (lf 123157516910646)))) (node (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (lf 7315267627) (lf 8120868889) (lf 2072701)) (node (lf 1204243) (lf 1387137825643986964) (lf 1153045214564942032) (lf 3277083)) (node (lf 828746454143238280) (lf 34638576148527) (lf 132506789388457) (lf 3342703)) (node (lf 3557072931) (lf 15906611405) (lf 9445818464107210014896) (lf 13087473688))) (node (node (node (lf 319495) (lf 14362992726) (lf 319495) (lf 319495)) (lf 11879702695) (lf 16846119067) (lf 1153060608667254972)) (node (lf 3556974613) (lf 11437260579116744491030) (lf 1876069) (lf 3457325)) (node (lf 1279039888104259596) (lf 565315) (lf 68727060930667) (lf 3539321)) (node (lf 125905424130181) (lf 132506252353741) (lf 2023651) (lf 13892911144))) (node (node (node (lf 684626317392527492) (lf 138552693194836) (lf 684626317392527492) (lf 684626317392527492)) (lf 925745) (lf 139103322218715) (lf 141303889133792)) (node (lf 1237015) (lf 101717107974297) (lf 1062977070777794724) (lf 3350935)) (node (lf 14966595743) (lf 963883583311200390) (lf 139104127639781) (lf 11275395112)) (node (lf 1384489) (lf 121510330785941) (lf 7986667575) (lf 123157382692916))) (node (node (lf 1433735) (lf 3691405347) (lf 123710025195735) (lf 3211535)) (node (lf 7896026205551489900678) (lf 105016045559979) (lf 7584161893) (lf 3359063)) (node (lf 123705863954585) (lf 1925325) (lf 62129856946281) (lf 14362402902)) (node (lf 8560118005452542083208) (lf 1108007568553853078) (lf 140754200363192) (lf 138550679928886)))) (node (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (lf 1351139265060618252) (lf 991257) (lf 208915598884956)) (node (lf 82814444134824463330082835) (lf 103915996995749) (lf 1153045214564843680) (lf 3211559)) (node (lf 3959676955) (lf 4228309039) (lf 1925227) (lf 3457393)) (node (lf 6778331173) (lf 909391) (lf 9445818463007429755056) (lf 117657945423896))) (node (node (node (lf 1630343) (lf 15302516836) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 68725987057755) (lf 1720442135784570942)) (node (lf 5704425477) (lf 11437512784544503480342) (lf 13134550210374361710628) (lf 3424565)) (node (lf 1279072873855746060) (lf 1630403) (lf 68727060930661) (lf 3416479)) (node (lf 1368103) (lf 6107603027) (lf 2056403) (lf 125355600674856))) (node (node (node (lf 5167521805) (lf 136353804124246) (lf 5167521805) (lf 5167521805)) (lf 132503030849705) (lf 139103322218701) (lf 3293443)) (node (lf 47832447049751) (lf 136901614297241) (lf 16040927399) (lf 3473729)) (node (lf 12819095703) (lf 565257) (lf 139104127590605) (lf 12214919222)) (node (lf 10920688686960707141640) (lf 117112082825364) (lf 2023639) (lf 138550545711156))) (node (node (lf 927837191354318982) (lf 12148170915) (lf 1843297) (lf 3326223)) (node (lf 1677893641) (lf 9224227823600260169882) (lf 7047258153) (lf 3342687)) (node (lf 1335331) (lf 1925315) (lf 62129722695729) (lf 15301927012)) (node (lf 3959808043) (lf 5839167513) (lf 8389615707) (lf 13893058618))))))
set_option maxRecDepth 524288 in
private def p2331718 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x288607683f09383270408d46bf8d7e01fc141803b007a0b2235fc7ff0d7d287e2818986943b1e340d187a29437068c4354a1988e611c44854a17869212ea50ac56709e127f606089fc87ef0e941d0849e87e30fc42dc83f68e2717ec30f467b8e2619ea509c40f082e1e82508c40f07fa2162507c0e707e5283607683f292b70b3416580e912b519162fd864494170c1c504c5670c7d281e0d3819b0f7d28161d383a10b39280e1d885889403140c2f349ff8956139a4fec645052927ee06b83f28d7f1d8c03f46458d7e191430f49f981ae11a41f949f78bf6190233ac72b0ce927d62da855d0c5d27ce1fa83f7079611ea4f8c6010896187a376c6ed06dd27be33989e093db068c27c81e891cf0b6447342bd84da0af24f5c459087124b616782cd048224b24f4c30705a5279e15785c707bd18862d585af0c42279638584bc8d5b09b4149469b8d361ab24f1c61d11e616224f0c0d90bae0aea49dc4bb0e1724ec38549df8a7e1872348c7330d2119de33b806c93bb0b9c2f949db8b7e12841c683da8cdb19b435649d981ce02aa4ebc1cf0595275645081e88d571ccc35549d38a1213424e8c1e90662228645086aa939f03bc16746eb8dd60dba4e6c0710649272e38386a8939303b41fa49c7869213dc26149c5837e07824e1c4f9138301040f449bf82620f524dec2df059526ee07682cc93730c1c16549b781da0b6c16649b58a1a13424d9c1c905951a4e3818692912f16f425688970c5d26c645086908cd71afc360866b0cda1d0438586210b4e12f24d7c4ab0a1a26324d6c995036e07dc26884d3072a00a41a948c982ee23224d5c0ed059d26a627981a70985269e28681f2934b0bdc18243d987b20d4a4d1c4bd0b4e18724b0c5ab0b4a246a47ec26d11f905662e482ff078e05640964433886618c41c98960934305cc47f861c91132224149499f88ba0f8a4cec0bb05311bde3a486f69337028c216812c9333055c049807e932f0f1406380e707ba122c1f94995836e0d4426949938ade12c4273499182ca0cb24c7c311065526360d784d084bf097c03f498b8aa612b42674989819a0f7a4c3c5cd0bcd2616137829293071ce432c495f8bf61872322c7330e8110ce31b86330aaa15744af415d82ba10cc23d46438c8a168432149818c0e0bca4bfc5a50b5619024bec5a70b5625ee25f889f913e0a4a4bcc7dd034621b24bbc8530c9a213a378c7330de125d62ea8319057525ce2d5861e92e30efc22083d492df12bc268496d8dd20dba4b5c1b5055d25a6236864092cf073419082c892cb086c1108523040d258e2e183dc92c3182c4afc60d07052576474873a92b7073403f49598bba17d24abc5430b11255644485e692a712ac26746998e7e1a624a8c9230531253e2ac84d0929b10ec317494b83fa14c24a4c4970942251e0ab817a928b0e541c9862e8d7b073c0fb46698cd20a62148c31104da0a42334c6690d7923de2ec85f48cd319a447b49438bf6153430e4941916e130a49fc6e3066524f6300861e92570884495861c92771c843a14939839224de14282ce926b0a5c499c89f097d24c62dd82d0925f072414282c8847308e4496c15500fd1a6e33686c08ce319c434d492b8e861ade39086b69253162426189278e361c1e39f8706918706b4155468f84fe0aaa330c6610d1d1b8e37188c30bcd1ad639f86b4923f032448f49258502031415648b7916e1c1a148c3290522248e44386da9243170431a4817902e005248fc3c901551c2639987088ff71fec3b18014923b0b9417087c2923723b419549198bba17ca48bc5d90a1617ba48ac2e30a3217da353c8a90d4d244e36c891182d60cb2487c5db0be5243618c8640921701b41b786770e721ba2484c38108c91b1e16582cf02be03d2339c6730d8d241e19688ab0575241628a85ee920711741ee49018bb2142c2f848ff91660cca47ec311115b22b419547018e061c0247dc4cd07bd23e617285f491ef1b6c19948f5878a0fd2479c73d0e351c66474871891e30a0406482ac91df095c19947478ce61d1a476c8d70c7d23ae19888d791ae1d1a366c6710d9923a63a487468ce719cc36c832c91cf09ec16648e58c1e1722398c7330e61238e255850d09d123860ac80a701e5237e12788dd82d60cca46dc74d0d971ccc36548d9878e172246bc7490db1235614a86c58ce21b12469c3c507dd2346299861c8e4b16cc30f87250e921cea467c0c707920f72466c4510c3d232e0c781fa919305e403f467f8e4a16ca332c06d0cca19fa463c19b052523160d38292918719c439b48c185e6187410b832a917f068c14948bd82e60cb2379c8910e8119be33786f2917709bc14a48b991660cb245bc73f0db522d6196861f11671b6c39ec73f0e7922c616f85f2915f0b642f848ad857222ae36c88a98e921b1a453c51b0be1229619688a38e62228639986dc8cbb000403686590e7219da32dc0010cba196a44fc6c1113b1c84385489b84da0a5244cc6710dc51bbe39f86ee912f115c22f8382912b00041b7865b0e561baa449c45d0c5d224633586be911f180430e488d8c3a179c445c73d0e7e1cba444c72f110f1cfc35e48858a22073c0fc48838f821f6c17185f49103061c107837f86fe005243fc419080e216243ec84d0806213a43dc7ed08061fba43cc80b10e20c2443bc2570655) (q (ReplayFast.packedGroup 6 0x2b6e2e68aca946f1834305879b001228da56cc5590c5d295e52b8ad78ab2157c56ac84300260024008801494af21ac41f855d0026002452b4ad38ee61baa0cac195097928de3cd860b0c1a28da568c1bf031e07821d6c589075a0ed433b4acf82de0cb2566c5cd0a062b2e2f38737113229ca00dc1e10036079a564c39b073e161a563c34106861722562c6590d3d2b0e0b4830b065910f644c8aa688530efc21e846b08510c76303814f063905260a381490c812b061cf839d0c792afe19c833b0cfd2976303846f06390eb62c48583075a297218dc607063615ac31f4abb8f6e2aea55ec56709d12aee004801300221b923a3c7471515280e2828a0295731a840e345358a6a129425e4ab78ad214d42c1431d863a1902534c25b14d12ad642386370c6615542ae860d14692ace2e9885e95631c642c14aaf882a2152556c60b0aae18d2555c1fd043d2aa649182928e6700243994aa7861a2442552c3030c6d2a8e12d88c7110e1b6c46e4aa18096067c12781e90cda1b7c46e4a9f8836213a54ec8bb061a2a6e491832c94ff29fc1fa4a99833619a254bc313062a197a534ca6911752a561998a938db223a45454a91913a12fa547ca5f0f912a3612d88dc9517181c186896894cf096c5334a558fa22952544c19f09792a1e16582cf02be03d605080f4950b1fa4009800900221c0a541c89914752a0638384bc94ff03c423d83ee94fb181c4b44a7b833e216a53cc4ab0a16134253bc2d90be929d616c827b055529ce1868a3a94e310443f74a6f89ce13b4121857294db05bc199492984a6150c1d8892894d70d2425f4a69910e1b6c533c30d0655299629985670b05298e137830d1495297e2ee8a5e94c31e3c52fc2d90be529762b486ae92d3174c4b4482b801220aa51ac0091469296e235846f12150946025850503d10886128805d044129664f5886494af00443734a558026004400486fc94a715a444a4a5191b618fa527c8870db6263a526c8870db628ea525ca3b14931b6c44388c6948f02ec14a49c78a86271a522c527148701b438a856c948309fc3904a3f875a242a1e5c3f107e600fc1e583cd00260d0251ec6490a1e17c251dc24f065528e6474863e946f004c008871e9057004c00887fa8e67004c3994023817e01841a58047033a008a18bc317105528d600980110e0928ce20687a09463142c2558a2f89a613441ca835293d7176432489d98a1e17ba4b6c19f03d120be2ea82b8905709d40e181ff0572168417948278f6a1ec432e41f58b7e0f72087c1f5021e07ca411c81d10721de432e481f849a14dc485481b8bf61cb439b872f11d2226439e89f7065a0cac30f8149084611d404486650dfd205e20c883a902709b43af8295110e1b22408c407083e1e7a3f2c4190f9b107c3d047b38bbe0fca3cbc4ad0b911e0e06389d88ee709c4139865a8e73184c39c82fa8edb1efc29f87c08ed3188c30e844508a617f4375473f885a184c39f828905f91d9e2df83de8ecb171c1f0475f84da0aea3a4c26d05711cfe309837d0e720a2c17e44eb89d616dc277473982520df2399c0110e511cae19e83e0802b1e0c00a47278ef61c9a390c78b0e411c7e3a9871e8e0b1e1c38247038ebe1c0a37ec75b0df91ca63b988168df31ddc37c46e78efe1b9a372c7570dc91b4630689ea87b300b41ec43838ede0e0a35cc76d0da100c601886b8867f00fc19f43358ece0cd21abc3a306ad1b5e3b786d687071da41c1401380260e0a004c009070500460088382802b209c00a4727903e0052390c82f00291c7e3cb80148e0b20ac00a47038fca005237ec7cd00291be640d80148dcf208c00a46e58f66005236bc81300291b4640880148d731d9400a437d86fa005219fc33f00290cd619a801486830d0400a437386e6005219ec33d00290d0e1a180148cc71b5c33146a58dae1a92036c6fd00d9000637e800089531cac25446a18e561a82345c72b0d151abe39c896c8cb31ce432c469d8dca1aba343c6e50d7116ce39985b28cf31ccc33c46858e661b9a33ec73f0cf9008e39f80228d071cfc36846678e06199a045c72101151a06390871e88531d2421441518e92054204fc749013d16ce39485b28cfb1c9c2d944a98e0a12a2214c6f90851054634e8150813f1a1404f46798d0e027a045c6810115199e341808a80db19f4036465f8cf201b2011c6670045000632f80008cc7198c000495b85b6256a4d6c009135923f62ea88fc86df0e7c1b74433867a10ca4edc45b13b5225e1a188969423176c1f949eb878e27aa1ecc33d07b1259e141896692eb09d44ba41c7806e071a0e2c037038912a619d84a88adb0e7c2b64475873a11d2026c0330099038e01a80e281c300d407048e78bba239a4ccc3a513310d4e19e835280b300e402c40578072015a07ac03b01e903e601d80f881e700ec07940f7807603da0eac03d03a921f6508887c88f70e9423d43d186820f421aac33d06a915ce1d3857288fb0e9423e4357867e0d5a0aec3a502b9238601d88e08cf719ec03649838002260c34449fd88a227f232cc659000128b627e850310d51b5637286d48d9f1d243674239812608e2515c4af03191c3e2d784bc852f16bc14b467f8e9219fa374c61105f10dbe1b7856d0dd21ce43874a2987e6170c2744a278e82187a512c5e301e20b32511c6f30531) (ReplayFast.packedGroup 6 0x96c5c880ff01fa14144ea4b91851a20342fd87fd0ff21d845c7861f053219a4360866d090e20143278b5110112e36146880d0bf61ff43fc876105ba1ebc16c87c905be1e4c5c7861d0a662e34403818f14f12e3e39d874511d222643628af104962e440d08193171e0a542d287730cbe2a5c0a4832c971f02bc07e865b171d2e4614c8293017203f43b98b8f952e0cb25c6c7610ff21ff40d18b8d0e8a22643628299052602e407e8773065a2bc454b4b8d83460a3440685fb0ec21fe43fe861d0c3e14fc29c854b087620243278805080a104421f880310022c041e283dd0db602b444382989713096c146880d131e1b6c39e895f0a6614fc53c88069707112c3894b65831e068c3e48b6516192dd618282aa9407257c18888b88bd70a142f081d105a50a362f58805051a280c3e482e516e9280e501864910120a345c18b890fc209b418885eb100a02dc5a54b8b87ea0fbc0b080a101e52d2e5a588bc971317ac146880505be2dd25c1cb830f252e1e36e832a9707095c17382e505be1ebc3e487e104da293c46349f387e20fd44f985c702c628925b8ca7916932dc42674b4384ba0cca148c603052128fe0ba833285a30f141ed42918c0a242a146c5eb169228fc16887e1140617ac32485f5101220142858513100e1ebc20d840d04b61e4c40083c505220f7c1ee8b83005e18b43138b43000a001c159828d170b12c42e44291815a033c3e481a302de0a425c1c3df07ba11841aa4b47819a0f7c014811685a317ac5a485f5147e2014168841b081a2d1c3c9880109c203b41e282cf0f660a1c1428163067e11ec0668b8188b20f725a3c41b081a1e4c593880085a3106c2068793100203b459384e105a128fe5a38804876b0ed451f4b7f849e0cca5bec2a309a216dc2f74a03940627ac4044b49969220125b8c02f06a5280e12b8a030f5e2dc43e48b7b85c62de25b8ca030f5e2dc43c982e716f317645bc4b7194061ebc2898b711622200a5b8ca030f5e17645b887e105ba2de628985f096e317ac40281730bae0364188833111561d7a5b6c3b10a0a161a5b5c16f01820ccc5a5c9230529280e5018b6b10012cfe2a18582940717ac4028a03100e150c5b648bf84da22fa501cb3f0bd6280c5b88b43060612b428584d105462d2a5b8cb3f140617ac402862f0b7e2dc45bac41b0f25280e12d85eb100a14cc0b783330dbe1a045014b7187ba2d860678302967f17ac4028b6b10022d842998b6d100e2cfc30684590c652db612d84f9033e17641d885890e461c6c362869d0e0e2d4454487930b5e17cc17288c70f912dae2f5840d10092da620d880496b3177445849a98c1618c22f5c64b0bd617642f7499f84ae263a415c0bb102517ae41588010c9617ac5b6482b8bd62da4325845d0be616e41ed890309920e5459645eb8a1620ac40088070bd62da4299864b133e1c343628b59034e2dd24cfc34909e6130c4d4819f0f920b8c3d7482b8a26192c22e8b6916d618cc415879305ca0c0a415c7af0c9611745b48b6b0c66201c27985330ffe0c0c1528903133e067c12783c7068a0e54261882b0e1a155434e825110112dae3ff85bf0c1a182c1ed839510552da63258b6916d6200422e862f0b6a07d42f982a506052dae3258b67100e2dac5b885eb16f22d665ac87c896f3144c28787af1012068c12d84150f260b7c3f08b7784da293c1494b75882a0a4c3c9826d05be1f825b9c49702ae11f25b8c64b16d92dae3258b1116d52dbe12d898e96db243c5b5c3fb10052da63ff86310c6e1834305845f10552d9e325891696cb032406887fa96c7035c0814b618c6218dc3058b4296bf192c5884b438ffe11645a14b5d8ab218c421985bd099d2d6e1c984d696b32d5c20a879296af0b942f94b5588ba192c3194b538bba09ec16c82ad0c5a17ca5a8c25b04a12cfe3ff85570abe20aa4f3c2af13ce0a0413f8b3e969f12ac2764b4d81ae11a43d949d593aa0cca5a5c8050bea2d262ed8b478802200a5a2c899131d2d0e230882a9683145c4a74b3f86a20cf259ec5b30e812cee19785890d021b7a59cc2570a8e0cbc459861c84c3176c469425f84c2097a59bc64f13b12cd6136831105752cce44c8a8c9663054c079495592aa0a52597c3db07ba2cb601683549657116c1db84a0961716ac31f453b8a762c2a594c27b05ae0b3a593c5e301da23d2592c20d03192c8e142828706792c8613b82790cb12c7e2e183de91ff23fc3114b1d8c7a1c642c048f392be23cc2c14b15962a153458dc89d0e86187258cc53f03462c5e30e86f305252c562a68a889627176427684e70487090c0ea4b118bb617ba457c5dd115d2c3e2a3825313c529de2ee8a76961b0b6413d82ae8853048c21448dd8e8a226446e49a1849e2682580caf116012c2e2528a88961311a44fb41438616050c1964b07846208a40f0414382860bd2582c22906dd07960e381e4960706fc1654b018496242c0b483150659092e125831306552bfe2f084b303a213a257ec1d109e12bee12c890a95f31cbc57bc73d11992bd629e861c95e71e04412890a95e30964577c17106652bb622685450c350656253819495d7151c30e4ae9907a20843be890a95cf06440e081e095cb05c432f4ae383d206040f34ad195a213a2570c84b00260024008872095bf107c3ce4add88d21902399c8330e65))) (q (ReplayFast.packedGroup 6 0x9fc4614bd58a7e23ca493c92709792a561808a9501f92f4e307827d06020bea4a7c1b5129d2f46434864910c92f3e42b864910a52f361ee83db01920cf25e5c23f041d2f263a08712978f1cec30f43ff978e0ffc427840510990ffe20883ff10b12f1e3ce87a107f21e7a5e2c301061a202a102c6eb040a197a5e1c28305992f0614281d1059d123e2478025822a009408c48b5889617ec0b788b495372a6c14c4bbf850a0cfa5dec00f000a06ea047c1f3011e07da1abc03f06ad273e14389ce977712ac0db81af067e13b217fc2830bb212ac28584ed14de139c0e886110a5214bc2e48a79099e0bfc054802f06812ee62fd85d30a7e13dc55885690ad6187449b873b07560ecc4748a190c8124c612d832a859324c41644b2f878a11745974bb7908e155c2af8a34976b211c2ae855514691a3e0d8868e9767004400480d29763066c3d649e593ca250a25cc44509712e5e14c8293016202f42d5827112e6196c30e844508a62e5a14bc3db07ba0d140568297097d2ebe445895e975b25cc14946bd85b61af25d5c2db01d204625d4c11b02a6045a5d3c2db039e07e408d811702a6097a5d2c3dd07b602b41a2893305312e8e350865e833306640d587730cb22dbe058829496d314244a94af58346130a527c56f096213a22fec95d0c7d13be2ed85f489030f141ee428d8bfa2bd207ec48101fa1f845b78b6910060a3440084ef0f9209b45278a46851b2da440183d3051a2e8a277c5db09de1ebc17180fe96df120420a8b6f100a0a3427787af0a2617dc327825710112e8e27787af1027176c07f428d81fa1f842ea880109de1ebc240828d101a0b8c3e4831104da2e2c40183c5016e204c14a80d70d7628444748b089717175406c80b710252e1e038805696df106c2404b698812120248dc1c30382197247bc2951746187a46dc38d06a51fe644c8b6e8ec72e2c24583dc89df093c2774161878a176c13088f5171605841ee842b08f513be24088f709de141427f8809100e1d8c5cf8b688ec712ac2ec848101fa1f84146880d0ec6200c1ab85d701b213b427381bf0ace17ec18886a78c7e236c15f44ef81fa1f841888481009623dc07e87e1051a20343b187f910060d5c2eb80d90d4e06fc2ec84ef0ace17ec48d47f9970e1fe44044b9f8c9e2c423fcc5db090223dc3fc85ee9713035c3d94b8781fa1f84188832b01fa1f8424086dd0d562d440c78b8895632ac431f46a783ce1a9c15f48f781fa1f8418888f694a3110448548f78a1e20242858807090223dc0cf8b5091ef143c404825b0d562e1a0ecc26d11321b1436681d906551b2e2ea84ed09ce06fc2b38a510e9119ae39e86a88c3314642fa44818f2612043d785ff85ce17a628988f6897317fc30f44818f2603f43f0828d101a2e7c17287c904da12e42f485ed0c32096c404864f100a17541888481065a1b6436d88a9110e076615c81d9052512062ea85fb04da19ac15c81d905261aec44888e90e821202335c5fb0d921b2c39e874d0903187c24089f68c3303f43f0898f01fa1f84136828d101a1b6c36f88870e7a1a0445f8293100e063c33586190b4218742998a788cd7063c0df81db095629e427485330b16159c2c188088c331b6445480fd0fc20c443a444b9973e1e4c17287c9174e03f43f0826d051a203427f81a3117e1aec3608891113a1d045d584b9174a19aa25ccba9068a03f43f0828d101a10ec1ed83bb078a200c2eb84b9097a186433f44b9851a20342d384b90c392ea61468ba910192eae146880d10020d245d4c4c3174b14fc40485d913b12e7e54788070bb217d407e87e1051a20342fd850f101214fc12d861d1166263a547c5d90a1617d251fc259147d246632785150bed03f607e8a8f173e1ebc16e8918973f0a3440680fd16b21e4c5d2880904b614140258b9f174f245c4034ba581fa17744ec48a78bba0b744534ba3815a10ec1ee40b985320a4c05c8772974319dc32f86590ee602bc14a4b9f8a7e068c4f686a9110e1c1c3878292973b177416e85190be12e6e16e8b78973314542f84b978a721baa5cac43b0e25246607e89189637068c261897d1635090627c824097270c4c5c8c31512152e3629b8b8c903f093440f890b171b17f430e4b658ad615a44854b0391d227da57ec025005607da571c51309dd265e29c895e926f14fc27b89e28203257c30f8aed0a6e110458040fd81fa040440485dd0ff7143c2fa424183460782080c28d101a2b8c40285fb02021e4c07e85dd0bea1fec40083fb100603b449b83f507e2171c23c82cd059e09041924937851a20342ee84e10a16144c1678b29100e1ebc1358b190f911fee07e8ae3100a17742fa81010f262bf4401899701da0f145938b470ff6138449b4afd81fa17742fa828d101a1d8c1f283570a8e2bf4285880695fb0a34406895f0e821c2427985fb0bba144c3d7825b11e6278c2b3835b098612ec5b284a315f92b8e2ba828d08fe1952080c7f910120a34406854702011d8654b81e715c62ae2080c5dd01fa1fe4404828d101a1d843e4827b14ee257c279874511321a7428987af04b60ccc1958101060e2c0c0f347f98c9e2da23b0c0fd0bba0a3440687610ff21ff42fd895f171e1ebc07fc5130be903f6146880d05be1e4c16c87c905ba1ebc3b087f90ffa17ec5c7861f171a112c402864f1012) (q (ReplayFast.packedGroup 6 0x31d200cc1ed04b60cac36f86810dba1aac36d8707110e1b64474880f0ed60e640d189ed156e0a4c14c85af12fe09c41398019097a11ac33185410dd90fc60f6825b03ae0ad418886d70a1630dc41f40f387e20f34079426387460e941308415106507b6636883f06f207b442183a1074e098c28d85990b2a091c324884b0a9a31a45bc87e884c70de40f6884300fa01cc1d083a70a1e098a636c84306f2145463a4c6786222c0a632c9230d5930ce0da8b4084c7098c2cc437986f2211a5bcc1cf18d90de6632840706f220da502c7310bcd271613d82d7055d26ee07282ce91ff066c14c48ad84f60b5c156488b8bc626ea40bc30105591ffe2e6888b0bcd159613a8c3286f30e8c1d285df11a507be1d183a50816105c0f741ed86f214cc2b288470ffe13cc0f68ad7175e212a0f6c7ff0aca07b441f819f108e20fc279853307460e9c12785cd0bce1cdc397869d0e0e078454481bf094613c442385df18e11ffe2b2884703da1ffc41f84fd033e093c2e685e70e6e09a434e89c48fff07b429983a306f20e9c56b884b049e31a43f485e113fd15960f6853310860de41bd8565107e295c609851503ae01f40398263049e23fc502456583da210c28784b706f60dc42b2864903ae01f40398c6e8daf0e8c03e83a70bb2139c13484b303a907be41b88330bc6234a0f6c7b70a6631cc36b87d103da212c0df895f0e7622a441781ee83db210c5bc88470ffe07b236bc84316f2211c0f686d710961ffe32688168daf0dec1b886170dae15923b7c25512151b5e42386d705c2107c3cd46d7836a1dbc20f84130f3620cc06789e683db210c6398b79108e14cc1bc837b03da20fc52b8c130a2e28141238c6903df073c3f441ed83da0dec1b884b70aca1b5c3ff87d083db07bc0f68a048fff06fc28881cf140a1fa412388fc8daf1444502824703d6319c36b83a3074e171427346d78b9a06fc03e807b05560abc18087ff064a0c3445687e903920b3405086d701a23192633c1eb048e06fc2dd85cb05560abc18087ff18ce1fa418488ad84ea22b2633c5e3039220dc2058c670f352de663988430a3631dc4258649140a07b45bc4c7786f60dc430b85650a3631d61d183a70bb227fa417c26d062220ba639cc6d108531c6203883698df098c5024c6d8a2209a247fc64f107605bc22588fe98d7093c0cd821c98d3263c459895e98cf031406586d698cb104c4194c6397d2073403f4c618656317e459894298bb214405d87a29363248c44d42bf9362040a15bc2bf0b4a0ada4d1c6c1112222743a089a291db17ec47689308bd717840e885eb02120b2a62dcc51188131662e987d498af1d042d78709097931562d785a30571314e45488e9166a27e64fc864098a3177416f89aa95732ae454b48898c1209b44444baf975e261a627c18f0979286e3e08a1b0fb5313643688710a7e21d2625c7db04b61eaa624c3b1126d311e3de825b10c931163c787db04a21eaa621c5fb12d131061ab84f0987f1ef420087ba987b141427f886a987714fc2614c39816e05ac3344c378656248c45f4c358c620e5c319492192420ac2619c319105d30c6443873d12e60a52617c27d055924261bb8908985b11642308a84985702f43b94c29818e0f2407383dd0f6610ac23d806f02ae01640894929869224a23b2c3510ec90e462ce83910b2d222e4458942984f0c1c4fb4c258a9a067c4954c2383620ac2610c69d03d1307e2a984d0983b0a2c38146e98a561ba2507c3cd141d306e18887f0960722f458186d8934b0b642ee82a9019e032c062827b134930665f482cb031a08fc1924615958e0dfc1be8614934b2f7c4d28341067e1ca44e48c1787f61be24d2c1d109660b2c4d2818c982b06840c9865a9827156c2a98ae092db13fc4b64c11883621a259ac5d51669303e2ed89d8957b06fc55e4c0d84da0c445a54c0b82c611ea5fdc2e717f507de2ec81f69253067c4944b378bb22cda094c00b02512c961e28902896b12d4592426987460e9c275426584ca01c4134481f84ba207a5d3c511174d24a6282892896cb0e7c5b243b587360ed248dc037123528661ce8a1894b70e7452d4bf58b862fd2579c84115e529fe2f18a7e904f1d54413492d97be24b24acc2dd12b12eee2868bba8c1317442f344298c1210a2094c6130251302616e85e89393178c4e449d38956274a571c5d915c52c961448b248f070f343c149cf8bc6273a5b4c55916d12b5e2ab8ad6946b211c51a480b81fa202a603c69b0525301606b8041015a045a601c0cb03660aba07ccb47175203e2600c08d00b12ffe2dd82e3055d19ce339874897fb06f41584bfb8a36193c2fb4bf988aa116c0094bcb88021f5258dc53f16351ce642a83c510bd04a6094828b001e00141c0873917960bf25fbc2870e092dc60e785e1169f14345a746c797be1b1a0fbc4ab09ce29bc1bb852916e1015e047805703ed073614181cd06420b2a5fac3db07ba00b4050834297e7171c1f74bf186ea10ac5f7c481165a0f6a5f6c4b3039613a25f5c30d01f92fa6167815f05952f9e2fd863c97cb0f245f185c7055d2f8e0d681b306812f861ef83dd07260d525efc03b007a0b3a540c71b0b4e2a02133c1f3011e099a0fcc1f3004e07e24d9c28513652f760e782ce97b7151c4af45858a6616125ecc1b703f52f5e0b78a949187) (ReplayFast.packedGroup 6 0x24d23b0c9cd13d11a4e47a82c509d916de01e84ec8743168c1d0442189f212f21d0c54309f22a22177c61f0e8a02dc46a41038b4a0a5405683dc8203012c05b85a5052a224436e86c30d2617542e681010fea03ec0eb828f05de172c0b58a9d065a040c405830701ae2f0a080c1010a16143c3b04101803204042db81d70ba603ec14785cb074217d42f782e90c9e1d84255883f13fe1b04448866d0dba1d044af87130a660e2453c84cf031e00bc1a78b5110ba21044128781078a12045138015050a2bfc2e4852d00260a342108b00944f00641e28781104a210407d80ef0f6611dc25c8bb30a3e2c024ffc5a5118d20fe2d085a50876187c3cdc7450d8a231a3b0c5a50ec2224441f82928ec330f4080804b0b6e174c2ea80fb0dba1d041258af10e2610ec3cd86c10cda27fc435883d0efa096c3b0893093ff168c0d183a5174a0f1442e4837912210ec51343a18b4a0e8444888c6874316dc1d08839103a1de436e874112be1c4c1c484b90a7a2c02080c3a114b2174c41b8101139710544264837809616dc2d281a3074a105427f8293134620c43b8881510a620ec44885330a72152c327850f048e1b7458085970b3e10842b783b70e65040641b883d0efa20844288101136e21aa41bc04b0b6e168448b864f082a20c43b8881510a6096c282883b031e29e42998b8f12bd20ae28a8b9e820316dc2d085a5148e224436e8741020116de1d085d30b9a16dc43a89ff10d116de41b8aa3074216dc4e582d11056296620a884e905716dc4e582d113d6192c588891709e62964415886a94b3068c025841510a6096c41d49cb93d6174c415885c8b6f0d141d085d30b46172c4f585b710b2217432589170bde216c2798a689067272c5a845b78742075c2ea80fb051e20cc3f782e90b6d20ce20a89eb068a0e8407d828f0b4620cc52c864b1622245c27989e910a62144534c25b0096068c4f689cb097d27a64f48b2494b3172c52c884f078a1204056802d0e4e0a1425985c90c1e29a44024833874203ec2e58833139b0f3407783f50f660a1c002864b08f22c4448b84e109b20d5416985c9071a183c4e68948954720dc1d081d70ba617542e680fb051e172c433885f05de1fd420a88550e722c941ed89e9050e03bc4e787b311ea0b340e984e308f2239419249e9805a034a423c28313d120de2e985cd106e211c43a89ff90c226dc4158872936f193c607484788ba1734557864b009627ac423825b1097105442948478b9617bc27989eb122e20ec41fc1d7051e20ac50d483b8b4a301c0f4483787421734433886910672964415c5a515451fa61ee802d16451e6e2d28293052a068c3cd47b7849e1b5a3cdc0ad18ba120442d43a1833602dc1d046d78b4a2aa419943a58b42169458c43a182e6093c334437990c2120442b4263861a0cb20f6c283059d00661bc801904c620ec0f6884b0c960e841d2849708ba0fec41942638802006600c88370bb6098c07fc2e701fd16de325890e84c720dc131879a8ac7192c2f943f786120caa1d3c5e3050626da1d1c7370733226443b417582ea2d0a1bdc0c111750dc60d980f284d3036441541ed8bf607b41b8883f0a7e18743a2889903da095c134898f0fd10dc61d185b703da185c2ba801906f60dc41cc81b50ac626d21d1c6d707ee211c1d181ed0c121cdc44c899e803300643db43a387460e9c27989fe95d71734446484384ae210a1ccc39906220fda407c5dd0fa30b7430c43998fa20e641fbc7e904d30fdc00c87b707460e9c0e7826915c613cc5d78846873317ec0f68aeb0baa17ec0f6873b0e8a22a447488990d8a1d2431f898f0d5a226c118825d07311dae28085e68733007c407876b07320cb43af874901320514599c1810cb92a562a3888c944315144dec4530c45266e30b830487ef151c0f641ef96661cda039cc2b053100661fb87e90032211c03981ef0f3523ee5d181c680e70064423807318e11fe660a8773016a0a521fbc019108e07b428185d10bce1fe439b407b848206540e3407387460e94510401980321b5c41f401980f61f4400c884b03da203c3b5839909f2068c29f89a3172e315c149401980f61f4403981ed0c9620ec0b7825b06661b6c36e88870d56176436b883f09f2068c45f824100320a4c61c87e9037e0c1c13589bd0f3505ee06782e511f2279c47d81b1037201f61e4834080f71b5c41f807b03da096c03983a3074a01f4425864b107605bc54a883704c224a4419407d8dae20fc0cf81ed0a8613e412d85d907460e9c2fd861d162a2c3c3a2874109461a7438484f1098606fc1ae81e280f707b412d85d903ae01ec425807d0fd21b5c1fb883e80fb0b6413d8a7502f60ab203dc6d700e6192c41d81ed04b617640eb883f09f2150c03d87e9076216245a2872280f70dec1b881ed0aea158403e807b05b209ec53a82ad005606f40c3818505960c9430782fd133618d21fbc1ed07e314fc634417b80561b5c1d183a7037a06140c484f081e7032c15940738bb20fc43e88073107603cc41b840516ae1e6a039c3f10fa201ec0398b5702f60fda1f7c18f13a903ce1f887d10bb60e8c1d285f307de0b6417280f28317062c0ea40f3874601ec1d280f2956f2584524832a9163096c0cd8c389087151c47943f18dae20fc0d181ed07e21fa42ee825b187222c43cd46d78a16)))) (q (q (ReplayFast.packedGroup 6 0x2fdc5c246938a12219c2e9885f0b961a4c2fbc40d10a9021e04385f7190d1e6e62884e1139117de043879b191217dc32785d3106e25ec54780ed0b4623544ec87c10f721efc3b6834909ee24ec5e149d98f36322404385f70c9e174c41b80ed151e23544bd85a30b4a30f450881a3074a0a4c4ec885294231e6c64480870bee2a3c32785d3106e03b446a897b0b4216944fe885092f703b45a384ee91ab193c3e2886f12f630f40d183c511aa122c508483790ba21843dd8a8f074a216a2fbc1010f1a1ea454787a3074a1e942f6c64f0a1e17da043cc890f3604042d185a505be1e343d485d30f3e021c48b87a3143a13fc14988371521021e08082df0ea21e543cc864f0bda1e9412d83a50a0a1e8c5ae879d010e1b5e0c78a790a66257c47987450c722264498408784b6169449a82930dae20ec220844d1122021c36e87411262092c5c68b9096bb04041d287a30956096c2e9879f0b960f145ae86db14ce24c43c98639050623cc2e485330c2618446414c898f36172c2b1879b0202168c2d282df0ba61e7c5af84f30a161e8c50e8c7105262a463ce89d98d820d24548479b8f362764643c5cb0be527663cd85cb13b20b7c08087a10f1a16943d2825b190e28746444c87922e1e6e3cd8c87191619524bdc5a30b4a215c43781a3069213fc4bd4c8b8b961fea643cc870c921e6c2e58c8b191e324607685f502c727cc2708c51059207b42e38bbf07e6058c192807102fa0092647c649190e174c3dd885910ba216c646c25b190b068c6424c8b820216943c687a10f4a287412d8c8985261b0444886810dba2db431c8930968f0f145938b4709c22efc6284c87951e1e6e08082df0f421e3464387a90caa32243ce8447126a063c50e879b14f1322608082df0ba61e7c3d0878d19121e8c27f88369913040416f878d0f36274c0c7844b12691e6e2d285330f36257a643c10105be321c519879c990f040416f878d0c921e9412d85d30f3e1e842f685cb0d262874642c16f0dad1a4e1e284ab0d2632045df85c90c1618343128c8398ba254a640ca2706a218ac4a948d388aa234a63fc55709a931f62e281cf09da07e45df4c7b8a1a12ac4ca8c770b9131be2308c6e98f3140427d886a98ef073c5df8b4e98eb31742694c73879a17225dfc287177d234e22d8ac30012004419f88d298e3117446a47e988ba0f142e487e905a131be008800900261c9a636c0130375318e00481ba98bb0d441a783830022004c19e4c2b895e17224d1c9a30525302e05080d28d8f07443634c0788be115c51a4bf7850a2fda5fcc14108f50fd601d803f07e92f0e2d089de976700ec01e82c896f30d145bc4b01831e2c022c2c58514f12e9e0c281d4974b0b0c2764b8f88ba0bba5bcc43b07c520de2d085a503460a4c41b88d496bb16842d288870e7a23da5a2c3c715752d0e1f184c9899218ba596c5c3160314cc26840198032318a561c01917f12aa600c8bb293e700644f94aa380322e9a538c01916b9097e00c825e801300640044011803200421e5c0190795004e00c80128473006411c495b8032256a35fc0190d7d24b600c892c8867006421948978032225a464c019119101fe00c807e934f13041a283e2907f2eec4d3422591221d044a14101882a1734080883f10ea174c3c28829108a16842d288550e7202dc14a86bb112229c436786dd0e82202c1318ac30e26257c186817107120bcc17a832b0a461094112890a94e317542e687f5050621d42e588910e821c4c21d83db14d2250c4364a6989560d3c2e486110c2628d241fc4150b9a04042e9885514d2172c2ea87390fea0a3c41f887108ba193455a89cd060520fe2e681010baa1fd442a85d30e7229a405b883f101605ac54e483f88ba172c141860f0b9212ac43684f7034e20fa534c5cd0202296620d8866944f0f6c01683dc86ab0a0c30785c9095612c4259876107b60f74016870506aa03bc1ba83f318160b4a4e6c2830c1e172425584b105de1d8622c846114690bbe1ed83dd128a2cb2080c1010ba617542d085a505de1d843f687ad0fd6144c4e68b5f13fa1fda4e6c5d505de1d8453887ea8ec304041778c09082a1ee2177c1010ba617544e682ef0ec21eb43f98513173e291a3b0c1010baa174c4e682ef18121f042878b9f13fd0bbe2ea85a10b4a1d8421d8a2714b2117417787f694b3289c2ea8a4788361fba513c761087604042d085a51812289c22e82ef0f89289e604810113ff106c3de47618baa174c08089cd078a16942e5848107b602b43b087ad0a2617bc4ff864b148e1fda4ffc5d5090200b40568575078a17342e587ef0caa05cc54e880b0c1e27a42e484ab144e1fc24f4c0a505121c0a3b0c9e90b9603ec2ea81010ba6273424080ad051e27fc3b085a514d2144c52c4761878a1d841ed4a698b4a172c2f789590c9629663e2853f052a1bcc4af49ff93d217542e98101139a120405685a50b9627fc2f789590c961f14523c29511221d045ed49e98baa174c08089cd0aea27a4513c4f7034e23524f4c10113d227fe289850b0f7d27a62ea85d30202273424083c507b600b405685cb09de17bc4ac86550f7e1ef425581730d262a7401f87af164623924e6c7bb18121fb2218c4310b9120fe2d185a507b620fc1ee49358b4a1916322829291ab0f142d185a509020f6c41fc0ad068a) (q (ReplayFast.packedGroup 6 0x1f7436983d302de138c43a83551016181c18682630db223a4545864110be1ce42348a0c89c733445c1435585060f4c2f0896510be1ce407688f511ca138c1aa496588da1f740b78b7f0db6221c178878510522114358cb6f0d62221c35a824f033632744638313152e09c402e896499a332fc3a246d388321b4c3e14ccf8336254451d46d38da62152666c5e101da27cc5e0833e9997159c3214cc98e6e179a46bc8d7159d331e28385e6996332c439b4cc5906a1dd440c8c8a9987178414180ed05a623d41e284e311c92e565ca83dc99831cdc65fc8990d8a322e6478b6f991609cc5b74c8f849632341968c8f066532f61278943065e21b40b281b90362045407287049977184c2e44cb991722e0a65bc301055532d60b788ea996721541fc885e925b178c0768117011b0454046892c996322645bf4caf83462612614c4030f751b4e61487dc890b121419645b38b661b4a656c5c7177e2722655cc7104c517c628d85f0906f055441b8324995306b40d98726994f0c8c4974ca5835a06cc3944ca398fa0aba650c0cb055d1cae1a0872a993f11443894c9d849e0cac36c86db11d2221c4bf88c6993718d431985590cad32661a18c97848a310264ac4b9051a2dfc376816702da1992097c451025d044608882ae99270b5c13d8bdf0602183c45680c501962b1a647c259152d32360b3816d0cbd322e60a80729913030447f407380e60a4a643c24f14d932161c98c80842b2614179821506552f062f08bc09907178414181ed0c1e2f7c0e88ac699032da42ac8353005e274a475cbc50602202c12788eb1515044603781550222009c02c4c7d818a032c3824c778e16130a583c36f049622845834a6794ce31c6491898498b324a43ec41f78a1607da2f8c6490be12a4e5498ace9533066c27f8b150a9a16bc4d140c3849e2a6204dc5fb088e187c3a286c50e7623a41498299013609c406186590cb619dc54b846f13ed30a6127819b02de03043344bc3835a06cc3824bb1855e06cc5f04b9185b229dc2f98b858a1e19525b5c2d5039e09ec25981ad1831273646182ad139a0aaa5aec60b170920ee259883a968f174c42646c7801e1b1a580c50f0c9222ba548c08718b129ae2e281cf044a31da508c02d09a52356004801311a923ee01b88fa810f1734043423985b6073c11c8b4f177e0b3a4ecc2db039e0b224c4c351131127360158704935b2fdc38281d1059526662ea87f692f3174c42e493b87be00a45f049358ba6218246dc55b0aa628d246ac0110e3d1696187824d06550816004801100261b9a07fc56701fd047e2d085a505ea0bcc0908123023e196c102488584be2212272c2db0f0e139244fc45b146920ee0e884ec906f01c40be46d78f2e31721d2c40d08022132080c04f023503fe12d8b6c810f021c07f85d50fe903fe08086930b9603fc46a87b70baa1eb436b85d50b4a13cc285850f0fe21fcc0d183a50fee31c43f5889f106d1b5e2ea87ad11aa1edc5af8b9f0fee1fcc12d83a50fe2141436b850504b617543f387e30eba1694149883b1122012436e87411262092c4af8b8d062a151425c890a91ab17543d688d50baa1fbc285850f0fe232343f948d58baa1fbc3d685cb0bde236c2ea87ef0fe6096c46a8c850fe123562ea87f304b61edc2e585ef0caa1fbc2d284ab0a0a0ec446a48db8c921fdc2258bb11269235649d80fd0c1e236c2e4828b05121c0c64088d491b71fbc1e288d596d61faa3dbc5d50ba61fb2349c5d50f21021e08085cb010e30243c387a70ba60b6c42f81cf01da139616782c902062fda11cc05305b6073c16482cf18fa2bf411c8110844b14344d6410380a6009408b8239005607c2043c28f0b4a021c3e1810309ca21d4349886d12f208941494693810e1f0c08184e510ea1a4c0cd89350b4a0a4c448874112be14cc36e86bb0d9e142425585a109a2254c0178bf70f6e27f442a48478a422c123dbc5d310be16842d285cb078a29a4405830d0263098c09882f48d27021c3e1869310e1139614785a509ca21b44bc82930d8222743db8855106f168c46a47b78ba6217c27f8c7089cb174c42f87870b9612ac34984e510e219342ac8b690a12274c017835308be0edc2cf84a1092e165411d89988d2704043d385d310be03b4282819b04b616942e582930d82224433686dd03c2299c49881bf108e202a272c45d0fd20b44305860d18b9040e04387c310ce040c43a844b033624d2097c73d0e25040e04388670f860a3c2d28103025e021c32b81010f4e174c42f80ed0f860a3c2d285cb13e620dc08087a70ba6217c07685a50b9615642558b690a1213440c7802f05262fdc44882cd059e1b7418381d109ca0cac38282471852236c2cc412f810e219c3e1828f0b4a1a4c081c103025e21b44bc82930d8222742e985a30b9613fc25f83450692215439c83df139a02b4405816f153904be2ac84ab0a1213440c7816f0f6d040e3e1887110ce17dc1d881010f4e174c42f80ed0b4216942e583c5139a0fcc4058469061a299c36c86db0dc21b3c443870105ea040c14a843b025e122249dc25b14ce1b6c36f88870d02261458085888d27021c2e987c302021e9c14785a50cae1a4c41bc86d12f20a4c360889d106d235627f8a6a906f217c2d185cb09fe12fc1a2834910aa1ce416883df0c4e116423080cd146a) (ReplayFast.packedGroup 6 0x3fc20c885f0fba2a4c405816f11d6033c236878510522114188860f14761b6437088a90e0232f4474843b0ec225a4321897f0912147c30282bb0572037c0e18cf6997b0f743198635078e32f267bc3b50ada0dbc38b83af0cc933d656e80750fda100c3fa4add95ba01d46784cf3915223a415d8b4d13ed33c620c87f510ea33be18888b4914b22942f34add81fe29f403a8419078a1fd43ee8311019e0f743b085df09622d74589880b0c0e2b3c36c88a911d22b744fd4ced862233ae5418cc6985330a43e14b8391221d045c14ce989fa179a673c16f015a26c265cc75d0fc61f9c27187f694fb29f420c87c294fb01d46378a2988321fd2463c50b095617641218a6f0aae29e22fbc6c90e961d7c3a4863f01ae06fc2b38a2881ff03fc53e43a596ca0a4431f40ff8bee05bc671831101fe103465c885681ff0c44463846d081a2b3c42686df0bb61a0407f87d305ca0e942fa885309e6096c547885112af0ec44ab40ff86222b3c36f86810db6221c36c88a90bb620bc45f81bf10a227ac28584ab10a603fc27443a58c922d5c2ed83a4918f0c442068acf0db21b6c36e88e9110e1c1c355897f0c82169c30389eb0bb203f4429825b118e1f4c172827d060217d454782ab09e621440c784bf06be07a2672c6d91475338e03a840d0fd5056e0ad812c99c3061c3814cdf8c92241266ec5d90fbe0b946494cdb862207643a789f699b315543994c6f862231ba66bc9eb0fb528c61ab8a308ff317ec223861f0e8a226412586c50cbe1fe404d407b89f2150c03d4b858c922e12585c22704522c2c15c4cd5818a032c37245f7883217da021c0430115334e42a87dd199b03044d8c9b10659331645a8856996332c42f34cbd976a195a65ac2550661326e0d881b90e0927ee13585c713f60aea64cc231057132463ee8c6f84da292a5f9c5bb17e531ae44c8c3f862228ea5f1c45918dd2f2e0cf89c7116e28ea5c2c51514e12d4e1728b4294b7030444d48b991721c4a059c0bf0166246c52d4a8395061cda5a7cc9b155a16fc3068c5d07c128f62ec8a3c946317642858a30968709f440b424389da139c0c28242962709f44724a3189562c4c2768007030a28c255bc2b90576037448d4a5b96420ae2506c36f044607524dcc1b903621b9243ec311061a1f820accbe1005e0f7a03ac159181201d217bc27b05b601f403b883680eb01d413d815905b60bdc01c805300aa17843b381cf12b62ca45f4801901ca01fc5b58c9880fb014c01c80cf055e06b40da807d17c10bde03a815905b609ec03b8767106e0bdc16d827b0ece01dc1d28837819e045c1578c03007606b45f1833d07bd0bde43e886683db07244d984af18320bdc0c64077818a039408b407582b230240ac82db106e1dec43387d70bc2073c03a81ed00ee179c4dc80e501d21af4442886509ea218a03bc77b00ea07b40e785e105b61cdc44c86c506ae2d3c431807702ca046c05681a7053101de131832d00ee20124dcca0d023107b60e785e10ef60b6c029805513720394074872700fe07b44d949b98bc22f0416782870e4d25962b38c40906f056416d85e1007a01d441b840110bd1af60e785e10a1a2eec35e483782b20b6c2f0803d00ea21fa0f6c4b3192d01de14189b880eb073c2f082db01da25944e789d91272040c19f403d807600f403a8077176607b4192435583ea2d0a0acc15906aa177416f8c928a6b11440b1ccbf0e8a1c4a0acc16306aa0564038884f0ece136e1fd885882b3058c3de87d706aa177416f85f50c2e17cc5e8877b0ef2207441c853510b22a3c43181a314ce201430788370506068c12d854314b60b3416580e5037e136c12081590d5207f435a8c6a94b7096c1838321064624c455b8c9d00fe1b6c2b584730102221c039865e906f21641fd884e8a6b0d542ee82df1921058e1aa85dd0a6a2e441aa853502c601c62ee82df04f62f7c0678b53102e0abc1f183dd005e0f241a0818517d20b2c192883700e2016408d453586aa177416f8b590bea14d45c2490990de20f43be882109c514d61aa81630a6a25ec61f453586aa058c29a897b1795150642e81a314cd14d61aa82df02c625ec54784010bba0b7c5ac86490bea13cc41a87751032216c42e81a304b60ec4484816f0e1a1c8c19989d50a6a161c2c486db009215ac2a0888714b601cc54b8cb3865a1b6436d88e9110e25fc149497b85be25ea624c25b1891324e2f987fb0ca92f9e3b888151062138c42b4b1f8bf62a6253ec40d0f71058e1aa82df0bba17d41d285dd05be03b40b14a0d859207b441b49f38d5607a24b2c0ed13e52426362889919890d561aa886712121d9c43f490986aa219c3eb87bd198e1ef43bc881d107233023b3c2d704f61784076892d13e62f04329c0c501960cfa1aac4190f860d5413d82d70da6217c4b280cf055e0ab465a865310ea1d9c405830d14fa1d3c3a588990e7a32f23b3c6d310be0b5c13d80cf055a32d443a82af08da17840b7844b049e28341978307059a0b2c07281d303a21c1401783e3163e1d9c484820f02b1283636c86db0dc223a439e870117ce188c4a184890ace14cc2a3886d075221c4284859492cb32cc369c2d704f603b44968bc118f90f4616b827b0bc2324c180860f0556003c00384b3030e33342e482fd086a0f421aac4190bc21f0c3c28829108a))) (q (q (ReplayFast.packedGroup 6 0x26bc0c78303069e1c9c3568a71018e1aec2158b4f0d9e004431389810ade252a200c04510ce01d43f784db0086199c27984fb0a02218c43284ab0ab226544d78727080221fa333c26d06221824444872d0e6e22a444c86c50ebe20bc195832d052a02640c0822702ce022405e882289b7011442780430cce204c26d468d99520aca232c2e108c9199e0228867008a104c4274605850203141574603924a1c9a242c4ad18fd1196180827d11862494601872688570f1c5c044298a1a134a207c4af131910061e2828b01ce30ac3c143f58b7616e422441fb836a279a0abc2e1019e0f141ef83dd0726055c232842b14fa0ebc23d4157878a0f7c15982ad11e2230c0d985bb07ea0cf2022c1570086011417381f103f60c4445a840110c107ee0ab804300ea011417380ff03e313bc214890e82af01d46788045808617fc022405f819e01f441b83c90891011602f8045019e010c1708b43007201d4514831110fe217c549880a80730b8406783c507be0f7422c803902ae29f423d85bb04fe2fcc1f983f5067a042c0d9840f03e213840fd447b85c201f441b415782ae11ea224c2af036a2ec201cc2e1019e046c08a803900a601f4073866680bf017c20c87dc81171444045405f808617fc24283110d1a253c42288290f0a217c236816f15262b3c33986d90db622a44748699110e2cd44b4864301ba037c3018605046232cc44d8181017a196432d86770d2a1bac092844900be04ea4a7c87f0d1b1214188804501f61064414878502de2b3c33986d90db622a44438b350d13035c1e283e50d5a226c0c080ad016202f41ee865908b21a243d98bf901c1121603a8a28833319dc32f819900e5011620680750fd60c440228cc48853146c32a440f82362ea4049817c875f09f418242038e761d144748899090a27da100c26d13f9011602185ff008907fe0298116808b011420c8854811712ac4a7404599c62d4c188804301f630b4180840f108a20a43c2880b02de181c13a8a93159e1b6436f88a90d9e23a4214897505ea260452e812103fe080410180e10d121a3435786590cf6018c1d7804504aa022a616c2e1081e30a25a9cce30622103c5a94c2b82ba1eca079c2e1118624943948ca501e530a64618c7d05660ab41408bc2983b0b840da82aa96a705bc66949c3873e0e7432141b7836e270a409c2e710252d360e584ec94fb0f3407387b293d30b84180827d1186205c60180c50e05270e0d78702825f1dcc0cb8292808701d402187ef13d21f5c09789c310ce0b9403743f184b60fc24e1cced0f79235e3988cc6825f04bc02189e90fae033c3de80750fde29f446b8805049e0b94547886314e6067c36c86dd11521aac4ba80d713d6045c4e1886495bb13ac541c5df06ad29f602188670f7a01d43f78a49862228ec36e87310a0e18224fcc50313f504be02187bd00ea1fbc42789f910d20c4451d812f0db527e6021884f13f2136a4f4c0430f7a01d44f449f993f2176c30b8043109e1ef403a87ef062229f44318a490fae2d5c5e58bd094fb27e4021807514921f5c1728a8e949327a43de49f9808627e24fdca830bcd27e6427841310cd27a663787ee92af056415748eb851617223b0c5b90b8622a447487490d63190c225c1bf12c90ed61ab84ea80b72d34320404380ea016c3d68311008622d43e2405b80861d8403a805b076a0c4445a8cdc876b1fdc3e382e502de112c12783330db61cf431189430a8e1fc43f9851509de03fe20087ec80df1764649405b808601d465c831100ea010c65c826d14922b3a02cc82d0bf62afa021c07500861eb418880ff0ec201643dd805b0f56235c54980fc80b711b43d683110eaa1ec43da816f159e19cc36c86db0dc222a447488870e022cd44b4864301ba037c301860504621ab444d8181003e196c41386eb08920ebc24440598c5a01643d5404380de1d8407f80750d62010c07e887d15261f542ec82e511f2093c51d89eb151e13cc36f885d10b61a044ab404391ae1f543e387590f961f3c2368311159e1b6436f86e102de22a4474870112fe25a43218cd705720aec30186050ad6096c0e080dd01be0ed4244844916ca1bac32d805b0085235e0678b528d6331bc358415b85f2056c17e46b180de01d43f6846d11ae05bc5bf86db110e0c343f387e30eba1ac246bc7ed08da3272037c76101fe01bc316c5db078a0fd406782e516ae12041ef862d056623c4156802f0ccf09fc19e406f81fe1d842ed83c500ea01bc3e3831102de2b3c36c86e1115223a43808cd70762199c2408a27018e1bf41d680fd0c0e27e44ba4667878a10ec22c84610912295423489fb16b90e2e1888c5280df01d407f876118de0e2a02cc3110bb60f140b7832d0db21b6c4548887166a226c06b80ad07e612041ef842b08f601bc0ab8113005201621d6c4b310f50e2e0b785db078a0e2c43e83ad0fe2068c4f587f304b60ccc33486db015a221c2408293185a09ac5ae43ad8c1e176c1e28989075a30b424080c713d230ac38143ad8c1e12b43cb887b18390e2e3ae87e70fc632fc391816f065a1b6c370888716de27ac3f9825b193a11ac2378b6d0a0a0ec42b4856b075a1bac32f838b0092199a43dc28911c91d8603a8add0ec221ec3fa887510be0c4446b8c4290f721ec1888403116a21823b0cadd185233d41888add14fa) (ReplayFast.packedGroup 6 0x17ec2ec81a1007a0b34154878f01da0fec3ea42a98bb203f414182cb037e2b4c49c8a8f0ff20aa40134ad384b6233428287450d3a07840cf8abd951e1e8a55ac3990e9d29c618881928e332b0438c8ac894bb1cf45ed4a51828a0112514c5fb151a289645988cc9427096c5ed819b18421d124ebc5350fb5015e57e8056939f06d448349c9839e14442f0878715fa2fdc1678be9020e2212013c1d303a223240de8027023526a655a845f08ae28d45da89a89373181c55886d90dbe1b3c474868105ea19042c48123029a0ecc1d58b64920f193448349b380aa046a4d2c257167d267632685170ab2225c267498d869225a221ac60f1626056c21a82fc92e309ec076892d178233524b7c96f0ca630241fc496f92de06844b8895d84f617742fa803d0ac60fec4ae886092df25bc54789718da60fe24b7c95b0f8621b41a484ff12d3250c2a6819f18ed256e13d85dd007a29dc4ad895d98a224b43cd81d11295256e0d0861714ee17745ab864f1272063c27985fb07f6253e42d885d0e170d24466870b187524e653a89a51619194e13d85e301da24b44a789390ca5254632685f90c0e202c1808ab50c62115c5da494f84f6178c076892d139200f449c894b819603141a0493382da32d2493c27b0bc603b4496893918f90fe61fd885e83f311c442f40f58bc209ec0e78be9059e0b2c01e8511110a0fe412f80f503f22d0c5c38324920f156444b8b4087f3178c13d8be9139e097c1fc81f2919702b44b848a78c9e143c457487f8c9e17ca434c87518fa183c0c382f890732ecc13d85dd11ce0b2c2b180e5030a1c8406580270236074c464483797861f0a3fcc7f901f920760da89b8902f2ecc4ad805502f2046a402c5e113ad1fe6492827d055a0aac01585dd11ce0b2c0768185182d1f460b58b3882e305c433b4779915223a42b28abd0c7d1dbe0d8896e8dd309f465b46bf99de1e42353c3110fed198e11382290d4d16762fd859d0b3e159c29986630c7d1a561e680ef07e5198e4ae861a888f178416941a1882a06821ffc30706220c343f781b381fa09ec307830117a60ffc17c41ad836606b400a43ff8186028c2ee82d914ea00f40158187158d0fe60d681b30e3d09a61838311061a1e4407e85dd04f60b6447382cb0602205c15580a1030a00ac38f41a1807228ca061c27b05b20ab2057c30706220c343c887930506183c1808bd30c6218cc61a842d0dd2235204dc54516c9014601c8695018601443ce884f10ae026c18887eb0bba02bc5f387b905ba069c30c8850815f1e74427885701360c443f5830d01fa0a0c2ee8be70f720b740e68b83015d02ee146876e815f0c443f5830d060e1e7441888150ee202e454b80810d7e28941ff409b8bf620c440a8771117a2c0c36c86db08d623a4443873d0c7e257c389852107121bb437580b9032e06943318773015e2d2a028c0c30d2a02ec028809b10d2064c18887ef0bba06840cd87bd05ba069c30c8862834326744488741193d064e0b5817588a222e204dc695018602ec208805180721e843d487a507f21e7c2ed8175060e0c4418a83130f22064c28d82dd007a2fac4d983f90f3e1d443ca8799050607341668a2501de01fc12f871f01020144465809a8327111c389874511321d443ca87990f1a28fc1344175888e080c38940bb81861a544028311062a0c4c3e881750aea195443487ef17361de440e88390aea1ef462386690326068405d895f0e8a22643628af1174102ee05d85450a6e1fe436d8af11742242c448844117911fe64438c31052a110456946698bf602ec4ce8669112205c43a0871315da2e3452847d18d2a030c4028311062a0c4c20881758aea195401c87990f2a1d443d087a90f22111c389874511322e6c3c6817504d3026c0d087f881871a5401c861704d21e743e88bcf10a6213c0b980b701861ee44538c0d0fd51f46134884f00721e7434a883704ae0c4461c87eb034e066c2ee88510fa21ee241bcacf0db6221c05b817301861ee4604881391361faa3c1c9270b0109a634a8039081a185c3d0878317a2219405d816b04d20c443f788a701861ef2134c0bb102609a2411cad9190a2da2409c24f0336254419447838176095c0b587831872030c18881a70f7a1fbc407886284d31ef428d88a70fde09a45888858900b00e420687a10d2a1e0e0b58ccd065a1fbc36d8887133a30240cd87bc8ef7081c10e47278bc2073c471469580721a543d388670822215234ac0390d2a284c42746958072136e20e8a130f39011600f875f0132011210cc0cb03720aca0abc9330d5903e628984b3169901d6024891a808b0cac19687490112089c599403980ea010c022877b0072136c10c87d7019e0b840ab8be501f21122333c54d140511963a5873d1729086626d8045007221a403a87ef08ca1aec36c873b0d5a263c10c895e88cb09b418888a911d21d7c4fb844b07d22162225c3c519e50d3e2e282ae84030c4445488e9105e112c31f407d8bf6080201cc075008a1fbc021834f0fae1194402827509b60b840678311007203e403e811b022e059406b890681f30b843bd80cf17ca0a0413f872700a603e21a7c0430bfe0d3a2d2c32b065a1694044840182ce06621a7c04510ce01d43f7826d051e136c18880430802201433384f309f614044318865095626542ac8b4116d2)) (q (ReplayFast.packedGroup 6 0x21d20f7c01703de2996209887083df07bc3854669908a1e1441485fb0e761d1447484010c7e0e6643685670e4d07be2fd88cd03de1d04398876a83df0e640f7801710521e144228a610f4e0c54189825717b619a43a281a5032e22643628aef17412986186880b002e28a618887f505060c1c46ec2db10090e6646e839891df178416543fd8e8a2264477439987fa0e62500c73b0e8a23a444c863f0af60caa385c2570e150e662fd88cd07321d12493c2e112dd0ff60f784130622005c3ee87a70fea0b5449383f883df005c0f783fd0f8a1e24416884910ea21cc28185359982179a1fec1ef07fa210441287c10f0214d21fec3fd002e1f0c28080170f86235e2fd8a9487fb0ff42818547175d0ff600b833790521e14422853483df0cdc3e2887307fa005c43a850303de179a1fec017066e21d43e288730a06179c39b889904b61f7c3d4832b002e21d4183830d062220343fb827d05ae178416680ed07fa218219bc3370f8217ec466801710e2235c3a04337802e0cdc5308a29066f005c19b84130f8525c616b8970866f17ec12d83371402005c3ee87a714ca17ec512ca2506552996183830d0622202c3fa827d0bc20b5c16682cb01ca074464d8ca2866f17ec19b8a0195f2280219bc0170fba21b462684f90f4e096c2fd83f112be1fd43a285e104f60b5c44c832b060e0b2c0df8451066d298620b87c2940b28143a649ab8bc626aa4e3c57f12bd24563278914802f005c4e34a5f8a262d7a00bc1a1002e297632585d90a2617ba45cc3111172226a518c8a911d20adc31f81bf0ace2b8a331c54d0cc605a45014a1d8c9e2e6a50dc741119927f62fd853f12be1cec4748ac10e8a1d443ca8791062210024ebc5ff0f1d271e4e389d68b4b1aec36c85a482e305a40b849d7882a005c4eb82e705ba1ea43c7807d0f21100644c86c506560cb412e824d0801275e2f48016887b10f43a748dd84ae23745ed49c7816a005a44bc9df0f5102d617185e8815f02d444b40178342005c5b38415015d26e650388b784ae30e2057c01713d602bc0d080170c961e345ac87ad06221efc3e089b90f56281c4e388b710ed26e60d080170c9617645ab498d8c96183c18086330c6230d422b852a80f7093c0cd81e1006e263c564824b191e1a8403d452b8ac214ac13e82fd02b6001400780a317f902d632580b4837b2a1c01581850379256e3258a5e915f0c1c43e860f04fa2f4c17c86330c6230d4216852b150902be20a80ae8a9f070c1a4824f12da153c1948049028a242c06089b8897f12fc38686c50e85225e32585150ab220ac44b835709a2133c017835308be27d4518883b037502d628a882b115e28c2057c01713d6068400b864b015e245c05a4157862230da05ac64b131a2d6461e828f12b61fcc4358a1b06220d2445f81570d761b042d684a51152227459a882f15ea070c45f88910dba1b0433686c30cde0d244128841049e153c4b68329008e01240a2891b15e602d44dcc44307a9096645f86bb115220bc0e18311186e190431f8259029e290a4adc64b16b231bc3f3875d0fc61fc40d1895a931b1e943a887950f321e8c50e895b938e32fc38640af8342005c3258917015d008e36c88e90c0e18fc2b486db0a0a26e40118549112902be4ad81a1002e192c05785d916ae1f6c62587c70fb2263c45b819f138d02be0d0864b0f4a1e3c3d180af1795256e0d080170c9617745ac8a60923326dc43048b998a61aea00bc8b9002d00861ce8020919717ec322861f0b5e1d0438484be91732cdc0d0466381b20c442fd8c611286198c12a873b0cbe22a435089e1056e09dc0e2483984620dba3fcc2e512311c6616f85ec83b705a45724017882a005c43987c50f521c6407e825b0bb224c436c86db0dbe22a444386810ff221bc547850b09560b7c3fb86ad0e92063c0df81db104f29e453284e88ff324c436d888703461d0e060829881fb096c424882d0f121764183830d062203f43fb82df05060b2c54781bf10de090435486ab110e1b7464547198342005c43987c50fbe0b94547886f179602063ef82e5060e0c443fb88391271005e00b8415010116c616c8a8f10d630f44c64081904a21043c087c10f4a275c2ec82e5151e17d443584f31319005e20a8016809f0bcc019c1830389005e2fd80170f6a096c28287188043336c3f34017834200cc3c68017009e17ec060845113fa233445c8c310b6209c413987450e8205b40b386db0d8a1bc4195829907aa09340108826809f1eac1728a8f12b61db43d6825718d1005e3d887550bf61764183830d062203f43d682df050600f416682cb01d203940e981d10dca01fc46480170102013c54b811b01961eac3b989fc806700cc12d870b8656297436d42a98bb20aa21b0c25b0bf6176419586d90db61b74474873d0d5618fc4af85670a6614fc2bb87a30553142c2558ad114f100ce12d85fb06220aa401980370ea21d7416f8a8f0efa13e40f38af70d510cde29f861b0e8a1d0c34e868103ce0d842c442a98622096c15487910fc60cdc29a87c6866f0c443f1830d01fa0c542fd85d905ca09f454785f50fe213cc466853f17aa278c38583490e820ecc1d5818f0de22d9446582ae85530aa419b82df0ff10cde5478535066e208427c8b1a8ff31e5429a42a985520b6416f878e85530c3407e8283060e) (ReplayFast.packedGroup 6 0xc4443e8bd304fa183c18086e916860be401580a319c10476242802d056104460048013158d00965088a2e8037105400d85cb010e17542e6811d004a04443ee87c703120b7c2b18a8f18b21f5a088c025023a006c2e685d50b9604443fa82e50ac617a454787ef0f5a24a43f84111823a006c2e6813b0036047416b80250ba6081a012c11d003617342ea85d3010e172c0128ab30fba1fd4076827b05ae2ca444581cf060e1f0c09b8110804b047400d85cd0baa021c2d085cb004a1f7c3e38a9103120b7c076825b029a171c656806f0be6123c1f9414d91160c1c5124025823a006c2ea85a30b420b9401287f7151e1fc429f84f7069212ec3848a1a804b047400d85d3029a0474172801b0ba615d412d8a8f004a096c13d85d3060e18e4445886110b613e45ea411d8036172c2ea8791010e1e3c2e687a705b204742b18a32823b006c043878f0baa1e442e687a705b21ea42d185a10239081e2e585630ece103442c41f78ac60f420c4c0870fba1f1c0a8cc090f55053660489710f75044612d81d70b9615d413d80251566222c0768b291782074c63e8111064900965478c3d04f6009209bc13702771b4c5594137826e13cc53b4139925a252c3cd413784fa096c2ba8025804a257403740258b9600f42d088cd0e8a22641978165026e03b45e08115004a17d406283410f3504de2d083d306ae07dc49c818f129d0476604878d0a0a23343a08709151e1e8c29f8a1681c7222c54840db8f4e09a43c740b3828a05242d582ba809f09d430389750636008c18e86a30cc20bd404e80e0804709d4303804f0ac9006e011857500360e8c3b54023816606242ba801b002e1fd440587851052211413a86070046036c36c86db11521b3c47486990aca25d417982f5063618fc0c1809d0a4e048c0e2869f0d4219643578c8d00c2113c05f813e81b702cc00b81890fea15d443c4023802e06243fa80b31016181c2ba801b04b60cac36c82750d9e0bd409188a912ea02742b281c104ea21144148785004502ce2098a930db6221c0c480170fea296c2ba801b15261b64454801703121fd454b87dd06021a2c10f825b04fa23a44e186df0d021b7436d86b50d32183c08e80b302ce04ec0a8885f01b602b415880e3179621b2071c5df095631cc64d40db90521e14355860f026e036c09c80e300c210ec22186350a6614140a6415188e6037c0a8414d95ce294c2c140db84f20f0406d8678827723a4454814d029625fc15d411d860209f4307816d00ba04dc05682b1031e088410d853303fa18d417e843b023a04ea09bc60f027e04dc21d811d0c6a0bf42998aaa816720a43c287f50db223a44e188a90cee02cc3fa85050dba1aac5738206843f096c2b581c312c20ae2103c8290f0a1b6447489c30db61ad4178806d0d661dec10386d911d2270c03686b30db61c1c35a853b0521081e1b3854900c6081c10f42918db223a44e1865f0cee1b6c3778291074a0db41df84a907aa19f41a58b208ef7110c22783a48a77150c0cf853b0ef522064f487c68d171f0c3d388810fb90dee4d9807e83131a2c2ba8017031229ac54986db0dba221c3988ab71016249c1bd87dc956f14044c34a938aea006c43b4a6b882615d40c4801b002e202c3e1825b06561b6c443837b12df1a2c00b87dd05ae25ba2fbc5d50bed02ee12480ba82bf06bc0af4a318baa336a3f4c5e30fd123b604388ec8473178411c401985060062363c5e10d8d17de2ef85f6874b270c1d247618baa28c22ebc0870ec10e2e043838a8403021c10041ed8bae2ada0afc28503d904460af811094c30a1460c481785b6205a339c0870ce5076604381d893930b6c4e4465385ae194a02fc2e100bd26fe2f08b6a8207000c08149ad8bc226b24d4c5e118f508e6286823880332f7c00c48ad8c9a26a2440c2e1185121a61868a928d8f0a14363422589560892214c4ab085101de16b807690770b8460147738b7629aa2f5c2850bd51d7e01d8bf48e93021c3af46f5810e1d2234ac5e30d29136e23f84da81f3176407c443588ba2f8a1ccc5e1107508f62ac8c12831708f40c54189886a006c54b801703121a2c20983988d17005c20987a68313005c34585010f86096c19586db110e32243ee830103111a2e3d385030f1910d654b801b0d1610d400b835f07330b6c37a8c2907311bd618083998fba030443b82570db6221c14c8295034e0e644b04435952e1dcc00b82570dea0cac36e87310bce062645680cb00f20c8416b89250dd20a0c3c38c7d110206242f084348ee70c0437ac01704ae0cac36e87310bce1f0c3ee80c1199d1a2e00b87a706bf0e8c2f3401b8826006a096c16d16fd01e6141860f06022f4c16b88ad05f224945d986e90196061c1be812d00f22202078c03b01e201fa071c44f00c604f200dca97002e1e9c00d801714c21f0a04fc16d0665006e00b87a7061a202c18887f510d21f740608ad1002e1e144228311062a323c345801b07f6038a00dc0170f4e0c3440583110fea21a43ee8785108a20a464586c10cda096c19986bb191e32fc37a8283060e0fec06087a70f0a20a442f80ed0bc6141416981bf03ce078400d835f182a1dcc1e089bf013d2b4636d888711fd21a614183070c2e2f1416b88ad10d20aaa528c72d0e6e22a444c86c5166a0cb444d8a510d592a5e0f780170826))))) (q (q (q (ReplayFast.packedGroup 6 0xe42ea813e826f033c09b878b0f8a2f940f181c0811b185c03780cf011a05d43e081e303ee17cc02f85c707ba05ec24a811a83ef033c1fa4175951e05d20f1c619036a2ffa0bac1590bfe05d43df41c187ba05ec08d849516ae16ec02f417b80a62f820bac0cf0f621d542fd853f0c3a1cec47489c304ae2ce45dc81650f76046c1e2893a82b30c4409fc5ff0f59024603b8085004e075c048813f00861edc3168998827f0494067808d026e21cc547886f187a096c51d813d8a86067c36d86dd0dbe1c1c35586810277130c0f4835d0b1104de2b185b91205049609b86a68123185c0378077010a009c547808d012204944358139849e3182092c08d01221c2a091c029023502462fd831118361fcc27c853f04b618744f187450d3a25a41ae896c811b033c3fc887f0b7616e44ab4085851e007403b8027010a17a43dc40858fd6175401c808510ae17642b140858fd6175401c85ed151e214c1f8885080ef009c3d380850f220c4403b87a9147a17643d2825b151e17d42b187a309e602343d040778c2e01c603787910bda2a3c3d283f10f45009e147801d00ee048c013885505ee1f0a013c12300ee0a3c00e8027024a0bdc3e2895b00e1009e13d85dd17be0a3c00e812300ee185c2fd8125019e2d6447c82af125a05ec17b84f3031e1efc048876d0f82195430e87410e1212f41ab84a3004e2854421412598121ee2091c0770f4e02162f4878c810330243c6407784f60a3c00e81d700ee021404088550f0e21d406782af168617843698ab30072117446783e312c6326c0178027135a2fa464b8324824321c43268bb50c5d020604281d7051e00742ee80810ac6010c0388767168d0206147801d00ee021413d85dd17be075c42b8091019e2d6447c817b10e625ec157865509e621bc12d893506ae056404080270b86150c2788567134a2ac438d85a70e0e2a22042c28f003a01dc3ce87a70f5205344ad87a1147a1e9412d808509de2a3c27987a3011b05bc1d88543167502164ad87a104f61e7c363808317ae0ab2041c0d101921c7a03bc1d7051e007430b808d0bc202142ba809110aa01dc09d804280ef09ec06782af0bc21b4c42f8ab300ee093c0c788450f0a17845ef85fb03ae21b4013854d12863094165873b0e8a0c1c47488990d0e18fc4fb832f043a08bc29384730106290a048c71917210216046861703ae021402186550be61d9c5594085811a09ec147801d010a2a3c42a80cf00ee0aba042c27b17be02342fd81d7051e0074048882910e221543c2886d04b6033c27c82af125a2c544a18c2510862c3c013885f1566129439d8387010a15ac16588e91432309a048c27b17be17ec0eb8a7709e6048406782af125a0244435885b04b6174c0ac83570b86009c2a382cb09e20c1c2b38ab0812309ec067892d055e0ab45ef85fb0c2e075c0ac83570b860f1c013830505962fa42788307064201fc23e85671192046c04884990876187c39d874111d21c2431f83a112f1048653b84f30bf6185c13d885310a2096c5ea853f0ace278c30e89390e8a1d040c7869d0e1230ec210835d0946078c0df8c5a811b185c147801d0f3a1e9c2ec808d114e2e42046c5fb0c2e1e9404687a10caa240462487a2811b096c2ec85fb0c2e09ec54785050f462f5429f8937112e159c2b4856b07520eac1d9873b0e8a1d0436788990e120234157818f06b630ea046c7990f2a1d4413d80d101921c7c0e88bc109661b1c16584f1078a0c1c1f685c9065e05940b38499121610ec56186110f262984091818f0c420bd203bcc9b01ca023403b40db8bc2073c55180550031018e06581b9055d007600e85d500c61f743d38ab30da61fd2031c01d0baa172c00d80630f1e1f6c3e382df0ff5018e00e85d500c60b9416c879080c700742ea85d30b96006c148803d00c6143c53b406384f61e9442e80ed178204e453b401d802e1f7406d896f0fea007443a80170342006c43888ad0602202c13a8951108a20a43c2847f00c6038c36c8933065a0cac0b382490cca01b437f87170d4604843a786cd0daa008a090c63f0c8215b41b685270a4a11d44c083bd0b65038e13a88a90d9e23a42b289810c7e08c429380230ada02fe352871680c709d400d8a730db21b6c45486cf11d21a644ba8565062e260417a863f0c82053c0e085270242048c2b6836f0e221c5c22780630cb6199405f816d027d007600e880b002e25bc3fa88450f0a036c13a85fb003605d4466816702da1cec3a288a90d9e23a444c8565130218fc4c782271489007600b896f0fea2114414878501b60bc42fd81a108fe006c0ba8451119a059c0b6873b0e8a1d0447488990ce21bc431f8641131e08a433d806d0cee1bec34b87150ada0db42928475077a1c9413c8b21024a02fc1ea801d0279036e18e83110036036c34987c70fea0b9414840db861a202c183828301b61e3c3ee8a9105be222a06dc30d10160a0c2e5830700360f4c06d82d7111609a455981f701c5036e186880b060e006c3d380db043e0b64071431d802e1f7400b830d10160c443fa87a7060e09f416b888b07f10a462e587f50ff61fca071c28301c60a0c2e58a3311162e4455940e381c61e3a134c21f11162acc4538978843f1e9445387a6840f218407687a883670b54402418985aa17845ee414d860e0c340d94137860e) (q (ReplayFast.packedGroup 6 0xf40f1c1a300ee17ec0438cbf0e8a1d3c4af84b90c7e152c4cb8b06807b00f4183830d10120a0c16682cb01d203940e881d3002a0406464807f019a04020bac75d0fc6021c01085fb03c502063ec81d9007202043ef864b08ba05d44ee82038b7216d4177417583b200e404087df0c962d643e387ab02ea335a09fc25b027d07662ea8a9112f61f1a040c9d70f56020404687c68103177416f87190bea312c3ed84f312f62a443ea853f0bf61f3c3e5875917aa18744f18bb90ad218ec39d83ab07660c1c18686f717261f241e18283059a035c1ac83ea803b01c400e80870072005c04087eb040607645b3885683b30c440438017007207643dc8bfb043f1c2c42941d98bf60c440438017102a20c43b88a3103b21d143a785d912be1c4c31f821d0a420e2421188530dd624c44918b6e8407021c00b80810fd6214410f885704060c440438017117e224436e89eb1262214a10fc087002e02043f588310ee207ec101c5ff0f7107ee2fd8311010e22fc1f881d90d761d143a788a9132e09643a44081810e005c16f8081151e2142040c087002e0b7c2ee80390ac6215c60485ed0f72214c0d18076803b009c00e87d280e3009c3c780710f1a02043d48c090f220c440fd82030f3e17644f589170f4a192c12b88770f4223f436c846d037e23a466588e28407146460487910622176c5af8cdf0f421e941d8825710ee23f436d86df037e221c34088e30d5a159c0c7858483f7009c3c780710f1a02043d181fb0f52144c04380170f3a17642f7864b0f4211b41f289eb0f4a30243c883110f321e543a882030856087c1ee85d70b49087e18887990f2a1d4423088d5096205bc20086730e9e1ac2101c31119cd07ee01380810f5201c43c6878f010e005c3ce8c090a2617642f7864b0f421e7c3c883110f2a1d440b78acf0ce61b6436d88a9110e1a243a4408180e21e343c78087002e1e742fd80810f4614644ac8791062207e445488e90dea18fc0df85670bb2238a0fcc26d0bf61aec39d86ad11ee257c0c78b2c8123176c0fc40818f1e01c404380170f3a02043c88311012217640fc879f1886080c3a78713113207ea0fcc5fb078a07e41c5843b178d07ee243832c83f317ec04383c5090202b445c4091810e1e844fe8b370f4901c63c780710f52024463787908123024404380170f3a07e43d0816f122e2a3c2ee8cdf0f4a096c19985050dbe1a0436e86ab0956142c2ee8b6d0ace0aa427486250abe155c16081fa812307e43d087a313d61e9412d816f01220cca0fcc5dd0c9617bc279850b03f107ee46c88d483f31e643ca87510f4627ac3d28cbf0e1a1c8c048807b80f61a6c645407183ae1e3c3cc87950ea201c417481f909c61e820fcc5dd03f208743d2808706c21e643ca87510137141418a825b197e07ec3a284b912be026c299816d00920fbc53c421d8c9e24120fdc25b11e614dc2a28cbf0e461d142c384b907662e4a0fcc5fb15321e8a0f1c43b19a2187a03bc5fb09f22c6429f85af13c901c630b80710f1e01dc2ee878f010e21fc3d283610bba1e3c43f87a5060e0c343c98283059606fc55e825b0a7e09040e0c66b12bd04862db82fe80ef1e843cc87950ea2138a013c28f003a009c03b88550f4e033c16b891d0fea175401c812110e2078c43a81c110da215406787f50baa00e4090887103c621d40fd843b08aa116c51a851f0bf61754188882914761b6436d88a911d21cf44fb863f0c4625cc2a882b903860dbc22581f883f7215406788cf07ba0f8c64d83c718ba07de2a989d283c710ac22e864d176a07d444941c1851e007401380770f4e0b5c3fa831102722472090c7f50baa00e418880cf04b6048443681c110ea10ac22e8b25176e07d442f86350602263c40586d904ea181c45488e905760fa432041c18a0a175401c85750c2e194412d85d50622263c36c86db0dbe23a439e868113ee11a42a386230b1210ec1d4849682431fd42ea80390622033c1f8887508ba0f8c1a2808589f2067c2a18941147501de172879d00ee1ea404281210f4a192428a8b850ab22df2090c08505ca01dc3d482e305b215d42ec850b118e12ac48b812106ae0f1424086270c56172414d8a788243020c153829d0ede134c2af862507b21722042c2e500ee1ea404289eb0f49021617287a305ca02143d082d905c61e340b787910622096c198809189f2096c09e408585ca01dc3d482e30f1a0b643c8864b08ba021415289030b7217bc04883550f4502460ba850f0f49021631986370b7e28dc1ca83da80ef0b9403b87a105b20b9435f407785b20b94171878d010a01dc3d2864f122d021616c82e50f220c44171878d02721e8a03bc79106221a4c1b04027851e00740138077010a21543c387f5019e175401c809110ea117421588cf07ba07d42e38be5055e1f0c64d886d024205d612784f9027f04f44c7409180ee0a3c00e808510aa009c3fa85d50622033c3c380910f8607ec01c80cf0f0e1f0c5f283dd087617ec0bd811b0c3e059424a84930e8a22641978247027e21c4288859c827f17ec59c409180ee0a3c00e808510aa033c2fd80270fea17541888787012221b44f38c9b0792233c51d83df08761b6436d84cd115223a439e863f12e6159c15c8cf3026f06fc1da4091810a009c3fa808d862204e2042c077004e0214048808d026e) (ReplayFast.packedGroup 6 0x20443a80270fba1e9c04380db10e23134334895e82af178c07681cf09c9052e06683e2821b00741838081061a202c3d383110fea0a0c46e40bf902e16e41ee4081803a21d401387dd108a1e1441487c30102026e2fd8087197e1d143a7895f0c3e12e431f83890a421bac5268b6e8103007401e830d0622202c3fa809b017e10ec040810b85060f1416885e314d10206013801d0fba21d43e18785108a20a465f874512be14cc05f87a7007a026c21d88cf010221c418887f50f0e0d5c080c4ab0a12274c2678399018300bc19e40bf803a009c3e187dd10ea21143c2882902c5026e00e80270f8621d42fd87dd153221b2038c4ff06260c5465f844508a61d144cb8afb00e1020600e80270f8621d43ee88450f0a20a465f874517b501c625c890b009205b44ea403d803a009c3ee87a7010e00e442a801b10e200f443a80810c9a15642848c81076e026c2ca403d803a215401387dd00e2007442a801b10e21e9c01e80db0f85020600e80270fba21b40d3801d0f4e009c3ee80870072215400d887101021f0c06d87f5062202fc32685110f0e1d0c35d88a911d21bd40df80c10946169c1fc85df149e13a42b385710136191c46483b708d228d422b849a8183009c00e87dd0f4e021c01c8855003621c405f87430d7622a404087c301b61fd459a80d706221bd40df86c1113a1b0c33788e904da21b41a4864d0a221304299810110be177c527810b0cfe17e4060894d07a9042e3c383bb0b521ecc234847708f2191c51a825f0ace0e42080c01d07f6215206dc5110f0e17844e481cf1546139402980ed01ca0d5c1cc8704817f007442a801b10e202043e1886d004e1f743d3882910ea02fc3fa81a70bf6006c043831104da1ab432286bb1122110422688a911d21b743a086f50c7e263c4cb822706dd02fe3c385e11392073c05f8aa30216139205fc5110f0e178416d89c901b62a8c08a805301da03945fb83570732185204dc64d0f0e15bc2b888c9180e1282040c01d004e1f7442a886d03461d0c44886dd0d82227433686c30cde1aec45488450f0a20a427f8349098612fc2d684a501021fd418886f50a9e2cd2040c01d10da009c3ee87a7010e00e442a801b10e213fc01e887503460d2425f84a7094a16b43a186c112fa224436e866d0d8619bc35d88e90c9a1e1c4228785056a0fe4076834909fe006c127896d03c20104024807d0652059408980ad07aa10ec250849b077211a423c807f0c8e088c2b680bf038d01f61898ab880e301f43fa403d804e00743ee833710a9007603885ff00390086188870a803b00f400e802700e202040438039020200843d683110bb2245c28584ab0c961f142fd809a804302040438039166e0204043803916ce020401088730fe6176428584ab0bf60c4404dc09106ae1b2a010c08104b6021c01c802101361fdc2ec89170a1612ac188898f09161b6445486f50e9206fc06b84ed06ae0f143d9409b887605d44c788b30e25008601087f70bb2142c2558311021a0f941ab809a821b0f4c1bc80ad199d008601083e506ae176428584ab013729bc27382430a5229e2010c0870042176408683c5012212043f1875d151e042465f83f30e9e11a404d89f6821b096c03a87ec82030b7c54740fd8b7e1844309809d98ba0f6a040c1d90f5600e42ec8a8f122e087416f864b18961f6c3e387df00eb17ec188898f0db21b7447486ab0c7e159c63485330aee0aa201ec01d004e01c40408087007200f403a886f01fa1efc173809c81fb01d40138071003a02040438039007a21bc3258b5918361fc422e85d913d6158c4358c3d04b624c436c86df11521a0437a81bf01be182c30681f5040a04344ed40df88ba224c17785330b860f144b2858280eb01c42ff8074813b192c22e82030ac501d60138071003a020401e80fd00ea1f143d6831113d61f04503807b98ca21da03ac07b010e00e406f880b10fa181c59b826f0346261435d86cf05ea021c45486c10cda2afc42087f30dea1d2404e814b187a01d412781e880eb011c03a40df810e00e459b81a310e6210441287f30c961174307831104da22fc44982ef0d761b0461e8533078a22a435b889d10ba1d241108af501be0d340f6407b84b6055c27c825b0fce1f8c3ae8cbf0e1a1c8c09e807a81fb021c01c85dd16b20b7c2fa864b0c9e13cc424882d0f121f14439897b01fa218403bc25b03460cac65f86db0dba1d3c44386ab052627b40f0897f12c201241188473033100f603885ff007901360668014807b009c038801d0102021c01c803d0f7e013459b886a809b20f4410877d04b601343f88c1b146202444c78c6911da216c36d85210a8a11c44438076809b176441e88210efa021c01c82df12f6216c02688ed126215a436c86db11d2221c39e89f712be11c42a2807796de1baa026c77f060e0c344058283059a0b2c07480e503a2074c08086e6807b009c038801d0102021c01c8b37010200f43da87550f621f043b6895f0e761d143a088e90d0a1c240268159080101362ec87b10eaa1ed43ab808700720b7c4bd85f50f7613cc0268307061a1ebc14182cd059603a407281d103a60404372404d8bf6021c4fb863f177211cc238856b0afa09741d2865f068e19d461d81ab009a0f9c1b1403d8102021c01c81a300ee2104412878103f617643f982df187a))) (q (q (ReplayFast.packedGroup 6 0x20e415b41518f7a1eb40b98666821b176c1e28b37021a144c2f4888305c614fc3ac87cb0f9e1f1c4af8c69140613dc18885d50e761d041268cf30e1205c42d7814f96420d3425d410d8f5a1db40b58a0282170374046800706ae04340a7810b05c601ba0a7c7b70f7a1eec3d6846d18cd04362fd810d016a1f543e3831101b22cdc3b087db0e76277a086c7b70f6a1d543dd86630f59042e3ea84050fad03760468001000e0374085807102a1042e2fd8c09166e1eac3e0810b060e1f42085c2d9121e29dc13d83c50bba239c16580ef03a2138437282610916289a06ec08d000e302420487ba81b7007400340bf81a2032400a408d800e020627f8aa080e317745c84049878a09845f88a7e803b106c20488588003001c00e8087002e215c42880010f72144c60487eb062209b45c5884d118a17ec04386bb110e23a458485f6804f17f44af4001810e005c42888310ee200040fd87ea8003021c00b8851034613fc003804b102a20c43b882b5000201c40f1400189fe068c32288cb0e2609c4139834d0e8a000444c869d0d46092c0f2401d800e007420a87d2803b02d400e80490b42001c03b885710a21ee4013884e80ef10540034049800e007400b885710a21ee442785fb004f15344d0401d800e00740138049002e175401e8a1d0f8d012628d8b9f008f10244264027803a02d43e9801b0fb50076003801d0c9e009c01e8c0f152100f632788a7181e1eda013c007003a005c3e9885710a21ee4453808d0fd5007600e8027003621ac0cf87c0804f21440cf87b8803b00742d185d5004e214c3ed87c10fe616c443940278036215c42887b90a7e20cc210401d802e215c42887b910a614fc0e08b50800f009c00e87dd0f4e021c01c803d000e011c43880770092117405f4077803a21d40238871000e063c3d380270fba021c01c803d0f0e020403b851700f6013c06d84af09a6134462e8533078e257c1ee873b1152037408785910b26097c0bb84a081bb009c00e87dd037e072441787f480f712b460f404f88aa227a023c01d004e00f43ee807701ba01ec3e187a7010e00e422e80db095e043408587f510160c340bf8575000e1e144148879034a1b6445486cf11d2013c4ba831b008d043600e807b0f8601dc3d3803d004e1f74043803901ba117406d84af0aea001c0c7828904ae05d43fa88fd037e12d40c682090ae6143456e8bec80f70074013807b0fb9037600e887501ba202c186870a82170074003818f0f4e0b6c0e485e114c1037600e808101ba1c2c43a40dd803a28a43d340db8296233c3824081803a009c3ee87c300f7066c0034077800e007401380498fba069c4364047804603745624007809200740238081004e1f7404387a7007200f422e88cf02961c140d78907000e21c2024c01d004e1f743d3803d010e00e40408049004e00743ee8007800e1fd4188807a808f001c00e802705d61f0c3fa803d0fba021c3d3803901021174023807710e202fe0cc860f021901de188825b0a0a24c436c86db0dba22a444386ab166a0a6460281e8808f0074013803d01021e9c3ee8087007221b40238049809221c2023c01d000e1fd41888076800f011c00e87a702ae0d5c5b88081007a00743d38027017e001c43840bf8fba021c01c8049915a048c3078302800f0204023801d0f4e00f401387dd010e00e40ab835705b611744678787009217840e784e501d202fc0038053019a289c3af811b0b8e13c44648245100902fe38289ad09660c9412284f0809300743d3804705b600f401387dd010e00e4040845d0f0e0a0c02480bf06460c84464837a80930a0c00e886d09ee02040238049004e1f743d3803d010e00e40ab835705b6117446780cd0e0a07242a182570bc212cc1d68c8309e22fa41e381050ace11f455884990b4e0ea43c14049803a1e9c16d8307061a202c1418804808f00743d380270fba021c01c80810f86053c0ac801d0f4e00f401387dd010e00e4040845d119e036c0a5870502fe1f0c42287851052183c085819910be21c412d850512621b6436d86dd11d2221c355829303c207a4139897f12c208c4023804908e619720acc01d004e1f7404387a70072020401e845d01b60c3440588cf02961c14183810b06ae05620ccc64d15b105662f581d1073210ac1f184cd096a31720a5c3510295036e00e80270f861f7404387a70072020406d814f9016299c438810d860622b206dc08101b60074436803d004e1f7404387a70072183c091887100ef00743e184ff004e1f7401e80870f4e00e4040845d07a621143c2882900ee32fc49887390e1a1b6c443829681b7009c00e87dd007a021c3d38039060e0c34405860f0246147414180db19860d5c086412388ba19341778893078e2ed2086c5e108ba233c3c383990e0a03344b183e309da00a40e982c51192044a06dc45d119e1e1c2f089ad059603340e983e31192048a040c10d003a21d42fd80270fba021c4228785105202043fa826d0d5a191435d8891088a114c45488e90dba1d0437a8b3513ee18fc196895f0462053c29081588103036c040801d0f4e05d60ab816386ae2dc206dc10d003a21d42fd80270fba021c4228785105221b406d87f504da1ab432286bb1122111422988a911d21b743a086f5166a27dc31f832d132e08c40a7815982da242a06dc01d021a) (ReplayFast.packedGroup 6 0x1d140ab88990d8a0ccc05c81da807b0a0c0eb800110ea17ec00380fb05aa00f403a83e50122215439c844901a203240b58705106e2ce40e480570a2221c2048c2d50bc60734141801b10e20b540eb8189039e144407780f1106e023a03ac2d50506000443a85fb000e03ec55983570a9a250c39d874111d21c2431f85670bc2073c54384eb09e20abc27984a3189d00f614183070365008600087c3000221d4436813910da0084003804b064e250c335896c8043317c5bf4001800e008460880210002001c07d803d10ae01d428c895913321fdc1888091078a176c58881e3095626540c88120812300840a84075804200f442b8001000e03ec3e2809113321fdc188810d078a176c2558a8f122e0ba403a81219016036e02d891280eb09f403a4091804200f442b8001000e177410e887300de202c141810d095601d448b406f84b60c3406d403d8036005c43989b7126900860008007007a0084037880f003a07c4171841b0fde02443eb40f98ab6133a037c021007a17ec000800700de202c07c81210bb6142c255841b038f0c343f781c70f7904861ab812081f317745c880f883cb106c3eb40f980e20c3445a87d680df03ec07c801d078a176c28584ab00de0ba413e85c90c22184c62e83df054e134a090c5d90a1612ac48b84e7048619542c58a7881f31774141801d078a142c2558b91122e172432a86110c2631744a983df09a6156c0158c6c808f184c62e4021807a000400380fb0042011c09085190956265448b8b370bb225642fd819103c603e410081f883230d5c03a828b05120cfa07cc5d901f229bc38186110321078e1e285db04c21d8c58840478042001c0238121901601c60b58070808f0084147803d0002001c07d809b0bba0a0c10e850b09562a3c48b807506ae13b4161804680eb0f142e4861101fa122c46940478956142c2ee8120804300f42fd8001000e008428c8959008e202c43e80750f8e17640f141d99152076203ac1b505c618642dd8b74808f01d428c89590f8e175418880470bf617642558b37132a1f6c4cf86d911d218fc2b38bed0dfa06461e488ea80eb0b8c54740218002001c010880b00ea0c342fd81910f5a176428581e3895606640ecc6d9154d064618685fb0bb2142c2558b3703221fcc0e3cce5033317543bc419184b6036e19586dd0dbe1aac34080b784b612ac28585d90096141405b8b5080eb0084405830d0002001c07d85dd043a01d43d587db1896012c282832b0dba1b7c28584ab0d561a0462280b783ce063c0df882680eb05640004021807a000400380750041026e1748a8e80432cdc010407d88121fb2010c07d0f8200843d6407d8bb2142c25585fb00fa1fcc18885d5049e0cac36c88a911d227dc31f84690ace139c2748357037e0f145c482b680fb151c385825b06221f9c3ae804b0a0a05ac54689d50dba1b7c0c886ab0d02079c2c483b300f901d601e80010bba087414181590eb62a3c023850b095617241e28357174a0bfa023c6110c2603f422d8a54807b00f40038415153d00f60008007007a021c00b804700ea026c0b887ea8137005c5ce864f043d01d628c8087002e0c444ac87ea808f021c00b87b900ea0c4402387ea80eb021c00b881510621dc404d40478bba087404380170f72012c4298505142500f601e8c09008e245441580b6808f14640d187d305c613bc023403d81b6066403a87b90f56005c01e81a280eb01d441581c18f6e06ae00b804680eb068c3f5885304b6175403a41a38036005c2ea87f28333064c3e9815985b22a3a06dc3070622036c3f587c70036005c01e87f281b7302406d87b90f56006c45387c081b705ac2ee80db031e087420a87d310a6012c4738b0d151a035c05682be81b7177410e884b04b62a344508250816f1f4c548801680e302dc54e40018002036c3e2807110de069c0ac417182d602dc4d84159800e30243fb83110119036e038800110de001c60881a3000e056448c887304b630e2000c0710002036c04881990fe205c460487be82e301c40cc81711212218a0b8c071033220f4410877d0136001c0cd8313009620f4410877d166e21ac61e825b02e1066600080db00e2001c04881ab148e2cdc3f981a7033106ae0388007163e06ac60489fe835701c458f81ab034e01c20abc94304aa1d1432f86c50171042e0d1808c81b7042c038800701b600740d3808d03320c4459b87f281b7036c0ab8071034e06ae0cc8b3718121f020ccc53f09ee05d64af8c571345055e0ab810a82e327540f481db0d52221c05c4157963e01c2046c16b016e2a6a038c08d0fbe01c405a87c480e3001c0ab808d0fbe01c43fb886f182213fc003831107ca2464439825b02d604f4198405b91d222a4303805b12e901c61f28071123221cc0b88c090f8905c653b84f310de012c12d816b033e27520acc409000d055e0468151800e04362048860811b02343ec810d016a1efa086c10b000e043460d81510836218a0a8cb370e1621aa086c04b0bb609ec16c807114ee21fc279886b02d62a3412d86dd13aa1a44355818f03ce2c340df80ad16c60b3a085c0070812216a06eca27179902362fd8001000e023406e810b078a176c086806f02a2144c17185ef0f961f1c3eb8655062217540b98575160622f4501846908d61b642a585390f6622a447480d70c7e)) (q (ReplayFast.packedGroup 6 0x130c3e183b3035226fc025c11f00b61fd2024c007002e2aba01ec30d034e31c443b402184f60b5403a401d80ae005e0038001002e007452f85e905ba00f401081e50836012a00ec00700920072025c1710fdd012600b8a5d000100f605a80178002001c01e80490096005c3dc808113fd005e00b808d010e1eaa025c049007a000400380fb00960144040809b024a202c2ed8cdf00de030a040c64b16be1174168807d0991014601e85db009200040258cdf000e008402880811016181c0ac850b0956071c45e86d90dba1b7c0cc86ab0d0202dc3f94081878a176c2558b1280a3176c3258563164a1174152807d0c65012e024803d0002001c025808110561054028408196ce014400d841110c9012e024803d0bb6000402586490ab22e145cc82a314f1012e003800100922d9c0254049807a001c0008021009202044ff408d8036005c3e085d516021eb2040c64b011a1eac043801701021ee2046c5db0ac6192c04682d90f721eb42ea801680a31f4c0438050810302040574049800227ac0038021009230f404e80c38836219204ec41b04b605ac198813d10c5012e425801b153d012601e8001000e192c024880b00960274057c3c5165e11741ed83951549027620a80ae8097176c2b1864b05b2012c046c3c5164a2cbc22e83db054a0e5431b404b834630f43f58851027e214a024c64b01f6263402480f0807b0004003804b007901f62df860b0c1a0272025cb67003900f60108001000e00f4405804b1522005c04680c30f761ee403e86490aea11fc22e80ef0c1618340648aba8187012c061816b01be098c36c86db11d2221c657885b1516218a06fc7d510d21f5a028c0510fa503261db8b7313b5030e59b808c815f01c43e9408d803a012c54880170c0e192c04687ab0f721f0422e80af02ca126c2348ab50c8102be5038caa811b012c204885b0a821f5203ec7bd02e61d1a025c01d12b601f459b804a80fb1eec3d68aa701b21b644548974809730f4025840910ba05ac12d8a7b13a100f601e807d003a020630780fb0c96117444980ff0b720f241e385ef010215742aa838315520024009872a810313cc04087c10fb6042c43540818c1e02044dc87aa8103012c12d832b0dba1b7c355868103ce06fc06f407d807a183c1808b55003900f601e8a91035500f607d81c104fa0c042ee82d914ea06f406140218002001c07d830d0622202c010808d0a3200f403e85db01022d7c1e2812502c212ac1d6899511ca0a2c19f407d901e01f2046c00700020c34405802101f6023406480af013604961e285db050612ac47240af8c1e02bc04387d300361f6c3248822811b001c000830d10160c440468a47000e0004186880b16ce0082046c021011a2a44057860f01f61774141801d0c96117444985ef0abe155c262835511b22aa2057c0170f721f4c02880af1162214a046c301011900861888021007a17a416e87f10f8e27ac3f9812184ae069c61c40818bb602040438051002e158c16e87ea81031f1c3e982dd003617c43ed403d8c2e0b8c0a68124804303ec01080c901e200f404040498c1e0f1407f85db121e17bc17482830092136447240ff8c962e3a01eca070c1e26e401e87c10c92106c07740f18102021c028801716be21443dc84f3154103261888307029a2f4c06488e10c9619240ae81a30f660f143f540ef8f7a1f0422e889305de15742aa8b4481930c440a68301115d0236188814d115e192c07f83fe80430084204808c81031eac04087d8811b1eec3ea8a7b007b093c61c40218622053403e4001819202341f28001007a1fd41888875004203bc42a873901e21f7438588710a2e043613685d5062233cc0fc40f1800200f43fa831110ea008406480f10db61cf40da870b12be21c429989d281e3244400340ef90ea29c400340db92be1c4c1c48423108d032600080070f86012c04683e5007a1fd42ea831110ea00842fd88450f0a20a41278a3b0db21b6c36e88e90e7a1aac4fb863f01921ce406d827704f225cc385895f051a0e2421186eb0cb606741b781c303bd036e000803d0fea0c4443a85d519e60232064c7f5062221d42fd85d50f8628ec36c88e90c7e159c36d873d1052006c0f78c9112be1c4c14685090a66154422084ab0bbe13a43b78a0c807b000403b8855000221d401e87dd000e008404685e301b601c445a880b10ce0a0c027403d800221d4010808d0bc6036c01e8007036a0b5413d82ab055e057c0c9885501a2032438240db80420004003830d10160a0c04685e300ee036c42a4091887e02e201ec001000e024440587c314e601c43ee86db0e7a00f4046830d078a008400088750f0e1c2c4af871310e214cc21d80dd0362274a06dc04f14b102e62a8853d0dd9024601e8001000e29640008021050602342f1804f878a024402786110f2d02461e28a6905a102360008057800e102442f403d80022abc00340218002001c01e880b061a01dc01087f50baa09d40ec89e110be1ce406d4021800221d401e880b061a21b442287851052001c01080570fb90086000803d004201dc42a82d504f60c1403ac8f1139900f6000803d0fea21d4436800702d6199a02bc943034e31843a2824902ae22640b4832c807b00044368021000e000401e87dd10ea015c0d3808c80af001c4148785108a0c4c18a8943034e) (ReplayFast.packedGroup 6 0x261a06fc4ab1369035e1a881b9069e1352069c08712a9027e5c684b91442242c40f809e814304140508b30814b021c2e787d481070e0c009800900220cf41a083da80ef0c6402d40478c22011a028c30d01b5003e000813902ba17343a987990f2a1d4406b85e101be117402885e70e6e2264007878d197e1e3c00b80a5010620441e2887b00ed02965928810801f1d4c09c80df02ba11740008811078a289c06b82d116462c940e785cd00a2179c39b86c50e5a23a42f080a5001e12cc43d89bf01a502960568139078a1d4c5e6871f0f1e028434a844708d20a54183897e80a3037c06b800100a202943c74051829a01440ab40a5800204e40ae845d0149037e06b800102ba17343cc87950ea21ea42fd80df0f1e058421d861f0e8a1d0465f87310f1a179c0e7815882c300040b087a901be1e3c052c0a502e505a614c8293015a16bc4d340a582720004052815e82c31ea406f878f01ae178400081390b9a1e643ca87510bce1cdc39780db0d8a0c343c9828302d205843d141698e7a069c5cb41618956058206fc0010b9a035c2fd80df060e0c4c0b4415f82be0f720b4c27b03661e343cc87950ea205342f3888d0e6e1cbc2a888990e7a325206fc5fb000217343cc87950ea2037c31f874f0e96226439e832b065a12e4389816708a602ea06fc001027205742e6879501b6179c27985fb01ae1e643a8856715fe020c06f843b08aa116c30f88d50e8a280428f889906560cb4114808902ce290a06fc75307ba053416a8be481b717ec00085cd0e5a1cdc39788e911321cf44fb863f0656257c2bc80da81af000409c815d08fe17343cc87510f220c4406f872d115223a44088407078a05a43d485fb13ee18fc23487b301ae0adc118881a82d300042e687910622204409c815d01be1cb41e2805b0f26177c3cc87950ea22c941d6808314a21e3a086c5df078a172413f80dc81bf1e4400085cd0bce037c3c7810d02d205ce27d87a282d31ea409c84f302ba00043a988110a0e14042ef83c50f1a1e940da89d300f614cc2ad88d51406115423b816501ba126c2c58bec821b04e40ae80010ea6117400b814d02b61e8c619815681bf00042e685e7102213cc3c8815d027200041e2850109f61e943d1810d0f52193422e813d15b102960ae84ab027202b4000828f0b9a037c0b486bb110e23a439785e709e605344ca80d3014a0f2405088110bbe1ecc2e484690bf203f4320830d0f2505a625581390002226c45d82950f221e4c13585e102c303f42e4815f878a204206fc0ad02721e643ca87510876115422e845b07ae23543d485fb0c3e037c3a287930d8a32fc308889b0f1a26a43c8415d8fca00020adc4fb0001056609c845508b62354279800102a2055e28087a482a3293c2b78adc829b141c3c6413f850623ba09ec41300fa1e7209cc03d0f3904be2f28000824b09ec16a896a824716f42568213041e08fc17d4121810e13d42f3411f86ea0e042b0411189f21c2439883a10bcd042e308815a81ff06e40d88340800f093c00340f98e5a1cdc39786cf11321cf446040f582f200e2078c30f04920caa077c30913e222cc56740e398ba03e206fc93d0de622ea064c1af03e5030e19688ab0e9102de56b8a570aaa21aa05ac9450abe254a057c3830022044204dc835013502760dc82b0813720643ba890a811b105c0004081958217ec424407396921342037c64d0ab2273c4ce83030865013e097865a809700f43ce804f0102214400088150ee220c42e6804b0fa6069c037873700e901be44c86c506560cb403982491919012e428804b0f7203cc180880100de1fac30380850002173427d85e701c61cb2037c7b90002194c03740858002173427a835e809721440258000810300042e6804f19d501de539879280eb13ec2f3405185aa03d2027c03d060e013c18887eb0f3a0c3440080790fa6214400088150ee220c43ce84fb00a21ee41d3806f880e213202bc0010b9a00e40d0879c809f0004027841310a1014600085cd0a69013e000803d0097173442b80498bf6153427d888c807b104c000401d8c1e0c0431a40178b8612cc06e400784ae1f02000c007002e296400b80010092013c4568871003a2c94056845d00421f74025880b061a0f140438877199e00f436c87c310da016c03e89a90fe9013e01083030097001c00b8a590096001c00b8001003a01241e2802101f611745928a2701a60a2c2ef804e8097005c01087dd000e0004307804910da0484438812314b1008600b800714b2000400e83e5002e1e1c00380fb00a222b4438801b10aa1ce422e80dd07b60084556807d095e31743f484770da223843d94021802e00741f2800100a222b4438801b0e72215422e83db165e0e5431a860f10160c3400389110dbe1a0436d87070db21b3c1c2886d09ee0d143c380dd02fe21143c2882904ae150c09e84c30b121f0c0d483b30042012a028c01700020c044058bc5003a0f943c3800700a2244436c807710aa1ce422e8b2501ba01f415084af0fd217243fa85cb00b5014600b8001178a00743c3800701f621b448886d911d2012422e83c5165e03741ed8385071a0d141ca805110e219345958949092e024c2348ccb0b3501460bf801700020c044058bc5000e244436f86810db61c1c36c86cf003a21143c2882909ee150c12b80850b12)))) (q (q (ReplayFast.packedGroup 6 0x29cc36c841911d2094423480f8827300f440087b90fd629cc18686d90832016c0bb847d0499037601e8ade8137026c03e855f005600f406f87b8813700f403e85bd0abe13541c9802b071a026c15286370c1e00ac40085cd0b7e107c20c813d080e25dc16b884d04b61fac1fb80770db1026e2e6860f0bf217041558629007a20041868a7308321b64474864108d2093203ec60d0c160202015c60d0c1616f462e809b00fa182c3068c5d00560044009803e80fb118403e402b8c1a182c2df802b001211841f0409b89aa157c040c0110026002401f406f8026318a035c42f086101a60da86048043083c010806f0f9d008603580010042141c3da4021804200042e68081109201a406782e103b21192035c0010b9a0084035898681170f145f7406b8e5a23a40404069883e1e62033c41900010086010800109f6173403787cf073a0e7c03383010ffa0c34502864280cf0004034806f0f9e09fc0334069800201a403787cf0562107c2098799019e20c2034c0010042022c42084fb0b9a063c2f384fb0b9a01bc3e7872d0e5e23a4383821d1582169c30384bd0ffa14cc180863108320882033c06f0f9e0dac1b4836500d601a40338413080e20c420c809b078a088c06e408b89f617340c7839d073e0e6c2a18b1d15021602010c06f0f9e0dac1b4836500d601a40338ae9095600843068001011606e40d881a3079e0a040f885c881170dac033806b06ca0da40348ae901161ed40a188410a0a084a045c06f0f9e06d404580df108214cc000839f0736140409c858080430dac033806b06ca0da40348ae9095601bc3e780210f6a14340da84d301be0e542ab821480430dac033806b06ca0da40348ae903160d5c2ef806f0f9e0084283821310822da40a1802f036200fc1308281079a2d72109c06f0f9e00840068212831701bc3e7800d0042062c4208501042507c62ef84071069062e255806f0f9e15646198b690a1209844c9856f03e217840c584ea84c33174107413982721c7202dc5d500b5008e18c80228167051c05940e386ea038a07cc5d501f105f623f817c84bf11fc231425d88fe195a021c49f0085096624c804284a31274021424d892e010a122c4a1008505e60bc804282ef05dc021424388ee010a120c457008508fe24a80428473115402142378922010a118c48d008508be2458042845b0edc021422b88b6010a114c45f0085088e22e804284431934021421f872e2d6a01cc64d007108761ce839f0bf218f210ac0130022002435c406f825e21140378501010e084e2f387350d02095c564406f908204bc422841f080e104c3cc883510620f1410a87b5025e2114043806f109202042fd874b0e9a1cf439887130c3a179c21d853309f620f44c489af119e1ae2037c12f108a0f142ef82150f6a084c021845d164a233c51380ad007e0eb43fe806f04de20f427d80d2842b021c0978845083e1e642838419080e104c02188351062177c1e285e70e5a1cdc47486c50102117459288cf144e02b435c83ad11761ff2109c47f0071083e01e88308413095c4294039807200020ccc3190331080e16b892c801709b404385e71112034c39687371152226400582ba84030a1c4dd41f38bf622320f3c237174d062613e805e8197021c2fd89f70c7e0a34389895f08460e241b7405789561722021c0010b9a015c02187cc813b032c04e41438ab2274a031c2d704f6018a02bc7e50286079c3eb80570fca07cc14f8ca901ca062202bc1e70fae1f9407d82e104020abc06780568403079c3eb87e504f6050e0a187ee83e7079c3eb82e1118624940f9868c83f7144427541f9895e30ca0f9c1e70fae032c30141f18c1612c42b7853083df17840e789a9079220fa0f6c4b30bc20a142e441e7825e219c01cc08700721f920b4c7370e5e1b14383816883cb0c2c0b3832c808b08b410d400b801601120f1ca0b0595077e067848083bb0e541f141db878a177c2e440ff85120a2c00a4003800603fa086c0030219030600180c0802f000c00b41018006040206ec00301b907660018be483ab000c44241cd800608e20e3c0031799070e0018aa28383000c12f41bd8006279a0d5c003067906a600183428347000c1be41a180060dfa0cec0030681064e001873e80ff000c03f4191846e0752027c7370e5e1b1439e86ad11361da40d280b1009d05ce0e584ea807f000c041871f06e60df41bf800d007200fc0b94083883e000201fc47f086a020a01dc5110bc2073c276400d8b9a0002001c0030001002e0a2832c8007000c01f803b080e06443bb4003801a000c00584130e5106462ef88f483070c34303872d0e6e1b1444c86cf04de08520b9c03d0e5105861e382ee8243048439b872f0d8a1c1c0aec8c5034e150c3874159833622220abc05317b103260e480c88287174401c41318502247a07cc6071219009615982ab0b8a0092019c0330c020c2413a80f88067180418482750ba2179c01987450c3e050c36488a90d061b6409841438c0217442f380330e8a187430f8389061209d415c81430db21b3c17a82f3084a08ac0c185230d5e1a7c28381c482870c2413a85d10576180430e861f07120fdc1968145097202ea019c30904ea174444c86cd0daa0fdc19682b905e6050c113808903ba2e8c019414d8aa6156c00440918c3e024430e41398e62) (q (ReplayFast.packedGroup 6 0x329c37c804d03fd02c601e884c81570a1c4b380b100fe02ac19185b9059902c6093896700fd01ee17b804a80db0b6c14281c9035e28ac0648235038203a4164832300f60842027c47d04b1013606380cd0df1011642b80cd0e41008616c8419007a214c20f87a5009a1fcc022826f004221cc11183c505a2178c2408b2701da289c0568bbf07e6034c63c824300561b5a026c045061201340b887a4809b00f4429802110e610641118261008a09bc1848a4b0f0200f44298087015a013445d817f0d76224445486dd057207941958933044e01b435181c4808b00f4429802110e6106411188250f022024027804504da0c4420381711496002c42e87a50f8213cc63c8481081e0132022c419004221cc404803d10a61fcc203885d008a088c1e283dd0c1e07b4026404f804221cc307803d10a61064111804f10d602dc1e383db144e131c058404f8a660084439803d10a610641118087096e069c0b48c790bcd008620c8021008b107c3d24021810e00843e085070bce011439b4021807a214c0ba804f0296233c00a84af034a1fcc01084071012217407e80ff03b5069616d8285039226ac16c404f82ea00f4429822b04722b5402787f305b607bc2968726809f12b428f803d10a620943c080211012184402784f3132a02c607f81db05b1013e13680870bce2224069872f009e06940cb80b10e7a154425c8278804320943c0802084c3120416c417982f205de0bb807e82eb21ac63c817483370f240ce40458d0e1b1444c88250f021f040038a3b16fe066c47f8b6f0266011413042d9880e2172167c08d00950aa60df84f30ace177c154404d818e0132162c223119d0b0e255850d132a05cc0d142c18956134215fc50d0a121f0215ec5590c690aee18880da82eb15340ba42b5850231ca0bac1a702e90aa625584e8853f021c15e4267807209720f7c5e1039e26a4393850d03de1dcc5f483c9047607045dd826684eb15343114271861209d44f742198a22073c527406985c201a210bc2230c5d01c6012880100e2214c40087d3027a0c3430382530a02021c3b88815130e002c39687eb11d228243934109839a039435e4071883201c442b8601004a1f4c2f280870ee22054138830d0f7200843f581090c7e159c39382c282130c34137874f0e96226436a873d0656260410b888e80e300943e9861704e20aa43dc822904820afc2888071053e12c4039804a8137179c39b889901360caa05ac16f127d0096000802510a614042e680b511ae215a05ac02510a6000403382bb095602d43dc821904520904399855700e6107c0844219857600ac000802510a61404319830115b6200205ac2bb005600940008067095606d4286842901be28bc05a8557005a1ccc09282410fd60824319831106020cac40086d90c0e06642dd85df10762042048c68f124a0864394402580020b043ce82bb095614243b88815004a13444a98073036a0e4c3dc82a904e2024415a40258b9a12ac28485330ab2215c0f985070f7206d41708025145d0b061608b7b083e2152160c7b905820002161c855009321442e68048858309c407d84da857f09041148732857704bc153885484a70214428411189ea04442f3413b89ea261c088c1110e6e1cbc38e869d0e0e150c0cf825302750ade2b88324856b00346638000855b00344fb42a98002215c15082a7883e012a150c02b15b10a7e2ae8cd8853b0004283800d0ee2205414dc7d3052f098c664429190a625dc3188633186a1554148429388162132084c79d0ee2205408487d3046708cc50f4109883200ac2838adb100209f4180809d021208a414c83530aae121431881b1045e00fc2038a7d10990426180827d013a0074556855f09961ccc37482b10212101c42685df04860f2a138c50715be03ec0258271052e0a4c42b427181f6012c2e681d7060e0c4418683130fd6200414d88570bf6179c39b872f111a1cf4389838911321dc440a827085371424015822100f22b6405a8143028e09040374299848208a40404297902a173406d85e6852700ac11088228523090439940918bf61cdc39780db11321cf41898315147e084c048423384c61cda0a3c4ab0ade01ec4c585530c2214c45de81870181043603d8c74804b06e465083af0049027e13d85e10b91005e00b810c81370ccc0a385470e5e1cd439e86810b0608cc04f40338cb607c2015c09b005600cc148818b036a00f43dc4291801a0004015860f007a20042838aca831700f43e940338c1618340408385013600ac30785f9001a063c0c5826f061a261401e86bb1122205436788e90dba0bcc17a86410c7e0cac213852704ae2c12010c0210065002e010800a81230084048404f8042013a145c02111f5027e010809e8173008405c42798042225213bc021080109ce0108b928177008405d427180423252134c0211915098e0108cbe84c3008464642518042246a10ec0211215085601086ec84270084332420f804219da036c02100d907c6010865e831700f440040f9845a091204dc00101f200ac04d860f007a1f4c4008a630f7104f601e88010f722b3442941399146287a07cc02b0c1a182c01e87330abe037a04dc02b0b82026c15780f905c2037207cc5c101360abc03e85bd0abe13541c989210c520e34015860d0c1e16fc06e82d7027200f440087b90fd6) (ReplayFast.packedGroup 6 0x17943f582ed131e044c36e804113e5017613e83010c1e20545e982fd060e07f41058a3b0db61b7435a86ab043607a40f0805d00c2010404a807f02820c8c12887ea805f215c039816f015600042e68cb08037000400d841d009600042f282f10352215c00d82670fa60974015840316d2050c255884d005e06c42ef82b50e51006e00082f110ae01cc03e801b03ae04f200dc0010bca0bc40d48977061a2ad43dc804b0002179417881a900e625dc18686070b9a18fc2b3850d09561c9c12b801b06561b6445481990aca177c09b407d90ae00042f282f1035225dc18681530f72094c21e800100e6179417881a912ee0c3430385cd0c7e159c28684ab0e4e095c00d832b0db222a40cc89750bbe01f20a9c85710020c342e685e5035202ac371832b117a096c4bb411f967a187200bc5d102a61064039886b002e201c18489f8802f054c20c8073145a05643ec81d70c1e0c040e48223002e05c442d811f0a5605b40ee415390de02ac3be8821017702ec4c340f9878e08e41ee40f78a8e288c4af40d9825e13fc43640b7816e08f443940b191a2274a055c507000102861418cba80b70c6402d4093882e0a4a045c8130fa501f642680d90fd501ce039822102e6090415080b080e708840b38173044601f411680730116024c0508947049902860b3822102e6085c30782230c6e2d840fa408b82ce08840b9822301f201f2039c22102ce05cc11182170b7e01f44fa822d0002167c2cd84dd0ae205e403980ab102101ce110816702e601f4116859f0002088c2cd857102f2137426f8637042e183c4fa81ad00e6022c0aa80a111ea2042050c1530142120407b415585960a940af408b82aa0ada039c22102ce05cc111807d045a00042cd857102f201cc045417380e6073a082cbed150605ca039c2210542156425585090452088c03940ab890223d407c81050155073e153800083930b3c42841c38a0e13ec3df41c189f608120d6c5c10c5d06a60388854834f04bc3ee40d38f8e010c3ef401b8fd6006c3f940b9800206b40e187ad0ba206a43d783010f8a00f43dc80cf01721efc2a684fb111a18242d3872f0e0e1cf425d8b7904e902e60e187ad03521ebc18087c5007a1ee406982a30ba21d543d88cef06221c2c05c80150bce101c27987bb0956077c11c810c81a700f43dc80cf03521ebc13e81a7000a034c07381c0838b12e4139855103e5070e0d681a90f5e09f401e87b9019e0b5c49681c0835310640d481c1880e1eea0d4c03d0f7206a43e2822303be06b620f878c83530bc44cd41a7903a0aba05cc7370e5e226439e80b8834b1b24454873d0db202e20d0c2db0bc212ac0e7850d03de08941008bbb145d02fe0c788b680bf095c04d4015802a1f02010c0830e3d00560d280210fb6005413e80bf00be214a05fc12f14c90086097802110e102360da81bc802b0054097841910e10056097887100421f6c40481a90b9a0c3400a87a5011a05ac48888530db202fc16a87f304e2069a05fc8c311e202fc0d0401585c20dc400a41a9825e21c401087db101206b417082d50f4a1fcc04681a910a506b60b181ad034b06943d241ad825e21c401087db019e07641ee8223060906a6184812f10e217440b5891104e21b640d3c07710b90696097841f10e100564618925002906860d682b283170f1416888cf144e06aa0bfc1ab07bd041e083878e82f305e407c417d804a1f4a0bbc27f1845059e2aa855d010103c618980da817303c419681670171022e122822d011620420bac5fb15d600020b8c2230c6905b6067840b0f4505a601087da82c700f442941618a8e2c5a09fc0130012004419f412793961e7a092c7731009046639385e1039e1dcc0f14043825e1f74203804281730cac12a828d042612e405c89bd0429045e0b6821c81771cbc39e873711321cb447485d1062217ec0f982ad131e1c4c19681490aa2108c05d404380861f2c15d40438faa04bc3ee85d10bce13cc083878f008611a408b87db03160f1420c84fb0a0e090c3ec87ab0956262418882ad021a11940d780c70df9010e3ea85df022e1f6c09787dd020e1e3c2f384f30faa283c20c84fb0826141c3ec87d30f560f144c486fd135e2fb42c6858b0ae205e40214117825e1dac3ee410989f61f62083c12f083e1f7203bc3c500ed01f603e821682071fdc3d6879111021f8207fc1790489034e08a8c01022d000e13d85c30b720f141e483c70006135462e835103420d5c0e880d31455011e02386d681eb0c3c64c40d38a5e13c2064c0390541023e2c7810e80af00ac02b401985b6178428681cf040200645dd808e8163116430681608157289c60583dc80f7157c2ab801080ab0b1411180c107c5014e000804d880e00ee01d82db009a073c4d5404d809a00ec07682db058e040c656404d807603b44ec403b81f600ec3ea807b024a033c058403b8076058c42d403b8002003440c877505b600ec01084f50bce073c39b818304ee200c183813e807702c416d8053007602b40268803153a05945d581d480a7070c01dc2db00a60d5c2f081cf0a2200ec10083990351013602a80e905b6033c02681070faa0724000813f03aa04241838021010a216a02ac2db12ce0034055804d125e0c8c03f805501ea0462055c2db12ce02ac08b811500aa05da055c2db022e045402a80ab02fa))) (q (q (ReplayFast.packedGroup 6 0x20b43c481af0f8a141c14b402980e600142ba80cf01f200a4437805d0126019402081b100c100a6039812f10ea001425b8029007a233a014c86f000a033c2e680430b8e09ec13e827f07be21f439080290236059427d88a4808721bc067847b055e1f140c784fd0bce093c39b893f0d3a05944e0404180e60014067812f10ea02343e2840700e604bc43a81d710c2010411880050a0e1734416878900860a5c3ef4043878a033c08d811507be24ec0738029035606c4049404180e61f140978875000a218428380fb078a1ecc10387f718d61cdc304403d807a12dc0e7403d80e604bc43a85cd105a1e2401e87c509f6067c12785e7127e1cdc0b2816b11321a7413187a9147607a43ef80cf0622010408d82d70fed00f6039812f10ea1734115823915c215bc288803d0fee0c4401a824706561b743988074806b00742cb82370b31007603983970122004c57085290aea017443780010a6600d403984fb105a1e242e685e70e5a1cdc39788a911d222643838043037e007401e87f6803b0c4400e832b065a24cc1248071041d010e28881fb1506293a01ac0730a66000404885750026017443784fb0b9a1f140cf80350e5a1cdc39788e911321a7438381951512169c127824b16fe04b451d81e102920c44145403580e615d402e886f09f6261a009c09100020e5c299843b0bf6186c3a08731130e004c0188553038500c62838aba80270e5c00080910a6610ec2fd861b0e821cc44c380950e8a1cec00981c1007a107c007840709f6216c3be88210fe20f1402d801f008606244034013800214cc21d841f001e0e5c04885fb0c3602543a28553029a00d4009801100122a140188335003e295204ac091072e01cc2334017802e1fc2024c533175e0122004c239019e00240098011033a05fa049c0cf0379024611c8004811712ac04f407f883201ca03bc5d500ed01f618f8b0a80f714240a340718baa02ca036c1d90891019606880d680c3066c0e3405d896e02da025c109034d012609788da807b178410c403b84f606ca01cc50701b100de0f581e6806b00ec5b883e506ad00ce1fe8bda805f0ddc071402d8a1212b42b784e8804b00d401b829f0eb9001601e80048043093c281809a803313d40904005800a00040248083001e008400c816309e602ac3dc8025000a20543b880270fd60b6c0168307024900b600285fb0032058c05587b90ee220542798025004e1fac016889905b601b4195824702ae1ca407281cc805b0b6c00085cd0e9e0462013c311003e1d143a781a50bf600042e683110c7e09b407a80ca803f0c4444c86c50d9a263c196889b0d5a1d2437a80890132007c0a28227030200ca012c7d302fa0b840da802502ae16444e940258fa606d40348729095e28ba010c001000a20543b8802101761faa010c00f004200042e680050bf622342f3872f0e7a187c1c4872d11d220540788771049e14f412a87b9007628640e282ac8043000400285cd0bce1cdc44c832b062a24fc2fd888d0e5e1cf430f8389102a03c43b8853d0972045a00cc0050bf600042e68a950002001430b85e50aea194403885fb0b9a140c3dc80190fd60c4400d857b0afe009a00dc3110bf600042e6898f18d21b642bb8a38800b000440a877110ae006c40080210f7200140398163004a1f4c041800f009600643f583110a02002a00ec2b918aa053a002c0210f72006c4008857005e003c025801d000200bc025802d00421ee40078a6d0db223a40b780050b9a1f4c49f8403090600ec42687eb062223f41548642805f1074000400590ae0004002802d0096082420e8072805b091c01087b910ae00b410485590a2e00e4064859f071e3202016c85700421ee400d880104ae1f4c0da830104fa0ac40be860f02c625dc2ac8c3303f2145c15e821f09ae097c0168193085a048a00ec30104fa3072002c857000200bc0028851009613d407d816309b601ca002c02f10ae000400285590a02058a002c85700421ee400d88010c1e00143e9801d00e6058c06f818f16ee1fac0d080bf001d007600085e50fa600843dc88570036200430788150ee2099c317843b083a003c0b78a6d0db61b8420188870e0200ec24487eb011611bc18880c30d5a026405e80e1032e260a002c85700421ee400d880100020c0400e80f309b60012017c02f0002173405a402f90ae00042e6807302c600943e985e70e6e1cbc39a86c50e0e1a042c485870a66159c017815d10a100be01087b90002037c393818f11121faa012c00110ae00843dc801b10020c0407980dc800b06d414c822900ba121400283528043215c00d88010c1e00040108851053a0c04012813b052100960008021083a012a010c0ab0002173440a87710536215c00d8801060209f4012802100c200bc0bb803e80430244155868f03720082017c02f02c6009403287eb00c20b5c06a406584b6000409c898e80c3215c00d880100020c0413e809d15bd017613e830105320904085820d0e5206e408e402590ae006c400802500021794017825d012e00140b1825b060202ac0eb860f04ca04a403d8635053208a4117823f046e12b40328061018a028c007805d031e024c374869505d9018604b825b0036200413e8857060202ac00082b1185e063c02e80a701522c4c03082d70bc6003c205812680c3096c055800103ae) (ReplayFast.packedGroup 6 0x2142ef83c503b6077c0c58289060605c4007824308720fcc075812a801f01440348080801715cc11d810e8013021400585e100020024147801900261f143c4882d14c62034011800f046605a2007c08500fe00bc007401380120a3c20c801f008200642f0808500fe00741ab84ed09ce005c0e9858d0b16004c07f401f82d2151c0088174803b01fc042802f003217840208b2701da0f141f98071195a01ac04a813f03760744016401980a60102004c0410012006416b80cf04f624b4203881880331f2c004401780fa2ef403c400b801620a43f185cd002e1ec452487e2802f20b42fd833b0672010401487cb04da016408f86bb0a661ab40c78088802b014403480ae800700ac001808a801f01ec03780948017002414780850002010400787f70f12002c279850102d200bc20c85070f8a01b400a818f002e1ab439086bb018e22a407c882f00722b8200ac08507a6024c04a801d01f2233c02281cb011e0412007c04100120004033800f002a063c00c80c700ea1eb4283803a8033063c00085fb051e03e400c81690a8e00cc12b80f7026624aa00cc08500fe00bc542809102a215bc0258185006e1c0c01a88ce802b003c3ae80010bf60a3c0438085002a05a403f807d013a007404a874501f21b14056840711760a543f687e104d6006200ac50100bd003e1368015031e1ab400786bb115200940134015802a024c299895f0e761d144548025003d005600084f30576261a008c5070a020052007c5fb02c1002609780090042004443a827b083e003c06782d7125a101c430401184f6004402080cf00c60b5c49689c506ae01540cd808b007a01341ef4011800209ec2f0808500fe00bc02d80430336010404580cf00520b5c496809f06ae264c0188011009201e2021c07f04f61784042805503a22bfc0c68043012a15c4011821080830104000405b8096016c032409f80c610dc0d180e5026100f62f0808509da139c0e9852d0ae5005e01e80168093012400b408b8116005a04ec0b1002d00be017801681371d9400b402d805a005a04cc177002d015e02b80168007000c00b402b8056005a04bc2c3002d0256086801681270b0400b407b80f6005a048c98b002d018e0318016811b143400b408981be005a042c4ab002d020e4d7801680ff142400b407d93a6005a03cc101002d01de0a5801680eb06dc00b40719312005a036c995002d01a62ab801680cb134c00b405d835e005a02dc1b9002d01560d8801680a3157c00b404d899a005a025c351002d011e2678016804300243ef8107002e014c3d581a70eb2178425585cd004205a4284802f0a0e261c5d780510a661f244e9802300f601ba011c3c70141002604180090fee1f7c00b88750f5200a43e280cf0622106407c8a3b0db2101c43083c50bbe01dc4c483df101a008c023400981a6020c0078029019e00042e6806701f2002402587f30eba00843d6404b8002173402580548013005c06780f9005212ac284810d037206c4030804d0011015600b8001095602e418881770e16005415f8407005e1eec55d8481009b05442b781910069012e18880db198d00a600b80cf095614344ca82e1036a01a42698029055d010e0fb8016807306fc0a84019802e12ac07e81da802f005c00c800109f61ffc00b402984fe06aa00dc5c3078a3102004c22b0011005e00b801b0106000402687a2802f005c3ec88210efa1efc01c802880371fc4021886f002e1f6404388210efa000415d85e7003e009c00d8745138d00ee12780870bce24fc39b872f0d8a1cf447f81351759005e00081c9007610ec00b822310de01542e687130e8a1d0444c87310bce012c06782e105ee07643f8817b0622264408d4055883e1e8a00bc017083a1e8a00bc0170f7e006402a82f70fe1015617080cf01de01944034017802e09ec20e87a3019e0b5c496840310b5012e28387be8087185c00c40238502290200cc023003221bc3ef80830f5200043c4882d02b6002c3fb802900a61f12014c0010b9a0a5a00cc023003201fc0004019800205a400c804b0fb200042e685e70e6e226412b813b127e263c3d5816b0f8e014c007401980ce00040398169003200042e6807318f2179c39b88990efa208400581830fe2201c14188210efa000411988770f7e0c1c04188dd001d008e014802300aa00042e681cf14761b743988ce9002e107c021840704f6003c101885a80ab073c000806700e6088c00a80850077107c007840703be216a014c023039e00042e685e5060e0c4401d80290f5a21f43f8860f060209f417c8ce90e6e22640218b4305620bb40c38c8700a900a61838001005201e40204029861a00042e687af100e33a439b889916fe05bc0398028808700040678041883e003a01dc1d7061a0c4414780010076107c081403b860e00ea014c80702222022011c0010b9a21bc02180230f8a179c39b889900b6321c00085cd022221cc020802880b700042e680430046179c39b88990f8a237c3d4404185ae30fc3fb40238086008c00085cd0bce1cdc44c80410655008e02080010b9a010c2f3872d11d21b3c45481d70f12073c02d808900ba0b8406782f70fee01f403881f10d42008c406806584fa01b202ec04300b605ac3d4405b800217344524043800213ec4374041860e0c4401d87f680170c44005403d8b9a)) (q (ReplayFast.packedGroup 3 0x440b48007007e0a140e881ed0036159c2f3893f0e6e1cd40b288990d020cac2c3830707520b4c074804e8007002400685e104f6003c00140138082021459383c503b601c45df400f80560052006c5e1005601041e3845903da015c14381a3019a026a005c0090082003420c822300e601dc00983570016004400780cf00c2026418080b910fa27ea007c009083201cc0098357001600440068007001e179c3968737115222643628025131e1f8c13487ac801f101c3ea400b8082088c03b8073058a0214046800b001e022404180c1008d002e0468041070203e40d180970396017400540138082002416282230056) (ReplayFast.packedGroup 1 0x5025e0004004802b0082002c2f08019001a004c00180a50832088c162807300ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331718 : (runProg 6 (evenMask 217) (s2331718,get4 s2331718 0) p2331718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h36 h44 h58 h63 h64 h100 h115 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2331718 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4056,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z1028 22),(R u44 (R u36 Z2228 36) 44),(R u57 Z3112 57)⟩,⟨Z334,(R u121 Z1271 121),Z2439,Z3395⟩,⟨(R u44 Z564 44),Z1533,(R u36 Z2664 36),Z3762⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R Z2880 u64 64),Z3931⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4091,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u22 Z1102 22) u30 30),Z2276,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u65 Z415 65),Z1320,(R Z2487 u108 108),Z3501⟩,⟨(R u14 Z605 14),Z1590,(R u37 Z2703 37),Z3830⟩,⟨Z878,(R u101 (R u71 Z1988 71) 101),(R u57 Z2919 57),Z3953⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R u71 Z1172 71),Z2335,(R (R u63 Z3234 63) u64 64)⟩,⟨(R u14 Z459 14),Z1369,(R Z2566 u58 58),Z3568⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),Z2765,Z3876⟩,⟨Z919,(R u57 Z2074 57),(R u121 Z2941 121),Z3995⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z4145,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,Z1227,Z2372,Z3326⟩,⟨Z515,Z1434,(R u115 Z2630 115),Z3618⟩,⟨(R u71 Z749 71),(R u44 (R u36 Z1836 36) 44),(R Z2802 u86 86),Z3907⟩,⟨(R Z992 u28 28),(R Z2168 u122 122),(R u121 (R u115 Z3040 115) 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4061,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1060,(R u44 (R u36 Z2232 36) 44),(R u57 Z3124 57)⟩,⟨(R u7 Z342 7),(R u121 Z1279 121),(R Z2459 u64 64),Z3424⟩,⟨Z575,(R u32 Z1554 32),(R u115 Z2674 115),Z3778⟩,⟨(R u65 Z847 65),(R u37 Z1913 37),(R Z2885 u64 64),Z3935⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4097,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1139 7),Z2299,Z3188⟩,⟨(R u65 Z431 65),Z1331,(R Z2511 u51 51),Z3509⟩,⟨Z644,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u101 Z2729 101),Z3837⟩,⟨(R u22 Z883 22),Z2011,(R u57 Z2924 57),Z3958⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4128,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u32 (R u22 Z1184 22) 32),(R u14 Z2344 14),Z3301⟩,⟨Z476,Z1388,Z2579,Z3574⟩,⟨(R u7 Z714 7),(R u36 Z1726 36),(R u22 Z2769 22),Z3881⟩,⟨Z945,(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122),Z4018⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4151,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1234 u86 86) u96 96),Z2382,Z3331⟩,⟨Z525,(R Z1441 u96 96),(R u115 Z2642 115),Z3663⟩,⟨(R u32 Z764 32),(R u37 Z1879 37),(R u63 Z2808 63),Z3914⟩,⟨(R Z996 u28 28),(R u44 Z2177 44),Z3085,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1073 u69 69) u86 86),(R u44 Z2236 44),(R u121 Z3149 121)⟩,⟨(R u71 Z367 71),(R (R Z1309 u28 28) u30 30),Z2475,Z3434⟩,⟨Z593,(R u63 (R u32 Z1560 32) 63),(R u115 Z2680 115),Z3821⟩,⟨(R u22 Z865 22),(R u101 Z1934 101),Z2900,Z3943⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,(R u7 Z1148 7),(R u101 Z2316 101),(R Z3206 u122 122)⟩,⟨(R u14 Z446 14),(R Z1339 u122 122),(R u121 (R u115 Z2525 115) 121),Z3521⟩,⟨(R u14 Z656 14),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2748,Z3860⟩,⟨Z899,(R u36 Z2028 36),(R u57 Z2928 57),Z3985⟩⟩,⟨⟨⟨Z179,Z4134,Z179,Z179⟩,(R u22 Z1194 22),(R u14 Z2348 14),(R (R Z3312 u96 96) u127 127)⟩,⟨Z486,Z1392,(R Z2589 u122 122),Z3591⟩,⟨Z728,Z1758,(R u22 Z2773 22),Z3895⟩,⟨(R u115 Z958 115),Z2112,(R u57 Z3003 57),Z4024⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4162,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1244 57),(R u63 Z2394 63),Z3339⟩,⟨Z538,Z1447,(R u115 Z2646 115),Z3710⟩,⟨(R u32 Z775 32),(R u101 Z1889 101),(R u115 Z2839 115),Z3921⟩,⟨Z1017,(R Z2218 u108 108),(R Z3100 u122 122),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u22 Z1089 22),(R u44 (R u36 Z2240 36) 44),Z3166⟩,⟨(R u1 Z389 1),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2483 u108 108),Z3452⟩,⟨(R Z597 u108 108),(R u63 Z1566 63),Z2688,Z3826⟩,⟨Z873,Z1958,Z2908,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),Z2325,(R u63 Z3229 63)⟩,⟨Z454,(R Z1363 u28 28),Z2547,Z3534⟩,⟨(R (R u14 Z675 14) u30 30),(R u37 (R u1 Z1677 1) 37),Z2758,Z3868⟩,⟨Z910,Z2057,(R u121 Z2937 121),Z3990⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4140,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u32 Z1199 32),Z2361,Z3319⟩,⟨Z503,Z1424,(R u115 Z2623 115),Z3614⟩,⟨(R u71 Z742 71),(R u44 (R u36 Z1823 36) 44),Z2790,Z3903⟩,⟨Z971,Z2152,(R u121 (R u115 Z3027 115) 121),Z4028⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1251 57),Z2415,Z3385⟩,⟨Z545,Z1495,Z2660,Z3733⟩,⟨Z802,(R u101 Z1895 101),Z2863,Z3925⟩,⟨Z1021,(R u44 Z2224 44),Z3105,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z1032 22),(R u44 Z2229 44),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u7 Z336 7),(R u121 Z1274 121),(R u44 Z2440 44),Z3397⟩,⟨(R Z567 u28 28),(R (R (R Z1547 u78 78) u86 86) u96 96),Z2665,Z3763⟩,⟨(R u1 Z823 1),(R u101 (R Z1904 u69 69) 101),(R Z2881 u64 64),Z3932⟩⟩,⟨⟨⟨Z61,Z4092,Z61,Z61⟩,Z1129,(R u37 Z2278 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z418 65),Z1325,Z2488,Z3505⟩,⟨(R u14 Z609 14),Z1591,(R u37 Z2710 37),Z3832⟩,⟨Z879,(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57),Z3954⟩⟩,⟨⟨⟨Z153,Z4125,Z153,Z153⟩,(R u71 Z1174 71),(R u14 Z2336 14),(R (R u63 Z3235 63) u64 64)⟩,⟨Z460,Z1372,(R Z2567 u58 58),Z3569⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1704 65) 101),(R u22 Z2766 22),Z3877⟩,⟨Z922,(R u57 Z2076 57),(R u121 Z2942 121),Z3996⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4147,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R (R Z1229 u86 86) u96 96),(R Z2377 u78 78),Z3327⟩,⟨Z518,Z1435,(R u115 Z2636 115),Z3619⟩,⟨(R u71 Z751 71),(R u36 Z1841 36),(R Z2803 u86 86),Z3908⟩,⟨Z993,(R (R Z2169 u108 108) u122 122),(R u121 Z3041 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,(R u44 Z2233 44),(R u121 Z3136 121)⟩,⟨Z360,(R u121 Z1280 121),Z2464,Z3425⟩,⟨Z577,(R u32 Z1556 32),(R u115 Z2675 115),Z3780⟩,⟨(R u65 Z849 65),(R u37 Z1915 37),Z2887,Z3936⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1141 7),(R u101 Z2304 101),Z3198⟩,⟨Z436,(R Z1336 u122 122),(R u121 (R u115 Z2516 115) 121),Z3510⟩,⟨(R (R Z646 u69 69) u78 78),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u101 Z2736 101),Z3854⟩,⟨Z884,(R u36 Z2023 36),(R u57 Z2925 57),Z3981⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4129,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u32 Z1187 32),(R u14 Z2345 14),Z3302⟩,⟨Z480,Z1389,Z2580,Z3575⟩,⟨(R u7 Z716 7),(R u36 Z1727 36),Z2770,Z3882⟩,⟨(R u115 Z947 115),(R u121 Z2102 121),Z2999,Z4020⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4154,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1235,(R u63 Z2385 63),Z3333⟩,⟨Z526,(R Z1442 u96 96),(R u115 Z2643 115),Z3665⟩,⟨(R u32 (R u14 Z770 14) 32),(R u37 Z1880 37),(R u63 Z2815 63),Z3918⟩,⟨Z997,Z2196,Z3087,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4084,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1074 u69 69) u86 86),(R u44 (R u36 Z2237 36) 44),(R u121 Z3150 121)⟩,⟨(R u71 Z368 71),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2476,Z3437⟩,⟨(R Z594 u108 108),(R u63 (R u32 Z1562 32) 63),(R u115 Z2682 115),Z3823⟩,⟨Z866,(R u101 Z1936 101),Z2901,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4115,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R u101 Z2317 101),(R Z3207 u122 122)⟩,⟨(R u14 Z447 14),(R Z1340 u122 122),(R u121 (R u115 Z2529 115) 121),Z3524⟩,⟨(R u14 Z663 14),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2753,Z3861⟩,⟨Z904,(R u36 Z2030 36),(R (R u57 Z2929 57) u58 58),Z3986⟩⟩,⟨⟨⟨Z181,Z4136,Z181,Z181⟩,(R u22 Z1195 22),(R u14 Z2349 14),(R (R Z3313 u96 96) u127 127)⟩,⟨(R Z487 u78 78),Z1393,(R Z2591 u122 122),Z3593⟩,⟨(R u71 Z736 71),(R Z1760 u100 100),Z2780,Z3896⟩,⟨(R u115 Z961 115),Z2117,(R u63 (R u57 Z3011 57) 63),Z4025⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4163,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1245 57),(R u63 Z2401 63),Z3341⟩,⟨Z540,(R Z1469 u30 30),Z2647,Z3713⟩,⟨(R u32 Z777 32),(R u101 Z1890 101),(R Z2856 u127 127),Z3922⟩,⟨Z1018,(R Z2219 u108 108),(R (R Z3101 u108 108) u122 122),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u22 Z1097 22) u30 30),(R u44 (R u36 Z2241 36) 44),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u1 Z395 1),Z1316,(R Z2484 u108 108),Z3458⟩,⟨(R Z598 u108 108),(R u63 Z1568 63),Z2691,Z3827⟩,⟨(R u22 Z875 22),(R u37 (R u7 Z1962 7) 37),Z2909,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),Z2329,(R u63 Z3231 63)⟩,⟨Z456,(R Z1364 u28 28),(R Z2562 u58 58),Z3563⟩,⟨(R (R u14 Z676 14) u30 30),(R u37 (R u1 Z1678 1) 37),(R u22 Z2760 22),Z3873⟩,⟨(R Z911 u86 86),Z2064,(R u121 Z2938 121),Z3991⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4141,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u32 Z1200 32),Z2366,Z3321⟩,⟨Z505,Z1428,(R u115 Z2624 115),Z3615⟩,⟨(R u71 Z745 71),(R u44 (R u36 Z1829 36) 44),Z2791,Z3904⟩,⟨Z974,(R (R Z2164 u108 108) u122 122),(R u121 Z3028 121),Z4030⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z1265 121),(R Z2432 u127 127),Z3386⟩,⟨Z546,Z1496,(R u36 Z2661 36),Z3754⟩,⟨(R (R Z805 u78 78) u96 96),(R u101 Z1896 101),Z2866,Z3926⟩,⟨Z1022,(R u44 (R u36 Z2225 36) 44),(R u63 (R u57 Z3106 57) 63),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u44 Z2230 44),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u7 Z338 7),(R u121 Z1276 121),(R u44 Z2442 44),Z3401⟩,⟨Z573,(R (R (R Z1550 u78 78) u86 86) u96 96),(R u36 Z2666 36),Z3769⟩,⟨(R u65 Z840 65),Z1905,(R Z2883 u64 64),Z3933⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1132 7),(R u37 Z2285 37),Z3186⟩,⟨(R u65 Z421 65),Z1326,(R u57 Z2493 57),Z3506⟩,⟨(R Z625 u5 5),(R (R Z1603 u96 96) u127 127),(R u37 Z2712 37),Z3833⟩,⟨(R u22 Z881 22),(R u101 (R u71 Z1999 71) 101),(R u57 Z2922 57),Z3956⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4126,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u71 Z1175 71),(R u14 Z2339 14),(R (R u63 Z3236 63) u64 64)⟩,⟨Z469,Z1375,Z2568,Z3570⟩,⟨(R u7 Z710 7),Z1712,Z2767,Z3879⟩,⟨(R Z940 u51 51),(R u121 Z2093 121),(R u121 Z2943 121),Z3997⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z4149,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R (R Z1230 u86 86) u96 96),(R Z2379 u78 78),Z3328⟩,⟨Z522,Z1436,(R u115 Z2639 115),Z3620⟩,⟨Z758,(R u37 Z1873 37),(R Z2804 u86 86),Z3912⟩,⟨(R Z994 u28 28),Z2170,Z3052,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1067,(R u44 (R u36 Z2234 36) 44),(R u121 Z3137 121)⟩,⟨(R u71 Z365 71),Z1282,Z2465,Z3427⟩,⟨Z584,(R u63 (R u32 Z1557 32) 63),(R u115 Z2677 115),Z3783⟩,⟨Z859,(R u101 Z1932 101),Z2888,Z3940⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1143 7),(R u101 Z2311 101),Z3200⟩,⟨Z440,(R Z1337 u122 122),(R u121 Z2519 121),Z3512⟩,⟨(R (R Z647 u69 69) u78 78),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u101 Z2740 101),Z3858⟩,⟨Z892,Z2025,(R u57 Z2926 57),Z3982⟩⟩,⟨⟨⟨Z162,Z4132,Z162,Z162⟩,(R u32 Z1191 32),Z2346,Z3304⟩,⟨Z481,Z1390,Z2583,Z3579⟩,⟨(R u7 Z720 7),(R u36 Z1728 36),(R u22 Z2771 22),Z3883⟩,⟨Z948,(R u121 Z2106 121),(R u63 (R u57 Z3000 57) 63),Z4021⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4155,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1239 57),(R u63 Z2388 63),Z3335⟩,⟨Z529,(R Z1445 u96 96),(R u115 Z2644 115),Z3670⟩,⟨(R u32 (R u14 Z772 14) 32),(R u37 Z1885 37),(R Z2829 u51 51),Z3919⟩,⟨Z1001,Z2214,Z3096,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4085,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u22 Z1077 22),(R u44 (R u36 Z2238 36) 44),(R Z3155 u127 127)⟩,⟨Z386,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2477,Z3445⟩,⟨(R Z595 u108 108),(R u63 (R u32 Z1563 32) 63),Z2684,Z3824⟩,⟨Z868,(R u101 Z1937 101),Z2906,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),(R u101 Z2320 101),(R Z3209 u122 122)⟩,⟨Z450,Z1341,(R u121 Z2532 121),Z3528⟩,⟨(R u14 Z665 14),Z1659,Z2754,Z3862⟩,⟨Z905,Z2031,(R u121 Z2935 121),Z3988⟩⟩,⟨⟨⟨Z184,Z4137,Z184,Z184⟩,(R u32 (R u22 Z1196 22) 32),Z2356,(R (R Z3314 u96 96) u127 127)⟩,⟨(R Z488 u78 78),Z1422,(R Z2592 u122 122),Z3596⟩,⟨(R u71 Z739 71),(R Z1761 u100 100),Z2781,Z3899⟩,⟨Z964,(R Z2142 u58 58),(R u63 (R u57 Z3012 57) 63),Z4026⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4165,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1248 57),Z2404,Z3353⟩,⟨Z541,(R Z1470 u30 30),Z2658,Z3715⟩,⟨(R u32 Z778 32),(R u101 Z1891 101),Z2859,Z3923⟩,⟨Z1019,(R Z2220 u108 108),(R (R Z3102 u108 108) u122 122),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4089,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u22 Z1098 22) u30 30),(R u44 Z2242 44),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u1 Z398 1),Z1317,Z2485,Z3460⟩,⟨Z599,(R u63 Z1569 63),(R Z2699 u100 100),Z3828⟩,⟨(R u22 Z876 22),(R u37 (R u7 Z1973 7) 37),Z2910,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4120,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2330,(R (R u63 Z3232 63) u64 64)⟩,⟨(R u14 Z457 14),(R Z1365 u28 28),(R Z2563 u58 58),Z3564⟩,⟨(R (R u14 Z677 14) u30 30),(R u101 (R u65 Z1692 65) 101),(R u22 Z2762 22),Z3874⟩,⟨(R Z913 u86 86),(R u57 Z2067 57),(R u121 Z2939 121),Z3992⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4143,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u32 Z1202 32),Z2367,Z3322⟩,⟨Z509,Z1429,(R u115 Z2626 115),Z3616⟩,⟨(R u71 Z746 71),(R u36 Z1831 36),Z2793,Z3905⟩,⟨Z977,(R (R Z2166 u108 108) u122 122),(R u121 Z3029 121),Z4031⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z1268 121),(R Z2434 u127 127),Z3388⟩,⟨(R u44 Z559 44),Z1498,Z2662,Z3756⟩,⟨(R (R Z808 u78 78) u96 96),(R u101 Z1898 101),Z2869,Z3927⟩,⟨Z1023,(R u44 Z2226 44),(R u57 Z3110 57),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1049 u5 5),(R u44 (R u36 Z2231 36) 44),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u7 Z339 7),(R u121 Z1277 121),(R u44 Z2448 44),Z3405⟩,⟨Z574,Z1553,(R u36 Z2667 36),Z3776⟩,⟨(R u65 Z843 65),(R u37 Z1909 37),(R Z2884 u64 64),Z3934⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1135 7),(R u37 Z2291 37),Z3187⟩,⟨(R u65 Z424 65),Z1328,(R u57 Z2497 57),Z3508⟩,⟨Z637,(R u32 Z1614 32),(R u37 Z2716 37),Z3835⟩,⟨(R u22 Z882 22),(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57),Z3957⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4127,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1182,Z2341,(R u63 Z3237 63)⟩,⟨Z470,Z1378,Z2573,Z3572⟩,⟨(R u7 Z713 7),(R u36 Z1724 36),(R u22 Z2768 22),Z3880⟩,⟨(R Z943 u51 51),(R u121 Z2096 121),(R u121 Z2944 121),Z4017⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4150,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1232 u86 86) u96 96),(R Z2380 u78 78),Z3330⟩,⟨Z523,Z1440,(R u115 Z2641 115),Z3654⟩,⟨(R u32 (R u14 Z761 14) 32),(R u37 Z1876 37),Z2806,Z3913⟩,⟨(R Z995 u28 28),(R u44 Z2175 44),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1072 u69 69) u86 86),(R u44 Z2235 44),(R u121 Z3138 121)⟩,⟨(R u71 Z366 71),Z1288,Z2471,Z3428⟩,⟨Z586,(R u32 Z1558 32),(R u115 Z2678 115),Z3820⟩,⟨Z864,(R u101 Z1933 101),Z2889,Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1145 7),(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨Z443,(R Z1338 u122 122),(R u121 Z2523 121),Z3515⟩,⟨(R u14 Z653 14),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u101 Z2742 101),Z3859⟩,⟨Z894,Z2026,(R u57 Z2927 57),Z3983⟩⟩,⟨⟨⟨Z178,Z4133,Z178,Z178⟩,(R u32 (R u22 Z1193 22) 32),(R u14 Z2347 14),Z3307⟩,⟨Z482,Z1391,(R Z2588 u122 122),Z3589⟩,⟨(R u7 Z723 7),Z1755,(R u22 Z2772 22),Z3886⟩,⟨(R u115 Z952 115),(R u121 Z2109 121),(R u57 Z3002 57),Z4023⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4156,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1242 57),(R u63 Z2392 63),Z3337⟩,⟨Z535,(R Z1446 u96 96),(R u115 Z2645 115),Z3708⟩,⟨(R u32 (R u14 Z774 14) 32),(R u37 (R Z1888 u5 5) 37),(R u115 Z2833 115),Z3920⟩,⟨Z1005,(R Z2217 u108 108),(R (R Z3099 u108 108) u122 122),Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4086,Z35,Z35⟩,(R u22 Z1080 22),(R u44 Z2239 44),Z3158⟩,⟨Z387,(R (R Z1312 u28 28) u58 58),(R Z2482 u108 108),Z3446⟩,⟨(R Z596 u108 108),Z1564,Z2686,Z3825⟩,⟨(R u22 Z869 22),(R u101 Z1939 101),Z2907,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4117,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),(R u101 Z2322 101),(R Z3210 u122 122)⟩,⟨(R u14 Z452 14),(R Z1362 u28 28),Z2541,Z3531⟩,⟨(R (R u14 Z673 14) u30 30),(R u37 (R u1 Z1666 1) 37),Z2755,Z3864⟩,⟨Z906,Z2051,(R u121 Z2936 121),Z3989⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4138,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u32 (R u22 Z1197 22) 32),Z2358,(R (R Z3315 u96 96) u127 127)⟩,⟨Z493,Z1423,(R Z2593 u122 122),Z3613⟩,⟨(R u71 Z740 71),(R Z1813 u100 100),Z2784,Z3900⟩,⟨Z970,Z2150,(R u57 Z3015 57),Z4027⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1250 57),Z2409,Z3384⟩,⟨Z544,Z1475,(R u36 Z2659 36),Z3716⟩,⟨Z791,(R u101 Z1892 101),Z2860,Z3924⟩,⟨Z1020,(R Z2221 u108 108),(R (R Z3104 u108 108) u122 122),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u22 Z1100 22) u30 30),(R u44 (R u36 Z2243 36) 44),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z410,Z1319,(R Z2486 u108 108),Z3500⟩,⟨(R u14 Z602 14),(R u63 Z1571 63),Z2700,Z3829⟩,⟨(R u22 Z877 22),(R u37 (R u7 Z1974 7) 37),Z2911,Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4121,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),Z2332,(R (R u63 Z3233 63) u64 64)⟩,⟨(R u14 Z458 14),(R Z1366 u28 28),(R Z2565 u58 58),Z3566⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 (R u65 Z1698 65) 101),Z2764,Z3875⟩,⟨Z917,(R u57 Z2070 57),(R u121 Z2940 121),Z3993⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4144,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1215,Z2369,Z3325⟩,⟨Z512,Z1430,(R u115 Z2627 115),Z3617⟩,⟨(R u71 Z748 71),(R u44 (R u36 Z1833 36) 44),Z2796,Z3906⟩,⟨(R Z991 u28 28),(R (R Z2167 u108 108) u122 122),(R u121 (R u115 Z3039 115) 121),Z4032⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1270 121),Z2435,Z3390⟩,⟨(R u44 Z561 44),Z1499,(R u36 Z2663 36),Z3757⟩,⟨Z811,(R u101 Z1899 101),Z2872,Z3928⟩,⟨(R u22 Z1025 22),(R u44 Z2227 44),(R u57 Z3111 57),Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331718 ok2331718)
