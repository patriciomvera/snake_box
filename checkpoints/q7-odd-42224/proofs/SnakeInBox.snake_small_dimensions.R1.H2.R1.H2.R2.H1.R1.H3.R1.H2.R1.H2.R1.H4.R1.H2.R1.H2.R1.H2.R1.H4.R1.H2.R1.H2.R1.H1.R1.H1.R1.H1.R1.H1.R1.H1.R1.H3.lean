import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2304747 : Store4 := (node (node (node (node (node (lf 286725) (lf 35738356228145) (lf 139104127639725) (lf 11275395112)) (node (lf 118207768879251) (lf 1679437) (lf 16980599019) (lf 11544100904)) (node (lf 1368227) (lf 136903762043093) (lf 3326223) (lf 13087801408)) (node (lf 106114751766673) (lf 13134604255219359170628) (lf 3391829) (lf 15034138710))) (node (node (lf 1237127) (lf 1728707) (lf 9372026984762365821102) (lf 15301927012)) (node (lf 10330573028833030774792) (lf 1712209) (lf 16980599021) (lf 138549740404776)) (node (lf 56628540153895) (lf 6376087579) (lf 3178785) (lf 14228676692)) (node (lf 12282282134) (lf 1071983720075411622) (lf 3318163) (lf 138553766936676))) (node (node (lf 1433759) (lf 98530627489893313900199942) (lf 974899) (lf 10201096216)) (node (lf 10478164998020239958028) (lf 14430134419) (lf 17114800353) (lf 17047060606)) (node (lf 10920940896786848227336) (lf 123709890978005) (lf 3424567) (lf 13422420040)) (node (lf 137451504222362) (lf 132506789404841) (lf 3309935) (lf 137451504222362))) (node (node (lf 14161240211) (lf 128106595147913) (lf 8523800663) (lf 100066027552796)) (node (lf 35736342749213) (lf 103367511432038939215151126) (lf 3195139) (lf 139650191573046)) (node (lf 7449600047) (lf 15101321437) (lf 3227975) (lf 15302516836)) (node (lf 69823216705583) (lf 15906726059) (lf 3416479) (lf 69823216705583)))) (node (node (node (lf 1335443) (lf 11806208975238779568160) (lf 139104127393965) (lf 12482723847)) (node (lf 118209782210711) (lf 6241755205) (lf 17114816731) (lf 11274838056)) (node (lf 1384611) (lf 136903762043081) (lf 3375385) (lf 116561118134336)) (node (lf 3691405331) (lf 1892455) (lf 3539285) (lf 16644751446))) (node (node (lf 22541666230281) (lf 55531042054213) (lf 13577312605488510992464) (lf 16107233392)) (node (lf 32437673631771) (lf 12396576851988690042896) (lf 69826438225983) (lf 12886310976)) (node (lf 127005875298467) (lf 14698569883) (lf 3424553) (lf 1835203)) (node (lf 35737953558553) (lf 57731273498665) (lf 3424613) (lf 138553901154406))) (node (node (lf 3288473609) (lf 7896134315035445444742) (lf 811091) (lf 13892780056)) (node (lf 2080595991) (lf 12544200349672429731908) (lf 16980582641) (lf 13087719478)) (node (lf 1400875) (lf 139103322218701) (lf 3326265) (lf 125357748158536)) (node (lf 68723839311901) (lf 136904835899593) (lf 3441009) (lf 68723839311901))) (node (node (lf 1286297) (lf 647245) (lf 7986667575) (lf 13087506460)) (node (lf 35736342732817) (lf 122609976533143) (lf 3326211) (lf 109963645616186)) (node (lf 12819226791) (lf 15101272225) (lf 3424585) (lf 2031823)) (node (lf 96114251522628260181950494) (lf 1941613) (lf 3539325) (lf 96114251522628260181950494)))) (node (node (node (lf 872488965) (lf 12953575585) (lf 69826572574823) (lf 13422362631)) (node (lf 48930482233367) (lf 15906611405) (lf 9372081034554964132026) (lf 13892911144)) (node (lf 1417385) (lf 136903762026697) (lf 3490073) (lf 126456722931776)) (node (lf 93694038668630720082395158) (lf 108203214782563847118569510) (lf 3473751) (lf 15436873830))) (node (node (lf 110511187435657) (lf 55531042021381) (lf 16175194289) (lf 17046683655)) (node (lf 10404369013426501148690) (lf 1728595) (lf 14093884496544365527102) (lf 14228488276)) (node (lf 1384489) (lf 51133398294557) (lf 3195179) (lf 15436636262)) (node (lf 1531963) (lf 62129454227529) (lf 3359079) (lf 139654083887216))) (node (node (lf 1812127763) (lf 44535120453701) (lf 2056419) (lf 125354526933016)) (node (lf 12819112095) (lf 12544308438262711230532) (lf 16980385985) (lf 116560447045686)) (node (lf 102815948431523) (lf 1826911) (lf 3375425) (lf 138551887888456)) (node (lf 35738356244511) (lf 136904835670185) (lf 3359091) (lf 35738356244511))) (node (node (lf 1237015) (lf 1695949) (lf 8523849851) (lf 117658213859356)) (node (lf 123705863954585) (lf 999917878962077846) (lf 3547567) (lf 117660227125306)) (node (lf 62125695688745) (lf 7181475939) (lf 3162443) (lf 117661971955796)) (node (lf 106115691372719) (lf 68727060930661) (lf 3441023) (lf 106115691372719)))) (node (node (node (lf 188423) (lf 680003) (lf 69826438291503) (lf 14362001415)) (node (lf 10330428900450345598984) (lf 909391) (lf 14020088513050675216444) (lf 125355600674856)) (node (lf 30239321546787) (lf 8265118743802991411352) (lf 3326235) (lf 139650862661696)) (node (lf 93696104730989123407757334) (lf 1071984270166999238) (lf 3277149) (lf 17047486590))) (node (node (lf 112711552966797) (lf 954875284611965122) (lf 958515) (lf 11543969816)) (node (lf 981886983952621714) (lf 6107619411) (lf 1148555359906676926) (lf 15436447846)) (node (lf 10920940896786848227366) (lf 68725718556701) (lf 3195187) (lf 2031811)) (node (lf 94905178124558541550600218) (lf 136904835916005) (lf 3359083) (lf 94905178124558541550600218))) (node (node (lf 1269907) (lf 99135754527527676485877768) (lf 8389566565) (lf 138548666662936)) (node (lf 12819095703) (lf 52232641470487) (lf 16175079617) (lf 126456051843126)) (node (lf 4228259887) (lf 123710025195735) (lf 3522881) (lf 14362992726)) (node (lf 69823350956079) (lf 7315742819) (lf 3187075) (lf 69823350956079))) (node (node (lf 47830836387863) (lf 1925327) (lf 8523833451) (lf 131951865233436)) (node (lf 123708011454609) (lf 48934106603545) (lf 3211535) (lf 131953878499386)) (node (lf 62125695639569) (lf 15504007331) (lf 3293515) (lf 131955623329876)) (node (lf 140200551866551) (lf 13429734148749317144652) (lf 10200743943) (lf 140200551866551))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738222010417) (lf 139104127590605) (lf 1409159)) (node (lf 100615985504407) (lf 5436448837) (lf 16980599003) (lf 100066832859176)) (node (lf 1400995) (lf 123709622509769) (lf 3358995) (lf 109964048269376)) (node (lf 132503030800529) (lf 13134604257418382426180) (lf 3424597) (lf 125358687682646))) (node (node (lf 1368199) (lf 1859779) (lf 1974385) (lf 15435874311)) (node (lf 14563877015) (lf 62127843418185) (lf 139105000063196) (lf 139649252048936)) (node (lf 88858040197222780681601030) (lf 6107586587) (lf 3227943) (lf 14362001475)) (node (lf 104465886920854) (lf 1908841) (lf 3342687) (lf 139653278580836))) (node (node (lf 927837191354318982) (lf 98531217785703672605851654) (lf 1007715) (lf 13087473688)) (node (lf 10805813403) (lf 8043744303020015894674) (lf 17114800321) (lf 102266795671606)) (node (lf 15637749927) (lf 139103053766813) (lf 3473719) (lf 116561655005256)) (node (lf 35738222026781) (lf 136904835915977) (lf 3342703) (lf 35738222026781))) (node (node (lf 1253523) (lf 8560262142083443769540) (lf 8523800631) (lf 102265050841116)) (node (lf 35736342749209) (lf 103367511405016791359471638) (lf 3227907) (lf 105565599039546)) (node (lf 91277957943850287122169894) (lf 15101321425) (lf 3342663) (lf 16107044943)) (node (lf 69823216672815) (lf 16846282987) (lf 3441021) (lf 69823216672815)))) (node (node (node (lf 1597587) (lf 11806208975238779502624) (lf 9298240007368016167116) (lf 12483354682)) (node (lf 6715326495144419672198) (lf 7315497029) (lf 17114816699) (lf 13087604776)) (node (lf 1417379) (lf 136903762043033) (lf 3408153) (lf 117660629778496)) (node (lf 3959840803) (lf 108203214782563847118798918) (lf 3359063) (lf 138552827412566))) (node (node (lf 40134926016521) (lf 46734143692805) (lf 13577312605488510992432) (lf 2031623)) (node (lf 32437539397651) (lf 12396716465226540220432) (lf 14093884496544902529118) (lf 1597612)) (node (lf 127005875364007) (lf 9224371956933029675162) (lf 3457321) (lf 15301640259)) (node (lf 31339772715033) (lf 62129454243913) (lf 3457381) (lf 139653412798566))) (node (node (lf 5436088337) (lf 8486430125394151096454) (lf 811059) (lf 116558433779736)) (node (lf 4228112411) (lf 12544308438262711230546) (lf 16980582625) (lf 109963377180726)) (node (lf 1342104577880973346) (lf 123709890863261) (lf 3359035) (lf 126457259802696)) (node (lf 1564735) (lf 136904835899561) (lf 3457393) (lf 1564735))) (node (node (lf 1745049) (lf 745551) (lf 16712016089) (lf 109961632350236)) (node (lf 35736342700049) (lf 999917878962176198) (lf 3350935) (lf 12482895930)) (node (lf 16040452263) (lf 8302034753247350751392) (lf 3457353) (lf 16913129596)) (node (lf 106115691405495) (lf 62129722712165) (lf 3359103) (lf 106115691405495)))) (node (node (node (lf 4630618117) (lf 106115624206496) (lf 69826572574767) (lf 13422878792)) (node (lf 48929945346057) (lf 663631) (lf 2072701) (lf 116559507521576)) (node (lf 1876137) (lf 136904298930377) (lf 3522841) (lf 131954281152576)) (node (lf 93696104730989123407855654) (lf 108203214782563297027211302) (lf 3490135) (lf 16107962480))) (node (node (lf 756688309946753158) (lf 117111747322053) (lf 974965) (lf 17046757502)) (node (lf 102814874558611) (lf 5839167571) (lf 14093884494345342271550) (lf 14362706006)) (node (lf 31339370061863) (lf 68725718605853) (lf 3309867) (lf 16107044931)) (node (lf 94902964506261946789871642) (lf 62129454227497) (lf 3424615) (lf 16913465468))) (node (node (lf 3422740499) (lf 44535120437257) (lf 2056403) (lf 126454038577176)) (node (lf 10671579287) (lf 990910679573217476) (lf 16712081633) (lf 117659958689846)) (node (lf 129205167038635) (lf 69825364451415) (lf 3408193) (lf 139651399532616)) (node (lf 69823350956091) (lf 8855486620552901755048) (lf 3391859) (lf 69823350956091))) (node (node (lf 30238247673875) (lf 1794253) (lf 8389615723) (lf 15033663516)) (node (lf 123708011454623) (lf 999917328870719638) (lf 3195149) (lf 15033909306)) (node (lf 62126769446959) (lf 6778806307) (lf 3195211) (lf 15034122324)) (node (lf 106115691372703) (lf 62129722662989) (lf 3473791) (lf 106115691372703)))) (node (node (node (lf 319495) (lf 811075) (lf 110620845065368920025317422) (lf 14362402902)) (node (lf 10330573028833030774806) (lf 1695943) (lf 14020088513050138345532) (lf 126455112319016)) (node (lf 56627600613411) (lf 9150562459341049888920) (lf 3391773) (lf 13422362691)) (node (lf 105015642742935) (lf 1071984270166999206) (lf 3211615) (lf 126459138850916))) (node (node (lf 647199) (lf 1026932878649893058) (lf 1007735) (lf 100065759117336)) (node (lf 1286173) (lf 14430150867) (lf 17114833145) (lf 16107536496)) (node (lf 10920940892388331929608) (lf 68725718491165) (lf 3227955) (lf 16913031292)) (node (lf 104466155389082) (lf 128108608659657) (lf 3309933) (lf 104466155389082))) (node (node (lf 1728659) (lf 99135754527527676485861384) (lf 8389566549) (lf 139648178307096)) (node (lf 14966579351) (lf 47834326425623) (lf 1144052859925168320) (lf 131953610063926)) (node (lf 7449485359) (lf 140202833862871) (lf 3547567) (lf 1835087)) (node (lf 69823350956063) (lf 7449960547) (lf 3219847) (lf 69823350956063))) (node (node (lf 47832447000599) (lf 1794243) (lf 8523833435) (lf 16644276252)) (node (lf 8265006124671624773776) (lf 48934106505241) (lf 3244303) (lf 16644522042)) (node (lf 62126769446929) (lf 1876069) (lf 3342667) (lf 16644735060)) (node (lf 9371810785588751483038) (lf 132507057873069) (lf 10201653272) (lf 9371810785588751483038))))) (node (node (node (node (lf 1204359) (lf 96716463925156082222497824) (lf 139104127590573) (lf 12214255623)) (node (lf 118209782161559) (lf 6241787981) (lf 16980598971) (lf 102265856147496)) (node (lf 1859747) (lf 136904298930391) (lf 3211543) (lf 12885549120)) (node (lf 3959873587) (lf 13134604257418583777348) (lf 3473749) (lf 126458199326806))) (node (node (lf 1630343) (lf 1613893) (lf 62129856946281) (lf 15436144742)) (node (lf 972865490711134344) (lf 62127843418129) (lf 2089087) (lf 12215222326)) (node (lf 100616656707747) (lf 104576584825608357357961242) (lf 3375401) (lf 14362894422)) (node (lf 104465886920854) (lf 62129454243941) (lf 3514795) (lf 131956831289446))) (node (node (lf 1187857) (lf 98531217821735768159698950) (lf 1007699) (lf 109961363914776)) (node (lf 990879889489084556) (lf 1744981) (lf 17114734817) (lf 105565330604086)) (node (lf 128104447402121) (lf 123709890928845) (lf 3522871) (lf 117661166649416)) (node (lf 68723839311931) (lf 136904835915945) (lf 3375473) (lf 68723839311931))) (node (node (lf 1286291) (lf 8560262138234951729288) (lf 7986798679) (lf 105563585773596)) (node (lf 18143888220177) (lf 103367511432038939215052822) (lf 3252619) (lf 12482797626)) (node (lf 11745452199) (lf 15101321377) (lf 3375433) (lf 16107823216)) (node (lf 69823216672799) (lf 16040943787) (lf 3473789) (lf 69823216672799)))) (node (node (node (lf 1597603) (lf 11806208975238511067168) (lf 1957999) (lf 12886007872)) (node (lf 7895918115861830975622) (lf 5167947789) (lf 16846250171) (lf 109962437656616)) (node (lf 15369347235) (lf 123709622493385) (lf 3424537) (lf 15033958464)) (node (lf 11289668611578869858322) (lf 108203214782563847118798886) (lf 3408215) (lf 139652339056726))) (node (node (lf 40134926082057) (lf 55530236715013) (lf 13577312605488242360368) (lf 2031751)) (node (lf 50031738724379) (lf 123709085556937) (lf 14093884496544902529086) (lf 13423181896)) (node (lf 6715398561535624495238) (lf 1810525) (lf 3506473) (lf 15302418532)) (node (lf 35737953443865) (lf 62129454243881) (lf 3506533) (lf 16644964464))) (node (node (lf 9731940489) (lf 8486466157489704943750) (lf 679987) (lf 117657945423896)) (node (lf 6375596055) (lf 12544308436063486623812) (lf 16980582593) (lf 12214460470)) (node (lf 1342130966160039970) (lf 139103322218653) (lf 3277119) (lf 131954818023496)) (node (lf 35738356244535) (lf 136905372803273) (lf 3482023) (lf 35738356244535))) (node (node (lf 1745053) (lf 876623) (lf 16712007896) (lf 13892812828)) (node (lf 10625473221738958618640) (lf 999917878962176150) (lf 3482023) (lf 13893058618)) (node (lf 16040583343) (lf 1859683) (lf 3490121) (lf 17046683727)) (node (lf 106115691405487) (lf 68727060930667) (lf 3383707) (lf 106115691405487)))) (node (node (node (lf 1105927) (lf 565315) (lf 69826438324327) (lf 1695879)) (node (lf 48930482233353) (lf 647239) (lf 14020088513050675347548) (lf 117659019165736)) (node (lf 1876141) (lf 136904298930329) (lf 3195163) (lf 16644571200)) (node (lf 93696104730989123407855638) (lf 128108608413863) (lf 3539287) (lf 2031840))) (node (node (lf 1155085) (lf 125907840344261) (lf 1007733) (lf 85772107743256)) (node (lf 120409073885339) (lf 6107603027) (lf 17114718399) (lf 1835180)) (node (lf 26940786663433) (lf 68725718556749) (lf 3326251) (lf 16107724912)) (node (lf 94905178124558541550665770) (lf 57731139051561) (lf 3457383) (lf 17047683198))) (node (node (lf 10109185075051814371347) (lf 99135754527527676485877828) (lf 1859795) (lf 131951596797976)) (node (lf 12819095707) (lf 1761367) (lf 16712081601) (lf 15033876534)) (node (lf 1053937981860438178) (lf 69825364418591) (lf 3440961) (lf 14228774996)) (node (lf 35738356211743) (lf 9150666052578913616040) (lf 3252619) (lf 35738356211743))) (node (node (lf 47830433718291) (lf 1925325) (lf 8389615707) (lf 125354795368476)) (node (lf 123705863938193) (lf 1777753) (lf 3244301) (lf 125356808634426)) (node (lf 35737416572945) (lf 15504023779) (lf 3244363) (lf 125358553464916)) (node (lf 105015911309487) (lf 68727060930637) (lf 3506559) (lf 105015911309487)))) (node (node (node (lf 581639) (lf 1614019) (lf 132507192090855) (lf 1835015)) (node (lf 10330573028832560988168) (lf 1827023) (lf 114852565098911132447113276) (lf 131952670539816)) (node (lf 30239724216359) (lf 1794139) (lf 3440925) (lf 13423370312)) (node (lf 12752183462) (lf 1044962122311188646) (lf 3244383) (lf 131956697071716))) (node (node (lf 9961593105864873607174) (lf 1630279) (lf 974947) (lf 102264782405656)) (node (lf 10478164982626875817996) (lf 14698586323) (lf 17114833121) (lf 2031788)) (node (lf 10920940896786378440712) (lf 12839352759550854397980) (lf 3359031) (lf 17046683715)) (node (lf 137451705688234) (lf 136905372803303) (lf 3211631) (lf 137451705688234))) (node (node (lf 10403111059) (lf 119310502125765) (lf 7852564565) (lf 92369446043676)) (node (lf 14966841503) (lf 52232641372183) (lf 1144050660901912768) (lf 16644489270)) (node (lf 4228243495) (lf 123710025162911) (lf 3162439) (lf 1835215)) (node (lf 34638576148527) (lf 109412288176133265261609002) (lf 3375485) (lf 34638576148527))) (node (node (lf 84023517546408279781031942) (lf 1925315) (lf 8523833403) (lf 138548935098396)) (node (lf 1335331) (lf 48933972287513) (lf 3260687) (lf 138550948364346)) (node (lf 106114751783085) (lf 107598678076773038304280644) (lf 3178833) (lf 138552693194836)) (node (lf 1581121) (lf 139104127639781) (lf 10470088732) (lf 1581121))))) (node (node (node (node (lf 1335431) (lf 11806208975238779568176) (lf 130307497500845) (lf 12214919222)) (node (lf 118209782145171) (lf 7315529805) (lf 17114816747) (lf 105564391079976)) (node (lf 11476983971) (lf 123709622509721) (lf 3277079) (lf 13893107776)) (node (lf 3691405347) (lf 1062977070778040516) (lf 3490133) (lf 131955757547606))) (node (node (lf 22541666164741) (lf 55530505183301) (lf 62129856946257) (lf 16107044871)) (node (lf 1269787) (lf 62127843385361) (lf 69827243663455) (lf 12483657786)) (node (lf 127005875314855) (lf 14967087323) (lf 3408169) (lf 1835075)) (node (lf 35737953558569) (lf 57731273498697) (lf 3391845) (lf 16644882534))) (node (node (lf 3288473613) (lf 127008023060679) (lf 1007667) (lf 10201194520)) (node (lf 4228128799) (lf 102762974726248130400632900) (lf 17114603713) (lf 12214362166)) (node (lf 1044931881915957384) (lf 139103322218709) (lf 3211577) (lf 15034024008)) (node (lf 68723570860061) (lf 128108608430249) (lf 3408241) (lf 68723570860061))) (node (node (lf 1745043) (lf 8560262142083443769480) (lf 7986798647) (lf 10469531676)) (node (lf 35736342732825) (lf 119311441649815) (lf 3285391) (lf 13087752250)) (node (lf 16040452267) (lf 15101305049) (lf 3408201) (lf 2031695)) (node (lf 96114251527134608856825886) (lf 9224444023324234498218) (lf 3506557) (lf 96114251527134608856825886)))) (node (node (node (lf 106663500726406) (lf 11806208974138999439392) (lf 69826572574827) (lf 1597447)) (node (lf 1253401) (lf 7315496973) (lf 16846119099) (lf 11274936360)) (node (lf 1876131) (lf 136904298930389) (lf 3473689) (lf 125357211287616)) (node (lf 1499191) (lf 108203214755541699262988326) (lf 3424599) (lf 15302656100))) (node (node (lf 92919001391241) (lf 55531042086981) (lf 13577312604388730732592) (lf 16912539772)) (node (lf 10404368998033204142098) (lf 123709085524113) (lf 14093884496544902398014) (lf 1695916)) (node (lf 8486285992611741450374) (lf 68725718605909) (lf 3522857) (lf 15435874371)) (node (lf 1405154423445192728) (lf 57731273269289) (lf 3539301) (lf 138554572243056))) (node (node (lf 14026940553) (lf 1646665) (lf 111830139851395718072385586) (lf 15033630744)) (node (lf 10805829783) (lf 12544308438262509879364) (lf 16980517089) (lf 13893025846)) (node (lf 102816082665643) (lf 139103053652125) (lf 3350935) (lf 16644636744)) (node (lf 35738356244527) (lf 136905372803241) (lf 3539313) (lf 35738356244527))) (node (node (lf 116558702772370) (lf 12175328519692063703106) (lf 2056315) (lf 116558702215196)) (node (lf 123705863954589) (lf 972895731106496662) (lf 3514795) (lf 116560715481146)) (node (lf 35737416622121) (lf 6913040483) (lf 3539273) (lf 17047347326)) (node (lf 106115691405471) (lf 68726792478821) (lf 3408255) (lf 106115691405471)))) (node (node (node (lf 73735) (lf 581699) (lf 69826438324271) (lf 14228185172)) (node (lf 48932092911641) (lf 778319) (lf 14020088513050675347516) (lf 15033761832)) (node (lf 1368103) (lf 136903761928345) (lf 3277083) (lf 138551351017536)) (node (lf 93696104703966975552176150) (lf 131407143526599) (lf 3359067) (lf 16913268860))) (node (node (lf 1207006482650996740) (lf 125908377215173) (lf 958547) (lf 92369177608216)) (node (lf 981871590655615122) (lf 5704933395) (lf 17114587327) (lf 15302230116)) (node (lf 10920724719606218145800) (lf 51132995575837) (lf 3457327) (lf 2031683)) (node (lf 94905178124558541550665754) (lf 62129453998121) (lf 3506535) (lf 139654889193596))) (node (node (lf 1237139) (lf 99135754527523827993837576) (lf 16779067602) (lf 16644243480)) (node (lf 14966579355) (lf 52232775721031) (lf 16711950529) (lf 125356540198966)) (node (lf 1062946280693907596) (lf 12913148743045081579550) (lf 3473729) (lf 14362001487)) (node (lf 69823350956087) (lf 7449976939) (lf 3449251) (lf 69823350956087))) (node (node (lf 30238650343447) (lf 1794255) (lf 8389615675) (lf 126454307012636)) (node (lf 123705863905425) (lf 48934106603593) (lf 3162383) (lf 126456320278586)) (node (lf 62126769446953) (lf 15772475619) (lf 3260747) (lf 126458065109076)) (node (lf 105015911309471) (lf 68726792429645) (lf 3539327) (lf 105015911309471)))) (node (node (node (lf 1122439) (lf 1630403) (lf 132507192058031) (lf 1835143)) (node (lf 84628054252200188107210760) (lf 1958095) (lf 14020088509751603462204) (lf 16644374568)) (node (lf 56628003282983) (lf 6376104027) (lf 3522845) (lf 1695939)) (node (lf 12752183446) (lf 1071984270166769830) (lf 3277151) (lf 16644866148))) (node (node (lf 1433745) (lf 56630687899719) (lf 974931) (lf 105563317338136)) (node (lf 10478164998020239958042) (lf 14698602707) (lf 17114800369) (lf 16912842876)) (node (lf 89464347826477860678582280) (lf 12839492372788972978204) (lf 3408183) (lf 17047249022)) (node (lf 137451705688218) (lf 132506789404873) (lf 3285391) (lf 137451705688218))) (node (node (lf 14161207443) (lf 128107668906183) (lf 8523800679) (lf 11544002588)) (node (lf 1318945) (lf 103367511432038939215151174) (lf 3187075) (lf 138550679928886)) (node (lf 7449468967) (lf 9371954918371161129118) (lf 3211591) (lf 15301640271)) (node (lf 69823216705591) (lf 16040960235) (lf 3391869) (lf 69823216705591))) (node (node (lf 100615582834835) (lf 1053962173398220994) (lf 17114833147) (lf 139648446742556)) (node (lf 3422871587) (lf 123709622509781) (lf 3293455) (lf 139650460008506)) (node (lf 132503030849705) (lf 13134604257418583777378) (lf 3375445) (lf 139652204838996)) (node (lf 35738356260921) (lf 130307900350637) (lf 11274616839) (lf 35738356260921))))))
set_option maxRecDepth 524288 in
private def p2304747 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87610e800e8447088c00740038a9e000a2a4c54f0a9114d62a785348a33153c28c426f8b4209ba01ec5a1007906362ea818c8a47175429145618baa158227dc5db09f515762ed880889c3176c27044f38bb613ca27bc5d909ed156e2ec855c8a5f156c29745698bae15a2227c5e1089d14ee2d285928a7316942b641638b9a058a29bc5cd0b95140e2e685b489ff17342b543dd8bda0f72192c5ed064901562f68054889f174c22743dd8b720f72192c597064909be2bc826e831b14ec0c644fb8a7206320b1c53702c501562818054807b13fc01e44f789ee00f2274c4fb0079000e274800282bb0a4c0ae417182ee05c2437c01910dd21261db88489073117441c4573853215ca439c45d10e5059e14f8166907b117441e48138612204a1e3c21f078d20360c2880c8247006c091441b8532106a1abc29706ad091600e8244848700741214241803a0902154c29305510aae14982aa80fb006403e44b983f212e211cc21d047100ce00f8032811b0084046408b8042022a097c023025d04b6011812c86bf0a741af42c384420b0a11dc21d0475108614f8420849b087c1264249843e0922125c21f04951f4e01087d2915310441b7838c89fb13f401e44b9891612e2453c2470de11fae1ab826f0fd6166a270c4e10005152e2f6854a914b021c0cf45018bda1402451c151037916f624681bc8ae709bc20d85730bb616f2450c4ab113f0d44175489d8112067a44dc35b097122664358498912f02141784895891a054c0de489386aa0d4c3f6489184520df2290c521007916fe20683a08a4313dc2ec85208a9b11c424c41e7848e0bc20b8c17102f2079c2a6803c89fb16fc27e41f385660b2a0f8c1f303e2010a447c2b305c52236038835105d9222e23884ae911301c411e82e2910f0bbc17882bf06bd22163d584670dc1220e3c684690dc1220618282ec90ff1efc2ee457b8af609ba43ec31308d921ee23683cd09b521e604f80f7041d207e1b783a9103e211c1bf487787d2128a43ac459088e112c24e85ab06fd21ce15982f704520b34400837c90e31114165486f80ee01cc272484584522112436c45b093a21ae40782ca900b0f3c1e588050f6121a624b87e1085d219e09287e890cb01ec2348194900b0fc43d147ff847e0e3a0bec18102fa010a2d5c8050b5514463ff851090c71164289c3f1092d14362eb850c89e313c428944f989f200f2430c23f10bf0dbc1c5485d844a095a295c5550a82208a276c4ed0a55216e23f884b0f69216601e857d0bb213da42bc1270339215608886c090a713d40a045298bae14a2428c141041a13d627a8528909f021c0d0484d838621322bac57504dd213607382089097132c3cc484982ee06b401681410142174629585cd0a1d16062e88580908f169c293484586de0df2417c48108fe11441cc839d099220ba421c08505dd21061e8883f862e11b241dc3a3078620ec1bf483d84520ec41c2483b86de1eaa41cc38108920b3241bc2290a2920d6042819e9067072c0ce483185fa00b4050482f82d61082416c125033920ae26587b48aef1664273c26f09ce15da0eec11d03ba064a414c5a50a2103de27a850c81e303c407b4827810a0682412c375048e0eec1ce48138786204a411c4670242064a410c37f0886125a40fc3a9024204e23e4c44708821f2240ec1bd0376123c06980b68b1704841d7813c89bf17b42c5415d809604e40a0815d007a13dc26f85210afa03b401682a883d300f40f4854d89fa16fc2a6481b86b20afc175481983ae081a1f1c3e308ad05fe0bf8042902f049c1ce423384660b4a2b8c4df0ae209ba1e3c24d078e092240ac471092d059e1ef842102da059c0de4813848e201c22a839c85a3118c0eb8411075a0b42259c3d707b60df2258c4b3087612c2408c441088e12ba407c5e30b07175c2c1480d88c6077c0ca480b848e0bca404c57304dd07be0f681ee8f731ce431687b88fe31f642ee45b18fe216c228dc5e10a35201e12382ee900b17342f24803824a06820f7c1ef008520062d585cd0b091ffe2d285e68ffb1624060851f89e2147a3fdc5c70b4f17842d3451585660b32282c5050bb61452298c5db0a611c86390800e8ff3044c3a447f7846e0e1c22a82d28b53175c2d446e78dce182c00747c98f92081a3fac5eb04151fce29e85248fe317b42e247ef83be12ba3f6c03d04de13e43f5c5db0ae51fa60ce81a101b202323f3c55104111f963e0820e8fbb1f743a884590f8e1d223f1c2bb05dd1f862ef85c68fbf1f642e247c9895a17ae3e485ea8b67175c2d9454589e215123eec74f0fb7132c3a347d98bda17aa3ebc5b30bae17c23eac48508ad1f4e069805d01151f46073820e8f9f17c42a0c5d70a811f36093819d073a0e7c1bb816d08411f2e2f8858f8bae163a3e4c5ed0aa11f1e08a86ac8f8b0aec17545d18bc2142a2c3c339093103de07b80428a03174422744eb807a13ac28044ef89de161a3e1c2090f83154c2efc5e10bbd1efe2f685b08a7b17b429e47bd80ae068227ac5d70aa91396001803d09c2176c27c40ab818202fc01b80ab09ea138e00184e509c51eee2e685aa8ab313c42ac44378bc2160207ac00304de138c2ea857481df03d4077804287830f04093814684fb09f400742d18242069c1c6844b03250b26164843705a11ee60318109001d) (ReplayFast.packedGroup 6 0x33404d48dd856a0c7c16548db85320a5c25541e188fa078420984ac84bb097435088d50d3d23662f98503071516fe08b85be91af197442dc6810216216a46ac4cb0d2d234634c8889822a1a0242dc0650ad9184e0e988be84bb09743d986130f5e1ca626987968c271bf430987b70e4b13043cb46138c2605dc3944613894a108c32c87250e2e136c0d681d30c26081c40485550f5214a438f87210ea11c7e189872c8c27070c12fc6bf0d9219f212ec25d04bd11fe208845f09550fae20783eb0855097e12f871e846b08d41dd838684bf097c18ec7ad099e1e5212fc6bd11961e7c1d981770846195c0d681fd0df61da43bd87010cf6070c073820f0aa215543ec850d0a5220c43a7831d08a2114c237847f0902120c42d84dd0c1e074c156861311a6234412f83a1081a12b4258846106a21e2418182ea84bf097c123836b0f120d4444448d3822e04e2468c39b073a103412384ad119f11843c4431d82ee06b40e180e7041e155c29b85550a1a154c2d38437076611743b484a307d21004204842b0c1e1e5425e87b5081e104c18e845706da0dfa18ec31d08ba1d9c315873705620afc3c482f90142026c166802900f208bc3f648cd8fbe10aa465c1150d79184e40487a684bb097430948c983a62132463c11700e20692398c2fd0e61231600c80170139230e03a84e286bf0d7c17748c1881a0e6245dc5510fb212c245cc1d903b613a245bc5a70acd22d6297814091670c14379488988c212ba43bc19d0342036441dc057011920be073867284bb132c26487930996097437947fb841a13d409c47db833e06840b4860d820204ba2f6c6e702161a9a12ec5ed04ba1832250c7fb08550d7e044835f05d5097631488af04ba128230dc169025d128625d84cb116a230212ec83b0976132c12e88b502ee12ec26588b70fb60f0c23682f5035a22cc2a8855509be1f64294861b056620bc31984a10f4520be23e8461095a1e3c20683b30272045c0d08889073d186e30d878309430ecc09c81170f7a1fa212ec4cb077221dc26583b908da0dd4087875d0bae016c22b84a1105e09741c34877863211b241dc8b9116e22ec18488bd08da0e8c45b88bb035a05dc25d88c10396074c0ce885b0f46045c22e81390a4e169c43b883a918312ec26588b30aa21f643c88799117f11f430048bd87920c2423648bb89761d2c3a9845f082211f40e984ad0bd622ca45cc4cb116e1cec3a348b7835a05dc25d84cb005a0edc0a084ed0aae22cc45ac1d30f3122ce0d684cb0d6a2134458c6ab0ce522be26586d482d70e641ce816b084120961238375104a22b61cc816b020204b23e5c4ab0f960b7a455c2290701202623e81d30e7f081c2f586008e770c24396c3c308d9180622f8411095917b62f686010e591ce62748561048517262b485c88e6b04841b7838e8e630ed411488388e5b1ecc394c7170e4b135c3cb46018bda180438f4721805a0edc0a0471f8e2a13443ca471d8356028404d802910dd18062f6860c80ab0adc03980548bdb180435e86010bda1c06085860380ca1732300c6030dfa1afc3be81cd030a19642fe86c90cfa039c42685510aaa14f42868865104620c430046c980ca190e08585d48c07180c32184cb0d57042c345c0650bad19a611e82f08c8717b430140b9818a019405c462f848e0e6430bc45505d518563ec84ac8bdb17f42f686150ef6195c37d867b030a0734073884d0aa2155429e850d10ca20c43c4874f06061e5230ac62f0c2a185c33e86fd0386039c0c281cd041215442aa853d0a1a2194418878b06121d4230bc62505ea132c25d8673039a0614073884d0aa2155429e850d0c2d1856309877c8bdb17f430a85ed0cae1bec33d8185039a039c085884d0b9a15442aa853d0a1a2194411883100b6015c3c487a7100e1d3a2f6c5ed0c5f1964314c4cb0c9d17b62f686fd0c4b132c3794621801a002c37345ed8bda19f426586728c3f003400585968bdb07340c285fd01ce21342a885550a7a14344328823106217b4300c78b0f521d4430087968bdb039c0e6884d0aaa143441881850aa214f44328823099612ec3a387810f2217b43cc46178142026c01380290e4e1d6c3cc86070bc118563be877b0c27132c3b94607823a181a307c00d00161732306c4cd09961c32303c11910dd180e35e86bf09961ad2300c4c10bda1eda2fec1a7035218da2fdc02d0d5917b6231880d032601c408b88128bc3118c0c945db82e60fb43f6432b891e0caa2ecc3710a01057634c83f10d39031e063815c801f18a400745d78c3e17622eac62f0bad174e2fd85d48b9b18b42e945cb8c0e17322dcc60d0b9516d630b87208b4b186c2dc45a18c4a16d22cbc5fd0b49164e31085a08af318cc2cb456d8c02164a2b5c6030af1153e309856c878f0a6c1e34015802a153a10fc025043d093614d824c84930a6c124424b8536092a13fc6150ad5091614a824484870a541214241852a0902122c2170489090e10b82428483085c120400d801a09fa005c00b04fd003e39a800e8bb31ca400745d78e76003a2eac643001d174e39c800e8b9b1b2400745cb8e02003a2dcc725001d16d6398800e8b4b19a400745a18e5a003a2cbc73f001d164e345800e8af31aac007456d8e3a003a2b5c71f001d153e307800e84f709ec007421f843e003a110c221001d)) (q (ReplayFast.packedGroup 6 0x126448083ed065e243a128c30508d904964a886250dfa21240fe84230bda129423884db12261ba409281cb08d61a141e283cb0dee1bd430083f104a111ae31286fd109200ac31e81ad02ee081c1c8c5550a5224c2092c1fd0846189425284db1226182c092824b072a0672092c125033909463f88814824b00ac31e846b094a189437e847103fa108c26d891304a2021c03886e9074621242db811707221bbc3e2836506c21b9c09281290d0a1bdc01681ad02ee104422f809d09e2242a1c8c3a30c4a1bf42f683910d0a0f141e586f70dea0fc440a85ab10890e4631286fd08e20e8c2f6802d035a24840bb813f0dea149c296852f0772177c41486f70932027c208845f065a037c485425183fa255a015c6f309ae130426983150dc61be4236891312b21bcc26b86e309a61be418a846d12261ba41d186250dfa130437f8471109216dc2f686090dca1bac23082510dee08fc208887f0dea0f2c342817712660fb408f83f50056224c3e584ab08922362015c02b054e256c2e4842c823f10440ec811f0c021f5c1c8487f87e2218443f881484a31bcc26086ff08c2135c37184d30df20c5423689130dd20e8c31286fd08e221242db85ed0c121b9437583b9078a1bd434283f102ee205449988690bba178c209840f054e0a8c26f87d90b52224c44581db0fda0ae416f82510709256e1d5823f04b116de2db895592aa1be24a5c3bd08d9217e1d2845f0822217a454c3a51151230630084ad11821bda2dbc6f3098224dc0fe85b70c7a0bd423689130dd2252c37782f712b31bc4042895792ae0bc41ae819f034205a40fd49578c16092c1ca81a0929716dc035863c90c3118420888609227189437e871f07920f4437b86f50d0a0fc44a5489d87e21bd22dbc6250dfa16dc353c849126d16de4aa86f905ea189437e860b0b6e0fc437a86a708da0ee41e4824b0dd20bf417d86ef0de21f8c043889c8b6f255437c82f50c4a1bf42f689350dc61bcc48984c1035a1bfc342881508da17743ec85b69227255437c82f50c4a1bf42f686f309821bfc2368815074617742f487d90ab214bc2db868502ee083c10380950396244c09f495589a61bca2dbc6250dfa11c417a860b07a20f14374824b0dee0bf417d845f08221bbc2db86f092a714a42aa86f309ae134c37187d10df1254637f894f89821bca4a6c81503ae1f0a4a5c177074617b442484c10dfe10444994949862a1bca44ec10d0dcd14ee09481a481b714ec172408b85de0bac06d80570115221e300844307150376178888701ba22721c3c24d0612092a11cc239070d251e173839c88f711e423d49458f7e15920a5c8f70295250e15d82d288f711ec3f6458181ce0b2c2c0809a8a5705dc0eb852b103117b62f686ef08ba24e2450c0670dcd17b603385ec8b6f0aec450453b8a7616da30dc61b033d250608886a6926306b40bb872090e713d409f486b90a6083a424c1c512611ca61e8846c89ff116c19c886b122d109e18087c4830705940c140b3816606fa0c1c10702a905fe0c1817e84ab08a422e836f05fa119411f88730a2a15fc2c287bf09fe0e2c213825489e713cc35081110d7d13ce39487af0f2e0e8c26b84c10e2e1edc279875107860f243d487a1035a039c0bb836f0822250436f845f058a02ec0478849128601c404d82f90f16021c037494188be04840eb89409287067c0d081cb022e2506106838d0a06155a424c45f082205dc284850d0a7a1efc2aa82d1071a083441986de89e7039c17e8848806f02fc06080cb006e13cc27c4833822e20ca49fc5030a85009e01380a0927b111c25644e580f201d4272493b830e062427047e58fca127a49cc6a7022a1bd249bc6e3126b135c3794933902a1f84215490b8b9e17dc21684ab0542242a498c1c90d4e198c08588f0889f042c227492f8f76179424b492d859a160404e492b84520ed41be8449058d22c645886b48a3314642bd4267835a039c41840b988b60ad4197891d09310136181824706d6206c133835d009a02e2494c3c910f9249e26b86b4924b021c16088068a2b0be428a47d182ee1f42362c1ab035a1b120f9c2f903e5248e2b485e291cf042c473492188b60fc411484970bc616a41c2491f8bc6160c164491d8bc6160c16349078eb6241a48dc747048e1e02026c04d0065246633b80650b41243e482890e889f01942da415f83160dcc227415b82be056c09c491788ee071c2c3491582b615ca0eec18503b9244e08b819c922315d41b984e2921f24343f680e303b60822486c16f03b2081a485c35106d516ee2d38437046220e21fcc3f904de16ea484c6270e661fb2483c61d0e4e1fb2482c17501d6083a481c40f095915de109889d02f90cf62bb833c8d171a2c3394901866a0fd424a48ff822a043c47ec56b00ca197a47dc1150d4923e62be82a891ef0dcc1bf48c5918a08643f646078326181c0ca48f590b2027a479c0270281231e469839a90b3231c09f41e590b20aa2072c02901ca02820f1c1e503c613e2478c0650dcd23be01480eb01410cfe46e82cb05120cfa476c0650ba523ae35a81150f1d23a600c8017013d0a4e149829908590a0e142828305911666110822308ad0a26165828905990cfe2738599067d239e032800e8433086410a82cc91cb0eec41248e381c6074410448e182ea03ac10648df81c6) (ReplayFast.packedGroup 6 0x118c31286fd08e20894377804d024a1ba423581ab0bda182437286eb0a7e14f42a085df0aa217c448088e1095a222c300840f08261bdc44988a6844b254409286e906221a9c31286fd0de6134c37c822506c6154a112c02b0d8611ac0d586250dfa1bcc26982250df10d8e2ef83910f9508960bb806d10320724331404d824a1ba4353846b011e00ac3e786f10612253c37f82250a720132112c02b0d86118c31286fd08e211ac0d5853f0bde12b4445840d06a20bac178845500e20e640cc81210ded013601586c3129e1bfc23186250dfa11c409887cf0de21a9c23581250dd20c240d585ed0b4e013417582ef06a201c425785f70a8a06640ca812108961bcc37b84d306c6209437c82630dea08941f883b306f901362ef86ef00561b0c4a786ff08c6189437e847102621f3c37886a708d6023c09286e9035617b430486e50dd61fcc1a884af0bee17cc2ac85450a061bcc269836106c60d9437c85c905a2072437b804d0cc51fce3e786f108aa189437e894f0dfe11c401586a708d6049437483090d8606ac178807112aa118c460822b0bee1bdc2a2839d022e06623e7c95100561b0c235807b08d21a9c0d586250dfa11c437984d30df205dc11586f70f9e066408b839d073e0dd420686f507e20ecc40f47cf805611ac31286fd08e21a9c36181ab0de6134c37c846900f608ac37b81770a7a15042a885f1040e23040e4837911e2198a115c12104561802092c12502ee25522fac44d05c514e615d83010115049609283b712a908ae3e78198824b2554235802b0d8606ac31286fd024a0bf437786f309821bfc0eb822b040e0e460e4806d0cc508ae1c8846a824b00ac36187c900561b0c092846312a104964a781fd0d4e11ac0168423024a1bbc01586c30dfe08ac09086f70a72045c31286fd08e217d42fb84ad081a0e6c1bc88a08beb00b40d584f1013914e631286fd0dfe11c4235802b0d8601c403d86f105760c043f182ed047a0d4426d84af06c217d4169853910b908ae235802b0d8606ac31286fd027e1fcc292807100f61f64378888b05760d4444086f2824b11ac01686a700561b0c0d586250dfa1b94375822b0de6130437f847108c6210409f87f30a4a149c29685290a7a1f6421b88290a7215540c984ad024a23840c3841310dd210601586c308c6189437e847108d600b408b81210dee21041f88938908317b440f840d073e0e6c11e836d06ea1bd41148257116e0df240fc8cd09591fce09f87f3033108ae01587c90d85049623585ed0456027412b82cd024a1454038823d05620bbc37846a780561b0c35387c983ae2542371c32f0fd91a9e35386f7077a1be423583c30dd224c435386f7077a1be40bb86250dfa11ac01586c3035614a42aa86e28d4f2554235802b0d8606ac0bb83a302421a9c374802d027e149429e87bf05a22542371c849040d1a9e0bb802b0d8611ac0d586250dfa17b41e486f507e2207a342c60108222332235c02b0d86189437e846b0dd21a9c34289350dc6253c37f847103ae1f241d183cd07920f0c37c86f50dee05dc300841107e2233240bc5df0a4d1f2631e846b107e1ba2353c46b0dd2210431e446b8c7a11ac342894f00561b0c31286fd0bda1bfc238846312921a9c40b88150bba24d43ec86e303ae1f2240bc94908da189440b86fc8d4f189435386fc902f0f3c1e5889d0df11fde1e5846c8f9312b423683c5079e1bdc20886f88c170f1423645b788ea1262235c63d0de611ac378830b00561b0c31286fd09ae134c26086e30df21bfc424833d0dee14ac3e486f488d704c4127802b0c160b54124846b0dee16dc37a89490de61f2623684d709821b8c37f802b0d86069c31286fd08e217b41de86f907e221240bb84970f8220622dbc3b906ea22b41ce452b877211b2235c9510c4a1bf449a86e3109200ac36186f3067a134c37c433d83ae069c295841102ee1f22092c5ed0a2a22cc378402b8de6135c26986e30df200ac37489130de600ac43e86e88057189437e86f309ae1b8c42484d30df2130437f812505aa182c127824900561a144af833d07560ec437b86f506ea205a19ec1250de6130437f84d30df2189437e84d70dc62124015868512be0b54305824f049217b437687cd0dee21fc08986f480570cf437786250dfa1bcc26b86e31092134c37c84c10dfe243c015863d0bda182437286eb02ee0edc016846b039622d40ce85e9022e21cc2e4433d8fee1ba42db86f3061e0b1431286fd09821bfc23884d70dc6212426986f9121e0494015863d0bda1b94375846d0746257c3428177005a11ac0e588b5033a17a408b895b0932205409f83f512a60cf24afc3a30c4a1bf42f683c507961bdc43f86f48fef1bcc18784d30df2135c371891308d916de379830f0b6d1f2e23885ed0932205419683e907e21fdc37a45b78c4a1bf437984c10dfe11c426b86e31092134c37c890f024a00ac31e85b70bda11b41d189130dd21f2c37b83b90dea0fc440a85e912be0f14342495f82ee00b445a47cb85720d4c2308411047e1f2a4aec1d903b61fb24adc3ed12b5176e0b985db0fda256e239849692b3104c20787ec92af0c442364941841203dc04f490f926e00ac31e81ad1217250434248d9878a0e7a092c9550de2049449b47c587e20ec443446e786121ca2092c12504a21bca2e4c471102a))) (q (q (ReplayFast.packedGroup 6 0x7c613881f081e309c407841ef84e207ba307c2710f99010e138804281df09c4077459185fa1d1a241c3c507861a320a9c377091a054a240c48109060f1a282c4ed02790cae15f832a885f251c0d040af87660dfa03ec051015e141403e42f3908e24c2152c7a7079e1e92138c2710d220444357429f87ea126a138c2710ed10a76152842e853705dc1034285850a1fb213fc1c90fa109e609088a884ef1fd445f42718d5e09c43b584cb0eb909c608a89050e0e09c436781a70c1e05dc3b088f908b2183c1f888f10ede13043ae4271853609dc13c829d04e20a7c47c827f00ce0bcc03180650eaa1d6432485910f9f0be43e7490589ae1d72480c3c30c1923f64078494825b041c09648f984ee09e413881c90b22019413f42e580e20b9230bc61707411d9609081908bc306142f0427f821609fa307c60f0ed1066e0cd83a08c1f1d94269875c897305d4105429f84ee09e414e8271053e11dc238860f09721dba478c8190cdb1f0440a431386260c1412444a188b611643ba4199894219b20c8c199088206422e8c02d05fa04fc2e8809c918304a40ce489f904e2302225c44b087a064a11ec7bf0fb2217c23f823d113d15c62b888f891df01ec1ab48ed8f3e1eb41f887b291c31a5c0bb8792919b108c45683b10d31230612483a0916f1e1c1f88782916722cc45b879b075a1e7245bc3a907661e92459c6990d3a0e9434d48ad915a0ecc1db8748915b1e741da874c870b0fc41c2431786160c5c12448a78d7a130436048a18c62130430e489d8e321304386489989821b52449c7b50f2a13143d645e183be1782250c411094105862578161095502d624780b5037d16f61f085bc8a0f13f4283807c8a431e8c0eb86d684fb0ce415982f70dd509ee2cc827d04f61242076c52101d9223e08085d4883b211c41e43fb9022208a045c2bb01150f9e016852f0b150cfe22e85890599054e0a983fb083a0f9a195c0b50655086610c833e85cf0f1417345db82f6176a19fc297067d181e0d586068b03116c2c0411f88be047a0d1c2150345008e17d80228ab711742ad47c585322562233c4590f890896233822489cb00642724881852e224a43fc45d1255127e22c849e8c13116430442558756095243ec76312110976098825c9093001c4244861874a218205cc475017121ce22d890090bb06b448246ed835a23ba02ac18900a91b960d5885c8b1b11642c643a7874e1b9211ac3750469188603488ec8c1f1bb431043c78ed2183a012c025078d0936012824c84970094125486f820e04ba2c0c3390b0121b617b82b308ba0dbc1d38229070216b427782cc809f054c0e04033809e00ca433c0f701352176090885c801b0d041a2800c90bb0ebc026400b8ede003400585788fa306b43e847e98ef60aec3c443df86de0e9c1bf439983d6067211cc8410fd105ae1ba839902d609d41ef82388493009412448498012219a422c0670bad209626986f085e70b0404382f285cf0b9c23647ff874e0dbc3ff41a3844e08b407a40d9834203640ce40db85660ce4436402388ce08fc03d80db07150086010802303451b9622e8844870f13043278387104a1b92420c02100460682412c143021204440d080570ad51b9626184b6870f130426186f3070e1c340d486d4896f0444372438788da0424088856b09820014033805b00ae0c640cf8223096e0e1c17945b182221aea24fc3f1125e1a9a24dc49f086a126a046c5b10855017602e808c8fe7117c20883f1074a065c21581cb0b8a06743df81170b6d106622f81d9083212b20cbc47107e2065a3e7c2b30df51f2e03281090bad1f2622c83f112651ba622c86e88f7b04443584713889e1ac237ec111021223f237dc3390dd51be618987288def164c03286748c4b12140df42d385a6189237ac79709921e4a379c3d110fa1bc608886b48ddf134c32746eb88b62262374c3f1024b049435342d389a6135c389421d85a6019c10e46e58d5206a435246a788b20fc4336c36f074a0dfa304c3f108e21822331c45f11511896386861f89aa1e4a30ac45b122d182624a845f082217743df85b786de0e941c644b58c9e1dcc218c2f90f01034e0888638811b034c04643e382520682100c47108be104440a89330bba080430a4397867207ca0a3c127078a0e5c30485b70862051a02fc19d02da12d40d0805f0c120f8c210460986ee067425a842085cf049c46c82e7034117b621b85a7107116de00f8127078a17b2111c3c508da049c0d080210b6e088c17385ed873a172622883790b31088e09381a100420f143f4883f04920e7408482228b6f049c3de45918cda187a201c47108c20fc41d8881f081e104c22c84970f8a177415182a70fb2224c25743fd8ed20ff4201860e8b1b11cc1f784968ab70b34235c44906f911361b8891087230ccc2db43638ab615f2171c02b0df50896411812108960e320cbc3a50d0904962d588148057242c0158936809b119c03d82fb047e0134171844d0892065c49f838e809b119c2ca85910a8a140c0cb844b071d00ae01586c30f9225544a882250dde013411e81250dd211ac01586c30c4a1bf42f686090dca1bac23883630b1a1bdc12386f105f20e422c6c6010fae0b421c8c46308e206ac03d888f033216542c6858f023a15642ef85f111c22404256888b081e224a1b1c02b0d86) (ReplayFast.packedGroup 6 0x1f5402d82208807050c04982c508b61bd44b886530e3e1914269865502ee100c182852b0c9b19441f888150bc616a441e44038caa191432386410bf212943268249080605ac32849718286024c269865502ee065c4ca48b788220e943e44137916e0c8a015c02b062a04da191c78704021e1215bc323056e02c20ffc19f033a015c3fd806e8287072c0498143130e07fc0eb85a58d4a042c4b841ff894e018c0ce84cb111d050e23881ff03ae074c0e580930286129c2d2486f90de042608881090ad521be340810b0ad9169604981cb03a6075c0ff84710cae050e015898500c60c5409b85cb02161a9209bc06300d2067c236819d010a207408081430b4a05942cb827d10de0f0c2a74093812604da4d0c0eb09f1267e08586b481270b143ed864f035a267c0498797130602ec458499f83ae1b544cec1cb1337067c0ce80570202175a4ccc6030cf51c0635e87010cf509ee032810b04f5265e35f81150f4126563288993822a18e2283c0190a0d26460e4899092bf044434a86830216067c043856c92370c2443d48678d6e204e08586f68ff7040431046f5839218d437a86388e3b0b0404382ec8deb042c31040938fb626243ca88b10232024c0d681378de21a5a049c6f1012504660e581d703a61b54081c02b090a189408181bc812704dc36a86b50d2e039c04984c911c1024e249820d0aaa1434418809302321bd2049c4b505f2024a09bc0e701761a5c475806f00ae068408b84c90f2623841d987fa81271d1c17a85510aaa14a438e8071012604dc08b812110261e4238ec7d90a7a1d943c8891b12bd1666433820c82331c9c3ad820d0aa615542868529022a1e3c1d985bb0272047408c871c896f12dc341410380b22104081859893231bf446b493b886e0d0a303c93b0c0d263e0d6887192ea1a7a21ac1110d3d0d0e21a887086570d0c195498d835a142c286851b086e155406082c90412243442e801293170a3401b49898fb6193a30dc0570c36213a4c3c1cb03ae261631d819f033a015c08085d2930719cc417898186721f0a4bfc5030a1d058e2098162869f0d3c20484a2921f018c487497d929e12b2443c4110f7e1f64443497b8476250a4bcc30b08da0f3c26d49778212018c2d245d58212018c2ea497582221af24b9c10900c616d2258c299052e12c2040c2c1010211b41e882ee92e3018c2e5438d88b2069c0bb83f111e10b460d381d7071a0b424b7c5dd093103560de80d50381223629e83fb111a1d924b0c53d0fb20654446888a9217201c1238960857f0afc004890a88f71f1423d84ac91771aec0858063001d0afe242890b020a040c22b81bd03820afc06ac0d5016d208e08185ca8a8705dc20888bb04190e361c68543088e208a4b6c06312d7042c2cb454388220eb4300838d0fae08921c6c5410be2150c2818121075a0e3430042d183ae104425885f70be6151428182d08cd319a41c74969824217824b3c93d03252596031856c92c71f6429e824703ce2586038895e8b7f0d4422a8811096216fc0c9495f8322065408b8447102212b41a8840d0c2d256608a86b48f87116c0e487c30a99255608785ca92a71a7c38a81a70db92546117888081db012c076494f881a045c1cf494984620e024a3c10b0a9d0fee29e87d907f51b0e0eb81d30d8524ae495877a928b043c2e6493384c2092a487c9330af120de22e88368fb71ad408580630bad0ca63ed890f090a07ec004810502060ca249fc1770fe524e604280dc926f021406e83e31213018c10f47f5810a0f8c3fa47db921e1214004837902061f6c194c45703820b0e19482c28fb7021406e83e3043d1ce648687390412242410744a7922e1fd20fdc0850fb503464a28256807f034401f81fa871b110c253838c9267042c36040a38616018c05189330b4924d6035877a926704040d0492f80d219ea495c45d0f3d245e08586bc9227028c0d08101121d244630d81a0820f05944374031820e244200fc01f0061041e0d28107037924460d281bd02ca04ba487c841121712140318598921305d445c473981c203a42744295852a1ce23fac0630b990c5e0938317078a1fd20adc573121a13d40ad416182c215cc255416b877205aa482c3a302d6233247cc46d077a136a467c1090b9903ee1bc80fa8ee31dfc23087708eb300243ac48c18cfe118433848ab80ca22aa45fc0670b3122ae2bc84610b4922a646787b4914b0de41d0489d91821732442c48b0165220e3d884610f0d101e3db845f0f510ffe3cc84610f010f063db84610f15004e1468013006d0e7620383ff078d05fe0bf83c0868b0d141e340fb82520e7201fc03f01f500c601880429097221422f84630db1211e441846308c21b4a178c65b08c618ea0a2c3150c160214373846d04960bc41b28827028a02921e8c3c507a2092a3fac39d073e06840ce807f02da051a3e6c43d08660ed44554395904e0e5442144ed89da04fa3b7c65b08c219323b5c91d0a991926324845f08c21e123b4c65b08be194a3b0c8a50b9900961d08025073501f6064807c8ebb0b0422b4759825208e23aac43b0866144a383c75307a21a8a367c69111391abe3d184c10f1d192632487aa8d23135c26187988c9311943c6427184e2212c3db427189761c92006c2710019037613880dc82ff09c40bf457784e215da0bec27102f9)) (q (ReplayFast.packedGroup 6 0x45c00f847104ee09843d2867702ee06bc13ec5e9027314bc09c4277839204042cb42618202003c2c98177116d097e049824f04be264c031810f022a15aa12fc025062a18dc12ac6590caa194c49f8650834f074c0e18276828720b43b0401f803e263c04984cb03fa007c0d681a9096e129404980f1104a1bcc30781430e961d343a887dd0ff20e942014143803e024c07881130126007c0788825028616c20b6c3b11241050e00f82fd094a024c07881fd035a06a425b88250c1e050c182846d074605b4279825e82db11c44c8816d02ff044435b416d88b60fc411484970bc6160c2d4855a8287023c41281fd035a06a425b884902861e2c3d482550f41050e0d684711322050c3c1827d0ded050e238845b07e208a41d884970646203c28a40f1835a129416286a108e2264407884d30e3e04dc0b583130a5504de346869d0d32233449040f1835a134c34d899108b61a7406c820111660eac494868c81b322240ae40d387620724490404b88d60b3a00fc0930096007c06985a5034e018c43740d3894a0b1406c8657104a0f14379865508da191426583130cb205ac040c45b0dea1932025c16d01a61ee4069816d0286024c269831500961a24394874b0e9a012c0498315026e132c39487508097024c040804b02fe161c078417f81260c543fb817f0126134c13084cb0f5d098617b82b308e201a4334413788e204da040c093062a04c4040886e8473178c2d483a682ff024c265817f08e217520bfc093062a1fdc26585d5026f18042f785df08b604dc0d782028097134c18a878509961fdc3c5845b0095034e069816d803e050c0fe80d912a6024c11c84cb09a605fc0b684710c0217bc2ef81af00d219840d3865c84731b640d3869a82ff1a840d386de82db1b6c0d3869c81b317f431d404b8f161e0c09b8786805f133c3d6402588da134c1e9401f8472050c04984a5009612e400f854704c2049c420819d0342036403f85c9004a05b4021802f02fe183c46742618f4e1d2c18a8728803f050c11c804b0972024c00f8261060e018c4a24307862a14aa130c7a712521d2a00fc1430472012c00f84b901260984253871f09961d42130c7a701e3132c3d4401f828608e402584b901261cac1838085108206840cf806302d203c4052801f0fea0f8c38f854e803f02140cf81a102d20c1c3d3874b08da007c130835d112d1cae0a18239009612e416b80930e56120a3afc6bd0e5f042c2e644838d3e120c18a846c8e57024c395871f094d1cae03180690e9e1d24124866b0a9e0c5423684d3039204a41bc83a30e9a0e840bb840d0f91188e3c4871f0e890b5e23880930d361e9c3cd8785062a11b426983a30f4a05dc1f8881f081e104c159872f0c4611c422d80690cee072419c81af0bba17a42f187d90ab2160c44582d712a20b3a342c08507c6259225cc0930d0a12e2344c3150fed1a1634287a7024e068403f88ce8d0b151c18a860b09961e142c387a8897312e404984a70aff132c1bf44b989721a143d387f508e215fc3c4468588e2093c04983150a56092c3428785112e01a41a8867711161fc40d7468581260c54295858788e201a413e8676897311c425c87a70f3e08a42c387f50f11161e15982f7125e116c2c3457f80d209f433d44b9849e024c18a884108da134c1e9857f104e0e5409484b88aff024c18a846d09a60e8c238857e8cd3116c3ce86790452161e19c891d035d15fe034854904fa19d42bf867884fb072413e457f85ee116c114883710020e122a4c45b0f0619c43c38229035e16ac1c24547810a151c40189088a8f0c1c04288431082200c25cc0630441012e02584a704710f461fb888085af03a425c42c788b6125c2f185a9074e1e7a09bc3a507e204da101c0690ce906be22d81c90b0d04de238820104061a12025c239031e050c049831508da132c0258131028a1ca43fb83d1035e151c09b87a10f1621b43a8413781260c5423683a309a60e2422d8991026e0acc16b87630e661e743a6854904520bdc2bf85dd01720b1c2c683350ab90b5e22d84030e561d7c4c287488097024c11c84cb02860b5c4cb814304720b5c04984d30712116c238804b0f3a24a43a6824b00d219e40e4833912de152623884d3062a1f644458351112e1e1c034827d0cf1012e238814304720b5c049831508da0e8c0c784110c0217dc2f785f30ab2177c281853710e615243428293085a0fb433486890096072403488ff0ce9012e22d849904160cbc02585708d13085c10d838a8cd3024c269831508da0e24127866907a51526439845b040605dc24c895b0d121a3c0d7832f0a9215ea334c4710c0219a446cc1c911fd19a62f785df08e2116c24c833900d2045432f42d78126132c16b837f8d7e018c32142d781260c5423684d306de11741d1847108061a74034867903920ce424c85dd0f7e1f64445835105ae1e1c4138085022e19a216bc4710126134c18a846d07461174201836f00d219e40e48339093217743ec84ad082a178c2d48419111617a42ac87bf0e66189c15986fb05ae0e3c099837f04160fdc074888088071fcc1f88203040108e6201865680bf049c30583050626236402f82388807034c201460f878a182c189860e930b11c422d83ab0c0208042f783f507da177c2ae8971865e1262201c0930c6e100c2658658907b) (ReplayFast.packedGroup 6 0x12c63b4876f0cae1cec32244838fb214f4209811d12cd11ee1ba875d12890cde198833708d5012e11783f300950aa61548015094d0f9e0d583e685a3117c168446b896211ea190c4630641119623189628457117c115411982321e62226c45910410086010857680bf134c02f444b88be221a10dc21b08990e561858394823f0eb408f442989a6183a20ec45d129109e622f8278870b11641c244038d8a12da14ac01d0529059623287fe825b059409643bb877609221eec449059d0aa600a8656850f10ac216828705510f6e46f88dd118901fe03f801512e901fe00a87b3002a1eb400a869f00fe005423880ed82461c0203fc0150d3e05dc07680150cae01fc13e801508e2007c10385530bbe06bc380407f8396075c36e819f00fe2512076c015003e1e7c47680ed04fb072438040ed87661d9c315817708e2116c3e4838d102a21a420986dd0bd21564103820f0396076c0ce80ed022e0ce413e43d988b62174371854c87af116c19a83f70929080e0e482030de902064b5865e802b00540898093099602021e9c0e70b310c4e08886b881030c4c040417b86fa10ac214822f02f615c211cc0e31341020604085b10029020604080150126044435b811104720f4c38f86b887a7044435f8111026211c435683ab932205b211cc11102620eac11c86e70d7e11c44c886b30f9e197a1d5c0bb0df9020600a808101250e4e32c86f50a25020637c8111010218e4034860b0d761ae411cc6ad0cbe1adc35f8471035e0fc411c4081862a196432280810ca90e0e30087d710c10dfe13380f71191005604984cb00290dc62b785f704ae0b7444540ff8ab214bc42e890d09f213ec07f813c864316542c785450be225f40c840158126134c00a40d381a60a12068c0d10e690a1601685510aca177442e88e3121a096c2a6858d050903a617e80e88137039c04d81ae8627134c049419988960e3a06cc3b305fa08a449885ed0a4d005600a84a50126007c06c86a1033207fe3d78177058a020c38f87a10ea222b417e802d045222d42c485af1071050629481408333005432c837f002b036400a869d033207fc17bc1c905ed0a0e473867883ff077404941e583ae11c422d801f092e253447885dd0bc6038c075816f0a7a1f642d484eb09f2181c25685c30462106c1ed838283bb1d8c313871f0e9a0bf435d88e70cf203a60738339131a099a069c18508e214f42a587d903ba06dc256888b064215ca00ac0d9002a024c23884a5058a020c4c8871f026d005606c801501261294162808308e2048c06983f110cd034e23881230126025638f8867012a19ac3568065128d025620e8930810714ac494831302d5005e00b80950506079200ac471002a1a3c323817701d20e8c1db883f0e81005606c80150c6e024c2388483060e1a6442d80d30cb9005622d80d9003e005404181ff06470724101c06912da197a0ffc17708e2116c00f82070aa2154c2aa87d90bbe14a425681af102a10341f884250056080a041c6f502ee11c410385510aa615543ec85df0a5212b440a840d07e21094328802b87720dd4463401581b2072c0eb802b0bf218140cf819d00fe04a400a402b83ae036400f809300560724041863b029701a43304083839605dc238845b058a07fc420819f033a0c1c04181170256010c022820307e20c8c1d9827d066a0cbc0a5432380d2199a0a5c1d903b613e429881d302ee25743e283eb06e217142e383dd0b4e052a13ec3f108b609f424a402b83ae0364049802b0c760c540eb8471060e11b438f86d707462484365402b83a6072c23880d9003e024c0ce81170ff600ac38f81770c6a19140d783b704f90a4e016813e844b03ac42e80290aaa143429488590131024609081d708e2116c00f8293121a082442e80e309d6158c2d180910646177440a8499066a1fb41eb83d9095a17dc2f985450a061d94112839300f60ebc12043238a7a0fec47787648123116c19782b50932177429e876501221baa149c47108b615442a9853d0fb20fec2ef8765095a126403d8077082a0cd419787ea83cb00a401681e481d3236c3ef829281b3036407486a10f5e1ea416886de81d3036423880e90d061a7434d81d70c0217bc2ef81af11ad03a606c80e90db6007c0eb8323033322ec32a40e988e2116c07486d903320e94329419983320e343cd8255822a1ae20ccc1c900d219da074c17705a20eb435280e9022a1b5a074c3f10331036607486a101b21a6a04dc5110135036634e841108e2116c06c8991092e17743df87d90c02072c0ce81170b6e2342074c0e904aa1ea43d28471074b048c1aec91904bf042c35c425581d2095412f432384c20bde33c82d791ce1aea130c0e71301097e04782c50d76239c12f425581d2095404782c50d7e1b2412fc10b00de015c488425582ee11c43f9812302e723fc433412383921f4407ec7c1035d003e085800e81d3024c12f80e912521f1a074c18f01d218dc2ff868f0d421a7434d869900d2018c23887f30cba15b40d7817b02e60ce407e85dd0c12048c3ec852311721802074c8b304aa01a40318261104e06740e5837f003e11c416b80e902ee065c13b81c90ce903a6238845b003e1e7433c878706de0ce40d782b30f8617742f1850101c203a43ec85831022106425682cf06a61054117887c84ef05dc39f4261911e)))) (q (q (q (ReplayFast.packedGroup 6 0x22a422f87a70062017417181ad0cf60dfc3a78303124a1d7a02ec17708460172018c0290106117c3d384a5115201fc01f842303fa072c0e982e301121372014c0850126020c01f81ad02ee01fc249808f058a18b4018802905c611f403080950cf60d3412e80df01de083409585510aaa1f6428684af095a0d4420680a510621d3a052c2470606185a04ac083010a00c4014806105c611f4049803f035a05dc426837f0aa215543a787d90a52091c18184af095a0d44206862f05d60e8c22a88d307410186171847d0e6e18b43158093007e06b40bb807f0926023c162878905f20acc030867b069a097406f80ef041a04ac2a885530fb212bc256840d081e02541ba83a107760e6a04ac437058a24ac10c4061807e0be423e81ad02ee039c42681c30b3215442a9855500f21f6428d84370a1a078425784ad01ca0d4c19b87c505920a3406040298062020c042809302ee01fc01f8423094a00a402ec0890e0207d424281ad0176039c10685550a1a099c3a782470606249440d80d500ba128c1a48361078e079c1bb83e503350176242816707c20f1c2048183114a0552014c0830c5a02143c4802903ee07d402180450e0201fc24288cb007e06b417c80e702ee08342aa850d004e099c2ab85370aa6169c21b85510fb2166403c807505661d9c39b862b00fe0b14495879f03e60a241d983eb065a0cdc19884a30826086c1f4817a805300fc041878905f201fc242803107121d9c39b862b010a06b40bb808f058a18940de809500ba01840a4867b034a115c073811706ea08342cc892b0f3e155c03c80d902c600a2018c0850126020c01f81ad02ee01fc249808f058a1e9c01882e30c2620242fb81c30ab219ec106834d01be0972018c0830f4e18b4042809300fe00fc24280b505aa00c40fb81f5008602dc052867b069a128c1fe83590655029624281ad01ce02942a184a306a20d9c38e8944816f01143cf8701075a104401f81ad02ee039c06c820d0aa2155c225853704820d8c1434031806201fa05ac0830f4e02143c48701007e0be41d681ad02ee039c10685990a86154416e844a810b074c17180850396024c041803f00fe0374044c48508f6121431280890cf60d3405a84a30b7a0f1c1a786bc81131e7c05d80d90e9e091c1818925103602dc04480d703cd0376042807f090a0b140e5862500c2115c1ba803f011e01740d2811701061e2404a80dd0cf5018603082c281bb020c3b387370c5602141c481d903b60b14495879f01ba00a204ac62500ba14ec3014029876600fc0bb80ed007e0ecc15982f9035a05dc2c485950b9e0a2416583eb066202543f6850f005213b2076c1ad027103761d982b3007e0be40d68177005a08a409f852f067d02160e982e300fe072c0428031810612140988031010e1d7a052c4050d79025615981ad0dda0a241ed829505bd02160e5813100fe12140de8107007e023c312805d0349020e03f801508be020c04a84cb0e761d1c03f84cb007e005422f8461010a0b8c0d6837f11610256252803f00fe005422f8461010a0b8c04181ad011e1d6445588c106fe13aa042c84101060214265873b012a0dd4087883c812b1d1c06c878e810b132c3c0408389961e4203fc42300fe118c25281fd0106212c42386dd010a1a0c1e2825109b5021601f842300fe10ec23180830dbe048c36e84a5108e212c330873b00ca1b2c4aa80d90dad020e211807f08be129404188a90f4e021434f8127109e233a042c083084601fc01f843b01da1eca041c42300fe118421d84a5058a07f4042809508521a54350873b132204dc04184da812b0214211807f08be10ec25284070c921a6c373874b0756044c3cd4085810a00fc211807f08c210ec25280a50e76051404a806501ba153c08586ac81bb06b421182c505fa00b406c89310a5a20a404e807107c6087c0b586f6812b129401f842300fe10ec04280dd028a06b433e865f1306045440983f1012905160d6842303fa048c0ff84da81bb0214252803f084601fc23080a50e7606b40bb8131058a072c0cf819d00e2021c08b8129043e153c48285d0814b10ec047878b0eb2048c45588c0810b00fc211807f08be10ec25283a5080d00fe04282a908c600fc45786dc807f037425382a901ba1294420808508c20b14052803e810b0374154846308c2117c252814511521e9c36e80850342049c1ca869e828b03741548463087a10ec2198423094a07f40a286df1096211c25b873b0dae1b2c1f883b104520df42d485e3035e052a0a2c0dd0552118422f84a503fa051406e82a908c212940fd40dd8cae18a415484630c76195c32c86f5094a12c43b4843d087610cc0b684b8814b01a419482bf12ed00fe26581fd00d21e04042830b106a11b406e8937007e0292194c91309960ca218bc3170c1505160a282230d0a1a520a2c6490d3605144bc44b7860e136a052c93301490e560fd88a90fea1e9a0fdc1fb07460edc236830b096d07ee034842303f60e5427580850e760f8c031854e89d7188c1ff439583fa0e543c5830b0afe23e21cac84109d60886042830b07c611b40318221072913ae127843b058a09240b5854883f704c40fd8648885310a426d44b98c6a088c25c863682db18840b6810f0ca112e61db8423058a06bc2f185a90c9e020c32883f1112112de3c4883f0e89) (ReplayFast.packedGroup 6 0x3460d6845908e2039c01186db0e661d8c31381d708c6253410483f707de000e2a885530aaa1f644b085df0a5212b40c38189072224542bd88f30005032612480c90e4e034206bc38d0da9034601684a5108e009c3c88793077a035c0d6845908e21e0436a81d700f602d44a083210c3a15442ee80e301d6243424b858d07ee241c44082b905c10326068802d035a039c01180c909a6035c39387810c3a1b5403d875b0049032636d878703ae01ec17d894080370034052801b0192029400684a503fa0374068c4d300da009c33c40c9876a00b40d684a501ce008c0fe80dd0192021c06840dd8602037447c824a81a3134c007c00f0d75006e052801b001a009c06c84d3007701b433c402788b20fc449888171029006e006802300361ccc26987268037003401180e7076a00b40d6802705f621ac00d816f02ea00ec134826b04da1d8c26989068037039c1da802d035a03240388025013e006c282850e8193067c0d081cb022e082427a813c804f008c3c384d30f01008e22c83f10cda1f4200ec00d035a116423880a5011e0e2422f824b003a14e4011871b0c221b2c3a281d700f61d9429f853d0a82177c2a885f1092e163442e890d07a2222a011c00d004e008c372809380da1982011c45f01a20dbc1d48023005a06b422c84710da618640eb858b07ce032429285af0bd217dc07180eb07f60f7c2c684990832024a068c02d0752085c10a87230d8e0bec068402385320a5c3ab80230d99009e073802d035a032436686c70c0a009c36940c983ae162c27a8208804b039c0d6845908e2250443c809f02ea142c2ef80c9092d007600680a50712092c252802501ba00743a340dd86020aec213835f04e60c9c4bd401d803a03660368672803b1d6c06b87270039035e17d8780803b039c1d4836f08be06b406b801d12fe23a206bc0270f0100961c48131061e0092064c58d07220fdc4ae4085863e0ae416f4027847e0bec01683a906de06b4073886b02de05d40428333067603242848525004e027c09e811b09c9032622f87bf0fb20e2c20a888112ba222a042c0e705f600b40d6845908e202142a6822d0bba17a43df855909e2059439c809f0236230a052c0d9014a003404784a503fa035c22f846301920c6407287770da2037421440e588c61b54014845f01c31e4c3c880dd879e049c173842f109e107c0a340d9814a035c3b9800d0d2e1e3c3a382fd045203642c287bb0f99036621f84330599035e05280d5802a1dca05bc77300521e4a052c4d3014a02dc22f8095060a0326236860b0eee00a415240b7802a1ef2052c00d09a6029205ac07b0a7a01fc4a78190814b0294219843b087a10fc05a87790f5e1d3417e82d70cd102d601487430efa1dd434983f105e602ba052c0150e861df43ba86930ef211641f889310a4e177c40a80a383921ac4227866e812b12943b88029110501861a08344805711c40eb8375077220642a885550a7a1f6429484ad081a0e6c08b8193087223c4212802a80bb104423887bf0b6617142f8842b085a11fc1f683f5054e2202006c05d00c2003449a409387ee0c7c3f6400d80c201ac0064089867a05dc0cb86d6801b0174030800d011225cc34940898fb60224265877c81131b443ed80890eee134c18387790eea0c8c1c640898da21f6c16884d30ef1003602e8061126a018402e809300ba0184006899100d61a4c18b87770fb6134c34487790dd21dd2006c061094e018400684cb0fb5003602e800d01120182049c7db09960226035877c8107190c35f400d80ba0034041893509a61f6a041c493094a07f426d800d0106124c02e84a503fa022449a84b700d61dda044c00d0106017449a820300d60c5423683a308e21de43ba84a10eee05dc3e483f10e3e103443484970e8617a42f1852f0b520e14057825306da04ec08b889e801b020c02e864b0cae194c37786550c9e05dc37a847109261c7c18786450a560edc32884590f920fc42338393081a103c20982a105460a9c2ee85e90a96156437a86470c8217e403680670c6a174c09483e306f21d640ce83a10576072c17484570416037c070836b0fda0cb4006848d0c7a02b443a81b68107017403087db0106134c49a408588b20ea41b783810b561262041c05d00c201ac03185b50ef205dc3f9810f0ee9018602e864b00ce174c0858638803b007400d838e80bb1294154845f08c6017432b88a90f4e1fd436e405d8552118c230845f0052129402e884100c2020c1de84d308da028c32740838ed21924185846d09a60f34125893880c319543c382210f4900be0498029005d017617886dd1096211c36d830b1295014606480510a0d00a602e8061005101fe231853d0fb224f4432406180fe005423188ae80bb0174014c02910e10176014807f002a117c265805d04461a5a02ec3130d3500fe0e581d3020500c60e581d70d86189424281bd00b2208a014c0290062024c23186d4806300a403f803108c6132c36e40318052005436e80310f121c0400a82d10f4e075c01f81ad02ee039c10685510aaa14f43ec850d04ce1d3c123830308ca16fc4854031802a00fc0bb81ad00521b740eb82f900f60f4c380402981061e5401880830052117c3d384a5115200fc03f8493011e0b1402e8061069a097435e836906ca1c7439740618052129401f807f0106)) (q (ReplayFast.packedGroup 6 0x1b7403a877b00c2014a03ac1c5071a118c1da81ad03a6116417e82290122079405c83f707de034a013c18f0006000417181d30f3e1ecc00681ad0e9e00b40e284590c5a1294013877b00c208242a985550bbe14342a6832d00a60aec17f8943043a08ec13982750132124403884570fc60de412540538ece18ac00684a50f1222a4029406181ce01b433d405385f600b40d681c503a611642388209128215442a987d90bbe222c2c6854d063e0b640af80dc804f000c00082e303a61e7c3d9800d035a1d3c01683b5038a116423887670c561cdc17e837f045202e4142854b0fb2009c03082d500a6038c0758075088210fc0db807d125901d6238888b095a0d5c2ce859f0ac213f412284170106139a029c1ad038a08244a0855300fa177c2dd81b707ae1634029818b01e9018600681ad00061d3c17e87b3038a1d9c1da822908b218ac39b80b9050a1f64162802d03a611c404784a50f1222a418d82b3111612b43b5835106aa0cb419a806101be0dac150825b0ade159c2ac85a70bbe243425983d880c307140e98209128215641b8402785fa08a405c802d076a06b4238845f058e106444583f707de15742cd8239041225042ac8371019a0d5a000c001003b000c4ba400180061ecc13e80030d3e1e7c3d9800d035a007436e81d70d7a000416a84590c5a01843bd87e905fe03240134061801a06b4012c2610e010076001869f0f3e1ecc00681ad003a1af400082d508b21d3c31680250ef61fa417f80c904fa009e10485530bbe1534196803c803b072c00082d500061d3c34f879f0f6618b413e801d0f4e00943bd87e905fe009c3d686bd02a6018401ec10b0439009613e87670c5600340748700803b000c3d9827d05aa1d3c31687670c5600341c4824b0d7a225438080bb01d21dec3f482ff00c20bbc10e808702a22072000c0030e9e003434f802d0f3e1ecc3c482fb00021b7403d827d001a1d9c3158737004a1c02000c0030e9e1ecc3cf801d000200340d680c904fa08242f58789094a22a4445835308e212b400682fb005a0ed40d6873704122504013855305ba177c041858d02b500063cf84590ece18ac39b800d04fa00042a885dd10ba163440a83f7007a2572000c07504fa009c006878905f61294454802d076a137c000807880eb032400640018fb209f400681ad08b211c439b80010aa615542ef850d0b1a205404f83f705ba058401ec3910e0100063ec827d03b2076c0c7800d0362116423887670c561cdc42e88b9007a1704380802500ea0b7416d80850956000420d818d0bb102160ec81db007a17043ec81ad08b211c403a84e505ba0b6c1b984ab0a02106c07f85e90b19009e013800c80f309f40068789094a22a43b3862b0e6e03240ec81db03960bec01683b5035a1164238808300f2154c2aa85df0a1a14a42b4881511ea09641f880f080f311c41da802d05f6020c0d6885d041e05dc03c408388b2089c1fb82571246125a03cc1d903b6116404582590ace177c2c6854d010a257200ec0030e9e1e7c006878905f600b41da87b30ece18ac39b801d047e020c07685090aa2159412b8259044e03240d6809f041a01e40b780f182ea022a076c0030f121d3c3d9879f0106129445487d911160d4c1b7823f076a1efc1c5841502ca046c3b3862b001a032413e80dd85f600b41da81ad041225042ac807503460dc2064c0e70e01020e3c4862b0e6e007400684a511521d9c0ec81db039608fc17d802d076a06b404185090a4a159412b8259044e022c0ba80eb11e9022e27b857d0555020e0e5823f06de137c3df81650716045c25482e50349000e00187970006020600d80810ef9006e01484d30f5d000e00d8959000500ae187808a8037006c00180830055013603d804c81070c3c3fb402b8036000c00680830056072408a806d0cbd00ae269802a809b14f426f80c88057013408a8681022a1aec08a80d902ee1a94231802a809b222406c830f01ba1d343d286db075e04840eb804d0f0e0aec01d80e5911a038607387e681bb095416886a500ce04342e540d983fa06a420140838036000c46c800d061e134c041846d0a5604541d1868101b2045c0ce81cb0d7611c413b86b881b3045400685fb022a0dec35d8177027e14a42aa87d102e5020e0d688888037006c001800d01061dcc00a84630daa005422f80290796023c23680e10631020e00d8003001a037404180d904c223fa06ec1d7133a23ea06cc1ad0d2d006e001801b0019035e01480150d3a117c0ee87a48037044c00d40d1814a1b443bc80a302ee118c19e802b0eed0296014801508c61b6a041c1150d61006e04180a50d2600a400d40a591fe072426980a50ef21d8c3a6862701d1029601481770fa21d0c27a8720810706b4078869280070294001808180ce020a001c003014a02040bf8698819317d443240818102072443340818f1e1d24006802d010201b433a4081861e06b423684d307461e740bb88530fa1017603686708007000c05281c900da019c040401d847e0ea42388177023e017442f401b89a61a72001c003014a019c437400380060294006874709a61d34011806d0cd5000e00e800d014a0ed400d80c906020aec06880d901ae0ed40d6845908e2039c36a81d708c6253410483f707de1874393875b0005034618082bb09a6034401d838d0125) (ReplayFast.packedGroup 6 0x6bc23781bf014e02fc28e80258b0607cc4af40198d821af41c386808023072c00f80130aa600440ac820e802306c400f83390396000401280130aa6083c00880190bd2147c05f80c10196011c0f440138672146c2ef80bf035e029c23781be8023075400081b1003e009419c845b002205c40ba802b09fa145c01985e90bc6147c2c180bf01820adc00982ce80670ce422d800f035e126c019844508e60fe4145828f0ffa0b3a008c01f00220bf417a83390396000400c85e90a3e02fc05381bf09161a8c3a987290f69006600f80bb03960b1404781af08de06fc02c806e80230ce4008820f0aa610dc2ef8343035d00460118019067200dc2f485e309e2147c2c180a101820b240248011131500de0118019067206bc24d83430b1213c428f80a101820124008828f006d008e04d84450b01007e0e58001003e06b437e8022803f072c00086fd00461c0400f8177041e154c2d385df00761b0426086b48077045443383b307e2113200fc01f0506042c269868a8067003c2c687ed066a0fdc24d4031914e1ad2017c6ed01ee2172015c7370e7a12fc3994025914218aa011c65d0d462214437401f8d821ad426286ba801f116c0074015866a0a7a007c47512e100262468074800712340274001800600240078001068e1e52000c0030f2a0024007800100060054251830d0c5a1af42008409078e0af401e4015861a0d1c22982330901003e00480030ef600a418e400980061af4004800d80ce1cba004c0031196000c3ca80030ef61ecc0048015001e003400186dd03520092007c01500020c0c001877b00521eb400787a7001a117c00f826100061c0200ac00106060b54001877b00521eb43cf81cb03ae076436e800f0f4e005400dc1430d3d00561b7845f000609f423887670c560004127800d035a0ea438080e7035e0ce42ee85e90f7e1564278851f10ba083c39c80bf0ac201441208099026a0e3a007c247124a0efc07d85cc8013000c3d980030f120acc00682f908e209f437d87008007000400186e70012000418887290005002602980030df20002001c01500021cec0018009002a0aec00784c900da019c006882f0f2623843c885d70ce604143ea81a705c500560008009001e1a5c00a83c312ad005600184c9001201b4006808f00020024126801b062200540078003105e129442380d90f021874393875b02321e4c470878f0daa0184106401b862200ca00ac46d10ee010448040098012003c00184c9014a1dca004c0010036000c006808f09921cec004806f0e2600a400a845f0f490026004861a8037014c007c4cb0007000401784a503fa246c0408003000200bc252807c80070004017800d011e134c00181c905ee003c45e806d0cea19740bb801b01260b441ae82470055006e3f9873b06b9003e269800305ee00a40514003800200bc184872d001a0004269802f000622f400d8309001e021415d80310f4a1b6c01d81d701c9003e000800300da0034269892900ce006c02e808508e2003c3ce82770f35003e238800f04ee008c1ae405d8396074c0cf819d05c6041c40e400380060004269802f06121a4c3bc805d0e5a1dda02ec177116e24a43ba403f90ba1fb2017c4a5000200fc188802f00021c7c02e4061876615442aa85570a7a1f6403f84830a5214dc432840f11e6061c408818909c60d4c1aa84e90aea0fcc14e405d801a023c000807901b2134c01f8311049a01740418033879208dc132803304c501760308471001a0724049835d00ba075c03d82f70456235a041c0610106021634c869b0dd21a72041c0830019018603087ae810700c43c387a50db604840eb807b0d760644473853d01c219e2018c03101121b641c6879a80f31c7c43b80410c1900fe03c808300a6129442380150da21a4c00680d909a600fc06880150d261dd4051838c81070004006808f10ee0404020812f0e3e014a020c877008205a441d819e80a71294029407d83fa246a03cc4a50efa0f0400a40618d421ea416886de806312940eb85210dbe1ba436c402f83fa21ea00dc001001a06b4379871f0d321a840ae869d0d3622cc22c82008007003400084d300361be406b400180621e540188001099e1eb4014877b00060b543f482ff068e18b448b821c8007000c01888ca8007000c0188974800700c43ca8001099e000c171847d03a6129401888a9005e1e7c3a7869f076a003401681ad04921e243d683d502ee0e0c3d3807900c2083203cc5510aaa1f6429484ad129e04fa001c001090a129401888a9005e0d1c3cf874f0d3e0ed4006802d035a09243c484cf0946059c3d683d507d205dc03c87a7073e045c09f807d0a4a1b740eb800280fb1e9c31680fb117d01e64308411011900be0188001005e1dea018c0010062132c378407587c20702018c0310002132c4ac403180622354000403180021324006803100ea22b405b87470f2601b40d68177005a20bc428407589960002029c3ff01a900fe04a80150ef100c6000803f0061000e17d8463009a02d411f87a68003000c4658000804f13c429788590139007619782b50dd500060018795003a000417181d300061e7c3d9874f0ece18ac39b800d0d3e06b401386dd08c6061403a877b00a60aec17f896100da1544464867a80a7000c3a787b300020b8c34f800d0e6e18ac3b3879f004e))) (q (q (ReplayFast.packedGroup 6 0x1dcc005870d0036116c3a384d500321e4a021c0410ee6002c261870c8083267c422401b8f2a010400d870c80831e5426687968033093c2c8847107e208a400c868b0216249a002c005117d00fe002817c807b00140f8403b800a07ba01cc0050085001e00085790b9a13042eb4005800e00142eb862d09ae001c00285b9000215e4260862c803f079c00f40379016007a019c73b003d00c6492801e805f201c00f402d8256007a014c247003d009e1d0801e804b0e6c00f40118bce16b4008402388fa1fba00fc01f04be019c2d0401f8eee1e9c3c884c109ae134c3d5871100521e9200ec45907e20ec41be40198672247c24a401380c6004a00bc0010efe002c32d401580ce004e2dc810b0d51003e3df87d90cc620cc300400b801e00043cc8001001e002c009867f039220ac3db4013801e0004360810b00ca15e2007c00f09760074007c00f0e4a1eca008c495088602ba007c00b04fa002c0e4802280170004009800b035a2154351400b802600043cc801300021ed413880130002007c3d880170d4605dc008878d0f6a1cf43b6800b011e116c14d85510aa615542ef850d0a52003c00a895b0aba0064370802500f21d4a012c3b7005900662af853d05f2002c03d8025004e1d9412140178026000442a4011802600043da8305003e1ec439e876d0c62002c047801108da09c41d1845b0032005c35181770536154c2aa85df005a1d4c49487a307e2126c3608339007500b60168140802f04c402f87f7100a005c383401185aa004c000801f0f621ed439e876d0c62002c370827108b6006401786a3053615442a985550a7a1efc2ef850d0a5200544ad800f0aba157c0138753048200c447287a30eaa0ecc4318443002100c637087ab10960eb40908198804f05dc000876d0c620edc0168027027d00be182872904a21fdc3058753100a005e3d183a70f55004600980010f621cf43b6863100160a6c1f880190aa6005c47b837d083a177c039822f12b60042013c11d047220c200fc00100261ed4000801309a61e6200cc00b0b5e16a42ac85e30031005e2a885530a7a177c0ca844710c5004e0098017011e0e1c0d684c10d2d005e009800b003e039c01780270862005a013c013006200bc000801f01ce1e4c019802711c20c2445e846d09761abc279845d06720fc43f24017802e006a013c7470d2e009c3c9403380261b9c01785910026007c073800b0976005c3cb4031897e004a017c4c1002500ae22d8396804f039c00581770055005e19c8209004e24ec2a94013803e263c3ca800b01ce08242a985df002e12f43d9861505c607e4009401781b200bc3d6801d002d00be2628794802f039c00586dd0ece1cdc3d983390412009c2a88553088e10ec239847508ee14f428d85df032a005c00a807700e61464058402b840a03dc133402781fa0822012c4690099008e26088b0803f00ac45840198412081c0718015001e176a005c019001600043da401781ce02fa005c0170015007625e87948017002c00c87b28037000413840198002002c1384017897a12ec3ca4011801e03d2005c0010016004423780170f6a00043cc80010dfe18cc00f401780160b8c0e681cb003213040e5800b00220b8c0e781d1004e008c012802f038a121c244846f0e6e18ac3b383c70f121a7c14082f9003a005c00d83b3076e1e9c3cf874f046a0e7435e402f898200ba012c023004e002c17181d1039e07140088487091211bc0e5835b09821cdc3158767078e1a7c0178281035a05dc0188033010e009400e801b113a1e9a012c46f024619ec1a58177035a0a043b3862b0e6e114c22d82f505fa0bac3a782ad048e0dac3d380df075a083c2a985df001e256c11287ec8037073c0e28177035a116c24b85e90ab2083c09181d1075a009400d403386b6114c0d282ed022e0c0c3a783b7052500c622d85270a52177c2aa800f12b600fa017c0011125008e0e58027058a023c416819f00e200bc01884b50f2a0e1c011868a8063067c0438108805f072c01380110002002c17181c508de00bc42b84c10f4e044c24f879e805f1304449402780160b8c0e688990db900962f4852f08b60fb406388688023002c00880010f3200043da863305c611dc00fc493003e1e3415982f909fe009200fc0010c66124c12884d30f62007c09180258cfe09ec360401f80021a8c38383cb07561e8a008c00b05c607340e881cf03960044260801880230b8c0e28001002219ec30a85e90ab2224c35e87d1086900463ca86dd0ece0b8c23b81c500021af4008878905f2224c21a801d002e0ecc08a879e802f06b40bb845b092e17a42ac820f0bc6160c17c8869002e009a00ec7670c561cdc1fa83ed003700bc00e87ec802302ec22d84930002006c44984c502ee0044476810f1331004624b87e105aa007c206842b00360eb41d987a708f61e7a005c00b0ece1d6c00084c10ed9002e00881c903960004012848b001618cc3cc86c10cfe03bc0a780c3037500960e580110392000401240118002004406f80e70016072c012402b89821c02005c48b091a123c3cc86c10cfe002c085834b0072031402c8578804b0094360867f114602cc2bc402580621c0445184c10d15007e3ca889b0f1100664cd86d48023116c0e58001011e007c19c8011035206b400c802b004a178a015c33908b6) (ReplayFast.packedGroup 5 0xda005c45906720bf41148090800f004c0198007006600e4005802580920102001c1bb037e000c046812d08a20134012406b800a1e7a01bc35100e200da026c4a50841004e026801280cf1164092406588ba01ea00dc45b0035012e22e804a802311c4008405b85f2036a006c0050019015e002870080a300143af4049800a129a020c0050cad00e6002877a8033115423e8018802b06d40db814d015a0052016c19d033e00b401c4033800a1c5200bc0050d3d00560398532800f01e40034013800a1ed2003c067000d0016019800480230fc40234005809e001400880150e110046020804f000a1c5c22d82c50e3211c401386870106004c0288089010a021c03283f10cca01bc023833900ae016c3858011092a012427785dd0bc60bbc11e85a900521cc438140058002005c0288089000201043db877f00d601b40024017858a243c00b4005810201e4002408188de020433f88550d9e196c0e486a304fe154c2ef8863010a1e8a040c04f00021c2402780010029003600680808007000c04040218042020201fc03f010102560ab8080812706040404091923e1272047c7ad00660222046c14f0101022e23c8902803314f43ec85e1095a045c00c407982160202013c111010100960138079004902263d8800105a5021e3d180010e1d021608a80808107004c31f400f86a2003a01cc0cf0071020635e8033009e1b0400086a880ff06cc22381b880fb014c3d6407b84620f7420e407980520f5203bc06100c600e200ec01d01e901d600e81e280e700741374069803a15ea032c06500d201cc03a810b0b7101d6034807300d2002c032810b0ba501ce31c800b0d5100461f880108047118c011400f86d6003a031c0f9001d0186079800e80bf0c0c007405d855e003a02cc361001d014e26c800e80a3134c007404f89ae003a026c4c7001d0126182800e8083132c00740338982003a015c4d1001d007600787670982135c3b680010e09006e11482cf08920072007c00f0f2900662068026801f2624475801900821dcc005801b08b600ac019847105a60fc435a86ab0ce60ce424a86090bba048400786d4808706ac4b4403380821dcc00586910e1900ae020877300161c3400d802b08e21a42015c0410ee6002c169801b07e222c402087730032006c19c845b008e12543c085e30066160c2d487470b2221fa00cc0410ee6002c386801b0d2e1f2c339802b0d9e0b4c261847100861e3c00c83f10066011c3c0404382261a5a015c6970056044c3c7402b8d2e010c00d80410ee6002c3e5867300321b9c3c0802b0b0a1eec386801b0d4e187a023c45b067223f401540198f32)) (q (ReplayFast.packedGroup 4 0x195c31587370262001c231818f067211c42498001006601ac22e808f0766004424a87890bba178c2f287bf0fb2160c2d4853704f20194025801b11ee1d3c02f801d0012000c20581ed052201dc007401f801600b400b8657002618ac39b8131000e118c0c7833908e20004019806b08ba014c0118047092a0ecc3c485dd0bd2178c2f287bf0fb2147c2c185a90a6e09e4032804b003623dc012874f00be00a400e8003001e016417582c100a1007603580070f7e09e43ec83b308c6063c05387d300aa007c017801d06a20ac4192400f839600ec445805d001d009600380010066037c0308077007e07b40468003012a029c01a80bc8027001c24980010066014c476400b85c600b40e38339002e001c23e806b08ba00040198005004a009c02d849d00161e242ee874f00be004c36e8053011e019c0188050802714f4012800708c6010c0094027800e000401980370059005e0138016806f01ac1f88022805b001c0008019006500ae003806b0cc604cc3f940158056001c04982130396022c0f081c708e201ac43a80148057071c19d8333000e078402280930426072c045846b00d202a429a814d00fd0086010806300590076003806b003a138404583eb02f201d2011c04f00f90066002802b0f65004e01487d90a7a077c011880d0032) (q (ReplayFast.packedGroup 2 0x125417187890bba17a42f181c70a961efc3ec851f0b0616a4015806511ee012c010803d0422011400a80ab087e025c27f40038092015c0028003005a002c36e8009800e000401981eb0cae0ce4238849300d6014c01188ed0732011c08b87890c120082001c005002e00b40058007000200cc009801f00a6) (ReplayFast.packedGroup 1 0x42800d00720014003800100660064438800708e2124c02486570c561cdc001806b08ba000401981ab0dba014c3d688ed0766015c19c8009008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2304747 : (runProg 6 (evenMask 217) (s2304747,get4 s2304747 0) p2304747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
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
  intro h22 h48 h60 h64 h89 h90 h92 h94 h122 h123 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2304747 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1611,Z2788,Z3900⟩,⟨Z523,Z1905,(R u121 Z3136 121),(R Z3980 u22 22)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2252,Z3390,Z4066⟩,⟨Z1222,(R Z2565 u18 18),Z3708,(R Z4140 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u65 Z1703 65) 101),Z2856,Z3928⟩,⟨(R Z572 u10 10),Z2011,(R u128 Z3186 128),Z3997⟩,⟨Z926,(R u37 Z2291 37),Z3469,Z4086⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2646 u123 123),Z3756,Z4156⟩⟩,⟨⟨(R u71 Z330 71),Z1787,(R u57 Z2922 57),Z3946⟩,⟨(R Z678 u10 10),(R u121 Z2106 121),(R u128 Z3296 128),(R Z4016 u22 22)⟩,⟨(R Z996 u18 18),Z2356,Z3575,Z4103⟩,⟨(R (R Z1498 u89 89) u94 94),Z2680,Z3824,(R (R Z1498 u89 89) u94 94)⟩⟩,⟨⟨(R u65 Z431 65),Z1854,(R u57 Z3011 57),Z3963⟩,⟨Z761,Z2193,Z3319,Z4049⟩,⟨(R u7 Z1149 7),(R u128 Z2464 128),Z3645,Z4121⟩,⟨Z1568,(R u101 Z2736 101),Z3875,Z1568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1629 u64 64),Z2799,Z3907⟩,⟨Z538,(R u37 Z1910 37),(R u121 Z3143 121),Z3985⟩,⟨(R u90 (R u82 Z892 82) 90),Z2257,Z3432,Z4070⟩,⟨(R u57 Z1251 57),Z2594,Z3715,(R Z4144 u60 60)⟩⟩,⟨⟨Z158,Z1726,(R Z2880 u64 64),Z3932⟩,⟨Z602,(R Z2033 u48 48),Z3231,(R Z4002 u22 22)⟩,⟨Z958,(R u101 Z2320 101),Z3510,(R Z4090 u48 48)⟩,⟨Z1400,Z2651,Z3778,Z4160⟩⟩,⟨⟨(R u7 Z340 7),Z1813,(R u57 Z2926 57),Z3950⟩,⟨(R u7 Z716 7),(R Z2139 u10 10),(R u128 Z3301 128),Z4037⟩,⟨Z1023,Z2369,Z3587,Z4108⟩,⟨Z1516,Z2687,Z3828,Z1516⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R u37 Z1873 37),(R u57 Z3015 57),Z3967⟩,⟨Z772,Z2214,Z3327,Z4053⟩,⟨(R u71 Z1172 71),(R u128 Z2480 128),Z3654,(R Z4127 u60 60)⟩,⟨Z1579,Z2753,Z3879,Z1579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z1642 128),Z2811,Z3915⟩,⟨Z553,(R u101 Z1939 101),Z3155,Z3989⟩,⟨(R u90 (R u82 Z901 82) 90),Z2263,Z3437,Z4074⟩,⟨Z1362,Z2619,Z3721,(R Z4148 u48 48)⟩⟩,⟨⟨Z185,Z1732,(R u128 Z2894 128),Z3937⟩,⟨(R Z625 u5 5),Z2064,(R Z3235 u64 64),(R Z4008 u22 22)⟩,⟨Z970,Z2336,Z3519,Z4094⟩,⟨Z1447,Z2659,Z3784,Z4164⟩⟩,⟨⟨(R u1 Z398 1),Z1819,(R u121 Z2939 121),Z3954⟩,⟨(R u71 Z739 71),(R Z2143 u10 10),(R u128 Z3306 128),Z4041⟩,⟨Z1054,Z2382,Z3614,Z4112⟩,⟨Z1556,Z2693,Z3833,Z1556⟩⟩,⟨⟨Z493,(R u101 Z1889 101),(R u57 Z3106 57),Z3972⟩,⟨Z791,(R Z2221 u123 123),Z3339,Z4057⟩,⟨Z1189,(R u57 Z2493 57),Z3661,Z4132⟩,⟨Z1584,Z2764,Z3883,Z1584⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R u1 Z1677 1) 37),Z2824,Z3923⟩,⟨(R Z567 u10 10),(R u37 (R u7 Z1974 7) 37),(R Z3181 u64 64),Z3993⟩,⟨Z919,Z2271,Z3449,Z4078⟩,⟨Z1366,(R Z2641 u123 123),Z3746,(R Z4152 u48 48)⟩⟩,⟨⟨Z293,(R Z1760 u66 66),(R u57 Z2918 57),(R Z3941 u22 22)⟩,⟨(R Z651 u69 69),(R u57 Z2076 57),(R Z3263 u123 123),(R Z4012 u22 22)⟩,⟨(R Z992 u18 18),Z2348,Z3555,(R Z4098 u60 60)⟩,⟨Z1471,Z2675,Z3801,Z1471⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1843,(R u57 Z2951 57),Z3958⟩,⟨(R u71 Z748 71),Z2183,(R u128 Z3310 128),Z4045⟩,⟨(R u7 Z1137 7),Z2409,Z3619,Z4117⟩,⟨Z1562,(R u37 Z2706 37),Z3866,Z1562⟩⟩,⟨⟨Z500,(R u101 Z1896 101),(R u57 Z3116 57),Z3976⟩,⟨Z804,Z2227,Z3384,Z4061⟩,⟨Z1201,(R u121 Z2529 121),Z3668,Z4136⟩,⟨Z1592,(R Z2776 u22 22),Z3895,Z1592⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1617,Z2796,(R Z3902 u22 22)⟩,⟨Z525,(R u37 Z1906 37),(R u121 Z3137 121),Z3982⟩,⟨(R u82 (R u65 Z843 65) 82),Z2254,Z3401,Z4067⟩,⟨Z1227,(R Z2566 u18 18),Z3710,Z4141⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u65 Z1704 65) 101),Z2859,Z3929⟩,⟨(R u74 Z576 74),Z2023,(R (R Z3209 u94 94) u122 122),Z3998⟩,⟨Z938,(R u37 Z2294 37),Z3501,Z4087⟩,⟨(R (R Z1392 u92 92) u123 123),Z2647,Z3757,Z4157⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1788,(R u57 Z2923 57),Z3947⟩,⟨(R u74 Z679 74),Z2112,(R u128 Z3297 128),Z4034⟩,⟨(R u82 Z1000 82),Z2365,Z3577,Z4105⟩,⟨Z1503,Z2681,Z3825,Z1503⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z1865,(R u57 Z3012 57),Z3964⟩,⟨Z764,Z2194,Z3321,Z4050⟩,⟨Z1151,(R u128 Z2469 128),Z3651,Z4124⟩,⟨Z1571,(R u101 Z2740 101),Z3876,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1630 u64 64),Z2800,Z3908⟩,⟨Z540,(R u37 Z1911 37),(R u121 Z3144 121),Z3986⟩,⟨(R u90 (R u82 Z895 82) 90),Z2259,Z3433,Z4071⟩,⟨(R u57 Z1253 57),Z2615,Z3716,Z4145⟩⟩,⟨⟨Z160,Z1727,(R Z2881 u64 64),(R Z3933 u60 60)⟩,⟨Z605,(R Z2035 u48 48),(R Z3232 u64 64),(R Z4004 u22 22)⟩,⟨Z961,Z2325,Z3512,Z4091⟩,⟨Z1402,Z2653,Z3780,Z4161⟩⟩,⟨⟨(R u7 Z343 7),Z1814,(R u57 Z2927 57),Z3951⟩,⟨(R u7 Z719 7),(R Z2140 u10 10),(R u128 Z3302 128),Z4038⟩,⟨(R (R Z1044 u5 5) u22 22),Z2370,Z3589,Z4109⟩,⟨Z1553,Z2688,Z3829,Z1553⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R u37 Z1879 37),(R u128 Z3095 128),Z3968⟩,⟨Z775,(R Z2217 u123 123),Z3328,Z4054⟩,⟨(R u71 Z1174 71),Z2483,Z3656,Z4129⟩,⟨Z1580,Z2754,Z3880,Z1580⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1653 u92 92) u94 94),Z2815,Z3916⟩,⟨Z555,(R u37 (R u7 Z1962 7) 37),Z3158,Z3990⟩,⟨(R u90 (R u82 Z905 82) 90),Z2266,Z3439,Z4075⟩,⟨Z1363,Z2620,Z3722,(R Z4149 u48 48)⟩⟩,⟨⟨(R Z188 u66 66),Z1749,(R u57 Z2914 57),Z3938⟩,⟨Z631,(R u57 Z2067 57),(R Z3236 u64 64),(R Z4009 u22 22)⟩,⟨Z975,Z2339,Z3524,Z4095⟩,⟨Z1468,Z2660,Z3787,(R Z4165 u60 60)⟩⟩,⟨⟨(R u1 Z401 1),Z1831,(R u121 Z2940 121),Z3955⟩,⟨(R u71 Z742 71),(R Z2164 u122 122),(R u128 Z3307 128),Z4042⟩,⟨Z1058,Z2394,Z3615,Z4113⟩,⟨Z1557,Z2696,Z3835,Z1557⟩⟩,⟨⟨Z496,(R u101 Z1891 101),(R u57 Z3110 57),(R Z3973 u48 48)⟩,⟨Z794,(R Z2222 u123 123),Z3373,(R Z4058 u48 48)⟩,⟨Z1191,(R u57 Z2497 57),Z3663,(R Z4133 u48 48)⟩,⟨Z1585,Z2765,Z3884,Z1585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u1 Z1678 1) 37),Z2829,Z3924⟩,⟨(R Z569 u10 10),(R u101 (R u71 Z1997 71) 101),(R Z3182 u64 64),Z3994⟩,⟨Z921,Z2273,Z3452,Z4079⟩,⟨Z1384,(R Z2642 u123 123),Z3752,Z4153⟩⟩,⟨⟨(R u7 Z315 7),(R Z1761 u66 66),(R u57 Z2919 57),Z3943⟩,⟨Z652,(R u121 Z2093 121),(R u128 Z3291 128),(R Z4013 u22 22)⟩,⟨(R Z993 u18 18),Z2349,Z3557,Z4100⟩,⟨(R (R Z1494 u89 89) u94 94),Z2676,Z3816,(R (R Z1494 u89 89) u94 94)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1844,(R u57 Z2952 57),Z3959⟩,⟨(R u71 Z749 71),Z2185,(R u128 Z3314 128),Z4046⟩,⟨(R u7 Z1139 7),Z2414,Z3620,(R Z4118 u48 48)⟩,⟨Z1563,(R u37 Z2712 37),Z3868,Z1563⟩⟩,⟨⟨Z503,(R u101 Z1898 101),(R u57 Z3117 57),(R Z3977 u60 60)⟩,⟨Z808,Z2232,Z3385,(R Z4062 u60 60)⟩,⟨Z1202,Z2541,Z3670,(R Z4137 u60 60)⟩,⟨Z1603,Z2783,Z3896,Z1603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1627,Z2797,Z3905⟩,⟨Z529,(R u37 Z1907 37),(R u121 Z3138 121),Z3983⟩,⟨(R u82 (R u65 Z847 65) 82),Z2255,Z3424,Z4068⟩,⟨(R u57 Z1248 57),(R Z2567 u18 18),Z3712,Z4142⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1712,Z2860,Z3930⟩,⟨(R Z597 u92 92),Z2027,Z3211,(R Z4000 u22 22)⟩,⟨Z945,Z2299,Z3508,Z4088⟩,⟨(R (R Z1393 u89 89) u123 123),Z2648,Z3763,Z4158⟩⟩,⟨⟨Z334,Z1791,(R u57 Z2924 57),Z3948⟩,⟨(R Z702 u94 94),Z2117,(R u128 Z3298 128),Z4035⟩,⟨Z1006,Z2366,Z3579,Z4106⟩,⟨Z1504,Z2682,Z3826,Z1504⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z1868,(R u57 Z3013 57),Z3965⟩,⟨Z769,Z2195,Z3322,Z4051⟩,⟨(R u71 Z1167 71),(R u128 Z2471 128),Z3652,Z4125⟩,⟨Z1572,(R u101 Z2742 101),Z3877,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1631 u64 64),Z2806,Z3910⟩,⟨Z541,(R u37 Z1912 37),(R u121 Z3149 121),Z3987⟩,⟨(R u82 Z897 82),Z2260,Z3434,(R Z4072 u48 48)⟩,⟨(R Z1256 u26 26),Z2616,Z3718,Z4146⟩⟩,⟨⟨Z161,Z1728,(R Z2884 u64 64),(R Z3934 u60 60)⟩,⟨Z609,Z2048,(R Z3233 u64 64),(R Z4005 u22 22)⟩,⟨Z964,Z2329,Z3514,Z4092⟩,⟨Z1411,Z2654,Z3782,(R Z4162 u60 60)⟩⟩,⟨⟨(R u71 Z361 71),Z1817,(R u57 Z2928 57),Z3952⟩,⟨(R u7 Z723 7),(R Z2141 u10 10),(R u128 Z3303 128),Z4039⟩,⟨(R (R Z1046 u5 5) u22 22),Z2371,Z3610,Z4110⟩,⟨Z1554,Z2690,Z3830,Z1554⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R u37 Z1880 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3970⟩,⟨(R Z780 u48 48),(R Z2219 u123 123),Z3335,Z4055⟩,⟨(R u71 Z1175 71),Z2488,Z3658,Z4130⟩,⟨Z1581,Z2755,Z3881,Z1581⟩⟩⟩,⟨⟨⟨Z88,(R u37 (R u1 Z1666 1) 37),Z2817,Z3920⟩,⟨Z564,(R u37 (R u7 Z1971 7) 37),(R Z3179 u64 64),Z3991⟩,⟨(R u90 (R u82 Z908 82) 90),Z2268,Z3443,(R Z4076 u60 60)⟩,⟨Z1364,Z2630,Z3724,(R (R Z4150 u48 48) u60 60)⟩⟩,⟨⟨Z247,Z1750,(R u57 Z2915 57),Z3939⟩,⟨Z635,(R u57 Z2070 57),(R u128 Z3246 128),(R (R Z4010 u22 22) u48 48)⟩,⟨Z976,Z2346,Z3525,Z4096⟩,⟨Z1469,Z2663,Z3789,(R Z4166 u60 60)⟩⟩,⟨⟨(R Z410 u10 10),Z1839,(R u121 Z2942 121),Z3956⟩,⟨(R u71 Z745 71),Z2170,(R u128 Z3308 128),(R Z4043 u48 48)⟩,⟨(R Z1072 u69 69),Z2401,Z3616,Z4115⟩,⟨Z1559,Z2699,Z3854,Z1559⟩⟩,⟨⟨Z497,(R u101 Z1892 101),(R u57 Z3111 57),Z3974⟩,⟨Z799,Z2223,Z3375,Z4059⟩,⟨Z1199,(R u121 Z2516 121),Z3665,Z4134⟩,⟨Z1590,Z2767,Z3885,Z1590⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 (R u65 Z1692 65) 101),Z2833,(R Z3925 u48 48)⟩,⟨(R Z570 u10 10),(R u101 (R u71 Z1999 71) 101),Z3183,Z3995⟩,⟨Z922,Z2276,Z3454,Z4080⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2644 u123 123),Z3753,Z4154⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1765,(R u57 Z2920 57),Z3944⟩,⟨(R Z674 u10 10),(R u121 Z2096 121),(R u128 Z3293 128),(R (R Z4014 u22 22) u60 60)⟩,⟨(R Z994 u18 18),(R Z2351 u48 48),Z3572,Z4101⟩,⟨(R (R Z1495 u89 89) u94 94),Z2678,Z3820,(R (R Z1495 u89 89) u94 94)⟩⟩,⟨⟨(R u65 Z424 65),Z1846,(R u57 Z2954 57),Z3960⟩,⟨(R u71 Z751 71),Z2188,(R u128 Z3315 128),(R Z4047 u60 60)⟩,⟨(R u7 Z1146 7),Z2415,Z3642,(R Z4119 u48 48)⟩,⟨Z1564,Z2722,Z3873,Z1564⟩⟩,⟨⟨Z519,(R u101 Z1899 101),(R u57 Z3118 57),Z3978⟩,⟨Z811,Z2238,Z3386,Z4063⟩,⟨Z1210,Z2562,Z3689,Z4138⟩,⟨Z1606,Z2784,Z3898,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1628 u64 64),Z2798,Z3906⟩,⟨Z535,(R u37 Z1908 37),(R u121 Z3142 121),Z3984⟩,⟨(R u65 Z849 65),Z2256,Z3427,Z4069⟩,⟨(R u57 Z1250 57),(R Z2588 u122 122),Z3713,Z4143⟩⟩,⟨⟨Z155,Z1724,Z2862,Z3931⟩,⟨Z599,Z2030,Z3225,(R Z4001 u22 22)⟩,⟨Z952,(R u101 Z2304 101),Z3509,(R Z4089 u48 48)⟩,⟨Z1399,Z2650,Z3776,(R Z4159 u60 60)⟩⟩,⟨⟨(R u7 Z337 7),Z1799,(R u57 Z2925 57),Z3949⟩,⟨(R u7 Z713 7),Z2138,(R u128 Z3300 128),Z4036⟩,⟨(R Z1021 u92 92),Z2367,Z3582,(R Z4107 u48 48)⟩,⟨Z1510,Z2683,Z3827,Z1510⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z1869,(R u57 Z3014 57),Z3966⟩,⟨Z770,Z2205,Z3324,Z4052⟩,⟨(R u71 Z1171 71),(R u128 Z2473 128),Z3653,(R Z4126 u60 60)⟩,⟨Z1577,Z2748,Z3878,Z1577⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z1632 u64 64),Z2808,Z3912⟩,⟨Z546,(R u37 Z1915 37),(R u121 Z3150 121),Z3988⟩,⟨(R u90 (R u82 Z899 82) 90),Z2261,Z3436,Z4073⟩,⟨Z1341,Z2618,Z3719,(R Z4147 u48 48)⟩⟩,⟨⟨Z184,Z1729,(R Z2885 u64 64),Z3936⟩,⟨(R Z621 u5 5),Z2055,(R Z3234 u64 64),(R Z4007 u22 22)⟩,⟨Z966,Z2335,Z3515,Z4093⟩,⟨(R (R Z1418 u26 26) u60 60),Z2657,Z3783,Z4163⟩⟩,⟨⟨(R u71 Z367 71),Z1818,(R u57 Z2929 57),(R Z3953 u48 48)⟩,⟨(R u71 Z736 71),(R Z2142 u10 10),(R u128 Z3304 128),Z4040⟩,⟨Z1051,Z2375,Z3613,(R Z4111 u60 60)⟩,⟨Z1555,Z2691,Z3832,Z1555⟩⟩,⟨⟨(R u74 (R Z488 u66 66) 74),(R u37 (R Z1888 u5 5) 37),Z3105,Z3971⟩,⟨Z788,(R Z2220 u123 123),Z3337,Z4056⟩,⟨Z1187,(R u57 Z2490 57),Z3660,Z4131⟩,⟨Z1582,Z2758,Z3882,Z1582⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u1 Z1672 1) 37),Z2821,Z3922⟩,⟨Z565,(R u37 (R u7 Z1973 7) 37),(R Z3180 u64 64),(R Z3992 u48 48)⟩,⟨Z917,Z2269,Z3446,Z4077⟩,⟨Z1365,Z2632,Z3733,(R Z4151 u48 48)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1752,(R u57 Z2917 57),Z3940⟩,⟨(R Z647 u69 69),(R u57 Z2074 57),(R u128 Z3247 128),(R Z4011 u22 22)⟩,⟨(R Z991 u18 18),Z2347,Z3540,(R Z4097 u60 60)⟩,⟨Z1470,Z2666,Z3791,Z4167⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1842,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3957 u60 60)⟩,⟨(R u71 Z746 71),Z2175,(R u128 Z3309 128),Z4044⟩,⟨(R Z1126 u94 94),(R Z2404 u48 48),Z3617,Z4116⟩,⟨Z1560,(R u37 Z2703 37),Z3861,Z1560⟩⟩,⟨⟨Z499,(R u101 Z1895 101),(R u57 Z3112 57),Z3975⟩,⟨Z802,Z2225,Z3382,Z4060⟩,⟨Z1200,(R u121 Z2525 121),Z3666,Z4135⟩,⟨Z1591,Z2770,Z3886,Z1591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 (R u65 Z1698 65) 101),Z2839,(R Z3926 u48 48)⟩,⟨Z571,(R u101 (R u71 Z2000 71) 101),(R Z3184 u64 64),(R Z3996 u60 60)⟩,⟨Z924,(R u37 Z2278 37),Z3458,Z4084⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2645 u123 123),Z3754,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 Z321 71),Z1773,(R u57 Z2921 57),Z3945⟩,⟨(R Z675 u10 10),(R u121 Z2102 121),(R u128 Z3295 128),(R Z4015 u22 22)⟩,⟨Z995,(R Z2353 u48 48),Z3574,Z4102⟩,⟨(R (R Z1496 u89 89) u94 94),Z2679,Z3823,(R (R Z1496 u89 89) u94 94)⟩⟩,⟨⟨(R u65 Z428 65),Z1852,(R u57 Z3010 57),(R Z3961 u22 22)⟩,⟨Z758,Z2191,Z3318,Z4048⟩,⟨(R u7 Z1148 7),Z2432,Z3644,Z4120⟩,⟨Z1566,(R u101 Z2729 101),Z3874,Z1566⟩⟩,⟨⟨Z522,(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),Z3979⟩,⟨(R u1 Z825 1),Z2250,Z3388,Z4064⟩,⟨Z1215,(R Z2563 u18 18),Z3707,Z4139⟩,⟨Z1607,Z2786,Z3899,Z1607⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2304747 ok2304747)
