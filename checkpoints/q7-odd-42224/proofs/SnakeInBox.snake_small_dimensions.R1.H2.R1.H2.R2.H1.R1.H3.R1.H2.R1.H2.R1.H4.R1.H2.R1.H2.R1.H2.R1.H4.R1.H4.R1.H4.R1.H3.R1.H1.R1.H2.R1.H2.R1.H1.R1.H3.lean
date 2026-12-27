import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2486812 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (lf 1908873) (lf 1062963875027648652) (lf 140203907735727)) (node (node (lf 2214731785) (lf 123157516910646) (lf 2214731785) (lf 2214731785)) (lf 3959857203) (lf 123709622509781) (lf 3162371)) (node (node (lf 6715326495144419672198) (lf 16912449615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916399665325) (lf 9371950412022486253726) (lf 3424565)) (node (lf 53328528744465) (lf 46734143692805) (lf 136904835915977) (lf 3424613))) (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (lf 26941055131685) (lf 132505178579145) (lf 1085497268139327664)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 34638307581975) (lf 8265118743802991411352) (lf 3178761)) (node (node (lf 32437673631771) (lf 16644751446) (lf 32437673631771) (lf 32437673631771)) (lf 9298023808194401697964) (lf 6778806307) (lf 3375425)) (node (lf 8265006124671624741008) (lf 1630279) (lf 13355938164705535475754) (lf 3359091))) (node (node (node (lf 1368199) (lf 116559775957036) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 1744981) (lf 2089213)) (node (node (lf 29138736029701) (lf 16644571200) (lf 29138736029701) (lf 29138736029701)) (lf 1581209) (lf 51133398294557) (lf 3375385)) (node (node (lf 85837127663781805736280084) (lf 138553901154406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 96114251527134608856825886) (lf 129757943210148) (lf 3195211)) (node (lf 55528894275589) (lf 99135754527527676485877768) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 24740957888517) (lf 123157382692916) (lf 24740957888517) (lf 24740957888517)) (lf 11216124826914795126800) (lf 103367511432038939215052822) (lf 14093884494345342271550)) (node (node (lf 117110136348821) (lf 117661166649416) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860085) (lf 69825498701911) (lf 3277089)) (node (lf 10805829783) (lf 11806208975238779502624) (lf 1071984270166769830) (lf 3408215)) (node (lf 10847144907794593103878) (lf 1794255) (lf 139104127393965) (lf 1597575)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 909391) (lf 8855513644349823500462)) (node (node (lf 5436088337) (lf 16644489270) (lf 5436088337) (lf 5436088337)) (lf 3959840803) (lf 136904298930391) (lf 3252619)) (node (node (lf 48930482233367) (lf 117661971955796) (lf 48930482233367) (lf 48930482233367)) (lf 139100906021037) (lf 6510321753) (lf 3359031)) (node (lf 123705863954589) (lf 97926681079912863791333380) (lf 132506789388489) (lf 3408231))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 90673421238057828838834188) (lf 132506252353737) (lf 811091)) (node (node (lf 82814444134824463330082835) (lf 139650460008506) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437512784544503578646) (lf 1794139) (lf 3195149)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356244535) (lf 1876069) (lf 3547567)) (node (lf 2886000675) (lf 127008023060679) (lf 62129722712109) (lf 3506547))) (node (node (node (lf 40133315338245) (lf 16644407340) (lf 40133315338245) (lf 40133315338245)) (lf 12819243183) (lf 12544182333624451366932) (lf 2089195)) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 53332555767837) (lf 3490073)) (node (node (lf 103914386137229) (lf 139654083887216) (lf 103914386137229) (lf 103914386137229)) (lf 106115691372719) (lf 1062977070777794724) (lf 3342667)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 139104127639781) (lf 3211649))) (node (node (node (lf 112711552966797) (lf 16644472884) (lf 112711552966797) (lf 112711552966797)) (lf 16174686383) (lf 118761685827734) (lf 140203706269886)) (node (node (lf 30238247673875) (lf 131954818023496) (lf 30238247673875) (lf 30238247673875)) (lf 35738221977629) (lf 52232909938719) (lf 3227943)) (node (lf 14966579355) (lf 106115557105825) (lf 62129454243941) (lf 3359067)) (node (lf 15503581351) (lf 1679437) (lf 9298226494919463764140) (lf 15033171975)))) (node (node (node (node (lf 1597603) (lf 13892780056) (lf 1597603) (lf 1597603)) (lf 58827831894059) (lf 1958095) (lf 62129856946257)) (node (node (lf 14026940557) (lf 13087752250) (lf 14026940557) (lf 14026940557)) (lf 1387141674136125476) (lf 136904298930389) (lf 3416479)) (node (node (lf 10330573011789929414664) (lf 131955623329876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106115557073053) (lf 123709958062288) (lf 3506487)) (node (lf 123705863938201) (lf 125908377215173) (lf 15638241481) (lf 3539303))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488486564) (lf 8265082710607389065360) (lf 8523800679)) (node (node (lf 1220629) (lf 12885549120) (lf 1220629) (lf 1220629)) (lf 1499317) (lf 6376087635) (lf 3244303)) (node (node (lf 120409073885339) (lf 139653010145376) (lf 120409073885339) (lf 120409073885339)) (lf 35738356211759) (lf 13134568226422340206628) (lf 3260741)) (node (lf 11476983971) (lf 1646665) (lf 68727060930661) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 102266661453876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452267) (lf 118761551593620) (lf 1794235)) (node (node (lf 99516339626131) (lf 16107044931) (lf 99516339626131) (lf 99516339626131)) (lf 855787295844155546) (lf 68725718556749) (lf 3244315)) (node (lf 846763051944411276) (lf 140200551833775) (lf 57731273252903) (lf 3342675)) (node (lf 12148056197) (lf 8560262142083443753096) (lf 132507057823949) (lf 10470088732))) (node (node (node (lf 9961593105864873607174) (lf 105565330604086) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686381) (lf 48934106603593) (lf 8523751521)) (node (node (lf 47832447000599) (lf 14362001487) (lf 47832447000599) (lf 47832447000599)) (lf 68723839311901) (lf 123710025195735) (lf 3309867)) (node (lf 35736342749213) (lf 680003) (lf 1621357445551784008) (lf 3277151)) (node (lf 11879637157) (lf 7315497029) (lf 69826438324327) (lf 16107233392)))) (node (node (node (node (lf 1409359877) (lf 125354526933016) (lf 1409359877) (lf 1409359877)) (lf 102815948431523) (lf 53331750363153) (lf 1085498367919587536)) (node (node (lf 14027202705) (lf 116560715481146) (lf 14027202705) (lf 14027202705)) (lf 1387141674136010772) (lf 136904298930377) (lf 3482023)) (node (node (lf 88520954912905) (lf 123159664394326) (lf 88520954912905) (lf 88520954912905)) (lf 139100905971885) (lf 1013431976446263456) (lf 3440955)) (node (lf 123705863905425) (lf 125908377182341) (lf 16712016073) (lf 3285391))) (node (node (node (lf 319495) (lf 98967589650476) (lf 319495) (lf 319495)) (lf 1433647) (lf 5704933395) (lf 7986798647)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 2039991) (lf 1827035) (lf 3490065)) (node (node (lf 51129237069845) (lf 138553766936676) (lf 51129237069845) (lf 51129237069845)) (lf 34638576148511) (lf 130307766132901) (lf 3408201)) (node (lf 55528894275619) (lf 57729259970569) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 7379382255801213173892) (lf 109963242962996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 52232641470487) (lf 16980476092)) (node (node (lf 117108525703317) (lf 16912449603) (lf 117108525703317) (lf 117108525703317)) (lf 35738222026781) (lf 105181121531399715726917660) (lf 3440925)) (node (lf 6375596059) (lf 1581121) (lf 108203214782563297027211302) (lf 3473749)) (node (lf 1368103) (lf 1695949) (lf 132507057627309) (lf 12214919222))) (node (node (node (lf 1695919) (lf 12214460470) (lf 1695919) (lf 1695919)) (lf 16174817457) (lf 53332287332425) (lf 8389533761)) (node (node (lf 84023517546408279781031942) (lf 15436734566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 68723570745373) (lf 123710025162911) (lf 3211569)) (node (lf 53328528777241) (lf 1613893) (lf 15638257893) (lf 3490145)) (node (lf 1450149) (lf 15906513101) (lf 140203907735787) (lf 16912539772))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966247473176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881714614408) (lf 663631) (lf 140203773485287)) (node (node (lf 3288473609) (lf 125356540198966) (lf 3288473609) (lf 3288473609)) (lf 3557187619) (lf 119311441764553) (lf 3187075)) (node (node (lf 7896026205551489900678) (lf 16913129596) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103916399665309) (lf 1843297) (lf 3473717)) (node (lf 53330676293657) (lf 55530236715013) (lf 16712016103) (lf 3457381))) (node (node (node (lf 78582687194285503361908741) (lf 139648178307096) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926672416811) (lf 132506252353741) (lf 974947)) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (lf 65424633159703) (lf 9150562459341049888920) (lf 3211529)) (node (node (lf 32437539397651) (lf 138552827412566) (lf 32437539397651) (lf 32437539397651)) (lf 9298023808194401632412) (lf 7181492323) (lf 3408193)) (node (lf 1335331) (lf 56630687899719) (lf 16040960235) (lf 3391859))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 48933972369477) (lf 2072811)) (node (node (lf 46730922074117) (lf 138551351017536) (lf 46730922074117) (lf 46730922074117)) (lf 2040001) (lf 68725718605853) (lf 3408153)) (node (node (lf 85837127663780156267462668) (lf 139653412798566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115691405487) (lf 1062977070777794724) (lf 3244363)) (node (lf 11611185315) (lf 99135754527527676485861384) (lf 132507057873125) (lf 3408255))) (node (node (node (lf 9887797121270329483268) (lf 125356405981236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702701) (lf 122060287959238) (lf 17114718431)) (node (node (lf 6641530511650192507012) (lf 123158724870216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33539064438813) (lf 53332690001951) (lf 3359011)) (node (lf 12819112095) (lf 12953575613) (lf 127558852591782) (lf 3473751)) (node (lf 11745419427) (lf 1925327) (lf 9298240007368016167116) (lf 1695879)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 1712335) (lf 9372026984762365821102)) (node (node (lf 82209907429036952849055752) (lf 138550679928886) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959840787) (lf 123709622509721) (lf 3285391)) (node (node (lf 48930482233365) (lf 123159530176596) (lf 48930482233365) (lf 48930482233365)) (lf 139100906021021) (lf 6510321697) (lf 3408183)) (node (lf 123705863954585) (lf 117111747322053) (lf 16175145189) (lf 3424615))) (node (node (node (lf 13221601413) (lf 13892812828) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 123709085524113) (lf 811059)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 11437512780695877238806) (lf 6376104027) (lf 3244301)) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244527) (lf 57731139264581) (lf 3178821)) (node (lf 6644129827) (lf 7896134315035445444742) (lf 68726792478821) (lf 3539315))) (node (node (node (lf 40133852209157) (lf 138550008840236) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 12544200349672429617172) (lf 2089179)) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (lf 11584834534455804051498) (lf 68725987057741) (lf 3522841)) (node (node (lf 720662262378037388) (lf 16913465468) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691372703) (lf 1892455) (lf 3178833)) (node (lf 12148121765) (lf 7969930299079227113608) (lf 130307900350637) (lf 3244417))) (node (node (node (lf 918820095555379332) (lf 138550545711156) (lf 918820095555379332) (lf 918820095555379332)) (lf 132504104607919) (lf 999917878962077846) (lf 8523849841)) (node (node (lf 47830433718291) (lf 16644636744) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311925) (lf 69825364418591) (lf 3309863)) (node (lf 14966579351) (lf 869299194305052832) (lf 57731273498697) (lf 3277149)) (node (lf 15503646887) (lf 6241787981) (lf 1957999) (lf 15033491552)))) (node (node (node (node (lf 873787397950718084) (lf 116558433779736) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 1712209) (lf 7584194609)) (node (node (lf 10805715081) (lf 109963645616186) (lf 10805715081) (lf 10805715081)) (lf 1387141674136125460) (lf 123709622493337) (lf 3424517)) (node (node (lf 10330573015638421454856) (lf 16644735060) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 139101174472877) (lf 1013431976446263456) (lf 3522871)) (node (lf 106113677893777) (lf 117111478853765) (lf 136905372803273) (lf 3178857))) (node (node (node (lf 7231862348606289805445) (lf 16644276252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707655931444491223180) (lf 8855378520966094717072) (lf 8523800663)) (node (node (lf 15944596496403) (lf 13893107776) (lf 15944596496403) (lf 15944596496403)) (lf 1581239) (lf 6376087579) (lf 3260687)) (node (node (lf 981886983952621714) (lf 126459138850916) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356211743) (lf 13134550210374361710628) (lf 3211591)) (node (lf 93469629776035) (lf 40136939708425) (lf 62129722662989) (lf 3219847))) (node (node (node (lf 10268778629) (lf 105565196386356) (lf 10268778629) (lf 10268778629)) (lf 12819226791) (lf 14295793812) (lf 2072701)) (node (node (lf 117108525670547) (lf 16107724912) (lf 117108525670547) (lf 117108525670547)) (lf 1548349) (lf 68725718556701) (lf 3277083)) (node (lf 846764701413179532) (lf 140200551833759) (lf 108203214782563847118798918) (lf 3375445)) (node (lf 15369412773) (lf 745549) (lf 132507057823917) (lf 12080021511))) (node (node (node (lf 1433745) (lf 12214362166) (lf 1433745) (lf 1433745)) (lf 132504104607917) (lf 48934106603545) (lf 8523751489)) (node (node (lf 47832446984211) (lf 14362992726) (lf 47832446984211) (lf 47832446984211)) (lf 33538661785629) (lf 140202833862875) (lf 3440941)) (node (lf 35736342749209) (lf 811075) (lf 132506789404901) (lf 3318163)) (node (lf 1368229) (lf 7315628109) (lf 69826438291503) (lf 2031623)))) (node (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430763) (lf 62127843385361) (lf 1085498367919587504)) (node (node (lf 7674638256168252833928) (lf 117660227125306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058197) (lf 123709622395033) (lf 3514795)) (node (node (lf 10805780629) (lf 125358687682646) (lf 10805780629) (lf 10805780629)) (lf 139100905971869) (lf 123709555343520) (lf 3522875)) (node (lf 123708011454617) (lf 7822338331541218279556) (lf 7315742763) (lf 3309935))) (node (node (node (lf 581639) (lf 102266124582956) (lf 581639) (lf 581639)) (lf 3288719403) (lf 6107619411) (lf 7986667575)) (node (node (lf 15944596496389) (lf 125357211287616) (lf 15944596496389) (lf 15944596496389)) (lf 1581237) (lf 14967070875) (lf 3522835)) (node (node (lf 51129505521685) (lf 139653278580836) (lf 51129505521685) (lf 51129505521685)) (lf 69823216705591) (lf 128108474179749) (lf 3457353)) (node (lf 29140078338053) (lf 99135754527527676485877828) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 1155085) (lf 13893009460) (lf 1155085) (lf 1155085)) (lf 35737416622125) (lf 103367511432038939215151174) (lf 2089087)) (node (node (lf 117108257235077) (lf 16913031292) (lf 117108257235077) (lf 117108257235077)) (lf 68723839311931) (lf 1826911) (lf 3490077)) (node (lf 4228112407) (lf 4362592317) (lf 131407277777095) (lf 3490133)) (node (lf 56628540137507) (lf 1679555) (lf 139104127590605) (lf 12483354682))) (node (node (node (lf 927837191354318982) (lf 13893025846) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686353) (lf 53332287332377) (lf 8389402689)) (node (node (lf 118208171548823) (lf 16107823216) (lf 118208171548823) (lf 118208171548823)) (lf 106115557187757) (lf 140202833862815) (lf 3244337)) (node (lf 35736342732817) (lf 46734412161093) (lf 136905372803303) (lf 3514795)) (node (lf 1351817) (lf 15906480325) (lf 132507192090799) (lf 17046683655))))) (node (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 1400875) (lf 647239) (lf 140203773485231)) (node (node (lf 5435957257) (lf 126456051843126) (lf 5435957257) (lf 5435957257)) (lf 3557187603) (lf 136903762043093) (lf 3195139)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 6510338141) (lf 3506485)) (node (lf 87046201075363972919820304) (lf 55531042021381) (lf 15638257865) (lf 3539301))) (node (node (node (lf 10000343173) (lf 102265050841116) (lf 10000343173) (lf 10000343173)) (lf 59926403964965) (lf 123709085556881) (lf 974931)) (node (node (lf 5570224147) (lf 16644522042) (lf 5570224147) (lf 5570224147)) (lf 11437260579116744491030) (lf 9150593986187843141784) (lf 3293449)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 9298010295745849426076) (lf 6913024035) (lf 3440961)) (node (lf 2617548835) (lf 98530627489893313900199942) (lf 1941613) (lf 3424627))) (node (node (node (lf 1122313) (lf 126455380754476) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 12544200349672429731908) (lf 2072795)) (node (node (lf 46732801155093) (lf 139650862661696) (lf 46732801155093) (lf 46732801155093)) (lf 2039961) (lf 53332555767885) (lf 3424537)) (node (node (lf 85837127663781805736230924) (lf 16644964464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691405471) (lf 127558718357668) (lf 3260747)) (node (lf 12148056227) (lf 128107668906183) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 999917878962077846) (lf 17114718399)) (node (node (lf 7822230218758660702340) (lf 125357748158536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723570860077) (lf 69825498701855) (lf 3162407)) (node (lf 14966595743) (lf 12953575585) (lf 130857387475110) (lf 3490135)) (node (lf 15503515811) (lf 1925339) (lf 8855504637150434525356) (lf 14227767303)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 58826892337187) (lf 1695943) (lf 9372022478413690945710)) (node (node (lf 9731940489) (lf 139650191573046) (lf 9731940489) (lf 9731940489)) (lf 1482805) (lf 136903762043081) (lf 3326211)) (node (node (lf 10330320810210796666888) (lf 125358553464916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557138589) (lf 106389051217826615441096736) (lf 3424567)) (node (lf 123708011454623) (lf 125907840344261) (lf 136904835899593) (lf 3457383))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (lf 103915460010125) (lf 132505178546321) (lf 679987)) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (lf 11437512784544503480342) (lf 6241869907) (lf 3162383)) (node (node (lf 102814874558611) (lf 16644833376) (lf 102814874558611) (lf 102814874558611)) (lf 35738356244511) (lf 59930162520101) (lf 3195205)) (node (lf 87650737709102135901454371) (lf 8486430125394151096454) (lf 59930565189677) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 139649520484396) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 14497259716) (lf 2089147)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 11584834534455804051482) (lf 53332555702301) (lf 3162395)) (node (node (lf 846764701413228692) (lf 17047683198) (lf 846764701413228692) (lf 846764701413228692)) (lf 140200686117039) (lf 57731273482279) (lf 3227987)) (node (lf 11611185285) (lf 8560226109437932765320) (lf 139104127639725) (lf 10200743943))) (node (node (node (lf 918828891648401540) (lf 139650057355316) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460909) (lf 122060220711062) (lf 8523849825)) (node (node (lf 30238650343447) (lf 138551887888456) (lf 30238650343447) (lf 30238650343447)) (lf 35738221912093) (lf 105784551419033653416149022) (lf 3195179)) (node (lf 1318945) (lf 565315) (lf 62129454243913) (lf 3211615)) (node (lf 127005875298467) (lf 7315529805) (lf 62129856929895) (lf 15301927012)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 96218878664867) (lf 62127843418185) (lf 111225344864161882050265136)) (node (node (lf 11879587985) (lf 12482895930) (lf 11879587985) (lf 11879587985)) (lf 1387137825643986964) (lf 136903762026697) (lf 3449251)) (node (node (lf 10330573015638421438472) (lf 138552693194836) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139101174472861) (lf 123709958062240) (lf 3359035)) (node (lf 123705863938193) (lf 125908377247941) (lf 16712081641) (lf 3441003))) (node (node (node (lf 73735) (lf 138548935098396) (lf 73735) (lf 73735)) (lf 8707709976289488486540) (lf 5839167571) (lf 8523800631)) (node (node (lf 29138736029715) (lf 116561118134336) (lf 29138736029715) (lf 29138736029715)) (lf 16711688375) (lf 6107586587) (lf 3293455)) (node (node (lf 1286173) (lf 131956697071716) (lf 1286173) (lf 1286173)) (lf 69823350956087) (lf 13134568224772871192612) (lf 3260743)) (node (lf 1351717) (lf 57729259986953) (lf 62129722662957) (lf 3375485))) (node (node (node (lf 13490069641) (lf 12080144436) (lf 13490069641) (lf 13490069641)) (lf 16040452263) (lf 118761551593620) (lf 1711436585126035516)) (node (node (lf 117110136283283) (lf 2031683) (lf 117110136283283) (lf 117110136283283)) (lf 35738222026805) (lf 68725718491165) (lf 3326235)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 108203214782563847118798886) (lf 3391829)) (node (lf 15369281669) (lf 876635) (lf 139104396091597) (lf 12080701492))) (node (node (node (lf 1433759) (lf 13087719478) (lf 1433759) (lf 1433759)) (lf 132503030833297) (lf 53332287348761) (lf 8523620417)) (node (node (lf 47832447049751) (lf 15033172047) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810925) (lf 123710025195679) (lf 3457325)) (node (lf 18143888220177) (lf 1614019) (lf 136904835916005) (lf 3342687)) (node (lf 1450151) (lf 7315496973) (lf 110621361578709332567638062) (lf 2031751)))) (node (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 1053944579064422562) (lf 101553901350691461298487312) (lf 1085498367919390896)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 103366241058964) (lf 136904298930329) (lf 3547567)) (node (node (lf 7969714099905612644488) (lf 126458199326806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905906333) (lf 6913040483) (lf 3277119)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 7449960491) (lf 3457393))) (node (node (node (lf 1122439) (lf 105564659515436) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 5839151123) (lf 16712016089)) (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (lf 1482905) (lf 53332555817045) (lf 3211543)) (node (node (lf 51129505521677) (lf 131956831289446) (lf 51129505521677) (lf 51129505521677)) (lf 69823216672815) (lf 130307497435301) (lf 3490121)) (node (lf 55528894341157) (lf 99135164195684672269221896) (lf 59930162339885) (lf 3506557))) (node (node (node (lf 24740152582149) (lf 116560312827956) (lf 24740152582149) (lf 24740152582149)) (lf 35737416605713) (lf 103367511432038939215151126) (lf 8523604031)) (node (node (lf 99516339626117) (lf 17047249022) (lf 99516339626117) (lf 99516339626117)) (lf 33539064504365) (lf 53332690034775) (lf 3522845)) (node (lf 6375596055) (lf 4362592289) (lf 130857454854342) (lf 3539285)) (node (lf 56628540203047) (lf 1794253) (lf 139104127590573) (lf 12885426183))) (node (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (lf 132504104607889) (lf 48933972287513) (lf 7584096321)) (node (node (lf 118209782145171) (lf 2031695) (lf 118209782145171) (lf 118209782145171)) (lf 106115557187741) (lf 140202699612375) (lf 3375413)) (node (lf 53328528777233) (lf 55530505183301) (lf 132506789404873) (lf 3375461)) (node (lf 1908901) (lf 13758931085) (lf 140203907735783) (lf 17046757502))))) (node (node (node (node (node (lf 1597573) (lf 102264782405656) (lf 1597573) (lf 1597573)) (lf 32438747504683) (lf 778319) (lf 140203773452463)) (node (node (lf 3288604689) (lf 131953610063926) (lf 3288604689) (lf 3288604689)) (lf 3959873587) (lf 123709622509769) (lf 3227907)) (node (node (lf 18143619768329) (lf 17047347326) (lf 18143619768329) (lf 18143619768329)) (lf 103916399599773) (lf 53332690051105) (lf 3522869)) (node (lf 106113677910173) (lf 97926090784102505085681668) (lf 136905372803301) (lf 3359079))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 59926672416781) (lf 132505178579089) (lf 974899)) (node (node (lf 5570256915) (lf 138550948364346) (lf 5570256915) (lf 5570256915)) (lf 11437512784544503578662) (lf 9150593986187708924056) (lf 3178765)) (node (node (lf 10404368998033204142098) (lf 125359358771296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564735) (lf 7181459491) (lf 3522881)) (node (lf 2885984291) (lf 98531217785703672605851654) (lf 62129722712165) (lf 3473779))) (node (node (node (lf 13745036271621) (lf 131952938975276) (lf 13745036271621) (lf 13745036271621)) (lf 7449600047) (lf 12544200349672429731860) (lf 2072763)) (node (node (lf 46731190509573) (lf 14227767363) (lf 46731190509573) (lf 46731190509573)) (lf 1116998272919437464) (lf 68725987057749) (lf 3473689)) (node (node (lf 103914654638229) (lf 138554572243056) (lf 103914654638229) (lf 103914654638229)) (lf 140200686117051) (lf 129757741613220) (lf 3293515)) (node (lf 15369281699) (lf 119311039013061) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 95118293049477) (lf 131953475846196) (lf 95118293049477) (lf 95118293049477)) (lf 12953460911) (lf 122060287959190) (lf 17114587327)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 35738221977645) (lf 69825364451415) (lf 3211559)) (node (lf 12819095707) (lf 12953559201) (lf 1908841) (lf 3539287)) (node (lf 12282355879) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 14362001415)))) (node (node (node (node (lf 1597587) (lf 10201194520) (lf 1597587) (lf 1597587)) (lf 58827831877675) (lf 1827023) (lf 1974385)) (node (node (lf 10805715085) (lf 105565599039546) (lf 10805715085) (lf 10805715085)) (lf 11363464594523139899412) (lf 123709622493385) (lf 3350935)) (node (node (lf 10330573015638421454868) (lf 126458065109076) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 139101174472885) (lf 123710025113761) (lf 3473719)) (node (lf 88521223381137) (lf 112713432342661) (lf 16712016101) (lf 3506535))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (lf 6936768500368374268044) (lf 132506252353681) (lf 1666396739890462770)) (node (node (lf 84672462880915) (lf 109964048269376) (lf 84672462880915) (lf 84672462880915)) (lf 104465886920854) (lf 6241869851) (lf 3211535)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956091) (lf 13134568226422340206660) (lf 3227973)) (node (lf 11476967587) (lf 8486466157489704943750) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 100067638165556) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819226795) (lf 14497259668) (lf 1925307)) (node (node (lf 117108257235091) (lf 15302418532) (lf 117108257235091) (lf 117108257235091)) (lf 105015911211163) (lf 68725987057693) (lf 3195163)) (node (node (lf 846764701413228684) (lf 139654889193596) (lf 846764701413228684) (lf 846764701413228684)) (lf 140200686117023) (lf 61029942616103) (lf 3277139)) (node (lf 15369347237) (lf 8560262142083443769480) (lf 139104396091621) (lf 10201653272))) (node (node (node (lf 253969) (lf 102266795671606) (lf 253969) (lf 253969)) (lf 11879686289) (lf 1777753) (lf 8523849793)) (node (node (lf 47830836387863) (lf 139651399532616) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311917) (lf 105785658228184424664121374) (lf 3244331)) (node (lf 18144022470681) (lf 581699) (lf 62129454227529) (lf 3244383)) (node (lf 8486322024707295297670) (lf 6241755205) (lf 69826572574823) (lf 16107044871)))) (node (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (lf 102816082665643) (lf 62128917192777) (lf 132507057660081)) (node (node (lf 14027071633) (lf 13893058618) (lf 14027071633) (lf 14027071633)) (lf 11363464594523139899412) (lf 136903762026649) (lf 3457285)) (node (node (lf 88520954929301) (lf 139652204838996) (lf 88520954929301) (lf 88520954929301)) (lf 103915996946589) (lf 123709957996704) (lf 3391803)) (node (lf 123708011454621) (lf 117111747289221) (lf 16175145161) (lf 3309933))) (node (node (node (lf 188423) (lf 139648446742556) (lf 188423) (lf 188423)) (lf 8707709976289488437388) (lf 6107603027) (lf 7986798679)) (node (node (lf 46730922074131) (lf 117660629778496) (lf 46730922074131) (lf 46730922074131)) (lf 1499289) (lf 12765570287955625000986) (lf 3326223)) (node (node (lf 18143888236557) (lf 16644866148) (lf 18143888236557) (lf 18143888236557)) (lf 34638576148527) (lf 13134568226422339960868) (lf 3375433)) (node (lf 29140078338083) (lf 57730333745221) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 13490135177) (lf 13087703092) (lf 13490135177) (lf 13490135177)) (lf 16040583343) (lf 1761367) (lf 16980484285)) (node (node (lf 86321931657349) (lf 2031811) (lf 86321931657349) (lf 86321931657349)) (lf 35738222026797) (lf 105180088500219139439820828) (lf 3391773)) (node (lf 2080595991) (lf 9371810785588751483038) (lf 108203214755541699262988326) (lf 3424597)) (node (lf 125905692565637) (lf 12175328519692063703106) (lf 139104396091565) (lf 12214255623))) (node (node (node (lf 1695903) (lf 109963377180726) (lf 1695903) (lf 1695903)) (lf 12953460881) (lf 48934106505241) (lf 8389533793)) (node (node (lf 84022336846697872777953286) (lf 15302516836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723570810909) (lf 140202833862871) (lf 3178801)) (node (lf 35736342732825) (lf 1630403) (lf 128108608659657) (lf 3440993)) (node (lf 1908903) (lf 14027432133) (lf 132507192090855) (lf 16912449543)))) (node (node (node (node (lf 4630683653) (lf 16644243480) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 123709085556937) (lf 1085498367650955440)) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 136903761928345) (lf 3383707)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 7084401006900703232156) (lf 7181475939) (lf 3350935)) (node (lf 7084274890716363292816) (lf 8412670172895966150788) (lf 7181459499) (lf 3482023))) (node (node (node (lf 1237127) (lf 13892943916) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 102157552558725185994768402) (lf 16712007896)) (node (node (lf 46731190542357) (lf 131954281152576) (lf 46731190542357) (lf 46731190542357)) (lf 2039989) (lf 68725718605909) (lf 3227927)) (node (node (lf 85835946946058649289785356) (lf 16644882534) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823216672799) (lf 129757943210180) (lf 3162443)) (node (lf 55528357404677) (lf 99135754527523827993837576) (lf 68726792233005) (lf 3359103))) (node (node (node (lf 24740957921293) (lf 117659824472116) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446957) (lf 103367511405016791359471638) (lf 69826438225983)) (node (node (lf 117108525670533) (lf 116561655005256) (lf 117108525670533) (lf 117108525670533)) (lf 33539064504349) (lf 69825498701915) (lf 3178785)) (node (lf 6375858207) (lf 4362477601) (lf 130857454854310) (lf 3359063)) (node (lf 10846928735012479320070) (lf 1925325) (lf 130307497500845) (lf 12886007872))) (node (node (node (lf 1140957193) (lf 117659958689846) (lf 1140957193) (lf 1140957193)) (lf 3691421747) (lf 53332287234073) (lf 1729451533659799616)) (node (node (lf 118209782210711) (lf 2031823) (lf 118209782210711) (lf 118209782210711)) (lf 139101174472891) (lf 9371954918371161129118) (lf 3391797)) (node (lf 35736342700049) (lf 55531042054213) (lf 16175145191) (lf 3391845)) (node (lf 1908913) (lf 15906480269) (lf 132507192058031) (lf 85772107743256))))))
set_option maxRecDepth 524288 in
private def p2486812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x253451a899712760a0414987030d321e0c52488370cb20c7442681bd146e18fc2b3861311de16042c98943129214742da85308c27213451b863f0ace06f414082930e0a1a6c3ad87030d321e0c1bf8613149e05b423c8845126128de0de828105261c1434d875b0e061a643c186ff0d221c8c36186fd0d3e1c542378a4b1262296453088ef146e112431482c5057214d4411888d03060ca44e6822305952986237849f091a208c4928183021e03c452fc2b9111929662378567149e0dfc2cc88ee949f14cc3148448949711bc52c4a498c82191c45488dd120e27d4436894d146a296c4cb893b118a0a0414987050d361d6c5248931149618fc52e88ef0c2605dc527461386fe159c14082930e061a643c186ff0d221c8c2c185950572250c4a4888d0a3a2734309852e94bb166431f4a498992295447785990c7e11bc2468a49088d295623c8a5494b71904161894c93ef136c2864845909a292c28d89f70c7e108c477894906fe16d44224a4b8c7a126452588ee94b3126424488ef124a295e1bf89b894ab0dfc22549978c822534436899714a70314527c2c51045265e3208997126223744838a4f106e25344fa8659062a23142c785410a7e07e41fb8621149b19f44a449978c8221b432388a90502265c1488a4d1299293e320886d0c8e22a414089970522293c4a64a51839e1502527c0c90e0a1a6c3ad8a4d126213242c7863f0a7e11bc1bc844a949b1c1434d875b148e23bc2c78a4b8c7e28dc23784890892292621a8924948f12642c6c58d0c7d265e320894d036a265a521c6470c8222a414088dd120e290c4fa4a458b221502521c5db0bc228d449d81ef109928de1bc837f146d29062bc8540947f03142244a3d863a196251dc3150cb128e613c8620946f14fc49d4a3585a60b7442685e10cb128ce32088dd120e284c4fa4a318bb61502517c3950a8d1d163b5868b87ae1a2c3a24a2d80d208da364c77b0d9128662bc8a18930b062c4c248458ace14bc29b851d037a160c4224a2b806e00e41554a29818a0a62513c7c10ebd289617a82908e3b1acc3cc871c9447059404a807a8aef0e442bb8544944307541cc8544943f13c42884a1d8bee157250dc4f108c528660e3854084d309a403d445181b6114250bc1e50ac528562cb862094270e2c226427d84fa09ac03d4a118846144239fc095049601ea341c6830e7e0f5a507c28105aa0a42506c2a9054e03cc0ee81db12d1282e3d9868493e719642e285d513e5282621a845c810b0efc04283ba940f031423e82930c5a1122502c967052126ce30082690c3d1d5e3dd828f8f5e1d5a023c63506760aa200cc047051e00644d949e7872214fa00cc047051e0124406801b003200744f3881e8e831d041eb4a03850e0ca416649e7857e279a36dc69b0db527a633d882093cf200c4f382eb05aa2084323880693cf16644f488030b32279c14c4a0185ae229a4e6c2d5139927fe45d85cf117d27f619d88c4938b165c4eb4343868627124e7c26300f50a3e15e80190036020404189ab058a21a415b888904fe279414786ff0d221c8c4e7836093cb0bac16a89e51295273e16282b7139e22224fdc5930c7d27e633d894a93ef107c28d49f58c8627ce32283e693e310a424d851a93df19c44a649ed869a0d3c03d49eb931211224f4c9d31025279e382869b0eb618fc237848d089210d440a49e58c8e22924f1c2e705d6212a4f0c6411295277e4c4829693bb175c18986588daf1ee436b49db891e10a44ea49d98b9e15024ebc2710bae18824eac5110a3605940cf49d3892a18fa4e8c4990c7d273e19a8329129a193445247358f321cd24e6c32906c1272e1d4846883c7078c10149c984fe0a524e3c9670a6527161a2807a93871e0c3cf8758938319dc4a541638492058c03d46dd8d3a1b7237ac79f0de926fe1c8854484cf099c03d477f8f721dfa4dec5d70cb126ee17b84cf028926e621a8448936f13dc23349b3936620224dac2f709a61952367c7b30d9d26ce161881e936326c41368271117d26c641e8279108d1bb63d986ec935f0afc40149ad88520f3a4d5c2c5058223024d4c4290a351e063d78780912322443ed8012934f09e430d49a584f2187a4d1c5750c7d2686087899f8e121f04360499d80e20f5c35787b30e81266e2c3863e9333124422747798ef61de23c5c7af0f151c4e34e8712932f163c2a04995823e0b323dfc7c10f7d264e2bc855e93230b14406470d8f5e1c32383c69d0e0d263e088898d8dfe262e3dc86c2931325cc3824987819e113a4c2c19900f51e863d0862e8d4301c402886ad0f621a8235bc0e105391a3e038868f0d6d260e17a81ef837a0a420d8c1b103dd26060c6819d00f525fe2d2865492f3161c4bc497d86f211224bdc2590c4125e62e9854092ef0a0432a829312eb25643dd49738d361d6a4b8c281052506be11b8235035e08723dbc7b90f6d25be21785168f0f1f043c3496d8e4225ae3e0870892d3000c03886850f661aba355c1450282018c09186ab0d13000c343c6890d0d259e38189658f3e1e0a4b1c42f0a21258613f82928e4f1a74393495f81ce0aa24aec7b90ea9256e00183d70d0e1eb43a149598d2a1c024abc42f04f6187a346c0030d1e1a324aac7b90dfd254e138861a8def01c413086ad0f621bda0c4c195031201ea4a8c3910899) (q (ReplayFast.packedGroup 6 0x9fc153479d801e1d923ccc63913e917d631d85f480271fc400947958fd61e723c6c7f90f311dee3e787948ee71fd43c647698fb21dea3b2c7df0ee51d063ea87688e3f1f443b244058fda1d021f3c7fd0e3d0dde3f183e68363010c1bb4041808206c21d7c40d075d0eae20683aa875b10341d643a7880a0e9a1d2c40507490e9e1b783a6874b0dbc1d243e78fc20f9a008c01107cd001e00383e6801f003c1f3401391a6004a3cec8cd00251e6646d80128f2b202c009478d91ae004a3bdc87500251dce45680128ed3215c00947659052004a3a0c8cf00251c7e46e801286ef0ddc00943db87b6004a1bac37500251b5638f86d487af1dcc1eb40718ee601c2352c7730d491cc63cc8730887f1eb421f46e98f5a1ba235fc7ad0d7d1cb63d987408d0b1ecc34247298f661cb2354c7b30d511ab63d886ac8dcb1ec437246cd8f621b32054c72901511aee3d786ba80471ebc01146b98f721ae238bc7b90e2d022e3bd808a8ea31dec3b2473d8ef61cf234bc79f0d2d1d3e3cf879c8e9b1e7c3c6473b8f3e1cea25bc7c1096d06b63e081ac8c5f1e9c31747478f5218ba371c7ab0c5d1aee3d2862e8d731e8c31745a18f2a168225bc769096d10fe3a6843e8d6b1d4421f46b18e9e10fa1ebc74707ad06b637181ac81531aec054408b8d72022a038c6b500e11ab635680708d271ac403840238d26008a34bc697004527d61bd8a3293e718dc50648ef806e23ba39fc37313e91af61ba89f28d4300d435045f588e61af21a5c5790695011e143804683bf00e40ef40f7806e03da0f0c03903c110fe1b8843e89df10242fa438986da0e22276c40709d9107620384ee870f0db41c34051806a0142027c035009d0e9e01d83a6874b00ec1d244038806107207cc03701f110ce208873e8737103c511405986ea0e6a01ec03d00b110c62058432849b102c2184101807e0402081c03f020506c612681b08c13104430444ff881e13fa1cec3750739182e208860a8a03103c28043af86ee0eba1d5c37707551836208860c875b0ddc1d64aa389ee1452505c3a90ab91af621a80f108b91ace35980708007000c50586bc8d0b1a14001471b8e521c6a550c2cd153f1bf438ac7c10e29058e04a8162939f09bc4e74a9d8c5614c254dc4f7153310a424385108f431f043d0426584ea099403d4a9784de01ea54ac0cb1527049c343c0030d0e1b42548c75705252a3e2e98548951b162c3104a8b89d6139c4ce4a8980e21ab43d886de950f174c1a54a8581f613e4232471d83b20a9a235c3a908d50d061a0871d00e11ace3cc86b2950706d41014a818bb218721cfc375073d29fe17d834706d529f62be85fd0c3d29ee0b6836a8a8713dc24384668697073c2a14349886a111a13bc34b069201ea133c27704cd0d4e1a8835300f529e62c58a778b86150253ac4110816187a539c43508bd29c60f486070abd29be2c4853e94db07542a04a6b838608641174a6985020b8414b44dd8876137422d418f80ca063c0a946818f621a04001472f8f5a1cba533c0f1022129962fe855c94c709fc05e8a5a94c30a4c4c4844694bf0bac46247498e920f5a52dc293131a043252cc47b018a294a180c3010539294e08a8a4b931a0a4a524c28105aa0a4a521c27f055528d621a847106fe11244e1852e946715b41c089f50aae154c0ed85ed12b527d6291852512b5262e263844692db0ca4143836112da1c224b8c27f144923be07680e912d11e0e1708970893f0dfc24f47578c5a111a3aac6550eae111a384c0f10c760aa2365c3a30aad1b163d786c48d3f190434f893104be245c365899912991b2e32088dd120e097c48b87830cb21c2434f89310eaa27d43fe86450d9628cc2268169072e0fdc0a380e30a2202ac0b2850108d20eb44a688458b0618fa365c6410d3e24c412f86cb122d1e0e32088dd120e27d434f893104be1e0c48b47098c821a7c498890711ba097c48b89f50e1219643c1c3fb089a1b2e248894c8d3b1a7436547098c821a7c498825f122e253414d89988d3f19044a6869f0b2a2524161867d11891abe35780708e03263408a469f8c82253412f89170c7e1214492846f0eaa208c380890711ba27d432388a905720afc161888d10da2314143832901e218ec15487090d3e1b04390810f139a02c433e825908a625241fd83f70c411d7e1d1875b8a3a154a3aac641058a25323a1c967052d1c060b68641120e237412f891713ea253416282c3104623140c18931092205a628d83f7089904ce0b481328b03160431f425f8c821a6c12f46ff87f21962379c5730a811a6e15f894c8d331d0c1eb46918b4a1962309c98b0ea9127e28e852e84bf19044a6886d11ba241c4fa86130b4a17542ed85e11486252449d884d0dfa1bfc3818705037a1a7c34886990d361d7c36187830eb6097c462869511de1bcc31f846f091a126424f82b5124a24c4411888d086a18ec06280f1088e1174283c507021d1bce2b38581108a14c234ac37f0ade14da12fc64110da184c52187010d2a1bcc37f86910e461bf434f871511ba241c4fa85db1276178442681bd0baa25241ff86570b4a191c454894d146a0a0412f822b14920b341b0811f026e05b40a7883694930ca452f4a378192265e2648a54908b14744a146138c8221b44a68a530c82296c46286471152237448389f510da) (ReplayFast.packedGroup 6 0x18e43b387630e261d34155862b0aad2cf61558b3b8c5a117a59cc485166f05ac2274b358c7203c41d18a72966702dc06186849663036422a48d38a5e234c1dd4b2f8cf62272451c67911452cb605e81770e031c0414c4b2b892a27ea4c5c6af0d261a143d380b5052503de21a80c51315027e04f80f68eb715a431885ef0eb5274631985ef0ebd164e2c989d0962b2c542304b1d857e2c324d0c9a10f4505ae234846302d602ac080489191222c7429f4b29886a116a2d9c3bb0aa61e1c39b45a78b4e16ca593c6290aa52c962cc83ac812b0b0c4478095113a19d434f4b238b0e14fc1fb8b218c421864125860c963f164c4144b1d80620162525ca4b021d2c6e13f80c50a0e215a587c4950b01270e242863e91430aac4cf8110913f10d4223845b12ba1d8210ec7510e090256161821d012a2264449c4910c7d20964b98710900f03143d547e39386111210ec21d1132025604a888f112e191412f86430fc6175433988a28a7706f414c421d8c7a025444b86450c8611341fd87e2812b225c32c853b113212443228643089e113431f87e305360e5c1fe83f702d2046c0a389d501c60c7c0398095001a08740fe82328a7714ec44f888f1126201c44d88a10fb6152c2ca859911460eb457b86731151201e32c8825100d14060b285009143160c4504893913e196458789d111252c4e0bb84470c27184c0874b0f95ca226c412c8251621235e3d086fc904b11c41bf843511ae209405f817713721d7434e810f01e20ae443748d785a60c6c18e8851107606f446b48078b32224a29dc88f16260b4c29d88990b1e150457281d31136214412f863f0c66127415c880710de2bf607880c515f914ee2488b0f089a14ec31f48d791ae28a258cc45d115a043a587c8970c8a190c5878a2f0fc52c5e0bc810e8d7b173c35e853e962b1d443c74b138c8a2c3c32c4b11858a201a587c8970b92176c3f149d98b162762585c47b16152c3617582db10a12c2e13f80c513162c264c48292960f060c52c4b058182105c08a86c312aa257414a8021147d2c0e0e08294882f006c00e841696031c2456c85f495f718d40648afe84d309ec13446118c7e15ec2c983ac856b159c3fc80bf056a16544a385990b06163c4768941075a24e4308892315ee2bec4a74969809625a257fc2e915fb0cd43d54afb858619cc4614af984fe0cd41544af78912281e27b84628c230dfc28e847d0c6e0e8c51a89b90ea61d643c3873b0aa618441dd477792aa2574503441793d60a5215ac417111624bc2ca89470cfa0ad44614417882e163c49c4417817e24bc0bc84c90c7a11ec3fc85950b32160c4a388ed075a105c52a875d051e1a743bb810f0a1a039c07884db08ca248a57ac16102012bce21483d095e31d343874aef889a113c017839c95db108c28d4aeb887610f44ad44e988be118421e86890d3213a43494ae981de03ac4b44a8184ea109c5404ae784e60c441b54ae5891218fa571c44915c3184c0884adf8a5e18a42224add859a028c56dc2cb059a166c09386d50e912b663a8871095af03f44e549b988e626e21a4c47306912b56090816f02812b4e23d898a95a30ce419b8692959f10e42244acd8a3e14ba55fc28701da2afa3cbc6990a421a223a2c2db05c2214a2e0c5c107ae1e5a367c6cf024d135e3a284d69597055c1664ac9806a2aac4ce4ac7809a0452562c17f0d252b0e27b85169583090c1554abf86720aa2408c9030022001c007878c8fd719143218811000e1faa55cc6430c8a1732202cab908092af62e685d5117d2aee21185169573173c2ed88f791f60044003800f0025101649a88f70baa00440038404956f219c2e78862956b10a428b40dd81ba20f2559c28110ad1fae40886430c8a1faa558caa7088e1dac26c43f187e2112a557c72d0ed7111c1f7844889b31a2c3b584d8955b1a1437344b7886e04942608aa7096d2aae1b8836d08912aa60b9815d021d2a9e21b84ab088d2a960628a48951310d421c800301f129be544818494670dc41b987a08b6716cc34c40e5815a0392511c5a70a3e14c2506c437097a111a4fac38d14dd237647f86590b8a175432287e091b718cc49045cd9166173238fc0070e3d235e3828973147d00d601b8035022113fe27f846891a71dfc39c48cf81ce0442466c18302ee20ba3b4c87b0022001c0078768915b289c36044ff81fe13fc23148918aea150243ac55d0ac60954305480b86fe14ca262c4bd098a1d22283c0f1086a11ec37e8705144e1b244b985f50a0e111a3f1c0070fc51f8600387e08fdb1ea414a44e591fe202c3f644df89be13944ce41ad841614940d6479d89122a8a202c00f08091d0621c84468bc3216c32c85c50baa1914008800f000e1d022e6c011001e001c3b240dd8c8a19642f085cd1166202c008879c81a30374068877290af03141494829891a18fa363c73b0d8d202e32c86430c8a178400347f1841e256a3f6c6590c8619142f087e08fd70044007877a8fc7004400788908e3f0044007871e8fc3004400787728fb3081c4b447d58702112a3e8c7110ea2117a3e0c5450a820fec02c47b98af618fa045c05f0832022a3d9c635054d1ec646588f50fd225a23d7c42f0c411a3e34787748f5b193c00847ab84fe1e8c14987a992aa1c2a3d3c283050a1a223d2c3fb08a51e8e13f82a88f3f))) (q (ReplayFast.packedGroup 6 0x24fc4758483097220fc22648b38906254244bc6430c8a1f8243dc58715c9216e5aa8b47005e0fec0b480e3028e196241fc3a90716286c3d9c6430fc11afe4a5892f0912248a2a7c6731556251a27fc47d11d512e649f8921111223ac1d48463097213fa07cc6bf01f111663238894881b24fc2ca893c80ef23fc2068077058619cc459440d881a240c3208906882302d4060868c881b23fc2068bb4881f03c4403440d8cf201da205c3a308b501de47f807711f6102c20885950c310f8e0e989d887c30c2c32c43d983960c021aac1cd17390b5e1438ba880ef23ec03b8271176d01de03b88fb03ee102c20881f50c3d01e613f83350f6501de41f88fb05ae240c1f183d90bd229d447f88b300f201dc2078411177e0ae41aa866f17750b5e47d8ab111f20f841f184050c8e28145e0887b1166225c194828705ae16943208907081a216c15f88fe881b18e428e840d081e06f442886fd0e0625ac3df87a112ca1e7c15485310a9e039c330846d08b223ca5dec17712d9281655888f90b4a102c20889a50ace225c5de851d050206f416e8a050a612f0615c88fe977f2efc4594a758b1609e453a4bbf8cde19344834ab18afe2ac25dec2bb10b52eee3348906976f2edc47f4bb98e2e1c2a5dbc40b0822165430f4bb5858622ca5d9c1c7038617925d8c59910512eb6173827f17572de40de8a0494d70ae444549cf893212241d542ad82b6043a10cc219129219bc45f42a5855a189c152498d931a043a3d6c63310bd086633c866b1189027e062881e8007032c05c8003013d059e10c8651060e059c3d682d100d204ac00589cf14d52a5e11a822f0b4a06d42984a2f926e25142d8894a839307242ef8a2e82cf002c5d58bad02c609245d88167152d2ec6183814e975f09fc3844bab8ca22eaa5d6c651060e29ac5d5c0690f592ea619d87b28e83031422340b7816e1d025d3c61f07f2186a5d2c3ad08d92a8617281bd15412e8e098814e9743131c2254b9f84f20daa5cec067046d2e6e038879a97330bd42dd81bd14d329a45cbc9750ca924ee49d83351105267e4cf82a8972b0ca45c9c64d11292be631a8af8972309744774b8f858a20825c6c13102a12aae2ca863e8f332aac3cc4b13817e2c4a591c5d116451066026841882fb0dc40be4ab1881a10442b04799880e2ac21b6c36d0f31209623a8824883311fc20c437d86da0df256fc47715bd2ba601b8ae8882f032c20b4a8b880e2a2a57fc63515fd137e20384de964f18dc5934b2d8ae6226a340c36d0d012bae1748b2c95130dc4575417d806e2a22045c17d01152d262bc8b4893a315a44e84b3588e22cd2516c5d9145903de23d80f68c23010c30841ad851206b224fc56b093d27d62e889f49623173c58847e191fe1f82408c64f10210ebe02183ae875b010c1d647ed84fe03143f682aa8dc71c2438986e29627134c58946c78d122b4220cc41903020f043638112971702f45254b898b5a13ba5c3c2d506521eaa58bc0f108ea2c5a1c1c383038214ca525c47714952e1628e856b0a612e0e2b683a3164f289c3c38b2708bd2e0606f877296ff03145bec37f08910f1623683c508cd2dee2c8853e912315e42b148758aba21d41ef85a311210eae02183aa96f306f42da8b5e96ef07942af480b8ad614744054b75860e04b40a846cb8ad614743654b7196e2204a1bec37d0706256a5b9c67510e12dc62488675102d2dbe33788208f0315ac3c04b6d8cf624aa5b5c6770cf222e25b4c45f0e8f1d443a345a18bda083c2d04b15886a134c05f87548e8716d40de874316bd2b7e31c83a301e22c542a947818caa1eec147878115bd2d9e17a81bd052d2d960db868896c719b445c4b618cda23125afc51d0ad214c25aec67111712d6e23d847312312d6635986d3024e0b32452c305061e229419788c096af0304025811484231a64108869296ab12042274a9d953a0a5a013c027073d2d4e269834896a319ec5a7c67d128d2d3606480bd10252d2e17b82e911852d260ea81c70362158a415c0bd05251c7e415871e968f12045774aa185022a8451245c991fe17242ed87e0968b23fc2ea85c50fc12046323865110212d0e17182cc9353123c4d44b41862e1ada597c4490c5214ba3cbc51f0f2d1a1e259868702511a06340872b070d1556227844d01620de44e38298847f1ba4349423d847e08f42aa4b1d83721a22588c5730a7d29462fb855e945b09c451648a9864e29ea451c4290c3d226e2e98a50913315cc5324895812a22923edc5970c3d025604a88a716861f6a428c27f05211f6e04a88a70fb62c745a047db91522d0404a88a70cf6227444c88a316220ae443787db112a2c9444d863b01e211cc21a82bf10a209fc062880710ae105c19883330dfa1c1451386c912e629cc0878a3f02fe0ecc35048a3812a229c3ed82c3111e228c597889b0cde22a4592c48915ee18fc2c18b24965f228c04a88a70586223c58e8b11057221bc15f8851131e2262451c095114e0b0c597888e9133228c44c498f88e603c413f80c5131e215a451c49111452d0e3378b418586223a451c095114e18fc16185951146223a59fc76d0839075e13985d30a7e150431081d707ee0162412c0f104fe03dc41282aa95e325ac3c382ab0aae039c1d084688ec718e4078847707461d8c22f862d0c520aac57885568ec7) (q (ReplayFast.packedGroup 6 0x118c5f083a911d6258c1598623106602f414981010afe17f44ab89ed0cd1040649b8945145e15bc08046238902065c551410189ee120423386230e062594297837908aa2a8c055818d0201258e324864b1791228e0d080fd091a2f344a68be309ee2794312862711822f4449b82671296228c48988570e0a25cc5bf867911d62a644a248a39146099c2468bcd127e18e444488c10fea068407e894d17c613dc240846717ea03fc300896300f5228e246826712962f4449b8bcd127e18e444488c10fea068407e894d17c613dc4f286250c4e228c48988570e0a25cc5bf867911d625142cb8bd29147099c2468bcd127e18e444488c10fea068407e894d17c613dc22084811752119c07f8bf504d2165c4514bf5891a2fbc4a54bd1891a2f343fa81a101fa25345f184f704ce252c5fa8bf7122603145fc89450bf2180454c88eb08fa2f0441981890a2e108c5e84bf9891a23041338bf297ef2f8c220848112a22ea25fac48d04ce252c5e6893f0c72222446087f5034203f44a68be309ee19e44a2858b17a719a44ab8352979b12345e68bd2940f121c5034bf38cf2252a5f8c5fd0afe157a2b0c57f0bfa15825e6cbcd04ce1234460848d129612345f881eb0cf22f2c4a24bf18afe2fbe33c89449703034c5c049e5891a27944604bed84be244a3a2c28d0e892fae45a82eb12292fa615988c097cf0fec32c4bd3851a04141634a7f85c20bd444a884904da29fa0d0c48d17a606845f2c93f0c722f625f1c9210c6e24fa5e9c1a1179a1234496848d0c822f8c13c857f0bfa2e9c5e94be3891a2f7c4a54be185c22e4a5efc67712892f762468bdb924218ec5ecc2b311112f5e4b3853497ab0fbc1dd41a1891a2304496867b03412f4e3248bd18c961f825e7c64b13c32efc2a241a1891a27845e6408f829a05440b0808f03412f3624680fd12992f262408bc7977e11325e1c8cf08d92f063128627178114662438518940f0ea45034bc189a60bdc5304795801e001c0088794977f0e641ca8bbb86ee2ede007801106e92ed605580e29753244c49f83ad0c6e2dce49084f70902118a5a7c57d14c92af645f85c515792b4e33c8b6c95632d444974907921218ec43e48ff92e62dfa31ec90b16fe249a246c6250c4e241c55882b916e6031442b870512e623fc569848d0c7a0ae45b98625018a189c48388570e0a25cc47f8ad3091a0b0c558863f08de28fc1bc8b4f15ca22e444088e30c722dfc49489270a8a07cc2af85fd0cf224aa47fc627120e2dcc42b870512e60ae4558862511fe12345d4863d8c7a163c2c18bc7075a2dfc5db863911cd2ea615c88ff091a189c4838b7310ae1c144b98ab10c4a18fc2378a3f06f22d3c22b86410d7d2d3e31283ab17862ed45bf8bbf178222440f98544891b1664246863e91ff189c4838b7310ae1c144b982c305722ac431288ff169e18f42c7858317762f1c5bf867d115d2d3e15c8ab1169e19045e44b4f95620b0c5a7864111852d3e15c89071562189c5b988570c4a1c144b9847b11fe28fc1bc8b4f0c8224e45bf88ec969f15140f9855f0bfa19045a748ff8b3220a447f4b7385860ae45b9887d116a2ea431d858312122b944858bcd0cf624525e6c64115612e76494863911011236246849917392f2e2fe855e9793250431c888a975321f431c890e96ff11f45bf4b73820a2ea415c82c310e218e431d88b7090a2dca5e3c9330c72220a5e2cbb5177d2ea65588105178a0ae433d8ba8978b2ac408282b9175219f45dd848511ff190447f4bc390ee18ec4704bc1910618ec48d4bb58c722ed25dfc8850c7624725ddc63f1556160c443863912792ea65d4863f0b0616641d68bb70c7218ec5b94bb7910222145038bb58c6e21fa5d4c48509222e7648c863b11012dce31f85830b320eb459b891c956303f455889310572223431c863b128624945a4c58315c92ac648380fd0c4a099c4a782b9111a18e431d8b0b1286249448b8a758b06270a133c0fd0d3d01de03b826682cf01dc0b346bd80ee1af2134c07704d1001e03b8006801f01dc007401180ee004213bc07704ed058e03b816286a701dc1a949ed80ee27b2132c07704c909f603b827c930b01dc4c2498180ee26021a1c077068501ee03b807a831301dc0c449078586241c52fc28d0c8219343a2c89505aa1d144614a0592820bac45e4907858603f4462863105aa116247fc88b0c76248a42dc9e311860bd441e483f969620d417588268c63297c4a744e58cd62512241c66d12950d5e33a892c81fb20fc07e894b0c6a2224159866f1181095e337894a8493139442440fd81fa20fc318893f0c66248431a8889049223ac23e8625056623043238895154a1c144b98a3f16fe0de449b85790a7e19142e4424983d616141d4856281fb20fc3198921122623fc24088f90cb618c431a865309060ec4444893f020a0a3431382b31182241c4a289e50c8e0a4c44a86fd065e1c54165820511ba1204323857f120611345aa81eb10b603f40698467055e0c7c27c83570bae095c124861a90b712043b9885b169206ca483c83f0c6a22241598673118123fe41f892d0c6a23fc4444903889a00bc22748ff856623ee33a88c091f302c4227483f8c6a0ae441f863310fe122444082c316e523ce337888a907f18d415c8631108a221225cc47b08fa238a241c94b1242) (ReplayFast.packedGroup 6 0x2bee339881c8f331e6433789388f3302bc5f182c50a0619bc41086bf086a11cc60180c50572222c19a827f01e21c2458086e315f61c2c28f879898070afc4354c0190ee2bf447046df824e1b3436f479992ba1e625ffc27f10ad2ff62388a568e3f190c322871e97f7283c34840d781ae268a5fcc2d50d211afe28186bf15552c8e1ef8b22958b05cc5624bf7859606a40f040d7939e035a010c0210f4d2fd6327800e97db187c31085c50c192f96339894497c719bc3398946844b0dfc28e871704491f0e1bf851d0f8e1f0c38d82258efe0b2c24f82250a6526b649f83b10ace15ac2b68937128a173c3f58a6d00b20f7c2118b208fd7162c2e7853e8817165c4d6402f886a11c42054025804a00bc57940af8cb60d6422087ea811f04b404780ae97bb0a1c44a4bd1805601625c8c849172220ca5e0c5d30c412e460b380d096bb165c30c4a0d8b1624da3f5c357057e1faa4ffca73115a04423f5c4bd0cea218231ec7eb0baa196225ec63d11722f0425e863d11820ae443888fb86761416323888e897b2c2431e88b9101222d423d87dd115622c428288fb117e283455e89ff099212f4323888f05022acc37e870512d61c5436482cb059a069c15c8871100e2c6c15380e9157e22dc1208127163e2d6436888af03022d5c34449ff957a22fc0da847b018a165415c88711636258445b8705163e25cc457844b06fe0de445d89ff0a91283631e88c091f718f45ae459d857221c2282c63d116a2c2440488b908f6031445588b111f619c455e8a290dfa1c1438a87bf0d9225cc5068b910a161324282810f0c8e223c14082cb059a19842ce815701462f725c8cb0910122af4514870512e622fc45c847b018a112c1a48379116e2c7c457837f117627fc2ca853e957b0b4c44ec645157a196231ec63d0cea19bc49747ad83b21b4e02282028c7b2f8c184c357161219d440b88cb0fd218f4169867312561b4c4b183090bae20bc466889d154a0cbc14086fd0e0a25644b587150f7e1b2439282cb059a0d840908125024609642ca82b90c3622042f5840f054e198448c81a909da20a43b7863f11c61a242378b568da719cc14688430da6191c18f46d392560b4c40b87e9119623d409a830b0f5a22742c38aa5065e0a0437e870512b225ac38a86c912e61c9416582cd0416081c15c8881100e103c55f891910522f44471846f172205fc47786b307021b4c35e8a3e972327345ab8b908d7b10dc21c81268c7b2c2433a83570ce624ac31e89bd108518f635e892b102e18f419786918c8e025231ecadd018a249c0de82990e06259438289730b2a0ae4440840f123220a4471863d06fe18a434885348f5b24ac09a8647113a0cbc40b8add018a249c0de82990e06259438289730dfa1c541408927037a232c47a859505722204403840f123220a4471863d06fe18a421b85350b7a1eb256ec2e905ce2b744174be38cea242a5e4c675125d0fce1428bc887df0fbc1f94bd38cf6253a584c2c517a52b3e05c8b09159d2f864e38850942f160c50b4bd3929a0b145e9892c8d6b1a3435a4bdd824e1b542624bd3858a23ea0d2c1a503c127ae065838513d62f4a5edc0cb070a2f4c4c4844a979302e45e44bd381962c0a567c0b9159d2a0e12c8a8295870c2c5614bd1933624aa2f2c3fb0bc920ee42582db107503ee07d8464979b21943dc8866979310e453046bd9256161c35e4bc18cda230a5d4c0c912c100e601b803905492c36015839c95bb258c42143f387e614da561c131029928265048ac2959729b402c853e958711841d188de9523165c5484aa381b61dca4f1c28113c52a4621683ce94ff0c741184a118ce624aa009c67100250746339891e838b07140e887648fc714741bf87e30a65278e46b8a0e92c70c744de47e792aa2574548417182e205ec349403b806e00ec53987e69073278c43582ef107121d6586874510d5035e2ba8874819b033406b878c91b7283c44a48a3838a07443b947ad95962b72313c8db12990efe07e87ad10d9013e1df8085009d1146003801112c510961cc845081fb189c21280fd0c67207c1ac89aa8c4f0b0c212448d929218cc48f44258c4e03f440f8425111218ec490848d0916228c496448d8c4e1094444863b124223042468a7f125a19044a58bef09ee192c3248a110fc129fe31388a39182228c4fc49538afe254a503c8490bb2171c3f049ed8cf623022e1c5d10b861f824f2c1d5038e1dca4c0c5df0b961f82313c42501fa189c16288050c72206a313c0fd0c4e26ac4044627884a123416286270b0603f432088210cf62b9440b4963801e1dea451c6410919189e07e82c5100a18ec40a46258cf624b204cc0990c3507b60f685628c470c9c2f584db0cd11236212848d129a18d4444448d81fa0b1424646038cf2221a246c8230c6a2012212c0fd0572099e15b881e834319e440e41018b0616641d640fd914612345f288a3034203f4246894d0c4a189c0808913018a2f6c50388eb08fa099c49b8b7f0eba1c1c42b8bed129629fc5e081971065099e24681011226068407e894d11462f6c27b8a0711d611f43fa86250c4e15e4538898104ce252c53f88570e0a25cc51f837915861094301864b0fc20fe429f44258fea19a4324864b13da10943f041019146068407e848d129a1fd4082862717ba190427b84811296)))) (q (q (ReplayFast.packedGroup 6 0x244c3398945073e226c012893f0afe24dc3fa88eb056e22242f981bd1092175c4eb8953085e108c2fb85ff00f61f844c284f50cb2145418e848b1066248406485b28be705c440f802310d203f432d83591612244c3398945004a0adc4448335073e226c49f857f0fea200c37e896b0f7e18440ec85f30abe17ac2ff8661130a136c28a45f3804605c44348913103e196c1ac8b090ce6251401282b711120cd41cf889b10061bf44b5861103b224fc2bf848b0756158a1cfc17104ad04763fa85ff130a146a012c171126e19cc4a2802310d2196c1ac881f16121fd42a5851d0cde252c1338889113623942f980570b2e10a457989d706f221240de88510dfa1c0c4b5896515f214d407385a50c322c841ef85fb073e2614012811c8be7196c0b8802310d2207c4898673128a152c28e88e506b22c2444d87f511d60eb44d6837f11062f8449081bd0be6212413485d70f661bf44b080c9147a20ca3d9c1710ce625142eb802310d203f432d8359103e2c2419a896b0f7e2be4073846509b6198423284f10bd6187421187b291cb0d64584889b1226126c24588eb124226b4441489b85aa0b9c1748895109220cc2eb83e091070dfc5f085b3037a032442489631065099e0b882669007283c14c889501620324419819107c22b0c5a246e98c9e19445e34171858a05c20dfc66f122905ee2c7863e82e3008c0b8863f0b2a2bea0b8c80301fa01e45b84023857e008a09bc6731221031e158888880470af440f4019850e0b2c16682070416083c0918121024a00641b0817b02e204dc4ce86e90d1216f442a81bf04561bd43874019850e0b2c10582070e421c944b588550dce1bac3428071018e01840df83850032008a43ac5b90a5d218e33d891887b321245c883d890b3267c06b4855850e2fdc16b47e381920ba44b045a98ad61f8a2d0c5a90b4108962b58224807300e44f94825839e25e2371c63b0dc5203607e89e28c6f18dc504479786e61e5a403c6371705201607e89a08fdb18ec41247ab81fa1eaa142c285159d103e31d840e85b30b645de454f8cde153a3e9c0fd170d1f0607e87ec8f470b84534479f81fa201a3ccc30b174500be31b802e8e3b015454846cb8c6e1b2a31ec4891555184e07e87a28c2303f43cf45f389162a122f0c35910e914864e7861089cf0ff458641f981720a1414941d1807e03fc03d40d782ee02fc0874079815e11040e8858f0bc2035c307887b05720afc03c89d90b9e1fac0ea84e718120ec402c842303f21882273c865179a273c0f9889080f3148405781d101ae0afc15c887b0b1e139c2f9889b1346164c41c89cf180222440ec81f30a8a0de43bb870b00f223ca2f9c4e70a4202bc06b81d1057221ec2f08359123a22145028afc8a4302bc0e880d7058a178440d89a3139e22440f989d916dd035e2f081d10b1e02bc32d844117c62b9416282b90a4217cc5fc8c090762035c30945f3857e21642f988648a43148440d85f38762035a2f0c1d1015e196c220854b0bc221ec1d7863d13b21fac0ea85f28c7b02bc0e885e110f60b1431e8b6f0d221c74337859311d91c7613f83350cde248c3848ad916691a4615c88f28bc318f40e8858f015e2f8c57285e08c7b152c0e8858f0a5202bc32d8441180e183c43d83af057e139c55b89d90fd629b42f9cb2300b212640fd840a89cf0afc337886a877715043e085df0b96001a0e8c0af0f3207441dd89330ce624d41628595057220645728883123603c42c98c0b11c90eee0e880af0f32196c2c182bf15ca218c16282b912362fe440c88831276103a0e8c0af0f32139c5fc81d10b2a0ae457283bb18120ec41bf83ab0be603143bb870b0c7a0cd413f85b3054e24740ec85628c7b031423e887f14ae1d743838aa50d2117ce057859515ca0ae460483b107560b145fc8c051036215419a827f0b6603243ff863d063a20040de8bfb0dfa25ac38e85628b6711c44b0898914ad0eee057879903a2165457282b9058a139c5fc83bb0b26300440643bb8a3a15ac1bf85b308fa03143bb870b0f121d8439c803b07760cd413f8b35100e2f841538acf11e223240e081b903ba1a244778ac507db013452943bb80760dfc2b5851d10e621fc1d18a35005e154c04283bb0be217cc1f68a8a8b670dfc2b5851d100a20545f083a308e206f440085d704e2275c30d84130bd616ca0e8c4e70f3202bc3e981d10572302457285990b06239a604c0af058a14845fc8c0109321604309c91d15fa2212290c81b181e20320e8c0af17f20ae429081d109122b9408085830c262212602c2c51009215648e88150b06127431f47d3815e1e6427387d30bc22b942cc8c048bc30ae42908bf903a3074457e85e08fa7152c057879909ce2fe41d8837f075a14843bb87610572178459a81d10912184e1bf87770e162be407384688bc319cc4434521858a2bea273c0af0f32303442c8c07058a165415c8ae5057e200c42a87d3109e217c23e833501e210d430985e10c8e0b4c04a8287008e3024580870b0a42139c275871712ba0b3452b80a101862a4a309c47d02ee02fc3098a5690b30afc42c8865181f12642c04c0d815e1e644d78c07181a0afc2c98858981b02bc603859515ca0ae415f884f10be03c4605cb350ece1c4c023869098130a1c3714c078ce60afc4334c058ce623a24d7c2c5135d) (q (ReplayFast.packedGroup 6 0x1c0437e8705008a289c4b98b29147e0e841bc8597079908b64348937037a092a0f6c3e10ca22d12013c3a915ae15f40f683c9079e1dcc1c78026833f02f44b041498c861914481844d07162eea09bc019176204dc00c82bf029205f624a8a5c8293196c1ac83bf097a196c2a7414790c219ec4354137803201e624c8a5c80e710a438e89d4803301e406d8019026d00c646e8944803301e41ab81490062036c240893b006205245aa80b10902113403c801910d21e5444a8281065e0b4c01280fd020a0d645a3867307ee2514149851115da1bf426d84f9028e067c3df8661063e17ac540403185a6009403c801910d203f447588fd0fe6036c32d8359122612f4339847d018a25143ca8895065e0a0455286fd0e0a1c0c4ac871512e6259439282cd059600c4424831d106605dc0908a5306c2013411d86f680632254281886912260314475847d11fa2354329821f041e0c7c09a8073126e1fac4ec8379006228fc2258059086e0fa426c4073818a11f40de837f16fe112c31484370a6a16f426c401980f20d5c03c8019026e036a00cc0db00f219cc4a283e301b6052400c84810535006603c802511d6036c4528305112a0c64424831b106624dc339894505a623f43f988d5020a0d64489801900e618d40634019817e0dfc23e817706c21c8439187250e2a2574362844901ae0454316804b059a089416581210032082c0be4073926e244c12c8305112a0c64424831b114a0b4c32d86430c8a195c3f084230c4218742b3857f0bd624fc306807300ea067c28b84db0cc20ac43e182871111052603c80db0cea24b409b807901b60b540a488490bba19cc4a2875f0c8619143f08bbf0846151c116840082931adc3ca80db05aa01e401281050cb60d6410f831f0ce625142e786430c8a1f84211814909461444280851a82932efc200814908a51d7e03c86b710d21e5444a82d511d60094490847701b6244c3398435154a03144a287050fd625cc4be42d580f20d5c03c80db026e036c03c802511d6248449b86b710d21e5444a832f0cb6189c339894505aa09c42eb831d1066190c32280bd0fc2292421186fd13ae18743c385670afe10342f5875e85ab23ac490893710d2225414082d5075623f43f98849037a283c37e896b0e2a1c241658889041e082c441893f0afe07ac2b14883837a283c38189650a3a15ac5c2880d070616f454447958c8e036a35bc0db00f223ac012892108ee23f43f988d50d6e2254197879511ba246c169831b109220cc0bb82b111120a1c078896d0e12096c12e870d0e221c6436482cb059a044c087820b024202844b4479580f22f9235bc0db00f20c1409bc8dd17c9036607086b7029a04b44514079804a041403c80d9090a0ae459c88450759036603c80db0756036409b88e70b0e196c33a879481b30afc47280db004a04dc0b88647112a0ae4473867510c22b7414080d91232249c44089630e12210c38581bd12aa214206cc6751232220406c882e826f0afc03c88e501b6009424882b9155619cc48f8867110e03c45fc87ab0162266206cc0f1130901e61ac82bf01b2220c31a807912662b942ca813681b30afc47280db0cb60eac4bc867301b21fac4ec803103e601644488b22930b05dc05e880492f3196c1df807910ba2fe40128909121a25e44168647112a0a0433980d904ae1c2438589550e2e283c16581b5037a081442082710bae29fa4bcc0bd04ae03c457f429b96aa2d1c226829b17cd161e2c38b11143a19145df47958c86191459187949277190c3228bc69267196c25e885c92370c644de40d981b201e448848f3817a1c02473c6751421239606d832f08b1220e44180fd00f2095a441c2b9109d095e15c887c81b7036c12b474b8b7e16bc3a446b786061ada201c6ad0e96100a401c5d10a7d05c60b888e302e211d447047b38a46154a348c95700f50e7e078896b144e0e7a337c0fd097917ee33d88808a9f21741df807881b719bc5e4854f01b517ce05e87aa8a9f12442a7448d89222aaa22ac5d90c4110962738454873f2cec3844267889e113448180d306e906fe24887b882e311fc23b8918823b12ac21d845a81b7036c31a869081b701e40df40d98cb619cc24640258cb60d64011817110d2207c584802501b219cc4a2839f023a24dc06d81bd0852092e4e2884881b7124c22781c901b606d43fa8869126e06f43218645109211343f0827102d207c410a898483e3139c1ce83fb046507260678aa2823716444df40d982e2207c32d83591612009424981c901b219cc4a2844f023626a20e4c171103e009432d8359161207241cf40d982e2008c4348267111209fc19a881f004a196c1ac8b09073e124c4c38673128a113c44d88dd01b2036c42886470cae1dcc37e844d112a0c7c0e1871509ce09c4165820504650476323811c8393124c4c384250ee6071c4ec8be4823b124c4c384250ee6113c46e80d9063e190c32281c90fc100960b8866f1296009433989450cb60d6440f8b090b9e1fd408e85890852188430c824b130a27c208ec1710cde252c0128673128a196c1ac881f1612173c2c589d90fd629b402c83df0846188430c8b2103e20474448848b075500960b88673128a196c1ac881f16121fd4012893f0afe17cc24d8429023a187c134818b13e117ce0b8802310d2196c1ac881f1612) (ReplayFast.packedGroup 6 0x31443c87d70a06006412986fd0e0a08f451386c9155200ba11ec3a3086a11f406286fd0e0a289c3c386c912e600bc5398b57022a26e43b58aa701d601341dc873f083a08f43474253954a094a19ac317018a09fc5ff835f0dfa1c1447888c911c224744b586c908fa2d5c08a804d004d0c5e281885f0076094e3268094844b18945f78225018e094c54d8920844b0c5c41984f7044a192c32487f50fc215fc538818915750c5e063892104a721a42078888849f21942078884844b0eb406384f710d222243cf80e708d906ae026804b004d05660ae841c807718ec239843508ae03c414382a916021b8c3858711080e0dcc38b895d0ea20b2c166803b0355034633c891e807f0afc06882b11296031c00c88fd11aa1fcc419888906060c5c44a8849050e19ec01f843508e62c04384870b0e2e257416582cd041e082c2598159049d00fe06388950cf624b44448679128a0a1c41987f5124213dc01f864b0c9219943f08abb084e2a640c485d111d6094c49b8bf1127e0eb431c822508da1c2c4af403f8cf600fc49640d18562034218cc4230bb20cd214ec679128a19ec49688330fea248427b840106a20d4c3fa831881a3252c0688473086a031c00c867b11fa23543f988890c9a22541438b010e121b8c385871712ba0b3416581ab896605642cf81ab049f10743b68b33155d03464a5867b125a192c32484010cca199c33c87f510661f844a28abb084606240b1824f04a6187c0fe829d03660342213cabb0846058c30e44018cf200fa1fec62512950f8e36280d6855f0a0453041d182ee02fc0a040c78032074406381f784be253a0e8c01904be07420fac2af03ee07d431041d1818e0f8c0e8832914d50f8e063894a87c3006412f43cd865207421dfc437088d0746320864d114d031e1df801903a2031c198c88d02b70ae44a640c7818e00640e8886d01fa0d64062843508e6056c33d86530c6224143fd833104fe2ffc0788a610dfa1c1425f8a270d9217d4087841d02fe1a3a1dfc1d10032249400c81d1129a00640e8867b126219e431e894883a307441df832d8572189213ac42704ea1152195c67b10c107461df8327079a03f4062835d0c9a225455282810e0a1b244b981d1086a11cc0af834903ce2c143b5810f097e039c07582af057223f439f81eb127d07461df82b9079a193444a8aa50e0a1b6c3648281065a0cac1ae867905d603141df832711fa2514490803f09ee134c0a286690c0217f418480e703a2043c52d807d08fa005c350403f8c92192c4a28921106600fc3f0415f88e6115c01d88ad0069056e0af815a855b055415643cd877e031c15c8868879715ec53243bf818e2e4c195832d0652213c444887910e61f5c2fd80fd018a2a94382864b0d9225cc33c835d110e19242c985210ed221dc57b83e908fa2d5c43f810f022a10d41a4804d03ce12fc4ce852715d1056e0aa815b16310e3e46a87f311fa1f841f4899c86bf03145ff847306b703c44c64357818a17d410e8960866b13ec33182650c3900fe27b8669065e17f401f8308865f108c33485170c02062218cc18912dd0c2627b85431749031e184889506520afc06343098032193434d4021804228a2182c7970a650b56144820b059505460a8806910210a6e5ba806917e908b641d82ef140107b61fe8bd083cf0a0446b878281b7032c0dd8298815f1a243d381b71449009e15382a903ba076c47740258c5614d200cc13706ae04dc06d80250032123c5098896804b006409b8673128a009406d89f5112d009609b89130ce6251406d8019004a009c44483350c6a02bc21481e710660a6c434822d1136103c428892112b2121c392851b0a2205b42788361168a07b214dc31b11b9079e09b8889004a04141ac82c7004a05dc09b8673128a006431a80af0852036c19a88dd05a60c1444a82870496079c5808921053607b41b087210f7e19842f58b5c8537287c5a2424b88de121c42c80f11241009e09b89130ce6251406d8019004a196c1ac824b004e0ac443480fd0612226c214822d14521bf44ac87bf0e4a146c288816d09b60d8412c85970c3e17ac33041e78852079a0f6c2591429079e26d8510804f04dc4898673128a036c00c80250cb60d64158886901fa0c24214822d004e226c5144027804a006409b80db122619cc4a2824b064e0cbc44a82b110d203f41ac865b06120314214822d03da20cc32e8177126e1fd438287030d92259414d84731242009c0f3893f01ce03fc28e810d008a165c13483d10c420de42d2853485371c144b986c90dfa289c116891310d2031407e8aeb01ae011407381e7124226e4594837907420f2a0f3c027055e07dc0f381f517d9092e09b8913126e19cc4a280db11fa1fcc00c83b1004a196c2378675125a10a424389210c4e10d412582b110d208b4062889b14521bf4382870312b21c5451386c912e61bd43928741147e1dac1c282d51066258c424829b02da0d7c55a84db08ba03ac18c88950502203416684af0f2d0c661f085a5168a08ac02d879885371c04087836101de0a6a16ac435004a28a43828973147e0e143a080c50ed61b2409b80db11fa1fcc06b84c101d61e5c40684588537020c12d86a0849704dc48980190cea24b42438921086a196c3138673128a10a423780db004a0d6c1ae865d056221a411680c51452))) (q (ReplayFast.packedGroup 6 0x244c17780e1089e192c324845309021f84490842307f625ec4b641f783a629dc32585410f4a1f820e8c28706520bbc2b3857f0b1624fc49b86390a3a16ec154870b12d61c5c3bf8721059614c40d5c22106c1056e2cb857f0b1623ac49f89370b7606f44c189671709051e4208847091a210a07cc87d1102123444340ef86b62582063c85d10c21234433403b9226039c0788921090226da00bc1c11639000600c801700020d6401d886d04be18c201dc03b002f0f8400b40b781e22012041c1b51391005e00080170c9a178200bc001057e252c17882ef05b60f6444a4001803200040418931002e2932041c0190002031c05b8925010621b42078330816f020c05b80010032056a05bc001003221b44a68489018e22343cf80e715ca04042344083800200ee00c869a802f0064000894d057200640008017126219ec0fb401780020064063888d057e21b4207863d1249000605b80010106006400b803b066a03e2000c08300022b4c07783e116a103be1f0892e800303bc01d8083003200040d580f98d3e020c07c814683572d6c2fd831710c504264c48bfe81ff006434f40ef8032005c58f82bf0d3e020c25c8001028e03e433d80ef11c503e60418225111503be07e80bf02ee031c269867b0bf61f9c46588f5125209fc38581ab14a5020e00b808308de18fc239847d0b32040457b88e081af02fc5a940b78572005a041c0170572006412f80170002031c01d8083016e0ad4445886b15ca103c49140b7802e01e4084823c8107005c01d80790002031c129852115ee020c44586bf081e21aa041cbc5017e05dc06384d3010610d40af8317049e0d245898873109e21dc3ae80ef01d60abc53083a30d3a1b74141889f16ae1a1c0e84083978a21fc47888c910be238448e827f14a61f9c38581aa80770afc00bc01707c20ff200bc01904960f844a288d511fa1fcc00080bf02ee031c4a584d30076248421a847306922c4c3a9875d01de1c54393869d0dba0d8408a81450106005c3268755112a089c1fa86ab00c60a2435382cb04761ab201dc4f70c92192c3f08423078613dc324864b0fc21fd40b1803b0c92192c3f0864d112a115c000894b09a6235447e87f50fe60a7c05f8177026a031c1ac80d706a6199403e8a81064603e41b08723016e25743ab40f9800200ec06b8351127e13dc324864b0fc2108c32684d301f20cb414e40d78c9a225432584f70c92115c26988d511fa1fd43f9829f017e05dc06383090cd2039c07f86011626035c03d862d086e1b04361807d016e1c5436b87b706c20b2c56a86550476166c1c743c388de144205bc4d3017e05dc39180b70dae1edc108c14507ea195207cc4d3017e05dc12c80f90c42016c0d7814501ce0f8c36c41af88da0f141d640f984b2188444a82b1035e21a44248b99141902de26980bf018e1c8439187250e2a1b5c36282cb15aa035c4ae8447016e10dc07c8210865b16942e8893706fe1e0201dc0190076092e12f8bf28077006412f894b128a22242818001018e0064326889500762484125847d053b2a6c475424b9242251427b86491112225414387f5018e192c3f08163127e0a7431c8b1301ce11b4233824b0759058e21185fd0afe2e9c33481630a2d0c5e21a80f116250a7649f863909ee031c316829d10b20eb4073824b08cd0a76063862d08da039c42c4043964a010c57b4107837a1a5201fc27f050221ba010c63b073d000600c825f007e00044358021044a041c4454225925e03f446c8901018e2c6c13f8bff12462c1c37e896b16a218444a58b1f03b223b418b81ab1281008601081078572252a010c86b0ff2031c445840f12462c944a5400180420cb401f802105722fbc00080c710d203f414e8435020e11cc11284290dfa256453e8a270e4a09641b0816d0a2e136c22d83a1169d041e000829d086a115c43488eb0756089444c870511fe24da000cbef020e0ec4063886901fa031447e88d5127e0f0c21a8473044a1bf4382871512e60d244dc876b097e193444a828103ce0b3428e85230e921a0c36a872b071200045828173024d0f0e41987f5124210041e1819506a50f0e21484f70a31041e43480c5053a11cc46a810702e603bc4c68224820f21a407e80c5053a057c23984350a06006447e893f11d60e8c0838225954a2e4a010c03f044a00840848335818e17ec33d886117fe1bf44b5861103b22b4c18bc57b179504261298b490211094e29083ca8043031c01080790bf619ec430840f1762218a010c359004208f45b58b6c847b0eb457b81098c06031c01b840f01a100de33c88668043031c30780210bf612e433d88e310c22e7449488cb11ea1fa4062827f0f3e2ffc07680e90dfa1c144b5873d12e606ac3088a5303b607740bf87b1070208f2010c3ad018e00642818af7178a00840b9817f006e213c43987d710f221dc442887f018a11f421a83a304a6041e37e8705144e25cc0178a7313721dac553841d01d60e0439f876f0f4e1e8201bc5030c1e0c5c062827f0f3e2ffc2078037020e042437e870511e22324470891d12d61cf44b980270c220e040ee823d8896134420183c30aa20ef2010c3ad15ee2f1428180c700320cd442788730fae21dc442887f018a11f411e83610e421c8c3928a2712aa25743bb86c5005e215c553802115521dbc20e423d88fa) (q (ReplayFast.packedGroup 6 0xb2c16681a700de05cc08580bb81762a4a037c329175e1c2c4aa885104fe1c5c16581a70d121bbc34286f9059a25b433c823b042609841ea806f152505a6000891500e6041422b867b0cf2242c488859504a62a6c0e84043808601e6000807900e5010e0398001122a058c43e8043121203c43e98b92808701cc000867b0085058e00082bf10b9056e4c6896080e719044a58bef007601cc4a582b110d20004489827102d205dc05e8163124219ec496864d0c96192444a87e10f061764211815b0e0a18743648665021e039c0fa4169807620cc31282710fea192c32487e10bb20c64211861d0cca0cba0adc46f08ee11341c588ea80e719044a58bef06b2041403982c6817712d4259845c80e7252c01d8169126e05fc312803b0002244c138815b026a0d6408280bb0852123c53e8072817700ec000891304e2056c0bb81cb1242222447583ab017606ac532893e835711dc07883a30ad606ac3b186c103b21b4c08940bb88ee00ec000891302b605dc0e5860f01e223543f9821f0ace15fc2068763074607740ed81ab0d82043c08980b1017602cc02683010d12225437d826105b105a600089130396192c3248981177e151a0adc1cb168220ca03cc29f04ad00ee03c82b9007501e6320894b03ee01e4424803b056221a433d892d17de20cc05e800112260d640b4848f11d60eac0f5893f0c9a192c32488950fc20a04524815b0e06259410580e1126d082e5df880283d707ac2b04169820a1fd4326864b0c9222543f08281089a108c0b483fb02b627544d9851107361eba0fbc64102ff252c33c894b000225140b1c62508ae05fc54d8163075906ae5ca8020828f2cac24287b9075a2ce2021c043121503e62b583a3170a2e242a940c781e2292a05bc4850c7e040459c403b8c8200ec05b867d000219e448a884b111624bc449858f0b060afc11e40b7807601e400080c7030603e448a888b106a251c15f8aab10d611bc24280bd12460f3405b40f980f200ec33d80c78002051c0638915128e123449740c7800203640bb80f905de06ac15f80c703ee2444449892a83ef02f44b087050d9205dc0008105041607dc12981891555082e078810f08de2aaa0fbc1d11656164c48541d1875a07444858b39123107464498af7121106ae07c81050b2a1664080891111d22ce415f891f018e03c413f8b8a81b320c42ca80d88313242c242891881b320b4449882e8077252c33c894b01b224dc42480790cf6251441988890002244c1ac8105125a062401d893f0bfa255c0b18a6513b60eaa0b1c7f509ee192c32481630fc100ee4198189125a2514000891306b204142a5803b11d6123c54d8073875e01ca01dc54b000224b401d85bb05da05dc1d883ad02fe2e542b5876303b20e8c23b8639073e1b04390877d02260d845c2804515050626000892d007625140bb81d1172505fe5b9891281b30d6408282c7129619e4000891303a625142c58a77179d01e603c82b90c8221243fa807912960ac4434864d0c96192444a87e1050219ec4968bef02b6108c4d981890a2e13ec331869080f3190403c40a7837a214203cc079014e19ec44540a780f2036403c80a7057e20e428180010cf6245443583cd02fe24e40de88510dfa25ac5d78ab112461214555417f90d609fc07e87f711b2240400089151072060c0bf892301e211d438480b70e161c444b580c116a2255436487510e422cac089836111da0eac026825b113225041d1846109c6262c0db885082ff163c4e140d98cf6212a053c9f900f301e4053817f02e605b4000864d112a08b412f800106520a1c0d5892f1216232c47a87e910860afc43086791256165431f848512322ebc38589550e2e036410382ca835700041278001035624542488893108a0afc2ca858f049506ae15f8225050e0ca4000885d0cf224440d5890d13061bf44b587090f3a24220d5c001118e1f9407e865b148e21ec4cd825311be2424237890f01e22ebc1d187ab0e161c4405a80c112aa1d44057863708be1dbc0d540e18b7606f45c240d992e206dc11040a780f205b40008359109222244a5892d05de00ec1ae80d9112a0a1c053886906421f4c30980b10e16053438b8994814f252c1ae8bef01b2225444482870002244c0b689a911d600ec17788fd0fe603840fb8937014e24fc105870b0e2e0b3408f814b09ce114a105c2a503b22fc2053c5bb050e18e42b5851d05521c2c38b877f0f6e1ae416582cd0a5e195405384ad041e082c1be41f78002244c4a58bef0b1607da06cc001122605b41ac810501b20b1a110c9710376262a0d5c4b10839036618180d880f306ac3268895045a0004127825f06520a1c03c892f121619e449582bf0b2a218431f8485123225b45d7870b12aa088203cc00104be093c15f8079122a21ac2488893108a16542c78941044e251a03cc079000219e40638283044b124444985670b2a163c1124283850e0ca400088df122216541298ae50c7e243c484846f074625b45d780210e161bf4110c71712e20884165425f911619e407c424f909619e40a3424b928e08f64358941044f2eb449c4225908a000433c80c7127a24d428e81bd0aa906ae00088491112252c49682ef0076193444a8329050e089443486130e1625ac4aa87170e4225c40d582ca844b22244a58bef000224b401d889503a2) (ReplayFast.packedGroup 6 0x3e445b81471186023c45d81a300f222e4250866d118a1924325820b0b9901e6078827f08de03f43ee88b10a06124445a80c502b625843d5898f00f202040aa86fd0dc225ac56086b2811f0afc4298147076203e41d588b7135622fc2ca863f08de0ae44388809030206ac0478503092222d40e285b2811f230c40488b701e20ec41d5846f117e22e425081bf03ea023a0d5c8c310e203c44478745035627f43d541f583ea2d820dfc827107e05e40ad41ab81fa21c44478a650f0622f437e83a30ad606aa0c0c2bf10a6051c46189ab10120ae443880f9116e03c41d883ab04fe22fc2ca863f08de03f43ee88b11156031405e80b5018222d44138491117206fc46281f5011e223c3a281f70e161c444aa87170d921d4414881b90d12060456882cd14ca22f41d1846109ba138c5494181809a060408941f781e209fc07e87dd116222ac5d782ab14ca22f41d1856b03b6106436341f584fe06f44c185bb0e0625945c28a65117906fe45f85950c7e202406288b509222d8a047c08f117d051e4d58809057221c407c88b701e222fc15f8853157a19044628147117606fc05e88270c8e258c447883d02e21ea402341bf91f61eaa0a3c0f9116e26ac40482bf10a62af432088c5117e165431f82b910e2051c45a84911172138407883b1075611bc07e8587117a0e8c23087670e26011c2824147916e202447d840e81f322fc2ca863f057e214c242848901f226ac45f85950c7e121415f88530912202445a80c511720ae4438846f1186131c0a388bb104a216c5ff870512b225cc3dd81be828f26ac45f85950c7e122445c8485116a230c26382bf10a620240628147057221c452a875d0e0e297c5ff41c5969607120f5c0bd162d074658f88be834f069c58d41cb81861f520e2c27f01fa0dfc23e80c50fba22c421a8bfd01e22b8c3a9875d009a25ac34e8baf0556043c156824314dd023e41e89b1011d03de23d80c501e22b8407b41bf88960de432a85a50a7d06ae0788a2700422c9c3118460834f2af442d41a3917e2af4412885a83132ffc10e8b3483070afc429417f938e0a5a0b4c4db1651051e33788c4811f059c183808f028e05a43b24177885a187a0b9c5ed0f6505c614081bd05ba0a420a3c167011e037c3b240f981fa1a7c32084bc81a3006448b8001104500360fe800c816f19ac461400d9182003444988b8801b034442982b910e209fc07e80b701f2070c162880901620b4c0da800d05321c0c4b287050d921bf44b5883d038e22ec0d187dd1162051c5bc88bd142e05c41d488b701e22ebc23a8111021e0aac12182ad010208fc0f0417181f20034068802d10a602dc16280e301620b4c0da82990e0625940e38173117503e6460802d0eca02dc16980d110a606d40fe80b105321c1436480d3104e033c404863f090a124415c8176816f230416280b7117e1654068885302e222ec07e80b1036a202407c817f1172124457281bf0572148445b88bd10e207ec07889c908161bf4457896b144e11dc1d1856b175e118432f8b2682ff02dc0b888bb01f219b444e88c2828f03e440480d110a622fc01681b50eca068c2ca80b1057221c44e486fd0e0a25ac51386c9028e270c45b414784fe03f405887dd116222ac23a84e101e22ebc22e82ab021e0444121833f087a06043498b2b0d12012c45740f9901222fc2ca80d110a603f401680b1036a1f7445888c511262aac15c8147165622e42378871116e22bc1d5827f139203c437e87050e0625ac3c386c912ca2ebc1558b17021e090c15688270302299403880d3117a1e6c3b2851d01f2070c41e4171816e22fc0688853005a02c40da8171039e071c41e8765019e034c404882705e60a6438286c91182224c15c814702ef22e44388b17116d05c605b858b117d02de05b88af03fa274c46040b7918205c40688853005a02c40da858f058a0ae40e781c7107a1d94069882705e602dc14c41719176034442983b1016206d416281fd057221c44e4870312ca05cc0b8882682e70344429802d01a61d940e1883d16f222f450b8a75075505c642980b110e2272405bc7050d9221c4404889311722c5c05b88b68217224c5b540d9890a113206ac3dd07ca17a2068c0d50389023e069808e8177162c5e04079886a11cc13f80c506be103c4c78a6102aa0204269818480e70ce40ae861280df10245cd84ee80870dbc1b8845e8077174431040378c8201cc15c80d1021603440bb8037007601cc02180d1104a01e4595817107562aac138859506b219343a2803f112a087c19480d9026a01bc4978923127223b40c18baf0e16255414881b5035629944a0406f865203f4000867b0312232c3f4892701e22ebc3e9870b0e22030405a89550e2e1d440378291059a05cc0dc80ba81a300dc326889500f201cc021850309222aac068800104bd034647c87d301e2034449141778bf6222a06cc03700e6183c0008177017a20d433d80d882ef23341ac883f01de218c4914169839a019c1aa8a2d171a171c003408f860e023a03cc07300f2010a0b1c5cb0a81042e5698ab0806f01cc6018073008600dc15f832a806f224c2ca82bf006d01e608280b6808701e40218001122a231c3f280730076087c1ac810510fa05a4484890701e2058c5f58b4d018202d413f864d112a0ca45d7870b0e22255438b875110a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9a1bec3cb06f913161e584c489cf0f2c5ac44e3879613a2270c3cb15b50d061e5834089bb0f2c56844d7879629ba260c3cb133912f61e584d689770f2c56443d787960f5a25cc3cb0d0512d61e5868a89630f2c39644a787961d22252c3cb0d6512861e586ae893b0f2c34c449b87961a4a202c3cb0e7d0db61e5836c80730f2c01c439387961a8204fc09f12250e3e1fa842e83ab101444b849b06260c5416983e9001a07440d781b50d3e1914321864703aa071c1c9809d093a2254489884910d220cc475828101920a5c37e87030e2a0e3c19d8bd8871f0f2c3f988d5059a0b2c16a8121024a081c107838f12b6017c1c081f4893b0e345bd449b83a21962202c1d3035d074632286430bb6003c00380110d3e14a420286730eca0b0c2e441af893a03f43238895001a1a7c32289d909360b0c48985c9112e23543f989450a8e150452281d107d20fdc2f78a3b0cb220cc1698313019221241598889067612843e386610ce2136c0d744a187960a04383871b052e2d0c16582d50376049409187f0835f244c22b84330336128c40f81af01ce1e7a24dc69f00321914321849a893b1a7c00c86450c86126415d849b918217342c78a308933214c1618868802700642e6400d8c8619145df869f093614fc2a28a210bb6173c5d981d3001e114c00c800d00261262071c13501c5126e3218645177e1a7c2c581fd0a8e176c0078011000e114c00980190eca0aec24cc0e3026a1262009c6430c8a2efc34f893b08a60f9406780128933190c3228bbf09321c7c2ed853f0b1e20ca24cc6430c8a2efc24c860f08a6126c29f85450bb62ecc1618b8089370c543218645177e163c24d85c90a8d126e29c86588933190c3228bbf08a614a420285470a7e00b42c581c7106223dc069839287970f2c47e4493881a06741d443c988160f22248c00507a1123e2058432891b0fd4219409788aa025c219448b881618820b2c433085e05940ce848980f609f4178861e890f108c0cd842e804f18e40134485867621521dfc2f7077d082e1ee820a83cf03f40f341078b6a041a053c2e7014d05261ec81488903162c543446b8a06129a22cc50309490936281824c8753144c1d444578a2e0ea222ac515075110ce28883a8885f146c1d4419983320ea20cec19d0751062e0c583a8831b06341d4442d89e20ea20cdc19b075110ae24083a88853122c1d44427890e0ea2211c49b0751107e21783a88833143c1d4440d88560ea2205c4290751102627c83a8880f13ec1d4440389ea0ea2200c4f307510ff627b83a887eb108c1d443e7883e0ea20c8c191075106560ca83a887cb124c1d443e3893a0ea21f0c48907510f6e24883a8832f065c1d443d9891e0ea2180c30105110f5624c83a8879b1c0c3a7861487970b1440782c31162006401b890487870bcc0f7439782ce099a137c0df10220e5c2294225844a1702131c26f04c601ea1d4c3a9078622e21d4c3a9125904fe02d813e878b0a1c3d04247848e13ba1dfc0c909a629821d4c3bf07510f0e161892c877f006401b8930875f0ad413c85c505da186a0f0c2d7008e07840748aac875b0bcc29d43a9858a205a1cfc2df052d0e6e16182c5117e207400c8037129103e64b38536800b001407c4267800a099a134c00504d10dd60028374872700141ed4277800a09da132c00504c90e2e002843284fb001413e4343800a0d0a03dc00500f501de0028076828f0b8c0a342d985b21512086c04502190dde05e82f712c10dc626d866086df18b43aa41d1948207421b0cbcb03a106be2a581ae86bb21140e8435b96ee07421aac58103a10d4e4c981d086a3254c0e8434b88d6074219ac89103a10cc659681d0865f282c0e8432d94ca0742195ca5103a10c8e37981d086432c3c0e843198f72074218bc34b03a10c2650c81d0860f15dc0e84303939607420f4c1e903a107960f281d086030ea40e842f18bfe0742177c60703a10bb62fb81d085b7156c0e842d98aea074215ac57f03a10ac62bc81d0855f160c0e842a58b0a074214fc57d03a101062a58040853b152c30442998aca074214ac55f03a10a262b181d0850715740e842618bfa074212fc54b075d096e2a583ac847b15cc0e8400b8af60742004c019006e0f9a002c0050ffa006411e87de800b1fd40058005001208f43b28037058a1f3a12bc2791519094e136836a849f12fc1df424b85be2ea209dc13b022508fe0608b02847b0b0c3fa40ad815a04ca11dc2f709a61f9a116c0810781089e349899d002e288a112c0170d310886338869e843b0a04170829083a3074445e82c3127d074649f801912860b140e841fb8b12279a0fbc0ed02de043a0fac0490d2d074601b881a838b16c42b7852e837f05e447941ab8ade069e03c88c08347118c50d84fd161104ce25d813280e303c4062827f01fa1d4c3ae896b144e1c1c34e8baf055629cc14a8111021e0ab4121801b01021a8403883a30dd606920c0c0fd05021e820a3c2cd0596048409187d8822f10f421d8a8906fa21d2055c11701562bd207cc39307162eda07bc0f10be5023e1bb8011000e003c1ba844c80f322fc15f89ab0b2a0ae442988090c7e21c403c88af03a2164c24a88b7117222d40628b1b0a0e069c55e89c904e2230c0da80f70f5a1fb203cc9ab117e165431f82bf10a60ae443888090762) (q (ReplayFast.packedGroup 6 0x3f44068a0f06e6149429186fd0e0a1c545138973005e29cc0ae853b0192000c50184b30171013e027880b0f0a1c1c32688da809f00dc0278641171d013e01b804f00df0b143e6404f837207042b5837f0a3a11c421a83a301fa196c3268895050218bc35c845b0e7625943a6804f0e1601cc042849f0d96154c2d581dd00dd114632585450a820fec228458d87aa27ea21fc477086a10fa059c0c90165162623a84c5817a1312004c0110011161e33881828aab19dc0c1429b85362432061c3850186293a1aac8c30cee01e2004c00f000e00243bd429b8aaa22ea10fc6510535023e10f808e84cb09941aa429b85360d5227cc4f906a9098e1318354862f0c5c1aa435186a20d52129c25306a9035610f80d4817702ec1aa416382c60d52240c48106a905460a8835483e307c41aa43bb87760d522c2c21f10b50cc6198835482cf059c1aa4583952e0d520ebc1d706a9160657383548aff27741aa418f831e0d52032c06506a9085610a83548afb087c2f3457b843e17a2033c06706a90c7618e835484db09b41aa406d843e01b210dc21f043508ce1198354846b08d41aa406980d20d52296c5df06a908c61188354846f08dc1aa4325843e0c921cfc5d906a90e6e2eb8354839b07341aa41c383860d52138c27106a90c461888354851f0c9c281834285170f9c219418387362512059c4d308961d7414787070f76060c1cf40a98516048c059843d01521d9c22f40b981722a520c1c1830a5a26d20c1c28f0f761d4c0dc81c101fa0a044da87a10b5616e40c14217842e0d52117c22f06a90e5e1cb83548af3062c1c745778f8a19822aec0191011116e3a3845a891310b422a40ff903e0b0c07f8808888718a42218439086e15740bf429f88160a7c24445058ba214122bac5d306a915ce21a80f10e1211cc3e844878816121a2b2c28706760b940238bb90599158e2dd865483630044003800f0361158607880c508e627fa2aac0011031125e31c8af0839f073c1aa44958a461682116c31b10d10226044822c88ff0a1c19d82ca88c70f8431f4431951e0d521e0c3c1135d09ce139835487830b0c01b885286431bfc21842fb85f60d5218dc2c310a600644368037135d09d613a835486270c4c1aa4113809a0f040448112809f1cec3a6804e83bf10ac23141998b5a16f42584183887210dc274404f83be013c35286ea82370b8c5a182d509f5016620580588133026412640f98e0e1dfc54e40d9838e046a047c0d9011e03e446088eb062a06640a440f981f2036404783550586003445d81bd115e125403c86470642223c28e856905ba155207cc0f90586060a07cc8c1057621a2047c08f01b3244c16188b4811f0d5404783150636214c185888f05a603e4460885301b2003445d40d980f2202414083b1035606f42da8bab02e21bf4381896b12ca0abc29b83790572036443888b7075603c414481d90a2103e64608079092e2cc40bd8379117606ac0de85b501f205c2110c47f103d023e11082c3011e066632088dd0331157e2a188888443023c4608133844201e2047c08f1572003432c85d50abe0f6c460408f832e191c321864502660044007808f000e0f6c3b941338cb21bfc3d283ff08ae034c099814e87270e4c19e802689e7183c4d884f2822f18a408b43c987b20f221c3c42b089d0cce1ec895085530ccc154401f870e007c00e81148abf196432185e508990fc626883f0848b10ac22641df8aa6155c12281de8abb005c24e443f80e22dfa1aac84905860b1441e8801003200dc426414787aa0d52052c0a501e210fa030c06100be0a1c0a3455b885611a2112c5ab0b7208922a8c903176a113a2a7c4730b762c522a5c81f06c30d8446045478e0a1c0c4b98965165d150e15b881f17d20d8600c80371299015e2cb805685330d84130829f07560a6229dc76b154e13662588b3e80af015c21184d88a73049409084c08a430a04290452788762da21cfc281073d051e16a81468a430b743a1419993de25120c5c199031601ea28dc40d085d0d2e180834b03b2039c288451987b2145e205842e8a2b0fd422b451381020e4a087c48908ad03ce21e80f308b90256087809502210d061508243017a258438286c903ee04440ad8081068101661fa805886a706740c6807b05e207a41a9451181fa290a1e8c59708160f42287c3e108c50c0e07383028a0b14fc1fb86188813063420483a88a0701f401344fb8246049427444f984c20d4227bc42708650996132861c89eb06340ce807a89e7165c30d44d988160f3a1b8c0e705420dc423340e192ce0382245c5970915131617b80ee89330f541f083aa891306740c68488888f29dc4f043cb824602cc0a0431f8e6a1dc2149c3d50b1907461ed863e835f1a2424d413781fa0a0414986fd12d62afc283870906be263c19b80958102135a009c43508e2111a006c6530c8e190c322869f001a06bc0da81d103aa04dc04a81cf03a60b0c2c78499002622d4455883d0a7e0a041f482dd06f20ae4162863f0cb20a44438880908de0c7c37e870506761e7c06281350e2a25cc07682cb059a28fc225820f086e1af426c86d5098907560ea80ff118108961e58224844f0f2c11341178796045a038c3cb00e113c61e585a6828f0f2c0a344d987961362277c3cb0e9513a61e5895a860b0f2c18240278796) (ReplayFast.packedGroup 6 0x1ae09a806a829f053c14d414b82960a6a0a6c14d05350c7618e829a832b065414d4187830e0a6a032c0650535019e033829a81bf037c14d419383260a6a185c30b05350bf617e829a862b0c5414d430d861a0a6a069c0d3053501a6034829a826304c414d412f825e0a6a246c65b0c1508663348218880f101c10c43978c0a08621a7c34f04310d361a6821886e313f410c42ef85de08621a3c34704310b8e3008218854717e410c426184c2086204ac64d0431010e02184e2810b0a8c1b84035806a0252030c2e300c10006000808481d716141cb40a981d602a2221c63b0ae5100607e856087fb0b844bb407188e601c205fc4c9017d0bae143844280df18ec037427b85ee17ca11dc0c9047505de13d817681e718ec07941cb88fa072a05dc27101750ba600188dc85cf002c428426f8006281a131c0030b8508be0018b44842f0b0c108c3fd1169068616280370422208400181a0842300dc16280fe831f23ac00188e882cf135410841518fe6000c3f7412d88020862095c81f00062072066c8d500062342005c2630c820ba414d82eb05ce0b4c1ac874502ce002c066818f02a2059c096812b0f1a01ec0338217045d087e162894a831f059c066818e80170b9c174829b06b21d14175800b02ce123410f826f0f19123606f80d30f1911461708913013e131c4bb43c98a3a2e14298853511d6159c1bc83c887bf06f417a897112ea158a05fc0bf02f20512105c3df0415112606d81f916ca0a42167c2cf045d110e19482a68467010411943fd922600dc1628812806f006401b821887d703f41408a3287c70ff410c43a9845a25844444099813218621b4c3e5089d054e0a9829a862318ec14386ba84970b5c3d4824a85330a6c188814c84cb109c21683a883370b9444a4169842e13d41294075918201d45f7411b85960b34109812507c5029e170811b043901d6001844b04320da41f580750c9210a41fe848d0fc101d6001855f00060fac053825f00ea015c4754075814e0da400184430fc20fd449083eb0896086405c894b074615ac070839f02d201d4300826482d3062c1cf851d07ea000c07e82710c3a17ac2a9878f0ea2066c1c78457122611bc0b440e1837a03844b840a786d2000c22187e11182112c10c8449014e1bf44b5861103b20a62053c0a7073e13e2224c003089608645ca88c08887000c22583ed8c9208621b4c00306d10fae001854a80b7000c220805b07d6027c160836887d71bf400180b912961e0c1f5405b8006016c47543eb8ca2225202dc00300b60da622582db8c96086202dc00300b618ca0cbc4d10b72195202dc71512d60dfc25480fd000602e44a587f311aa009400080c508fa23042a1888904fe042414d81970ca216041888895064e0b843c18abf059a184416582850e06047c09381a9029e1b44344805b002e012c34b429f8a8e1c14381897312ca112429a41d585e2186a0b0c42d09ed040e05f80bd10b902e632286410432000c05c844a8157058405583870205066e1f285788173000c05c8567168a09e431083f5112d046e37e871508fd030e13c848a8173190c0018b450fc2196451d81d50afe0b4c17f830f053624dc44a822d037a0a0405c819b090e0e3c475846f07ca244c06483ea8173000c0ea89370cb20c3c11682ff112a0a042bf81bd14760a6c16983e90fe62354320821901fe02f414b86fd0e0a1c0c38a897312ca126405c8913053e030c251811a853f15fc00181d5126e06f414082970e06259424c86fd07d21fcc46a846f08fa110c1c788eb0302147414f40b98cb20bfc44a8a3b05360c3c169857f000607541fa83e90c82052447583ed08de0e3c05c855106d211a4310861d04b60b6a1f6c22d01fe02f4140845102ea0fb2228c00303aa24dc11681bd050202f414b870312ca126437e87150c8208643f988d508a2128e19d855e8933147c2d6853088b702fc25b445185962d0c103853886330b4c18a831912c109f613e848a84c7006410c422f84c60734117444b80322302224c6290a5611221f5c37f052e05fc382862912e62df21f1c3d70de10eb606483ac8323064414d43978e8a0e5c41f43c18cd60dce001818284cf099c14d421986e6253400182c304310dce34f894e865b0c4414d408f85ce023a0f1c1c703c5023e179808f053502b60568456863302f414d42f987b20a7c28b42a9832e0a6a0bbc59702ed0a6e14d8832823b047425e83eb17a90a6e16282c30ffe209c01b8019106d06e6001855482bb10bc22b842d094504de17689a680770fd401d40d188562bba001c0d10c1e0b0c03c800300321a7c5e94109818a134c17b8109089503d619d8894817302e422640d1858a000c3078595058601e40e880d08173240c1ce83dd07ea1234280842e804b16ec1bf80c5037a00945bf862d0c522f5c5b34025837a16ec3ae87590e0e25940128b66810b031409b407385f2153a037c0f50551013e1bf84790165000e162860f058601e401b80030c1e0b0c03c864113d1002e41080011229000e2c6860f058601e401b89910016183c1618079006e000c162881307b62aaa005c00b0632126419640038c1e0b0c03c803700060b1440a83e11555000e30782c300f200dc03782bf0782013c2ca84410cb6193452f8073112a06d400140738c9218fc1f184510535000e23884350746))) (q (ReplayFast.packedGroup 6 0x3cc22e8461009a0ed41d9862909ba005c299413980ea0d1c44a81390362089c10e82c30abe0844385895502e2042a10ec3e3044504e603a809b033a0d1c44a8327044e0f8c26d81b1045e088c16188d50fe6157c10880f10c760a1c38587110ea203cc22e843b0216255409c821d0b620892117c0750136067411383e308de088c23b82c30a3623aa113c21f00e9088e1618920843f0b0c319413985c2255438b87b70f060b3432a80b1023e04e414c421585520cb41b54211864e0d1c5ee870880f3039c0788079124108062158200827703c40a38477027508061f18079015611520ffc3e30552109c22a41fb87da1f820afc0fd018a057c00040758d3e01d40f9c099006e07ca0fac1db09d101d610f81b103ea0dcc03a41f58cf2026203ac2bd129601d411641f381fe19e409540f98ece03e43b041f184c20d42004c2db07da002207fc0ff1041077e25584d883ab19c41b940b784f20ad405b41b1926e06c445d8037058a20620e8c5a3065d073621383e3069507160ed81ac83870314038834883730f8c27b41b1858624da05bc261174e06aa035c4db016d00a611a8231005201aa0d5c261010503ee214840701f5069621589208337060c49b856f11d506662a083ed0af90656062843501e2110c53984010ece105c383871307122724155872b04861b940d2417f88560aa4212815282fb0f8c0ef412392c2157a080c00312260324307812b01ba0dbc42b89590f7626d206ec0030c1e13fc09540b386fe02ca04dc34f069a01ea045c59708162692041c2db07da06c414140498336252a008c89505ba08b2003c0070d3d003e13581d4800f191400880070092190c045800e80230124321808b0021001e02480830c86001c045c4210baa03aa041c0030ee50126024822d061e0ba2024c00d0106000c49b88eb0092159c2af864500060ebc17482ff112a0cec13c8281062606f418a82d30fe6235407e80b9045e1f84075861b07d20fdc2f5845301620a5c37e87030e2a1efc23f8b4300c20b54330820f040e048c09284fb09be0df40fa4049801a000c49b88eb0abe0ba417f889505020c4c0de831505a6000c3f988d501720f0c19d86fd0e0a1c0c38a896508fe2d0c16a8499040e048c090812506fa14dc2de8223060a026c024808a81070374080810b07ba000c00680b9126e244c2af827904fe05f407580a9049a03244cb817b01221d7418982370e0e020a0bec0b90006244c23c837f02fa0b0404f417d873606f42d2829f139105ee0de80c9132e0bcc4ef410b857608b2080c60f031d03761d7800301ba1f8418785d50dfe03ae15a8a3881bb183c0c7822d01ba000c48940dd8006003449b80030fc215fc05c85d5015228dc3ae8707075902a618a86588137128426081991599026600a88c080f310ac1f1846680cf01940a74043847a07ec04c4015802a04041ae403383ba135a00ac09b0422005445d80dd118601e42c7810a802b0374461809b042201e400a85990215005612d88af00f2037446185b10a3a15a415f885301fa026c10888ab0fba0ae4438827f058a202459c88b7074603c423b876303ba00cc335801504f60ddc05e84c506821c0c1fe816f02ea02a4293896509aa089a019c2bf10a6040406e809b01d6084200ac2b910e20afc03c852910a609fc06e88c3020200540bd8bab038619ac31f81ff037200cc1ce83f703e210cc2178215080e065403d40338202026c2268210802b0b1404d821101be005415f8853057221c413f825b115e01e406e88c30b6214742b480fd02021f744048b39175622dc0e68067074603c423b87630c7e076c0ee820100660de40e288d30efa105420d8a270f0e05cc021417b8202026c108876501a6113a0a3c47714cd04ce4b58a271679040604d821107b60d5406ec69f00f219c404d8211057e214c09983db02f622ec4d588090a3a01e42b4869f0bde000c31f817d057204044578871166e09fc45b89d115be1e4426d87070866025c06e83208267026c10882af0266074206ec2d310560c741858171111d02de2f58218813701e415f8853028e22ec04d88af06fe06ac2ce89ab1012031423e82930fba10fc45b827f115607cc1f080b70b62230c32380dd06ba223c169831d0a3a2ffc142817f0dfa1c1400b897308b613c205bc09b115e0afc42987dd0b3a051c45d89ab101210fc45b807906fe06ac062847d052607cc2a38bff05a6118c06e8101016d07ce15f8853013622bc0a388bb00f219dc461859d135620240f980dc852716d40de8547139107ce169831d17fe262451b40b7816e12f204dc1f306aa07cc2cc814711760afc42982c5057220a44048871116e031428389c9163606f416980dc80ab01542068065013507ce2cc83d50c7d051e15f88530b1e07cc0a3800d0e8a161414981630a8a0e3432885cc8527051c0f9858f057e214c006858505250b6603482368527110427183ba83e7073c15f8853001a16140a3c1f3115e0b14404858f057e214c00688c3028e01e415c863f10e2062445b867707c107ce03c800d118619dc149414780f2003446181f30cee051a0f9c58f001a0b640f984a306690b662c7800d0a820b641fd84e30b9a168c14184a389460eaa271c8c300f219ac16d44bd87c6143a25bc33d0069128e1aa8462864b065422b429b84d21f6a09ac1350649) (q (ReplayFast.packedGroup 6 0x11ec0fb80bf17b606fc02f8392809f085c4894025836208b40de80010032069c1b981830abe09e413f804f038601441548025122614640c78a2500ee1bf444a896b04860b0419383430256107c5d781a5085d01de000833b05ea09fc0d881bd144a0f7c07080a715421bf4257820712d61c5424280470dce028c0ab86ce804b01440c1822d009e070c1b9855f000200640d382a904fe09e40d881bd019a28941ef86fd097e13444b58077112a090c1608327068604ac20f8025175e10bc4758427124101de0d881bd04fe289437e896b00020cec02380a71542083c0518157024e1b542534051809e070c3368000809f000400c81a703060c54174401f85b607ea000c0e5057608b410881df003e00040d881050cee0dcc2a180bd05ee0dcc0668151128a01dc1d486fd0e0a256436486db0f7607ac13580bd02f226ec17b84cf028209fc07e83cb07fa04940b385a50b5607c425884b50a3a1a8c1e286b1009e11ec52c8bdb00fe014206fc0df0ee504160ef80010cee007c072832d042204140ef835900020dcc0c1855f0a86025444a82e102a6094c0b68187032601ec171821902720a6c27981770b4a09bc284845106e2248407780b108a60f1c227413981ca086400f8273065a077c00082150b4a09bc1cf845106e204e210ac61d0c3609340fe82d882ef0d6427985a504de19541b887bd12421de423a817682a7025444a82e104fe0cb4193809b06ca01940338153023e02c41668a9f0751084610f80e483df1eb428841df8d3e005c07241c5864e140c04d4097864e0d9404b41c39296000c4a3401f8d3e0394161894b003e0394000819d8cee02dc4a24173892a1e2c0b9417784f2165c0bb861f0136104c4fb821882870a1c26e8026803f039415d81b102860394000869f003d065e11682f3037a252c0bd85bb099e2e5a00fc01f05860636116855f11d603844a5401f845a06f41d8801f03062de43c28707058605ee116855f12e2252a00fc22d037a1474307800302a204ac2af894b0b760bd44b886fd0e0a1c0c4ac86c912ca1eec29a81710882007c05a80c104d6195426581c50d01007e0bd826b01fa0f143d184ad0996142c0ad80ef003e03a439886b082f7142432a41719226131c32a414d845a157c04f89c8816706f4264817b0c5a02ca0a1c2c101c900e6037803881cb1a7c072413988b22bba072c0e5013200044a5800316a1039604c867b000102ce23c85a8815b04c43f040779112000c443407582a602b40a740018d3e0002008c895124208b444489130022057a039c06701ca054a031c7f3124208b444481c312250006000801700e900a61368214802f0b0c4a54001844e01d40398077043206c4161855f0fe6235415d822d00020bdc05e83770e0a25cc04a88950166248407b80d71226005c47583d90926123c0c184550866063427a838b06ce0f9c1778251072e14842f18028802f0cdc1bb86fd12d603f455f870312ca1c1436d86c9144e02f417b8147002e013402584a1094a1aa43b8841d07a6130c0928b9900c6050a059c1b100ea01cc16182bb045a000404a88950fe6235416d83ed0fc20534475813909ea1154237842b0166244a0a6c427051504e603a8073058601dc11382bb045a00042af837712b21eec10c82ef05c6096c517817d136a244a000c1b100ea01cc161855f057608b413f80fd044e01dc10c85eb0fe6235415481391242025444a82e10002244c22a845707b2104c475814d065a16ec0de81ef01c21bf43818959016e25ac51389650f76060c0cd8abf0506288c32a83ef03bd05360d8825306d62e7c2dd81ef04b2060c0cd83cc827301d41548227020a06c403982c30abe07fc475809505b60fb444a87e105c21154237842b08ae244c04f83f517fe0dfc517819b0a8d01de0d8807500e60b0c19383470136089c03b892101e7157c0788347112a0a1c04d819d064e0aec1b18211045a1c2c17080f70f561c5c0588097859a047c0a64077912a0b0c2af828711aa0aec11680fd05c201dc05e827b06ee01e437e8959122625ac38a87bb09a60a9c16589b5032e2e640d482410b56046a03bc07d03fe23ac03b842b012d01de17080fd020a0a1c3f98913013e11f41bf8ab30f3e1ddc14286fd0e0a03b4385871512e60a9c165824f0482139a039c139044e0f8c03a81b10586157c49080f1045e16ec13582e501e601cc489822305760f64164840700ee04b41168135037a05c41b5870302da13d420c896514c60894022818316be0872111c075044e04e416183e3080e01dc117826b124203cc164855f11d611dc15d822d026a29ec26240f3836201d426d83e3080e01dc113826b05ca157c14385bb124218ec07882a906d60c34116815f037a05c448986fd0e0625ac51389650556076414183d901e6146403d818316be088a141c1b1037a16ec2af863b01e201d4475847701c2117405b8629033614c2135c0951129090e15482fd06d508be1f181b100ea089c09c82c31242157c31d80f10fe62354203807709b60aec10a822d05ee02f41ab80f704fe0ddc48986fd0e0a1c0c4b58a270d92259415581d9012a225400b88eb07b203cc03d82230a3a076c1e2843d044a060c517856916be0ff429781c109aa1a02112c2e30115088e15282ef052908761f682a5092103ce0ce851a802f18ec0788477028e) (ReplayFast.packedGroup 6 0x2047c53d0001022e1cc8000810b14fc00040758a820002039c549000101a6001857080cf15d400040618b16000202fc38d0001016e1c88000804b16440004009804a08b408582bd0aba202400082b103a615141ca8008802f005c0004051800208f453b402582160d8200cc001047a082c0d540178a8a0e540cc400586620002001c5290003017c0008005009d0006012800100320264161855f0002001400c8099002e0aa4001832d00520aec028889506860d140328067059e01ca028c81f0002006404c80170552000c15d822d018a01440d882e10f06057c37e8703124225ac38a896505ae11fc33581d9040a060c030826f00b6102c13240618002006404c8003065a09b415d822d0362030c118823511d6016c0da81fd00d2202c03040518002006404c82c30006000400c8099002e0cb4124894a802f000400c80990586157c00080170782000400c80990216207c00081b10032026403a8377030625643dd89b50b4a030c06e88eb06fe042200bc0170002006404c82c30c8e252a00bc8950362005c2698051045a03243c183fd0dfa16c42d585b90e2a0fac1b980850abd014600080190576026200bc0010032026407f810b00a2005a042c28105be0004001833b049611fc120808480a302e40c180030002006404c831305be2acc381896501fa0a040d886fd14661c544b586590116169419d824b08fe103c5158051048206a424281e10dce07041c286ed0a6a147c109408b8586157a028c001067606c424f8050810b06a408d407780320262022c0451295001600080190006001404c8017008b0c4c1618248800b01d4002402181a6037a002c3730002112c16081830006023c1b9855f0a86207c15d822d04fe0084205800507b2165c061848f05ee02f413782f90a3210b40b6892104be03c41e7804514b50086116827f103e0544066800304e2063c01082b500ee022c4908477014a00a41548327175e1c2c4aa8717010a2254327834300ce09d4056408585c21e0c058809680ef0ad405180851241018619587e0804308b413f881f000218d400182710362110428e856b04b60084490807700c20ddc17b80bd0dfa1c14381896b0e2a1e8436d89650706029c44a828f173e05a40b682d10b06047c09f40a78676011c16b80a7059901de0d8856b0a3a09fc000800305a60cb417d8077017a225437e870303ce0cec4b5871512ca09ec30882cd0706029e07481db024a1ad2010c1b10ad6147413f80010c6a000c23b80f107461d8c5b481db014602940148327175e008438786fd0efa1d3411f85530be2045a052c2f7098a22a407b40a380060004169832d05f603d407b406188560182047c18306e602e44a5408b856a021621580d107ea059203bc2d3033e0cb2030c16b02fd017e000866d000207544a580010b0e000c00080190afe0262012c0770001001e104820d035d000e000801901320b0c00180010cd601844a58441004a23ac001860f0336000400c8099036216d42af8635057608b400381bd011e09fc02f8077103e02f414880f90e0a1c0c36489650a6e14c41bc8629048a248423b80f1028e0ecc22f4077803226aa02fc315055202a432388970dfe017a030c0010032026415d800100320264489802511d6000c0d8822d037a041c3c2870705820532012c025000200641618098804b0184012894b000e0522012c0010032026415d802480a306c428e80010bde0a1c31a87150f0e1efc1e282cd0eb6198421b8121074a0c7c27640259296000c0d8822d00a20bcc2af827f037a244c06482970e0625945bc82a50dfa25ac1d8800100320264307821f000e01dc4908427010a225417f80250cb10216181804680ef09fc00081b1086a0d5c207898f06be11cc4f584eb067a144a03ac66b00010186000866b0005014600180010cd6000400c8099000e01440a4801680a3000400c80990586014202fc3ff00e9014600080190132252c00380a91226000c30781b10576157c11681bd1356207c04f814d0dfa1c14381896b0d9225945bc82a5004a24842398baf01e200c615684b6804b0cbc0e8830104aa1232003c0030ce20002001c00303050016154851880070014001844b0001001615d8373128a000400381b10b76194c012822d037a05440668019034e157c13f80311226001402f812b02f61bf438287030cda0f7c51386c90dea259426184d505f2063c030862900a214c2030c2b505e6000403b816500c20fd427a81e9001e0cac2bd407781fa11bc215892101ee03c432e845c80c30be41c78aee80a302f413f82f3037a03f43d0853507720edc0fb8701022205d409e80a5093608a4104849c800b06c41168025000e00042af827f0062244c4a285bb0ca606f407e8019034e14741608197025605ec0c680bd0dfa1c1438183d90116030c3c387bf0d9225942f585a301aa0f2400285190742097c1e8816d0ab2021408640318b7603244da897516cd001e1b9822d0386000400c81a700a200c417f8895050206c44a280070a3a02e401282f302a203342af833b00be04ac05e831902f21eac37e87050e2a060436d847f00c20b341078145024a1334052849c80bf000400c82c1034d01460e183730362251405c822d004a000400c81a7000e02cc26480c905e606f4066855f04fe272437e870512d61b2436d82c10256)))) (q (q (ReplayFast.packedGroup 6 0xb6c090813f0826143426d846c803300044a5822d0042251400e82f5111209fc40f801511d6088446a87f3002e025401686fd0e0a256436489730f760064018891308d6027c0088171007a131c1f98b0b0396093c1f885af0c5207d424b403d800208b44758221103e096c489846b013e00445d083b9119e11a2018c2790c360a8c03a811701a60b6c0688452805b005c4a5822d0042251400e82f51112207c5ff8971009e06d409c82db02420344039401d865a005c002c01d002a060c13c8004804300342414005824a060c00b8004803b000413c8015065a019c0708125046e022c1188065008200f41014015801a0b0c4a582c1057600b40108031103e244c08184d3003a25141168095112a0ff42db8015003d0076010822d05ee00b440f810312260074018840b02461c144b980d703722482018c66b005a0074010881f128a08b4489810308160bdc091870512b225cc3dd80d7136a24842d28427081209f2016c01d023500962a183a8803b0b0c16082bb1296008400e881f045a157c49081790b1100764a582bb0a86000401084cf0762033411682f7169a1fcc46a881f1112244c0bc8b0b075209fc23d81090fce296421c84370e0a25640ad870b003a1b6c3dd80ed017e059c0a080a300fe1cac39786cd028604a2010c2c305820aec012894b103e00b42a18031128a0084335809503fe0042018c5430552046c20580c30242115c2168651002100b60168945055219ac018402d80ce030a012c2c105760acc0008043004a11041d8802d11aa252c40f822d112a012444484c7018a11ec07e803f08a22acc0af866d16161f9c1f986770b5e16fc37e8629086e1c2c3c484b907ae12c438a8abf0f261e6c39984e1074a091c0348552805b010c012894b103e08b444a80c508f61e0c33b8705128a25cc01680e08087252c3368094804b00844894015824a009404b801480430364010805b08a500b61bc8ba0800300242a1800080371b7c0c2400382b229ca000c00d00022304028894b00862fba000c2bb12960b04444822d0002244c0288043128a207c00188eb08fa006c26982f706ee04244ac83790f7619542d285b7023d006e001822d103e0004028802d122622241548095112a0b840af892107c6041c22b801f07f2000406f83f70109000e40f822d00a2222401682a5000607340ff870b12aa0dda001c2a5076208b4000809f103e222413f80fd12261fcc4908063086a11cc078807109a228fc00183a1074e0a2439981d90e521f04450801b0145014600680510576112a02ac0e7006901464a5866b08960144083802d128a09e401d87e1024204da028c44b0ca22254116894b005a2514028805505ea04341608889067623ac000891311aa1fcc016881f01ba05745ff840f0f3e104c37e87051242039c4b587150e7a10b4236847f05aa0e8410381e10702012c1de4051928a09e401681071112000448980510816122c24382f50242207c087816109b60d5c4904043856a010a002c06700090156083800101650146205827300ce1882021c2610222020a018c26d0052015404d402d801a252c4f6894b0906067200cc2db0241005602f8072800b02b40f6823680030004162800d1296001400c8183002a19e4460401585820002007c12d08a9001600082b711aa0012000c00100130b0c00a40018a860004003c00d1295000646a8653000e00040078009000a06d407e8889103e25c413f80790dfa08044b582ab03b203fc08d83aa802f01840c1401583420052007c125000f002414682c7000e001408380b7002d001e002810705b6001a000c005020e0b6c5ef814504c204840004005800a01da003c0a901ca0342002c2c112960014004828d05ea010c0da87f31112207c4b887050e06256436486f50f7619ac4a28051006223ac336800f0b4a023c0908655048a12a426a892108a603dc23b813b098a00b4071833d067e0204025813d013a13040038228801f0ad400784f5010a0a344d380eb04f20bb420f80d100f6100c22a865108de10ac09a80a5124100c60da888912e21c1436486fd12d609fc1ac805111d619b4036808f048a248422980f108ee1c24058803080db0ad4042808b0552051408289a701d6045c01082ed083e0344036812f02950146336811a808700140048889103e010c33684e506ee25643dd87050d921bf44b582f501ea169432a82b5021603e44758279021a0144490842b0911014607881ef0275010e004800509ca222415a80a90116042c028881f01f209e4021835b03ca0bc4101803d01260234048821b0365024617e8131029d010e15a80a90116042c0a2827f01fa0dd4010812f0ca2225419d866d05520e1c0a5892100da024438483250c3e1c3426d85eb0aed00164a5800509c9002600482bf0635000e00181948003010c00041458416000209fc257000104e653c8000807700ec000412b83c60002092c1cf000104861318000823f0c5c000411b8666000208bc9e50001036606c800082231414000410d86a60002085c4470001041e1588000820b0c2400040ff866a000207cc307000103d61918000817702ec00040e582c60002070c4810001037e565800081ab1ba400040d1977e0002066c8b3000102ce0eb8000801b003400040ad88620002054c5450001029e0e380008147000c1c440978a5a) (q (ReplayFast.packedGroup 5 0x1d8c0ee801b0b6e05cc00e80250f56292c3828155004d0076000876303b611dc1d182e101fa030405a801d0d121b0439b87b50caa04743b387130226050a00dc00d129603cc01440118a8608b400c89450172252c40f8005002a23ac46a83591112006c17a8011017a0ddc3828973003e244c06e810909a6093c33f837b02021f242d784b0803f000411680190172252c1bb86fd12d6001400a88eb0fe6096c0be892108ee09e401f40118032251400d881f000a0aa404a802100220f8c28a801e804300040028095112a08b400c89450172252c00d82f51112207c00a88eb04b60d640be807912420e8c23b8021004a1eac3828339066e009e36480348043207c03c89450172252c11688d50fe6030405a801d0dfa02bc3e5867e803b000407e896b144e04cc55f845f08c2076c21d841d08221dd200dc03d128900161608543000e0004116888904fe207c07e801511d6235400c825b000a05b41548377017a0bdc33586fd0e0a00740c1896b0f0e1b24490801b0042244c06e8109077e04545ab815b006218a41dc83b3004e0a842ab4021885602ac232401b885a1064090813e800b19ac000822d111209fc40f801511d623543f98183000a0ddc05e82f70dfa1c144ac896b0d9225cc3dd80211242006c48980dd021226d412781f700620de41c0837b01c2009c2d7833d0975006e00080191112005412d801b112a011c073855a8043000451380bd01fa0e8c078847701ee051c099845f03ee00c419e804b03b610f40d7401b803210ac06a4005830609e4116888904fe207c07e801511d623543f9801906b2001417a802d1226027c06e8bff0dfa1c14381896b0e2a25cc37a824f0066225419d804700422afc16682d501d2049c00d8a930daa017404381bb09de08aa019c00117fe1c1436486fd12d609fc1ac8243064e0d0c147879f0c2201f45ab80ed006500b60008183000a0bd400b80fd002a23ac46a87f3005a24841d180f108ee012444a833b0aca011c3d580a10e161c4406087170ea20b5422f8461087613ac549404984f2090c1a1841f027e1944090404380020d64193809b038a0a9c03e803316ad01060be83e302062f0a01fc2f50ca60d6407880a501ee144409a82c9068100f60338017024a01d2018c175158d00b6215845504ce10b4053810a800b02ec20f8017058200a4196827700090066006801880430004116855f04fe207c46a87f3004a056c52986fd01d20134025896b0286009c34482a1036e06b200ec27f018d00664e0800d0582150c0008945045a207c00a88eb044200844a5825b1112006417b84cf017a05e41bb80ef02b61c1449080e70ef2) (ReplayFast.packedGroup 4 0x1c00f80e0804700640c8842907c61152010c0190002102c211805708660f8c12f401f80b202ea00ec01900020494029802b0466080a007c04f000f003400280091182252c33c801d000a00640048945000e01dc06781c907ca005c08b810b00ea04b400784330316046430b812a803b00641b480078012001c33d80051181006e01180370029006600281f2802b001404c401180ee001615d82c305820012001c003165100162a180070002207c00a88eb003a244c23e801b045a222413f8011003200143f9825b05ee0424269823b077e018c1f987890d8610dc1b683b300810076000822d103e006c05e888904fe005447580110ada001446a87f30032096c1ac817d00f224841d184770ec600741798a4b02de001c00082f3017a03f41bb827b0b6e1bf44ac834107fa289c24a84c309aa1364230401d80020054475825b02fa248423b83a300f203f4022837704f61bf41938a27100e01ac230401b800208b4444827f0022183c40f8019000a03f400a88eb11aa1fcc12d8359001a02544a5889505c2006c489809f08fa2ffc0c486fd0e0a24844b586c907c62afc021821907da0a74236823900a9006e0008019001a252c1168005012a2254170888904fe005447580110ada207c07e88d50fe6096c1ac844102fa01e449083a308ee))) (q (q (ReplayFast.packedGroup 3 0x23543f9803f007a008c385876100de00bc00184d90ede010446b805080470054116827f0012002c07e87f312aa1ae4024804f0085003e0088022800f003c003401d8012252c33d8014801f019c07082710039000e001800e800300e4000401981f60062028c449001d013e06d800e8027004c007404d88520062025c7e3001d001600281a3003101260fc800e808f0fcc007402f800200bc007404594c2003a021c405000101062918000807f1344007403d897e003a01bc435001d00d60ed800080671534000403188e2003a016c0cb001d00ae222800e8053096c000402787460002012c4d3001d007e064800e800f) (ReplayFast.packedGroup 2 0x9fc00580fd11aa1fcc0078921006e00c40138023008a011c016802b0e461c2c3b08739005e00e444a832905d6000401a825d0d1a27343ba8089000600cc25983110e320b3201cc011012900ae00a822d001625544ae87b705ce00ac0da837912fe01ca011c0150022009c0188037045a09fc004800b01fa)) (q (ReplayFast.packedGroup 1 0x252c444822d002e008401488eb000e000400f804b004a1c144b98013124201341f68019000a1f84134803a800300540088009128a00844758017045a) (ReplayFast.packedGroup 0 0x3600242a1800d002a00244a58679002a00440048945003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486812 : (runProg 6 (evenMask 217) (s2486812,get4 s2486812 0) p2486812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h58 h60 h64 h84 h92 h110 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486812 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3941,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 (R u84 Z1016 84) 92),(R Z1957 u110 110),Z2841⟩,⟨⟨(R u7 Z339 7),Z4043,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1242 57),Z2250,Z3317⟩,⟨⟨Z540,Z4128,Z540,Z540⟩,Z1531,Z2434,Z3566⟩,⟨Z776,Z1727,Z2681,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3958,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1077,Z2049,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z392 1),Z4060,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1358,Z2271,Z3351⟩,⟨⟨Z602,(R Z4144 u60 60),Z602,Z602⟩,Z1548,(R u57 Z2497 57),Z3614⟩,⟨Z809,Z1765,(R Z2722 u61 61),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4008,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1141 7),Z2117,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z454,(R Z4076 u60 60),Z454,Z454⟩,(R u92 (R u84 Z1437 84) 92),Z2336,Z3432⟩,⟨⟨Z675,Z4160,Z675,Z675⟩,Z1577,(R (R Z2589 u113 113) u122 122),Z3663⟩,⟨Z884,Z1843,Z2776,Z3881⟩⟩,⟨⟨⟨Z264,Z4027,Z264,Z264⟩,(R Z1205 u20 20),Z2195,(R Z3237 u61 61)⟩,⟨⟨Z485,Z4106,Z485,Z485⟩,Z1507,Z2388,Z3472⟩,⟨(R u71 Z736 71),(R Z1627 u28 28),(R Z2643 u113 113),Z3718⟩,⟨(R Z940 u20 20),(R u101 Z1895 101),Z2799,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u37 (R u7 Z1974 7) 37),Z2855⟩,⟨⟨(R u7 Z343 7),(R Z4047 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1253 57),Z2255,Z3322⟩,⟨⟨Z553,Z4132,Z553,Z553⟩,Z1535,(R u64 Z2447 64),Z3572⟩,⟨Z788,Z1735,Z2685,Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1101,Z2054,(R u57 Z2926 57)⟩,⟨⟨Z410,Z4064,Z410,Z410⟩,(R Z1364 u28 28),Z2276,Z3373⟩,⟨⟨(R Z625 u5 5),Z4148,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1554,Z2541,Z3620⟩,⟨(R u1 Z823 1),Z1799,Z2757,Z3840⟩⟩,⟨⟨⟨Z154,(R Z4014 u60 60),Z154,Z154⟩,(R u71 Z1163 71),(R Z2141 u58 58),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,Z1447,Z2342,Z3437⟩,⟨⟨Z695,Z4164,Z695,Z695⟩,Z1584,(R Z2593 u122 122),Z3670⟩,⟨Z897,Z1865,Z2784,Z3888⟩⟩,⟨⟨⟨Z293,(R Z4031 u60 60),Z293,Z293⟩,(R u84 Z1215 84),(R (R Z2220 u105 105) u123 123),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z496,Z4110,Z496,Z496⟩,Z1512,Z2395,Z3501⟩,⟨(R u71 Z746 71),Z1646,Z2648,Z3733⟩,⟨(R u84 Z950 84),Z1905,Z2804,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3950,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1038,(R u101 (R u71 Z2000 71) 101),Z2862⟩,⟨⟨(R u71 Z364 71),Z4052,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1310 u28 28) u58 58),Z2261,Z3331⟩,⟨⟨(R Z570 u28 28),Z4136,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1540,(R (R Z2482 u110 110) u128 128),Z3578⟩,⟨Z797,Z1752,(R u84 Z2689 84),Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3976,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1124,Z2059,(R u57 Z3010 57)⟩,⟨⟨Z440,Z4068,Z440,Z440⟩,(R u92 (R u84 Z1422 84) 92),(R u37 Z2287 37),Z3385⟩,⟨⟨Z635,Z4152,Z635,Z635⟩,Z1558,(R Z2563 u58 58),Z3637⟩,⟨(R u65 Z849 65),Z1818,Z2764,Z3866⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4018,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1171 71),(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z472,Z4095,Z472,Z472⟩,(R Z1494 u89 89),Z2346,Z3445⟩,⟨(R Z703 u110 110),Z1597,Z2604,Z3706⟩,⟨(R u84 Z904 84),Z1870,Z2791,Z3898⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4035,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1221 84),Z2225,(R u64 Z3272 64)⟩,⟨⟨Z503,Z4116,Z503,Z503⟩,Z1516,Z2409,Z3524⟩,⟨Z761,(R u37 (R u1 Z1677 1) 37),(R (R Z2673 u20 20) u60 60),Z3754⟩,⟨(R u84 Z997 84),(R u37 Z1911 37),Z2817,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1054,Z2029,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z370 71),Z4056,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1314 u28 28) u58 58),Z2266,Z3335⟩,⟨⟨Z583,Z4140,Z583,Z583⟩,Z1544,(R Z2486 u128 128),Z3593⟩,⟨Z802,Z1758,(R u84 Z2693 84),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3999,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1129,(R u57 Z2074 57),(R u57 Z3014 57)⟩,⟨⟨Z450,Z4072,Z450,Z450⟩,(R u92 (R u84 Z1429 84) 92),(R u125 (R u101 Z2316 101) 125),Z3397⟩,⟨⟨Z659,Z4156,Z659,Z659⟩,Z1565,Z2580,Z3653⟩,⟨Z873,Z1834,Z2770,Z3875⟩⟩,⟨⟨⟨Z189,Z4022,Z189,Z189⟩,Z1182,Z2183,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z479,Z4099,Z479,Z479⟩,Z1503,Z2353,Z3454⟩,⟨(R u7 Z720 7),Z1606,Z2620,Z3712⟩,⟨Z917,(R u101 Z1889 101),Z2795,Z3906⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4039,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1226 84),Z2234,(R u64 Z3279 64)⟩,⟨⟨Z519,Z4123,Z519,Z519⟩,Z1520,Z2415,Z3546⟩,⟨Z771,Z1712,(R u84 Z2677 84),Z3762⟩,⟨(R u92 (R u84 Z1007 84) 92),(R u101 Z1934 101),Z2834,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1019 84),(R u37 (R u7 Z1962 7) 37),Z2843⟩,⟨⟨(R u7 Z340 7),Z4044,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1244 57),Z2251,Z3318⟩,⟨⟨Z544,Z4129,Z544,Z544⟩,Z1532,Z2435,Z3568⟩,⟨Z777,Z1728,(R u84 Z2682 84),Z3780⟩⟩,⟨⟨⟨Z61,Z3959,Z61,Z61⟩,Z1080,Z2051,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z398 1),Z4061,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1361,Z2273,Z3352⟩,⟨⟨Z605,Z4145,Z605,Z605⟩,Z1550,(R u57 Z2499 57),Z3615⟩,⟨Z811,Z1773,(R u101 Z2729 101),Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1146 7),Z2119,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z455,Z4077,Z455,Z455⟩,(R u92 (R u84 Z1438 84) 92),Z2339,Z3433⟩,⟨⟨Z677,Z4161,Z677,Z677⟩,Z1581,(R Z2590 u113 113),Z3665⟩,⟨(R u84 Z891 84),Z1844,Z2780,Z3882⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4028,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1209 84),(R (R Z2217 u105 105) u123 123),(R u125 Z3251 125)⟩,⟨⟨Z487,Z4107,Z487,Z487⟩,Z1508,Z2389,Z3477⟩,⟨(R u71 Z739 71),(R u92 Z1633 92),(R (R Z2644 u113 113) u123 123),Z3721⟩,⟨(R u84 Z944 84),(R u101 Z1896 101),Z2800,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),Z2856⟩,⟨⟨Z360,Z4048,Z360,Z360⟩,(R u57 Z1254 57),Z2256,Z3324⟩,⟨⟨Z559,Z4133,Z559,Z559⟩,Z1536,(R u64 Z2451 64),Z3574⟩,⟨Z791,Z1749,(R u84 Z2686 84),Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3970,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,Z2055,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),Z4065,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1365 u28 28),(R u37 Z2278 37),Z3375⟩,⟨⟨Z628,Z4149,Z628,Z628⟩,Z1555,Z2544,Z3632⟩,⟨(R u1 Z830 1),Z1813,Z2758,Z3841⟩⟩,⟨⟨⟨Z156,Z4015,Z156,Z156⟩,(R u71 Z1165 71),(R Z2143 u58 58),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z460,Z4089,Z460,Z460⟩,(R Z1469 u61 61),Z2343,Z3439⟩,⟨⟨(R Z700 u110 110),(R Z4165 u60 60),(R Z700 u110 110),(R Z700 u110 110)⟩,Z1585,Z2594,Z3689⟩,⟨(R u84 Z901 84),Z1866,Z2786,Z3889⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4032,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1217,(R Z2221 u123 123),(R u64 Z3266 64)⟩,⟨⟨Z497,(R Z4111 u60 60),Z497,Z497⟩,Z1513,Z2401,Z3505⟩,⟨(R u71 Z749 71),(R Z1656 u128 128),Z2650,Z3746⟩,⟨(R u84 Z952 84),(R u37 Z1907 37),Z2806,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),Z2011,(R u64 Z2874 64)⟩,⟨⟨(R u71 Z365 71),Z4053,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1311 u28 28) u58 58),Z2262,Z3332⟩,⟨⟨(R Z571 u28 28),(R Z4137 u60 60),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1541,(R Z2483 u110 110),Z3579⟩,⟨Z798,Z1753,Z2690,Z3793⟩⟩,⟨⟨⟨Z87,(R Z3977 u60 60),Z87,Z87⟩,Z1125,Z2060,(R u57 Z3011 57)⟩,⟨⟨Z441,Z4069,Z441,Z441⟩,(R u92 (R u84 Z1425 84) 92),(R u37 Z2291 37),Z3386⟩,⟨⟨(R Z651 u69 69),Z4153,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1559,(R Z2565 u58 58),Z3644⟩,⟨(R (R Z859 u89 89) u113 113),Z1822,Z2765,Z3868⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4019,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1172 71),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3158⟩,⟨⟨Z473,Z4096,Z473,Z473⟩,Z1500,Z2348,Z3446⟩,⟨(R Z704 u110 110),Z1598,Z2615,Z3707⟩,⟨(R u84 Z905 84),(R u37 Z1875 37),Z2792,Z3903⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4036,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1223,Z2227,(R u64 Z3273 64)⟩,⟨⟨Z509,Z4117,Z509,Z509⟩,Z1517,Z2411,Z3530⟩,⟨Z764,(R u37 (R u1 Z1678 1) 37),Z2674,Z3756⟩,⟨(R u92 (R u84 Z998 84) 92),(R u37 Z1913 37),Z2824,(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1073 u69 69),Z2030,(R Z2907 u128 128)⟩,⟨⟨Z386,Z4057,Z386,Z386⟩,(R u92 Z1326 92),Z2267,Z3337⟩,⟨⟨(R u92 Z584 92),Z4141,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1545,(R (R Z2487 u110 110) u128 128),Z3596⟩,⟨Z803,Z1760,(R u37 Z2710 37),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4001,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1132 7),(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨⟨Z451,Z4073,Z451,Z451⟩,(R u92 (R u84 Z1431 84) 92),(R u101 Z2317 101),Z3410⟩,⟨⟨Z665,Z4157,Z665,Z665⟩,Z1566,Z2583,Z3656⟩,⟨Z881,Z1839,Z2771,Z3876⟩⟩,⟨⟨⟨Z247,Z4024,Z247,Z247⟩,Z1184,Z2191,Z3211⟩,⟨⟨Z481,Z4100,Z481,Z481⟩,Z1504,Z2382,Z3456⟩,⟨(R u7 Z722 7),(R u64 Z1610 64),Z2626,Z3713⟩,⟨Z932,(R u101 Z1890 101),Z2796,Z3908⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4040,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1227 84),Z2236,(R u64 Z3280 64)⟩,⟨⟨Z526,Z4125,Z526,Z526⟩,Z1528,Z2418,Z3547⟩,⟨Z772,Z1723,Z2678,Z3763⟩,⟨(R u92 (R u84 Z1010 84) 92),(R u101 Z1937 101),Z2836,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),Z2847⟩,⟨⟨(R u7 Z341 7),Z4045,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1245 57),Z2252,Z3319⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,Z1533,(R u64 Z2438 64),Z3569⟩,⟨Z782,Z1732,(R u84 Z2683 84),Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3964,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1083,Z2052,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z402 1),(R Z4062 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1362 u28 28),Z2274,Z3357⟩,⟨⟨Z609,Z4146,Z609,Z609⟩,Z1551,(R u57 Z2503 57),Z3616⟩,⟨(R u1 Z814 1),Z1787,Z2753,Z3837⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,(R u7 Z1148 7),(R Z2138 u58 58),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z456,Z4078,Z456,Z456⟩,(R u92 (R u84 Z1440 84) 92),Z2340,Z3434⟩,⟨⟨Z678,(R Z4162 u60 60),Z678,Z678⟩,Z1582,(R (R Z2591 u113 113) u122 122),Z3666⟩,⟨(R u84 Z892 84),Z1852,Z2781,Z3883⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,Z1212,(R Z2218 u105 105),(R u125 Z3252 125)⟩,⟨⟨Z490,Z4108,Z490,Z490⟩,Z1509,Z2392,Z3498⟩,⟨(R u71 Z740 71),(R u92 Z1638 92),(R (R Z2646 u113 113) u123 123),Z3722⟩,⟨(R u84 Z947 84),(R u101 Z1901 101),Z2802,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1030,(R u101 (R u71 Z1997 71) 101),Z2858⟩,⟨⟨(R u71 Z361 71),Z4049,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1288,Z2257,Z3327⟩,⟨⟨(R Z567 u28 28),Z4134,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1538,Z2457,Z3575⟩,⟨Z794,Z1750,Z2687,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3971,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1119,Z2056,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),Z4066,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1366 u28 28),(R u37 Z2281 37),Z3382⟩,⟨⟨Z631,(R Z4150 u60 60),Z631,Z631⟩,Z1556,Z2548,Z3633⟩,⟨Z833,Z1814,Z2760,Z3854⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,(R u71 Z1167 71),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z467,Z4090,Z467,Z467⟩,(R Z1470 u61 61),Z2344,Z3441⟩,⟨⟨(R Z701 u110 110),(R Z4166 u60 60),(R Z701 u110 110),(R Z701 u110 110)⟩,Z1588,Z2598,Z3701⟩,⟨(R u84 Z902 84),Z1867,Z2788,Z3895⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4033,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1219 84),(R (R Z2222 u105 105) u123 123),(R u64 Z3267 64)⟩,⟨⟨Z499,Z4112,Z499,Z499⟩,Z1514,Z2404,Z3519⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),Z2653,Z3752⟩,⟨Z958,(R u37 Z1908 37),Z2807,Z3928⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,Z1050,Z2023,Z2882⟩,⟨⟨(R u71 Z368 71),Z4054,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1312 u28 28) u58 58),Z2263,Z3333⟩,⟨⟨(R Z572 u28 28),Z4138,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1542,(R (R Z2484 u110 110) u128 128),Z3589⟩,⟨Z799,Z1755,(R u84 Z2691 84),Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3978,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1126,(R u57 Z2067 57),(R u57 Z3012 57)⟩,⟨⟨Z443,Z4070,Z443,Z443⟩,(R u92 Z1427 92),(R u37 Z2294 37),Z3388⟩,⟨⟨Z652,Z4154,Z652,Z652⟩,Z1560,(R Z2566 u58 58),Z3647⟩,⟨Z864,Z1828,Z2766,Z3873⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4020,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1174 71),(R (R Z2169 u110 110) u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z476,(R Z4097 u60 60),Z476,Z476⟩,Z1501,Z2349,Z3449⟩,⟨(R u7 Z713 7),Z1600,Z2616,Z3708⟩,⟨(R u84 Z906 84),(R u37 Z1885 37),Z2793,Z3904⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4037,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1224,Z2230,(R u64 Z3274 64)⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1518,Z2412,Z3531⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),Z2675,Z3757⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u37 Z1915 37),Z2830,(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1075 u69 69),Z2035,(R Z2909 u128 128)⟩,⟨⟨Z387,Z4058,Z387,Z387⟩,(R (R Z1339 u89 89) u122 122),Z2268,Z3339⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,Z1546,(R u57 Z2490 57),Z3610⟩,⟨Z804,Z1761,(R u37 Z2716 37),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4002,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),(R u57 Z2080 57),(R u92 Z3098 92)⟩,⟨⟨Z452,Z4074,Z452,Z452⟩,(R u92 (R u84 Z1434 84) 92),Z2330,Z3424⟩,⟨⟨Z667,Z4158,Z667,Z667⟩,Z1571,Z2586,Z3658⟩,⟨Z882,Z1840,Z2772,Z3878⟩⟩,⟨⟨⟨Z259,Z4025,Z259,Z259⟩,Z1196,Z2193,(R u64 Z3221 64)⟩,⟨⟨Z483,Z4102,Z483,Z483⟩,Z1505,Z2383,Z3458⟩,⟨(R u7 Z723 7),(R u64 Z1616 64),(R (R Z2641 u113 113) u123 123),Z3715⟩,⟨Z935,(R u101 Z1891 101),Z2797,Z3909⟩⟩,⟨⟨⟨Z334,Z4041,Z334,Z334⟩,Z1228,Z2238,(R u64 Z3284 64)⟩,⟨⟨Z535,(R Z4126 u60 60),Z535,Z535⟩,Z1529,Z2420,Z3563⟩,⟨Z773,Z1724,Z2679,Z3775⟩,⟨(R u92 (R u84 Z1011 84) 92),(R u101 Z1938 101),Z2837,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,(R u37 (R u7 Z1973 7) 37),Z2850⟩,⟨⟨(R u7 Z342 7),Z4046,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1248 57),Z2254,Z3321⟩,⟨⟨Z551,Z4131,Z551,Z551⟩,Z1534,Z2439,Z3570⟩,⟨Z787,Z1734,Z2684,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3965,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1092,Z2053,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z405 1),Z4063,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1363 u28 28),Z2275,Z3372⟩,⟨⟨(R Z621 u5 5),Z4147,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1553,(R u57 Z2506 57),Z3619⟩,⟨(R u1 Z817 1),Z1788,Z2754,Z3839⟩⟩,⟨⟨⟨Z152,Z4013,Z152,Z152⟩,(R u7 Z1149 7),(R Z2140 u58 58),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z458,Z4085,Z458,Z458⟩,(R u92 Z1443 92),Z2341,Z3436⟩,⟨⟨Z690,Z4163,Z690,Z690⟩,Z1583,(R (R Z2592 u113 113) u122 122),Z3668⟩,⟨(R u84 Z894 84),Z1855,Z2783,Z3886⟩⟩,⟨⟨⟨Z290,Z4030,Z290,Z290⟩,(R u84 Z1213 84),(R (R Z2219 u105 105) u123 123),(R u125 Z3253 125)⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,Z1511,Z2394,Z3500⟩,⟨(R u71 Z745 71),(R u92 Z1644 92),Z2647,Z3724⟩,⟨(R u84 Z948 84),(R u101 (R Z1904 u69 69) 101),Z2803,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R u101 (R u71 Z1999 71) 101),Z2859⟩,⟨⟨(R u71 Z362 71),Z4050,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1309 u28 28),Z2260,Z3328⟩,⟨⟨(R Z569 u28 28),Z4135,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1539,Z2470,Z3577⟩,⟨Z795,Z1751,(R u84 Z2688 84),Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3973,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1123,Z2057,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4067,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2285 37),Z3384⟩,⟨⟨Z632,Z4151,Z632,Z632⟩,Z1557,(R Z2562 u58 58),Z3635⟩,⟨(R u65 Z843 65),Z1817,Z2762,Z3861⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4017,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1169 71),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z470,Z4092,Z470,Z470⟩,Z1487,Z2345,Z3443⟩,⟨⟨(R Z702 u110 110),Z4167,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1589,Z2601,Z3703⟩,⟨(R u84 Z903 84),Z1869,Z2790,Z3896⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4034,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1220 84),Z2223,(R u64 Z3268 64)⟩,⟨⟨Z500,Z4113,Z500,Z500⟩,Z1515,Z2406,Z3521⟩,⟨Z759,(R u37 (R u1 Z1672 1) 37),Z2659,Z3753⟩,⟨Z969,(R u37 Z1910 37),Z2811,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3953,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1051,Z2028,Z2901⟩,⟨⟨(R u71 Z369 71),Z4055,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1313 u58 58),Z2265,Z3334⟩,⟨⟨Z573,Z4139,Z573,Z573⟩,Z1543,(R (R Z2485 u110 110) u128 128),Z3591⟩,⟨Z800,Z1756,(R u84 Z2692 84),Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3979,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1128,(R u57 Z2070 57),(R u57 Z3013 57)⟩,⟨⟨Z444,Z4071,Z444,Z444⟩,(R u92 (R u84 Z1428 84) 92),(R Z2299 u61 61),Z3390⟩,⟨⟨Z654,(R Z4155 u60 60),Z654,Z654⟩,Z1564,(R Z2567 u58 58),Z3652⟩,⟨Z869,Z1832,Z2768,Z3874⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4021,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1175 71),Z2170,(R u125 Z3193 125)⟩,⟨⟨Z477,(R Z4098 u60 60),Z477,Z477⟩,Z1502,Z2351,Z3452⟩,⟨(R u7 Z716 7),Z1603,Z2618,Z3710⟩,⟨Z909,(R u37 (R Z1888 u5 5) 37),Z2794,Z3905⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4038,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1225 84),Z2232,(R u64 Z3278 64)⟩,⟨⟨Z514,Z4121,Z514,Z514⟩,Z1519,Z2414,Z3545⟩,⟨Z770,(R u101 (R u65 Z1698 65) 101),Z2676,Z3760⟩,⟨(R u92 (R u84 Z1005 84) 92),(R u101 Z1932 101),Z2833,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3957 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,Z2048,(R Z2910 u128 128)⟩,⟨⟨(R u1 Z389 1),Z4059,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1341,Z2269,Z3341⟩,⟨⟨Z599,Z4143,Z599,Z599⟩,Z1547,(R u57 Z2493 57),Z3613⟩,⟨Z805,Z1763,(R u37 Z2719 37),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4007,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),Z2086,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z453,Z4075,Z453,Z453⟩,(R u92 (R u84 Z1435 84) 92),Z2335,Z3425⟩,⟨⟨Z673,(R Z4159 u60 60),Z673,Z673⟩,Z1572,(R (R Z2588 u113 113) u122 122),Z3661⟩,⟨Z883,Z1842,Z2773,Z3880⟩⟩,⟨⟨⟨Z261,Z4026,Z261,Z261⟩,Z1197,Z2194,Z3231⟩,⟨⟨Z484,Z4105,Z484,Z484⟩,Z1506,Z2385,Z3469⟩,⟨(R u7 Z725 7),(R u64 Z1626 64),(R (R Z2642 u113 113) u123 123),Z3716⟩,⟨(R Z938 u20 20),(R u101 Z1892 101),Z2798,Z3910⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4042,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1239 57),Z2241,(R u64 (R Z3289 u60 60) 64)⟩,⟨⟨Z538,(R Z4127 u60 60),Z538,Z538⟩,Z1530,Z2432,Z3564⟩,⟨Z775,Z1726,(R u84 Z2680 84),Z3776⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u101 Z1941 101),Z2839,Z3939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486812 ok2486812)
