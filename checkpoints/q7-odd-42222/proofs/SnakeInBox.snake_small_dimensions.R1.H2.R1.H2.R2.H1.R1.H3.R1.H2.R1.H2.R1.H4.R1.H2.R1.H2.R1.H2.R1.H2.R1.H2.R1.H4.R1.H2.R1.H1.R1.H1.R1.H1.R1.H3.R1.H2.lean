import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 91882494582086001678942224) (lf 136354877866086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5839167571) (lf 111225344864161882050265136)) (node (node (lf 29138736029715) (lf 17046757502) (lf 29138736029715) (lf 29138736029715)) (lf 16711590041) (lf 14832853203) (lf 16980599003)) (node (node (lf 990879889489084556) (lf 11543371820) (lf 990879889489084556) (lf 990879889489084556)) (lf 105015911309487) (lf 1585320401457348640) (lf 3277079)) (node (node (lf 56628003282983) (lf 1597519) (lf 56628003282983) (lf 56628003282983)) (lf 972891882211819656) (lf 7315742763) (lf 3457353))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (lf 8855301943827497287824) (lf 12544200348022960848916) (lf 1007667)) (node (node (lf 116560313385109) (lf 131951596797976) (lf 116560313385109) (lf 116560313385109)) (lf 1126002723126591642) (lf 68725987057693) (lf 69827243663455)) (node (node (lf 14966579351) (lf 12080242740) (lf 14966579351) (lf 14966579351)) (lf 565315) (lf 6913024035) (lf 3227943)) (node (node (lf 26940786647049) (lf 16913031292) (lf 26940786647049) (lf 26940786647049)) (lf 1925339) (lf 68727060930605) (lf 3424597))) (node (node (node (lf 79791760533807327459983364) (lf 11543085063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3557072917) (lf 122610110881991) (lf 8121147447)) (node (node (lf 963857191877664902) (lf 123155772080156) (lf 963857191877664902) (lf 963857191877664902)) (lf 8389140509) (lf 121510330736797) (lf 1148553160883421374)) (node (node (lf 123705863954585) (lf 117659958689846) (lf 123705863954585) (lf 123705863954585)) (lf 97926681079912863791333380) (lf 1892455) (lf 3424565)) (node (node (lf 128655344124075) (lf 15435874383) (lf 128655344124075) (lf 128655344124075)) (lf 14832738445) (lf 139104127590605) (lf 3408225))) (node (node (node (lf 1433759) (lf 14227767303) (lf 1433759) (lf 1433759)) (lf 9076653868811560468630) (lf 123709622493385) (lf 16577650871)) (node (node (lf 7969714099905612644488) (lf 116559507521576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638576148511) (lf 140202833862875) (lf 3522821)) (node (node (lf 24741763391523) (lf 139650460008506) (lf 24741763391523) (lf 24741763391523)) (lf 8486466157489704943750) (lf 62129454243881) (lf 3350935)) (node (node (lf 11745452199) (lf 131955757547606) (lf 11745452199) (lf 11745452199)) (lf 53331750363153) (lf 132507192090855) (lf 3506535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106114751783081) (lf 138554572243056) (lf 106114751783081) (lf 106114751783081)) (lf 5839151123) (lf 132507192107185)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (lf 16711491737) (lf 14967070875) (lf 17114816699)) (node (node (lf 6375612447) (lf 125355869110316) (lf 6375612447) (lf 6375612447)) (lf 140200551866527) (lf 123710025212113) (lf 3424537)) (node (node (lf 88859811084653856798556166) (lf 14362001475) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 876621) (lf 16040960235) (lf 3195211))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 3557187619) (lf 121510599237829) (lf 13651140118577370775602)) (node (node (lf 30238247673875) (lf 92369446043676) (lf 30238247673875) (lf 30238247673875)) (lf 8389140539) (lf 123709890978005) (lf 69826438225983)) (node (node (lf 53328528793625) (lf 125356405981236) (lf 53328528793625) (lf 53328528793625)) (lf 1614019) (lf 59930162274341) (lf 3408169)) (node (node (lf 10920940892388331929636) (lf 117661166649416) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 7315529805) (lf 110016824881924623630434348) (lf 3359063))) (node (node (node (lf 756688309946753158) (lf 12214255623) (lf 756688309946753158) (lf 756688309946753158)) (lf 1499191) (lf 9076770979996205891734) (lf 7986798679)) (node (node (lf 13745439023113) (lf 136349911810076) (lf 13745439023113) (lf 13745439023113)) (lf 8388976669) (lf 8265136760400524181660) (lf 3195139)) (node (node (lf 123708011454621) (lf 131953610063926) (lf 123708011454621) (lf 123708011454621)) (lf 125908377247941) (lf 108203214782563847118569510) (lf 3359031)) (node (node (lf 129754184655018) (lf 17047347326) (lf 129754184655018) (lf 129754184655018)) (lf 909391) (lf 8855504637150434525356) (lf 3514795))) (node (node (node (lf 5435957257) (lf 15033171975) (lf 5435957257) (lf 5435957257)) (lf 16711606453) (lf 119311307448473) (lf 991350)) (node (node (lf 102815008792731) (lf 126455112319016) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672815) (lf 140202699612319) (lf 3227913)) (node (node (lf 29140078370853) (lf 12885549120) (lf 29140078370853) (lf 29140078370853)) (lf 44535120437257) (lf 66528037642341) (lf 3473729)) (node (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (lf 101553901283135817486237712) (lf 140203773485287) (lf 3391851)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 106114751766673) (lf 981902380739748034) (lf 132507124760752)) (node (node (lf 46732801187861) (lf 10201096216) (lf 46732801187861) (lf 46732801187861)) (lf 1116998272785121432) (lf 53332555817045) (lf 8389501021)) (node (node (lf 6375596055) (lf 138550008840236) (lf 6375596055) (lf 6375596055)) (lf 4362592289) (lf 1013431976714764448) (lf 3195163)) (node (node (lf 819750800968704134) (lf 15301640259) (lf 819750800968704134) (lf 819750800968704134)) (lf 12175328519692063703106) (lf 1941613) (lf 3342667))) (node (node (node (lf 22541129293829) (lf 3506559) (lf 22541129293829) (lf 22541129293829)) (lf 3691405331) (lf 972894631594852500) (lf 2056403)) (node (node (lf 47832447000599) (lf 102265050841116) (lf 47832447000599) (lf 47832447000599)) (lf 3959791645) (lf 121510733455517) (lf 14093884496544365527102)) (node (node (lf 53330676293661) (lf 138550545711156) (lf 53330676293661) (lf 53330676293661)) (lf 46734412161093) (lf 13134568224772871192612) (lf 3522857)) (node (node (lf 96768366002312) (lf 131954818023496) (lf 96768366002312) (lf 96768366002312)) (lf 7315628109) (lf 139104127639781) (lf 3490135))) (node (node (node (lf 253969) (lf 12886007872) (lf 253969) (lf 253969)) (lf 65425170161703) (lf 119311441764553) (lf 16712130791)) (node (node (lf 1261025489527685140) (lf 100066832859176) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35738356244535) (lf 69825498701915) (lf 3285391)) (node (node (lf 8264866511433774596240) (lf 105565599039546) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1630279) (lf 135255433986214) (lf 3506487)) (node (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (lf 1958095) (lf 62129856929839) (lf 3424613))) (node (node (node (lf 14026940557) (lf 15435874311) (lf 14026940557) (lf 14026940557)) (lf 12282306713) (lf 136904298930329) (lf 2056315)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 106115691405487) (lf 9371954918370892693662) (lf 3260687)) (node (node (lf 55528894308389) (lf 125357211287616) (lf 55528894308389) (lf 55528894308389)) (lf 12101532530700077023240) (lf 66527500738601) (lf 3178821)) (node (node (lf 35737416605737) (lf 138553498501216) (lf 35737416605737) (lf 35737416605737)) (lf 132506252353737) (lf 9372022478413690945710) (lf 3162479)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375485) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 132504104607913) (lf 51132995510293) (lf 974931)) (node (node (lf 117110136316053) (lf 117657945423896) (lf 117110136316053) (lf 117110136316053)) (lf 855786745484361882) (lf 68725987057749) (lf 16980590812)) (node (node (lf 10671579287) (lf 105565196386356) (lf 10671579287) (lf 10671579287)) (lf 12953575585) (lf 6913040483) (lf 3178785)) (node (node (lf 57727112241189) (lf 16107044931) (lf 57727112241189) (lf 57727112241189)) (lf 1925325) (lf 68727060930661) (lf 3260753))) (node (node (node (lf 22541666230281) (lf 10469212167) (lf 22541666230281) (lf 22541666230281)) (lf 12550856883) (lf 12618104422856248672326) (lf 2023543)) (node (node (lf 84023517546408279781031942) (lf 109961632350236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362510365) (lf 139103322218701) (lf 1148555360443678942)) (node (node (lf 53330676293649) (lf 12214362166) (lf 53330676293649) (lf 53330676293649)) (lf 55530236715013) (lf 15839568068) (lf 3178801)) (node (node (lf 10994736881380318609451) (lf 14228774996) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14832738501) (lf 132507057823949) (lf 3277149))) (node (node (node (lf 1302673) (lf 13422362631) (lf 1302673) (lf 1302673)) (lf 11437512780695877238806) (lf 123709622509721) (lf 17114783959)) (node (node (lf 10268893321) (lf 13087604776) (lf 10268893321) (lf 10268893321)) (lf 69823350956087) (lf 69825364451415) (lf 3416479)) (node (node (lf 2886000675) (lf 117660227125306) (lf 2886000675) (lf 2886000675)) (lf 98531217821735768159698950) (lf 66527500755045) (lf 3277117)) (node (node (lf 7449468967) (lf 139652204838996) (lf 7449468967) (lf 7449468967)) (lf 62128917192781) (lf 69826438324327) (lf 3359079))) (node (node (node (lf 11879587985) (lf 16643981319) (lf 11879587985) (lf 11879587985)) (lf 12953493657) (lf 6376104027) (lf 8523833435)) (node (node (lf 86322065875085) (lf 105564659515436) (lf 86322065875085) (lf 86322065875085)) (lf 106115691372703) (lf 53332690051105) (lf 3358995)) (node (node (lf 1368103) (lf 138551351017536) (lf 1368103) (lf 1368103)) (lf 972891882211819716) (lf 66527500509225) (lf 3342663)) (node (node (lf 62126769446953) (lf 136354743648356) (lf 62126769446953) (lf 62126769446953)) (lf 8265082710607389065360) (lf 62129856716849) (lf 3309935))))) (node (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 91882494649641645491191824) (lf 138553901154406) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6107603027) (lf 13577312605488510795824)) (node (node (lf 46730922074131) (lf 85772107743256) (lf 46730922074131) (lf 46730922074131)) (lf 12953395353) (lf 16846135515) (lf 16980598971)) (node (node (lf 990879889489035404) (lf 116559775957036) (lf 990879889489035404) (lf 990879889489035404)) (lf 105015911309471) (lf 1585320401457250336) (lf 3326231)) (node (node (lf 56628540153895) (lf 1695939) (lf 56628540153895) (lf 56628540153895)) (lf 972891882211803272) (lf 7449960547) (lf 3490121))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (lf 1466419) (lf 1531274456545656852) (lf 811091)) (node (node (lf 116560313417877) (lf 136349643374616) (lf 116560313417877) (lf 116560313417877)) (lf 4362559541) (lf 68725718556749) (lf 69826975227999)) (node (node (lf 14966841503) (lf 116560312827956) (lf 14966841503) (lf 14966841503)) (lf 581699) (lf 7181459491) (lf 3309863)) (node (node (lf 57727112224777) (lf 17047249022) (lf 57727112224777) (lf 57727112224777)) (lf 1053962173398220994) (lf 68726792429645) (lf 3473749))) (node (node (node (lf 79791760605864921497911300) (lf 11543830572) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1387137825643986964) (lf 9076798002144061571270) (lf 8523800679)) (node (node (lf 963870386419851398) (lf 125354795368476) (lf 963870386419851398) (lf 963870386419851398)) (lf 3557138461) (lf 139103053717661) (lf 9408965512754617893054)) (node (node (lf 123708011454623) (lf 123157516910646) (lf 123708011454623) (lf 123708011454623)) (lf 117111747322053) (lf 108203214782563847118798918) (lf 3473717)) (node (node (lf 1417261) (lf 16107044943) (lf 1417261) (lf 1417261)) (lf 663631) (lf 139104127590573) (lf 3440993))) (node (node (node (lf 927837191354318982) (lf 14228185172) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953510069) (lf 136904298930389) (lf 2039929)) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (lf 69823216705591) (lf 140202833862871) (lf 3547567)) (node (node (lf 29139809902627) (lf 12885450816) (lf 29139809902627) (lf 29139809902627)) (lf 1646665) (lf 66527500755017) (lf 3375425)) (node (node (lf 16040452267) (lf 136353804124246) (lf 16040452267) (lf 16040452267)) (lf 62127843385361) (lf 140203907735783) (lf 3539303)))) (node (node (node (node (lf 1589382) (lf 3359091) (lf 1589382) (lf 1589382)) (node (lf 132503030849705) (lf 138555109113976) (lf 132503030849705) (lf 132503030849705)) (lf 14430150867) (lf 132507124990160)) (node (node (lf 29138736029701) (lf 100065759117336) (lf 29138736029701) (lf 29138736029701)) (lf 864791196094234776) (lf 14698569883) (lf 16846250171)) (node (node (lf 2080595991) (lf 126455380754476) (lf 2080595991) (lf 2080595991)) (lf 7084410014100092207262) (lf 123710025212065) (lf 3473689)) (node (node (lf 88859811120685952352403462) (lf 14362894422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 745539) (lf 16846266603) (lf 3244363))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (lf 3557187603) (lf 121510330671253) (lf 2056439)) (node (node (lf 47830433718291) (lf 94568469331996) (lf 47830433718291) (lf 47830433718291)) (lf 3959857197) (lf 139103322218715) (lf 14093884496544902529118)) (node (node (lf 53330676293663) (lf 126455917625396) (lf 53330676293663) (lf 53330676293663)) (lf 1630403) (lf 13134568226422340206660) (lf 3424553)) (node (node (lf 10920940888539839889416) (lf 123158724870216) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 5436448781) (lf 110016824868412175078228012) (lf 3408215))) (node (node (node (lf 95118293082253) (lf 12214919222) (lf 95118293082253) (lf 95118293082253)) (lf 34638307680279) (lf 9076798002144061472918) (lf 7986798647)) (node (node (lf 18143619768329) (lf 138548935098396) (lf 18143619768329) (lf 18143619768329)) (lf 11658900736126495326236) (lf 9298167940976811278492) (lf 3227907)) (node (node (lf 123705863905425) (lf 136351656640566) (lf 123705863905425) (lf 123705863905425)) (lf 954875284611965122) (lf 135255904018630) (lf 3408183)) (node (node (lf 1062946280693907596) (lf 117661971955796) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1712335) (lf 9298226494919463764140) (lf 3539297))) (node (node (node (lf 5436219409) (lf 15033491552) (lf 5436219409) (lf 5436219409)) (lf 12953510057) (lf 136903762026649) (lf 8121139304)) (node (node (lf 120409073885339) (lf 131952670539816) (lf 120409073885339) (lf 120409073885339)) (lf 69823216672799) (lf 140202699579551) (lf 3162383)) (node (node (lf 24741763391493) (lf 116561118134336) (lf 24741763391493) (lf 24741763391493)) (lf 12101532530700077023300) (lf 62129454227529) (lf 3506497)) (node (node (lf 35737416622121) (lf 126458870415456) (lf 35737416622121) (lf 35737416622121)) (lf 123709085556937) (lf 140203773452463) (lf 3178861)))) (node (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (lf 132504104607917) (lf 1744981) (lf 132506990543024)) (node (node (lf 46732801122309) (lf 13087473688) (lf 46732801122309) (lf 46732801122309)) (lf 1531963) (lf 68725987057755) (lf 1711436586065690716)) (node (node (lf 86441664369572614550798358) (lf 139649520484396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362477601) (lf 1013431976714698912) (lf 3277083)) (node (node (lf 1384489) (lf 15302418532) (lf 1384489) (lf 1384489)) (lf 1695949) (lf 62129722712165) (lf 3178833))) (node (node (node (lf 40133315338245) (lf 3539327) (lf 40133315338245) (lf 40133315338245)) (lf 3959840803) (lf 990909030104334484) (lf 2056371)) (node (node (lf 47832446984211) (lf 105563585773596) (lf 47832446984211) (lf 47832446984211)) (lf 8389091373) (lf 139103053766813) (lf 14093884494345342271550)) (node (node (lf 35736342700049) (lf 139650057355316) (lf 35736342700049) (lf 35736342700049)) (lf 55530505183301) (lf 13134568226422339960868) (lf 3195179)) (node (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (lf 14027432133) (lf 130307900350637) (lf 3539287))) (node (node (node (lf 385041) (lf 1597447) (lf 385041) (lf 385041)) (lf 11437260579116744491030) (lf 136903762043093) (lf 16712130775)) (node (node (lf 1261021641035644936) (lf 102265856147496) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 69823350956091) (lf 69825498701911) (lf 3293443)) (node (node (lf 8265006124671624773776) (lf 13087752250) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 56630687899719) (lf 1108016365720617126) (lf 3522871)) (node (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 1712209) (lf 69826572574823) (lf 3457381))) (node (node (node (lf 10805715081) (lf 15436144742) (lf 10805715081) (lf 10805715081)) (lf 16711606441) (lf 136903761928345) (lf 8523849851)) (node (node (lf 51129237020685) (lf 98967589650476) (lf 51129237020685) (lf 51129237020685)) (lf 106115691405471) (lf 9371950412022486253726) (lf 3293455)) (node (node (lf 55528088969221) (lf 126456722931776) (lf 55528088969221) (lf 55528088969221)) (lf 12101532530700077006856) (lf 57731139051561) (lf 3195205)) (node (node (lf 26941055115281) (lf 139653010145376) (lf 26941055115281) (lf 26941055115281)) (lf 123709085524113) (lf 1974385) (lf 3211631)))) (node (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 132503030800529) (lf 1531274456545771588) (lf 974899)) (node (node (lf 117110136348821) (lf 123155503644696) (lf 117110136348821) (lf 117110136348821)) (lf 1126004372998078634) (lf 53332555767837) (lf 139105000063196)) (node (node (lf 12819095707) (lf 12080144436) (lf 12819095707) (lf 12819095707)) (lf 12953460897) (lf 7181475939) (lf 3391779)) (node (node (lf 26940786663433) (lf 16107724912) (lf 26940786663433) (lf 26940786663433)) (lf 1794255) (lf 62129722662989) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 10470088732) (lf 40133852274697) (lf 40133852274697)) (lf 102266796671155) (lf 12618104422856248672278) (lf 8523817079)) (node (node (lf 118209782161559) (lf 10469629980) (lf 118209782161559) (lf 118209782161559)) (lf 8389140533) (lf 123709890863261) (lf 1148555360443678910)) (node (node (lf 87045020344130017658339344) (lf 13087719478) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55531042086981) (lf 1876164) (lf 3309873)) (node (node (lf 102816082665643) (lf 14362001487) (lf 102816082665643) (lf 102816082665643)) (lf 15906480325) (lf 132507057823917) (lf 3318163))) (node (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (lf 11437512784544503480342) (lf 136903762043081) (lf 17114783927)) (node (node (lf 10805780629) (lf 109962437656616) (lf 10805780629) (lf 10805780629)) (lf 69823350956079) (lf 69825364418591) (lf 3449251)) (node (node (lf 6644097059) (lf 125356808634426) (lf 6644097059) (lf 6644097059)) (lf 127008023060679) (lf 57731273498697) (lf 3309885)) (node (node (lf 7449600047) (lf 123159664394326) (lf 7449600047) (lf 7449600047)) (lf 53331750395921) (lf 69826438324271) (lf 3408231))) (node (node (node (lf 14027071633) (lf 16644104312) (lf 14027071633) (lf 14027071633)) (lf 16711688373) (lf 6241869851) (lf 8523833403)) (node (node (lf 121506572230805) (lf 11543273516) (lf 121506572230805) (lf 121506572230805)) (lf 140200686117047) (lf 53332689952801) (lf 3490067)) (node (node (lf 30239321546787) (lf 139650862661696) (lf 30239321546787) (lf 30239321546787)) (lf 7969930299079227113608) (lf 108807751488355205487820872) (lf 3375433)) (node (node (lf 62125695639569) (lf 138553766936676) (lf 62125695639569) (lf 62125695639569)) (lf 8855378520966094717072) (lf 62129722499121) (lf 3342703))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 106114751783085) (lf 139653412798566) (lf 106114751783085) (lf 106114751783085)) (lf 5704933395) (lf 13577312605488242360368)) (node (node (lf 46732801122323) (lf 92369177608216) (lf 46732801122323) (lf 46732801122323)) (lf 16711688361) (lf 14832853147) (lf 17114816747)) (node (node (lf 2214846487) (lf 117659287601196) (lf 2214846487) (lf 2214846487)) (lf 140200551866551) (lf 1585320401323032608) (lf 3375385)) (node (node (lf 56628540137507) (lf 14227767363) (lf 56628540137507) (lf 56628540137507)) (lf 647245) (lf 7449960491) (lf 3539273))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (lf 3691421747) (lf 119311307530437) (lf 811059)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 4362559533) (lf 105180088500219139439820828) (lf 69826975227967)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 680003) (lf 1876069) (lf 3326247)) (node (node (lf 57727649128457) (lf 13422420040) (lf 57727649128457) (lf 57727649128457)) (lf 5436448837) (lf 68726792429613) (lf 3490133))) (node (node (node (lf 110512261177481) (lf 12080021511) (lf 110512261177481) (lf 110512261177481)) (lf 12148170901) (lf 8191327264458147414166) (lf 8523800663)) (node (node (lf 1253401) (lf 126454307012636) (lf 1253401) (lf 1253401)) (lf 8389042221) (lf 139103053652125) (lf 3162371)) (node (node (lf 123705863938201) (lf 125356540198966) (lf 123705863938201) (lf 123705863938201)) (lf 125907840344261) (lf 108203214782563847118798886) (lf 3506485)) (node (node (lf 97318390292621) (lf 16107823216) (lf 97318390292621) (lf 97318390292621)) (lf 647239) (lf 130307497500845) (lf 3473761))) (node (node (node (lf 2214731785) (lf 14362001415) (lf 2214731785) (lf 2214731785)) (lf 12282405033) (lf 123709622493337) (lf 8121139304)) (node (node (lf 10404224882845128286226) (lf 123156577386536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216705583) (lf 140202833862815) (lf 3178761)) (node (node (lf 55528088969251) (lf 13087801408) (lf 55528088969251) (lf 55528088969251)) (lf 44535120453701) (lf 66527500754985) (lf 3408193)) (node (node (lf 16040452263) (lf 138552827412566) (lf 16040452263) (lf 16040452263)) (lf 62128917192721) (lf 132507192058031) (lf 3211625)))) (node (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 132504104607919) (lf 139654889193596) (lf 132504104607919) (lf 132504104607919)) (lf 14698586323) (lf 132507124990128)) (node (node (lf 46730922074117) (lf 102264782405656) (lf 46730922074117) (lf 46730922074117)) (lf 1116992775226982552) (lf 9224371956933029675162) (lf 16846119099)) (node (node (lf 6375596059) (lf 131952938975276) (lf 6375596059) (lf 6375596059)) (lf 1581121) (lf 1013431976714764496) (lf 3490073)) (node (node (lf 127005875314855) (lf 15033172035) (lf 127005875314855) (lf 127005875314855)) (lf 876611) (lf 15906726059) (lf 3260747))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 990910679573217476) (lf 2023635)) (node (node (lf 30238650343447) (lf 98966515908636) (lf 30238650343447) (lf 30238650343447)) (lf 3959857181) (lf 123709890977949) (lf 14093884496544902529086)) (node (node (lf 35736342732825) (lf 131953475846196) (lf 35736342732825) (lf 35736342732825)) (lf 1728707) (lf 13134568226422340206628) (lf 3457321)) (node (node (lf 10920940892388331929608) (lf 125357748158536) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 6241755205) (lf 132507057873125) (lf 3424599))) (node (node (node (lf 112711552966797) (lf 12483354682) (lf 112711552966797) (lf 112711552966797)) (lf 30239992635415) (lf 9076798001593970114710) (lf 7986667575)) (node (node (lf 18143619751945) (lf 94569274638376) (lf 18143619751945) (lf 18143619751945)) (lf 11658900732827557789724) (lf 1826911) (lf 3252619)) (node (node (lf 123708011454617) (lf 138550679928886) (lf 123708011454617) (lf 123708011454617)) (lf 1026932878649893058) (lf 135255904018598) (lf 3424567)) (node (node (lf 129754184654988) (lf 123159530176596) (lf 129754184654988) (lf 129754184654988)) (lf 1695943) (lf 1957999) (lf 3375461))) (node (node (node (lf 82209907429036952849055752) (lf 15301640199) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12953510041) (lf 136904298930377) (lf 991336)) (node (node (lf 119857371906203) (lf 136350717116456) (lf 119857371906203) (lf 119857371906203)) (lf 96114251527134608856825886) (lf 8265145767599913156766) (lf 3211535)) (node (node (lf 55528357437477) (lf 117660629778496) (lf 55528357437477) (lf 55528357437477)) (lf 12101424440460528091144) (lf 62129454227497) (lf 3522881)) (node (node (lf 62125695688745) (lf 131956428636256) (lf 62125695688745) (lf 62125695688745)) (lf 132505178579145) (lf 8855513644349823500462) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (lf 132503030833297) (lf 51132995624981) (lf 1007735)) (node (node (lf 99516339658901) (lf 109961363914776) (lf 99516339658901) (lf 99516339658901)) (lf 94905178124557991190806554) (lf 68725718605909) (lf 139105000063196)) (node (node (lf 10805829783) (lf 100067638165556) (lf 10805829783) (lf 10805829783)) (lf 1441187619047604256) (lf 1013431976446263456) (lf 3326235)) (node (node (lf 26940786663461) (lf 15435874371) (lf 26940786663461) (lf 26940786663461)) (lf 1679555) (lf 68726792478821) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 10200743943) (lf 22541666164741) (lf 22541666164741)) (lf 12282405043) (lf 990910679573102740) (lf 1728691)) (node (node (lf 47832447049751) (lf 10469531676) (lf 47832447049751) (lf 47832447049751)) (lf 8389091357) (lf 139103322218709) (lf 140204578693311)) (node (node (lf 53328528744465) (lf 102266795671606) (lf 53328528744465) (lf 53328528744465)) (lf 55531042054213) (lf 15839568068) (lf 3309867)) (node (node (lf 58827831861283) (lf 138551887888456) (lf 58827831861283) (lf 58827831861283)) (lf 14832771277) (lf 139104127639725) (lf 3359067))) (node (node (node (lf 9961593105864873607174) (lf 1105987) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11437512784544503578662) (lf 123709622509769) (lf 16712130743)) (node (node (lf 1261025489527685128) (lf 105564391079976) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356211759) (lf 53332690001951) (lf 3326211)) (node (node (lf 8265006124671624741008) (lf 13893058618) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 98530627489893313900199942) (lf 1108016365720617126) (lf 3359035)) (node (node (lf 7449468971) (lf 136353669906516) (lf 7449468971) (lf 7449468971)) (lf 53331750395977) (lf 62129856897071) (lf 3506533))) (node (node (node (lf 11879456905) (lf 16107044871) (lf 11879456905) (lf 11879456905)) (lf 16711606425) (lf 8265118743802991411352) (lf 8389615707)) (node (node (lf 88521223397517) (lf 100067101294636) (lf 88521223397517) (lf 88521223397517)) (lf 140200686117051) (lf 1843297) (lf 3326223)) (node (node (lf 55528894341157) (lf 131954281152576) (lf 55528894341157) (lf 55528894341157)) (lf 114912455614661) (lf 66528037642281) (lf 3227973)) (node (node (lf 62125695672361) (lf 126459138850916) (lf 62125695672361) (lf 62125695672361)) (lf 132505178546321) (lf 62129856946225) (lf 3244399)))) (node (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 132504104607889) (lf 1531274456545771540) (lf 1007715)) (node (node (lf 98966516727957) (lf 125354526933016) (lf 98966516727957) (lf 98966516727957)) (lf 1126004372998078618) (lf 68725987057741) (lf 16980476124)) (node (node (lf 14966579355) (lf 13087703092) (lf 14966579355) (lf 14966579355)) (lf 106115624206496) (lf 6778806307) (lf 3522851)) (node (node (lf 57727649128487) (lf 16644595832) (lf 57727649128487) (lf 57727649128487)) (lf 1794243) (lf 62129722662957) (lf 3375445))) (node (node (node (lf 40134926016521) (lf 11274616839) (lf 40134926016521) (lf 40134926016521)) (lf 1482805) (lf 12618104419007622332438) (lf 8121147495)) (node (node (lf 118209782210711) (lf 116558702215196) (lf 118209782210711) (lf 118209782210711)) (lf 4362444829) (lf 139103322218653) (lf 1148555360443547838)) (node (node (lf 87046201075363972919820304) (lf 109963377180726) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55531042021381) (lf 15839568068) (lf 3375413)) (node (node (lf 129205167038635) (lf 15033172047) (lf 129205167038635) (lf 129205167038635)) (lf 13758931085) (lf 139104396091597) (lf 3342687))) (node (node (node (lf 1302663) (lf 1105999) (lf 1302663) (lf 1302663)) (lf 12282388647) (lf 119311441666201) (lf 16577781975)) (node (node (lf 14563877013) (lf 11274936360) (lf 14563877013) (lf 14563877013)) (lf 69823350956063) (lf 105784551419033653416149022) (lf 3482023)) (node (node (lf 6644129827) (lf 131953878499386) (lf 6644129827) (lf 6644129827)) (lf 7896134315035445444742) (lf 57731273498665) (lf 3326269)) (node (node (lf 91277957943850287122169894) (lf 125358687682646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 62127843418129) (lf 69826438291503) (lf 3424615))) (node (node (node (lf 82814444134824463330082835) (lf 16912449543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148088985) (lf 104576584825608357357961242) (lf 17114833147)) (node (node (lf 720662262378037388) (lf 13087637548) (lf 720662262378037388) (lf 720662262378037388)) (lf 140200686117039) (lf 53332555735073) (lf 3211543)) (node (node (lf 56627600613411) (lf 13422362691) (lf 56627600613411) (lf 56627600613411)) (lf 936859236700815496) (lf 108807751456828358694338600) (lf 3408201)) (node (node (lf 62126769446929) (lf 139653278580836) (lf 62126769446929) (lf 62126769446929)) (lf 8855446076609906966672) (lf 13577312605488510992464) (lf 3375473))))) (node (node (node (node (node (lf 548899) (lf 3506545) (lf 548899) (lf 548899)) (node (lf 132503030849709) (lf 136355548954736) (lf 132503030849709) (lf 132503030849709)) (lf 6107619411) (lf 13577312604388730732592)) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (lf 16711688345) (lf 14967070931) (lf 17114816731)) (node (node (lf 4228128799) (lf 123156845821996) (lf 4228128799) (lf 4228128799)) (lf 140200551866543) (lf 123710025212121) (lf 3408153)) (node (node (lf 56628540203047) (lf 14228676692) (lf 56628540203047) (lf 56628540203047)) (lf 630851) (lf 109412288176133265261609002) (lf 3162443))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (lf 3959857203) (lf 117112149942421) (lf 679987)) (node (node (lf 17044108140563) (lf 139648178307096) (lf 17044108140563) (lf 17044108140563)) (lf 4362559517) (lf 105181121517887267174711324) (lf 69826975096895)) (node (node (lf 35736342749209) (lf 123157382692916) (lf 35736342749209) (lf 35736342749209)) (lf 811075) (lf 57731139018789) (lf 3375401)) (node (node (lf 10920688686960707141640) (lf 116561655005256) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6241787981) (lf 110016382146554406048989228) (lf 3539285))) (node (node (node (lf 110512261243017) (lf 12080701492) (lf 110512261243017) (lf 110512261243017)) (lf 12148162708) (lf 9076798002144061571222) (lf 8523800631)) (node (node (lf 18143619768341) (lf 131951865233436) (lf 18143619768341) (lf 18143619768341)) (lf 8389042205) (lf 9298167940976811344076) (lf 3187075)) (node (node (lf 106113677893777) (lf 126456051843126) (lf 106113677893777) (lf 106113677893777)) (lf 125908377215173) (lf 108203214755541699262988326) (lf 3522869)) (node (node (lf 96768634470540) (lf 16912449615) (lf 96768634470540) (lf 96768634470540)) (lf 778319) (lf 139104127393965) (lf 3490145))) (node (node (node (lf 3288473609) (lf 14362402902) (lf 3288473609) (lf 3288473609)) (lf 12282405017) (lf 136903762026697) (lf 8121139304)) (node (node (lf 10404368998033204142098) (lf 125355600674856) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705567) (lf 140202699612375) (lf 3211529)) (node (node (lf 55528894275619) (lf 109964048269376) (lf 55528894275619) (lf 55528894275619)) (lf 40136939708425) (lf 57731273269289) (lf 3440961)) (node (node (lf 16040583343) (lf 139652339056726) (lf 16040583343) (lf 16040583343)) (lf 101553310987325458780586000) (lf 140203907735727) (lf 3228009)))) (node (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (lf 106114751766697) (lf 14698602707) (lf 1085498367919390896)) (node (node (lf 46732801155093) (lf 105563317338136) (lf 46732801155093) (lf 46732801155093)) (lf 1116998272919339160) (lf 1810525) (lf 2072701)) (node (node (lf 4228112407) (lf 136350985551916) (lf 4228112407) (lf 4228112407)) (lf 4362592305) (lf 8302034753247350751392) (lf 3522841)) (node (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (lf 876635) (lf 16040943787) (lf 3293515))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (lf 3691405347) (lf 990910679573217428) (lf 2023603)) (node (node (lf 47830836387863) (lf 100066027552796) (lf 47830836387863) (lf 47830836387863)) (lf 8389091381) (lf 139103053766869) (lf 14093884496544902398014)) (node (node (lf 53328528777241) (lf 136351522422836) (lf 53328528777241) (lf 53328528777241)) (lf 1613893) (lf 13134550210374361710628) (lf 3506473)) (node (node (lf 10920940892388331913224) (lf 126457259802696) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 7315497029) (lf 139104396091627) (lf 3473751))) (node (node (node (lf 139271) (lf 12885426183) (lf 139271) (lf 139271)) (lf 34638307581975) (lf 123709622509781) (lf 17114800375)) (node (node (lf 10330320810210796666888) (lf 98967321215016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1564735) (lf 53332690034775) (lf 3260675)) (node (node (lf 123708011454609) (lf 139650191573046) (lf 123708011454609) (lf 123708011454609)) (lf 1026937276964839618) (lf 130857387475110) (lf 3473719)) (node (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (lf 1827023) (lf 69826572574827) (lf 3391845))) (node (node (node (lf 10805715085) (lf 15301927012) (lf 10805715085) (lf 10805715085)) (lf 16711688375) (lf 123709622395033) (lf 16712122584)) (node (node (lf 119859250970779) (lf 138549740404776) (lf 119859250970779) (lf 119859250970779)) (lf 106115691405495) (lf 9371954918371161129118) (lf 3244303)) (node (node (lf 29139809902597) (lf 123158187999296) (lf 29139809902597) (lf 29139809902597)) (lf 12101532526851584983048) (lf 66527500738633) (lf 3547567)) (node (node (lf 62126769446959) (lf 136354475212896) (lf 62126769446959) (lf 62126769446959)) (lf 123709085556881) (lf 9372026984762365821102) (lf 3342701)))) (node (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (lf 106114751733905) (lf 46734814781461) (lf 974947)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (lf 105015911211163) (lf 53332555767885) (lf 16980590828)) (node (node (lf 14966595743) (lf 102266661453876) (lf 14966595743) (lf 14966595743)) (lf 12953575601) (lf 1013430876934635680) (lf 3522847)) (node (node (lf 22542605918217) (lf 15436636262) (lf 22542605918217) (lf 22542605918217)) (lf 1794253) (lf 59930565189677) (lf 3244369))) (node (node (node (lf 40133852209157) (lf 10201653272) (lf 40133852209157) (lf 40133852209157)) (lf 12550840499) (lf 1761367) (lf 137455463973042)) (node (node (lf 84023517438318590189256710) (lf 13087506460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362510381) (lf 123709890928797) (lf 140204310257855)) (node (node (lf 53330676293657) (lf 105565330604086) (lf 53330676293657) (lf 53330676293657)) (lf 46734143692805) (lf 1933541) (lf 3457327)) (node (node (lf 10994736874783114616866) (lf 139651399532616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15906513101) (lf 139104396091621) (lf 3178845))) (node (node (node (lf 1187975) (lf 1597575) (lf 1187975) (lf 1187975)) (lf 11437512784544503578646) (lf 136904298930391) (lf 17114783975)) (node (node (lf 1261025489527668744) (lf 11274838056) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738356211743) (lf 69825498701855) (lf 3350935)) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (lf 98531217785703672605851654) (lf 62129454243941) (lf 3391803)) (node (node (lf 4228243495) (lf 138552693194836) (lf 4228243495) (lf 4228243495)) (lf 62127843418185) (lf 69826572574767) (lf 3539301))) (node (node (node (lf 14026940553) (lf 16107233392) (lf 14026940553) (lf 14026940553)) (lf 12953493673) (lf 9150593986187843240088) (lf 8523833451)) (node (node (lf 121506840682651) (lf 102266124582956) (lf 121506840682651) (lf 121506840682651)) (lf 106115691372719) (lf 53332690051153) (lf 3490065)) (node (node (lf 55528894275589) (lf 136352327729216) (lf 55528894275589) (lf 55528894275589)) (lf 114912455598217) (lf 62129453998121) (lf 3227975)) (node (node (lf 35737416572945) (lf 131956697071716) (lf 35737416572945) (lf 35737416572945)) (lf 132506252353681) (lf 62129856913457) (lf 3285391)))) (node (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (lf 7084346957107568115856) (lf 1531270608053633044) (lf 1007699)) (node (node (lf 116558702772373) (lf 126454038577176) (lf 116558702772373) (lf 116558702772373)) (lf 1126004372998013082) (lf 53332555702301) (lf 2089087)) (node (node (lf 12819095703) (lf 109963242962996) (lf 12819095703) (lf 12819095703)) (lf 1597507) (lf 7181492323) (lf 3211559)) (node (node (lf 57727112241161) (lf 16912449603) (lf 57727112241161) (lf 57727112241161)) (lf 1925315) (lf 68727060930637) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 11275395112) (lf 40134926082057) (lf 40134926082057)) (lf 3557187621) (lf 12618104422856248573974) (lf 8121147479)) (node (node (lf 819742003801809030) (lf 117658213859356) (lf 819742003801809030) (lf 819742003801809030)) (lf 8389140525) (lf 139103053717709) (lf 1148555359906676926)) (node (node (lf 106113677910173) (lf 116560447045686) (lf 106113677910173) (lf 106113677910173)) (lf 97926090784102505085681668) (lf 15839568068) (lf 3391797)) (node (node (lf 128654538801323) (lf 15301640271) (lf 128654538801323) (lf 128654538801323)) (lf 15906611405) (lf 139104396091565) (lf 3375457))) (node (node (node (lf 1433735) (lf 1695879) (lf 1433735) (lf 1433735)) (lf 12282290327) (lf 136903762043033) (lf 16577781943)) (node (node (lf 14563942553) (lf 13892911144) (lf 14563942553) (lf 14563942553)) (lf 34638576148527) (lf 123710025195735) (lf 3514795)) (node (node (lf 87650737709102135901454371) (lf 138550948364346) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8486430125394151096454) (lf 62129454243913) (lf 3277119)) (node (node (lf 16040468655) (lf 126458199326806) (lf 16040468655) (lf 16040468655)) (lf 62128917192777) (lf 110620845065368920025317422) (lf 3457383))) (node (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 16711590057) (lf 14967087323) (lf 16980599019)) (node (node (lf 990879889489084564) (lf 109962706092076) (lf 990879889489084564) (lf 990879889489084564)) (lf 140200686117023) (lf 1585320401457348688) (lf 3227927)) (node (node (lf 30239724216359) (lf 13423370312) (lf 30239724216359) (lf 30239724216359)) (lf 972888033719779464) (lf 7449976939) (lf 3424585)) (node (node (lf 91880723694654925561987088) (lf 131956831289446) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1728595) (lf 13577312605488510992432) (lf 3408241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb5c21d862704ad 0x151226ac0b509aa 0x952507c1870baa 0x28460c185450c4a) (w 0xc72509c3350835 0x1a1c1d14a158292 0x205439c46858d0a 0x15410087398dd6)) (q (w 0x286640e873e942f 0x1b5250dc74904ad 0x1d0236ac0090dae 0x164429b47418db6) (w 0x1b2c408878a943b 0x91a50fc0090722 0x16dc29b4a2180fe 0x289640e879e9447))) (q (q (w 0x6c23b6c6e30ed9 0x1f4a513c02d03d2 0x28ae3a18a29900a 0x1b2e00486cd0d95) (w 0x15436488170dd9 0x204c3b346cd8012 0x216c4bf800a945b 0x28be414874892ff)) (q (w 0x20a43ec4a318ec6 0x206e40e881a9467 0x14da51ac6df0f49 0x28e647f8a378b76) (w 0x1b5e02a86d70de9 0x12c0e646f58ef2 0x151431282589477 0x26c1234a3d8c96)))) (q (q (q (w 0x1bac40a86e4947f 0x18a2372c0550086 0x28d43a2480b9016 0x290e40e87069483) (w 0x102c221473f8e7e 0x1d1e3718746948b 0x291e25d84ad0745 0x8540e680710c25)) (q (w 0x20a43b142158b76 0x292e2c886969493 0x1eb2526c40d0c6d 0x29464168a4f9026) (w 0x1d320c6c18d0aa1 0x294e416874d9026 0x20b252ac6830c6d 0x209a52bc7dd1026))) (q (q (w 0x4c42804a599052 0x1b8c3a94a5b8936 0x1f7640987dc8ea7 0x1ff2413ca49104d) (w 0x16242a54a4994b2 0x297e205844894bb 0x1dac3e3c7c90f8d 0x298e261869894c3)) (q (w 0x10ba532c3bb0d39 0x109429d4a67896e 0x29a6328866e884b 0xe4437688170f11) (w 0x20a43824a6b80aa 0x29b606887498e92 0x3b2537c8290ff9 0x28bc3934a71823a))))) (q (q (q (q (w 0x1efa53ac25914e7 0x1e842114a7794b2 0x21340054a798db6 0x204c3e84a7b92a6) (w 0x11a433489d48fa3 0x26e40314a7d88e6 0xa0c4bb49b990c6 0x15643334a7f8512)) (q (w 0x236441f800a9503 0x2a0e2e1853691b3 0x14ea542c3450a79 0x205c3994a87868e) (w 0x2a262e186968e67 0x26740054a8b8d06 0x266c005499d90f6 0x205c3884a8d90ee))) (q (q (w 0x2a3e1ad85508e23 0x259642889650015 0xe041bf83b307f9 0x2a46200841e87fb) (w 0x1f0a051c0a301c1 0xecc1a746db8db6 0x1a5a549c38106fe 0xca429d4a958b7e)) (q (w 0x1b643ff8606952f 0x19a236cc5330f9e 0x20743e74a998c7e 0x210c47e800a8f9f) (w 0x826104806291fb 0x2a6e3cf881d0ffd 0x2a761e583cd0701 0x153254fc6dd0e85)))) (q (q (q (w 0x20143d14aa18ca2 0xbcc0314aa38fa6 0xca4195837e85e7 0x1aea553c00b154b) (w 0x90a554c2fb0cb6 0x1a0c14e4aab844a 0x20dc449800a955b 0x2abe40288209127)) (q (w 0x2ac6328865306c1 0x2a54bca970015 0x1974224491d923a 0x19f434a4ab386b6) (w 0x2ade2f186ba956b 0x2ae61dd83b90d29 0x1a72307c5910c1d 0x193c3374abb8b7e))) (q (q (w 0x2afe3208666957b 0x2292431c8630015 0x290420f4ac18576 0x1f6653787d89587) (w 0x18a537c4990a09 0x19a2562c2fd05fe 0x20ec0054ac78c82 0x2b2625e86989077)) (q (w 0x20ea48ec8471239 0x18fc4e5483b916e 0x22de234845d14fa 0xe8a431c98710c5) (w 0x29f633f89878d02 0x263e435898f0015 0xd1c21a4acb828a 0x2b3e04b80e0959b)))))) (q (q (q (q (q (w 0x2472568c2891339 0x1aba569c83b0572 0xbc41794ad589a6 0x107c30c866885e7) (w 0x186c33448b7916e 0x1e9436f87450486 0x1a2450646df916e 0x102c21747a58d06)) (q (w 0x24ec00548b78986 0x2a9c563884a9277 0x3c48e82710dbe 0x2b440168011001a) (w 0x138c32c86bc84e3 0x260e4c1800a8dbf 0x24d649a82ab11e9 0x9f4019827112fd))) (q (q (w 0x9c627286bc8067 0x224a180c3010535 0xe42017c02f0066 0x27c12340338f12) (w 0x2b5e1ad844c95a3 0x2b6620184950841 0xbe018802f11b1 0xa72180c1bb0601)) (q (w 0xc0403180e90606 0x191c17182568607 0x1e8640987a095b7 0x15e43364add903e) (w 0x186c31086ae95bf 0x1acc30a86b095c3 0x1ac6200843a8c2b 0x1ace08e848909dd)))) (q (q (q (w 0x2b8e03380650629 0xb642e985611421 0x16f44c34ae58c8e 0x261e34e86990b5e) (w 0x2b9e0fe83e50c0d 0x14b2574c8170d91 0xd6c2244aeb8a32 0x1e1c1c840bb8176)) (q (w 0x18ec33346c78d8e 0x87410680628f0f 0x2ade33e8ab6843b 0x18a576c35b0a95) (w 0x18ec334420b8416 0x16c62d8853695df 0x1d7a578c40d0865 0xe8a3afc6f10fee))) (q (q (w 0xa72579c3bf0b1a 0x1ea257ac23905de 0x118c21a47a99052 0x12bc5784af7896a) (w 0x1a5c1dc8a7c95e3 0x159c0d54987930e 0x60c0d44a7d8306 0x8412c4af98aba)) (q (w 0x60c12a4afb803e 0x19445474afd8c96 0x2c0632e8a8e95ff 0x2c0e2bb83df06e1) (w 0x14e2582ca2d0e11 0x1f2438645398b76 0x268c440800a8e1b 0x5fc16f8254960f))))) (q (q (q (q (w 0x13602681cc85bf 0x1ee41c886d10f19 0x5ae0b581ae8da3 0x2c1a3c6c5c70d39) (w 0x158c3354b098cfa 0x2c36047841e9617 0x19ba587c03f01ad 0x2c4e3158b1188da)) (q (w 0x108a58ac12f161d 0xcd45484b17866a 0x2c6e22d866e9633 0x2c762978623083d) (w 0x34258fc4730cdd 0x15ac2994b21826e 0x13e40684b23866a 0x2c9628c852a89f3))) (q (q (w 0x1e7a593c7cf0e51 0x2014385479f9486 0xe42521c0d70e5a 0x19044a7478b8f16) (w 0x2cae1ef85049653 0xc54596ca2d0efd 0x2cbe1ef813706e6 0x6bc18a8a2d0e55)) (q (w 0x2cc65308504945b 0x1caa599c0891629 0x18fc335472b9026 0x1e4c40a86ea966b) (w 0x1b743964b3780aa 0x2ce608e80ee8dbb 0x18c421680dd0865 0x2cf6235866e9677)))) (q (q (q (w 0x2cfe1a985190a85 0x1c3a376c6ed00a9 0x204c38446e38dc6 0x1c3e55787d28e13) (w 0x7fe0ff873900a9 0x1ce6108820500c5 0x95a3e9c3530a8d 0x1cb2557c0b10c9a)) (q (w 0x189c20e472d953e 0xcd45924a9f8486 0x2d060b88aaa964b 0x2d0e05680a90d99) (w 0x10725a2c61f0839 0x148450f4b478932 0x2a8c295451f8a3e 0x2d2e3e185049693))) (q (q (w 0xdc25a6c635048d 0x130c2174b4f87c2 0x2d4e112825896a3 0x14b25aac5910d35) (w 0x14642ae8af9164e 0x5c42b681ae96af 0x2d6e11b824696b3 0x25ea3c8c7910721)) (q (w 0x290420e4b5d8576 0x2d7e51987269483 0x253a5b0c74901a9 0x253a5b1c9e70c9a) (w 0x1eb25b2ca050c96 0x1eb628086db8db6 0x2d9e32b85e30a95 0x34a374c8110dd1))))))) (q (q (q (q (q (q (w 0x15a43324b698162 0x2db60e7825496d7 0x223bac8110ee9 0x1aba362c8150d8a) (w 0x207c3494b6f8ce6 0x101c267843896e3 0x2dce2c781be899f 0x14d25bac84d00c5)) (q (w 0x178c2a64b77865e 0x179c3064b798cae 0x2df61ef860696f7 0x131a4c5c98b0015) (w 0x10f25bfc395073a 0x8e414e4b818802 0xf441e586109707 0x16b62d68536970b))) (q (q (w 0x1afe360862b0d7d 0xe02104c2170411 0xde210bc0250056 0x239a360c3290656) (w 0x18a5c3c17502d2 0x2bb217bc2f905ee 0x17342a54aed8cba 0xb3c2e686ac9713)) (q (w 0x2e3631d8b069717 0x184c1df85890745 0x265c0054b8f8c22 0x2e465bf800a932f) (w 0x10725c9c84b1275 0xcbc29d4b958802 0x14ba5ccc423172f 0x6a25cdc623082e)))) (q (q (q (w 0xc72396c2430e5a 0x2e765628063040a 0xc725cfc2f50639 0xe740054ba1859e) (w 0xd3e194834e873b 0x131a360c6c1171d 0xa721c9c3930736 0x2e421cdc483090a)) (q (w 0x2bf2242c68f0826 0x5c44844b8f844a 0x19a431d8b289747 0x17342a94b29958a) (w 0xa7c31982988aa7 0xa7e1ad8b668533 0x1bc25d2cb3510cd 0x1d7c02a46f18fee))) (q (q (w 0x7b40fd82ed85da 0x2e9e12081ae8ebf 0x5e40c18b011215 0x19741ad844a9753) (w 0x2eb6163883a9757 0x1116222862d0895 0x112e16382af1161 0x22c60bc85cd0a9d)) (q (w 0x71a50dc8291435 0x28407e4297852e 0xbcc0748299038a 0x844102814900c6) (w 0x1a3c4288b90975f 0x205438c4b918826 0x15409d87198dd6 0x131c1df804c8277))))) (q (q (q (q (w 0x13fc1b284389763 0x1c6638c805486cb 0xa743178b730d75 0x83410e80e90532) (w 0x106a106c68905ea 0x13645354bb39736 0x2b1c5c94bb589b6 0x2ee617a8b06976f)) (q (w 0x19aa106c20d173d 0x29041214bbb8ade 0x2906334861b0c32 0xbbc11c839b1761) (w 0x27da5d8c68f0826 0x14f45208bbd82e2 0x4fc07480fd00fe 0x81410888eb00c6))) (q (q (w 0x123c5d88213041e 0xf041df83b90726 0xbbc11c839b098e 0x13207ec68f0826) (w 0x3f443b83938426 0xbbc1cd84c7077e 0x3f6209868f0472 0x21321e0c2af12c1)) (q (w 0x3f400584c7855e 0x1a3c2098b7f176e 0x15d433640fd9722 0x2e0c07b831c8a7b) (w 0x8e417782610c56 0x12142638029004e 0x227207bcb91176e 0x2e92263c88502e2)))) (q (q (q (w 0x8e417782610cc2 0x20fc2ba82af109a 0x83c24280270052 0x2edc5c880fd01ee) (w 0x1a2c0de829a81ef 0x2bcc0e340fd8472 0x254c17b804b039a 0xbbc2568955109a)) (q (w 0x3f45234485855e 0x266e4cd895d1483 0x234c523c5750f0d 0x291c46f496192c2) (w 0x285246fc9c51392 0x25545ba4485890a 0xbbc17c82af138b 0x196c342827085f3))) (q (q (w 0x18c5d7895312c2 0x266c25d8413047a 0x81410882f904da 0x9c62428213041e) (w 0x9c442b8a411099 0x1214102821105f2 0x1a1634486ba84e3 0xf444aa88df0cb6)) (q (w 0x81410882f904e2 0xabc2428213041e 0x3de5db80f712ca 0xa4440865b04c1) (w 0x11fc35e4271804e 0x3dc5d642f98906 0x40207bc2c511fa 0x1fca14bc04b052e)))))) (q (q (q (q (q (w 0xe442ef8789102e 0x1e26345829a890b 0x202a426c0850d99 0x284081480b9052) (w 0xa5e14b82f291bf 0x3ba3aac8290ea9 0x1640258101073a 0x3dc4b28b29052e)) (q (w 0x254e57789a2852f 0xc72361c4cd0d85 0x27da14bc965052e 0x6aa4aac5710aea) (w 0x9b414b49618306 0x24ea14bc98312ca 0x1b24004493b958e 0x266e05889588d93))) (q (q (w 0x12c181868912a5 0x2c11c80a10206 0xa5c07b8413047a 0xbec18e42979276) (w 0x2594334863b0782 0xa5e4c182971276 0xc0e0048ae90df9 0x1c041e0c6f100a9)) (q (w 0x1004058843a8de3 0xb1c14b883a9277 0x254e4c9800a852f 0x174c4c9c5190a89) (w 0x1ace1e786b29347 0xd7a4e4c1e316e5 0xf442f8435f8656 0xd76195835c8be3)))) (q (q (q (w 0x13c21b0c32b06c1 0xf3c27644f1879e 0x13ce1e784f289db 0xd322f7c3d10bdd) (w 0xcb4208434d8652 0xf3e1e784ee8823 0x17b20c8c0290321 0x9c05f43d187a2)) (q (w 0x30e01380c2817f 0xfe2060c0270181 0xf2c1fd43f98796 0x12601280488797) (w 0x2ac21a5c3290695 0x7c05b43fb8656 0x2e600f80b8816f 0xd521f3c3c307cd))) (q (q (w 0x8c1ab43558046 0xd66011835886af 0x10a020c01d0081 0xc8419f4043803a) (w 0x13761e384dc867f 0xd02277c3c90bbd 0xf0c1f443418642 0x626010818887d3)) (q (w 0x2b6a0c5c0210315 0x8e418045df845a 0x17b61098b9e8603 0x2a02507c64b141d) (w 0x743724a158c7a 0x29065528a928dcb 0x147a4c3c329130d 0xf24242451f864e))))) (q (q (q (q (w 0x135632684d4890b 0x1b02523c01f1685 0x7e43af46c1970a 0x8362f6820c8ebf) (w 0x222f6c6cf0011 0x1b8400c40098da6 0x1b3e37780548033 0x152369c6eb00a9)) (q (w 0x1bdc03640558de6 0x1b8637d807c80db 0x44a03ec6f900f9 0x1c6c0af41138e2e) (w 0x57e38e815e8dd7 0xe420eec73703b9 0x1ed423e43918f1e 0x161e3f4858688fb))) (q (q (w 0x18a2377c80d0c51 0x20a403e4629901e 0x11f6414847c80fb 0x1f7a379c8050f01) (w 0x201440146f7900a 0x77640281dc8df3 0x1ec237dc7c90f05 0x1f2403647178f92)) (q (w 0x1b863e486e080db 0x1baa38dc81d0ead 0x20742c346eb903a 0x1bbe40e86ee8b0f) (w 0x1cc238ec8130efd 0x1dbc00c47318ede 0x44e3b781128033 0x1fc20afc76f02bd)))) (q (q (q (w 0x20543694737902a 0x1d5e40b87728da7 0xca364c8170d91 0x20443bb4033902e) (w 0x1bfe40886fe8edf 0x1f9a390c8110e41 0x1fdc3cc47739022 0x17b63fb85ec8eef)) (q (w 0x152004c7bb0011 0x1eec1c840558f76 0x1c0e3b087028723 0x1c9238ac7610e29) (w 0x1d843ae47258ec2 0xca6194800a8ebb 0x2a1cac3950015 0xe7c005432d865a))) (q (q (w 0xc7e18f800a873f 0x2a195c32b0015 0x2604005476190a6 0x2e4d0800a8eff) (w 0xd521d1c8570745 0xc8c1ab43558646 0xd66191835886af 0xd5a1aac3c506a9)) (q (w 0xf141ac4357878a 0x1e0642f898286b3 0xd721afc3cd06bd 0xf341b0435d879a) (w 0xf361e683fa86c3 0xcaa18fc855063d 0x6c3b0432b8056 0x1d8642e877e87f7)))))))) (q (q (q (q (q (q (q (w 0x254a1d1c85f0745 0x21cc4cb477f90de 0x1e3e433898a8f07 0x24ea005c87f0015) (w 0x197c0c647998c9a 0x1ed63c080628f63 0x9523ddc3290865 0x89412b47c9844a)) (q (w 0x22a40b888c28fbf 0x1fa631a84328fcf 0xbcc03180e90531 0x1b2a102c2050422) (w 0xd7a3f8c2290456 0x1fde22284470cba 0x1d2a246c68d0919 0x1b5c3de48039432))) (q (q (w 0x30e08c80c28f7b 0x201646e88d70d99 0xd2a406c64704a9 0x203e29d85370776) (w 0xd62408c5910a59 0x6aa37ac3c50dea 0x20020b0c17b02c2 0x181a409c6070e56)) (q (w 0x1c245a5481583ea 0x207619b8422902f 0x20a606987490bbd 0x214e0bf817b148d) (w 0x2c0a2a9c5530d59 0xa9c41d4857807e 0x95246eca7b10bf 0x191c11685df10a6)))) (q (q (q (w 0x1064282493b85c6 0x15dc1ef8b0f06e6 0x17342a64953807e 0xa9447e49818d5a) (w 0x262e09b89529307 0x254a4c1c98314f5 0x263a4a9c71d0f8e 0x4dc26685138a26)) (q (w 0x181c18a86af07a6 0x1d3437c8763105a 0x17ba4cbc74f145e 0x11342aa83cf00c2) (w 0x1e3c3c1817908ae 0x2abc57e8255014a 0xcac323822d0bbe 0x1dfc0fc856d132e))) (q (q (w 0x19bc32382d1151a 0x2c242c885bf0b86 0x19c433e867f0d02 0x1a6434e86310c56) (w 0x26861ec8a6a932f 0x27fa549c1f91519 0x265c4494aa58a9a 0x13ba4cbc98314f6)) (q (w 0x7542c280550ff2 0x75633d86ad052a 0xfc0fc8577165d 0x265e4cb800a8ff3) (w 0x19ba558c2a314f5 0x265c4ce4adb88ae 0x95452986ac932f 0x2ba6323817f0bae))))) (q (q (q (q (w 0x2472579c633048d 0x2cbe4b28b2984f6 0x6ba5a1c4050839 0xcf449d803903f6) (w 0x2a942b685330642 0x1ab40bc83c70b9a 0x28a457e87c90d5e 0x1d0c5178a590dba)) (q (w 0x1dfc0b882430e7a 0x16442df85c30c56 0x191c116869d0d32 0x23f2552c08f0cf6) (w 0x218c5528b4b8556 0x2dce5848698954b 0x2a403e4aa5954a 0xd40d5407d880a))) (q (q (w 0x2a941718b7296eb 0x265e4cb8893165e 0x2a9601f8577035d 0x2cbe01c813501ad) (w 0x2dfe26884d714d5 0x6dc5c1c0e70529 0x1541e087350e26 0x200e4018242836f)) (q (w 0x2b6a4cbc9971339 0x265c53d4adb8ca6 0x15cc19a8b1c932f 0x1e6427c841c970b) (w 0x4a40bf86f489f3 0x15dc58781ab1606 0x1bec36e8b2f007e 0x90c3a287430e1a)))) (q (q (q (w 0x1b7401f8a7d011e 0x2e4604782430e86 0x20025d2c5190a8d 0x28d427c4bad8e3a) (w 0x1cf43a287a90e1a 0x2e9227cc0b10802 0x2e9632581830aba 0xd5e367876f06ad)) (q (w 0x1ab24cbc9970015 0x2b525d7c6430ba6 0xd441b54ad58c8a 0x173429a854b065e) (w 0x1be430386050b22 0xcb431b4bb18de6 0x2f062e78032977f 0x2f0e2c885cd0bfd))) (q (q (w 0x2f1624884970f21 0x1b625e3c3350a5d 0x1b660fa859d07be 0x2f263558a510871) (w 0x2f2e0428093143d 0x2f362a581e50321 0x14ba5e7c35b1602 0x7942f74bd1865e)) (q (w 0x25025e9c54b0aa2 0xe7c2f74bd595aa 0x2c042a58029031e 0x4dc4c7418f86b6) (w 0x154412f844897af 0x1c244c5425f8c62 0x1dac3e387670e3a 0x2f6613489269317)))))) (q (q (q (q (q (w 0x2b525edc67b175d 0x126c20e4bdd8cf6 0xf3c2214bdf8112 0x1b8c4a940bd817a) (w 0x18144048801100e 0x2894211495387be 0x2f8e3d4870497c3 0x2c6a5efca2517bd)) (q (w 0x262c18a4b1b8ca6 0x23024c5c1f9026e 0x14b25f2c137025a 0xb4c56a4be782da) (w 0x9a448e4be98cf6 0x265c5f6cb9317d7 0x1c1c5128b1697df 0x2fce1348b9297e3))) (q (q (w 0x2cca5fac7cf0ef9 0x2fde044849b17e2 0x2fe61f486c70f25 0x2fee28c855d0a59) (w 0x1b3a521ca4316b1 0x2e25fec2db05ba 0x1bdc3a14bff89ae 0x1d8c52c86149803)) (q (w 0x2f605e84489807 0x301600f801d01a5 0x2e8a603ca8311f9 0x16fc5464ba382d2) (w 0x302e1378b929813 0x9bc49e4c0d92ca 0x982608c967181f 0x3032609c179014a)))) (q (q (q (w 0x189c5864c159562 0x1f543a38a350486 0x2fba60bc52f0fae 0x17fa4cbc997182a) (w 0x1641104bef9492 0x103c31b405980c2 0xb9e17386ae881f 0x305630284fb0c29)) (q (w 0x306620184910839 0x306e2c9851b0a59 0x307628185f90c29 0x307e2e986430d55) (w 0x62a4cbc9971339 0x1dc0244c218e42 0x308e1bf807786f2 0x30962ef87491641))) (q (q (w 0x27a24cbc99711b1 0xca613c9071506 0x30a660d85330676 0x19ec17285d70d59) (w 0x17fc1ec8bc085cb 0x135c1734bc18c0e 0xc9c40542e78cf6 0xf1c3554c2b864a)) (q (w 0x1c6409e4c2d8792 0x41c08486ae827b 0x107c1d683408213 0x1dc43648405083a) (w 0x2e238cc6d30dda 0xc0e20084050606 0x100c24884d108f9 0x30be26980b888fb))))) (q (q (q (q (w 0x1a6a618c2a31239 0x19745e74c338b86 0xc94190841e979f 0x30de57e81d4986b) (w 0x107a61cc6c90e3d 0x140a61dc41d075a 0x1d6a61ec3c3078e 0x9c45df40098012)) (q (w 0x14b43ba83408eb7 0x170c4fb47978f2e 0xe9c1d28422987f 0xf0c1e486049883) (w 0x31161f485049887 0x311e00f801d01a9 0x1402624c5210a8d 0x8b449c4c4b8922))) (q (q (w 0x74c3564c4d9856 0x2f041f286ec989f 0x4cc06b4bc18c0e 0x5942964c518072) (w 0xbac17486ec98a7 0x315e16786ba98ab 0x242262cc1e90639 0x30fa62dc90d0b6e)) (q (w 0x16dc5464c3f8b7e 0x7ce0f981ae98bb 0x2dca62ecc5d0efd 0x16dc34a4b7395de) (w 0x265e5b9899698bf 0x2a59bcb3707cd 0x20c20f4997932e 0x14a43c886d5080a)))) (q (q (q (w 0xca5b9c59b0b26 0x30a660d8c290b36 0x6b2170c2e104ad 0x17442ff4c139826) (w 0xe40c581ac8ba3 0x6bc0ab81ac98c3 0x319651b891098c7 0x319e01a8173035d)) (q (w 0x95a609cc1301a9 0x5aa634c25510a6 0x197456b416b806a 0x2e5e5cb8b0c95af) (w 0x29aa635ca831199 0x31b64df899110da 0x31be6028c3514d5 0x106a629c51d18a5))) (q (q (w 0x1a4a638c3250642 0xa52251c4a30b3e 0x12920aec80b02ba 0x2b406a44a58da2) (w 0x176c356459f8252 0x169c1c887ec8da3 0x80e39d82028723 0x169e15482af1231)) (q (w 0x289419e81731639 0x147436547ed8f9e 0x7b42e84b1d8f16 0x31ce31185468ba3) (w 0xb8611680ad05c1 0x2e0a16fc22d05bd 0x146c29545858b0a 0x2e860f48ba09707))))))) (q (q (q (q (q (q (w 0x140263ac1d30909 0x2f9a082c1050222 0x101420f41118a36 0x28ee1088a3a98ef) (w 0x1afa47cca3711f1 0x29e440f4c79859e 0x31ee1958b6694f3 0xb8c57e8a5317b5)) (q (w 0x1c7440f4c7d845a 0x12641ef869306e6 0x2f745298aae98ff 0x31fa5eec2e3045a) (w 0x16642b6803f066a 0x7941d085ee98ff 0xd6c2a58551017a 0xe862c1880a83cb))) (q (q (w 0xf146218bad06e1 0x29e434945838786 0x193c5884a798932 0x320e52486049903) (w 0x15442a585eb0321 0x1c5c3a84c858ca2 0xfc42368516990f 0x322e3cf80d29913)) (q (w 0x2f363288bcd0aa1 0x29aa5f3c5a517cd 0x32362118c190662 0x323e32284d30d55) (w 0x1f0a648c2130639 0x315c12a4c938e12 0x192c0c185450b9a 0x325652485fc98af)))) (q (q (q (w 0x18742958bf506e5 0xfc2cc8c7f066a 0x1eb43cc4c7f87be 0x32662718a44992f) (w 0x1c5c57e86270871 0x151c3f187e10ea6 0x10e264dc64b0306 0x18943118afd190e)) (q (w 0x326e32585671936 0x327611782310d91 0x5b40fa859d16ad 0x2bc05586cc993f) (w 0x4462cb81108157 0x10b22cbc6210d59 0x1bdc3a74ca1869a 0x60c57e85491947))) (q (q (w 0x305e0b88c16994b 0x329e1aa876f0f15 0x188c561cac30485 0x305e0b88c170c4a) (w 0x32a611282d904ad 0x1e62105c21b0415 0x2b0a10dcaaf190e 0x90a561c00f0022)) (q (w 0x7840df4cab82ee 0x2c5c5518532837f 0x2912656c3350ae6 0x169a657c65308a6) (w 0x1da2658c95104d2 0xaa453d4cb38df2 0x29426687f6996b 0x297652e8536996f))))) (q (q (q (q (w 0x2a9265ccab90699 0x1bcc3e24cbb83f2 0x32fe25a8698997b 0x261e2db89870a69) (w 0x34264dc3531935 0x19f431b4cc1825e 0x2f8c0684cc38c9e 0x1aa42814cc58876)) (q (w 0x1d9c3e18605062a 0x35c38587090df2 0x7e401f83df0aee 0x1e7c06846a9826e) (w 0x23c60b4cc7883a 0x1f5c3988aa4982f 0x14ac551841a9993 0x333638b87449997))) (q (q (w 0x333e04784f91681 0x107421c8a250f55 0x34a668c49b0802 0xb2a669c2590e92) (w 0x260b1816f0012 0x323a165c4530cdd 0x1c5c41684390c3e 0x1f762a187e10fba)) (q (w 0x14bc1b781970a8d 0x1ebc3e786f30dee 0x4dc18a47e18f56 0x335e512841c99ab) (w 0x19ba3cfc79f1641 0x336e3288cd988ce 0x337634084af0d31 0x181266fc59d0bfd)))) (q (q (q (w 0x1ae2670c3df0aee 0x298418a4ce3899a 0x1334167850314c3 0x1f82672c6b90d76) (w 0x2f2a3f0c55b0a32 0x31a25e5c491092e 0x10fa673c6270c32 0x209c66a4ce986a2)) (q (w 0x10ec30f8ad4904f 0x2fee0b88bfa99d7 0x17c2676c0871629 0x77e309860b03be) (w 0x10ea305c6230a61 0x33be0588aaf0c4e 0x29aa4d0c3e51341 0x102c2164cf18cf2))) (q (q (w 0xb6c0f7831499e7 0x150c519877a99eb 0x100421c4cf786d6 0x33c633b8cf099f3) (w 0x175c0f78c830c29 0x28743014c8385b6 0xc54659860299f7 0x18542fb83148c07)) (q (w 0x1efc3e58a590eda 0x16c62d88bd28bef 0x1cac3848ba701ad 0x1c5c4168cea974f) (w 0x13fa675c7510e9a 0x29ac5e089a10762 0x4e42eb85cf0cf2 0xc5430a8ad50256)))))) (q (q (q (q (q (w 0x1d9c3e18801105a 0x268433b86ac9783 0x48405f4cfd8bf2 0x102c2248caf0243) (w 0x18545248ce099ff 0x2e9e5d387c29a03 0x48622481210885 0x140a536ca6d0fbd)) (q (w 0x294421f4d0387be 0x58c5234d0596de 0x60c53e8cd302de 0x341e01f82250c96) (w 0x2cfe32285d3167d 0x106a4d1c5571345 0x1f021b2c7c706ca 0x23c5a34cd799ae))) (q (q (w 0x173c5354d098802 0x17543024d0b8bae 0xcbc21945d58ac2 0xb6c16e8a6a9a1b) (w 0x15b40b881a89a1f 0x344e19a8c169a23 0x35a68ac61d0d25 0x5c45754817902e)) (q (w 0xd9c2a34aeb8b32 0x345e325818314fa 0x34663ed8a250835 0x2fd62958bf506d5) (w 0x2fba68dc0970869 0x111268ecbaf0ba6 0x96268fc4e308ae 0x2d345334d21993a)))) (q (q (q (w 0x2eb41b94d238136 0x2343644bad8c0e 0x29cc12d4d258106 0x19442a84d27835a) (w 0x2fbe5f786ac9a53 0x2e02695c09b14cd 0x34b632580b106a6 0x287a697ca5304b5)) (q (w 0x482698c59502ca 0x102c699c4530ca6 0x1abc53b85009a6b 0x35437188329a6f) (w 0x1b0269cc13715aa 0x1d4644851508fe 0xfc41c0804900e6 0x34bc5d7407388da))) (q (q (w 0x32743764c898306 0x2fc08f86bc9a5f 0x138c22184450c62 0x96431285469a77) (w 0x1ecc3d787530dee 0x328c2a34d3d8c96 0x10f4313862304b2 0x192c05883531a7a)) (q (w 0x2941a88448887b 0x28bc51982590a8e 0x34fe0cb80d29a7b 0x1b360bf817b0d99) (w 0x29aa6a0c749155d 0x114c2174d438bb2 0x31cc21c4d458816 0x1a4032850298e7))))) (q (q (q (q (w 0x19c03486069a8f 0x51c09f80629a93 0x35360b885329a97 0x151255bc657156d) (w 0xcfa6a7c1d3039e 0xebe297852d075e 0x35462f582fd0d75 0x354e3628771067d)) (q (w 0x2c726a8c6571aa1 0xf7c27f4b1d8a36 0x2dcc201841e9aab 0x188c2954b738a52) (w 0x2041214d57883e 0x1a4a6acc1710456 0x34fc12c4d5b968a 0xe8c11d8bbe9a7f))) (q (q (w 0x1a1c32c840e8477 0x1a1e341800a881f 0x102c22784b51941 0x18743118bc89abb) (w 0xd4c32284d30fba 0x1aae30f86aa8fbb 0x194452eca5d17a5 0x636195818c9793)) (q (w 0x1552689c5731a25 0xdc06b45e18bc2 0x46406040378116 0x46609b8b0e8183) (w 0x108619283210841 0x268a6afc5890be1 0x335c2804d618c86 0x14642ab852c99af)))) (q (q (q (w 0x1bb426b86ae9ac7 0x1aea6b2c64718aa 0x10b26b3c2fd0bce 0x123c34c4d698652) (w 0x35b613489429ad7 0x335e098849b19ad 0x190c16d85dd0d59 0x35c615589109adf)) (q (w 0x17fa5cbca25172d 0x48c27647d98fb2 0x1f526b9c6bb0d72 0x357c3084d758e2e) (w 0x1ec1fc4d5f8c26 0xfe63068611076e 0x134c56a861f0871 0x34b46ba852e9aef))) (q (q (w 0x34b628c855b066a 0x287e1998339143d 0x1f4a6bac3e106e5 0x140a3e9c55b0a32) (w 0x4e42824d7987c2 0x8dc53d4d7b87c2 0x157c2e987dc9afb 0x29645c48c8e8abf)) (q (w 0x5d42ce8d629713 0x358e2698d02991f 0x2a5a1aec02b06b9 0x59c5b94d7f8052) (w 0x134c2688ca696e7 0x86e269821a994f 0xf3e0918487079d 0x121e4ea840b13c5))))))))) (q (q (q (q (q (q (q (q (w 0x331a6c0c7670629 0x2772663c4010162 0x24926c1c9ad0abe 0x2c1a6c2c91f0abe) (w 0x159c21e4d878c9e 0x2c14068443d8306 0x33060588cc0960b 0x14ba6c4c5b50d2d)) (q (w 0x1cc40d44d8b8f9a 0x35066a080d09b1b 0x9626c7c22d05a2 0x200e112808f1006) (w 0x3144697c0351a5d 0xe46974c5181a6 0x15840fc81a89a5f 0xd7e015835e9b23))) (q (q (w 0xf321b0c02b06c1 0x30fc62d43cd8056 0x316e04a8892987f 0x23f26c9c09b10c5) (w 0x8c37a4d959812 0x11f633c847c8deb 0x2c92658ccb51961 0x8c403e4b258ab6)) (q (w 0xace1598a7a80fb 0x175259fc557167d 0x117405d45d583da 0x201641e88048177) (w 0x2f212fc66104bd 0x64c4cb40bd8cc2 0xc0e00f83029b2f 0x2baa6a9c3211aa5)))) (q (q (q (w 0xf1c6534aeb8ac2 0xff654e83fc994f 0x2ed254ec3c716fd 0x24c5614b7f878e) (w 0x2ed63258ca49587 0x2842055c01f0155 0x19346774a118c96 0x339e1928ce6994b)) (q (w 0x2682366c0210d99 0xf2468549a18786 0x342e3228d7699df 0x34ba50fc321143d) (w 0x15dc36c4d2f803a 0x33fe3298cfe8db3 0x63a68bc5671a2d 0x8945c8418f8cbe))) (q (q (w 0x254e2bb89529723 0x32320f2c66103c9 0x30d438c44218842 0x2f062698bc08e33) (w 0x3236014802b0a9d 0x6326bbc68914f5 0x20c03e4d998cbe 0xf361e6866e80fb)) (q (w 0xc0a05dc6610175 0xc8c6534303864a 0x31fe2b58c7e994f 0x33f236cc16d0db1) (w 0x8d45c94cfd8786 0x36766c3866e9b37 0x107a246c0eb0919 0x291a20fc7a71442))))) (q (q (q (q (w 0x8bc0b981f703d6 0x2bf412d8a7d035a 0x192c01f87530e62 0x30042a34d9f8306) (w 0x146432581831682 0x32a63238ca89803 0x14ba600c55d1801 0x1f3c36e86f71a2e)) (q (w 0x60c12c874b0e9e 0x5c428c82250c96 0x3543a4825a9a2f 0x368e5708afc9b43) (w 0xb3c1688d770d79 0x2c9e5938b229b4b 0x34da6d3c07f16b5 0x1286250813109a6))) (q (q (w 0x17cc2b0818f13a1 0x2f43468a4c9b53 0x198611c86610816 0x29361e087010171) (w 0x28fa6d5c2d91725 0x16343c44dad846e 0x1a34075829c8f13 0x36c60dd81c69b5f)) (q (w 0x23d26d9ca25153d 0x206c6ad4db5858a 0x194c1654d5b944a 0x36e614380729b6f) (w 0x91a6ddcd131289 0xe406a4dbd9afa 0x1fa41234dbf826a 0x370e24c84229b83)))) (q (q (q (w 0x7326e2c40b1941 0x1a246b340f981f2 0x1b6619a86d89b8f 0x2a72178c2f10531) (w 0x2d0a6e4c1fb03da 0x2343f64dcb8106 0x3736047841c8fdb 0x23c6558b730485)) (q (w 0x4040258b9c96e7 0x2036171880c973b 0x373e475855f11e1 0x1a625a7c03d169d) (w 0x19f46e8c697077e 0x117c239835c9ba7 0x15440158a969bab 0x14ca6bfcd7f0ca2))) (q (q (w 0x15cc4d84dd78b32 0x15dc4d64dd993ee 0x23a26eccdd90ada 0x376e47388eb0aae) (w 0x37762ae856d13fd 0x37744fa856113ed 0x2f544a14ddb9bb6 0x238c6e788e897ab)) (q (w 0x34126e7c8e511b6 0x221426983530162 0x238c47788d111d2 0x2aba682c8e511b6) (w 0x19cc56a4ddd844a 0x23940fc89ec9bbf 0x24b40fc88ce9bc3 0x37962a683609bc7)))))) (q (q (q (q (q (w 0x24b26f3c68314c5 0x24da5dec8eb177a 0x30845fe4de98576 0x200460a83149843) (w 0x19144924deb8ece 0x1d1c3d08a9e9bdb 0x12643498825103e 0x3dc4b54def811e)) (q (w 0x12540848cee9be3 0x20b434983150d5a 0x28bc3a6881b0ec6 0x3352084c6730e96) (w 0x1f3c6ab4df38eda 0xcd40d68729144a 0x186c1294df5807e 0xcf46eb425384b6))) (q (q (w 0x34212dc56d02e6 0xf7c2fe4df7821e 0x15ac3e888011bf3 0x115c1ae4dfb9646) (w 0x118c6ce4dfd88da 0x27d46c189e89bff 0x380631e86669b07 0x962701c6510a95)) (q (w 0x20ea702c2310152 0x5c40d54e078206 0x34ee32c8d3a9c13 0x94a406c22d1019) (w 0x4e436b4e0b8306 0x10437486ce9c1b 0x90c20c852e8083 0x134c56a8ae10c3a)))) (q (q (q (w 0x384604b883a9c1f 0xc2a709c34b0a7d 0x32cc302430b8d12 0x34c39f8b409967) (w 0x106c56e86929c2b 0x329256ec3350b32 0x33543b18a2f0f52 0x37ae4168dea9c2f)) (q (w 0x15dc01f8ba71a05 0x1a6a5d3c13703f2 0x187c60f4e198d06 0x387607880ec9c37) (w 0x2d524d1c1831345 0xf743034b55891e 0x10e61a9843887bb 0x113270fc569157d))) (q (q (w 0x7040e44e21817e 0x388e00886e48383 0x33aa659ccb30629 0xcd45864ceb89a6) (w 0x23246f38a7a9c4b 0xaec15c82a31416 0x275453188c89c4f 0x38a6341808f010e)) (q (w 0x67c29785ab0bfd 0x6e419f83e90dd6 0xe2c1c7803f0d92 0x1cd405c84a701aa) (w 0x1bfc3dc87930fd6 0x1b4c02a86ed0eea 0x185c30d8bfd0782 0x311c3e786450c8e))))) (q (q (q (q (w 0xb7416d86a5026e 0x185c1d7419f874e 0x1b240dc815e8717 0x185c30d83870712) (w 0x140c26884a682bf 0x66c0af83e90a0a 0x1cd405c80d5007e 0x1bb437f87b90f26)) (q (w 0x1b3c1e086d300aa 0x1b8c62386450c8e 0x30fc34d41b9987a 0x38a450543af8d06) (w 0x27946a289d68b57 0x1a0c2df869a8dd7 0x1fae505890f140e 0x1bac714c6830d31))) (q (q (w 0x130c41d47eb8fd6 0x240c54a89d29c57 0x38b600586831c56 0x1fc0478e2f8fd6) (w 0x38c631d8a7b0c8a 0xfa427787370f25 0x2e239bc5030c2a 0x1b3c0028e338dfe)) (q (w 0x30f439b84d7153a 0x1e4c2538c448e6f 0x30f41e086d30f72 0xfa43bb87b8988b) (w 0x135c0828503094e 0x15fc3cb4777988a 0x185c281861507d2 0x1ee656b89b28f2f)))) (q (q (q (w 0x280c4da845b1755 0x164470c8a0b13ca 0x1b3c3ba83410a5a 0x123c3cb84cd09ae) (w 0xe3c3bb8b0d1b9a 0x30f405281a50e6e 0x311c08c80d101ae 0x1c3451a87c71452)) (q (w 0x1cf43a2874314b2 0xc3c53d8e310486 0x186c15d82b90546 0x190c31d86190c2e) (w 0x7c409b86450c8e 0xe3e0fb81f903d6 0x1cde28083a70a05 0x27945018aff1369))) (q (q (w 0x1e5e61f86968eef 0x1914321838b0eee 0x1ddc1ea83708eef 0x5e40cd819d0b56) (w 0x1dbc399835902be 0x2043fa87f30eea 0x90c62384ef011e 0x1b8c3e7871d0c2a)) (q (w 0x1f043e18a590e8e 0x186c39b87bf0f96 0x1a1c1c486450c86 0x3520cec63b14f6) (w 0x1cd405c815f0336 0x1b3c02a86ed0dfe 0x14143e586e3188e 0x23c04087eb091e))))))) (q (q (q (q (q (q (w 0xe14322864700fe 0x2a0afc63b14f6 0x1dd41c58359875e 0x141436781a5091e) (w 0x311c08c80d71876 0x1c3451a87c71452 0x57c12187450e86 0x29ec1c286190c36)) (q (w 0xa8c187819d09ae 0x7e40fb838f0576 0x57e09b81f103d6 0x275c4da835b195d) (w 0xe163cb89e51406 0x28044f184870f71 0x30ec29880a5070a 0x1c3451a8a2901a2))) (q (q (w 0x186c12187450e86 0x190c31d86190c2e 0x282a1c4c6870c8a 0xe2e4ea88c90986) (w 0x1f5c3ea87c70371 0x1fac1c583850a62 0xe2403f808f0102 0x57c1ea83a9074a)) (q (w 0x1a1c0ce84cd09ae 0xae4151830f14f6 0x18ec30b838f0576 0x7c409b86450c86) (w 0x57e0fb81f903d6 0x35c0cec73f0485 0x6e630d80350116 0xe164ee85c31209)))) (q (q (q (w 0xe264818c33139d 0x111c11c86b30539 0xe2420584530516 0x26d21c2c69b070a) (w 0x2794501894d031e 0xe2434183848713 0x62c68887190522 0xfa405c85f30006)) (q (w 0x1bfc3908793091e 0x1b4c39b85010a06 0xb6c16e86a717fa 0x30f418a80a5059e) (w 0x311c08c80d1165e 0x28d43e386dd0ece 0x1d0c3a082b70e1a 0x90c15d8a7b0e8a))) (q (q (w 0x8f430d86390546 0x191c321869f018a 0x13d418681930c8a 0xe09b81b902be) (w 0x27544d9845103c9 0x28044f1894b090e 0x35146d489a683cb 0x27742338acc870b)) (q (w 0x24fa1c7c9cb1352 0x7941c78d45070a 0x7962f98cbb0352 0x140428183e5033d) (w 0x30f418a82bb0d4e 0x1f1c3b388010546 0x1ca4397872b0e1a 0x23c09b81b902be))))) (q (q (q (q (w 0x67e0018081010e 0x28044f18b011365 0x269c0c7893e870b 0xe3c6a289d1088f) (w 0x17cc0f28179070a 0x2a3c4d341e59976 0x2a9a1c2cd4513a2 0x26a423385510056)) (q (w 0xe161c289df1396 0x5e41c28e2713a9 0x7945ac8d11005a 0x190c31d869f0c72) (w 0x32ec27a86450c8e 0xe16353831483cb 0x111c4e5438f8a02 0x2c6c45f444793a2))) (q (q (w 0x111c26185ab9172 0x32ec0f2838b0712 0x190c31d869f033e 0x23c03f86450c8e) (w 0x57c15d8003010e 0x57e2f981370372 0x253449f84c3115d 0xadc0af8e2e833f)) (q (w 0x21c1518a7b0576 0x18ec001807f011e 0x1c4c07340038c8a 0xa8c7168a7a82bf) (w 0x22e20dcc00302d2 0x130c45f88c5031e 0x9043548389088e 0x1a7c0dc819f0be6)))) (q (q (q (w 0xc32286470c86 0x6841c2419f8576 0x1b8c3e180d70a02 0x37343d387a10eda) (w 0x123c15c819f011e 0x67e00181370c32 0x1e843b687c3071d 0x4dc30c8dcd0f4e)) (q (w 0x164470c83888373 0x1e4c1f485f30bfe 0x35c59786d30346 0x79609b8c470232) (w 0x2124432818f10b1 0x254c1f2871910e2 0x14e44fd42418be6 0xe161d789111412))) (q (q (w 0x1864586832f0482 0x191432386430d3e 0x1be40f24241811e 0x9043d387a30dc6) (w 0x190c34f8c3d0a06 0x5a40b886450c8e 0x67c001816302de 0xa8c53d82bb011e)) (q (w 0xb6c35281b9092e 0x4dc18a86a705ba 0xcbc621838483cb 0x2cbc58681a30e32) (w 0x1be4623811901ae 0x1f043e286e3144a 0xb6c16e81e50f96 0x5a40b88619062a)))))) (q (q (q (q (q (w 0x67c001816302de 0xa8c53d82bb011e 0x17441c241e5826e 0x1c642ed81dd0b02) (w 0x1b1c3628bfd014e 0x68c0cb87710eea 0x2cbc61e832f0682 0x311c08c80d101ae)) (q (w 0x1be43e38c35161a 0x1da43b58a250e12 0x12440f287650ece 0x5c430c81b9092e) (w 0xc0b1816f02d2 0x29ec15d808f033e 0xe120dcc1370546 0x1c1c5128b0d065e))) (q (q (w 0x6e40fc81a101ae 0xa8c04782bb14f6 0x5a40b881370c32 0xd620dcc19f0006) (w 0x7e41518a7b0576 0xc0b88169033e 0x281c51b89f883bb 0x16ec50441e5921e)) (q (w 0x1aa2120cc3f1222 0x1a7c375838900fe 0x170c47e43598be6 0x14dc1208359070b) (w 0x29521acc16902e2 0xa8c53d83898472 0x27ec4ee89cf0816 0x190c31c8359128a)))) (q (q (q (w 0xc0b886450c8e 0x32ca0cfc1b9033e 0x15dc1ef86a70d46 0x79454389b3174e) (w 0x4dc31d89d513f2 0x6e4001816902e2 0xaec0cf400383ba 0xcac33040038006)) (q (w 0x11fc6b4419f9726 0x322c6e641b9817a 0x309a0eec619011e 0x274a0f2cd13056e) (w 0x18ec4ce43599a26 0xe3e15c88be8717 0x116c4e681e51355 0x1a0c61941e588a6))) (q (q (w 0x111e5328d5c875f 0x19ba2c0cadb131d 0x261c5e445d18c72 0x272c4d48d1313ba) (w 0x276c6fe846308da 0x19863c086450d3e 0x1744330845703c9 0x2b6c4f541e58006)) (q (w 0x190c1c581e513be 0xaec00580030c8a 0x7966bf89e88007 0x97c014825d177d) (w 0x97622b8aff06b6 0x14b22e8cd1310c5 0x9bc4a046618ada 0x26c2352cb1b0d0f))))) (q (q (q (q (w 0x36ea1acc9f706b2 0x252449e893f130e 0x1bae3c086a504de 0x344c4a28a371b69) (w 0x252458d893f127a 0x2772390c94d1282 0x1cce4d489cb1a26 0x1bac390826f0715)) (q (w 0x1bae32386450716 0x25e2390c2c511f1 0x344c4b88721130e 0x25d4534845b12ce) (w 0x1bac4b9896d12d6 0xe2c00186450c86 0x2e5c3be46eb8f02 0x2f2401f83511606))) (q (q (w 0x17cc30c818f12ce 0x974407418f92d6 0x63e31c818f12de 0x16446e6848f0d35) (w 0x25bc5a3852d12f2 0x97451a8a2904be 0x1d143a1845b06b6 0x344c2b6824312ce)) (q (w 0x23c0c7897102e2 0x25cc49b896d12d6 0x186430b861b0c72 0x191432386430d3e) (w 0x63e375838b0006 0x305212ec26f1289 0x1bd435386a303da 0x2c3c58184ff020a)))) (q (q (q (w 0x1bcc37c87c3165e 0x1e8c3d08a590dc6 0x37340ee879d0f4e 0x23c32286430c32) (w 0x9720eec3df007e 0x9760c7838b0c8e 0x191c12e8d13181d 0x191c352818f0716)) (q (w 0x9760c7838b0c8a 0x7962928b1103c9 0x250a12fc2af14f5 0x191c1c5818f04de) (w 0x7945e4835d15b6 0x1bac2f9869f0c72 0x24d20f2c38b04ba 0x1a6434e86830b86))) (q (q (w 0x7742478499129a 0x191c1378c110aee 0x1bac1c5818f0006 0x1a1a0eec25d03ca) (w 0x2974323864506b6 0x1a7c31c825d03ba 0x63c37585f30716 0x9bc4a341dd90c6)) (q (w 0x190c1c5818f03ba 0xb2c4a0418f8c8e 0x191c322818f04de 0x267400189650c72) (w 0x111c21640038c76 0x67458a418f896a 0x7761ad8120833b 0x23620f2c6471725)))))))) (q (q (q (q (q (q (q (w 0x191c5c982730006 0x97619a8b488007 0x14aa165c56b1c4a 0x32e421644479452) (w 0x18ec001899c8c37 0x1a1e0478b208007 0xa8c53d87a5177d 0x29ec11c82710d1e)) (q (w 0xc58346a38546 0x18e435183050d4b 0x1a8e00182a314f6 0x20ea353c2ad14f5) (w 0x1a8c4b246eb9592 0xe8c5df46a384de 0x2f321cdc39b0e43 0x192c39ac7830656))) (q (q (w 0x344c2d547779726 0x1dda2d5c8c3199e 0x2d7450646a38d46 0x1ee615d800a8eef) (w 0x8e434483050eb5 0x9bc00187770c72 0xa8c4bc475b8d46 0x9bc3ad8a7b1962)) (q (w 0x1ce45cf475b8d46 0x1e3c6a884eb1a96 0x2e4c325864d0f06 0x1dde31c86bd0f02) (w 0xe8c32585e90f05 0xb1c41d87771096 0x17a631c86bb0016 0x1fae4a6864d13c9)))) (q (q (q (w 0x1fce457864d117d 0x1fd63c08d4b1739 0x212c47cc64d0f1d 0x1fac16387f30fea) (w 0xbe427482990376 0x1af42f4848909ce 0xc5dc86390d4a 0x8f43ad828b0d46)) (q (w 0x17140e644e9818a 0x1c1c50c8b4113f6 0x1bc4658087162a 0xc7403189b51a96) (w 0x27c439c8d511636 0x192c36f84eb1406 0x2534477887f0fd6 0x18e3c086390d7a))) (q (q (w 0x192c037cbcd0f05 0xa2c3bb802b1096 0xb1c41d80c5047a 0xa2c35186a500c6) (w 0x13a4062823d0eb6 0xbd4440839480c7 0xa2c00184e900c6 0x18e062823d0eb6)) (q (w 0x18c274c689160d 0xabc00540638006 0x1a8c0318a7b09d7 0x244c1628a0c80c7) (w 0x2e4422989d68bd3 0x27c42f18a090cde 0xbd44da86df0d76 0x280c53d8b1b0d12))))) (q (q (q (q (w 0x192c32681690556 0x23bc43e89110fd6 0xc2f48639129a 0x2f34220866e8eef) (w 0x193435e890b120a 0x23d434482f50c96 0x1ddc15782c514f6 0x1d6c14580630bd2)) (q (w 0x31411e86390d46 0x15ac6fc40038006 0x1e8c4bf85cd0df2 0x1e3c6e68b1b0a96) (w 0x263c325864d0f06 0x30245c9832b0efe 0x18e45648a6310c6 0x1a642478a890c32))) (q (q (w 0x25b2031c6970b22 0x1fcc15c89370c9a 0x389454d85fc8bd3 0x230445e856b07be) (w 0x1a8e46188c71172 0x25d44b382cb12d5 0x173435182b912e2 0x114c26484e70d72)) (q (w 0x18e458d8adb0cde 0x1a646e986190c2e 0x18c2f486970b22 0x18e34b8a890b7e) (w 0x2592165cde91299 0x18c00584e78576 0x1a94001828504e6 0x280c15d897280c7)))) (q (q (q (w 0xa8c2d389788bd3 0x8f433e868914f6 0x1d6e15b88fc8d47 0x1a8c031877792ca) (w 0xe00182850d4a 0x872031c78105e5 0x1e04106421d8f02 0xbce3c08ac4841b)) (q (w 0x81217bc78105ed 0x1e0439c42058f02 0x82e3c0820a8e73 0x8223f5c7811a95) (w 0x10a429f42098f02 0x1e062668d028853 0x1fce5c38ba31199 0x277a3fac6491281))) (q (q (w 0x1fd2487c9470c9a 0x15744d747f58c96 0x156c47449118ae6 0x10d2488c91111b6) (w 0x12d430d4913891e 0x1fd63fa890e8c37 0x279a487cb1b101d 0x244a49aca050c92)) (q (w 0x23fa489c07f065e 0x275a4a9c9b5152a 0x26d44bac9fb1a26 0x11224c3cb1b11de) (w 0x19b2500c0270056 0xc4ce4a058ae2 0x297615c88c08007 0x19b2532ca0513e9)))))) (q (q (q (q (q (w 0xa8c469495592aa 0x2a6e11c8636951f 0xa8c165895f0f4a 0x1a2454d42cb8576) (w 0x169e2d389508f4b 0x254615d8adf1369 0x19b42ba8c3f0a6d 0x255254dc2b70a4a)) (q (w 0x25144ad8305156e 0x1a940018641140a 0x18f4532495b8546 0x256e0018a9b12b6) (w 0xd6c5b3853d1411 0xaec2f4895113ca 0xc31f863d0d4a 0x25464b288d912b6))) (q (q (w 0x1e3a4adc53d0005 0x2aa40c8463f8c7e 0x29966b385e30a9a 0x2a3214fc29f12a9) (w 0x25464a8863914ca 0xd244aac3a30651 0x256c4a887828693 0x254635280030c7a)) (q (w 0x256e58080290659 0x2a532c3490a75 0x2a6e35289510cfa 0x26b24acc2af12b1) (w 0x35da2bcc5790ae2 0x1a944a88a9b055e 0x254615688ca8d4b 0x236254dca050efd)))) (q (q (q (w 0x16445fa46a58d4a 0x2b16715800a956f 0x982566c18d1725 0x2b3256bc3050472) (w 0xc32086a50c72 0x63631c818c8d4b 0x1e0a566c6411725 0xa8c4ab4b038c7a)) (q (w 0x169c4bc4b4992d6 0x18c433e86890596 0x25644f242cb847a 0x18f435287828b4f) (w 0x19144ef40038006 0x224a352c9350c86 0x2b0444749358006 0x12cc2da872092b3))) (q (q (w 0x8e434c8dd10d2e 0x220c443888d0d06 0x223c15c82b70546 0x221e001863904ea) (w 0x221c001827512b1 0x25662b98bc6910f 0x29ea443c8871339 0x185c4ac4ac19516)) (q (w 0x229c323888a92b3 0x191c322894096bb 0x28dc4a24b6396c6 0x7960f28b06972f) (w 0x2e763218647128d 0x18645094b6596ca 0x79644381e49427 0x346a5cfc1f919c1))))) (q (q (q (q (w 0x19f435d4ba38986 0x2fd611e828a974f 0x2af43fa8dd51909 0x23e45c947f597ea) (w 0x36606c8a4091f3 0x2af2607c45f0cdd 0x221c5fa87f508be 0x1be45cf47f583ca)) (q (w 0x304622d8abc97eb 0x2a0c60ac2891149 0x9723bbc0030eee 0x225c4508a130ad6) (w 0x16fc247889d112a 0x1a6414484530b22 0x185c55e875b0d2e 0x30443bb8c150006))) (q (q (w 0xc35182bb11f2 0x7963fa888703ca 0x976445864d1131 0xc0f28a7f111d) (w 0x192c44f41e58fea 0x7944ce46a39116 0xa1c1378b5c83cb 0x283432289e48eef)) (q (w 0x27cc32289da8feb 0x223e5518a12910f 0x25323bbc0030eed 0x203a44fca0d0c8e) (w 0xa1c12e8b1b08a6 0x23e60018a6904de 0x976001826f04b9 0x28d434c848f1425)))) (q (q (q (w 0x114c44b89590faa 0x225433e8003157a 0x97444e87771636 0x23e414284c7110a) (w 0x223c4ac47778006 0x114c44d88970932 0x2c6c3378adb112a 0x221412e889d0c72)) (q (w 0x229447c8285098e 0x97614380030eee 0xc12e826f0d45 0xe4ce81e5050e) (w 0x256c05d41e5971a 0x97631f80028177 0x1a5a263c53d0005 0xaec29284c70482))) (q (q (w 0xb2c15d800b056e 0xc320863b0c72 0x2b7c4b3424183ca 0x24d432089370176) (w 0x2ee12e82410006 0x792120c5790cd9 0xc1208003053e 0x90615c883a83cb)) (q (w 0x2ee12e80bb03c9 0x24d20f2cacd0005 0x2ee0f280bb04da 0x23620f2c09119ad) (w 0x19045c9818d0176 0xe0018b030006 0x2ee0018ded1265 0x6364db86451351))))))) (q (q (q (q (q (q (w 0x9764ec86451395 0x123214fc09b116d 0x1a0c5df42cb881a 0x131e2e78bc4891b) (w 0x20c4512871706c9 0x2f4a1b2c4011056 0xae445e453d8b6a 0x275c33984a08c7f)) (q (w 0x190634186968943 0x233a351cab11239 0x1ee448e4777951e 0x225e0958500911f) (w 0x1f3c5128bb3162d 0x14745e5489b866a 0x14bc44d8b850a36 0xcd43e78a2502e2))) (q (q (w 0x24d62f98d9491f3 0xd324acc09710c5 0x2cec1a483bd877a 0x25c081867f0d02) (w 0x2fa447b41038986 0x7ac18a48f7920a 0x38aa4adc6cf17fa 0xa9c4544a0d854e)) (q (w 0x8c5c088649427 0x342c4c44a7f803e 0x2a3e52c87a90646 0x33e21abc3c506ad) (w 0x12440194aa389a6 0x2e52566c5010e6e 0x1992581c49b0122 0xae445546658ae2)))) (q (q (q (w 0xaf445648ab856e 0x2472455c8ab11e6 0xadc4814b178eb6 0x249415b89049677) (w 0x140c0fb8bf896bb 0x249239bc3150e6e 0x8c21f438f871e 0x11ac45e4b8d803e)) (q (w 0xaec4f248c99192 0x1f8619a87e09767 0x1a8630e86a10a89 0x1ab46b785d91539) (w 0x2fe6334899c9797 0x27da3ddc32d0f75 0x36144964bfd9b06 0x2460488cd09823))) (q (q (w 0x22f260ac4d11895 0x2bbc4ce4c279c56 0x14642ae8be6988b 0xf3e1e7829c9897) (w 0x24925a4cb491245 0x242a48bc91717d2 0x1852642c92b056e 0x134c4ef4cb18b9a)) (q (w 0x104624584109973 0x241447f855f1219 0x9d613a8bf88917 0x24aa245c48b1215) (w 0x11c5534c119822 0x10fc1a989a6954f 0x2d4604b8b50887f 0x10fa668ce1b0875))))) (q (q (q (q (w 0x187460f443f8d62 0x1ac65198a590a8a 0x368a4bbc66912ed 0x23b260fca2f14b2) (w 0xcf42974cd795de 0x33e61528a7a99c3 0x27824c0c1791301 0x2a245118671175e)) (q (w 0x23e441689dd16ba 0x2bf42b3874b0e9a 0x26244d482251766 0x277c4a089bb10ca) (w 0x288c4a24671924a 0x25344a48aa30fc2 0x24f415d855f06a6 0x2c5a5aec915128e))) (q (q (w 0xa8c53d86831512 0x23fa58bc92b0bd2 0xadc15189b51582 0x2c5c64d891f0576) (w 0x35544ff4ac189a6 0x321434c8a95091e 0x23e453d87c10d06 0x17a44fa82a31222)) (q (w 0x21c44ca89c11256 0x14022f4c4d31936 0x6a44168e0f0626 0x1c9c39e87bf0f9a) (w 0x60c48881710e9a 0x26bc4d68b8f183e 0x2d7456085e9123e 0x2502189c67109a6)))) (q (q (q (w 0xc4e18982d916ba 0x111e3d1861d088d 0x134c24c83651bbd 0x218c5e6831286cb) (w 0x321c551431391b2 0x25ca2f4c353171e 0x24dc2f48671979a 0x17a64b5896711aa)) (q (w 0x4ec62a85d91599 0x1bdc3df8b4f0a92 0x2a8c3d787a90de6 0x134c0c183530ace) (w 0x17a433882e905d6 0x24644b5896d12ce 0x258c427893711aa 0x3754140831312d2))) (q (q (w 0x314622845f08e6 0x295209dc0f104ea 0x26044064313846e 0xec61d885328a93) (w 0x106a09dc13b131d 0x33c45e284ff074a 0x29ea2f4c1390dae 0x128c67747af8d06)) (q (w 0x13ec357484f8ce6 0x66c1ea831519e2 0x41437a836f06d6 0x2fd43a741059af6) (w 0xdae16c8b8f0ba6 0xf244e181f91a01 0x7c6758afa89f7 0x24de348841a91ab)))))) (q (q (q (q (q (w 0x11a406f810314c5 0x2bbc71340df8276 0x2bbc497410388d6 0x2d6a081c46b0206) (w 0x282c1548a7b012e 0x37c235810315de 0x2e4a06fc9650276 0x84129410384ea)) (q (w 0x28dc3bf413b803e 0x37606e8b5a925f 0x38324b1c2c11299 0x2f3446249698256) (w 0x22e416c84d31936 0x11cc22f88af117e 0xcc463a49739baa 0x106c1a9898183f2))) (q (q (w 0x28945518615062a 0x19e43d48a590eda 0x1efc3e587c10cee 0x134c20085011a6e) (w 0x24fc4a0893d0936 0x378a52ac1311272 0x1a0c14088ab152a 0xa9c18a8a7b0572)) (q (w 0xa041c748ab8262 0x1dac3e38a5b09a6 0x2f344e848ab9156 0x272c4d384d31936) (w 0x2452455ca551156 0x134c20081e50502 0x22ac16c893f1282 0x3754239845f12e6)))) (q (q (q (w 0x22e416c836483cb 0x22bc46488cb117e 0xc544c0841a86cb 0x29643b68a250c2a) (w 0x1f2c3e086770cf2 0x296c64d8d370f7e 0x27944da84d30802 0x4c424d82c1133e)) (q (w 0x22ac25089ca9157 0xd944b182d914aa 0x198c22f847303ca 0x79606f8275188a) (w 0x233c15380dd11a5 0x37c0f288a90572 0x2441a9867081bb 0x2462048c96712d6))) (q (q (w 0x25b426980910502 0x25dc22f84731baa 0x37c13a80dd1166 0x24433489ee8123) (w 0x79611b848c81bb 0x37415c8281124d 0x37c048896f1182 0x37633489b28123)) (q (w 0x37e0fc8a611a05 0x11a406e8adf1339 0x11ac66b809108d6 0x60c3e940918122) (w 0x1cdc09585e881bb 0x19dc33c85dd0ba6 0xd9635786150c3e 0xf3a246c0690a09))))) (q (q (q (q (w 0x2eac55986b30c6a 0x5e43108552879f 0x128632e825304ae 0xd942bf833b194d) (w 0x2fec29785470a8a 0x1bdc3e38763105a 0x28bc3a68a250f9e 0x14643a5874f0ea2)) (q (w 0xb640c1855d171e 0x151624b848486cb 0xd6c5d580a50941 0x3382250ca59145e) (w 0x1cec100455382e6 0x806035805519fa 0x264a2f4c59704a9 0x4ac37646718306))) (q (q (w 0x19e42eb81391852 0x1f3c3578615062a 0x1f2c3e08a590eda 0x1f146aa46b38f7e) (w 0x173c36b8bb1178a 0x242c09581390bae 0x15dc06f8d0107be 0x240442088fb06d6)) (q (w 0x1cde0fc82d9056e 0x174c3a6882d0c29 0x2ea448587c90e77 0x243439b88ff179e) (w 0x1cde32982d9056e 0x32a42108085016d 0xf045178a250e02 0x320c3df87c10b9e)))) (q (q (q (w 0x3554680812b0272 0x7e42bb80df07be 0x2de16c84fb05b2 0x1e0c380c73b171d) (w 0xfec05b897f179e 0x1cdc619848f151a 0x288c21b868305b2 0x1cee534890a8e6f)) (q (w 0x15cc47c874b171e 0xadc480884111f6 0xd9439d48ab85b2 0x210448089091156) (w 0xd9615b87f311f6 0x31b41908327156d 0x125c2488bc50d36 0x13ec05b8969091e))) (q (q (w 0x1bd40fc8d010b9e 0xd8c6ec83df1906 0xb6406f81390256 0x8469340b786d6) (w 0x7e405b801f003a 0x2de1b18dd905b2 0x19dc33c85450209 0x1f24357861502fe)) (q (w 0x1f044158b8f1952 0x23e43b2874b0efa 0x266443a89f7066a 0xd8c27d8dd9016e) (w 0x3641e740b785b2 0x2dc4bf832b0f06 0x3143418437152a 0x2a5454682d90e02)))))))))) (q (q (q (q (q (w 0x31439b868306ca 0x2a343808734816f 0x9d45fc8a2305b2 0x2b0c6a3884c81b3) (w 0x2d0426a817f02f6 0x1d345278d1116b2 0x1acc5e0872b0e82 0x89416c81f90ada)) (q (w 0x365434b41058802 0x24044848905020a 0x1a0c3f988fb1082 0x2a3c6c5412b856e) (w 0x15b40828321064e 0xb643c7877f02e2 0xd9646a8864820b 0x26ec5518a510c29))) (q (q (w 0x2a321b5c3c50792 0x2a541b2836b020a 0x89434182d90256 0x24413a80b701b2) (w 0x1bdc57240b797f2 0x1854419882f0ea6 0x2f3206cc2d90ba6 0xa0448e410586ba)) (q (w 0x40c5fc80b70257 0xa04534892a816f 0x20cc3a98afd0546 0x29ec116867b0d5e) (w 0x40c16c8091016e 0x1d346f540b797f2 0xb645c785d30ac2 0x9d439a436583f2)))) (q (q (q (w 0x2a321b2c36517f2 0x2a54484436b9446 0x29a41af43c593ee 0x133465480a5088a) (w 0x226c5aa853289f7 0x15cc27d874b0f9e 0x26c227dc171066a 0xadc34784fb12a6)) (q (w 0x1a845cd86ee89f7 0x28643e786f71682 0x157428c874b0e9e 0x5c41128183171e) (w 0x242c54a89fe8a8b 0x1acc1ad8bcc8d67 0xdac1e284fb0a8a 0x13ee34182d9056e))) (q (q (w 0x13ec4f08a951209 0x24413a868306ca 0x2ac415b84d317f2 0x2eba05bc0b70206) (w 0x1bdc0c185610d42 0x40e3a6882d0e9e 0x2de5fc80b70255 0x218a13ac32b0a95)) (q (w 0x194c60740b7816e 0x203452986ae86cb 0x4ac5fc44fb8cf6 0x284205bc0b70f72) (w 0x15845d7810314ae 0x188457e45458ba6 0xc52081c1030a8a 0x15160fc85d31806))))) (q (q (q (q (w 0x2d0a08dc11b01d9 0x2dc46c46a1810a 0x1ace60e8314816f 0x1854357867919dd) (w 0x33bc67886ac8e03 0x1cee67587de8e6f 0x25921abc17f06ad 0x174c35840b7816e)) (q (w 0x16c632885b08d63 0x1b323f9c2b9115d 0x32dc5b7484d8462 0x22ae5178a5904ae) (w 0x12143fd83db0dad 0x20ea242c9a109de 0xcb45a844ef8582 0x22ce54a89488ff7))) (q (q (w 0x10343fd85b50745 0x130c34d83bb16a2 0x1fee3ad8ba30d06 0x46e14d811b0541) (w 0x24455887fb0481 0x246622812b016e 0x30aa05bc87f0659 0x1ee23fdc99f0ce6)) (q (w 0x2594622812b0122 0x159c1a98c728123 0x20bc38b86f71193 0x1c3c6a648d59062) (w 0x1c3e2cc856d0d26 0x362048c091131d 0x185206cc2d90206 0x31da081c3c9078e)))) (q (q (w 0x24c6554085810a 0xc5403585048127 0x74c10049018272 0x225a485c3150a0a) (w 0x38a453d489789ae 0x258e0ab818892a7 0x24662282890121 0x24724b3c2bb1229)) (q (w 0x25441d496b84fa 0x1e84305841a812b 0x9fc48e460b8fa2 0x25ce305881e92df) (w 0x25244a0855f1279 0x55f928e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,974901),(4,168791021421968535131939880979167298338822),(5,2064508),(12,130868728892618215167950853),(23,1140924421),(25,14499618272979467206722),(27,10330505473189352775685),(32,1582206226354241226135316910358532),(33,9740205152083120300036),(36,92369178460297),(38,1062962223813861533),(42,14942214005766452543494),(44,1080969475564830879),(49,869299743993495686),(54,129660245848911147956273160),(55,1121505171081592934),(57,75264524615074624495222936),(59,65289410742128096308297865),(62,15237393441090730926099),(66,1531270607113986067),(72,9371954901324368175222),(73,11363649259700249575429),(74,99516071190556),(81,534854176681272382350674804872),(85,1764762774112797123438590556241924),(91,16913162364),(92,10256777044239291965458),(93,139652339499127),(94,628941247846624910751009652919),(95,100066162573463),(96,117658147291287),(97,117659959255191),(108,38387748713329258855325737),(110,886400735240495098968614035497),(111,279803768797938281253171437600),(123,8154023897059201384501),(124,8707655931443618734229),(126,1058450378587562157),(129,210015244378174),(130,9187518997882446725288),(132,232729430778677854476209165504085757659923868658302982),(136,13134563722822712401961),(137,130869688240410236721250326),(140,84628386370172851560062996),(141,9224353924389826543772),(144,74356907868128918665347224),(149,16711360564),(157,170428463505415),(158,1947304459941199242945950717706246),(174,68627764261104864486028861264128925722),(175,14757800599428658323474),(176,89464347821972611783745544),(181,89464347790447414392070149),(196,10847144907794660253730),(197,10847144912193109418018),(198,1144031966519025736),(199,626466576952128181862521258184),(200,100067236446375),(206,1967574486820059665611604044750868),(207,76775054659769705780699190),(219,15768827496442123310264593983873584913044992463107832351424518),(220,42207532678108844387468964806379626630),(223,128654404575399),(224,8707917147370107027629),(234,285875019621617887318861433984877724999413681929453574),(238,609136322764451669309830643864),(239,9372031486712725946576),(242,1139545958205792390),(249,89464347776934416151093256),(255,1582186420220897410657437207363590),(256,2341748229905200264175557398049320129977479323394483929094),(257,122105640140007374858846224),(258,58337570675921678262050950),(260,869292046204256390),(261,1085464828318040198),(262,77077913200373681049804934),(266,132506520494225),(267,118761216090247),(269,314466089639728553464204509209),(270,1085473624947933318),(285,619044377214654560521313239220),(288,10469515317),(297,1396149973036613654),(301,107599010140682712871411717),(302,1144031967324332116),(303,12483272757),(312,855784546460819582),(314,16510730471),(331,3570132465858263811203232050970677),(332,104466155389082),(335,9335025397028340801693),(345,12483272749),(357,8191345281055881388189),(367,11437512782895236112425),(368,11437512782895235981337),(370,14093884494345543311407),(371,14093884494344469569567),(374,2555776748051376657561661292544006),(376,869297544165146778),(377,1148524020670529670),(379,869299743725060230),(380,1148553159742546110),(384,1126002723462176941),(385,25692736069540179337207812),(389,77078282130753756113256606),(393,1139545959749345461),(399,67),(404,1613958),(405,199),(406,1728646),(415,11953868503918762827780),(416,11953940561512800755716),(420,1053968221517553861),(421,116561924391109),(422,125358017413317),(423,125358554316997),(426,179226167279687),(427,2068984064398590102679008219103238),(428,594280135451020834569070125081),(430,14362935495),(431,15436677319),(432,15436792007),(434,16711868569),(437,16980418672),(450,139104127590444),(452,1139545959749345463),(453,16644038775),(455,963869286773473345),(456,2271899778577775274351287710793772),(457,8892393605752958591133),(458,1679494),(461,619044377214668071320463827122),(462,1794182),(463,1925254),(464,124826092412250233525387314),(465,128657491853447),(471,1139536614571597997),(472,107598235323384022958637092),(478,125357748953229),(480,14794640053176776130566),(482,9335178526555718320172),(485,1080978823225868432),(486,16711876807),(487,5152351079170898174805638609592470),(488,1080995317913796782),(494,111225344855152481960067089),(499,12396644407632368042000),(500,12396716465226405969936),(508,8892402623398043582625),(509,7),(510,72543814291110806080848008),(519,140202431144114),(520,117661972979867),(527,15938802129079846453316),(528,3791270979592536053018604915250385118984011782),(530,125908645748947),(532,1062975420973654229),(540,103367511472574634396368969),(542,3800421132487614603289),(543,846815067318868794248268537878),(546,999917878962077846),(547,12581233460404688822340),(549,102265051390005),(574,15237582615369187237914),(578,151102985252886795056965713345359145844742),(579,1117008714118381652),(581,594280739987717651168811032620),(582,12986944727635061776393),(592,68626081068725392844500248379781529655),(593,14020088513050473832525),(594,2150173130585465956269840052797468),(611,8275537589216110037758237458677826),(615,12618104424505784590406),(618,103374594995273491332653087),(622,12913153249393756520478),(627,12885925941),(628,16845856894),(629,16911917109),(630,1008928926708973726),(631,10470006849),(632,1144037465621446814),(633,1144036915530088606),(636,93393098625440303915671572),(637,38387748627738325544263718),(649,999920077515260000),(655,255045572327589054522597621764),(668,132506520682669),(670,628950013591942883427355246765),(674,314470925933343356385992450080),(676,63476924954843184429500549613606101047),(681,107598235323386772274356229),(687,594280739987717656666369171510),(700,1026930674324283433),(704,16711868512),(705,4169432578455213834248),(706,3501600854952173199940238378237804597796372498),(707,126035018195834416413818922),(715,14093884494345342009395),(719,10330613560679854186504),(723,1135024766324490293),(725,41376846144461750969346174900471300121),(726,16175161573),(728,76776124719558513741570246),(744,7821874390950945824793),(746,13577312601638340780073),(751,1396185707433091094),(752,9076883580983415718054),(756,945879886451055143739527192614),(758,14794586003383372529668),(759,1144046262788374702),(760,1144045712696983726),(763,874024055299688328855720280096),(769,279807698323392388059248328736),(773,127243427466073787505082404),(775,1085498366040080493),(778,1720444884026638398),(781,626473226154857059711641600200),(788,15938536383717355175986),(799,954848888547188789),(800,16980476091),(816,107598567396306946577735716),(818,66528373153833),(824,886400735498763035597401940009),(834,1148553160883159227),(835,84628386424216047893815318),(848,1531274456545533971),(849,12483723329),(850,139653413519479),(851,12482682909),(852,314470925711887851907893633044),(853,14093884494345342271571),(856,1022576860198437436877838204966),(857,63477776999230231025963218476198248480),(863,140203706269886),(864,72845935074565467380719792),(865,9408965512754617630815),(866,14351864145614343290884),(867,14352044320389790793794),(868,14499438098204019703812),(869,14647012050793696116740),(870,1582191373794258791636246970105860),(871,14610172612439680614406),(872,115457101795695841316945967),(873,14351918195407746891782),(874,15089733908562725355524),(875,15089787958356128956422),(876,34155881083312061513310249),(877,2892119),(878,3481897),(879,1148555359034204350),(880,129660319644891343849947155),(881,3547417),(882,193140408490553001469529890820),(884,3252489),(885,139104999972892),(886,14462598659850004201478),(887,15385134061506068627506),(888,10293634499191645536262),(889,3481929),(890,3763523139640452431888),(891,3481959),(892,3481969),(893,3514697),(895,3252503),(896,519972560543231193803855317375378369150982),(897,3350807),(900,3449113),(902,3514649),(903,309521886228262389717431394345),(904,3219739),(906,3350811),(907,3514711),(908,3791262810821603970887542994623255882623926276),(909,3416379),(910,3449161),(912,9224480051020600803506),(914,3350823),(917,3449129),(918,257507548283359593711190442004),(920,3547433),(921,564565343267803042475728511001),(922,136901412847718),(923,34894767849227468224415885537433830870050612051974),(924,869292046472691846),(925,314472436869225418940817514518),(927,2531609),(928,3449141),(931,3547445),(932,2547993),(934,3449143),(937,3547447),(938,3383611),(939,3219781),(941,11543257141),(942,3350845),(943,2555863408085367002833756348465158),(944,79),(950,3547457),(951,3252551),(953,3252585),(954,3252549),(955,837768498012233768),(959,1867876),(960,12987512192737345085472),(961,1884262),(963,8523817064),(964,1067482317055287474),(965,14610298737421724516418),(966,139102986543277),(967,1753174),(968,15053020595190753755202),(971,1139548152195219500),(972,12617996332616766644249),(975,12581116343169574944788),(976,3449173),(978,1148553159004086455),(980,3383639),(982,1544788004811014176),(983,16980598842),(984,127006882062505),(986,95668115996806),(988,16911966261),(989,120960574455942),(990,12949965645805820968966),(995,3514721),(996,11437512784544503603238),(999,3416421),(1000,3449189),(1001,108203214751036999385817126),(1004,13245271212161739063344),(1006,38387453524891685003911241),(1007,11437512784544503603222),(1008,849262534061933689622128803881),(1011,8412471988114417819676),(1012,990909029164671124),(1013,869290396399935622),(1014,126034354072502717410123781),(1016,14647012061241271173124),(1017,819740898450915381),(1018,1144052858179518583),(1019,67103352950441143751065734),(1020,279803768023152512159233417241),(1021,15238145581817094758450),(1025,292179540974397115527594188822),(1026,415961757322706005379592093700),(1029,15237560108916392214578),(1030,1396185707433091110),(1031,15369666760),(1032,13135149190774271000612),(1033,10957874945921974403120),(1034,111225344855152482161369129),(1035,29319845686869884097691656),(1037,3416445),(1038,12544200348022356475909),(1043,14130642845363660521497),(1044,38385571736276898901295112),(1053,1277980),(1062,1582191373794627735529869023510532),(1063,517250301749840558460161341250384785702918),(1065,1582191373794258791633498526580740),(1067,99136086609449551411879961),(1071,10469515323),(1073,1736788),(1091,1144037465016688736),(1095,16912908353),(1097,1245208),(1099,12987079838376688885791),(1101,126034354072506568654004260),(1103,1144052856032034935),(1109,4605397923188855557512458529186760954520985650),(1112,127006881472551),(1113,9335178501271044620342),(1115,9335025397028340605076),(1124,7261949424761281343178090410745894),(1130,948297737204732587516178538534),(1132,1376296),(1134,12483526721),(1135,66498742309027761852973196),(1147,945850874408343397065137070124),(1148,567608270036834116992248358965404722601990),(1150,1409068),(1152,106397278479194287239577617),(1157,1287482273827646354959945404957114215560163102291496850541617476780038),(1159,136904567349460),(1160,1035937876733141093),(1161,972894623742074901),(1163,945850874408379425862156034100),(1166,1474612),(1175,16174653540),(1178,139104396091436),(1179,12544348980005005049924),(1181,51510160895823749418672850371321397252),(1192,1134992876326314037),(1193,16980344890),(1194,128657491853509),(1196,86321931657300),(1197,65803276476886850673504582458736246790),(1200,89464348038150891455676424),(1201,10847144907794660253733),(1202,1572928),(1203,819754096617070646),(1204,123616244075262640916799494),(1205,11342651444),(1207,16711491636),(1209,115154169269927495758020644),(1210,623990696393527666154492207129),(1215,1638472),(1217,12483657793),(1219,5111783783176489839052653454598169),(1221,279803768465896887926399508505),(1223,1835104),(1227,66498742336053757865033852),(1229,7896044164967907401751),(1230,2031736),(1233,886403455877045606089044189225),(1244,954858789118541908),(1250,837765198806908986),(1252,16040427691),(1280,1108004270019068039),(1282,8120999977),(1286,1139532216054325307),(1287,108203030288100962167349295),(1289,756690503667769384),(1290,8121016421),(1291,2271823009066154195719340926566406),(1292,3416373),(1293,15237542063728671211542),(1294,1876077),(1295,2150185509078721673959301611405318),(1296,12148162581),(1297,16980517093),(1298,3416405),(1299,92919873019913),(1300,3481957),(1301,2924853),(1302,257511175503540295367609548808),(1303,3383607),(1304,2629943),(1305,3383655),(1306,3514709),(1307,16175112365),(1308,1085493417700032556),(1309,1062955626542637201),(1310,886458763938104537794700689430),(1311,117110136520861),(1312,8412688191692790612104),(1313,2292162365120612586711660286345224),(1314,9076798002144061595846),(1315,1582191373794443236556237485244420),(1316,3137905),(1317,16980590701),(1318,1744480360882367976155257424183302),(1320,3137879),(1321,3137847),(1324,3383679),(1326,1008892084880941109),(1327,9076770979996407218326),(1329,139104999874717),(1330,128658230165717),(1331,8302007727800892760212),(1332,16711999704),(1333,2150158270771006118235229424582662),(1334,292172589650934328110566522900),(1335,12987070831176964505632),(1336,122610177507483),(1337,2548009),(1338,10957897434779428896790),(1339,3137889),(1340,37783433354953238614933524),(1341,1523770),(1342,89464311009554755215458312),(1343,1540348728224423943),(1344,66528373170277),(1345,16980418733),(1346,129757741686985),(1347,15369674953),(1348,139105000005805),(1349,139103590375597),(1350,1966192),(1351,15237974445029845393470),(1352,1531271707766587412),(1353,131945757810729),(1354,139105000104109),(1355,1876102),(1356,991319),(1357,15301812265),(1358,2576128492272046993798200480104454),(1359,102770058275970783453151252),(1360,136905171460262),(1361,103367843581523604846321734),(1362,89464679944432381115793433),(1363,972888031773270150),(1364,1148555359906439351),(1365,1387138925356941332),(1366,1139515171880190106),(1367,11437373172956055093273),(1370,140204713017564),(1372,139104999809221),(1373,139104395952301),(1374,17114800344),(1375,8121024567),(1378,121510330073116),(1379,991287),(1380,139104999973021),(1381,88521223381088),(1383,65289853292827638014066824),(1384,954862638751514776),(1385,12080873537),(1386,14093884496543493054526),(1387,9408947465916823945366),(1388,12544348970109400285204),(1389,16711950551),(1390,309521886228262389718572482633),(1392,1720444882952634419),(1393,1441187619047350281),(1395,111225344855152483302383633),(1396,314473646385228250089387319337),(1397,107599010140683813456879657),(1398,130857387614409),(1399,1040505),(1400,1139531116543770772),(1401,16845807764),(1402,1126006022265561242),(1403,9335174021313602289812),(1404,89464311135655545251635236),(1406,11437445230550093021225),(1407,1121523315238314150),(1408,127008023060646),(1409,12544222867120810532893),(1410,1445673074249875476),(1411,2080894),(1412,16980598910),(1413,66528373170249),(1414,12544168821175362166809),(1415,10330505466592283009044),(1416,136905708282057),(1417,138005421236425),(1418,84628386370159656615223316),(1420,12544240881519320178708),(1421,16711868617),(1422,2048768509300306193827614299308036),(1423,136905708085401),(1424,10330613566177009647636),(1425,107598567396306945705582628),(1426,13134568225872584286281),(1427,89766911556991165378666532),(1428,16711688244),(1429,12987016787981905764384),(1430,2695489),(1431,10330613552982870097937),(1432,1445708812874547232),(1433,84628386424220445135052825),(1434,8121024599),(1435,1947311891813782304172406491709446),(1436,122610177753243),(1437,954857684640210997),(1438,136905708183705),(1439,108203546837467422882717769),(1440,11363649243207575085076),(1442,1531291499445788692),(1443,12544348973407935283220),(1444,954868686602534996),(1445,11543207989),(1446,14161453204),(1447,99135754568056224639950865),(1449,11437512780696078565398),(1451,32644797613767974040444964),(1453,12550840468),(1455,2941225),(1456,1400637077976170504),(1457,139652339515511),(1458,139653413257335),(1459,140203907670214),(1460,10330568524683177787400),(1461,66528373252197),(1462,93696104730988573316489263),(1463,14093884498194169839678),(1464,1891580571160510556),(1465,3791545930403809003446374208012030985399115782),(1466,89464347758918368374235141),(1467,15839567941),(1468,140203907670182),(1469,1148550411969757359),(1470,111225344855152483302449200),(1471,2576128491667288936085706539925510),(1472,12618104419007823659030),(1473,13134568228071808999492),(1474,881516070392483148200608563220),(1475,1026913077574344741),(1476,1022612829910917951368129683543),(1477,14094388937636923261046),(1478,1540295950055694343),(1479,11437445230550093045801),(1480,153823748482210775376052040854374736666630),(1481,1490998),(1482,1531274456680013844),(1483,1085467577365069878),(1484,1531349773562060820),(1486,126456052047991),(1487,111225344864155832655814697),(1488,106113610014769),(1489,9335025395927688126617),(1490,13208332683067693391913),(1491,1148557009711120574),(1494,279807093712908632553433726984),(1498,272378244514438206082985115689),(1499,1491065),(1500,106115691405438),(1501,66528373153865),(1502,8855464075062946955301),(1503,137455463710854),(1505,13577880128860883583024),(1506,123314344747336099095494722),(1507,107598235323386772274618404),(1508,9372067517708566831302),(1509,34894767854672817126366638836999545505940800405510),(1510,1121523314097307816),(1511,1040449724912943272),(1512,13134969046789176180772),(1513,9372054006909886062790),(1514,945853897755955137763760128054),(1515,123149664657433),(1516,1121519464799273012),(1517,14093884491596093177915),(1518,4685909891718796730393),(1519,15385021453372368330777),(1520,1878051627853185044),(1521,2810137),(1522,1008892082800304153),(1523,107599010100150317097525289),(1524,14093884482798926438459),(1525,16711606324),(1526,16710549556),(1527,2576168112700828914875934930616368),(1528,10367525083570372157460),(1529,16711589942),(1531,30528955996465789566951449),(1532,2031734),(1533,13134568225872584024105),(1534,594280740504334594718378745956),(1535,688333048816540436867087261714),(1536,31133566412661804620914708),(1538,153933305774087),(1539,16980418604),(1540,139104127131760),(1541,16711688246),(1542,16710631478),(1543,136905708200089),(1544,594280739987717655566857543732),(1545,3300891446511098657377077607645892431837339656),(1546,12987079838376621940768),(1547,31435797935126603150729241),(1548,1531277205727518740),(1549,13134590746069945851940),(1550,7748752016770159183487358692892704),(1552,172880391634971897449285331096375063085062),(1553,7969898772232433631384),(1554,314466088827954716780368412692),(1555,1139532212229275676),(1557,1860053724232704050),(1558,1720444884832141391),(1559,688333048816540419273290604562),(1560,12080128059),(1562,186922681524244),(1563,19184747949722165832991921955308787927175894593309051931721734),(1564,10883876259756947587076),(1565,1531270608053706772),(1566,193520556695584),(1567,1139541005369638956),(1568,1531270607986597908),(1569,1657386792259280944),(1570,2031743),(1571,153933775577095),(1572,108203214755541697383677987),(1573,13134644787066249257001),(1574,15237830327094399754299),(1575,115457101795695838296940591),(1576,25577148472198889723119323250354501733581555138566),(1577,13134568226422339739683),(1578,118479416146543790589607942),(1579,487335862188254038473221401601543793688617),(1580,106115624075313),(1581,99516339626008),(1582,139104126632036),(1583,1139548160853319900),(1584,402943173672859391269022351191967524921361),(1585,10920940892388331905032),(1586,1135039612617457708),(1587,89464348029139843910148101),(1588,421969742677092898114105378711087295365124),(1589,1139536611080765480),(1591,3791507817615253956627998588333557120564887568),(1592,186923151433795),(1596,140203706269759),(1597,17114734823),(1598,4685981958108927680553),(1599,309519165702428380786294333465),(1600,140204444491977),(1601,38387564205351178317865007),(1604,2576168112700828883325445483077654),(1605,1535741218305245192),(1606,15973802119),(1607,13134590743870720876589),(1608,1085473625820471456),(1609,2892057),(1610,14130714927699797540944),(1611,240188780772717486579109855257),(1612,77078097811945552831226054),(1614,14499438109751106387972),(1615,4169428086949006385193),(1616,68916889258320926755881160),(1617,2941239),(1618,103374594981762692249215001),(1621,11363649242107861958661),(1622,267425577257171164430682325012),(1623,1121518367436087494),(1624,1720506457818644542),(1625,279807698175818435469571915808),(1626,12483272769),(1628,8486466114052485292127),(1629,89464679944441726964629529),(1630,2892105),(1631,139104999973077),(1632,84628386433217747979804692),(1633,1148557009912217778),(1634,292182262238213470250569220116),(1635,27808503967441503524167700),(1636,107900798693555476030062617),(1637,267426484283635825972804730948),(1638,2810165),(1639,250093207596888775321025060889),(1640,7748727257969558015385141793972246),(1641,292170473846215003929512673288),(1642,11806353092076257017881),(1644,136905708183753),(1645,136904701550793),(1646,16980336853),(1647,111225344864159682825420845),(1649,1148555360443678815),(1650,5172633493308537641615927313563680),(1651,6287752498754880331020211216056324),(1652,12618469227620675018774),(1653,93998668479510228742160406),(1654,84628386370166254490329113),(1655,2576145827663652890332513010057222),(1656,2576170576490284032236265043787782),(1657,990910679707459780),(1658,11806488226453558517792),(1659,2393596711475411674342545016012868),(1660,12482781229),(1661,13577835024694687432752),(1663,75263602232841539813818520),(1665,12987016787982039982112),(1666,2810206992015150592083740743505054499909124136),(1667,3300650498679157389822939418695243754039836688),(1668,102763306790158905553362969),(1670,990909030103941189),(1671,21103644591356310488466182758950109190),(1672,89464680070535919931039782),(1673,3726625148993387438105),(1674,1711436585126092892),(1675,257522661737785269782520864790),(1676,1616842849465811012),(1678,314473646385435442613838135344),(1679,9408960997608574730390),(1680,7971754532725210308949869229817860),(1681,1013428677709832349),(1682,118780098020886115820675078),(1683,2393581843499448031193139580682248),(1684,136904701427878),(1685,8302007727800892956829),(1686,255046176679849920945535090713),(1687,1582191373794627758048966672064521),(1688,1393944954803470532306562123364968728857985028),(1689,75263565330344543872532632),(1690,9187446939738518765720),(1691,314473646569853338256736239648),(1692,2576168106353008928520021565685768),(1693,77077323008161509486805144),(1694,4605438757239141006403171110384577788753887270),(1695,51513264203524986388969750141889331220),(1696,215420307215227240267938709524),(1697,172881887523589297107181947861687311925254),(1698,1121517267924459668),(1699,1585320401456734217),(1700,13577312604388730216457),(1702,107598382910851808959569961),(1703,108203214755541699262816303),(1705,207996898847158477818741964804),(1707,881516070650823149021578166292),(1708,11363649242107258019859),(1709,15385147566806989971476),(1711,9372031483412445790382),(1712,13208440776058035019814),(1713,106390158108042179646136352),(1714,65139919988403118505392991128179048454),(1715,9408965512754818982063),(1716,990910679573217414),(1717,16980590685),(1718,1121519464665055286),(1720,1135001672419336245),(1721,77078245480485829914345686),(1722,99135754568056224505536520),(1723,17114816570),(1724,12986944728737324990481),(1725,12986944727637813633041),(1726,12148170810),(1728,1891547581784653856),(1731,16712130686),(1732,139105000054957),(1734,15975348768584749072420),(1735,215421214057188421827633004564),(1736,89464680079549715785760804),(1737,99516339626068),(1738,139104126631980),(1739,66498742336049359281422377),(1740,15503646889),(1741,12148170806),(1742,16711876734),(1743,4828252910062378182784755912204672115803496473),(1744,292172589650866774116155965448),(1746,9408947485150357741623),(1747,12550840341),(1749,100064081485887),(1750,117110539198621),(1751,986392784549593245),(1752,842269899086995596),(1753,126041880303552395066245140),(1755,16711868629),(1756,75264524615074624495427752),(1758,12147916858),(1759,10330613552982870114321),(1760,990909029164687508),(1761,12544348973407935168532),(1762,68916889258322026468835528),(1763,9408947495604309156015),(1764,21103786607843360405955800021114101766),(1765,1531274456545304595),(1766,12544200348022960726041),(1767,628946083992661255283329531944),(1768,16980590797),(1769,17114833101),(1771,107599010140684363212816420),(1772,1080989268317118505),(1773,1080990369708310633),(1774,11437373172956055117849),(1775,14093884498192760496190),(1776,8855446054062535483441),(1778,1108016364579774630),(1779,139102516633757),(1783,309521886043776930732528926745),(1784,66800973817955370804969525),(1785,15975317252734615683097),(1786,17946687563784724360679942313751027732),(1787,10330460425648139870228),(1789,279807698323486981245152862244),(1790,136904298930375),(1791,136904298897534),(1792,8121024615),(1793,136905171460294),(1794,11437512780695071825939),(1795,990879888884989980),(1796,89464348029142592689324040),(1797,11437445230550092947478),(1800,117108257234972),(1801,1062975420369567944),(1802,250080512621206049824081870856),(1803,240188780588150954005828599833),(1804,139104060407995),(1806,119857371897885),(1807,66528037609527),(1808,609133602644441523650286567576),(1809,193140409339130255956431208457),(1810,102762421292397422382063641),(1812,16980345019),(1813,139103053717532),(1817,14647102133782165250066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3642048c091160d 0x1a1c41a49778306 0x1a1a4c0c01f10c2 0x1d1c3718d590172) (w 0x1d1438686869327 0x1e9c6e58a9f0172 0x256c26986ff1326 0x23c09b88970a02)) (q (w 0xec61d683b08d0f 0xc844c28b0d1121 0x13443574325864a 0x24444946ff8cf2) (w 0x1446178d469123 0x1b2437386fd0086 0x8ac7128b0d067a 0x2ffa028c6270452))) (q (q (w 0xda41b385031546 0x1b1437e87710682 0x8ac58680110d92 0x1852114c6270452) (w 0x2f140e98703185e 0xcf624b867719e2 0x1ab405c81d30de1 0x291a05cc33d15aa)) (q (w 0x73c523433d82ae 0x8a2049c09302ae 0x242c356422980a2 0x2b8426b80b88683) (w 0x1d9c3e186b28d8b 0x1ace382870914b2 0x1db43a98b6d0629 0xb642ed86ad1066)))) (q (q (q (w 0x17640c446f18cee 0x28bc52c82550d5a 0x2b8c06b46fd8cee 0x225c30f83408e07) (w 0x23c60c81371b9a 0x1dc650c8db28683 0x1a6a4c9c4970e6d 0x27be26289a18b8e)) (q (w 0x2f12263c6d5098d 0x135c677496992d2 0x2b8424b86ad13ef 0x30641218a9f0c42) (w 0x225c181841c9423 0x2c8411480d68607 0x20c437187170f8e 0x90c50884971066))) (q (q (w 0x23c50c8a250ee2 0x135c60e4229826e 0x293e67a83150e6e 0x1c040f784f70c05) (w 0x131a380ccef0e6e 0x164438085ff014e 0x68c24784971c32 0x1f1c59080d70606)) (q (w 0x1da43b587090df2 0x5bc0b18cd50ece 0x3064081813703f2 0x9cc46c41a3811e) (w 0x92450881a30607 0x131e04782a314f6 0xc540fc82731079 0x1c064c087090ece))))) (q (q (q (q (w 0x131e50c8a25098d 0xf6624b83d90a09 0x1d943e08c15149e 0x40c09b84c71303) (w 0x307426b8a4c898f 0x2a8c67a83151642 0x1ea43b686e30f86 0x30d43ce87a70f42)) (q (w 0x23c2638323000a 0x131e0818249026e 0x9cc3848b2f11b1 0x4dc0fe83150ece) (w 0xc540fc8302949b 0x293426388330eda 0x4dc04780910e02 0x31a2181cbf91122))) (q (q (w 0x5bc0d18cd51462 0x1b920d1c10303f2 0x35c2e784d70842 0x5c37186ad0d5e) (w 0x107421187cb0c3e 0x33d4081808f0682 0x4dc67a8993026e 0x10860478c190206)) (q (w 0x1bc40218bc51655 0x1b2436a8a470dce 0x95406b8157001e 0x1dac51787090f8e) (w 0x2b421087630ece 0x68c5c98a6d0152 0x28645128a11047e 0x40c15b8137011e)))) (q (q (q (w 0x68e08181371302 0x5e40ca8a271009 0x33d418a8aab01ae 0x1db43a386e304aa) (w 0x2b43ce87a7145e 0x24e461a822514da 0x23c0008005000e 0x29b44244001826e)) (q (w 0x40d14005803e 0x60478137000a 0x59c29380850d95 0x1dcc3f8857d0486) (w 0x181c2e985cf0f16 0x125c70c85910c06 0x141401d802f091e 0xc9460c80d7165e))) (q (q (w 0x289438486f90f8e 0x1d9c3b4876b1432 0x7f41f283150eca 0x198c04881030002) (w 0x145fc82a314f6 0x224404781370606 0x23c55582288003 0x2e4c19e8254805f)) (q (w 0x19c017823f001e 0x35c1928c3d03f2 0x1f1c67a83151642 0x1d1c3718753144a) (w 0x20cc41588310eda 0x24418180050002 0x64488137011e 0x162478c091c31)))))) (q (q (q (q (q (w 0xcec211402f8ee2 0x1bc401dc78b178a 0x2a452386cb0daa 0x5dc139894914da) (w 0x306411f8bbd02ce 0x23c11e8a25005e 0x2a544e1899910ea 0xadc3ad836b078a)) (q (w 0x4dc1518a7b0d06 0x90c6ac86c4810b 0x2a7435741a3811e 0x28a4296861d0a36) (w 0x38642c881a30e86 0x694343848f092e 0x68e09b831503d6 0x266443a80050681))) (q (q (w 0x2a543e087651386 0x161518a7b0d06 0x1ab426b80b91215 0x90c310822b15c2) (w 0x68c00287a70e8e 0x2a544e1899910ea 0x29ec341836b078a 0x2c843b283150546)) (q (w 0x3054047870701ae 0x1612481370f82 0x1405cc2731779 0x1a0c1b58a95047a) (w 0x285a002c2a314f6 0x2b412a81cf0336 0x35c0028949044a 0x1d2c38383151642)))) (q (q (q (w 0xadc04780850eca 0x1d6c54a89c310ea 0x4dc1518a7b0d06 0x1f0c5e28900800b) (w 0x35c38287090dfa 0x216029813715c6 0x2143b186fd0075 0x1b2c36a86c90e3e)) (q (w 0x9cc4a48a6d0152 0x2ef40b8816702ee 0x28940178c19047e 0x266443a808f047a) (w 0xdac1e28a951386 0x29ec34182b70eb6 0x1402981370546 0x1d943838702805f))) (q (q (w 0x4dc0478005005e 0x38640d28810800b 0x90c247862500a2 0x1f3c512808f0ee2) (w 0x21d411e82490172 0xdac1e28a951332 0x24c555402f8d06 0xbc4a4822504aa)) (q (w 0xc5459080d715c6 0x1d1c37187530f8e 0x20cc41588310eda 0x270c1b583c5000a) (w 0x1d6c54a80011332 0xa8c53d8683011e 0xadc5fc8891026e 0xa7407587208003))))) (q (q (q (q (w 0x27bc32a823901fa 0x23f45c980058d06 0x416782d9005f 0x20ec5fc82a314f6) (w 0x64c782b70572 0x218a01dc5270bfd 0x2c439d40018002 0x21601a80d680a3)) (q (w 0x1ee2049c5db0f15 0x1aba000c9650002 0x6205cc6ad13ee 0xd3c03b4019806a) (w 0x448e40779482 0x68e51b890482ef 0x1b420d2ca3711f9 0x1e4c01986d30cee))) (q (q (w 0x182a114c3e90f2a 0x226a115c3a50752 0x1d743c8423f8ae6 0x19ec33b8679059a) (w 0x225c48586ad0607 0xc0c6278a16864b 0x3ee07d82468607 0xcf61b480b90451)) (q (w 0x94a1a0cc9d18d1 0xda60bf81a70192 0x23aa1b5c8b311e9 0xd04210c8cd152a) (w 0xc8419e44c786d6 0x35c2118b451882 0x131a19ecc470206 0x149e08186ed0e6e)))) (q (q (q (w 0x305411b8a210679 0x105c298457d8a0a 0x146c35686290afe 0x1f943c5857b0cee) (w 0x5ec1268d250d96 0x40c0d781a70306 0x35a20bc083011a 0x14142be80691442)) (q (w 0x289438487c7112e 0x1d943b3876b14b2 0x8dc09b83150ec6 0x23440fc836a8a37) (w 0x1efc3108a1a8a63 0x135c44b80ad1a6e 0x846d0457b826e 0xcf22bec01f003a))) (q (q (w 0x1d9c52c8a250e12 0x141460a87630eca 0x1ba41a080428bb7 0x149c36786ed0662) (w 0x34dc35684d103a6 0x2fdc3cb45278022 0x180e36b879b07d2 0x1e9c00c8a2f0681)) (q (w 0x31041d283ab0f3a 0x1d641668603070e 0x7ac0fc83c10dda 0x108a00cc5310d1e) (w 0x1b8c51280d71c46 0x2cac10088331056 0x235c54a88eb03de 0x30542828019119a))))))) (q (q (q (q (q (q (w 0x149a00cc137187a 0x35c2118b450642 0x29643718a250206 0x1efc3e587c1145e) (w 0x9fc09b85310032 0x369c341829304d2 0x28945a240198a36 0x135c44b8d370f82)) (q (w 0x20f40fc88748403 0x1a0c420827f152a 0xeae64980d6859b 0x640358067102d) (w 0x146c6d38201059a 0x31c405c4019826e 0x19ec69b84d107b2 0x1c1c681b680d7))) (q (q (w 0x20340ec86ed098e 0x2bcc33d836b045a 0x1ac13f800784d2 0x1fc044808d0106) (w 0x1f1c3568c470bb6 0x1d5452c8a250e12 0x1d943b3876b145e 0x135c26883c70ec6)) (q (w 0x161a035c67b1a6e 0x1e44291882b036a 0x1b5c40288d7064a 0x7e41ec85f90bf6) (w 0x135c26883c703de 0x141418a867b1a6e 0x288c0e4890c836b 0x151c2ae83c5187e)))) (q (q (q (w 0x14840d983d506aa 0x20b40ea82951796 0x1d3c3a6871b0dee 0x131c36686cb0e96) (w 0x134c26b83c70cf6 0x26620d9c76f045a 0x6ca0dbc8fb152a 0xf04376871301ce)) (q (w 0x13441e381eb12b6 0x14c40f482a709ae 0x10840db8137062a 0x1dfc2ae85328367) (w 0x7545e583a50752 0x1d3438d87cf105a 0xf1c33d893b0e96 0x6ca0e4c22d09ae))) (q (q (w 0x34dc34781b515e6 0x29ec03582a70cf6 0x1fc1348083011a 0xa52166c1370a0a) (w 0x39c116880d02b2 0x7e438988d1100a 0x1ab40e980070782 0x1efc517875514b2)) (q (w 0x20c134827f059a 0x13441e3807f011a 0xc5433d8d3709ae 0x29ec09b806b054e) (w 0x35c0088422800f 0x2a43718a25036a 0xc9461288331056 0x7e41ec88d111ae))))) (q (q (q (q (w 0x19ec69b84d1078e 0x5661538137062a 0x28bc3aa8a59186d 0x6d601a80d70e0a) (w 0x26441f485a91959 0x34dc0e48387071a 0x14dc0da81370cf6 0x8b461280a901ce)) (q (w 0x1fbc3898d951726 0x7ac36b83c10f36 0x135c26883c70d1e 0xa9c18a867b1a6e) (w 0x20320dac13700d6 0x74c0e786ad14a6 0x6d446881c9942e 0xf1c347826902b2))) (q (q (w 0xc5433d8d3709ae 0x640038a7b00d6 0x11120acc1370a0a 0xcac4bf878f08b6) (w 0x6d41ef81c8836b 0x9a45c98c25014a 0x133428281590326 0x34dc26984d7078e)) (q (w 0x4dc03583150cf6 0x56600c800714f6 0x7e467783310085 0x2e4a021c3210022) (w 0x9a40218a171276 0x4419086cf0dd2 0x1ab406b842303a6 0x28bc52c86e3144a)))) (q (q (q (w 0x5643df87cb0f82 0x135c26883c7000e 0x1ac18a867b1a6e 0xfec00c8a7b026e) (w 0xf945988314800f 0x2bcc0db401183fa 0x35ec1ed8b93082e 0x1cac3e380d50a0a)) (q (w 0x1db452c87cf0e12 0x1d8c3b287670ed6 0x236401c81f7062a 0x198c03f826904fe) (w 0x10e09b8011009e 0x1c243e3848d01ad 0x2402027c7670ed6 0x10c0278ae30756))) (q (q (w 0x19ec69b84d1000e 0x1e09b801914f6 0x123c00ccaf30d31 0x2fe4003804380fe) (w 0x13e000889102ee 0x254a035c27f11b1 0x7e40354159891e 0x31ba0dac137062a)) (q (w 0xb9c35682e50b9e 0x296451287090206 0x6d43b187650ece 0x2c6c1fc41b58cf6) (w 0x1ab42e6890d11ee 0x724604869c8393 0x35c0cd880c8393 0x72441986e30ea6)))))) (q (q (q (q (q (w 0xc540f482691726 0x236433d8293026e 0x16455d821e852b 0x72403c815500c2) (w 0x265c14a876314b2 0x19ec149868f0122 0x186081830280b3 0x203461e81cf142d)) (q (w 0x20cc41887530f8e 0x4dc2be831500c2 0xf040af81d480c3 0x1ab435781d91796) (w 0x1d5452c880d0206 0x2a40308763145e 0x8b4612857d015a 0x64c134831f1726))) (q (q (w 0x56433d81b500b2 0x123c09b868f009e 0x1c24884970936 0x4448817717f2) (w 0x16622d84a0809f 0x1c5411980e702b9 0x31345e2878b0d96 0x234041841504d2)) (q (w 0x1d5424884970936 0x1e63848d8080c3 0x39e09b8b2f03ee 0x13c00c807f00d6) (w 0x5dc0008007091e 0x2d6a003cbf91122 0xb645f9404f813e 0x2fe40bb8007013f)))) (q (q (q (w 0x25f402c8994800f 0xda406c87371312 0x16652c8103145e 0x128412a818711d1) (w 0x2e439b845b0c42 0x16446b88e311b6 0x140459584cd09a6 0x1cac5178011112e)) (q (w 0x311c3b18a590206 0xf6460a87670e12 0x4dc18a876b0f8e 0xd043108d6480b3) (w 0x176a05cc10318d2 0x1dac3e381370402 0x7c418a8d6b02ab 0x236407381370d06))) (q (q (w 0x33e45ad807f04fe 0x22440bb8007013e 0x1372003c98f17f2 0x29cc0d341598f7a) (w 0x33406386cd04a6 0xc52063c08d0106 0xb646b6415d960a 0x8dc62d824682bf)) (q (w 0xaa40dac883111a 0x73e45281c98582 0x7562d1822b16e1 0x165419a89730d25) (w 0x14140ea8a6b07d2 0x1e6c24c8673182a 0x11f453541d98dae 0x1a4c07285a30b2a))))) (q (q (q (q (w 0x1f04512881b1b96 0x1bb438881d90f7e 0x352072c4990ce6 0x1654034878b1c66) (w 0x305428281d90b46 0x2440e740698932 0x1c000891d039f 0x4dc073833c8403)) (q (w 0x1d94512876314b2 0x105a10fc7670e12 0xe46bd8dbf07b6 0x87c04683690172) (w 0x29643e787090e56 0x1d943b3876d145e 0x141460a83150ec6 0x24a115c57b026e))) (q (q (w 0x8c411786ad0d96 0x28bc63480b90c42 0x234042409394b2 0x7dc0f580b8810b) (w 0x24c38480848173 0xb9a049c7630ece 0x2e2119c2e114a6 0x1db43718cd5010a)) (q (w 0x1efc3e58a2f14b2 0x294457042cd826e 0x134c10d879905cb 0xc9658d89b48607) (w 0x1a4c114805300d1 0x206c11f87090106 0x1d943b3821f14b2 0x135c26883c70ec6)))) (q (q (q (w 0x14140ea8d3709a6 0x14e24c8673026e 0x335448081eb01c9 0xf1c15482c100a6) (w 0x19cc24c8d3709ae 0x21242f98b97026e 0x14e15f88f51272 0x25244c58b1b1279)) (q (w 0x34dc269894100a6 0x14e09b86730932 0x7e42c8860d1291 0x335434985cd03d2) (w 0x29643b6881b0d5a 0x14c3df87cb0f82 0x19cc24c826911a2 0xfa41b1880e80a7))) (q (q (w 0x1a636987930be6 0x2345178a590171 0xe943498a791032 0x39624c86730752) (w 0x104c49780691211 0x7ac07281d90afa 0xf1c15f822b03ee 0x198c3398d3709ae)) (q (w 0x247413f80530afa 0xc342098bf90002 0x126409b85050d3e 0x7a430740698be6) (w 0x1ab466a86930b9a 0x1e8452c876d103e 0x1a4638879d0f4e 0x4dc28283d30ce6)))))))) (q (q (q (q (q (q (q (w 0x16410f40698932 0x135c5498cd50456 0x198c3398d3709a2 0x126409b85050afa) (w 0x7e46f987a680b3 0x1a402c899918e2 0x247413f80530932 0xc342098bf90002)) (q (w 0x289463840598d3e 0x126402c87c1059a 0x247413f80530afa 0xc342098bf90002) (w 0x9fc46c81370d3e 0x104c0008bf9123a 0x104c100869f061a 0x2472029c69f061a))) (q (q (w 0x14c0008059813e 0x1a7c186841317f2 0xc3420980070016 0x55466a40078d3e) (w 0x73a029c0e70342 0x1a6347830d0d3e 0x15fc29483a50721 0x1ab463884230a0a)) (q (w 0x28946ad87c303f2 0x1c1c3848cd514b2 0x39c06b81550e0a 0x91c03f88d900a6) (w 0xf1c2688a7b046e 0x36ac15f8d370552 0x1264339827f04d2 0x1a40038bf9026e)))) (q (q (q (w 0xc342098001123a 0x1f1c61e40698d3e 0x73e04f8bf881cb 0x756186869f1121) (w 0x108a0ecca771a05 0x296451280b9002e 0x33543828707145e 0x4dc029815501ae)) (q (w 0x1a4005401781ce 0x35c3a4880c8173 0x24c66a81a1032a 0x30540738017092e) (w 0x1c1a049c137059a 0x35c190815597c2 0x4dc2be8053002e 0x5c3418d6a802f))) (q (q (w 0x8dc123807f17e6 0x2e40ea81cf000e 0xa940fc829480a7 0x65c06b420199aa) (w 0x1d9c5178709101a 0x123c6cb82010ec6 0x104c03f8b93002e 0x1c186869f0122)) (q (w 0x9a413f81cf00d2 0x14c53d80b9026e 0x6cc282401783aa 0x1c3404980850086) (w 0xb343a883c70152 0x6dc40684fb1b42 0x6840ca81f703f2 0x2e4c2be8cd5054a))))) (q (q (q (q (w 0x1c00b82470c66 0x9a405c805314f6 0x75409b81cf04fe 0x121438985848087) (w 0x2bb44bf40698bda 0xc844c4899506de 0xe8403040938646 0x24c0348505082a)) (q (w 0x6640cb85cd01ae 0x21460a80a902f6 0x203457e8c2d0d5a 0x1c743e385df05be) (w 0x28bc3aa8a590e12 0x10c3b187670ed6 0x2e4c2be83030466 0xa9c00b82470446))) (q (q (w 0x1c0298a7b0cf6 0x75409b8269039e 0x1e5fc827f11b2 0x5e04180a702b9) (w 0x1a7c186841302ed 0x1522003c98f000e 0x1bb2021ca2f14b2 0x24dc59240538266)) (q (w 0x1a6200843880c3 0x1e42049c7b10f05 0x29e36a85d909b2 0x247205ccab9069d) (w 0x3645c9415d8576 0x310a0bbc2690f06 0x2cda0bdcc2d1492 0x5720cac039007e)))) (q (q (q (w 0x5de46c8a8d02ee 0x9a40d0c7b91261 0x23bc50180d9129a 0x6b20bbc1771412) (w 0x6d444441b3807e 0x6d615d82a90582 0x6d60da82bb0255 0x740668c410329)) (q (w 0x6de5938cba819b 0xdbc5bf81270de9 0x1db438e8b6f062a 0x2064412881f14b2) (w 0x1b2c0938016839f 0x1a4c24a878b14d6 0x5941eb83e3039e 0xfc19a81b7175a))) (q (q (w 0x15b45f785d70b9e 0x1bb200bc67303f2 0x319c09381330682 0x28bc3b68731062a) (w 0x95a0e7c819104a 0x314c36580a90462 0x1d9451787cf04b6 0x14aa0eac56d0ec6)) (q (w 0x73c100c321064e 0x154391818b039f 0x4cc06681ad0042 0xc546298607024e) (w 0x1cc43d087d10df2 0x209440f88210eda 0x15b40fc800709ea 0x75463083e6819b)))))) (q (q (q (q (q (w 0xcc3c587250f2a 0x1c27a80170f22 0x1a4c24a84a30b9e 0x19cc5f785d7019a) (w 0x314c12d87670e56 0x1be430387650f9e 0x5e0fc856d0ed2 0x80400b813b1091)) (q (w 0x1d8c3b28a2f0f9e 0x349c42440178ada 0x213c00f801d0042 0xc540938133063e) (w 0x3343498495002e 0x7e42b68bef0bae 0x5e3bf85990ce6 0x7e45f785cd04e9))) (q (q (w 0x2c448240cd8ce6 0x23d447f8253179e 0xd2c5e7878e8317 0x1fc2e2832f1522) (w 0x62c5ad85370a76 0x1ab42e6854d02f2 0x1d945178a59144a 0x19cc32884130ec6)) (q (w 0x62c1ab8b8083ab 0x21042a08a2f0f52 0x23fc5e789050162 0x31c628421f91ea) (w 0x62c557819902fe 0x1c1440c84a30212 0x2f3c48280b1043e 0x23d447d884111fe)))) (q (q (q (w 0x49c2bb81f90ce6 0x21940ac40c78266 0x2dbc56c8a910bae 0x207c52c87a10d5a) (w 0x1e3a084c6731032 0x2dbc4158a251522 0x1a4c247850f099a 0x11b45e783750212)) (q (w 0x16cc197834b17a6 0x14dc29d807f0b8a 0x49c09980c716b6 0x15dc0ea8315024a) (w 0x7e432884f5019a 0x1a7c003828b0ce6 0x2874062830d0826 0xaa453d8beb002e))) (q (q (w 0x5dc2a08059057e 0x26fa00bc2bb036a 0x20bc2b686f919f6 0xf0c1e48c2d02f6) (w 0x236433981f9002e 0x2f0c2a64017951a 0x5c00540598a6e 0x31e56d8104802f)) (q (w 0xa040e440cd9622 0x1f3c0304109923a 0xd4c1b7877d144a 0x2e4a030c3350802) (w 0xea46984159887a 0x154c2978403080a 0x1f5c20f8373164a 0x262428c8d9f0f0a))))) (q (q (q (q (w 0x277c4dd894110ca 0xfc0308335007e 0x10fc19d80a680c3 0x107c11782310ce2) (w 0x1fb437786f70e2e 0x1d2c3a787510ea6 0x60c058840104a6 0x24f44be88591352)) (q (w 0x1e0c28c8061134a 0x24441548a7b046e 0x2512030c6730826 0x26b44ee80a7887a) (w 0x36ac56d806113ea 0xc345f5828b000e 0x23d2030c109018a 0x10f451c4177946e))) (q (q (w 0xafc3c181770346 0x1845f5800715b6 0x1ca030c109002e 0x184039c46d079a) (w 0x4240628007002e 0x1c13480cc802f 0x236400b891d0ca2 0x38a200bc00b0576)) (q (w 0x4ac4494061897a 0x20ec15e88fc819b 0x62e5648a890213 0xa8c3d782b90dd5) (w 0x1c00b80cd0333 0x34c1008a46819b 0x1e9c3d186e31452 0x1fc6fa842302fe)))) (q (q (q (w 0x5cc0b283e3048e 0x123c2c881b7175a 0x1a0c11b86990d2e 0xfc0fc8583066a) (w 0x6d625c878c8347 0xf8c5178c4d1275 0x6dc5d6876302e6 0x1a740928591062a)) (q (w 0xa9c41d84bd132e 0x160c0d18a7b0cf6 0x5c347841303f2 0x92401f80c5000e) (w 0x1dfc546833505b2 0x37640668bed123a 0x18456841a392fe 0x365434e41b7846e))) (q (q (w 0xa9441d84bd0393 0x104c0db8a7b054e 0x5c48e85f3018a 0x68e06681a3000e) (w 0x6d62e181b51c25 0x260c084c0610211 0x68c20981b5836a 0x1dfa0d1c007002e)) (q (w 0x6640d141d59446 0x46a0d1c007002e 0x46e2e4858d046e 0x2472100c2811125) (w 0x1e0a027c061009e 0x16446ca81f91a3a 0xa9441d84bd0d3a 0x29ec33d82d3054e))))))) (q (q (q (q (q (q (w 0x1cc6ed8413009e 0x11b453480cd018a 0x66400b80070346 0x62a027c007002e) (w 0x5c0d1804f1626 0x2a00bc8d9000e 0x9fc00b404f996a 0x14e0938052819b)) (q (w 0x62e50c8a2516e5 0x224a066c0cd111d 0x25bc00b41a38512 0x87e2df8640802f) (w 0x1c0668199002d 0x1e0a00bc99d000f 0x7f418a40cd8cbe 0x19a400b41338266))) (q (q (w 0x7f659a878e802f 0xf320f0c1e10321 0x16dc00542299bfa 0x8ce2df800a8457) (w 0x2e9a123c65b15ad 0x12d44c7425b8c9e 0xa5600187c884eb 0x36e2166c0030fbd)) (q (w 0x196c3d24303850a 0xcee32487d28663 0x200a034c64900d1 0x159c68b433d8006) (w 0xd5e32189a2869f 0x3721b4c17116ad 0x157433840dd8c9a 0xdce6f3886286d7)))) (q (q (q (w 0x2c721bac00314d9 0x192446a4327864e 0xe3632186b0870f 0x2ba2084ca8b0211) (w 0x1574333439185d2 0x57e0af89f28743 0x6521d2c6491191 0x190c6444195803a)) (q (w 0xeae2348aa68753 0x23e20cfc453033d 0x2e7468243c18ae6 0xf1e33e8a62878b) (w 0x3621b5c64b06d5 0x18f41d040d98c86 0x4609c80108793 0x95a09cc3c30329))) (q (q (w 0x28bc086810b15c2 0x5fc2f4410b94b2 0x43652c8a2f0bae 0x5a0bfc5550f05) (w 0x24f20cac2690716 0x6545c9438b9316 0x24720cac0170c8e 0x5c0ca83c38006)) (q (w 0x29642cb8aae802f 0x1a0cac647145e 0x842a343c38786 0x15644d643d78046) (w 0x5c43143d98ac6 0x806100899c87b7 0x117c23880bb0121 0xfa6100815c87cf))))) (q (q (q (q (w 0x232c04b80b714cd 0x2441f382b90332 0x247418680030d3e 0xfa4100889307b6) (w 0x2de1a4842c812f 0x806318868b0d1a 0x308204bc0971339 0x5c12e43e785b6)) (q (w 0x364c5ad425d8d3e 0xb044ab83e9917a 0x248c4eb83f98552 0x22c41294405802e) (w 0x10560588a2f032a 0x34e220bc0171245 0xdba20fc2d90162 0x1c43144218672))) (q (q (w 0x101620280030873 0x2f41cb847f1b89 0x2f6229840b195e 0x249221fc46314d1) (w 0x26c41d446984d2 0x24e420f898c88fb 0x12dc6b444859312 0x22b4250c32d091b)) (q (w 0x118c13488470947 0x32f41b844c78582 0x124c3d644dd8a06 0x2bc69c44cf899e) (w 0xf842678d0f14d6 0x17642ee84dd07aa 0x19cc2ae83530fba 0xfc26981370c8a)))) (q (q (q (w 0x19cc5c4872689f7 0x1f0c6bc450f8caa 0x318c0d6870907ce 0x924167830f1826) (w 0x2e0a1f3c03f026e 0x7dc0558a6b0672 0x1f3c629831503d6 0x1a4424980af0eda)) (q (w 0x34e4419882b093a 0x143c1f38ddf1a6e 0xfc27d892b0ae6 0x211448d8921123e) (w 0x2f6409b84d304d2 0xd742348645098e 0x195404b8673080a 0x2be1548a7b0472))) (q (q (w 0x28042468249033d 0x22b422986550816 0x101434f80af04d2 0x2be1548a7b0582) (w 0x67e11b8a3f117d 0xce611b8a3f1171 0xce421e843f0f05 0xf9e160819f1726)) (q (w 0x22e4460803f083d 0x67c6d6848d915e 0xf9e160867307ce 0x107c495843f124d) (w 0x249448a803f087a 0xf9e33983e7123e 0x102c2298d2b1075 0x215c5968cd4887f)))))) (q (q (q (q (q (w 0x9340d644c783f2 0x22ac384872b01aa 0xb6466a87630ece 0x10841a0424d8c8e) (w 0x1c143858a2f0de6 0x13343fb80a501aa 0x19cc2bd8d370dda 0x7dc0f5864705b2)) (q (w 0x7ae01f8573049a 0x22ec0f5848f1ad1 0x2f944608839116a 0x102c50088af1172) (w 0x34d41a884530ca6 0x8dc21f8a3f018a 0x64c05783e70516 0x101404b80c5061a))) (q (q (w 0x2be1548a7b0582 0x7ae42384630941 0x7de6758a511949 0x1dfc057806b1239) (w 0x1e603c80d4815f 0x2e32057c0af0015 0xdc2126cc4717c6 0x3921a0c023003a)) (q (w 0x30b44de8831026e 0xaec05740e58ce6 0xc02840af8016 0x248c05d800686e3) (w 0x101640780ae87cf 0x18da210c4cd195d 0x14ec213842b0402 0x67a100c23716b6)))) (q (q (q (w 0x802213c43d15b6 0x2362100c4630ca2 0xce41008783084e 0x2fac160828b1726) (w 0x2bc04b80c5061a 0x5e402c4201880a 0x80465a4059835a 0xfc2bb80588403)) (q (w 0x10a02cc1f90ca2 0x7ac45640438c8e 0x194c52f41eb8582 0xaec4b782008673) (w 0x109e2318cfe8403 0x350a215c2bb17d5 0x13743ee83d507c2 0x134c1a98567099e))) (q (q (w 0x18dc346834887ab 0x14dc212853b0b12 0xf544a386510a96 0x250c11b803f026e) (w 0x24f449c88491282 0xb7416d88d1122a 0x2d8c072835d05b2 0x27aa1a4c4530d3e)) (q (w 0x26ac4ed8943087a 0x2494160819e87c3 0x245221fc453084b 0x1c5c2468ca51b5a) (w 0x20cc41882c10ea6 0xf8421f84d315aa 0x10ac1a484530ce6 0x2f340628349078a))))) (q (q (q (q (w 0xaec229835d0856 0x10140578097196a 0xfc1ea43498402 0x9a448d891f1256) (w 0x39423484d3049a 0x2f6409b869f0d4a 0x2aa126c2db05ba 0x6040be8b0f002a)) (q (w 0x1bec69c836f169e 0xd4c2b383870dc6 0x24ac4198831007e 0x134c56a891b123e) (w 0x394126846904d2 0x1a943398bd9026e 0x233a00ac2bb0d3e 0x54134817d8576))) (q (q (w 0x1a34532401594d2 0x102c0c0c6370d16 0x5632a8239002a 0x251c01f813707a9) (w 0x24e442489411286 0xb7416d88d1127a 0x1a7c5b180e505b2 0x32940bb855e81cb)) (q (w 0x20c415f87530e2e 0x10942698ad51066 0x3941e283e10ce6 0x5453482bb018a) (w 0xa2c11b818081cb 0x54072840b0ca6 0x32ba00ac0c5061a 0x19542058a010372)))) (q (q (q (w 0xd2400a8cb481cb 0x80420280af012e 0xaec13f8926802b 0x134c0fb8ad4815f) (w 0x249416c80b102ef 0x1a7c5b18673122a 0x2bc15d827f0303 0xcac69a40af84e6)) (q (w 0x31413980af0373 0x25c2028201002a 0x8ac29a40158016 0x5600a899c815f) (w 0x9820fbc235147d 0xa6c0608789037e 0x1a0c2618aad0d36 0x22b432a80050472))) (q (q (w 0xadc15e89151246 0x24740178240800b 0x1a7c05d8007000a 0xb64167809f018a) (w 0x4030863e800b 0x2017c69f061a 0xc3448e80030332 0x130c6b440c18d3e)) (q (w 0x3020dfc40b1402 0x16002809f1b6e 0x24fa04fc48b120d 0x105c001800704e6) (w 0x248c5458b3a8183 0x66448e4201800e 0xb4c0028a7a849b 0x105a002c097002a))))))))) (q (q (q (q (q (q (q (q (w 0xe22100c2010006 0x34d2169c40b0ca6 0x3140db42db86be 0xb7423a8a6885bb) (w 0x24fc4d3843d13a2 0x2d8c00388e11396 0xb76062869f04d2 0x2ec003802f1245)) (q (w 0x37a017c69f05ba 0xf8406c81371972 0x1aa216ec69f1b9e 0x1b6c68143499b4e) (w 0x2c42698ceb194a 0x9d409b834911c6 0x1a64257811b1812 0x2d8c6f38dd10d2e))) (q (q (w 0xbc34f82691726 0x134c70b411b8d06 0x26a44d889ab03f2 0x9a45c9811b11b6) (w 0x46e341802f197e 0xfc05881f100f1 0x23643c78d9512fe 0x17cc1b9869717ca)) (q (w 0x32fc1348b930236 0x46e01784130d06 0xd264928d63124d 0xdbe269813701bd) (w 0x2aa1c4c925124e 0x17d4296843b02ce 0x1a6415c8e2a8157 0x24741e2c68302cf)))) (q (q (q (w 0x10e2017c02f0236 0x1c4e9411b84ba 0x1c4d343d584ba 0x27320c6c69f031a) (w 0x1c47089cb06de 0x273212ec25d07aa 0xf2a1b7c887000e 0x143457b83b300f6)) (q (w 0x35c266807f0a22 0x1d9c52c87090d5e 0x12d423183150ec6 0x101615388c68797) (w 0x118c56486311a55 0x22bc21e88c4884b 0x109442f442b917e 0x2d842ef443f8236))) (q (q (w 0x231c01f80b1025a 0x11a647589e11292 0x1412245c1f90809 0x1b44ed88bf01e6) (w 0x2f5442980b107c6 0x6b4009848508d2 0x1f1c08180d704d2 0x1dac52c87090e56)) (q (w 0xc5403c87630ece 0x19ec5f2848b145a 0x130c00c406d807e 0x376403680198136) (w 0x762036c43f0236 0x23942698be9026e 0x10fc03688e311d6 0x263c20f878e80db))))) (q (q (q (q (w 0x19ec01f82691726 0x2aec15288cc81e7 0x4dc2698d37091e 0x3cc47188e50c8a) (w 0x1b633d843f00da 0x1094079c2a71171 0x26ac4138be883b3 0x24f21f1c1f903b2)) (q (w 0x7644d58bdd04d2 0x1b608d806d1352 0x30c208dc2a31259 0xa8c1c4406d80da) (w 0x1a7c000892283b3 0x1216151891e887f 0x25c017806d14f5 0x6d2017c005002a))) (q (q (w 0x10f44ff406d997e 0xf842af82dd13c2 0xd7434f82690b62 0x24f21f0ca2300da) (w 0x134c13481f91c2e 0xf844d489b11356 0x1b63418a2300da 0xeba1f0c55f1285)) (q (w 0x21c04f83af9c56 0x1cac37c80d700b2 0x5a43b387690e12 0x15dc01f8a2d062a) (w 0x4241c48bd703f2 0x149415b879680b3 0x288c02c892d0d06 0x27e52c8cb080b3)))) (q (q (q (w 0x33544d787630a96 0x35e09b81f90a8a 0x195406b8a231361 0x26ac1b884d3127a) (w 0x42402c891f1352 0x1661ae806d0402 0x340c2a5809f0f7d 0xd7434f88eb1b9e)) (q (w 0x238c47284d311b6 0x16602c88d880db 0x10ac0fc812d0795 0x2d8c33d803f08d2) (w 0x3644d8409f8d3e 0x16c404f893d135e 0x1a7c0da8269084a 0x63204fca2306ba))) (q (q (w 0xb741f040d784ba 0xd7434f82690b62 0x9a44a44109813e 0x6364f089ed17ba) (w 0x63408483e31351 0x27e511809f01ae 0x2ec003830d1691 0x1a0405b40d78d3e)) (q (w 0x12d465f86310cfe 0x16406b80b788c6 0x76424240d7813e 0x27c06b8a230236) (w 0x23842128a12813f 0x35e4718645000e 0x373c09b865100d9 0x1dda036c69f11ca)))))) (q (q (q (q (q (w 0x27c02c806d01ae 0xbc02c8a7b1446 0xbe0028015012e 0x24b202cc017134d) (w 0x102c0c7406d86b2 0x35e56d802e813f 0x135c2688ae719dd 0x32cc19985290df2)) (q (w 0x1fe43b48a2d01be 0x273466a813707be 0x7e44e78861130a 0x274a06fc03f002e) (w 0x376402c80df002e 0x102c50081e48213 0xc4a0c6c4530ca6 0x63e32981090816))) (q (q (w 0x376402c80df00d9 0x37e52e892680db 0x131c68183510841 0xc543b587c701be) (w 0x1b206fcbe503f2 0x23020c7c18f1b6e 0xd4469a41b5854e 0x6d4263826903b3)) (q (w 0x1014229829f018a 0xa7c0798453053e 0x249a079c10908a6 0x22dc03f86a90546) (w 0x1b4242845301be 0x63c53d80f30236 0xbc002801501ae 0x191c5f9406d812e)))) (q (q (q (w 0x240c15e8c2681bf 0x37c00340f386e6 0x9a416d40df90c6 0x31406f845314d2) (w 0x3ca06fc02f012e 0x1a0c54a86990786 0x248c001843e81e7 0x5407986a28213)) (q (w 0x2f2036c0df00da 0x114c534828b06be 0xc3406b80df00da 0xbc04b80c50d3e) (w 0x2344323800680db 0x115c04f826911c2 0x1c04f88e0817b 0x115c05e88cf0006))) (q (q (w 0x114c14f8a12813f 0x5c470818d14f6 0x2f60368015005e 0x194c15c81bf1151) (w 0x233c001800108a6 0x27c34f830d017a 0x1b6017801500da 0xd442e98bc913a1)) (q (w 0xf7c26381371966 0x274c4e681f90aee 0x1434f8059002e 0x25c017806d15b6) (w 0x36dc03680151446 0xb4c3bb4059805e 0x5c47080df0516 0x314186802f00b2))))) (q (q (q (q (w 0xa82017c015012e 0x9fc01740598b1a 0x10fc0cc892280db 0xc3434f80bb000e) (w 0x4b40438374813f 0x1b404f8014817b 0x1c56d843e813f 0x1b404f80c10c8e)) (q (w 0x186a04fc02f061a 0x118c337862d0c56 0x2cfa060c09f002a 0x249c4f582cd1946) (w 0x35c1b88c1081af 0x26aa06bc78f0162 0x37e48f89a906e2 0x27844f683711259))) (q (q (w 0x9cc1f080df01ae 0x16245e940d797fa 0x22fc261869b1c06 0x194434189250572) (w 0x14f434d40f38d3e 0x230415b84c3120e 0x1a0c34f89270572 0x187c01b80aa831b)) (q (w 0x251409983150c3a 0x40c5ea8615122a 0x2a3c3b687cf1906 0x17dc3d48a59082a) (w 0x1acc3df87cb0f82 0x4dc1ef84d31a06 0x194405d80f3031a 0x24f201bc69f1b32)))) (q (q (q (w 0xdc44a440ab81be 0xdc4f089ed125a 0xd7406b8d990156 0x35e3f98914806f) (w 0x22b415e8a9511e5 0xdc405e88c081bf 0x37c06b838f0162 0x1a0c01b827306e6)) (q (w 0x29dc1a440378826 0x247c4938137122e 0x245206bc11b0546 0xa8c492892717ba) (w 0x30401b8a7b04e6 0xbc0028015012e 0x5201bc06d013e 0x2de01b809f016e))) (q (q (w 0xd22060cc11124d 0x30409b84150f7e 0x24944968927122a 0xeba055c0ab06ba) (w 0xdc40588907017a 0x16c43c783e1056e 0x9cc055835d0d3e 0x288c06b80ab9446)) (q (w 0xdc05b80ab14f6 0xbc0028015012e 0x6e2002c06d013e 0xbc04f800504e6) (w 0x164ce8097018a 0x33ac55782e51949 0xbe16c80b1002b 0x18e432a8007127d))))))) (q (q (q (q (q (q (w 0x1b613f8072806f 0x23bc50180d91299 0x275c3fa8006813f 0x2f441bf40ab8d3e) (w 0x2f601680b78f9e 0x3061bf83f50091 0xdba06bc01711c1 0x1a7c1f340df8d3e)) (q (w 0x1a7c18680bb0002 0x2ee00383f88003 0x2ac134869f16c6 0x27e04f8a088157) (w 0x2c454683a911b1 0x2e4c3c1819f05b2 0x25c15482c114f6 0x308a04fc09f0ce6))) (q (q (w 0x27c05540f3868e 0x314002826900da 0x166c1ee409f812e 0x136426d86cf0f16) (w 0x8bc57082310d96 0x1be455785cf18ce 0x29640ca810d0e56 0x1d8c3b38769145e)) (q (w 0xe9c09381388207 0x1be43b18607062a 0x94c693874f145e 0x4360fc8aa102f2) (w 0x28bc3e8813b039d 0x4343498819103e 0x2c45f785cd0bae 0xb642b6859902f6)))) (q (q (q (w 0x2e4c3bf81f9033e 0xaa41608a8d14f6 0x1403684f50ce6 0x1a7c5b18097018a) (w 0x40e2b68102821b 0xc540968d231195 0x25340fc82d90206 0x21f44f28a0913f6)) (q (w 0x119c08689c7133e 0x9a45b1806d0156 0x27c34f8097018a 0x2ac54388d9000a) (w 0xcb46b4409f800a 0x46e6d688ae821b 0x385a093cdad1181 0x5dc09341338336))) (q (q (w 0x67c08d82d90162 0x19cc15482c114f6 0x46e34f8b63012e 0x95c0998621083d) (w 0x134c16c8ceb04a6 0x23bc4f2894d0162 0x9a45b1811b13e2 0x25c34f80ab013e)) (q (w 0x2ea04fc00b02ba 0x5c134893f0c8e 0x1e0c1ad84268157 0x22a41348b9301b2) (w 0x2a34055840b1a56 0x25c062806d0582 0x2ae002809f08b6 0x2ee05582bb082d))))) (q (q (q (q (w 0x280415d82c10945 0x194c05580bb0816 0x2ae002809f08b6 0x9a45b2800707d1) (w 0xaa453d82c10d3e 0x78408f829a8177 0x18c42a883cf017e 0x8dc05d835b03ba)) (q (w 0x25c06282a914f6 0x116c05582690ca6 0x6e434f8005013e 0x27c04b80c504d2) (w 0xc341e181088177 0x116c19580e48237 0x2ac34f811b0516 0x31405d8005013e))) (q (q (w 0x27e005830d012e 0x274406c80370cdd 0x31403980d707aa 0x1a7c3528007012e) (w 0xde002846d14d2 0x1ce216834312a9 0x32fc318867f0d02 0xda055c46d096a)) (q (w 0x27c00280ab1636 0xf5454a8902806f 0x29ec0fc81f10d06 0x134c16c8bdd1c2e) (w 0x2d8c00389cb127e 0x1a7c06f800104d2 0x25c04f80d7006e 0x3ca000c0051636)))) (q (q (q (w 0x40c18a400788ce 0x27b46f089e91286 0x21a44c689bd02be 0x2ee34f8b6313b6) (w 0x25244a384d30a89 0x40c4fa40d79282 0x27044ef899510e2 0x3660fc80d919aa)) (q (w 0x27fc0588ceb1c15 0x36ac06b80d913c2 0x2d8c01b8be50176 0xd84003869f04d2) (w 0x25c06280050002 0x2ee000809f0032 0x1a5c71582bd1b29 0x17cc66c862b0d32))) (q (q (w 0x404f80050176 0x2344269802e813f 0x1a7c5b188e511c6 0xbc534809e805f) (w 0x42338269006e 0x3362017c097000a 0xa2c00280010caa 0xc3404b80c5005e)) (q (w 0x9cc000c0051636 0xbc5b18438805f 0x134c00a40378d3e 0x27e13f8000802b) (w 0x27c00582bb03d5 0x259c4a640bb806e 0x27c415d892681af 0x37e15d818081b3)))))) (q (q (q (q (q (w 0x37c4f280511261 0x35c34f8b6305b2 0x25c05d809f01b2 0x9d434c4051805e) (w 0x2ee0178b92813f 0x1e3c00ac0b10029 0x25c05d82d9131e 0x2ac34f802f16c6)) (q (w 0x16002803700a2 0xc3400b8adb0211 0xbe000800504fe 0x9cc04b80c50371) (w 0x26740008005005e 0x61c0c28a468003 0x2362002c25504ae 0x15bc4bf402f8ae2))) (q (q (w 0x1465778000806f 0x23f204bc63b0cc9 0x1a2c02c40ab857e 0x2ee67c8d9480b3) (w 0x267206bc3270a5d 0x37e46c80d984fe 0x96203ec0e300f9 0x2efa071c61702b6)) (q (w 0x21ac5df40e59b0e 0x8dc32c86df01e7 0x2672081cb070f1e 0x10f44bf410984d2) (w 0x26746c386368237 0x26244328a6a824f 0x4e632d8bbe8267 0x8dc09dcb9304e2)))) (q (q (q (w 0x40e00b810282bf 0x10dc2088017024d 0x8dc1678413053a 0x13a416781031532) (w 0x55408c4103802e 0x2c6c29c897f065e 0xc342e280f90442 0x116c52040f980fe)) (q (w 0x25fc5f88118824f 0x104c07c877f024e 0x1e3a07cc32b00fe 0x15c1d180f9198e) (w 0x26746c38bbf004a 0x36424c823700fe 0xc445ad801701be 0x6ec0de8daf0206))) (q (q (w 0xb3c14e829b0156 0x57a055cac7046e 0x13bc16780ab002e 0x5c2748017160e) (w 0x3e62448a708157 0x32d2081c2d11725 0x5c58340ab8156 0x40e0818a7a8233)) (q (w 0x312c0b68d8d0fad 0x115c69d41558aba 0x5de39988e282bf 0x1bba099c9bb0265) (w 0x38e6928c9d01c6 0x37da055c0ab1239 0x2f8c6024107820e 0x2aa0bdc43714fe))))) (q (q (q (q (w 0x122427640ab8576 0x2ac005411d823a 0x37441cd86988157 0x15b40b681a88303) (w 0x61e201841c830b 0xf420c6c8010c01 0x1c820c7c58f03c6 0x1a5c25981958b12)) (q (w 0x66e35d86991ba2 0x6566e881950d2d 0x67e35d869905f2 0x6d62de84c51569) (w 0x2ac58482370335 0x66e53d8017059e 0x66e0cd86590f1d 0x15d42b48c6b11cd))) (q (q (w 0x2c24167813a837b 0x66c1688d9b002e 0x314568413b8156 0x22ba0cdc13b0826) (w 0x8d453d82a705a2 0x247409d819b046e 0x140c2e686c28277 0x361c0cf419b8c0a)) (q (w 0xb3c0558b09133a 0x4ee09d8a99002e 0x4ec11a82370205 0xc5fc4103923a) (w 0x8945c9413b8206 0x1be401d8422837f 0x1f043e28a250ee2 0x23f42808a8b0efe)))) (q (q (q (w 0x123c2c88d95131e 0x66434c869714f6 0xc3c18882b70546 0x96c2e68103011e) (w 0x2ac58486bd099a 0x5c09d8d87059e 0x2ae11c819e8077 0x20fa01dc03b0231)) (q (w 0x328c5d2410384ca 0x36fc426413b95fa 0x2c455784d504a6 0x2b1c0018914833f) (w 0x7761148b66839f 0xdf20f0cb670f05 0x31944ba4045808a 0x79663d878283c7))) (q (q (w 0x7ae4bf8b1b0f1d 0x2ae32d83050155 0x108c61e833719cd 0x28bc51287c3168e) (w 0x2c3c38287070e12 0x126409b803b01ce 0x2e52100ca2101cf 0x8860588a210f3e)) (q (w 0x1e0c3c7811b11b1 0x8a45c981dd02be 0x267408480c500da 0x8044bf406d81b2) (w 0x23645c98237131e 0xaa453d806d1636 0x3ca06cc0d9133a 0x1e3a079c2370d12)))))))) (q (q (q (q (q (q (w 0x29ec5c982370442 0x36407984990552 0x361c1548a7b00da 0x2674134899d002e) (w 0x1b6005815d0016 0x2d6c03f80e712fd 0x3641c5894881b3 0xec56d806b131e)) (q (w 0x10f4082878280d7 0x2e4c46c878f12fe 0x3204035c06b04fe 0x1b41548a7b133a) (w 0xcbc195837881b3 0x30f467383d30836 0x1c243e3808514de 0x1d9c3b58a2f144a))) (q (q (w 0x4466a87630eca 0x4dc24c8a8d03f2 0x1ac22d803b131e 0x267413f88d91726) (w 0x36403682a914f6 0x1a4c30e86608023 0x30f40cf878e80d7 0x1c243e38c71010a)) (q (w 0x1dac51787a9144a 0x33543b187650ece 0x4dc24c8a8d03f2 0x37c5c9803b131e) (w 0x9a403680d90022 0x574008c00b133a 0x14b2008c0110342 0x62c6ab406d9a2a)))) (q (q (q (w 0x2160478a250f9e 0x267206cc0b106e9 0x103c26440df92de 0x89404287c081cf) (w 0x1d8459583350ad6 0x1dfc5c983fb063e 0x25fc47e8a891812 0x1a6415b848f0d2e)) (q (w 0x21609b80171612 0x2c6c5c980d90f1d 0x2ac4c78137010a 0x23c00b8b090076) (w 0x37c1518a7b0332 0x162042c011133a 0x361c11b872101f6 0x1a6425986971ba6))) (q (q (w 0x444ce80171612 0x2a0c3bf4059923a 0x17342ff88fd0ada 0x1f1c28084cd0d72) (w 0xc543b4876b0df2 0x263c09b8d9503f2 0x16453d82a511b2 0x123c6c380850076)) (q (w 0x1a6456486970b22 0x444ce80171612 0x29ec055828a8077 0x31401d823d0546) (w 0x5c5848085061a 0x2b6c073403b8022 0x16611b86991ba6 0x31420981b70021))))) (q (q (q (q (w 0x2ac23a8abc8157 0xec20980c500b2 0x5c0088b09133a 0x1324240831280b3) (w 0x361c20980591902 0x2c244ce86991ba6 0x16601d80170022 0x132417c83050515)) (q (w 0xc340628059049a 0x374c6c380850826 0x44584899d0d32 0x2372008c03b002e) (w 0x2eda008c0110076 0xa3a01dc01104ca 0x3140138029048e 0x1660088663061a))) (q (q (w 0x2efc042c6390cd1 0x4401d80590157 0x13c3dc891d046e 0x56c0ab852c8077) (w 0x124420c80d6809f 0x35dc01d4059892e 0x4201dc00b0552 0x8e409c40d7976e)) (q (w 0x5c01d8b0904e2 0x36606b8239060a 0x36458480bb0d2d 0x19b200bc0170076) (w 0x5c67c8265037a 0xec06b80d90022 0x30c406c8a7a8023 0x218c008c1190022)))) (q (q (q (w 0xee2278c98802f 0x16dc214867d18bd 0x114c53482da8177 0x3666c38cd901af) (w 0xff2073c07f1a19 0x3ce195802500ae 0x263a06fc7b901bd 0x37c46c40fb88c6)) (q (w 0x46634f80d881bf 0x59a08dcc090c81 0x37c4b780170cfa 0x3ba09cc8d9133a) (w 0x60c51e40ef881a 0x28cc51785d30ac2 0x56e0fa818482af 0x19820b3c45319e5))) (q (q (w 0x17d457c41858c4a 0xf34003418b86d6 0x44453419988ce 0x33020cfc00113b2) (w 0xabc6b840898112 0x1fac0dd82f08343 0x31e13780c6836f 0x38a0dec3f50c21)) (q (w 0x1d4c5128b47011a 0x4d43d987ab0dda 0x325c3cc82eb05d2 0x134c20080150162) (w 0x38e24c86470ce6 0x300453e83670a5d 0x1b742b981710a32 0x7765a087431452)))))) (w 0xdac12c81db1a5d 0x357a0edc1831c16 0x16e03a805b07ea 0x806314875304b1))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523808833),(1,974901),(2,421969743184182849975524084990973204103172),(3,75264081839173659937538200),(4,168791021421968535131939880979167298338822),(5,2064508),(8,5704785945),(10,38387748641262868523048985),(11,14227611673),(12,139102516584605),(23,92367097765989),(25,14499618272979467206722),(27,109959283810405),(29,9408947486809692741830),(32,1582206226354241226135316910358532),(33,1022612829910598193041780465719),(34,7674750867053080813713),(36,92369178460297),(38,1062962223813861533),(39,13134568226422339723299),(40,1040449),(41,118477608307068424572575750),(42,14942214005766452543494),(44,3969674219586561100392815582411545615609675780),(45,9372031483411975774345),(48,139103321940125),(49,869299743993495686),(52,12618036868861838139465),(53,7708197100478707265417795000934436),(54,940942028867007175288410570788),(55,1121505171081592934),(57,70730277996751719241498825),(59,564565947730730927420475768984),(60,19647332181193240051105800),(62,15237708709559267434515),(66,2023545),(68,84628386433234242399084569),(72,1144037463540572278),(73,108863933456486),(74,99516071190556),(75,69827109363753),(79,139104999874656),(81,534854176681272382350674804872),(83,564555667839405557962009550873),(85,137450899947641),(87,132506520682620),(91,8458299655575545809899795925188644),(92,1139548159980765381),(93,9408979020804116914389),(94,8458299655575545665782958380056585),(95,100066162573463),(96,596752388641456837677311918232),(97,117659959255191),(99,9187519003929760768168),(102,16577388646),(107,9187446939738652983448),(108,9187446939737444778110),(110,108202661339699891323461673),(111,138546518695976),(113,21104029974472660835389131592474763270),(114,1126036807986757758),(115,990909030103293973),(119,959382731590189211),(121,1080987070368391303),(123,8154023897059201384501),(124,14966554779),(125,136903762026592),(126,1058450378587562157),(129,100617461751848),(130,9187518997882446725288),(131,1261042532360593428),(132,12282404984),(133,124826276879664029095944219),(134,120960776315014),(136,13134563722822712401961),(137,130869688240410236721250326),(140,9408960992110882242712),(141,139100771688560),(142,123160269340827),(144,74356907868128918665347224),(147,75264044954698759288701064),(149,16711360564),(153,529870376669163829950157144080),(156,1148483880039546905),(157,31133566412665653045903401),(158,1947304459941199242945950717706246),(170,37782732347126299540922406),(171,124826276857168570947543062),(172,6715078761425551040537),(173,10920981453922304860198),(174,12080619585),(175,77078208492409444191617176),(176,89464347821972611783745544),(179,1121517267924459716),(181,89464347790447414392070149),(187,564565343267803087557919940633),(189,4353823461293957480455),(190,810740300292562984),(191,1108016363505762406),(192,76473782570676314021781682),(194,107598567396306943423619108),(195,1531274456948449300),(196,10847144907794660253730),(197,7261835532766731215143489757323300),(198,126941380519152061321445424),(199,131957436235947),(200,100067236446375),(202,9335178536459846762674),(204,9187509990133503164568),(205,4103816276476472916568162434300777793455521824),(206,1967574486820059665611604044750868),(207,1144030863786180673),(208,138550008307765),(209,16711491608),(210,16175112236),(217,89464347903039054343880729),(218,1148557009375305885),(219,58337570657900681810362502),(220,1121514519010918552),(222,1085498365570318481),(223,12214247475),(224,8707917147370107027629),(228,139102985781292),(231,100067638714487),(234,16980516964),(236,9187446939737444778055),(237,32704555911415118087239580279188126579655773962249),(238,31133566426172603503026196),(239,9372031486712725946576),(240,140203907399782),(241,5111763971296800061024747739488281),(242,17114734694),(245,16710811720),(249,89464347776934416151093256),(251,117110270763165),(254,14362288232),(255,1582186420220897410657437207363590),(256,302093036513242582492482158614),(257,122105640140007374858846224),(258,58337570675921678262050950),(260,869292046204256390),(261,1085464828318040198),(262,77077913200373681049804934),(266,132506520494225),(267,118761216090247),(269,314466089639728553464204509209),(270,1085473624947933318),(271,139104395681965),(277,132507057823868),(281,132507057365116),(285,619044377214654560521313239220),(287,126034243351505880654094372),(288,10469515317),(291,1148520721598955670),(297,1396149973036613654),(301,1148557009912447166),(303,12483272757),(314,139103053717600),(330,1396149973036736550),(331,3570132465858263811203232050970677),(332,104466155389082),(345,12483272749),(357,8191345281055881388189),(367,11437512782895236112425),(368,11437512782895235981337),(371,14093884494344469569567),(374,2555776748051376657561661292544006),(377,1148524020670529670),(379,869299743725060230),(384,1126002723462176941),(385,9187564039926101622977),(389,77078282130753756113256606),(393,1139545959749345461),(399,67),(402,1135044009724444744),(404,1613958),(405,199),(406,1728646),(408,140201826934967),(412,9187451444438664528022),(413,13208332683068834390054),(414,25691703047370651400871958),(415,11953868503918762827780),(416,1477237857751474183),(421,116561924391109),(422,125358017413317),(423,31133566426172603503026198),(426,179226167279687),(427,108203546837467422882455593),(430,14362935495),(431,15436677319),(432,15436792007),(434,16711868569),(436,32644797613767974376046633),(437,13208364209366676987945),(450,139104127590444),(451,115758447680766126273667110),(454,124826276857169123925016614),(456,38387896287255459245973545),(457,8892393605752958591133),(458,1679494),(462,1794182),(463,1925254),(464,545000433010909225),(465,128657491853447),(466,886468435086361993005005873190),(469,959377232891158662),(472,13134550210374026240036),(478,125357748953229),(480,69288058043844768866875220448814374918),(482,1139527816262983733),(483,140204712829085),(484,66527366520873),(486,16711876807),(488,1080995317913796782),(491,13208400238713586335751),(492,1026930674324283495),(493,14228119617),(533,569517102317941753621516615705),(542,3800421132487614603289),(546,999917878962077846),(547,12581233460404688822340),(549,102265051390005),(574,117110136283164),(579,1117008714118381652),(594,2150173130585465956269840052797468),(627,12885925941),(628,16845856894),(629,16911917109),(630,1008928926708973726),(631,10470006849),(632,1144037465621446814),(633,1144036915530088606),(636,93393098625440303915671572),(649,999920077515260000),(655,255045572327589054522597621764),(668,132506520682669),(700,1026930674324283433),(704,16711868512),(719,10330613560679854186504),(723,1135024766324490293),(725,41376846144461750969346174900471300121),(726,16175161573),(744,7821874390950945824793),(746,13577312601638340780073),(751,1396185707433091094),(752,9076883580983415718054),(759,1144046262788374702),(760,1144045712696983726),(800,16980476091),(816,107598567396306946577735716),(818,66528373153833),(834,1148553160883159227),(848,1531274456545533971),(849,12483723329),(851,12482682909),(853,14093884494345342271571),(863,140203706269886),(864,72845935074565467380719792),(867,14352044320389790793794),(868,14499438098204019703812),(870,1582191373794258791636246970105860),(871,14610172612439680614406),(874,15089733908562725355524),(875,15089787958356128956422),(876,34155881083312061513310249),(878,3481897),(880,129660319644891343849947155),(881,3547417),(882,193140408490553001469529890820),(886,14462598659850004201478),(887,15385134061506068627506),(891,3481959),(892,3481969),(893,3514697),(895,14093884494344469831742),(900,3449113),(902,3514649),(903,309521886228262389717431394345),(907,3514711),(908,3791262810821603970887542994623255882623926276),(912,9224480051020600803506),(917,3449129),(918,257507548283359593711190442004),(920,3547433),(922,136901412847718),(924,869292046472691846),(927,2531609),(928,3449141),(931,3547445),(932,2547993),(934,3449143),(937,3547447),(939,3219781),(943,2555863408085367002833756348465158),(944,79),(951,3252551),(952,15384998935372285378580),(954,3252549),(959,1867876),(960,12987512192737345085472),(961,1884262),(963,8523817064),(965,14610298737421724516418),(967,1753174),(972,12617996332616766644249),(976,3449173),(980,3383639),(986,95668115996806),(988,16911966261),(989,120960574455942),(995,3514721),(999,3416421),(1000,3449189),(1004,13245271212161739063344),(1008,849262534061933689622128803881),(1011,8412471988114417819676),(1012,990909029164671124),(1013,869290396399935622),(1014,126034354072502717410123781),(1018,1144052858179518583),(1021,15238145581817094758450),(1029,15237560108916392214578),(1030,1396185707433091110),(1031,15369666760),(1033,10957874945921974403120),(1034,111225344855152482161369129),(1037,3416445),(1038,12544200348022356475909),(1044,38385571736276898901295112),(1053,1277980),(1065,1582191373794258791633498526580740),(1067,99136086609449551411879961),(1071,10469515323),(1073,1736788),(1097,1245208),(1103,1144052856032034935),(1132,1376296),(1135,66498742309027761852973196),(1150,1409068),(1159,136904567349460),(1161,972894623742074901),(1166,1474612),(1178,139104396091436),(1192,1134992876326314037),(1193,16980344890),(1196,86321931657300),(1200,89464348038150891455676424),(1201,10847144907794660253733),(1202,1572928),(1204,17614238568164229386743457244600606726),(1205,11342651444),(1210,623990696393527666154492207129),(1211,89464680079549716725309476),(1215,1638472),(1219,5111783783176489839052653454598169),(1223,1835104),(1229,7896044164967907401751),(1230,2031736),(1232,1139548159443837101),(1244,954858789118541908),(1250,837765198806908986),(1252,16040427691),(1280,1108004270019068039),(1282,8120999977),(1286,1139532216054325307),(1287,108203030288100962167349295),(1290,8121016421),(1292,3416373),(1295,2150185509078721673959301611405318),(1297,16980517093),(1298,3416405),(1300,3481957),(1301,2924853),(1303,3383607),(1305,3383655),(1306,3514709),(1309,1062955626542637201),(1313,2292162365120612586711660286345224),(1314,9076798002144061595846),(1315,1582191373794443236556237485244420),(1317,16980590701),(1324,3383679),(1327,9076770979996407218326),(1330,128658230165717),(1332,16711999704),(1337,2548009),(1338,10957897434779428896790),(1340,37783433354953238614933524),(1341,1523770),(1342,89464311009554755215458312),(1344,66528373170277),(1346,129757741686985),(1348,139105000005805),(1349,139103590375597),(1350,1966192),(1352,1531271707766587412),(1354,139105000104109),(1355,1876102),(1357,15301812265),(1362,89464679944432381115793433),(1363,972888031773270150),(1364,1148555359906439351),(1365,1387138925356941332),(1373,139104395952301),(1374,17114800344),(1375,8121024567),(1378,121510330073116),(1379,991287),(1381,88521223381088),(1383,65289853292827638014066824),(1385,12080873537),(1389,16711950551),(1390,309521886228262389718572482633),(1397,107599010140683813456879657),(1398,130857387614409),(1399,1040505),(1400,1139531116543770772),(1402,1126006022265561242),(1404,89464311135655545251635236),(1406,11437445230550093021225),(1407,1121523315238314150),(1408,127008023060646),(1409,12544222867120810532893),(1411,2080894),(1412,16980598910),(1413,66528373170249),(1414,12544168821175362166809),(1415,10330505466592283009044),(1416,136905708282057),(1418,84628386370159656615223316),(1420,12544240881519320178708),(1421,16711868617),(1423,136905708085401),(1425,107598567396306945705582628),(1426,13134568225872584286281),(1428,16711688244),(1429,12987016787981905764384),(1431,10330613552982870097937),(1433,84628386424220445135052825),(1434,8121024599),(1436,122610177753243),(1438,136905708183705),(1440,11363649243207575085076),(1442,1531291499445788692),(1443,12544348973407935283220),(1445,11543207989),(1446,14161453204),(1449,11437512780696078565398),(1451,32644797613767974040444964),(1453,12550840468),(1455,2941225),(1459,140203907670214),(1460,10330568524683177787400),(1461,66528373252197),(1463,14093884498194169839678),(1466,89464347758918368374235141),(1467,15839567941),(1468,140203907670182),(1469,1148550411969757359),(1470,111225344855152483302449200),(1472,12618104419007823659030),(1474,881516070392483148200608563220),(1475,1026913077574344741),(1477,14094388937636923261046),(1479,11437445230550093045801),(1480,153823748482210775376052040854374736666630),(1481,1490998),(1484,1531349773562060820),(1487,111225344864155832655814697),(1488,106113610014769),(1489,9335025395927688126617),(1498,272378244514438206082985115689),(1499,1491065),(1500,106115691405438),(1501,66528373153865),(1507,107598235323386772274618404),(1510,1121523314097307816),(1517,14093884491596093177915),(1518,4685909891718796730393),(1519,15385021453372368330777),(1523,107599010100150317097525289),(1531,30528955996465789566951449),(1533,13134568225872584024105),(1536,31133566412661804620914708),(1538,153933305774087),(1539,16980418604),(1541,16711688246),(1542,16710631478),(1543,136905708200089),(1547,31435797935126603150729241),(1549,13134590746069945851940),(1557,1860053724232704050),(1564,10883876259756947587076),(1565,1531270608053706772),(1570,2031743),(1572,108203214755541697383677987),(1573,13134644787066249257001),(1577,13134568226422339739683),(1578,118479416146543790589607942),(1579,487335862188254038473221401601543793688617),(1580,106115624075313),(1582,139104126632036),(1588,421969742677092898114105378711087295365124),(1592,186923151433795),(1596,140203706269759),(1598,4685981958108927680553),(1599,309519165702428380786294333465),(1600,140204444491977),(1605,1535741218305245192),(1606,15973802119),(1607,13134590743870720876589),(1608,1085473625820471456),(1609,2892057),(1610,14130714927699797540944),(1614,14499438109751106387972),(1615,4169428086949006385193),(1616,68916889258320926755881160),(1621,11363649242107861958661),(1625,279807698175818435469571915808),(1631,139104999973077),(1632,84628386433217747979804692),(1633,1148557009912217778),(1634,292182262238213470250569220116),(1636,107900798693555476030062617),(1637,267426484283635825972804730948),(1638,2810165),(1639,250093207596888775321025060889),(1640,7748727257969558015385141793972246),(1641,292170473846215003929512673288),(1644,136905708183753),(1645,136904701550793),(1646,16980336853),(1647,111225344864159682825420845),(1649,1148555360443678815),(1650,5172633493308537641615927313563680),(1652,12618469227620675018774),(1654,84628386370166254490329113),(1659,2393596711475411674342545016012868),(1665,12987016787982039982112),(1667,3300650498679157389822939418695243754039836688),(1668,102763306790158905553362969),(1672,89464680070535919931039782),(1673,3726625148993387438105),(1674,1711436585126092892),(1676,1616842849465811012),(1679,9408960997608574730390),(1680,7971754532725210308949869229817860),(1684,136904701427878),(1686,255046176679849920945535090713),(1689,75263565330344543872532632),(1690,9187446939738518765720),(1693,77077323008161509486805144),(1694,4605438757239141006403171110384577788753887270),(1695,51513264203524986388969750141889331220),(1696,215420307215227240267938709524),(1698,1121517267924459668),(1700,13577312604388730216457),(1702,107598382910851808959569961),(1703,108203214755541699262816303),(1705,207996898847158477818741964804),(1708,11363649242107258019859),(1709,15385147566806989971476),(1712,13208440776058035019814),(1714,65139919988403118505392991128179048454),(1715,9408965512754818982063),(1716,990910679573217414),(1721,77078245480485829914345686),(1722,99135754568056224505536520),(1723,17114816570),(1726,12148170810),(1731,16712130686),(1732,139105000054957),(1735,215421214057188421827633004564),(1737,99516339626068),(1738,139104126631980),(1741,12148170806),(1742,16711876734),(1746,9408947485150357741623),(1752,842269899086995596),(1755,16711868629),(1758,12147916858),(1759,10330613552982870114321),(1760,990909029164687508),(1761,12544348973407935168532),(1763,9408947495604309156015),(1764,21103786607843360405955800021114101766),(1766,12544200348022960726041),(1768,16980590797),(1769,17114833101),(1771,107599010140684363212816420),(1772,1080989268317118505),(1773,1080990369708310633),(1774,11437373172956055117849),(1778,1108016364579774630),(1783,309521886043776930732528926745),(1784,66800973817955370804969525),(1789,279807698323486981245152862244),(1791,136904298897534),(1792,8121024615),(1794,11437512780695071825939),(1795,990879888884989980),(1796,89464348029142592689324040),(1797,11437445230550092947478),(1800,117108257234972),(1802,250080512621206049824081870856),(1806,119857371897885),(1807,66528037609527),(1808,609133602644441523650286567576),(1810,102762421292397422382063641),(1812,16980345019),(1813,139103053717532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77a0d9c5670365 0x2f7c38341df87da 0x2072044c4010112 0x20c02c408d811a) (w 0x1f3c512823f170a 0x29f439485730fda 0x11041ae4059807e 0x1a7c05d8d9c8107)) (q (w 0xcec5af81aa8177 0x21c66042218ace 0x14640c182008453 0x8be2e68dfa8403) (w 0xf4118c1fb0359 0x1ea452c8cd0847f 0x65c4b1424d8c8a 0x9563168720832f))) (q (q (w 0x22b2086c3a30219 0x254212bc931056a 0x267212bc2570896 0xaec43f425d9902) (w 0x9c6428884704cb 0x21fa139c64f19b1 0xbcc17a884704be 0xa3e33e86988517)) (q (w 0x1d4437b87170749 0x4ea14fc4d30e9e 0x1c8c0cb413b86a6 0x194372805506a6) (w 0x41c0eb8d3f001e 0x2e0412180d301a2 0x1d1c3718ddd04b2 0x1e743d38a2f0f52)))) (q (q (q (w 0x2c404782250006 0x41e2448b38801f 0x1aea0cbc1b70201 0x168440a41d78cb2) (w 0x19d424986928543 0x130c2db869c854b 0x6ec07a81ca857b 0x2d120e5c7eb036e)) (q (w 0x1f5403542cd946a 0x7ec303406b9046 0x8e414d42d387ca 0xb66148828d05de) (w 0xa62103c20716f5 0x1aec35e80f91392 0x21443d40f98d12 0x220216dc84b0caa))) (q (q (w 0xbbc4b2824700a2 0x8e4013802904c2 0x17402b89c505b6 0x217a028c84b00be) (w 0x98c42541f783ee 0x98629b886e848f 0xa4c42581090d45 0xa4216dc96500a2)) (q (w 0x2594028884b03ee 0x1a8a0fbc2db0cc6 0xa4c42581f704ce 0x7de0c9896500a2) (w 0x212c0fb81030d45 0x40e4b280510526 0x20dc13382a3108d 0x212c08188630022))))) (q (q (q (q (w 0x21ea028c96500a2 0x212c001826f0cd2 0x1460288247108e 0x20ea081c2a312c9) (w 0x2b1c02840eb81d6 0x3fe07f883a83ef 0x32aa123cb4d085d 0x8640d842918116)) (q (w 0x25820d8c029004a 0x13041d142db807e 0x12540c342dd8962 0xc74107828c85cb) (w 0x906120884685e3 0x323217cc5bd0745 0xbe434e430f8bc6 0xe8a17cc6990d02))) (q (q (w 0x347a188c4ab0972 0x7dc43d802b004e 0xcce142883e864f 0x21441878783087a) (w 0x218c449885b0022 0x144231847108da 0xc9c43381f710f6 0x7dc43d869f1b3a)) (q (w 0x4e41448836861f 0x21ec0c981b112ca 0x374c138433783ee 0x219c06c89b8868f) (w 0xd26449843d0022 0x224c69a843d10cd 0x21ec02882490056 0xc2c35f435983ee)))) (q (q (q (w 0x36945da85cd0d72 0x219c276822506a6 0x174140845f108e 0x21ec327824900be) (w 0xc2e028896503ee 0x17402b8d9d0692 0xc3c34f839700be 0xcdc5b38783107e)) (q (w 0x7dc43d80510492 0x224a1a4c9650056 0xd9e43184730022 0x216c66c83ed042e) (w 0x21ec32789650692 0x6d443f434983ee 0x21bc04481551076 0x84c1a288671086))) (q (q (w 0x184c1be845b03d2 0xfb410b889310c6 0x193c012828719b2 0x21ec5b387830306) (w 0x20fc028802b03ee 0xe4c47e4089866e 0x2fdc02c883b02da 0x166028885d0036)) (q (w 0x84c42181690e59 0x6d6028822503d2 0x364431805904c1 0x1a7c449843d10ce) (w 0x21ec1248b670f06 0x20fc028802b03ee 0xd24044885b066e 0xd24143830f131e)))))) (q (q (q (q (q (w 0x214202cc1f710f6 0x21ec440800104f6 0xe640ef40d983ee 0x36602c80d883bf) (w 0x1440c181b50c19 0x20da0dac1b1107e 0x211c0da808f050e 0x17c2a085f101b2)) (q (w 0x220400088510732 0x3660fb887b00b2 0x3640dacd2910e5 0x7dc43d802b0052) (w 0xac0148d2881b3 0x1e0a187c1f710f6 0x21440d8883f06b2 0xa1c0fb88810002))) (q (q (w 0x2204000885110f6 0xc3c0ef885b03ee 0x15c02c80d91372 0x6d202cc05f00ba) (w 0x21ec01580290ace 0x444040d983ee 0x7dc0d8833712ca 0x38c17c887e8363)) (q (w 0x444b280891102 0x224c1dc8863131e 0xdf4233846d10ce 0xfb410b845b08e6) (w 0x6c441f80d910b6 0x215442e801b00b2 0x21ec028802b004a 0x211a02cc39903ee)))) (q (q (q (w 0x21fc575808984f6 0x15c40689c50c82 0x7dc43d805f00ba 0x1f6c3e787e30ea6) (w 0x38e02881831ac2 0x77e0fb828710f5 0x153c3c180e304c1 0x17bc440802b0052)) (q (w 0x16443b805f0732 0x8fc0f68d06842f 0x23c1c687270366 0x218c266827b108e) (w 0x21740138a5f088a 0x22040c1802b10aa 0x14421e88670ca6 0x21ca11fc1f710f6))) (q (q (w 0xc9c433843d14d2 0x9860fb887b00a2 0x70618b81c111f9 0x2e4435d816905ea) (w 0x297c22488630c62 0x1e0c1e8843d10ce 0x211c130898f14d2 0xac00d802704f6)) (q (w 0x21dc1cc805100be 0x21ec10b864f00b2 0x1a240eb42f983ee 0x13447e41d785ea) (w 0x2ccc0f481f51076 0x1d4436e870d0366 0x60c02c88770e9e 0xabc044404d80a2))))) (q (q (q (q (w 0x2bf4167825b10fe 0x75c53d822d009a 0x218c5e6878307a2 0xac0af8453131e) (w 0x1641cc824900be 0x7dc43d82170326 0x13617c8051018a 0x219c21e810510e5)) (q (w 0x21ec0288249009a 0x1361b1819303ee 0x327c0eb81c10d75 0x11243c183d10c62) (w 0xa4013845b15fe 0x21dc028805f0056 0x4160fb887b0c9e 0x21ec4c78ccf0111))) (q (q (w 0x216c082886703ee 0x16410b8051009a 0xcbc60b41058732 0xfac13d8383108e) (w 0x21ec012810508da 0x15b4026885b03ee 0xa2a082c05910ee 0x13b46b986bf0cfa)) (q (w 0x119c52f83d104ba 0x4144dc8cdb04f6 0x17402b802b004e 0x1641cc839700be) (w 0x7dc43d82170c9e 0x21ba082c04d10b6 0x13442d8105150a 0x1340ef8836809b)))) (q (q (q (w 0x41a38b06809b 0x1e0a082c96503ee 0xac2388bcd0616 0xe5c43d80510492) (w 0x25940008b070326 0x21dc42d857703ee 0x2c1c33e826482bf 0x9c20e0c1f70002)) (q (w 0x54c0514217809a 0x1a542628311097e 0x9401381c1042e 0x25941cc805d00ae) (w 0x1340af8847009a 0x21ec41b828100b2 0x1a240cd40a383ee 0xb4437c87c3138a))) (q (q (w 0x1e43858709059e 0x15c1ef813701aa 0x361c583805f00ba 0x2c40fb887b0002) (w 0x37fc435407980a2 0x9c52f886700f2 0x46c381f90056 0xfc02c88770aee)) (q (w 0x28c00889b910b6 0x17c02e804d12ca 0x3560fb887b00ae 0x114c4c7807910cd) (w 0x26e40fb887b08c6 0x15c02f805d0022 0x15dc051803f01aa 0x16443b81f910b6))))))) (q (q (q (q (q (q (w 0xdfa051c04d12ca 0x444dc834308ce 0x17402b802b004a 0x3560fb887b00be) (w 0x35441b847301e5 0x9740fb887b12ca 0x25940008b070146 0x13602c81f7009a)) (q (w 0x166008827710a1 0x7dc43d804d0665 0x7dc142887a8147 0xd9a079c83f01ab) (w 0x4e4583415388ce 0x21ea09cc1f70002 0x4e441b81f70512 0x20fc051815f92ca))) (q (q (w 0xa04082404d809a 0x77c0fb883710f6 0x111c20d40a3906e 0x41619a849915ba) (w 0x64c21e8bcd10e5 0x21ec02882490056 0x1cc40d9419b83ee 0xa843c188090306)) (q (w 0x20fc5e680d903ea 0x210c162884704fe 0xac2e085c510fe 0x7dc43d80510492) (w 0x263c1ef80a3009a 0x29e404788468367 0x41441f861f04ee 0x44428859118fe)))) (q (q (q (w 0x41643783350ad6 0x214443786d90665 0x210c0fb887b0022 0x6cc082887f0b8e) (w 0x416026898f0146 0x20fc4378d130111 0x41443b81b10b72 0x7dc43d801110a2)) (q (w 0x6d2044c0a3009a 0xa40d8883f06b2 0x26e405180c50056 0x15c02f805d0112) (w 0x3ca082c1f710f6 0x1441878783087a 0xeec0b3886701e7 0x2244dc804d077e))) (q (q (w 0x21ec02b805f00ba 0x1e20d8c0a303ee 0x4e40fc803f01b2 0x21dc079807992ca) (w 0x21dc0d880788367 0x26e40b38867020a 0x17c02e80570112 0xeec1df81f710f6)) (q (w 0x226051898f009a 0x94044837d10b5 0x1341db83bb0056 0x94236837a8113) (w 0xeec0fb887b0056 0x28e044804d076e 0xc64423829d0d4d 0x280431a863104f6))))) (q (q (q (q (w 0x216c13084f30ca6 0xa1c449850d0146 0x145c0a480ed1076 0xedc1df81f710f6) (w 0x1741cb8089009a 0x3b60fb887b0666 0x20dc14081450481 0x2240fb887b0022)) (q (w 0x224c0588cc4820b 0x10b403f80db07fe 0x1341dd83bf086a 0x36e028864d024a) (w 0x133406d810510c5 0xc9c28b850d10ce 0x3b44b28001160e 0x1341db83bf03ee))) (q (q (w 0x66c41f40db8112 0x28c0cd885a81db 0x11c4449845710ce 0x41604481f710f6) (w 0x171443f82c51085 0x3c58c886f0b82 0x20fc02c8847011e 0x224c4318867020a)) (q (w 0x36c238846308ae 0x21ec028885d0036 0x216c044804d03ee 0x15041af404d8146) (w 0x28e2a083608113 0x1e0a06dc5e30f05 0x15443c141058a96 0x59e2a78782828b)))) (q (q (q (w 0x1e0a0cdc6510f05 0x195c3c141b18cba 0x85e2f58782836b 0x1e0a120c5e50f05) (w 0x29a43c1426186b6 0x9fe580878284cb 0x1e0a145ccdb0f05 0x17843c142a195da)) (q (w 0xc2e2a08dda85f3 0x10aa021c0430f05 0x2de43c143118a82 0x31e0638782862f) (w 0x16a0c7c541031d 0xc3c3c1405b8a82 0xc9e31d8000861f 0x3674199c1f710f5))) (q (q (w 0xcde0fb89650002 0x2ca212ec1f704b9 0x16443ed87cf17f6 0x14419980e306ae) (w 0x24740078b0c81c7 0xdfc13d8401065e 0x2c6c003878f1372 0x15c015885d0036)) (q (w 0xa1c449805f00ba 0x1441998025066e 0x38c14580768687 0x97458383430efe) (w 0xa1c46c804d0056 0x8fa03bc333066e 0x31c21e878f1a76 0xac03b897f01b2)))))) (q (q (q (q (q (w 0x224c46c80510492 0x1de1998337050e 0x2b6c063843d0f1d 0xa1c44988d900a2) (w 0xac199830312fe 0x1de19b8077151a 0x4e40d140c781aa 0x1dc0c980c712ca)) (q (w 0x203c3bf40778666 0x16448e800f1c4a 0x1004028885d0036 0x11b44bf84570f1e) (w 0x17c02e84631372 0x1dc238889300ae 0x25fc44980ed0666 0x115c23684710f1e))) (q (q (w 0x301a02cc33300ee 0x2d1c121800b02d2 0x23c3bf800f09f2 0x9ec48e8ccf044a) (w 0xccc42e801b0802 0x1644c7805111b2 0x1744dc801112ca 0x14fa03bc05700be)) (q (w 0x243c19940c7870a 0x25fa071c0770f1e 0x38c3bf8d13024e 0xac012827b123a) (w 0x444b288d90666 0x15c02f805d1372 0x23f203bc0770f1e 0x1f6c06e40e39516)))) (q (q (q (w 0x215442e801b0782 0x37602c898f00a2 0x340c27f85d512d1 0x217400d87c10ffe) (w 0x1644c783df10aa 0x46c38c0e824f 0x4e619981f712ca 0x23f40e08a890f71)) (q (w 0x6c1e082b70efe 0x1644c7885510ba 0x70467181268037 0xccc0fb80011b0e) (w 0x181c5cf857f0b9a 0x263c1ef80d90ffe 0x6c18781f900b2 0x49e29c88fc8037))) (q (q (w 0x78406e877f056e 0x4e43c7801b151a 0x13401583630696 0x164048896511b2) (w 0xa0448e82870006 0x26e403b88930666 0x6e02b805f00ba 0x361c00d8b1f12fd)) (q (w 0x224c14389650002 0x6e19981f700ee 0x224c69a80790f1d 0xccc01582710502) (w 0x1644c780510492 0x2b3a02bc30d0d1e 0x4dc41d889308d6 0x9401381250262))))) (q (q (q (q (w 0x17e02c898f0666 0xce202bc0570035 0xccc015802708a6 0x1de0008b06804f) (w 0x201c6d287c70f01 0x33942e68b9f1966 0x17c5838d871612 0x7dc028800103f2)) (q (w 0x6c46c80d90666 0x17e02c898f07be 0xccc14380f31125 0x259400d80270f1e) (w 0x6cc449405f80be 0x2c02b8965050e 0x1644c785f300be 0x6c013878f0666))) (q (q (w 0x224c2358d9c80af 0xac58381e1087a 0x1e3c46c80510666 0x15c546801b004e) (w 0x1e6163891c80bf 0x7dc00081df12c9 0x20ec16e82ca81b3 0x9ec1d1891d058e)) (q (w 0x2f740cd82f914f6 0x259406c8893087a 0x17c34f800109e2 0x14402e802b0052) (w 0x1644c7804d03ee 0x9c3c7833311b2 0xa602b8a8d0036 0x6c01380ed0f1d)))) (q (q (q (w 0x176143889280b3 0x7dc000896500b2 0x2e8c56940598666 0xa1c235828112ca) (w 0x2ec0f0834d06b2 0xa40058059160e 0xac1b18057151a 0x6c46c8333009a)) (q (w 0xccc1398b068053 0x136014897f0036 0x15740b880b70e95 0x2c43bf82590a32) (w 0xac0128893000e 0x119c013878f0c9a 0x6c199802912fe 0x14411288d90306))) (q (q (w 0x44b28333050e 0xccc59481f7009a 0x7dc026800112ca 0x6c014897f0516) (w 0x64c0af40078666 0x1e00380d5000e 0x6e2f382fd0d7d 0x2362012c3f50089)) (q (w 0x9e5c985710126 0xa648e80030cd1 0x13d423282750219 0x11612280a08057) (w 0x26c1e384eb1239 0x32fc15a800a809b 0x2c1c022804d1076 0x272416c40458c66)))))))) (q (q (q (q (q (q (q (w 0x118c178831d0412 0x52425b8d6909ca 0x28404e86bb0d7a 0x29ec6be833105ea) (w 0x1c319862f065a 0x3502022cb07008a 0x4b46cd82d10162 0x88c03f883b013a)) (q (w 0x44431803b0f1e 0xee195862f1126 0xa4c01d809b0d45 0x224c4b2801110c6) (w 0x27403087b88077 0xec53d8d7d123a 0xee583804512ca 0x2672022c00701c9))) (q (q (w 0x2c1c6bb80450156 0xc4a01dc0070076 0x1c1968a7b010a 0xa46c9883b054e) (w 0xa9c6de40458022 0xa402287bb1c56 0x116003801110c6 0x1140058dbd02b9)) (q (w 0x364c277404d8552 0xaec48e8011009a 0xaec084891c809b 0x114c0904051809a) (w 0x4b46c7803a80af 0x1fc6c9883b0996 0xca41ce8d690862 0xaec48e868f072a)))) (q (q (q (w 0x361c02b878f0162 0x218c026899d0002 0xcac19680c50022 0x1ba01dc0071726) (w 0xec233897f087a 0x1e3c34780df0326 0x26740008d8700ae 0x3140088863009a)) (q (w 0x1c5c9832b065a 0x2834147403b80a2 0x330c00888631afa 0x2c1c196803b0016) (w 0x13600386630002 0xe7c12483c50475 0x19f46c38395073a 0x24743318001160e))) (q (q (w 0x44431800b009a 0x1a8a028c0070076 0x1340288b930662 0xcb43318001160e) (w 0x1144ce404d800e 0xee01d800b009a 0xe741cf802b07b5 0xc9c34f8091072a)) (q (w 0x1c186803b1126 0x2b144ac87ba8057 0x11600384131076 0x3122026c4670861) (w 0x1c3da405186aa 0x166003806280af 0xe7202fc0070439 0x1c1064061800e))))) (q (q (q (q (w 0x21600382f280c7 0xa5a048c00705ed 0x1c102409b800e 0x2de003832c8157) (w 0xca205dc007073d 0x1c39c40d5800e 0x376003820a81b3 0x35a206fc0070fd5)) (q (w 0x1c10440e5800e 0x3ce00383aa81db 0x2a5a084c007154d 0x1c0db410d800e) (w 0x4c60038196825b 0x18da003c0070395 0x1b5a09bc40b0362 0x1de46a78e090072))) (q (q (w 0x1d0c1aa8a330dba 0x1cb405880ad0e7a 0x23c19e8aab1802 0x60c28c82250006) (w 0x74403380408273 0x2e3c0878af91c12 0x60c112800304b2 0x19e23982648083)) (q (w 0xa72087c1790289 0x45418e414580b2 0x2aea08ac0bf023e 0x2a461c415d84ea) (w 0x57e40685df0312 0x4820c4c2751c51 0x102c0cbc2610362 0x7bc16a83148347)))) (q (q (q (w 0x6de6648b228367 0x3640e280e90261 0x37c03140ab8156 0x70606a84308263) (w 0x3e66e3813101f1 0x36c2098c26100dd 0x71609f80df01b2 0x259204ec0f10139)) (q (w 0x10a0e5c8930076 0x1dc4b2404385c6 0x77e236898e80ef 0x263a0f7c2611a69) (w 0x37fc4c741f79622 0x82610c831c840b 0x5142f381d70239 0x1a246b3862f028e))) (q (q (w 0x18c0a480df0036 0x476230898e80c7 0x263a0a2c149131d 0x11c44c7414988ae) (w 0x82e232898e83af 0x263a106c507131d 0x12dc4c7421d897a 0x91625c898e847f)) (q (w 0x263a12ec4bb131d 0x13844c7427189c6 0xb2e272898e852f 0x263a168c509131d) (w 0xfc44c742d58a16 0xb761f9898e85b3 0x263a179c3f7131d 0x11bc4c742f787de)))))) (q (q (q (q (q (w 0xc0e22a898e85f3 0x263a187c459131d 0x5344c74313889e 0xc56254898e829b) (w 0x263a193c4ab131d 0x137c4c74329895a 0x50e0a1898e865b 0x263a0a0c141131d)) (q (w 0x52c4c7414f829e 0xcc628b898e8297 0x263a199c511131d 0x13d427643378a2a) (w 0xcf627a84748673 0x5421a1c4f50991 0x13d423b415189ea 0x95e1498256868b))) (q (q (w 0x2c2a1a3c55b1c01 0xbd407c43498c92 0x42e323810a81f3 0xb6a00ac64d0029) (w 0x166403542db8ace 0x806325820080d7 0x4e2002c64b0009 0x192c0ed41398aba)) (q (w 0x17c120861083b7 0x3ec132434b80ae 0xd5e16c8612869b 0xde21acc0d50869) (w 0x986130830305b2 0x25921adc04b00b1 0x266c446402b8056 0x25921afc80d04b2)))) (q (q (q (w 0x29cc16d43618002 0xdbe3b08a4686cf 0x1d7a1b8c7610a3d 0x1d8436743738ec2) (w 0xdee3b0878a86eb 0x1521bfc76110a5 0x1d8437640558ec2 0xce3b080328707)) (q (w 0x12921c2c7610d8d 0x1d8462a43898ec2 0xe363b087188717 0x4f21c7c76118d1) (w 0x1d84176413d8ec2 0xe4e3b086cc85db 0x287a1cac7611ac9 0x1d840ff43978ec2))) (q (q (w 0x14e3b0805283ff 0x76a002c7610009 0x1d8400741db8ec2 0x4e63b08138801f) (w 0x4f2020c7610081 0x1dd41bd406580ca 0x33431b437b867e 0xca441d4235846a)) (q (w 0xe662d68a648653 0xb640a781430695 0x77c0a4835c8697 0x37606e86108737) (w 0x38221b3c367171d 0xe76112800314ea 0x1ba1cfc573021e 0x51418e439b8736))))) (q (q (q (q (w 0xe0402d80488747 0xe0202dc2d90093 0xe143db438185b2 0x53c02b4385894e) (w 0xc9c34c43a58286 0x174c64a8bda874f 0x6a45af833a8753 0xccc1da83368677)) (q (w 0x7ec01881ae8757 0x6be07d819e8063 0x24ca0fdc0390461 0xebe0b8823184f6) (w 0x8c41dac00316a5 0x2b412982d712f6 0x94e0b98b748463 0x166403582cd1bdd))) (q (q (w 0x1ae24c808f02e2 0x71609680f50389 0x142166c59f0725 0x2b41ba836f0ede) (w 0x22c55540518162 0x19406942d782de 0x92c21d406581a2 0x33a40b340d18c4e)) (q (w 0x23f20b3c179049e 0xcac08241bb8376 0x1024059843a820b 0x2434055895c8167) (w 0xb64198424b918e 0x82c1ac4375823a 0x52c0a08056876f 0x52e5a58a7a8283)))) (q (q (q (w 0x277219cc47f0671 0xee64f089e71ac2 0xeee28c855b178d 0x11e02382f90701) (w 0x9921c0c23f01c9 0x292c1b443c183be 0x150c27b8d188787 0x133435c85cd19ee)) (q (w 0xce2034c7e100d2 0xcc219cc6b90246 0x3c71243b38766 0xf2e0c183b4878b) (w 0x353460d82a5072d 0x1f3c40d8d5918a6 0xf3e2cc85771432 0xa421e8c00f1a11))) (q (q (w 0x14cc6298d530c4a 0x15b43e783cf0cc2 0x370a1e7c5991ab2 0xe2c1c743d596ee) (w 0x3400981aa87bb 0x2d040738d4c801b 0x42c26b81128027 0xd2c1ba40e7815a)) (q (w 0xbac073410b84ea 0xaac48e40e78252 0x10e33d80428227 0x4a62618e290295) (w 0x24720a5c8131549 0x6643181290032 0x29ea094c46700e5 0xf8648e834b8556))))))) (q (q (q (q (q (q (w 0x1a62189c3131489 0x32741c543e39c56 0x1b8c3988dbf04a6 0x96470580d10f66) (w 0x157426980b10306 0x85c3ec836a81a3 0x15b418386bb0b9a 0x7c60f88154842f)) (q (w 0x93c0fd825306dd 0xd4c324806887cf 0x100419a85730a32 0x84e10988fc80d3) (w 0xd4e34482f50d75 0xbac1c583931a41 0xe5c297438b8c8e 0x58431184070222))) (q (q (w 0x1f3c36e80b30876 0x1c14383870b0f52 0xcda059c16d0ae6 0x87441d41118282) (w 0x72a10ec00b02c3 0xad453d43978502 0xe3c5d081a6856b 0x34c597808d06fe)) (q (w 0x1d2c3838729146a 0x5a412187710e8a 0x24740018225011e 0xfc137827b129a) (w 0x34e0088979133e 0x126c3838a251731 0x322a0d3c08f19da 0xdfe04786a10152)))) (q (q (q (w 0x23c00880091555 0x7a42bb81ac8013 0xb3c648831d1412 0x2cbc046838f0726) (w 0x1c3451a86dd0b3e 0x1cf43a28743145e 0x267c43e837f0012 0xc01f801112f2)) (q (w 0x23647e8225011e 0x2ac46f835b0639 0x69c465808d091e 0x9bc4a6829311fa) (w 0x25d44eb801112f2 0x2ba046c91d114a 0x1bc1a8836d065e 0x1b7458782db09fa))) (q (q (w 0x1d143a1870d0df6 0x5a45c88aab1412 0x21f421b808d01a6 0x9bc4a6803f0326) (w 0x9ec48e808f12ea 0x117c452801112f2 0x4b2046c45313ae 0x69c465800900fa)) (q (w 0x2864555816911fa 0x49458787050e0e 0x24744ba808f011a 0xa4c137827b129a) (w 0x444bc899f10fa 0x114c4eb845f114a 0x2046df82cc8013 0x3854059839d0116))))) (q (q (q (q (w 0x9bc48e894d0162 0xfc4cf887d04f6 0x1c9c0ad407d8ae6 0x1d2a046c18302ae) (w 0x344057c39d017a 0x12413d82d9123a 0x157428c808d1412 0x27ec051818302da)) (q (w 0x21f405881990516 0x279406288ef133e 0x26d4233869f0fea 0x236137894c8093) (w 0x134c03e40498092 0x25e41b180d713ca 0x227c06286630002 0x34f203ec9fb0d3e))) (q (q (w 0xce404f40b38c96 0x361c583828f04b6 0xda41578372817b 0x192c2b6851907ae) (w 0x3462cc81831ac2 0x34e0fc827b12d9 0x19bc59280fb10c5 0xd543e7880116fa)) (q (w 0xf9c3bc87290e56 0x2d5c0b981650daa 0x3814068891d01a6 0xc8c50783d7145e) (w 0x15b428c864b0a8e 0x60c5198d611b0e 0x34605880ad0b32 0x8b453d86890c6d)))) (q (q (q (w 0x28bc0688afd0446 0x60c5198d611b0e 0xb3c3428a7a81a3 0x34412c8e0b045a) (w 0x35846c38a2f0c96 0x28cc1b585cd0306 0x1fc02980ce81a3 0x2d6c64e897b0e1a)) (q (w 0x6b40b983af0e5e 0x8b453d837316ae 0xed412c8e0b123a 0x279c11880b103b6) (w 0x35841eb8a2f01a2 0x28cc2a38323141e 0x15b428c864b0306 0x5c4b640538b32))) (q (q (w 0x8b453d82f5017a 0x28bc33e825b18ae 0x14941dc856d0a32 0x60c6b08d870be6) (w 0x5e519836b0b9a 0x5c4f280b700a5 0x6cc4b640178162 0x6b449280cb04f6)) (q (w 0x1d8c2b681ed1a22 0x2c400b87270306 0x61c247869c80a7 0x166c2978133067e) (w 0x15b462985910b26 0x9ec49240bd82ca 0x25b406480cb9682 0xdbc0b289770356)))))) (q (q (q (q (q (w 0x1cf40fd825300a6 0x26240c180170e4e 0x2f200bc56d0162 0x1d143a18a351452) (w 0x147413d891d1682 0x1f5c3a380ca80a7 0x14c4f285990cc2 0x278a029c1650a3a)) (q (w 0x3244b68053157e 0x6a40d581f9007e 0xe0c1b7875702ca 0x2b400f81fb04a6) (w 0x14e2b680b11312 0x25c2056c3171361 0x43a05ec9fd0002 0xe6c13240cb8336))) (q (q (w 0x34e086877e81a3 0x17f2087c2d90221 0x278a088c60703a6 0x18ac317819b026e) (w 0x4b610a88fc824b 0x337a099c5bb11f9 0x159455f413783ea 0x15602a820282af)) (q (w 0x2c1a0adc22b1411 0x3402041658cb2 0x1d1c3a987311682 0x60c1b581710fc6) (w 0x1061388b06801b 0x22fa0b9c0d90639 0x23f20c3c8830162 0x312c4ee417382e6)))) (q (q (q (w 0x71c47e41a993ca 0x6ce042831c835b 0xe8a0e3c30f0665 0xe40f941d3859e) (w 0x76e10888fc8073 0x23f20e6c1cd11f9 0x83c47e41ed8b8e 0x7ee0e185c883e7)) (q (w 0x23f2101c1c30b95 0x12c47e420f8b6a 0x84618088fc8097 0x23f207ec0fd11f9) (w 0x2aec47e409b8136 0x36606c88fc842b 0x23f2116ca3b11f9 0x8cc47e42319922))) (q (q (w 0x96654a88fc8467 0x68208dc11b11f9 0xbc447e41a18386 0x1e00388fc84b7) (w 0x23f2103c20711f9 0x57447e42719b12 0x3e60e180f882bb 0x23f2055c0ab11f9)) (q (w 0x268447e421f843e 0x660e18018851f 0x25920e1c1c511f9 0x8140cf41c584f6) (w 0x2c4414419f8002 0x9c633f8270859b 0xbc64f2843d1369 0x220a180c03b1125))))) (q (q (q (q (w 0x2292188c8b90622 0xe5a178c94d05e2 0x324c587432384f6 0x1841a143399656) (w 0xcfe33288d880c3 0xd0e615879d18e1 0xd464f2867313cd 0x6ce06f804b0365)) (q (w 0x2aaa17ac2f504bd 0x4e21aac3bb1456 0x3004011813982e2 0x2c6c46d4023811e) (w 0xa540418c7886b7 0x2b4517817904ca 0x1cf40f080db1636 0x17cc1ad8b410046))) (q (q (w 0x92408c8863011e 0x2b468988d8815b 0x1dfc124811910c6 0xa1c449827b123a) (w 0xa5620083c4815b 0x2b21adc28511b1 0x222a056c2850a4a 0x218c05688d11a26)) (q (w 0xa1413782870232 0xf1c03185a6815b 0x2c404388630622 0xd3c143826f1a26) (w 0xd740f08c0b03ba 0x18e056835b06c6 0xf417682ab00a9 0xcec11080b503a2)))) (q (q (q (w 0x7c03188990276 0x302c1128183069e 0xc3434f85f3050e 0xd6c0f0857302e2) (w 0xf61b180ad06ba 0xc5c041801b0321 0x6e34f8d9d03c2 0xf6594803d01a5)) (q (w 0x1564ee80a71139 0xab443183e31369 0x21643bf813905ea 0xf449e8287112a) (w 0x29ec13d891d1552 0x18e32786bb06a6 0x18c51182af1369 0x9ec48e8a7b007a))) (q (q (w 0x64c00d864f06a6 0x21417f805f037a 0x6e554864f0d76 0xf400d828511b5) (w 0x21417f805f037a 0x25fa00dc64f0d76 0x5a4096405f807a 0x32031c08f1556)) (q (w 0x362ae8023106a 0x184c53d80f90265 0x45c0a8807b04ae 0x77c511831d01be) (w 0x2474006877f1b3a 0x359c01e869f04f6 0xa1c00d80db0b9a 0x1af402f827310c6))))))))) (q (q (q (q (q (q (q (q (w 0x2864031407b8c9e 0x2e3c511874b114a 0xb3c04282f50efe 0xf4605807b001a) (w 0xa1c00d80db0b9a 0x9ec48e827310c6 0xd2a006c35b00be 0x34327821301f2)) (q (w 0x23ba006c27b123a 0x20f4471888507a2 0x81c0d981cc8037 0x95c4fd822b0426) (w 0x224c66782af0342 0x218c00d868914f6 0x24741438b1b04e6 0x1e3c006867d050a))) (q (q (w 0x3601e897f1636 0x3402f81df1b39 0x9ec1868c0d0d3e 0x1a7c0eb8d9c801b) (w 0x6e00689650602 0x259201ec00d0395 0x17e55e800d02a6 0x18e452801113ad)) (q (w 0xaec03dc3231239 0x193c59e88628107 0xa2401e4085807a 0x259415b81a4814f) (w 0xd944f240ad801a 0x34e0068102816b 0x20c4da806911dd 0x1dfc00689650c9e)))) (q (q (q (w 0x34c53d8689015a 0xd740f080850036 0x6e053805f086e 0x259400d80830169) (w 0x96200dc03d001a 0x259400d867d056e 0x3601e812b001a 0x6e331828700ed)) (q (w 0x3403b403d801a 0xabc03d405f8cc6 0x20e01e889280d3 0x16a042c06914f5) (w 0x16e01e800d03be 0xf40068663033d 0x2b617888ee814f 0x2b405ac2c51239))) (q (q (w 0x28c02d8a2304f6 0x2594137828501a2 0x29e01e8581014e 0x198c142819f12c9) (w 0x7c2068c03d001a 0x44a788f10306 0x9a413d8965017a 0x3433182c5123a)) (q (w 0x259205ec0a701a2 0x198c13d8265035e 0x2f405a803d001a 0x26d414a89fa817b) (w 0x87471440d3929a 0xaac1618a7b01bf 0x3440bb817b01a6 0x23c001826f014e))))) (q (q (q (q (w 0xd3443183c10106 0x52405e827b123a 0x10f44db40d384ca 0x20a07cc94f11e2) (w 0xc42081c26f02b2 0x24f416180230032 0x24740418103135a 0x10dc05680a704f6)) (q (w 0x9bc06880d3017a 0xb0c4544103807a 0x234446d8d2d0032 0x10dc056810311ce) (w 0x9bc05e8083007a 0x29c13d891d170e 0xd5205ec0d301a2 0x238c06b8863011e))) (q (q (w 0xf447388d111b6 0x24745c3826f0106 0x34c06880a704f6 0x23c1214103817a) (w 0x20c01e8d3510c6 0x2474112808904de 0x6241af411984f6 0x4640d4817713ce)) (q (w 0x1ca45178a190f9e 0x8940c182db0e4e 0xc041803d001a 0x29c13d891d170e) (w 0x40c05e80d301a2 0x250406b85d08233 0x20c01e8119128a 0x9ec48e826f014e)))) (q (q (q (w 0x218a08cc103017a 0x24f44d480231a6a 0x2f40818119135a 0x29c041803d0112) (w 0x34c13d891d04de 0x16c58d80a2814f 0x1dc06880d3014e 0xd9a03bc00d0cc6)) (q (w 0xb1c5c9831103a6 0x2474041805502e2 0x35c05682130646 0x3441a6807702ba) (w 0x15601e805f04de 0x80418883ff0701 0x19cc11280b1058e 0x26b44db893d1352))) (q (q (w 0x3ec041800d00aa 0x35c0568323123a 0x3441a6807702ba 0x236401e805f04de) (w 0x32c669405581a2 0x89421e80b1007e 0x5dc1ae8945135a 0x218c001808f01a2)) (q (w 0x247402f826f00aa 0x25fa053c0830646 0x15443180a71a26 0x29e0418323123a) (w 0x239c468829511b5 0x3440bb817b014e 0x218c047826f0006 0xc8c48e805f00aa)))))) (q (q (q (q (q (w 0x8c13240a78106 0x218c1378d13127a 0xc8c48e805f00aa 0x2b605381490106) (w 0x1bbc1728c3b06e1 0x2e3c0b7874b144a 0x51411882cf06ce 0x261c33982c71186)) (q (w 0x11241ff863104b2 0x60c66980a50152 0x89401f82650112 0x27f44368945135a) (w 0xc068800d015a 0x154431808f04de 0x1dc191891d00be 0x29c0a486530106))) (q (q (w 0x261c339880a814b 0x18c471282590f3a 0xc068808307fe 0x218c03b8323123a) (w 0x99404485190242 0x5243298055007a 0x239c00688f1014e 0x294468822511b6)) (q (w 0x2474068805f04de 0x1dc0d240558646 0xf3402d405580aa 0x16e02a81df01a2) (w 0x15602d83c100a9 0xb3c53d81c30639 0x1de10f8a7a80b7 0x247202dc21300b5)))) (q (q (q (w 0x29613d80898d4e 0x38a432083bf00c1 0x186052805501e2 0x26d2052c2c71149) (w 0xa144c38b1b034e 0x247403080a506b6 0x218c01e805504f6 0x27940078b02814f)) (q (w 0x184052887d014e 0x15401e827b123a 0x9ec48e82c710c6 0x294163894c814b) (w 0x9bc13d891d00c2 0x344c58d897e80c3 0x2474511877f0f1e 0x261a052c35b04f6))) (q (q (w 0x86c05285a7034a 0x6fc5c9828505c6 0x1a4137805510c6 0x9ec48e8a7b0556) (w 0x1a6041800d160e 0x1c3068b8b0461 0xba41c640a58426 0x39c3d08b2f071e)) (q (w 0x207c3a5870710da 0x58c0b78819104a 0xd0c3498d5b02e2 0x2c1c0d286731bde) (w 0xd6c5c981bf0006 0x2474047800d04de 0x218c24c808304f6 0x2cbc1ee40a780aa))))) (q (q (q (q (w 0x5bc3a587070d92 0x356c1bf886d02c6 0xfc6898def0686 0x2c1c0d280a70ce6) (w 0x6fc0018499058a 0x34137835b1726 0x20c13d891d011e 0x78a053c86300aa)) (q (w 0x24740418069043e 0x22054c35b04f6 0xb6c132833d03aa 0x5a455587430dba) (w 0x2e4c1b18d130152 0xf402a826f06b6 0x2474041808f00d2 0x7ac004c86304f6))) (q (q (w 0x2792054c591014e 0xc944f240ad930e 0x38a409389fa817b 0x90c197848f02d2) (w 0x3c27c8a911b9a 0x2a40bd8401199e 0x6fc0018591014e 0x1a4137835b1726)) (q (w 0x20c13d891d011e 0xc72053c86300aa 0x8b41098059000e 0x2b2054c169000f) (w 0x2aac27c8641050a 0x23c03480a70152 0xd6c4318b930106 0x154137827b123a)))) (q (q (q (w 0x1a40538007058a 0xf52003c27b123a 0x2405e40ad811e 0x13e451a8007015a) (w 0x19040548aab0e8a 0x2e4c041808f014e 0x9ec48e835b10c6 0x1e034805504de)) (q (w 0x288c46582c50349 0x184003827b123a 0x2e4c00388830b56 0x15401e886300c2) (w 0xd6c13d891d04de 0x28c2ae80ae800f 0xa2c28c81830796 0x2474003835b08ce))) (q (q (w 0xfc1cf400984f6 0xc4445c835d0336 0x230c3f381870012 0x24741428883115e) (w 0x9bc0dc835b04f6 0x3852030c007007a 0x1a604380b1007e 0x1c341148b151351)) (q (w 0x224c0438b410e8a 0x24741ad8055007a 0x1dc4fd408384f6 0xb1c01f82c3059a) (w 0x27f44ee89ad010e 0x24740068083113a 0x9bc0dc835b04f6 0x9bc5c98007007a))))))) (q (q (q (q (q (q (w 0x8a43a483ca80ef 0xe402840838162 0x1b7412c8d4f04a6 0x1cf43a189e51466) (w 0x2d0416380090e5a 0x27740b885190aba 0x21c04188651312 0x9bc0dc800300aa)) (q (w 0x33643158363007a 0x60c13d891d044a 0x1c03b828b1816 0xf4030889306b6) (w 0x4cc0524009821a 0x1d344168039858a 0x2f7453d806f0796 0xc13780550ce6))) (q (q (w 0x241ad827b123a 0xa1401e819906ba 0x14605880071b6e 0x9bc02882f100dd) (w 0xd7400482bd06b6 0x36dc142803d0332 0xaf42d34051800e 0x14413d891d0012)) (q (w 0x2a2030c0071b6e 0xe203bc1690266 0x1dc16d872714b2 0x27941a8806f00c2) (w 0x9bc00680511352 0xd6c13d891d0006 0x6641ae8009057a 0x1c6db8285007a)))) (q (q (q (w 0x279c07c806e80a3 0xd74137800d00a2 0x36dc142803d0332 0xe41af4051800e) (w 0x1bc0c1829f070e 0x225445284d30ce6 0x3402888a71132 0x6fc1ad800300aa)) (q (w 0xaf4137827b123a 0xf40cc835d0012 0x2e4c0038db7050a 0x1f4024403984de) (w 0xd6c1428055114a 0xf413780390372 0x2400384130032 0x6613d891d058a))) (q (q (w 0x2e4c00a8bdd00b5 0x2400c805504de 0x1c0dc878e8013 0x224a003c03d04de) (w 0x2c1c01e80070012 0x2362003c05f001a 0x1dfc04b800984ee 0x434003899d0056)) (q (w 0x3649a86971612 0x236a00cc171079d 0x1c4ce40398ad6 0x35344898692807b) (w 0x28643e7881b0486 0x1460f381408093 0x224a02ac1d70cdd 0x87434c405b84da))))) (q (q (q (q (w 0x169468a405f8d1e 0x18640d87cf17ce 0x20ea037c1451075 0x11740844077847e) (w 0x20e0038a8c80fb 0xde204bc0030cc9 0x2cc39340a58172 0xc3238914814f)) (q (w 0x8fc10580e48153 0x24646f88978815b 0x2ce11b8028815f 0x3dc16280ab0135) (w 0x31c3bf409b861a 0x5fa055c0d502e2 0x19c0c8897f045e 0x38c3bf83c3042e))) (q (q (w 0x64c1958b930156 0x6c0038a8d03f2 0x218c34b8591056e 0x18bc07880450016) (w 0x8dc48e82390c66 0x247415d80b3133a 0xa2446c401b846e 0x267414389650036)) (q (w 0x18bc02a401b8166 0x37c00540458036 0x2b2c04d405581e2 0x247431a80ad10c6) (w 0x267400d8055046e 0x6c02a84e7008a 0x1dfa00dc237123a 0x79431e8a810b6e)))) (q (q (q (w 0x11633e8697007a 0x1563c78b351339 0x26740228787160d 0x8641ab4067800e) (w 0x156462e897f0137 0x2ae03385f30ac6 0x26c08680370efd 0x1cfc5b440ad80ce)) (q (w 0x5d4112808f0486 0x2cc13b891c8167 0x2e4c1be8893005a 0x24c16c80470f1e) (w 0x24d42b7897f04c2 0x317443180d50656 0x19c2f980ab015a 0x17cc01b8c5c805b))) (q (q (w 0x9d4033810b0d3a 0x26c4d6402d805a 0xb42b1855918ba 0xb603385f3021a) (w 0x1dfc016802f00cd 0xac003899d021a 0x2c1a016c045160e 0xcb40e3402f8056)) (q (w 0x1e646668aaa806f 0x22944a6808f02d2 0x1164eb88ef13ca 0x11e0dd83a504b5) (w 0x27e2033cc5d02b5 0x376400389b30ae6 0xc0c19683368137 0x8e417781808157)))))) (q (q (q (q (q (w 0x840d540ad8d06 0xed442440b3803a 0x267205cc01f0042 0x6c01480b71986) (w 0xae441d87b914f6 0xc34017823d0546 0xa3a00dc3010f72 0x1c4504029897e)) (q (w 0xa5c583402f9146 0x31e01e8a06817b 0x234a065c02d1519 0x26a068c8ef0552) (w 0xc8c4ce409b8af2 0x19e292806681a7 0x43a06bc2130495 0x15b409b40df85f2))) (q (q (w 0x8e689802281c7 0x59a072c32106f5 0x301403240e784a2 0x66035801880cb) (w 0x2c1a024c1710091 0x6d4583406b8cb6 0x3e61828b0681e3 0x2c1a06dc0db160d)) (q (w 0x1ad458341038bce 0x42e35b8b068213 0x2c1a087c2fb160d 0xbfc583411985fa) (w 0x49e1848b068243 0x2c1a095c307160d 0x1afc583412d8596 0x4e635d8b06826f)))) (q (q (q (w 0x2c1a09dc6bd160d 0x3d441d41418d72 0x3a6074883a81eb 0x20ea0a2c1471075) (w 0x4fc41d404b8096 0x51e12e883a827f 0x4e2080c1011075 0x93438241498206)) (q (w 0x306c6e48d0282a3 0x1c2424f87cf0f86 0x33b452183390e0e 0x5c42b68087025e) (w 0x39c1da4153807e 0x28bc05884d3002a 0x173435540158f52 0x2c426980150876))) (q (q (w 0x5652c87a90006 0x39e0d6858d0399 0x56670880770869 0x2eea080c04b0201) (w 0x1dfc4ce897f0c76 0x2bd2086c10d000e 0x9c3c340eb81d6 0x1a7462e832b158e)) (q (w 0x2472013c03d0be6 0x29ec5db8263055a 0x9c715803d0d06 0x8d4056808882b7) (w 0x2dc5638b93019a 0x38ac0ad86970b5e 0xde2013c03d004e 0x9b404983450182))))) (q (q (q (q (w 0xb40038ac71726 0xcfa013c027021a 0x45c18e40938126 0x15c08a844d0246) (w 0x644012821900fa 0xa8413f82410126 0x1dfc31d80270362 0x2dc19580d5133a)) (q (w 0x960868a23000e 0x36c013c0f10209 0x282a012c02500fb 0x43c09d40938566) (w 0x40c09b40ad80d6 0xb4409180dc8183 0x33607881410272 0x376090811900ad))) (q (q (w 0x36a082c31510c5 0x55c46c410d95de 0x9f4133810d1726 0x436003899d0396) (w 0x82c04c80b70381 0x55c62280da8133 0x9dc5c9899d11b2 0x436003810d04c6)) (q (w 0x30616a80c10749 0xc4a08ac0d31239 0x332091c04102ca 0xb44da88ef068e) (w 0x162c03b82c9007a 0xb41df82030b12 0x33416489fa819b 0x2592066c077005a)))) (q (q (q (w 0xb1c160891d04ee 0x1dc066823311b2 0xcac09181fc819b 0x33601e80cd0af2) (w 0x48e02081650281 0x186443183351995 0x1644247866b0c2e 0x3364bf80cd007a)) (q (w 0x1f20abc2bf01ed 0x1dfc01e80cd07b2 0x4cc0ab891c819b 0x55e08680cd007a) (w 0x55c082839910c5 0x19e06685f300ce 0x3364bf83490079 0x47c0e5810f017d))) (q (q (w 0x110c226830f026e 0x2fe195804102ca 0x2fc3c780cd004d 0x72a013c067016e) (w 0xbe403a813701ba 0x3541bc837d041a 0x9c16c832b0c22 0xe9408c80c080cf)) (q (w 0x218c18080f680eb 0x1b0448e811d05f2 0xb6401e802d0016 0x19c0868609004e) (w 0x24a41648132817f 0x3dc4928b350ab2 0x10040078dcc8183 0x253449888a5001f)))))))) (q (q (q (q (q (q (w 0x123c060887d13ca 0x1d405680ab10c6 0x43406d82d9015e 0xc54241803d005a) (w 0x2fc23f80df0652 0x1d60338103004e 0x37c03a82c100c5 0x2fc23f83150652)) (q (w 0xb401380670206 0x381a013c03d15de 0x1dc1234063877a 0x15a4546406788fa) (w 0x114407981a280eb 0xae015800a8157 0xa6a057c06302b1 0x10409d40bf8376))) (q (q (w 0x33609680ec8183 0x37e087806b0271 0x2fa074c0e90539 0x3a205fc4e90256) (w 0x52a074c4e9024e 0x51402b40f387be 0x370408e806281ef 0x18e23e806700ee)) (q (w 0xa6c09d818f01e1 0xc72033c4e9026e 0x53401b410381ba 0x37940bf4037864e) (w 0x4365dc8138820b 0x4ec18e812d01b1 0x328208ccd871772 0x40417b82dd01de)))) (q (q (q (w 0x384405740ef80ee 0x6b2057c0770416 0x15c0dd829901ea 0xa6a07ac145027e) (w 0x2ee4104411f9772 0x4ac0a4412780de 0x6c4b2412b89d2 0x26c01c8a8c8267)) (q (w 0xa044ce40398efe 0x30a09fc133123a 0x30e19980e10082 0x2594070c01b1239) (w 0x25604a8b5a828b 0x3420a4ca9b027d 0x524347817d012a 0x1734082409592ca))) (q (q (w 0xccc1e980410c02 0x2fec078821d0662 0x2c2402f40d18ada 0x3462ce80d080bf) (w 0x26c2b683c1140d 0x2a082c77f0616 0x2560e5809500be 0x48c19980510275)) (q (w 0x252028cb090082 0x7f2091c9650582 0x25320a4c77f0ae2 0x8dc03380f91c3e) (w 0x3e602085f312be 0x5041938d7d0329 0xa9c07c8b0900a2 0x524187804102ca))))) (q (q (q (q (w 0x32c00540518efe 0x254091813f00a2 0x2594180814512ca 0x2f409d405191b2) (w 0x3a405f8056812b 0x224c13e80e080af 0x25944318011017f 0x20c4ce401180a2)) (q (w 0x51404c801080a3 0x464b2803b1126 0xda409680f10275 0x2ee418e8c5901b2) (w 0xa1c4ce409989d2 0x212070c0110197 0x228c01785990132 0x24740708885114a))) (q (q (w 0xbe008806f0efe 0x266143826d1295 0x264451826f1115 0xbe00880d3005e) (w 0x13a45dc811904b5 0x924074c25f0133 0x2474008806f018a 0xb8416f806481f3)) (q (w 0x2794517870d0162 0x2d0458d873d0e8a 0x275c4ba808f136a 0x29ec07c88ef1416) (w 0x1dfc48e80030132 0x314008806f061a 0x3e60698249005e 0x314037826f01d1)))) (q (q (q (w 0x44017899d123a 0x3a60468a0a805f 0xbc19182631295 0xbe00880f901d2) (w 0x4b406c80ef0205 0x3ec04c83330662 0x1bc0318077050e 0xddc06140998022)) (q (w 0x2bc0ac833101fe 0x44037820b1c22 0x18c04c828d00ee 0x97a04cc01100de) (w 0x36409680ad09d2 0x92408780e9063a 0xbc031891d0132 0x42017c01100de))) (q (q (w 0xb14017409980ba 0x1be406840ad923a 0x77c3a181791452 0x7d44da8b410e5a) (w 0x4145048975011e 0x26405688ef13ae 0x5d4008806f000e 0x2474112877f005e)) (q (w 0x9ec4ce408f933a 0x232047c011011e 0x23c0178011058a 0xb14477402f923a) (w 0xbe017899c811b 0x23c01782631725 0x1e44ce82050022 0x1e61438010805f)))))) (q (q (q (q (q (w 0x224c4ba81f71369 0x247401788ef00f2 0x2674008827b1b0e 0x2a32017c99d040a) (w 0x1bc18e407996d6 0x236454d802e811f 0x2662ac807c805f 0x2b60238e1d0531)) (q (w 0xbc057c2851339 0x18bc03340c38022 0x19e27481270276 0x8ea068c1070201) (w 0x12c068814701ce 0x4840768bb9016a 0x42c05e80dd029e 0xbc13b810f0212))) (q (q (w 0x445dc82b50022 0x73c03c877e817b 0xbc061810f04ee 0x9c0e640798022) (w 0x12c03c82f30a26 0x53c017812101da 0x9e05e801101ba 0x9a025c2770169)) (q (w 0x9e0088bb90566 0x9c0088bb90569 0x23c02581f2804f 0x18bc04a80ac8097) (w 0x11c12d829b0286 0x198c14180b509d2 0x12c15a82770096 0x9c061802f0022)))) (q (q (q (w 0x2c017801104d6 0xbe04c8a8c804f 0xba023c1650181 0x374411d402f8ad2) (w 0xa346c383a704e2 0xac40698bb91612 0x17c5dc8a7b01c2 0x1dfa025c011004e)) (q (w 0x1040fe407580ea 0x256138823a80f3 0xdc0b2830f0756 0xc645dc807903fa) (w 0xb402580751612 0xde0088279004e 0x58403cc2b114f5 0x9c5848bb90d32))) (q (q (w 0x388201bc0370022 0x1e3c0b28041016e 0x1d401b8b350656 0xb400881210096) (w 0xc2c02a4037804e 0x4ec0b2804b81e2 0x4418e80d9025a 0x266013802d1612)) (q (w 0x2b63208dd103f5 0x15205ec58903f5 0x440708075050e 0x5ca060c027005a) (w 0x12a061c12d05aa 0x1a64061813b1b0e 0x2c2401b8047005a 0x1a5a025c0270022))))) (q (q (q (w 0xb434c8245017a 0x2c2401b81390187 0x236a06cc04b004e 0x24f2070c8ed1776) (w 0x3840b68c9f036e 0x29418e8a8d03d2 0xb5410682d110c6 0x1a5c34c809f0b22)) (q (w 0x18e46c380f10146 0x224c016877f01b2 0x2c2401b80470182 0x28e02580270022) (w 0x29634b8dd10179 0xdc02580a3026e 0xb6013802d1612 0x1bc1d282110111))) (q (q (w 0x9c584810f0132 0x2c2406f80c30022 0x9bc13180270022 0x252016c011005a) (w 0x3c4ea4037848a 0x21e44f1891d1296 0x3c0178054801f 0x1a64584809f091e)) (q (w 0x224c135828504ee 0xda007cb090506 0x5941358277064e 0x2c2400780471772) (w 0x5f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,974901),(2,6287802012729674287392267459231748),(3,2040049),(4,12953493544),(5,2064508),(6,139104395632684),(7,76472454166376488259854432),(8,125357211500640),(9,484613270235911629965645797738004246601769),(10,1022576859608069559576024227865),(11,5050849863802034966606782434320407),(12,567642165837544081752308896625941587107846),(13,532533),(17,31133566480215799031472153),(18,139104395731046),(19,138553766953056),(20,1139548158974074924),(21,12885942396),(22,125355600887904),(23,626464460151140517425783242796),(24,89464680084040120937881605),(25,1769972933713297474),(28,1080989268317634665),(29,532505),(30,1974392),(32,122609975935072),(33,15238118560218256728119),(34,41875022827821620434524973381083111469),(35,1126018117094326368),(36,567626881500474317249326856752307483590697),(38,9187437930890198024340),(39,13134568226422339723299),(40,983152),(41,49185776559502045039701833689459793943),(43,6899884003474337529884),(44,106115691405456),(45,12953509912),(46,16711688216),(47,139096677416988),(48,126035128849273411609141289),(49,8412674663848725970972),(50,5679312392854520861130242727788564),(51,549703715124110261970027675676),(52,250090184765695795595082702873),(53,16577388670),(54,940942028867007175288410570788),(55,106113677393948),(57,70730277996751719241498825),(58,131956697145449),(59,121510329843740),(60,12482617373),(61,2039860),(62,16174268518),(65,2039920),(66,16711630973),(68,12483723293),(70,1134999468631236648),(71,869299193499090972),(72,106115691372688),(73,1135043458022441005),(75,66527231909929),(77,125357748199465),(78,98966248267805),(79,139104999874656),(82,9335178533161311961133),(83,404296330044478132835677267246861796130854),(84,100067638763639),(85,7933059328928870899814),(86,76473782543654718807695405),(87,12953395320),(89,1333122667058069511),(90,12080619565),(91,211),(92,170436516552711),(93,235),(95,11341930520),(99,16643981424),(101,12953264248),(102,8228117148920664014944),(104,67405731848665510044860444),(105,1482872),(106,197),(107,66498041319215767084171292),(109,132507191197798),(110,106115691053182),(111,1126030761679839358),(113,13577312605488040747049),(114,32039855012065095822385156),(117,9224358431288592883740),(120,16576921702),(121,2292179711696774707165239630397465),(122,58337681401423765455601692),(123,869290396399943708),(125,136903762026592),(126,1058450378587562028),(134,9224480053217946198142),(136,13577312604388730732591),(137,12080078893),(138,983092),(141,139100771188780),(142,119311307448416),(143,9224241334399142281342),(146,1112506214002770006),(148,75264266338148941280461001),(149,1108018012035080318),(152,9187446933140375142502),(153,1572917),(157,1126035161672564862),(158,237703832053155936910962720774),(168,84931724809885810799861782),(169,172882219790040753777870560340101805842438),(170,37782732347126299540922406),(175,3456788386163638155062543179307782957835534340),(181,89464347790447414392070149),(194,107598567396306943423619108),(196,139102516633696),(197,7261835532766731215143489757323300),(198,126941380519152061321445424),(199,131957435752551),(203,65289927305008105422782566),(206,1967574486820059665611604044750868),(220,1121514519010918552),(226,16711589952),(228,139102985781292),(229,1573016),(231,100067638714487),(236,9187446939737444778055),(237,106114751537196),(246,139104127393836),(247,75263565330339594996220006),(253,8855504637150434525229),(255,158471136067117589551607054342),(263,139104127639596),(265,132504104607788),(266,139104395952172),(276,84628386433217749590450201),(298,9224425999028509573298),(312,16980467756),(314,139103053717600),(325,136903493492838),(328,11363649242107861999621),(338,1711436585126076507),(345,12483272749),(361,111225344855152483302187025),(363,11363442076524398977029),(366,114912455172192),(371,14093884494344469569567),(377,132505178087520),(384,1245249),(399,67),(401,2039989),(405,199),(408,990910679237263456),(412,279803768724151291762180300820),(416,1477237857751474183),(421,12482682925),(428,120960776315028),(432,12885942392),(437,13208364209366676987945),(442,8892321552557503938656),(450,307041169708493863709141647388),(452,262472305979671137239836409884),(453,421971237815191811144269818851914223239172),(455,51509978324425546537373823031492870148),(456,38387896287255459245973545),(458,7951650389209365051915210374381574),(462,257522055577684927996519170056),(464,545000433010909225),(468,314470926117855854011290730555),(472,13134550210374026240036),(473,8117540282664878342240),(475,990909026278735968),(480,136902687375456),(484,66527366520873),(485,11437445226701668032534),(493,14228119617),(496,12483723309),(497,139104999874588),(499,3300664114294393121133774712814990047507062807),(579,1117008714118381652),(628,16845856894),(649,999920077515260000),(816,107598567396306946577735716),(818,66528373153833),(851,12482682909),(878,3481897),(880,129660319644891343849947155),(891,3481959),(893,3514697),(895,14093884494344469831742),(902,3514649),(903,309521886228262389717431394345),(912,9224480051020600803506),(917,3449129),(918,257507548283359593711190442004),(920,3547433),(922,136901412847718),(928,3449141),(931,3547445),(937,3547447),(959,1867876),(967,1753174),(999,3416421),(1000,3449189),(1012,990909029164671124),(1021,15238145581817094758450),(1030,1396185707433091110),(1037,3416445),(1067,99136086609449551411879961),(1073,1736788),(1097,1245208),(1132,1376296),(1166,1474612),(1193,16980344890),(1202,1572928),(1205,11342651444),(1215,1638472),(1230,2031736),(1282,8120999977),(1290,8121016421),(1300,3481957),(1303,3383607),(1305,3383655),(1324,3383679),(1341,1523770),(1350,1966192),(1357,15301812265),(1362,89464679944432381115793433),(1399,1040505),(1400,1139531116543770772),(1412,16980598910),(1421,16711868617),(1440,11363649243207575085076),(1461,66528373252197),(1463,14093884498194169839678),(1481,1490998),(1499,1491065),(1500,106115691405438),(1517,14093884491596093177915),(1518,4685909891718796730393),(1541,16711688246),(1549,13134590746069945851940),(1577,13134568226422339739683),(1598,4685981958108927680553),(1607,13134590743870720876589),(1615,4169428086949006385193),(1616,68916889258320926755881160),(1639,250093207596888775321025060889),(1646,16980336853),(1673,3726625148993387438105),(1689,75263565330344543872532632),(1698,1121517267924459668),(1700,13577312604388730216457),(1702,107598382910851808959569961),(1705,207996898847158477818741964804),(1708,11363649242107258019859),(1722,99135754568056224505536520),(1731,16712130686),(1738,139104126631980),(1768,16980590797),(1771,107599010140684363212816420),(1795,990879888884989980),(1796,89464348029142592689324040),(1800,117108257234972),(1802,250080512621206049824081870856),(1812,16980345019),(1813,139103053717532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1c404480a11c0d 0x37418c802f0a26 0x3c02080471772 0x9dc584877f013e) (w 0x9c008802d0506 0x3c5dc83e0801f 0xbe008802d04ee 0xde03380cd011d)) (q (w 0x3c01b82c31239 0x44017802d04ee 0x4403c805e8023 0x7ea007c00f004e) (w 0x19b406940118176 0x36c0718a8c804f 0x1c4a4402d8b9a 0x6c08a402f9296))) (q (q (w 0x23644b2877f140a 0x259401d8965017e 0x1fa412a84328037 0xefc008403795e2) (w 0x10650a877e8077 0x2822023c2c51415 0x3da025c007058a 0x4ac18e813b022e)) (q (w 0x6a02ac4e91772 0x4341f0405f815e 0x1c5848067814a 0x17c4768d870036) (w 0x17e48e805f011a 0x37c11c818f023d 0x327c155894b14f6 0x1c658480c70be6)))) (q (q (q (w 0x1c40038d8700cd 0x6c02f891d0efe 0x173407140679612 0xaac53d84e9021a) (w 0x12c64787d11002 0x17c03380471b0e 0x285400d877f123a 0xf400840678efe)) (q (w 0x465848dd10d2e 0x4431e83a10011 0x4600d80670efe 0x554038c27b1415) (w 0x7d41318b930306 0x4401e8009151a 0x463bf801b00ce 0xf2400d800900cd))) (q (q (w 0x23b2008c77f0022 0xd2a01ec283050e 0x247407880a5021a 0x4400d80251612) (w 0x1e6008807c80cf 0x112044c0cb0035 0x632022c28b1636 0x26d455283df0e56)) (q (w 0x7d40c988a5008a 0x12c2ce856d058a 0x4ec13785cd099a 0x29ec2748bb9021a) (w 0x19c04480470226 0x44078801b001e 0x17c3bf891d02ea 0x2a340018b6a808b))))) (q (q (q (q (w 0x11400880250efe 0x1e454640458036 0x114162800a808f 0x12e274810c808b) (w 0xea022c0451239 0x2c2434b8699004a 0x11201dc0110036 0x17e46c801b04ee)) (q (w 0x19e50580071411 0x11400d803b00e1 0xb402582b28077 0x218c24c80610ffe) (w 0x15b400880f10036 0x3c01d877f00be 0x1274072402d808e 0x5ac60d8533054a))) (q (q (w 0x1cc43e7881b00c2 0x16740b688090ffe 0x24a030c1f50ada 0x18407185cd0096) (w 0x1a3c078827b1146 0x26ca030c41306c6 0x18413d88a301e6 0x4400d802d04f2)) (q (w 0x15b42ce816d008a 0x3c3bf805f03ea 0x17c54d80470076 0xb605788d88023) (w 0x8c431403b8036 0x26741378b931126 0x1dfc00d8089008b 0x25fc098878e808f)))) (q (q (q (w 0x224c4318ccf1a26 0x2244ce826f1726 0x6c007877f008e 0x11e01d8193123a) (w 0x236413581cf0cd5 0x104012807500bf 0x25c48e40258036 0x2c3bf80250083)) (q (w 0x1d43364025808e 0x1865b5899c808f 0x1a5c6ca877f050e 0x6c584891d0006) (w 0x5c40ce40718022 0x25fc111828511b2 0x2dc6c3804d0e42 0xa448e808701aa))) (q (q (w 0x2c241f1827119ba 0x1c4449809d00c2 0x1a5c48e8d950006 0x3c3bf8b0907c6) (w 0x1982014c0110036 0x28cc514836b0bea 0x2d04396873d0e86 0x1464112856d02e2)) (q (w 0x62c330404d8306 0x1d3c3e786dd0dee 0x29a030c5190e96 0x5c704840b08a6) (w 0x13403083cb0192 0x15b40b885190306 0x76442b404d844a 0x1d1405886fb13ca)))))) (q (q (q (q (q (w 0xfc3bf8b411c2a 0x2a01fc8a5136a 0x1d2012c0250052 0x9a014c55900fa) (w 0x4400680d300ea 0x228a006c0250016 0x6c01e8885050a 0x17c014877e804b)) (q (w 0x12a012c01b004a 0x17fc02b85cd0c5e 0x2ee418e81e903b6 0xa65dc80f4804f) (w 0x1b201ec0891125 0xf2025c81b0f9e 0x963bf80250082 0x3201ec26f1339))) (q (q (w 0x84c02a4041855e 0x20c1468a0700d6 0x94062804114f6 0xec0c980110036) (w 0x2e424e80188083 0x1ffc51787470096 0x15b40b887fd1012 0xc6c01440558b32)) (q (w 0x26741378055004e 0x15b42cc82af14f6 0x4400d800f0082 0x9401d877f001a) (w 0x3416380030cd2 0x3e069800d923a 0x2600d80090019 0x278c2438451032d)))) (q (q (q (w 0x2814007400d93aa 0xac004c77f0012 0x465778008801f 0x1dc1ba401b80a2) (w 0x40e2402580de 0xe2013c99d0012 0x2b2014c5f3050a 0x6c2f986830176)) (q (w 0x9c05a800b07c2 0x41378964804f 0x11a000c99d0012 0x6e00d80270be6) (w 0x2592013c0291365 0x267400483db050a 0xae577802991b2 0x444ce40398012))) (q (q (w 0xd82020c2850077 0x236400480410022 0x18c434680728083 0x1460378062808f) (w 0x328202bc2750391 0x279202fc42d0766 0x282c4da80690372 0x1040088b930312)) (q (w 0x18e353877f1126 0x17a02bc0571411 0x18c03b806f016e 0x444ce826f01f6) (w 0x134329801680bf 0x17c1e080610796 0x224c020877f02e2 0x1c02b826f1726))))) (q (q (q (q (w 0x1ec00d8011133a 0xb1c003c011133a 0xbac1f38064802f 0xec41c4847916de) (w 0x207c60d8c530d26 0x1fec38686dd1452 0x1d143a1874114b2 0x1a3c2098b410e7a)) (q (w 0x16640b880030136 0x10433982250722 0xa32026c77f0012 0x15e03b835901f6) (w 0x1fc449804d1725 0x8f4186819300ae 0xf40038041002e 0x20c146404d8022))) (q (q (w 0x13411e80410326 0xbcc068851280af 0x84c18e82ef0122 0x13402b826f140e) (w 0x6c00b807700de 0x13600881150022 0x5e00880170229 0xc401a813d019d)) (q (w 0xbac1f386e11aa6 0xe2423d847916de 0x314c34986230762 0x2e460d8dd70cc2) (w 0x20ac3fd8a29103e 0x1d043a587070e52 0xe4439e87450e86 0x2e4c1128b410092)))) (q (q (q (w 0xc339868f0826 0x1dfc2cc856d02e2 0x4a2018c0410012 0x11c075899d016e) (w 0x224c01882ef01fa 0xabc53d835900fe 0x4741b18007061a 0x247400d8077009a)) (q (w 0xc6008801700a2 0xa4c02c80d70639 0x281c19882dd010a 0x9403b806f0062) (w 0x1c026811d002e 0xea003c01b0022 0x1e0038017850e 0x1c4b2400f801e))) (q (q (w 0x3e00782c1000f 0xeda003c301000d 0x3c03b80071c22 0x3e00880d2800f) (w 0x9600480070055 0xae08a823d0519 0x8c01583c112fd 0x9468981930492)) (q (w 0x1dfc4498011022a 0x8c605899c8047 0x1c1ed801112ca 0x61412140238012) (w 0x209440f87470fa2 0x19cc3bf85990d26 0x5c01140258012 0x2400383db12ca))))))) (q (q (q (q (q (w 0x2592003c00710c6 0x2420983db00ba 0xa1c4454017933a 0xae02e899c8047) (w 0x64c3bf80450e69 0xf6c4b28323123a 0x267400b80c50012 0x267413784130052)) (q (w 0x2420983db12ca 0x104c3328038802f 0x2400b863b0efe 0x8e011894a802f) (w 0x10c4247832f0e1d 0xa6229840b1a8a 0xaa018c01710c5 0x15b4009402b976e))) (q (q (w 0xae02d802a8027 0xe3c1c58c5307cd 0x207c3a587290fa2 0x1a4c02580810116) (w 0x5c42cc8647004a 0x8941c8877f0ada 0xca012c0090ce6 0x296451483951836)) (q (w 0x243bf873d0e86 0x1ca40594033800e 0x16640b880250096 0x2e2012c77f0ada) (w 0x19cc39e8033145e 0x93c02940338012 0x1d2c394838f0716 0x8941c880030032)))) (q (q (q (w 0x9424e80090ce6 0x1dfc6ac82d7000e 0x74010839c8007 0x1fc0148003003e) (w 0x124c24e80331682 0x19cc1128391004a 0x15b402a82d302e2 0x1c004877f0b32)) (q (w 0x2674041802b1726 0xb400581150062 0x9ac46c40038022 0x18ec3bf86650006) (w 0xd0442c400b8012 0x444303813503fe 0x66003801b0a0a 0xe001800b0079))) (q (q (w 0x2e5468e2b0429 0x2dac00ec01b0072 0x2431d877f0006 0x2034027815e803f) (w 0x1dfc332801e8043 0x254a00fc0090c76 0x38ac34e40259c56 0x278a014c0030062)) (q (w 0x252c4768bdd0156 0x155c2b580270516 0x9e00480070efe 0x32016c1250085) (w 0xa144d9400d8516 0x10c004403391b6 0x35241d68d74806b 0x1bfc00c81ff070a))))) (q (q (q (q (w 0x44400b801b05ce 0xf7c2fe85cf0c0e 0x8200cc009000e 0x44400c88330ea6) (w 0x1efc3e687fd0522 0xf7c01a873d0ef6 0x5c092800d0066 0x2a434780c5061a)) (q (w 0x164448e82270efe 0x34c5ee80270052 0xb8c015801d000e 0x7c01880250012) (w 0xa44002400d8006 0x20cc1f287470ea6 0x1c3bf8bdb0752 0x1600482e3044e))) (q (q (w 0x3441e828510f1 0x1644069891d000a 0x9400e80270052 0xac001801f0062) (w 0x2c01840059726 0xcbc01b400b8036 0x4c6a6807f0c62 0x15b439e87cd1682)) (q (w 0x16440f6820f005a 0x2f74069891d0d3a 0x38ac015877f18fa 0x1400d8031004a) (w 0x1c001801f0016 0x7c01e8b930012 0x3140e58003863e 0x4cc4b588d8800b)))) (q (q (q (w 0x199400180051126 0xd84004863b0efe 0xb1c001c0030012 0x540f789e4800b) (w 0x21c01f8b410e7a 0x1c3bf8067114a 0x441b082870006 0x21c19c400b8012)) (q (w 0x46c247897f025e 0xc0038e291126 0x240088361050e 0x2c14586a70036) (w 0xc00280410076 0x2342002c00f123a 0x252c0048361050a 0xa2c49e400b8022))) (q (q (w 0xbc4a5800b02a6 0x1dfc00288490046 0x241b08003000e 0x16008800f123a) (w 0x134c11480b102a1 0xe00480070006 0xc05b8d330f1d 0xa1c04188930656)) (q (w 0xec004801106c2 0x2e4c002800f123a 0x2001c01710c6 0x14ec18f80030022) (w 0x1aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h64 h66 h73 h81 h82 h92 h113 h116 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1205,Z4159,Z1205,Z1205⟩,(R u57 Z2067 57),Z2882⟩,⟨⟨Z443,Z3938,Z443,Z443⟩,(R u92 Z1436 92),(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨⟨(R Z702 u94 94),Z4006,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1590,(R (R Z2458 u44 44) u64 64),Z3427⟩,⟨⟨Z924,Z4083,Z924,Z924⟩,(R Z1869 u116 116),(R u37 Z2710 37),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1233,(R Z2142 u58 58),(R u57 Z2925 57)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3956,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R Z1498 u94 94),Z2345,Z3225⟩,⟨⟨(R u71 Z749 71),Z4023,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3501⟩,⟨⟨Z982,Z4100,Z982,Z982⟩,(R u101 Z1901 101),Z2768,Z3710⟩⟩,⟨⟨⟨Z163,Z3901,Z163,Z163⟩,(R u30 Z1305 30),Z2201,(R u57 Z3003 57)⟩,⟨⟨(R Z541 u73 73),Z3973,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u30 Z1516 30),Z2373,(R Z3262 u128 128)⟩,⟨⟨Z791,Z4042,Z791,Z791⟩,Z1735,Z2594,Z3566⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z4122,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u101 Z1940 101),Z2796,Z3759⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3921,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1393,Z2260,(R u121 Z3041 121)⟩,⟨⟨Z594,Z3990,Z594,Z594⟩,Z1565,Z2411,Z3338⟩,⟨⟨Z865,Z4064,Z865,Z865⟩,Z1817,Z2654,Z3613⟩,⟨⟨(R u71 Z1167 71),Z4143,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2029,Z2833,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1213,Z4163,Z1213,Z1213⟩,(R u57 Z2080 57),Z2889⟩,⟨⟨Z453,Z3942,Z453,Z453⟩,(R u92 Z1440 92),(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z714 7),Z4011,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1595,Z2463,Z3434⟩,⟨⟨Z940,Z4087,Z940,Z940⟩,(R u37 Z1876 37),(R u101 Z2729 101),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1244 57),Z2154,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z496,Z3960,Z496,Z496⟩,(R u30 Z1504 30),Z2356,Z3231⟩,⟨⟨Z765,Z4028,Z765,Z765⟩,(R u101 (R u65 Z1692 65) 101),Z2560,Z3509⟩,⟨⟨(R Z992 u28 28),Z4106,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1908 37),Z2777,Z3716⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3905,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1341,Z2220,(R u57 Z3013 57)⟩,⟨⟨Z548,Z3977,Z548,Z548⟩,(R u30 Z1520 30),Z2377,Z3319⟩,⟨⟨Z800,Z4046,Z800,Z800⟩,Z1755,Z2619,Z3572⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z4131,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,(R u37 (R u7 Z1974 7) 37),Z2802,Z3763⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3925,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1424 92),Z2264,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z628,Z3994,Z628,Z628⟩,Z1571,Z2424,Z3353⟩,⟨⟨Z875,Z4068,Z875,Z875⟩,Z1831,Z2658,Z3617⟩,⟨⟨Z1182,Z4147,Z1182,Z1182⟩,Z2034,Z2843,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1222,(R Z2112 u73 73),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z459,Z3946,Z459,Z459⟩,(R u92 Z1446 92),Z2330,(R u30 Z3178 30)⟩,⟨⟨(R u7 Z723 7),Z4015,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 Z1609 30),(R Z2484 u128 128),Z3443⟩,⟨⟨(R Z964 u81 81),Z4091,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u37 (R Z1888 u5 5) 37),Z2753,Z3670⟩⟩,⟨⟨⟨Z153,Z3885,Z153,Z153⟩,(R u57 Z1251 57),(R Z2167 u122 122),(R u121 Z2940 121)⟩,⟨⟨Z503,Z3964,Z503,Z503⟩,(R u30 Z1508 30),Z2362,(R Z3235 u64 64)⟩,⟨⟨Z774,Z4032,Z774,Z774⟩,Z1723,(R Z2566 u58 58),Z3515⟩,⟨⟨(R (R Z1019 u82 82) u116 116),Z4110,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u37 Z1913 37),Z2784,Z3722⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3910,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1359,Z2251,(R u121 Z3027 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3982,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1554,Z2385,Z3324⟩,⟨⟨Z806,Z4050,Z806,Z806⟩,Z1765,(R (R Z2644 u113 113) u116 116),Z3578⟩,⟨⟨(R u7 Z1137 7),Z4135,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u101 (R u71 Z2000 71) 101),Z2810,Z3778⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3929,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 Z1428 92),Z2268,Z3105⟩,⟨⟨Z652,Z3998,Z652,Z652⟩,Z1581,Z2433,Z3386⟩,⟨⟨Z879,Z4073,Z879,Z879⟩,(R Z1843 u44 44),Z2662,Z3632⟩,⟨⟨Z1193,Z4151,Z1193,Z1193⟩,Z2054,Z2858,Z3818⟩⟩⟩,⟨⟨⟨⟨Z61,Z3873,Z61,Z61⟩,Z1226,Z2135,(R u57 Z2921 57)⟩,⟨⟨Z482,Z3952,Z482,Z482⟩,(R Z1494 u94 94),Z2341,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4019,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u92 Z1638 92),(R u57 Z2490 57),Z3469⟩,⟨⟨Z974,Z4095,Z974,Z974⟩,(R u101 Z1892 101),Z2764,Z3692⟩⟩,⟨⟨⟨Z158,Z3897,Z158,Z158⟩,(R u121 Z1274 121),(R Z2191 u44 44),Z2999⟩,⟨⟨Z519,Z3968,Z519,Z519⟩,(R u30 Z1512 30),Z2369,(R Z3258 u128 128)⟩,⟨⟨Z778,Z4036,Z778,Z778⟩,Z1728,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3545⟩,⟨⟨(R Z1047 u5 5),Z4115,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u101 Z1936 101),Z2791,Z3746⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3915,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1365 u28 28),Z2256,(R u121 Z3037 121)⟩,⟨⟨(R u92 Z580 92),Z3986,(R u92 Z580 92),(R u92 Z580 92)⟩,Z1560,Z2394,Z3331⟩,⟨⟨(R u1 Z823 1),Z4057,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1791,Z2649,Z3602⟩,⟨⟨(R u7 Z1148 7),Z4139,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2025,Z2817,Z3784⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3933,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 Z1432 92),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨Z683,Z4002,Z683,Z683⟩,Z1585,Z2439,Z3401⟩,⟨⟨Z917,Z4077,Z917,Z917⟩,(R Z1865 u116 116),Z2667,Z3651⟩,⟨⟨Z1200,Z4155,Z1200,Z1200⟩,Z2059,Z2869,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1206,Z4160,Z1206,Z1206⟩,(R u57 Z2070 57),(R Z2883 u64 64)⟩,⟨⟨Z444,Z3939,Z444,Z444⟩,(R u92 Z1437 92),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨⟨(R Z704 u94 94),Z4008,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1591,(R (R Z2460 u44 44) u64 64),Z3430⟩,⟨⟨Z926,Z4084,Z926,Z926⟩,(R Z1870 u116 116),(R u37 Z2712 37),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1235,(R (R Z2143 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3957,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u30 Z1501 30),Z2346,Z3228⟩,⟨⟨(R u71 Z751 71),Z4025,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2506 57),Z3505⟩,⟨⟨Z986,Z4102,Z986,Z986⟩,(R u101 (R Z1904 u69 69) 101),Z2770,Z3712⟩⟩,⟨⟨⟨Z164,Z3902,Z164,Z164⟩,(R (R Z1312 u28 28) u58 58),Z2217,(R u57 Z3010 57)⟩,⟨⟨(R Z545 u73 73),Z3974,(R Z545 u73 73),(R Z545 u73 73)⟩,(R u30 Z1517 30),Z2374,Z3263⟩,⟨⟨Z794,Z4043,Z794,Z794⟩,Z1749,Z2615,Z3568⟩,⟨⟨Z1076,Z4124,Z1076,Z1076⟩,(R u37 (R u7 Z1962 7) 37),Z2797,Z3760⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3922,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1421 92),Z2261,Z3052⟩,⟨⟨Z599,Z3991,Z599,Z599⟩,Z1566,Z2414,Z3339⟩,⟨⟨Z866,Z4065,Z866,Z866⟩,Z1818,Z2655,Z3614⟩,⟨⟨(R u71 Z1171 71),Z4144,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2030,Z2837,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3833,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z1215,Z4165,Z1215,Z1215⟩,(R u121 Z2093 121),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z454,Z3943,Z454,Z454⟩,(R u92 Z1441 92),(R u101 Z2320 101),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z716 7),Z4012,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1600,Z2465,Z3436⟩,⟨⟨Z943,Z4088,Z943,Z943⟩,(R u37 Z1882 37),(R u101 Z2734 101),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1245 57),Z2161,(R u121 Z2935 121)⟩,⟨⟨Z497,Z3961,Z497,Z497⟩,(R u30 Z1505 30),Z2358,(R Z3232 u64 64)⟩,⟨⟨Z768,Z4029,Z768,Z768⟩,(R u101 (R u65 Z1698 65) 101),(R Z2562 u58 58),Z3510⟩,⟨⟨(R Z994 u28 28),Z4107,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1909 37),Z2778,Z3718⟩⟩,⟨⟨⟨Z287,Z3906,Z287,Z287⟩,Z1353,Z2221,(R u57 Z3014 57)⟩,⟨⟨Z551,Z3978,Z551,Z551⟩,(R u30 Z1524 30),Z2379,Z3321⟩,⟨⟨Z802,Z4047,Z802,Z802⟩,(R Z1760 u66 66),(R (R Z2641 u113 113) u116 116),Z3574⟩,⟨⟨(R Z1126 u94 94),Z4132,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u101 (R u71 Z1988 71) 101),Z2804,Z3764⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3926,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1425 92),Z2265,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188)⟩,⟨⟨Z635,Z3995,Z635,Z635⟩,Z1572,Z2427,Z3382⟩,⟨⟨Z876,Z4070,Z876,Z876⟩,(R Z1839 u44 44),Z2659,Z3618⟩,⟨⟨Z1187,Z4148,Z1187,Z1187⟩,Z2048,Z2850,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1223,Z2117,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z460,Z3947,Z460,Z460⟩,Z1447,Z2332,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z728,Z4016,Z728,Z728⟩,(R u30 Z1620 30),(R Z2485 u128 128),Z3446⟩,⟨⟨Z970,Z4092,Z970,Z970⟩,(R u101 Z1889 101),Z2754,Z3689⟩⟩,⟨⟨⟨Z154,Z3886,Z154,Z154⟩,(R u57 Z1253 57),(R Z2168 u122 122),(R u121 Z2941 121)⟩,⟨⟨Z509,Z3965,Z509,Z509⟩,(R u30 Z1509 30),Z2365,(R Z3236 u64 64)⟩,⟨⟨Z775,Z4033,Z775,Z775⟩,Z1724,(R Z2567 u58 58),Z3519⟩,⟨⟨Z1023,Z4111,Z1023,Z1023⟩,(R u101 Z1932 101),Z2786,Z3724⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3912,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1362 u28 28),Z2252,(R u121 Z3028 121)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3983,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1557,Z2388,Z3325⟩,⟨⟨Z808,Z4052,Z808,Z808⟩,Z1773,(R Z2645 u116 116),Z3579⟩,⟨⟨(R u7 Z1139 7),Z4136,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2011,Z2811,Z3780⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3930,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1429 92),Z2269,(R u57 Z3106 57)⟩,⟨⟨Z670,Z3999,Z670,Z670⟩,Z1582,Z2434,Z3388⟩,⟨⟨Z880,Z4074,Z880,Z880⟩,(R Z1844 u44 44),Z2663,Z3633⟩,⟨⟨Z1194,Z4152,Z1194,Z1194⟩,Z2055,Z2859,Z3820⟩⟩⟩,⟨⟨⟨⟨Z88,Z3874,Z88,Z88⟩,Z1227,(R (R Z2138 u44 44) u58 58),(R u57 Z2922 57)⟩,⟨⟨Z485,Z3953,Z485,Z485⟩,(R Z1495 u94 94),Z2342,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u71 Z745 71),Z4020,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u92 Z1649 92),(R u57 Z2493 57),Z3479⟩,⟨⟨Z976,Z4096,Z976,Z976⟩,(R u101 Z1895 101),Z2765,Z3696⟩⟩,⟨⟨⟨Z159,Z3898,Z159,Z159⟩,(R (R Z1282 u73 73) u81 81),(R Z2193 u44 44),(R u57 Z3000 57)⟩,⟨⟨Z529,Z3969,Z529,Z529⟩,(R u30 Z1513 30),Z2370,(R Z3259 u128 128)⟩,⟨⟨Z779,Z4037,Z779,Z779⟩,Z1729,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3550⟩,⟨⟨Z1051,Z4116,Z1051,Z1051⟩,(R u101 Z1937 101),Z2792,Z3756⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3916,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1366 u28 28),Z2257,(R u121 Z3038 121)⟩,⟨⟨(R u92 Z584 92),Z3987,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1562,Z2401,Z3333⟩,⟨⟨(R u1 Z827 1),Z4059,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1799,Z2650,Z3603⟩,⟨⟨(R u7 Z1149 7),Z4140,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2026,Z2821,Z3786⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3934,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1433 92),(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨⟨Z685,Z4003,Z685,Z685⟩,Z1586,Z2444,Z3408⟩,⟨⟨Z919,Z4078,Z919,Z919⟩,Z1866,Z2668,Z3652⟩,⟨⟨Z1201,Z4156,Z1201,Z1201⟩,Z2060,Z2875,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1210,Z4161,Z1210,Z1210⟩,(R u57 Z2074 57),(R Z2884 u64 64)⟩,⟨⟨Z450,Z3940,Z450,Z450⟩,(R u92 Z1438 92),(R u101 Z2311 101),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z710 7),Z4009,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1592,(R (R Z2461 u44 44) u64 64),Z3432⟩,⟨⟨Z932,Z4085,Z932,Z932⟩,(R u37 Z1873 37),(R u37 Z2716 37),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1239 57),Z2145,(R u57 Z2927 57)⟩,⟨⟨Z493,Z3958,Z493,Z493⟩,(R u30 Z1502 30),Z2351,Z3229⟩,⟨⟨Z758,Z4026,Z758,Z758⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3506⟩,⟨⟨Z989,Z4103,Z989,Z989⟩,(R u37 Z1906 37),Z2771,Z3713⟩⟩,⟨⟨⟨Z186,Z3903,Z186,Z186⟩,(R u92 Z1317 92),Z2218,(R u57 Z3011 57)⟩,⟨⟨Z546,Z3975,Z546,Z546⟩,(R u30 Z1518 30),Z2375,Z3317⟩,⟨⟨Z797,Z4044,Z797,Z797⟩,Z1750,Z2616,Z3569⟩,⟨⟨Z1105,Z4125,Z1105,Z1105⟩,(R u37 (R u7 Z1971 7) 37),Z2798,Z3761⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3923,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1422 92),Z2262,(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z620 u5 5),Z3992,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1568,Z2418,Z3351⟩,⟨⟨Z868,Z4066,Z868,Z868⟩,Z1819,Z2656,Z3615⟩,⟨⟨(R u71 Z1174 71),Z4145,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2031,Z2839,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1217,Z4167,Z1217,Z1217⟩,(R u121 Z2096 121),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z455,Z3944,Z455,Z455⟩,(R u92 Z1444 92),Z2325,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z720 7),Z4013,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1606,(R Z2482 u128 128),Z3437⟩,⟨⟨Z952,Z4089,Z952,Z952⟩,(R u37 Z1883 37),(R u101 Z2736 101),Z3666⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R u57 Z1248 57),(R Z2164 u122 122),(R u121 Z2937 121)⟩,⟨⟨Z499,Z3962,Z499,Z499⟩,(R u30 Z1506 30),Z2359,(R Z3233 u64 64)⟩,⟨⟨Z770,Z4030,Z770,Z770⟩,(R u101 (R u65 Z1703 65) 101),(R Z2563 u58 58),Z3512⟩,⟨⟨(R Z995 u28 28),Z4108,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1910 37),Z2780,Z3719⟩⟩,⟨⟨⟨Z293,Z3908,Z293,Z293⟩,Z1355,Z2222,(R u57 Z3015 57)⟩,⟨⟨Z557,Z3980,Z557,Z557⟩,(R u30 Z1525 30),Z2382,Z3322⟩,⟨⟨Z803,Z4048,Z803,Z803⟩,(R Z1761 u66 66),(R (R Z2642 u113 113) u116 116),Z3575⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z4133,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,(R u101 (R u71 Z1997 71) 101),Z2806,Z3775⟩⟩,⟨⟨⟨Z360,Z3927,Z360,Z360⟩,(R u92 Z1426 92),Z2266,(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3996,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1577,Z2430,Z3384⟩,⟨⟨Z877,Z4071,Z877,Z877⟩,(R Z1840 u44 44),Z2660,Z3619⟩,⟨⟨Z1189,Z4149,Z1189,Z1189⟩,Z2049,Z2855,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1224,Z2124,(R u57 Z2919 57)⟩,⟨⟨Z478,Z3948,Z478,Z478⟩,Z1473,Z2335,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4017,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1631 u28 28) u64 64),(R Z2486 u128 128),Z3449⟩,⟨⟨Z971,Z4093,Z971,Z971⟩,(R u101 Z1890 101),Z2758,Z3690⟩⟩,⟨⟨⟨Z155,Z3895,Z155,Z155⟩,(R u121 Z1265 121),(R Z2169 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z512,Z3966,Z512,Z512⟩,(R u30 Z1510 30),Z2367,Z3253⟩,⟨⟨Z776,Z4034,Z776,Z776⟩,Z1726,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3524⟩,⟨⟨Z1041,Z4112,Z1041,Z1041⟩,(R u101 Z1933 101),Z2788,Z3733⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3913,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1363 u28 28),Z2254,(R u121 Z3029 121)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3984,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1558,Z2389,Z3327⟩,⟨⟨Z809,Z4055,Z809,Z809⟩,Z1787,(R Z2646 u113 113),Z3589⟩,⟨⟨(R u7 Z1145 7),Z4137,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2022,Z2813,Z3782⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3931,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 Z1430 92),Z2271,(R u57 Z3111 57)⟩,⟨⟨Z680,Z4000,Z680,Z680⟩,Z1583,Z2435,Z3390⟩,⟨⟨Z882,Z4075,Z882,Z882⟩,Z1845,Z2665,Z3635⟩,⟨⟨Z1195,Z4153,Z1195,Z1195⟩,Z2056,Z2863,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1228,(R (R Z2140 u44 44) u58 58),(R u57 Z2923 57)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3954,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R Z1496 u94 94),Z2343,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4021,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1656 u94 94) u128 128),(R u57 Z2497 57),Z3486⟩,⟨⟨Z977,Z4098,Z977,Z977⟩,(R u101 Z1898 101),Z2766,Z3707⟩⟩,⟨⟨⟨Z160,Z3899,Z160,Z160⟩,Z1288,(R Z2194 u44 44),(R u57 Z3001 57)⟩,⟨⟨Z538,Z3971,Z538,Z538⟩,(R u30 Z1514 30),Z2371,(R Z3260 u128 128)⟩,⟨⟨Z782,Z4038,Z782,Z782⟩,Z1732,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3563⟩,⟨⟨Z1058,Z4118,Z1058,Z1058⟩,(R u101 Z1938 101),Z2793,Z3757⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3919,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 Z1369 92),Z2258,(R u121 Z3039 121)⟩,⟨⟨(R u92 Z588 92),Z3988,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1563,Z2404,Z3335⟩,⟨⟨(R u1 Z830 1),Z4061,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1813,Z2651,Z3604⟩,⟨⟨Z1151,Z4141,Z1151,Z1151⟩,Z2027,Z2824,Z3787⟩⟩,⟨⟨⟨Z410,Z3935,Z410,Z410⟩,(R u92 Z1434 92),Z2299,(R u121 Z3132 121)⟩,⟨⟨(R Z699 u94 94),Z4004,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1588,Z2450,Z3424⟩,⟨⟨Z921,Z4079,Z921,Z921⟩,(R Z1867 u116 116),Z2671,Z3653⟩,⟨⟨Z1202,Z4157,Z1202,Z1202⟩,Z2061,(R Z2880 u64 64),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3831,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1212,Z4162,Z1212,Z1212⟩,(R u57 Z2076 57),(R Z2885 u64 64)⟩,⟨⟨Z452,Z3941,Z452,Z452⟩,(R u92 Z1439 92),(R u101 Z2313 101),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z713 7),Z4010,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1594,Z2462,Z3433⟩,⟨⟨Z935,Z4086,Z935,Z935⟩,(R u37 Z1874 37),Z2722,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1242 57),Z2152,(R u57 Z2928 57)⟩,⟨⟨Z494,Z3959,Z494,Z494⟩,(R u30 Z1503 30),Z2354,Z3230⟩,⟨⟨Z764,Z4027,Z764,Z764⟩,(R u37 (R u1 Z1678 1) 37),Z2557,Z3508⟩,⟨⟨(R Z991 u28 28),Z4105,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 Z1907 37),Z2776,Z3715⟩⟩,⟨⟨⟨Z187,Z3904,Z187,Z187⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),Z2219,(R u57 Z3012 57)⟩,⟨⟨Z547,Z3976,Z547,Z547⟩,(R u30 Z1519 30),Z2376,Z3318⟩,⟨⟨Z798,Z4045,Z798,Z798⟩,Z1752,Z2618,Z3570⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z4128,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,(R u37 (R u7 Z1973 7) 37),Z2799,Z3762⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3924,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u92 Z1423 92),Z2263,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z621 u5 5),Z3993,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1569,Z2420,Z3352⟩,⟨⟨Z873,Z4067,Z873,Z873⟩,Z1822,Z2657,Z3616⟩,⟨⟨(R u71 Z1175 71),Z4146,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2033,Z2841,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1219,(R u121 Z2102 121),(R Z2908 u116 116)⟩,⟨⟨Z456,Z3945,Z456,Z456⟩,(R u92 Z1445 92),Z2329,Z3158⟩,⟨⟨(R u7 Z722 7),Z4014,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 Z1608 30),Z2483,Z3439⟩,⟨⟨Z961,Z4090,Z961,Z961⟩,(R u37 Z1885 37),(R u101 Z2742 101),Z3668⟩⟩,⟨⟨⟨Z152,Z3884,Z152,Z152⟩,(R u57 Z1250 57),(R Z2166 u122 122),(R u121 Z2938 121)⟩,⟨⟨Z500,Z3963,Z500,Z500⟩,(R u30 Z1507 30),Z2361,(R Z3234 u64 64)⟩,⟨⟨Z771,Z4031,Z771,Z771⟩,Z1712,(R Z2565 u58 58),Z3514⟩,⟨⟨(R Z996 u28 28),Z4109,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 Z1911 37),Z2781,Z3721⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3909,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1358,Z2250,(R u121 Z3026 121)⟩,⟨⟨(R Z567 u28 28),Z3981,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1553,Z2383,Z3323⟩,⟨⟨Z804,Z4049,Z804,Z804⟩,(R Z1763 u66 66),(R (R Z2643 u113 113) u116 116),Z3577⟩,⟨⟨(R u7 Z1135 7),Z4134,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u101 (R u71 Z1999 71) 101),Z2808,Z3776⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3928,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u92 Z1427 92),Z2267,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3997,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1580,Z2432,Z3385⟩,⟨⟨Z878,Z4072,Z878,Z878⟩,(R Z1842 u44 44),Z2661,Z3620⟩,⟨⟨Z1191,Z4150,Z1191,Z1191⟩,Z2052,Z2856,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1225,Z2126,(R u57 Z2920 57)⟩,⟨⟨Z479,Z3951,Z479,Z479⟩,Z1487,Z2340,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4018,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u92 Z1637 92),(R Z2487 u128 128),Z3467⟩,⟨⟨Z973,Z4094,Z973,Z973⟩,(R u101 Z1891 101),Z2760,Z3691⟩⟩,⟨⟨⟨Z156,Z3896,Z156,Z156⟩,(R u121 Z1268 121),Z2170,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z515,Z3967,Z515,Z515⟩,(R u30 Z1511 30),Z2368,Z3256⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,Z1727,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3540⟩,⟨⟨(R Z1046 u5 5),Z4113,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1934 101),Z2790,Z3742⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3914,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1364 u28 28),Z2255,(R u121 Z3036 121)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3985,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1559,Z2392,Z3328⟩,⟨⟨(R u1 Z814 1),Z4056,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1788,Z2648,Z3591⟩,⟨⟨(R u7 Z1146 7),Z4138,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2023,Z2815,Z3783⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3932,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1431 92),Z2272,(R u57 Z3116 57)⟩,⟨⟨Z682,Z4001,Z682,Z682⟩,Z1584,Z2437,Z3397⟩,⟨⟨Z884,Z4076,Z884,Z884⟩,Z1857,Z2666,Z3645⟩,⟨⟨Z1199,Z4154,Z1199,Z1199⟩,Z2057,Z2866,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1229,(R (R Z2141 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3955,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R Z1497 u94 94),Z2344,Z3211⟩,⟨⟨(R u71 Z748 71),Z4022,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1659,(R u57 Z2499 57),Z3500⟩,⟨⟨Z980,Z4099,Z980,Z980⟩,(R u101 Z1899 101),Z2767,Z3708⟩⟩,⟨⟨⟨Z161,Z3900,Z161,Z161⟩,(R u30 Z1293 30),(R Z2195 u44 44),(R u57 Z3002 57)⟩,⟨⟨(R Z540 u73 73),Z3972,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u30 Z1515 30),Z2372,(R Z3261 u128 128)⟩,⟨⟨Z787,Z4041,Z787,Z787⟩,Z1734,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3564⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z4120,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 Z1939 101),Z2794,Z3758⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3920,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 Z1375 92),Z2259,(R u121 Z3040 121)⟩,⟨⟨(R u92 Z591 92),Z3989,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1564,Z2409,Z3337⟩,⟨⟨Z833,Z4063,Z833,Z833⟩,Z1814,Z2653,Z3610⟩,⟨⟨(R u71 Z1165 71),Z4142,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2028,Z2829,Z3789⟩⟩,⟨⟨⟨Z440,Z3936,Z440,Z440⟩,(R u92 Z1435 92),(R u101 Z2304 101),(R u121 Z3136 121)⟩,⟨⟨(R Z701 u94 94),Z4005,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1589,(R (R Z2456 u44 44) u64 64),Z3425⟩,⟨⟨Z922,Z4080,Z922,Z922⟩,(R Z1868 u116 116),(R u37 Z2703 37),Z3654⟩,⟨⟨Z1203,Z4158,Z1203,Z1203⟩,Z2064,(R Z2881 u64 64),Z3827⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
