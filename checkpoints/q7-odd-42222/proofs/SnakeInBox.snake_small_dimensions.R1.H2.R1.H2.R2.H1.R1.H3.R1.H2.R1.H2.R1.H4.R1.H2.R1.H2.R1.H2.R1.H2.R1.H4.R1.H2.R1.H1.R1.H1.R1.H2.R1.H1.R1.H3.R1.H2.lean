import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2481672 : Store4 := (node (node (node (node (node (lf 155653) (lf 69823216705591) (lf 59380406698020) (lf 125354795368476)) (node (lf 1286297) (lf 8486466157489704943750) (lf 13503584176538450182222) (lf 15435874371)) (node (lf 12819095707) (lf 14698586323) (lf 572024230268092478) (lf 12819095707)) (node (lf 1044936279962452104) (lf 68725987057693) (lf 3342687) (lf 1044936279962452104))) (node (node (lf 13221601413) (lf 140200551866551) (lf 531485236082032678) (lf 15436415078)) (node (lf 118207768879251) (lf 1695949) (lf 549504032302579762) (lf 15435874383)) (node (lf 106113677893777) (lf 1761367) (lf 3252619) (lf 106113677893777)) (node (lf 12819226791) (lf 8265136760400524181660) (lf 1572871) (lf 12819226791))) (node (node (lf 110511187370117) (lf 811075) (lf 7449976939) (lf 12482797626)) (node (lf 10805780617) (lf 3984911095072614285324) (lf 17114783975) (lf 126458870415456)) (node (lf 1351717) (lf 119311441764553) (lf 3326235) (lf 1351717)) (node (lf 531454995955236886) (lf 140202833862871) (lf 15435874311) (lf 531454995955236886))) (node (node (lf 1433759) (lf 125907840344261) (lf 893029) (lf 15033958496)) (node (lf 414364153214640140) (lf 1712209) (lf 2072701) (lf 414364153214640140)) (node (lf 100616656707747) (lf 14832853203) (lf 3195211) (lf 100616656707747)) (node (lf 864792845495894168) (lf 9445746397715736690848) (lf 117657945423896) (lf 864792845495894168)))) (node (node (node (lf 1204357) (lf 1432213954964701214) (lf 130307766132933) (lf 12215189558)) (node (lf 1745053) (lf 44535120437257) (lf 1144045712696787118) (lf 17046683715)) (node (lf 1318945) (lf 14698569875) (lf 1153061708850118846) (lf 1318945)) (node (lf 102816082649251) (lf 105181121531399715726917660) (lf 3252619) (lf 102816082649251))) (node (node (lf 73735) (lf 140200551833759) (lf 8781695141208057757862) (lf 12886392886)) (node (lf 118209782145171) (lf 1794255) (lf 16510632146) (lf 17047347326)) (node (lf 123708011454617) (lf 531476438915366934) (lf 3350935) (lf 123708011454617)) (node (lf 3691405347) (lf 53332690034719) (lf 13422362631) (lf 3691405347))) (node (node (lf 110512261177481) (lf 1859779) (lf 16040960235) (lf 116560715481146)) (node (lf 32437539397651) (lf 13758931085) (lf 16577781943) (lf 139653278580836)) (node (lf 125905424130211) (lf 123709622493385) (lf 3309863) (lf 125905424130211)) (node (lf 1107989974287310998) (lf 1843297) (lf 17046683655) (lf 1107989974287310998))) (node (node (lf 10805715081) (lf 125908377247941) (lf 68726792429645) (lf 17047224446)) (node (lf 990879889489084556) (lf 12396644407632502292552) (lf 68726725247036) (lf 990879889489084556)) (node (lf 127005875298467) (lf 1810525) (lf 3342667) (lf 127005875298467)) (node (lf 105015911211163) (lf 7181475939) (lf 139648178307096) (lf 105015911211163)))) (node (node (node (lf 1335443) (lf 140200686117051) (lf 1062975421309026468) (lf 1597608)) (node (lf 30238247673875) (lf 119311039013063) (lf 974931) (lf 125357748158536)) (node (lf 53328528777241) (lf 6174711890) (lf 141304359002337) (lf 53328528777241)) (node (lf 499749) (lf 139103053766869) (lf 10201653272) (lf 499749))) (node (node (lf 1122439) (lf 106115624272032) (lf 128108608659657) (lf 13893025846)) (node (lf 7896026202252887867526) (lf 1925339) (lf 974935) (lf 126458065109076)) (node (lf 2617548835) (lf 122609976533143) (lf 3162383) (lf 2617548835)) (node (lf 1507492) (lf 69825364451415) (lf 14227767303) (lf 1507492))) (node (node (lf 1946263557) (lf 55531042054213) (lf 16040943787) (lf 139650460008506)) (node (lf 120409073885339) (lf 663631) (lf 8389615723) (lf 120409073885339)) (node (lf 125905424130181) (lf 1008925627905638552) (lf 3326271) (lf 125905424130181)) (node (lf 12416639129) (lf 53332622835744) (lf 100065759117336) (lf 12416639129))) (node (node (lf 1812127763) (lf 1630279) (lf 139104127639781) (lf 14227767363)) (node (lf 2080595991) (lf 1728595) (lf 16980476124) (lf 2080595991)) (node (lf 8486322024707295297670) (lf 68725718605909) (lf 3342673) (lf 8486322024707295297670)) (node (lf 104466155389082) (lf 15772459235) (lf 12886179868) (lf 104466155389082)))) (node (node (node (lf 1089541) (lf 140200686117039) (lf 61029808136231) (lf 14228455508)) (node (lf 47832446984211) (lf 7969930299079227113608) (lf 1007667) (lf 14362992726)) (node (lf 123705863954589) (lf 14832836821) (lf 141304291885280) (lf 123705863954589)) (node (lf 486421747923714060) (lf 139103322218653) (lf 1376391) (lf 486421747923714060))) (node (node (lf 1122313) (lf 140750441873568) (lf 128108541542600) (lf 126456051843126)) (node (lf 2147688470) (lf 6241787981) (lf 8523800631) (lf 126458199326806)) (node (lf 15235063971) (lf 9076770979996205891734) (lf 3293455) (lf 15235063971)) (node (lf 34638307581975) (lf 105785658223678075989245982) (lf 15033171975) (lf 34638307581975))) (node (node (lf 1187975) (lf 55531042021381) (lf 893035) (lf 1572943)) (node (lf 1286173) (lf 1712335) (lf 8523833435) (lf 1286173)) (node (lf 56628540137507) (lf 8255168603) (lf 3227973) (lf 56628540137507)) (node (lf 12953526441) (lf 123709890961569) (lf 13087473688) (lf 12953526441))) (node (node (lf 10403111059) (lf 98531217821735768159698950) (lf 1957999) (lf 15033172035)) (node (lf 6375858207) (lf 6107619411) (lf 69826438225983) (lf 6375858207)) (node (lf 1044936279962468516) (lf 68725987057749) (lf 3244383) (lf 1044936279962468516)) (node (lf 8389107741) (lf 15772442787) (lf 13892812828) (lf 8389107741))))) (node (node (node (node (lf 286725) (lf 69823216705567) (lf 55531914428452) (lf 126454307012636)) (node (lf 1253509) (lf 1646665) (lf 140203773485287) (lf 15436636262)) (node (lf 14966579355) (lf 14295916691) (lf 572022031244836926) (lf 14966579355)) (node (lf 3959775267) (lf 68725718556749) (lf 3211631) (lf 3959775267))) (node (node (lf 1351813) (lf 140200551866543) (lf 131407143526567) (lf 16912810108)) (node (lf 100615985504407) (lf 1679555) (lf 2023651) (lf 15436734566)) (node (lf 123705863938193) (lf 47834326425623) (lf 3285391) (lf 123705863938193)) (node (lf 16040452263) (lf 1826911) (lf 1572999) (lf 16040452263))) (node (node (lf 110512261111941) (lf 1614019) (lf 7315742763) (lf 13087752250)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 17114783959) (lf 139653010145376)) (node (lf 6778298403) (lf 123709622509769) (lf 3178785) (lf 6778298403)) (node (lf 531458844581478422) (lf 140202833862815) (lf 15436144742) (lf 531458844581478422))) (node (node (lf 1695903) (lf 125908377215173) (lf 8389501005) (lf 15302393956)) (node (lf 10537361549) (lf 53331750395977) (lf 68727664902236) (lf 10537361549)) (node (lf 127004935774371) (lf 14832853147) (lf 3244363) (lf 127004935774371)) (node (lf 1531963) (lf 9445746396616225063072) (lf 125354526933016) (lf 1531963)))) (node (node (node (lf 1597573) (lf 106115691405495) (lf 1062977070778040516) (lf 12483625018)) (node (lf 1745029) (lf 43985364631620) (lf 7382859856) (lf 17047249022)) (node (lf 18144022470681) (lf 8043744303020015894674) (lf 1153061708849987774) (lf 18144022470681)) (node (lf 129205167022243) (lf 123709890978005) (lf 3187075) (lf 129205167022243))) (node (node (lf 188423) (lf 9371810785588483047582) (lf 9076843046387410583718) (lf 12214362166)) (node (lf 118209782210711) (lf 1925327) (lf 2023543) (lf 117661971955796)) (node (lf 123708011454609) (lf 531472590289027094) (lf 3178761) (lf 123708011454609)) (node (lf 3691405331) (lf 69825498701911) (lf 13422878792) (lf 3691405331))) (node (node (lf 110512261243017) (lf 1613893) (lf 15906726115) (lf 117660227125306)) (node (lf 50031738724379) (lf 15906611405) (lf 16577650871) (lf 138553901154406)) (node (lf 15369281699) (lf 123709622493337) (lf 3326247) (lf 15369281699)) (node (lf 1107986675685179542) (lf 53332690051105) (lf 17046757502) (lf 1107986675685179542))) (node (node (lf 14026940553) (lf 125908377182341) (lf 8389501029) (lf 13422362691)) (node (lf 2214846487) (lf 123709085556937) (lf 140754468831452) (lf 2214846487)) (node (lf 127005875364007) (lf 53332555817045) (lf 3211601) (lf 127005875364007)) (node (lf 12752216234) (lf 6778806307) (lf 11275567132) (lf 12752216234)))) (node (node (node (lf 1597587) (lf 106115691372719) (lf 1892455) (lf 13423149128)) (node (lf 30238650343447) (lf 119310502109321) (lf 974899) (lf 138551887888456)) (node (lf 1297054836638056472) (lf 5704925252) (lf 141304359002305) (lf 1297054836638056472)) (node (lf 303117) (lf 139103053766813) (lf 10469212167) (lf 303117))) (node (node (lf 1237127) (lf 140750441922744) (lf 128108608659625) (lf 116560447045686)) (node (lf 7896026205551422750854) (lf 1053962173398220994) (lf 974903) (lf 138552693194836)) (node (lf 2886000675) (lf 9076798002144061571270) (lf 3211535) (lf 2886000675)) (node (lf 1499191) (lf 69825364418591) (lf 14228185172) (lf 1499191))) (node (node (lf 5167620109) (lf 46734143692805) (lf 1941613) (lf 1572931)) (node (lf 120409073868947) (lf 647239) (lf 8389615707) (lf 120409073868947)) (node (lf 15369281669) (lf 977398781112287384) (lf 3350935) (lf 15369281669)) (node (lf 106115288719529) (lf 53332488618016) (lf 102264782405656) (lf 106115288719529))) (node (node (lf 1237139) (lf 56630687899719) (lf 139104127590605) (lf 14228676692)) (node (lf 6375596059) (lf 5839167571) (lf 140754468831452) (lf 6375596059)) (node (lf 92919941079177) (lf 51133398294557) (lf 3277139) (lf 92919941079177)) (node (lf 4094124061) (lf 15369789603) (lf 10469531676) (lf 4094124061)))) (node (node (node (lf 4630585349) (lf 140200686117023) (lf 531485236082262086) (lf 14362673238)) (node (lf 47832447049751) (lf 8560226109437932765320) (lf 811091) (lf 15033172047)) (node (lf 106113677910169) (lf 14564368581) (lf 141304291655872) (lf 106113677910169)) (node (lf 11745452199) (lf 139103053717709) (lf 12214255623) (lf 11745452199))) (node (node (lf 40133852209157) (lf 565315) (lf 128108541313192) (lf 138550679928886)) (node (lf 1677901832) (lf 6241755205) (lf 7986798679) (lf 138552827412566)) (node (lf 11476983971) (lf 9076798002144061472918) (lf 3326223) (lf 11476983971)) (node (lf 279253416822489110) (lf 123710025195735) (lf 15033491552) (lf 279253416822489110))) (node (node (lf 1433745) (lf 97926090784102505085681668) (lf 68726792478821) (lf 1695936)) (node (lf 33537319477275) (lf 1695943) (lf 8523833403) (lf 33537319477275)) (node (lf 1324087979878400006) (lf 6376087579) (lf 3211591) (lf 1324087979878400006)) (node (lf 12953526425) (lf 8302034753247350751392) (lf 109961363914776) (lf 12953526425))) (node (node (lf 1253523) (lf 127008023060679) (lf 7449960551) (lf 15033983072)) (node (lf 3468267126628559306774) (lf 5839151123) (lf 572024230805094494) (lf 3468267126628559306774)) (node (lf 1044928033423917192) (lf 53332555767837) (lf 3277151) (lf 1044928033423917192)) (node (lf 1423205656064114716) (lf 8634112179769926238370) (lf 116558702215196) (lf 1423205656064114716))))) (node (node (node (node (lf 9518817198302440767492) (lf 69823216672799) (lf 59380406452260) (lf 138548935098396)) (node (lf 1745049) (lf 44535120453701) (lf 140203773452463) (lf 16912449603)) (node (lf 12819095703) (lf 14698602707) (lf 141304358887615) (lf 12819095703)) (node (lf 7181000739) (lf 68725718556701) (lf 3285391) (lf 7181000739))) (node (node (lf 1613957) (lf 140200551866527) (lf 9076870068535266394310) (lf 17047027838)) (node (lf 118208171548823) (lf 1794253) (lf 2023635) (lf 16912449615)) (node (lf 123708011454621) (lf 52232641372183) (lf 3293443) (lf 123708011454621)) (node (lf 16040583343) (lf 53332690034775) (lf 1105987) (lf 16040583343))) (node (node (lf 92919001391241) (lf 1630403) (lf 7449960547) (lf 109963645616186)) (node (lf 17044376608787) (lf 14027432077) (lf 17114783927) (lf 126459138850916)) (node (lf 6778298373) (lf 123709622509721) (lf 3211559) (lf 6778298373)) (node (lf 855785096552431766) (lf 8265145767599913156766) (lf 16912449543) (lf 855785096552431766))) (node (node (lf 1695919) (lf 117111478853765) (lf 1024109) (lf 15436611686)) (node (lf 14832345243) (lf 6510223437) (lf 68727664902204) (lf 14832345243)) (node (lf 100617059377319) (lf 14967070875) (lf 3260747) (lf 100617059377319)) (node (lf 4501284810151336230954) (lf 1859683) (lf 126454038577176) (lf 4501284810151336230954)))) (node (node (node (lf 1204359) (lf 106115691405487) (lf 1062977070778040484) (lf 1573032)) (node (lf 954848893111255172) (lf 43985364631560) (lf 1007735) (lf 116561655005256)) (node (lf 53328528793629) (lf 1744981) (lf 1153061708313116862) (lf 53328528793629)) (node (lf 128654538793122) (lf 139103322218715) (lf 3219847) (lf 128654538793122))) (node (node (lf 319495) (lf 9371806279240076607646) (lf 9076870068535266164902) (lf 13087719478)) (node (lf 6715326495144419672198) (lf 1794243) (lf 1040503) (lf 123159530176596)) (node (lf 8264866511433774596240) (lf 531476438915268630) (lf 3211529) (lf 8264866511433774596240)) (node (lf 3959840803) (lf 53332690001951) (lf 1105999) (lf 3959840803))) (node (node (lf 6198790635083801870468) (lf 46734412161093) (lf 15906726059) (lf 125356808634426)) (node (lf 10404368998033204142098) (lf 14832738445) (lf 1144050110474928310) (lf 139653412798566)) (node (lf 11342749829) (lf 119311307448473) (lf 3195197) (lf 11342749829)) (node (lf 12953526455) (lf 53332622934096) (lf 85772107743256) (lf 12953526455))) (node (node (lf 936836693155217544) (lf 7822338331541218279556) (lf 7315693645) (lf 13423370312)) (node (lf 4228128799) (lf 123709085524113) (lf 17181941996) (lf 4228128799)) (node (lf 8486285992611741450374) (lf 68725987057755) (lf 3244369) (lf 8486285992611741450374)) (node (lf 12752216218) (lf 7181492323) (lf 100066027552796) (lf 12752216218)))) (node (node (node (lf 1597603) (lf 106115691372703) (lf 61029808365639) (lf 1376335)) (node (lf 47830836387863) (lf 128107668971721) (lf 1007715) (lf 139651399532616)) (node (lf 1297089471455674396) (lf 6174711876) (lf 141304358772929) (lf 1297089471455674396)) (node (lf 892989) (lf 139103322218709) (lf 10470088732) (lf 892989))) (node (node (lf 1368199) (lf 1153027620231119008) (lf 128108608430249) (lf 117659958689846)) (node (lf 1253401) (lf 1679437) (lf 8523800679) (lf 139652204838996)) (node (lf 11208532131) (lf 8191327264458147414166) (lf 3244303) (lf 11208532131)) (node (lf 34638307680295) (lf 105784551419033653416149022) (lf 14362001415) (lf 34638307680295))) (node (node (lf 112160656171140) (lf 55530236715013) (lf 7315742821) (lf 1597632)) (node (lf 981871590655615122) (lf 778319) (lf 8389615675) (lf 981871590655615122)) (node (lf 1026913085091496068) (lf 1008925627771322520) (lf 3178821) (lf 1026913085091496068)) (node (lf 106115288719513) (lf 123710025212113) (lf 12886147096) (lf 106115288719513))) (node (node (lf 1269907) (lf 98530627489893313900199942) (lf 130307833233612) (lf 14362001475)) (node (lf 4228112407) (lf 6107603027) (lf 2089087) (lf 4228112407)) (node (lf 128105521160359) (lf 68725718605853) (lf 3277149) (lf 128105521160359)) (node (lf 8389107771) (lf 15772475619) (lf 13087506460) (lf 8389107771)))) (node (node (node (lf 4630814725) (lf 105015911309487) (lf 531485236082262054) (lf 15033761888)) (node (lf 84023517546408279781031942) (lf 8560262138234951729288) (lf 811059) (lf 15034081376)) (node (lf 123708011454623) (lf 14832804037) (lf 3195139) (lf 123708011454623)) (node (lf 12819226795) (lf 139103053717661) (lf 12214919222) (lf 12819226795))) (node (node (lf 1188963496369373188) (lf 581699) (lf 128108407095464) (lf 139650191573046)) (node (lf 17593863946248) (lf 7315628109) (lf 7986798647) (lf 139652339056726)) (node (lf 15235113123) (lf 9076798001593970114710) (lf 3227927) (lf 15235113123)) (node (lf 531458844581576742) (lf 140202833862875) (lf 15301640199) (lf 531458844581576742))) (node (node (lf 1302663) (lf 97926681079912863791333380) (lf 8389501029) (lf 14228652116)) (node (lf 270233571774644236) (lf 1827023) (lf 8255266875) (lf 270233571774644236)) (node (lf 1324114368157466630) (lf 4501428942933745877018) (lf 3227975) (lf 1324114368157466630)) (node (lf 12416524441) (lf 9445746397716005191840) (lf 13892780056) (lf 12416524441))) (node (node (lf 1286291) (lf 7896134315035445444742) (lf 8523735147) (lf 15301640259)) (node (lf 12819112095) (lf 102157552558725185994768402) (lf 572024230805094462) (lf 12819112095)) (node (lf 8560118005452542083208) (lf 68725987057741) (lf 3293535) (lf 8560118005452542083208)) (node (lf 1564735) (lf 1876069) (lf 117658213859356) (lf 1564735))))) (node (node (node (node (lf 1106053) (lf 1432179320012849182) (lf 130307497681093) (lf 139648446742556)) (node (lf 1286277) (lf 40136939708425) (lf 1076488969238724782) (lf 16913031292)) (node (lf 14966579351) (lf 14430134419) (lf 1153061708850118878) (lf 14966579351)) (node (lf 7181131819) (lf 68725718491165) (lf 3309935) (lf 7181131819))) (node (node (lf 1105927) (lf 140200551833775) (lf 9076870068535266394278) (lf 102266795671606)) (node (lf 118209782161559) (lf 1925325) (lf 1859795) (lf 16913129596)) (node (lf 106113677861009) (lf 531476438915366982) (lf 3326211) (lf 106113677861009)) (node (lf 3959873587) (lf 69825498701915) (lf 1597575) (lf 3959873587))) (node (node (lf 110511187435657) (lf 1728707) (lf 4501501009324950700074) (lf 13893058618)) (node (lf 32437673631771) (lf 15906480325) (lf 16577781975) (lf 138553766936676)) (node (lf 11342749859) (lf 119311441666201) (lf 3227943) (lf 11342749859)) (node (lf 1107989974287311014) (lf 9371954918371161129118) (lf 16912539772) (lf 1107989974287311014))) (node (node (lf 927837191354318982) (lf 125907571875973) (lf 893005) (lf 16913006716)) (node (lf 14832378013) (lf 6510223433) (lf 68727664771132) (lf 14832378013)) (node (lf 127005875314855) (lf 999920078253867162) (lf 3293515) (lf 127005875314855)) (node (lf 4501284810151336230938) (lf 6913040483) (lf 138548666662936) (lf 4501284810151336230938)))) (node (node (node (lf 1335431) (lf 106115691405471) (lf 1044961022799544484) (lf 1376323)) (node (lf 1237015) (lf 43985364615176) (lf 974947) (lf 117661166649416)) (node (lf 53328528793625) (lf 50583239802948) (lf 1148553160883421374) (lf 53328528793625)) (node (lf 2885984269) (lf 123709890977949) (lf 10200743943) (lf 2885984269))) (node (node (lf 581639) (lf 141300197744825) (lf 9076870067985174806694) (lf 109963377180726)) (node (lf 7895918115861830975622) (lf 1925315) (lf 974951) (lf 125358553464916)) (node (lf 1335331) (lf 122610110881943) (lf 3227913) (lf 1335331)) (node (lf 3959840787) (lf 69825498701855) (lf 1695879) (lf 3959840787))) (node (node (lf 1155085) (lf 55530505183301) (lf 16040943843) (lf 126456320278586)) (node (lf 102815008792731) (lf 15906480269) (lf 8523849851) (lf 139654889193596)) (node (lf 15369314469) (lf 123709622395033) (lf 3277119) (lf 15369314469)) (node (lf 12416639145) (lf 53332622934048) (lf 11275534360) (lf 12416639145))) (node (node (lf 1204243) (lf 8412670172895966150788) (lf 8389501005) (lf 1695939)) (node (lf 6375612447) (lf 941365585509941392) (lf 17181941980) (lf 6375612447)) (node (lf 8486322024707362447494) (lf 53332555816989) (lf 3293521) (lf 8486322024707362447494)) (node (lf 12550750362) (lf 15504023779) (lf 102265050841116) (lf 12550750362)))) (node (node (node (lf 873787397950718084) (lf 140200686117047) (lf 56631493189671) (lf 1695912)) (node (lf 47832447000599) (lf 8560262142083443769540) (lf 1007699) (lf 14228774996)) (node (lf 106113677910173) (lf 14295916741) (lf 141304224555201) (lf 106113677910173)) (node (lf 4093943821) (lf 139103322218701) (lf 1376263) (lf 4093943821))) (node (node (lf 1630343) (lf 140750441922720) (lf 128108474212521) (lf 125356540198966)) (node (lf 18143619768329) (lf 5436448837) (lf 8523800663) (lf 125358687682646)) (node (lf 11476967587) (lf 9076798002144061571222) (lf 3260687) (lf 11476967587)) (node (lf 34638307680279) (lf 105785658228184424664121374) (lf 14362402902) (lf 34638307680279))) (node (node (lf 148439304486918) (lf 55531042086981) (lf 8389501035) (lf 13423345736)) (node (lf 981886983952621714) (lf 909391) (lf 8523833451) (lf 981886983952621714)) (node (lf 1368103) (lf 6376104027) (lf 3195205) (lf 1368103)) (node (lf 101717107875993) (lf 141302345490641) (lf 10201096216) (lf 101717107875993))) (node (node (lf 1728659) (lf 98531217785703672605851654) (lf 138554371817676) (lf 14362894422)) (node (lf 6375596055) (lf 5704933395) (lf 69827243663423) (lf 6375596055)) (node (lf 828755251310133384) (lf 53332555767885) (lf 3211615) (lf 828755251310133384)) (node (lf 68723570860061) (lf 15504007331) (lf 109961632350236) (lf 68723570860061)))) (node (node (node (lf 1122437) (lf 105015911309471) (lf 531481387455791142) (lf 15302197348)) (node (lf 100615582834835) (lf 12175328519692063703106) (lf 679987) (lf 15302516836)) (node (lf 106113677893785) (lf 990910679573217476) (lf 3227907) (lf 106113677893785)) (node (lf 16040452267) (lf 139103053652125) (lf 12483354682) (lf 16040452267))) (node (node (lf 1188989884648439812) (lf 680003) (lf 1925227) (lf 12886425658)) (node (lf 2147688456) (lf 6241755149) (lf 7986667575) (lf 125359358771296)) (node (lf 1017906985415508131) (lf 123709622509781) (lf 3277079) (lf 1017906985415508131)) (node (lf 531458844581576726) (lf 123710025195679) (lf 15301927012) (lf 531458844581576726))) (node (node (lf 1433735) (lf 117111747322053) (lf 7315693645) (lf 14362869846)) (node (lf 414364153214640154) (lf 1958095) (lf 8255135803) (lf 414364153214640154)) (node (lf 96218610196643) (lf 14967087323) (lf 3342663) (lf 96218610196643)) (node (lf 106115288604825) (lf 9445746397716005126304) (lf 116558433779736) (lf 106115288604825))) (node (node (lf 1745043) (lf 8486430125394151096454) (lf 8523735143) (lf 15302418532)) (node (lf 10671579287) (lf 14430150867) (lf 572024230804963390) (lf 10671579287)) (node (lf 1044936279962468488) (lf 53332555702301) (lf 3318163) (lf 1044936279962468488)) (node (lf 34638576148511) (lf 59380406698052) (lf 123155772080156) (lf 34638576148511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ec0418147002d 0x98c18f46d18362 0xb941bf83d28da7 0xca424f81be8dab) (w 0x1b6604b832a8daf 0x634157c2af002d 0x16242b146db826e 0x1b76002829f0a3e)) (q (w 0x147a36fc3050679 0x14ca28fc0050a42 0x1402b851d0b1a 0x1b8606480c70a43) (w 0x14607080df00a2 0x55206fc13907f5 0x1b9600486e38022 0xc4a184c3090951))) (q (q (w 0x4ac03346e78496 0xe041e7411d823a 0x15c294853a8dd3 0x70229dc55f0a53) (w 0x1bae25e841d093a 0xfc298858b0a55 0xe1427346ed80ae 0x1bc617f83328ddf)) (q (w 0x13ea379c10106cd 0x1e405646f58746 0x10cc21346f781fe 0xbfc19c46f987de) (w 0x72c08280ae8df7 0x16342b046fd838e 0x1bfe02b829f0a66 0x352380c20109fd)))) (q (q (q (w 0x77430647038206 0x1444330470583b6 0x190c2cf80168a23 0x16cc34b80668c87) (w 0x1c2633980168e0f 0x10aa385c37b0629 0xbcc189470d84f6 0x1c460a781b08e1f)) (q (w 0x6c2389c21103d9 0x7743684715828e 0x1c5e10981c48da3 0x1c5a07ec0fd00cd) (w 0x83c033471782ca 0x90c122829c8e33 0x57c0bb471b802e 0x1c7e0b081ca8e3b))) (q (q (w 0x6c2390c263081d 0x11ac272472383b2 0xce2393c4cf0e4b 0x5f2394c27b098e) (w 0xda4275472b82ce 0x86c033472d88a6 0x16cc368472f8432 0x11ac27446738ce6)) (q (w 0x1cce1d584fe8e63 0x142a38cc20d0e31 0x19a39ac3c10986 0x1b4239bc223044a) (w 0xa7a368c6550b46 0xfcc20645618ac2 0x1cee13d833c8e73 0x72239ec51309d9))))) (q (q (q (q (w 0x11fc245473f8996 0x1d0e131840a8e83 0x1d1625c8201037d 0x1d1e249849909fd) (w 0x14023a4c4db03c9 0xca2246c503091a 0xd941e3450185e6 0x11141ff45038206)) (q (w 0x133c272474b8882 0xa0421a827c8e9b 0x1d461f384008e9f 0xa723a9c39509dd) (w 0x19a020c04104ca 0x9ac20740a38146 0x10c4207426582a2 0x153a3aac3ef04c6))) (q (q (w 0x6c22a7c5370b0a 0xd8c06a475783b6 0x82c0f6475980ea 0xac01681c08eb7) (w 0x9ec218842a8ebb 0x72a3afc3ef098e 0x12542004761814e 0x99e133840e8ec7)) (q (w 0x148e14f85230ac9 0x10322b2c161038d 0x12bc36647658866 0x1da605381c88ecf) (w 0x1c3a3b5c2510629 0x126c189476d84a2 0x118420044038806 0xdec3b5476f87ce)))) (q (q (q (w 0x1dce12884048ee3 0xffa3bac3cb0171 0x158c14f477787ce 0x1de6259863c8ac7) (w 0xf4a3bdc0a90395 0xb24208477d85ce 0x1e060a787228eff 0x2323c1c2f30621)) (q (w 0x71a371c0230dc6 0x55c0de478582ce 0x1e260e781b08f0f 0x15a3c5c3e70835) (w 0x25c05c45338a66 0x4441e9478d8222 0x25c25f81be8f1f 0x5860b086fc8f23))) (q (q (w 0x1dda3c9c3a30679 0x244290477784a2 0x125c18845218126 0x1e5e1bc83108f2b) (w 0x10ba3ccc04b0539 0x68407e479b894e 0xc7a07ec1cb0392 0x114c27841a1894a)) (q (w 0x7c60c681f08f3b 0x139a2b4c569053d 0x1e8626a879f8702 0xce419d8305078d) (w 0x1c5e0e987168f47 0x2ea297c5890a5d 0x16242ac47a5812e 0x1e9e26784fe8ab3)))))) (q (q (q (q (q (w 0xe9617c83a5064d 0x6323d4c04902fd 0x132c25447ab88a2 0x167e2cf80668f5b) (w 0xcaa3d7c4cf09cd 0x125c18747b185e6 0x1b23dac4e70f67 0x29c06147b7808a)) (q (w 0x85410980668f73 0x1eee0c581ee842b 0x1d9a37ac4790de9 0x11e427e4767895a) (w 0x9ba3dfc1fd0f7b 0x1c64328426f8486 0x1f060fe87a70b96 0x1de23e1c36303d9))) (q (q (w 0x161429b4779895a 0x153e2a780568a6f 0x129419d45858412 0xb641f04335866a) (w 0x162c2a1433b85ba 0x15c08985438a62 0xfbc263842e8227 0x16dc1d183348f8b)) (q (w 0xf3414283268f8f 0x150e2a180568f93 0x1f2e1d983b10dfd 0x7b23e6c2110a19) (w 0x11340f547cf81aa 0x1f4e26784e28fa3 0x142a2cfc6470b3d 0x2ac0e447d586be)))) (q (q (q (w 0x2a40e440ab8996 0x1f661f9813e8faf 0x123edc37909c5 0x25c0e0451d8a3a) (w 0x81e2a782068fbb 0x15a2a7c4c50a1d 0x9ec3cc45378a6e 0xbcc04b83288f33)) (q (w 0x131c13d84248fbf 0x1f8e1f3841c8fc3 0xcc37b47e588fe 0x140e16e85028def) (w 0x1eaa072c0e50eb1 0xcc0584759833e 0x9fe122827e8163 0xa0213ec24504f9))) (q (q (w 0xb741e24281848a 0xfee12483fa878b 0x122206fc24901bd 0x91c185448985be) (w 0xf1e16e83c68617 0x121a0b8c03502e1 0xd40b6448785be 0x5be01a816e82db)) (q (w 0x2ca056c0330159 0xcc05740b38066 0xbbe16c82ee815f 0x9b2026c0310099) (w 0xac04e426d8486 0xba616882e8813b 0x9da13ac02f04e9 0xbc13c4277805e))))) (q (q (q (q (w 0xf6014803c84f3 0x96a01fc029007d 0xb541db425b8476 0xed616a83b4876f) (w 0x12021dcc2d50771 0x8ec12e448185ae 0xbf611f82fc84bb 0x56a0aec02d02b9)) (q (w 0x69c3a2415b805a 0x1d3e122874e8e8b 0x1bb2020c34d0081 0xac29046ed8052) (w 0x1460f980508a43 0x141628284490911 0x12293c5270009 0x14d402b40058a4a))) (q (q (w 0x14c629880568a4b 0xa7a02bc53900ad 0x15cc17e429f8ace 0x14c62c5853085fb) (w 0x155a29ac58d0a99 0x163428e45398b1a 0x15362c685608a3b 0x14f22abc5890ab9)) (q (w 0x16242a3453d8b12 0x15762bf857c8a8f 0x122b0c57f0add 0x15fc02b40058afe) (w 0xa7e2bf829e80af 0x152a2a0c5530a81 0x154c2a8454b8aa6 0x149e2a985268aa3)))) (q (q (q (w 0x5a124c249002d 0xa8c00b42438486 0x91e12380168547 0x5a122c245002d) (w 0x19bc00b42ad855a 0x159e33680168aa7 0x5a2b7c611002d 0x19fc00b45738d16)) (q (w 0x15fe2fa80168afb 0x5a2c4c683002d 0x195400b458b8cee 0x17d631680168b1b) (w 0x5a2ecc5d9002d 0x19ec00b46118d0e 0x4e00982b2802f 0xaca005c00b0565))) (q (q (w 0x169c1594015802a 0x9d611e82748567 0x9e213bc23d04ed 0xb4c13a4279847a) (w 0x9de169827684eb 0x154a13cc2d304f1 0xb6c13f45538b5e 0x9f616d827c84ff)) (q (w 0x1412140c2db0501 0xdc1224505834a 0xace2d782b2848b 0x159a2d3c2db0e9d) (w 0x16642b745678b56 0x15ce2e585728adf 0x15fa2bec5bf0af9 0x170c2c4457f8b2a))))))) (q (q (q (q (q (q (w 0x162e2db858a8b13 0x16322cac5b30e11 0x16742fa458d8b46 0x16462c885d88b5f) (w 0x5a2d9c5c70c21 0x12fc3ef40178b76 0x176606982ac8b77 0x10a621484a30859)) (q (w 0xdd41c384d10ac5 0x12821bac4e909ca 0xbf429385f587d6 0xe9c1d585690a46) (w 0x17662ec81ec8c23 0xcd419b84c704fd 0x195625c81bc8c5b 0x103c20682c704d9))) (q (q (w 0xb4c29d82788cdb 0x19be2bd83b48a77 0x190e00a80130c85 0x9ec21284a70665) (w 0x19ee0a081b08cef 0x1dca33fc2e50dfd 0x2c2c6468388c2 0xc42343c0150026)) (q (w 0x1e6c19e468b85ee 0xe9c1d786fe8e13 0x190e00586428e9f 0x9da3cdc3e7083d) (w 0x1f7e29287ab8aae 0x1f9e25a847f09f9 0xa2a399c4b70e65 0xb8c3a747e984e2)))) (q (q (q (w 0xdac1bb85688fd7 0x10ac0d184888fdb 0x136c3f347ef884a 0x1fce26d87328fe3) (w 0x2ba3fac37b0621 0x72c08287f780e6 0x11242434105838e 0xac01480ba8ff3)) (q (w 0x1ff617987f48ff7 0xc42343c65b0d0d 0x1ff435c47ff86e6 0x11c427846b98d82) (w 0x984218840a9003 0x200e10184fe8817 0x201617a836b0621 0x201e22a83e90801))) (q (q (w 0x158617485610a91 0x202623f84b509f5 0x15ba405c1fd0461 0x203600580150026) (w 0x109a22fc45f0ac5 0x185c406480f88f2 0x100c12b854c901b 0xebc4014811900e)) (q (w 0x904250480389b6 0xb5427d4813847e 0x150c08a481585ae 0x3b407784fe822b) (w 0xbd41ab83108a87 0x8fc11d8312902f 0x206e0fe87e69033 0xd7240ec8170769))))) (q (q (q (q (w 0xbd40658373102e 0xc96192841a86e7 0xf2c2a6844509f5 0x205418884a106ee) (w 0x15121e5c8051032 0x15d41c444458a3a 0xaec18943898a46 0x92425445758622)) (q (w 0xadc18a4815848e 0x1444334481f8572 0x144c28b86c28a23 0xac01480bc8d87) (w 0x204c0d3862a9043 0x1f404385909047 0xe262ba8388904b 0x6c2413c0f50171))) (q (q (w 0x20ae0a08829839a 0x1402416c2050a65 0xe8c27f482f8962 0x73410b81c69063) (w 0x160c2404833898a 0x7fe0ff81be8b07 0xf7a41ac3f30821 0x73411a48378782)) (q (w 0x1c3c04e4839842e 0x1bb429e80010036 0x11ec20d40018a4a 0x6f43f8815c8a7b) (w 0x400181a70402 0x151c05f80b90dda 0x187a000c4ad0a4a 0x5042b788110296)))) (q (q (q (w 0x7340d8807d010e 0x1cea41dc60f0c2a 0x18841d1873b898e 0x13fc047861b05e2) (w 0x1d1404b83cb0fe2 0x20ec30481a70402 0x14cc00081110bd6 0x200c26d85970c2a)) (q (w 0x63098805095a 0x20ec27e82010c11 0xdec3a785eb08fa 0x183c3be83d106ee) (w 0x185429982e709b6 0xf2e25688030b2e 0x1fc405b853b0519 0x18241008745012e))) (q (q (w 0xf2c08885eb1076 0x200c2cb86150a66 0x201400082e7095a 0x145c312861d0c1a) (w 0x173c311860d0a26 0x13bc31140018c32 0x1bfa000c60b0002 0x139205bc7fb1032)) (q (w 0xb5c24543cb88ca 0x1d742cd461585a2 0x8fc11d830e8ebb 0xb4416a83cc9077) (w 0x20fe23184e2907b 0x21c00b48418706 0x79a2ffc5ff00fa 0x7d41e5484381e2)))))) (q (q (q (q (q (w 0x13f2423c4d5108b 0x24c05e484988fa 0x80427e484b821e 0xfdc0b48426909b) (w 0x1e54271484f8992 0x150c04980b890a3 0x13540fa84e490a7 0x158c1f5851e90ab)) (q (w 0x69c04981fe90af 0x21661f483fe83ff 0x1bbe26a81f70ddd 0x6be0d782f70941) (w 0x16522fac1ad0be9 0xf3a42dc08700fa 0x1622075c0eb01ee 0xf7242ec60300fa))) (q (q (w 0x1fca42fc3df052a 0x145441b47f38402 0x17dc0438566906f 0x17b404385ae90c3) (w 0x180c043885c90c7 0x3342a0856890bb 0x1c40f281e70886 0x126c187407183ce)) (q (w 0x93437f40cd87fe 0x13ea126c315100a 0x14b2221c4b70756 0x147229cc25b0a72) (w 0x4fa2a0c1a90356 0x5ac05148658316 0x75410a81c70392 0x219e24c84fc8147)))) (q (q (q (w 0x21a613a85570ac5 0x632435c0230119 0x18b2436c19b0276 0x10aa437c08f0746) (w 0x44405c487187de 0x21d60e7816090e7 0x110a43bc1210471 0x8642434879892e)) (q (w 0x21f61c884ee90f7 0x25c3c8849f0651 0x220626c84fa90ff 0x106a441c3f50951) (w 0x93c14548858936 0x222626c86fe910f 0x1f9c24684d70e9d 0xbfc18f488b88fe))) (q (q (w 0x115622a845e911b 0x222222fc2f3064d 0x125420d488989ae 0x1cc056488f8fce) (w 0x224619c8333020e 0xffa449c2e707a1 0x125427148958496 0x12d423f878a912f)) (q (w 0x2266139828c8f17 0x1d02210c1570841 0x8c0be489b85ce 0x11f437f401f803e) (w 0x115c26884e482fb 0x227644b83fe88af 0x139a44fc49507fd 0x1ec2450c36d09a6))))) (q (q (q (q (w 0x228e25e809704e6 0xc3a452c49f0655 0x127c0e048a785e2 0x12f404b82730656) (w 0x22a608380ac897b 0xcb2455c577076d 0x227c27248ad84e6 0x1f5443d8506913f)) (q (w 0x85c119487b86be 0x48408b8066915f 0x22ce2a385249163 0x1caa0bdc15702f5) (w 0x1324051472b83ae 0xdbc1d383cc8147 0x215e1f48856916b 0xf3a45bc2e70799))) (q (q (w 0x100245cc36f074e 0x126c1ff48bb893a 0x116c27248bd8626 0x130c36f48bf89a2) (w 0xab42c582450066 0x23060f981e68dbf 0x1dfa461c14b0361 0x130c28342cf859e)) (q (w 0xd9a3bfc2dd05be 0x20c617884971062 0x131c21a827b0859 0x106c24a84fa885b) (w 0x231613984b70756 0x5440a482450855 0x133c3cf48c787de 0x232e1c287829193)))) (q (q (q (w 0x602057c0ff015d 0xb7428340ff8092 0x12d43f248cd85be 0x14cc1d784fe8fcb) (w 0x1d42467c4b9105a 0x82c11948d188ba 0xc401a817e91a7 0x6760ce818c91ab)) (q (w 0x235e18f807f0485 0x218a46cc2010fe1 0x17b403e81b1028e 0x15f403e860090c7) (w 0x51c0a6857291b7 0x1f8437a833291bb 0x12410a46f584f6 0x12646a81c702fe))) (q (q (w 0x72a03cc079015d 0xd40e540af82ce 0x61c22348d58066 0x21c46d48df88f6) (w 0x133c27d48db8c02 0x9b6012826c91c3 0x238e12782550db9 0x239618380a90679)) (q (w 0x109a0b0c01102c1 0x2312473c3f702c6 0x8740e348c588fe 0x2ac033421d82ca) (w 0xdc13e40ab842a 0x1bf646a86fc84fb 0xf9424d86e7081d 0x23ae23884ec91d3)))))))) (q (q (q (q (q (q (q (w 0x852438c43310e1 0x122476c23310ee 0x1262518167086a 0x21a61d583a710d1) (w 0x59c21a80490e19 0x132c03c40498992 0x23be10581c68e1b 0x21c60b384c910e1)) (q (w 0x221613988850655 0xac42ec819d03dd 0x2606980110012 0x7bc069c1370319) (w 0xcbc14c419d841a 0x114c274432f8662 0x176608080e48663 0x132478c2e70515))) (q (q (w 0x9d429e406b80d6 0x5b229ec55f0ad2 0x149c29e413b8276 0x9fa29ec2f505ee) (w 0xdc140427f806e 0x169e01b85a68503 0x1442321c6470c85 0x20441245118d86)) (q (w 0x2096044885a8d87 0x1dea42dc4cb11c9 0xbc29d477b8996 0x102e1f7840a8a77) (w 0x5823d0c1f70f41 0x10cc4634161801e 0x3f646a80fc918f 0x23b243ac01110e9)))) (q (q (q (w 0xb5443448e583a6 0x1260e9804890d3 0xdca3a7c2d50e9d 0xb543e5437389be) (w 0x1f2e25f887e89bf 0x19fa36bc4bf0dad 0xb5c0be467f85a2 0x21ee158887a82fb)) (q (w 0x20c23f5c2d50fd5 0x8ec47148318922 0x1bd626386f490ff 0x1842126c83b0499) (w 0xdc214461185aa 0xfe4432483b806a 0x26006800887f3 0x21a2432c00f10e9))) (q (q (w 0x204c3084869847a 0x203e0ab880e8c23 0x272409c1d50391 0x22f204ec5370a7e) (w 0x964201453f84a2 0x238e178831090eb 0x7aa476c39909dd 0x218c30448f38422)) (q (w 0x1956100865491eb 0x23de27682cb09dd 0x23e624e848f0379 0x6ea36cc2f30db1) (w 0x8ca0ddc1c30926 0x1c520e1c8770e32 0x144c466449383b2 0x23ee249865a90ef))))) (q (q (q (q (w 0x84447ec5130a19 0x1c26263870891ff 0x6ae0d580910381 0x1f3616e82df0f99) (w 0xf7a480c08b0aa5 0x13d41154903824a 0x233626288cc8457 0x154a482c2170a19)) (q (w 0x4a419d49078046 0xb7416f89048677 0x2426047833c920b 0x12cc35488cd0c61) (w 0x21ac41448cd895a 0xc8e191841e90d7 0x240232ac1a70ca9 0x24060ec807f0e2a))) (q (q (w 0x1eba3b4c4cb0ed1 0xc3a485c38103f2 0x125c404490d84a2 0xb7416f854e921f) (w 0x244608883ce8a9f 0x1a5c1ca869d0756 0x712489c3690f06 0x1e0a386c1c70e1a)) (q (w 0x23f4354491586d2 0xb7416f81fd0402 0xb7416f8708922f 0x6740f6470985b6) (w 0x8be11781b09233 0x34e03282ab01a5 0x143a48dc38510a1 0x190c16e82df0422)))) (q (q (q (w 0xaa615582a90542 0x190e231838709d1 0x13a2117c22f03d9 0x9cc193446388c6) (w 0x247e26a8724923b 0x185a490c46509c5 0x249632d89238f02 0x154a493c4650fa5)) (q (w 0x17e403e80870e2a 0x24042718697070a 0x185c0ec845d099e 0x2406492869f0cb6) (w 0xde434e85151205 0x196c16c82dd06d2 0x17e449089010d52 0x1a7216cc4d50dde))) (q (q (w 0x191c3e685150f2e 0x1a64179865b05b2 0x1bbe48086a90986 0x196c37782d90551) (w 0x1a62154c9010d52 0x14340fe87910efe 0x18c40d382dd05be 0x196c3e68647120a)) (q (w 0xcea16cc9010d52 0x145416c85dd0696 0x1a5c48086a90cb6 0x22434b42d98552) (w 0x34c47942a98552 0x1e8432381d90362 0x1aa432d86170bf2 0xaa416c869d1202)))))) (q (q (q (q (q (w 0xaa63c2861681a7 0xb6630b81d3038d 0x55c3f189230d3d 0xaa4351847f05b2) (w 0x153c354861703a6 0x69c48b81bc8553 0x7aa16cc0d30d4e 0xaac16c864710da)) (q (w 0xb6615481570c62 0x124c03d80830aa5 0x1fc4354433b8c2e 0x23c38486a30a1e) (w 0x17743c881bf0d32 0xb7c0d389170676 0x18c406986a705ba 0x157a154c2d90552))) (q (q (w 0x23ec0c642d98a4e 0x185c03282ab03d6 0x23f2154c2a90c8e 0x34c35382dd05be) (w 0x149e04781c48697 0xaac150878108e9 0x5043b742a18c2e 0x1e040d8869f0a9f)) (q (w 0x185c26386a303b2 0x1f42fc42a98552 0x53427885531226 0x76424981b10542) (w 0xa8606986a70c2e 0xcec2ee82a90d32 0x1772154c34b0d52 0xa842ee434b8676)))) (q (q (q (w 0x241c41442a18676 0x124c16d82dd10b6 0x1d42a942db8c2e 0x8b40d8814d033a) (w 0xaac0ec849305b6 0x1a6430b806500c6 0x18e15484f50542 0x69c34c87910695)) (q (w 0x21dc32386310986 0x18c35488ff042e 0xb7416f82a903fa 0x111a031c0d30d4e) (w 0x18c32d406588fa 0x1aa4289865a80c7 0x34c35388cd095a 0xae41e8406380c6))) (q (q (w 0x1a402640d3879e 0x6761a086d2809b 0xc7a116c8c702f1 0x10cc11642a1804a) (w 0x19e0318066845b 0x472154c0630e31 0x18c3d1411d80c6 0x3f603180fc8557)) (q (w 0x1cba15cc0630f81 0x18c39b42db80c6 0x856031821485bb 0x4a00ac0630029) (w 0x18c005401380c6 0x28e03180a28017 0x239216fc0631161 0x18c055433b80c6))))) (q (q (q (q (w 0x12603180488157 0x672031c0630385 0x22a4199419d85fe 0xd2e1cd86868387) (w 0x7122a9c07903d9 0xd7c28345dd83fa 0x1ab41cc85fa8bf3 0xcc01a81c48c2f)) (q (w 0x191e13f83328c63 0x196e01980370671 0x1bf234bc0150acd 0xfcc254469982d2) (w 0x4c00a82428d3b 0x9ac134869f8566 0x2c00a80168d47 0xbfc25446a78026))) (q (q (w 0x1bbe18384a88d53 0x12a2353c39b0d4d 0x11c4208470987de 0x1cbe28988ae8e33) (w 0x169e21785a7084d 0x161a39bc1d7015d 0x15f2002c481000a 0x1dfe0058013002a)) (q (w 0x103a3cbc0130b21 0x46c033426184c2 0x543cb411b824e 0x9420747978016) (w 0x1fc0458814804b 0x1a6600886988f47 0x16d2038c84300e1 0x16d6015802f0f62)))) (q (q (q (w 0x20ba169c2d30fbd 0x20c40a47c1811e 0xeac41747cd80f6 0x1ec041858c8fbf) (w 0xac017832c8fc7 0x19d41d583269087 0x4ea11fc23d047e 0x7ac0e3813b8336)) (q (w 0x20404285fa8337 0x22a6042861890ef 0x162a458c47f0919 0x75c38a807b0106) (w 0x51c0a68594919b 0x51c0a6858c91cb 0x51c0a6801691f7 0x23fe041857291fb))) (q (q (w 0x1caa1a5c3910695 0x59c2648433118e 0x231e48783288e57 0x240620e84951011) (w 0x15ba481c7150b11 0x1072482c1530296 0x221a27bc4a109ee 0x55c21449078a76)) (q (w 0x21040be490f88f2 0xb6413b4913899e 0xac01681ba85b3 0x1a9e1c886a6922f) (w 0x24860a581530b11 0x5f2491c8670379 0x249624684ff09b2 0x24a60be888909f9))))))) (q (q (q (q (q (q (w 0x13fa480c47f1201 0xbe41ae486f90de 0x22de1d588b686bb 0x24ae041807b0b5d) (w 0xb5616b82d50919 0x2042bf814d0361 0x24b60ee807b0e2a 0x103a497c6d10c19)) (q (w 0xfc438c49318866 0x1c6623f888e87e3 0x77438a807b11fd 0x13641d384fe911f) (w 0x24ce17984a091ff 0x1bfc0be83e9088d 0x95c18a49359112 0x24e62ac825a926f))) (q (q (w 0x135c26c83890f29 0x21c2d94389892e 0xc1c05483369277 0xae015809c866f) (w 0x1f438a893b0c09 0x52c39c409d8c0a 0x195440784fc8e73 0x1e162648784901f)) (q (w 0x15fa482c14f1209 0x1f3a49dc5eb029a 0x8c12347cf8562 0x24f625481b100ee) (w 0x247249fc37109cd 0x51c2d9494185e6 0x19de26386769287 0xffa4a2c5810769)))) (q (q (q (w 0x5724a3c23b0482 0x7960f281338266 0x1a5e009800b0d2d 0x23e42a6854502b9) (w 0x15161ff885907d6 0x1d821fdc44b07f5 0x11a427147618996 0x1ec2d948598706)) (q (w 0x15040df48f98106 0x35403086da8a83 0x6c40418137055a 0x7440f5807b0c62) (w 0x1a9a4a4c08103da 0x132c19b46a7872a 0xb4e01782d2866f 0x24c24a0c4bb1281))) (q (q (w 0xd1c3cc493187de 0x137626e88de8f33 0x1c22442c4bb1109 0x90442b47098992) (w 0x1c6625a87188483 0xe2242bc4b51201 0xb544944389899e 0x1246248853c85ab)) (q (w 0x1a6229ec4350f31 0x116426e46998992 0x1cde264873689bb 0x6fa248c2f30921) (w 0x3c607980f10e8e 0x69c26d81e50ca9 0x796125870e81e7 0x19b23ccc45d0a7d))))) (q (q (q (q (w 0x5440a4025804a 0x219c3c848df8016 0x21b40e248678972 0x73c39f4901839e) (w 0x8c03a82ae8e7f 0x24040d887150c62 0x24060f581ed039e 0x18c405480231029)) (q (w 0x1cfc26581b10e2a 0x13240574929839e 0x73c3c240af839e 0x190426d88229297) (w 0x50c1f584008c83 0xbc016841e9047 0x107e0a68942805b 0x250e045807f0b21))) (q (q (w 0x25c433890f0375 0xd5c17c8326921f 0x253e045857e929b 0x1e424a8c2a111ad) (w 0x22c2d948a5914a 0x21bc3a2495380fe 0xa4146486f89b6 0x55c3f24029805e)) (q (w 0x203e25c880e92ab 0x106a452c0971149 0x1fc00b441b87da 0xf9c44a49578116) (w 0x25660d38790912b 0x23024adc44d03dd 0x136c06383af0e8e 0x129c1fb8950818f)))) (q (q (q (w 0xc7c12f869e9183 0xeac3e5425f8542 0x1a7e20c81ba8543 0x103c25183f30f45) (w 0x128e1318437029e 0x1f2e00680070b21 0x4fa4aec93b0361 0x60c3a4495f82be)) (q (w 0x134c49f4183835a 0x24fe1c18462835b 0x21b2234c46909d1 0x1e0c2c5486d88a2) (w 0xd943814961810e 0x117e258845e8e07 0x209a4b1c0a90e7d 0x4c46f482781da))) (q (q (w 0xbd617a831091bf 0x121a46fc2b311bd 0x6320cfc451033e 0x112446f413d827a) (w 0x1f544b2c8f709da 0x1fd23eac50909de 0x2454277496785e2 0x146e1e4851a92d3)) (q (w 0x237603e88dd0361 0xc524b5c41f0361 0x1cb6128853f0e5a 0x24da452c4bf1149) (w 0x1a40bf493786ee 0x1eae3d5856292db 0x1ec2323c3550c8d 0x127c0de496f850e)))))) (q (q (q (q (q (w 0x24a403c890092e3 0x23c4335407983da 0x24063c9889291e3 0x21b60e3886d03d5) (w 0x24ba494c1cd038d 0x4d40e349738236 0x25de0fa891e92eb 0x25e6333863f0cc6)) (q (w 0x1d540a581530489 0x1354398864c92f7 0x7d431f44e789ce 0x52c12347318cce) (w 0x222427d497d82a6 0xc9c04d82d292ff 0x26416c49818652 0xb66179882f064e))) (q (q (w 0x155c04c82770655 0xb641d885630dba 0x1fc47d409985e6 0xa94158847485b3) (w 0xb6616c860c854b 0x7aa459c8b302b9 0xaa43e8418b8316 0x106e23d841a9307)) (q (w 0xcb24c2c0890b99 0x131c35449878756 0x15b62ac856c8d53 0x116e268845b09c5) (w 0x262623281f909d1 0x21324c5c07503d9 0x804437484d89b6 0x231e25b88c690df)))) (q (q (q (w 0x4c1218247063d 0xace15980150016 0x2c218fc51109dd 0x1b840f340b180e6) (w 0xe044c446e189b6 0xc1c0508338931b 0x84164826e8143 0x136c0c380648043)) (q (w 0x9be1f7876480cb 0x552164c8970801 0xde44284765826a 0x263e0418588912f) (w 0x264604181470b11 0x6c2063c203018d 0x240a101c1d11322 0x227a481c08b00fe))) (q (q (w 0x24843b2489f88d6 0x1ec0d880831322 0x73426580a70396 0x4e425447658cca) (w 0xbfc26581cd0362 0x22c03f85890cca 0x150c40b817c9327 0x95c05c84ff09fa)) (q (w 0x1d9c047840309b6 0x7f410b81cb0d9a 0x5044ba81350d8a 0x1a042e081b11186) (w 0x1ac42658665039a 0x100e3b285e51326 0x1a042e0818300a1 0xdec0f986cd0d42))))) (q (q (q (q (w 0x146084812b0d82 0xa44036804f01c1 0xe8c323833710b6 0xf241bd811109fe) (w 0xc1c2f286b10996 0x139a027c7670d9a 0x1b0428b86cb070a 0x7cc0288239009e)) (q (w 0x5b426d81730f02 0x85c10a82130d9a 0x16243eb877b03fa 0x19940e685c30046) (w 0x1d944c986b10996 0x20a4201885d03c6 0x25d42c4404f8cca 0x82c0d887d70046))) (q (q (w 0x19940e6804f0c9e 0x11ac362404f8996 0x139431086650f02 0x1882028c4d503ea) (w 0x3860d8807b1322 0x5ce2e1811d0d71 0x5cc35c85170471 0x21742c480730e2e)) (q (w 0x13c35886210926 0x14436581b10046 0x1d4a027c665039a 0x51c31040518a2e) (w 0x8c027807f0b12 0x13e33281cd0362 0x7ac03c813b0e19 0x162203cc94903da)))) (q (q (q (w 0x6c403981370046 0x7ac0e6813b038a 0x13c32786650416 0x1c3404f8202826f) (w 0x1d6c10581cd038a 0x4dc332804f0c9e 0x53403a86da8277 0x5940b9c1cd0362)) (q (w 0x1d6c0f581370276 0x13c327820b0b86 0xdec3c7404f8cca 0x4ee08683ce826f) (w 0x26220f1c8c3131d 0xa463658203870a 0x180c0d8807d1241 0x240c31043378d8a))) (q (q (w 0x30438e85888807 0x1622060c08300f6 0x3040a6814700f6 0x188411885c30236) (w 0x46e0fc874c8183 0x145436586cd08d6 0x16c301812d0a2e 0x51c2c4807d00c2)) (q (w 0x3043108231029a 0x1bb2030c2330362 0x1dc418a809304b2 0x1b041bd80bf0172) (w 0x18416f811d0c06 0x13c31c86a10b86 0x100c35882310212 0xa42030c0c10bca))))))))) (q (q (q (q (q (q (q (q (w 0x1552060c2330a2e 0x6c15b825d0a62 0x1c2c09b82890126 0x1b0408ec0bf0172) (w 0x18e435085c10182 0x1ac41188109009e 0x30603083370806 0x3042f2807b03c5)) (q (w 0x1792030c0610d8a 0x11ac45e40c181c2 0x4b628b88ec81c3 0x24620f1c51709dd) (w 0x6c410780e512b6 0xfac04988b281cb 0x22ec20081bf037a 0x7f435085c108c2))) (q (q (w 0x13c31c84b300c2 0x13e0d881410182 0x188402787810d89 0xe140fb87ae809f) (w 0x84428a873480c3 0x24c08580b88183 0x209c07786d68217 0x1882077c0930172)) (q (w 0x1f6a027c04f03b2 0x136c38041f788ca 0x134c1b684e2841f 0x13e027866484bb) (w 0x25fa144c3470f71 0xdec09d429182fa 0xdf42a685828277 0x97422b874d09d2)))) (q (q (q (w 0xf440868290866f 0x22d445b83ab06fe 0x1174428410d85ce 0x100e10581ea86db) (w 0x46008870303d9 0x4422bc75903d5 0x172a008c5090a16 0x131c261804f1162)) (q (w 0x15560e6859c89cf 0x3c003800d0b19 0x167431881cd0b07 0x1624105858c8b13) (w 0x167c0078007001a 0x167402e805900be 0x16740e688d48b13 0x1f9c02745c18b46))) (q (q (w 0x13142e584db0992 0x7140fe85890b82 0x15542ce8033006a 0x1f1c1e741c58b06) (w 0xdec01b80330f06 0x30c084811f0afe 0xc4019858303b6 0x1c0428595002e)) (q (w 0x2e208fc00f001a 0x1dd22aac093021e 0x13ba2c4c5bb012e 0x1294155859d8a26) (w 0xaae02e80370066 0x16242e0c8250afd 0x3c003800d0f1a 0x7f40f84589838a))))) (q (q (q (q (w 0xac4007883103e3 0x714259820f0b3e 0x179602e805900be 0x139c02f800f03e1) (w 0x140c10782b10b3e 0x7c626185cb078e 0x17c02e80590df6 0xcc19a83a3038a)) (q (w 0x7c432d44e7806e 0xde42d185c70556 0x17402c84e70b2a 0x3400b81c500be) (w 0xe8c1b4800f000e 0x7c601b8033066a 0x5c0f885890b6d 0x47c3e58007001a))) (q (q (w 0x7c60e284b3001e 0x343c687830b81 0xaae0e2800f000e 0x1bec44888e30b29) (w 0x3c0038033001a 0x139e0e281b3006e 0xf1c188835f0bc9 0x130c41285cb0a06)) (q (w 0xf3c08884e70afe 0xaac2db83350746 0x5c02e80370066 0x47c3e58007001a) (w 0xffa08fc1f1001e 0x17020f8c751003a 0xc841a8830d0f1a 0x47c003800d002e)))) (q (q (q (w 0xaae0e2800f0f96 0x10d42df854f009d 0x7640bb817f029e 0x168c2cc80350062) (w 0x47c044835482ff 0x3400b81110afe 0x5fc00787cb000e 0xc6618c811e86a3)) (q (w 0x114c23584f10b8d 0x13c48285bf0ea2 0x24040a0800d098e 0x16ac17f80370066) (w 0xaac2db811f0682 0x3c003800d002e 0x7642cc42ab8632 0xd4415581b10633))) (q (q (w 0x130c19e42ab8b06 0x47c0bf835486a3 0xaae042817f8556 0x3c2bf808102fd) (w 0x16da273c007001a 0xcc17882f306a2 0x24143ab4351806e 0xd1c2d587710b7e)) (q (w 0x5fc08f87830b6e 0xaac2ca84e706f6 0x1c00680170b06 0xda40f14017801e) (w 0x5c46583110b8e 0xc844b0411f85e6 0x1c006811f0afe 0x11fc3d5417f801e)))))) (q (q (q (q (q (w 0x78e2d285ad08fa 0x1bac0da84170941 0x170c21a85988557 0x133c0f188670556) (w 0x14542e385cb0706 0x25c195885f0a2e 0x15fc09285ab05e6 0xe8c003800d001e)) (q (w 0x105e0e285bb06ae 0x156c244843f0a99 0xaac2e182770852 0x13d426781e310ce) (w 0xdc01a85a50b5a 0x78e0e2809700be 0x143402781fd0d3d 0x119424584791076))) (q (q (w 0x15cc28a83df05c2 0x1c006838303c6 0xe8c04b82f3001e 0x9de0e285bb06ae) (w 0xcac0bf841703c5 0x16ec1d882f30966 0x4b42e384cf1082 0x2043e58097122a)) (q (w 0x3c08f857f038a 0x78e00b8007001a 0x1e642df87810b31 0x15fc09685c703c6) (w 0x1c006800f023e 0x9dc0bf41e3802e 0xf7c1a982950506 0x78c2b9851507ba)))) (q (q (q (w 0xe8c48a812d0b8e 0x1f2c04b85bb0656 0x47c2bf81250102 0x12cc0078007001a) (w 0xc841868017038a 0xb14177411f85e6 0x3408f858c82ff 0x30a08fc00f000e)) (q (w 0xcc1a2812903b6 0x36404641e38062 0x1c186800d011b 0x5c08f85b703c6) (w 0x1f143cc85be84ef 0xdc01a847f0b86 0x13ec23c811f0b6e 0xf242d685a50712))) (q (q (w 0x7142598277002e 0xc4c1788728852b 0xa6423f824b0b86 0xdc018803307ae) (w 0xc6411a40318686 0x13ec14a85ab0062 0x47c2db84b30746 0x3c2bf8125038a)) (q (w 0x16941c48007001a 0x9dc00b83c90b5a 0x207429b857a8063 0x9c3f380f90557) (w 0xb1600b83c90b5a 0xcf42538457085d 0xa5416285c3098e 0xc419a83430b56))))) (q (q (q (q (w 0xcc2cf812d0b8e 0x17402c8037006a 0x15fc08f85b700be 0xe24003800d001e) (w 0x5c1e485ad0b4a 0xaac107403184ee 0x714259802703fe 0xd600b83c90b5a)) (q (w 0xf242d680270555 0x171c3d38853002e 0xd4018812d03fa 0x12cc2d285ad0712) (w 0x16dc0f187cb0792 0x15fc0e28017023e 0x1c006800f04ee 0x5fc41b40278b46))) (q (q (w 0xc4406b836901d2 0xcd41a886df0686 0x9c2b983c10182 0x17402c80370066) (w 0x5c092811f0b6e 0x3400782770afe 0x7b2013c5a3000e 0x171c107859f0572)) (q (w 0x1c0c2e585a300a2 0x196c19a84c30746 0x3404482ff067e 0x71425980370066) (w 0x1740138707002e 0x632018c05900be 0x7ac04480338f9e 0x172c107859f0572)))) (q (q (q (w 0x714259800f001a 0x17c02e80270e0e 0xcc479403580b2 0x17402c859f0422) (w 0x211c006800f00be 0x9c3838089006a 0xce02c805f00ba 0x3c2bf81f90795)) (q (w 0x1602003c007001a 0x3e41db82090aa2 0x126426783590f22 0x1f2c1e48847000e) (w 0x1740138707010a 0x3c00b805900be 0xcc01885b7038a 0x3c01388250b46))) (q (q (w 0x1c02885c6800f 0x9c38380170b46 0x1e02c805f00ba 0x2432006c37105e9) (w 0x104c266400f86f2 0x9e209843a802f 0x10e2018c41304fd 0x104c14040338826)) (q (w 0xde1f7804e806b 0x37a028c3f5009d 0x108c02740598826 0x17e212804e80bb) (w 0x13a060c42b009d 0x10a402740d7884e 0x47e217804e81bf 0x121a096c41302e1))))))) (q (q (q (q (q (q (w 0x104c0b641718826 0x5be209816e82db 0x13a0bfc431009d 0x10d4027418d8992) (w 0x78e219804e838b 0x13a104c4c7009d 0x59c02742778982 0x9fe1fb804e82cf)) (q (w 0x13a140c483009d 0x9ec0274295890a 0x5a60b4804e84f7 0x13a0b1c163009d) (w 0x1ca4027416b82d6 0xae63af804e8557 0x13a162c755009d 0x102c02742ef909e))) (q (q (w 0x28e051804e8633 0x13a19ac7ef009d 0x104c43d433d8fc2 0xd4e216804e86a3) (w 0x13a1acc6f5009d 0x12402743b18e76 0x8b6116804e8093 0x13a1dbc5a7009d)) (q (w 0x14f402743cb8e6e 0xfbe384804e87af 0x13a1fac6f9009d 0x220c02743f78d32) (w 0x105e395804e8817 0x13a0cdc4130335 0x21c402744239262 0x109e3c2804e884b)))) (q (q (q (w 0x13a214c94b009d 0x104c1fd40af815e 0x10ae473804e87f7 0x13a216c677009d) (w 0x2304027442f921e 0x10ce407804e8863 0x13a21ac4130ff1 0x1aa4027443992f6)) (q (w 0x13e137804e8877 0x1e20cfc413033d 0x125c27140798826 0x3e1bc845d001e) (w 0xce2137c1d90471 0x177438c41c38386 0x9cc23f8885011e 0x115e00388148827))) (q (q (w 0xf3a241c3410665 0x1b82242c3af0a86 0xe04274448783e6 0x19e00380668983) (w 0xb6a154c0070551 0x1c16e42db800e 0x856003821485bb 0xa8a263c0070c59)) (q (w 0x1c12342a3800e 0xabe00382ae848f 0xab2264c0070e35 0x1c12442ad800e) (w 0x90e00382428493 0xb7a051c0070145 0x1c19d42df800e 0x2ae00380aa8677))))) (q (q (q (q (w 0x18a266c00711ad 0x1c3d14063800e 0x140e00387cc89cf 0x254229ec0071279) (w 0x1c2184551800e 0x128e00384a28863 0x260a2c1c00710dd 0x1c4be4589800e)) (q (w 0x166600389728b2b 0x257a003c00702e5 0x1efc0e341738312 0x167e04b87448313) (w 0x11fc13984210825 0x108615481ec8827 0x11122d1c18d0951 0x19543a2815d0122))) (q (q (w 0x169613f85a2888b 0x121a2d3c5210175 0x1a9c12f44878306 0xfac3ff86dc84bf) (w 0x201c200806f0936 0x19e434d814111fa 0x22f412c82570b72 0x255c35685ff0362)) (q (w 0x16ae23081d90926 0x16ae2d587810d7d 0x19822d6c3410555 0x9ec05045ab8b56) (w 0x16ae2d5861c8143 0x12a221cc07f0871 0xfcc12445b7806e 0x6b449f80708b73)))) (q (q (q (w 0x80403087450e9a 0x18626781a703ea 0x99a0d6c1c506b1 0xe1449c4359886e) (w 0x13a43218375003a 0x139424a83ff0802 0xdd623c811e803b 0xadc12d856d05d1)) (q (w 0x16fe0c688ee8adb 0x1706104827b1121 0x302219c2010865 0xc622e1c20904f6) (w 0xd242d5431988e6 0x145e28b85aa8693 0x16aa092c1250b55 0xe542d545158a2a))) (q (q (w 0xe661cc85aa872b 0x16aa091c1230b55 0xe5c2d542eb85d6 0xf061e085aa872f) (w 0x16aa1dec3bd0b55 0xf0c2d543bf877e 0xf561ea85aa8787 0x16aa176c2ed0b55)) (q (w 0xd0c2d5434f869e 0xd161a285aa8687 0x16aa19fc33f0b55 0xf642d541298252) (w 0xe2e1c585aa87b3 0x16aa1c6c38d0b55 0xeec2d5438f871e 0x46608c85aa8777)))))) (q (q (q (q (q (w 0x16aa095c12b0b55 0xf742d543e387c6 0xf7e1ef85aa87bb 0x16aa1edc3db0b55) (w 0xf241e243e187c2 0xf1e1e483c6878b 0xd521d0c3c90741 0xf2428c43558792)) (q (w 0x14661ca86168793 0x8e22ccc05b0b31 0x12e410745ab83a6 0x171e25c884c841f) (w 0x282093c1270f6d 0x12dc4c340a1868e 0x172e25d891c896f 0x3c212fc34904bd))) (q (q (w 0x12fc4c040f18972 0x104e25a8412897f 0x72079c20101e5 0x44408e401d88ba) (w 0x121e0f98486823b 0x1852148c6150521 0xda441e45dd8f3a 0x13ba2eec5170bba)) (q (w 0x114c30a45e5872a 0x122a2eec5dd09da 0x177432c45ff88c2 0x120e13d84828bbb) (w 0x1d0a301c4ad09f5 0x1aa30ac17f006e 0xa5c0a78153010a 0x10e413182c5053a)))) (q (q (q (w 0x1194245406b8692 0x177435282d705a2 0x1ae0bf806a85a3 0xa5e13d8343052d) (w 0xb5e176812b07c1 0x2ac10a81651251 0x76428982328157 0x153413a841a8873)) (q (w 0xb442bc85770aae 0x24a22bcc3b90aef 0x15d426f45dd82ae 0xfd226fc81905e6) (w 0x1dec13e43f582ce 0x5b22bac42502ce 0x72c4098213026a 0xb44376416d83aa))) (q (q (w 0x84e16885208397 0x158a290c2d10a49 0xb44298452585a2 0x15e16880568a63) (w 0x14da299c2d10a65 0xb44294453785a2 0x158e16885688a53 0x148a2a6c2d10a99)) (q (w 0xb4414f452385a2 0x2de16880b6853f 0x1bfa2b4c2d11021 0xb44416461785a2) (w 0x45616881148c3b 0x1612126c2d10499 0xb44038458585a2 0x1886168888a80e3))))) (q (q (q (q (w 0x1fb2316c2d1119d 0xb4443f463185a2 0x124616884908c73 0x81a089c2d10225) (w 0xb44120420785a2 0x190e16888888483 0x24d2015c2d10055 0xb441c4464785a2)) (q (w 0x151616885448713 0x1152327c2d10db9 0xb4404c445585a2 0x476168811c8133) (w 0x43219bc2d1066d 0xb442d3410d85a2 0x121e16884868b4f 0x72030c2d100c1))) (q (q (w 0x11e402f401d85a2 0x147e28f852085a3 0xcb401d82fb075a 0x9cc17388990656) (w 0x1966218843a85f7 0x149229cc539007d 0x196e12d85598ab2 0x120e10482ff0905)) (q (w 0x1b4a117c919045d 0x24a21c5c3010716 0xd941e3416b82d6 0x11c10a876886cb) (w 0x198626787e6808f 0x10f21fac18d07e9 0x1e0432e466584f6 0x191c0c386168cef)))) (q (q (q (w 0x1b5423088031172 0x191e15883a0830f 0x1cf447b867988ea 0x1acc0c386b50b3a) (w 0x1abc2d88671108e 0x734457418781b2 0x12b425986b50c66 0x177c088865d030e)) (q (w 0x85c0b582de830f 0x12cc35a86331072 0x5ae25584ad095e 0x424137c26f0c31) (w 0x18cc19d861885bf 0xb7e16f865c8677 0xbf42a485f502b9 0xe9c048853700ae))) (q (q (w 0x1fcc3a287e7037a 0x136c0d38201041e 0x5ac2d8833b1006 0x484137416b8cba) (w 0x11241d1850d05b6 0x23dc1b48475079e 0x5ac35a859d0e7a 0x197442386b305be)) (q (w 0x1abc2ef81870bf6 0x5ac339861882d7 0x61e0e6823282d7 0x1864137c1d90465) (w 0x324065864e85bf 0xd6c2ae83b48193 0x136c07981e70a92 0x1f447240cb834e)))))))) (q (q (q (q (q (q (q (w 0x4ac2d540f38362 0x32c27f42fd842a 0x7cc3c881ff0fe2 0x19cc2ef80f30bf6) (w 0x7f435a84db095a 0xbf431981a703b2 0x8e2065c2df0c32 0x32c16d833b8256)) (q (w 0x197416f861903b2 0x1cc47240cb82d6 0x844137416b815e 0x13ba16fc6190cba) (w 0x1acc072c4ed01ca 0x18c2fd826f0236 0xb7c35a865d03b2 0x118406586490c32))) (q (q (w 0xe5c27540638d5e 0xb7e1b483de8197 0x19a08dc4650235 0x19dc30c435b8246) (w 0x27c20b406380c6 0x166407e409f8796 0x237207ec289014e 0xf2e334828983b2)) (q (w 0xe141bd831f0d9d 0xf2c303831506d2 0xdb61c2836c863f 0xf2e33482890c0e) (w 0x9ec01c81c50535 0x2fc1e782e10af2 0x4dc08588050d7a 0x181c3c6837b0222)))) (q (q (q (w 0xf2c36785170512 0x19a431e86890ef2 0x95c125888f0bd2 0x4de18f82510d2a) (w 0x4441af89090171 0xf54199429b8742 0x9ec14d8343052e 0x19ec3a842978412)) (q (w 0x76418682970537 0x13b422988f70496 0x1e0c35e831105e2 0x13bc1b482890c0e) (w 0x4dc18f82510d2a 0xa5e44785e90cd2 0x71420081430921 0xbd41888241052e))) (q (q (w 0x95c34485c90d16 0xc7c128869504b2 0x13bc1b484ed08a6 0xf2c3674137826e) (w 0x1c443644137826e 0x4de33481d9026e 0x1fc38a808b0ae5 0x1ad4334829783b2)) (q (w 0x132c0554137826e 0xc7e42386508157 0xcce28882fd030d 0x16427882a70c8d) (w 0x1af426584a907f6 0x1cc05783330ffa 0x124c35a886b00ee 0x223c14b87811052))))) (q (q (q (q (w 0x1663038669026e 0x100c3868165000d 0x73c105888f0eb6 0x164367831f026e) (w 0x1e33482890cd2 0x1660e981670b7d 0xed423e85230af5 0x80410785c70f22)) (q (w 0x19ba09bc1a703fe 0x6fc23e80f70a46 0xa2626787a709fa 0x3bc08ac1150171) (w 0x17da14bc593012e 0x11f41d8864f04a6 0x19843d384fd0746 0x133c42085930be6))) (q (q (w 0xa2424f81a90626 0x17bc2fe81ed03fa 0x133c4208137052e 0x3600684b30be6) (w 0x4de38981f50bdd 0x17c409b800d0c0d 0x145c17e8232801b 0x59c494413783a6)) (q (w 0x1f92129c5eb0353 0x20ba129c2530bba 0x1f941d581570a4e 0x94c265818d0bfa) (w 0x74c3978607026e 0x221c2fb42538bd6 0xb5429d867f06a6 0x17cc3f3816708fa)))) (q (q (q (w 0x13f423c88030b26 0x1ccc2fe84ff074e 0xa8a14bc4db095a 0x224a151c07f0116) (w 0xc0ae42a78226 0x152415d828f007a 0x15c25f86430a56 0x106433f83cd0a62)) (q (w 0x136426b81bd064e 0x12343a3809b092e 0x245c11f86d70e66 0xa841d583210966) (w 0x26e4b586228007 0x1754147c4930b9d 0xa86042808b0b22 0x215a15dc6730bbd))) (q (q (w 0xc1d588c70372 0x125420a84428373 0xc7e19184f685fb 0xeac24d82fd064d) (w 0xc7e18f81c08647 0x6de24f81b70651 0xaf415f81fb0331 0x4c445b810d02fa)) (q (w 0x1384100815d0266 0xb4c17c8321047e 0x15c2a4861d0a6a 0x125c22182051086) (w 0x6dc0e081b90652 0x25c259832d0006 0x43415340578756 0xeac4218321047e)))))) (q (q (q (q (q (w 0xf341bf8112821b 0x11f40be867f01a6 0x12fc1d2887901a7 0xc8411f810d05a6) (w 0x1032086c3ab1086 0x5441ac4113806e 0x4ce1d280d28263 0x1c142ea81d90b9d)) (q (w 0x5040ccc1b102a3 0xc102810c83f7 0x15e25980570372 0xbcc18787c9097d) (w 0xb8c1ae8616821b 0x1f4c1e680db0882 0xeac1c086e91192 0x22403140db899e))) (q (q (w 0x8dc33341b986f2 0x15c00181fd0372 0x6e61d588930212 0x6e42f8826f0bd5) (w 0xf2445b800303fa 0x18620dcc4f500ae 0x26a153c5eb0112 0x238204dc07f1216)) (q (w 0x15c04d40db81b6 0xf24031409b8372 0x26e02b84f50136 0x210c190823f01b5) (w 0x76431140db8756 0x81425980db0cce 0x36e0dc80570006 0x6e404d837b116d)))) (q (q (q (w 0x190c250409b81b6 0xc3c1e682fd056e 0xbcc1bd845f021a 0x210c190823f040a) (w 0x12cc1d58003036e 0xc8c20c831e81b7 0xeac0db820505a6 0x8fc04d8133021b)) (q (w 0x210c1e781110642 0xc10283ab0966 0x6de04286b28267 0x44409988e10bce) (w 0x12cc02b83ab079e 0x1e342f3413381b6 0x4cc1c086b3010a 0x1aca06dc05701b6))) (q (q (w 0x432099c6050112 0xeac47080030136 0x26142ef40038966 0x25c00184b68137) (w 0x15c09988770136 0x2042f3410d81b6 0x15c22f80030c0a 0xeac08685bb01b6)) (q (w 0x1db412c80988007 0x15fc09788c30c02 0x12cc041807b0e1e 0x1f9c23e85930be6) (w 0x17ec42084b309fa 0x202c0ed84cf010a 0x17c400181db0252 0x20c2bf40998c0a))))) (q (q (q (q (w 0x36e03d85eb0926 0x4a4086c5170471 0x26400181b983b6 0x1e0c28c40998be2) (w 0x17c428b84ef06d2 0x342fd423f8006 0x1bc03f807500ee 0x1c540d8893b0162)) (q (w 0x17340d985eb03b2 0x181400183210e4e 0x3604c85f1047e 0x3430087810bd5) (w 0x58c2e1400d8be2 0xbb41f0409984fe 0x8fe18182468163 0xabc1248489076d))) (q (q (w 0x51c0a68761042e 0x28c02d842900f6 0x16e0b3818d03ae 0x16c0bb80450145) (w 0xf12022c1d702ce 0xd3c061405b86be 0x51c41440a38096 0x9fe0a688288493)) (q (w 0x9fc482854f0af9 0x92403d80451052 0x29c38f87e3008b 0x75e46681d70996) (w 0x79e24e849503cd 0x158a124c54d1155 0x11c4009427f8a96 0x1ea410a42bd88e6)))) (q (q (q (w 0xcfc32c421583a6 0x60621b8180857f 0x172c2a680951155 0xbce139894d0656) (w 0xc9204cc1c50131 0xbe627e848d092a 0x73c042816109cd 0x22320b0c2ff094a)) (q (w 0xa1424542fd867e 0xf9c23f878b07fe 0x109c4aa81c6850b 0xc8e28b85e4863f) (w 0x8560b381c50429 0xed2192c1290471 0xc9e27d84fd040a 0x1492196c3a307b5))) (q (q (w 0x122a199c4d109a6 0x114c204840705a2 0x120414f858685a3 0xd6637b84c6853f) (w 0x1fac14584190a75 0x40c1b2435d8e96 0xd96228811e8207 0x6060ee804b0301)) (q (w 0x96e12d801b017d 0x3ea1d2c12f0425 0x3c604980f1075e 0xe2a07dc41b0c9d) (w 0xbfc2e0438b8692 0xede088877c876b 0x3c6087820501e1 0xf1627688f708e9))))))) (q (q (q (q (q (q (w 0x136c21943cb80a2 0xf56265869c879f 0x186432e81d901e5 0xc31940f38112) (w 0x119c24543e18d56 0x21a444085248807 0x1882203c45908ce 0x1d041728529040a)) (q (w 0x9d42af8557080e 0xc2f0440788fe 0xd943ec44098bd2 0xabc13e802702d2) (w 0x1044351826304d6 0xc0c1808595081a 0x9e25384a505fe 0x160a08cc11906b5))) (q (q (w 0x6443a84169867e 0xd5c1e84195832a 0xd6e1d3888084d7 0x1bc2135c26b07a5) (w 0x1e402c4365867e 0x1a03cc1d30416 0x115220ac1d30e5e 0x7f414b44178aae)) (q (w 0x1fc30385fb04a6 0x20a449d872f026e 0x1842129c1d30926 0xd741288255049e) (w 0x11e423e83530bee 0x83c2e3809102ae 0x1f9c0788745037a 0x69c25985f30b26)))) (q (q (q (w 0x342fe820109b6 0xa5c06d85cc852f 0xc9206dc2530bda 0x160a0efc51703be) (w 0x14641ec8251114e 0xbfc0b4429786d2 0x13cc14b810c82d3 0x17ec29f845303b2)) (q (w 0x55c1a985f702d2 0x1fc42e38479037a 0x17f410081a70966 0x145c12985ed001a) (w 0x19e409540db81b6 0x76411c823305b6 0x5a603f894e821b 0x167439e88f7021a))) (q (q (w 0x36c30385130926 0x25dc30240db8c02 0x124206dc60101b6 0x4361f3825104ae) (w 0x11d20b4c71502d1 0x1742fc4253855e 0x25b409684a90742 0xb6c10c80770256)) (q (w 0x124c3ea84e708ae 0x39c457873d0596 0x53428982390b3a 0x4b44b6405d8362) (w 0x124c21c82db0432 0x39e2898239115e 0x176073827700b9 0xbea073c77d0d1d))))) (q (q (q (q (w 0x12ec25e809702b2 0x4b610885088257 0x5662ba81670459 0x1d2204ac0950521) (w 0x20fa116c1a70402 0xdf4231429186fa 0x6340b38188852f 0xfb426e418987ea)) (q (w 0xbee33f848a85b7 0x5400580130489 0xd761a083b48027 0x112408f866501ad) (w 0x16da1ecc0510412 0xe5427843ed84ee 0x106616c81b087eb 0x216221cc3490da5))) (q (q (w 0x99a220c2570f66 0x173a133c15302fe 0x1752221c4af02ce 0x110c25685e91066) (w 0xe341cb87968887 0x9860a7826088bf 0x118e27788eb08bd 0x175210ac215084d)) (q (w 0x12064b484278a2e 0x176c19e81c50b9d 0x14fc224844b0ea2 0x178c22f84ed08c2) (w 0x7ec277842708c6 0x109e21384810bc2 0x177c150c07f0541 0x136c4044427884e)))) (q (q (q (w 0x20ac2ea445f8756 0xbec233874e88c7 0x11fc404835b05b6 0x163c2eb84db1006) (w 0x173c03c85d30886 0x1f5216dc4270baa 0x17a417dc513042e 0x175216dc5d505b6)) (q (w 0x15a429942fb85f6 0x178c0d481fd11fe 0x17a426d88030312 0x174c23182db05f6) (w 0x177c2e781d300f2 0x175c22185d50542 0xdd203cc4270b1e 0x62632a84fd02ae))) (q (q (w 0x6a640188ff05a9 0x173c150c4931285 0x8b40c7840485ab 0xddc12b82e50582) (w 0x80425c84610352 0xb040cb8404831f 0x63c1bb825705ca 0x80425c84610352)) (q (w 0x163c2eb82d50bbe 0x63e03c85d1084e 0x173c12882a10bbd 0x65c29d828a832f) (w 0xb9c02b84ff075e 0x65e2e884b9084e 0xa2c14682550079 0x11542ab852f04f2)))))) (q (q (q (q (q (w 0xf414641a98916 0x15342ad852d04f2 0x9e201ec24f04aa 0xf414583ff082e) (w 0x23fc0cb849509ae 0x12e417380570bae 0x34a01ec4270ba2 0x34e17381a909f2)) (q (w 0xf342e6836b01e5 0x81406983a7116a 0x15c2c785d7007a 0x176c21385d105ce) (w 0xf4230889a807b 0x1e2a01ec4270bb6 0x175c069c4b9080e 0x109c2e880570b1e))) (q (q (w 0x3ce0c6807880af 0x129c19e84510669 0x7ac37b81030762 0x40e13d820903da) (w 0xcf40ab84791245 0x65e13d82090182 0x6f404787930e8d 0x122406f81570376)) (q (w 0x8340cb84a700a2 0x9ec10484f503fa 0x17442ea84f50206 0x8240e2818f0ba6) (w 0x3cc2e884090b9e 0x175425684f5084e 0xbe407a820681bf 0x17841d5845f118e)))) (q (q (q (w 0x15c0d980790996 0x163c25680df08fe 0xe8202bc283084e 0xfb206fc4ef11ee) (w 0x23ac3cb836106a2 0x16da079c4ef11ee 0x23dc475879706c2 0x24640cc40f589de)) (q (w 0x3d423f85c70ba6 0x1e5c1b180f30bd2 0x174447b84ef11d6 0xb5406f40f380f2) (w 0x17a206fc4270d86 0x37a07ac513031e 0x178c2e980f5051e 0x17a402b803c81bf))) (q (q (w 0x1e44b2812d007b 0x15c289803c80af 0x15e2f1807901be 0xf603c859d0079) (w 0x12a40f7820d0279 0xd8c1b082b10f86 0x13b407982a481bf 0x8043f385b681e7)) (q (w 0x3d42f485e309b6 0x37c2e980f30a26 0x1e603c85d106c2 0x178c06fc7810b9d) (w 0x15a01ec079007a 0x15c201ec03d01be 0x30a02bc2e90a52 0x135c424407980e6))))) (q (q (q (q (w 0x26402084c88187 0x28413d804b038a 0x12c01940418412 0x5c206fc17702f2) (w 0x9c421740f3834a 0x82c0cd40f5914a 0x4b604289428207 0x139a086c2590219)) (q (w 0x4f60c681610b4a 0x23dc475838d0d0d 0x1b8c0d8418f89de 0x66618d840e832f) (w 0x1c8a0cdc0f70771 0x18042f5876f0282 0x23420d4c5eb0f02 0x202c3f341bb8322))) (q (q (w 0x3de07b8248837b 0x1720d4c1a90be1 0x17ac06d81e303b2 0x78c219405d8352) (w 0x136c2f580db006e 0x6a400685fd0412 0x1dc2ca41ef8c0e 0x83601b88290b46)) (q (w 0x74c06d821502b1 0x7bc2f6818d0bd6 0x17c42f7805d0352 0x3410485fc80bb) (w 0x84448c86070816 0x25744c5807700ea 0x17ac39181d90926 0x36e02e81a90be2)))) (q (q (q (w 0x82c0e68949032d 0x17418685f100b2 0x1760d480db0bda 0x17b402e820d0be1) (w 0x132202ec1a901b6 0x71402580990142 0x36e23288968143 0x420cbc05d0c0a)) (q (w 0xa22008c2110a2a 0x18042b488bb0c3a 0x164c0c885eb0f02 0x12b40cb85f10be6) (w 0xdc426788410e9a 0x17430284650fa6 0x1642f5400d801a 0x17c40d4800d0bda))) (q (q (w 0x17430288470bde 0x181c13b8010801b 0x17bc2f88197001a 0x17430281a9108e) (w 0x4617f85ac801b 0x160202ec0f70655 0x1fa416840f78a52 0x7640b441978496)) (q (w 0x362f8800d0bf6 0x17aa0b4c02302a9 0x496092800d801a 0x282003c0070c49) (w 0x2ea050c3470412 0x11c07e41a98396 0x3f612b8240808f 0x320f7c0030c35)))))))))) (q (q (q (q (q (q (w 0x8b6040878306f6 0x32023c4cb008d 0x36c30c42498112 0x188c4c6800d0112) (w 0xe341cb86868113 0x59c0c686fc84a3 0x1adc2cf863684f3 0xefc37942898c9a)) (q (w 0x1aac04b86328517 0x8d60ed8234851f 0xa8603f808b0b15 0xd9a055c1d30155) (w 0x622168c3bb06b2 0x62625284a709b6 0x3216dc3010b45 0xc31d42e58726))) (q (q (w 0x52c39042f98d76 0x69c24342fb87e6 0xcae28b84ee8637 0x20c03d84930af9) (w 0x1061a68040866b 0x321a3c3c1000d 0xb7400340818102 0xd361de800685bb)) (q (w 0x9f208cc1190019 0xd460eb84250642 0xcaa130c43704c1 0x8fc266432b871a) (w 0x6060a7818086b3 0x852133c03704cd 0x1164032421583a6 0xd8e26784fc80cb)))) (q (q (q (w 0xc9200dc01b0a71 0x74402341d583aa 0x74611d865a808f 0x11020b6c04502d9) (w 0x11c41ec43258706 0xdd648b854086d7 0xc9a0f8c3e703e1 0x1fec08a43278972)) (q (w 0xbce25d82f2822b 0x1a1bbc4c5000d 0x9dc00343938986 0xe5e289800684ef) (w 0x1a110c221000d 0x8440034217842e 0xa5614a80068423 0x1a114c229000d))) (q (q (w 0x8640034227844e 0x86e10d80068433 0x1a112c225000d 0xa0400342238446) (w 0xe9e28a80068503 0x1a1d7c3c3000d 0x142400343b98a1a 0xef628580068777)) (q (w 0x1a1dfc507000d 0x13d424440078a1e 0xf0e27a83c68783 0xf2200bc4f5002d) (w 0x13d428d43c789ea 0x33e067800c8793 0x32071c0e30019 0xe7c00640d181a2))))) (q (q (q (q (w 0x1f603e800c873f 0x321cec39d0019 0x21c00641218242 0x45e08b800c810f) (w 0x321c7c38f0019 0x48c00643998732 0x36074800c8247 0x15206ac0d901a9)) (q (w 0x3641d0405581b2 0x3a64a3854481b3 0xe8c1a389410cbd 0x9cc20d82f28743) (w 0x9ec36c865e85e7 0x11843bb43cd84e2 0xfb6172868687b3 0x3ce1df80f30779))) (q (q (w 0x101e043807d0b19 0x5542c68073015d 0x8ac1a641558046 0x8ae1c783670516) (w 0xf0a145c39f07d9 0xe8c1df4367820e 0x102c1a5438f88f2 0xf0e11080068697)) (q (w 0xec2080c10101a9 0x9221f6c3a3011e 0x198a204c72503f2 0x93c30b44178f32) (w 0x14c12782c08837 0x120a029c46d06fe 0x232160c01106ce 0xd9e0d886e50046)))) (q (q (q (w 0x4c13e8361098d 0x86c10c8066884b 0x103c149866c885f 0x10ce13b83ba8527) (w 0xd92220c2110fa1 0x172a1b2c3470726 0x12c4139824f00ba 0x17624b84d109a6)) (q (w 0x93e1a38393077d 0x13ba136c31d04d9 0x1041da42738792 0xadc0e840418682) (w 0xed638a8952863b 0x77404188c30b65 0x110e363862300f6 0xa0402f824f04f9))) (q (q (w 0xdc13b811308ee 0x114622484748227 0x14a22ac3470779 0x75c31d405385c6) (w 0x14fa0ebc4b10966 0xcbc1ed42e388c2 0x49c02a8021059a 0x37c0af806705da)) (q (w 0x28c04c80a50302 0xd1409481dd0096 0x11fc2ff84428043 0xa7417083a7038a) (w 0x41c13883db07ba 0x28c04780b30f62 0x1140eb834f0096 0xeea02ac6bb0252)))))) (q (q (q (q (w 0xf0a051c21706ee 0x71a052c22110da 0x51c2be40b3844e 0x8840e440df829a) (w 0xa9406c410786ee 0x51e1198662824f 0x57e26788450c99 0x198c0af833b0551)) (q (w 0x606423864c82bf 0x8cc331815f0422 0x484033415f8cc6 0x61e10b8186838f) (w 0x22840df846f00e1 0x13540d387a110aa 0x7f4108864d03ea 0x8cc25986630cfa))) (q (q (w 0x57c33181870c6e 0xd8c148817c80e3 0x82c31b80f111fe 0x51c0fe88470c9a) (w 0x57c03884cf095a 0x1c6331867d0b7a 0x13920a3c4b30fb9 0x46c1d3415f83f2)) (q (w 0x75e3318071037f 0x33e21080cf00cd 0x236c0eec7150c3d 0x1fc35741d783ae) (w 0x236c011857d023a 0x7740d881d70b7a 0x776090823083af 0x724047887311b5)))) (w 0x18dc1bb8663042e 0x1c983ae 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257819062173820),(1,69825498636343),(2,2555858464789129480673359457992708),(3,1108016365116571774),(4,14698373267),(5,128657491853445),(6,990879889287643164),(7,563005485268770889),(8,968391031363125350),(9,128657491853511),(10,128657491853475),(11,1112506767919538279),(13,378344154973380617),(14,4612140921576600600605),(15,1044936279962468485),(16,292678064171137605121451170223046785761309),(18,8560320698774942449828),(19,8707894644217726034088),(20,5369307143),(21,387339256781266962),(22,64878099054599),(24,13423403111),(25,128108407095399),(26,14362927207),(27,15369789542),(30,1139545958608207896),(31,145140366778372),(32,7933059328928870899814),(34,106115154387097),(35,968384433756758169),(36,7933005281335363051622),(38,756693258285949060),(39,1062975417483559014),(40,15772442726),(41,454916893846347805),(42,23021104161248666243801208567961771773973565800533),(43,3542139695508324859910),(44,869297544702009446),(45,1004424227301081185),(46,20937876539377264687771275219471736898),(47,9076870068534930620518),(48,4686035991409321271351),(49,17181605972),(50,69826169815099),(51,11678236816),(53,1031441426145919072),(56,9445759887617790083097),(60,7969822190145161552008),(62,1204252),(64,1253404),(67,1089564),(68,16912810081),(70,954846693685231645),(74,172883050699507564074326706115300695400454),(76,968384432145981542),(77,83568521084952),(78,1135008272509534236),(79,8449433037409784758374),(80,7933005268139209949286),(81,1153052359444062334),(82,9076797986199062372478),(85,968380035039043728),(86,819742003801809042),(87,100616656568422),(88,77379443782593025391337568),(89,9076626847213594919038),(91,3911115114327232987161),(96,9076843043636752203878),(97,69826908086334),(99,572010482949677085),(100,2150123604822501335320604474130436),(101,1153060608667132000),(102,486444291267928132),(103,869297544097824796),(104,120409073868828),(105,2576121065840810933146771249356806),(106,981871590588432413),(107,9076870068534930358374),(108,8154442781860312129565),(109,8389402709),(111,1026913634847178852),(112,68726255427652),(113,10403029020),(114,9445872482560706568376),(115,7896107236805650858016),(116,267425879820689981063964377143),(117,53332488216599),(119,47832447049753),(120,572010482681241625),(121,9445840979905383219303),(122,70122383470058209267867673),(123,23555457030),(125,19608202248868864492167374729828679684),(126,250093812170479054772102021124),(127,8560194574892745916561),(128,981889732530290717),(129,74356059191786443801690215),(130,9076761955752708718744),(131,842274297670189182),(133,30238650376217),(134,255046176606053935253157068806),(137,42540407606810824912630437877121859680),(138,432362058781237270),(139,106113677910044),(140,95668316930076),(141,8523849757),(142,30226724541552235863285766),(143,9076870065234516426854),(144,106113677795356),(145,88520417607708),(146,106113677393948),(147,71637267522876469729304605),(148,106113677860960),(149,255044967753976259272541151238),(150,14295515160),(152,1031448572972048517),(153,138546787287068),(155,1139516820879122528),(157,436900846605951005),(158,117110270664806),(163,391843407506751513),(168,1515544),(170,8412580089356398903398),(172,74357387415906546045231206),(173,161631833481250),(174,161635054706722),(175,68727664902173),(176,117112149827753),(177,92919941062758),(179,100616656707686),(180,125355601207458),(181,7822243738904465031252),(182,74356059173761597918330983),(183,819750800968704103),(184,131407344418919),(185,8338770590665645785251),(189,1044928033289469991),(190,38387490355314592152010758),(191,128108474212454),(192,125356808839268),(193,571991241563529251),(195,140750441865342),(196,522470543092505875709088456759),(197,129205368479907),(198,16577388646),(199,1153060608197263456),(202,6913040445),(203,74357682694423255980834889),(204,8560320698775278100644),(205,12913288357382577635351),(206,1031445275377049801),(207,16040419431),(208,1112510068736827588),(212,324275667522994180),(213,531454995149824019),(214,37555072413775955084939704092934979686),(215,4501537032622934810643),(219,138548733771860),(220,139101174177888),(221,68726389776445),(222,7121271962752777142375),(223,1157531215495692317),(225,609131789255712101706524459154),(226,128106594902118),(227,869290396399943708),(228,564556274479148280457168953369),(229,39584431939588),(232,32039855012065095822385156),(234,1153027619761102944),(235,8412544028669179781145),(238,869299194036363292),(239,1139516819939467360),(241,128108473950310),(242,13221158997),(243,445890451997155354),(247,963862687757639735),(248,59380540940293),(251,68727664812117),(253,303128),(255,531457195313979417),(257,8389304349),(259,283758665985671174),(260,16577650790),(262,125907034890342),(263,69825297080375),(264,106115691405438),(265,2435217934402541772804),(266,905329640255856742),(267,106115691372670),(268,106115691307134),(269,106115691176062),(270,9076640358562769789097),(272,105015911309438),(273,105015911243902),(274,105015911112830),(276,105015642677374),(277,4442367696051702500049063127023644),(278,84119149797461),(279,1157553760048210074),(282,1153027620230922393),(287,117112149655684),(288,30529029805961730265759748),(289,108312768168068),(290,109412279795844),(291,116009349562500),(292,1744924),(294,32040113302515872644186118),(295,1153052360919990368),(296,1139539363417817184),(297,8744783623814426804356),(301,97926090784102505085403161),(302,68726725288027),(303,76473192148753622219956320),(304,1031448573240746153),(306,8560320698775009304709),(307,125907571351654),(309,53332421509152),(310,121509726716101),(311,140750441922729),(313,1139531664889733217),(314,179226167279687),(315,16576921702),(316,64684320575453436704866406),(317,118210990497894),(318,14362935495),(319,1328620170230988866),(320,131407411134566),(322,572016533216993353),(324,68916667762267005419028505),(325,1139539363417817116),(327,7896161326729886113815),(328,68727664812109),(329,574473397570495104068541816964),(330,131403384602726),(331,68725986926652),(333,101162318356581),(335,38085258972482824158412866),(336,117662039687254),(337,14295867554),(338,15906668763),(339,11274977308),(340,106115691405456),(341,7969961829224621981798),(342,120407396073604),(343,129203489095812),(345,8634067138275356352716),(348,1031442525658071142),(349,116559574630424),(350,1139541013222342803),(351,990910129816518752),(352,65894390228326215200850017),(354,1031441426146426982),(356,563009333827960868),(359,1031448573240443021),(360,4462672395830501794836356766302304),(361,56079925436446),(362,117110941614104),(363,77379443782593027605930080),(364,14295761061),(365,1017933926604660838),(366,105015910989950),(367,9445732879216514170973),(369,6778691657),(370,139103053766684),(372,1513262256791060552),(373,114912724066400),(374,114912455172192),(375,1071984266945257574),(377,171521921130416714869066388825007387590681),(378,6174761045),(380,9298122883533953269857),(381,1044961021927170211),(382,990910129817288800),(388,135255098613907),(389,981902380739747986),(396,1139536613565079654),(397,314456719542172238962275434500),(398,32039855012067844601454596),(399,74355948497810651966595173),(401,139102516682848),(402,68726255427661),(403,866596415396039959632423862327),(405,139102919336032),(406,8117540284311662231647),(408,130300517253180),(409,1783494180170465346),(410,1026926829255204964),(411,37783027526586366589157436),(413,1153027619828146272),(414,8781695138458540515430),(415,119311441764448),(417,119311441666144),(419,122609975935072),(420,119311307448416),(421,76473634884122190131232870),(422,122610244370528),(423,119310501748832),(424,8449509606301105332326),(425,8781618563517892575334),(426,977397680794959969),(428,990910679572824196),(429,572022031244861531),(430,7933059328928870760550),(433,572025880072536126),(434,968391031161602144),(435,8412670161898903371805),(437,76473302905780354835333222),(438,68726255427613),(441,50033483800605),(442,118781315506010375827144708),(443,16577388670),(452,4686026990258655608860),(453,1031444725486919776),(454,139103053766752),(455,1153056752993689695),(457,16577650814),(458,139103053717600),(459,141304224292990),(460,139103052759068),(462,139103053717532),(463,139103053651996),(464,67404698560750065298350153),(466,6013935835842967953412),(467,141300197212256),(471,122606217838688),(472,8191322758109136601190),(474,1135024216435138684),(475,436899746289000473),(476,1153052361390276734),(477,1153056760510529662),(478,1153056759436787838),(479,1153056760510791806),(480,131407344418943),(482,140754468815076),(483,141304156643425),(484,141300130111585),(485,1153060608130441318),(486,497712046936329903452184829977),(487,74357498213433237096063031),(490,1031442526262190243),(491,7933005282983690838118),(492,56631627522121),(493,8191345279406278180960),(495,9445732885816805687392),(496,7896161326732772384852),(497,9445723876418527690848),(502,7933045818124619472919),(503,125908175741030),(504,1139539913710534820),(506,139104060350560),(507,7896035226495378194534),(508,1058448727910678691),(509,1067478471247413351),(513,7382630477),(515,12886229020),(516,117106377965669),(517,135255702519910),(521,6789226047682825085001),(522,1139516820879122558),(523,1026926276546043977),(524,14295761080),(525,262473817026188621643373592582),(527,1135000025904070780),(529,1031432078150107238),(530,579423041922980350834729607318),(531,139098422247448),(532,104465886945382),(533,9076870068531105128550),(534,71939646556238516089069670),(535,106115691053182),(536,1022438076189417574),(537,1153052359242268774),(538,131407545745511),(540,8449599694789079015520),(541,124259244089446),(544,1067482317256614014),(546,2576118579381229348576132325228548),(552,131407546187980),(554,9445840969457875271776),(555,135250803048580),(557,68726658211932),(559,572013784035156027),(564,563005484933161020),(578,4686022498754461663263),(585,12953395363),(593,125908377215145),(608,563009333559263261),(623,4685950428515368869894),(627,16510525602),(640,531476438915391510),(641,16510107801),(642,141303285129407),(648,141304223744096),(651,141304224292960),(654,14499438098204019703812),(655,2435123356610873835524),(656,26575355910),(658,1783483732595408962),(660,27447771142),(665,26306920454),(669,56080864960542),(670,135255098327202),(671,59380406591561),(673,572024230804463647),(675,3252519),(678,1769972933713297474),(680,990910679573217442),(681,963874786412527767),(682,53330005188633),(683,3252551),(684,1463728159052103746),(688,1328614672068870216),(690,9076653869361651851427),(691,900808995714924616),(692,14499595754981800034340),(694,3542153209055986360324),(695,92369849565316),(699,869069574690450234974570872898),(702,1026909785281298532),(706,567488191557517318),(708,1067482317256614032),(709,963859390498111574),(710,105563989098628),(714,125908242702482),(719,572004985391734809),(723,2435217934402541649924),(727,819744202422255670),(730,117655663714311),(731,135255299866726),(732,125909316288644),(733,423386199433338905),(737,8560307181928007909478),(748,14832623771),(754,140754468642912),(769,69827176546398),(778,1062975420436652134),(779,3911115109378759573510),(782,1765480877145907206),(784,38387195238934610191040518),(790,14462819378017683824646),(792,15053020599040051159106),(796,262473817026188621641226010630),(800,837769594772832323),(801,4686026979262263967750),(807,262470491963644302907209203716),(810,69822948237350),(812,990910679707459686),(816,69827377815614),(822,70126147164364328548991108),(825,116559575195732),(829,1507365),(833,55531042054180),(835,128657491853504),(837,6174711827),(843,1053962173263970376),(846,135255299866787),(849,1053968221517553861),(872,12886286489),(874,53331481591837),(882,125355601207443),(883,13221142610),(887,135255098581139),(903,5839167556),(906,12349415587),(914,68727664844860),(918,1153060599606452297),(920,138551351525437),(924,129757943210147),(927,968378385771602070),(930,69822948237334),(935,38387305919409498479935494),(936,59380540940324),(941,106115422937242),(942,100063477383175),(945,67627213692964),(949,55531511914569),(951,6913040420),(952,454916894383218717),(953,486444290798067748),(955,486445391383535689),(957,968375087236694163),(958,53332488560672),(959,1053967671761666148),(960,15369511081),(961,6174728277),(963,752166013118111794),(964,12282306724),(965,69825901404230),(966,436896996301971481),(968,391847256133091353),(970,8255144021),(972,68726255427657),(973,531481387657117734),(975,563017030140657693),(978,47832447000584),(979,572025880072405054),(982,124259244064951),(984,531472590490353686),(986,563000536661000252),(989,129205166956698),(990,1076430138118160446),(992,83019436843093),(1000,130307900031163),(1001,69827377856604),(1005,563017030879158357),(1007,572010484829167638),(1010,69825901404198),(1011,69827176489022),(1018,53332018872349),(1019,117658348617879),(1021,204807),(1022,53332153114653),(1024,139103993372892),(1026,6510305365),(1027,7181475876),(1028,69827176489054),(1029,106115221422143),(1030,128657491853480),(1035,6376087637),(1037,105011884277863),(1038,12913153249393488076830),(1039,5704917069),(1040,2147688455),(1041,7248584739),(1043,4228112409),(1044,12953510052),(1050,1062975419295498403),(1056,68727664713805),(1059,1024059),(1061,436879402505281544),(1064,68726725247061),(1066,8389492795),(1072,900808995714433052),(1073,828762398336139292),(1074,9076761955202013356184),(1082,55531041751045),(1086,140754468692181),(1090,495452589698654230),(1096,74356907868128918665347224),(1097,53332622778400),(1098,108309143937125),(1099,68726725288021),(1101,572016533216960585),(1102,563009333827960900),(1103,68726255288380),(1105,3800421139085892444185),(1108,11275542612),(1110,4353895523839958917142),(1117,59380406312996),(1118,59380406591556),(1119,68726658211900),(1121,15369437347),(1122,572013784035156041),(1124,572025878662840349),(1128,68726389776420),(1129,1153027620029792439),(1132,69825901060151),(1133,125355198021660),(1135,135255635476684),(1137,14160724053),(1138,954856040809250900),(1140,1044961018638000213),(1141,140754468823269),(1144,900773256486223939),(1146,101167284011036),(1147,17181941965),(1148,138549337989244),(1149,105564459016338),(1154,15369281682),(1155,30831335029829486871388190),(1160,436900847075696665),(1161,314474553005932102049744535558),(1162,14831771733),(1163,4161200135),(1165,68726725189661),(1167,68726255222843),(1170,314472436758495417102151958534),(1171,8523849820),(1173,100066431017014),(1174,11342651420),(1175,1573017),(1177,4501537032623069241394),(1179,55531847458893),(1186,15052975561944064507934),(1187,7248584771),(1196,391847256401567769),(1197,130307900006554),(1201,968378385771602067),(1203,116004986986525),(1204,140754467610709),(1206,8560118005452542058641),(1207,35666521794946491247411209),(1208,531470389923471398),(1210,9076653869361651818659),(1211,8389435451),(1212,138553767493818),(1220,8389361693),(1222,8389402653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481672,get4 s2481672 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481672 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc0e485650c3d 0x75c31b8663042e 0x72603884e1078e 0x8c4331820b0301) (w 0x72409281d70c6e 0x7240df41818cc6 0x1c60c0866300e2 0x14a44898581064d)) (q (w 0x150c05c4181899e 0x76430f41bf822a 0x1c633180710393 0x7ac1de819f04ed) (w 0x2042f1419f8772 0x80c35741d780e2 0x75c03885e3010a 0x6c406f861e80e3))) (q (q (w 0xdec35780df80fe 0x198a0ebc6630392 0x187a06fc0df0392 0x10520e4c663066a) (w 0x23402489631036 0x734414802306ce 0x1a4435b811d0c6e 0x4443be87830f2a)) (q (w 0x37c35781c90bc6 0x1c436385bd03ae 0x124c46d40df8cc6 0x37c30f81c98cc6) (w 0x61cc800081bf 0x5720ebc39909dd 0x60c061837304fe 0xa8c35787e70caa)))) (q (q (q (w 0x7f4249867d056a 0x136c09b86370966 0x19340f9833b085e 0x145c0ec826f01ca) (w 0x198c03886c701be 0x15f20f5c61f0392 0xc6c10486ef0032 0x1dfc22587e70512)) (q (w 0xcac33e85bd03d6 0xcd42f181fd0926 0x10bc26d81370c6e 0x9bc072864d0676) (w 0x1b1c06f851703b2 0x187c0e4866300e2 0x1b1c06f851709da 0xeea038c66300e2))) (q (q (w 0x112419e40df8422 0x89403341c98896 0x14440eb41eb834a 0x9c621385e6844f) (w 0x11a213fc5110bc9 0x1e0c30d4289870e 0x11d41b48449049e 0x2ce0b280b28547)) (q (w 0xef20b2c1f90039 0xd1c1c9824f03d6 0x199c288872c83d7 0x48c05842cd8f32) (w 0x7ac42a863e8163 0x2c61a383430162 0x48c17682df09c5 0x8943c880670932))))) (q (q (q (q (w 0xe8c0cf81fd0446 0x11ac42a85bb0c7e 0x199c23580b10cbe 0x18a432e82cd0cae) (w 0x75c038892f0baa 0x50c269864e8163 0xb2422d84e304b2 0xc94235868b019a)) (q (w 0x11e416e80068247 0xe4c17082ed0916 0x24c0e541eb868e 0xf6c08480b9017e) (w 0x195c1a3834303d6 0x25c077811483d7 0x38412c81eb0cbe 0x11ac4bc812306d2))) (q (q (w 0x168405885110cce 0x18a432e82cd0ca6 0x2c649780710baa 0x3be166865302c9) (w 0x94417a843f016d 0x18a4277810b06d2 0x175423088bd04ae 0x199c2888071125e)) (q (w 0x197403880b101de 0x51a05bc2490163 0x151c32f805d02ba 0xccc1b482fd0286) (w 0x13a412584990ec6 0x7444f87250512 0x199c0fc846b0ca6 0x18a42ea8071003b)))) (q (q (q (w 0x17605b80b1125e 0x17602e85e50161 0x2dc02e85110039 0x175403886290162) (w 0xddc059401d925e 0x73c2a9810680bb 0x25e2058c9790442 0xd1c1bb81cf014a)) (q (w 0x24bc00e860d0162 0x245432f40a5844e 0xf640b381048163 0x1f0405740b3839e) (w 0x12a403b830a816f 0x21941d180b707f6 0x25b41ef407786ee 0x19c0e2816705da))) (q (q (w 0xef41df8229086a 0xa94059865700ee 0x73c02e80b109d6 0xdb433383770cbe) (w 0x24bc00e80a50cba 0x1eb202ec0710c1a 0xda4128844f11c6 0xdb4333805d049e)) (q (w 0x7403880a50cba 0x23ec034817680ef 0x59c161877b07be 0x13ac224843508ea) (w 0x8a403381cf00ee 0xd1c12783bd034a 0x19741b6866700ba 0x741bb860d00e2)))))) (q (q (q (q (q (w 0x73c20c405d814a 0x17400e860d00cf 0x246c033865c80bb 0x174288866708d6) (w 0x1834038801d014a 0x1761088234803b 0xebc1a6830301a9 0xe9c1de84a903da)) (q (w 0x9dc14083ba80d3 0x7e448f860a80ef 0x173c094808100ba 0x188c00e83a700e2) (w 0x2961d3818680bb 0x186419484970811 0x186c04b84b30b76 0x67a058c3a3068e))) (q (q (w 0x11ac42a860b0422 0x1c400e83a70162 0x2c40c386088163 0x188c02e801d074e) (w 0xcec00e81d900bb 0x2c600e842f074e 0x10ba059c39308a9 0x2c413740b78676)) (q (w 0x17600e805d074e 0x13bc03188f70545 0x741d385e509da 0x23dc228405d80ba) (w 0x76402e40b189da 0xe9c119405d803a 0x3be14a843281ab 0xe9c19d842f01a9)))) (q (q (q (w 0x96a00ec01d00ba 0x10041be83e90ab2 0x17612e82c9080a 0xf4c22d831d1139) (w 0x49c27740d584ba 0x106a083c8f709da 0xf4c44e845b021e 0x49e173845d04ba)) (q (w 0x122a0a3c0971159 0x5961738893071e 0x3ae07583ad0a01 0x48a0bbc92d0c19) (w 0x15540d4412386f2 0x1e2431481a98426 0x1ddc0a08143028a 0x175432983e70802))) (q (q (w 0x84c0e041eb88c2 0x7141e680c102ae 0x21d432b83e507d6 0x194c45d86830802) (w 0x169a060c4b308c2 0x194c0d441c18396 0x50c0a282e30397 0x1c540aa40c18182)) (q (w 0x30431481cf0f12 0x7403881eb04ee 0x3060bb85d50c1a 0x30606082490cb9) (w 0x130201fc52d007d 0x1fd20aac46b03f2 0x6c05f410d821a 0x50c1ff86d5021a))))) (q (q (q (q (w 0xf9c23081110ea2 0x43436885d4821b 0x5de14186530b42 0xe8c04789670761) (w 0x1ff448880b90cbe 0x17540bb837b0222 0xd2c32c41eb8da2 0x18a2110c2ff0682)) (q (w 0x88432f813d0f1a 0x1b442ea81eb0cba 0x199a0bbc17704ee 0x740388177131a) (w 0x3720bbc0c10c1a 0x9ac31c8617018a 0x64c04285d50222 0x122c32e847b032a))) (q (q (w 0x50c02983ff0eee 0x194c2d083e70ea2 0x195c173807108c2 0x2e41d2858c80a7) (w 0x3a412a807f0116 0xe8c23c800703fa 0xdbc1bf83d10916 0x194c09e8629076e)) (q (w 0x44413b82e708c2 0x1b442ea87710cba 0x3040bb865700a6 0x14e00e80710c1a) (w 0x20c083807f04a5 0x13b427784930596 0x306029801d072e 0x3ac1d4827501f5)))) (q (q (q (w 0x14742ad85330276 0x1a14066868b04ae 0x5540a181450b8a 0x12bc230837b0ea2) (w 0x3760aa81b6818b 0x7404080c1018a 0x13ba060c28300e2 0x21408340c5873a)) (q (w 0x7402983970102 0x3ae0aa808081d3 0x1c406080e90c46 0x3ac34940c1803a) (w 0x7403880e90182 0x1ddc06e80808183 0x3a400e84610182 0x1a2c03140c180e2))) (q (q (w 0x14742778369073a 0x12bc0f881ff0a66 0xfe28e803e81bb 0x6a007c00f0351) (w 0x6e06a80bd06fa 0x2f62c283750a65 0xa1c019817b0f35 0x212c00d80390506)) (q (w 0x84c00780bd021e 0xf9c1ff801d095e 0x774067401b80e2 0x8441bb81d3043a) (w 0x1f404382ae8067 0x10ba05ec4930073 0x50c06e40cf8242 0x173c304860b0ea2))))))) (q (q (q (q (q (q (w 0x114c05e860f0b2e 0xe5c2768441030e 0x251c3be810c81ab 0x41c16a8111005a) (w 0xda422983e701aa 0x30423a84af09de 0x23dc2768071003a 0x8e206ac053072e)) (q (w 0x33e0ec8233019e 0x27631181d90139 0xa9a04dc8970135 0xf9c016800f0036) (w 0x74257809b128e 0xcc324400f80e2 0x76444b88f50492 0x6c44b82a68037))) (q (q (w 0x5040a18145001e 0x118404e88d112ee 0x1c402980c101aa 0x76414d400f803a) (w 0x3c0aa84610c46 0x1c406a8053003a 0x161f58004801f 0x6e30c80450c65)) (q (w 0x100443a83eb0351 0x71a016c4610ee6 0x8440778237022e 0x153408785328067) (w 0x1d8c403805d0522 0x176091846b04ba 0x227c45f829703a1 0x97402e81450322)))) (q (q (q (w 0x1e1a02ec12308d6 0x182c1b584b3034e 0x41a04ec0bd0c12 0x86c02d809d0876) (w 0xeec06f83bf03fa 0xf2c0c380b108ea 0xe5c27684ef0596 0x3c13b8053003a)) (q (w 0x50c0a281a880b7 0x2761418685005a 0x1a4a05ec2170851 0x4cc230809d0a7e) (w 0x9242d8409d8bce 0x644403829e8183 0x122c093833706fa 0x974060805d05ce))) (q (q (w 0x27444b809b128e 0x74230808111ea 0x2f40ec807100b6 0x1aea02ec053001e) (w 0x1a4c12583d7045a 0x11841bd876b019a 0x1bc12a80048137 0x107c20288070802)) (q (w 0x1634285c50282 0x263404d80850ce5 0x3c038805b003a 0x51401f409b80ba) (w 0x1a2c01680bf0286 0x1aea016c11106f6 0x2e404780970022 0x1714141802d0d66))))) (q (q (q (q (w 0x6c2008c1110d0a 0x1a4c173848b000a 0x7642f3863b0022 0x26c4c68461017a) (w 0x174029800f003a 0xa9a002c07100b6 0x188c235889702aa 0x74038805b000a)) (q (w 0x123c3ae8240800b 0x6a007c8bb0802 0x7640444011810a 0x762a6861c8037) (w 0xd0416080090385 0xb617f820904f6 0x83c3a2818907d9 0x1e24306403f8402))) (q (q (w 0x2a42b340538282 0x176249812c80b7 0x12044c1d90769 0xf0204dc1f91192) (w 0xcf40e485c30346 0x145c00284ed013b 0x7541b340bd838a 0x10b205fc517039a)) (q (w 0x1e9c27e83a308f2 0x5142b640c1899e 0x22c2b340cd87fe 0x147a06ac49300fe) (w 0x15a431640dd830a 0x144a388050ec6 0x1c206fc07108c2 0x17640c540e98ede)))) (q (q (q (w 0xfa403240eb8f76 0xdd2032c00500e2 0x84c0e0856b040a 0xffc0a182b705d2) (w 0xf9c3a881f10916 0x1c4256846108fe 0x10c12340ef800a 0x2640d6829d060e)) (q (w 0x3ee0e2834304f6 0xf9c3a880cd0915 0x14038846108fe 0x41e1718070819b) (w 0xf440fe81090461 0x72a084c74f124a 0x197406f8143028a 0x1b442ea80d30082))) (q (q (w 0x168432b860d0cbe 0xc0d980710ca6 0x7ec0744041800a 0x20c2b3858b0142) (w 0x2d400280030926 0x37a050c04100f6 0x2842cb88a903f6 0x1fec2c740a1816a)) (q (w 0x43433d80de821b 0x43602081d90142 0x82420083e50a79 0x764249807108c2) (w 0x3a60ec867b01d2 0x43407482a10d55 0x10400280030926 0x50c0a281c08083)))))) (q (q (q (q (q (w 0x182c016861901be 0x34c078827b007e 0x183c2cb861b0b9e 0x1c405080410c26) (w 0x1400181b3095a 0x2a447d8178805b 0x1e2c0e280af02ce 0x30c292855704ea)) (q (w 0xc84265831f03fa 0x195c32984ad00e2 0x1f7a020c1cf000a 0x10432f83ab012a) (w 0x16843298805126e 0x1c42308005095a 0x10420c865c8083 0x18a40e786d10baa))) (q (q (w 0x24aa020c02d0c1a 0x132c2e84045808a 0x3742234095807a 0x9640be81430c9e) (w 0xbdc45e84850802 0x1fd41bd84970936 0x12b44a38805126e 0x2860388461000a)) (q (w 0x1f43a880490acd 0x218c4148141029a 0x76403884610142 0x1d4413c40a98926) (w 0x218c414814100fa 0x1140ec80a90142 0x28603884610926 0x166c2d4878b0429)))) (q (q (q (w 0x1403880a1005e 0x1fc04585ae805f 0x16a050c4930c66 0x124c3a880af0092) (w 0x126414814d0282 0x1d44057807304f1 0x28441481410092 0x124c0ec8045005e)) (q (w 0x186a017c07108c2 0x18240238011045a 0x7f43de811e8023 0x6341fb897504f6) (w 0x4d400887510ec6 0x1b94011856f0272 0x18240e688290282 0x1184020802f0c26))) (q (q (w 0xb400284ad00e2 0x92c1f280fa8023 0x118420284010ec6 0x8e00284ad00e2) (w 0x91c12580430539 0x82444888bd060e 0x6cc23083430132 0x1ec2016c1c500e2)) (q (w 0x16ec04b83b305a6 0xf34016865f005f 0x183432b865301de 0x12b4497801104e2) (w 0x225415f402d800a 0x129406b404185fa 0x5cc1fc825f0782 0xb64045835902c6))))) (q (q (q (q (w 0x71421884f1054a 0x197c2cf80cd0c7e 0x19741a483950082 0x11844978271005a) (w 0x183432b801100e2 0x1d42016c0050cce 0x10e038846100a6 0xd4c02881a50781)) (q (w 0x414022c1c50b86 0x10c2148167031a 0x24bc002860d039e 0xb632b802d0c52) (w 0xdcc200887501f9 0x6c403e8141117a 0x10e2c5864b00de 0x10c32a8157003d))) (q (q (w 0x71405e80f50c96 0xcec154849308c2 0x14038891703b2 0x145c1e5826f03fa) (w 0x21d415a8240803f 0x50400983730802 0xc1c0d8840b00fa 0x7cc0c140138412)) (q (w 0x91400c8445010e 0x244104811f0026 0x19543a2868f02ae 0xf2c00f864512b2) (w 0x9c4320891701de 0xaa40fe80b103be 0x124c0ec833b04de 0x14256807108c2)))) (q (q (q (w 0x4428b832b0366 0x4041cc4013805a 0x13b4377895b0fa2 0xfc30583c509de) (w 0xcac256820904f6 0x6628b83cb000a 0x3bc00c89690c35 0x184c30781b904e2)) (q (w 0xb400885170026 0x6619180628027 0xb400885170026 0x92c1b480548027) (w 0x8435d88bd0f06 0x20c03c88f9083e 0x4a4040834f0096 0x7e18681d908c2))) (q (q (w 0x860ec867b0045 0x3bc010802f0d75 0x12b4038801f04e2 0x1a140168011000a) (w 0x7e00986930c46 0x7c011c0890d65 0x4e01680130c46 0x32432781e7035d)) (q (w 0xdcc45e825904ae 0x136c0f980650306 0x2840fe80e50c4e 0x9bc2cd862b10c6) (w 0x1c42308517026e 0x4c0088005095a 0x158200fc02d03b2 0xffc245815b04ae)))))))) (q (q (q (q (q (q (q (w 0x11843a881430fca 0x1c41f3800508fe 0x1a4c31d8215019a 0x4c0168011003e) (w 0x234c0ea8000803f 0xc8c28b81cd017e 0x4c00f86230c12 0x197a000c011005a)) (q (w 0x197431480030876 0x444d83cb020e 0x199c1e4807108c2 0x41c32e8067000a) (w 0xb8c00040118002 0x1184142401380e2 0x6aa00fc00500e2 0x148428e854702ba))) (q (q (w 0x1e9401d802d8a66 0x42c2c6865f025e 0x22c03f82490082 0xe542d086530c52) (w 0x9c400f80130cba 0x4423086670da2 0x12b403880010c1a 0x4c32e8067000a)) (q (w 0x17433940118c1a 0x4429f88a9016a 0x4e03884610002 0xc07889070211) (w 0x122c23e8947003e 0x11841738005095a 0x5ac414402f80e2 0x7c15d802f0142)))) (q (q (q (w 0x118400081d90a7e 0x4f4050403f80e2 0x7c01f805d005e 0x118400081d90a7e) (w 0x1184411402f80e2 0xb401d828c807f 0x12b400180f10a76 0x5a2020c5cf0052)) (q (w 0x104304882905de 0xa4017843d007e 0x7c4a3848b08f2 0x14038846105ce) (w 0x4c00880010506 0x118429f80188027 0x4c28b800100e2 0x14fc01140138022))) (q (q (w 0x118400880130c46 0x922000c00100e2 0x133c3ed865d0136 0x40388461000a) (w 0x1c40dd87248023 0x4e0028001099e 0xd0c07d84a70555 0x6fc04780970cbe)) (q (w 0x662ea84ad0c52 0x59c10f80450fed 0x4c00c8429015e 0x1c9439880e10496) (w 0x118432e891b0cae 0x426784e100e2 0x24bc20480050022 0x1400084cf00e2))))) (q (q (q (q (w 0x105c32e40118c1a 0x1c400884090002 0x460028001099e 0x1f6c009c3c700c5) (w 0x1c200cc4cf09c2 0x1400084cf0e4a 0x7c0fc8080803f 0x133c0de40238002)) (q (w 0x13fa017c0050002 0x8c40fe80c309be 0x133c2c780210bc2 0x7e40ec8125005e) (w 0x400284ad003e 0x25c04981808043 0x840df87fb007f 0x23d43e98371128e))) (q (q (w 0x7e4092802f042a 0x12b40388461003e 0x7640028001099e 0x18bc01f81be803f) (w 0x7d4017864500b2 0x1f4c392812506e2 0x16a433585db1236 0x6426784ad003e)) (q (w 0x1403884610002 0x64066401f83b2 0x1403884610002 0x202c0604021803e) (w 0xbe09281c50686 0x7e4017828f037d 0x177c010821509ca 0x12b40ec801f0d1a)))) (q (q (q (w 0x11840008019099e 0x182200fc00500e2 0x440e681bf007e 0xdc4267891b0c1e) (w 0x425687d30b2e 0x860388461000a 0x6fc048867b001d 0x38412c891b0c12)) (q (w 0x12b43e9838306e2 0x18642e78021099e 0x1c423080010032 0x44011801f000a) (w 0x3c1058230801f 0x7d4305891b024a 0x173c01084cf0e4a 0x44011801f0c32))) (q (q (w 0x1c423080010032 0x1024038400f800a 0x3c0028001099e 0x1f447281b0801f) (w 0x118439281f90a7e 0x1400084cf00e2 0x102400881d9001e 0x1400084cf00e2)) (q (w 0x7e43cc82a68023 0x1c400780110e4a 0x60028001099e 0xb2002c0ff0155) (w 0x22c1ac400f8216 0x1e9c176832c8023 0x178200cc1fd0552 0x764304401f88be)))))) (q (q (q (q (q (w 0xff4000402191ea 0x103c13481128047 0x1ac01b81e3029e 0x844034402d8002) (w 0x139426a860a805f 0x11940fc802d005e 0x46c13b898d074e 0xb600080370492)) (q (w 0x13c124845302bd 0x4267860d029e 0xa0423b402f805a 0x13c207805f04d2) (w 0x9dc01b81e3029e 0xcc4027403f8002 0x41c0860d029e 0x9a413682be8083))) (q (q (w 0x53c01f840f04fa 0x4035803703c6 0x9240fc80410c1a 0x1542016c02d005e) (w 0x6640b1831704da 0x103c162817904d2 0xdc0f1814f03b2 0xb433386230002)) (q (w 0xbe3c08000805b 0x241201fc3691311 0x106414800100fe 0x2021c4370001) (w 0x53c000404584c6 0x1261f98000808f 0x2028c4110001 0x11cc0004053881a)))) (q (q (q (w 0x1660a5800080ab 0x202dc1530001 0x103c000405d8292 0x196238800080bf) (w 0x2033c2650001 0x230c00040699002 0x1c6167800080d7 0x2039c8e90001)) (q (w 0x1a8c0004079833a 0x2461f880008113 0x204dc66d0001 0x241400040a18e72) (w 0x9601280008153 0x2055c4a30001 0x165400040af906a 0x2d621180008163))) (q (q (w 0x205ec2b90001 0x8c08e40bf82fe 0xde01b80008047 0x2027c04f0001) (w 0xc6400040c183c6 0x32609880008187 0x204fc09f0001 0x9c00040cd8716)) (q (w 0x34e4758000804f 0x206bc6150001 0x1a7400040dd8b6e 0x38615e800081bf) (w 0x2072c2670001 0x10e400040e982b2 0x3d6130800081df 0x207dc18f0001))))) (q (q (q (q (w 0x65c00040fd841a 0x41e17d80008203 0x2084c3510001 0x44c000410d87aa) (w 0x44e1f78000821f 0x208bc2930001 0x1fc2c640018b72 0x3a208fc08b023b)) (q (w 0x90a074c18d039e 0x40402f412181be 0xb9c0804123809e 0x49e270802c8203) (w 0x4a6249807f0485 0x2241c8806704e6 0x30401b805300ca 0x4b6023802d016a))) (q (q (w 0xc01b843b0c35 0xb42096c12d0c12 0x222098c301067e 0xe5417e813100d2) (w 0x30c03282b28267 0xe5406b80cd0692 0x4bc01d800e81af 0x25c124811d0176)) (q (w 0x4a432b865f0b42 0xdc06080b500ce 0x6c2007c0d7095a 0x4cc213800f03c2) (w 0xb4096832301ae 0xb409683230c52 0xb4096832305b2 0x30401b8122801f)))) (q (q (q (w 0x41c11f80dc8077 0x48205dc0bf01ca 0x19404483010612 0x19c023804f016a) (w 0x1a5a033c0370182 0x21f4229811102ca 0x13b406280d311ee 0x2ec033860d072e)) (q (w 0xf42ea406784ee 0x19e13f806704ee 0x23c2007c00f005a 0x8f4001867506ba) (w 0x226007862b0476 0x1a1404483230ca5 0x1a14033800f024e 0x44a007c127001e))) (q (q (w 0x9e007813d004e 0x15403282db11bd 0xb40c68037004e 0x19446f400f801e) (w 0x214007402780aa 0xb60f78608801f 0x19602a80650d0d 0x13c4034805511bd)) (q (w 0xdc05f809c80cf 0x7dc00780128113 0x11c0274013899e 0x2760098623009f) (w 0xb9c31180470075 0x27400980890d26 0xde449340138412 0x3c1f082f90077))))))) (q (q (q (q (q (q (w 0x20c2b740138026 0x186204ec06b00f6 0x2a402840bb801e 0x13c41b483150496) (w 0x14601b82090dde 0x14a430786310499 0xb9c014848b08fa 0x14422980890c26)) (q (w 0x2ec104803d01e2 0x1824017802d005e 0x140a009c013005e 0xc2c5806b0412) (w 0x1ac04185af00d6 0x4e00981db00f6 0x195a028c0d30515 0x197c10480890202))) (q (q (w 0x13c02f86290006 0x183401b80c1008e 0x36c31140038026 0x2032009c02f0176) (w 0x1ff4073408985ca 0xd5421283390222 0x39404180ad007a 0x37c1de82ad0436)) (q (w 0x364184836106be 0x34c47b83690112 0xe5c017806309de 0x9dc00780370026) (w 0xbc418940138006 0x17c125865d0952 0x3c01b80470182 0x784035853c807b)))) (q (q (q (w 0x9dc01e80370102 0x37201ec0130006 0x19741bd830f05e2 0x11c05a824b001e) (w 0xc01e82770c1a 0xecc08a40038026 0x6fa009c0970b76 0xdc426781810126)) (q (w 0x1da01ec4650fa6 0x26432f4077885e 0x1b442ea84070026 0xdc012800f0cba) (w 0x18a402380c1001e 0x1972009c003005e 0xe143e94093805e 0x3c02784530126))) (q (q (w 0xbc33340138026 0x45c03640138026 0xbb400c80e301ca 0x16243e8895b004a) (w 0x1843e9860b06d2 0x14c02f82c708ee 0x119409284ad006e 0x2a200cc60f001e)) (q (w 0x2ec00c805380fa 0x25c4b787a48033 0x2042e7803d0e1e 0x184c2cb860f095a) (w 0x6605d8019017e 0xf60f0806b080d 0xc00980190102 0x6608d80130c12))))) (q (q (q (q (w 0x1860ed806b11f1 0x4e00980190c45 0x43c07f807708ed 0x17c16383a703b2) (w 0x13c0608037008e 0xa0421580388033 0x17c163827708ee 0x13c0608037008e)) (q (w 0xe140fc87b480db 0x11c02f824b00da 0x6432e80c1006e 0x1b600780030026) (w 0xe9c42380330c15 0x3c1d380630406 0x4c036803d0067 0xcc32e82030006))) (q (q (w 0x1b400780030026 0x18c10180808067 0xca01ec00f074e 0xf432e82030102) (w 0x3c00180130066 0x188c00c86668067 0x4e00180130066 0x10aa00cc51703ad)) (q (w 0x5cc282822b094a 0x34415681ed00ba 0x13bc27886870012 0x30c060839900d2) (w 0x32a019c0370192 0x34c406403d80aa 0x1761958517007a 0x234019406d805e)))) (q (q (q (w 0xdc004802501ca 0x19402380c1001e 0x82432f4009809e 0x2431f83cf0b3e) (w 0x30401b86d1084e 0xc009806d0c52 0x13bc1c680268013 0x13c00482770a22)) (q (w 0x1832004c0030026 0xc009800900da 0x424025809e8007 0x73c05e81048013) (w 0x240c6816701d2 0x3e02884ee8013 0xc00480fd0c19 0xac4068822e8007))) (q (q (w 0x4e01782a68013 0x36c012c02f0c45 0x81402b40138026 0x198423f88410916) (w 0x23640014027899e 0xc23280268067 0xd1c2dd861a804f 0xe9c108819f0746)) (q (w 0x186442a860b004e 0x119401785cf0b2e 0xde12482830042 0x188a025c0531051) (w 0x4c025802f006e 0xde4c680138102 0x73402180470009 0x2ac01186b2800b)))))) (q (q (q (q (q (w 0x171400980050c76 0x1601b85e70c46 0x1aec05587fd0d65 0x188c0098037000a) (w 0xdc0304005806e 0x10bc1de4005800a 0xe9c1a3839305ae 0x1e41b489270692)) (q (w 0x46c0094037800a 0xeec10c816e809f 0x1134224813f0146 0x1341f140518006) (w 0xbac00a404d8532 0x22c0578051009a 0x4425383030162 0x33402280ef0342))) (q (q (w 0xfc1d380ab0692 0x4c01b8035009e 0x1862008c003000a 0x80c0094035805e) (w 0x14009c3a700c6 0x4a008c011009e 0x440278005010a 0x205c2bb881c800b)) (q (w 0x12bc3f38809104e 0x1401240118006 0xe6c1c8880c800b 0xde1b480668027) (w 0x203401980090c15 0x13c403480550042 0x3ac01c400989de 0x84019880d0c16)))) (q (q (q (w 0xbc00482e5073e 0xaba004c04b000a 0x4c03f809100b2 0xb402280790116) (w 0x4e00280ab0082 0x44441080230c11 0xb60048035005e 0xb401ac02f0b9d)) (q (w 0x1ff4063802a805b 0x44405c86190c16 0x25400f85d28057 0x1bc03a875b0056) (w 0xbc414805b011a 0x24009802d0366 0x2032004c003000a 0x34c47b80ab10fa))) (q (q (w 0x222009c005072e 0x34c47b84ef019e 0x1ff431a401f872e 0xbc2da85cf0046) (w 0x3641af80f30726 0x34c0098063003e 0xe5c277818711ee 0xc00284af0012)) (q (w 0x4e19180048013 0x232016c81f0805 0x13b406980e10016 0x145c01e80130656) (w 0x1600280090032 0x260ed802f0139 0x743104005800a 0xd6c44d846708b2))))) (q (q (q (q (w 0x184c00184b508fe 0x1d3c07688928017 0x119c22c86210c2e 0xd6c173889b0052) (w 0x4e00184b508fe 0x3e41ab85291289 0x133c3f388090fa6 0x207200cc00308ca)) (q (w 0xc23f860301ee 0x1c5403e8860803b 0x184a014c00503b2 0x6c201cc005005e) (w 0x6c4c6807d0152 0xa4309401b89c2 0x25c4424029800a 0x11fc2cb85cf0032))) (q (q (w 0x84014802f0006 0x1822010c0810036 0x46c010403d805e 0x165c307800a8043) (w 0x92005c005005e 0xf4010800b00da 0xe8c0a3861a8017 0xbc108819f0166)) (q (w 0x182a010c003074e 0xe42578021005e 0x11c0d840218006 0x6c01081510b9e) (w 0x8601e800b108e 0xa406a80230d19 0x142d486130bb6 0x8601080248053)))) (q (q (q (w 0x13bc1b483b7003d 0xa40058021072e 0x2dc137401f806a 0xcac40681d9074e) (w 0xe9c01080d311ee 0x2401e800b003e 0x1ec035858a8013 0x22005c1db0106)) (q (w 0x1bc015401f8096 0x132c08184e708ae 0x1ac01781b3012a 0x24414805b039a) (w 0x1430940218006 0x7c0fc879e8053 0x8430d402b899e 0xbc01488c50c46))) (q (q (w 0x7e001802b003e 0x1403d806b0acd 0x160048083039a 0x132c053816d1051) (w 0x2a010c0030012 0x7c0028021118a 0xe5c01240058006 0x6c0048187000a)) (q (w 0x46c0254005800a 0x294004400b8012 0x17431180050016 0x9a002c005005e) (w 0x180c1d982071146 0xec00c8363108e 0x12d42d0847f099e 0x1f9a004c0050006))))))))) (q (q (q (q (q (w 0x3440f681fd0712 0x13c401980650c7e 0xf243c483990c52 0x19740048667001e) (w 0x11c2ea86530492 0x1832004c0050006 0x26004800b800a 0xc0406f8131002d)) (q (w 0xe541fa8065023e 0x194c05586570026 0xc004811b0cce 0x43432f400f800a) (w 0x73c0b08413023e 0x140558657001e 0x7f439f400f8006 0x18a432f808f0fce))) (q (q (w 0x8c3fe80b90f2a 0x242d0811106f6 0xc2ea800f0cba 0x6d44994013800a) (w 0x12d420e87e70022 0x1cc321800308fe 0x11fc01682830086 0x190c00e40118006)) (q (w 0x42c00886571146 0xb402385a10ca6 0x3c32e85d50012 0x14001801308fe) (w 0x243c486288013 0x143068005008e 0x22c06f811c8013 0x4ac32f839305fe)))) (q (q (q (w 0x195c2d086530c52 0x3e00180050156 0x58403f80010951 0x183400783770116) (w 0x600285d50012 0x37c02f82f10dcd 0x197402384070092 0x197a007c0050002)) (q (w 0x1241c9805f03ca 0x11c0218407001e 0x1400480010cba 0xc1401b8310801f) (w 0x197c1c9889105e2 0x195c01883550256 0x199c3c48629001e 0x194c004804701b6))) (q (q (w 0x432e85d50b42 0x143068003000a 0x15dc0cd8910801f 0xdec3be88050172) (w 0x3c08887fd0daa 0x194c00480010cba 0x1400184af0baa 0x7f40ab89708003)) (q (w 0x92c3e883f90626 0x3d4050805f08ee 0x12402384af0086 0x1c4006400f8006) (w 0x1c18281e9002a 0x4fc1c9817101be 0x228c0ba865f07f2 0x3c32b809b0742))))) (q (q (q (w 0x1240b983690232 0x18a4203808710a2 0x9243c481b10cba 0x199c23288470c7e) (w 0x17540048047044e 0x183400280030002 0x144407d4007800a 0x3e0028009001b)) (q (w 0x195c1b282f30cbd 0x1425786530062 0x2ac30640038006 0x13a424b83870006) (w 0x199c0fc846509ca 0x42ea8009001e 0x199a001c005000e 0xc32e8203001a))) (w 0x140048001000e 0x400286d08003 0x16 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h24 h28 h44 h52 h56 h58 h60 h64 h74 h89 h90 h94 h122 h125 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u86 := (R u22 Z1076 22)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u22 Z1186 22) 24) 56)
  have u20 := (R u56 (R u24 (R u22 Z1195 22) 24) 56)
  have u32 := (R u56 (R u24 (R u22 Z1197 22) 24) 56)
  have u8 := (R u56 (R u24 (R u22 Z1198 22) 24) 56)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481672 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1566,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3974⟩,⟨(R u90 (R u74 Z478 74) 90),Z1817,(R Z2832 u23 23),Z4093⟩,⟨(R u71 Z745 71),(R u121 Z2096 121),(R (R Z3235 u64 64) u191 191),(R u71 Z745 71)⟩,⟨(R Z1022 u88 88),Z2345,Z3757,(R Z1022 u88 88)⟩⟩,⟨⟨(R u65 Z68 65),Z1592,(R (R Z2619 u52 52) u179 179),(R Z3994 u20 20)⟩,⟨Z523,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4122⟩,⟨Z798,Z2170,Z3322,Z798⟩,⟨(R u71 Z1172 71),Z2377,(R Z3909 u32 32),(R u71 Z1172 71)⟩⟩,⟨⟨Z182,(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),Z4051⟩,⟨(R u74 Z583 74),(R Z1931 u166 166),(R u121 Z3036 121),Z4148⟩,⟨Z864,Z2251,Z3449,Z864⟩,⟨(R (R Z1365 u28 28) u155 155),Z2414,Z3929,(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z330 71),Z1750,(R u56 (R u22 Z2766 22) 56),(R Z4072 u32 32)⟩,⟨(R (R Z678 u10 10) u142 142),Z2011,Z3158,(R (R Z678 u10 10) u142 142)⟩,⟨Z945,(R u101 Z2307 101),Z3663,Z945⟩,⟨(R Z1445 u124 124),Z2486,Z3952,(R Z1445 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1577 u23 23) u32 32),Z2579,(R Z3982 u20 20)⟩,⟨(R u90 (R u74 Z485 74) 90),Z1831,(R Z2856 u120 120),Z4101⟩,⟨Z758,(R u121 Z2109 121),(R Z3259 u125 125),Z758⟩,⟨Z1060,Z2353,Z3854,Z1060⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1598,Z2643,(R Z4035 u32 32)⟩,⟨Z535,(R u101 Z1895 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4131⟩,⟨Z803,(R (R Z2193 u44 44) u171 171),Z3328,Z803⟩,⟨(R u57 Z1250 57),Z2386,Z3915,(R u57 Z1250 57)⟩⟩,⟨⟨Z186,(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),Z4056⟩,⟨Z605,(R u101 Z1938 101),(R u121 Z3040 121),Z4157⟩,⟨Z894,Z2260,Z3505,Z894⟩,⟨(R Z1390 u89 89),Z2435,Z3937,(R Z1390 u89 89)⟩⟩,⟨⟨(R u71 Z365 71),Z1755,Z2770,(R Z4078 u32 32)⟩,⟨(R Z702 u94 94),(R Z2033 u8 8),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z702 u94 94)⟩,⟨Z958,Z2329,Z3670,Z958⟩,⟨Z1487,(R u57 Z2493 57),Z3959,Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1583,(R Z2592 u122 122),(R Z3986 u20 20)⟩,⟨Z496,Z1849,(R u57 Z2921 57),Z4108⟩,⟨Z771,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3293,Z771⟩,⟨(R u24 (R u22 Z1087 22) 24),Z2361,Z3896,(R u24 (R u22 Z1087 22) 24)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1653 u88 88) u94 94),Z2676,Z4040⟩,⟨Z543,(R u101 Z1901 101),(R u60 (R u57 Z3002 57) 60),Z4135⟩,⟨(R u1 Z814 1),Z2214,Z3382,(R u1 Z814 1)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2394,Z3921,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨(R u22 Z264 22),Z1726,(R u101 Z2742 101),Z4064⟩,⟨Z635,(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57),Z635⟩,⟨Z906,(R Z2272 u124 124),Z3612,Z906⟩,⟨(R u90 Z1423 90),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3943,(R u90 Z1423 90)⟩⟩,⟨⟨(R u1 Z398 1),Z1765,Z2784,Z4085⟩,⟨(R u7 Z716 7),Z2064,(R (R (R Z3209 u94 94) u122 122) u125 125),(R u7 Z716 7)⟩,⟨Z969,Z2335,Z3696,Z969⟩,⟨(R (R Z1499 u89 89) u125 125),(R u121 Z2519 121),(R Z3965 u32 32),(R (R Z1499 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z1588,Z2613,(R Z3990 u20 20)⟩,⟨Z509,Z1866,(R u57 Z2925 57),Z4117⟩,⟨Z788,(R u74 Z2156 74),(R (R Z3311 u120 120) u124 124),Z788⟩,⟨(R (R u22 Z1101 22) u150 150),Z2371,(R Z3900 u20 20),(R (R u22 Z1101 22) u150 150)⟩⟩,⟨⟨Z141,(R (R Z1658 u88 88) u94 94),(R (R Z2694 u120 120) u124 124),Z4045⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u37 Z1907 37),(R u57 Z3012 57),Z4142⟩,⟨(R u65 Z847 65),Z2220,Z3388,(R u65 Z847 65)⟩,⟨Z1358,Z2408,Z3925,Z1358⟩⟩,⟨⟨(R u71 Z319 71),Z1732,(R u56 (R u22 Z2757 22) 56),(R Z4068 u32 32)⟩,⟨Z652,(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),Z652⟩,⟨Z932,(R u37 Z2290 37),Z3635,Z932⟩,⟨(R u90 Z1431 90),Z2474,Z3947,(R u90 Z1431 90)⟩⟩,⟨⟨(R u65 Z424 65),Z1791,Z2806,Z4089⟩,⟨(R u7 Z725 7),(R u57 Z2076 57),Z3231,(R u7 Z725 7)⟩,⟨(R Z1018 u88 88),Z2341,Z3753,(R Z1018 u88 88)⟩,⟨(R u22 Z1520 22),(R u121 Z2532 121),Z3970,(R u22 Z1520 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1569,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3975⟩,⟨(R u90 (R u74 Z480 74) 90),Z1818,Z2843,Z4094⟩,⟨(R u71 Z746 71),(R u121 Z2100 121),(R (R Z3236 u64 64) u191 191),(R u71 Z746 71)⟩,⟨(R u22 Z1028 22),Z2346,Z3820,(R u22 Z1028 22)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1594,Z2633,(R Z3997 u20 20)⟩,⟨Z525,(R u101 Z1890 101),(R u121 Z2936 121),Z4123⟩,⟨Z799,Z2185,Z3324,Z799⟩,⟨(R u71 Z1174 71),Z2382,(R Z3910 u32 32),(R u71 Z1174 71)⟩⟩,⟨⟨Z183,(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z4052⟩,⟨Z597,(R u101 Z1934 101),(R u121 Z3037 121),Z4152⟩,⟨(R u22 Z871 22),Z2254,Z3469,(R u22 Z871 22)⟩,⟨(R (R Z1366 u28 28) u155 155),Z2418,Z3930,(R (R Z1366 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z331 71),Z1752,(R u56 Z2767 56),(R Z4073 u32 32)⟩,⟨(R u74 Z683 74),Z2022,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u74 Z683 74)⟩,⟨Z947,(R u101 Z2311 101),Z3665,Z947⟩,⟨Z1447,Z2487,Z3954,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1580,(R Z2588 u122 122),(R Z3983 u20 20)⟩,⟨(R u90 (R u74 Z486 74) 90),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4102⟩,⟨Z759,Z2112,(R Z3260 u125 125),Z759⟩,⟨Z1067,Z2356,Z3866,Z1067⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1604,Z2644,Z4036⟩,⟨Z538,(R u101 Z1896 101),Z2999,Z4132⟩,⟨Z804,(R (R Z2194 u44 44) u171 171),Z3351,Z804⟩,⟨(R u57 Z1251 57),Z2388,Z3916,(R u57 Z1251 57)⟩⟩,⟨⟨Z187,Z1712,(R u101 Z2732 101),Z4057⟩,⟨Z609,(R u101 Z1939 101),(R u121 Z3041 121),Z4160⟩,⟨(R u90 Z899 90),Z2262,Z3506,(R u90 Z899 90)⟩,⟨(R Z1391 u89 89),Z2439,Z3938,(R Z1391 u89 89)⟩⟩,⟨⟨(R u71 Z367 71),Z1758,(R u22 Z2771 22),Z4079⟩,⟨(R u7 Z710 7),Z2048,(R (R Z3205 u122 122) u125 125),(R u7 Z710 7)⟩,⟨Z961,Z2330,Z3690,Z961⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R u57 Z2497 57),(R Z3960 u20 20),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1584,Z2594,(R Z3987 u20 20)⟩,⟨Z499,Z1859,(R u57 Z2922 57),Z4112⟩,⟨(R (R Z779 u8 8) u32 32),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3294,(R (R Z779 u8 8) u32 32)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z2365,Z3897,(R u24 (R u22 Z1088 22) 24)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1654 u88 88) u94 94),Z2677,Z4041⟩,⟨Z545,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3003 57) 60),Z4138⟩,⟨(R u1 Z823 1),Z2217,Z3384,(R u1 Z823 1)⟩,⟨Z1341,Z2401,Z3922,Z1341⟩⟩,⟨⟨(R u22 Z267 22),Z1727,Z2753,(R Z4065 u32 32)⟩,⟨Z644,(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57),Z644⟩,⟨(R u90 Z910 90),(R Z2273 u124 124),Z3613,(R u90 Z910 90)⟩,⟨Z1425,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3944,Z1425⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1773,Z2796,Z4086⟩,⟨(R u7 Z720 7),(R u57 Z2067 57),(R (R Z3210 u94 94) u122 122),(R u7 Z720 7)⟩,⟨Z999,Z2336,Z3703,Z999⟩,⟨(R u22 Z1508 22),(R u121 Z2523 121),Z3966,(R u22 Z1508 22)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1589,(R (R Z2615 u52 52) u179 179),(R Z3991 u20 20)⟩,⟨Z512,Z1867,(R u57 Z2926 57),Z4118⟩,⟨Z790,(R u74 Z2158 74),(R (R Z3315 u120 120) u124 124),Z790⟩,⟨(R u71 Z1167 71),Z2372,Z3905,(R u71 Z1167 71)⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1666 1) 37),(R (R Z2698 u120 120) u124 124),Z4048⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u37 Z1910 37),(R u57 Z3013 57),Z4145⟩,⟨(R u65 Z849 65),Z2221,Z3390,(R u65 Z849 65)⟩,⟨(R (R Z1362 u28 28) u155 155),Z2409,Z3926,(R (R Z1362 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z321 71),Z1734,Z2758,(R Z4069 u32 32)⟩,⟨Z655,(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),Z655⟩,⟨(R (R Z938 u20 20) u23 23),(R u37 Z2291 37),Z3644,(R (R Z938 u20 20) u23 23)⟩,⟨(R u90 Z1432 90),Z2483,Z3948,(R u90 Z1432 90)⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z1799,(R u56 Z2807 56),Z4090⟩,⟨(R Z728 u143 143),(R u57 Z2080 57),(R (R Z3232 u64 64) u191 191),(R Z728 u143 143)⟩,⟨(R Z1019 u88 88),Z2342,Z3754,(R Z1019 u88 88)⟩,⟨(R (R Z1523 u26 26) u32 32),Z2537,Z3971,(R (R Z1523 u26 26) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1572,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3978⟩,⟨(R u90 (R u74 Z482 74) 90),Z1819,Z2850,Z4099⟩,⟨(R u71 Z748 71),(R u121 Z2102 121),Z3246,(R u71 Z748 71)⟩,⟨(R u22 Z1030 22),Z2348,Z3823,(R u22 Z1030 22)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1595,Z2641,(R Z3998 u20 20)⟩,⟨Z526,(R u101 Z1891 101),(R u121 Z2937 121),Z4128⟩,⟨Z800,Z2188,Z3325,Z800⟩,⟨(R u71 Z1175 71),Z2383,Z3913,(R u71 Z1175 71)⟩⟩,⟨⟨Z184,(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),Z4053⟩,⟨Z600,(R u101 Z1935 101),(R u121 Z3038 121),Z4153⟩,⟨(R u22 Z883 22),Z2256,Z3500,(R u22 Z883 22)⟩,⟨(R Z1388 u89 89),Z2430,Z3935,(R Z1388 u89 89)⟩⟩,⟨⟨(R u71 Z332 71),Z1753,(R u56 (R u22 Z2768 22) 56),(R Z4074 u32 32)⟩,⟨(R u74 Z685 74),(R u56 Z2025 56),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u74 Z685 74)⟩,⟨Z948,(R u101 Z2317 101),Z3666,Z948⟩,⟨(R Z1469 u157 157),Z2488,Z3955,(R Z1469 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1581,(R Z2589 u122 122),(R (R Z3984 u20 20) u32 32)⟩,⟨(R u74 Z488 74),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2919 57),Z4105⟩,⟨Z762,Z2117,(R Z3261 u125 125),Z762⟩,⟨(R (R Z1072 u69 69) u86 86),Z2358,Z3868,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1605,Z2645,Z4037⟩,⟨Z540,(R u101 Z1898 101),(R u60 (R u57 Z3000 57) 60),Z4133⟩,⟨Z806,(R (R Z2195 u44 44) u171 171),Z3352,Z806⟩,⟨(R u57 Z1253 57),Z2389,Z3919,(R u57 Z1253 57)⟩⟩,⟨⟨Z188,Z1723,(R u101 Z2736 101),Z4059⟩,⟨(R Z621 u5 5),(R u101 Z1940 101),(R Z3050 u124 124),Z4161⟩,⟨(R u90 Z904 90),Z2264,Z3599,(R u90 Z904 90)⟩,⟨(R u90 Z1421 90),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3939,(R u90 Z1421 90)⟩⟩,⟨⟨(R Z386 u88 88),Z1760,(R u22 Z2772 22),Z4080⟩,⟨(R u7 Z713 7),Z2055,(R (R (R Z3206 u94 94) u122 122) u125 125),(R u7 Z713 7)⟩,⟨Z966,Z2332,Z3691,Z966⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R u57 Z2499 57),Z3963,(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1585,Z2606,(R Z3988 u20 20)⟩,⟨Z500,Z1861,(R u57 Z2923 57),Z4113⟩,⟨(R (R Z782 u8 8) u32 32),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3300,(R (R Z782 u8 8) u32 32)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z2367,Z3898,(R u24 (R u22 Z1091 22) 24)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1655 u94 94),Z2683,Z4042⟩,⟨Z546,Z1905,(R u57 Z3010 57),Z4139⟩,⟨(R u65 Z840 65),Z2218,Z3385,(R u65 Z840 65)⟩,⟨Z1352,Z2404,Z3923,Z1352⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z1728,(R u56 Z2754 56),(R Z4066 u32 32)⟩,⟨(R Z647 u69 69),(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57),(R Z647 u69 69)⟩,⟨(R Z913 u86 86),(R Z2275 u124 124),Z3632,(R Z913 u86 86)⟩,⟨Z1426,Z2463,(R Z3945 u32 32),Z1426⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1787,(R (R Z2802 u86 86) u120 120),Z4087⟩,⟨(R u7 Z722 7),(R u57 Z2070 57),Z3211,(R u7 Z722 7)⟩,⟨Z1005,Z2339,Z3746,Z1005⟩,⟨(R u22 Z1509 22),(R u121 Z2525 121),Z3967,(R u22 Z1509 22)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1590,(R (R Z2616 u52 52) u179 179),(R Z3992 u20 20)⟩,⟨Z519,Z1868,(R u57 Z2927 57),Z4119⟩,⟨Z794,(R u74 Z2161 74),Z3319,Z794⟩,⟨(R u71 Z1169 71),Z2374,Z3906,(R u71 Z1169 71)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R u37 (R u1 Z1672 1) 37),(R (R Z2699 u120 120) u124 124),Z4049⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 Z1913 37),(R u57 Z3014 57),Z4146⟩,⟨(R u65 Z856 65),Z2222,Z3425,(R u65 Z856 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z2411,Z3927,(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z327 71),Z1735,(R u56 Z2764 56),(R Z4070 u32 32)⟩,⟨(R (R Z673 u10 10) u142 142),(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57),(R (R Z673 u10 10) u142 142)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z2299 u173 173),Z3645,(R (R Z940 u20 20) u23 23)⟩,⟨(R u90 Z1434 90),Z2484,Z3950,(R u90 Z1434 90)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z1813,(R u56 Z2808 56),Z4091⟩,⟨(R u71 Z739 71),Z2086,(R (R Z3233 u64 64) u191 191),(R u71 Z739 71)⟩,⟨Z1020,Z2343,Z3755,Z1020⟩,⟨Z1553,Z2541,Z3972,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1574 u23 23) u32 32),Z2573,Z3979⟩,⟨(R u90 (R u74 Z483 74) 90),Z1822,(R Z2855 u120 120),Z4100⟩,⟨(R u71 Z749 71),(R u121 Z2106 121),(R Z3258 u125 125),(R u71 Z749 71)⟩,⟨(R u22 Z1032 22),Z2349,Z3824,(R u22 Z1032 22)⟩⟩,⟨⟨Z88,Z1597,Z2642,Z4034⟩,⟨Z529,(R u101 Z1892 101),(R u121 Z2942 121),Z4129⟩,⟨Z801,(R (R Z2191 u44 44) u171 171),Z3327,Z801⟩,⟨(R u57 Z1248 57),Z2385,Z3914,(R u57 Z1248 57)⟩⟩,⟨⟨Z185,(R u101 (R u65 Z1703 65) 101),(R Z2722 u181 181),Z4055⟩,⟨Z602,(R u101 Z1937 101),(R u121 Z3039 121),Z4156⟩,⟨(R u90 Z892 90),Z2258,Z3501,(R u90 Z892 90)⟩,⟨(R Z1389 u89 89),Z2432,Z3936,(R Z1389 u89 89)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1754,(R u56 (R u22 Z2769 22) 56),(R Z4077 u32 32)⟩,⟨(R u74 Z691 74),(R u56 Z2028 56),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u74 Z691 74)⟩,⟨Z952,(R Z2325 u125 125),Z3668,Z952⟩,⟨(R Z1470 u157 157),(R u57 Z2490 57),Z3958,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1582,(R Z2591 u122 122),(R Z3985 u20 20)⟩,⟨Z493,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2920 57),Z4106⟩,⟨Z765,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3263 u125 125),Z765⟩,⟨(R u22 Z1082 22),Z2359,Z3895,(R u22 Z1082 22)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1639,Z2646,Z4038⟩,⟨Z541,(R u101 Z1899 101),(R u60 (R u57 Z3001 57) 60),Z4134⟩,⟨Z811,Z2203,Z3353,Z811⟩,⟨(R u57 Z1254 57),Z2392,Z3920,(R u57 Z1254 57)⟩⟩,⟨⟨Z247,Z1724,(R u101 Z2738 101),Z4060⟩,⟨Z628,(R u101 Z1941 101),(R u57 Z3106 57),Z4167⟩,⟨(R u90 Z905 90),Z2267,Z3610,(R u90 Z905 90)⟩,⟨(R u90 Z1422 90),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3940 u20 20),(R u90 Z1422 90)⟩⟩,⟨⟨Z387,Z1763,(R u22 Z2773 22),Z4084⟩,⟨(R u7 Z714 7),(R Z2060 u120 120),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u7 Z714 7)⟩,⟨Z968,Z2333,Z3694,Z968⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R u121 Z2516 121),Z3964,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1586,Z2610,(R Z3989 u20 20)⟩,⟨Z503,Z1865,(R u57 Z2924 57),Z4115⟩,⟨Z787,(R u74 Z2152 74),Z3306,Z787⟩,⟨(R u22 Z1093 22),Z2369,(R Z3899 u20 20),(R u22 Z1093 22)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1656 u88 88) u94 94),Z2689,Z4044⟩,⟨Z551,(R u37 Z1906 37),(R u57 Z3011 57),Z4141⟩,⟨(R u65 Z843 65),Z2219,Z3386,(R u65 Z843 65)⟩,⟨Z1353,Z2406,Z3924,Z1353⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u8 8) u23 23),Z1729,(R u56 Z2755 56),(R Z4067 u32 32)⟩,⟨(R Z651 u69 69),(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57),(R Z651 u69 69)⟩,⟨Z917,(R u37 Z2278 37),Z3633,Z917⟩,⟨Z1428,Z2469,Z3946,Z1428⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1788,(R (R Z2803 u86 86) u120 120),Z4088⟩,⟨(R u7 Z723 7),(R u57 Z2074 57),Z3226,(R u7 Z723 7)⟩,⟨(R Z1017 u88 88),Z2340,Z3752,(R Z1017 u88 88)⟩,⟨Z1510,(R u121 Z2529 121),Z3968,Z1510⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1591,(R (R Z2618 u52 52) u179 179),(R Z3993 u20 20)⟩,⟨Z522,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4121⟩,⟨Z796,(R Z2164 u122 122),Z3321,Z796⟩,⟨(R u71 Z1171 71),Z2375,Z3908,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R u37 (R u1 Z1677 1) 37),Z2700,(R Z4050 u32 32)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u37 Z1914 37),(R u57 Z3015 57),Z4147⟩,⟨(R Z859 u89 89),Z2250,Z3427,(R Z859 u89 89)⟩,⟨(R (R Z1364 u28 28) u155 155),Z2412,Z3928,(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z328 71),Z1749,(R u56 Z2765 56),(R Z4071 u32 32)⟩,⟨(R (R Z675 u10 10) u142 142),(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57),(R (R Z675 u10 10) u142 142)⟩,⟨Z944,(R u101 Z2304 101),Z3651,Z944⟩,⟨Z1437,Z2485,Z3951,Z1437⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z1814,(R u56 Z2811 56),Z4092⟩,⟨(R u71 Z742 71),(R u121 Z2093 121),(R (R Z3234 u64 64) u191 191),(R u71 Z742 71)⟩,⟨(R Z1021 u88 88),Z2344,Z3756,(R Z1021 u88 88)⟩,⟨Z1565,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3973,Z1565⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
