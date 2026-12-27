import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2482633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033491552) (lf 155653) (lf 155653)) (lf 11342749829) (lf 876635) (lf 7047274537)) (node (node (lf 7379454313395251101828) (lf 138550948364346) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 14430134419) (lf 69826438324327)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 67624193450011) (lf 14967070875) (lf 2072701)) (node (lf 2214846487) (lf 811075) (lf 123710025212065) (lf 3326247))) (node (node (node (lf 2483101701) (lf 10201194520) (lf 2483101701) (lf 2483101701)) (lf 88859811120685952352403462) (lf 6241755205) (lf 128108541542600)) (node (node (lf 1433759) (lf 1695811) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 119311307415701) (lf 60480387940400)) (node (lf 118209782145171) (lf 69823350956091) (lf 8389402717) (lf 572024230805094494)) (node (lf 14966841503) (lf 125907840344261) (lf 6913024035) (lf 3162443))) (node (node (node (lf 188423) (lf 13892911144) (lf 188423) (lf 188423)) (lf 468400752277372964) (lf 647239) (lf 16846282987)) (node (node (lf 14027071633) (lf 13422420040) (lf 14027071633) (lf 14027071633)) (lf 3288670225) (lf 122609976533143) (lf 1859795)) (node (lf 119307280507029) (lf 140200686117051) (lf 53332690034775) (lf 141304224555201)) (node (lf 53330676293657) (lf 7896134315035445444742) (lf 130307497681093) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 123157516910646) (lf 40134926016521) (lf 40134926016521)) (lf 3959775267) (lf 101553310987325458780586000) (lf 893005)) (node (node (lf 5704425491) (lf 15302516836) (lf 5704425491) (lf 5704425491)) (lf 30239992635415) (lf 1008925627905638600) (lf 8389615675)) (node (lf 10404369013426501148690) (lf 4362584112) (lf 140202699612375) (lf 3211529)) (node (lf 11476967587) (lf 110514274869385) (lf 131407277777063) (lf 12214919222)))) (node (node (node (node (lf 1204357) (lf 15436144742) (lf 1204357) (lf 1204357)) (lf 1026913085091496068) (lf 1794253) (lf 7047258153)) (node (node (lf 630797) (lf 109964048269376) (lf 630797) (lf 630797)) (lf 7449468967) (lf 51132995625029) (lf 140203773485287)) (node (node (lf 47832447000599) (lf 138553498501216) (lf 47832447000599) (lf 47832447000599)) (lf 549473243359428634) (lf 1810525) (lf 68727664902236)) (node (lf 4228112407) (lf 1859779) (lf 141302345474209) (lf 3277119))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 3984911095072614285324) (lf 1925227)) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 401455) (lf 972894631594852500) (lf 974947)) (node (lf 7896026205551489900678) (lf 69823350956079) (lf 8389369933) (lf 572022031244836926)) (node (lf 6509830175) (lf 125907571875973) (lf 15369789603) (lf 3293515))) (node (node (node (lf 1237127) (lf 125355600674856) (lf 1237127) (lf 1237127)) (lf 92919941079177) (lf 1695943) (lf 9224444023324234498218)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 97318457376912) (lf 999917878962077846) (lf 974935)) (node (lf 88520954912905) (lf 140200686117039) (lf 53332690001951) (lf 141304157438144)) (node (lf 123708011454623) (lf 44535120453701) (lf 1062977070778040516) (lf 3211631))) (node (node (node (lf 79791760605864921497911300) (lf 139650191573046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102266259726498) (lf 123709085524113) (lf 8389501005)) (node (node (lf 5704425477) (lf 16913129596) (lf 5704425477) (lf 5704425477)) (lf 531458844581576726) (lf 1794139) (lf 8255266875)) (node (lf 119859250970779) (lf 4362469408) (lf 9371954918370892693662) (lf 3211535)) (node (lf 1017906985415508131) (lf 128107668906121) (lf 1044962122311188646) (lf 12886007872)))) (node (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 1794243) (lf 860233)) (node (node (lf 647199) (lf 117660629778496) (lf 647199) (lf 647199)) (lf 11879702695) (lf 50583239802900) (lf 1144045712696787118)) (node (node (lf 84023517438318590189256710) (lf 139653278580836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16980123835) (lf 68725718605909) (lf 16980599005)) (node (lf 10805829783) (lf 55531042054213) (lf 9445746397716005126304) (lf 3227973))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (lf 127005875298467) (lf 14832738501) (lf 8255299691)) (node (node (lf 3288604689) (lf 15301640259) (lf 3288604689) (lf 3288604689)) (lf 4362477609) (lf 52232641372183) (lf 1007699)) (node (lf 18143619768329) (lf 69823216705591) (lf 123709890928845) (lf 1153061709118554334)) (node (lf 2214797329) (lf 8412634141899923931268) (lf 8634112179769926238370) (lf 3244369))) (node (node (node (lf 13745036271621) (lf 102266795671606) (lf 13745036271621) (lf 13745036271621)) (lf 128104447402121) (lf 53331750395977) (lf 893035)) (node (node (lf 14161191059) (lf 139651399532616) (lf 14161191059) (lf 14161191059)) (lf 3691405331) (lf 119311441764505) (lf 8523800631)) (node (lf 972865490711134356) (lf 140200551866551) (lf 69825364418591) (lf 3227907)) (node (lf 123708011454609) (lf 44535120437257) (lf 1062977070777794724) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 109963645616186) (lf 110511187370117) (lf 110511187370117)) (lf 7315267627) (lf 6107603027) (lf 138554371817676)) (node (node (lf 14295408787) (lf 123159530176596) (lf 14295408787) (lf 14295408787)) (lf 105015642742935) (lf 6376087579) (lf 16980599003)) (node (lf 6241394709) (lf 141300197744817) (lf 53332689952801) (lf 3326223)) (node (lf 6778298403) (lf 8560262138234951729288) (lf 7047274597) (lf 1695751)))) (node (node (node (node (lf 873787397950718084) (lf 105563317338136) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 1679437) (lf 128108608659657)) (node (node (lf 1302673) (lf 138551351017536) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 119311307530437) (lf 7315529777)) (node (lf 118207768879251) (lf 1564735) (lf 68725987057749) (lf 1153060609606910172)) (node (lf 12819095707) (lf 55531042021381) (lf 6913040483) (lf 3227975))) (node (node (node (lf 13221798021) (lf 11274838056) (lf 13221798021) (lf 13221798021)) (lf 8486322024707362447494) (lf 14832738445) (lf 15906726115)) (node (node (lf 10805715081) (lf 16912449603) (lf 10805715081) (lf 10805715081)) (lf 532529) (lf 531476438915268630) (lf 679987)) (node (lf 17593863946248) (lf 69823216672799) (lf 1008927827197329612) (lf 1148555359906676926)) (node (lf 6509830161) (lf 98530627489893313900199942) (lf 468429893160960036) (lf 3211615))) (node (node (node (lf 40133852209157) (lf 12214460470) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915957384) (lf 6510223433) (lf 7315693645)) (node (node (lf 945840594210685075) (lf 14362992726) (lf 945840594210685075) (lf 945840594210685075)) (lf 1343636) (lf 123709622493385) (lf 2056315)) (node (lf 1269787) (lf 7084410014100092207262) (lf 140202833862875) (lf 3293443)) (node (lf 1335331) (lf 468418346611146760) (lf 4353927054535982596166) (lf 10201653272))) (node (node (node (lf 110512261177481) (lf 117660227125306) (lf 110512261177481) (lf 110512261177481)) (lf 59376446767116) (lf 14430150867) (lf 7449960495)) (node (node (lf 14295408773) (lf 139652204838996) (lf 14295408773) (lf 14295408773)) (lf 12282282134) (lf 14832853203) (lf 17114816699)) (node (lf 50579682574348) (lf 1597507) (lf 53332622835744) (lf 3277079)) (node (lf 6778298373) (lf 745549) (lf 860263) (lf 14228185172))))) (node (node (node (node (node (lf 286725) (lf 15301640199) (lf 286725) (lf 286725)) (lf 15369314469) (lf 12175328519692063703106) (lf 57731273269289)) (node (node (lf 7379454317793767399558) (lf 139650460008506) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 7449485359) (lf 14698569875) (lf 69826438324271)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 279255615845777434) (lf 14698569883) (lf 68727664902236)) (node (lf 4228128799) (lf 1614019) (lf 123710025179297) (lf 3195179))) (node (node (node (lf 4630585349) (lf 13892780056) (lf 4630585349) (lf 4630585349)) (lf 96218610196643) (lf 7315497029) (lf 128108541542568)) (node (node (lf 1695903) (lf 1597519) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 121510330671253) (lf 60480119504944)) (node (lf 118209782210711) (lf 35738356211759) (lf 68725718556749) (lf 572024230805094462)) (node (lf 1318945) (lf 112713432342661) (lf 106993846205060452603936802) (lf 3195211))) (node (node (node (lf 319495) (lf 116559507521576) (lf 319495) (lf 319495)) (lf 468396903785332744) (lf 778319) (lf 16040943787)) (node (node (lf 14027202705) (lf 13893173320) (lf 14027202705) (lf 14027202705)) (lf 4362477585) (lf 999917878962176198) (lf 16779067602)) (node (lf 88520954929289) (lf 106115691372719) (lf 69825498701915) (lf 141304291885280)) (node (lf 53330676293649) (lf 8486430125394151096454) (lf 130307766132933) (lf 3342687))) (node (node (node (lf 40134926082057) (lf 125356540198966) (lf 40134926082057) (lf 40134926082057)) (lf 7181000739) (lf 123709085556937) (lf 68726792429645)) (node (node (lf 1677893637) (lf 15435874383) (lf 1677893637) (lf 1677893637)) (lf 34638307581975) (lf 1008925627905638552) (lf 8523833451)) (node (lf 102815008776339) (lf 4362584096) (lf 140202699579551) (lf 3227913)) (node (lf 11476983971) (lf 119310502125705) (lf 128108608413863) (lf 12482723847)))) (node (node (node (node (lf 1335429) (lf 16912449543) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 1925325) (lf 7047258185)) (node (node (lf 13691363460) (lf 12885549120) (lf 13691363460) (lf 13691363460)) (lf 7449600047) (lf 46734814781461) (lf 140203773485231)) (node (node (lf 47832446984211) (lf 139653010145376) (lf 47832446984211) (lf 47832446984211)) (lf 12819325099) (lf 53332555817045) (lf 8389492828)) (node (lf 6375596055) (lf 1613893) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 2508919334607006007301) (lf 125354526933016) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127005338443943) (lf 14027432133) (lf 7449976939)) (node (node (lf 2214731785) (lf 14362894422) (lf 2214731785) (lf 2214731785)) (lf 35737416622121) (lf 990909030104334484) (lf 974931)) (node (lf 7896026205551422750854) (lf 69823350956063) (lf 123709890978005) (lf 141304358887647)) (node (lf 35736342749209) (lf 125908377247941) (lf 15772475619) (lf 3342667))) (node (node (node (lf 1368199) (lf 126455112319016) (lf 1368199) (lf 1368199)) (lf 128104447402149) (lf 1827023) (lf 1941613)) (node (node (lf 3025491222364862709779) (lf 125357748158536) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 105564995960976) (lf 999917328870719638) (lf 974903)) (node (lf 119307280490633) (lf 140200686117023) (lf 69825498701855) (lf 3162371)) (node (lf 106113677861009) (lf 40136939708425) (lf 1062977070778040484) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (lf 128654538793122) (lf 941365585509941392) (lf 139104127639781)) (node (node (lf 10182981044251920580612) (lf 17046683727) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 531454995955236886) (lf 6376104027) (lf 8255135803)) (node (lf 2214813717) (lf 12953575601) (lf 9371950412022486253726) (lf 3244303)) (node (lf 1351717) (lf 8560262142083443769540) (lf 1071984270166769830) (lf 1105987)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 1925315) (lf 860201)) (node (node (lf 647215) (lf 123158187999296) (lf 647215) (lf 647215)) (lf 12819243183) (lf 46734747664404) (lf 7449976913)) (node (node (lf 84023517546408279781031942) (lf 138553901154406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 2072763) (lf 6241869909) (lf 17249050861)) (node (lf 12819112095) (lf 46734143692805) (lf 9445746397715736690848) (lf 3293509))) (node (node (node (lf 13221601413) (lf 100066832859176) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 15906480325) (lf 7449960491)) (node (node (lf 5436088337) (lf 15302418532) (lf 5436088337) (lf 5436088337)) (lf 3288670225) (lf 531476438915366982) (lf 1007667)) (node (lf 18143619751945) (lf 69823216705583) (lf 139103322218709) (lf 1153061709118554302)) (node (lf 4362346521) (lf 8412670172895966150788) (lf 1876069) (lf 3293521))) (node (node (node (lf 22541129293829) (lf 105565330604086) (lf 22541129293829) (lf 22541129293829)) (lf 792726454291169416) (lf 5436448841) (lf 7315742821)) (node (node (lf 10403111059) (lf 14227767375) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 123709622509769) (lf 7986798679)) (node (lf 972861642219094152) (lf 140200551866543) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 864779649745617040) (lf 468418346611163204) (lf 1892455) (lf 3187075))) (node (node (node (lf 110512261111941) (lf 12482895930) (lf 110512261111941) (lf 110512261111941)) (lf 26391097933836) (lf 5704933395) (lf 1957999)) (node (node (lf 10268876933) (lf 125358553464916) (lf 10268876933) (lf 10268876933)) (lf 104465886920854) (lf 6107586587) (lf 16980598971)) (node (lf 6241394701) (lf 12953460897) (lf 53332622934096) (lf 3326229)) (node (lf 2751766533) (lf 8560262142083443769480) (lf 7047274597) (lf 1105999)))) (node (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (lf 88858040197222780681601030) (lf 5436448837) (lf 128108608659625)) (node (node (lf 1433745) (lf 139650862661696) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 121510330785941) (lf 60480388137040)) (node (lf 100615985504407) (lf 35738356244535) (lf 6510321749) (lf 2089087)) (node (lf 14966579355) (lf 97926090784102505085681668) (lf 7181475939) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 13087604776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 15906480269) (lf 16846266603)) (node (node (lf 11879456905) (lf 16913031292) (lf 11879456905) (lf 11879456905)) (lf 401425) (lf 4353854987594686316566) (lf 549504032302579762)) (node (lf 17593863929864) (lf 96111964126363120197550110) (lf 1135030266232520908) (lf 141304359002337)) (node (lf 6510092321) (lf 98531217785703672605851654) (lf 486445941139210276) (lf 3244383))) (node (node (node (lf 40134925950981) (lf 13893025846) (lf 40134925950981) (lf 40134925950981)) (lf 1044931881915941000) (lf 53331750363153) (lf 893029)) (node (node (lf 1220629) (lf 15033172047) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 123709622493337) (lf 8523849851)) (node (lf 3959676955) (lf 9371810785588751483038) (lf 140202833862871) (lf 3326211)) (node (lf 2886000675) (lf 114912455614661) (lf 4353927054535982596134) (lf 11274616839))) (node (node (node (lf 110512261243017) (lf 123157785346106) (lf 110512261243017) (lf 110512261243017)) (lf 59376849420300) (lf 14698586323) (lf 8523735143)) (node (node (lf 954846693886673028) (lf 123159664394326) (lf 954846693886673028) (lf 954846693886673028)) (lf 104465886920854) (lf 16846135515) (lf 16846250171)) (node (lf 50579279872012) (lf 565315) (lf 53332488618016) (lf 3277083)) (node (lf 11342749859) (lf 876621) (lf 7047274569) (lf 14362001415))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301927012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 1695949) (lf 860261)) (node (node (lf 139277) (lf 12885450816) (lf 139277) (lf 139277)) (lf 7449468971) (lf 8043744303020015894674) (lf 69826438291503)) (node (node (lf 30238650343447) (lf 125359358771296) (lf 30238650343447) (lf 30238650343447)) (lf 549473243359494186) (lf 16846119067) (lf 8389607532)) (node (lf 6375612447) (lf 1630403) (lf 123710025113761) (lf 3309867))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 100616656707747) (lf 5167947789) (lf 128108541313192)) (node (node (lf 1695919) (lf 14227767363) (lf 1695919) (lf 1695919)) (lf 3288719401) (lf 990910679573217476) (lf 59380607877168)) (node (lf 6715326495144419672198) (lf 35738356211743) (lf 6241820749) (lf 572024230804963390)) (node (lf 2214846489) (lf 125908377215173) (lf 15504023779) (lf 3244363))) (node (node (node (lf 581639) (lf 117659019165736) (lf 581639) (lf 581639)) (lf 468400752277372936) (lf 909391) (lf 15772442795)) (node (node (lf 7674638256168252833928) (lf 116561655005256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 999917878962176150) (lf 1040503)) (node (lf 119307817394327) (lf 106115691372703) (lf 53332690034719) (lf 141304291885248)) (node (lf 106113677910169) (lf 8486466157489704943750) (lf 130307766132901) (lf 3195235))) (node (node (node (lf 79790579942186610048679940) (lf 126456051843126) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7181131819) (lf 114912724066449) (lf 8389501029)) (node (node (lf 5704458261) (lf 15436734566) (lf 5704458261) (lf 5704458261)) (lf 279253416822489110) (lf 977398781112287384) (lf 8523833435)) (node (lf 102265185853586) (lf 35738289045536) (lf 8265145767599913156766) (lf 3326217)) (node (lf 15235080355) (lf 128107668906181) (lf 1071984270166999238) (lf 12483354682)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 1794255) (lf 7047258153)) (node (node (lf 385041) (lf 13893107776) (lf 385041) (lf 385041)) (lf 4058562945784431853606) (lf 51132995510293) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (lf 1126004372998013082) (lf 68725987057755) (lf 17249050875)) (node (lf 6375858207) (lf 46734412161093) (lf 8302034753247350751392) (lf 3178821))) (node (node (node (lf 10000343173) (lf 126454038577176) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 14832771277) (lf 7315742763)) (node (node (lf 3288473609) (lf 15033172035) (lf 3288473609) (lf 3288473609)) (lf 3288719401) (lf 990910679573102740) (lf 974899)) (node (lf 1253401) (lf 34638576148527) (lf 139103322218715) (lf 141304358887615)) (node (lf 53328528793625) (lf 125908377182341) (lf 15504007331) (lf 3178833))) (node (node (node (lf 1630343) (lf 138549740404776) (lf 1630343) (lf 1630343)) (lf 97318121824393) (lf 1958095) (lf 7315742821)) (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 123709622509781) (lf 8523800679)) (node (lf 720660063086346376) (lf 105015911309487) (lf 69825364451415) (lf 3187075)) (node (lf 123705863905425) (lf 44535120453641) (lf 1044961022799544484) (lf 3309935))) (node (node (node (lf 110510650499205) (lf 12482797626) (lf 110510650499205) (lf 110510650499205)) (lf 128655344124075) (lf 1728595) (lf 139104127590605)) (node (node (lf 10268876947) (lf 17047347326) (lf 10268876947) (lf 10268876947)) (lf 531458844581478422) (lf 8255152219) (lf 17114833147)) (node (lf 6241394715) (lf 12953575585) (lf 1843297) (lf 3260687)) (node (lf 2751766563) (lf 7969930299079227113608) (lf 1071983720075411622) (lf 1597575)))) (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 1925339) (lf 7047028777)) (node (node (lf 9961593105864873607174) (lf 125357211287616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 414377900465750036) (lf 7449976881)) (node (node (lf 87421443301523) (lf 139653412798566) (lf 87421443301523) (lf 87421443301523)) (lf 2072769) (lf 8389369947) (lf 17249050845)) (node (lf 14966595743) (lf 55530236715013) (lf 9445746396616225063072) (lf 3342661))) (node (node (node (lf 11074183301) (lf 102265856147496) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 13758931085) (lf 4501501009324950700074)) (node (node (lf 5436219409) (lf 15435874371) (lf 5436219409) (lf 5436219409)) (lf 401449) (lf 531476438915366934) (lf 811091)) (node (lf 17593863946260) (lf 69823216705567) (lf 139103322218701) (lf 1153061709118423230)) (node (lf 6509830169) (lf 1630279) (lf 486445941139456068) (lf 3342673))) (node (node (node (lf 40133315338245) (lf 12214362166) (lf 40133315338245) (lf 40133315338245)) (lf 1044931881915957412) (lf 6510223437) (lf 8389501035)) (node (node (lf 14161207443) (lf 14228774996) (lf 14161207443) (lf 14161207443)) (lf 3959840787) (lf 123709622509721) (lf 7986798647)) (node (lf 972865490711134344) (lf 140200551833775) (lf 105785658228184424664121374) (lf 3260675)) (node (lf 1008894837821472912) (lf 468414498119122952) (lf 61029808365639) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 13893058618) (lf 92919001391241) (lf 92919001391241)) (lf 59376849469476) (lf 6107619411) (lf 7449960551)) (node (node (lf 117108257235077) (lf 126458065109076) (lf 117108257235077) (lf 117108257235077)) (lf 12752183462) (lf 4501428942933745877018) (lf 17114816747)) (node (lf 17593931038732) (lf 17248559281) (lf 436900847076114464) (lf 3211543)) (node (lf 6778331173) (lf 8560262142083443753096) (lf 57731273498697) (lf 1695879)))) (node (node (node (node (lf 872488965) (lf 13087473688) (lf 872488965) (lf 872488965)) (lf 88859811084653856798556166) (lf 6241787981) (lf 128108608430249)) (node (node (lf 1302663) (lf 13422362691) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 117112149942421) (lf 60480388137008)) (node (lf 118208171548823) (lf 35738356244527) (lf 68725987057741) (lf 69827243532351)) (node (lf 12819095703) (lf 97926681079912863791333380) (lf 6778806307) (lf 3293511))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 1695823) (lf 15906726059)) (node (node (lf 14026940553) (lf 17046683715) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 122610110881943) (lf 2056419)) (node (lf 88520954929301) (lf 96114251527134608856825886) (lf 1135028616763703500) (lf 141304359002305)) (node (lf 35736342700049) (lf 98531217821735768159698950) (lf 130307766132963) (lf 3277151))) (node (node (node (lf 22541666230281) (lf 116560447045686) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 5436416017) (lf 8389501005)) (node (node (lf 1677893651) (lf 15034081376) (lf 1677893651) (lf 1677893651)) (lf 34638307680295) (lf 119311307448473) (lf 8389615723)) (node (lf 3959644179) (lf 1581121) (lf 123710025162911) (lf 3350935)) (node (lf 3615787041520735256611) (lf 119310502125765) (lf 4353900032388126785574) (lf 11275395112))) (node (node (node (lf 6198790635083801870468) (lf 125356808634426) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719403) (lf 14295916691) (lf 7449927727)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 14967070931) (lf 16846119099)) (node (lf 50579682525196) (lf 581699) (lf 123710025212121) (lf 3227943)) (node (lf 125905424130211) (lf 745551) (lf 7047274537) (lf 14362402902))))) (node (node (node (node (node (lf 1106053) (lf 15435874311) (lf 1106053) (lf 1106053)) (lf 15369281669) (lf 1679555) (lf 7047258185)) (node (node (lf 106501) (lf 13087801408) (lf 106501) (lf 106501)) (lf 4228243495) (lf 1744981) (lf 110621361574202983892762670)) (node (node (lf 47830836387863) (lf 126458870415456) (lf 47830836387863) (lf 47830836387863)) (lf 549473243359494170) (lf 9224371956933029675162) (lf 8389607516)) (node (lf 6375596059) (lf 1728707) (lf 123709890896033) (lf 3211583))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 127004935774371) (lf 7315628109) (lf 128108407095464)) (node (node (lf 927837191354318982) (lf 14228676692) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362477615) (lf 990910679573217428) (lf 1007735)) (node (lf 7895918115861830975622) (lf 69823350956087) (lf 8389369941) (lf 572024230268092478)) (node (lf 4362346527) (lf 117111478853765) (lf 15772459235) (lf 3260747))) (node (node (node (lf 1122439) (lf 123156577386536) (lf 1122439) (lf 1122439)) (lf 468400752277356552) (lf 1712335) (lf 16846250155)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 972895731106496662) (lf 974951)) (node (lf 119307280507017) (lf 140200686117047) (lf 69825498701911) (lf 141304291655872)) (node (lf 123705863954585) (lf 1646665) (lf 128108474179749) (lf 3342691))) (node (node (node (lf 79791760533807327459983364) (lf 138550679928886) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318601250) (lf 123709085556881) (lf 7315693645)) (node (node (lf 46730922074117) (lf 16912449615) (lf 46730922074117) (lf 46730922074117)) (lf 531458844581576742) (lf 1008925627771322520) (lf 8523833403)) (node (lf 119857371898002) (lf 35738289045536) (lf 9371954918371161129118) (lf 3162383)) (node (lf 15235113123) (lf 119310502109321) (lf 1071984270166999206) (lf 12885426183)))) (node (node (node (node (lf 1204359) (lf 17046683655) (lf 1204359) (lf 1204359)) (lf 56627600613411) (lf 1925327) (lf 57731139051561)) (node (node (lf 647185) (lf 116561118134336) (lf 647185) (lf 647185)) (lf 11879702699) (lf 50583239802948) (lf 1076488969238724782)) (node (node (lf 84022336846697872777953286) (lf 138553766936676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1581243) (lf 6510321755) (lf 16980599021)) (node (lf 10805829787) (lf 55530505183301) (lf 9445746397716005191840) (lf 3195205))) (node (node (node (lf 11074084997) (lf 138548666662936) (lf 11074084997) (lf 11074084997)) (lf 100617059360931) (lf 15906513101) (lf 7449960547)) (node (node (lf 5435957257) (lf 15033983072) (lf 5435957257) (lf 5435957257)) (lf 4362477615) (lf 1761367) (lf 1007715)) (node (lf 18143619768341) (lf 34638576148511) (lf 139103053766869) (lf 141304358756543)) (node (lf 53330676293663) (lf 7822338331541218279556) (lf 15772442787) (lf 3211601))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 128104984289447) (lf 1712209) (lf 8389501035)) (node (node (lf 10403094675) (lf 138551887888456) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 119311441764553) (lf 8523800663)) (node (lf 7969714099905612644488) (lf 105015911309471) (lf 52232909938719) (lf 3195139)) (node (lf 123708011454617) (lf 57729796874309) (lf 1062975421309026468) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 13087752250) (lf 92919001325701) (lf 92919001325701)) (lf 3288686629) (lf 5839167571) (lf 130307833233612)) (node (node (lf 117108257235091) (lf 117661971955796) (lf 117108257235091) (lf 117108257235091)) (lf 4353710854812276670486) (lf 8255168603) (lf 16980599019)) (node (lf 2214764557) (lf 17248559295) (lf 53332690051105) (lf 3293455)) (node (lf 55528088969251) (lf 8560226109437932765320) (lf 1908841) (lf 13422878792)))) (node (node (node (node (lf 1597603) (lf 102264782405656) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 1053962173398220994) (lf 7047028777)) (node (node (lf 1187975) (lf 126456722931776) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 50583239688212) (lf 7449747505)) (node (node (lf 100615582834835) (lf 139654889193596) (lf 100615582834835) (lf 100615582834835)) (lf 16913006778) (lf 53332555767885) (lf 16980484317)) (node (lf 10671579287) (lf 55531042086981) (lf 1859683) (lf 3211591))) (node (node (node (lf 13221666949) (lf 105564391079976) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 15906611405) (lf 16040960235)) (node (node (lf 2951695242168969035784) (lf 15436636262) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4362477585) (lf 531472590289027094) (lf 811059)) (node (lf 13745371906056) (lf 69823216672815) (lf 139103053717709) (lf 1153061708313116862)) (node (lf 4362346513) (lf 56630687899719) (lf 486445941139456036) (lf 3162463))) (node (node (node (lf 22541666164741) (lf 13087719478) (lf 22541666164741) (lf 22541666164741)) (lf 1044928033423917192) (lf 53331750395921) (lf 8389501029)) (node (node (lf 14161240211) (lf 14362001487) (lf 14161240211) (lf 14161240211)) (lf 1351829) (lf 119311441666201) (lf 7986667575)) (node (lf 972865490711117960) (lf 140200551833759) (lf 105785658223678075989245982) (lf 3285391)) (node (lf 1008911880453079184) (lf 468418346611163144) (lf 61029808136231) (lf 10200743943))) (node (node (node (lf 110511187435657) (lf 116560715481146) (lf 110511187435657) (lf 110511187435657)) (lf 59376849469452) (lf 5839151123) (lf 8523735147)) (node (node (lf 14295441557) (lf 138552693194836) (lf 14295441557) (lf 14295441557)) (lf 12752183446) (lf 14967087323) (lf 17114816731)) (node (lf 50579682574356) (lf 1153027620231053472) (lf 53332622934048) (lf 3227927)) (node (lf 55528088969221) (lf 647245) (lf 57731273498665) (lf 14227767303)))) (node (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (lf 88859811120682653817520134) (lf 7315529805) (lf 128108474212521)) (node (node (lf 1433735) (lf 13423370312) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 121510599237829) (lf 495455339618631728)) (node (lf 118209782161559) (lf 35738356244511) (lf 6510321741) (lf 69826438225983)) (node (lf 14966579351) (lf 117111747322053) (lf 7181492323) (lf 3342663))) (node (node (node (lf 73735) (lf 11274936360) (lf 73735) (lf 73735)) (lf 216195324652584968) (lf 663631) (lf 16040943843)) (node (node (lf 11879587985) (lf 17047249022) (lf 11879587985) (lf 11879587985)) (lf 4362477609) (lf 119311441649815) (lf 2056403)) (node (lf 84122774184073) (lf 96114251522628260181950494) (lf 1826911) (lf 141304358772929)) (node (lf 53328528744465) (lf 127008023060679) (lf 128108474425541) (lf 3293535))) (node (node (node (lf 40133852274697) (lf 117659958689846) (lf 40133852274697) (lf 40133852274697)) (lf 3959808043) (lf 6510223377) (lf 1024109)) (node (node (lf 46730922074131) (lf 15301640271) (lf 46730922074131) (lf 46730922074131)) (lf 34638307680279) (lf 123709622395033) (lf 8389615707)) (node (lf 6107389979) (lf 35738289045536) (lf 140202833862815) (lf 3178761)) (node (lf 11208532131) (lf 128106595147973) (lf 4353927054535982366758) (lf 12214255623))) (node (node (node (lf 7379382255801213173892) (lf 126456320278586) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 14698602707) (lf 8523735087)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 1531963) (lf 16846151899) (lf 9372081034554964132026)) (node (lf 1302559) (lf 680003) (lf 141302345490653) (lf 3309863)) (node (lf 15369281699) (lf 876623) (lf 7047274569) (lf 15033171975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x243248cc2b906c1 0x129248dc6050bf2 0x15042bb491d874a 0x147c2bd491f8a1e) (w 0x1ae4174492188aa 0x15241928923896a 0x19f42ed4925821a 0x42425b49278432)) (q (w 0xb9a495c6d71253 0x24b610a85db0d6e 0x62209c4130031 0x1c12497c1fb0402) (w 0x105429e49318dc2 0x1d443e887a49267 0xd6249ac0050806 0x105a49bc0990136))) (q (q (w 0x1d4249cc52f0a6e 0x1da249dc0050ea6 0x1404a874f0faa 0x21c0ae815b127b) (w 0x82249fc17d02ee 0x1b0a104c0090026 0x7041b149418906 0x25161c584929287)) (q (w 0x1d7604a875d0ee1 0x1adc17547718f3e 0x1d7a4a3c6d50bb6 0x25403487670fa6) (w 0x252e18d82e89293 0xeba4a6c1cd014d 0x149c383494f8866 0x17344a785ca92a3)))) (q (q (q (w 0x3cc07680190b52 0x253e3f7889f01ee 0x254e077847d094d 0x130a4aac64b0e09) (w 0x8542ed495788f2 0x16ac150869092b3 0x8b417a85e90bd6 0x257629f872092b7)) (q (w 0x257e0ff82070031 0xac44b0c1b306d1 0x25962a3857692c7 0x259e0cb80d30249) (w 0x25a62d2861b0bcd 0x15da4b5c6f30d85 0x25be28d896d8376 0x49a4b8c479098d))) (q (q (w 0x25ce17a82f9033a 0x1da44bac7d50f45 0x1c924bbc0950806 0x66c0b349798662) (w 0x187c101825692f7 0x3dc26e815292fb 0x20dc0e7884692ff 0x260e07b84ac9303)) (q (w 0x73c482498589b6 0x137c0aa4987912a 0x261e48289871313 0x260642389811311) (w 0x624c4c73b1125 0x362437c86f0fca 0x3bc00c498b88fa 0x1fe446a80a6931b))))) (q (q (q (q (w 0x264610188ca931f 0x1e0a453c8a70031 0x25fc44747838faa 0x196c30285ba9327) (w 0x265e078898a932b 0x124a4ccc51b092d 0x2634254499b88de 0x3624c6c6c10b52)) (q (w 0x1b042d4801901da 0xfc421583b2933b 0x11ec253499f87e6 0x261c4cc88f29343) (w 0x192c13d498792fe 0x80c025899d0b96 0x17324cec97d0c3e 0x80c4ce83830712))) (q (q (w 0x199413d499d8c3e 0x26744ca89869347 0x74027801b02b2 0x2b4010801f0046) (w 0xb14053498781fa 0x26444a782d8932b 0xc5446789a31196 0x17bc32f86a4929f)) (q (w 0x222418a88cf129e 0x154010801d130e 0xbca4a7c0af015a 0x64c05349878686) (w 0xbca4cec2931323 0x8a44c349a3844a 0xe0c1c283f0930f 0x1cca4d3c019134b)))) (q (q (q (w 0x17cc2dc49a9868e 0x89412949ab8b32 0x26be11282f8935b 0x9ea4d8c3a50b99) (w 0x26ce18a882f0cbe 0x20624dac65b0b75 0x8400e894f1366 0xda24a7c0ad00a2)) (q (w 0x12a24d9c0ad0156 0x199438249b788fa 0x131a4ddc6db1373 0x1be418649bd877e) (w 0xd7e18d835e937f 0x1e6a4a7c9b3129d 0x1bb438c479b8f96 0x270e11682569383))) (q (q (w 0x271621984310e31 0x1c624e3c35705ed 0x210a4e4c64b0a12 0x26cc4bf89811332) (w 0x3f400f8023009e 0x253c4098055107a 0x95a028c05300a2 0x8a4053405583fa)) (q (w 0xd241a580a6929f 0x1bbc37884169303 0x272e23185949367 0x99a4e6c6c1094d) (w 0x9ce139827b0c5a 0xbca316c6650e15 0x274611489cf869a 0x1c924e9c35105ed)))))) (q (q (q (q (q (w 0x1be448b49d58a8e 0xcc444d49d78de6 0x276e2ad873493b3 0x5d24eec20305b1) (w 0x144055801f003a 0x1463d18402803b 0x132a0bac5a90b95 0x19ec34d47a3877e)) (q (w 0x27861d285c893bf 0xba24f1c46d0989 0x1c924f2c6d10662 0xc124f3c6ad0d66) (w 0x1a9c39349e98dce 0x11bc25a47278e52 0x66c28085668e53 0x19ec2fe892c93d7))) (q (q (w 0x1c124f6c6d1064e 0x18741e049ef8db6 0x117c35249f1878a 0x1d3a4fac2c313e7) (w 0x16642db49f78faa 0x27ee08f89bc93f3 0x122635d84890b69 0x1d363a687a10805)) (q (w 0xfc23d0c22d0bcd 0x12a24fec071074e 0x169c2e449ff81ea 0x280e0fe85ca9403) (w 0x29a502c32706c1 0xeb42e64a078236 0x18642e64a09840a 0x12aa505c5a5074a)))) (q (q (q (w 0xeac2524a0d88f6 0x28461028256941f 0x1e263b687cb0f11 0xdda19fc095067e) (w 0x2832509c1cb058e 0x8541204a0d8a5e 0x1abc3824a158bee 0x10c1754a178b6e)) (q (w 0x197c4984a198082 0x1b5410a82e69437 0xefc30c85e8943b 0x47c17c4a1f8b4a) (w 0x185422c83d69443 0x25360e3894c9447 0x17342198031075d 0x282410282570b96))) (q (q (w 0x169430d8a02944b 0x289e35785b69407 0xea42e647098e12 0x28ae03181369453) (w 0x28b6108832d05cd 0x1d5e20187570f4d 0xbd23d3c1f3048d 0x137c4e54a2f844a)) (q (w 0x50e0a182529397 0xbda518c61b0b95 0x187c2e54a33823e 0x1b1c48a4a358d7a) (w 0x28e6031813a946f 0xc6417a4a3b836a 0x28fe15c8368947b 0x266a520c391092d))))) (q (q (q (q (w 0x1ad42494a438722 0x196c2db4a458b72 0x146c5204a478b32 0x292e0e081349493) (w 0x902526c04f048d 0x181c2dd4a4f8416 0x47c2634a518722 0x29562cc85b494a7)) (q (w 0xd8a52bc6531269 0x1e942014a598366 0x1d4428987530f4b 0x166c2ce8005091e) (w 0x16e407480e10d6a 0x1b2c4344751948a 0x296e0cc81688ea7 0x11c42398a570911))) (q (q (w 0x7c435586b50d72 0x1d44249849703f2 0x23ac36c82d901b6 0x26cc20c88bd101e) (w 0xe4437688bf11da 0x1d4618d89188913 0x26d252bc12105f1 0x12261c8848903d6)) (q (w 0x122252ec4590af5 0xc6c50e44898c16 0x39451d4a5f859a 0xd7e15c835e94c3) (w 0x13544184a6390d2 0x29960d181b30b2a 0x266c485890306d2 0x10ac06d82b91332)))) (q (q (q (w 0x80c2e782d90716 0xac41b44a678d7a 0x1c44533884f14d3 0x26cc24489110cda) (w 0xc5444d88bf11da 0x266c4814a6b8dda 0xe2c21580db14ca 0x242c35e85cf05b2)) (q (w 0x1b2c4a54a658376 0x3f408b8869059a 0xb5c123804f029a 0x68c53281eb12be) (w 0xac430b881114d6 0x1bcc4418a67109e 0x1224488866d0e22 0x226c45f88ed1366))) (q (q (w 0x28e24a5c6ed062a 0x252c41880e50366 0x1c4444d8a67109e 0x1224488866d062a) (w 0x1bb445f88ed1366 0x252e15882468913 0xd824afc4350b9d 0x1c342444a658636)) (q (w 0x299e23784908913 0x17cc5234a6b9206 0x19cc3d0886894db 0xae41b0869d0636) (w 0x27e448a861d0d7a 0x122446886f31106 0x196c37683151136 0x29be0dd83688f43))))))) (q (q (q (q (q (q (w 0x68c0d989cb1061 0x29c611682f49397 0xd6a3d0c6050f41 0xbe417a811b0526) (w 0xa4e37986ed044a 0xb9a539c28f04d9 0x1b2c53981e90416 0xa4c43482cd0636)) (q (w 0x1bcc44186ef0d7a 0xb9a149c6ed1136 0x21a436a82cd0636 0x82c1138225122a) (w 0x3cc00c829304a6 0x22fc03d82d901da 0x234437988831022 0x1bb418a889b0912))) (q (q (w 0x28fa149c7a103d6 0xc5444d87a18366 0x1bb41498a759062 0x19b41018a348527) (w 0x28d41498910946b 0x23b44d9848911a2 0x1d9a149c6ed117e 0x28d604a87ad0fa6)) (q (w 0x226a53bc2b114dd 0xa4c427831514d2 0x29bc48589cb0dda 0x26cc38687110562) (w 0x122446888bf11da 0xa4c42783151136 0x10ac25242938dda 0xc5444d44898b2a)))) (q (q (q (w 0x272e37681b30e23 0x122635f84db0911 0x122448581bb0e21 0x24e44d989cb1062) (w 0x1bbc45f829311f2 0x12260d186ed11da 0x173a388c5990bb1 0x19b41d584ab05ae)) (q (w 0x24e44d986bf0d7a 0x1bbc45f829311f2 0x29ba49cc6ed11da 0x1da404a49b38572) (w 0xc5451f889a8ed3 0x4d2244c6ed0912 0x12224e5c1b50212 0x6d42bd4a798e1a))) (q (q (w 0x29f61db85dc94f7 0x29fe08486d705d1 0x132a540c22512e5 0x192c2e74a838a7e) (w 0x11641ec4a858716 0x29561c88a54950f 0x2a2608281011279 0x1242545c6b10921)) (q (w 0x168449a4a8d8a32 0x1ec1f84a8f8b3e 0x2a4e01782d89523 0x13c41880db0275) (w 0x92416c4a958346 0x29c0c98a9785e6 0x2a6411482f89533 0x120406c4a998172))))) (q (q (q (q (w 0x63e0c782d9125e 0x21a4084890303a6 0x22fc07e88311532 0x2a6e40880b911da) (w 0x23e40b4852b094d 0x120407284d301b2 0xb64187892f03aa 0x424481818f1536)) (q (w 0x22fc4768a9910d2 0x3f405c88311022 0x1fc03e813b0272 0x68c02788311022) (w 0x26e20c7ca950172 0x68c51f41d58dc2 0x2a54549818e925f 0xbdc14e8990831f))) (q (q (w 0x116c1eb499185f2 0x2a5629785069527 0x213c4858a771135 0x1ec4a681c51533) (w 0x28440888ed031e 0x11e426784a69537 0x2a7e135830c953b 0x63a3d5c7ab0805)) (q (w 0x14843834aa1838e 0x63a552c6e11547 0x29dc4274aa7838a 0x220a555c06f1553) (w 0x92418982f314c6 0x92648b889b05b2 0x1b74228845b12ed 0x1c1c2bd82810dbe)))) (q (q (q (w 0x924290836906c6 0x63c0a48aab0102 0x2a844858aa71136 0x203c45e88eb1022) (w 0x6440bf80b90346 0x63e54d88d10326 0x131c264847f0acd 0x298e2d686c28493)) (q (w 0x9623b1c7d10ec5 0x42409b4a9b80f6 0x1e463e887909543 0x1d2e3e9874b0009) (w 0x12ca553c6db0e49 0x962555c4750a82 0x190c1354aad80f2 0x3f429f84c4955f))) (q (q (w 0x1f963f280a69563 0x2842559c6db0e0d 0x1a342f34a1180e6 0x11643524ab58456) (w 0x2ae623784b6956f 0x1c1c55dc6b1091d 0x24ce2058932957b 0x552062c0750189)) (q (w 0x11a42c94abf823e 0xd541ab80a69583 0xbd4116868e9587 0x1cdc39a844d0c82) (w 0x265616389948c83 0x29a562c6bf0e61 0x28da563c3450686 0x13dc2614a378d8a)))))) (q (q (q (q (q (w 0x45c0a64ac989f2 0xbd408d894e9597 0x464262494f85ee 0x1ad424585b8959b) (w 0x2b3e237848e8917 0xeca568c0fd05d5 0x151c43c43b38706 0x1d4a569c87b1106)) (q (w 0x12c42ee47538d8a 0x1db63e5876c95ab 0x5423c4c7890129 0xefc2644ad781fa) (w 0x2b6e35a849095b3 0x2b7622584470b25 0x17b256fc6890e65 0x36c0a74ae18ce6))) (q (q (w 0x2b96245848e95c7 0x2b9e2a8854d12ed 0x1c0a574c3410e6d 0x1ec0ab4aeb8db6) (w 0x1f9643a87e495db 0xbd2577c11f0991 0x19063208af18452 0x1f1a091c12305ed)) (q (w 0x142d1875b0f16 0x2bce2d481e88f8f 0x1c0a4cec0bf1339 0x8541214af58a32) (w 0x2be61c883d495ef 0x1ee23a7c74f0009 0xbaa4bac40312ea 0x1e2419d4afb8212)))) (q (q (q (w 0x1e2637c87388677 0x27de00289f70ee9 0x2a423b6c76d0129 0x42425a4a91877e) (w 0xefc2f24afd88de 0x2c06545870695ff 0x19ec581c5990bb5 0x259e0248966960b)) (q (w 0x2aba4f5c44b13d5 0xe141e14aaf8536 0xf061c283c08787 0x15a21e2c3850789) (w 0x112c2b245698896 0x15ae225856a8acb 0x1a422d8c3890b61 0xe0c1d84691889a))) (q (q (w 0x12161c384848763 0x8ea2b3c44b0acd 0x12c11a423b8096 0x1a3e226868e846b) (w 0x8e211bc04b046d 0x12409442398096 0x49602481248253 0x49a095c0490255)) (q (w 0x111c23541278092 0x20e023808288d7 0x1f203fc04700fd 0x11c040407d808e) (w 0xebe1c183ae8103 0x4423c4c3510f11 0x10408941118082 0x118621f84608227))))) (q (q (q (q (w 0xeea1dcc0450771 0x1141de43bb808a 0x19601f8064877b 0x1a2033c03f00cd) (w 0xdec1cd4069807e 0x155622185548737 0x155a2a9c4430aa5 0x111434345578886)) (q (w 0xe761bd839c8d0f 0x87a2d1c3810b45 0x10c10e421f8086 0x43e020810e843b) (w 0x88210dc0430435 0x1ec4be42218086 0x279616689e492fb 0x27e24f8c38513e1))) (q (q (w 0x13744fe49f98be6 0x2a5623d8a9493fb 0x2522493c6d5124d 0x26944cf4949807e) (w 0x26361c4898c933f 0x24924d2c381151d 0x3451249258dae 0x2a260208a88944b)) (q (w 0x2a3e39686370d21 0x123adc75b0009 0x1d6400247558eaa 0x1d663b58094800b) (w 0x2523b3c7670129 0x1ea420140958ede 0x168e3e285a28807 0x1d9a3b5c7d30f6d)))) (q (q (q (w 0x1f543c747678fa6 0x1d3e3ea874e8edf 0x168a028c7d500a1 0x1f443cc45a38faa) (w 0x1dde3e887768f1f 0x1d523bec7d10ef9 0x1f043ce47558f96 0x1e763e087be8f33)) (q (w 0x1e4a3d4c7c10f65 0x1f0400247938f82 0x2563e08094800b 0x1d92201c7c10805) (w 0x1e2c3b947658f16 0x1e063c587808ee7 0x623adc78b0eb5 0xe0c00c43898712))) (q (q (w 0x101e20380188707 0x621c3c3870031 0xe1400c437986f2 0x10462088018870b) (w 0x623c5c8a30031 0x20ec00c47b3913e 0x1efe45f80188f6f 0x623e0c8b30031)) (q (w 0x22ac00c47c5916e 0x1f4644380188f97 0x623e9c8570031 0x22ec00c47d5903a) (w 0x664578018903b 0x105a00ac015082d 0x5c20b400d801a 0x105e3f68416802f)))))))) (q (q (q (q (q (q (q (w 0xeea1dcc37d0771 0xdf41de43bb86fa 0xee622083b8877b 0xef21ddc4410775) (w 0x11241e143bd8882 0xf0622483c08787 0x2a3a1e2c4490789 0x1fac1bc47ed8542)) (q (w 0xe16026838486f3 0x105a3c5c7f30f15 0x11244f844178fea 0x215e3788a949077) (w 0x1eda3d9c7ef0f65 0x20443df47b78fba 0x1f0640287c08f7f 0x1f2a3e2c8090f89))) (q (q (w 0x1fe445347cb8ffa 0x1f463f487d08fdf 0x1f523e9c7e10fa5 0x203440e47d58fb2) (w 0x6640080188ff3 0x12aa400c6d715f9 0x543f748058706 0x14a436e87a4903b)) (q (w 0x221e38587050a2a 0x11f408a816301b1 0x227e2ce86ba82c7 0x1efa451c59b0d75) (w 0x229e3628a370462 0x22ae21b84330955 0x1b0a457c351137d 0x1d405348b38b4e)))) (q (q (q (w 0x45c0b1814d13a2 0x16ac32448b781de 0x193c4bb48bb8d12 0x1afc25348bf855e) (w 0x24143068846937f 0x2a3e34485e493e3 0xb2254ac6d105cd 0x196c3524afd8132)) (q (w 0x172c21983ae960f 0xae43524b098b9a 0x8340f682429617 0x8441528244961b) (w 0xad43524b0f9512 0x2c4e1068a889623 0x154a58ac25f1279 0x8445894b178f7a))) (q (q (w 0x16c0f9802a9627 0x2c6607480870726 0x288a40ec0171039 0x544374a2380c6) (w 0xac41b04b1b802e 0x2c7e32586a4963b 0x25da590c6c10985 0x114c1ec4b2388aa)) (q (w 0x1cac36085e4964b 0x2942395c4c9098e 0x343e84b278cb6 0x1242594c017002a) (w 0xb041234b2b88e6 0xacc042827a965b 0x9842d081dc965f 0x18c30a824683bb))))) (q (q (q (q (w 0x1740df813a9663 0x150c2a589769667 0x2c6e0068b1a966b 0x177259bc20b0485) (w 0x1e3c1dd4b398b32 0x19ec3914b3b8eb2 0x1b3c4ea4b3d8d9a 0xe2c1da83d2967f)) (q (w 0x192c33985c90bca 0x2d062d286a50d46 0x2cd25a1c67700a1 0xd825a2c45b08a2) (w 0x19cc34e4b478642 0x1a3a5a5c64b1693 0xa7c3484b4d852a 0x2cf25a7c5e50bd2))) (q (q (w 0x1b9c59f4b518dce 0x2d5614e823696a7 0x3945abc51b0921 0x3400a87d296b3) (w 0x49a3e9c85b002e 0xbe40ce8b5b819a 0x18dc3474b5d85ea 0x36c07e813696bf)) (q (w 0x7ac10582d905f2 0x16da5b0c247048a 0xc8459f4b6383ea 0xcac3ac4b658dce) (w 0x19cc2f24b678652 0xfc09b4b69876a 0x11bc5ac4b6b8082 0x2ca64468b2896db)))) (q (q (q (w 0xbf610580fd05f9 0x20725b7c32114b1 0x18642e4481d801a 0xcd43924b718742) (w 0x11c4285849096e7 0x19342cd85b696eb 0x11843d4877e8c9b 0x19ec36687208f53)) (q (w 0x2de61908b5096ef 0x3400b80150f6d 0x2b861058ae096f7 0x2dea5bec6730bcd) (w 0xe5c0284b7b9082 0x1c8a5bfc64d0b76 0x2e0637383330cfe 0x1a9434e84551685))) (q (q (w 0x2e0e0f682469687 0x2e16373854b16e5 0x2e1e1bf83810d75 0x2e2622284430e41) (w 0x2e2e0c181850e49 0x124424984210739 0x1da43c6874f08e6 0x62c5b94b8d8ece)) (q (w 0x27dc0894b738dce 0x2e3e237847313ef 0x11c4285854309e9 0x11c427584909723) (w 0x2e2c5b981349727 0xc741b04b958dce 0xdec2494b978556 0x2e4c2a94b9986fe)))))) (q (q (q (q (q (w 0x144c5c984f49737 0x124a27ac47102be 0x1a725cec4910842 0xad41224b9f856a) (w 0x15c01482469743 0x2e96328869c9747 0x1a725d3c1f50481 0x110c2bc4ba98cb6)) (q (w 0x227c1ce4bab887e 0x1d343ad878d05a6 0x7d43264bad8f56 0x2ec615f8366975f) (w 0x2ece1c383890d85 0xe725dac1c11755 0x1f343434bb78f22 0x107420d84969773))) (q (q (w 0x10fc22286a29777 0x26264c4889a977b 0x2efe39e87411215 0x4e25e0c5450aed) (w 0x17725e1c041007e 0xb3442a4bc58b42 0xc8458e4b87970e 0x1da433c87a4978f)) (q (w 0x9125e4c74f1276 0xd8a010c2410042 0x117c3b44bcb8376 0x20625a1c6a51686) (w 0x6e42bd4bcd862a 0x2f460f58b30979f 0x21aa0f7c1ef0b6d 0xcdc3b44bd3862a)))) (q (q (q (w 0x7041b44bd58672 0x2f6607e82f697af 0x1b243944bdb896a 0x1740d8813a97bb) (w 0x2f861c585ce97bf 0x223a40ec8d51039 0x2f9618a8be3978e 0x1fe25f3c53f0e49)) (q (w 0x23a400b800d002a 0x28d651a846097d3 0x2fae34e86a50512 0x4d25f6c34705ed) (w 0x14207fc0df01fe 0x2dfe3268b7f0cb2 0x176a5f7c32f05d1 0x1b1c2ec4bf18426))) (q (q (w 0x2fd6110824497e7 0x24020d5c1ab06c5 0x173a5fbc67315fe 0xee42ee4bf98b52) (w 0xb9c58982e897f7 0x7b410682409627 0x1e9e02b87a697fb 0xda25ffcbfd1276)) (q (w 0x19d42ec4c018586 0x301619089189807 0x28fa603c47f0d85 0x200c4bb4c098382) (w 0x2512605c8df1162 0x2e644bb4c0d81b6 0x197c3824b6b96d6 0x169430c85ca981f))))) (q (q (q (q (w 0x7be2ce81ee9823 0x304e21f84450d35 0xe7260aca190fbd 0xdec2474ba39746) (w 0x110c2b94c1786fe 0x19743814c19887e 0x19dc3914c1b8a46 0x307e03183d4983b)) (q (w 0xaf4610c1bd06d1 0x1ffc45689769847 0x203c45e8976984b 0x1a0e3418722984f) (w 0x1c8a614c471091d 0x7dc5224c2b8662 0x8c42f34c2d8732 0xca41b04c2f8b5a))) (q (q (w 0x167449d42ab8556 0x2fcc4714c318f4a 0x111422085970b4a 0x30ce35a85dc97e7) (w 0x30d6166810517dd 0x16d2516c2cd1459 0x60409b4c378b36 0x30ee37089509873)) (q (w 0x30f614482830481 0xb5616a84730d75 0x15da44fc2d3113d 0x2c0261fc1810316) (w 0x236c6124b018a4e 0x310628c8706984b 0x2e42621c5271565 0xcb43ac4c4582be)))) (q (q (q (w 0xcc450e4c47865e 0xcc45a94c49859a 0x18be31786ba9897 0x313609084811379) (w 0x313e2da86b5091d 0x25da628c29f0469 0x314e24b8b75071a 0x1b3c2598b690e41)) (q (w 0x1b3c2a3872096d3 0x315e36084a898ab 0x173262cc55b12ad 0xbb262bc3a518ae) (w 0x1dbc3b04c5b8212 0xb443a74c5d8736 0xad450a42cf859e 0x153c3ac4a1583ea))) (q (q (w 0x8cc503454f8f4a 0x281e56382f505ee 0x4ea62fc6b30e45 0xec2630c05701c6) (w 0x492631c4a7006e 0x1dc41dc4c658322 0x4d455885768ee3 0x1764109877098cf)) (q (w 0x1e3c3d247718bb6 0x82c51e4c698772 0x31b61e686a298d7 0x9aa637c69307a5) (w 0xee2638c29703c6 0x31d63a78c738f2e 0x1aac23784730bba 0xa7414f873298ef))))))) (q (q (q (q (q (q (w 0x6243bc811098f3 0x1d5617582e70eaa 0xc9463dc1af06c5 0x31fe0b3830c98fb) (w 0x320642886e110cd 0x17a2641c4dd0951 0x8042094c858b4a 0x322631b8718990f)) (q (w 0x21ba645c9271511 0x1a3a646c0f101f2 0x18543514c8f8542 0x1ae425a4c9188b2) (w 0x2c8a649c10914fe 0xe9c4ff4b2388be 0x325e3728720992b 0x1b0a64cc52f094d))) (q (q (w 0x1ad42ec4c9b8b56 0x13c1518252993b 0x328607e84c8993f 0x2cd2651c6e512ed) (w 0x19ec59e87270dc6 0x329e23c84a4994b 0x32a6122804f02a9 0x328a655c46f0965)) (q (w 0x3340954ca38dc6 0xc643934cad82ae 0x6840914caf85ea 0x1762124c4c90492) (w 0x492658cb3d0d5e 0x130c0cf8125819a 0x11642bc4cb3898e 0x172c33683ae996b)))) (q (q (q (w 0x16d265bc5a90b9a 0x32ee1f68cb98716 0x1c0a65ec0f705b1 0x36c2534cbf8d5e) (w 0x2c162f88b049983 0x17c4366867b0e21 0x132439782f68e23 0xedc1eb472f823e)) (q (w 0x3240874cc38bf6 0x331e1948b3c998b 0x319e28480db18cd 0x95a664c20b0bbd) (w 0x25da665c02d006a 0x1c12666c67f0cee 0x22fc4bb8ccf8dba 0x193c6674cd1855e))) (q (q (w 0x333e1c584aa8c9f 0x1534367867b0e41 0x335635785b499a7 0x25da66bc0fd05f1) (w 0xda266cc5490a82 0x2b4215ec2bd0386 0x70c4bb4ad1859e 0xd841b48c7d0646)) (q (w 0x109c28687a499b7 0x1c1a66ec7070e0a 0x33862868cdf8dbe 0x338e2d285a90475) (w 0x1d3a672c41b12ed 0x4dc673c0df01ce 0x4241db8ab899d3 0x1ae425b4ceb8daa))))) (q (q (q (q (w 0x33be167876899db 0xbaa395c3bf0e55 0x4241db84b70d72 0x83449e4cf18daa) (w 0x1ee42aa493d8422 0x22fe32e88be99e7 0x22fa67ac1a306ed 0x22fe383870b0dbe)) (q (w 0x22fc286851d19a1 0x30cc25948bf864a 0x2bc055857899ef 0x33ee66a870499f3) (w 0x33f605680af0d49 0x169450f8c5115fd 0x2d40c6875899ff 0x3406140857b0aee))) (q (q (w 0x340e0ab819102a5 0x1cca682c11b02a9 0xe6a683c68d0692 0x2912684c74b0f1a) (w 0x150c2b94d0b8722 0x145466f4d0d8a1e 0x47c268897099bf 0xbee08d82fa9a1f)) (q (w 0xb1c1628ac7014e 0x344e33d85da9a23 0x15ca618c59b1861 0x82c1294d1588b2) (w 0x143c2a185769a2f 0x346635b85b68a1f 0x346e24986b50b69 0x141a68eca8b0e05)))) (q (q (q (w 0x257a067c483019e 0x2b14265495f8876 0x2b16224844b089a 0x7a2603c6f7180d) (w 0x310268fc299053a 0x17aa546ca8d0d62 0x1c92620c61d077e 0x1c82690c6c5064e)) (q (w 0x1b3c2a385d90d5e 0xd4418b4d23876e 0x7f41c285e89a4b 0x2a8a693c5a5040a) (w 0x2ec12b4d298db6 0xb40aa4d2b84aa 0x8c417c4d2d82a2 0x156437b87349a5f))) (q (q (w 0x65e0cb81269a63 0x1252699c07904b5 0x176a69ac37f06f6 0xbba69bc5990be2) (w 0x1cc269cc2cd0662 0x2c1269dc44d0896 0x152c3924b058d9a 0x34f63688bd50ed2)) (q (w 0x34fe023804b04b1 0x129c25280f10705 0x350e1988b509a83 0x34da6a2c3bf07e1) (w 0x223a6a3c67b0d9e 0x82c6574d498572 0x352e2a38d470cf6 0xeca6a6c2b91121)))))) (q (q (q (q (q (w 0x8043df4d4f8866 0x146c2bb4d5183f6 0x3556102825a9aa7 0xbd412c8079158d) (w 0x34c0cb4d3f9a7e 0x355e32f89ee832f 0xfba6acc22d05f1 0x12da6adc0730752)) (q (w 0x1b042554c339866 0x1b4c35785dc9abb 0x35860f582d89abf 0x358e114835505e9) (w 0x35960da85210af5 0x359e024804b05f1 0x12a425384310761 0x35ae65c84a89ad3))) (q (q (w 0xe1a6b6c5090e15 0xb646b7c1fb0402 0x11646b24d7188fa 0x35ce24286c29acb) (w 0x105431b85390e31 0x1cc4150868f0816 0x18d26bac6ed0e6a 0x1cca6bbc67504ca)) (q (w 0x2ae26bcc6f906a2 0x1b6c3904d7b81fa 0x35fe01b83ae9afb 0x360617c819d05e9) (w 0x151c59f86b10965 0x17d42cc8a7c9b07 0x361622d857894fb 0x116e22d81c30af5)))) (q (q (q (w 0x361e24081210995 0x2ce2540c0131501 0x3945244b398bea 0xa442d2823a9b13) (w 0x332c01b825b0b9a 0x19c2016c00b005a 0x19ec6914d8b8c6e 0xd3417a4d8d8bf6)) (q (w 0x1fc12b434d8452 0x48c053407f9a56 0x1341e04d8f958e 0x25ce6b389728783) (w 0x165c35a89450b99 0x364632b8702928b 0x2802642c61b1909 0x1a72500c3a50c3e))) (q (q (w 0x17226c9c65b0552 0x187469f4d958c3e 0x187c5084d3f845a 0x151c2a18c689423) (w 0xb1c1628d8e98d3 0xb1c6994d3f9a7e 0x365e1168c849a67 0xedc64ecc9d096d)) (q (w 0x12f41f64d998bf6 0x17d42db44bd8982 0x363447e44c18b32 0x4ac0aa4d9b9196) (w 0x1c2a6cec09900ea 0x8546784d9f8c96 0x11642fd83d29b43 0x63e0c781d69b47))))) (q (q (q (q (w 0x1f26d2c3a50951 0x2e40404da7817a 0x36ae681812a9b53 0x3cc6d6c20105b1) (w 0x17402b8cee9b5f 0x1eac1dc8c0299df 0x78c11b4c038f3e 0x11cc3ad8c029b63)) (q (w 0x1341e14c0388e2 0xf1602683c48787 0x58a41dc04d1075 0x21d458d416381de) (w 0x2a3e2d58a8e9637 0x262245dc6f51175 0x229c3a94989977e 0x2dc62d28b70914f))) (q (q (w 0x34e25c8c6e51721 0x187c6ad4bbf8da2 0x29562fa8a549a73 0x31120eec2d303b9) (w 0x186467f4c458dd6 0x2a060088a8099ff 0x27ea693c61b1a4d 0x2e40c749fb89ae)) (q (w 0x28965088a24831f 0x309a4c8cd671321 0x1045c74c2791d6 0x334e3728cd2971f) (w 0x342265bc00b196d 0x110c6344d0986f6 0x32763698c9c98d3 0x13d259ac4431669)))) (q (q (q (w 0x110c57344f58dd6 0x153e221854e95cf 0x24b262dc6d718b5 0x1b5c649492d8daa) (w 0x24f6021893c9927 0x3362491c6d71245 0x10fc5914cd98886 0x33362228ccc9647)) (q (w 0x2d126adc6cf1b05 0xfc6774b458886 0x26d630a89b499df 0xbaa680cbab1a01) (w 0x11145e44d838dae 0x31de35a8c769793 0x314a5f5cbbd17d5 0x2e645c64c539a6a))) (q (q (w 0x33461618cd0971b 0x2aca5d6c37b1759 0x1bdc58d4d358a32 0x2e3a6d9c6f90dea) (w 0xdf46344b8f86fe 0x22de00788b698d3 0x26d202fc05f1525 0xdfc63b49b583ea)) (q (w 0x2fae0218bea98ef 0x17226dac0750299 0x18f41864db78d82 0x82c5be4db98df6) (w 0x36ee4f38a1c96fb 0x16b44d48d070469 0x26a62f585e50d7a 0xbd40f4829906b5))))))))) (q (q (q (q (q (q (q (q (w 0x18c09c4d079b02 0x36fe28e870a9b7b 0x37063b687790225 0x2b326e1c6d90e0d) (w 0x17409c4acd8902 0xa2c39041bf837e 0xe4468d4dc58e4a 0x26d26e4c60b1b8f)) (q (w 0x11b424849b58722 0x2cae06f8b2a9b97 0x2a52616c0e71859 0x1845494a958662) (w 0x373615f88469527 0x11826e7c54d0e49 0x1aa41734dd18f5e 0x11bc49446a98d6e))) (q (q (w 0x374e11882f49253 0xb9617686ad05c9 0xbb66c0834d014d 0x366e4868d9b1209) (w 0x3756168810105d5 0x2ba6225844d15d1 0x1ce26ebc3a507d5 0x36ce18c831b1b66)) (q (w 0xbaa6ecc2b712ed 0xd1c39b4ddb8192 0x2c6c3c488ec9bbb 0x101422686e10db6) (w 0x1e26206840f0896 0x377256ec1cf15b9 0x16ea6eec44b089a 0xbc42f64ddf8722)))) (q (q (q (w 0x1cdc69d8ac50d7a 0x23b4472885b11b2 0x1b1436386cb0d92 0x3786224844b089a) (w 0x2a526f1c68100a1 0x8541724a95859a 0x379e0e1875c9bcb 0x17b26f4c31906c1)) (q (w 0xc6c5e54b219642 0x37b608b82f89bd7 0x112c202844d1b65 0x37be07e84b89b67) (w 0x25ba11ac1e30469 0x11f41c34df18a8e 0x37d60ff82071be7 0x2c6a6fbc6b116ed))) (q (q (w 0xafc5024df98626 0x113437687389bf7 0xc846fc4dfd8896 0x23b4207840d080a) (w 0x23a458e83191bfa 0x37e60da8576880b 0xad41204dff8a8e 0x380e18a88e89c03)) (q (w 0x3472202c405111a 0x381e0728e058a4e 0x21d2704c93d05d5 0xa449d4e0b9436) (w 0x383e294870a9c1b 0x1e246074e118cba 0x382a709c4050f13 0x25da705c405061e))))) (q (q (q (q (w 0xc9420e80b30dbe 0xda432787050646 0x197c1b0870b0d4a 0x184c45087f1087a) (w 0xafc2028e1310b6 0x1c2a202ce0b111a 0xedc259443d8cba 0x23b46d989188cbb)) (q (w 0x1e2442d8c0f0db6 0x101620288408f13 0xb8c18c82f310b5 0x177c59e80fd0416) (w 0x1b1436d83b71b32 0x1c0a3f8c67b0bf2 0x162c420c5090cbe 0x112c62a88dd09b2))) (q (q (w 0x230c33d86db088e 0x186c2f248a18fe2 0x1014224844d0b4a 0x382e4dd88e09b67) (w 0x228645088e51b66 0x2cf4709cdb311c9 0xc3c43a86db0662 0xe2270ac789111a)) (q (w 0x1b0c16c85a901f2 0x1bfc70a885b1b0e 0x103c2258203061e 0x10143fa8449081a) (w 0x1c6c3c4888d0e02 0x26ec470840d88f2 0x310c46a88a111b2 0x230c3f88e12881f)))) (q (q (q (w 0x1d0c26684d911b2 0x382c38d8701081e 0x1fc420688d8881f 0x10367058db311ca) (w 0x1124223861f1bad 0x10344614447880a 0x1036705840f088e 0x10362068c4311a9)) (q (w 0x30ec207c30f10e9 0x2b12223c789111a 0x29fc17488d901fa 0x113439b83191bc2) (w 0x377442d82cd0896 0x1e244468ae910ea 0x2b72224c40d11da 0x1cfc224882309b6))) (q (q (w 0x10344768789111a 0x103a206c44711aa 0x23743c4888d154a 0x29c4202440d881a) (w 0x103e2068e02880b 0x2f3a223c75b0f3d 0x37f4476444988be 0x1a8a225c3190642)) (q (w 0x19dc31a444d815e 0x1bfe1c583ee8c6b 0x1034474844b06c9 0x103418988e88897) (w 0xd6c20288e48f13 0x294051871b16f2 0x2372051c875111a 0x1bb469d873b0376)))))) (q (q (q (q (q (w 0xbfc051844b11da 0x223420688e90572 0x28c18988748147 0x21d2051c40d11d2) (w 0x28c42d87890ea2 0x15e2051c40f111a 0x12b2052c577083a 0xea41c14405874a)) (q (w 0x1f605c807c881b 0x2472207c6090b6d 0x13fc361444b899e 0x2f406182588f13) (w 0x349c512807e8fe3 0xa8c12d47f58b4a 0x129401b84a69047 0x1fd630d87f490b7))) (q (q (w 0x1b41d1846507e9 0x1cc1d18d4480db 0x29e05180a680e7 0x25321d1c0a312b5) (w 0x28c4c844658146 0x2236051894e90eb 0x2b0a450c0a31301 0x28c4ce48c38146)) (q (w 0x23660518ac691ab 0x22da00bc0a3002d 0x28c00a48b78146 0x36051800c802b) (w 0x92246ec0a3140d 0x28c6c742498146 0x23960518d1091c3 0x34fa474c0a31329)))) (q (q (q (w 0x28c17648ed8146 0xbb623c844a8147 0x155a225c64703d1 0x2ca2323c57b09d6) (w 0xc64179494d8a6e 0x3f44adc20b129f 0x26460c481389303 0x2656024804b05e5)) (q (w 0x2676024804d098d 0x12b2503c6f90d85 0x8c44b94ac3874e 0x2b162d486c292e7) (w 0x14dc563c66d1381 0x5c00687c495bb 0x5c1c14ae9802a 0x34ee20b8d11802a))) (q (q (w 0x6269fc3ad0756 0x351600a800d002e 0x1b0a563c535158d 0x8a40534d8f8902) (w 0x375e29b8d449b67 0x22ca6eec5a50d85 0x19cc6bc4de18dea 0x1b1c36488fe9bfb)) (q (w 0x382e33585ce9c07 0x384e34485ab0bd9 0x38562f6883b0bcd 0x385e376873b0e61) (w 0x29a70cc5650e71 0x1ac0ab4e1b80ee 0x22ce4598d3e80d7 0x223202ac22500a9))))) (q (q (q (q (w 0x17a270ecd671186 0x1bdc69f4e1f8462 0x2b062328ac09c43 0x1a1c711c0050f99) (w 0xc8c15783609c4b 0x47403a80a6855f 0x1732713c15102ae 0x4642064e298742)) (q (w 0x287c39583f1044e 0x186c26b83bf00f6 0x72c0e280a6881b 0x2b7e37a8ade8e57) (w 0x271a472c22d11c9 0xeb44ff49c78236 0x29c036800c93ff 0x8cc1188563070e))) (q (q (w 0x2b64547847f0096 0x27ec6268619143e 0x1732036c11f077e 0x135c0364563806e) (w 0xa8456088c280db 0x13439d8e1713b6 0x135426286bf0992 0x2eca4edc55b023e)) (q (w 0x25ca4fdc0f101f2 0x16b470f49738026 0x326e3778c9a9583 0x8b42d681fb1a0d) (w 0xb641008d689c3f 0x38b60f5894a9c57 0x48406c89eb1b0d 0x8cc4e749eb8902)))) (q (q (q (w 0x38be69a8842939f 0x62718c0ed0fdd 0x3b407981411a5e 0x53401780809c67) (w 0x2902017c0990326 0x16da520c39115ca 0x110459d4ae58c16 0x38d62a38caa9677)) (q (w 0x14263dc32b18f5 0x38de2bb80a50a16 0x1d623ccc7990efd 0x361271cc1a7036e) (w 0x28f459f4d858372 0x335c25a4e3b845a 0x151c1168e3b0d62 0x2c744274e3d9122))) (q (q (w 0x39065e3887a9c7f 0xb62721c0fd17b9 0xc645e5402f805e 0x34a44264e4585ee) (w 0x391608f8e449c8f 0xbdc189802f06b5 0x392e62189089c93 0x391471988f11c92)) (q (w 0xbe411984d709a2 0x2f2c4854e33823e 0x47c17b83191c66 0x21145b288349c67) (w 0xc4c722c1bb14d2 0x393e18c8b1c9c9b 0x151c5ee4e5185ee 0x395653b8e469ca7))))))) (q (q (q (q (q (q (w 0xd8a719ce331c9a 0x38cc5544e4d8632 0x38ce1898e409553 0x1eac0d381b70eb9) (w 0x395e66f864f14d2 0x1c1438382ab084e 0x38cc4848e598db6 0x242c3ff88ad11b6)) (q (w 0x1f42554caa9108e 0x392472dc0ed01e6 0x135c17c8d2f0466 0x2d4c4354e49823e) (w 0x397617b83190626 0x14dc20380390955 0x215c17a8b290462 0x326c59f81650632))) (q (q (w 0x223c23686b10626 0x2f7425a856905b2 0x3f408b811b0282 0x392444885471cba) (w 0x2aa4449889b1ace 0x392669488988ad3 0x2aa4449889b0ad2 0xe241508e148ad3)) (q (w 0x16b46d683889553 0x39860a082d89cbf 0x321a731c22d05f2 0xa843488e6303f6) (w 0x45c0a08e5f1c2a 0x8b417c82f5023e 0x386a2b4cd670ad2 0x11425c4c87808e)))) (q (q (q (w 0x1de40874e1b8082 0x1a146514e5f8eda 0x1c9439381af08a2 0x398e22d85770ae6) (w 0xdfc45485470965 0xa5c6d84e6586fa 0xbe45aa82f69b63 0x37366e68b4696ab)) (q (w 0x24fa728c11f1ca1 0xd8a22dccc708b6 0x36c22d456f8ade 0x8dc1ad81d9005e) (w 0x20f441a829d0dce 0x135c18982f905ee 0x20fc2b4884b023e 0x29dc0dd87db1072))) (q (q (w 0x116c4b2884488b7 0x116e53b81bb0a36 0x121c22d8e2f1099 0xc4c723445b94ee) (w 0x24fe4228b65106a 0x29dc22d884309a2 0x2acc2948e5688b7 0x259648486db198e)) (q (w 0x236c2b489071c66 0x116c42387ff115a 0x81c0ff801888b7 0x36c6e584ca9c5f) (w 0xa741ad802f0342 0xc4c17c82f70786 0x3712723c11f09ae 0x2e44028876d0dc6))))) (q (q (q (q (w 0x5ac20d87750ef2 0x123c61f8cc50372 0x2f742bb85730922 0x391c448854708de) (w 0x222c16d812d0a36 0x22626e2c7e7110a 0x224c6e28e479a6a 0x397a6e2c56908b6)) (q (w 0x12cc25c8a9308ee 0x222c16d812d170a 0x1a142a383b70fce 0x3922342c6011a46) (w 0x397e4358d238626 0x137444888890d0a 0x20dc6e2888f09a2 0x15a422d88971126))) (q (q (w 0x2f9c265445b9532 0xbca5f3c46d0d62 0x2b4a6d9c9951b66 0xe1c4024ad396f2) (w 0x2de61db8d5a900b 0x1c94373887110f2 0x2014284896c9ab7 0x1c8434087aa9b8b)) (q (w 0x1fec651875d0a1e 0xbca733c0a51756 0x256c2ee4e698416 0x12cc35886b50e4a) (w 0x39ae28d8e6292b7 0x2a9c45c880b119e 0x39aa736c727088a 0xc4c43887e310da)))) (q (q (q (w 0x1c9c37384451cda 0xc4c43f4e6b8e4a 0x1b9c737c9131cdb 0x39ae73587250db6) (w 0x1b9c738c31310ed 0x398c290872511ee 0x231445287f711a6 0x398e18c8e6b11ea)) (q (w 0xe1c735c0f305b1 0x14fc2658d871ade 0x359c17b83c31cc6 0x15a426884d7135e) (w 0x2de44804e6388b6 0x2dda5bccaa7119e 0x2a47338e1b1946 0x68c0eb8bab014a))) (q (q (w 0x26546e288b702c6 0x2de418c832b0652 0xb6410081fb0626 0x399422d84e101ee) (w 0x82c53e40a59cc6 0xbcc43c887110fa 0x2946ad83190642 0x138407b82d90406)) (q (w 0x244a052c45b1cc6 0x26ec73741638626 0x22de47f890d16ca 0x14243b980eb02ed) (w 0xe5432984ab0f56 0x26ac260838b071e 0x11f44c581bb02b2 0x231c3e588fd018e)))))) (q (q (q (q (q (w 0x110c2a185471152 0x80410188b7014a 0x3dc16c81eb03f6 0x15a409684e1090e) (w 0x23ba052ce6308b6 0x34a447b40eb92de 0x21da260c31312de 0x13040758b6512de)) (q (w 0x130606d82d881d7 0x24023b9c4dd01d5 0x23bc28d83131566 0x1dcc2a38ad309ba) (w 0x151c07547739cc6 0x29426e877311fe 0x3712052c5691cc6 0x7ec10087cb0a8e))) (q (q (w 0x1f2a075c4e105b2 0xb643b9c1fb0402 0x7ec10087ee916f 0x137445b8e5305b2) (w 0x47c08b814101d6 0x116c05280fd0092 0xe444ee8894814b 0x2f9c248848f01b6)) (q (w 0xf0c44483190a36 0x134426b82f7111e 0x1c92075c56908b6 0x2ce4358820b129e) (w 0xb6410188950966 0x222427083b701ee 0x68c6a949959122 0x223c03d8547029a)))) (q (q (q (w 0x36c5ab4ad389ba 0x223c2378ad316cb 0x22442a3899509ba 0x15a444b845b01d6) (w 0x8043e840eb814a 0x50416c899583f6 0x116c05280eb022e 0x27ac6d68018814b)) (q (w 0x3b4079801881d7 0x296a075c9af01d6 0x24241798313141a 0x26ac4dd820b0716) (w 0x64482898b1672 0x7ac0fd82010406 0x13841db80f705b2 0xf0c46480eb11f6))) (q (q (w 0x80400c40eb920e 0x373c5d649eb83f6 0xc4c43d86e70642 0x108c32983991212) (w 0x31c4fc89ab1376 0x7ac10189eb120a 0x1ffc46d890705b2 0x1374478846f078e)) (q (w 0x224c07584d711f6 0x3ae052856908b6 0x2b4e07989af0031 0x29422d80eb01da) (w 0x5044f582d881d7 0x116c05280eb022e 0x1efc6a88e6a814b 0xf0c4b7853f1b0e))))) (q (q (q (q (w 0x134426b89af11f2 0x2442075c90b023e 0xb640f58203148e 0x234427085ff01ee) (w 0x80c5368910948f 0x15a448a82d903d6 0xb625bcc45b014a 0x2d945bc4bab9aa2)) (q (w 0x291c26e88f908de 0x3ac48189151216 0x2942b4845b1136 0xda405a8578814b) (w 0x31ec34089770386 0x14742868cc71afa 0x3ae36d85471566 0xf842b38195029d))) (q (q (w 0x131425384a909ee 0x47c4b884790786 0x54405c88748387 0x15a608f845b82a6) (w 0x2114373832113a9 0x15a44eaca77106a 0x2402523c313014a 0x15a45b2cdf11a6a)) (q (w 0x23bc07588f696f3 0x3ae46987f7114a 0x294523856916f2 0x2de60d18362948f) (w 0xc641a78c8702aa 0xbdc5aa83c3045e 0x174c08f824905f2 0x31ec5b280ea98f7)))) (q (q (q (w 0x2d5a075c313014a 0xd6c0d084c508da 0xbdc1c2822f16af 0x36c07680f305f2) (w 0x2d96052811f0492 0x27545b28a771085 0x2402075c0eb148e 0xc4c72a49d59a52)) (q (w 0x2940e18e44948f 0x3dc52380eb0ba6 0x70e69180eb81d6 0x43c0d18e370ee9) (w 0x3f434082d502a2 0x38d45ee8c550baa 0x151c373812d170a 0xe944db87d085ab))) (q (q (w 0x2f6a340c20703fe 0xc641c584a908da 0x1a0444a8b531356 0xb6434281eb1112) (w 0x22442a382d5111e 0xb6c0e1886b0ad2 0x20dc442888b014a 0x2b6c2ee41c381d6)) (q (w 0xd3c64389930a36 0x2d5417b820b045e 0x20dc30085d305f2 0x2d5a16ac11f01b6) (w 0xbe417b888f053a 0xed41e182d501ee 0x174c052811f0492 0xb560e180db01d6)))))))) (q (q (q (q (q (q (q (w 0x223c340c51b14cd 0xb5444880db01ee 0x2592075c0eb0386 0x1ffc45688db0626) (w 0x373443d41c3908e 0xc4c48441c38386 0x3ac0e1889285ab 0x29dc2b4893e81d7)) (q (w 0x34bc1c241c3814a 0x2112342c11f0492 0x3dc34288431be2 0x29dc42580ed01e6) (w 0x70e07580a50386 0x12d2342c5030909 0x9740f4493f8312 0x2596079838484bb))) (q (q (w 0x924697899381da 0x3972523c11f0ad2 0x2b6e2a384b501fa 0x25325abce4708de) (w 0x326c253894d8a5e 0x2d942368ada96cb 0x2b6e5ab888f01ee 0x224456d8d571131)) (q (w 0x2940e18897148e 0x38cc42340eb81d6 0x22b446d8e588387 0x224c0e189090ffe) (w 0x922075c0eb108e 0x11b425941c3823e 0x256e6f7895a8493 0x21d256dc5a70c91)))) (q (q (q (w 0x269c08b81550182 0x1541f983f10752 0x256a5abc07b0c3e 0x2d962ff83b70a8e) (w 0xfc25edc04702a5 0x315603d83a50c3e 0x8b430d8d271385 0x12d43588e3a98f7)) (q (w 0xedc4ad4cc78a8e 0x37dc25a495b8bfe 0x1ecc6c687c49a47 0x13045244d538f96) (w 0x231c1c885b903d6 0x45c0a94d5b91de 0xc2c0f44dc581da 0x89451785a91a0e))) (q (q (w 0xb640798d531b9b 0x16646ad4d538406 0x15ca6adc8ff0be6 0x23346e7c4590a36) (w 0x356c2a38d4b11ea 0x70c6e28d531b36 0x233605280eb0786 0x2ae407e8ad302a5)) (q (w 0x23c446488fb076e 0x37140e188cd120e 0x23361e180a501d6 0x2592569c96f11e9) (w 0x47c2b481c3135e 0x106c1cc8c0292cb 0x125c0ec84910af6 0x3cc0dd851b0f96))))) (q (q (q (q (w 0x16642f988b701b6 0x22a447f88ef11fa 0xf1c6e288d70ff6 0x176c3578b769a97) (w 0x19ec657820b1aa7 0x2b4c2a3891b9236 0x2ea2569cd4b0a8e 0x34dc10582530546)) (q (w 0x241c4f585f90cf6 0xf145ab8ad3120a 0x3ac6e28d6712ca 0xe0a466c8cd014a) (w 0x25f402a83a90096 0x2b4e6e283f1133e 0x7ec6b783830951 0x54c16c8daf0092))) (q (q (w 0x36c5244caf81ee 0x23f412988d502ae 0x331c47788c70ee6 0xbd46e28c7b195e) (w 0x8b452382f901fa 0x55c06d8a429493 0x27ac482825311aa 0x292447888c911f6)) (q (w 0x371463d8a47195e 0xe12524c22d05ea 0xe8c4e181fb0402 0x23346b38a490c3a) (w 0x3ac0528dc5195e 0xe241288b088747 0xb6409f8dcd05f2 0x1ec03780470406)))) (q (q (q (w 0x26bc09f88b684a3 0x231245bc06f0f96 0x151c6f888f512b6 0x2be245bc07b116e) (w 0x23ec48285f3076e 0x22dc48388f11192 0xf0c0e1804f04a2 0x29407583a300f6)) (q (w 0x45c43a815084a3 0x1d4052825101da 0x2972128c0eb0746 0x37cc6b448b78a36) (w 0x3dc16c81fb0406 0x233603d806f008e 0x45c0538e1f1551 0x223417c8d810146))) (q (q (w 0x23341288a47045a 0xe8c023806f00ea 0x246a128c0eb014a 0x151c4ad888916ae) (w 0x1fa44b283c51122 0x371412888971126 0x22421d1c0a501d6 0x22241e18b650386)) (q (w 0x29444b83a300f6 0x70e128889301d6 0x2940e18a471c79 0x3ae128889301d6) (w 0x70e4668dc5195d 0x372a128c1170f7d 0x47c2b484c501b6 0x246e0758a988747)))))) (q (q (q (q (q (w 0x942523cdc51755 0x8b405182f91c3e 0x29452340a3922a 0x1242523c0eb1236) (w 0x11bc5238a4981b6 0x242c28d89651206 0x3ac48d80a51b8a 0x2ae406d8ad692cb)) (q (w 0x240c23783b70922 0x28c2bb853f0746 0x1d403d818f11a2 0x6ec28d896500de) (w 0x242c40880a51236 0x3ac47c80eb1136 0x35a401c84a88147 0x28c0e1891a81d7))) (q (q (w 0xe444d540a3814a 0xc9c1908850814b 0x1eda1d1cb1d031f 0x16e2408c20703fe) (w 0x82c2f5491b8732 0x42c49e49658ce6 0x224a4d5c2e705d2 0x2b52523c8471bf6)) (q (w 0x18046dd8de50d52 0x77c6284a99842a 0x16ea554c5e90bca 0x2b561cb8acf084e) (w 0x28c523ca4710c1 0x111e22383ba95af 0xb9257cc31310d5 0x379a5b2c0410086)))) (q (q (q (w 0xc9c1b14bab835e 0x28c53b81bb1066 0x223c45b888898a3 0x1a943308ccc998f) (w 0x1f9c44282b51922 0x185c68a85431a97 0x6a468a85711112 0x146c4448cc70372)) (q (w 0x6a44d54cc7911e 0x279c24880270372 0x151c2378acf0aee 0x222c66384d71122) (w 0x223c28d8853110a 0x373c44749ab8146 0x22de45b888e9ab7 0x22dc0dc85711a95))) (q (q (w 0xce430b8d5b0a86 0x15c605188531356 0x2cec5c88de30e41 0x6e40b58ca317aa) (w 0x15dc2b984910836 0x151c2378acf1c6a 0x15c444484d71122 0x222c4d58339066e)) (q (w 0x146c42987e7110a 0x314441b80a3111e 0x22de0748a668ae3 0x328a2b8c57115ad) (w 0x43417382890a3e 0x2cfc4f387271a2a 0x26ae2a38d851246 0x26ac5eac3311cbd))))) (q (q (q (q (w 0x1f9c42988911112 0x28c628888b110a 0x15c62b884d109ba 0x291a4d5c52f1bad) (w 0x2c822b8c0a30ae2 0x279c391853f0ce6 0xb94174820b0d66 0x2b8657082e6948f)) (q (w 0x1f12590c28905cd 0x291a6a5c1ff040e 0x291e1df8ad901fa 0x246a6adc02100cd) (w 0xe41f8491b83ee 0xed42ee4d9b933e 0xb9a6ddc0fd0992 0x8545814dcd98be))) (q (q (w 0x123c1088ce49b9f 0x1b9417381b90352 0x15dc2b986b10dc6 0x339628d872513ce) (w 0x18046f286a91b75 0x291c6634dbb842a 0x151c4488dbb112e 0x22144458ce50a7e)) (q (w 0x223c05188530fce 0x291e051885317aa 0x177c4a383b51941 0x20da5eac2150c02) (w 0x291e2b88c51148e 0x442650c11d0991 0x1c8a663c46f08e6 0x354a672cccd1946)))) (q (q (q (w 0x15bc6904d538cf6 0x15be36d83271566 0x21426ddc3271795 0xa245914dd78626) (w 0xb9c49287270af2 0x348435986e30dca 0x24960dd8547064e 0x1c92690cd2910cd)) (q (w 0x2ac637389e51562 0x28c429831310d6 0xcc457c4de388f2 0x214c2b88de31bcf) (w 0x378e5238c510146 0x1c9c44b83b515c1 0x1b0454c84b313ce 0x2c8c2b94a9988da))) (q (q (w 0x1b9417385090422 0x279c253810d0dc6 0x221454c8923167e 0x3dc6f385470fce) (w 0x291c2b88de31122 0x28c628883710a6 0x34522b8cc511c92 0xe2c2dd4a478a8e)) (q (w 0x180c1db8cf69533 0x15c62b88ad695c3 0x214c189818f1795 0x110c3934ad78146) (w 0x36ec56b4c51888a 0x6e40b58c5299ef 0x2d1628d8b450af6 0x22246208b3d112d))))))) (q (q (q (q (q (q (w 0x2214445820b168a 0x1c8c33987250fce 0x1db422b8bce968b 0x4443ba877900a2) (w 0x222c0968b45177e 0x1b9c28d87e7110a 0x5745c288910662 0xc1c4f4825f04ca)) (q (w 0xb3419886e7188a 0xcc45a9831310d6 0x15c467b831310d6 0x33dc447445795ae) (w 0x1164585445788ae 0x219a303c6070cb6 0x28c7238d351b76 0x15bc47b4ad788ae))) (q (q (w 0x115c56b885d111e 0x318c65344578146 0x3dc466815695af 0xb641018e2a968b) (w 0x6560ca8566979f 0x2b34622c8cd195d 0x14bc5a2819518c7 0x65607b8479094e)) (q (w 0x2334657847d179d 0x13dc631452f81ee 0x12a425384310a76 0x233607b84d108f2) (w 0x22e440589251201 0x33dc4668d210ade 0x15be22b85710146 0x3262492c61b0b99)))) (q (q (q (w 0x2d4c4484b4588f6 0x2d4a631c4d116a7 0x21ac1988c63032a 0x15bc05188530626) (w 0x15bc724857108ae 0x115e2d38e0a832b 0x32c22b7c0ed05b1 0x1d4443d4b538cf6)) (q (w 0x21844498c638626 0x32be05181951933 0x6546578e4b11e1 0x109c3158c249963) (w 0xd8c4f780b10506 0x15341938ab3140a 0xc9c55387230aa2 0x233447d86db10c2))) (q (q (w 0x224c65789091962 0x2c60518571032a 0x26320cac0611279 0x3cc3df457181ea) (w 0x37d425448cd81da 0x220a553c3a51416 0x32be1898c259bd6 0x28c434889b1216)) (q (w 0x376466d4cb18162 0xa9c63ecc7d0c9e 0x1b7436f866919b6 0x22f440787070e16) (w 0x28c434890b11d6 0x2c444d8cb1122e 0x242c65889170a42 0x327c1b340a38162))))) (q (q (q (q (w 0x1e441cd40b18276 0x32c63b287b4993f 0xc8467bc313102d 0x34860518d159232) (w 0x4d2307c60f1481 0x2f2c18c818f17b2 0x348418980e50382 0xc4c5b7887a9b77)) (q (w 0x20ba690cdbb1a42 0x37664a18dbb9a6a 0xbdc07e80e51495 0xc9c6dd8d3510ce) (w 0x28c6908dd90632 0x120409084c49497 0x36ee0208dc09a43 0x292e38d835d1495))) (q (q (w 0x5d26e0c3131c95 0x2df4391417583fe 0x370443d4b7d952a 0x28c4148a590642) (w 0x292e525871b06ba 0x586279847302c1 0x13ce2cc85f716c5 0x29b2408c2031021)) (q (w 0x1c7c2ef4dc183ea 0x256e4ad85ff076e 0x107c22e859f12ed 0x334c351869d0bb2) (w 0x334e1db867b0bf6 0x19726ecc5110e0d 0xe042ec4de388de 0x3b41c34de786fa)))) (q (q (q (w 0x294c6b389af01e6 0x37be26a811f0ad2 0x37c62928397091d 0x15a46f789af1325) (w 0x1fe24c9c4d5023e 0xc4c43c4def83f6 0x37d60f58a6c9be7 0x137c03d861f15a5)) (q (w 0x16b46d78bb295a7 0xae45d44df78d7a 0x38ae03a81569c17 0xaa719c11d02a9) (w 0x38d604381f900b2 0x91271bc9c50765 0x28d271dc03f0086 0x154a51ac05d00c6))) (q (q (w 0x18c1224e3d8f86 0x4cc5dd8a349c8b 0xe042da4133807e 0x76c10e4e4786f6) (w 0x2e0c5fa41db860a 0x19c658846097eb 0x392e31c85b09c93 0x14fc48084d50b25)) (q (w 0x328c4bb8b770a9a 0x69c0db81a30556 0x113c20f8a690ca2 0xafc33d86a30d3a) (w 0x22e4473882f0bfa 0x292c6ab884d1016 0xaae38d835d0e8a 0xaac6ab89631099)))))) (q (q (q (q (q (w 0x1c7c6368b3a8557 0x9145ee8ab90156 0x3f408f820b1202 0x219c17b82f506d2) (w 0xc6419383290656 0xd8430982bf1016 0x213415f82ab105e 0x4cc12240ab9aae)) (q (w 0x196c0f786a50442 0x186455c8bf698db 0x4c44678b3b0d46 0x16945fa80630266) (w 0x2d9c3be8c6d121e 0x292c2b68c2306d2 0xafc48988e71016 0xc9c19583290c26))) (q (q (w 0x213415f80ab06c2 0x2b4a055c2ab1aae 0x243c467844f1a72 0xae47058cd30d46) (w 0x240447388b91016 0x244c33d8a33078a 0xbf4691413194e2 0xc64357871d0bb6)) (q (w 0x17e409841338cf6 0xcac4338a711226 0x121c18c83270652 0x1fe2098c82f1496) (w 0x2462155c0f301da 0x4c60558d570262 0x16843de8ce71735 0x176c6a9876d0ed2)))) (q (q (q (w 0xbd4053820b0152 0x202c4808123069a 0x19ec40688e71172 0x176217eca711226) (w 0x40c2588023134a 0x266c09a813b173a 0x153423781b301ca 0x17e417e81330e42)) (q (w 0x219c53889130cf6 0xc9c194832b1102 0x292c2b683190642 0x4c448c88e71016) (w 0xba2055c0ab1aae 0x192c34e4133859e 0xd360db836885fb 0x2240bd42c38586))) (q (q (w 0x2e944bb417b8a4a 0x299c5ce8513199a 0xf2c033471d88de 0x24ec5678ab91706) (w 0x3a40708171198a 0x2b4e18980aa934b 0x26963bb87631349 0x1f8c43688730e39)) (q (w 0x1c744d283688e3b 0xcac194832716ce 0xafc3f1886d10e6 0xc6440b8a3310f2) (w 0x29a238ec6130642 0x2b4c41a871d036e 0x107c230471d8642 0x334c4d2c69d0d46))))) (q (q (q (q (w 0x6dc3b387ad0cf6 0x21fc15c85f906d2 0x1f8c4c98a7110f2 0xc4c40b887310da) (w 0x2ac525856d0e3a 0xcac19483210632 0x1c7630982448653 0xfc02187db057e)) (q (w 0xc9c1908dd69327 0xca6055832915a7 0x94a24ac6b50929 0xca448c4b6780ea) (w 0x8d614b82348653 0x26aa563c73b158d 0x72c6da49ab8a66 0x29f63698a7c974b))) (q (q (w 0x2cea5fac4dd1929 0x1b4c6f14b3b808a 0x24962d2892497ef 0x2a42039c61d00e5) (w 0x17dc6e74a9189ae 0xb6102802c8bef 0x3662611c6e91aed 0xe046184c6d8da6)) (q (w 0x2d4e3668b529863 0x2f9a64ac6cd1aa5 0x1b4c5704be78d56 0x28d601f8a3495c3) (w 0x38d2017c19d005d 0x31446724cc5872a 0x1aae3558c0299a7 0x17da548c61d1521)))) (q (q (q (w 0x194461145f78daa 0x28d621f8a349807 0x2f52611c0e31989 0x11bc3554bd58daa) (w 0x22413382768d57 0x3732133c3fb0cc2 0x2a521fdc67f0422 0x76e16686e703b6)) (q (w 0x2aa194c6c50651 0x77c17c40ab8d8a 0x33960fa8b30998b 0x339e00680171765) (w 0x29fa06bc0d70d09 0xca2342c6d118be 0x299a194c2b912c2 0x79c2d84c5f8a12))) (q (q (w 0x1b9c5c341e78c8a 0x47c417464590da 0x1e043e74b879202 0x348e1008dee8f03) (w 0x90269cc6c50261 0x81c16c4c6b98d6 0x1f526bbc0f31aa7 0x35a26ccc0f901e2)) (q (w 0x1aa6b4c07b00de 0x16c0ca406b81ea 0x1bf469f84a4832b 0x1b0a37dc6bf0df6) (w 0xe0a2dfc4a50b7e 0x3d425640398072 0x3d45614db5875a 0x26c42b88c569587)))))))))) (q (q (q (q (q (q (w 0x37361d2861f0ae3 0x424342896505c9 0x13ac23a84b28d0b 0x3e407887c492cb) (w 0x378e42d8d409b9f 0xf5a676cced14fd 0x2df201fc045007e 0x4246764b7d8da2)) (q (w 0x37be2cf85d899db 0x1eaa65cc5991971 0x143432ac6690caa 0x132c4b385068a1b) (w 0x38d61668a7e92cf 0xc1a729cb5d1ac1 0x1b9c0ad854b13ce 0x396633d8e0a9cab))) (q (q (w 0x397636085ad1bc5 0x216c252839f1a75 0x324e2a38c9290b7 0x315c35e85a913f5) (w 0xe9430f82030b9a 0x34ee2f88e5898af 0xba410c82171511 0x28cc43c4e5985ce)) (q (w 0x34e447b4e5f902e 0x4c609888f29a73 0x1b1409889bb1a71 0x28c52588248263) (w 0x292e362871b06ba 0xc8409883291ce1 0x3c00387d48263 0x30a62888c289a73)))) (q (q (q (w 0x1242098c1311231 0x27a20b6c16d02d6 0x16e2731c2d304c2 0x1b6c4734e679862) (w 0x1b7c6ec4b899712 0x39ce291843c9bb3 0x1c2a331c6630e15 0xf3c2304e758cbe)) (q (w 0x23414586a10d3a 0x1a863218c70879f 0x39de45487fb12ed 0x32aa4bdc50112f5) (w 0x33446104e798d92 0x1cd2610c64f12ee 0x197c34e47498e92 0x2f665ec8bdc9cf7))) (q (q (w 0x159273bc8d71ced 0x29f20cdc19b0a02 0x146c0bb4e7d8416 0x7b410781dc9cff) (w 0x2e9e3048ba683bb 0x1242673c01519cd 0x4c6b94e8188e2 0x3a0e11b8d7383ca)) (q (w 0x12120dec1bd1801 0x4c0f286c309fa 0x300620b8ce683cb 0xa6e321829b0d1d) (w 0x2d62673c31b10cd 0x17e42ed4e8588da 0x3a2618989169d0f 0x1bfa3a3c56d0e8d))))) (q (q (q (q (w 0x16a45f046ff809e 0x3a361a882f49d17 0x125a747c18b0aa9 0x182c1c88dc71392) (w 0x3a460c983589393 0x259a676c6d719d9 0xd624b3c47f0ac2 0x2e412c4e938542)) (q (w 0x92c1f7425991aa 0xfb274ac2d905f2 0x2ae274bc3f51076 0x4ea74cc78f0776) (w 0x399a37fc4970dfe 0x3a6e28b850b091a 0x337262cc4cd18b1 0x22d266ec7a50dbe))) (q (q (w 0xdf41bd889d1b46 0x3a7621b86709b47 0x2402541ca831969 0x22fc4a14e9f8212) (w 0x7060e08369056e 0x258245fca1b10ed 0x155425a49619a92 0x12d2750c6b10dbe)) (q (w 0x1c1432a847509d6 0x1d743de8ea10e0e 0xc6c53f44758eda 0x110c25c4ea1859a) (w 0x6aa23ac4750882 0x315c1e141ab864a 0x334a62cc4cd18b2 0x2642669c45308ba)))) (q (q (q (w 0x17fc2ee49918306 0x28a751c6c9076e 0xbd2752c1cd0e56 0x136c0ab4ea783be) (w 0x6440934ea981ee 0x7fc10383849d57 0x18b443e4ead9416 0x285a757c7070dc2)) (q (w 0x3ace0fa8eb18cca 0x7fc1c34eb58c1a 0x378471086c29d6f 0x81c75b4e218956) (w 0x3ae618d8b1c9d6f 0x213275dc8671102 0x20da75ec8351436 0x2f6a75fc89503ea))) (q (q (w 0x36ac0a94bdb8092 0x1c9c1408ca29b57 0xad45d34ec18e42 0x12cc0868b3a974f) (w 0x10543374ec3896a 0xa143914ec58812 0x9a2142c333060a 0x784763c30b0532)) (q (w 0x272a0f0c8bb15be 0x35742e74ec981ca 0x385e2ac8e169abb 0xd841b181a719a1) (w 0x19d46f74ecb99be 0x385c6478d309bdf 0xc1c0c38724991f 0x82c12e4187866a)))))) (q (q (q (q (w 0x97616682e7060a 0x27ba70bc4790d85 0x1b1439183610d2a 0x1e443d846958db6) (w 0xb0415689769d9b 0x39163018e449d9f 0x38261668c351c11 0xeec02e8ce90f2d)) (q (w 0x854108818d1676 0x20041758a7f041a 0x836084846f096e 0x1aea768c5490971) (w 0x42c55c4ed38dc2 0x30ae3738c2a9dab 0x912558c3311561 0x84c2ef4ed78582))) (q (q (w 0x10942dd4ed98cfa 0x1292212c66704f6 0x3400a8383070e 0x216a20bc417002e) (w 0x225276dc6c10b5e 0x3b7641b889709e6 0x225a76dcedb03d1 0x22544298837142a)) (q (w 0x28240fe83849dbf 0x31566e6861f18aa 0x34461d3839f1a21 0x319609e80cd18c9) (w 0x38444bb8cd10699 0x3b2a1a6c64f19be 0xabc708834d064a 0x2f3e0788bce9b9b)))) (q (w 0xbac17381890221 0x56c0ae8b148223 0x2c56373830713d2 0x11443a7805b07ad) (w 0x2a4e54989770ed2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(14,12645524643845),(16,468400752277372933),(22,8560320674582800539781),(23,7379557909382296707220),(28,887299847174111366),(31,57179973951495),(40,14499618272979467206722),(42,8560320675132556468360),(47,3837359656632313913361),(50,9740061028098951421956),(51,9740205143287027277828),(52,9740205152083120300036),(53,7969952794534355280005),(54,77077544427637189358575769),(57,69823436044571310682349701),(62,756693258285949060),(63,70125076996477583451422852),(64,900812294115631236),(65,900812294652559497),(74,14942214005766452543494),(81,1144037463540572278),(82,463926292661215268),(83,95668115996806),(85,138546988621889),(88,418473909750797364266174455828),(98,62870636635070971071570060),(103,9224371956933029175443),(107,117661972979867),(117,68916741670855888258506900),(127,382823562593116179),(135,10256632915856673923090),(136,688330328327437770552456183826),(137,10256777044239291965458),(145,118210252169375),(146,819742003801809045),(147,963857191877664914),(148,963870386419859607),(149,963870386419851410),(152,1026937271796375576),(153,973056536625236998775969464324),(161,53198971810228306418278551),(176,10404346509174138716187),(177,126456387567718),(182,46734747377691),(186,129757943210147),(189,46734411776020),(195,4686022498751911182367),(199,837769594772398143),(202,1582208708279871308746537518120969),(203,117658147291287),(205,123160269340827),(213,35737819144217),(222,4362280977),(223,436871705521209361),(224,309514329150460072294183280646),(225,972894629782691993),(234,8389435451),(237,727947130257991412769911849000),(238,56628808589347),(240,9445881513402414456997),(242,9224376457233652048035),(243,126459139874987),(247,486445941138989091),(260,125355601207443),(262,19607877717934596599143690807701348358),(269,10846928735012546469922),(270,10847144907794660253730),(271,10847144912192706764834),(272,10847144912193109418018),(282,100067035119783),(283,1035923583082487970),(284,1035927981531660455),(285,1035927981531652258),(292,950324398870159430),(296,76773541783527192697798782),(300,70124744955084256478109830),(302,559598469729784156109767401527),(307,10994606276991259099170),(313,90067113599800497121017868),(322,4686022498751911182383),(329,139105066270805),(333,16040902827),(341,1134996176808091772),(343,4362526767),(350,53330676359185),(353,532497),(359,14499438109751106387972),(362,123157852684384),(370,34088551759894),(374,1031445275377049801),(381,855784545655709849),(382,130299510718512),(404,8523522113),(413,1582186424452580546205703156662278),(415,2555776747748960717202868393869318),(422,37781809852305973021229062),(431,35738087776288),(444,89070240825411),(449,887298196832829572),(450,109412279795844),(451,950348591616016516),(452,1022406185653944452),(461,11953868503918762827780),(462,11953940561512800755716),(465,837769594772398121),(471,954875284611965060),(472,1026932878649892996),(473,1026937276964839556),(476,179226167279687),(477,179227241021511),(478,179227241136199),(480,14362935495),(481,15436677319),(482,15436792007),(487,831928350939022313381222023215),(509,4686004453566807662633),(513,14942340130748496445506),(514,8449599696438547783828),(515,923326993851793540),(518,5213210687382430502809668093681798),(519,486444291670220836),(520,986377388634980484),(521,1058434982672908420),(523,8634067138275356352716),(530,468429891751510052),(542,8389361741),(547,252561531298705554139634515972),(548,6510313489),(549,9261323995170582331555),(550,495453136836763657),(555,1139539913710534820),(557,972878135094853780),(560,12396644407632368042000),(562,1013405584475758726),(565,114912656949392),(570,171523084509149168911066581187475563216902),(578,981902380739747986),(580,140754468954238),(581,3837377677628765667349),(586,445906946349367316),(606,67405547480326508163293320),(608,1343509),(633,59380540940329),(634,50033483800596),(646,123315045777656295147028546),(647,69825498669088),(663,972894630923542681),(679,8032096675049588280127517135863814),(681,12913153249393756520478),(682,12913288357932669026334),(683,12913288357382577635358),(689,8560320698771720806533),(690,1008928926708973726),(691,1144037465621479582),(692,972895729294188692),(693,1144036915530088606),(695,11007107219),(696,4706086069875033720018330048471174),(721,14499618279578013556770),(728,1053968771944571042),(735,75566460940097947514347730),(763,495452590638030889),(771,55531847360577),(775,3726656680789190975524),(790,8389435484),(791,4501537039771236974642),(794,4686022493257574662186),(800,9445881505702812770473),(802,837769594772832323),(803,866596112242180292797012377630),(806,58830852235300),(807,1024107),(810,15053106174029839581250),(814,4353895523839958990921),(817,68726255485005),(832,53332153114644),(833,4686022498755132506159),(834,574474000999981850562608422937),(835,13503584176538450182190),(839,131407344877742),(840,139654017663150),(842,69827377504318),(848,16040419495),(852,54429986775078),(853,1159778962943530988709957474658654256957014020),(893,9261296970277639069883),(895,4706034071859358017216322455412756),(900,4612172464368527310884),(904,69825901404230),(910,26391030841352),(915,69826371108926),(916,531476438915391510),(917,869290396399902854),(919,77682892722613246647263385),(931,141304291393633),(932,77078319285468826546208958),(933,14351864145614343290884),(934,14352044320389790793794),(935,14499438098204019703812),(936,4362559543),(937,17047142519),(938,160627567726412864958653021312499385942020),(939,14794766178158820032578),(940,14610172612439680614406),(941,15089733908562725355524),(942,15089787958356128956422),(945,3252489),(946,3350793),(947,14351918195407746891782),(948,14462598659850004201478),(949,3187039),(950,14794640053176776130566),(951,3219781),(952,1315893708236805254329856215789287278739849222),(953,963863240063991894),(955,3252503),(958,3252519),(960,3006759),(961,3219755),(964,124259781009618),(965,89070240825423),(967,3252551),(968,3252549),(969,3318085),(972,2679079),(973,3285319),(974,3318111),(976,532505),(977,8523395679382683590806),(978,14610298737421724516418),(979,468400752277266437),(980,10884011393588184809488),(981,15053020595190753755202),(985,900808995714924616),(987,756693807639068712),(991,1144003375592931454),(992,1026909785281298532),(994,1035916984536039526),(995,2150187987981889525463080228667396),(997,963859390498111574),(1000,864780198695960640),(1001,1053962173263822902),(1002,729666712316706840),(1010,837765198806908986),(1014,141303285129407),(1015,954852191243370580),(1016,1044950023857815697),(1018,69823915592343439161884818),(1020,1134996176338190460),(1024,423386199433338905),(1026,66498779121444518171295876),(1032,125905155538984),(1038,1053962173800874068),(1041,1044928033289470001),(1053,128107467563177),(1056,14832083066),(1067,1139532766214004890),(1069,70730277996751719241498825),(1079,837758600931737658),(1082,100616119697552),(1091,1783494179163848770),(1094,7010586999660439797894),(1103,4501537034272000925731),(1104,1148524020670529670),(1105,4501537037571811065906),(1107,1144006124372000887),(1109,1067470223769706644),(1111,1148520721598988442),(1113,9224403481030506987717),(1115,50583374045189),(1117,1148547663124029610),(1119,116560715817044),(1121,1148522920622030982),(1126,1144003376062832766),(1130,105015240040582),(1132,869299743725060230),(1134,8523265057397478129798),(1136,7932969247040181764230),(1138,69822587350213336656715910),(1140,869292046204256390),(1142,69823399088026170202333318),(1164,532542),(1165,3837377684775725506565),(1166,8449599696438547857609),(1167,53332421566496),(1168,6510190624),(1169,423386197889835030),(1170,1040457421158686884),(1171,468430992672481327),(1172,4353823461296977666073),(1173,391858252256043033),(1174,4058752127206357917737),(1175,1318977),(1176,8389492795),(1177,138554237493460),(1178,2150158270771006118228631549427716),(1179,864796144299327633),(1180,139105067114622),(1181,14647012050793696116740),(1182,1582191373794258791636246970105860),(1183,4353854987594686259231),(1184,137454121869459),(1185,53330676531225),(1186,8560320664682497744916),(1187,4058752127205888016406),(1188,193140408490553001469529890820),(1189,468410098126192648),(1190,9335106465120168443968),(1191,100616455241791),(1192,8389607509),(1193,990910679572750483),(1194,15905824890),(1195,999917878962200774),(1196,35667370430758769427669033),(1197,453124442127117465080105000998),(1198,1004372544080232558),(1199,1031448573240443021),(1200,954868679756488729),(1201,4362412057),(1202,531475889428029510),(1203,631424986016823653483358371992),(1204,1071983720276500646),(1205,139103389237435),(1206,53332622934081),(1207,53332622876737),(1208,972895731307823254),(1209,1040449173949014168),(1210,12950091770787864870978),(1211,2150158270771006118235229424582662),(1212,4686022498754260066359),(1213,14966546578),(1214,1031434826929193113),(1215,959377231817392264),(1216,100609542119447),(1217,990910679573102745),(1218,1013430876733210777),(1219,869295345141883030),(1220,1157564200911634496),(1221,959351393092796563),(1222,567045152502920110435027959940),(1223,954858789118541908),(1224,34636696854536),(1225,11274821639),(1226,864784048261840960),(1227,117108324352147),(1228,53332018757652),(1229,47834460618772),(1230,118761685926023),(1231,574473094970082794893887996036),(1232,990912329042010260),(1233,855784545857069206),(1234,101553827599752209413570576),(1235,574469467638996418572978274436),(1236,633902377916810274564417790120),(1237,1139539363417989216),(1238,6752301057431852834952),(1239,100616656674966),(1240,8560320698775009566884),(1241,794689),(1242,55531042054185),(1243,972894630654935187),(1244,8389607525),(1245,8523849829),(1246,8523368657784919367830),(1247,1130524467246309524),(1248,1153061709319864540),(1249,8560329682331811217544),(1250,1153060609606656197),(1251,140200014766233),(1252,77380587633793002098991124),(1253,436896996301938708),(1254,1022438076189417620),(1255,1040434330542137494),(1256,842273747377660054),(1257,140200283398294),(1258,1135024762365157462),(1259,138001259675772),(1260,9371810715761507786807),(1261,77078356066362034069364889),(1262,15369314452),(1263,572016533284118608),(1264,8707908163813708046537),(1265,999917878961684563),(1266,69822948237334),(1267,69825297104947),(1268,571991241496346666),(1269,1008899236337696864),(1270,572013781887410217),(1271,8523849836),(1272,1026943871617933408),(1273,486445940870610961),(1274,486445940870750225),(1275,1744450650320982405170890815881220),(1276,59380540940324),(1277,1126017015703838854),(1278,8560248627436069265541),(1279,8449581680390569140357),(1280,8707921674611717644457),(1281,1062976521021759651),(1282,69823350890544),(1283,140202900865211),(1284,8560320698775009304709),(1285,1040457422299799716),(1286,1139531116543770772),(1287,8449599696438547857613),(1288,1031434826929193093),(1289,9445602264932320223377),(1290,56631627276329),(1291,563009334029361188),(1292,64874877435911),(1293,1024059),(1294,463904850171019305),(1295,1040457422434017446),(1296,118209782268057),(1297,436889300727308313),(1298,8560320698772056490117),(1299,554002134774620196),(1300,8560320698774203957381),(1301,328785314464317460),(1302,531457195314110505),(1303,104465886945443),(1304,8707903660214080315556),(1305,118210252169369),(1306,237708971094752496350132379657),(1307,17047535735),(1308,328785314934104084),(1309,436889298781020180),(1310,12282282047),(1311,532512),(1312,3837377681477190885412),(1313,454911396825079828),(1314,3837377677627759034388),(1315,572010485164728393),(1316,81919790981202),(1317,1008922873286893592),(1318,617050326775963684),(1319,752158315597078564),(1320,486444290798067748),(1321,7969961829224420925593),(1322,486445391383535689),(1323,118209782268051),(1324,4362584089),(1325,119859586744475),(1326,53332488560672),(1327,463906499706937385),(1328,436895897998401561),(1329,137454457340067),(1330,35738087776304),(1331,50583374045204),(1332,4362412064),(1333,9371909829040116768788),(1334,6913040420),(1335,6510092336),(1336,127006345191593),(1337,128655344148651),(1338,139654956515454),(1339,6510092329),(1340,16980598910),(1341,53332488618009),(1342,463926292795432998),(1343,391847256133091353),(1344,963870936913961112),(1345,64987511328592472253734944),(1346,1031448570488528965),(1347,468427692459982856),(1348,1582191373794443236556237485244420),(1349,67626139820052),(1350,68725986992148),(1351,1148547113166889158),(1352,8523364146487770816665),(1353,79328117703574070787999215539470724979583418179403782),(1354,69822948237350),(1355,7010586999660238504073),(1356,887268507200036900),(1357,8560194570494699421849),(1358,990910129817329812),(1359,75566497657927564705153178),(1360,391843405828882440),(1361,8389607521),(1362,8389402683),(1363,69823915664425224804401286),(1364,70126220951332925597876389),(1365,531478088451285062),(1366,8560194570494699421841),(1367,16040419490),(1368,65289927304967419196825655),(1369,8523849820),(1370,9408884439714182324393),(1371,486445940870815792),(1372,531472590490353686),(1373,67626139820100),(1374,68725651447876),(1375,7969961814378463568008),(1376,1044962120432017571),(1377,8117540287063193231493),(1378,137454323122339),(1379,1148557008570163405),(1380,995415928669397190),(1381,6752228991040648011912),(1382,999917878961709203),(1383,50583374045252),(1384,973066512181728217532037382148),(1385,1139510769806221375),(1386,3837377678728411848740),(1387,564567156804174040833103331528),(1388,8523395679932774949014),(1389,9224444023324234522794),(1390,9445881522747860492493),(1391,1153061708111863998),(1392,3800452665382795550758),(1393,7969714099905612546069),(1394,486444291670482980),(1395,2576128491667288936085706539925510),(1396,1053968771273293926),(1397,69827377856604),(1398,7969898756287098986644),(1399,8191327264457341984921),(1400,104465886994601),(1401,1031417784297619619),(1402,563017030879158357),(1403,3837386668332527419400),(1404,139101106339898),(1405,4353823444802960932889),(1406,97318457376927),(1407,8781695141208057897161),(1408,8389304340),(1409,4353927054535982620710),(1410,69825901404198),(1411,57181383295024),(1412,70126147164364328548991108),(1413,59380607877185),(1414,468404600568045576),(1415,141570425950844523368600430870808229904388),(1416,59380607877161),(1417,19607695129203419520865495694713159684),(1418,21103076624461450025456227378310201348),(1419,14757827656764711682078),(1420,46734143463429),(1421,1053962173263855674),(1422,4362584105),(1423,130299107868720),(1424,4353931535042644164655),(1425,262472608100405034160608231430),(1426,468416697343705096),(1427,55531042054180),(1428,1053962173263904832),(1429,50583239335955),(1430,468396903650959368),(1431,59376379658257),(1432,328789163828871193),(1433,436871705521192977),(1434,2576128492272046993798200480104454),(1435,752158315127275528),(1436,4353895527687310065702),(1437,3763460089245669244944),(1438,69827176489022),(1439,572024229395619902),(1440,70126220964792040587599920),(1441,172881389083390622154782520503118493630470),(1442,1139531116745236628),(1443,69823350923312),(1444,131398888128560),(1445,131407545172016),(1446,131407344877745),(1447,9371999959316109738182),(1448,69825901084731),(1449,572014334193483838),(1450,1035928530884771990),(1451,567041827403446286853348728966),(1452,53332018872345),(1453,963857191877664917),(1454,963870936712544405),(1455,131407546204334),(1456,6751976731729973157896),(1457,486445941139456041),(1458,4161200135),(1459,6494015113553259995281),(1460,574474002032999537933944545362),(1461,17614096571487847502423012084151386128),(1462,53332153114649),(1463,69823350923289),(1464,1062976521022054601),(1465,572022027821768727),(1466,53332421550100),(1467,69827176489054),(1468,10805059646),(1469,1053962173263708200),(1470,574474002032999537931796832311),(1471,973052306676266550019525984292),(1472,69826907693103),(1473,468400752277348360),(1474,572022030372134943),(1475,9297983254902872915992),(1476,138546988892239),(1477,572024230804463647),(1478,136127071398036826470888273034426607255556),(1479,25692736069540179337207812),(1480,572010485097603098),(1481,52232909922324),(1482,4686004451915929427988),(1483,35738087710761),(1484,5704802324),(1485,105784551419031454325391380),(1486,46734747738132),(1487,60480388137001),(1488,57177356419080),(1489,6571758233337262296218131197403161),(1490,7121204404911619604625),(1491,6778331174),(1492,60480119676976),(1493,123616244075262640916799494),(1494,11145265872909527110849665386693454350641667293188),(1495,58830852235305),(1496,35738288988192),(1497,1125988977083465860),(1498,53331616079897),(1499,14647165196274395291652),(1500,14905536726140376105006),(1501,46734680629268),(1502,6979969072),(1503,571989591960371222),(1504,436899747496984607),(1505,2147688455),(1506,4353900032386247475235),(1507,69823350923305),(1508,18444864046566870888793636277804122116),(1509,6510092350),(1510,139098421985304),(1511,7969952822025300287635),(1512,743134073912107033),(1513,139100703686714),(1514,67103352950386161659338793),(1515,53330676416537),(1516,855784540823281749),(1517,118757524668551),(1518,51682885672982),(1519,22541666254865),(1520,1062975421308764229),(1521,7822284248205931012137),(1522,9335007334242661654569),(1523,7932991746893222142014),(1524,1135035763589218428),(1525,2190757757739575665019350268755984),(1526,140200686051478),(1527,4353697344013394501654),(1528,35667370430758769427603497),(1529,125909315944527),(1530,959382182840967301),(1531,463922444504834121),(1532,1062975419295498403),(1533,807172572763133262769930436646),(1534,468404601037856803),(1535,8052374124127189899089050991738886),(1536,137454658732236),(1537,58830785101883),(1538,8523358267),(1539,140202900938967),(1540,6510092313),(1541,564532698138107373520033136656),(1542,108311895253074),(1543,1024122),(1544,1062976521022021796),(1545,7248609359),(1546,100063477383175),(1547,6174711875),(1548,6510313551),(1549,68727664713805),(1550,572024230805069886),(1551,3837251568591855493145),(1552,20771013044145257318815118404299726854),(1553,55530236354565),(1554,9371783728250885775415),(1555,628911625031406149845175746576),(1556,68725584339012),(1557,572022031244550199),(1558,3837377677625947004933),(1559,1071984270166646947),(1560,250093812170447533423001124868),(1561,35667149065317487313469462),(1562,531457195313979417),(1563,486447590608248900),(1564,148635831811342344),(1565,8389304379),(1566,499956736397221924),(1567,53332488216599),(1568,8781690628810659405990),(1569,8523849813),(1570,972894628843036818),(1571,119686534117683002794442758),(1572,572013781484757033),(1573,572010484828954679),(1574,8523368657784315240595),(1575,3984965149814021595204),(1576,8523472958),(1577,144295842330118957532808900163662967341062),(1578,4645231413423842996449994754637958),(1579,8449581680389965291654),(1580,631418941719793995263027519622),(1581,391847256132993049),(1582,9777152703221035737092),(1583,121501874036756),(1584,22542136057861),(1585,1139533857470029879),(1586,100066363891861),(1587,547234787291443061017828130841),(1588,38387305919409498479984711),(1589,6751976739976780259364),(1590,495452589698654230),(1591,4095668133902408007748),(1592,15704875175),(1593,215510050996295),(1594,212947450041573385342862540804),(1595,2109625640120602663034315274764292),(1596,1153061709118038183),(1597,8523427186985137225864),(1598,20771155050723648655206415468081823750),(1599,75565907362117205731033234),(1600,1135009372893569078),(1601,7859258841836089974932),(1602,1040457421292904614),(1603,905319193217540233),(1604,9445872513900009578716),(1605,141574580437425411345925012702853777719300),(1606,959368986084155450),(1607,77380661434353223074586843),(1608,495449290224042025),(1609,4685909891718998056985),(1610,572014334193680422),(1611,572022031244836955),(1612,1139533863913439328),(1613,139103993389266),(1614,4058752127208035762198),(1615,14647093138680357363716),(1616,8191327264457341788313),(1617,2576170576490284032236265043787782),(1618,21103583761458660083450233115375697926),(1619,990910679707459780),(1620,534838459649448147600464486438),(1621,531476438915391558),(1622,534854781217969167059612000392),(1623,9372085469425919598647),(1624,2760969),(1625,65289927305006456155340949),(1626,53332622778400),(1627,76473118411316372855619747),(1628,887268507200053349),(1629,4381515518200931488604199255318626),(1630,14295531673),(1631,68726725304412),(1632,990910679573217301),(1633,463918595744276488),(1634,100616388239510),(1635,10256772556582583205911),(1636,6161744005855139651654),(1637,1044928033423794309),(1638,314470320990737138909272211462),(1639,990909030103941189),(1640,2535524053240387856300673834663942),(1641,21103887980272460892195515005181083654),(1642,554002134774620228),(1643,12282282007),(1644,2150175607069896720337866078683142),(1645,17614238560734473457059873699916021766),(1646,119688268305301607734149186),(1647,1024091),(1648,8389402715),(1649,1031449121452834983),(1650,454903697760395289),(1651,9297978736455878959163),(1652,973046562987099060803037364230),(1653,3800421139085892444185),(1654,391851654649405465),(1655,1582191373794627758048966672064521),(1656,3800421132487614578713),(1657,14462814860124271362078),(1658,1153027620231053345),(1659,139098421936152),(1660,53332622319625),(1661,563009334029361220),(1662,59380607361033),(1663,69823915659915026832359586),(1664,119687235224564391571881990),(1665,972864940955304072),(1666,7969817686545936883848),(1667,628941851350168900648740094115),(1668,207996898847158477818741964804),(1669,3837377677628094578708),(1670,69825498669136),(1671,968391031162069145),(1672,8634058128326315778182),(1673,4686004476659773489190),(1674,1139494277131804696),(1675,792726454156722215),(1676,486445941139071012),(1677,3984965149813551693844),(1678,563009333223923732),(1679,1017918530891579555),(1680,999917878961954963),(1681,1135000025904070780),(1682,1148556456331042999),(1683,8523427179288354660498),(1684,8523849825),(1685,1044928033423917201),(1686,972865490711134341),(1687,127005875265686),(1688,1153061707440677054),(1689,8560194579840548241553),(1690,69827377766485),(1691,531485236082286630),(1692,89070643503128),(1693,69825901404225),(1694,7951019038277249810684646955024390),(1695,1053968221517553861),(1696,66498890031626627358703748),(1697,69825901060151),(1698,1053965472738410592),(1699,572013784303591462),(1700,116561118134321),(1701,1035953819450753126),(1702,117660629778481),(1703,1067478470241067140),(1704,1144007225158811774),(1705,15369142405),(1706,8560320671284265549957),(1707,1040509),(1708,127005875314838),(1709,5354813648654648176182131672875017),(1710,71335072956957909446852756),(1711,4538367473124484104230),(1712,1212453),(1713,140200014897321),(1714,68725986893849),(1715,1499271),(1716,564565947767651419570452988041),(1717,534854480019477860843445330018),(1718,14832083052),(1719,950352441181880454),(1720,959382730449256582),(1721,9224353939235515195555),(1722,77380661434351023648653524),(1723,15369183365),(1724,1153061708312830135),(1725,680108420758151238),(1726,572025880072536158),(1727,954875284611965077),(1728,12282282143),(1729,391843407506751510),(1730,53332622778385),(1731,999917328065290387),(1732,454916894383218713),(1733,138554506059980),(1734,572013784035156041),(1735,137454121836691),(1736,68727664844892),(1737,60480119676975),(1738,8707894651363880632489),(1739,1040457421293019305),(1740,959355791273533464),(1741,574473094970082794893888233608),(1742,534854781218009700555769921681),(1743,15905824860),(1744,3800421132487614603289),(1745,126457259761731),(1746,8449581680390569533588),(1747,941344691298836612),(1748,900812295256481924),(1749,65289890285392777876488328),(1750,11342610565),(1751,11342651525),(1752,126455314186407),(1753,7010586999660775391376),(1754,8449599696438547390597),(1755,1062977070777917636),(1756,1067482317055287450),(1757,212949262803023434589264822288),(1758,328785314934104086),(1759,68726725288013),(1760,6913040425),(1761,16845348956),(1762,972878135094829192),(1763,3984965149813551734804),(1764,486444290798067732),(1765,116004651442196),(1766,4612037335486569046022),(1767,1035945023156428902),(1768,14462679743887837822992),(1769,127006345191587),(1770,531454995149824019),(1771,139100435202102),(1772,8389353557),(1773,4353679326865300561939),(1774,137454457495762),(1775,3984965149813551734820),(1776,140203505000658),(1777,8117540287063797284998),(1778,463904850170945558),(1779,531485236149411907),(1780,12818325552),(1781,53330676506679),(1782,100616455266451),(1783,531483586881970246),(1784,55531042127949),(1785,139102582915130),(1786,11073806437),(1787,8523418172088227348614),(1788,53332622934041),(1789,69823350890537),(1790,1153061704890245231),(1791,572010485164728345),(1792,57177356419108),(1793,15436791927),(1794,68726725189652),(1795,68726725189657),(1796,160626238498426985074362314996870866403332),(1797,60480119676993),(1798,119988433544692036161126406),(1799,8389492813),(1800,1024077),(1801,1148547113099509926),(1802,8781690634858845773990),(1803,137454121836757),(1804,631424986680928959785380331678),(1805,64877494984711),(1806,1148518521636069520),(1807,76775312806084401725513891),(1808,77077470627152845222854804),(1809,13540207406371123019780),(1810,20937592543552548705730212672303054852),(1811,534855083154316699033710788742),(1812,8560320698774472695972),(1813,7969754636150751002769),(1814,743151117483188232),(1815,1031447471044313184),(1816,7822149154515123732564),(1817,7969961801734012739720),(1818,391847256401567769),(1819,77380587633862829611196548),(1820,14610172622886114959366),(1821,57177826205703),(1822,15052975561944064507934),(1823,1144006672785088574),(1824,8264979084378001383465),(1825,83019436843093),(1826,3800358068347996520473),(1827,59380608049219),(1828,237708971094869580593655521284),(1829,1067479570826682530),(1830,12818325536),(1831,12818325545),(1832,968374535466786857),(1833,963870936712544293),(1834,572010483151233055),(1835,309508586679029926510161371142),(1836,19608202219155280939571775580621897732),(1837,864780199165861952),(1838,8523418200130002264198),(1839,7010600518151406305304),(1840,119308018720919),(1841,69823149596707),(1842,963840147165290563),(1843,17282012691426659095524608977703845892),(1844,104465886789671),(1845,11007107205),(1846,139103656788026),(1847,126452159529018),(1848,139102448681018),(1849,8389304397),(1850,1024092),(1851,529870376669163829950157144080),(1852,51682885673030),(1853,68726859563056),(1854,752157769398411337),(1855,436895895246815252),(1856,50583642480660),(1857,619039540921062281644640370855),(1858,116004986986521),(1859,531485236082262054),(1860,139650527117436),(1861,1062975417148006469),(1862,140200283398310),(1863,12913288357932669026327),(1864,7084410014100092207265),(1865,8818408463377465000094),(1866,4219238909304400189904226616508552),(1867,65289890402512759688601736),(1868,119990241487768337496211478),(1869,141574248110181199457729880137267545161732),(1870,138554371817693),(1871,9298122851643283415063),(1872,391848905669009433),(1873,463924643527991334),(1874,76773209737630265895862390),(1875,104465886912675),(1876,1013427024885391496),(1877,963858841145106578),(1878,8523427203479959560338),(1879,125356808839260),(1880,68726456885284),(1881,68726456885289),(1882,8389435433),(1883,1031440324218732678),(1884,35738087776297),(1885,9297996782744185085993),(1886,138550948724776),(1887,1026926279431553061),(1888,172883050740072379654446714704344276664326),(1889,2393576901411878191349221695012880),(1890,15906668763),(1891,12819194018),(1892,436896998315450393),(1894,2761029),(1895,2150158270771006118236879430336518),(1896,4353868498392762802198),(1897,4612217497064990793778),(1898,4353823461296977666067),(1899,468396903785177096),(1900,4353900032386247548969),(1901,4462669919950349396550621735452835),(1902,8486529200185825656896),(1903,8486529200186765672512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482633,get4 s2482633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ca765c5211ce9 0x4642634ee1868e 0x10d41d94ee38902 0x99431a40338066) (w 0x7cc49a43b38dce 0x1694518443583da 0x1ec30e82568c6b 0xa2c0858a929463)) (q (w 0x16842cf86a905d6 0x2aac2ef85490d6e 0x8541db8ae11d46 0x21aa549c6170d92) (w 0x40c2234aab9436 0x2432223c4b50966 0x14343824ae19d6a 0x2c34587450d8e0e))) (q (q (w 0x8945b38e1c961f 0x36bc0fd87c496cf 0x395619a8e549dcb 0x2d52773cae11225) (w 0x225a5aac013022e 0x79c4574ee99366 0xc5c4e98a0701a6 0x7ec10087c508fa)) (q (w 0x349451741e78406 0x36bc2b78a078f8a 0x2ec618c8bb09a4b 0x215c2d8801302c9) (w 0x212a2d8c6c306ae 0x308242bcd4b15c2 0x27bc21382810656 0x2acc1b4836319be)))) (q (q (q (w 0x238c45a88070366 0x39b2195c897122a 0x2454195891316de 0x2f1c737432b912e) (w 0x212c486860d1d66 0x136c16c81c31a96 0x3ba4483832b105a 0x212a195c897122a)) (q (w 0x243607b882d12c6 0x2c25b7c8970656 0x4d407e82f30632 0x2dbc0fd8225105a) (w 0x3dc3e2882d0366 0x225c19580db01f2 0x2c419488f48163 0x2d52058c915112e))) (q (q (w 0x2c441680ed13ba 0x212c2998ee68657 0x4c426d81c312a6 0x241c44b882d0656) (w 0x1e8405889151dd2 0x14ac69f40b1912e 0xcae6f084a70952 0x225a48ac9631059)) (q (w 0x136c48a490d921a 0xb62195c84b0656 0x2434195847d1d6e 0x2c477489071012) (w 0x2a046e7432b912e 0x27741018c591a4a 0x3ba448388090656 0x323c574432b8162))))) (q (q (q (q (w 0x1bb456387190cd6 0x241c19585330e76 0x16c2195c0b11dd2 0x1cec2ac8d3108f6) (w 0x261441645b18dda 0x243629984330f42 0x212a2d8c5b115d1 0x20b458e80f71ae2)) (q (w 0x1b0c39987a10632 0x24342d886390c6e 0x1cec37687190626 0x241c44b88090a66) (w 0x16c619580b11dd2 0xb6407c80f1140d 0x244c570884b03ce 0x79e058832b0b62))) (q (q (w 0x36c16c8ee510ad 0x28cc08b88ff14ce 0x149c18b835113a6 0x23d43d0882d0162) (w 0xcae44b891303ce 0xbd46988c791d05 0x212c15883610632 0x2c4195873b0dda)) (q (w 0x79c44b8ee9120e 0x30c62f85948b63 0x2d9c4d780db0282 0x1cec77287c505b2) (w 0x36bc70e88ff0656 0x2c42d88d6308ca 0x79c47a87a1105a 0x20247748907112e)))) (q (q (q (w 0x1f160768aca83cf 0x3874232807503ce 0x241c40485b11ac6 0x1e8441680b11dd2) (w 0x276c1e141e7912e 0x47c26a855b0992 0x3cc71b83ec88cb 0xcac23281e68b63)) (q (w 0x20b40588ee9120e 0x244a058c8970f42 0x79e50d80b1062a 0x2c40f3830f10fd) (w 0x79e28d8a7a8163 0x364a195c1a90aed 0x149c73a44658cfe 0x155c19b86829013))) (q (q (w 0x1e343b587670e9a 0x414011841b073a 0x15dc0f383d1015e 0x4d44cc8b751516) (w 0x146c36580e50276 0xc3c498887e8d07 0x1dae18a89130cbe 0x69608281a50269)) (q (w 0xfea416c6e712f1 0xad43d343fb866e 0x212e32f8b108f4f 0x2c4432875110fd) (w 0x373242bc76b112e 0x219447188b5100e 0x2c63b588970162 0x58a3b5c2af1cad)))))) (q (q (q (q (q (w 0x15c2058c8570162 0x129a0b1c3a509ba 0x35522b8c47909a2 0x135c55f480780de) (w 0x3334760869c90af 0xcae28d832a90cb 0x261a43fc07b04b5 0x26b20a2c72b028a)) (q (w 0x3b04351489783fa 0x15e46c281a9199a 0x343452385470a3e 0x195c68e48b588b2) (w 0x128c0ab48e38a32 0x13c12948f5893e 0x1e063c0868691ff 0x2f6a483c3290fdd))) (q (q (w 0x1f82486c4db01ee 0xf46e647e19ace 0x15c2489c7eb0fe6 0x6b409a491581ee) (w 0x2a9440641ad820a 0x3c187831510de 0x3c00c8011000e 0x16d24bcc011000e)) (q (w 0x1a8a4c2c9f90052 0x1e6410e49ad8c0a 0xc5440647998776 0x281e0318af693b7) (w 0x1c3e887a11a71 0x291e4bc8011001e 0x11c02481d70299 0x291c07b809d012e)))) (q (q (q (w 0x2b41214a7b92f2 0x132c3fe40ad8482 0x134024846d08de 0x124406d814c809b) (w 0x75c4b7853f009a 0x25c02380490fa2 0x6428d8a47013a 0x3c0038a7b0fde)) (q (w 0x532026c9790022 0x68c3ee825305ae 0x29941b18b1d0546 0x3c189886f0636) (w 0x11c00880070092 0x2032024c7e10096 0x1e843ec80491226 0x30ec40640498fc2))) (q (q (w 0x1fa4187831510de 0x44003800f0092 0x11e4266899c8093 0x274024898f009a) (w 0x3aa2025c097013e 0x1ac460747dd839e 0x34e408486cb096a 0x274024898f0fba)) (q (w 0x11c0268097013e 0x12c3fe87e10022 0x155429489749227 0x30d43278cdf0e0e) (w 0xc3c43789e50dc2 0x1fcc0088007001e 0x4e2003c7e10fd6 0x1c489400f82e2))))) (q (q (q (q (w 0x34e4084856d0d96 0x1244c787e90fba 0x13404b809f013a 0x1ff43f08011008e) (w 0x1e3f489db0096 0x6f41b1832708e9 0x20340d581b3055e 0x42475087e50626)) (q (w 0x1342b687eb007a 0x1ff404b809f013a 0x1f8436580070096 0x1c48687d8800f) (w 0x274024898f009a 0x1892003c097013e 0x174c1e140118ba6 0x11e2e98620807b))) (q (q (w 0xf12024c5d30c45 0x1694058404b8ba6 0x25e2d580b0809b 0x2c204ec5e50161) (w 0x179c058409f8bd2 0x6ae2f580b082e3 0x8ea0dec5ed0161 0x174c347423b8ba6)) (q (w 0x8de2e982368787 0x2c211cc5d30471 0x187405843c58c32 0x169630d80b088eb) (w 0x2c2116c22d0161 0x1a2405845ab8b5a 0x179634680b08b5b 0x2c22f0c5e10161)))) (q (q (q (w 0x8c405843bf877e 0x89e11380b08463 0x2c22f1c5e30161 0x8cc058422b8456) (w 0x179e4de80b08467 0x2c22f4ca1f0161 0x280c05845eb9416 0x186653180b08bdb)) (q (w 0x2c230dcab50161 0x2a3c058461d9682 0x188e45d80b08c43 0x2c2312cc2f0161) (w 0x2dc405846899822 0x1a3e62680b08d1b 0x2c23ecc8dd0161 0x270c05847dd96d2))) (q (q (w 0x1f9667f80b08fc3 0x2c23f4cb4f0161 0x174c6ba47eb95fe 0x1ff669380b08fe7) (w 0x2c2406cc850161 0x1e8c05848bb9882 0x23764d480b08f47 0x2c2476c8ed0161)) (q (w 0x2b6405847f58fea 0x244e2e98db0921b 0x2c24bacdd30161 0x3854058407380e6) (w 0x263e6ac80b092f3 0x2c24ceca910161 0x377405849a99582 0x270e70980b0937b))))))) (q (q (q (q (q (q (w 0x28da4edcadf0161 0x25a40584a038ba6 0x282e2e98e0292d3 0x2c2036c06d0161) (w 0x25cc058440d881a 0x239647280b092e7 0x2c250fce1f0161 0x34bc0584a379936)) (q (w 0x273e4e780b0948f 0x2c2531caa90161 0x24940584a7b98f6 0x2a3e55380b0924b) (w 0x2c2548cd970161 0x37dc0584a7194e2 0x2aa62e98e4a954f 0x2c2342c6850161))) (q (q (w 0x2df40584ab59cba 0x2b062e98da2957f 0x2c2563c5d316bd 0x3ab405841e183c2) (w 0x28c651880b09597 0x3b7a56cc5d31db9 0x18d40584adf8ba6 0xa6e2e9829a8163)) (q (w 0x2d3231ac5d316a9 0x253c5a945d38ba6 0x17fc33d8c6d01fa 0x26ac20b494f876e) (w 0x1f52570c56d09b6 0x2b844834ae98f42 0x28c20384110826 0x1e843ea86c50e36)))) (q (q (q (w 0x2eca3eac00706ba 0xc543e84907800e 0x133c2614ae18faa 0x27de02089f695ef) (w 0x4da57fc2270355 0x2c3e5ef8063161e 0x1c2a5a0c3b91789 0x14643854b4d8a42)) (q (w 0x29e00380a6969f 0x22324c6c0071319 0x1c450488d800e 0x230e00388c29143) (w 0x236246ac00711a9 0x1c20348d9800e 0xe1e0038386880f 0x269a209c0070825))) (q (q (w 0x1c20849a7800e 0xe2600383888823 0x1f621c1c0070705 0x1c47047d9800e) (w 0x2d560038d4091c3 0x23a25afc0071add 0x1c47648e9800e 0x27ee00389fa91db)) (q (w 0x1caa5b4c0071c4d 0x1c206472b800e 0x239600388e4881b 0x2d5a402c0071009) (w 0x1c6b84b57800e 0x2a3e0038a8e96df 0x378a553c007154d 0x1c55a4b71800e))))) (q (q (q (q (w 0x2df60038c56956b 0x315212cc00704b1 0x1c01c4bb3800e 0x2f160038d108073) (w 0x3a925edc0071d6d 0x1c0b14c11800e 0x1e003814482c7 0x2792062c2c70189)) (q (w 0x46c05341458212 0xedc664894e858f 0x23a24a7c67b0bf2 0x27021b8c37105f6) (w 0x23641bb4c218cd6 0xc7c0d38362985f 0x2ece26e8bb2863f 0x552620c71506ed))) (q (q (w 0x398c58a4c4d80ea 0x315e0fe845698ab 0x242242dc9ab10b5 0x133c2f34c59862a) (w 0x32163d0882898f7 0x2182647cc591126 0x316464c4c9b8ea2 0x19e41464c999212)) (q (w 0x1db41db821f04ca 0x1ef4464877d00a2 0x15541f687bb0f72 0x266c5ce81a70716) (w 0x2f7455c836509ea 0x23ec41d86c908de 0x47c0a082a30186 0x1d4695831901fa)))) (q (q (q (w 0x28bc4d78b670152 0x326416d82251c3a 0x23c452581d91216 0x36bc06d80f70032) (w 0x22b446d856f05b2 0x3164449823d0ffe 0x323c189887b025a 0x2de40a6421f9212)) (q (w 0x387417b80750632 0x45c4c786c70146 0x27ac16b8c591126 0x21ec64d821f191e) (w 0x242462c88930626 0xa366318908843f 0x2c7233cc4d10ad1 0xbe2525c2b118d6))) (q (q (w 0x2d9e120820b1c86 0x21840fa860d1495 0x2de610f8847051a 0x20a410f8e51108d) (w 0x1c4c5f04c598f42 0xb6406d87f30926 0x1b042428bdb09fa 0x1fcc18c89748fe7)) (q (w 0x642d486c3163a 0x11bc376821f108e 0x20a46bb8c5911f6 0x2de448288f10f42) (w 0x184c52547f39212 0x1fcc47dc56f03d6 0x1e84414821f108e 0x1fcc14688608fe7)))))) (q (q (q (q (q (w 0x18d452f8860851b 0x11f44de887b108e 0x1bb45bc8905043e 0x173a3f9c28d1212) (w 0x3514255866d0d82 0xeb450684571356 0xb624d5c909040e 0x26ac3f9801903fe)) (q (w 0x2de4482828d01ee 0x664848313190a 0x6448582d51c81 0x3b8a00cc21f108e) (w 0xc54449421f877e 0x2a3a00cc9090032 0xb62146cacb01e2 0x149c6c842d58942))) (q (q (w 0x24261988b3c8fe7 0x357a4d5c5a90711 0x3aca565c5fb076e 0x149c38549f193e2) (w 0x236454b814c96f3 0x2a5e4c38ba50e56 0x645f68d571215 0x3dc4a888f09217)) (q (w 0x27c44824be18032 0xb644f588471c5e 0x64485811717c2 0x1b84187887a9217) (w 0x242e00c890b13d7 0x31c435084151c31 0x22bc0cd874893e3 0x3a34519811b13e2)))) (q (q (q (w 0x28c43d835113a6 0x1c0435386d90dc2 0x62051c90b0032 0x6432f80a30e0a) (w 0x1ffc708876a8147 0x211c00c88db115a 0x1c12051c0a310c2 0x197c00c819b93d6)) (q (w 0x28e05188930032 0x129a353c4dd151d 0x1d2600c8b6f1ada 0x2b923b5c70b0031) (w 0x137416c88c903d6 0x149c47887490d5e 0x643b587050032 0x72c71547498146))) (q (q (w 0x1ffe1668ed28ed7 0x28a423c61f1451 0x19943a440a393ba 0x28e00c80a3120a) (w 0x6407b880911e1 0x2f7c23040a38146 0x218611881e88e93 0x221c0148527193d)) (q (w 0x16d42db870b1c22 0x21ee30287050d5e 0x20a43d0819b1125 0x6600c865f0146) (w 0x1182051c6730379 0x66e20d839b1d9a 0x1d62414c1fb05b1 0x221e5ff824500ba))))) (q (q (q (q (w 0x32ca449c11713a5 0x50c4c348ad877e 0x26320a1c72b0452 0x972464c3a509ba) (w 0xcc455f425d8662 0x15dc05a8cd891b7 0x11142ec48f18af6 0xafc35149058882)) (q (w 0x242e3008445087e 0xf4a4c3c32718a1 0x10fc2fa898d8722 0x11146be45f58882) (w 0x18c1eb49eb8886 0x146460c43d78c2e 0x2afe1df809e93e3 0x1afc37786f110b5))) (q (q (w 0x54006878a95cb 0xca44694be1802e 0x3066336868c97ff 0x6226cc4d90031) (w 0x1cfc00c47418e82 0x1cee39d80188e7f 0x62299c5330031 0x15f400c44db89b6)) (q (w 0x118e23180188afb 0x6229ac5350031 0x15fc00c45318a62 0x156e2ad80188aff) (w 0x622acc5590031 0x157400c455f8abe 0x16062c080188abb 0x62234c4690031)))) (q (q (q (w 0x119c00c45858b0a 0x161e2c3801888cf 0x6226fc4df0031 0x135400c44d389a6) (w 0x1336266801889ab 0x622c1c5830031 0x14ac00c41cf839e 0x16262c480188a57)) (q (w 0x62296c52d0031 0x71c00c41c98392 0x7460e88018838f 0x620e6c1cd0031) (w 0x162c00c45958b2a 0x163e2c780188b17 0x622c8c5910031 0x164c00c458d8b1a))) (q (q (w 0x15962b685648033 0x14e22b3c56d0acd 0x15b429d45398ada 0x75e2b681d68a77) (w 0x139a271c56d09c5 0x15b427044e78ada 0x15b62b6874289c3 0x30422c9c4dd1585)) (q (w 0x136457247438136 0x20b6368882c9587 0x312572c6d11855 0x135c10f40c58396) (w 0x30462fe8ed8843f 0x216a32ec6d30cb9 0x1b441fd485b89b2 0x180e3018a0687f7)))))))) (q (q (q (q (q (q (q (w 0xa120c3c6e7030d 0xa041e742858dce 0x281e36b8ec2879f 0x76a4a7c6cd129d) (w 0x1b5472c41db8662 0x21ee32b887a9857 0x1a0a4adc6cd12b5 0x304c4324683836a)) (q (w 0x137c0e7859490cb 0x13645da882098b3 0x2f142544c6389ba 0xc543d0888a98d7) (w 0x15cc2994c719042 0x12cc23684a70a12 0x3dc2218441087e 0x321618a888b18c6))) (q (q (w 0xefc23c862118d5 0x235c3648c8498d7 0x31c407b8b4518d6 0x23ac18a888b18c6) (w 0x110c2208e7898d7 0x18142228e0a98e3 0x2f8460c88df190b 0x39dc1df847f0c42)) (q (w 0x24c048808f18e2 0x222c1ff83fd07ee 0x32144454c8f862a 0x1b0c02688df062a) (w 0x31ac4698c8f0dda 0x26b446f4c6b91d6 0x235a4d6c83f057e 0xca44454c8598e2)))) (q (q (q (w 0x159c2994c8f862a 0x326607b8571168a 0x326464dc7a11041 0x11e42638957033e) (w 0x234c631871b077e 0xc544458c6b191e 0x2b0c12486c2898f 0x1f5441085ab176a)) (q (w 0x110407c80f101ee 0x1b1418a888b0886 0x235c6358c8f11a6 0xc6417b4249898e) (w 0x314407e8859176b 0x110423684bb130e 0x2f1225dc6c50886 0x2d1425d84a9146e))) (q (q (w 0x222c64788d318c6 0x131c46b8249062a 0x156c577424998d6 0x11d41e289ac8977) (w 0x222c222843f0492 0xae45de4249862a 0x14cc48a44c78c22 0x26b632d869a930f)) (q (w 0x110421f860b1319 0x2ef664d888a931b 0x230418a84c71115 0x156c73b42498492) (w 0x314663888d2898f 0x10fc2fc82b90d45 0x92418a888b088a 0x163c060858a8493))))) (q (q (q (q (w 0x2bde1df8af68183 0x1b6c631c6c50e41 0x31ae4738443088a 0x27824f5c9eb11d5) (w 0x369a4f0c3c5009a 0xfac101820701ee 0xe942f58a8f07e2 0x2302146c4d9051a)) (q (w 0x17e42f7828d0c22 0xfac30288de87d7 0x10fc32f869a87d7 0xfac12488e7088a) (w 0xa361e2828c87d7 0x1e2a547c47915ad 0x131c4754ad783fe 0x24404786c50d92))) (q (q (w 0xffc1fe83f70126 0x110421f83d6898f 0xf4c542869a991f 0x1114220843f17e6) (w 0x20fa5f9c203150b 0x27aa5f9cbf31096 0x24124f5c8e70ab6 0x73c0a849058b32)) (q (w 0x326e38d87449933 0x10fc32b86050d35 0x327e12488e7088a 0x110c21f85210ae5) (w 0x92447383eb1967 0x33fe64f88de87d7 0x32ce1248cb311cd 0x2fca542c6111509)))) (q (q (q (w 0x10fc4c68c0b0c22 0xfdc0498091011e 0x92447383ff07fa 0x1e2a4c6c3eb11a6) (w 0x2bbc5de478b81e6 0x23ac26984c70e7e 0xefc36588590d8a 0xfdc1fe86c91cee)) (q (w 0xffc04780930122 0xfac46989f10d8e 0x2634460824911ce 0x17e466482f8898f) (w 0x1114220811f00da 0xff40488c9f1816 0xffc047809307ee 0x1b473c88d680db))) (q (q (w 0x1e8441084430882 0x5a036c3eb11a6 0x172c2e6847f0866 0x18842618a630fca) (w 0xefc20683c5009a 0x20fc105897c881b 0x10342fc8bd50bbe 0x327c60584450882)) (q (w 0x156c3d0882109be 0xfac4698c711cee 0x24c04883f707fa 0x1b442c83ff011e) (w 0x26344608cb30e8a 0x1b6263888b0492 0x1cfc206cb8911d5 0x9242638cb300da)))))) (q (q (q (q (q (w 0x11a428c857280db 0x4740538c8707e6 0x234c221843f121a 0xefc12488e707d6) (w 0x11a41f9444389ae 0x135c2ae80a7190e 0xa7c2218cb3098f 0xefc2f4804d0fd6)) (q (w 0x80c2b74443878a 0x26361f58c50921b 0x2f82221c44311ae 0x130c6db847f0742) (w 0x1a6c269855b0c96 0x10fc310861313e2 0xf1412488e7088a 0x39dc1df83eb11a6))) (q (q (w 0x2441fb83fd131a 0x235e1ff808f0126 0x92446b8c6b11d5 0x1b2c1248b8891af) (w 0xe1c0398be093e3 0x156c261847f0902 0x134c4f888eb0c42 0x23b411388591966)) (q (w 0x263473b83bf0bd2 0xfdc0498091011e 0x222c1e283ff07fa 0x20fc22188210f42) (w 0xdac12a407391ae 0x16941018a71045a 0x235e1018a848887 0x2b5a476c0731182)))) (q (q (q (w 0x10fc425498d840e 0x20fc30b824911ce 0x1ce03988c111da 0x33fa21fcc6505b1) (w 0x30ec439407380e6 0x1e844458873861e 0xfac4698aef1042 0x23b6269824911ce)) (q (w 0x20fc1c5864b1b29 0x302c5ea848f1826 0x2440478445193e 0xffc1fe83f70126) (w 0x1cc2fc83eb11a6 0x11b421f858f0a12 0x134c264806d0d82 0x134c26188ed10b2))) (q (q (w 0x237c3068904887f 0x12045af898d107e 0x10fc03986c70986 0x21cc469443f89a6) (w 0x21ce12488e707d6 0x1cc439890b1115 0x15a44d7878a90e7 0x74400c478b823e)) (q (w 0x236457848df88d2 0x222c46f88e191c2 0x20fc3c588210f42 0x134c0368d2110e6) (w 0xddc08e88e88f17 0x134c03d81cf02aa 0x118c420858a90e7 0x1b6437a86f717c2))))) (q (q (q (q (w 0x239c4f888eb0e6a 0x134c3c588590492 0x8542ef484180da 0x111422088e78c02) (w 0x1032476c0730d8e 0x92446f88411142 0x134c03986c700da 0x21061f58bfe881b)) (q (w 0xe841ed853d0b15 0x8ec2d48c070b9a 0x187c4be825b0522 0x134c03682490406) (w 0x20fc03d878b087e 0x1cc1f587a11042 0x1034445884111d6 0x216464f8c0b11ce))) (q (q (w 0x23c22284410f16 0xff41fb80930122 0x1b603986c707fe 0x1cc2fa88d71815) (w 0xff404883eb11a6 0xffc047809307ee 0x216426a8aee811f 0x20fc64788ed1042)) (q (w 0x1b4460803d011e 0x1b1c12489eb00e6 0xfac4698c8500e6 0xee46f7406d9966) (w 0x1eec3dc878f00a2 0xaa4351407380da 0x192c745408f8cfa 0x2462938e05092e)))) (q (q (q (w 0x1b0a049c0db1601 0x1e22124c5030a0a 0x11a41f643eb89fa 0x1adc17085dc87ef) (w 0xff638785ce85c3 0x5400b800d0fa9 0x14dc25543ff9652 0x1bbc35f8035001a)) (q (w 0xad459840358de2 0x5400b8ae0881b 0x1bc469f80351272 0x3c4203443f8dde) (w 0x10fc29b84ab03fe 0x1bc469f86bf006a 0x1af469f83fd0dde 0x2b8201ac6f10dde))) (q (q (w 0x1bbc00a8017001a 0x214a1fec9390de2 0x1d0c09e833110ea 0x13541328595060a) (w 0x11cc58c8891126a 0x124c35c846f08e2 0x1f9c442886b1332 0x36c36283291112)) (q (w 0x21da09ec06d062a 0xc5407d813d17c6 0x1bb437986d90e1a 0xe2c20c838303b2) (w 0x10ac1d08431006e 0xff433686bd0b9e 0x209209ec939006a 0x36ea218c88f12c6))))))) (q (q (q (q (q (q (w 0x2c3c0c08c550666 0x2c6451c8bdf026e 0x18c24986b908de 0x1f9c442886b1032) (w 0xc5421883291112 0x1bcc09e80c701da 0xe841c58939006a 0x19b42e585ef0b9e)) (q (w 0x1b406d86bd07fa 0xbdc0668406827b 0xc641988853145e 0x20dc43580b1167a) (w 0x24e437986d90652 0xff433685cf006e 0x4f618a813d0d7a 0x21dc4478d49168d))) (q (q (w 0x24e43798315027a 0x2bf209ec2d9006a 0x82c17a41818142 0xff60f5840c8743) (w 0x10c617a82b5149d 0x19843288b351469 0x1a74351821300ba 0xad412082471c76)) (q (w 0x184441e443f8cf6 0x111611689688883 0x2a441168a570781 0x8de0ef823689fb) (w 0xd0e17c82f70686 0xcfa281c06d1291 0x1b4544433f80da 0x14de03687588a0b)))) (q (q (q (w 0x1d9a2fac06d0f49 0x1b404a475980da 0x1d9e0368768812b 0x1d723b4c06d0ed9) (w 0x1b43d5475d80da 0x14603680508edb 0x1d323abc06d0ead 0x1b4201474d80da)) (q (w 0x1e260368b6a8807 0x2eb23c5c06d16fd 0x1b44bb47a580da 0x1f560368b8c8f57) (w 0x311a410c06d1625 0x1b45a1483f80da 0x1dc603687709083 0x314a42cc06d1915))) (q (q (w 0x1b466d488b80da 0x2306036893c9143 0x3342469c06d1949 0x1b469e48d780da) (w 0x23ae0368cee91cf 0x38e2355c06d0d55 0x1b419d48ed80da 0x24160368baa8677)) (q (w 0x328a485c06d1861 0x1b472b493d80da 0x25de0368c7c9293 0x30aa0cac06d0329) (w 0x1b4733498d80da 0x24d6036893493d7 0x70232ac06d0ca9 0x1b474d41c180da))))) (q (q (q (q (w 0x10d6036843493e3 0x2c521a6c06d0699 0x1b47604a3580da 0x2a160368e08949f) (w 0x2a4a544c06d1d9d 0x1b43414a9380da 0x2b5e0368b0e8d07 0x22d2570c06d1b99)) (q (w 0x1b428648b580da 0x21ee036887a8a1b 0x3372443c06d110d 0x2f1c43b406d80da) (w 0xd4379832915fb 0xca44214b0f9272 0x4f401a8b0f0406 0xcd421f40359272))) (q (q (w 0x18d440c8b3d16ee 0x8f44428c4910a6 0x4f40f586d90c02 0xc54379886b1272) (w 0x1bbc37883ff080e 0x10fe18a80351272 0x4f421f8203106d 0x4f221fc315006a)) (q (w 0xff409e4b0f8406 0x24e41ff868d1112 0x2c4e38786ef0de2 0x2c564f28b730329) (w 0x82c58a8ded10a5 0x206415a8241048e 0x31c09e81eb1626 0x1b1444286f310d6)))) (q (q (q (w 0x101c58788370c2e 0xffc21f868d1112 0x1c3c37786f11272 0x4f201ac035062a) (w 0x7fc01a443f840e 0x27201ac13d087e 0x24ec29b413d8ce6 0x12e402c84770a92)) (q (w 0xedc22c8cc3096e 0x14cc6108c0080b3 0x36aa21fc03515ba 0xd32387c57112a6) (w 0x60c32f869d0516 0x2ad470b434d86d2 0x2b7662e80689273 0xe6c587c7910be9))) (q (q (w 0x2bde23c8af69627 0x247258ac40d106d 0x229a598c47b0a56 0x47c2b48d2d01da) (w 0x159a453c7531442 0x3ac16c4b438a02 0x3dc0a84b4781ee 0x1dc46c8a3296d7)) (q (w 0x47c0e7815516ff 0x240c26a88a69713 0x47c43a48a78d92 0x1b244538903039a) (w 0x132411984c6914f 0x137c08f85e9077e 0x2e3636d8b3c898f 0x20725d5c55b0e69)))))) (q (q (q (q (q (w 0x14125d6c7310ab2 0x2c340f982a50566 0x85403186031c8a 0x2f8618a88f6977b) (w 0x16944be8a251611 0x23ba512c04d0406 0x103a5f1c1350212 0x2fce32b87030d5e)) (q (w 0x2ffe0e481d1014d 0xd444478ae110b9 0x301e3fb88a50682 0x1b0a605c3bf1591) (w 0x30862db8c138b2e 0x163a615c55b0985 0x157c39a4c31833e 0x7ac50b4c3b86ae))) (q (q (w 0x8c1e8819a942f 0x91c2dd86a519fa 0x181432d81f5056a 0x5740af8934988f) (w 0x13c43ce855282bb 0x1b9c0ed83070efe 0x75447b41db859a 0x82c69544f1862a)) (q (w 0xf241e38b39008e 0x1a940f581f90336 0x181432d89f90b6a 0x154e2cc86c70152) (w 0x13c44478d4906c1 0x3872278c8f30632 0xc6c42e8a710aa6 0x23e43d0882506c2)))) (q (q (q (w 0x23cc4478d49180a 0x23da278c4f11086 0x13c42a9c3151436 0xc544d9888e89e3) (w 0x13c447981d511ee 0x286c5f0888e89e3 0x345c177479d8ea2 0x5540ab80fd05ae)) (q (w 0x2ce618c836d06d6 0x181418a8eb311ed 0x19cc244873298a3 0x286c34e831911ee) (w 0x223c60288f9163a 0x196c27882b518a2 0x25ea278c8f30c0a 0x190414d88af01a6))) (q (q (w 0x26ec47c8d7913a6 0x355c47c40d394e2 0x3ad442180d306a2 0x21dc479831311ee) (w 0x1dbc47340d389e2 0x117c01186af0736 0x2d8c2dd845908aa 0x311c1fd86a5048e)) (q (w 0xad40fa86050cb6 0xe6c3c987cc8c83 0x116422a80230d0e 0x91c61e8baf0b76) (w 0x196c62386a50d3a 0x285415a81f50c0a 0x223a320c6410edf 0xc3c47b879395c2))))) (q (q (q (q (w 0x21743fb88a50626 0x34e278887701a6 0x13c610583b50379 0x156a457c5350e31) (w 0x62473c53f12da 0x26324b6c58f085a 0x157400c497b8152 0x14d440e41c98392)) (q (w 0x89c3f7455d8a5a 0x80c4238a310ade 0xc3c43b498d809a 0x314e32a8dbe98a3) (w 0x1a740f5864b0d11 0x1fac10586730482 0x13427383c50bd2 0x2d0c06c44e78c26))) (q (q (w 0x1fbc07684811b0e 0x288408f80990462 0x139c3ec8d771dc2 0x26a43e287ee98ab) (w 0x35dc1e281cb00ee 0x315427184e10fb2 0x23745a5868898ab 0x21dc62588f914c6)) (q (w 0x23bc270830f078a 0x315442e823d009a 0x34c15a8a77111e 0x212c5f048dd8c26) (w 0x139c26b88c508b2 0x184c53b888f11ba 0xd62273c0d3056a 0x132c39a819d17c2)))) (q (q (q (w 0xd423f856112d6 0x1fa4338881d0e02 0x203404e822b0c6e 0x16942e684331522) (w 0x210c10180b1009a 0x13822b0c0d309ce 0x210c2b084e3131a 0x23da273c0d309ce)) (q (w 0xc3c18a8877154a 0x210c2b0ca77111e 0x138e1e084e3131a 0x154e187855310ed) (w 0x16942e6838b07a5 0x11642b088430406 0x138c1df88c50c22 0x34c02684e7076a))) (q (q (w 0xc441186a489c7 0x17341e384591612 0x2c4325804d0b4a 0x6d45f140318406) (w 0x21743f780d1115a 0x36c412822d044e 0x95c1f0880c89cf 0x16942e682d909ce)) (q (w 0x80c0268847131a 0x223c6a48bd689cf 0xc427388c48ac3 0x209418a85608063) (w 0x314444744e7931a 0x111442e81c10f3a 0x139c47b86710c6e 0x1844462898d104a))))))))) (q (q (q (q (q (q (q (q (w 0x2c42e684330062 0x1fdc45282030b4a 0xc627180d3009a 0xad418a8a6f111d) (w 0x2ada018c0311086 0x70632f8613056a 0xc4222cecb11ed 0x118404686868063)) (q (w 0x1d3420187ad0f9a 0x337c3278e1113de 0xf1c452884b0d3a 0x100e0188613056a) (w 0x1cc418981c71d25 0x156418a858f0e6a 0x138e06980350a5a 0x139e33581e10d11))) (q (q (w 0x15861898be510ed 0x158447c84e71759 0xd460c869d0ce6 0xc4069840311ee) (w 0x23e2201c613056a 0x207444784e7178e 0x1c6443b852d062a 0x1a3447b80350626)) (q (w 0xc4201864b0cbe 0x2584447440381a6 0x74444744e7862a 0x157c2ca80a70f42) (w 0x188439883dd07b6 0x19c449986370c76 0x2094018861b09ce 0xf142e68433131a)))) (q (q (q (w 0x210c10180b1009a 0x23da1eec0d30806 0x23e4273864b13de 0x2634058882507ba) (w 0x34c20188430406 0x2c2401b89dc87bb 0x13410185a5124a 0x210a201c0d307ba)) (q (w 0x38c2201c4030ac2 0x35dc51085690462 0x100c6ab88f68ac3 0x21dc6038baa8807) (w 0x197c38289310db2 0x207433688ae8c37 0xd427187310b5a 0x23e42ad861b11ee))) (q (q (w 0x34c01884d50806 0xc406984d50ac2 0x21dc187879289c7 0x15863fb88a51436) (w 0x276c4e181e31d8d 0x1cc230dc66b0c46 0x19b440e85591692 0x35242ae89c10c96)) (q (w 0x34c01a861b062a 0xf7446286110062 0x1a722aec40311f2 0x286c15a88771bfa) (w 0x158442e8a911086 0xf042ae88f70cbe 0x231430880d309c6 0x138e20188f907ba))))) (q (q (q (q (w 0xad42aec06316c1 0x184454888430c37 0x1b641a88baa8d1b 0x197c50d870510ee) (w 0x158442e868d0782 0x100c47c803101a6 0xf7446284e3104a 0xc427388f68063)) (q (w 0x1212018c4e3104a 0xf7c4e285390976 0x2fe427c801107ca 0x7fc31a871902ea) (w 0xf7601a85a90d86 0x1cd43988355158d 0x19ac336881d07d6 0x35dc3f785a907ba))) (q (q (w 0x2f1c42e88f90c6a 0x223c018884314be 0xc4c43b80350aa6 0x4fc6d943dd81a6) (w 0x94c04d80a10532 0x115a14cca7304da 0x2bcc14c840b075e 0x35dc3f7822512fa)) (q (w 0x80c2b7831313ba 0x100c532885c8807 0x34c189887707ba 0x34e2a9888f1a92) (w 0x223c06989611049 0xd341b040d38aa6 0x352406988f707bb 0xc42fc8553111e)))) (q (q (q (w 0x29ea018c7f7114a 0x91a069c98f022e 0x177a029c2c100a6 0x19ec64e8b531302) (w 0xfcc21583f08807 0x139e299871889c7 0x154e0768117152d 0x21a418a87511135)) (q (w 0x32f22b0c3131106 0x1ec02a468d8406 0x15846bb87bf196e 0x158648682030d1a) (w 0xa6420583af18ad 0x2994434822503d2 0xc54441889b0572 0xb6404989170626))) (q (q (w 0x121c101800b0b52 0x39ac3df40938c3e 0x24e48682030126 0x220c1878ae11135) (w 0xa6645e880f1436 0x24c2b0479390d2 0x15403d8b088ac3 0x1e4c6bb87bf0b52)) (q (w 0x121c0498561122e 0x23e2049c90d0406 0x24e1018093197a 0x245c18781d51105) (w 0x15860498911062a 0x75c2998ae1122d 0x4544a981570e86 0x203c03d897f09ba)))))) (q (q (q (q (q (w 0x32f46a880f7117a 0x21a43a985611136 0x3ac46578916822b 0x2344075860b09b6) (w 0x21a42b0889b022a 0x32f40f580f716de 0x234208ac0931222 0x226c26d84dd0c0e)) (q (w 0x244408a85530386 0x45665e8d510126 0xe443f9866519a9 0x38448545618c16) (w 0x24d23c9c5b501d2 0x3a4245879d83e2 0x123c24b847108e6 0x8b451089028917))) (q (q (w 0x1d4e36386c90ea6 0x1d6c28985250ed9 0x167401280e1091e 0x1eb62dd8c370d6a) (w 0x182c1c885b51b8e 0x203c3f4c65b0f9b 0x23e40498911117a 0x196c48847f3822a)) (q (w 0x194c3ce480d8126 0x1eb468d479d8cce 0x23e445e880f0b6a 0x20340498911022a) (w 0x24c30289108f5b 0x226a3d6c7ad1047 0x22b618a8313184a 0x2376049862d1221)))) (q (q (q (w 0x24ce08a88f90a36 0x5344b0c74310e9 0x21a416c8d51022e 0x36c4998917115a) (w 0x135c481851b14ce 0x1d4c08a88f909be 0x22b63f988d100f6 0x1d441058a2110d1)) (q (w 0xed441d85990bba 0x113c1fa83ed08ea 0xc4c0dd88830af6 0x24c48883151136) (w 0x1eb41c5807b0ea6 0x234445688230a36 0xfd608a88f90fe6 0x24ce42b811f12c1))) (q (q (w 0x12440ec84731269 0x203c06d88cd1d02 0x18b448b4961917a 0x24c488851b07ea) (w 0x22321fac11511f2 0x1d441b188690632 0x237448b83131106 0x68c3a181cf1136)) (q (w 0x22b403d83f502ae 0xfd63a987f311a2 0x166c48186ab1339 0x2584533849103b2) (w 0x203c1fa80db119a 0x24441cc8397117a 0x208c08a88f90126 0x1fcc46887ad0716))))) (q (q (q (q (w 0x113c4998e968127 0xae43a886a510d2 0xc5444d83131106 0x24c293880d122e) (w 0x1eb41c588ad1046 0x1ec3a9811511f2 0x32ea049c7f311a2 0x295208ac44f0d26)) (q (w 0x16641c885d918de 0xc5448b43f5876e 0x1d4e148823a8d27 0x226c04987a11061) (w 0xc3c50d88828127 0x24c34980930f5b 0x1eb63d689168127 0x2dc425584d90761))) (q (q (w 0x4e004801301e2 0x1fce38386dd11e1 0x2342406c61f1361 0x17476b482380f6) (w 0x14146748766915b 0x25ae395815691bb 0x3a41cc84951235 0x14143c78b40892b)) (q (w 0x260608481050a6e 0x39124edc6870d3d 0x1d5c3de4a7b856a 0x1d5e3ab8b16956f) (w 0x2c5e07880f9080d 0x15e25a0c0b30ae5 0xb9c1448b230372 0x1b8c491810d13ce)))) (q (q (q (w 0x2d942578e650e4e 0x151c3658b3f0dca 0x194001821c9693 0x1dfc21083d9032a) (w 0x254503893d0ebe 0x17bc2b98b490eb2 0xed42eb81ab1646 0xb9c259820b0512)) (q (w 0x1ac437286e30ce6 0x1c9c4f3810d0216 0x2d947328923167e 0x324c2a384af0d96) (w 0x65618788808007 0x13740ab45d79132 0x1b9c2eb492380f6 0xc4c5e949e78db6))) (q (q (w 0x1ae416f84b49647 0x1ae602685ca85bf 0x211a5a0cb410aed 0xc9c5914847840a) (w 0x10425a4c0030662 0x1342d28a0915fe 0x2d2e162872a95ff 0xc19883270bad)) (q (w 0x12d2001cd291692 0x1a522ebc4770216 0x137c5764695864e 0x136c299895295db) (w 0x16ac1138abe92a7 0x11f41d383869693 0x7342348018874f 0xa4c01a813096a7))))))) (q (q (q (q (q (q (w 0xe1a149c7a1090e 0x71c0534bad88fa 0xf4a5ebc1cd17a7 0x35725f1c423083e) (w 0x30aa102c205075a 0x30ba5f2c4cd08f2 0x301e129814300ea 0x104c1c4869112f1)) (q (w 0x7ec1008a21068e 0x1f6404d8a710aa6 0x1d43ec4c25845a 0x8b44728c2504a6) (w 0x23dc07a87f891cb 0x30ae4a78900984b 0x2cf2625c917119e 0x23bc36d895b92b6))) (q (q (w 0x136c47c88f7118a 0x2fb4179856d0416 0x2b2c3824c519466 0x315647b88c511de) (w 0x1b0c39c847b0ac9 0x22ac3828be898bb 0x1afc36c86f50dee 0x315426d856d18ba)) (q (w 0x94c1058229158e 0x314408d81470282 0x239432587130b7a 0x16f61b78a3306ea) (w 0xedc75186b5096d 0x3f43638b87119e 0x816102880498ab 0x1ce227bc4f70ac9)))) (q (q (q (w 0x1af42d3856d0786 0x23d42e784f71882 0x23e2102c4db040a 0x23bc39f8acb12b6) (w 0x8a410288c509c2 0x50412988970416 0x239408b811b028e 0xdbc5198375000e)) (q (w 0x1e1b782f70b7a 0x96c0a3814b152d 0x2a5a003c375000e 0x1d04628414b81ee) (w 0x28cc472814b09c2 0x11c12d414b86de 0x2394003814b028e 0x1ee4747400786ea))) (q (q (w 0x39cc32780511572 0x240c45e8bf7076e 0x1b1c6258d571bb2 0x233a0a5ca3311ca) (w 0x1d040a588d11aae 0x1c24384e10e7e 0x15b2003c36f1466 0x195c5a6414b862a)) (q (w 0x52c7308bec840b 0xb62003c00709be 0x1d446c82f3027e 0x5421b8c37104a6) (w 0x13de395876b058e 0x176c38985970b9d 0x11c580867b18aa 0x96c07a803711de))))) (q (q (q (q (w 0x47c09f88e90f96 0x82c09681170236 0x8a427b80db044a 0xf1c363800706e2) (w 0x231a2dec8e50bfe 0x1dae03d807511c2 0xdc1f6814b08d1 0x12c46387cb0297)) (q (w 0x341408b811f014e 0x894472876b02aa 0xdc411484f70e56 0x23843e5476b800e) (w 0x554696855300ea 0x894003876b0b7a 0x1c6c1b882290e56 0x1fe44a887ee8b7b))) (q (q (w 0x154c18a80f713ce 0x34b427b822506ba 0xdc4114872b000e 0x2d5c6a387c08ed7) (w 0x3cc257804b0f66 0x16f4112820b11ca 0x1dac00384f7022e 0x30ca44bc3710452)) (q (w 0x17bc44b88f5876e 0x46c09f88e904b6 0x82c2de876b01fa 0x1c1b8822909ee) (w 0x30ca2dec8e50d8e 0xedc2ff876b8d8e 0x3f45f688cc912f 0x13dc112820b112e)))) (q (q (q (w 0x239400383710452 0x208c0aa49518b7a 0x52c3df482397da 0x1fba0a5c4af0096) (w 0x3cc3e087f911c6 0x8143e048e381b6 0x238c243806b184a 0x2d5c0a5873f0e7a)) (q (w 0x2394257804b044a 0x4fc08d80a7022e 0x1cac2de89511046 0x1c1b8822909ee) (w 0x231454688ce80d7 0x234407a873f0e7a 0x208c08b806b0f66 0x36c395822512a2))) (q (q (w 0x1c1b8822909ee 0x3d4477406b8b7a 0x45c48087cb151a 0x2fb439f873d0e5e) (w 0x3134470414b81b6 0x52c481472f823e 0x13dc11285bd00d6 0x8a4395872f0096)) (q (w 0x1e472800706e2 0x1c70e83471425 0x50e5a5814280d7 0x46c1788a13014d) (w 0x23a41b582fa8297 0x52a17dc007180e 0x52e17d8229000e 0xdc603d84df02a9)))))) (q (q (q (q (q (w 0x1c03a824d185d 0x176a003c2fb0286 0x93633d8b3d0d5e 0xc64369820b0126) (w 0xbdc1b5825b0bde 0x1c472806b05f6 0x398c51a44f78296 0x1cbe5f384908b7b)) (q (w 0x1f2a035c06b0125 0x93207ac0ef01ea 0xbec10585ff176a 0x1ac47286c70296) (w 0x208e18a89008f67 0x3d426f88ef151a 0x55417d8225118e 0x52c003814d01b6))) (q (q (w 0x1e3d984f70286 0xc640a1c5f90499 0x1b1c03580071466 0x1e17d820b11ca) (w 0x136c0ab406b83f6 0x804003414b839e 0xbee26e81c2849b 0x50a27bc20b112d)) (q (w 0x37d43e041438d8e 0x1c126823d1022 0x1e035855311ca 0x1ae11281fb04ad) (w 0x12ea126c0751c39 0xca447744bb89aa 0xbfc6f989d48aa7 0x2f4a3d9c9d31206)))) (q (q (q (w 0x136c0a9815100ea 0x136a471c9d10f66 0x1d43a181550f66 0x3d44d1834f014e) (w 0x274448186c511c6 0x3dc2a940f593a6 0x154e003889113ba 0xc241b2827113f1)) (q (w 0x56443c86e70642 0x45c4c580f5131e 0x136c0f587730376 0x23f407b81c305b2) (w 0x240c09685530262 0x1f2a07ac0071122 0xd444498a2f1b5e 0x24343e5415981ea))) (q (q (w 0x2402138cdaf0387 0x121c50d83af18ae 0x55a1b2c40b0016 0x37842e78499093a) (w 0x2fc31e836511de 0x358c579825304da 0x7f42d4824d1c3a 0x21e407a8271044a)) (q (w 0xea40e140bf82b2 0x15603d861f00aa 0xfbc2e8844f163d 0x80c12d82a300aa) (w 0x34c025861f0bf2 0x15e202ac0bf00f6 0x1e2c3ae89050a8a 0x19f41dc87970f3e))))) (q (q (q (q (w 0x82c0f585db0bba 0x30c3f888ef04b6 0x282c26e84df089e 0x16642f883f107de) (w 0xf1c45487fb0096 0x1dca05fc0a900f6 0x8b451881599bda 0x23f40038891017e)) (q (w 0x2fe07a8e1d00aa 0x1d411681590fc1 0x23ba0acc0f51c3a 0x7340ab84db14aa) (w 0x70e32d80f30c0e 0x3d470e807500d5 0x1f2c0e687c480d7 0x1c44881c30c0e))) (q (q (w 0x387447e8075118e 0x56402a806b01ea 0x382a05fc0bf00d7 0x2a9c0acc9790ce6) (w 0x17bc1168ded0387 0x224402a88fd017e 0x39841f64271800e 0xbe43b982530186)) (q (w 0x11c03d883b1c3a 0x37b405f805504e2 0x142c5e0436581ea 0x1443ae890511de) (w 0x1e5c3cf84dd09be 0x19f41dc81150836 0x17742da86a50cea 0x166445487fb1a6e)))) (q (q (q (w 0x2a41058115878e 0x11c03d8e1d06ca 0x353432d82710d8e 0x17bc07a80071122) (w 0x15447e80bf1076 0xae432d8114817f 0x92c0358a0b0be2 0x82c47e80071122)) (q (w 0x1d4054822d0096 0x1ae02a80f51c3a 0x15ba08ac0ef1315 0x36bc1c1406b80d6) (w 0x1ae05f806b0497 0xf940ab88d505e9 0x93401c825704a6 0x1ac6f68383006e))) (q (q (w 0x15402380bf01ea 0x93405f803904ae 0x70c07a806b1bda 0x93401c82570bde) (w 0x1c448806b1bda 0x2fc02a88fd01ea 0x16ac3028158806f 0x15447e80071122)) (q (w 0x16d201bc037044a 0x16641c5806b8cb6 0x23f401b80bf0be6 0x274c0b4403780aa) (w 0x361c0cc85011686 0x135408f848101b2 0x36bc3e840558ad2 0x15a426b803d00aa)))))))) (q (q (q (q (q (q (q (w 0x1c4c782f71cb6 0x2fe01b811f135e 0x55207aca33006d 0x70e03a8159839a) (w 0x6860d0803d15dd 0x70c43a80a706e2 0x13545108229045a 0x70e07a8037023e)) (q (w 0x8a411681a1014d 0x55403d80751442 0x68607a8037023e 0x93601b80f30ad1) (w 0x5244d78dc50709 0xdc0d0811f0ad2 0x3b8c1c34149849a 0x26bc126814914a6))) (q (q (w 0x241a0a4c037023e 0x26bc35f84811b5e 0x24a0d0c037023e 0x47c0d084cb11ce) (w 0x146c05f80370652 0x26bc6d787ef0386 0xdc08f814909a2 0x2fc0768054817f)) (q (w 0x263a02ac03701ea 0x52426b8055007a 0xc2201bc037023e 0x1eaa02ac3030d66) (w 0x33ca05fc15f02b6 0x2e745c980f580a2 0x68604c88748293 0x172419487ed0061)))) (q (q (q (w 0x1b0404e8e3f0262 0x18d418c819901b2 0xf8c1f484dd05ee 0x5340a8808107ce) (w 0x4b400480ed0342 0x2064e3811b0132 0x213a0ccc0111611 0x46c17b89c71c9e)) (q (w 0x4c40ff87ee8343 0x54403884dd0652 0x4b416c802f029a 0x64c0d080810236) (w 0xca457e88428103 0xd3c0d0808101ee 0x291a040c11b05ee 0x1efc0a082f91cfa))) (q (q (w 0x46e2b78e6b05b2 0x64e0a08cc51199 0x29041ad85191d11 0x13845198a21053a) (w 0xf1c306848706ba 0x13c0e6814c8343 0x82c1198243014e 0x6341b141c385f2)) (q (w 0x1443dc8555030a 0x70c07e8bdd09d6 0x123c2dc84270b36 0x1354528890308de) (w 0x36c05288bd0342 0xe440f5860d148a 0x166c0708934814b 0x13ac02d84270b3a))))) (q (q (q (q (w 0x2f74716848f0b72 0x240c07e846f14a2 0x36c052856908b6 0x22f44078391148a) (w 0x1e5a052c1eb0c1a 0x70e45e83bb0f16 0x15041da8d9b0092 0x13c3648bdd1572)) (q (w 0x3f408f8e2d1206 0x23440f585b3090e 0x213c3068081014a 0x9c63a181d6849b) (w 0x13c716430382aa 0xd7450183030613 0xc0e427860d0102 0xc0c52388cd08b5))) (q (q (w 0xc240a9424d849a 0xc0e427860d05ae 0xbd2184c5b30091 0x1d0c05382331762) (w 0x25840ab434f8346 0x10042898495069e 0x366c18481c307f2 0x2ae471683b5009e)) (q (w 0xc0c07e811f1206 0x16cc243824d114e 0x29446881eb0c1a 0x17d20e1c081109e) (w 0x5342a080fd1d32 0xafc326834f16ce 0x22f43068ad50d92 0x8cc17c424d83d6)))) (q (q (q (w 0x64c1268c87028e 0x234426b890309be 0x64e027894a828f 0x93616b82710299) (w 0x1443ac862b17e1 0xaf403387610ebe 0x2f7471685490a82 0x246c0c9824d01fa)) (q (w 0x2b540a3859913f2 0x137c26b89030d92 0x7ac05288d10386 0x203c040812d06ba) (w 0x296427860d117a 0x166c3af891b00cd 0x51e2a48cd90eb2 0x25bc0a3828706c1))) (q (q (w 0x2b541208247057a 0xac445e880f025a 0x234426f84d71206 0x6820a3c1f50c1a) (w 0x240a0c9c14703ea 0x51c0c984d50236 0x51e260899a8237 0x125c1898527122d)) (q (w 0x15a414e80db06b6 0x51c4818a331442 0x321a0c9c35d0722 0x28cc5108933053a) (w 0x29c64381588343 0x35ea0acc2f1053a 0x7341fb8155076a 0x2ae20e1c0a7190e)))))) (q (q (q (q (q (w 0xb62126c3b519ae 0x1241f84271919a 0x8cc11787bf00e2 0x45c55c83b505ea) (w 0x9c2024c8a701fa 0x393c02482f3045e 0x240c0a3838b0386 0x229c0c988d10342)) (q (w 0x213c052811b0b66 0x1264278a770102 0x6ec5358e4d1465 0x1c616c80db0a36) (w 0x13c18c8e69047d 0xda40d1814d06c2 0x23343df82b1022e 0x213c03881eb03fe))) (q (q (w 0x1c602489111aee 0x116a052c4d50ad1 0x82c6f6411b822e 0x234430b81478482) (w 0x1efc158811b09be 0x35dc0f581ff119a 0xc7c33a8c268237 0xac434e82c3172e)) (q (w 0x173c189864b1106 0x149c289838b122e 0x180453384930842 0x64e23782d901b6) (w 0x25d4579830b1a0d 0x245a0d0c5a90462 0x347c1ad83130122 0x6840c989031466)))) (q (q (q (w 0xb643df80db0b52 0x35dc038811b0ade 0x2041ae80491222 0x7ac5254049909e) (w 0xb640ff89110c1a 0x944179407181ee 0x904488820b1aee 0x1a9c46840919d66)) (q (w 0x183430b86011222 0xc64048411b81ee 0x2460f582b1163a 0x254c29980390959) (w 0xac4537819389b6 0x1c408d8091122e 0x12447c80f705b2 0xf040de4049909e))) (q (q (w 0x19b4335801480e3 0x306427085348123 0x2444e081e1002a 0x5460c84e08237) (w 0x24408d86230e76 0x363c763847d0906 0x13417b845b0d86 0x7fc4838635022e)) (q (w 0x1bb416c82031aee 0x68612485068237 0xd1446c88e91559 0x8fe2668938845f) (w 0x9462d7844b0d85 0x16f212dc61f04b5 0x9c60438085059a 0x33ca143c4db1931))))) (q (q (q (q (w 0x12dc32e8051020e 0x1652083c3b712ca 0xa766538a8f0856 0x20320acc4df02b1) (w 0x11d45a442bd8b52 0x2dc41d384ac85e3 0xc2629984d90607 0xb6407b8a8113f5)) (q (w 0xc2e23c847d16be 0x2a7a18fc1eb166d 0x49e09381970142 0x1a6a1a7c4cd194d) (w 0x19ec38885b50792 0x2c0c11643658b32 0x62449e43a78416 0x8b423a822e87c7))) (q (q (w 0x70c6068156845f 0x11bc26f809b00ee 0xf9664388568387 0x25621f3c0351379) (w 0x376a1f4c6cb0c02 0x9412142d185a2 0x1b7c2fa401f803e 0x14fc32e40258dba)) (q (w 0x30dc2cc868687df 0x4f434d43f78b6a 0x4f632585c30b82 0x4f42d282350c45) (w 0xf4c1db89c30c42 0x19c42e7413d8716 0x14fc5ea43f9809a 0x190c0de4401992a)))) (q (q (q (w 0x4c63d081308857 0x248a12dc07b04b5 0x80c2f5444b81ee 0x12660118246892f) (w 0x1aa2280cd5b0e39 0x154e49382190646 0x281a2d5cdef1269 0xc941b345af99b2)) (q (w 0xc8c59041af835e 0x16f6318862e86cf 0x129a2e8c4d91661 0x33ea2edc479099a) (w 0x25aa310c6570c0a 0xbaa311c0f700ee 0x297216fcc5b05be 0x73c0ab462b836a))) (q (q (w 0x8ac54d462f89be 0x19ec10a84008c63 0x230417544018c26 0x117622e86a48e87) (w 0x94a3acc6e711b5 0xad4583475f8456 0x1ece330869a8ee7 0x19846348c970be9)) (q (w 0xce446947bf8ca2 0x1a7405a84550eba 0x1e7c3c787bf13be 0x6aa3dfc67b0772) (w 0x7f415e47cb8c6e 0x1fb615d89f28fc3 0x66a3f8cc47106d 0x1a7434d82bb0792))))))) (q (q (q (q (w 0x1c6c33d87110e8e 0x370441b47fb8cb6 0x2162407ca47135e 0x11e430c8599130a) (w 0x203c42981091122 0x4ec09a8cfd01fa 0x7644428989036a 0x76a407c6050cb6)) (q (w 0x30d44168b5114fe 0x1b145c08331059a 0x26143fd85b483b7 0x76c4298a1f0b32) (w 0x1c6c3a38c47106e 0x206432d8605101e 0x3dc07880f90fa2 0xc4c591870d01b6))) (q (q (w 0x21c66c844683b7 0x9ec212881904be 0xad459784dd04ea 0xc2c1c58837095a) (w 0x16ec32686b50b3a 0x1b244fc85b71842 0x1f9c1e38a9d1122 0x3584302865b110a)) (q (w 0xc2c58888368ff7 0x116461086050cb6 0x181432d87fb1112 0xc2c3f847fb9ac2) (w 0x196c6b087fb1842 0x2dbc41b47f18c0a 0xe2c60985b48ff7 0x214c32087fb0956)))) (w 0x76c32d86050fe2 0x1c3438a87e71646 0x3b7 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69825498636343),(2,14942159955973048942596),(3,106115154387097),(6,128657491853445),(7,418848510717370376),(8,128106527785063),(9,68916889244808478203207776),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(14,12645524643845),(15,468396903785209861),(16,468400752277372933),(18,1783494180170465346),(22,8560320674582800539781),(23,7379557909382296707220),(24,17181605972),(25,125358554259597),(26,16980599013),(27,100616656592982),(28,108312969625746),(30,13423403111),(31,57179973951495),(35,128108407095399),(36,9371770240545506443329),(37,14362927207),(38,15369789542),(40,1769972933713297474),(41,468396903650959365),(42,34088820228122),(44,1315884179167132391284371651652811664753033222),(47,3837359656632313913361),(50,9740061028098951421956),(51,9740205143287027277828),(52,9740205152083120300036),(53,57181383442500),(54,14610384314612012646466),(56,8781668110262699606118),(57,7119417956166879413181154668904514),(62,756693258285949060),(63,70125076996477583451422852),(64,824251101457096769),(65,900812294652559497),(71,57181517512751),(72,1139541013222342803),(73,17047036030),(74,1823983139865886726),(75,15772442726),(78,1071984269831225446),(79,1044959371652808806),(81,1017922378577862758),(82,968374535467466848),(83,11678236816),(85,138546988621889),(86,468396903785332753),(88,1062975417483559014),(95,262466260354309251631188934662),(96,9445732885817342435424),(98,7674714822310257369228),(103,9224371956933029175443),(105,8449433037409784758374),(107,117661972979867),(117,68916741670855888258506900),(122,311992929976338370547667189790),(127,382823562593116179),(131,1405107578398976210923414680222523375261073433),(135,10256632915856673923090),(136,688330328327437770552456183826),(137,10256777044239291965458),(138,959351393294139539),(141,9408979014203959615636),(145,118210252169375),(146,819742003801809045),(147,5071181821535845118348337049952402),(148,963870386419859607),(149,963870386419851410),(152,125358553686081),(153,973056536625236998775969464324),(158,42373909298937438680970445052623585353),(161,69825901084710),(162,572004985391734809),(163,55314001613142162915270692),(164,2555846082366163909011790016790548),(165,7859182254250924245088),(172,60755569916121824711876704),(174,262466260354309245034119086084),(176,10404346509174138716187),(177,8560320691627378376857),(182,46734747377691),(184,1071984269830963302),(186,129757943210147),(189,46734411776020),(192,11879645343),(195,572022027821924383),(199,837769594772398143),(201,76472417146783704796004448),(202,138551418126394),(203,117658147291287),(204,567044850123832692000477446247),(205,29017319088586640263872516),(208,9224389972431117967570),(210,30238650343444),(213,1071984267951915110),(214,436879402505281556),(215,436884901674221599),(222,1071980969417031782),(223,436871705521209361),(224,68725986893865),(225,4077160518904772308452596349853781),(227,88521357598816),(228,77379222417164391754752096),(230,88520954880096),(231,106113677860960),(232,106113677795424),(234,8389435451),(235,864779649745551457),(237,77682818922113502032855104),(238,56628808589347),(240,9445881513402413916262),(242,9224376457233652048035),(243,53332018855961),(247,486445941138989091),(258,8389435489),(260,125355601207443),(262,19607877717934596599143690807701348358),(269,10846928735012546469922),(270,10847144907794660253730),(271,968384431072108646),(272,10847144912193109418018),(275,92919941062758),(277,96218610196582),(278,100616656707686),(279,7416460417374965014630),(280,100616522457190),(281,100617059360870),(282,100067035119783),(283,783718705347731559),(284,819750800968704103),(285,819750800901554279),(287,9224362946984592326752),(292,15168397467),(293,887302046197424274),(294,7342628391335595008085),(296,1058461372294398115),(300,8560149530649933652113),(301,8449514106052442095769),(302,559598469729806676310685605943),(307,10994606276991259099170),(312,38385830022237822138818566),(313,90067113599800497121017868),(322,572022027821924399),(323,7859182254251058561120),(326,1031441426145919072),(329,139105065934913),(332,139646433468471),(333,16040419431),(334,5192861425691631802571328761102432),(341,1134996176808091772),(343,4362526767),(350,8449568162991865888931),(353,532497),(355,824254399589310608),(359,14499438109751106387972),(360,531454995149791251),(362,119311307415716),(367,35666780058360824750874646),(368,35667149065308140458106903),(370,34088551759894),(374,1031445275377049801),(376,968384432145981542),(381,959377233830813849),(382,130299510718512),(385,8117540287063193305236),(388,9335011878529454473312),(389,1126017018992451753),(399,752191854459822088),(404,8523522113),(405,53332622876703),(413,158475367750253137817556353030),(415,311979932621640291905047756806),(417,7121267463553746649191),(422,37782769082997807058911238),(423,990910129817288800),(431,35738087776288),(434,4685959440663499808841),(435,4353931536691911606319),(440,7416352313939464470624),(444,89070240825411),(449,108312768168068),(450,109412279795844),(451,116009349562500),(452,124805442584708),(461,11953868503918762827780),(462,11953940561512800755716),(464,12752183335),(465,837769594772398121),(467,55314591999032214910992485),(471,954875284611965060),(472,1026932878649892996),(473,572016533485404219),(476,179226167279687),(477,179227241021511),(478,179227241136199),(479,118210990497894),(480,14362935495),(481,131407344418919),(482,128108474212454),(487,101553753776736122238918703),(491,360328107062009881),(494,4612154429076880621574),(497,2576170575885452174036676913528838),(498,64987179219658349439336601),(499,139103590563942),(500,495452590436704297),(501,15168430299),(503,1004359347591594057),(506,35667149065325185036099657),(507,906210194015879852349821845550),(508,76170960743384612085203046),(509,69822679736361),(510,90714608574489),(511,9335106463470297022591),(512,7969961783588311982121),(513,55313042251845944516206662),(514,8449599696438547783828),(515,112710814679172),(518,40134926172185),(519,486444291670220836),(520,120407396073604),(521,129203489095812),(523,8634067138275356352716),(530,468429891751510052),(533,8670987637022403117158),(536,855784541493993508),(538,262470491963644306756775067654),(542,8389361741),(543,77380661434350473490112608),(544,109962437926952),(545,1031430429822230630),(546,138552692973652),(547,160630226750391141527820944769468277506052),(548,6510313489),(549,959377232891216025),(550,495453136836763657),(555,1139539913710534820),(557,972878135094853780),(558,486445939259998225),(560,12396644407632368042000),(561,114912724066400),(562,69825968513071),(563,114912723607648),(564,114912455172192),(565,114912656949392),(570,128106594902118),(578,981902380739747986),(580,140754468954238),(581,2150192940044019953062291205275654),(586,3837377681477190623237),(587,1031441426146467942),(588,3837233542096906125317),(605,9408807860375689306208),(606,67405547480326508163293320),(608,1343509),(611,574473397164594660909236666464),(614,119311441764448),(617,119311441666144),(618,119311441272928),(620,119311307448416),(621,119311307055200),(623,119310501748832),(624,977398781112287329),(625,8560262140434176327816),(627,9445872513899808071776),(632,1071980962973802535),(633,59380540940329),(634,50033483800596),(635,752157768458772502),(638,8449509606301105283174),(640,653663775470538107444107870224),(641,21762362033678585266511876),(642,163424709612943488351884935172),(646,1837537375631974466),(647,69825498669088),(661,121510733455456),(662,139103053766752),(663,972894630923542681),(664,121510330736736),(665,139103053717600),(666,139103053652064),(667,1783450743219552262),(668,995415378645057633),(669,1135028616763637857),(679,8032096675049588280127517135863814),(681,468430990457888815),(682,12913288357932669026334),(683,12913288357382577635358),(684,140202699612256),(685,140202699579488),(686,6751976745474338398233),(687,140202699120736),(688,68726255427657),(689,8560320698771720806533),(690,1004422578033639521),(691,1144036915529629793),(692,972895729294188692),(693,1144036915530088606),(694,141304291885153),(695,11007107219),(696,990910129816936596),(702,122610379333728),(703,141302211256416),(704,122610378874976),(705,122610110439520),(706,122609573568608),(707,121510061940832),(708,141302076547168),(709,9445732885817342951520),(710,8191345279406278180960),(711,9445732885817342558304),(712,9445732885816805687392),(713,990909029500002437),(714,9445723876418527690848),(721,14499618279578013556770),(722,128108473950310),(725,160630559239939200016427400420168933883908),(726,140203773485158),(727,1182078346846480990967247469579196805022875654),(728,2854839792710243544364028197577062982125527176),(734,531485786106380338),(735,75566460940097947514347730),(744,1031444725486919776),(745,131407344443495),(747,531476438915145747),(749,990910129816895584),(752,131407277252710),(753,128106460668006),(754,140203772993638),(755,7969961829224621981798),(756,1031442525658071142),(757,1031441426146426982),(758,1062975417483550822),(762,1783483732595408962),(763,495452590638030889),(769,3800358072196287201305),(771,55531847360577),(775,3726656680789190975524),(780,137453047668838),(781,824215911312728089),(782,70126146614864692816453680),(784,8389435460),(785,65289853477495015354867857),(786,1071984266945257574),(789,53332488560665),(790,8389435484),(791,7416460396481895006304),(792,70125113921495876399997030),(794,824251101054394471),(800,454909745544110086),(802,837769594772832323),(803,866596112242180292797012377630),(806,58830852235300),(807,1024107),(810,1837537374759501890),(814,463922444504809545),(817,68726255485005),(828,968391030155190420),(832,53332153114644),(833,247617327481424532671255748614),(834,574464024742419781414476505113),(835,13503584176538450182190),(836,1062975419631042662),(838,125908376952985),(839,7969961824275611672678),(840,139654017663150),(841,139650929770620),(842,69827377504311),(848,16040419495),(851,8449568162990792015974),(852,54429986775078),(853,141574580437442747645184675799298725691396),(860,1062977070777532518),(893,9261296970277639069883),(895,4706034071859358017216322455412756),(900,4612172464368527310884),(903,66498890031611233592049800),(904,69825901404230),(910,26391030841352),(915,69826371108926),(916,531476438915391510),(917,106114550341785),(919,532374064255379672199552548884),(925,141304359002208),(927,141304358510688),(928,141304224292960),(929,19607451713049867542484281890147794948),(931,141304291393633),(932,831924723608161148930202214420),(933,14351864145614343290884),(934,1751958535203815490),(935,14499438098204019703812),(936,4362559543),(937,819752450168995943),(938,160627567726412864958653021312499385942020),(939,262472306053458114634186244126),(940,8560307133542851633207),(941,15089733908562725355524),(942,1841997538375368710),(943,6494042136800291520614),(945,3252489),(946,3350793),(947,1765436344710070278),(948,1805968741356404742),(949,3837386685926659637270),(950,1837526928123854914),(951,567509084023480361),(952,160631556181250641397687499302824799502342),(953,57181383295017),(955,3252503),(958,3252519),(960,10884146518071693852718),(961,3219755),(964,2150158272886626212480041504374800),(965,118780799154817694094082084),(967,3252551),(968,3252549),(969,2190757759251249506933890869272582),(972,30830265051100523125858338),(973,3285319),(974,269901457261869360499969277956),(976,532505),(977,8191322758109136601190),(978,1360506088001651258648036183776827110831734788),(979,57177356312581),(980,10884011393588184809488),(981,262470491963644309505084358662),(982,139654889742462),(985,60480119504973),(987,756693807639068712),(991,1416257950665934526021717476067463433732603910),(992,1026909785281298532),(994,824246703007883400),(995,2150187987981889525463080228667396),(997,8744815164407397269606),(998,3984951630217771237382),(1000,864780198695960640),(1001,1053962173263822902),(1002,16617074130405028361817667588107321348),(1004,869295343665283174),(1006,574472487223247164059731812434),(1008,1031441426146468003),(1010,69218936178212807294337126),(1012,454910296508088326),(1013,8781695138458540515430),(1014,59380608016401),(1015,954852191243370580),(1017,20771155055678128895442060686624292870),(1018,69218382631766610765037670),(1020,1134996176338190460),(1022,8449369985366539518054),(1023,4612217497064990793783),(1024,423386199433338905),(1026,8117526748223207784580),(1027,8560320671284265689221),(1028,1024085),(1030,8449626716386238996644),(1032,125905155538984),(1038,1053962173800874068),(1040,2393487760056462351299445629517828),(1041,117660697198678),(1044,11342733460),(1046,69825297080375),(1055,14610105065593773359110),(1056,21103685190843581805949672556085886982),(1059,1031448572972048517),(1061,68726456713257),(1068,17282053276049279475056317852958195716),(1069,76473192148753622219956320),(1072,8338752573518021681254),(1074,172883050699532324084148913799870445387782),(1079,837758600931737658),(1081,633890287293379403890761605216),(1085,68726255321154),(1087,8560194570494699405465),(1091,141568431885727010705488292658911910182918),(1093,17614238565688349123615164721960976390),(1094,855784545856987280),(1097,1148520721598849171),(1099,463918595274227734),(1103,4501537034272000925731),(1104,2150175605558333572413412574887942),(1105,4501537037571811065906),(1109,1067470223769706644),(1110,468396903785242641),(1111,9445872513899808006240),(1113,9224403481030506987717),(1114,314472437127524885714128355334),(1115,50583374045189),(1117,8781618563517892575334),(1119,116560715817044),(1120,163424709428498568361369796612),(1121,140200551833744),(1124,8449631219985866236036),(1130,12819243169),(1131,309512213456488770397886726150),(1134,115706971999730732094931335204995917201412),(1135,77379443782593027605930080),(1136,968380035039043728),(1140,106114751733918),(1141,163424709797464981081071755273),(1142,1783461189653897222),(1144,17614238565688953697295518918458474502),(1146,35667149065317487514796054),(1149,824242854313861161),(1151,792726454291169289),(1154,15089873537195483340806),(1155,137449826304132),(1156,572024229798043703),(1157,30529029805961730265759748),(1158,125905424031891),(1161,94019519832167),(1162,120960709206169),(1164,532542),(1166,8449599696438547857609),(1167,53332421566496),(1168,6510190624),(1169,7859218291844841676948),(1170,1031432078150107238),(1171,468430992672481327),(1172,4353823461296977666073),(1173,391858252256043033),(1174,4058752127206357917737),(1175,1318977),(1176,8389492795),(1177,76774722550804788385218678),(1178,262470491963644302907209203716),(1179,864796144299327633),(1180,9224362947534483267686),(1181,14647012050793696116740),(1182,314473947251642101741538902022),(1183,4353854987594686259231),(1184,137454121869459),(1185,53330676531225),(1186,8560320664682497744916),(1187,4058752127205888016406),(1188,37781736065329678183112710),(1190,9335106465120168443968),(1191,824228557710090313),(1193,1139527813981954144),(1194,15905824890),(1195,999917878962200774),(1196,35667370430758769427669033),(1198,1004372544080232558),(1199,1031448573240443021),(1201,4362412057),(1203,631424986016823653483358371992),(1204,1071982616738316390),(1206,9445732883617581105248),(1208,972895731307823254),(1209,963870936511217766),(1210,104465886896230),(1211,2535541388027715310468410349305862),(1212,8781668110260619231334),(1213,359033743667864827568477904900),(1214,1031434826929193113),(1215,959377231817392264),(1216,10779734354274032176319467837779868041422905065476),(1217,990910679573102745),(1218,3984965150914137309189),(1219,1139528917520162912),(1220,1157564200911634496),(1222,69218825497741217204322388),(1223,100616656568422),(1224,34636696854536),(1225,11274821639),(1226,864784048261840960),(1227,117108324352147),(1228,53332018757652),(1229,47834460618772),(1230,7933005282983690838118),(1231,574473094970082794893887996036),(1232,990912329042010260),(1234,101553827599752209413570576),(1235,70125667436400930001584260),(1236,1044943977483362406),(1237,125909316288644),(1238,60480119677008),(1239,100616656674966),(1240,8560320698775009566884),(1241,794689),(1242,55531042054185),(1243,972894630654935187),(1244,8389607525),(1245,8523849829),(1246,137454323122278),(1247,1130524467246309524),(1250,1153060609606656197),(1252,77380587633793002098991124),(1253,436896996301938708),(1254,1022438076189417620),(1255,842273747377504358),(1259,138001259675772),(1260,9371810715761507786807),(1261,7423673908471319598763024400646190),(1262,15369314452),(1264,1062975420436652134),(1265,999917878961684563),(1266,69822948237334),(1268,571991241496346666),(1269,2109620689871344523598971118075908),(1270,572013781887410217),(1271,8523849836),(1272,17282012708762353449240757578055598084),(1274,486445940870750225),(1275,212945636025510547506212257796),(1276,59380540940324),(1277,137453248987285),(1278,8560248627436069265541),(1279,8449581680390569140357),(1280,8707921674611717644457),(1282,69823350890544),(1284,8560320698775009304709),(1285,14362271847),(1286,1139531116543770772),(1287,8449599696438547857613),(1288,1031434826929193093),(1289,9445602264932320223377),(1290,56631627276329),(1291,743162665241477221),(1292,64874877435911),(1293,1024059),(1294,463904850171019305),(1296,118209782268057),(1297,436889300727308313),(1298,8449563641799851057254),(1299,554002134774620196),(1300,8560320698774203957381),(1301,328785314464317460),(1302,531457195314110505),(1303,104465886945443),(1304,7416352317238737576038),(1305,118210252169369),(1307,139103993217126),(1308,328785314934104084),(1309,436889298781020180),(1310,12282282047),(1311,532512),(1313,454911396825079828),(1314,3837377677627759034388),(1315,100616253915238),(1316,81919790981202),(1318,617050326775963684),(1319,21103888029793991583204930840321720326),(1320,486444290798067748),(1322,486445391383535689),(1323,118209782268051),(1324,4362584089),(1325,119859586744475),(1326,53332488560672),(1327,463906499706937385),(1328,436895897998401561),(1329,70126036357782601903415398),(1330,35738087776304),(1331,50583374045204),(1332,4362412064),(1334,6913040420),(1335,6510092336),(1336,104465886945382),(1337,128655344148651),(1338,139654956515454),(1339,6510092329),(1340,16980598910),(1341,463910896545349657),(1342,463926292795432998),(1343,391847256133091353),(1344,963870936913961112),(1345,64987511328592472253734944),(1346,19607451722954899014019324377672318980),(1347,468427692459982856),(1348,262470491963644311155090112518),(1349,67626139820052),(1350,68725986992148),(1351,68916889258322026468835528),(1352,1031433178601300070),(1353,255044967753976259272541282310),(1354,69822948237350),(1356,887268507200036900),(1360,391843405828882440),(1361,8389607521),(1362,8389402683),(1364,1067478471247413351),(1365,105565599539264),(1367,16040419490),(1368,65289927304967419196825655),(1369,8523849820),(1370,1022438076189417574),(1371,1580821749363736642),(1372,531472590490353686),(1373,67626139820100),(1374,68725651447876),(1375,8560307181928007909478),(1376,109958075785283),(1377,1139548708729856096),(1378,137454323122339),(1379,131407545745511),(1380,995415928669397190),(1382,999917878961709203),(1383,50583374045252),(1384,973066512181728217532037382148),(1385,1139510769806221375),(1387,257513593502785002412288671748),(1388,8412580081106236006464),(1389,9224444023324234522794),(1390,207996898847158481117142654980),(1391,8412580088806843932736),(1392,562986241667555334),(1393,7969714099905612546069),(1394,69826370822199),(1395,2576128491667288936085706539925510),(1396,729666712316706881),(1397,69827377856604),(1398,7416352313939464454240),(1400,104465886994601),(1401,1031417784297619619),(1402,563017030879158357),(1403,999917329072070758),(1404,139101106339898),(1405,4353823444802960932889),(1407,589328677783647228240642326630),(1408,8389304340),(1410,69825901404198),(1412,70126147164364328548991108),(1413,59380607877185),(1414,468404600568045576),(1415,1463728159052103746),(1417,262470492258837264976979705860),(1418,7084306369178335739929),(1419,117111747002517),(1420,46734143463429),(1421,1053962173263855674),(1422,4362584105),(1423,130299107868720),(1425,16979066938),(1426,468416697343705096),(1427,55531042054180),(1428,1053962173263904832),(1429,50583239335955),(1430,468396903650959368),(1431,59376379658257),(1433,436871705521192977),(1434,2576128492272046993798200480104454),(1436,4381478376976368543579691958067250),(1437,3763460089245669244944),(1438,69827176489022),(1439,572024229395619902),(1440,53332622934033),(1442,1139531116745236628),(1443,8412688192243150422169),(1446,8389492833),(1447,68726725288021),(1448,69825901084731),(1449,77379443782593024921575520),(1450,8117540287063797284996),(1452,53332018872345),(1453,963857191877664917),(1454,963870936712544405),(1456,6751976731729973157896),(1457,486445941139456041),(1458,4161200135),(1460,65289927142860925175013524),(1461,972894628239057046),(1462,53332153114649),(1463,117112149713044),(1464,990910679573217442),(1465,572022027821768727),(1466,53332421550100),(1467,69827176489054),(1468,8389492821),(1469,1053962173263708200),(1470,1031443076219478185),(1471,7933005281335362920585),(1472,69826907693103),(1473,468400752277348360),(1474,572022030372134943),(1475,9297983254902872915992),(1476,65289927264471310797054048),(1477,572024230804463647),(1478,69827377815614),(1479,25692736069540179337207812),(1480,572010485097603098),(1482,4686004451915929427988),(1483,35738087710761),(1484,5704802324),(1485,105784551419031454325391380),(1486,46734747738132),(1487,60480388137001),(1488,57177356419080),(1489,6571758233337262296218131197403161),(1490,7121204404911619604625),(1491,6778331174),(1492,60480119676976),(1493,9445881521097653338208),(1494,117112149655684),(1495,58830852235305),(1497,69219342060636069860417682),(1498,12282150975),(1499,14647165196274395291652),(1500,14905536726140376105006),(1501,46734680629268),(1502,257522660704736076456588943383),(1503,571989591960371222),(1505,2147688455),(1506,1053962173867958469),(1507,69823350923305),(1508,18444864046566870888793636277804122116),(1509,6510092350),(1510,139098421985304),(1511,7969952822025300287635),(1512,743134073912107033),(1514,67103352950386161659338793),(1515,95668317397088),(1516,855784540823281749),(1517,125908242702482),(1518,51682885672982),(1519,22541666254865),(1520,116561185570900),(1521,490949539156009030),(1522,1148536116775272544),(1524,1135035763589218428),(1525,2190757757739575665019350268755984),(1527,4353697344013394501654),(1529,563005484932866084),(1530,959382182840967301),(1531,463922444504834121),(1532,1062975419295498403),(1533,807172572763133262769930436646),(1534,468404601037856803),(1535,106114550341728),(1536,137454658732236),(1537,58830785101883),(1538,8523358267),(1540,6510092313),(1541,8154447287659701805158),(1543,1024122),(1544,531481385576554537),(1546,100063477383175),(1547,6174711875),(1548,1139536613565079654),(1549,68727664713805),(1550,572024230805069886),(1551,3837251568591855493145),(1552,9224317852157131661348),(1553,55530236354565),(1556,68725584339012),(1557,76170222666413744814088265),(1558,3837377677625947004933),(1560,77379369995594190497701984),(1562,531457195313979417),(1564,148635831811342344),(1565,9445881521095505600608),(1566,499956736397221924),(1567,53332488216599),(1569,8523849813),(1570,972894628843036818),(1571,55531780341801),(1572,572013781484757033),(1575,3984965149814021595204),(1577,15053106167432769806402),(1579,9335110973116701286563),(1580,77379369959587935748825184),(1581,391847256132993049),(1583,121501874036756),(1584,22542136057861),(1585,69827176546398),(1586,100066363891861),(1587,547234787291443061017828130841),(1588,38387305919409498479984711),(1590,495452589698654230),(1593,215510050996295),(1594,212947450041573385342862540804),(1595,2109625640120602663034315274764292),(1596,1153061709118038183),(1597,7933059333877948137574),(1599,75565907362117205731033234),(1600,1135009372893569078),(1601,7859258841836089974932),(1603,905319193217540233),(1604,9445872513900009578716),(1606,959368986084155450),(1608,495449290224042025),(1610,572014334193680422),(1611,572022031244836955),(1613,141304157175935),(1616,8191327264457341788313),(1620,534838459649448147600464486438),(1621,531476438915391558),(1622,534854781217969167059612000392),(1624,2760969),(1626,53332622778400),(1628,887268507200053349),(1630,14295531673),(1631,68726725304412),(1632,990910679573217301),(1635,10256772556582583205911),(1637,1044928033423794309),(1638,314470320990737138909272211462),(1639,990909030103941189),(1641,21103887980272460892195515005181083654),(1647,1024091),(1648,8389402715),(1649,1031449121452834983),(1650,454903697760395289),(1651,9297978736455878959163),(1653,3800421139085892444185),(1654,391851654649405465),(1656,3800421132487614578713),(1658,1153027620231053345),(1659,139098421936152),(1660,53332622319625),(1662,59380607361033),(1664,119687235224564391571881990),(1665,972864940955304072),(1668,207996898847158477818741964804),(1669,3837377677628094578708),(1670,69825498669136),(1671,968391031162069145),(1673,4686004476659773489190),(1674,1139494277131804696),(1676,486445941139071012),(1677,3984965149813551693844),(1679,1017918530891579555),(1680,999917878961954963),(1681,1135000025904070780),(1684,8523849825),(1689,8560194579840548241553),(1690,69827377766485),(1693,69825901404225),(1695,1053968221517553861),(1697,69825901060151),(1700,116561118134321),(1703,1067478470241067140),(1705,15369142405),(1707,1040509),(1712,1212453),(1714,68725986893849),(1716,564565947767651419570452988041),(1717,534854480019477860843445330018),(1718,14832083052),(1721,9224353939235515195555),(1723,15369183365),(1727,954875284611965077),(1728,12282282143),(1729,391843407506751510),(1732,454916894383218713),(1733,138554506059980),(1734,572013784035156041),(1735,137454121836691),(1737,60480119676975),(1740,959355791273533464),(1742,534854781218009700555769921681),(1743,15905824860),(1744,3800421132487614603289),(1746,8449581680390569533588),(1748,900812295256481924),(1749,65289890285392777876488328),(1750,11342610565),(1751,11342651525),(1754,8449599696438547390597),(1756,1067482317055287450),(1758,328785314934104086),(1760,6913040425),(1761,16845348956),(1764,486444290798067732),(1765,116004651442196),(1768,14462679743887837822992),(1770,531454995149824019),(1771,139100435202102),(1775,3984965149813551734820),(1778,463904850170945558),(1779,531485236149411907),(1780,12818325552),(1781,53330676506679),(1782,100616455266451),(1783,531483586881970246),(1784,55531042127949),(1788,53332622934041),(1789,69823350890537),(1791,572010485164728345),(1792,57177356419108),(1795,68726725189657),(1797,60480119676993),(1798,119988433544692036161126406),(1799,8389492813),(1800,1024077),(1803,137454121836757),(1805,64877494984711),(1808,77077470627152845222854804),(1809,13540207406371123019780),(1810,20937592543552548705730212672303054852),(1812,8560320698774472695972),(1817,7969961801734012739720),(1818,391847256401567769),(1821,57177826205703),(1822,15052975561944064507934),(1825,83019436843093),(1826,3800358068347996520473),(1827,59380608049219),(1828,237708971094869580593655521284),(1831,12818325545),(1833,963870936712544293),(1834,69825498406943),(1837,864780199165861952),(1839,7010600518151406305304),(1841,69823149596707),(1845,11007107205),(1848,139102448681018),(1849,8389304397),(1850,1024092),(1852,51682885673030),(1853,68726859563056),(1855,436895895246815252),(1856,50583642480660),(1858,116004986986521),(1859,531485236082262054),(1864,7084410014100092207265),(1866,4219238909304400189904226616508552),(1870,138554371817693),(1871,9298122851643283415063),(1873,463924643527991334),(1875,104465886912675),(1877,963858841145106578),(1879,125356808839260),(1880,68726456885284),(1882,8389435433),(1884,35738087776297),(1885,9297996782744185085993),(1886,138550948724776),(1887,1026926279431553061),(1890,15906668763),(1892,436896998315450393),(1893,1024097),(1896,4353868498392762802198),(1898,4353823461296977666067),(1901,4462669919950349396550621735452835),(1904,1148536115432972441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ac2b889671165 0x1fc64ee88368ae3 0x22441db804d1c41 0x11641e983b50ae2) (w 0xe94444838b0e8e 0x29fc44843d38956 0x136c26683311032 0x184c25383d31312)) (q (w 0x9721e9c2cd05b6 0x116409e425d8dce 0xf0412e889b1312 0xe941d684131112) (w 0x2f6c2e788911a7e 0x1b0423c847d08f6 0x184c16d86cb07a6 0x10ac579413d8fe2))) (q (q (w 0x104c1e080110462 0x173c69f83a5075a 0x11f423d8bdb0b96 0x1b0c1e9c6c108f2) (w 0x2c9449a442b847a 0x18c0f981ed1806 0x18d42748819162a 0x1341c488b3018e)) (q (w 0x222421585970b52 0x12ac1c583a5075a 0x184c09e885307a6 0x22143f387f1047a) (w 0x128424e85be827b 0xb5c3e8817517f2 0x2c8c09e80f101f2 0x2254389870d0e2a)))) (q (q (q (w 0x128c16c413d83b6 0x54a0edc0350e32 0x22421c4c1511b52 0xe2407e81191b06) (w 0x206208cc837042a 0x20dc44481190c06 0x80c0ff8413059a 0x4660f583ad1646)) (q (w 0x226c0018e171121 0x76c08c81e183c2 0x169c273849f0946 0x46601a8719129a) (w 0x1724101801103c1 0x25342d381190b9e 0x46601a84e70e32 0x1b0a0edc47b0d85))) (q (q (w 0x11ec01a84ab0b82 0x786335866d1652 0x3c407c8ac50fa1 0x2ca423d81e1006a) (w 0x78638b866b0cda 0x121c209c13d0e31 0x127e10a8e008857 0x280422b883703d6)) (q (w 0xd42fc842b129a 0x10ae0f089e1074a 0x10ac0f087150231 0x78401a84870826) (w 0x11c4289848e8233 0xc1c731815c83c3 0x133455844138dce 0xe4460b848a8857))))) (q (q (q (q (w 0x115e33386530c16 0x123c23984711269 0x128627585788917 0x15ca274c543192d) (w 0x15ea276c4ef09da 0x375c43344a18942 0x2094266882689df 0x16fe26689568ae3)) (q (w 0x170649d810d0a6d 0x1ae305859900d5 0x1aaa215c4790855 0x194e2cc8391072e) (w 0x2abc134829702e1 0xa5e3c7853684d3 0x42410b821900b1 0xedc02f86d319e2))) (q (q (w 0x251c2d0850480b3 0x17e10a86d512b2 0x85e06f85231215 0x86627e822d0fe9) (w 0x13f62d0820f1a25 0x1684107879b17f5 0x44e08989f70ef2 0x27a2107c3db0b15)) (q (w 0x10f21edc2cd0662 0xabc4bb843d8a3a 0x383c3b6451d99c2 0x193c3ae8cdf0caa) (w 0x24fa32ac361056e 0x1cfc1bb46d58a92 0x167c6014715839e 0x1e3e49087aa8e8f)))) (q (q (q (w 0x22823cdc7a1104d 0x193c28686df18a6 0x1fc63d0882a8a1b 0x5c00680150709) (w 0x185630a881e870b 0x1fd626a8479168d 0x167c59a8c691821 0x11542a3854b0ee2)) (q (w 0x17f433d845908be 0x14436a8c728a97 0x1ac4371893d0bb2 0x1c9c39082130d5e) (w 0x1154274854b192a 0x17f433d845908be 0x1a94141869a88ab 0x13a66ab882e8507))) (q (q (w 0x2eb41e087fd0579 0x205a15ec47908fa 0x24722a5c3130ea2 0x345427445d989b2) (w 0x81c1e28a2889d3 0x1c861018e288bfb 0x2062117c22f14e1 0x1d04418877189d2)) (q (w 0xb3435d47fb8e76 0x203e2748bcc8ffb 0x20ee18a89191031 0xc2c4ee8ac51b31) (w 0xd3c5408d9890af 0x215c33789c51156 0x139c18586c30c72 0x1fec40784890a66)))))) (q (q (q (q (q (w 0x20ee18c883a90af 0x152e18a854b1031 0x20544138bd91049 0x204c623882a90eb) (w 0x21d42438857087e 0x2eac39a85590a7e 0x203c24488311076 0x12263fd854b102a)) (q (w 0x2dda2a5cbcd1366 0x2ea23fdc5470dce 0x82c051480f856a 0x1efa051ca950e46) (w 0x16643688711124e 0x1efe3258b9e8e23 0xfa429086af0e0d 0x32fa40ac315105e))) (q (q (w 0x1d6c3ca839d0846 0x1244247801f05a2 0x1b2c35a87d71036 0x2a240104423878e) (w 0x1e5c1dc810b126a 0x108c288852300a2 0xbac3eb881b078e 0x1eaa211c6cb0d6e)) (q (w 0xf2c12282810566 0x1dd408880c90926 0x624288852300a2 0x180450e821505d6) (w 0x1d52064c3b70d96 0x324248801f05a2 0x1b2c3008215076e 0x324211881e8193)))) (q (q (q (w 0x168435a87d71036 0x85417581890b3e 0x1b2c30086b7143a 0x11843ae87b48193) (w 0x107405a82810223 0x197c65f869b0d3a 0x20c2168c7d7078e 0x15c45f28bd512ba)) (q (w 0xb4440f83b7104e 0xed440a80c9104a 0x287417585df0312 0x17dc1f486b70d5e) (w 0x18043658315105e 0x109c4a440c9842a 0x1abc19187070e0a 0x206c30083e9125a))) (q (q (w 0xb4606488190fae 0xb444178a5f19ed 0x31d2064c0c91032 0xad4168ce450042) (w 0x1b2c6ea82eb0212 0x200c45882150c02 0x1b2c2ef85a10d6e 0x28541f482150c02)) (q (w 0x1d7400f8b32883b 0x108e3cb879f0e9e 0x2fa220ec41d0191 0x144c3c444278a62) (w 0x3945ef8491173a 0x148e10a8a7a8a23 0x2f94266840111a1 0x21e2200c03d118e))))) (q (q (q (q (w 0x27b462488910622 0x240c39d843e8623 0x10042e882ed0622 0xa5a188c5330a46) (w 0xb441dc8105055a 0x177c4a385a1008a 0x1b2c6ea8de707d2 0x1163008215115a)) (q (w 0x7ac584801b00bd 0x180c2cb8011055a 0x379c1f483c71c8a 0x8f43658311008a) (w 0x32410a88ad083a 0x2ef44a342978c02 0x18040648215008a 0xc214bc2971172))) (q (q (w 0x145438143118e76 0xf6422986990f56 0x180c156805f0052 0x1abc2cf80631c8a) (w 0x22b40228041020a 0x1b2c4a38de707d2 0x32414b82150c02 0x180408489468053)) (q (w 0x2ef41dc4045842a 0x168416882810846 0x177c4968041020a 0x37544a38de707d2) (w 0xa410a86010d96 0xf2014c0c9008a 0x134423c89711b4a 0x17e189887c808b)))) (q (q (q (w 0x17dc18a88950636 0x243a064c601125a 0x1abc2fb80c91546 0x7ac05640c987d2) (w 0xe2c3a785cf0ece 0x28b400fc0e1003e 0x2c8c28d8491091e 0x1b2c08c87bf111e)) (q (w 0x1043658de7062a 0x24b410a89470312 0x168435a85970c02 0x1efa14bc0c907d2) (w 0x7c24742d18c02 0x2e8200fc51b0922 0x2a4c467897f009e 0x23dc07b80451202))) (q (q (w 0x220451682d1003e 0xa414b8899061e 0x3f402086cb1bce 0x24b410a89470312) (w 0x168435a85970c02 0x1abc60780c907d2 0x1d94280401f87d2 0x1a8c1dc845f0f3e)) (q (w 0x191c2bc40459922 0x4b415880448193 0x85436585df0052 0x14da022c601003e) (w 0x84122893b19f2 0x11408584b1057e 0x6242d0801f0646 0xfa42ef892d0082))))))) (q (q (q (q (q (q (w 0x180436589471bce 0x2f6c254401f842a 0x2322020c0f705b2 0x1132022c6c117ea) (w 0x32c44d242978582 0xa5c35183cd0a02 0x180436582b50bbe 0x7c014812d042a)) (q (w 0x7e10a86011742 0xa60aa80cd02ad 0x2daa168c31b13b1 0x1cfc01881cf09b6) (w 0x226408c8ade8637 0x8f416d831b111e 0x262439f88988637 0x137c1518ca8879b))) (q (q (w 0x24045fb88cf0e2a 0x14fc30081cf062a 0x1b2c17580fd0636 0x286c1e687370ab6) (w 0x19cc52f8215152a 0xb3450e8319003e 0x13c571817a87d3 0x5ee1208245086a)) (q (w 0x68c044852502f1 0xad4120817b086a 0x137c35d86eb0602 0x16f473c88890baa) (w 0x2244085846f17ee 0xc6c2ad83e9110a 0x18041e687370a7e 0x2a5452f801f0ce6)))) (q (q (q (w 0x287418c82db182a 0x85416682eb01fa 0xb420bcca1b0d96 0x85454a81790d26) (w 0x5e650d82cd143a 0x22420bdce9f105d 0x4241e686ed1756 0xc6440c82d11132)) (q (w 0x156c18a817a8603 0xbac54a83cd0e6e 0xc0434986cb059a 0x7c3398a1b02f2) (w 0x8541758a9514be 0xb3450e83190d96 0x1eac22c84a082f3 0x19d445689211302))) (q (q (w 0x6d463081b5042a 0xc5441788b902f7 0x8541758a2d003e 0x287419782db182a) (w 0x18040bc8aa5059a 0x22140bd43018d96 0x7c30083011032 0x8541758a2d14be)) (q (w 0xcbc36582db182a 0x5ee0bc82cd143a 0xc061be83810bb9 0x2d0218dc315105d) (w 0x1ddc3b487bb0aae 0x2dd42488cc70ef2 0x358424f43cd94ce 0x2a9447b80f707d3))))) (q (q (q (q (w 0x46475f44018c02 0x180411e82b50482 0x297c18a888f042a 0x10060bc817b0802) (w 0x107615a8d610481 0x146c1e680db07d1 0x5e40bd812d0802 0xb6c60a8a1d065e)) (q (w 0x28b454a82cd05d6 0x5e636582150c02 0x7a0bdc6e31839 0x5ac2bb432f8cf6) (w 0x5ae2a18b9116ea 0xf364298037106d 0x269a1f4c3830951 0x1ec23a82f113fa))) (q (q (w 0x11a200c21f077e 0x11e129825500f6 0x108e05081c516d1 0x10fe2c7842d08d5) (w 0x394533444d8032 0x145615083c2893f 0x1a12291cb6f168d 0x14da2a1cced076a)) (q (w 0xacc152893b1322 0x391458681f31bca 0x8540318603177a 0x1c7c0c6833c854b) (w 0xb342ee83b91002 0x1e1c3cb87a10d6e 0xacc443433d8516 0xcf417581050a0a)))) (q (q (q (w 0x37540f9874f0516 0xee2082c1ed042a 0x1aa417285dd0212 0x7b43a78797020a) (w 0x41610a8dd503e6 0x379417582cf0679 0x2b461e80571302 0x7c15281050486)) (q (w 0x1b2c10a86011baa 0x41602e8b2c815b 0x7b624886b516c5 0x1292104c2090add) (w 0xe1a152c433086e 0xace36080d10ac6 0x2242172c54d0fb9 0x1fc444a433d877e))) (q (q (w 0x24046d088ce8ac7 0x2ba22b8c867105e 0x29122cfc015001a 0x122a073c39901ce) (w 0x16e432c89f10b3a 0x122e32685bb148a 0x12422dcc3990ca5 0x2fba2eac47301c2)) (q (w 0x44a2eec2cd187e 0x27ec6b04113987e 0x177e18586191842 0x2bb41c5858707d9) (w 0x222424784df00f6 0x11bc53380db07ea 0xfd628484af0096 0x167a2c3c9fb05b1)))))) (q (q (q (q (q (w 0x1e8440f459f802e 0x180e3d0882e8bef 0xc0441c821510a9 0x1436482850c8603) (w 0x4d216ac2d50b99 0x155a081c10301ba 0x62c07a46198316 0x28cc0ac8a208317)) (q (w 0x2d3a0acc0370102 0x2640e146478cbe 0x19660e180a68ca7 0xbcc349c53f1c85) (w 0x19644618c790e6a 0x228a0e1cc3b0386 0x2545dc46998dd2 0x3cc03781568dc7))) (q (q (w 0xbc410f89a68dd7 0x31ea10fc47500f6 0x184c1a646ed88f2 0x36621a6cb1d0562) (w 0x2e02381c0f70f42 0x62c25b47158d8a 0x1d5615c83dc8317 0x7c4684475b8bf2)) (q (w 0x1d962db85b503f2 0x2f6a311c09b0c45 0xb64254877588fa 0x3dc4db80408ef3) (w 0x3482020c3a509ba 0x38d44404787899a 0x8823cac82f1202 0x30f45d781ef0f02)))) (q (q (q (w 0x1e0632d81f5174e 0x1c223d6c3150f59 0x1c2630686650a4e 0xb4458e47bb83ea) (w 0x21a442783131106 0x24c18a889b0092 0xac428642d194ea 0x245a286ca69055e)) (q (w 0x20c214cc2d10532 0xa64434804912c6 0x24c42787ad1136 0x54403a82c68093) (w 0xaf2049cbd702ae 0x8b402689bd1412 0x87a14cca910b4a 0x11f4641421f89ae))) (q (q (w 0xaf61d28bb301de 0x4da163c3a91339 0x363448042d18a06 0xa46ce43a9919e) (w 0x2dfc49947ad80ea 0x205600188448fbb 0xabc1b181a70ca9 0x20ae52387b68cab)) (q (w 0x2122418c81105b1 0x20aa303c8310c0e 0xc5a415c0ed0282 0x20ac418811b1126) (w 0x1e744f5482b9aee 0x78407480e10a4a 0xe4452187cd091e 0x20ee23787db1072))))) (q (q (q (q (w 0xc6417b81170c0d 0x136c41e81bb06c6 0x1a62303c0f709ba 0x23c419f839d05a6) (w 0x106c05a87911276 0xa0436a8d0101d2 0xd8c53385d50af6 0x146c1e38369159e)) (q (w 0x1b2425784e10376 0x16a40cc40b588de 0x20ac31a88110f6e 0x110441d88491aee) (w 0x20e405a84df107a 0x210c16d835d0fb6 0x20f205ac0490c0e 0x135c0dd851b14ba))) (q (q (w 0x210c05a884509aa 0x181c42183290c0e 0x66606d8680816b 0x2132169c4570f99) (w 0x20dc18a833f9012 0x115e77087dc873b 0x181e220883b1079 0xbd407681e50f6d)) (q (w 0xc6408d8d770e6a 0xae43a883611066 0x1e8440986071092 0x12439d8293095e) (w 0x20d4243839d0652 0x46e404884d0626 0x1d440d181c31065 0x204c1948049147e)))) (q (q (q (w 0xa4c08d86c90f42 0xe7419480490e76 0x20244268313106a 0x291a08dc39d1366) (w 0x1edc25d8159007a 0xc6407980ed1796 0x2d4519811f0ad2 0x1d4441940b5908a)) (q (w 0x204c1948049016a 0xcfc18988350f42 0x369205ac39d0236 0xc5a08dc479099e) (w 0x204a0acc2ff06ba 0x210c26d81c38f42 0x26a20f2c9b3016a 0x2124313819300d6))) (q (q (w 0x20c416c83c10716 0x3dc4a98915095a 0x14cc1e387a11026 0xd8418c8ea680d7) (w 0x3dc16c83090327 0x20f415c87a11026 0x1d4441981e500d6 0x2d442189b302b2)) (q (w 0x3dc50b82d880d7 0x213433280b51086 0x182c03588350626 0x45c1c441598386) (w 0x204c07b8d771062 0x210c0ac88490f42 0x2b820acc83d016a 0xc4c42687db1072)))))))) (q (q (q (q (q (q (q (w 0x564419806b106a 0x337c70888d682b3 0x79632a832506d2 0xa4e424875b0519) (w 0x16d2184c1f11275 0x14a40fc86af1626 0x19943168eb10e0a 0x20e41498cdf0c9e)) (q (w 0x213405a88430fb6 0xf1c03588350626 0x1dd40b1429382b2 0x17bc30288491b4a) (w 0x70c07b81590526 0x213476580b51086 0x56603588350626 0x2d3415386690fe5))) (q (q (w 0x6ec290884514de 0x1e8440984db09a2 0x20d4189884d02b2 0x210c3ed883900d6) (w 0x188c3ec406b816a 0xc541878ebc816b 0x1ae0358159906e 0x58e429832910b9)) (q (w 0x70644481c11131 0x22220e1c79b1121 0x14d459442938bee 0x1e8441b42a78a5a) (w 0x14cc26d8416867f 0xe761518cf48713 0xc14183825f017d 0x12ee07284f4817f)))) (q (q (q (w 0xe441cb83990f49 0x15a629284288a6b 0x139a2fbc1311129 0x7e43ce46079586) (w 0x31942ed81288c4f 0x89c0f441918322 0x98413289348bb7 0x308c23b830884c3)) (q (w 0x2262184c6bb0b6e 0x105c40e46038c06 0x5c232ac58b08c6 0x11ac2c546698466) (w 0x14c450746af8182 0x1b0437380a28eeb 0x19b433583888147 0x1bc4361438989ce))) (q (q (w 0x45c3e0479b88f6 0x2d626e80b48f3b 0x36408b8121104d 0xbda090c4830492) (w 0x1922124c11706de 0xefc0954483846a 0x1dc1f981550052 0x26c20aac09908d2)) (q (w 0x55a1f9c5a903fe 0x1de26f8077039a 0x11ec26d852b094d 0x5ae285816a839b) (w 0x243c40188b115c1 0xac4532805e8a17 0x1374200450b8a16 0x16a654688f28803))))) (q (q (q (q (w 0x10f40368027176d 0x9e28c8abd0c9e 0x16ea036c55b0091 0x39c220fc41b083e) (w 0xc221ec8f7180a 0x1c0438d835d0e8a 0x26cc188443d887a 0xf722adc43d0092)) (q (w 0x23dc15c88a50fee 0x23cc302855b07bb 0x184415c861c8ab7 0x29dc42185a508b2) (w 0xf72324c8c50ab6 0x192421e80490622 0x1cea188c8c50c22 0x10f4024803114de))) (q (q (w 0xd7445f88f71a92 0x1e844c6882487bb 0x210a188c55b0622 0x22943fb8311069a) (w 0xc461ee831311ee 0xc443fb88a50eb5 0x124018873b11ee 0x19c2188c9b3087a)) (q (w 0x71471943dd8866 0x21c0ae41c591d2 0x122043c17702fa 0x156402441778e76) (w 0x116432f88ce887b 0xf022acc6a30d3a 0x156e01b8a91095e 0x442022c0450579)))) (q (q (q (w 0x16d435281a7072e 0x196c15c8a3f14aa 0x136c4c142bd8b32 0x1cee3358ada8c93) (w 0x1c216fc10905bd 0x22aa3a2c04d051a 0x187c39047a5962e 0x1ede188888e8e43)) (q (w 0xc2a3eec3290621 0x3e46d6430b8d7e 0x1bbe377873a8fe7 0x354a39dcbad16a9) (w 0x137c5a947f781f2 0x207626f8b889023 0x175a413cbe10f6d 0x80c12d45d78dae))) (q (q (w 0x17f602685fc84b7 0xeca415c6fd1281 0x11f45e743b38ca2 0xb8635682e09077) (w 0x4a356c6db0e45 0xf14263401388fa 0x210e0118adc898f 0x203a27ec6cd09f9)) (q (w 0x18243b9480f8c12 0x21163088a868ee7 0x3a1a1c4c0350711 0x1c1a1484f8d8e) (w 0x4f6243813c8687 0x2e7a10cc55b0431 0xe043e348578c26 0x217636988f48f8f)))))) (q (q (q (q (q (w 0xb7a099cb650265 0x16644c242df8dae 0x976368825c90d3 0x1152215c6d10855) (w 0x1b5c10644558d9a 0x100e3678402841b 0x14020a4cb990291 0x1ad435545018c26)) (q (w 0x111e70d84468d57 0xb92083c6d3020d 0x2f5c32c42e58dca 0x1b3e37c80488cb3) (w 0x122369c6f50091 0x1cf402446d78dee 0xd461a880488dcb 0x12237ac72d0091))) (q (q (w 0xd040244347868e 0x17962f280488683 0x1221abc3570091 0xd24024435586aa) (w 0xd2e1a580488693 0x1221a9c3530091 0x16b4024468b8d16 0x1bde39f80488b5b)) (q (w 0x1222afc55f0091 0x1ccc02446f98e6e 0x1cce39a80488e5b 0x122398c7310091) (w 0x1c6c2b540498e72 0x1a4638d86908ad7 0xd6a2b3c71b0acd 0x1c6c2b6435b8e36)))) (q (q (q (w 0xedc6f781068adb 0xefc4948890820f 0x196c52a471b876a 0x1cc428a87328e6b) (w 0x11bc59d84b68a2b 0x6f403683c08e6f 0x1ce604b85ad0e62 0x1cf60318c391471)) (q (w 0x1cc22b3c19f0acd 0x253239fc6730a7e 0xa945474875946e 0xd4402442a588f2) (w 0x36c55048838d9e 0xd4439648879122 0x224e21e8514911f 0x1e8a44dc52b1341))) (q (q (w 0x24ea450c53f01fa 0x2fac3d88b8b01fe 0x289c0f7841f08c2 0x2c9c15a8ba70ee6) (w 0x1b140828c2d0cb6 0x1f9c07fc1f50c1a 0x1b42624105910a 0x228e23c84cd098b)) (q (w 0x229653f86b31371 0x2d42453c6430d21 0x347c1ad48ab947a 0x10a2456c2f51b02) (w 0x199c28f8089071e 0x1bb42b38af68113 0x159e1a387328a3f 0x14f245ec59f1651))))) (q (q (q (q (w 0x3dc29148bf8a5e 0xd2c1a480a68a47 0x213400f88669187 0x541c383e8918f) (w 0x136c07b800d002e 0x3946e440158a56 0xfa6417890f119e 0x16fa464c49f1201)) (q (w 0x62c32e45bf80da 0x1b7c36483b7071e 0x1cc20c5c6b10dba 0xd54396438f80da) (w 0x218c28588948cbb 0x18be027862e8a17 0x219a251c4a31afd 0x34ec18c832714e2))) (q (q (w 0x233648782b906c2 0x29dc468c487188d 0x4c448788cd109a 0x6f41ef8170919b) (w 0x234e623887c87bf 0x121c189806b178e 0x29dc03548d78262 0x302c28f48d791ae)) (q (w 0x233246cc4cf1272 0x177c6eb48d791ae 0x34ec15c865b140a 0x236e3028ac3180a) (w 0x236c1898c0510f9 0x254c6d548db8262 0x238e26c80f700f6 0x112a472cad31285)))) (q (q (q (w 0xd744728771125e 0x233446b88db0262 0xbec60484e891cb 0x4c446b88db11ca) (w 0x253c72f44e9919a 0xc4c4388a3f0366 0x13bc190831914e2 0xc8419384e9119a)) (q (w 0x29a40dd88d2864f 0xc840988487106a 0x246446683270626 0xc8626682a48263) (w 0x1a0a193c6310e55 0x17f43fc44e99d92 0x1f2c33844ef921a 0x173435c825707c2))) (q (q (w 0x213402682030e42 0x17bc30888cf0c26 0x95e2fc8605121e 0x13ba163c2c7043d) (w 0x18ec36143e1844e 0x1ae416c86710566 0x1342f782030e42 0x18444678605121e)) (q (w 0x184c4268257044e 0x211c1c342578bf2 0xb340ca42b38902 0x180c07e838785d6) (w 0xacc365820b0bce 0x219c163804d044e 0x13a447b42b3845a 0x20bc15984cf09a6))))))) (q (q (q (q (q (q (w 0x243c45c880b058e 0x180a159c22d10ce 0x20bc08486cb070e 0x219c159890107c2) (w 0x2134467820b045a 0xed404f42b3921e 0x8bc43381091572 0x20bc24b88f70c06)) (q (w 0x187c55f89010d92 0x25f4026884d119e 0x2134467890f0566 0x243c4be884c813f) (w 0xc3404c81668567 0x105431d8319058f 0x19c41b083170596 0x26ac0f181750e42))) (q (q (w 0x137c5eb86eb0ff2 0xa8c48688990c3e 0x29bc0f1c25b0522 0x2134159825b0546) (w 0xdc2159c899121e 0x14f44cc84df1862 0x19c41ba80db082a 0x17342e588290716)) (q (w 0x1cac671823b0e42 0x80c4be829111d2 0x1c022861f04b6 0x332c3a988068477) (w 0x8ec159400b8016 0x2134487804511ee 0xd1c5198900808b 0x1fe2159c6c50d92)))) (q (q (q (w 0x3f408b885d0462 0xbd417b89010416 0x2bca165c3471466 0x7fc04d81bd114e) (w 0x1fe41e087d90462 0x45c08f894f1356 0x35dc09683c7170e 0x1d3c2a8876686eb)) (q (w 0xc6406387251cc6 0x291c17b80a90ff2 0x22e4405894f0fb2 0x3621c3c6e70e2a) (w 0x3b4240812102d2 0x2cf40268a470ff2 0x24045198319068a 0x220458c86e7070e))) (q (q (w 0xb2c1ba812d061e 0x26d448782571aee 0x366003884d0566 0x4861a386f706ed) (w 0x1cb41bb85e50591 0x22e440588b48567 0x1c42686170d8a 0x2d433c88cf1202)) (q (w 0xe3c1e042cb81ee 0x19c42d686d3013a 0x6f21a2c04d0d72 0xdd62d686d30906) (w 0x1cca1c3c0631089 0x339c44043e1926e 0x109e29584268903 0x222241c06d0e65))))) (q (q (q (q (w 0x1dec0b0408988a2 0xadc3b48e7f0922 0xd7c1b483250646 0x23dc0dd851b06c6) (w 0x58640580db01ee 0x5844338199006d 0xd820b0c0f711ee 0x4fc18c82530546)) (q (w 0x4fe4d78225145e 0x155413985d71c19 0x25429b87bd0f0a 0x6dc0b983230ed2) (w 0x29941b48361034e 0x256533899b0a26 0x9ce26a855f1941 0x12423f829b18fd))) (q (q (w 0x1354139806d0986 0x169401e80951202 0x23dc45c880b1612 0xd8418c87f903b2) (w 0xae453288810d9e 0x25f204ac9ab0fba 0x219c06d809503c6 0xd7407987f9027e)) (q (w 0x3dc0768d2302c2 0x372451888ce812b 0x243c15e865b044e 0xda40db82af012a) (w 0x4fc43382570572 0x1fe406d880b02c2 0x3b469188f701e6 0xdc433409581ee)))) (q (q (q (w 0x372209fc6c90d96 0x10b445f41618cb6 0xf42c780191592 0x9742d286f700da) (w 0xc3c4d588811612 0x1fe406d8161121e 0x219c0768d2301e6 0x25444c81cf000e)) (q (w 0x3dc47b88cf09aa 0x10e425e858c82c3 0x11a4062808b0066 0x23a40238223014e) (w 0xdc4178811d0476 0xce26a81cf00f6 0x23dc07987f902c2 0x22640768d2301ee))) (q (q (w 0x194434d408b812a 0xe4c0d489351792 0x146c52e8459071a 0xbc42dc804482c3) (w 0x17542248161119e 0x299c4808b750922 0x22e4405851b1332 0x58612b823d03b2)) (q (w 0x11d433d89ad0089 0x163c1f8844f0dee 0x2ae40cf83b50b1a 0x1ec1b880fd0256) (w 0x1c09f823d09be 0x11648081cf04ae 0x1d1c1db8ed51269 0x26ac4408b090b4a)))))) (q (q (q (q (q (w 0x290c1c9890f061e 0x144c1c58045119e 0x299c24985090842 0x584045890108de) (w 0x23dc06d88b91016 0x3cc3fc81d901ee 0x1c43380ed1a46 0x22e09f80951132)) (q (w 0x1d9c330865100a1 0x395438a84491082 0x5861a3872c812b 0x21f20cfc6d30e65) (w 0x8cc64341d99436 0xbd20f1cded0f8a 0xd5417a42238d42 0x8040fd87c08477))) (q (q (w 0x9ce1a882f68403 0x243c14dc5091ce9 0x4c215bc9b30a66 0x296c17b42bd9aae) (w 0x102408b811504e6 0x1fcc16c83b10402 0x37ac43e411581ee 0x218c28e890f0626)) (q (w 0x129c26e84db022a 0x22c44018b6f0956 0x45615b80f7057a 0xe2100ca6f09b5) (w 0x82410084ad0326 0x2124158850b05b2 0xadc1ae80f7022a 0x28bc3ce41158fe2)))) (q (q (q (w 0x36bc48c831905ee 0x1cca0c9c35d0ac6 0xc640bb82f70d26 0x21241588b1d14de) (w 0x17dc53c83110326 0x21220c9c35d022a 0x23f401b8a331c9e 0x64e1ae85630326)) (q (w 0x218a100c19905b1 0x17e02f81930ea2 0x6ec0d38e7301e9 0x1c1c1b486df0dba) (w 0x28cc07e88fd17ba 0xac4285835104e6 0xd742fb85631162 0xc4402f890f0a4e))) (q (q (w 0x9c2d440f5822a 0x3cc44b88cb00ee 0x3f408b87c10416 0x29c44468a2f05ea) (w 0x22c41a88273006e 0x17c48785f70622 0x4542b180f51092 0x2b84431402786ba)) (q (w 0x22c402f890f004e 0x243c2938eaf1006 0x9e08a831100be 0x1be4369829f0785) (w 0x225418781d880bf 0x1b2c57d4077804e 0x17e433d8e7a81eb 0x1744758742822b))))) (q (q (q (q (w 0x64e26e862280bb 0x2ae4177832d1675 0x82c0bf814d01fa 0x21fc51888e906e6) (w 0x1a8a0ddc2cd00f6 0xc5448741d988aa 0x9e013889500ee 0x1faa03bc8c30e65)) (q (w 0x29c215bc6390c6e 0x2f5a15ec6d30ba6 0xd4417a42ef8bca 0xd1c5788bfe85e3) (w 0xc8e367888e8623 0x111a192c6d30e71 0x1b2430689f903de 0xd76244882e865b))) (q (q (w 0x2fca1afc68b0cb9 0x1edc29380271d7e 0x278a1b1c02711a2 0xec609a849101fa) (w 0xfc62c780c103a5 0x19c04680af13b5 0x3a02046c7610f92 0x1e2c3a7851301c2)) (q (w 0x16ec0f78023011a 0x29442798247175e 0x23632d81f50c1a 0xad444287e7025a) (w 0x1e2c6e8869e8813 0x144c106878117be 0x34642798a5114ce 0x39452283970cb6)))) (q (q (q (w 0xfc2106c1f50c1a 0x16b426482a7033a 0xe3c1df84d30e66 0x2224106889100da) (w 0x10242448a5109e6 0x7d453c88850fce 0x8360bb865b056a 0x7d43068a990c91)) (q (w 0x8343db85330cb6 0x111c3c8854e87e3 0x7bc12f86b50736 0x2d8c5d785bb084a) (w 0x339459782750f4e 0x1f9c4488ad90d92 0x196c0fa860d110a 0x83c152439b804e))) (q (q (w 0x1b42df84cd069e 0x2c8c1f884890736 0x8343db84e70a66 0x226453c8177056a) (w 0xc32106c02706c6 0x1b3c19183510446 0xc8e293862c8447 0x20442f28357014d)) (q (w 0x1eda1b1c7310e66 0x19ba1cdc0270646 0x29e448043f188c6 0x5cc0b7872d14ce) (w 0x2c74534827b0632 0x7d432d8e0b0ce6 0x5ce15f80270c1a 0x28cc39986cf0901))))))))) (q (q (q (q (q (q (q (q (w 0x10260368b1d0632 0x102453c8de90e65 0xe6c15f817300da 0x2320b9c7b7041a) (w 0x22e440582bf0f42 0x8340b981770646 0xd720b9c0270f6e 0x1edc0b987a10f76)) (q (w 0x520b9c20d004e 0x14a433140158a62 0x21b43f187aa841b 0x5cc46880268737) (w 0x1b5c369859e82e7 0x5ce0b9806a8813 0xf3636486cb0799 0x1f42114c2290475))) (q (q (w 0x1fcc16c8a8101e2 0x149c169887a8477 0x108644287e7004e 0x3a441ac819d06e1) (w 0x1b41c787330542 0x54c2c285b086b3 0x12d41da80fd06e2 0x1ec26f853f1956)) (q (w 0x16b4398415388de 0x8f41e682a707ea 0x1cc21fac60514f2 0x162c217866f0c6e) (w 0x22440a983f50e32 0x222426f831306b2 0x226453c865b0f9a 0x9c44287e70842)))) (q (q (q (w 0x1edc0b9823d079a 0x5dc210889886b3 0x108621087b6884b 0xfd43988c890a29) (w 0x1f34444815306c6 0x108444c8a790cb6 0x1f9c2128359006e 0x8f41e68027110a)) (q (w 0x32f20a9c7b702e6 0xd660a98173132a 0x136c448806d159a 0x20ec1ac436382a6) (w 0xd660a984db02e6 0x16041a9868b0df1 0x1c3c18b8bd7002a 0x136c07b88e30896))) (q (q (w 0x21ec44c435380f6 0xd8c257835302ee 0x22140138359078e 0x22321a9c15302e6) (w 0x3dc049809b06aa 0x5cc0a984db06a6 0x16d40fc82168127 0x30a45288dc9189e)) (q (w 0x54e1c8860b0cca 0x29e40bb80e51391 0x54e3f381531132 0x85e0a9888510f5) (w 0x242c0d889270f11 0x3a041d886290b5a 0x1f9c28482a71656 0x1b40728605034a))))) (q (q (q (q (w 0xc4c748858e86a7 0xe3c39982a106a6 0x29e4429806d09a6 0x1c641f8859086a7) (w 0x52428481a30c52 0x200453381350a7e 0xd4c448810908de 0x69453c81531112)) (q (w 0x196c68d8399072e 0x2064072860510a6 0x22640bb80270126 0x24c40c8027042e) (w 0xf3c10e41538f6e 0x1ebc452818b01ea 0x1440f8877d1122 0x289c0128509069e))) (q (q (w 0xe2c35986df0dba 0x18844dc820d0e16 0x1994442860510f6 0x8f401380259132) (w 0x24c429881902e6 0x6c405b418b82a6 0xf2c1e480850576 0x1ad418485b5107e)) (q (w 0x42425a84b90d62 0x14fc39940b7859a 0xb3453f8319016e 0x222419088911646) (w 0x24c40c88850fce 0x192c29988530d96 0x181453c815309ce 0x7a205bc0270316)))) (q (q (q (w 0x2dc44ca863d0c72 0x5a4236899710b6 0x14fc2af84b50252 0x42426c85330d96) (w 0x4a640c88531122 0x1be40b4c6370ca9 0x3d418c820b0252 0xc4c59182cd14fe)) (q (w 0x121c42988191122 0x136453c84e70a66 0x16fc107834e81eb 0x2dc26c80f500da) (w 0x29e429984e71d8a 0x54c04981730316 0x2dc0bb8024816f 0x8f4013885302a6))) (q (q (w 0x96049881902e6 0x9ca05bc3570245 0x224207ac223032e 0x8b4729412398be) (w 0x263a094c735164e 0x353c74a41539c86 0x121400480d101aa 0x54c0258aa90d86)) (q (w 0x157c053807908d2 0x1e61148a810a7e 0x8b423482590b21 0xd5c56380a708ea) (w 0x222403c87330e62 0x48c38c8ec50252 0x206407288910452 0x1edc191889914f2)))))) (q (q (q (q (q (w 0x9c0b98093004a 0x3566e586c280f3 0x39428482a70c7e 0x206453c8079071e) (w 0x24c3db83231132 0x23541294123804e 0x295c2c889950172 0x2b1c337822d085e)) (q (w 0x29c09187190c6e 0xe3c39982a106ae 0x226453c807900da 0x5cc01387b70646) (w 0x3d418b4079804a 0x28ba05cc0250126 0x1fcc3e8831706a2 0x2e407ac06d0f0e))) (q (q (w 0x2e603c802502e6 0x2a043d280130fa1 0x4e29987f30616 0x13341c781690549) (w 0x139c762801300da 0x121c05c8a790a66 0x94049817300f2 0x289c0f5823a8027)) (q (w 0x3d430286651372 0x22643328e070f6e 0x2064012801302ee 0x4e0b980270126) (w 0x1ec26f8cad06e1 0x1e61918026804b 0x24e45c880b0fd1 0x24c467892f15d9)))) (q (q (q (w 0x4c0b980790116 0xd7203cc7b7004e 0x9c3db87a10646 0x1e4a03cc01300f2) (w 0x11bc52181e11be2 0x3cc6d540938722 0xc6439640098012 0x382c33982b906c2)) (q (w 0x4c0bb8a790c0a 0x1cc203cc079004e 0x16242c086d30d16 0x129c0ab801517ae) (w 0x5cc07b8b6f1ad2 0x1d5205cc07909b6 0x20bc01380130c0a 0x1e8405c87d71036))) (q (q (w 0x136c62240b98026 0x1e8424440f592a6 0x4c03c80b901ea 0x524400401382e6) (w 0x228c0c8858e80f3 0x3c55040b980da 0x544df400f8212 0x5607b84db0da6)) (q (w 0x4aa07ac8c30565 0x2dac04c81930fea 0x3162091c1cf09b6 0x16b4396412988d2) (w 0x109c2c741538da6 0x1bdc384803082d3 0x9c00988d103ea 0xc3c0ea883482e7))))) (q (q (q (q (w 0x5ce009802702e6 0x163c231843d17d1 0x73c37b84df18b2 0x202c04688f68317) (w 0x213401382b51172 0x48c07a408d82e6 0x285404680150412 0x9c42682db0dee)) (q (w 0x5cc1ae8013039e 0x1ac75a8026811b 0x3dc5ee88f681eb 0x364467412382ae) (w 0x136c26f88f70323 0x6429f81228327 0x29c06180bb0326 0xbdc148890101fa))) (q (q (w 0xddc0c082f51466 0x219c37b8347039e 0x4c04680f506ba 0x2ee26988de811b) (w 0x23da061c6d91371 0x7dc07380fd1146 0x29fc480882105d2 0x230c44080a9059a)) (q (w 0x183445c83190682 0x1ad419640a98d96 0x196c3d38ce5081e 0x240430681f5056a) (w 0x9c45c853f00da 0x3d60468173109a 0x134c28488c911ed 0x118c4b6859109b2)))) (q (q (q (w 0x339436b88cf17d2 0x179415a873317fe 0x1be433988c702a6 0x213437b88670152) (w 0x48e1d082408153 0x21340fa860d0861 0x3d401380a9068e 0x236009808d02e6)) (q (w 0x13540e48873087d 0x2e2054c1cf1426 0x54a05cc4cd0a62 0x59428340f598da) (w 0x14ac23d889b019e 0x136c3d640cf8dae 0x286c40b416583a2 0x2de4018816502e7))) (q (q (w 0x29fc43c41938cca 0x26e435986e11902 0x1bdc03681938326 0xd1c1a08319004e) (w 0x65e00988c3011a 0x9a060cd6d0181 0x158440f41938326 0x134c26680311c0e)) (q (w 0x1bdc0c980c109aa 0xd1c1a08319011a 0x19940cb80131186 0x19cc73d40c1804e) (w 0xa8c474855f0df2 0x23400986f706ee 0x64e01386050182 0x205c43c81031269))))))) (q (q (q (q (q (q (w 0x7c40fc886d0fc6 0x1b7c37086dd0a52 0x1b44dc862d144e 0x73c0d186570c0a) (w 0x65c0618732832f 0x1bdc013830f0326 0x24a060c0c10026 0x23dc302880b0cb6)) (q (w 0x940b288cf1202 0xc644808a7f06ba 0xd0444082cd03a2 0x30e461834b10ce) (w 0x1b2c03a84d51671 0x189c685407590ce 0x202c01388cf07d2 0x20bc47b80e51172))) (q (q (w 0x228c47b84bb0176 0x20bc17480fd0202 0x1814061806d00ea 0xd044618881059a) (w 0x219c36586f70632 0x9c009808d0182 0x136c04988f680eb 0x181440588cf089a)) (q (w 0x36c62f40938cb6 0x137c57688f70b1e 0x2a448080930896 0x284c1bb88e90abe) (w 0x3302049c6f7039e 0x12d409a88f708da 0x68c2c085830e52 0x14fc2af88e906ee)))) (q (q (q (w 0x3d45f440a98dee 0x1364298852b119e 0x1644284849f11ee 0x196c34f844f0032) (w 0x19cc1bb82a30c0a 0x1b2c08480a90df2 0x23fc09c40bb8dee 0xa7c32d89f903d6)) (q (w 0x68c5ff83730bca 0x42405486f90176 0xfa2054c6f70d96 0x9c4b684d30cb6) (w 0x7e435540bb91ee 0x1f344fc86bb03e2 0x179430285990cb6 0x2e447b80bb17fe))) (q (q (w 0x1b5c3698be90832 0x1b439986f90db2 0x220416680a91202 0x1d4049882f061e) (w 0x202c37b88670d96 0x4c04680c11172 0xaf42b34075804e 0x484474855f0df2)) (q (w 0x23403a83470622 0x9a03ac0130dee 0xc54009408d8c0a 0x11e4038401380ea) (w 0xcf40de40718d82 0x84422f86730b5e 0x2e9c3b9880f0416 0x18345d788850fce))))) (q (q (q (q (w 0x107c2cb86b51112 0x1dcc6e08b2716c6 0x1d6320865b0c1a 0x88446085450655) (w 0x19c1238243055a 0x1d3c49a877f0ec2 0x11244fc81ef000a 0x122c1cb864d0c1e)) (q (w 0x183428d84950baa 0xd9c32686e2800b 0x1e043658a19035e 0x27e470582b11a32) (w 0x183432d89f503ea 0x1a7403a878080cf 0x19c6e0865b0fce 0x9c0fa860d056a))) (q (q (w 0x1a6a033c06b0026 0x1d622c8cb50e7e 0x1ca2049c397189d 0x3002054cc3f0a92) (w 0x6b416840bb941a 0x30e28188dc8183 0x21a07ac9b30025 0x1cda043c93b01c2)) (q (w 0x9ec13c80fd04fa 0x68c0dc816f029a 0x155c05785748203 0x2be3b087b900d2) (w 0x313c2dc84c10921 0x146c4fc81eb03e2 0x35aa0b2c6050cb6 0x1edc07b84dd16de)))) (q (q (q (w 0x196c44287e702ca 0x2d620b2c5990c0a 0x37409d416f8b72 0x1fb40b787651086) (w 0x27e40f885b51242 0x1664302865b036a 0x5bc0b2881882df 0xf1c44287e7047a)) (q (w 0x40448f890a82cb 0x36c28d80a90b6e 0x299c06d8d610203 0xe5c1cc899d1122) (w 0x146c62785d50716 0xf3403d83c70fce 0x15941f04193847a 0x2d14681813d03ae))) (q (q (w 0x3dc22582fb0626 0x64c3db84dd0802 0x594302865b00f6 0x3a143d1419794f2) (w 0x4d4448853f01fa 0x146c0da8b6d1bf2 0x20640b281af81ca 0x21d449c41c9832e)) (q (w 0x242a0e8c479099e 0x40c4e5876501c6 0x177c490891f10a6 0x7243db81d11122) (w 0x29e40cb8819036a 0x181432d83c70fce 0x3b2c44c419782ca 0x4c01381970393)))))) (q (q (q (q (q (w 0xfda0cbc0f500ce 0x15cc3e78509199e 0x1cc40d4853f0eba 0x3dc5b7813d00ea) (w 0x1a6c14187b70ce6 0x226453c87cd0fda 0x182c44287e7040a 0x1d20e8c4590cb6)) (q (w 0x6d432d860b027a 0x74440c8d890f6e 0x65c44481c914f2 0x4c013806701ea) (w 0x1c0e587ac80cf 0x3d618a806680eb 0x2a42a283b90b55 0x1d3c3cb87670656))) (q (q (w 0x249c2ea83970892 0x202c45c8867189e 0x27e410281f103f2 0x17c432d85990a36) (w 0x32f447b40a98d8e 0x2a453681eb040a 0x19c009800701ea 0x13cc03583c7004e)) (q (w 0x148a054c0270cb6 0x814467419789a2 0x4c01380f50152 0x23dc0cb89008393) (w 0x11c1058a7d040a 0x7ac52a86a50546 0x196c0e4845913f2 0x17cc07a80a90026)))) (q (q (q (w 0x9c6e0806b004e 0x2a63a780ae808f 0x5743d5818d00a9 0xa0c440867504de) (w 0x12843f6869b0d4a 0x7c4044830f196a 0x5bc4fc84591846 0x202c41788b9036a)) (q (w 0x81402ac65b0be6 0x3d402380670026 0x11e0138dc1004e 0x15da057c59d1c49) (w 0xba40c1848d031a 0x30628280c30182 0x364c144828b0d51 0x16dc073859d0182))) (q (q (w 0x1fb468c8a510b76 0x1dbc3c040c18cb6 0x19945f9851910ae 0x1d3a073c60d03ea) (w 0x1a43b287610b3a 0x4d409c80e301ba 0x38e1a38a7080d3 0x220408081eb0375)) (q (w 0x233c03d84751016 0x24040cc8a67061e 0xe641cb8449133a 0x313c2ea88cf0716) (w 0x202c32d851b05a6 0x38c433813f1172 0x1cac16283268203 0x2ba09fc4751246))))) (q (q (q (q (w 0x19342db80c7072a 0x202c0f58d230b76 0xa0c34d82d91172 0x3dc09f88cf08b2) (w 0x2be32d8101104e 0x55c474875f0e55 0x13440758d690846 0x23476580ae81d7)) (q (w 0x11c01380f50026 0x7e405440af80ce 0x2dd40d6813b03e2 0x39424f85d50182) (w 0x2a636581b50a36 0x3f408486ed1201 0x2a447b80690183 0x248445c880b078e))) (q (q (w 0x1a632d87ed036a 0x166c37483090aad 0x1da429b87ab0f7a 0xc3c44082cd186a) (w 0x116465a84a10506 0x24843f68069119e 0x20bc43381b50d96 0x196c071880b1172)) (q (w 0x11c00980af1d96 0x9c07a808d00ce 0x4b4002406980d6 0x22e4405865b03ea) (w 0x20bc07281ec800b 0x3d447b851b000a 0x1a401386090cb6 0xd1c09140058026)))) (q (q (q (w 0x121c3b780f510ce 0x18240fa8067000a 0x39c03482b5004e 0x4c013804700d2) (w 0xc644bd88c2800b 0x25c2d681708027 0x3f40978a82808f 0x1a61a38a2e80cf)) (q (w 0x24e28b86670125 0x2282054c6330825 0xcc441689e50146 0x144dd80268147) (w 0x38e1df80a2815f 0xcc41ed80a915c9 0x3ac48040a9859a 0x2202073cb6f0006))) (q (q (w 0xc3c18a806b02f2 0x3d637387fc81d7 0xadc55f829f0d21 0x2d4400241018fd6) (w 0x12dc12f87988247 0x1b445df83db1cc6 0x7e415d819a825f 0xcc4091413b8b6a)) (q (w 0x15a405f4123800a 0x57c66986a50576 0x99412f830702b6 0x10a205fc6e7060a) (w 0x233a09fc52508a6 0x1b5459d415b862a 0x5be3f686b50966 0x14013859b0765)))))))) (q (q (q (q (q (q (w 0x333459a832a82e3 0x2ebc42b87ed0cfe 0x23432d816b0126 0x103a0c1c027000a) (w 0x318c33f8b3f02de 0x1b1432d8547144e 0x146e081f5011a 0x8c724416f804e)) (q (w 0xce4099402399fa 0x118442c80c30f5e 0x16d40f882bb0836 0x21a4493869d0d36) (w 0x196c33d859913f2 0x14013808d0d8a 0x1a7409d869a8187 0x196c33d859913f2))) (q (q (w 0x4ce0028027011a 0x91c2dd841f0045 0x196c32080ff0ee6 0x9c0fa8005011a) (w 0x37c0324023856a 0x17d449a83d90ec6 0xe446e481f103f2 0x1fb46ef816b0126)) (q (w 0x196c34d86770ee6 0x140468459004e 0x24e0518b2280cb 0x22244488711077e) (w 0x9c44c88850fce 0xc098808d0d8a 0x4ee18a80df800a 0x28e1df80a30329)))) (q (q (q (w 0x22e446789010e22 0xc06f813b1016 0x1404686c5004e 0x1edc0b2819281bf) (w 0x1e3a09dc65b05f6 0x39540b88b810a1e 0x1dc43f68b23036a 0x222441b88530276)) (q (w 0x9c32d88850fce 0x14098808d0d8a 0x15209dc31501be 0x233c433822f000e) (w 0x37c09d8899109a 0x1560028131004e 0x1edc28f86f111b1 0x1f9c44488910306))) (q (q (w 0x37040988899110a 0x1540b78027000a 0x147c27f88d881bf 0xefc01884cf12ae) (w 0x233c2b689010306 0x37c18a880b1172 0x9c02a8dc102de 0x36bc10f4055800a)) (q (w 0x3a400e802a81bf 0x574573853503f2 0x32ac0858df102be 0x227c183828504e2) (w 0x267c1da812f0d32 0x37c448800908de 0x9c243812308ea 0xb6c3f388850d8a))))) (q (q (q (q (w 0x222403d805509be 0x2c8c19882cd0dce 0x140988899106e 0x14cc07b870e8013) (w 0x137c03d80090f6e 0x226441b888900aa 0x2616d80050262 0x1436281310125)) (q (w 0x1a7415d8b3a803b 0x154438f8ab9066e 0x200408486850057 0x11d438d801d1122) (w 0x221444c865b0186 0x4c441b88890fce 0x234004805506ba 0x7601380050d8a))) (q (q (w 0x24e1a78cb9047d 0x24c44881451645 0x743db85331586 0x9c32d800906ba) (w 0x22644448055011a 0x2c8a004c0050262 0x9c33d83a71156 0x20dc44c808d0d8a)) (q (w 0x1a4200ec0050262 0x2afc45d80970542 0xa841ad409388ea 0x224412683130356) (w 0x11d4116819d0126 0x1b1400e8a71131e 0x1409888371132 0x3b1431e8eda803b)))) (q (q (q (w 0x8941cf86070cde 0x1cec252813d03f6 0x1fcc18584d90a66 0x24429801d0f6e) (w 0x4c444c8889106e 0xc54004c055000a 0xe2c2848044803b 0xcc4808d1b14ce)) (q (w 0xa406d82ab1a46 0x137c03d86eb15da 0xa6243865b039e 0xce00286c50145) (w 0x424400802b0a85 0x30c23a80331202 0x9c32d802906ba 0x154002808d0d8a))) (q (q (w 0x213445c880b0012 0x112a014c01d119e 0x38c480402b839e 0xac1ae8a7f167a) (w 0x220437382cd0662 0x233c01488f7061e 0x14362801d109a 0x1ea2014c00900aa)) (q (w 0x364c10d83970576 0x2c142da869d0d36 0x23432d89f903e2 0x9c2cc80050cf6) (w 0x233c433822f0266 0xa40048055003a 0x8c472d400980d6 0x32aa00ec0a51442)))))) (q (q (q (q (w 0x2cbc0c38b3b15ce 0x1adc1cb867f1646 0x103c5d785bb101e 0x7d404686c50cb6) (w 0x214c00e88911132 0x37043f388850046 0x4c402a80270012 0x18dc1ef4029800a)) (q (w 0xb645e281df0c0e 0x164c55a8907027a 0x2b0c07b89a10c92 0x82401487b70a66) (w 0x2264444823d09be 0x246e0813100aa 0x311a014c027000a 0x9c014835d020a))) (q (q (w 0x2402a80050262 0x196405a88f68053 0x1f64480809b0132 0x233c011886708ae) (w 0x1b1418a880b1172 0x140048dc100aa 0x3fa011c029004e 0x311c1208e470086)) (q (w 0x7d415a802306ba 0x9c32d80550012 0x2192004c005011a 0x2246868e55166a) (w 0x1f9c44288991646 0x19dc14187ed0262 0x9c32d86c50d36 0x14046800908b2)))) (w 0x47 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,69825498636343),(2,1867902),(3,106115154387097),(4,15301836872),(5,574473395946965420363387805799),(6,128657491853445),(7,418882597792456712),(8,128106527785063),(9,3914977984684743051494649466396676),(10,1130520614727041120),(11,128657491853475),(12,9445732883617782431840),(14,64986847178253473902493760),(15,60480052191273),(16,468400752277372933),(17,125357211484257),(18,529899092051954431911691231328),(19,1867876),(22,8560320674582800539781),(23,7379557909382296707220),(24,17181605972),(26,16980599013),(27,100616656592982),(28,108312969625746),(30,13423403111),(31,57179973951495),(32,125908377215129),(35,1058473466921992294),(36,1126030763626053758),(37,14362927207),(38,15369789542),(40,1769972933713297474),(41,468396903650959365),(44,2109625643747527700349786674896902),(46,160624244433294611387716967714889582845956),(47,77380513720764851465207911),(50,8412152193509554143238),(51,532377692803590828724985192469),(52,869295344739180670),(53,1376296),(54,122609975935072),(56,8781609561818276348006),(57,7119417956166879413181154668904514),(58,7969957316276998316177),(59,9445858987704876925054),(60,20937491106741196890985348511884845076),(62,756693258285949060),(63,70125076996477583451422852),(64,824251101457096769),(65,900812294652559497),(67,540386012807586586429812854321832444084228),(68,55531847393353),(69,1135000025098788988),(70,1867881),(71,57181517512751),(72,1139541013222342803),(74,2576123540511779234863054282162182),(78,1071984269831225446),(79,9297717515585212448808),(82,968374535467466848),(83,11678236816),(84,38386198975133694839275524),(85,138546988621889),(86,31132976098837046600343558),(87,1867901),(88,1062975417483559014),(91,118209782210686),(92,633890287736155300456131706976),(93,76473782516621574560841876),(95,11601985137300019417983295199890997101848437030918),(96,623986162515875757616529612823),(98,7674714822310257369228),(100,105785658232683075817701406),(103,549711574101285551830868148320),(105,8449433037409784758374),(106,1126024157831274516),(107,117661972979867),(108,76169447903176942663934025),(115,23021193362868164684203888439706559066614748946487),(117,869287095381581879),(122,4686004473359829000247),(128,71637415119348706608930918),(129,47830903496723),(131,1405107578066669211977185711996571610190987289),(135,10256632915856673923090),(136,237708971094869592689223008262),(137,10779734354278186541225705536312792815661199015940),(138,69827377815600),(140,9335083942722574745655),(141,1031442526463664276),(144,7121267467951457419360),(146,819742003801809045),(147,5071181821535845118348337049952402),(148,77379369928058337626300512),(149,963870386419851410),(152,125352849408065),(158,1157564206750892096),(159,3984879568225686814732),(161,69825901084710),(162,572004985391734809),(163,55314001613142162915270692),(164,311992929976338367799290478612),(165,7859182254250924245088),(169,1153050709974827110),(170,4706053878899396593772527776219232),(172,11274813480),(173,109964115804232),(176,9445858996500970266750),(177,954868686333665334),(180,5192920851044979234908207487877216),(181,69825498669141),(182,46734747377691),(185,102264782954520),(186,129757943210147),(187,141304223744096),(188,56628808704041),(189,69826908086334),(192,11879645343),(197,5111746642556943044004445141565536),(199,837769594772398143),(200,76169706202646465492254805),(202,138551418126394),(207,1153050712122835070),(208,9224389972431117967570),(210,30238650343444),(215,60755606444779914507321369),(222,1071980969417031782),(223,436871705521209361),(224,9298059838634714464297),(225,117660630319190),(226,65289927228433716745543816),(227,88521357598816),(230,986405426651365472),(231,106113677860960),(236,2576138397908276703646772390862854),(237,137454121869525),(238,56628808589347),(241,60755274664628905791610982),(242,4611983291740613509126),(243,53332018855961),(256,90166463750229),(268,1031434278112927846),(275,92919941062758),(276,100617059377278),(277,96218610196582),(278,100616656707686),(280,100616522457190),(281,100617059360870),(282,100067035119783),(283,783718705347731559),(284,819750800968704103),(292,1157531219388473491),(293,887302046197424274),(296,1058461372294398115),(299,16912449641),(301,1031434827398979737),(302,8338667001274327064631),(304,222852179097177081184545456132),(307,10994606276991259099170),(308,8560307165983076008038),(312,38385830022237822138818566),(313,102816619348094),(323,7859182254251058561120),(326,1031441426145919072),(329,109964048924744),(331,495453136367001609),(332,9224403478279714316390),(333,1810557),(334,5192861425691631802571328761102432),(339,9335106465118758371392),(341,1134996176808091772),(343,4362526767),(353,532497),(355,75565907362117205730934929),(357,5111694640914379512689220024844385),(359,14499438109751106387972),(362,8560320698775278100644),(367,423386197419933721),(368,3837386676579804274711),(370,70126036037983042726977618),(374,1031445275377049801),(375,8818268830894268399712),(376,102816619479166),(382,130299510718512),(384,6715371512445841236035),(385,8117540287063193305236),(389,117112149827753),(397,106113073643544),(399,752191854459822088),(402,77379923325862104066211936),(404,8523522113),(407,69825901027369),(413,158475367750253137817556353030),(415,105564390883353),(417,7121267461903673901159),(418,42540407606810824912630437877121859680),(419,106115691372670),(420,106115691307134),(421,106115691176062),(422,562986241667440646),(423,990910129817288800),(424,105015911309438),(429,7084410014099555205247),(430,83571205996568),(431,9445858994851031670910),(434,4685959440663499808841),(442,584378731273421983326170759270),(444,89070240825411),(449,108312768168068),(450,128657491853511),(451,436889300593090585),(452,77380587539281739945025632),(455,9445858996502446194784),(461,460545734469137488663927832592),(462,1153027620230012961),(465,837769594772398121),(468,76170222742974938479386721),(471,954875284611965060),(477,179227241021511),(478,179227241136199),(479,118210990497894),(480,14362935495),(481,131407344418919),(482,128108474212454),(489,8707894644217726034088),(491,360328107062009881),(494,138554371817669),(497,2576170575885452174036676913528838),(498,64987179219658349439336601),(499,139103590563942),(501,15168430299),(503,1004359347591594057),(505,1044961021927170211),(508,76170960743384612085203046),(509,69822679736361),(510,90714608574489),(511,9335106463470297022591),(513,6752080345311889514566),(514,8449599696438547783828),(515,112710814679172),(516,1130515666857607233),(518,40134926172185),(520,120407396073604),(523,8634067138275356352716),(526,81370840113190),(533,7933059288241168408631),(538,262470491963644306756775067654),(542,122610244370528),(544,109962437926952),(545,1031430429822230630),(546,138552692973652),(548,6510313489),(550,77379443782592475635515488),(554,38387195238937358969937926),(555,7933005281335362920566),(557,972878135094853780),(558,486445939259998225),(560,12396644407632368042000),(561,114912724066400),(562,69825968513071),(563,114912723607648),(565,114912656949392),(577,9445858983856384753760),(578,981902380739747986),(580,139098422247448),(588,3837233542096906125317),(592,53332421509152),(593,995407681258299541),(605,50033483800601),(610,7969961829221199233120),(611,69218936178213356043026528),(614,119311441764448),(617,119311441666144),(618,119311441272928),(620,119311307448416),(621,119311307055200),(623,119310501748832),(624,977398781112287329),(625,8560262140434176327816),(627,9445872513899808071776),(628,30226724541558284922068998),(630,67626475413584),(632,1071980962973802535),(634,50033483800596),(635,752157768458772502),(638,572014334193246243),(640,79791760641907464358526992),(642,163424709612943488351884935172),(646,37782510828580774588260358),(648,32039670535600664717017113),(650,9445858994303892701287),(657,8412688192242479079577),(661,121510733455456),(662,139103053766752),(663,972894630923542681),(664,121510330736736),(665,139103053717600),(667,1783450743219552262),(668,995415378645057633),(669,1135028616763637857),(677,16979787800),(681,468430990457888815),(683,12913288357382577635358),(684,9298059793555207757872),(685,8449509606301105332326),(686,6751976745474338398233),(687,122606217838688),(693,1004422578033639551),(694,141304156643425),(695,11007107219),(696,623986464710698409397213519913),(702,122610379333728),(703,141302211256416),(704,122610378874976),(705,122610110439520),(707,137453249003682),(710,8191345279406278180960),(711,9445732885817342558304),(712,9445732885816805687392),(714,9445723876418527690848),(721,14499618279578013556770),(722,128108473950310),(726,131407411134566),(734,531485786106380338),(735,968391031161602144),(736,14456693229382109350876470473903882244),(744,1031444725486919776),(746,6174711827),(748,8449599694789079015520),(749,8338694026173110050918),(750,4353868501140803870751),(751,619034401694854115148444778597),(752,131407277252710),(753,128106460668006),(754,131403384602726),(756,1031442525658071142),(757,1031441426146426982),(758,1062975417483550822),(762,1783483732595408962),(766,125907571351654),(769,138551351246972),(778,900803495404576792),(780,12913288357382577635351),(781,824215911312728089),(782,70126146614864692816453680),(786,1071984266945257574),(789,53332488560665),(791,7416460396481894678537),(794,824251101054394471),(802,837769594772832323),(803,8389402709),(804,990909029164458080),(807,1024107),(809,497700258470864229055156904021),(820,8781695138456392818790),(832,53332153114644),(833,247617327481424532671255748614),(835,13503584176538450182190),(836,1062975419631042662),(838,125908376952985),(839,7969961824275611672678),(840,131407344418943),(842,69827377504311),(851,8449568162990792015974),(853,17282053243867977163304203301941198852),(854,572025880072536126),(855,77379443800615673191268448),(871,16845856894),(873,16846250110),(875,16846119038),(882,141304224292990),(885,972870438983245957),(887,1139541563380900010),(890,141303284752510),(891,141300197212256),(892,1153052361390276734),(893,9261296970277639069883),(895,4706034071859358017216322455412756),(897,117108861214785),(906,8523309103),(910,26391030841352),(915,69826371108926),(917,106114550341785),(918,1153058959533785214),(919,532374064255379672199552548884),(920,1153058959534047358),(921,1153058958460043390),(925,990910679572824196),(926,328785314866995220),(928,141304224292960),(930,71939535839743624256208992),(931,7181492283),(932,831924723608161148930202214420),(933,14351864145614343290884),(934,1751958535203815490),(935,14499438098204019703812),(936,4362559543),(938,563007132455673862),(939,262472306053458114634186244126),(940,8560307133542851633207),(941,563006582699859974),(942,1841997538375368710),(945,3252489),(947,1765436344710070278),(949,3837386685926659637270),(950,1837526928123854914),(952,105563317854232),(953,6778650665),(954,8449581680390569566304),(955,3252503),(956,1031443076219437204),(961,3219755),(963,8191322759757196058720),(964,2150158272886626212480041504374800),(968,3252549),(970,76170222679938287591211063),(973,139103389311189),(976,532505),(978,1067470223769706658),(979,57177356312581),(981,262470491963644309505084358662),(985,60480119504973),(987,14228652116),(991,130299510718505),(995,262474119626695481120495026180),(998,3984951630217771237382),(1000,864780198695960640),(1001,1053962173263822902),(1002,16617074130405028361817667588107321348),(1004,869295343665283174),(1006,14228119617),(1008,1031441426146468003),(1010,69218936178212807294337126),(1013,8781695138458540515430),(1014,59380608016401),(1015,954852191243370580),(1017,14295572613),(1019,15369674885),(1020,1134996176338190460),(1021,572013784035156027),(1023,4612217497064990793783),(1026,8117526748223207784580),(1027,8560320671284265689221),(1028,1024085),(1030,8449626716386238996644),(1032,9445732875367754113120),(1034,7895963138110584709160),(1038,7933005281335362920544),(1041,117660697198678),(1043,14228095060),(1045,124259512311955),(1048,125904014688296),(1055,14610105065593773359110),(1061,68726456713257),(1063,60480052543526),(1072,8338752573518021681254),(1079,837758600931737658),(1089,1071978769655718014),(1091,64684615570178497856086024),(1093,17614238565688349123615164721960976390),(1097,77380476881335839741501536),(1099,463918595274227734),(1110,559606933059346431877024342143),(1111,9445872513899808006240),(1113,9224403481030506987717),(1115,50583374045189),(1118,1053962173263904920),(1121,106115691053182),(1123,9297978760649094578279),(1135,77379443782593027605930080),(1136,968380035039043728),(1140,106114751733918),(1141,163424709797464981081071755273),(1142,1783461189653897222),(1149,824242854313861161),(1155,137449826304132),(1156,572024229798043703),(1158,125905424031891),(1161,94019519832167),(1167,53332421566496),(1168,6510190624),(1170,1031432078150107238),(1173,391858252256043033),(1176,8389492795),(1178,262470491963644302907209203716),(1179,864796144299327633),(1181,14647012050793696116740),(1184,137454121869459),(1186,8560320664682497744916),(1190,9335106465120168443968),(1191,824228557710090313),(1193,1139527813981954144),(1194,15905824890),(1199,1031448573240443021),(1201,4362412057),(1204,1071982616738316390),(1206,9445732883617581105248),(1209,963870936511217766),(1210,104465886896230),(1212,8781668110260619231334),(1214,1031434826929193113),(1219,1139528917520162912),(1220,1157564200911634496),(1223,100616656568422),(1225,11274821639),(1228,53332018757652),(1229,47834460618772),(1234,101553827599752209413570576),(1237,125909316288644),(1241,794689),(1246,137454323122278),(1254,1022438076189417620),(1255,842273747377504358),(1259,138001259675772),(1262,15369314452),(1264,1062975420436652134),(1266,69822948237334),(1271,8523849836),(1279,8449581680390569140357),(1284,8560320698775009304709),(1285,14362271847),(1288,1031434826929193093),(1293,1024059),(1294,463904850171019305),(1297,436889300727308313),(1298,8449563641799851057254),(1301,328785314464317460),(1302,531457195314110505),(1303,104465886945443),(1305,118210252169369),(1309,436889298781020180),(1315,100616253915238),(1316,81919790981202),(1318,617050326775963684),(1319,21103888029793991583204930840321720326),(1324,4362584089),(1326,53332488560672),(1328,436895897998401561),(1329,70126036357782601903415398),(1331,50583374045204),(1332,4362412064),(1335,6510092336),(1336,104465886945382),(1337,128655344148651),(1339,6510092329),(1346,19607451722954899014019324377672318980),(1349,67626139820052),(1361,8389607521),(1362,8389402683),(1365,105565599539264),(1369,8523849820),(1371,1580821749363736642),(1373,67626139820100),(1376,109958075785283),(1378,137454323122339),(1380,995415928669397190),(1383,50583374045252),(1384,973066512181728217532037382148),(1387,257513593502785002412288671748),(1395,2576128491667288936085706539925510),(1397,69827377856604),(1398,7416352313939464454240),(1401,1031417784297619619),(1402,563017030879158357),(1404,139101106339898),(1407,589328677783647228240642326630),(1408,8389304340),(1412,70126147164364328548991108),(1413,59380607877185),(1415,1463728159052103746),(1420,46734143463429),(1421,1053962173263855674),(1422,4362584105),(1423,130299107868720),(1425,16979066938),(1427,55531042054180),(1428,1053962173263904832),(1438,69827176489022),(1447,68726725288021),(1448,69825901084731),(1452,53332018872345),(1453,963857191877664917),(1454,963870936712544405),(1456,6751976731729973157896),(1462,53332153114649),(1464,990910679573217442),(1465,572022027821768727),(1466,53332421550100),(1467,69827176489054),(1469,1053962173263708200),(1470,1031443076219478185),(1473,468400752277348360),(1474,572022030372134943),(1478,69827377815614),(1479,25692736069540179337207812),(1482,4686004451915929427988),(1483,35738087710761),(1485,105784551419031454325391380),(1486,46734747738132),(1489,6571758233337262296218131197403161),(1490,7121204404911619604625),(1494,117112149655684),(1498,12282150975),(1501,46734680629268),(1505,2147688455),(1512,743134073912107033),(1515,95668317397088),(1517,125908242702482),(1518,51682885672982),(1519,22541666254865),(1521,490949539156009030),(1524,1135035763589218428),(1531,463922444504834121),(1532,1062975419295498403),(1534,468404601037856803),(1535,106114550341728),(1536,137454658732236),(1547,6174711875),(1548,1139536613565079654),(1549,68727664713805),(1551,3837251568591855493145),(1557,76170222666413744814088265),(1562,531457195313979417),(1566,499956736397221924),(1569,8523849813),(1571,55531780341801),(1579,9335110973116701286563),(1581,391847256132993049),(1584,22542136057861),(1585,69827176546398),(1587,547234787291443061017828130841),(1590,495452589698654230),(1595,2109625640120602663034315274764292),(1606,959368986084155450),(1608,495449290224042025),(1613,141304157175935),(1630,14295531673),(1638,314470320990737138909272211462),(1647,1024091),(1653,3800421139085892444185),(1662,59380607361033),(1670,69825498669136),(1671,968391031162069145),(1681,1135000025904070780),(1684,8523849825),(1689,8560194579840548241553),(1690,69827377766485),(1695,1053968221517553861),(1697,69825901060151),(1707,1040509),(1714,68725986893849),(1718,14832083052),(1721,9224353939235515195555),(1723,15369183365),(1733,138554506059980),(1734,572013784035156041),(1735,137454121836691),(1743,15905824860),(1746,8449581680390569533588),(1751,11342651525),(1754,8449599696438547390597),(1756,1067482317055287450),(1758,328785314934104086),(1761,16845348956),(1771,139100435202102),(1779,531485236149411907),(1782,100616455266451),(1788,53332622934041),(1789,69823350890537),(1791,572010485164728345),(1800,1024077),(1803,137454121836757),(1809,13540207406371123019780),(1818,391847256401567769),(1821,57177826205703),(1822,15052975561944064507934),(1826,3800358068347996520473),(1827,59380608049219),(1831,12818325545),(1837,864780199165861952),(1845,11007107205),(1850,1024092),(1853,68726859563056),(1864,7084410014100092207265),(1870,138554371817693),(1873,463924643527991334),(1877,963858841145106578),(1884,35738087776297),(1885,9297996782744185085993),(1893,1024097),(1896,4353868498392762802198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2482633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f343db84db0a5d 0xa63f38885078e 0x196c3f388850f99 0x1401380090262) (w 0x9c32d83648057 0x2242019c005011a 0x9a021c1450856 0x116002808d08ca)) (q (w 0x1edc429804315f1 0x2264014835d0056 0x4c441b80230cb6 0x15600280270012) (w 0x25e40e984bf0539 0xd6c339809b037a 0x1b6438686f30e46 0x177c18c819d0d7a))) (q (q (w 0x154538898f045a 0xac3db85330066 0x226441b80230052 0x23436280270cb6) (w 0x241e380050262 0x39a014c3150047 0x1c413886701ee 0xa4405884d00ca)) (q (w 0x9c32d80331c8e 0x241e38005011a 0x136c291402b8046 0x22e442687cd11ee) (w 0x196c01580291016 0xae00483c7004e 0x11468680890f55 0x116434d86770fda)))) (q (q (q (w 0x1404680270cb6 0x8c1878881170a 0x2401488b91016 0x1e52022c0050d8a) (w 0x15644083310856 0x9441b7836d02d1 0x1e1c25f8d230ff2 0x19cc29f81bd12f2)) (q (w 0xc6435e87230e4a 0x8b42ef87f30616 0x1544338a71131e 0x23dc18788810dce) (w 0x213401980450f9a 0xac014880b1172 0x1b14013865b0046 0x160048005011a))) (q (q (w 0x2c9c62384590ee5 0x9c004800503ea 0x34cc4704005815e 0x8e38187d08013) (w 0x9e429804310d5 0x9e013818f14b1 0xa1a014c05510cd 0x1702015c0ef022e)) (q (w 0xb0422e40338216 0x1cec07c83028087 0x15631a87d0808b 0xf52032c46b0b21) (w 0x16cc002408980b6 0x24e1468004811b 0x13426686fb1c2d 0xeac1a24097800a))))) (q (q (q (q (w 0x169410180a38b9a 0x2be002828d009a 0xc3c38286e11069 0x3b2c37b865f015e) (w 0x3c55940af9aae 0x1343678e16801f 0x18c00740b5800a 0x17423b84b6801f)) (q (w 0x28ac09b83bb00ae 0x37456b40578212 0x337c3f18871126a 0x1e9c3278bfd1c22) (w 0xa3430982b51436 0x214202ec005061e 0x3b2c187805d1436 0xfcc3f2405d815e))) (q (q (w 0x179413640af878a 0x20ca061c74503d2 0x2c206fc8370d2a 0x1b6c06f820312aa) (w 0x3c44840df800a 0x214a007c6951112 0x9c04b800f12c6 0x34a4383828d0a12)) (q (w 0x1402e86db01be 0x9e2048e16801f 0x2741d585ad0ce1 0x169410180b10b9a) (w 0x222204bc005009a 0x1e840da852114ba 0x80c6cf80b081bf 0x143d08521106e)))) (q (q (q (w 0xf0405a831681c7 0x39e002828d012e 0x20cc3ed81b303c9 0x38e07180e7106e) (w 0x2aac05a888705b1 0x214c146888900c6 0xa3444483fd000a 0x38c4b180051d96)) (q (w 0x912007c05d001e 0x18c511867309e2 0xad402688cf0ab2 0x31c542405d800a) (w 0x17f406087f9037e 0x184c36587a700ba 0x128c5b840c1800a 0xb6416a8227093a))) (q (q (w 0x17342f5807f0756 0x1342d28a090406 0x2bc002407f800a 0x233c30b805c815f) (w 0x219c0018901015e 0xc3c01440af909a 0x4b403f80af025a 0x1b0c36788808053)) (q (w 0xfcc2fe8bad0182 0x184c026805d078a 0x134051405d800a 0x11ec0d040a3800a) (w 0x2be36b843d0a56 0x82c18c8c5b1201 0x1b4c19281531c2e 0x30a060c005009a)))))) (q (q (q (q (q (w 0x240408482eb0416 0x1fe40608be90172 0x2bc16c80f901e2 0x4b414686f70d96) (w 0x1341878881059a 0x233c5e8800510ce 0xa415a805d051a 0x219c096807f109a)) (q (w 0xeac0134029800a 0x25c2e685eb0782 0x1402685a50406 0xa43d08898804f) (w 0xc3c40b400f801e 0x17632f89310053 0x81c0ff8bad0d85 0x3b2c03fccbd002a))) (q (q (w 0x3c0268d5700ba 0xd34409405d800a 0x1dc440c87d7004e 0x2e63468004812f) (w 0x214c3ef834d1065 0x1407b86a68183 0x7044c9850c8187 0xca071c0c100d6)) (q (w 0x8417382eb0516 0x1c4382820b0d66 0x10c36188910ce6 0x21ac05a8bfd1cf6) (w 0x1f9c444865f1262 0x184c15a86cb009a 0x264c1a64043800a 0x54060806b0086)))) (q (q (q (w 0x10e06180b901c6 0x16b41ba85c30139 0xf046b686491a7e 0x30c05c804d016a) (w 0x1407b81cd0cbe 0x25c6ab804280e3 0x1872021c00f00ba 0x134465e84a90b8e)) (q (w 0x1164001890108f2 0x30c467861701ee 0xe00280b9109a 0x32f40a581eb1499) (w 0x233c30b80f70006 0xe05c884d0186 0x16c34380c71c45 0x7fc1238c3d0ff2))) (q (q (w 0x19443fb82d903d6 0x11645fe8c910d4a 0x1415a86171016 0x13415a800300fe) (w 0x2e442680f710ce 0xe00280c3119e 0x20bc05c8dfb1099 0x29dc44c405b9132)) (q (w 0x173c1ba8d3e80bb 0x192203fc005009a 0x27402485c30afe 0x192c34e86730e5a) (w 0x2f6c58e831900fe 0x2d436183c108fa 0x30c4678617009a 0x73405c884d057e))))) (q (q (q (q (w 0x3aec002801501ee 0xc44c805b00ba 0x219c41780b9109a 0x12001c00f0086) (w 0xe94002400f8c3e 0x12610180048087 0x1202dc5a70009 0x172c00240978b9e)) (q (w 0x3062e48004813b 0x12071c3ad0009 0x7fc00240e78cda 0x3fe103800481df) (w 0x12082c1fd0009 0x173400241238b8a 0x4c63358004825f 0x12099c97d0009))) (q (q (w 0x2342d141379412 0x51604687d48277 0x120a5c08d1745 0x257c002402d805a) (w 0x57e4a2800482bb 0x120b2c2ed0009 0x27fc00241699a7e 0x5c6584800482df)) (q (w 0x120bac1750009 0x2df400241839b6a 0x63e5fc8004830f 0x120c9c8b30009) (w 0x2f6c002419793ba 0x66e49280048333 0x120cecaf30009 0x101400241a18bd2)))) (q (q (q (w 0x6b63f280048357 0x120d9c5eb0009 0x23434141bb878a 0x6fe3448004837b) (w 0x120e0c5ed0009 0x2c4002404d809a 0x7264b480048163 0x120e8c5a50009)) (q (w 0x306400241d38886 0x75e6bb800483ab 0x120f0c8070009 0x289400241e598ae) (w 0x34e069800483db 0x120f7c90d0009 0x203400241f195fe 0x7de263800483eb))) (q (q (w 0x120fcc5d10009 0x4640024035806a 0x7ee1e980048233 0x120fec9e10009) (w 0x96c00241ff87ce 0x8163f080048407 0x12103c3f90009 0x2440024209958a)) (q (w 0x8362fe80048123 0x12107c2190009 0x176400242119b4a 0x1060208004842f) (w 0x1208dc11b0009 0x2343e342198ef2 0x87614c80048437 0x1210fc8310009))))))) (q (q (q (q (q (q (w 0x156c002422187e6 0x8be3a280048447 0x1211dc6ef0009 0x1dd4002423f8712) (w 0x9361a280048487 0x12129c08d09d1 0x26f400242599422 0x236046809e84b7)) (q (w 0x1204fc9ab0009 0x1b4c33840058016 0x8345d6825b0f4a 0x286c438400b83fa) (w 0xa8c0b98b6100c6 0x1bdc1878bff06ee 0x74c03586131d96 0x5ce1a382f50466))) (q (q (w 0x101c402853b0029 0x75c08b89070822 0x8c4005817301ee 0x355c1a382f505ee) (w 0xc7c16c41738006 0x28ec07e80db05f2 0x18c30b81b50272 0x1fe4165802a84bf)) (q (w 0x37fa132c2d901de 0x240407884ab0a12 0x20bc08087f9175a 0x6ec0498221041a) (w 0x134020804303fa 0x3dc0eb826484df 0x9bc467855d105e 0x74c0358257056a)))) (q (q (q (w 0x95c2ae882e84cb 0x233c0e9806b056a 0xd1c17a82310016 0x45c3fc400b84ca) (w 0xbdc118800b03ae 0x5cc132834705ea 0x18ec338400b8006 0x8345d6825b0f4a)) (q (w 0x5ce0fe81bb0442 0x37a011c0f10045 0x1b4c0b440df82e6 0x20a0e9c25b0956) (w 0x273c01d826b058e 0xee45e81270876 0x36e4441855f02cd 0x2eb4071803b0b5a))) (q (q (w 0xd44361847d03f6 0x65c18b86cf016a 0xee02680af02e6 0x22f2011c0f90045) (w 0x96c0e986d30a62 0x2bc01d80ff175a 0xee011804d01be 0x1f5c30a87551031)) (q (w 0x5cc01d808380d6 0xee01181971aae 0x2be02686d703b5 0x5a4298834f12e5) (w 0x8ba057c0af002e 0x2bc36985ad1c2e 0x20c026823101be 0x355c01d8173041e))))) (q (q (q (q (w 0x96c36783168077 0x75c16c80ef175a 0xee6ab803b01ee 0xb6407788fb0ff1) (w 0x213430180f703ae 0xec44c8173041e 0xe0a001c0030016 0x184c220400b8412)) (q (w 0x20e37e82088077 0x1bdc0d981d10145 0x2be38080028147 0x21b44548d290169) (w 0xdfc1be87ff1256 0x2154365881b0702 0x255405840b5815e 0x38e30b8c1e81bf))) (q (q (w 0x227406f81279072 0x1b6c1bd837d0366 0x124093889c81bf 0xdec1be80938126) (w 0x2d4057881b01be 0x9c051888481bf 0x6cc44e80e31072 0x206c1bd837d0e02)) (q (w 0x24c06f80b5015e 0xdf41bd881b016a 0x4644294027815e 0xe2c58f80968127) (w 0x28e22c8387056a 0x13640ea8131082d 0x2be29981fd03f2 0x88405acbad03fd)))) (q (q (q (w 0x2a06fc1bb041a 0x4c40b4847b1282 0x4dc02480b10336 0x2e01a804d03a2) (w 0xc5441b80a31111 0x2d2051c03b0f42 0x2c05180ef01fe 0x204a051c04d01be)) (q (w 0xc54005881914ee 0x1e84049400b8146 0xc0058489062a 0xc543d088848017) (w 0x2c40d80271172 0x8740fd825a8017 0x28e0058027806a 0x39c098879b1801))) (q (q (w 0x28e01a804d0146 0x83c01d8c1f1071 0xdec1be8173113a 0x28c00580031036) (w 0x39c0988c008017 0x1b1418786448147 0x37e05c800a816b 0x37c41c8dfb10a9)) (q (w 0x2d600180b5110a 0x3bc551802b06f1 0x3dc0eb86db05b2 0x2d400580031172) (w 0x3bc0a3837881bf 0x227416c861703d6 0x3dc03581d70562 0xc44280c30172)))))) (q (q (q (q (q (w 0x2d406f80e38016 0x10f4295858e816b 0x20c0b7841081bf 0xa041c47b1056) (w 0x21b2093cecb1172 0x22e432f893100e2 0x49c05a800b0006 0xc940dd804680e3)) (q (w 0x4de11581c8824f 0x286c187811710dd 0x75c16c82f701de 0x2c00188b901ee) (w 0xe03880b5068e 0xe00180e300e1 0x952038c8151065 0xa05ac691052a))) (q (q (w 0x13470b40e3862a 0x24a0a3c003006a 0x4c41ff416794de 0xad40b3416f81ce) (w 0x2c0a380b900e2 0xa038c0e30006 0x2d20b3c00b130e 0x10440f88227020a)) (q (w 0x30205ac1d1082a 0x5bc05881c10072 0x254c02681d1016a 0x2c29984db0306) (w 0xc4c1d1806a816b 0x3dc0e6823f027a 0x2bc0b383c1016a 0x38c001800b00e2)))) (q (q (q (w 0x134098837480e3 0x2d623d81fe815f 0x11f40cc80e700fd 0x3dc01a84ab0176) (w 0x2e405780b502d2 0x26cc4a6407f8016 0x2e41e080af00fe 0xc00581470186)) (q (w 0x33a03fc07101c6 0x37c21e8083038e 0x1fc26d8177047e 0xc005804d00e2) (w 0x1c601a80a28017 0x2c00180b5004e 0xefc53181be8007 0x402005c04d0376))) (q (q (w 0x2c2013c04d0376 0x4740a6407f8092 0x78403784e111d2 0xe0c375820d01e6) (w 0x8ac113812f0e56 0x1340f681ef0092 0x1f7444c406f8006 0x9e013800a8107)) (q (w 0x232051c5e5026d 0x19cc3df40b1847a 0x1343f5800b016b 0x2d3c43b40bb8376) (w 0x146c31540c39262 0xc47b80b1105e 0xc325830f0186 0x1be0e8806f00fe))))) (q (q (q (q (w 0x192c28c8abb15e9 0x2c6097809d0716 0x2662061c0030889 0x24ec07481f30932) (w 0x220451685dd0a6e 0x95c15a8bfd061e 0x112473a880b109a 0x30c28d85d5182e)) (q (w 0xc3c42840c38d96 0x1bc0618867154a 0xe2c04b406f862a 0x13405886028187) (w 0x92a058c0030f6e 0xc0f681ef044e 0x7440268049025e 0x1bc0e880490162))) (q (q (w 0x191c02e884c8163 0x2c4001806f0f6e 0x123c23681fe8163 0xe2c00187b70a36) (w 0x1d3a067c0490336 0x2ec3b38891116e 0x2ff42ea84490bba 0x2c8c30982b5145a)) (q (w 0x1b2c00187b70a36 0x33c41b87e7110a 0x14dc5168b228177 0x2c645fe85d51276) (w 0xad452e81a90372 0x20dc05d803b1112 0x1edc28d88850fce 0x26cc36580cf0006)))) (q (q (q (w 0x2ec4d988528177 0x4ba037c0b100de 0x2c07785ad07ba 0x6ec02681ad0fd6) (w 0x2c623f81fe8017 0x22205dc4f90a71 0x230c0a940898726 0x1bdc0c58129019f)) (q (w 0x1fc32589ee81bf 0x95c13880be81c7 0x22041668331011a 0x192c11e86c5061e) (w 0x744097838b00fe 0xc47b8049009a 0x23643388b91016 0x23dc04680ab1131))) (q (q (w 0x293a046c00301c6 0x14142298b830d2e 0x18c51583d70112 0xef45cd8027119e) (w 0x1e7c3e180571202 0xfec5ef81a50eba 0x1b141ae80e504ae 0xc47b88b91016)) (q (w 0x1fe202bc867109a 0xc3c2b7888104ba 0x91c155862e8113 0x83404481eb01de) (w 0x198409f4089809a 0xcc40548271071a 0x233c58c81950153 0x15c12b82b50112)))))))) (q (q (q (q (q (q (q (w 0xc47b88b91016 0x355c0418867109a 0x15e0378003011a 0x93469980cf0ce1) (w 0x12409784330dee 0x22603f81d1009a 0x1bdc046c8090061 0x1eda05fc0030157)) (q (w 0x15c05f80cf9012 0x65a05fc00300de 0x22604486030116 0x6940a28a2d0329) (w 0x1e9c0728bdf15ae 0x95c45c880b17fa 0xc15a86cb11ee 0x38e4338089109a))) (q (q (w 0x54c1c58e9d0181 0x240428488c3159e 0x137c00580df02aa 0xc47b804d0376) (w 0x20bc0e786f70112 0x128c103400b81c6 0x2f429e8157082a 0x11344b680190b1e)) (q (w 0x2f6001806d09aa 0x49c0f48a7306ed 0xbac174820b0632 0x9da06fc6f7009a) (w 0xcc085808504c2 0xe2c04b864b01be 0xaac27a899b173a 0x240423782d901b6)))) (q (q (q (w 0x22e4405804d017a 0x22045168b19059a 0x20bc37b81cf061e 0x2c4678bfd01c6) (w 0xad443388f70d96 0xc12b8089109a 0x3f441f82e88067 0x184063814d1276)) (q (w 0xb5c12387f9009e 0xcc0f580ef01fe 0x2c4678b1917fa 0x73c1878881059a) (w 0x22e440580e3105e 0xad436588f704ae 0x219c044884d0006 0xb742de86868017))) (q (q (w 0xce3658501134a 0x91432883d11615 0x144c24982e30eda 0xb3c2ea80e10196) (w 0xcc58c816d1276 0x1e0c3da87cf04ce 0x23b43b3875d0ec6 0x2c7416182af034e)) (q (w 0x1b3c361846d14d2 0x1e843a88bfd1102 0x213415a800b1132 0x22e443382570112) (w 0x15c05f88f71016 0x2e0378003009a 0x22ba019cb190151 0x1d6202bc03501ce))))) (q (q (q (q (w 0x2c8c0b181d1009a 0xc18a87b70652 0x1342ed40618016 0x250404840898092) (w 0x3a440324091806a 0x14b421e8733126e 0x2441c1820d001a 0x28c189826d0112)) (q (w 0x39c098806102ee 0x134024807f0336 0x1bc0058315006a 0x1d9c0f98052801b) (w 0x42c5b9821b0276 0xcc44f280f502f6 0x2244237831310d6 0x1b1401382b517fa))) (q (q (w 0x58c1fd86130fce 0xc3db8329106e 0xc4c019886a804f 0x1f9c41b80271112) (w 0x1edc1948163110a 0x2c18a800d0006 0x1c6405a8730804f 0x5dc01a852d087a)) (q (w 0x8d411d40338c26 0x2ca2023c5ad008e 0x5dc02b88370066 0x163c17787308067) (w 0x5dc01a852d087a 0x49c2f1804680a7 0x1aa023c177015e 0xd421e87331c9e)))) (q (q (q (w 0x3ae458d406182ee 0xcc0308b7b0fa6 0x5dc02b8313008e 0x2c18a800d004e) (w 0x204403b400b80de 0x3637b86d7087a 0x9e02685e50cd1 0x34a019c33f1025)) (q (w 0x2d72023c22300f6 0x8b410781970342 0x6ec1df86fe80cb 0x15ec4678901089e) (w 0x146c0da8a6114ce 0x1be00188f701ca 0x134c118868f0ff1 0x98c13a40778342))) (q (q (w 0x192c0f5874b0e9a 0x52c060812f0f1a 0xb944cd8b9d0716 0x13430982b50f4e) (w 0x20bc42688b91016 0x23dc23781bb078e 0x24043fc80c70006 0x394106807712e6)) (q (w 0x2134037800311ee 0x1be6ab882f00ca 0x1bc46786130c35 0x1946ab882f109a) (w 0xc76580aa80df 0xc067407780de 0x107203bc00b00ee 0x8343fc80cd04ae)))))) (q (q (q (q (q (w 0xbd4118820b05ee 0x28ac467407f868e 0x39417b80fd00fe 0x180c417884d068e) (w 0x194037807711ee 0x25d2037c00b0006 0xc01887ef06de 0xc018824903ae)) (q (w 0x9b203fcc4300ef 0x8c431281e90c86 0x6ec0f187f901de 0x26404d81d7009a) (w 0x64418787d90396 0x370c483408980ee 0xbd417b8231022e 0x224293807f068e))) (q (q (w 0x1eda03bc1d700ee 0x20c03b80031886 0xc5a03fc0770006 0x33a041c11704e6) (w 0xc5a044c00300ee 0x20c3fc823105e2 0x1dc03f808903ae 0x252037c00b00de)) (q (w 0x19203bc51b02d6 0x1e840d74047808e 0xc18a87b70a96 0x1f9c03b8b2280cb) (w 0x1de3db87dd110a 0xbdc60086f50475 0x9a448381171282 0xd4026871302ea)))) (q (q (q (w 0xc4c10681d50376 0x664430890680ff 0x1c64098809104da 0x1dc013831300fe) (w 0x19403582b50c26 0xc54001804d0176 0x2c023803504b6 0x1bc10681d50376)) (q (w 0x4bc0488198804f 0x39424940658182 0x1de00187b70a96 0xb6422d81170331) (w 0x22611888ac80ff 0x66448380530626 0x7dc03f80ed090a 0x1941c5807709be))) (q (q (w 0x1340dd820d004e 0x96c23683150006 0x9e005806f006a 0x1de3db8b590a95) (w 0x1fc0cc8d8f09c1 0x9c03b804d05b2 0xc5401a825b08da 0x2924001800b00de)) (q (w 0xd412d846d0a36 0x1bc00183150f6e 0x33343df809680ef 0x1244206851303d6) (w 0xe2c1c6873d17be 0x1aba048c0e50926 0x1c405883eb09ca 0x2440bb80570e32))))) (q (q (q (q (w 0xa4c3d088850fce 0x11c01d854b0066 0xd412d846d004e 0xc00583150f6e) (w 0x25603b806f009a 0x299c2d6838f0385 0x5dc04a8509054e 0x39444287e70122)) (q (w 0x152c01982930f42 0x11b418a87b7009a 0xec001803504b6 0x11c013806f00ee) (w 0x30c24940338016 0x396a01dc0db05ae 0x22602682d90112 0x8cc17b802f06b5))) (q (q (w 0x66416b8ded022e 0x11c00187dd0112 0x291c0a08052805f 0xb642b78e5b090a) (w 0x7401a825b0006 0x15f4398401d862a 0x37b403f87190bc2 0x96c0cc82d70246)) (q (w 0x1c2029c177006a 0x14c04b801d00c2 0x5dc02b83af00ca 0xcc0eb8313005e) (w 0x96c023802700ee 0x1340378035062a 0x2092001c00b0006 0x2e47b88c51aca)))) (q (q (q (w 0x7635e805b1801 0xcdc19c82bb0221 0x19ec08a8c1b0d36 0xa013c6db171a) (w 0x17e4013402f9a86 0x219a013c0030cbe 0xce45c880b015a 0x1240fa40478006)) (q (w 0x3c0248008809b 0x14e26781868013 0x219c02981bd11ed 0x22e440584af0012) (w 0x14ec27d820880a7 0x1fe4077818f086e 0x59408d80f901e2 0x2132030c04308f2))) (q (q (w 0xce00188f70066 0x175401982db0225 0x146c072813518c2 0x2134300806111ee) (w 0x20bc36381b500a6 0xf1c2578ecb1172 0x11542bc40338006 0xc45c880b0a8e)) (q (w 0x13435e858680a7 0x23da026c049040a 0xb6402680db0d02 0x3b2c01989010092) (w 0x4e433e88ea80c3 0x22e416f82eb0a92 0xc0848215036a 0x21344808867118e))))))) (q (q (q (q (q (q (w 0x6d402940658006 0x247c490843480a7 0x4d406e87470482 0x3f41878881056a) (w 0xd1c17a82f70416 0x2134300806500a6 0x20bc48081b500c2 0x282c765880b1172)) (q (w 0x80a019c0030066 0x14e26b807b038a 0x115c030c0eb10cd 0xcc76586c700a6) (w 0xe2c4cc40538006 0x27c10f812f01b6 0x3c02481ef1cd6 0xcc02088f7109a))) (q (q (w 0x8f403040659d96 0x1fec00140618006 0x1fe40ef820080df 0x1bc1a3863505ea) (w 0x19411e806103ae 0x10447b830f1102 0xcc0298ecb1202 0x230c0cf40338006)) (q (w 0x16fc03688df070a 0x11e412181f90dee 0x1424559805389b2 0x8e2030c03302ca) (w 0x7a40b0872d0692 0x196001863d0c6e 0x1be1f6807d0b29 0x1940378463002d)))) (q (q (q (w 0x11f40cc80f9031e 0x6ac02286c10d7e 0x13640fc8043042e 0xb6200bc6f7009a) (w 0x116108847d0332 0x12c6ab829b002d 0x186001803300c2 0x1846ab80330155)) (q (w 0x25b4006853c80c3 0x73c26f806d0b1e 0x2aa006c0330dee 0x1846ab80330082) (w 0x3bc17e818e80c3 0xad407c80f10ff2 0x213433d85f90432 0xcc02184d9009a))) (q (q (w 0x3ea021c00300c2 0x82c1798259019a 0xcc4433815f109e 0x19ec3738b3d0632) (w 0x124187888105b2 0x10c47b80e5001e 0x1360018061105e 0x1aac3c8814b0925)) (q (w 0x1a744d286610f62 0x19ec15a84fd0f4e 0x134426860117be 0xf1c02188f701ca) (w 0x20bc45c880b0066 0x1b0a021c00300c2 0x16c36980450936 0x12c00b853117d2))))) (q (q (q (q (w 0x1840fc84d900a6 0x5e00180330086 0x1e2022c4d30989 0x334022890108de) (w 0xb461a80fb01a2 0x20bc47b80e510ce 0x5245ee402d801e 0x29c07e846f02fe)) (q (w 0x2411482f71202 0x1b1c0198747005a 0x20bc00b88f701ca 0x184187888105b2) (w 0x3c0248d331186 0x52a004c0030086 0x31dc2498b9d161e 0x1e9c27a81dd0e8e))) (q (q (w 0xbd415a88810416 0x21340238347061e 0x23dc07285f90012 0xf1c4178043002e) (w 0xc03088b91016 0x1c48488668013 0x2418788810dce 0x21a00bc00300c2)) (q (w 0x214284817d01d2 0x2b9c2fa858d0166 0x1a743518661089e 0x14fc2a681dd0e8e) (w 0x240459e8c630666 0x213446382b5103a 0x19ec2fc86e7002e 0x10447b830f1102)))) (q (q (q (w 0x137c03088b91016 0xc0198009039e 0x2746c586f8802f 0x27c271836b0abe) (w 0x80c5768005004a 0x3c02481ef00f6 0x1bdc0e784df000e 0x104006804b0066)) (q (w 0x160018009002e 0x54415582d70339 0x1be429f8bdd01fa 0xb2414a8291051e) (w 0x1432988c306ee 0x10447b800d1202 0x137c0e780170dee 0xcc03086c70012))) (q (q (w 0x133c63340058006 0x2623c81650236 0x6d46f38bc303b1 0xc2fc867b0d8e) (w 0x1200bc2b5001b 0x2eec3d94005862a 0x9fc1408142804b 0xe74352402d8006)) (q (w 0x11642fc8be31242 0x43476840338006 0x13ac3ae8e3c8083 0x2bac15482bb031a) (w 0x1b6c08a8b3d16ee 0x2ada021c0030cbe 0x16fc43c4045804a 0x1ad41f786f8808f)))))) (q (q (q (q (q (w 0xb841738ea30632 0x17fc36383b70ed6 0x31b4480404b8006 0x12a026c003119e) (w 0x21344808673042a 0x14e00188cf118e 0x163c4b68ac90a79 0x56a030c06d09aa)) (q (w 0xbc4404065800a 0x1be6ab8315061e 0x1de002830f10e1 0x355c03cc31510cd) (w 0x286c03b406f80de 0xc4083804680ef 0x1c1470885270d62 0xc3c4368e750cbe))) (q (q (w 0x17e43638005007a 0xa400186f700ee 0xa60378a1b1d96 0x12844908ab70191) (w 0x220461a8747036a 0x164363806f061e 0x19422c803f1582 0xc00285f90052)) (q (w 0xfe014831b062a 0x12e2023c23d01d5 0x16637b86f90a7e 0xc6402c86730099) (w 0x24041db81091c6a 0xc3c44086c7000a 0x494265404d8006 0x1be435f834b05b2)))) (q (q (q (w 0x1bdc002803d071e 0x166001806f00da 0x132c1e180a10249 0xf435f86d305b2) (w 0x1de001806f000a 0x18dc00d83af012d 0x1454009805b0816 0x1b402c80770906)) (q (w 0x2204166804d0b7e 0x22e44268049061e 0xd7400286f7007a 0x1bc014803f00ca) (w 0xc2009c3150006 0x22e42b885bf015a 0xd7437b803d1016 0x4c0378029007e))) (q (q (w 0x1e418a8003000a 0x13b435d40138052 0x24ec2ab85a108e2 0x1d7429b80e90f86) (w 0x15ec04781851116 0x1d1c2ea84490ae6 0x12bc65e88270a36 0x116402485f90d8e)) (q (w 0x2e4035401b8006 0xa410088268053 0x2204166801b1202 0x1b94467880b1172) (w 0x124187806f000a 0xfe765801300d6 0xcc224808f0f55 0x1d42b988c30a82))))) (q (q (q (q (w 0xa441384e10a36 0x24041db87470082 0x220422c82cd0036 0x14467880b1172) (w 0x1ac18785f90d8e 0x3b2c01f83150006 0x23200dc01300de 0x4c0358049197a)) (q (w 0x1cca014c06f0dee 0x73c1bb88e90abe 0x2e92019c06b0dee 0xd2c461812b0116) (w 0x32f403081ef0066 0x1ac0248315039e 0xf403786f70026 0xc00d8029000a))) (q (q (w 0x29cc12781e88067 0x230c23380c4807f 0x5c40ae803f06ee 0x1b5c6d78be90ff2) (w 0xa401986bd0da6 0x73c37b8cbd062a 0x12403780050036 0x4c03581ef061e)) (q (w 0x219c76580288037 0x11a00dc01b062a 0x1e4001801b1d96 0x64c25440299d96) (w 0x73407780ff175a 0x5407b8cbd09b6 0x4c37b808d0067 0x14a01fc06f0052)))) (q (q (q (w 0x73c002803d00c2 0x4c11e8033007e 0x6c03780290dee 0xfc03c83150006) (w 0xc20a88928027 0x20f400b881e8037 0xc542b64017800a 0x944136819c8053)) (q (w 0x1fcc07887f9044a 0xc3c024831508f2 0x4c470809b032e 0xcc0f380308067) (w 0x20bc46783a908b2 0xfe0018005062a 0x4c417825f1099 0x34a401f8315002e))) (q (q (w 0x363441140178052 0x146c06d872e807f 0xc641a1803105b2 0x5c519811f1a1e) (w 0xa40098005007a 0x34a4032803f0006 0x186c00940178006 0x2a014c0030bf2)) (q (w 0x1fe422c87f303ce 0x1ac0cb8069019a 0x20bc46781b51b7a 0xbdc07e8005062a) (w 0x5c7658013068e 0x3f427b82f48017 0x3b2c411806505ee 0x4c00b83471466))))))))) (q (q (q (q (q (q (q (w 0x3232005c0030016 0xc3c0cb80691436 0x129a00bcd570026 0x48437c85810b06) (w 0x8dc5d68291053e 0x1bdc16c80ef01fe 0x4c1a382f50016 0x604090403f8006)) (q (w 0xfc0788b5b1d56 0x16fc009834705ee 0xc0058005007a 0x120a00bcd57002e) (w 0xfe001806d00be 0x355c37b80170119 0x3bc01c40178016 0x32f426d802b0432))) (q (q (w 0xae005801301ee 0x4404f823702e1 0x48417a86350522 0x73c0158d57068e) (w 0x1400b81d7000e 0x1e001800b0026 0x140038029119d 0x30ac0038032802f)) (q (w 0xc544678017109a 0x2c1ae8013000a 0x112014c003000e 0x253c3a38b9b0976) (w 0x1b9c59e8c63066a 0x220406d867b0bf6 0x65c45c88cf11ee 0x4c0028315061e)))) (q (q (q (w 0x1600180070016 0xc5400380171099 0x2c1ae8029000a 0x225c4804005800e) (w 0x19407e820b007e 0x1bdc17b82f5062a 0x2c0098005068e 0x23da002c003000e)) (q (w 0x2c009874101b2 0x1c00280650056 0x19406c80128017 0xac0058031000e) (w 0x9a002c315000a 0xaec2a8833b19d6 0x1ab450d8c63005a 0x1b6c69a81150086))) (q (q (w 0xc36687e70cf6 0x24c44c4007800a 0x8a005c0051aae 0x2c0cb830b0412) (w 0x146ab8899006a 0x3f45da8b3c8017 0x94c09a8a8b10a6 0x1f9c44281b50a36)) (q (w 0x1dc400587b701ca 0x2c8a009c0050006 0x1dc40038603005e 0x5e002800b0f6e) (w 0x6c420184b10269 0x1d1c5bb87890eae 0x1b9c25d8715172a 0x4c00b88531646))))) (q (q (q (q (w 0x1c30188850d9a 0x1edc3b880e5004a 0xc33d85f90016 0x4f42734007800a) (w 0x1efc005c005006a 0x4e00185f90cf6 0x1ebc248851300a1 0x5e00184610d56)) (q (w 0x39145c782130a21 0x194400b8a2b0e7a 0x1e9c351869d004a 0x1edc07284fd17be) (w 0xcbc44c800d0026 0x1c41b8d57056a 0x22143f3867b0bf2 0x1e8400280030ee2))) (q (q (w 0x62003c0050ee2 0x14049400d8346 0x3c404f86c28027 0x4c0cb87f30616) (w 0x147658899006a 0x1d1c0ee89348027 0x247c0818b230006 0x24843f388851122)) (q (w 0x3b2c44c81b518c2 0x19c09c4017800a 0xf44448a3b00c6 0x20dc00b84790012) (w 0x1440c81b50026 0x18646fc40098006 0x29745ba813500e6 0x3945b689210a36)))) (q (q (q (w 0x1c00487b7036a 0x17e43638819110a 0x22f2004c0050006 0xd400581310036) (w 0x14003898900ae 0x4e26c81868017 0x22242df81071121 0x17e43638885007a)) (q (w 0x212a00bc003000a 0x6ac41b80db0e92 0x5c1e384d90026 0x142429480510f5e) (w 0x1c2c35886dd0dbe 0x2c44c865f0e0a 0x17e440c8885000e 0x2e00180050012))) (q (q (w 0x4c438c850901a9 0x15c00d8b29003a 0x2c0444c80351312 0x2400587b701ca) (w 0x1e0028819000e 0x1a004c1971099 0x1e84003400b9366 0x1f5c40d875a8027)) (q (w 0x1c009800b06ba 0x2e09680078006 0x4e00384dd0355 0x240028ecb00b9) (w 0x2600380f71d96 0x24a00bc0b9000d 0x3dc26e821100fe 0x6600380050012)))))) (q (q (q (q (q (w 0x2600281190011 0x2442981d700a9 0x17e4352864b02ea 0x5c0088837056a) (w 0x1c00c888908b2 0x264d980050006 0xbaa00cc01700d5 0x1acc3d58a1d0312)) (q (w 0x33f466f87051c22 0x19d433e82150e3a 0x17e432f86c70d3a 0x760018019056a) (w 0xb640778635120d 0x74429802383ae 0x1f9c442801701ee 0x1c0048d57002a))) (q (q (w 0x1444c80050006 0x1fc1808754803b 0x1c2c28484a71326 0x1b1c00484db0cbe) (w 0xc00b85f901ee 0x345344025800e 0x204052844f0ad6 0x19ec64d88670d46)) (q (w 0x3dc0e684db065e 0xafc00b85f90012 0x1c00e80250032 0x53a006c0050006) (w 0x69c0d1876715a2 0x8402782c314d2 0x136c10a85530e3a 0x17e407b86c70012)))) (q (q (q (w 0x22e44058019057e 0xc003801d004a 0x6401188668033 0x3dc004800d002a) (w 0x1c00e8025002e 0x1c404e400d8006 0x129c4e680110332 0x344a985330026)) (q (w 0x136c07b81cd002e 0x2600380030012 0x3600480050f6d 0x2ddc5ee83e30e4d) (w 0x1a74330865115ce 0xad42fc867b052e 0x2222009c003001a 0x1444c4015800a))) (q (q (w 0x660028852802f 0x32008c0110005 0x17e4001401d8a4e 0x9610a80028047) (w 0x1212013c0051121 0x124400640298012 0xb6070800c8057 0xeba018c0e90019)) (q (w 0x3cc00340338012 0xf600287e68073 0x43a01fc0051109 0x19ec00140418016) (w 0x11636380028087 0xa023c67d0005 0x11bc006404d8cea 0x14e239800c809f))))) (q (q (q (q (w 0x3202ac5130019 0x4cc00340598a36 0x1764cd800c80b7 0xa02fca670019) (w 0x143e8406196a2 0x1965ce800c80c7 0x32033c0051651 0x514006406989ea)) (q (w 0x1be3a3800280db 0x1a039c9130005 0x2fdc00640759b5e 0xca400640778006) (w 0x1ee00480d680f3 0x35ca03eca33000d 0x18d400140098012 0x253c001407f800e))) (q (q (w 0x2160eb80068103 0x1a043c4930019 0x1472d408983de 0x524006408d800e) (w 0x2e0058500811f 0x1a048c3e5000d 0x2f5c0034093814a 0xde01b8006812b)) (q (w 0xa00fc01f0005 0x774001409982f2 0x28600283168137 0xa045c08b000d) (w 0x20c0034003918e 0xec0064005800a 0x2145178906800f 0x7600e8e74801b)))) (q (q (q (w 0x22c0cb4017802e 0xee00e884d003a 0xb402880550055 0x1e0c3a7826700a6) (w 0x945fe87670042 0xc4338047009a 0xae40118e3b047a 0x69c00e88b90586)) (q (w 0xe00b803b14d2 0x1b0c039807b0619 0x1403e82f5013e 0xbfc4eb8003010a) (w 0xc6400e823d00f2 0x28400b803b163a 0xac23682088007 0x1d410f806301b6))) (q (q (w 0x224001803500b2 0x22410f400582b2 0x19a00ec159002f 0xd438c81310036) (w 0x2c8c017817700ae 0x8600180050032 0x27404b800f0065 0xe404f80210e2e)) (q (w 0xbc0bb8057003a 0x12404480031646 0x16002801902b2 0x794040822904d9) (w 0x16c0ce838b002a 0x2340278225010e 0x140cb803701b6 0xc0ac83130092))))))) (q (q (q (q (q (w 0xc04c8b22800b 0x36c015400f800a 0x824077846d05b2 0xd402c807f120e) (w 0x214002823d0006 0x91a00ac00f0032 0x7ac01387150026 0x8c16c80931646)) (q (w 0xad401e803f0006 0x540078019000a 0xc6403e80268027 0x2c8c1c5806100ba) (w 0x36c04680ef031e 0x8c02187bf0026 0x3c00c80050006 0x4404a80908027))) (q (q (w 0xa404e835f016e 0x27c077806700e2 0x241c10480570036 0xc01a817700fe) (w 0x640428005047a 0x160098015001e 0x192c1cd804d0d39 0x17c032800700aa)) (q (w 0x1d441578879009e 0x120c1b481b7034e 0x5dc01a83610632 0x8c15c8a6f0006) (w 0x1e06d800500f2 0x13c03280690f55 0x375c42f806f063a 0x27c00387df10aa)))) (q (q (q (w 0x69c00b80db0072 0xc642418369036e 0xc4c044803506c2 0x29bc03c817700d6) (w 0x3400180050572 0xc01a806b0112 0x1415c83610632 0x12c3b1800a800f)) (q (w 0xabc339887911da 0x6dc00f80251d72 0xd8418c848306d2 0x29bc0018177006a) (w 0x8c0038e3b00f2 0x1da005c0050572 0x24ec016806d011e 0x23c25a400d809e))) (q (q (w 0x3400080310082 0x1bc5cb88ed0eee 0x217c428804f0136 0x6dc0d3800b10aa) (w 0xc64241804506d2 0xc0bb803506c2 0x1c71d807914de 0x600282b90046)) (q (w 0x6c17a8009120d 0xc4c000808500fe 0xc642418007047a 0xae4537817706c2) (w 0xc01a800500f2 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h14 h22 h28 h44 h56 h58 h60 h64 h89 h90 h92 h94 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3926,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 Z904 90),(R u37 Z1885 37),(R u60 Z2656 60)⟩,⟨⟨Z190,Z4063,Z190,Z190⟩,(R u7 Z1137 7),(R u121 Z2106 121),Z2817⟩,⟨⟨Z496,Z4145,Z496,Z496⟩,Z1463,(R u101 Z2317 101),Z3158⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1678 1) 37),Z2465,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3949,(R u1 Z38 1),(R u1 Z38 1)⟩,Z943,(R u37 Z1910 37),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u71 Z330 71),Z4082,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),Z2158,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z535,Z1557,(R u14 Z2345 14),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z751 71),Z1750,(R u57 Z2503 57),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z369 71),Z4103,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1201 56),Z2214,(R u121 Z2942 121)⟩,⟨Z576,Z1583,Z2383,Z3306⟩,⟨Z777,Z1813,Z2573,Z3756⟩⟩,⟨⟨⟨Z160,Z4043,Z160,Z160⟩,(R u22 Z1028 22),Z2033,(R u56 (R u22 Z2769 22) 56)⟩,⟨⟨(R u14 Z447 14),Z4121,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1355,(R Z2270 u124 124),(R u57 Z3112 57)⟩,⟨(R Z625 u5 5),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2420,Z3352⟩,⟨(R u65 Z843 65),Z1848,Z2627,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z913 u86 86),(R u101 Z1891 101),(R u56 Z2660 56)⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z4067,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u7 Z1148 7),Z2122,Z2843⟩,⟨⟨Z503,Z4151,Z503,Z503⟩,(R (R Z1471 u30 30) u157 157),Z2329,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1704 65) 101),Z2477,Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,Z948,(R Z1931 u166 166),Z2700⟩,⟨⟨Z334,Z4087,Z334,Z334⟩,(R u56 (R u22 Z1186 22) 56),(R Z2167 u122 122),(R u57 Z2920 57)⟩,⟨Z544,Z1562,(R u14 Z2349 14),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u14 Z762 14),Z1754,(R u121 Z2523 121),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3993,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z999,(R u101 (R u71 Z1997 71) 101),Z2748⟩,⟨⟨(R u1 Z389 1),Z4107,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1231 u86 86) u120 120),(R Z2221 u123 123),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z583,Z1588,Z2389,(R (R Z3316 u120 120) u124 124)⟩,⟨Z794,Z1819,(R Z2588 u122 122),Z3820⟩⟩,⟨⟨⟨Z164,Z4049,Z164,Z164⟩,(R (R Z1070 u69 69) u86 86),Z2055,(R u22 Z2773 22)⟩,⟨⟨(R u14 Z458 14),Z4129,(R u14 Z458 14),(R u14 Z458 14)⟩,(R (R Z1364 u28 28) u155 155),Z2276,(R u57 Z3123 57)⟩,⟨(R (R Z649 u69 69) u78 78),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2433,Z3384⟩,⟨(R Z859 u89 89),Z1864,(R Z2644 u123 123),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u101 Z1898 101),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u7 Z315 7),Z4071,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1161 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2856 u120 120)⟩,⟨⟨Z515,Z4157,Z515,Z515⟩,(R u94 Z1530 94),Z2335,(R u94 Z3194 94)⟩,⟨(R u71 Z736 71),Z1726,Z2485,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R u65 Z65 65),(R u65 Z65 65)⟩,Z958,(R u101 Z1936 101),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z342 7),Z4091,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u22 Z1193 22),Z2188,(R u57 Z2924 57)⟩,⟨Z551,Z1566,Z2366,(R Z3258 u123 123)⟩,⟨(R u14 Z769 14),Z1761,Z2537,Z3691⟩⟩,⟨⟨⟨Z152,Z4034,Z152,Z152⟩,Z1006,Z2022,(R u56 (R u22 Z2757 22) 56)⟩,⟨⟨(R u65 Z422 65),Z4113,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1251 57),Z2253,(R u57 Z3012 57)⟩,⟨(R Z595 u92 92),Z1592,Z2401,Z3321⟩,⟨Z804,Z1831,(R Z2593 u122 122),Z3854⟩⟩,⟨⟨⟨Z182,Z4053,Z182,Z182⟩,(R u22 Z1080 22),(R u57 Z2070 57),(R (R Z2803 u86 86) u120 120)⟩,⟨⟨(R u90 Z476 90),Z4133,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1384,(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨(R u14 Z665 14),Z1641,Z2444,Z3390⟩,⟨(R u22 Z871 22),Z1868,(R u56 Z2648 56),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3945,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,Z1905,Z2676⟩,⟨⟨(R u71 Z320 71),Z4077,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),Z2145,(R u56 Z2875 56)⟩,⟨Z523,Z1553,Z2341,(R Z3205 u122 122)⟩,⟨(R u71 Z745 71),Z1732,(R u57 Z2490 57),Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3985,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,(R u101 Z1940 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z365 71),Z4099,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 (R u22 Z1197 22) 56),(R (R Z2195 u44 44) u171 171),(R u57 Z2928 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1572,(R Z2377 u78 78),(R Z3263 u123 123)⟩,⟨(R u14 Z773 14),Z1787,(R (R Z2565 u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨Z156,Z4039,Z156,Z156⟩,(R Z1021 u92 92),(R u56 Z2028 56),(R u56 Z2765 56)⟩,⟨⟨(R Z436 u89 89),Z4117,(R Z436 u89 89),(R Z436 u89 89)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2260,Z3105⟩,⟨Z599,Z1600,Z2411,Z3325⟩,⟨Z811,(R (R Z1844 u44 44) u164 164),(R Z2615 u179 179),Z3896⟩⟩,⟨⟨⟨Z186,Z4057,Z186,Z186⟩,(R (R (R u22 Z1101 22) u30 30) u150 150),(R u121 Z2093 121),(R u56 Z2810 56)⟩,⟨⟨(R u90 Z486 90),Z4139,(R u90 Z486 90),(R u90 Z486 90)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1659,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩,⟨(R u22 Z883 22),(R u37 Z1875 37),(R u60 (R u56 Z2652 56) 60),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3927,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z905 90),(R u37 (R Z1888 u5 5) 37),Z2657⟩,⟨⟨Z192,Z4064,Z192,Z192⟩,(R u7 Z1139 7),(R u121 Z2109 121),Z2821⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,(R (R Z1468 u30 30) u157 157),(R u101 Z2320 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1692 65) 101),Z2468,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,Z944,(R u37 Z1911 37),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u71 Z331 71),Z4083,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1182,Z2161,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z538,Z1558,Z2346,(R (R Z3233 u64 64) u191 191)⟩,⟨Z758,Z1751,Z2511,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z370 71),Z4104,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u56 Z1202 56),(R Z2217 u123 123),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨Z577,Z1584,Z2385,(R (R Z3311 u120 120) u124 124)⟩,⟨Z778,Z1814,Z2579,Z3757⟩⟩,⟨⟨⟨Z161,Z4044,Z161,Z161⟩,(R u22 Z1030 22),Z2048,Z2770⟩,⟨⟨(R u14 Z451 14),Z4122,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1358,(R Z2272 u124 124),(R u57 Z3116 57)⟩,⟨Z637,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2427,Z3353⟩,⟨(R u65 Z849 65),Z1853,Z2630,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,(R u101 Z1892 101),(R u60 Z2661 60)⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z4068,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R u7 Z1149 7),Z2126,Z2847⟩,⟨⟨Z509,Z4152,Z509,Z509⟩,(R u94 Z1475 94),Z2330,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z723 7),Z1712,Z2482,Z3613⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3954,(R Z61 u130 130),(R Z61 u130 130)⟩,Z950,(R u101 Z1932 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z339 7),Z4088,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1187,(R Z2168 u122 122),(R u57 Z2921 57)⟩,⟨Z545,Z1563,Z2356,Z3245⟩,⟨Z764,Z1755,(R u121 Z2525 121),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3994,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,(R u101 (R u71 Z1999 71) 101),Z2753⟩,⟨⟨(R Z410 u137 137),Z4108,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1232 u86 86) u120 120),(R Z2222 u123 123),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z587,Z1589,Z2392,Z3317⟩,⟨Z801,Z1822,(R Z2589 u122 122),Z3823⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,(R (R Z1072 u69 69) u86 86),(R Z2060 u120 120),Z2784⟩,⟨⟨(R Z464 u26 26),Z4130,(R Z464 u26 26),(R Z464 u26 26)⟩,(R (R Z1365 u28 28) u155 155),(R u37 Z2278 37),(R u57 Z3124 57)⟩,⟨(R u14 Z653 14),(R u94 Z1634 94),Z2434,Z3385⟩,⟨Z864,Z1865,(R Z2645 u123 123),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,(R u101 Z1899 101),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u7 Z316 7),Z4072,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u56 Z2862 56)⟩,⟨⟨Z519,Z4160,Z519,Z519⟩,(R u94 (R u90 Z1533 90) 94),(R u14 Z2336 14),(R u94 Z3199 94)⟩,⟨(R u71 Z739 71),Z1727,Z2486,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,Z961,(R u101 Z1937 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z343 7),Z4092,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u22 Z1194 22),(R (R Z2191 u44 44) u171 171),(R u57 Z2925 57)⟩,⟨Z557,Z1568,Z2367,(R Z3259 u123 123)⟩,⟨(R u14 Z770 14),Z1763,Z2541,Z3694⟩⟩,⟨⟨⟨Z153,Z4035,Z153,Z153⟩,(R Z1017 u92 92),(R u56 Z2023 56),(R u22 Z2760 22)⟩,⟨⟨(R u65 Z424 65),Z4114,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1253 57),Z2254,(R u57 Z3013 57)⟩,⟨(R Z596 u92 92),Z1594,Z2404,Z3322⟩,⟨(R Z805 u78 78),(R (R Z1839 u44 44) u164 164),Z2594,Z3866⟩⟩,⟨⟨⟨Z183,Z4054,Z183,Z183⟩,(R (R (R u22 Z1097 22) u30 30) u150 150),(R u57 Z2074 57),Z2806⟩,⟨⟨(R u90 Z480 90),Z4134,(R u90 Z480 90),(R u90 Z480 90)⟩,(R (R Z1388 u89 89) u92 92),(R u37 Z2294 37),(R u121 Z3138 121)⟩,⟨(R u14 Z667 14),(R u94 Z1646 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3420⟩,⟨(R u22 Z876 22),Z1869,(R u60 Z2649 60),Z3919⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,Z938,(R u37 Z1906 37),Z2677⟩,⟨⟨(R u71 Z321 71),Z4078,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),Z2150,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z525,Z1554,(R u14 Z2342 14),Z3211⟩,⟨(R u71 Z746 71),Z1734,(R u57 Z2493 57),Z3647⟩⟩,⟨⟨⟨Z87,Z3986,Z87,Z87⟩,Z969,(R u101 Z1941 101),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z366 71),Z4100,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 (R u22 Z1198 22) 56),(R Z2196 u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1574,(R Z2379 u78 78),Z3293⟩,⟨(R u14 Z774 14),Z1788,(R (R Z2567 u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨Z157,Z4040,Z157,Z157⟩,(R Z1022 u92 92),Z2029,(R u56 (R u22 Z2766 22) 56)⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,Z1341,Z2262,(R u57 Z3106 57)⟩,⟨(R u14 Z602 14),Z1603,Z2414,Z3327⟩,⟨(R u1 Z823 1),Z1845,(R Z2616 u179 179),Z3899⟩⟩,⟨⟨⟨Z187,Z4058,Z187,Z187⟩,(R (R (R u22 Z1102 22) u30 30) u150 150),(R u121 Z2096 121),(R u56 Z2811 56)⟩,⟨⟨(R Z488 u78 78),Z4140,(R Z488 u78 78),(R Z488 u78 78)⟩,(R (R Z1392 u92 92) u123 123),(R u101 Z2310 101),(R u121 Z3149 121)⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3446⟩,⟨(R u90 Z892 90),(R u37 Z1876 37),(R u56 Z2653 56),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,(R u101 Z1889 101),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z4065,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u7 Z1145 7),Z2112,Z2824⟩,⟨⟨Z499,Z4147,Z499,Z499⟩,(R (R Z1469 u30 30) u157 157),(R u101 Z2322 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1698 65) 101),Z2470,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u37 Z1912 37),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 Z332 71),Z4085,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u22 Z1183 22),(R Z2164 u122 122),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z540,Z1559,(R u14 Z2347 14),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u14 Z759 14),Z1752,(R u121 Z2516 121),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u101 Z2745 101)⟩,⟨⟨Z386,Z4105,Z386,Z386⟩,Z1213,(R Z2219 u123 123),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z579,Z1585,Z2386,(R (R Z3312 u120 120) u124 124)⟩,⟨Z790,Z1817,Z2580,Z3767⟩⟩,⟨⟨⟨Z162,Z4045,Z162,Z162⟩,(R u22 Z1032 22),Z2050,(R u22 Z2771 22)⟩,⟨⟨(R u14 Z453 14),Z4123,(R u14 Z453 14),(R u14 Z453 14)⟩,(R (R Z1362 u28 28) u155 155),(R Z2273 u124 124),(R u57 Z3117 57)⟩,⟨(R (R Z646 u69 69) u78 78),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2430,Z3359⟩,⟨(R u65 Z853 65),Z1858,(R Z2641 u123 123),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,(R u101 Z1895 101),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z305 7),Z4069,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1151 u151 151),Z2135,Z2850⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R Z1499 u89 89),Z2332,(R u94 Z3188 94)⟩,⟨(R u7 Z725 7),Z1723,Z2483,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,Z952,(R u101 Z1933 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z340 7),Z4089,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1189 56),(R Z2169 u122 122),(R u57 Z2922 57)⟩,⟨Z546,Z1564,Z2358,Z3246⟩,⟨Z765,Z1758,(R u121 Z2529 121),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1002,(R u101 (R u71 Z2000 71) 101),(R u56 Z2754 56)⟩,⟨⟨(R u65 Z415 65),Z4109,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),Z2250,(R u57 Z3010 57)⟩,⟨(R Z593 u92 92),Z1590,Z2394,Z3318⟩,⟨Z802,Z1825,(R Z2591 u122 122),Z3824⟩⟩,⟨⟨⟨Z180,Z4051,Z180,Z180⟩,(R (R Z1073 u69 69) u86 86),Z2064,Z2796⟩,⟨⟨(R u90 Z469 90),Z4131,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R Z1366 u28 28) u155 155),(R u37 Z2284 37),(R u121 Z3132 121)⟩,⟨(R u14 Z656 14),(R u94 Z1635 94),Z2435,Z3386⟩,⟨(R u22 Z865 22),Z1866,(R Z2646 u123 123),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,(R u101 Z1901 101),(R u56 Z2666 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4073,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),(R (R Z2142 u58 58) u170 170),(R u56 Z2863 56)⟩,⟨⟨Z520,Z4161,Z520,Z520⟩,(R u94 (R u90 Z1539 90) 94),(R u14 Z2339 14),(R u94 Z3200 94)⟩,⟨(R u71 Z740 71),Z1728,Z2487,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,Z964,(R u101 Z1938 101),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z344 7),Z4093,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 (R u22 Z1195 22) 56),(R (R Z2193 u44 44) u171 171),(R u57 Z2926 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1569,Z2369,(R Z3260 u123 123)⟩,⟨(R u14 Z771 14),Z1765,(R (R Z2562 u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨Z154,Z4036,Z154,Z154⟩,(R Z1018 u92 92),(R u56 Z2025 56),(R u22 Z2762 22)⟩,⟨⟨(R u65 Z428 65),Z4115,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1254 57),Z2256,(R u57 Z3014 57)⟩,⟨(R Z597 u92 92),Z1597,Z2406,Z3323⟩,⟨(R Z806 u78 78),(R (R Z1842 u44 44) u164 164),Z2606,Z3868⟩⟩,⟨⟨⟨Z184,Z4055,Z184,Z184⟩,(R (R (R u22 Z1098 22) u30 30) u150 150),(R u57 Z2076 57),(R u56 Z2807 56)⟩,⟨⟨Z481,Z4135,Z481,Z481⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2299 u173 173),(R u121 Z3142 121)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R u94 Z1647 94),(R (R Z2457 u44 44) u176 176),Z3424⟩,⟨(R u22 Z877 22),Z1870,Z2650,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3947,(R u1 Z36 1),(R u1 Z36 1)⟩,Z940,(R u37 Z1907 37),Z2683⟩,⟨⟨(R u71 Z327 71),Z4079,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1172 71),Z2152,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z526,Z1555,Z2343,Z3227⟩,⟨(R u71 Z748 71),Z1735,(R u57 Z2497 57),Z3649⟩⟩,⟨⟨⟨Z88,Z3987,Z88,Z88⟩,Z970,Z1958,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z367 71),Z4101,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,Z2203,(R u121 Z2939 121)⟩,⟨Z573,Z1577,(R Z2380 u78 78),Z3294⟩,⟨Z775,Z1791,Z2568,Z3754⟩⟩,⟨⟨⟨Z158,Z4041,Z158,Z158⟩,Z1023,(R u56 Z2030 56),(R u56 Z2767 56)⟩,⟨⟨(R u14 Z441 14),Z4119,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1352,Z2264,(R u57 Z3110 57)⟩,⟨(R u14 Z605 14),Z1606,Z2415,Z3328⟩,⟨(R Z833 u145 145),Z1846,(R Z2618 u179 179),Z3900⟩⟩,⟨⟨⟨Z188,Z4059,Z188,Z188⟩,(R u7 Z1132 7),(R u121 Z2100 121),(R u56 Z2813 56)⟩,⟨⟨Z493,Z4141,Z493,Z493⟩,(R (R Z1393 u89 89) u123 123),(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R u37 (R u1 Z1672 1) 37),Z2462,Z3501⟩,⟨Z894,(R u37 Z1879 37),(R u56 Z2654 56),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3929,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 Z910 90),(R u101 Z1890 101),(R u56 Z2659 56)⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z4066,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u7 Z1146 7),Z2117,Z2832⟩,⟨⟨Z500,Z4148,Z500,Z500⟩,(R (R Z1470 u30 30) u157 157),Z2325,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1703 65) 101),Z2476,Z3608⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,Z947,(R u37 Z1913 37),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4086,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u22 Z1184 22),(R Z2166 u122 122),(R u57 Z2919 57)⟩,⟨Z541,Z1560,(R u14 Z2348 14),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u14 Z761 14),Z1753,(R u121 Z2519 121),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u101 Z2746 101)⟩,⟨⟨Z387,Z4106,Z387,Z387⟩,Z1225,(R Z2220 u123 123),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z581,Z1586,Z2388,(R (R Z3315 u120 120) u124 124)⟩,⟨Z791,Z1818,Z2583,Z3774⟩⟩,⟨⟨⟨Z163,Z4048,Z163,Z163⟩,(R Z1049 u5 5),Z2052,(R u22 Z2772 22)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R (R Z1363 u28 28) u155 155),(R Z2275 u124 124),(R u57 Z3118 57)⟩,⟨(R (R Z647 u69 69) u78 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2432,Z3382⟩,⟨(R u65 Z856 65),Z1859,(R Z2642 u123 123),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,(R u101 Z1896 101),Z2663⟩,⟨⟨(R u7 Z306 7),Z4070,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1158 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2855 u120 120)⟩,⟨⟨Z514,Z4156,Z514,Z514⟩,(R u94 (R u90 Z1527 90) 94),(R u14 Z2333 14),(R u94 Z3193 94)⟩,⟨(R u71 Z733 71),Z1724,Z2484,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3958,(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,(R u101 Z1934 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z341 7),Z4090,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1191 56),Z2170,(R u57 Z2923 57)⟩,⟨Z547,Z1565,Z2361,Z3247⟩,⟨Z768,Z1760,(R u121 Z2532 121),Z3690⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,Z1003,Z2011,(R u56 Z2755 56)⟩,⟨⟨(R u65 Z418 65),Z4112,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1250 57),Z2251,(R u57 Z3011 57)⟩,⟨Z594,Z1591,Z2395,Z3319⟩,⟨Z803,Z1830,(R Z2592 u122 122),Z3825⟩⟩,⟨⟨⟨Z181,Z4052,Z181,Z181⟩,(R u22 Z1077 22),(R u57 Z2067 57),(R (R Z2802 u86 86) u120 120)⟩,⟨⟨Z470,Z4132,Z470,Z470⟩,(R Z1367 u155 155),(R u37 Z2290 37),(R u121 Z3136 121)⟩,⟨(R u14 Z663 14),(R u94 Z1636 94),Z2439,Z3388⟩,⟨Z868,Z1867,Z2647,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3944,(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,(R u101 (R Z1904 u69 69) 101),(R u60 Z2667 60)⟩,⟨⟨(R u71 Z319 71),Z4074,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u56 Z2869 56)⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,(R u94 (R (R Z1550 u78 78) u86 86) 94),Z2340,(R u94 Z3204 94)⟩,⟨(R u71 Z742 71),Z1729,Z2488,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,Z966,(R u101 Z1939 101),(R u101 Z2729 101)⟩,⟨⟨(R Z360 u136 136),Z4094,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u22 Z1196 22),(R (R Z2194 u44 44) u171 171),(R u57 Z2927 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1571,Z2372,(R Z3262 u123 123)⟩,⟨(R u14 Z772 14),Z1773,(R (R Z2563 u58 58) u178 178),Z3750⟩⟩,⟨⟨⟨Z155,Z4037,Z155,Z155⟩,(R Z1020 u92 92),Z2026,(R u56 Z2764 56)⟩,⟨⟨(R u65 Z431 65),Z4116,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u94 (R u90 Z1331 90) 94),Z2258,(R u57 Z3015 57)⟩,⟨(R Z598 u92 92),Z1598,Z2408,Z3324⟩,⟨(R Z808 u78 78),(R (R Z1843 u44 44) u164 164),Z2613,Z3895⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,(R (R (R u22 Z1100 22) u30 30) u150 150),(R u57 Z2080 57),(R u56 Z2808 56)⟩,⟨⟨(R u90 Z482 90),Z4138,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R Z1657 u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3425⟩,⟨Z880,(R u37 Z1873 37),Z2651,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,(R u37 Z1908 37),Z2689⟩,⟨⟨(R u71 Z328 71),Z4080,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1174 71),Z2154,(R (R u56 Z2882 56) u184 184)⟩,⟨Z529,Z1556,(R u14 Z2344 14),Z3231⟩,⟨(R u71 Z749 71),Z1749,(R u57 Z2499 57),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3988,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z368 71),Z4102,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1200 56),Z2205,(R u121 Z2940 121)⟩,⟨Z574,Z1579,Z2382,Z3300⟩,⟨Z776,Z1799,Z2570,Z3755⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,(R u22 Z1025 22),(R u56 Z2031 56),(R u56 (R u22 Z2768 22) 56)⟩,⟨⟨Z444,Z4120,Z444,Z444⟩,Z1353,Z2267,(R u57 Z3111 57)⟩,⟨(R u14 Z609 14),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2418,Z3351⟩,⟨(R u65 Z840 65),Z1847,(R Z2619 u179 179),Z3905⟩⟩,⟨⟨⟨Z189,Z4060,Z189,Z189⟩,(R u7 Z1135 7),(R u121 Z2102 121),(R u56 Z2815 56)⟩,⟨⟨Z494,Z4142,Z494,Z494⟩,Z1447,(R u101 Z2316 101),Z3155⟩,⟨Z705,(R u37 (R u1 Z1677 1) 37),Z2464,Z3505⟩,⟨(R u90 Z899 90),(R u37 Z1880 37),(R u60 Z2655 60),Z3925⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
