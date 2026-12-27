import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1191667 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 123709890863261) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1318945) (lf 1657386792662171728) (lf 1318945) (lf 1318945)) (node (lf 1482805) (lf 3391869) (lf 1482805) (lf 1482805)) (node (lf 125908377215173) (lf 1695926) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 927837191354318982) (lf 123710025212113) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351843) (lf 140203773386943) (lf 1351843) (lf 1351843)) (node (lf 106115288719529) (lf 15033491552) (lf 106115288719529) (lf 106115288719529)) (node (lf 128657491869900) (lf 13893107776) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 98966516727957) (lf 195720318328868) (lf 98966516727957) (lf 98966516727957)) (node (lf 100617059377319) (lf 3227907) (lf 100617059377319) (lf 100617059377319)) (node (lf 9298010295745849426076) (lf 125354526933016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132505178546321) (lf 1753295) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 32437673631771) (lf 68727060930605) (lf 32437673631771) (lf 32437673631771)) (node (lf 62126769446957) (lf 3440961) (lf 62126769446957) (lf 62126769446957)) (node (lf 1441187619047604256) (lf 123156577386536) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 794697) (lf 131956428636256) (lf 794697) (lf 794697)))) (node (node (node (lf 1237127) (lf 9298167940976811344076) (lf 1237127) (lf 1237127)) (node (lf 123705863954585) (lf 9445818464107210014928) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916265447589) (lf 3539325) (lf 103916265447589) (lf 103916265447589)) (node (lf 963883583378350214) (lf 15302312036) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 7674638256168252833928) (lf 141302345474209) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 29140078370853) (lf 140203706269886) (lf 29140078370853) (lf 29140078370853)) (node (lf 172627486793770) (lf 92369177608216) (lf 172627486793770) (lf 172627486793770)) (node (lf 15906480325) (lf 15436611648) (lf 15906480325) (lf 15906480325))) (node (node (lf 118209782161559) (lf 132506789404841) (lf 118209782161559) (lf 118209782161559)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (node (lf 106115691372719) (lf 17046896664) (lf 106115691372719) (lf 106115691372719)) (node (lf 14765695172) (lf 123159530176596) (lf 14765695172) (lf 14765695172))) (node (node (lf 1286173) (lf 139104396091597) (lf 1286173) (lf 1286173)) (node (lf 106114751783085) (lf 3244363) (lf 106114751783085) (lf 106114751783085)) (node (lf 141300197744817) (lf 12215222316) (lf 141300197744817) (lf 141300197744817)) (node (lf 122060556427418) (lf 17047519332) (lf 122060556427418) (lf 122060556427418)))) (node (node (node (lf 92919001391241) (lf 123710025195735) (lf 92919001391241) (lf 92919001391241)) (node (lf 123708011454621) (lf 2072701) (lf 123708011454621) (lf 123708011454621)) (node (lf 103366241058964) (lf 11275395112) (lf 103366241058964) (lf 103366241058964)) (node (lf 1044945627757707400) (lf 2080950) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 29139004497941) (lf 1153045214430625952) (lf 29139004497941) (lf 29139004497941)) (node (lf 55528894275589) (lf 141304358904033) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115557073053) (lf 105563317338136) (lf 106115557073053) (lf 106115557073053)) (node (lf 1712335) (lf 116561655005256) (lf 1712335) (lf 1712335))) (node (node (lf 1253401) (lf 132506789159081) (lf 1253401) (lf 1253401)) (node (lf 8560118009301034123400) (lf 3424553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200686117023) (lf 123155772080156) (lf 140200686117023) (lf 140200686117023)) (node (lf 14899929286) (lf 15034138720) (lf 14899929286) (lf 14899929286))) (node (node (lf 121508719730837) (lf 9298226494919463764140) (lf 121508719730837) (lf 121508719730837)) (node (lf 106114751766697) (lf 3457381) (lf 106114751766697) (lf 106114751766697)) (node (lf 9445602264933595480224) (lf 15436447788) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890978005) (lf 138554572243056) (lf 123709890978005) (lf 123709890978005)))) (node (node (node (lf 95118293082253) (lf 140202699612375) (lf 95118293082253) (lf 95118293082253)) (node (lf 123708011454609) (lf 140754468831452) (lf 123708011454609) (lf 123708011454609)) (node (lf 101167352037526) (lf 12886007872) (lf 101167352037526) (lf 101167352037526)) (node (lf 1794253) (lf 123157785346106) (lf 1794253) (lf 1794253))) (node (node (lf 99516339658901) (lf 1892515) (lf 99516339658901) (lf 99516339658901)) (node (lf 125906229436579) (lf 141304224555201) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971885) (lf 13892780056) (lf 139100905971885) (lf 139100905971885)) (node (lf 1712209) (lf 15436677192) (lf 1712209) (lf 1712209))) (node (node (lf 828746454143238280) (lf 1958123) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16040468655) (lf 3473717) (lf 16040468655) (lf 16040468655)) (node (lf 1581121) (lf 105564391079976) (lf 1581121) (lf 1581121)) (node (lf 794709) (lf 16913186940) (lf 794709) (lf 794709))) (node (node (lf 14966595743) (lf 140203907735783) (lf 14966595743) (lf 14966595743)) (node (lf 132504104607913) (lf 3482023) (lf 132504104607913) (lf 132504104607913)) (node (lf 55530505183301) (lf 12483739706) (lf 55530505183301) (lf 55530505183301)) (lf 123709890928845)))) (node (node (node (node (lf 1335431) (lf 139103053717709) (lf 1335431) (lf 1335431)) (node (lf 35736342732825) (lf 1657386792662171696) (lf 35736342732825) (lf 35736342732825)) (node (lf 20669964324) (lf 3416479) (lf 20669964324) (lf 20669964324)) (node (lf 125908377247941) (lf 14228570196) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 11879456905) (lf 141302345490653) (lf 11879456905) (lf 11879456905)) (node (lf 1368227) (lf 140754603065566) (lf 1368227) (lf 1368227)) (node (lf 106115288719513) (lf 1884295) (lf 106115288719513) (lf 106115288719513)) (node (lf 14027432133) (lf 14362869824) (lf 14027432133) (lf 14027432133))) (node (node (lf 116560313417877) (lf 195719848296484) (lf 116560313417877) (lf 116560313417877)) (node (lf 127005875314855) (lf 3252619) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564735) (lf 15436283928) (lf 1564735) (lf 1564735)) (node (lf 132506252353681) (lf 15034081376) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 32437539397651) (lf 68726792429613) (lf 32437539397651) (lf 32437539397651)) (node (lf 62126769446953) (lf 3473729) (lf 62126769446953) (lf 62126769446953)) (node (lf 175926222913568) (lf 125355600674856) (lf 175926222913568) (lf 175926222913568)) (node (lf 794649) (lf 138553498501216) (lf 794649) (lf 794649)))) (node (node (node (lf 1368199) (lf 9298167940976811344028) (lf 1368199) (lf 1368199)) (node (lf 123708011454623) (lf 9445818464107209818288) (lf 123708011454623) (lf 123708011454623)) (node (lf 103366442524836) (lf 3383707) (lf 103366442524836) (lf 103366442524836)) (node (lf 1035941177416278150) (lf 1884342) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 1812111379) (lf 1153045214564942032) (lf 1812111379) (lf 1812111379)) (node (lf 55528357437477) (lf 141304359002353) (lf 55528357437477) (lf 55528357437477)) (node (lf 172627486793754) (lf 94568200896536) (lf 172627486793754) (lf 172627486793754)) (node (lf 15906611405) (lf 17047224384) (lf 15906611405) (lf 15906611405))) (node (node (lf 118209782210711) (lf 128108608430249) (lf 118209782210711) (lf 118209782210711)) (node (lf 1333091880732491784) (lf 3547567) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 106115691372703) (lf 12215091228) (lf 106115691372703) (lf 106115691372703)) (node (lf 120960574849172) (lf 15436775508) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 18143888236565) (lf 139104127590605) (lf 18143888236565) (lf 18143888236565)) (node (lf 106114751783081) (lf 3318163) (lf 106114751783081) (lf 106114751783081)) (node (lf 7121298999747529801888) (lf 105564659515436) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1810525) (lf 16108011632) (lf 1810525) (lf 1810525)))) (node (node (node (lf 110511187435657) (lf 140202833862875) (lf 110511187435657) (lf 110511187435657)) (node (lf 106113677861009) (lf 25502392428) (lf 106113677861009) (lf 106113677861009)) (node (lf 855785096552431766) (lf 1490951) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1044949476249747592) (lf 109963645616186) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 46732801155093) (lf 1892581) (lf 46732801155093) (lf 46732801155093)) (node (lf 95119098552483) (lf 141304358904001) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472877) (lf 10201096216) (lf 139101174472877) (lf 139101174472877)) (node (lf 1695943) (lf 14362935368) (lf 1695943) (lf 1695943))) (node (node (lf 2214797321) (lf 1925227) (lf 2214797321) (lf 2214797321)) (node (lf 8560118009301034107016) (lf 3457321) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 140200551866551) (lf 15436316700) (lf 140200551866551) (lf 140200551866551)) (node (lf 122060220711062) (lf 15302574180) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 121508719730829) (lf 1957999) (lf 121508719730829) (lf 121508719730829)) (node (lf 97318390276241) (lf 3309935) (lf 97318390276241) (lf 97318390276241)) (node (lf 9445602264933327044768) (lf 17047060524) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139103322218715) (lf 17047617648) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 9961593105864873607174) (lf 140202699579551) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7084274890716363292816) (lf 140754468831420) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288719541) (lf 13422878792) (lf 106115288719541) (lf 106115288719541)) (node (lf 1794255) (lf 15436562490) (lf 1794255) (lf 1794255))) (node (node (lf 117108525703317) (lf 1925283) (lf 117108525703317) (lf 117108525703317)) (node (lf 125906229469349) (lf 141303419248833) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971869) (lf 116558433779736) (lf 139100905971869) (lf 139100905971869)) (node (lf 123709085556937) (lf 131954818023496) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 828750302635278472) (lf 1941613) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1450033) (lf 3522869) (lf 1450033) (lf 1450033)) (node (lf 175926223028272) (lf 109962437656616) (lf 175926223028272) (lf 175926223028272)) (node (lf 696393) (lf 2080982) (lf 696393) (lf 696393))) (node (node (lf 12819095703) (lf 140203907735727) (lf 12819095703) (lf 12819095703)) (node (lf 132503030800529) (lf 3449251) (lf 132503030800529) (lf 132503030800529)) (node (lf 55531042054213) (lf 12886392896) (lf 55531042054213) (lf 55531042054213)) (lf 139103322218709)))) (node (node (node (node (lf 1327238) (lf 121510330736797) (lf 1327238) (lf 1327238)) (node (lf 53330676293661) (lf 13577312605488510795824) (lf 53330676293661) (lf 53330676293661)) (node (lf 20669964308) (lf 3441021) (lf 20669964308) (lf 20669964308)) (node (lf 125358017413317) (lf 1753270) (lf 125358017413317) (lf 125358017413317))) (node (node (lf 11879587985) (lf 123710025212065) (lf 11879587985) (lf 11879587985)) (node (lf 1351717) (lf 140754603065534) (lf 1351717) (lf 1351717)) (node (lf 101717107875993) (lf 2080903) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832771277) (lf 123158187999296) (lf 14832771277) (lf 14832771277))) (node (node (lf 100615985504407) (lf 1071984270166769830) (lf 100615985504407) (lf 100615985504407)) (node (lf 6715398561535624495238) (lf 3293443) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405495) (lf 131951596797976) (lf 106115691405495) (lf 106115691405495)) (node (lf 8855378520966094717072) (lf 2080975) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 50031738724379) (lf 139104396091627) (lf 50031738724379) (lf 50031738724379)) (node (lf 62126769446929) (lf 3522881) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115691389105) (lf 15436415016) (lf 106115691389105) (lf 106115691389105)) (node (lf 598041) (lf 17047486560) (lf 598041) (lf 598041)))) (node (node (node (lf 1630343) (lf 9298154428528259072156) (lf 1630343) (lf 1630343)) (node (lf 106113677893785) (lf 9445818464106941382832) (lf 106113677893785) (lf 106113677893785)) (node (lf 103366442524820) (lf 10200743943) (lf 103366442524820) (lf 103366442524820)) (node (lf 5436416069) (lf 16107618416) (lf 5436416069) (lf 5436416069))) (node (node (lf 1220629) (lf 1153045214564941984) (lf 1220629) (lf 1220629)) (node (lf 55528894308389) (lf 141304359002337) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021037) (lf 12215058456) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832738445) (lf 1753155) (lf 14832738445) (lf 14832738445))) (node (node (lf 819742003801809030) (lf 132506789388489) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 6789194545579406164104) (lf 3244303) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200686117047) (lf 109961632350236) (lf 140200686117047) (lf 140200686117047)) (node (lf 14765695124) (lf 131955623329876) (lf 14765695124) (lf 14765695124))) (node (node (lf 121506572230805) (lf 139104127393965) (lf 121506572230805) (lf 121506572230805)) (node (lf 132503030849705) (lf 3391845) (lf 132503030849705) (lf 132503030849705)) (node (lf 9445602264933595545776) (lf 14362705964) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68725987057693) (lf 16913318012) (lf 68725987057693) (lf 68725987057693)))) (node (node (node (lf 110512261177481) (lf 140202833862871) (lf 110512261177481) (lf 110512261177481)) (node (lf 123705863905425) (lf 25502392412) (lf 123705863905425) (lf 123705863905425)) (node (lf 104465954168998) (lf 1491079) (lf 104465954168998) (lf 104465954168998)) (node (lf 12175328519692063703106) (lf 13893058618) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 46732801187861) (lf 1876131) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517145063587) (lf 141304358772929) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472861) (lf 109961363914776) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827023) (lf 123158724870216) (lf 1827023) (lf 1827023))) (node (node (lf 6789122479188201341064) (lf 16040960235) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 58827831894059) (lf 3391797) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200551833775) (lf 17046929436) (lf 140200551833775) (lf 140200551833775)) (node (lf 14899929238) (lf 1884374) (lf 14899929238) (lf 14899929238))) (node (node (lf 6936696433977169445004) (lf 1648378493627121710) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106114751766673) (lf 3408241) (lf 106114751766673) (lf 106114751766673)) (node (lf 9445602263833815416992) (lf 15436513332) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139103053766869) (lf 17047715964) (lf 139103053766869) (lf 139103053766869)))) (node (node (node (lf 1302673) (lf 8265145767599913156766) (lf 1302673) (lf 1302673)) (node (lf 2885984291) (lf 140754468700348) (lf 2885984291) (lf 2885984291)) (node (lf 101717107974313) (lf 1753095) (lf 101717107974313) (lf 101717107974313)) (node (lf 1925327) (lf 17047175226) (lf 1925327) (lf 1925327))) (node (node (lf 117110136316053) (lf 128658297356450) (lf 117110136316053) (lf 117110136316053)) (node (lf 100616656707747) (lf 1157563658807279808) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100905906333) (lf 14362542104) (lf 139100905906333) (lf 139100905906333)) (node (lf 132506252353737) (lf 138551887888456) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 828750302635262088) (lf 68727060930661) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 62126769446959) (lf 3359035) (lf 62126769446959) (lf 62126769446959)) (node (lf 175926223028256) (lf 13892911144) (lf 175926223028256) (lf 175926223028256)) (node (lf 5704851481) (lf 125359358771296) (lf 5704851481) (lf 5704851481))) (node (node (lf 14966841503) (lf 140203773485287) (lf 14966841503) (lf 14966841503)) (node (lf 132504104607889) (lf 3187075) (lf 132504104607889) (lf 132504104607889)) (node (lf 55530236715013) (lf 1491011) (lf 55530236715013) (lf 55530236715013)) (lf 123709890928797)))) (node (node (node (node (lf 1122439) (lf 139103053717661) (lf 1122439) (lf 1122439)) (node (lf 106113677910169) (lf 1657386792527724592) (lf 106113677910169) (lf 106113677910169)) (node (lf 169328347742228) (lf 3473789) (lf 169328347742228) (lf 169328347742228)) (node (lf 127008023060679) (lf 15033876576) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14027071633) (lf 123709890896033) (lf 14027071633) (lf 14027071633)) (node (lf 55528894275619) (lf 140754602934462) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115288604825) (lf 85772107743256) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832738501) (lf 125357211287616) (lf 14832738501) (lf 14832738501))) (node (node (lf 118208171548823) (lf 132506789404873) (lf 118208171548823) (lf 118208171548823)) (node (lf 8486322024707295297670) (lf 3449251) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200686117051) (lf 138548666662936) (lf 140200686117051) (lf 140200686117051)) (node (lf 1744981) (lf 14363033684) (lf 1744981) (lf 1744981))) (node (node (lf 102265185861787) (lf 132507057873069) (lf 102265185861787) (lf 102265185861787)) (node (lf 97318524526761) (lf 3547567) (lf 97318524526761) (lf 97318524526761)) (node (lf 141300197744825) (lf 17047027752) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967087323) (lf 15436906596) (lf 14967087323) (lf 14967087323)))) (node (node (node (lf 1122313) (lf 9298167940976408625308) (lf 1122313) (lf 1122313)) (node (lf 123705863938201) (lf 9445818463007429755056) (lf 123705863938201) (lf 123705863938201)) (node (lf 101167217803412) (lf 10201653272) (lf 101167217803412) (lf 101167217803412)) (node (lf 1044949476249747652) (lf 16912924796) (lf 1044949476249747652) (lf 1044949476249747652))) (node (node (lf 29139004465171) (lf 1153045214564843680) (lf 29139004465171) (lf 29139004465171)) (node (lf 55528894341157) (lf 141304359002305) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472885) (lf 102264782405656) (lf 139101174472885) (lf 139101174472885)) (node (lf 909391) (lf 13893173320) (lf 909391) (lf 909391))) (node (node (lf 963857191877664902) (lf 132506789388457) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8560118005452542083208) (lf 3178773) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200686117039) (lf 14362574876) (lf 140200686117039) (lf 140200686117039)) (node (lf 14295793812) (lf 17047388244) (lf 14295793812) (lf 14295793812))) (node (node (lf 103914654638229) (lf 8855504637150434525356) (lf 103914654638229) (lf 103914654638229)) (node (lf 132504104607919) (lf 3424613) (lf 132504104607919) (lf 132504104607919)) (node (lf 9445602264933595545760) (lf 123156845821996) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68725718556701) (lf 2080998) (lf 68725718556701) (lf 68725718556701)))) (node (node (node (lf 110512261243017) (lf 140202833862815) (lf 110512261243017) (lf 110512261243017)) (node (lf 123708011454617) (lf 208915598770268) (lf 123708011454617) (lf 123708011454617)) (node (lf 104465954168982) (lf 12483354682) (lf 104465954168982) (lf 104465954168982)) (node (lf 1695949) (lf 14362820666) (lf 1695949) (lf 1695949))) (node (node (lf 83418980732527781374738436) (lf 1925351) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99517413499043) (lf 141304224686305) (lf 99517413499043) (lf 99517413499043)) (node (lf 103915996946589) (lf 10201194520) (lf 103915996946589) (lf 103915996946589)) (node (lf 1958095) (lf 125357748158536) (lf 1958095) (lf 1958095))) (node (node (lf 828750302635278484) (lf 1941739) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1417261) (lf 3424565) (lf 1417261) (lf 1417261)) (node (lf 140200551833759) (lf 12215189544) (lf 140200551833759) (lf 140200551833759)) (node (lf 14430027926) (lf 16107880560) (lf 14430027926) (lf 14430027926))) (node (node (lf 10805829783) (lf 140203907735787) (lf 10805829783) (lf 10805829783)) (node (lf 106114751733905) (lf 3457393) (lf 106114751733905) (lf 106114751733905)) (node (lf 1613893) (lf 17047126068) (lf 1613893) (lf 1613893)) (lf 121510733455517))) (node (node (node (lf 1433745) (lf 1843297) (lf 1433745) (lf 1433745)) (node (lf 11208532131) (lf 1153060608667254972) (lf 11208532131) (lf 11208532131)) (node (lf 101717107974297) (lf 1753223) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925339) (lf 109964048269376) (lf 1925339) (lf 1925339))) (node (node (lf 117110136348821) (lf 195720318328900) (lf 117110136348821) (lf 117110136348821)) (node (lf 127004935774371) (lf 3162371) (lf 127004935774371) (lf 127004935774371)) (node (lf 9298023808194401632412) (lf 123155503644696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123709085524113) (lf 17047289928) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 1269787) (lf 62129722662957) (lf 1269787) (lf 1269787)) (node (lf 35737416605737) (lf 3408193) (lf 35737416605737) (lf 35737416605737)) (node (lf 1441187619047604256) (lf 14362673192) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 696345) (lf 15436873824) (lf 696345) (lf 696345))) (node (node (lf 8191210140627843104918) (lf 140203773452463) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8855234388183685070992) (lf 3375485) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 117111747322053) (lf 13423263816) (lf 117111747322053) (lf 117111747322053)) (lf 139103322218701)))))
set_option maxRecDepth 524288 in
private def p1191667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x77c19f420983b20dba0cdc1d907a1065e0cb819b041106b601481ad0032083210bc24704f20a32077c27704ce0a2a04cc405020d015602a80ef0131069e119838a82930c8c00240ef834e0a440e383ef078a0f6c123814901dd082e146828f035609540d0408d811a025c10540438086017204cc05507e6015404c81a783b60efa04cc055013207641f240ef830e03bc10481e703a1067611983408133077c02a834901320eaa0a4c18705a603be0d381a5031d026602a83db00aa02640938017084201241c840d9829605240104099812e07ac130829706120b9c16d80ef0246012402b802d020901560f5805501b2026407740f9856a085407c822e81df0d5c0ce838c8133026411080d900aa077c1138217037a0ad410f80a9049e0d74194841f049a03bc117828d051e079c1d04217813208840ef805501b2089c0de82b5043e040c10b824d04e20d041d3822f042a0f4a10bc2b5070206f416b828d042e0cb216bc1bd01de0cb2113c2270466093c1c48263080d09c61318404849f02bc05483628453002c0068244844f076c1d7831b03160ecc112c21503a1085e13b81b7012e0ad40de80ef045e0a3c0f381ab034103be04b82b5045e085c0778007001a064a110c0d906f50676130829706120b9c16d841081b3015404c822501b20d640f582d681b3071c0808023829a048c15a809702de05cc15382a5044203640ce802300ba01c402142258132077c19880eb856a0534039c439054d015604c81df00aa01cc0758331061e0ce40a68121054e089410b817301ee0c0a075c12501ae025c0a6807902e603ac1538221033908060aa81570041070e0df822e81af0e8c04fc21508a901ce15a8229066204940ed839f0746005c024805a80ab026402a82b506f501560398099044206c404f81df03b6070c02a83a3063e03e41d9405581ae0a44080837b044e049c02a80f7002201e40ba805d028e01c40a04055824e069411381b100aa07140758017084200240238020838706c4198830f066a03e60df831880e7077c196809901ae0dec04b807301ee03ac07c419d845e06d410b80210012001c02d40f9845e06d410a8217063e0082039c2910202025c093817302ea051c0a0807308ca01540da822e813f02640ef80d705220404158824f01f2070c1ff8097024e05cc0ba814702820804039846500aa06dc0ce828b013e09c2232c01100510ffe06b81c305620c3c19c843907fe053c045822e8873085419e43a1835609dc0d041c381f20ac414881010362070c113822100aa0c3c18cc439054d0156093817302ea051c0a78151028200840388054849f02640ef8331049e06f40ed839e849f0c641d082b103b60e7c1d18251042a10f404a822e8133076404c409f8566049c07c817500e2027c02ac009000e015204fc2b301f2093c1e1812702e605340a78233013d0f0e0db81b105190e9600480048133077c1d2833f03d602641b082d785ae1042107c3050529026604c83c3064211941c3420b841e06641054465824e053403c8463822a030401083e1808a045a04cc2b303d60f84130829706120b9c16d809907be08cc1ee44618092030c08c42fb820a0b5e16b82fb0529116e0f6829483eb078c1f241e983ea07a2183c1fd0395064600b819085a7061c229845a85930b24169428785260bd4143404f817a013a178c0f501d20082174c23f060e0bc2168c25d0525016602480588587032c16182d0832b0ba40ca445f8092075a12fc25f04810bf60248116859f02f408a40958112025215fc049023101e604980f7024e05ca012c079004a008201bc001006e0afc17e82ce88bb060c0e4445b846e0682229c21103a103b60768020889b08e4002435188a611341a840fd829a10ca077c0fd01de008222cc14f0549115e0e0802088a70d541a9834f06960854229832708ab01240ea445383ca0d34228c18703a1113e01280d90041113622681e3064d11360f08353069e0d2c1a6844b809210c2224c40d05250bee17d8304888f090c222c403020510f613d80ed0519023e046808f074903c6078843c88870abc14d40bb8176043a220c1d9074910fe10a82a6887b02cc0664437807610da21dc1d7063d06ee0dd8230826b081c09a829c8873053c0a88020886f081c0e6443586ca061c1af41a98352069c14c40cf8186033a219c27905490ff61fe810e8863061c0eb430785f20c1a217c14d054910b60ec83208857041c2018242885302f408c42c985920b62181c0eb00410bb618182ec884f08540ea42d585aa0b7a212c1bd0461108e18c800485df0bec17743a7874e025c1ee412f825e0a72210c09700b5107e1ac809706c1107601e8058809f045408c807b009d0c06103829c85eb0c0417a441b83f6073220cc08302c5105e11983b685970b2c16d4415829a0a9a209c1ef0529025604a8020822300fc08844118152040a04cc0af0205022e04580990041027e093815101f20084008809e881f098c120440d858e0c12205c1f103f20682204c2df06030c0c18042c385f60b82160c00105860b02203c103080b0904201c2d905cb0be417840d385960b92063c1fb0531027e06880d3013e031a163c2c705ad10060e180fb05190b5618182d487ff0ac41534171826202440b843fd816a00121fdc3d103c20eca1fcc1e107660f1c1fbc1810391) (ReplayFast.packedGroup 6 0xea41d18297073d00960f2818903ea009405483b30772032c0b683ba8197093420b40a983ea062401281df00a202a410a80cb039e0ac40de822b045e07ac04082950612034c1658163020a036c018821706a207f41e540cb849a08d414b818f079502a61ea81d300a708cc161402583ca077c0288101004a0ec41de806f076500960ef805102020094071823505ba0ab4029829700de0f2a029c3c7069e0b541b680a90196014c0da406f855a01ba144c3d504eb08e40b441d3839e06f4158810107aa09d414483d304b6074a0e7c3d7052e0faa012c1cf004a0b761f6829707b1009616e83c7070a0f541eb81fb048e09dc0de8279084a055410b822b0452009216ec215054601bc1e58279079901be10a81fb08360a74116806f008109d60c083c6839f0ab415883f08303060413a81ce851309e4123828885b7050c13b416586ca08e40b2418983c606241ef427b8472075c00241f580a20d9c0fa819704f60b4e0ef83ce84f70f6c1f7818708a609ec1fa817d07e60b4c126835504ea0fa20bec187046e05f40bf826684f707ec1fb83e9015a0a3210dc201054e0a9410d827b0041035e06b842e838b0d6c0e283b681c3097407040cb8152037c06542d782660da2107c0ad0206083c14640e185260c241658105005a03820e7c041039d0b5609e830085a70b4c1d541b38366102a08bc1b3022d03b60d980ec829706cc0a541a183660682100c1b30401004e0d98012812b06cc04a408b8366022a010c1b300410b4e11a83f2859b0fbc164c23902cd0b1611c816a858709341e9418583f606140e4425f815a097404c420f858e07ac107418f87ce09d41a94185835206120c4c239031105f612381bd031d032e0be80ca846b00c412f8234838b038c05681b5838a058a09dc239074a10c201cc13b007104860908114807300e408641b383660f02086c11f021906ce0d981b503a1074e056844503a50a6e0e2815a826f0f9c0568374816f02dc09b41ab83560a6a046c245047210bc15f808c809f000c0274113801a044a0bec2c9020502c60be80b084cf0f140d041d7801200340eb4145801a05120cac00b0009046605a814880f7046403d811482630d3c098836c81c3073c0e6817703d6099a005c00900160462060c0c102aa045206ac3a301c20db200dc19501aa006a0c2c1fb030904de09b8110857f09fc22c40cf824a033a14bc18704490a3e0fd828d839a0724016817708550a2e06181250229023e1cb808f06f10a1609282be84ef0aac219416d84f209da08bc21700fa115a06bc14d02de05b408b80d685030e6c1ce8379072e0a041cc821503a207540c3804907260794197428183c60784197844b072509de10a82b1054501f613c82a300fa0a9213ac1fd07ed09c601d81ca84cf0ba414b411780ee045a0b0c03f039903e60b080f90509097e16a8104835706ac14e404f823a013a07dc2c302c503e607c82e281db03ec0764185830a072212ac1f1042608b2127c29305ea0a02126c25d015a0a4c121c40d020508d60718418844f0ed40c383d0844708d40a4421d84ee0a8a106c1e50761082e11983ee8413053421f41ef829a04520e9c0ad048102c60588242829704cc0a541c781f20b620e2c2d50205052e0ba816f02960bc20dbc2d502b906c61c081a082e308e40b841af8156097a0d6c18903c605c20cdc37f03ca0cb20cbc34903ca0efa0c8c3b303ca0cf20c5c18b067e07941da418b83c6078419a4189864200120b8c30f000905ae18a800482d30c7c0024167864a00120b2c311000905160d98188822706cc0c5400185d6000207cc2f905ed006e166801a80030b1400040f58786082a078c1d907f10156093805481d306bc13a40d982a60aa206bc1b7089d00960da8024818b06c40e2404d80120132046c00b018901fe0cd83c680eb06d410e4073856a01b610a822c80b7061c0c8403583de00d202ac01101e1011618582dc8047084c153400780aa03e4003836b044e071c080820900460dca003c1eb000e0232014c04b022d0066091811680270494231400781f2004c06b80910262006407480f500b601b40f58007008a0ad40144045852a0c2417382db020a00cc0398348800f0244091816f0446001c022802080db06b40d981b5078201240e9405f8012002c0894045808a01fc036805680b705a40b2800702ce0362003c009000e077c02d830e803304c404881eb003205c40b582b5024600a614a830905ce0b6c0828033069100660a18131012207ac014829505fe0c2418582e705ba0b6c095810500be00b401980750032051419c830f01b10516091805d00ae001c02483c101b100a60a2802903be0cba014c145072a0c5c06c81c705220404014824e81af004c07c81eb052a0c2417382db020a00cc19880d70755023e0928460802703e42208013085a03d40748291038e065c01080d9041a048c1f04013885a03e422081310522071c0cb81d9033608341268049011e048c0b5805b00260362127c1db072503e607c81db06fd09360ed81d9076903e61bd80f90441089e0ef832a81f307ac07c803501220d2a0d6c1df067103e61c28391062a0e0407c4035806a0bea0b3c1b5036208ba046c29506120b9c16d8351006a0412021c1eb052900a604681bf002600a40d6801903ce08bc0b38042844307641c3420d83b2)) (q (ReplayFast.packedGroup 6 0x8640e8403580ae008c1d1835f0052050c1fd80318186049400b824b019e034405280db053500a6011828b06bd008e011803b00520b2401882b502b200941c2832d071e085404b8073000e02441c1402380520b2401882b5029a10fc01482c9029a0094018803b056a008c0758123012e02a40b780fd07b206841eb824d07a6012c1e3803502620984224841080970ad40a6802301fa060c083403b80520b2401882b5004a00ec1c2832d042a025c045822f045a09f40d281f3036100ee01480310592069c15a8025029a02a421f83d7067a0f4c0918097015a017c0498103010e0db2018c2c500ae00a4164814d00c600c41ec80290592014c0c7403180520324164803b0062012c1c38233071202b408182d905ca090412d81e106fe02341c68443035e0b5a025c2c900ca00a2018c2c9005200941968031015204cc1a2832b08220b6417281af033900c601d82c900520abc012832d029a03f401881ab034100ee1648029055e0afc0648025070a063c19e83d1029a048c05482a700be035c02e813302e60db407f8411003a0b6403a82e503ce06bc07883d2805300a402b82c9007609d4119804b071e0e24126808080970b2404f8274807700a402b82c9055a0a2410a82a304fa09fc21380090092025403681f303fe06c2014c04b007600a41198057044207641ee80ad088e05ec113845e807700a4119805700fe00ec1c48383070e0e3c0568103088e0b1c0bb830508b60a540288350807700ec1f183dd041e0f2200dc2810286006a01dc44b015e00ec1a881e1076e0ef4056824308b502be0f083b0807700ec0f083b7077a02b40818447058e05dc1828043039501fe014823300ae0b2403f838907060e1c056843702060d4402682c7010a038c170815d05b60e3203fc2c9009201fc1ee83c9015a075414682190406026611b81a080ff112c03f8351010a02640f082c9076e0eec05682770206050c0db4099819207840e2407f80d207841d88437069900a6119805707a601fc05683d100520f640818447058e05dc182845b052a01441a74029815a0b240818447058e05dc1708029069e0214026815d01c6050c13b83d681270ae40a54087880606ba032c14d00c7012400c405d8126021c0104057804a05c2023c05700ba011c008802080c3085404581f303fe07d2000c0e900020bca00dc12b0252018c03280610582006a03ec125001500a610382708027008410080288017002c100801280a307ac138404d810a06d2025c239084500c610c82a6804b062401882cd056a00941ea8209071500960128031059a0624028804d013100c603e80af00fa0e2c0c483ef07aa085401281d103ae0754089804b00620ac412881bd01da08ac0f880f4806301f40c483ef07aa0404028806f07da032c1f383eb05a20974184830505960bbc082823f005a00c40bb830706a5032e03e818907de0f5410a8051020202bc0e88181022502be0ef83ca81170ab4151407d80fa0e440288189070a08540e88187033502060b6838c80fb0b2403e808b031101f61648081004a0624028827b07b2064411983d300fa09e407083d680fb092c11983d3045203841eb82b1037a01f4200843d004102060c482c9015e055c040808b8196085422881df04190206057818905220094028810100de022c1eb8191055a031c12d81fb053a0e8c0a1811704e60a84116822b010206e40df80f9013604f406a411783f60ab41518213046e07240d481a0815f06241568277087e0a9401183d704e609f40d0813507a602bc06380cb83be0f1a057c25b04da0db406a80af0506071c0814099870a030c0a681208117092413c8229070a0f6406182ab04ee091403e8155028a03b408b40338276062a012c165004a05640c4809902a205f415a8033000e022c0a6838507160e0c10a8091836609f4151408b82b2001c15a843f01220f1a019c025031205f415a8033029a053c1c28315042a022c1164033804a06240be82b502a20264065843f07a60f1c019819681970ad421f8091856a008c1c283d507a603f40d0819700620d3c04880cb03ca0eca0cbc3d504be063a0bec15101320624012805107de0fa41ed82d3032e07f40f88355006205f20cbc3db07de01440dd81c308a6061c0cb41c384ce070c0e7802d0062072c1aa81a3012208c20e7c3db07de01440bec25f07e605f40cb41c385760fcc12f802d039607940bf83be837708dc1f74151804a0624105809902b201440a88007009a085c0fc83c682a300940c4820b03be01440a8814d009a0e120a8c2b5087e085c22e83c6809b08540ea82b5087e05340a8804c820f07e40e440cb83f206ea04cc189004a08d412382b503a60ad4028810101320854037843f029a05440a78383062a0774045802103860dfa04cc2b507aa0f4c10b818f015a07fc04c83c70066041c16c82e5035e09040e7836c81330ad406580c7069e096c0188098848f00940c4823507ea0fa4056828f05a508d610582b503a6069e15a8135042e10fc0a681a6842f0ad41c283d5029a10bc01181f584fa068209ac1ff0269074e1c7820907b1073e12d8133053d063e1c280a907ad060e0c181a0826b09ac14c40fd84fa10ba065c2af02690236159818704f2091c04640a9856603f2012c025031207d41af821503a210d40f2835a804b06240fa81e5004a) (ReplayFast.packedGroup 5 0x2ea001c0bd000500de1318292806705840fb8205013207f401f8033021e047c1ef803583c60d0a019c033021202840ca40338222028401f810d03fa06b2016c02d00e900c608d8114804f08540ea806d045601dc013809a805f0964151402d833e08f2015c257034100a60a98114804309a4010402584760682011c11f05f9001605b8004803702ac06f80fa8007000c00d401180220332010c1ff0531007e05c8148803702cc06680e701e60082003c0df02c50006000800707be0fbc012834300330f5404f838a800f00041ea838b004a0d0c02483ef003200041ea802506860e2c003800b824a01242148148800f000400b800106ca001c1f38101026e0ea400583eb004a0d0c00d83ed0206111c1638177060a116c14a805106a5006e00083d507de00941a1838b0092075410c845f0226075c21b82ab051a0d4c10d8203009a070406d80df06e203bc0d0401783b20f2a005c00106ca00941a1810101c607641e5800707ce04dc126804d07da10dc1a940078446000601281010592008c019800b070a0cb41ab8315042a005c0b6838d0002056409382b5012e01cc11781a5018a007c07b8079008e05d40a3801b0706001c030838e803701c40fd814102d602fc02a400180160b241c28025065a008c1ab801706fe00040ed83828003002c119838906f60b241c28025065a008c1ab801706fe00cc1be831300360e3c12e82d106120c1416582ef020a040c058823f005a029c0bb818d03960a1c12781f903fa07c406e834b036200bc129800080370ab40c2400b806a030c0058285059200cc0058215005205b4012801b068900a615a841480370094198803300160b2410a8451066a0c34199833704660d04014834704ba0b4417f8309060a076c02282cb05de0cec0828103016208fc01680a702ee05e40c681cb050e093c0fe80e504e60c9c15480d9003500a6012803300160b2410a8451066a040403781db0675002e01a80330592009419e800b07ae00a40a682b500f201f2005c12504f209241588401001500a616483a3075a0c74012833d006a00a40a18153011e00c41d9823307a600ec1ec82d105fe0c2418281db008a034c16582ef025604a40ae8105020602c4015809d00d600da01dc0350746009419e8029028600c41d9803b03b60f1a01dc2c900660ab401a83a3004a0cf40148143006208cc0c240358066008c16480250652027c1af4033858a00ec0618035050a00cc01a403b806a008c01d83608033053400c403b80460094194844b03c20d6a01ac0230592009419e835f024a030c0f7803480530094014833c802f061c00b824b00b608dc0c981a30362))) (q (q (ReplayFast.packedGroup 4 0xd9408c83a907da047c04281ed00320d940a482cf000e050c06d815f08120a5200cc223000100461d481d9079600cc1a9802306ca006400883ed003e0002008c023043e0aac00880348033006408f8034803300640874023823a07641e5832307fa006601e803480230f7c1b283a907d60af4012811f00220294087803d002d004601c8353010a047c07181d901f60f2c00783d500921072003c125017a004403e400583ca0ee2000c3e70002001401b837080030c24069800107aa0e2c1ba802701c600640ae814300460d0c0f183df03be001c1e5402782c6056c041814300460d0a00cc083010a0d0c00c83de800b001420983ca800b0f9c168800508b60f7a002c0430009001e1f583e70686020c0038371000a0fbc1ea80450365001e055800705be0bb42074005804a05641f5800500d20fbc1ea80190562009a002c323000a0d4a012c00106e9006600c83ee804307ec0e680250042011c15681fb018e07240bf802a804b00840fd803d007e0104156812f004e05a40fd8024808307ec0b38021004b07240bf80248043008415682cc804307ec1fb819f03320084063829d04de04e409682d5008e084c12a81e900820224033404780020dda010c2b7018e008413281a1056e07ec0de822b042608441ed4045842a0ac410e403b823a) (ReplayFast.packedGroup 2 0xa403d8005002a000c09f400b87de001c1ef8021022608941ea4005800a0d0a003c3a907de00440038035002e047c01c8353010a087c01e810f021a04e41b8800b06ca007c1f3801b001e01641ea400b823e00f4087807d001600ec05a801d005a00bc11e4007806a001c1a98033002d001e1f683a90032)) (q (ReplayFast.packedGroup 1 0xc2000c0010796077c1a183ef000e0f7c04f83d480030fbc1d4832300660d4c111800b07da00041b2811d01820464085810f007a052402780bd0026) (ReplayFast.packedGroup 0 0x1844d0001000e006800908750006012838b029200041f7814d0146))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1191667 : (runProg 5 (evenMask 217) (s1191667,get4 s1191667 0) p1191667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h59 h60 h64 h66 h73 h113
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s1191667 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2370,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z758,(R (R Z2880 u52 52) u64 64),Z758,Z758⟩,⟨Z1288,Z3874,Z1288,Z1288⟩,⟨Z1752,(R Z4040 u27 27),Z1752,Z1752⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2463,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u113 (R u65 Z847 65) 113),Z3257,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1425,Z3926,Z1425,Z1425⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z4069,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R (R (R Z2563 u49 49) u52 52) u58 58),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z948,Z3321,Z948,Z948⟩,⟨Z1551,Z3954,Z1551,Z1551⟩,⟨Z2056,(R Z4117 u43 43),Z2056,Z2056⟩⟩,⟨⟨Z602,Z2768,Z602,Z602⟩,⟨Z1197,Z3616,Z1197,Z1197⟩,⟨(R (R Z1631 u28 28) u64 64),Z3992,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u60 (R u44 Z2240 44) 60),Z4149,(R u60 (R u44 Z2240 44) 60),(R u60 (R u44 Z2240 44) 60)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z791,Z2906,Z791,Z791⟩,⟨Z1325,Z3879,Z1325,Z1325⟩,⟨(R Z1813 u97 97),(R Z4044 u27 27),(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨Z386,Z2477,Z386,Z386⟩,⟨Z875,(R (R Z3263 u123 123) u125 125),Z875,Z875⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3940,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u101 Z1937 101),(R Z4074 u51 51),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z529,Z2680,Z529,Z529⟩,⟨Z970,Z3335,Z970,Z970⟩,⟨Z1584,(R Z3959 u63 63),Z1584,Z1584⟩,⟨(R (R (R Z2164 u105 105) u108 108) u122 122),Z4133,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122)⟩⟩,⟨⟨Z652,Z2793,Z652,Z652⟩,⟨Z1210,Z3665,Z1210,Z1210⟩,⟨Z1641,(R Z4000 u27 27),Z1641,Z1641⟩,⟨(R (R Z2325 u105 105) u125 125),(R Z4157 u63 63),(R (R Z2325 u105 105) u125 125),(R (R Z2325 u105 105) u125 125)⟩⟩⟩,⟨⟨⟨Z184,Z2409,Z184,Z184⟩,⟨Z800,Z3158,Z800,Z800⟩,⟨(R (R Z1339 u89 89) u122 122),Z3900,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R Z1868 u108 108),(R (R Z4049 u27 27) u63 63),(R Z1868 u108 108),(R Z1868 u108 108)⟩⟩,⟨⟨Z452,(R Z2487 u108 108),Z452,Z452⟩,⟨Z884,Z3298,Z884,Z884⟩,⟨Z1540,Z3945,Z1540,Z1540⟩,⟨(R u101 (R u71 Z1988 71) 101),Z4105,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨Z546,Z2692,Z546,Z546⟩,⟨Z1021,Z3510,Z1021,Z1021⟩,⟨Z1589,Z3973,Z1589,Z1589⟩,⟨(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z4140 u43 43),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z2217 u105 105) u108 108) u123 123)⟩⟩,⟨⟨Z697,Z2804,Z697,Z697⟩,⟨Z1219,Z3780,Z1219,Z1219⟩,⟨Z1656,(R Z4012 u51 51),Z1656,Z1656⟩,⟨Z2356,Z4163,Z2356,Z2356⟩⟩⟩,⟨⟨⟨Z287,Z2420,Z287,Z287⟩,⟨Z804,(R (R Z3205 u122 122) u125 125),Z804,Z804⟩,⟨(R (R Z1391 u89 89) u123 123),Z3910,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R u101 Z1891 101),Z4058,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z478,(R u121 (R u113 Z2529 113) 121),Z478,Z478⟩,⟨Z899,Z3306,Z899,Z899⟩,⟨Z1544,Z3950,Z1544,Z1544⟩,⟨Z2011,(R Z4109 u51 51),Z2011,Z2011⟩⟩,⟨⟨(R Z596 u108 108),(R u113 (R u101 Z2738 101) 113),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u71 Z1165 71),Z3568,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1606,Z3984,Z1606,Z1606⟩,⟨(R u60 (R u44 Z2235 44) 60),(R Z4145 u43 43),(R u60 (R u44 Z2235 44) 60),(R u60 (R u44 Z2235 44) 60)⟩⟩,⟨⟨(R u71 Z740 71),Z2837,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1226,Z3830,Z1226,Z1226⟩,⟨Z1724,(R Z4034 u27 27),Z1724,Z1724⟩,Z2366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z770,(R (R Z2881 u52 52) u64 64),Z770,Z770⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z3875,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z1755,(R Z4041 u27 27),Z1755,Z1755⟩⟩,⟨⟨(R u71 Z366 71),Z2464,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z3258 u123 123) u125 125),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1426,(R Z3930 u51 51),Z1426,Z1426⟩,⟨(R u101 Z1932 101),(R Z4071 u43 43),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R (R (R Z2565 u49 49) u52 52) u58 58),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z952,Z3322,Z952,Z952⟩,⟨Z1553,(R Z3955 u51 51),Z1553,Z1553⟩,⟨Z2057,Z4119,Z2057,Z2057⟩⟩,⟨⟨Z605,Z2771,Z605,Z605⟩,⟨Z1200,Z3617,Z1200,Z1200⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3993,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u60 (R u44 Z2242 44) 60),Z4151,(R u60 (R u44 Z2242 44) 60),(R u60 (R u44 Z2242 44) 60)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z794,Z2909,Z794,Z794⟩,⟨(R (R Z1336 u89 89) u122 122),Z3881,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R Z1814 u97 97),(R (R Z4045 u27 27) u51 51),(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨(R u1 Z392 1),(R Z2482 u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z877,Z3292,Z877,Z877⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3941,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u101 Z1939 101),(R Z4078 u63 63),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z538,Z2683,Z538,Z538⟩,⟨(R (R Z996 u28 28) u52 52),Z3339,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1585,(R Z3963 u27 27),Z1585,Z1585⟩,⟨(R (R Z2165 u105 105) u108 108),(R Z4135 u51 51),(R (R Z2165 u105 105) u108 108),(R (R Z2165 u105 105) u108 108)⟩⟩,⟨⟨Z653,Z2796,Z653,Z653⟩,⟨Z1213,Z3756,Z1213,Z1213⟩,⟨Z1653,Z4002,Z1653,Z1653⟩,⟨Z2329,(R Z4158 u51 51),Z2329,Z2329⟩⟩⟩,⟨⟨⟨Z185,Z2411,Z185,Z185⟩,⟨Z801,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z801,Z801⟩,⟨(R Z1388 u89 89),(R Z3905 u27 27),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z1869 u108 108),Z4053,(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩,⟨⟨Z456,(R u121 (R u113 Z2516 113) 121),Z456,Z456⟩,⟨Z891,Z3299,Z891,Z891⟩,⟨Z1541,Z3946,Z1541,Z1541⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z4106 u43 43),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R u44 Z564 44),Z2700,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1022,Z3512,Z1022,Z1022⟩,⟨Z1592,(R Z3975 u51 51),Z1592,Z1592⟩,⟨(R (R Z2218 u105 105) u108 108),(R Z4141 u43 43),(R (R Z2218 u105 105) u108 108),(R (R Z2218 u105 105) u108 108)⟩⟩,⟨⟨Z698,Z2806,Z698,Z698⟩,⟨Z1220,Z3824,Z1220,Z1220⟩,⟨Z1657,(R Z4016 u63 63),Z1657,Z1657⟩,⟨Z2358,(R Z4164 u63 63),Z2358,Z2358⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z2427,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z805,(R (R Z3206 u122 122) u125 125),Z805,Z805⟩,⟨Z1421,Z3916,Z1421,Z1421⟩,⟨(R u101 Z1895 101),(R Z4060 u51 51),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z479,(R u121 (R u113 Z2532 113) 121),Z479,Z479⟩,⟨Z905,Z3310,Z905,Z905⟩,⟨Z1545,Z3951,Z1545,Z1545⟩,⟨Z2048,Z4110,Z2048,Z2048⟩⟩,⟨⟨(R Z597 u108 108),Z2753,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1182,Z3570,Z1182,Z1182⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3987,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u60 (R u44 Z2237 44) 60),(R (R Z4146 u43 43) u63 63),(R u60 (R u44 Z2237 44) 60),(R u60 (R u44 Z2237 44) 60)⟩⟩,⟨⟨(R u71 Z748 71),Z2841,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1227,Z3861,Z1227,Z1227⟩,⟨Z1726,(R Z4035 u27 27),Z1726,Z1726⟩,Z2367⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z2373,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z774,(R Z2883 u64 64),Z774,Z774⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z3876,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z4042 u27 27) u43 43),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨(R u71 Z368 71),Z2465,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z864,(R (R Z3259 u123 123) u125 125),Z864,Z864⟩,⟨Z1428,(R Z3938 u63 63),Z1428,Z1428⟩,⟨(R u101 Z1933 101),Z4072,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z525,(R Z2645 u123 123),Z525,Z525⟩,⟨Z964,Z3325,Z964,Z964⟩,⟨Z1580,Z3956,Z1580,Z1580⟩,⟨Z2060,(R Z4131 u63 63),Z2060,Z2060⟩⟩,⟨⟨Z609,Z2781,Z609,Z609⟩,⟨Z1202,Z3619,Z1202,Z1202⟩,⟨Z1637,(R Z3994 u51 51),Z1637,Z1637⟩,⟨(R u60 (R u44 Z2243 44) 60),(R Z4152 u63 63),(R u60 (R u44 Z2243 44) 60),(R u60 (R u44 Z2243 44) 60)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z796,Z2910,Z796,Z796⟩,⟨(R (R Z1337 u89 89) u122 122),Z3895,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u44 Z1829 44),(R Z4046 u27 27),(R u44 Z1829 44),(R u44 Z1829 44)⟩⟩,⟨⟨Z440,(R Z2484 u108 108),Z440,Z440⟩,⟨Z879,Z3293,Z879,Z879⟩,⟨Z1535,(R Z3943 u27 27),Z1535,Z1535⟩,⟨(R u101 Z1940 101),(R Z4087 u43 43),(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨(R Z540 u73 73),Z2685,(R Z540 u73 73),(R Z540 u73 73)⟩,⟨Z1017,Z3385,Z1017,Z1017⟩,⟨Z1586,Z3968,Z1586,Z1586⟩,⟨(R (R (R Z2166 u105 105) u108 108) u122 122),Z4136,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122)⟩⟩,⟨⟨Z685,Z2799,Z685,Z685⟩,⟨Z1215,Z3776,Z1215,Z1215⟩,⟨Z1654,(R Z4009 u43 43),Z1654,Z1654⟩,⟨Z2345,(R Z4160 u51 51),Z2345,Z2345⟩⟩⟩,⟨⟨⟨Z186,Z2414,Z186,Z186⟩,⟨Z802,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z802,Z802⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z3906 u27 27),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4055,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z459,(R u121 (R u113 Z2523 113) 121),Z459,Z459⟩,⟨Z892,Z3300,Z892,Z892⟩,⟨Z1542,Z3948,Z1542,Z1542⟩,⟨(R u101 (R u71 Z1999 71) 101),Z4107,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨Z593,(R u101 Z2729 101),Z593,Z593⟩,⟨Z1038,Z3564,Z1038,Z1038⟩,⟨Z1597,(R Z3979 u63 63),Z1597,Z1597⟩,⟨(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z4142 u43 43) u51 51),(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R Z2219 u105 105) u108 108) u123 123)⟩⟩,⟨⟨Z699,(R (R Z2832 u51 51) u63 63),Z699,Z699⟩,⟨Z1222,Z3827,Z1222,Z1222⟩,⟨Z1658,(R Z4029 u51 51),Z1658,Z1658⟩,⟨Z2361,(R Z4167 u63 63),Z2361,Z2361⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z2430,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z817 1),(R (R Z3207 u122 122) u125 125),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1422,(R Z3923 u43 43),Z1422,Z1422⟩,⟨(R u101 Z1896 101),(R Z4064 u63 63),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z482,(R u113 (R Z2537 u97 97) 113),Z482,Z482⟩,⟨Z945,(R Z3316 u124 124),Z945,Z945⟩,⟨Z1546,(R Z3952 u43 43),Z1546,Z1546⟩,⟨Z2054,Z4112,Z2054,Z2054⟩⟩,⟨⟨(R Z598 u108 108),Z2764,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1191,Z3589,Z1191,Z1191⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3989,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2238 44),Z4147,(R u44 Z2238 44),(R u44 Z2238 44)⟩⟩,⟨⟨(R u71 Z751 71),Z2843,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1228,Z3866,Z1228,Z1228⟩,⟨Z1728,(R Z4036 u27 27),Z1728,Z1728⟩,Z2368⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2374,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z790,(R (R Z2885 u52 52) u64 64),Z790,Z790⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3877,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1799,(R Z4043 u27 27),Z1799,Z1799⟩⟩,⟨⟨(R u71 Z369 71),Z2476,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z873,(R (R Z3260 u123 123) u125 125),Z873,Z873⟩,⟨Z1437,Z3939,Z1437,Z1437⟩,⟨(R u101 Z1936 101),Z4073,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z526,Z2679,Z526,Z526⟩,⟨Z969,Z3333,Z969,Z969⟩,⟨Z1583,Z3958,Z1583,Z1583⟩,⟨Z2117,(R Z4132 u43 43),Z2117,Z2117⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z2783,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1209,Z3620,Z1209,Z1209⟩,⟨Z1639,(R Z3998 u63 63),Z1639,Z1639⟩,⟨(R u101 Z2304 101),(R Z4153 u51 51),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩,⟨⟨⟨Z141,Z2381,Z141,Z141⟩,⟨Z797,Z2911,Z797,Z797⟩,⟨(R (R Z1338 u89 89) u122 122),Z3896,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R Z1865 u108 108),(R Z4048 u27 27),(R Z1865 u108 108),(R Z1865 u108 108)⟩⟩,⟨⟨Z446,(R Z2486 u108 108),Z446,Z446⟩,⟨Z882,Z3294,Z882,Z882⟩,⟨Z1539,Z3944,Z1539,Z1539⟩,⟨(R u37 (R u7 Z1974 7) 37),Z4104,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨(R Z541 u73 73),Z2686,(R Z541 u73 73),(R Z541 u73 73)⟩,⟨Z1020,Z3412,Z1020,Z1020⟩,⟨Z1588,(R Z3972 u43 43),Z1588,Z1588⟩,⟨(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z4139 u63 63),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122)⟩⟩,⟨⟨Z690,Z2802,Z690,Z690⟩,⟨Z1217,Z3778,Z1217,Z1217⟩,⟨Z1655,Z4010,Z1655,Z1655⟩,⟨Z2348,(R (R Z4161 u51 51) u63 63),Z2348,Z2348⟩⟩⟩,⟨⟨⟨Z187,Z2418,Z187,Z187⟩,⟨Z803,(R (R (R Z3184 u30 30) u58 58) u64 64),Z803,Z803⟩,⟨(R (R Z1390 u89 89) u123 123),Z3908,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨(R u101 Z1889 101),(R Z4057 u43 43),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z462,(R u121 (R u113 Z2525 113) 121),Z462,Z462⟩,⟨Z895,Z3304,Z895,Z895⟩,⟨Z1543,Z3949,Z1543,Z1543⟩,⟨(R u101 (R u71 Z2000 71) 101),Z4108,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨(R Z595 u108 108),(R u113 (R u101 Z2732 101) 113),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1076,Z3566,Z1076,Z1076⟩,⟨Z1598,(R Z3982 u27 27),Z1598,Z1598⟩,⟨(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z4143 u43 43),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R Z2220 u105 105) u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z736 71),Z2834,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1225,Z3829,Z1225,Z1225⟩,⟨Z1712,(R Z4033 u63 63),Z1712,Z1712⟩,Z2362⟩⟩,⟨⟨⟨(R u71 Z321 71),Z2435,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z840 65),(R Z3208 u125 125),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1423,(R Z3924 u43 43),Z1423,Z1423⟩,⟨(R u101 Z1901 101),Z4067,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z485,(R (R (R Z2562 u49 49) u52 52) u58 58),Z485,Z485⟩,⟨Z947,Z3317,Z947,Z947⟩,⟨Z1550,Z3953,Z1550,Z1550⟩,⟨Z2055,(R Z4113 u63 63),Z2055,Z2055⟩⟩,⟨⟨Z599,Z2766,Z599,Z599⟩,⟨Z1193,Z3615,Z1193,Z1193⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z3991 u43 43),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u60 (R u44 Z2239 44) 60),(R Z4148 u51 51),(R u60 (R u44 Z2239 44) 60),(R u60 (R u44 Z2239 44) 60)⟩⟩,⟨⟨Z754,Z2850,Z754,Z754⟩,⟨Z1231,Z3873,Z1231,Z1231⟩,⟨Z1749,(R Z4038 u27 27),Z1749,Z1749⟩,Z2369⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1191667 ok1191667)
