import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2236542 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11543830572) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235113123) (lf 117111747322053) (lf 8389501035)) (node (node (lf 112710479093893) (lf 11274838056) (lf 112710479093893) (lf 112710479093893)) (lf 128104447385737) (lf 1827023) (lf 140754200477928)) (node (node (lf 99516339626131) (lf 1695811) (lf 99516339626131) (lf 99516339626131)) (lf 26941055115281) (lf 14832853147) (lf 3457297)) (node (lf 10478164982626875818004) (lf 101717107974313) (lf 106993846205060452603936802) (lf 3342673))) (node (node (node (lf 4630683653) (lf 14228185172) (lf 4630683653) (lf 4630683653)) (lf 88255274378863047984037892) (lf 128107132035271) (lf 138554371571884)) (node (node (lf 1433759) (lf 109962706092076) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 696403) (lf 16846250171)) (node (node (lf 7822230220957683957892) (lf 116561655005256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959873587) (lf 105180088500219139439820828) (lf 3375401)) (node (lf 8117414155484147122316) (lf 1414197357163462682) (lf 13208364209916567371814) (lf 3539301))) (node (node (node (lf 1122439) (lf 102264782405656) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 1925325) (lf 7315529777)) (node (node (lf 10805715081) (lf 116560312827956) (lf 10805715081) (lf 10805715081)) (lf 130304007577765) (lf 990909030104334484) (lf 1153060608667254972)) (node (node (lf 10330320810210796666888) (lf 16912449615) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 169328347856916) (lf 139103053652125) (lf 3424565)) (node (lf 12819095703) (lf 139100906021021) (lf 7047274537) (lf 3424627))) (node (node (node (lf 110511187370117) (lf 102265050841116) (lf 110511187370117) (lf 110511187370117)) (lf 6715398561535624495238) (lf 14027432133) (lf 2056419)) (node (node (lf 29138736029715) (lf 136351656640566) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 991305) (lf 3326211)) (node (node (lf 10404369013426501148690) (lf 138555109113976) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 170427993702438) (lf 12986944728738600452128) (lf 3473729)) (node (lf 123705863938201) (lf 21475229728) (lf 136355080093896) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 12214919222) (lf 1597573) (lf 1597573)) (lf 29139809902627) (lf 918844288368394372) (lf 7315693645)) (node (node (lf 918828892453732493) (lf 13892911144) (lf 918828892453732493) (lf 918828892453732493)) (lf 8560118005452542083208) (lf 6510223437) (lf 140754200363192)) (node (node (lf 99516339658901) (lf 15033172035) (lf 99516339658901) (lf 99516339658901)) (lf 3288670225) (lf 1810525) (lf 3195163)) (node (lf 88521223397517) (lf 136901614297257) (lf 59930430972003) (lf 3539285))) (node (node (node (lf 13221568645) (lf 1106020) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 1044949476249747652) (lf 909415)) (node (node (lf 1187857) (lf 123156845821996) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 14698569875) (lf 1711436586065690716)) (node (node (lf 3691192343) (lf 136352864600136) (lf 3691192343) (lf 3691192343)) (lf 12550840499) (lf 139103053766869) (lf 3522857)) (node (lf 6375612447) (lf 138001528610971) (lf 9076870068535266394278) (lf 3457383))) (node (node (node (lf 1122313) (lf 10201194520) (lf 1122313) (lf 1122313)) (lf 88858040197222780681601030) (lf 1925315) (lf 1657384043480219696)) (node (node (lf 14027071633) (lf 136351522422836) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486564) (lf 778311) (lf 25636585566)) (node (node (lf 101715631349911) (lf 126458065109076) (lf 101715631349911) (lf 101715631349911)) (lf 101716973740197) (lf 794719) (lf 3359031)) (node (lf 6509830175) (lf 139100905906333) (lf 7047258153) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 10469629980) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 15906480325) (lf 1859763)) (node (node (lf 29139004497941) (lf 109963645616186) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 8120967253) (lf 3482023)) (node (lf 120409073885339) (lf 105015777091751) (lf 1153045214564942032) (lf 3178821)) (node (lf 1008894837821505680) (lf 680003) (lf 1925227) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 1597575) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 927851487757353094) (lf 7315497005)) (node (node (lf 647199) (lf 126455112319016) (lf 647199) (lf 647199)) (lf 32438613270563) (lf 5436416017) (lf 8389615707)) (node (node (lf 117110136316053) (lf 15435874371) (lf 117110136316053) (lf 117110136316053)) (lf 97318390276241) (lf 68725718605853) (lf 3391773)) (node (lf 121506572230797) (lf 136901614280857) (lf 13134568226422340206660) (lf 3490145))) (node (node (node (lf 11074183301) (lf 16644104312) (lf 11074183301) (lf 11074183301)) (lf 810742502202319010) (lf 1044949476249731208) (lf 131407411994799)) (node (node (lf 3288473609) (lf 138550008840236) (lf 3288473609) (lf 3288473609)) (lf 11068262641749675245580) (lf 51132995510293) (lf 208915598770268)) (node (node (lf 100615582834835) (lf 15033172047) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 139103322218709) (lf 3309867)) (node (lf 10551960966121102983190) (lf 9224227824150620029082) (lf 9076870067985174806694) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 10201366552) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 5436448837) (lf 811091)) (node (node (lf 1812111379) (lf 13087719478) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 6375923735) (lf 17249042656)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 101716973625493) (lf 122610177917086) (lf 3522871)) (node (lf 2214797329) (lf 1135011022429847708) (lf 8121032777) (lf 3473785))) (node (node (node (lf 1155085) (lf 10469802012) (lf 1155085) (lf 1155085)) (lf 10920940892388331929636) (lf 15906480269) (lf 16712130743)) (node (node (lf 29139004465157) (lf 123157785346106) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 8120868889) (lf 3211529)) (node (lf 981886983952629915) (lf 135802505322647) (lf 1153045214564843680) (lf 3244363)) (node (lf 2885984291) (lf 1728707) (lf 109412288176133265261609002) (lf 3539327)))) (node (node (node (node (lf 1409359877) (lf 1695751) (lf 1409359877) (lf 1409359877)) (lf 29140078338053) (lf 5436416069) (lf 139104127639725)) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (lf 102816082665643) (lf 1008921229322191048) (lf 1007675)) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (lf 3691421747) (lf 68725718556749) (lf 3309861)) (node (lf 6936696433977169445004) (lf 1116994424628641944) (lf 13134568226422339960868) (lf 3375461))) (node (node (node (lf 1105927) (lf 92369177608216) (lf 1105927) (lf 1105927)) (lf 810742502202318980) (lf 12175328519692063703106) (lf 7449976881)) (node (node (lf 82209907429036952849055752) (lf 13087703092) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103915728511147) (lf 117112149942421) (lf 1153060609606910172)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 6863008549520194945170) (lf 139103322218653) (lf 3457325)) (node (lf 14966595743) (lf 103916399665309) (lf 57731273498697) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 92369446043676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875314855) (lf 6241755205) (lf 2056439)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 696345) (lf 3227907)) (node (node (lf 828750302635262088) (lf 16643981412) (lf 828750302635262088) (lf 828750302635262088)) (lf 828761849185206420) (lf 53332689952801) (lf 3350935)) (node (lf 88521357631641) (lf 105015575691422) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 24740957888517) (lf 94569274638376) (lf 24740957888517) (lf 24740957888517)) (lf 101716705222823) (lf 778319) (lf 141303956300009)) (node (node (lf 83418980732527781374738436) (lf 138550948364346) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719405) (lf 6376104027) (lf 3244303)) (node (lf 18143888236557) (lf 9076653869361651925142) (lf 7181475939) (lf 3457357)) (node (lf 11476967587) (lf 55531042054213) (lf 16040943787) (lf 10470088732))))) (node (node (node (node (node (lf 1106053) (lf 12080021511) (lf 1106053) (lf 1106053)) (lf 8338730055520019054755) (lf 112713432342661) (lf 68726792478821)) (node (node (lf 112711552966797) (lf 13087604776) (lf 112711552966797) (lf 112711552966797)) (lf 6789194545579406164104) (lf 1958095) (lf 1153058410315186360)) (node (node (lf 117108525670547) (lf 1695939) (lf 117108525670547) (lf 117108525670547)) (lf 3288703017) (lf 14967070931) (lf 3178773)) (node (lf 10478164982626875817996) (lf 101717107974297) (lf 15772475619) (lf 3424597))) (node (node (node (lf 4630814725) (lf 15033171975) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 128106595147913) (lf 1957999)) (node (node (lf 1695903) (lf 11543371820) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 679955) (lf 16846119099)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 123709890978005) (lf 3408169)) (node (lf 8117414157133615890572) (lf 11585104749883086422042) (lf 13208337187768711561254) (lf 3359079))) (node (node (node (lf 1237127) (lf 10201096216) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 1794255) (lf 1657385143260479568)) (node (node (lf 11879456905) (lf 123157382692916) (lf 11879456905) (lf 11879456905)) (lf 130304812884133) (lf 120960574849172) (lf 8255299679)) (node (node (lf 88520954929301) (lf 16913129596) (lf 88520954929301) (lf 88520954929301)) (lf 1387137825643986964) (lf 9298167940976811344076) (lf 3473717)) (node (lf 1318945) (lf 103915996946589) (lf 66527500754985) (lf 3473779))) (node (node (node (lf 92919001391241) (lf 10469531676) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 14832771277) (lf 2056403)) (node (node (lf 29139004465171) (lf 138550679928886) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 598041) (lf 3350935)) (node (lf 102815008792731) (lf 170427993702422) (lf 141302345490593) (lf 3506497)) (node (lf 123705863938193) (lf 21475229728) (lf 136355080093864) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 12482723847) (lf 1204359) (lf 1204359)) (lf 55528894275619) (lf 954875284410613892) (lf 7315693613)) (node (node (lf 253969) (lf 116559507521576) (lf 253969) (lf 253969)) (lf 8560118009301034123400) (lf 53331750395921) (lf 2056315)) (node (node (lf 117108525703317) (lf 15033983072) (lf 117108525703317) (lf 117108525703317)) (lf 401449) (lf 68725987057755) (lf 3244315)) (node (lf 121506840682651) (lf 136901614297241) (lf 57731139264549) (lf 3277149))) (node (node (node (lf 10000375941) (lf 15435874311) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 936859236700815496) (lf 909359)) (node (node (lf 1140957193) (lf 11543543852) (lf 1140957193) (lf 1140957193)) (lf 1417261) (lf 981901281160872082) (lf 208915598884972)) (node (node (lf 3691175955) (lf 138551887888456) (lf 3691175955) (lf 3691175955)) (lf 12148170915) (lf 121510733455517) (lf 3195179)) (node (lf 2080595991) (lf 138001260044443) (lf 8781695141208057757862) (lf 3539303))) (node (node (node (lf 22541129293829) (lf 13892780056) (lf 22541129293829) (lf 22541129293829)) (lf 88859811084653856798556166) (lf 1925339) (lf 1007715)) (node (node (lf 14027202705) (lf 138550545711156) (lf 14027202705) (lf 14027202705)) (lf 8707655931444491223180) (lf 778263) (lf 25636487262)) (node (node (lf 101715631349909) (lf 136353669906516) (lf 101715631349909) (lf 101715631349909)) (lf 101716973740181) (lf 778331) (lf 3408183)) (node (lf 2214830105) (lf 851282596235411612) (lf 66527500738633) (lf 3408249))) (node (node (node (lf 6198790635083801870468) (lf 13892812828) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663461) (lf 13758931085) (lf 1728691)) (node (node (lf 46731190542357) (lf 12482895930) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 6510256153) (lf 3514795)) (node (lf 102815008776339) (lf 105015777091735) (lf 1013431976714698912) (lf 3195205)) (node (lf 1008894837821472912) (lf 811075) (lf 7449976939) (lf 3441023)))) (node (node (node (node (lf 1597603) (lf 13422362631) (lf 1597603) (lf 1597603)) (lf 29139809902597) (lf 8486430125394151096454) (lf 68726792429645)) (node (node (lf 9961593105864873607174) (lf 136350717116456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994520702001000833058) (lf 6510223377) (lf 8389615675)) (node (node (lf 99516339626117) (lf 15436636262) (lf 99516339626117) (lf 99516339626117)) (lf 97318457409680) (lf 68725987057749) (lf 3359007)) (node (lf 103914654638229) (lf 136901614182553) (lf 13134568226422340206628) (lf 3514795))) (node (node (node (lf 13221666949) (lf 16912449543) (lf 13221666949) (lf 13221666949)) (lf 774711505958748292) (lf 647245) (lf 131407344681134)) (node (node (lf 5435957257) (lf 100067638165556) (lf 5435957257) (lf 5435957257)) (lf 11068532859376786292772) (lf 12544200348022960848916) (lf 141304224653533)) (node (node (lf 100615985504407) (lf 15034081376) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 123709890928797) (lf 3326251)) (node (lf 10805829787) (lf 9224227824150619963546) (lf 1908841) (lf 3408241))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774371) (lf 6241787981) (lf 811059)) (node (node (lf 1812127763) (lf 109963377180726) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 794709) (lf 17249009888)) (node (node (lf 828750302635278484) (lf 136354475212896) (lf 828750302635278484) (lf 828750302635278484)) (lf 103915996881045) (lf 1843297) (lf 3359035)) (node (lf 6509830169) (lf 105015911309487) (lf 8121032745) (lf 3539321))) (node (node (node (lf 15944059559941) (lf 126454307012636) (lf 15944059559941) (lf 15944059559941)) (lf 89464347790445215167578120) (lf 8707854109071898083468) (lf 16577781943)) (node (node (lf 46731190509573) (lf 12483067962) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 8120967241) (lf 3326217)) (node (lf 981886983952621714) (lf 135801968320663) (lf 1153045214430625952) (lf 3260747)) (node (lf 2886000675) (lf 1859779) (lf 16040960235) (lf 10200743943)))) (node (node (node (node (lf 2483101701) (lf 1105999) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 44535120437257) (lf 139104127393965)) (node (node (lf 1695889) (lf 102266124582956) (lf 1695889) (lf 1695889)) (lf 102815948431523) (lf 941365585509941392) (lf 16980599019)) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 51132995575837) (lf 3211559)) (node (lf 8117288054694580748428) (lf 1116994424494424216) (lf 1892455) (lf 3391845))) (node (node (node (lf 73735) (lf 94568200896536) (lf 73735) (lf 73735)) (lf 1368103) (lf 1695949) (lf 7449944113)) (node (node (lf 9731940489) (lf 109963242962996) (lf 9731940489) (lf 9731940489)) (lf 130304007577771) (lf 120960574963908) (lf 1153060609606910140)) (node (node (lf 18143619768329) (lf 15436734566) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 139103053717709) (lf 3522861)) (node (lf 10671579287) (lf 139100906021045) (lf 57731273498665) (lf 3539313))) (node (node (node (lf 84122371432581) (lf 94568469331996) (lf 84122371432581) (lf 84122371432581)) (lf 127005338427555) (lf 7315497029) (lf 2023651)) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 794697) (lf 3252619)) (node (node (lf 1269787) (lf 16912449636) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 6510321697) (lf 3375425)) (node (lf 123705863954589) (lf 21475229728) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 98967321215016) (lf 42334217805837) (lf 42334217805837)) (lf 128104447402121) (lf 909391) (lf 141303956299961)) (node (node (lf 86321931657363) (lf 13422362691) (lf 86321931657363) (lf 86321931657363)) (lf 3288719401) (lf 6241869851) (lf 3260687)) (node (lf 51129505521691) (lf 9076626847213796245654) (lf 6778806307) (lf 3490125)) (node (lf 15235063971) (lf 55530236715013) (lf 9224444023324234498218) (lf 11274616839))))) (node (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 117111478853765) (lf 68726792478765)) (node (node (lf 918820095555379332) (lf 109962437656616) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123428) (lf 1712209) (lf 140754200477880)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (lf 3288702993) (lf 14698569883) (lf 3522841)) (node (lf 10478164982626875768844) (lf 136901614297269) (lf 15504007331) (lf 3473749))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (lf 99517145063587) (lf 128107132035269) (lf 909419)) (node (node (lf 1695919) (lf 13892943916) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 14698586323) (lf 1135045110511911098)) (node (node (lf 30238247673875) (lf 13422592072) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 139103322218715) (lf 3424553)) (node (lf 2214846491) (lf 105016045559979) (lf 13208364209916567142438) (lf 3408231))) (node (node (node (lf 1368199) (lf 13087473688) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 1925327) (lf 1657385143260479536)) (node (node (lf 14026940553) (lf 12080414772) (lf 14026940553) (lf 14026940553)) (lf 130303739076749) (lf 778323) (lf 210014909087838)) (node (node (lf 84122774184073) (lf 123159530176596) (lf 84122774184073) (lf 84122774184073)) (lf 1387137825643986964) (lf 1826911) (lf 3506485)) (node (lf 2214846493) (lf 139100905971885) (lf 8121032805) (lf 3539315))) (node (node (node (lf 110511187435657) (lf 13087506460) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707362447494) (lf 15906513101) (lf 2056371)) (node (node (lf 46731190509587) (lf 12482797626) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 991257) (lf 3416479)) (node (lf 102814874558611) (lf 1396146124410372118) (lf 141302345474209) (lf 3522881)) (node (lf 123705863905425) (lf 21475229728) (lf 128108541313192) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 12483354682) (lf 1335431) (lf 1335431)) (lf 29140078370853) (lf 1630279) (lf 8389501005)) (node (node (lf 385041) (lf 123156577386536) (lf 385041) (lf 385041)) (lf 8560118009301034107016) (lf 5436448785) (lf 1024123)) (node (node (lf 99516071190661) (lf 819267) (lf 99516071190661) (lf 99516071190661)) (lf 401425) (lf 68725718605909) (lf 3277083)) (node (lf 86322065875085) (lf 101716973658265) (lf 59930162520133) (lf 3318163))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 1044945627757707400) (lf 7449960551)) (node (node (lf 5435957261) (lf 126455380754476) (lf 5435957261) (lf 5435957261)) (lf 26941055131685) (lf 1744981) (lf 208915598884956)) (node (node (lf 3691241495) (lf 14227767375) (lf 3691241495) (lf 3691241495)) (lf 12148170899) (lf 139103053766813) (lf 3244331)) (node (lf 6375596059) (lf 7010609527555859234970) (lf 9076843046387410583718) (lf 3359083))) (node (node (node (lf 22541666164741) (lf 116558433779736) (lf 22541666164741) (lf 22541666164741)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486540) (lf 581655) (lf 141304224751841)) (node (node (lf 101715094446217) (lf 138552693194836) (lf 101715094446217) (lf 101715094446217)) (lf 103915996995749) (lf 778271) (lf 3424567)) (node (lf 2214830097) (lf 1135011022429913260) (lf 66527500738601) (lf 3424633))) (node (node (node (lf 7379454313395251101828) (lf 116558702215196) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 57727112241189) (lf 15906611405) (lf 1126035161941164210)) (node (node (lf 29138736029701) (lf 13893058618) (lf 29138736029701) (lf 29138736029701)) (lf 16040452267) (lf 8120868937) (lf 3547567)) (node (lf 120409073901723) (lf 135802505339063) (lf 1153045214564941984) (lf 3227973)) (node (lf 1335331) (lf 1614019) (lf 7315742763) (lf 3473791)))) (node (node (node (node (lf 873787397950718084) (lf 13422878792) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894308389) (lf 1035941177349128326) (lf 68726792429613)) (node (node (lf 1187975) (lf 138549740404776) (lf 1187975) (lf 1187975)) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 1007723)) (node (node (lf 117108525670533) (lf 16643981379) (lf 117108525670533) (lf 117108525670533)) (lf 97318457376912) (lf 53332555702301) (lf 3178785)) (node (lf 121506840682645) (lf 833265998702641304) (lf 13134550210374361710628) (lf 3539297))) (node (node (node (lf 13221798021) (lf 16912539772) (lf 13221798021) (lf 13221798021)) (lf 810740302977712260) (lf 876621) (lf 131407076245678)) (node (node (lf 3288604689) (lf 102266661453876) (lf 3288604689) (lf 3288604689)) (lf 11068532859376786292748) (lf 121510330785989) (lf 141304224653501)) (node (node (lf 711652314142883974) (lf 819279) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824099) (lf 139103322218701) (lf 3391789)) (node (lf 10805829783) (lf 9224218816401005428890) (lf 7047274597) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 136349643374616) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 7315529805) (lf 679987)) (node (node (lf 5570256915) (lf 12214460470) (lf 5570256915) (lf 5570256915)) (lf 3288719403) (lf 696393) (lf 3162371)) (node (node (lf 828746454143238280) (lf 138553498501216) (lf 828746454143238280) (lf 828746454143238280)) (lf 846777897163571364) (lf 53332690051105) (lf 3391803)) (node (lf 6509830161) (lf 105015911309471) (lf 7047028777) (lf 3187075))) (node (node (node (lf 24740957921293) (lf 136349911810076) (lf 24740957921293) (lf 24740957921293)) (lf 10920940892388331929608) (lf 1695823) (lf 2039929)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 6510157849) (lf 3162383)) (node (lf 1286173) (lf 7010591510958326464662) (lf 1859683) (lf 3293515)) (node (lf 6644097059) (lf 1613893) (lf 15906726115) (lf 10201653272)))) (node (node (node (node (lf 4630585349) (lf 1695879) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 4899512329) (lf 138554371817644)) (node (node (lf 1302663) (lf 11543273516) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 1008921229322190992) (lf 16980599003)) (node (node (lf 7822122132367603810436) (lf 13422420040) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 68725718556701) (lf 3227943)) (node (lf 8117414157133615939732) (lf 1531963) (lf 61029808365607) (lf 3424613))) (node (node (node (lf 188423) (lf 98966247473176) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 1679555) (lf 7449747505)) (node (node (lf 10805715085) (lf 12080242740) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 120960574963860) (lf 1153060609606779068)) (node (node (lf 18143619751945) (lf 16643981391) (lf 18143619751945) (lf 18143619751945)) (lf 1387137825643986964) (lf 121510330736797) (lf 3375413)) (node (lf 12819095707) (lf 103916399599773) (lf 8121032807) (lf 3359091))) (node (node (node (lf 92918464454789) (lf 98966515908636) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298467) (lf 7315628109) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 12214632502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 991329) (lf 3285391)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 53332555735073) (lf 3408193)) (node (lf 123705863954585) (lf 2621488) (lf 128108608430249) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 100066832859176) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289445) (lf 1712335) (lf 136905775456441)) (node (node (lf 99516071190675) (lf 13423370312) (lf 99516071190675) (lf 99516071190675)) (lf 401455) (lf 6376087579) (lf 3293455)) (node (lf 18143888187405) (lf 9076653869361651826838) (lf 7181492323) (lf 3178833)) (node (lf 11476983971) (lf 55531042086981) (lf 1941613) (lf 11275395112))))) (node (node (node (node (node (lf 1335429) (lf 12214255623) (lf 1335429) (lf 1335429)) (lf 24741763391523) (lf 117111747289221) (lf 8389501029)) (node (node (lf 918828891648401540) (lf 11274936360) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 5436448841) (lf 136905708339384)) (node (node (lf 86321931657349) (lf 14228676692) (lf 86321931657349) (lf 86321931657349)) (lf 401453) (lf 9224371956933029675162) (lf 3162395)) (node (lf 88521223397525) (lf 101717107875993) (lf 15772442787) (lf 3490133))) (node (node (node (lf 11074084997) (lf 819207) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 128106595131529) (lf 7449960495)) (node (node (lf 927837191354318982) (lf 116559775957036) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 14295916691) (lf 2072701)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 123709890977949) (lf 3457321)) (node (lf 2214846487) (lf 105015911211163) (lf 9076870068535266394310) (lf 3424615))) (node (node (node (lf 1630343) (lf 109961363914776) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 1794243) (lf 1657385142991847472)) (node (node (lf 11879587985) (lf 126455917625396) (lf 11879587985) (lf 11879587985)) (lf 6936768500368374268044) (lf 680007) (lf 25636585582)) (node (node (lf 101715094462613) (lf 14227898452) (lf 101715094462613) (lf 101715094462613)) (lf 169328347742228) (lf 6510338139) (lf 3522869)) (node (lf 2214846489) (lf 139100905971869) (lf 7047258185) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 109961632350236) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707295297670) (lf 14832738501) (lf 1859795)) (node (node (lf 46732801122323) (lf 13087752250) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 6510256201) (lf 3449251)) (node (lf 120407060603027) (lf 170427993604118) (lf 141302345375905) (lf 3547567)) (node (lf 725166411895472272) (lf 565315) (lf 136355079848104) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 1105987) (lf 1335443) (lf 1335443)) (lf 24741763391493) (lf 6912811079) (lf 8389500973)) (node (node (lf 647185) (lf 11275108392) (lf 647185) (lf 647185)) (lf 1400875) (lf 6510223433) (lf 8389615723)) (node (node (lf 117108257235077) (lf 1597540) (lf 117108257235077) (lf 117108257235077)) (lf 97318524526761) (lf 51133398294557) (lf 3326235)) (node (lf 121506572230805) (lf 136901614280873) (lf 59930162520101) (lf 3375457))) (node (node (node (lf 13221601413) (lf 16643981319) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 1044949476249747592) (lf 7449927727)) (node (node (lf 2214731785) (lf 136350985551916) (lf 2214731785) (lf 2214731785)) (lf 59926672416811) (lf 51132995624981) (lf 1711436586065690716)) (node (node (lf 87421443301523) (lf 14228774996) (lf 87421443301523) (lf 87421443301523)) (lf 12550856883) (lf 123709890928845) (lf 3260715)) (node (lf 6375596055) (lf 9224227824150620029098) (lf 9076870068535266164902) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 123155503644696) (lf 40134925950981) (lf 40134925950981)) (lf 96218610196643) (lf 1679437) (lf 1007667)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 8707709974640019669132) (lf 6376022039) (lf 17249042680)) (node (node (lf 6789122479188201341064) (lf 15033204832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 123710025195679) (lf 3473719)) (node (lf 6509830173) (lf 1135011022429913244) (lf 57731139051561) (lf 3449251))) (node (node (node (lf 7379454317793297612932) (lf 123155772080156) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 57727649128487) (lf 14832738445) (lf 16712130791)) (node (node (lf 46732801155093) (lf 116560715481146) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 5704851481) (lf 3383707)) (node (lf 981871590655615122) (lf 105015642742935) (lf 9445746397716005126304) (lf 3195211)) (node (lf 2617548835) (lf 1630403) (lf 7449960491) (lf 3506559)))) (node (node (node (node (lf 1089541) (lf 647175) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 1646665) (lf 68726792233005)) (node (node (lf 1302673) (lf 98967589650476) (lf 1302673) (lf 1302673)) (lf 10994736881380318601250) (lf 123709085524113) (lf 1007707)) (node (node (lf 117110136348821) (lf 16644595832) (lf 117110136348821) (lf 117110136348821)) (lf 1466419) (lf 68725987057693) (lf 3178789)) (node (lf 121508719763613) (lf 1116994424628740248) (lf 13134568224772871192612) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 85772107743256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 810742502000967812) (lf 876635) (lf 7449976937)) (node (node (lf 5436088337) (lf 12080144436) (lf 5436088337) (lf 5436088337)) (lf 11068532859376786243596) (lf 121510330785941) (lf 141304224522429)) (node (node (lf 819742003734659206) (lf 1695844) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550824083) (lf 123709890863261) (lf 3440941)) (node (lf 12819112095) (lf 103916399665325) (lf 66527500755045) (lf 3457393))) (node (node (node (lf 79791760533807327459983364) (lf 138548666662936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005338443943) (lf 5436448781) (lf 1666398938913718322)) (node (node (lf 10134659219) (lf 13893025846) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 991317) (lf 3195139)) (node (node (lf 828750302635278472) (lf 15435874404) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163571348) (lf 6510338081) (lf 3522875)) (node (lf 87046200935750735069642768) (lf 105015844126878) (lf 66527500509225) (lf 3219847))) (node (node (node (lf 42333143965709) (lf 138548935098396) (lf 42333143965709) (lf 42333143965709)) (lf 10920940892388331913224) (lf 663631) (lf 25233924200)) (node (node (lf 46732801122309) (lf 136351925076026) (lf 46732801122309) (lf 46732801122309)) (lf 1450033) (lf 8120967193) (lf 3211535)) (node (lf 18143888236565) (lf 9076653869361651925158) (lf 6913040483) (lf 3342667)) (node (lf 11208532131) (lf 55530505183301) (lf 15906726059) (lf 10469212167)))) (node (node (node (node (lf 2483200005) (lf 14227767303) (lf 2483200005) (lf 2483200005)) (lf 88253503491431971867082756) (lf 128106595147973) (lf 130307833036972)) (node (node (lf 1433735) (lf 13087637548) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 1728595) (lf 16980598971)) (node (node (lf 7822230218758660702340) (lf 13893173320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187603) (lf 68725718491165) (lf 3260711)) (node (lf 8117414157133615939724) (lf 1414197357163462698) (lf 13208364209916567371846) (lf 3457381))) (node (node (node (lf 319495) (lf 100065759117336) (lf 319495) (lf 319495)) (lf 56627600613411) (lf 1794253) (lf 7315726385)) (node (node (lf 11879456909) (lf 13893009460) (lf 11879456909) (lf 11879456909)) (lf 130303739125901) (lf 117112082825364) (lf 1139548160517701820)) (node (node (lf 2214797333) (lf 16644694136) (lf 2214797333) (lf 2214797333)) (lf 169328347856932) (lf 139103053717661) (lf 3391797)) (node (lf 14966579355) (lf 139100906021037) (lf 7047274569) (lf 3391859))) (node (node (node (lf 92919001325701) (lf 100066027552796) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 100344827939109294114897932) (lf 2023603)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 794649) (lf 3293443)) (node (node (lf 10404368998033204142098) (lf 138553901154406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 6510223393) (lf 3440961)) (node (lf 88521223381137) (lf 2621472) (lf 136904835670185) (lf 3441021))) (node (node (node (lf 95118293049477) (lf 102265856147496) (lf 95118293049477) (lf 95118293049477)) (lf 128105521160357) (lf 1695943) (lf 141303956185273)) (node (node (lf 117108257235091) (lf 647235) (lf 117108257235091) (lf 117108257235091)) (lf 3288703017) (lf 14832853203) (lf 3326223)) (node (lf 10477894764999764770828) (lf 9076653868811560468630) (lf 6913024035) (lf 3211601)) (node (lf 15235080355) (lf 97926090784102505085681668) (lf 7315742821) (lf 11543085063))))))
set_option maxRecDepth 524288 in
private def p2236542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ac1ad4b138c9e194c357879f8f3e164a588c5df00d210b2587c57d0afe261a586c32116170f6c584c99914a12c1e18c833e960b049c0928990949308545244b0387f22b9a51ac2390e4f28d43934b018d5627a43244aff84a227ea528c12906c51e7e528879e8e0b181c35546ed8dda1c1257ec75d07bd1bde37b809295f7103c57cc5770b3d2bde1c9868495eb045c1ab497b8cc615cc23084ba8ddf1bbc094897a95e71d7c3a68ad895e317643404aef81060b3a374c6e90e4d2bb6049877d0faa1bd2575c25906ed118e23284630d811c963e78724932709dc1f189930e491dc63b8843895d328bc3914ae78aee1642572c3f90b8e1662571c23b04e12b862e4804904ed2b7e18383e48f1715142b7477384a20dda36ec78b08721b743b94add84820d8256dc3bf053e0b3a4dbc1dd136d2b66122836095ab0c1c3078ad495af16cc2c885990aee086c10a88ad0bb621e256ac69315a71aac568c9a107b90d9601e803f06c90e961d283d0959f164c32586aa959b16ec12282709413193c5044acb93e21aaa4bcc979067d2b2629884c2847303bc1a342318462001c11c450181b214040b74703818e029a07cc00101f21b543ea8702958f19dc2e28870958b070c1ef4ac3894a12ea3f2c7e50fce1cf2560c9970fb12afe08784be957b0184202842c9577100425d4ab98c5215243654ab786360cfa55ac5770b252ace20a85dd08212ac63e787de85db17cc31982f305da0eba4b8c6290b8225c2557c699073d2ab632786c894b3192c32785950f0f263c19f4783919208544ac42f185e20b9c14546e78dce0d1432786550d5a12cc3ef86eb8f9e1e0a373c7410e8a1b9c37587df0f0e29622b3c1b50acd2aae32786ac95532a6c0538aa782c60f541d84a9b85322a6a552c6290c852a8e0b28a0e954328c4324476f8ede10e254fc68d0d552a761db83b095370f4c1d74a998da61af254bc29b07692a561ec83b08dc71b8c3bb4a938a921b2253cc3b1076a06dc53c4a91861e029a547c3c10d792a3637787e50d912a2e12a83d306e92a261c98a878bbe1a22542c10b02a12a0e33384bc950304041ab40b1816202bc1f24a0193aa1f62146c28b03ee0a323d1ca010f4529fe12a80a694fb042c0aa4a7b8ce21a1a53cc2eb014d295e0238a5694ef25e433b4a758cee25e45244a73878a29c6113835a94df089c53347118fba1c420dcc5690ae606e40f34a6d88d2119c35c4a6b84b20a22534c22914cf0f141aa473f868e1b96372873e943f0c6450f4a658f3e19dc37487d094c71a3430a86aa94c30f9452fc9a30b311e6e523879b1431297628e8a5b8d261ab252cc4b30c9a1ab252bc68714ab19bc20a4a4b9496289a2b3c56703d1294e32c83b08e730adc39c86aa94a31ee43f04a4f84460c3c1278286949b0944198837a949710bc21684010939292618c8342948f15dc2db8594948b0054521c3ed07de10b2520c98f0b2928fe16382c908e2021251ec79f0f721e121bec65f06f928ee128833106e928e61728a37836e029a51ac6e90e8525f623e847f085d1ce63f087b90e711e6e4be879a94671664518c7b3145f1f743cd4a2d851a0a2c0fb8236945708941aa4a29894a12f2513c42f085a118420549ad8b8a26b2512c6e70f9a19da4d6c3e30ecb1d944d686768e131f5c38447358fba1cd2511c32d01fa0d5a4d1c9a30f352886372879a943f0f6c19e8a1d92ee1d7250dc0ff02a91cae3eb872a8a9f153c2834a198b6e19da483c9070029285e1c9838d119128563668688942716f433b4a11904224bc0534a0f894e03723cec7cf0f39239e473880d00291cbe38687af0e5d283608881548dcb1b943ae83da94170e441c688928e3f1ebc38f4a0993c20f72503c385140b19c43424a03932e1c82500c7e70f6127fe04984390dee1f5c3b749fb86ee0dec0e081348e9327ec3a449fd87be26641b149fb8dde27e63ad83de93ef14cc25e49f58a7e1af24f9c531097927c64d083e49337266c1ee47918f261e424f7c3910d0d27b618583dc93d7072c1ef49e98fb61eca4f3c6450d8a27964ea87b093c70cb4082835693c326fc36349df87c626fe4df87e48f4f1f3c3d347518dda1d424eec1cf07bd276e0ad83a093b3073c1f049d78f3227563f387e493a70c2c1f149d18f4e1f3c3f549cf864e0de24e6c69f0cd9272e3e787cc939318a432249c783960f924e2c53f0d7d270e3f5874d8f9e1d324e0c1d307c526fe3f3875a8e8f1bb43a347bd8cae1ab43de87e70fb126f607f84a7097926ee28e86ac9373081414649b783ca029a4dac7bd0cad26ce08b835a8dff024c37186fe9363083419f49af84360cfa4d6c6ed0fa526ae10a833e9353260c3ef49a786360d024d2c9a107bd268e3ee875c93431d743edc7dd0fb5267e1c58684933b1f9c3d1499b86c226663ad89978fce1d224cac3df0f9a264e3e7875e9323000404986d70fae1bda36dc0010db31b6c36c498f8e8626363dc879e93170c641a049898dda1d924c3c00108721b643e38770930b14c435c49838dce1d024c0c6ab0cee25fe3ed897d8fba1f2a4bdc74906c525e63e589778fba1cfa4bac3bd074e0b320edc1e303b6029a4b9c1f9054e1126224801492e309142d0896f8ca60d824b6c4dd09c2248a4b5c4dd128925a626e88da92cf17142de895692cb22bc4b1c30707b9) (ReplayFast.packedGroup 6 0x23bc4268b8f10d91f9e35e86c10d361a7430d80130fcd2e761208b9c9747072c586429186421a6455783a10d920a4436cc4fd0db12e8600980110f7d2e7611e8b04956b084455a4b8997122e7426c883e973f1a6436485450a9215b446d4b9d9736136441c4b9b9736136441d4b9b85fe136442b884110aa0c841ee875b0ec2265c3bc8ad910a62e2c5ccc4d3109d2e5e34c86c8972b0bfc1908b9396120f725c8c839171f0c845c6cb0913d52e2e33786cd0ae61a0424285b310a2182c3244b8991de2364453888b10da21345c3c1cb05fe2c3256ec32115b92e16443888113212e0e0dd80db026d2d7e1de807d058d2d5633184bc9633253c1058b0f921224c4411899095670bf430089fe95530c643e487d3132e1d1c40083411517048c5aa4a55865e0a6c11182510406196c1bd837702660f4c053806306220a0a097c0ff026204bc0a78a8b00c6029a529c32f06ea0de432c8673075e0a6c1314a4b85362d9c009491b866e2d7c0084917892e0332489c4e50f81243e26e84e5109d242e18c88010682241e4bb874a92071384272884691fb0cdc19a844691a30c7418f86da9173227c23782cd08d6130244fc46d08d213022a7c16307aa0eb20b6c4a50d4605b4291854e9107197c52948658c0e223a097c337094e04bc0b580dc908b1ac435585110a3e1a3c3b84821866a0ed240ec663097d204642c821510e1200618c83628ff30c641b045ab8b56196c2d747e780221f5a38bc3ed0981088636a86db0e2e1dc430982208fbb0ef455443ef88fe0fba00ac82500291f0e41a87c28f831fd43e047bf90621efa3dcc8090f711ede40287b68faf208448347ad905a1eb23d4c7f90f511e4e41487928f1b1ff43c6477b90021dea3b7c8150edd1f5634e8b188f9f11fc559444d903a11323e3c2f314951f1623f8a54882b11fc20a441188fe1042209c47f08251d6640e8758889b2044226401380261132004c00908990046008844c802b242c00a47c3923600523e0c84500291efe48b80148f73234400a47b7917200523d6c91300291ea643280148f27243c00a478d910600523bdc89f00291dbe47e80148eb3240c00a4447888e00521f8c3f1002910f621e801487db0fb400a43f387e60052370c7590dc11c3e3ac870e8de71d6437944398f1a10e2049c78d012500063c680008e3b1f1c38e476b8fae1dba36bc7d70dad1d9e3eb876a8deb1f5437a47078faa1c1a394c7670e511cee3b3873a8e031f3c38046fd8fba1bf23aac7dd0ea91be63c986f888bf1ee422f40b98f7202e23bcc7b90f6d1dd63dc87a88be31f9c2f841b18fce06c232bc7c30cad1c4e3e286568e031f0432b46fd8f7e195a2f8c7ad0be1117e3bc845e8df31dec22f44398eea10e20d8c713036102e638080b881271bf404946f58dea024a36fc6f90125000636f80008dc31b840004a4b8be618ca521ca43149529fe1c38a7e960b00f45824aa9865e2aa252bc3eb161d0bb624182ec944f290c513497b8a5e25ea1f7c3ef14ad2c662528b1895b7186456d4b818b6e2ad2559c3ef15652a6e1978a9a95170cbc54545678192159a539c32b14e52dfe1908362849b00fc1264249807e0922125c03f04950ffe1f383fe80b300ec02c40578076015a24ac4770929273e33889ce94df0cac5374a5587de2952036c04100d901ae020806a893711f424d449d88fa127224cc47d093104d60218134826f010c09b4265808a0992131c04504c50986022826084cf0114133496b89ae25aa255c3f1095510261f684088c67120c3194635890618d22a8c4810aa110561f7841488230fbc208441387de104a037c04100dd14060c7850096eb120423e8b7496fb18a42bb85a08df71bec04947418a3a1d025bdc31f063a084c36d46d78dae000202ec05d05052de63aa87dd0fd12dde06f819c96eb15ac4994b73931a16623abc7670ead1d4e3f387529473031c51c4b7186ee05241bf4b6f8ca6164a546c54515192db6329834296d70c4405349b58fce26d23cbc5fd059d160600085810dc21d643cb4b6985360eba5b3c6a1075d0a7614e82028db3057c00086d90e151cce4ea87c8874f0e9c16346e3852a10e4371873288df11b423782cc824304c40904ab191da2ac25b2c6670cc617ea5b1c32f077a2d7a5b0c32f16bf1a8414f83ae96bb1a3433b897f0d512d6e41c821510a12d662a6854b13fd2d5e311864296a32d440494b5581be05425a9c6230b612d4637a87d50e292d3e31488f48e8303d43a04571890211f42b847af8d1a1ab237dc7af0df50ece26885a2875b0ecc33283ac969b08141434b4b842a22aa5a4c31915b12d1e2a488f0968b01f40cc440b87da102a393c3430e4e09c253fc37906ee04cc53f4b41881a2d025a1c6230d8d2d061fa8428967f086c106888e967b174c33b47418e820d02558c80d014d1d063a08ab10d592cee111829b058d2ce614d8202966f05940ce4b358d1a1b22599c07d03be068a36ac7d50daa00023b6c7c70ed92cc612c806905151f363e687cf0f692cbe2ef806908612cb62c2866c96570e3c1ae4b29933a1f62593c99d0e411dde3bb8438964b0e3c3434b2386520edc1ad4b218da21a1258fc2150b9209da4e7c385139d2ba62bb85bb159a2ba42c94b1d8cba12ea58dc53f09792c662948506962f14cc2614a3786f60de41778a36962b)) (q (ReplayFast.packedGroup 6 0x245d44b4b841a2d2a19ec30b067a23cc10a8afd0471300627788e897ff1b944d34bfd934e074c5fdca1d07bd2fe63ad89d50d95299e2bb85bb0b251e2e533808b0f16233450388b48f172f0c185878b0ce2281c4f6875b0ec227543bc8bc111861a042b9856d0b6612142a286490bfa1ae434586c8973722fc5cd4bf78422164a5f9c37706f607045f7c0d702692e7e0e981cb10dd1e2e18588b30f160f1c42f81cb07ca1d6c4ea8b9e8f171b0435e868b0d361a745d9861b08c622645e4875b13aa2f7c364878b11b52ece46b8013001200443dc4a678d9a022c5e18bb30116299a5f0ca310c89299e3668bc30616299c337867111be236c0e989df93be2fb2533cbc317c2299c5f74be985de098a533c30b0d9a2fa45f98a6697eb1d6c4ea8bde97d30c2c5fa838517d22ee43668bf312452fd636688c317e71a645df4bf1870a1a1a5f7c30b0d9a0f743ad84eb13aa25445f6c69917692fae4df83dc94cf0814461894f070a0c9c1088a6711512fa618580550baa2f9e13b86e90ec20f725f2c38517c70c9c1aa4be186161b3446d8bdd83a62ef634c8bbd07c52f6e1388277047601242d6842d0aea0fd42ca4bc390822f0c5ad8bd497b3039c07b898697ab0c2c57e8ab697a71a645e8c3dd137e2ed25e1c83f107a2f0c5034bcf870a1a125e6ca2f0f6627225e1cbc310812ee62ec8686976b18a43634baf80122eba5d8c4ef0d0217644744bad8bb216a25d0c00917412eae49f8b0917550e8e04986fb0e621c3414a815f07452e9e02a85d504ed0c061808075056d1f9e58487e69737004c00880090f6d2e56120862b06c22e4e4e186c68117022c4a5885511ee0cf404588f7064221545ca8b93115d2e560458961119223dc190835f073221545ca8b8d10e92e5653783c502e60d5c1ae81a30cca0b1435f4173822604043df408b82e6022c4a68857171723e419ec0ef174a269a045c319011623bc4208b95067a226c5858b7785fe2bf64bb875d07b90cf618c808d07922c2c430897703962bf2046c8ed1735022e18c808d16ee2e94585881f120a24b44538bc9041a1d6c19e89970ea6275407480ed01152dde41d872f97921d744bb89b0811b0c641558b770e5e2e94585886d01d20cf4109808c961703bc1a0472f96ee0aac18c817507922c2c3668ba717161a643ad89970ea627545bf87f9155e0e8436486c7024a049c120823d0bde13f40af872f05292e9e18c80ef06822f5439e4b77863221345bb883701ea0d045d2c9770eba27b25bbc31907921a6418583dd0eb61d743a98977041f0e841a0815b16ed05ce0b9820e81172dfc092808a8523182c572408b8522022c5d3420f841e25325c7c32b044e0d52107c4d910ad05ce0b9820f07922e3c4768841172a2e6e5848bb0972b1b3447881d306162f625c7cb8f109a0f244258b950d9a2e625cacb0917712e3e1e48b8f16152a061968a80971f1b341908a51132e1d6c26c8b8b97a22512244c48913fd2c2e35e86c10d161a6c34e85fd0c362c2c5848b8a96170c84240847d0ade0c2c49981d316152e2e00880130f260c2c2e48bc70e9e265c3a687790eb61fac32483e30d9212140e985450ade0052107c173041e23b44778841116a2e941e28bb51611083e0b9820f107a212c1e28ba517862c22107c20f0d9a0c845c78bac811b0c8440f8905125a21b44f586990eb6265c3a989d516fe2e9c1b08aaf0d8e0494046823d0bde2e2600087310529083e1908173041e2e9458483c5171a2172584c6bd0d821a6c34e861b0011083e497857109d624ca0b9c173041e2c2442088b5078e044c0d1802d06b6199435e86cd17b92c265c58b95114e225c1e38113034600b41ad86650d7a1b3427588a8841f083c5cd88ee841f083c5cd884c95e319bc578420f86422e545c6885a82e72e24107843b0136028c22188bf010e0f1c0d1819f020205ca107c20f1136210445a82ff16121b345ed88f096130f1c17f86bd0d821a2c34d869d175e119423881a3033e04040b981bf0ade23c40e983e30eb627545a386c8841f2c2441d883d10861fcc5e483c70eb6275410786cd17c1083e5e4875b13aa1d4c4cb832102ea1af4360868b0bfa2f345bf8bcf01a606ac107829096130c8458483c71726225a584cbd30d9a2c225e9c6bd0d821a2c34d869d178e265c3a6875b0fd62f24364854517c611942b78bd297c70044009877a971720ec42082ff06420f743ad8761132e27543bc8ad910a62e2c5f0c84f17bf1a645494bdd913623c417f8bdb83a62f661f1875b132e27545288bd7968e2ab2584cb0917a52f564cb8bc697a72f244548bd183a6274a5e7c2ff179a0f740ad875d033e1cd403882b6979b0bfc1ee83a10eaa1d724edc9db03392f2e4548bc985fe0f725e3c32114a12f164ea86c697270bfc5c94b8986be2e225d5c6bd0d821a6c34e861b17412e9e1908ba716fd2e965d28bab10aa23dc5c7887497572eac42b8841107a0f145dc8bc38d9a213c5e0c69906162efe1ee8bbd8eb62eee4ea8a9297731af4360869b0d3a186c5dbc01300221f025d5cbab11f222d41e28bb1176b1b345d9c4eb11e12ec635e86c10d361a7430d8baf802600444734bab86422e3c42e8877078a2eac3668bad90de074c1858b0a97571af4360869b0d3a186c5d4c01300221ea2584c32116112e9e5ce8360974b) (ReplayFast.packedGroup 6 0x12ec1a383f516e61d0a0c9c8f3116a085429885b3037217f4366889b07960bfc11a81930ae6187c2fb85f505862b2425d80df02060454335834711ce1d0c10186e915c50b0e2d983f5084a166447487a105531ca45d34193837217f40e1819315920fd453042358a621b3423484651592064c2b94231858608c20dcc6cd11da339467a88ef0a621ae433186590d3a1a6c5aa84bb0d021a145d7834f080e11ac230897b0296064c0dc811b07960264063800f05520b2c13f823499eb1b3467288f319e633d433e8cfb116a0e3c1e28cd7070a21fc44d8841119a2ec465088f499f719f43668ce5180223d42ed887f042a0c2c5d888410716233467bc31915fa0cfa600ccf710fe0e4c2ef8c01108133de2d98cf699f3210418c838b119933de2bb830b19ee21041c58727119a218465083c9113533de10a80ef068e1d0c4c1898d0ebe164c305889b0792271c430472787220e2c45a88cd01ea09143934cf58d9a1a143668cf30cde23d4675cce919d533ce4798a150d9a1a04338866f119a23d467984d9108133ce1c9839110fe22d410a824506320d84483833e99e326d439e4cef81ea33b65d2834699d713544744ce98bbe21fc342830b0ce223343148a0915e5339e337868499cb23b435d86c10d3a1a6c29a8bae99c70c64579c30b15e60f72670c1050232239a66fccdb011a18646654cdd8ebe0f7266dc6bb0d821a6c6654cd986560e0457f4ccb91da14a46654cd787221a1266ac5310d9a1af2669c671064e0e141ab86b70d0933461858ba6999f33141f24ccd8cd612f2665c53b175d33260e483de964b177c5924cc787c21924662c7790ec12b2e183860f1595330e1c78cb899770ba465d4cc1843a0d0a5b4c33516d132fe19b8165076132f607a890a997707f41534cb984520ca41db8354996f15140e1856c8e4f085418c8726996b29dc1a04cb38cd632c6299810b097932be25d84bd195b00cc2044cab903a119c5aa4ca98c9e1b1a653c32707060dea652c2a50405328e198833307d9328610883030c162ba23b3c323064a1b5a378c3ff0ece1bc264fc21115d132760888b229937199c25f4c998d521a3c3488776992f1a3431486c5192b279432149e9953e27a43224c93842a2e9411c4c9189d623ba647c8e90bb223d2645cc8b0c2a1f864c687e10d5532362a486c49353181c10a86ab13520cfa645c61517ed32261d080d30e1f0e7c1d085ed02be1c3c3bb4c878c1e0c0c5804c7990e6044c63c4c8590be044c3dc4bf18ce22fc2641c3c302020d6a640c385064e0d624e3c30b138d31fe196832b0f7d31f6314864504d6168263dc8bb0bb2231a636c93118d931e643981010f5931de2a28b34834b0f7c0d283a098eb181c4794c738ce6161412e85a898e309742d84c6f865a1f02636c823121227fa635c86f078622a236ec6250d8d148636e852098c706ac1d04c4b8a321834354436586ca201a045cc4b18c6022a634c30710f1319e34e8b8a98cb258c43c4c63911613c441c4207840e08f41384b9d86c22e741b14c6183a21b7a026c04d042e09da62fc5ef052906fe2ff81bf0c121daa62ec6450c920b7c576caed0929316e4a18013001200443e147658eca2f2262cc1d307bd315e5e4883a976f1a7434d884b00122eda62ac5e70b4d314e34d869d1735314630d86191735313e3e98c4d931227b2625cc4701152ede425869b0d3a2eda624c31b0741311e2e98c458616310e33b8c418fa630fe4c483dc803709c400d8274987b040408987c08c4f1b5c36d86f70c4e1dc261dc35b06ba0c9c1cc4c3988ee11ec3234c37878a0f1c42d4c3587e20fcc3364c338dae1c6a618c1c707bd0bee17d83dc985f0c240e883e2985b03bc4d34c2b8d3206bc3644c1f83521b225c8c47b08f21b12231c3e907d626d219ec6990c561b1a0dfc5ff0b320ff43b5408b811621fc445889511260cf443e8c1f107230ac0df8b91024d06fe0e981cb111a21641e386c10d7a1a6c34e8b8b08c611c42b7819f037e15425c5c889171530ae43e883910f630a60778c278252242a60fcc1f1071309631185a8984715dc5f687018e021faa38fc99713aa26d41b086c70aea08ec5a941278d320c841ef875b132e1d4c4ea8b7f06c22abc1d08bed0d921b1c092812705be07cc27e815f04961c7c3864c2181de2fea19ec87f111620e460f833d140e21ea60fc6cd09d6223219ec88b067a20e25c5c009002600443c6433d81de0cf45c5888d0ada151407789a70e7a27545cb4bfd8d3226d25c5c0ef17f90cf63668bfd1119022e045833d1716258260ec9bf07bd2e2e47188f9129a2e2c18583850ce2215c5e9895f1772301e277892a9717215c4a68b8b11950cf619e8c06983718a436245ff8bfe15e42c94c198c8e15643654c178c4a17fc32249e78b8218a44f34c158a8a1b22609c3fd13fd30462c982710aea08ec2d44c0f8142025c18a4c0d8c522fb4605c9e50c89301e4a584d910a91f9e14782b48f170c2c5e9433d81160cf4477884d11b21e2c4608c0711de2134460831b06161f9c4538bff95fa26c23f3c92f0fce0f2443680e903962ffa604cbd31291301e36689450616074c1f2875d12ee2adc10a894697870f1c35e478b91de213450386cd128a074c1858bbc867b022c5e1833d0f1530162ec857711e9300e36085fd13912fee5fd89a69753))) (q (q (ReplayFast.packedGroup 6 0x2a7c3ef879d0fb226742d9868d0ce22bec47a85db10fe0c2c4f48b010c4610642cc8591198e15d46384afb8c522bea5a3c671032623e45dc85df11ea23cc43f8607168d30be1c58841070a22d41c4887f19ce23ca09fc7d90fc627544c48747185e0bec6748213027e0d0446886df183e0f7a673c21519ce1f8c4c4874719d30d1c09fc13f07bd339e0c988f919cb1a343824ce18a121ab266fc11709793376185819311f2336e1ee875d0fb631d454f4ccb8a2e1eba663c205042a22d46708c809923269454f4bdb87ea16425a3c30b0b661fbe31489e883730cc4339825d06fd064e0c987ef037129865308c588fdf136c47847a38d96279456b41b98f46064c47887ef037217244794a1f976a192c2cf41b98f46064c47881b906161fbe43f8393192106e640688e917b610540c98b4703721e8c33d867f032623c426984df11de21044f7838b116a233466e874d0ff208ec50f85a90c461fbc3654a1f8f460e2c466839310fe064c478858311e6332c50f8a8297b706e40c98b470f4619ec33f88f1198e0e4c1c8838b10fe22d4466830b17b61d7c3f583e315721b2c26981cf11ea188c47788610b4e042c29f8a8297b70c2c392874d0f3a1e9c4b888f511e608545ed4cc791e2324626f8840991f044425e4c3f878e0d5a602c30d07c92fae34a8bea980708ec12c88cd155a0d82600c2fd07c52fae34b89fe97630c2c5f54b7382120d5a55fc60913fd266617b82828f47064c0dc87a313321a1a543c5830cd9287e06f8111021622d44308215039e287a533c10f097e00a40aa49b98a5212f24ccc5b311e2136c47485d90bbe23d443f830b1331124e2028abe8913124c24449998c522ae43f7c7f10fda26243bc83e30abe191a3d1c8f111da2034338866f0f8a19e446688f515721fc43f487ed0ea228bc3ba897110fe137c42084d309b623bc4748b1100d22af41fa842f148623cc06585b50aee26e42ca4231842a299a0dcc1b90d0a08c443f83931082064c47887a3037208c443f85df0d0106e6118887f032623c4338866f119a23d455c87f10ea206e44748a89150e21041c78129100222d20dcc66f11ea064c478848f0b7e064c478866f11ea2ae43f687790fde1e445a3865903720c1c44d8aa50bfa1aec35c83c90a1221840e78560837308c443f819311e22ec4474848f037222d41c7868311ea16fc314864713ca2ae20dcc19311e22ec4474848f046221fc0dc884107261a0c47a85bf133219f43234999846221fc1c98b4f0d0719bc2ed86828373064c4788bb111d2074c247823110fe2dcc4cc88cd07121a0c2d985db11e623d42bb840f0c5206e43234999832623c40e9812907c626644004bb1846221fc0c988f10bbe2a2442081d30d022dce33788f515fb0f8c571c9bf15712b5e24785d50c8d2ad60e780f507ca298650e834093570c2c393cafd133d15ce3058644846315cc11888cd0616064c47888f30e4e0f141e488b510c2267c0e786e48e4f226c3058726933f0c644d54573846223340c988f10ae623bc66f8cdb0bfa23cc393c89b061617241088ca111ea19bc57888e9091e19243dd87b30e8e1ca45178cd117ee21043298685072226c445a45738326134c478408d811a226a118c671046216cc34042318ce215cc118467d987e1eea2b9c19311e2074c2b9830b0cfa0f943ae89770e4e23ca3d1c4f511d11c9e305889b078a0f2445a8861042a03a41a3467d832623c42b985fd19b632422b9c6710d0219c4118830b032623c40e9857311d2176447a8ccf139115ce0e9830b091e331a165c671133d08c64cf884083731e8c2cf41938d9a06e40c982cb11de14c4344868104621974338866f0d7a27cc46688f501be0d3c45a890b063204a41a088410e7a0e4c4cb8ad910fd0b2e0c98cf2858719bc3404235943a2c2a0c9c6cd032608d467388f4846b08d447786cd032633aa11ac19303721b3429886850cba19bc25d89f311ea11a40198ce90811064e0dc85fd11e6064c477823505860f141e488b510c203d42b9887f042a0d1c4c782ca8ae7176c60088f4859716cc5728593180a23a2161c19311de23cc33e81b90bfa1b3444d82c30f421d1c16588b5071e335c1c2887f1082233410882ff15d22ec447a42cb84360cfc11c8cf88587226c2d982c307f223a42ef85d910fe2ad447a4235846a064c47788f30b6606e42fe86cd11da023435e889b0d3a1a6c5d784650ae60c1c0e183e50eba1d8451787790586300c1fc8c8e8587226c2d982ca846b064c47788f30b6606e42fe88ed0a6a14e42928861175e186444d8307046a23a41fc82c30f420b2e2cc8ad7042222d41c7887e85871d1c161887f071e0e4c45a884101de086c1a342c38e8e08442778841072222d407a8346846b16cc2ef85d910fe23d410885770e4e32842c98841119a1e8407583850e8e0d1c45a419383260e4c2ef884109c623a20c9c6cd0a6206e411886bd11e616cc2fe88ed10fe064c4208391071622d4466821506320cfc3a1898d0b320fd456484bb021612941e5861b0c322eba0c9c87f0d9a14c40dc82310d7a23cc2d985fd03260f141a7838511362b24466821105fe0fd4574859911ea1e842ec8729174e23a2118c8ed0cc61a7434d84bb08d22eba0c9c87f11e622d410a85310b6606e42fe88ed0462064c30d861907922ebc43084a501d2) (ReplayFast.packedGroup 6 0x1aac66387d9090e12444ea8b590d910df633785db0d0d0dd61be83748e0706cc38148eb893e193460a850691cb1a7c3518c5a919b0bac17782028673004c19c44a98952036428343398022002422683391869202e1e189b28c071a3c30186aa8ed304c450d45118a22349a36ac347067e038c078864f063a2aac36d86ab0a22147c683458d897612f42c5c3f501be2db42ca44f38daa1da41ff429d92fe2a7a090c19311ee13cc477812111ea16dc07a829d1016239447586770fa61d1c1a3820b043a1632090c4f311de03d40c988f7024221fc169c5cd042a29dc1a3412189e623bc0c988f7024213c4420412185a601a42ee84f311de03d40ba833b15520c5c18c858b119a0e1c12c867306f633e40904aa9975e0d02279c4f3032623dc102821510fe337447a82d30bba354c420806914d6233460186770fa626245628aa894d70e1c5354d53832623dc6a8c9eb1a9f1d7c4e58d409a9b1f2c6a0c5c50ced3376279821d04160a740c988f71016239447585b70b1b19dc3e989890b1a0f72279c4f3175f2ebc601c1930b8a23da406c3870266055a2c7c159036a05522c5c8ed101a0c642c588cd070e09641458a3902b113ce1698417053a064c47b880b11ca0cfc1a3831d063e03c436a87690b8a12b40c988f70cee1f2c51785950b26116c1ff42d3853a064c47b88e90b960b4c27684f311de23c45d7833f068e037c33b87cb145e1f6c2ca83f50b1d2ebe4bb87cb19b9290625e84bb01be0fd452083468b1f130c2848531155623e2169c19311ee23a42e582d30b1e310a522c71d0dbd163e14e819311ee172c10e820b10162394475858d8cee1f243e9899d13121d1c1ef81c5039a163436f86db11a2351a2c6c2d905ae1682169c21510fe08741058205032623dc47485cb1016239447588f50b1a0bdc66e87d313120b4c07186d707be07140e682fd0ded0b4e66e87d30e8e262440588e50682234416989eb10810b4e18c88cd0ce6096418b880b11d60e1c1bd828307be04cc03181c5039a2ac416986de8b1b064c47b85cb1885162e18b8319119a0964339838706ed0a760c988f7053a1384474429d8aee23d40c988f7053a177443f85898ca6173410a89790ced0a7614e857711ea194c0c988f71016239447585c50cee1f243e987d1132e27543a387791a820d0419f80e9040a08542c7884110fe190c324806905b20bdc18686df050e1534601429d832623dc2e284850b1223e42bb88f50ca615d40c988f70cee1f4c3a38341067e037c07a80e9040a085410d88ef108221fc44d858b11d2177403484310802101414e84bd0a621374478429d8bba23b4406866b094e12945228baf04a60a722c5c19309c223da2c4c64b032623dc2c586ab0b1216346a6458b8ca61f8c3ef874713960cfc2c586769a9b194c66e87d30f961d1c51787db067e163c66f4d4b8416087446886d71a8f038c1a04d418ca615ec1a080e301e21b6a695c33f1a33194c2ca4d01842a166266fcd190d5533760c9867711ed336e2e18676940328043634b4782520d9a569c68d15a5181634786050d55064e0c988f9168e336a5a7c5b51a452d1e6a08d471a962d3c343865d168d2d3e66e887f0bbe34044744b47968e23345a788ef1a9604a40c988f90d1a0bdc66e887f11ca23ac6a488b519be265c4ea83670d8e08ec695828504520c1c44d4cdf969e064c47c875b0fb20f7c35681cb0a12337c4304d4b968e233466e887f169e064c47c88e511d60e3c45a8d4986321a340948a5112161d2c3a680e90fb61fac54f86ad166a1b1c27c845d0bd614826a3c4df169d2ace186860d156535163038c909a87090411e89909a2b0d0468a86ac9a8313645a74d3f97621b224b8c7f10fda1d443ba89709a77091469d8bb49a7b1b1c69dc9c306cd34e608b89f69a6f0fd464d4c0b98161b1a69ac7e91a6728bc2c84d318a1a27fa58ac3c3022e2c544fb4d2f8c9e1aaa691cbb50c52302a5c9c31913121d1c3a88d2307b916b62d685a70476188c5c987f89a5b042c2614c758fb61c8a5a7c84119ba21fc1c9819311f21a3463a8a9f0fb227545a74c75832631d447c4b4f8d8e34ac343866f169d34ae2ed8b4e9a53197425f4d278d221ab2692c6ad0d56117428587709a470d84135833e9a431a3418c8d1f06c209ac19f873d130627543ef85549a3f1a343a5874d0fb61fac2aac6ad0aaa2cd233ec67d0c91347630385989a371a34303830b15a5169631485a495e72bcc314830b1411346632585909a2f1d6c1ee4d1581be142425e4d13868e0cfc688c0ed11a1343e37b86df0dae234407083409a1b181c10a8b1f0e4625dc685ca2f1a132dbc19f4d078c061dc251ac215146934163ce87df153d296610a859914b21f82617c5c9185d34062d9819311f2176c47a8b2911e52b461858ad08c0318046804d0385fa2acc4ff8d018d1e1aaa67fc62b0c4a27fa67ec9d5166933ee3a3833e99f30094018828899eb16d42c94cf3953e33ae3ec8ce993aa2ed22d7c5db0b5d339e17983d6998f181c2e38b0098e3177c3434b7b86822dec1a34a35946a33422d2cbb513a21692594c60715f62ca454f4c2f842a09c257cc5b50c522be25bec5b516f92d1e61786710d0e2d1c4748c7109aa23ba638cc2f0ce21a1c5a388e9032623e4406841118ea31c447947ef86161fba638c19311f2)) (q (ReplayFast.packedGroup 6 0x17ea5afc29b001a001c54b83bd066a088c59d8b5f0106004c2c38821119a06f40534df39bd6378c6f8c6d10d0137be1858afc9bdb275455c4deb801a001c54b83bd0d3e14fc35f8de98c3618640094de785360ef419a800d001e153c4fd83d303ee2d7c0534de38cba0642405c2271015334644684db1109064614d800d000e2a5c1de833508ce373c0098a4b0b0e208435081bd0cda19c46ed819119560b3410282270c322cec0c882cd0bfa063c1fa866f0ce212b46eb8cd10aa632c46f18887110221ec6f2c89510fa352441c4de395b2338c68285989a772ed44634cd19bae0b342fe8cd10a1212f406f810b19f62b643468de111ba255c42881291a7537862cc87990f4227543a38ddf14922a4c4614ddf9526236a67dcdd719f5377644788951aae2242671c8c511ba338c4ab41918322063425e4ddb85ca0f62668c2cd0bfa33446ebcdd70b9217044ab4dd7911e16d44484cd199a233ee446888f112216644eb8ab899a32b6434686a90fb21f7c4cb879d0b32231446e8b4912ad2b66465895b11c6257c2cc831919f62b62655c335119a0f620c7c4bb031e12fa233ccab053600340038a97077a35cc23384bb0a7a063c577c8210025119e14d83bd066a0034003840908d2119c2358aef059a07ec51c82e5033e0ea40de866d0ce20f62655c29b001a001c54b83bd16d2292c34f8cab0a7a037c085811709760fd42348aef040a088c6eb889510ae24ac465895b1bb233443918977145e16326ebcdd710f6221444785c71a3a263c1a34dd79bae37662e485d51249375e6eb883d1b1a21426ebcdd70e46334445d8d8d1249375e4bb8a2f1a3a0d1c4624dd39baa374c41e84f51175375642b84f51255374e1a3873f130607240ea81d30ebe1f7c42187f3109220e442882fb0a1537464aa894f111a36344614dcf880214f425d4dcd880a045425f4dcb81d2072c39f4dc9871e1a0a6e3c6bb08da1af26e2c19d034202f40434dc392ee1f6c55583409b830ca41ab48d181e223426dfc06d02a12a5e1de81690d4623f454b424d8e3609326dec35d06aa0cac6424d11854a208239cc61504221ce2410c6a1104133f6351816907612d9e2fb8b66966f03f41dc81e1166d316662c898799fa1d6a285c68d0c062a7c35686130a1627fa1d2c9770fb60d1c19f8d11130d0d4e1c2867106a60444086810901fa0c9c6b883a5076e1a9412e85851b7707041bb820305d60f5a352cc350892111c35243a5874a1f5c26a876e874b09742c28377074a080a6b4c1091ad136e610982090db52d465a881d69b6f089c11787c29b6b2ab456c4b39866a16141118b389b6703041434cfb8ea21e822d1c57707260e2c44a88e3042a16ec18c82450b4633ec3d54c25847630926d8c31914c136be0b481a098bb00fc62e4d0d8b923432097c00b025d2e160068b8494ab003452a4ca58b0e32926c0c045008e16aa5ddc47f090616aa310c5130d1a1ab45dd87d88c3b187422086209a070c346814c5d98723172313c47b0c4d31f62e08c7c87ef0f9c1fb4cff88f633fa244c4770911350e01f8d4296b311e45ac412f870e04ba66cc6671b0113ce1f384f2970b003c66c4a55870e2952581c7fb1709292e19a8a4a946f35c451b4aff801a2bfa57dc5b515f50176188805c8b7316e45814dad87120df22d7c66f0b5d329619a8ca499070cb46414bb98cde2ee261ec10918792e8649f8ba091cb1a8447247cf808e1f3a3e2c0470f89105602384148827011c20948f7832623da48bc07d122d36ae0fe82629b5329443a887129b4f01a45134da58246070c0a94da3944e3686086822d06b1367e00286710cba043c02f83931b3b299c2c781369b370a7c1da4d998cbe0e3c1ac456780d20564217856702a9290e1c985df00d2056452180c9085d365e30c86ba8e931d243fc4ac18d262b026cac23306b52f6e5ed84ba9b27025c031813702ad0fee1fd821d0b2932c632e8cb09b23136c45d4d8f89b624926c6c60714b1362e2bb85b90b2536261e486190d81361e19987be9b0b04543df405d845601724fdcd7113f5104602384109b070cbc12a83d306ed360625d84bd0066035c1f94d7f8436182c1464d7d8c0e23726bdc58504a616a257fc00f15fd34961de81650341261e3018d2487ef0fdc1fd898683830dec0e083769af312ac3364999840a26626bbc4a71aea19ac1ac4d75844a08b41f84d73897e12f423384089ae3010c022837a82030cb4080835886270a145d4831295ff0cc457f477386621dca6b7c4a701ae13020ddc60f153d036e06d81ba991b1fa4646462f8c5e1b1a6b6c465093931be1e38d67039e20da5a7c68d0c0e2d3a595cb2b06ae08941168c6e94570cac5154d6b8c0e27a2518ca310b2535a61dc83569acf0eec5de81929acb1a7c19483bb0761358e1168b2a9ac30c843804d5f88d2102a6aec307114d356e18388ac9ab30c1c4554d578c0e341467a4d55897a12ec08283ec9aa717dc1534cf58c0e0a362bb8cf484cf0a341334d2787860d72683c5770b6a168266ecb9909b2137c4a24b999732213260ac1d5073e07c416a8990837706ec09a4ac186422b6456086ac98070cc412e837a804b054c0128156975f15442b54ba9850a030c1444b6b85ca2daa54ec32915392db64bb87db067e193c3574aa990d62ea24bfc68d0c0e171c60586250c56) (ReplayFast.packedGroup 6 0x340038a97077a020c6fa8a4a9673094c59c4a919bd601bc44982d3112925e633b831912f10b4e44788650b8a0a7614e867684f337ac037829b001a001c54b83bd04f2292c1d6808302c60b4c2d1888f112231f444a8a910b6e224a63ec3bd001a001c54b82791496020c14d83ad02c6168c1698deb16bf0b1c594c2051bb92a4617b87978c5235aa2d1c00d16760c4454842d3877a09e45b4800d000e2a5c52583351016168c59480df0f2e255c16988c68f2f0cd440583bd04f22da40068007152e292c0378deb0106168c14d8b2901be042c1348b5f07361a2c32c85c318fa19dc67187cb06ee1f6c0fb87970d5531f619a880b077a09e45b4800d000e2a5c525806f1bd6020c2d18b2901be042c5af857719b61f243e587d1133a28bc3bc8cf50c0e31f25b5c2cd058e17f4102859296bf2da432c829b066a256c4af88cb042a16dc134839b19b629d43e588e3145e0ddc11881f70f2d2ca629e8b548b4701bc4ae806f066a202c3c18deb12c2355c4ac427984f237ac03786ce84f337d41de800d055209e470081bd0b462dac59d45a3866a202c6fa83bd053601bc6eb85a3040a0b1c17b8c430f06224a56ccad9118a232c5a788c695b3085459445a3877a0aa403785a300de275c56c888f1653255c6278cda95b301bc1de800d000e2a5c14d8df504f238041d489d70bfa0b340de82e5014e032c16781fb1bae181c44a895f19b615dc3e58a2f0b2a0fd431a85fb002614f423949d792b2181c4b045a3877a0aa4212cdd71bba311c4ae87ef12c109e61de800d053637d40378335101628e45af82cd058e17f41028dd70386377413c81db07a62ba467187ef0322257213ccddd036e070c13c81df014e0f4c6488ae885531a7c4fa427984f2255442b84f712c109e66ee8dd70fde25744ab8191861626b2037c33510160a6c0068007152e0ef46f18deb00de06443338663075e0ed46fa81bd04f20aa410281f70b460b342fe8be71bae275c0e1818b030e130c1fa8ad90d0210942a885691ba233ec64b8def12ae29644634ad99bc601bc0068335101637ac14d83bd0322198c1d786671bea09e415481f7076a06f42d182cd17ce275c6f286870316061c26183f51bae17f410284170da207846f38b2915b2338c52c8c7b1baa2d3a6f2c6d103c2076c1e9839497cf17643e385a8965321ec4478895112221f441c8cf506321bbc3cc49d7801a001c54b8335101637ac03781910cc60a6c1de83af076a06f46fa8de30cce09e415482050b460b342338b291bca15447018be7111a223c44a88911c0a275c67a4be780de0cd40c8866305360ef41d78df51bc6199c13c82a9040a2ca40248be69c0714cc2b54de59bae03146f24be79bae2f9a64bc9551196256c4af8ab913ae08c25f3c30b17cd2ca61de806f03220cd414d8663075e37d4233800d076a06f42d182cd0bfa0aa40fb8de30cce09e40038a97101637ac25a848508ca004c2f98b29085a16c42d98de5122e325c185867c9be727547024ae986162ba264bc88d112a22442a48c969bcb12142fe84ad1ada1f742a985331a5a19f46ea830b110e22046f24dd3911e2d3c4484b29884216a420a45a394720b9405380c30196119c25ac4310856176420a42a9877a378c03781910cce0cd414d8663075e37d413c83b5037a202c00682c7119a080c51c80a70186032c15486870bb210542158467897212d40d142a986d22e0c542839484f30a6c19a8c7104462cec13c820280df0a6c1de8335001a119c3338663075e0ed46fa81bd00de088c59d8311119a029a037c3bd001a001c54b829b066a01bc2338663075e37d440586670a6637ac6f182a9066a0a6c1d783b5037a00342a885a314720b942b580cb014d168e14d8335059a0b1c0fb8df8855317946eb868705522214447889516522242154c30b0552257c4938957105624e4488897e85530c2c15488c5169e232a154c30b074a24ac4ad840f042a2bec2d187ab0552215a1d2c9ed0eb627543468bb480df37ac6f18335053600341de806f0216119c3338663075e0ed46fa81bd074a2efc16682c703ee374a6f8c6b10fc61d1c19f8319162623726eac30b10f52db61ee8b6d0eb92ba644a88e312b62ba44af4dd39bf217946f84bbf837a28e417280a7018605440ac836b17050e966fa83bd167629546ed406f877a374c5b4868b1bd601bc5df8e0280df0cd44058deb1ba60ef45b4829b075a198c0068007152e292c0b180830d160bdc45c8b3b059a0b1c0c3806f08ca08140fb80cd014e0bd43118c8d074a3752646c30b11190e961858887110221ec44787fb10720e946464dd3877a37d414d8e07059e07ec1028df3001a28e470081bd05ca029c18883a905ee37ac6f183351016001c54b8dd2974f20f445d8ba710f5374e3688e0307ba374c3ad876101be27543bc81a30a7a004c34085fb0b66188c323848f1c0a24aa703cdf305ee37ac2fe8e0307ba1d743ed8a9f1ba938163468a929c07208c4848931124625544bf894e9c030a6c0068007152e0ef40cf88210a7a004a6ffc94f111a230c39388da9bf70c645284df39bea378c19a829b077a37cc5af82cd058e07dc0fd85e51bf637e26fec9251356234a6fdc663032137e61768df7882216c26fac29b001a001c54b83bd066a020c03e80130b0e208435081bd0fba0f6446682f3058a)))) (q (q (q (ReplayFast.packedGroup 6 0x232c59d889512b617f4185806b0e42257a035c3bd066a0a6c0358473001a001c54b82791bd231f412d82c703f607dc1028b3b003a01bc4b0894d0bfa0bb433781c3112a0c2c4ad85a90bb224ac5108ae488e70ef414d800d000e2a5c13c8de918fa096c59d82c7044e07ec0fb806f12c217f4239846f002617cc44a88cb0616256c390895f0cde1c8e2d485b10bb21042390c5c9179a08c2239c3bd066a0a6c0358c7d04b60b1c11381fb03ee081459d806f001a001c54b82791bd2258400e894d0bfa003c0d180df05da11cc44a88cb12b6238c5748a490cde16a43a185d9131a2b94495406b801a001c54b82791bd20a6c1de8c7d04b60b1c1138b3b040a01bc4b0801d129a17f400786590d16239423784650e42058c03581a3023e15442b586d101be22544ad85c90d021a141c58ae90bb237841fc892a80d70ef463e801d001a001c54b82791bd201bc4b0829b04b60b1c113865911ca11bc39083a902c6119459d8895119607ec0fb82051abe256c4a685fd066a003c0c3872310ae28d4495880b03c601ac25a480b912a232c4ad8857146a24ac32c81eb013222e409a837f175a2ba2391c1c3061617240068b33014e0bd43118ccf0c891c86003800f033e068408f81e102962c8212dc007077a003454b829b18fa007413c8d5f00de37a44b085fd066a0b0412d88950b46058c1d683b5147223942acc46d033d096e17b895b129a0a6c1de825b11962c8c084885711962f94603833511c609a4390895f0aee09142ac47218b0a080c171831501861c822acc33511962f944718c070ab2172417b8275009209a45a3874b0e9e28bc3ba859107ea1c845be895e8e4316142ec820305c60c5406584308ab31c844cb855912be09145a345598e4628bc39089970b9209a42c285d9040608ec17183150186032c4b7859107ea10c212dc5c905360cd410a855904e2096c11d879d04061ed42c289c912bd156610a87210e46265c51782310b26257c2ba8203047609743fc88e284f30ef414d8c7d059a1564405895f14ea0a6c1de8c7d059a0bdc68b83bd18fa0a6c1678205059a0bdc0068007152e256c11388cb0446225413c88e30c52246441981fb133a27546838bb50d96090c34586950fba17ec0548013089e2d6253ac2e70c69202e1de8c7d05360b3c2ac806f12c200340038a97003a0b340fd81f7066a003c337880b140717642d482e7095619b445cc6a10c65202e2ac801d129a1354495477f85ce18ca2acc3bd0d3e156435f458b883e16c22acc3bd0536003463e82cd0d3e0b3c19a83af05ca0ed40de81fb003a001c54b800f0a721aec1ec86d308e719c46bc43438ebe1ed460c83e284f32b345018b4884b709c42c9823b0aea080a037c3bd001a001c54b829b18fa01bc59d82cd058e17f46f48205044e232c4ad8559112904ee3bf849480df01bc2e982f7188501be00e83bd001a001c54b829b18fa0bdc09d82270582088c0fd8205066a07b4443888110f61fec44a888f11161a7c2e28677075e1f243e987cb0fa228e417289d50e8e28bc3bc83150bfe032c03780130bf6188c32286c70c12193c34b8bd9068504ee1de800d000e2a5c14d8c7d066a0b3c2fe8de912b6171409d88950b462ce40b1895f076a18a43458c0a8277171448c8941106619dc3e487d30fa2265c39487790c921914315862912be1614101823b04ba09d400d88e301660d841b389ad0ece069c37b406f8a8211cc2c581a2803b0ef414d8c7d066a202c0378deb04f2161459c8a91003a080c102813b059a17f412d88cb12b625842acc5cd0cee1f243e987cb0fa227544c48729145e1de45b58d010c961b2418583e3185e09dc32480b7183e106c228855918b9096e1de829b18fa09e459c8a91066a04ec0378585003a080c10282cd0bfa096c2e9829c84b7063c4ac413b866a0a6c13c8585003a080c1028b39152237ac037813b188e25644eb818f8b9227b43ae8a2f0fb62b3a09dc27905ee2ce45488deb00de256c4b085cd1885007600e8279167231f45488deb00de0cd440583bd001a0a6c11d81f704b6097416382cf05ee28e42fe8e01037a029c09d88cb12b6238c6178a030ff104ee09d818f12b21c9c470418f831e23742e9867717261f4a0c7c5cd042a09c437487d1167904ee46288c91166173433b89ad0f921f4c3e589970e521f6c1b0836704ea193c09d86a9107a14240858b32803b31f41de800d000e2a5c14d8b6914960eb4331801d03ee063c167401d85360ef41d6800d000e2a5c525853d16d2196413c8b3918fa2a442c28deb00de0cd44058203040a0074465895b12c2173464b81a301be042c53a839b06ee238a00ec335053609e42c28203040a0ef45b48663075a00340038a9714962ce463e8a9100de202c00e8cfb119223142e6853d0cc60ef417b8c97034619dc08587d30e52373c5d3401d877a00340038a971496113c5b4868b04f22ce45488deb00de12b40f68cdb12b220bc45c82f713ae17244d48d0d1602296418f801d083613ca45cc06f077a2da466d800d000e2a5c14d89590d1619643318a4b04f22ce45488335101622e4085839b06ee26a418c88e099b70cd41de800d000e2a5c14d8c7d04f216141018205149614f45b48b3919b62a4267dc2cd031f11a40c74cdb877a0eb464b81a301be0d1c4bb87cb1679325e0c38b5498fb) (ReplayFast.packedGroup 6 0x4c15288210bf618c41d7816307b1030e1ee89a114c501be1c78a2a80370cd41de829b18fa00740358279089e063c2c28b39029205340378675003622043fd888b10fa21ec11382c7059e080c1aa82f70bfa08ec50580c3107202a42378b468037063c0dc801b084106e60dc818e80df063c0a48b390b0a09e463e829b077a0cd40378227058e0b3c061846d018e068c084839906a901be0c7814d16720ef414d8c7d10f6006c03782ce89d318a433b87cd0c89109631482e38cee2572160c70305c62dc2132c8c5118e181c12dcbcd0519063e1de8c7d0536096c2a785a304f201ac353801d1bae063c11382c7059e2f9417b85fd08da1194367868d1a46255c4a4895d0cee26b427487c9038625444ea8424831f1a9c132818f1bb909961de8205058e1b9c2b7425b84f201ac1de800d053631f412d8265058228e43bf82230b460b3c0b185588eff31f4035825b077a1dfa1d6ca1d13150b0659d877e84cb096c03586a7077a0a6c63e83ad02c6168c2b78b5e84b709a41de829b18fa0cd41608227058e303c13282030cc2096a132c2e304c90b0603582c10bce0c2c5a78ce290170f8c2af8648858301ac0c7c2691bae0e940c7860712ad09e61de800d000e2a5c14d8c7d0026292c2c386a105820b342fd82e50c6a0b0414d83bd001a001c54b80131042058c0a48278858300340038a9700260ef463e829b1042058c2d18a4b0b0e01ac160877f0292053443d822719551fbe084835c8eff1a9c594829b058e15be17b8dd2858301ac0068007152e004c2fe83bd18fa0a6c41081630b46292c2c383350036375c160856f040623341328be5031e1b9e1d285e792ae0854463456f877a31f414d800d000e2a5c009882102c6168c00d8dd700d617f4102818f8fde063c4ab42c180360c2c0068007152e004c2fe83bd18fa0a6c41081630b46292c03586a70582375c18585fd05360ef441081630b0e1a9c19a8227058e080c06188cd018e032c054826506d21b3c1ae85010ade25645a7895c8adf0c2c33b87c90fa61f444ea89890ef20f8c3248645084a17a43468b5d0d9218ac60f84530aba13e4636442598ee15ba160c42515b21e0a00dcb390b0a31f414d83bd066a006c061806f80de06e20d7c5c91889030e163820305c60c5200dc007077a003454b829b18fa00746af806b037205340a48b39066a026404b83d916d2292c345844f08da119400d806f058d006e0548585001e05d416080c70186080c0d1823b003623644598dbd021220fc1cc82d309de234a00dc6070616172400d874b0e9e265c3a687db0ef21d6c3f586a90c9219141f1855d182e18ac3648c1f0a8a13e42b58c6c8037006c460810906ce04a4426401b8c0e17241b08367003622dc08481291085006e01e830b181611ec31581af19fe1bdc37f850d0ece326463a801a835f069c0d7898707c506e60a6814916721614035801d077a00340038a97053631f419a890d104e251c46288dd044e0b1c167820305ee17f411d82e3181e0c540548cab1496113c591810908de06e41b3446f8d1a1d2c4cb874d0fb61d6c3f586a907c61b1c2868c1f19fd06e60948850829b05242c283bd053631f419a814d08de081410a88dd063206e2237c14d029211bc46e83190a872e9419f446f803a01ac0a4814d084217f42e48df114b2108c4cf834709622362211c743130626343ef8ace884331f414d83bd00de0b3a169c5d90861053659c814900d621f459c81ed10ca05320dcc2c704060bdc11d899a829b0c643468c91153e1f643f1899713aa26243a3880106c21b1c60f83dd13160cfc06782df061a007c581414996721614035801d001a001c54b8335001e09743398149029a06e41698a03112506e60a68149003a001c2c2825d167206e4623895914420b9c3bf83150882030c065840b096906e614d83350b0a09740378202829b0a6c19a858504ba080c00e82050ce62ce4035814d082216c4311818b8d1a27844f6414d90ca223c44588851a0a2b920a4c14d03160cd414d858504ba080c1138673077a153c00e8c7d001a001c54b800f095619b40a483d30752029c0d081df023d0526339825d001e06e41bb81490269062e14d800d000e2a5c1de846f03162bba0a6c29b18fa0ef4166867304ba161403586a7003a00340038a97029a11bc2a180130d4217cc3ee8c730b621084211891688430ef40068007152e0a6c63e8b3904ba161400e806b0d4e05342a1846f00261a843ee82cd0be619cc2d884211016179c373888b01de20e2373cc7d077a0a6c035880b059a14242fe86e690170a6c1de82cd066a161412e8203044e081459c88c5101621ea2f3cb39077a0a6c63e82cd029a0cd42c2825d0406007403585090bfa08142f386e7866a0a6c2c2825d04060814035830b16d9179e447888b110a0fe437344218822019448b414d877a0034003829b066a161412e8203044e2ce463e82cd0ce6153c00e800f033e068c08f814707a60ea405382ed18e616c40a6837b028a1084208414d871605342f38421884203320a3c67304ba06e40a38376944319bc5d648b98fd21b1a2a1c46f0a85202e2fe818e80df01ac102806e88e71f7c329879d0b2509e614d8c7d077a0b340068007152e376c525425b9bb60eba037c607031d01ae0068007152e09e46f4829b077a31f412d82c7044e)) (q (ReplayFast.packedGroup 6 0x240440c847508e6151c49986cd12861a3409f86a88a8f098426f884a88e70984425809b126e181c4a186cd09be24ca130c38b0ce2079c45f809b04c2250c3668687126616cc2a3893684c31a9c130809b08fa120436881e10ad6142456887ae8853136c48f4261926e079c45f843b0886111455482611286240440c84750b92085430384230daa11cc19f426183ce22fc04d86cd126624dc2e4854683cf026c221844508760c2c13081e7127610a44a183c70d9a0eec554893311da073c4ef4429885224da27ac4a707e110a60f3893b06871704185879683cf098449b81e7114a0f1468d894283cf0984185809b0886111421d81e712860f1c3668aa91266073c6b341e7926e084430585c90616079c23f84830d1a1aac6458c870fc61f7c2ba87290f3a16c42d3859904761764139841b123d0a361858ad284c30c2c13087871285098604d86cd12660984452830b03ce09a449b85c90c160d0c46b8c9f12760a342ec891f091e19f21a1c4450876187c05280a3070a0c9c5f28357006208cc0fc81f706ee0f5c34f83b50a021afa130c09b0f9a250c3668261070a0c9c5f283570852041407e8cdc84c3026c3e689430d9a24cc18588d704c224ec2e082450c5224dc68387a70fd60d0a130c09b0f9a250c366893303ce09a423f80a509060a3433f85d914de247c13085b10cd20d541ab842901fa13d442547cd86161e1e49b87598c0e2b4a373c4d910951b86086835c8c6b18a42e083030ae3183c4f441e78ce21b8446b409b8dce235c370809a832b0af41ad409b8c6a22fc04d893309be335c425409b832a18d445f80a30136335c0f385708dcf18d450388be832b18d445f8a07032a24cc31a88bf11ae137c42583910d0a1b863378af31275065631a88bf032a0e44425847d090215a429984d9125d065631a88bf08fa12042b886850ad2197c0ca819706ad19e60e1808a8c6b19d431a830b0c5219ec452818b128610ec5e983dd11ee1d744728a2f0cf119ee5048bfe8cf30efc35d85fd046224da31ac9370b460854185890110320f743ae875f12ee1c9419f8347163e30bc18e8019863e282400c824d8dae18ac126454786160f743b087790ebe1c943ae8a2f12ee1d6c4ea8901103211d410a8b1f182e0cfc1a38653155a0c7418f80190b26151c37086090eed168e1858727126d161e193838306b115be207891e89ff2eec49d44eb864e0e0c1ab44998cb6080a153c329014a028c22283af07620a9c28081f906b511be1dd835688cf0bdc1ee4465848a0d9a216c32106c110a6113822f0eb1102e2988568862728bc2dc428d88fe0294241866f0b4e2eec2c28260840301a44be41ff87020d520fec9a1153d06360cf81a302ca044c3ac414983a6324208fc2150462263c55b40c989fe1a7c1e081eb02920324338811f0146029449d893307b22ae45b487f1114a26244b1411f8192047c00d83c10d3e0cd444183af02d207e40fe82a50542004c6e3867b0cf20c4a08fc01b01921f14338865d0cb61a7c1e081eb08de0cd4003811f0d7e1af42fe8679040212ec25e846901be042c30f82a51042058c1ec88cd040a06340ff86e6840317f43c38d5f0852289c0628d6c823f047c00d80c90ce2196c34f83c103d611bc19a80070a7e1504296840b00260a9441085fb02c617f41ec8099119a35b4102818d0f9a2cbc0ff894912a213ac42941ff8c520a342da87990f3a27543da86cb0c8a0c1c2a488a881931a7c1e081eb066a032435f853f0a8207fc2b78587054a17ec08f83ae83ff24cc269892e81931a7c1e081eb01921a7c1e081eb126602940518445087607fc1ec8b690c3d07fe1c484db18e2247a0f5c6cd0a721af208fc2f30c69032619a869f023e15bc2c3866d0896003c06484aa831b3564462818999ee2372064c11f0ade0a941e0882102c60cd434f83af0b0e19b4225801b000e003c29f89f50192021c05d8189031a02641ec838904a205644fd40c9882a17f40f58d6d0932019c06485df08ce10b20f5c4150036001c2d184090972119c2ef842f1486019c0f5411f80360f0434f846f066a10fc6e385410d9a1afc2fe847108d211942d1866d03fe07ec10083af076a058c25d811f0f0f1f34319411f801a001c00785df165e047c0d181eb147236ca2d1c46f0b4631c43c347cd8f9a16d43148917060e357445085b90f3a1ed4454848f1549245e2da86450f6628bc48b846d114e16e44504917918216e445d47cd915a231c6ad894912a2249c10d8ae50b8e123c55047878c661b3c4a884db124d1b3e31486cf118622a43bfc30708d91b3e3148d910d9e11b438146cf860e1c0a2d1c46f07120e4c33f85a30986105406f84290c661b9c367830711521c0e26d88a08dcf231c4a888df1b62214a367c5b50c5219143d889970d9e364446146cf8c5211b444c8dfb107518ce6c7894e8b47003c255456f80360f0434f80130a5a156630f86be8a9f0c646bf821b0f0d13fe23781491286257c00d88cb11620c1c314895b08db182c236446f877201ba236cd7f0b6a2f82210cd7f0f3a1ed413cc5b50373182c18389c88293161459c866f04a6176c5dd85a906fa0e3c1c481491162232c4718307066a33dc1028203194a0a8431941498cde161419a869f0cda0f0434f833505da05220a6c1c11b06029a0a4c585066a198c35f84ff0a82) (ReplayFast.packedGroup 6 0x12f40858874946f1f6c3d7491f92ee247a51ac10b0a7e2ccc3c34a0381ce36e23e7c5b10f9e16a24fdc1031b09278600580030f59277e29685411741272629d89b68ba317442e28924843f12b406a821e87630f041d849b78022002400980149337186c45f801100121e4a2ebc5d70b9a24924c8c44d131f004400983ec930f004400980090f591b9e29e86e692fb1af46e385291741250e211833e927f09744fd493b880a130a49bc3311b0d24ce021804506e924be2f9844c923f233419f491b929e16e44a84917928a14e443649018c322e2a476c3f50969235e298847e91a3142426148cd967e2d2c43c414d8a12158204dc09b0299006e04d801a831f026c0c742c181360b0245fc09b1bd1229604d8bbe80d7026c035401d8136007219cc09b0671002604d80088023026c008488381362c22097c09b025d21ae04d8a548027026c009484b813628e240cc09b14fd1f7604d8a368f9b026c4db4797813629e23c3c09b0fb9029e04d80a683b7026c0ed46e7822a101e20384c28adf026c5b0891b001230d22acc53f01aa0a7c42d455580ba1efa280c6130a410aa61e082a8890712ec01984bc890314a429d8ba088ff12ec25e8a6d195911f606280cb051511d61df813e88e7176c2ec888488b31a6c34e8ba0888b17242c94443975614d42928ba10d36365a205c8e311b214fc42f42a7929621d429f8960843f253443b853d0a56316a06ac53f0a5214ec55440a3865e0dea04dc09b127e028c22c86768137026c4a1847d0902087c49986cd01aa102c49740d5854e087c49980d51096220c1c4838f11ae30a445f42a7843e24cc153809b142a250a153c0d51096220c2ef84ef123d035604d89430d9a11f424080d50ad2247c2988796843f220c10f893b0cde176c26f82a7109510ee2ed866f054f0e4c343421f89b6247c06a884b0403074c60e8ab8830f0e2453d40d59106177c10040a5877e0b42051c88308fe120c3e4899701aa24fc0c388ed043e24ec2aa85af0476235c04d843b11ca250c44180a501460f643fc88bf071e330c1dd8473054e1afa10fc0d5127e1f244cb8883043e0e241c7839311ae22fc6fd884a843f087c49984299bda1f2210fc09b1286035449f86290f922754363864b142a035449f86290f92267444185b30bbe15bc2cf418d8d9a1a120c3c0d5127e1f244ea8997110611fc2418bed127615542d7847511ad035621488bf0fa6262406a821f11ae061c4768963114a1f244cb832106c208ec1b189d50136250c441847f09062fb434c893b0d922944267884b136a0e342ba8a690cbe16c20c3c21f0136250c4418443014a028c21d88e506520eec35f844504522c8c1ec83af07622da415f80d902de061c0c644458876111430f44739106111421d8cb90c3d087e04d89431106111421d8381064e29a410f88ed11ca0eec2ac421f91060e043e489d5073a087a0f3c3c703cd03563e9898908e6035210fc8ed014a028c5f683d7127619cc10f4473885222fc28088ed0f9227544cb847f09061b9c33483170cbe0c9c46b8361047616c423946e7885222fc441809b12861f4c4c48787125e29a41c686e68a031f4c4c48963114a026c4a183bb087623941948883014a028c65c822907022c8c2808a948f0f026c4a1853f10d614c44ee89328d1f1b4c35d44598b8a24da214c4290136250c3e989890d1e21ac29f83df0386116442581d316e91c661fd820b1a1d116622c88d70fa626241ef81c30852026c4a1868f10d614fc4b188a50792220c1c3810b034601fc441843b02b2130c03484088d1f026c4a183df0386073c499853116e913fe07a89a688b31f4c4c483dd05fa0c343a387c9132e2c1c3c3898a8853135c497421f910611fc241825906ee19a42d8409b8d1a24dc30386ab0fc6262404d80d592c6229204dc4291106116449f84ff11ae24dc303847f0906330c47686930d561f644cb87cd09fe235c441842908b224fc66188ed0d260c8449b86070d561f643a9839f07421f7c3ce82ab0676026c48088190aee16d467a8591136a008c0f880d50003000438c821e88b324dc30385c51302193c347869108b1222631f83dc9107026c44448218ea626243ed83a107ba069435684fb1a051f3649d85af08eb08ec21644598c0e13fc46b8901103211d42e28d410f921f4c3e58997131228bc3ed836307ba0f7c66f86b1034e0c3417e845913fd1d6618387588ae30c1c2b8479789aa24ba239cbed127510a62148473192110a621488be8aab026c44482590bb62eea214c42911ae13fe239868d0136222423f8483153e1f644ea8bb5127609645dd85af0b660a7449f442983861a3421484ff0d5a14245ba44ff8d1a1f643f1899713aa26243a387f90d8e0f74583898b05be0c343c344298d1a1a9c2a981d31a3e1b4442587f9047610a449f84ff0f921f2c4ea87db0aa910a604d8889151210a23c3c01f1202206423a83df10021fe406781a70dab07bc4c844ff8cee16cc2de84fe8cff01fc0d0448d891a192204dc30b013624fc33ecc411679169e1e181e68b4708141fa85988a8f183428f86b084c323441a341e7821213aa04dc1e7117e026c2d188d68137098442584df013504fe34f86be813704fc04d89330d9a250c185850908fa12042b581c307ca1d743ed8a9f08e7181c49b413f83ce22fc130884b0136))) (q (q (ReplayFast.packedGroup 6 0x176453c42c18582134c4a442c18a2e0b041b584d310da0ea43f88ab88a2f1e2c0c942c185820dae26988c0858319c41c582c101be041c07d8d870a2e134c45342c18ce20e2c1978d710d3e0f0455382e907a6029c0ef86870b660dac032815905821c0c024875f05fe083439282768a2f0cbc34f801b1ae230d21b5c3c9065e1a7c00d8aa7153635c417480a703be2db40ac42c197921c0a02dc517111a254c02d8327070625ac1b58955058204441ac8823121224c43e987cb13121f6c63e82fb0f5e21bc284851f097a130c30284a7006a22a45e5c22700290dae088888d19561d7c4e582c1967a223202dc51712a62234461805b12aa135c4a28b3d111a208c484893102721f243e987cb0ea626243a387db18ea21bc62e810b11e20b045e5405b8a2e254c4468b3d118622344128823121224c409c87c90fa61d4c4c4874718ea21bc62e88f1065e1a7c1e08aa719c222a454d801b0f0e34141b5805a959f0a3c10149f182160f2429f89bf96aa2a6228bc4dd112626fc19383831b7a04441ab8dd112c2145c47b8bdf0fd21f6c6f188af0786332c43a451787060c9c08883571ba225846b483b710ea22bc0e7851713e112ae0fc866d076a141425549bf89ba224c6e789bf159e21d25facbf507bd379666587e3174f26243a38c74959f073c4e9875d12ee1d6c4ea8aa38a9223245568783067d26fe25688c9105e245409c8175137e23dc34c831b17be1fc43a38757067e269c1d0820904262b3a4dfc10b1546337c4b08549136222bc00e83bd0f7e01fc70289bf174d351e50e8346968b1f4c33b4a758fa61d1c53a4b2997be22d253ac9a714ea2ada1d5c3b711610ea63a38989125a207c4828c74859b1d1c4c4882b122224e463a405b83be2d140ac805b00290b061de832f104a2a7c3d785fd0a122ccc3c386590d421a8c4db80830342068c1d583a905820b321b5c3bd065e209434f878715362a9c0ef8b33168a14b42a08015136e016c594836b16c531d663a8c6398c60c7c6a34de394c625626e8c1e71ba13786351866c932b265433b4c19931230626edc9a51995374e1dd83549ba321d40e78bbc9b9f13746dec4d3129536ce269896b12950306197815502a6336c06080a69b6314fc1e48b550d7d36ae22d84f2981f14fc6078b5507922a626cbc1cf13a5361e1068b7796ee0d1a2abc55707bd361647287969af32f041ef4a1f8c5226744ea8a1e9adb088c141830f0622029a6b3cafb129d195e2bb8afb0eea195a53dc1b714f60f5a6afc4db0edd356612a82829aaf1a643634d1f844a08b400a42f987be0f7405a82f916a134160838d049a2f258c454499993320f7260ec14f1839343600f80f89a0b03ec00a4cfb844a08b43eb4cf791721f2260ec1d9014d29d600f831b0d321f243e9875313120e841ef8a7507b91c5e1f88716829f018c0ef814e8d871fa42bb86fc8b43192c36185a0917327545f64733958e1ccc60e462d8afa18b437e88b899eb33c455b4be9865e028c5f4837899c7136c4944aa18d3e2a82174c32f075e0ddc1748daa98eb0bec63a4c5d8d320c6c1ef82fb18b933865e4888c99bf14fc34f83c11531336e1e9837505d20eba52cc04114b12d160058165168a029a667c52d033932b63398259194e04c4193838303820ddc6b884eb06b20eec112822d07ae0fcc3bbc2f30f9d1bfe11780148c0b14443028c9f0eee07140e686fe995713ac1e28bca993f0bfc1f24c99876e0f741ef82ff039e216a64bc383064e35c41dd869f09d6322607e810d186931f60ba8af5179231aa0bbc31b0d320f7c4d38177074131de06780f888cf0e1c12c80690bba119c1454c7587be31b60e281cd0dbd318e6dc826098bb06941ee8c5b816a2d42620cab71406269a130c261067d30765ef886098332f2442d4c1597be23e2607cbdf1135301e0858baa980719cc6014bff8ce60cbc051869f1ae2097461a40818102068a5b6c3d50d3e029c02d80bb16da30d25dec3c5077622bc47b82ff177927c634686ad05fe27c25f0c0fd021a1efa5ecc1091ad20d641eb8027012e01b25e6cdd507c12f0650e8ab69487290c1484bbf9782064a5ddc1630ce60cbc6b88787014e0ea412f8376976703ec08387c2936326c45e44bad9be61d6a5d5c0fb020e1f5a5d3c68d1c0a0f7c3f481c30fb633840d14b7591ee2dc65fa89dc93631d6c3ae89d512ee2ab44d84b6d82ca0662551c32f02622a8a5b5cb6b154e029a5b5c67304be0f4c1bf468f8d3618643474b61844a08b43df4b5f98c632225aec359045a35ca5a5c52b0a7a2e6a5a4c38104b20c9c2c282251b752c26515835716120d52543c69b150d24fe007893e968f041408c8c349677086c4544a7581a229d2597c52517652b66004801315b12ca608381df02a115be226856e961300c43df4aef926e1efc12e83768807100c5d04ad980221f0256bc2fd07b92b460ef80a6959f034407c4acd8012004400987928673186419c4aa1877e1aea54bc10701f61efa51ec591147a12ca012c38710620dec1ba8025126d2a563b983770f7e19ac67c8405097d2a4629f8d2c94ff186445f801100121f0253dc09903d129e626984db124101960328a5494eb072460a4a5980ca029a52ac1df02b1292e1858ad6948731343d0402580be00940aa884b00620a0a209c5db0bbe104a51cc5090a2e) (ReplayFast.packedGroup 6 0x16c01980bd80d229e2019c14f00b60e1c1a2867108aa00cc165868718e216cc31986d1075204c409984db124e1b3c05283f70edd02963148577021e08ac0ac81e9018e02f402e803704760fd468387a50f4e28bc3f5859117da17f4052819280670e1c20a803314f10fde1288d6c87530e1c0aa8a4d01fe043c6af40339512177c58885670066289a0a7c34500b60ea40348a7900d2018c02f83870ce21154343810b029e35cc13d82810262199c33583f1013636ea199c3331abd0ea602d8387068a19c422a83a9059631c4085858f02b218cc36881df098e029c24f8d830326136c34c831b17be1b0c49343a9870e19c46388a78868b016c1a2895311860ea41fb85438cee17144a743f7904a0fdc12c8673070e1f4c4c487470dea253c26b89450a8604c409983df0386056406f810f068e1ddc00a45438a86055a37ac259104a0e1c37a877d026634146b68d1687ef09643398825070e017c031877f026204cc00a80a707ee1dca3bfc67318060dec19980148efb0e1c38143a9868a254c4a8877d12aa1a341d4894e8efb0d144a88953118625ac4a785b70cee1f243e589d5145e1b4c5f68d7f11e222a434f8aa1077e186c30c86bd0a5226da3bbcd6d16751c0e56281588deb20941c3815502ae037c68281c303be07645fd8a3b014e0f4c4784345868a13744b0868d15261fa43ed864193ae2a7a214c6230f9d0ea62db83738c0e26020a7c10b070e05540a9814f00be1f743358ca3097d0d161d4805b06e60e1c339845504b21374464802510ea04c42a481cf1b7a136c49480690bba2a54535828b040a0bdc42583e102b21d6c3ae80df13aa25dc556834487ef16143bb43a980b60dcc1c3867308aa096435381750752009409984d312960a9c08584c719be2a0c33587cf19ce0dda1d4c2590ce60e1c4b5810b0a7e131c541866b0f9e07041bb82f3014e018c52a437380b60e1c1fb865d08520ea426e8831119225746de84db125201a4320813102660dcc31484930f7e35b43bf88ae8c8301a41c38a1b14ce055c3df8a3b14f621ac21088ae88530fdc32e805b098e1bd453c896b119225744a585770942190441880690cb2197c1c383c108520dc436983c10d7a1aec5b389de8e0301040aa46f587ee256432e896b098f042c58d44298cb2197c553815719b62b421fbc3a907ee232421488c687ef0ea41fb8db309ba257443a85770dea048434c831b17be1fa43f686fd0eea131c57c46f58d3e1b4c6f687991afe22bc1df8aa10c3225f2214c4291431150e0518a7b06e90fde02d854300d20ea41c3845507ee36cc085853f152227c4032858f02b212f45aa8a83080a100405381c30cd6129461a82551b0620640098dbb10960bac1798205145a17ec2d985fd15220fd408585990f321e844ea898915be303a320c8f70d320c6c3808bde8a8725b467144558086011404e809f1266028c1eb43f7826203ec0aa43a989ba2562166cab70e7a260c3a9875f18b9030617f80c280b703041d4805a84870c6c67a40c18182223402d867107161a1c1fb81e7084e21bc4a282cd11e2090c2ec854284871a6418585b3104624c44a8862917da348c3f887ed13121dd43bc83e10c8e07340e284550a86105c24a894f0efa341c12186f48a87135449143f78182223402d867107160c2c34388c307ee17644a8894f0c5208542a143f781822234461805b0ce20e2c34385b3104624c4491894f042a27b43ad875d13aa25dc517833f0bfe194c18e831f155a16542a583f68183016c338838b0d0a030436844ab876e08bc1138d73094e1a92251c12314ce35ca060c05b0182128c213c1e70ce20e2c1938d7117e20444669846f06b2130c25e8035094e0fc40fb81c106ee0f5c53d809902b2109c03644a380b603040f382cd03261a6454987f113120ba40e783e109a60c2c44542e989a621b2166c3270ce2325c1dd869f001e2f940fd84aa8583129465740c180b60b2c06086d0829b256c49a8827121a379443840c180b619c41c586870182053426d8472829b016c16080c110f61fec440867107161a1c2d9835f112218a44478577029a064c34c831b17be1fc43f487ed0eae28bc37e8775073e35fc2518d0705b607cc124871b0e561b5c14a821d0bfd0536448805b0ce20e2c3438cd1111e15dc2a485b30d3e31f46f688590eb61e3c3cc87b1039e35fc43c83bf15360ba41ea83e114b205345528591090a23b20a6c5fd0c82053409f40c180b60b04338838b0d0e0b342cd80c109b631ea060c05b01822efa1b7c21517a9030602d82c1059a016c060838b0ce21a1c2ec85491b1e085431081cf195503061e0867107160cbc6b8869f0d0e1764085853f15222a9c25e8a83027e030425284691bf210241b78b6700110b3616688c71baa1524462870303262ca434c87f113ce26242fe860b112e2bf44ec885c8e0719c41c588c71b22375463e870310b931d61df8896859b2efc338838b18ea31f41664cab87be1d6c3ae89d519950b362a4830b1956179c43981cf059a0f943f8875d199725dc556833e99572ec455c4c7d865e35c434f810b07822a9c03282e907a6029a2a1ca090a8531d6338838b16db17943434afd821636c2381c1cf15f9188626d88668a3f18844ad42c180b60b041d4c38b0ce22c82160c2c106d7134c44542c180b60b04338838b0d0e)) (q (ReplayFast.packedGroup 6 0x9142a4851280970ba44598803116e22f42a483370bd221743ad87610ec6073c4cb89d50f222ab454986cb06c20d8c34a86970c560c2c11e812b025a12242b0851519fe1dc436d807300950cde17488b30d3e131c548853f0782102c333866b0cba1afc17684690dea187c4638b670bee0ed40de83d905de28846fc42e98222276206ac26d002e00cc1748a9506720c64397848101aa073c4ee874917261d6c3ae803f04821e543f8899712ee20044c5899f01be0cdc25e85090a921b242b086950d2e04b44868488866f0efc34f866b094a129c273829f066e266c35f4337894a14ec56640d58a920c2c37a88730cde145c20e80d5097a120c07f87a881ab145c20e869f01aa15642c18a870c3217ec19b86230f521e8c24988668a2f0efc34f866b094a129c2738559053e1afc30d8aa889cf0ebc27383b489030c64397885b039e15244668caa86731a7c18c8a910a7e0f041fa86bf0bfa102c397833888172a4434f83c10a7e1afc23484c7094a145c30c844c86730c2c46688ab0b9216643d0879d13121ed440542e9802e09b4019854910120cec35384ad1362226417488df0cde120442f840b0216131c57e851716aa129430d8338890315240e784808a2f131c57e801d033212941f8861b0c320022174c5170a92202417484db039e234c42f84c7152200740cc840507e117a642e81cf179910762c2841c890332ac10a88dc883b0cd44e6426d84da1b9426e896e84db1b9420e826d002e1374464891b10ea2dc447b891b10ea073c5de8549105e245434f89d30eb61d8c4cb879115322754284848115262ab42b085e90d2e0d8c1b0812d0482122248dc4c70a7e198c3698bc2883b00cc20e46e9839e376a2d5c09907b109b6019826d0dca157c26e85ab12c109b613686e589ba224a136c26d002d17fe019855f92d22382136c033083a0cec2af81cf17260f7c3a487d30fe21d744bb8b0704da19dc551455f8066107418c872f09ba21d44f888ae883b1374470436b99fe2fac36341c98d961b2434b8cfe802f0dac6e78017039e072420e84d31bb6253220ec54909a6365c3ad875d0ebe27540a28a2f0e4a1b244a4864b0d3219bc0c9830b0abe23041c8832907761a1c1aa85b30bb2251c10289210b2a107413b455f8e4e251a0e4c0171b9e00cc46c85490391139e0de816e839300cc0e488b30722157c46f866f0d0e176427388d28abf073c174c30b0c522fe41f141c991aa233c4038ba70fe20c2c5568ab4802f0ba45268dcf002e07244a68e05129a24b4482881f0fe21fa44c487510fb62e4c46087770326332448d89468393152400b8a4d0392373a296c4851681147e4af866f1486232a289c699085a270c36441c9945a064c0e4877711961a342898b350fd21f6c35486071189072618587270a3d02c64af89570d1a26a200bcdcf177e152452684d31b9e14b44608319125a241440f80330616251c10a85c90e5e229c00d819917561f5c00b8a7900c21b943a5874f132e1d3451786e90ef21d6c3f585ff185e09dc1f186c90abe090405881c90d2e2afc32446e5827220043fc8123025608f40a880f903861b945244ac582120e4461f4a9583261a645c987f10d8e29ee34c83190e5e27b45ea8b950c4a1d6c1048213132e1d4c231803d16fe0e841cf8a6781a62e224b8c1090722054a37ac62912e21b2a296c10913b1066634f83c101f60cdc0b28cbf076a0a7c14c86f503320674041852d0021295619b81651b360042526c03309a62362521c39116411dde08483910eed28de51b87e894770b5c16c80b999520d82025c04b017128d607a83ad875a0f7a516c6991a7d289e11787ac9437232445783190e5d19fe083867e939314a44e4446f86521a7c644846e9433084452149e7861207341f149d987221dfa4d2c0f5131525f64d287ae807b00f401f836692df25844b5cbb11c09246e56e83dd0612142a476c02f08110306540835d06ae0cac00a822f115203044a747a5991a1c9c4a7478f8ea21fe23bfc32908dd1df60848777877237023b9c68d189633fa37ac1b707b11b3e4c48dd507b91b0e0b48cce88cb0ff45ac43b3933a265c12285c3028a11944b783b28c670ca44e645ab97261fc4702447189b6234a1fbc1a30d7e11c404343a986c20d8c0958d42868b188c11d85aa828b265c4ea8db4817b35cc01a84be80b70c7418f80f88067016c1c38033064e029405e8671164a36b434286d10c6629a453c8951128a248c4548d670c161e94517891a814b0c9c1c38333014a053a05ec033064e016c1c38145017a0cce034805f008204441ac822509ea35ca13dc13103d31f740a940bd80b6051405e80c6828b00cc193805b070e02940a2814f822205541ac8da1008608946ba83ed097d05166e780c792d6254a052c0fd02620552019c05b068a36b41c3867108aa00cc4a880a500c601a4491868704f6359c3d387eb17da23c4197809a814b016c1a28dad00660e1c338894f12a2115406382cb0d0e31c42d989230da2359c36787a70fd62fb4478886b028a02943b48014814b043c2c780a4828b0efc34f8a34818f0e1c338894509aa31c449140338066016c1c383450ce231c46c8403380b60e1c1a2867108aa00cc02f806300d2031c343827b0502053c0988133028a029c6b98d830cce19ac6dd83f0829f2934199837a818f) (ReplayFast.packedGroup 6 0x21e0b080650222005c1c6877f00ee021c0ec896d16e90766399887483370e34199814e82c301dc09bc4dd1191021e1e386d30a7e042c4fa86c10cca198c34e869b113e0ba45cd407780ca005c0198077072610ec1f780cb08e20c64043862113ba1d6c4ea84db1572249a043c3930216131c548853f02c2129c5c18137012e07642c7819d0336017c04341618726042c263853f14fa054c333866b0cba129c020805f03863074343871707be093c14082030eb60a3c1508753155e064a065c39300d2177c588842f0802032a03bc0650bfe137449e8915105e152413581cf16e227743a4875b0eba265c4ea871112ee200454986cb025604b434a869705be32ac4c581ef01e21b5c36d86f70e161dc40b0851500ee060a135c6a7095a21d4153810b13e22d5454c88af0782256447b821b04d5098637b86df1a960982039c3190dd238143f887470ea201ca244c7d90fc627544c485571669104e50b8875119208a43f7406589a6005c6d9839306fa252420980171b660e4c1be84d300660194436446187820f240c98d5d17a5104e57189dc87df104c1f7426780d2177c588842f08c2032e24e80990196099c23e44818c16348a032c39314f21054032447b821a358a032c0690bbe2c44217846100ca1272237c75b12c510de07b8cc088070e345158a230fae33ec370433794562f841ae8357065a2d82184c3c702122a045b0835c85d30e345b942c7879201a4353806b03321efc115807f15b6277c33f8169020e100c01b426b956e1f945ef424588f611e436541df8f921f4c4cb89890e8e1fe41ee8b0704760bdc5a6414587821b0a032c1df00ca03ec6c940bb8b1e04dc0aa40178066005c46d888d04d6230c05d824512a60e44163814484db183c5694245988e223205dc0bb002e09ac4618111111a00cc46d824507220ba4478826d11520bfc1c8894f179208443ad875f132e1c945bf812315c20552136c3c514e60d744f186fe848b02ec00b826b1186044412288a9078a26fc34789c8848b005c4468953029b174c3b240c1974a318a05dc017111a00cc46d89450176053413688c307220304163895081830e444aa824506120aac060851d158223c419483b706ae0d5407e810d179503064378c6b02120302184c95511522f243ad875d132e1f6c21687af11e214743bb886e84db0cec446830b1bfd053600b8945094202ec446803311b6209413588c30722253c0a688a914de0c2c57989510cde1a1c23785d911e2104434c832107ba1c7c3ad414d872232844a8866f0d0e17640a6426b802e223401987a511b5053650c8922828b2bcc4a840bb802e031a025c41118a9007632e8667132e27543fc86cb0476188c3914017803a012c44a80170dd2216200bc033003a21f4025889504da005c256813902ea38143f889890e8e1d4405d877703262dfc1ef8123038625c205dc7fb110221ec18c8073867e20043fc898b03de04ac686401d809609b400b803301760074039814d0eb62754702851f0a9205120a6c26b13ba217408883911c0a05343f881930ea22dfc6d283de84d7232c43b8b7102220e440c9814d99323702039c8e30dd2217a00ec0bb009609b4019814d04d62eb4136804b017600cc00b814d04d61a340ba8bc9003a064c17d83dd19920c24039833707220f0c57a865f16410cde1908803117a2ca42a486f70fe2144c384872b0ea21d5c11e8b7f073e0e84095843680e701cc44b88ad07220b1e3378b20803b1a343bb88971c0a1fa43ed801d077a201408582c7097a12fc284853d0a562d2c35486a1053e17f452a83ed00fe00d416742c7803a0ef4085866b0cc6129425380d507e21b9c03f8009053e0ed44528975058e17f401a88d10d5109ae465851f0a921ddc12285130325053640388cf11aa238c3468ddf0fe21fa44c487db07ba332417d83090a16237205dc033009602ec13583370eba25dc4cf814c866f277419b887684d7201c46788d511c6379442f40d5803a0ef43358663094a129c1f883af0dce0a7c00440bb802e05d4025826d095a00cc09c80d5063202ec3ad875d132e25dc01e88010ff208f40ea8319067e262c1098c7683ab2464346846281770c640ba8bc9066e20cc4a080bb0a92064c60a86990a260bec1ef83dd19921fc411e826b03aa1d1c3a88757068e1bec0498801073e0e84067870d0e6210de0af843705290cde1ee8d2107bd02ee05d801d077a042c41a8337097a12fc29e852b11ca29541f68dcd0673136c4954337906a00741de810b0cce19ac32e8663094a129c1f886e700fe002414f83af076a06f4452897507b20b1c2fe82ef040a2ba45f38df881ab25ac47140bb97920f741ef8d211161012e019804b002e09b405d887b05d2064c5b88859098e19ac56240bb8a9221f43fd8881110e02ec42c81cf13ba1d243ad875d0ec6265c4ea89770f22200454986cb025604b434a869705be2c1c4c581ef003e1b6c58187710a2a122c2b040bb90fa0c640858a910a7e03540c9869917be1fc44c487510eae0f7c40083a10386048c0ad8151033a066c01480bb010f0f24235808681ab21f418c840b10f2258c48f875c809709b400b803301aa012c0c9833706722dc442e811107220f14539835d13c608bc3d4433997be2dc460c87f0866f131c33584a5158a2ca43f889891792225c6288afc80e7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ca058c0b70ce2115417480b110ae232c4af895b042a0c2c3148bd503260cbc25884d5125611cc1e98377047615ee6838b27185d12c606f8423842a33b2058cdd7016e0e9446389570bce363405886071626108c2588346816f15ec6408205016e37722bdc651016f375c33a857b016e257c4ad830b17a618fc0c988b10756190a05bc68d016e0c2c5e8465190722254448810910b21a3467589ba8af7215c42983438686214212fc251050908ce1ac857b0505009e12f825d0f9a08cc01381588af7017c63f40018b8e181c1fc89bb0a3a1f7c36e86eb0f3a1644328857b096603cc07280010db631b456546ff9446167237dc5df164a01a432f87c51b451b5637d865f1b4212b420a84a10dfe234c49589250daa15dc34c8d6117d91bfe2ef8da68df70634592892a8deb298c30a85b98fbe1e742dc43138ae6182c18987b28de72fb447b46e980c605622b9c3070ae50fce03482590bba0a2c33987cf18e619a41f9837719f20b9423946a596662eec0ce437b864e1ba4339825908aa0ddc1bd81c102621a943e782f3014e36b44948b610bba2ea2374c95d0c67077c49345058d3e18cc273850507691b965dc818d12551b8611782270f7d11ce3e6815302b204cc52c4465912611cc34340b78d1a22444ae882b127224444ab86710d0e16cc1858607181618943158465190208143558b010fb21f8c3ef89d513121e7459a83e10b32152c2a680b718251196250891110561a3406f810910e614744dd87d90fc61f7c4ea89890dd62cd44f3846509651a9633085851b4230d2036c3530ce21154193877703c225c40ac8131004e01b4352809904ba2f641bb46dd87f2181c3f08d1c86a72f941a98c808dab23a41dd8a2314561dba369c2250f851b0e67487c88d6f182c60646a98b7618fa347c3c514de2f841ab40c7924a219c53180c71141104e1e184128cff21c445580c78452031a321cbe5144636da31fc2110c16096a316c87f07722162310c9331032018c0f281588bff19cc57543ab87760eaa2f4c841076e20ea2cec59d04520894116877a8b3b21e411782270f1915be0e886f68ac3265c4ea842d184a1b1a2afc32116be2dfa1d1c5ef09fa0e8a089c6950db9040643b810106ba28ac08988768ab30ca46e94173915e05cc43a455787860d541ab8a810062089c3e142d985ae0b6469e4173803605ca089c1130f85150e3e9898913d51506089878c8a3f09141b545198ece2e72046c6bd0d3e023228ac327070229a2285c225045a1f02269c3c70a16134a289caf310a5142e1e3806f1879134e1c78b2a899f0c9c1c28356893b1bcc3c0448b8d3e2a3a23dc51d12f911c636383dd0c722a7a205c1d317e90ffe0328cdc87df28c432143398eda0ffa199c9830ebe258a174c06509a6136442741df8bbe061a0cbc69f02c2006c338832f16c60ec40b4856e82c31504065c61b0d7d031e0848d26810b007c40080cf07ba0f7c3fc80b505ae1b52032c033002e019441280cb12aa031c0b088c302220e346bb82e912a610ec0cb81df097a105404242e9871a04444b681df00d20d640ac894f0452070c454826b8c2a32420b0c0c700ca032c4aa868d0066236c00b831905d2254c21d895104d61cf43ec8d150cba0582174c2e90eb61f243ec83dd0cee0be631f8a9e85d3265c4ea88010503132c59a426b8d1a265c4ea826b1002133c59a41378d1a0c643a0862d04d61cf43ad87d9160e262c09b8a9f0f5e007c073850d0a32088452b81ef0f1e1c4a135c319132e27544da87f90b3a1b1a09bc3df05f2069c60f89c31001032e019806511b6005c06588c3026e23c419080c7071a04440ef833302b205540e1812313f9077e1c68825022235dc196832b002a017c6ce40cb818e01940198823121224c400b81df072610ec1f789510196248c2df840f143e1cf43ad89631152253c57d82670f4e21bc3f5840b17da23c2133c3dd07be2b5c05a81c504c1077e019806511b6005c4a9828100d2099c478826b03bd0a1e1118253050d099e00b828100d2031c03289530066236c66f886f04ce16cc0efc1df0a850a06032896d12a5099e18c867712f21f243e9899713121d1c40087f907ba0f7c1a080cf03de0b5c0e280b501e22c3a063c033002e031c1c983ef06fa0a041c9826685931a645f68bd30fe20c3417e89890e8e1d5c1ef8341034a021a140c065124613544a24137871a04da135c5b30bba19dc67b8950818f019406341d9865a03f41ac4197872601bc23d8a23002904de1dd83291456288c6d08014810f03d45a84085826e2d7203bc4a5137101ce30c83bf053e2b6c164831101090196032801700ee01cc088838d010e10ec20a81610cbe19741ab8b5d026e12f20b0c6d115ed04de54480690bbe159c0cb8158810f021c1c68111026e20c46bb8e05147228da09bc38d022225b42448069141a1ebc02185091aee12f2043c4dd12c101ce0328073002e10ec03b84150066021c37480cb0da2188457b810b0cba367c6b9408788761054065833880e701dc0328033026e12b409c855f09ba2454417807312c101de0328017006601dc043839308760fbc0658d910222053c32f866b15ee12f405e86b706b9053e0888333029e129c5ae408782c201940888017071a1dfc019855f010e01a450681590246070c1ef875b132e27541b18b7f17ad) (ReplayFast.packedGroup 6 0x216c4398aa1061617f4390476f842a33ba31fc2ff0eda18fc439476d841a03d45bb47678d9a21444ab872385962bcc46e471f8e3e1e2c4298cd70722197c1aa8a6f1446289a38fc78b11591a8e36681eb0cca19645628681031a17641c28304893b064c36683c7093a1a8a371c78b02451a8e1e2883b19ae1e2c33788ac893b064c36682ab0796127424a8837027619bc66b449d90a2335c3c5866f12ad12562a9805784220bfc2e4860b17921d743af87610e6a1c943bc8301056e09dc324807908ae015c24e8494857b1b3434f848b05861af435d8dc70a4a146404683290a6a186456c80110722139c15e85588a6b187c2fb80048a3317f415582ff0c3e17dc00288c50422172412d8122800b0ca41da84e7000a003c06c8d9485870eec1df88c51baa225c2e4863f024731ec16188c681d714d4075812319262492243c1930916219a09dc78b10e503ae29a88bb061624946ec812305d200c436686a311a60f743ad875d0ebe1d844cb87110e4a1de402684870616204c47d891d0aa61a7c1dd848b0d7a1aec43385090bfa072c0758649030a02b422b851902751a8e17480310aaf1b34503453589de048a243cbc703250b6629a861b0d81048e174803105b21b3424382cb1bfa121c6ec86cd05960c2c2ab831907ba1c9c397875b0eba22ac4cb897710022c1c4c5812301be03d440885390792078459988831b7d155e46e821507f231345ea87a10326340414885fd15422262243cdd90d9a1fcc4218849108e21445ad8bd50326121c3d08ba70a27122c41b448787f2340414885fd154220ea182c513107d0b6616c82e900621b346ec83050aae19bc66b8dd51166231424388ba811b225c1ce869f154202346e386190dc5122e29c848a890f0f744d188bd100622dc17486cd090e064c3518211112e2a841df861b0c320234371c52517351a8e57282910bfa2a8444b45578bca28541c888b315e6231a182cdd905d21fcc4218849107a211c41f8851060a121c42043058d9a1a7c1dd86bb0d7a371c2928ad91432186441d42d985d200c4366867105962f3c41e40c382521a340618a6305b20c143ec86df132e1c7452883670646092a293c89910120f0c194801b0aae1b8c1a886a302d2149c0ce81e30f2d1c361178b228dc7217c1dc88990036155c11783510f721c7c69280830e19189e19488730e4622b2248c1c718c100c626c8030833f17243b087790ebe1c943ae8a2f061608442b9860b0c463042018c19f112a215c01882e912b627b43af87250eba25dc18582150e4e2c7c1a388e30092037c07a838b02b2078443b403185d2067c018866f11960e4426a86e4890f0c8434c830b07ba1d6c3ae8761132e1d4c4ea8a2f0ef2305c2168add16fe0e7c1d086c70d9208f461584fd01a6121c304860b0dc5121e5728649042e124424386268d4b0ef4352419f89b2067a3b1c21d1a1d17c61cf854183e6092a286c9d516b22cd20cfc68d033e221c18584230b9224d20cfc03105d2154c0cf87fb107214342a0857d10ca2a7a2d3c63907b915f634687d90fc627544c486c7166a0f741ef862b0abf06a462d45418d1a03d428e8741137625f46e18655063a0c7c3f187df039a07143ae87470dd60f741a384b305fa008c581450d8d1a19bc33a887b07221194432888f15a621ec44087fb060e0bf42a0800110b1067e018819f07cd12be00d81a3033a01fc0b287b6874b059438f819c833f0c2c34683dd0eb61d744cb875313aa25dc3ed86c7166a06ec4dd8c4b153e1ab4300862b0c0e1424286882710e224344558771074a31040c9819f11ba262c5018b06833f19bc1c5845505d207841de84af01521e1c5dd86a30d42067c0418acc895f24344138b58874b12bc46e83a5121a157a257c8c510e2169c45543e786160f743ae87db153e181c42843a5918a1ddc438413787ce24342e48d8c806300c409b889512be2bcc47183850716232c42b82358c520c2c1ee8a09046904de018868d074a1fec4408887112218a43b1887b026e03bc5da87f10fd226243a387db1b860f741ef8c2d0527312c28682fd038e2acc18686f70e560c1c681876b0fb21f8c2be85f10e8e0a4c18e8b0a826f221c44087fb0d1a0ba42a98839071621f409b8bb50fe21fa43a387db131612bc3564763910e22043fd868d072220e45da87f10fd226243ed87338d1a312c1ee8ad707be1ab4300830d038e34c2028c05100aa2bb2211cb9113ca30e21d2c3a508451c8e0c789e118f22c8c11787ad02ca1c7c692819d010601f43cb86a30e191c7e29385370e1b295435080108abf157c0c9455790be320c6428b22806300c42ab870b912a257c57988e28aaf00c4346855710fa1fec440888711222ed43f887e913121d1c3a887db037626ec42c854110f61c26583880107be262c36ec1a70109150643c83c3150216741aa835d065615022abc03108f702c4211cd1b12ad02c61858af3169e2372018c643016200c44af868d0dba108c4638c9312ad108e439830b08460f0c4568bc9134206ea211cbe5099e31e41138957018622b206bc1cb08f500c6058830b17a6064c1d28031119603bc211895a806304e425680310d52256a018c32f0ce222c41d5855717ca133c0188227023a035c5f446dd938e26844dd42c986360b22328c537034502c60588643912a02de448868d10ca)) (q (ReplayFast.packedGroup 6 0x121e1748c2908df108444c8aa1077e186430d8b2f0d79048e366855302462a2448e881311f60b242118486847315dc17486cd0062077c1658847094211bc0c98699047111be47d8813123a0ba4245842310cd048e36685530fe6210c42482c90326108c28940eb85d2000401880eb08de1b3409186cd071e37242d7892688df0ba401884ef0d9a0a4c2b78dc909aa249a075c00108de03aa28cc3c703d511be01882e90a3213bc25085770b361b342dc88b30c5216d42f3864f0d3229440c9899708de02322f3c6cd1a7636a43f683210ef2064c2b9808d98ea02322dcc577071e16bc46986290b6a179c327869914a2064c3a78cc30b71179e6d486c7062e1fb453485b98ef215cc45045af8bbe285228cc03107120ba43668a0481d70ba401880010ade03ac35384d50a3115be36685df151228541c7883c8a33166c42388bb07261b5224ec84719ae22ea075c6cd03be0b2c423883d0c521454075883a862730a44694239863633c461641d7932e27541b386c70476188c2d740c38c2a030c0e38c9082bf1a343038a9f0fb227545c887e30fe6210c06340ef8d1a181c54f87d913aa2e443f1882b1222031e1fc857c8003000401882e901de064c34c80c712b6209c48688c50636057c6108c2d038e074439e89830ea627543ef83a10d8e2cd427e877282bf24d4413855310a20b241c98238818f136401882e90aa6057c419894110ae232c1c982c9018d057e34c803105d2154c30382490d561f643f1875313aa26243a38b3507ba0f7c0d4830d0526269c18d80e701ea0e840eb84fd02be1c1c38a4293907a10ec46340ef800200c41ce831312b6209c4868935118a1274077829312ae36b446e898b13061d7c3ef8732852703bc3468629176a1fc43f489890fb6370c1ee829307bd12763468935104e00c4174855310a20e4c1be8957176a1fc43f489890ea21f6c1ee83df13760c3417e8b51034e200446e81df092b1354492431389b20c4a22fc1c70add0c4e01882e90aa60c4c1c9838910ae1fcc424883d107e1a343038319153e1d042be431380620ba418988331232250442b88cb06fa257c21088b1031e108c43b418f831e2ecc0f083bd02b2017c1d287c2884703d41fc87890fe22ed4327864d0d2a1a5c1a089830ebe0f741ef830d05fa07144ff83fd0a3612ca1fcc9890e8e099a189c24900620df43468607153e1f644ea8b910fbe1bac01882e90aa620ac463857d0a3a1d0407a8655063212cc46f83f90c65092631486070d1a280454f41018e3a0922000c4d90001031e1be895e8117064c34c838f0c522fb42da87f10fd21fb44c487db0ef227ac2b98705116221dc11483c302010006018808b032600c41c780c7000208e61be89568003031c34c8031071e0cec13482e90aa612b418986fb06fa249c4af8939105624443038239153e0bf4000857c86271a64018838f067609a4174855310ae1fcc4218849023a214c3ec857d17722754423833d0001031e34c8031071e12b45f687e90fb60c4c06386fb02390c4e4ad88510376297433f40c797da1fa43ed869900620e3c08e82bd1256297406342bd8d320b6208ec70510ad022e1c784ad1986022c37d8bb910ae214441d82bd10a5022e661838f01161df41be811d12be255c6ad86070471047608e892b124a228415ec307169d047608e887710e21bd442d423995a6257a08ec6290b7e04744ad85711155047631480eb11621a344dd86070b7103ae2df83128117215c4288759107500c607582e90062047415e887b0472260c3af81390d9a1a9c256836b032630844f581c310b214e4045436b891608d442c8879119a0c1c6e542398d9a30b411c8193046a233215ec2e900621b3407582bd03260474256855710fa0c845c681390d4e216409385390cf10b665da89d115f50af634f848b046a0eec35d86bd1b8e149429a411d81d60ba401886cd10720b2c43e888f110e22043fd8553023a064c15e887b05922244578888507f2108c43c836b10b214e41e48d890d7a0b64633436b86421a6451a80f5039a07144d3873d0e86260c3a989d50ebe0e8419e86c707ba05740bc817b06d618e431e845e88472cfc14889a312c50af607582e900621b34165887d06421a6466b866f11221284611411d8d9a0b2c43e848b10b2047443d831901ea0d044c1875f18ca08d634f83bf15420b6430c86bd0a4a2e2a08ec6cd09161a7c1c883bb0ab2288c35e86bb1b8e167429282ab0a6903ae17480eb00621b34578811d046a064c1b782c2846b0ba4018811d057a1b340758af105d21b34245833b061608d42f38dcb10e5065618582150e42372c2fe8aa110b5047601882e90d9a03ac57882bd0272375c20b84ad023a064c17486cd15e2105c37182c3032a155c34c830b0f160f74415891111be1d6c3af87610642265c3a987250ef22e5455783a1085a2dfc0268c1703e6299a161c78b12ad0656174855304220bfc34c878b0c162f24211882b18161d6c3ae875f0ec218ac3a989d50e6a28bc39287790d920adc5fb82770c92115c3298051035a0e8208ec6cd0d3e122c16186bd0d76371c2928519011a0ca429a861900220024273811d03290af601882e90d9a03ac5788417057a064c24a836f0ecd12560c986cd15e2105c3718767093a1a8c38f849502750af66eb86cd09160af43b3863f0ede) (ReplayFast.packedGroup 6 0x26c2398063017e24a41418959040a0a420d4c4d703510b361ee83df13da0c3417e88870ff621fc109cb510a4e1a6418d86c904132de40d241a9835205e431982e90aa6035c00088f7112620bc48a893d10ea1a640f388c913da0b3418d875b0eba0824109875313aa25dc1d086c901ce07ee0d686d8835300040d485e90ca905e6319800103f613540bc875b0eba27544bb84d711ee2fb41bd84ff119105e626b81788c73226c44b8bed064e22b421b86a3195a03f43bd417981ae07ec1ee830707be071405a84d5000223dc4178915115e1a6428a88c9063603d41a0873d0e8a1d4c4ea83a10d8e05ec0ae81790c7218f467f86f907fa256226ac4d703f6000447b889306160f743ae897709fe18cc174855301ae0004464832709aa0a8c02b89588afb0cf42afc6c90a4f0f7c2af83dc88ef149c42f403b88ee00ea181c3030d51026e197809a895719cc2be434d869a12aa36acc291a910a7e1de829e84670e3411943f3870e0fca028c3311b7500ee01d80508c430e1c310425b8b6a096a361c32f16d512be1de84ae80e71104039414f871a053a351c67316911a563398aee813735c404d467f8cde2f9a1d2c3bd0749065e1e081968cf70e3433f4309871a0c2219bc38d066d19e60068d6c8afb0cc449f416187920582235c32f154d10de1c68da087631a7c1d841478662051a211c04319b1093629889c8841b11ac47641a983f6035c17480010846083433b87d30e5215f43e489d5048a1f2c51787471312154c1ee83df06160c3417e888110b22d440f38c1f035221ec447864f0c961a5434b86cb01ce0cfc21b863904161b6c2c883fd0ee1083634f835f0d4e2454417889310ea14e40f383c1119201ac10688ae80d720c40358787152e2cca106c30b07ba1d744bb80e70ebe1c941068d870e5e19ec13880f7063a18a4126442380022154622883883f707ec06b80010cf2108c3194683870e16cc4b38b310ba119e600084d70cab224c328c5c912b107ee06b863303f60004211c4d7084518fe27089248aab0eec63a4423870e2454417893d0c7e0cdc46480f50ade22bc2aa895d084625622aac86b10620e1c19782590ce6028c04d81310aa918fe1dd83bf119222bc07a856f92c61d744bb83470a0b086c4ac42a3915e0a8c46441fb81ae15bc00081fb0a0a19dc3e487d313aa2624394824507ba15f418588810c7e37541fc888e8c7f0e0c37f85588a0b0cbc44988af06160f743ae89770546232407a8783068d0a8e1c1868e83f715bc0ba8001060e18fc1ee875f139619dc275810d05460f4c1c18a230ab20aac197883111262f844b981fb12b2141435486418ce625722b7c00107760efc31f88af10f2225c451889d0ffe15ba31fc001060e0f743af89cb0cee224c3b688c88c67000426b88548bd3174c2e2888e81cf039c2f3c31f068115f601d803f0ff60c2c2e982748adf174c278cba716890a8e197869f077635941c184eb075e288c4998559021a07e4223816f014204cc529897281030a841518a970f7e02045d041238f921f4c4cb89890e8e1c22043c2e90aa618a42de86770f921f4c4ea89890e8e1b1c36583dd07be193c0d4830d05fa021c1a040d781ae000409144ef8d96287c32784d106c5035e34684ef09b2000406b82e9051b154c146864087470c3c053428d927a20bc48a87e30afa0fe44ac40d781ae13c42b7412583a2301206bc56f01ae03ac146826900022454417893d119222bc43a82290786179c47b85e911c20c8409381c703a20e8c4cb8753024a10b40f98aae87471d6c3ec8732824b0c8434689970ea627545bf83a1155e2cd4363833d024a0e8a2f4c38117c5179e0758001115e23242b780d7051a08a40b98b228b732ed42bb8d34853f006c4188cfd075e32fc14c829f0f7e076c5d0807f0ca115be346828d00020ba42a9856f0b7213be2d385bf0d5613bc44445bf8fb21f8c4ea89890d8e18ec1ee45a78d1a19dc3e489d50d8e19dc3e989890b4e26022dcc82f127a21542be8413037622ba209c875082623222b7c68d04d2000428e89bb12fa1f643f187df039a07144cb89d51312272c5c88bb50d8e0f7431583070c7619dc171882f1192215445786df0e3a0dec470856f11ee10b419084a1049607d43de456f84520e341db8b3917c20d721bdc38d09aa0dea289c5e9107913be3ad875f13aa272c36386370ced0a36000828d12c2311c44a428d80020a3426b889288e31f243e987cb13aa26243ed8470892b17144c0428d861619f400089d705190c4e0d182c980fe1efa136c5bd0d8619da11cc78b11ed064e51287ea8247135c4b040eb860e09b2018c68d176a1f944c5400181d600040918956800303ac17480010d9a00c46e48683118a0e4c1c4885118522372091c0eb05d2000436680310246231411c88dd032624945448c2910a1064e0758123118a08e446e8c290b7e03ac11c88dd05d2000409188c5126a209c36685530592064c2458871081e03d450f873d131508e61748001047200c2091c0eb05d20004018838f0b5e1252075c0eb000200c409184d509de0ba4018856f0a261b341898af11852237a2b7c6cd07262a241be89268a271b344298af1108d13be0ef84879b5a249a11cc6cd0ce20e243424123800203ac26a82e9006208e409186cd0626177c3408659090e064c61688b90e79))) (q (q (ReplayFast.packedGroup 6 0xc9c088835906ae35c434686a704d201845dc806d017a0d342088667094a009c1e88377038216c41e980a70aa2188c3e68159018a15ac2848a010d590186193811106b208145f885b31ae21a34353826916da0c2c30384731ad62c0435580990c4612143ef81e90f3a04c42cc844507ea15d425a84bf0986207403084a50a5e1eb40fc8013044e18742fd418397e216cc34686a7128e25241858d6b0c0e2ee43118b010d5624841a987e30fbe0814394879d1a3a111420d857504e608ec6fb411d82c602044268855023a214a0c0c45d0e1d0476185868d0d4e0c9c5dc88470baa2144663811d0fbe1e740c08359040a106468e41818232041425587c082ff0c9c6b8811106b20d5c1a686e1030211ca0b1c0810686058c31a817f0471060604c827a82ff166c1348dd70c520c2c6b5895911560edc267416382220c2c5a7894682bb08b4369414580920562096c0dd0cba1f7207ac3a50dc103ce0e589c718d20f92073c491132e1d4c072c71d00e502ce1148b228157265c4ea8ca914a1020626c803e80e300240098c34807f035c0388081015600fc3ad875d0ea627544bb84d70002215443a88930612039c46440af93aa09144cb803d07ba0f7c18680b916a100fe00080d705d2154c01f8071010202ac26b806b815e258c059806b07be0f7456b80b5042502ce1e483dd07be228c44d87ff11320c3417e83210d322d441048412815f21a443a87f7158e21843e4869913aa15f2055c2e90002035c01f80710102135c470885510ea078429c83c100d602ac45789630eba25dc2828b0681570f040554081861619f4059808100e2035c00082e911ee215443a83210d32078429c89ed0eb61d4c4ea86c7015e0f1c08489da81030c2c038803f05d2035c00080b30cfa020205cc1a7183e193c1b1408190aa21d40f085390782020450d80ab8332006c54b831281030f0429c81e10d3e0ca459b810901560ebc35f814506b60a7c04081f91aa502ce01f800109ae2382055c3c10d3e0ca408486bf03460d6c0ce802d058a058c2d583f680f3265c3a989d5007a0914636871d17da01ce19086990be210b2038c4d700e200fc00088e111ee20bc48a893d06421a6405580730eb61d744cb875313aa1c442168b7f073e0e8419e8bed0d8e07cc06985ef02ba092c38d871d0e561b5c3b58c6d052a01e428d80f3030901ce055800101ae25941ee83df00e623241e2806a815f000453d88c8815701c447b869906160f743ad89d50d92000401f88e1132e02a62658b7e80e3135c07a875d12ee00fc00088e1134a01c203ac9d5132e18ac12080b880e3000401f88e101ae23241dd806b10aa03d43ad89d50ec21de43af87250eba1c444cb8075115e04b400080d7077625642e4830b182e0ca448a882f048a1a7c03880df01ca03cc1ad820504e209dc11e8d43015e02cc05586db0c9217f430486bf0ee2142434b818309fa1b22038c00101ae0eec4ac85c9041e0c2c19b83290d3e06a40e680710a121afc2fe8649016602b413b817f040a056c59181fb076901c60548181030a056c03880ad01560ed43248277053217f4102831505a106a62e48915105e06a40f3407581ea1d6c4cb8001007e238406b88c9077601ac107830b0eba1cd43888075037e04b60e281ab0a9a04b40d841ab93aa265c0d681ab155a0d8a03ac3bb06521a7c0e68075040e037c1ad820506020ac42fe828f0d7e0ed4284815b0305081e34f818502fe14240ad86bf076a17f43f341bf91c219443af8725040e06fa107c30b0c5609045048360837f2454417875b13aa09143ae8735073a024c398807b0eb627540df81c880f710d4308807b052e0ad20dfc75b13aa152c28f41a98a1e146c28f40f583520f741ef89ed09ae01ce0e282fd061a03d401f800111c220bc49e8319197a262c63686f70e7a1d0c3a3871d132e27544c684a10ff201cc31d84cb0d9501ce4ea893d122a03dc12581ef03ea25640df86970e2500ae56d802b00e5079e48a882f03ce1b240e4864b0c9a0ff43048a3c83cf24f448a882f0a96079a0fdc29b17c1079e37b851f07fa182425084b30f0a26340df8591042e194c1d441a981ae00041ee830b060e155426b806a82f30ca41c684371972288c515877a81ef265c31484ef176901ae4498855066e232201fc63302f201ac01f875b0eba1d4c4ea89770352135c073c0e7000223dc41789150d320c6c4d38ab70d920e7c1d080f703e207ea0d4c0d70002135c43a81e7119100fe148806b0c6606a40bc82e90aa600041ee82f7061a0bf4109868300020ba42a9817900d60a441ee830d05fa084c1ef81c312c618cc0d480d7007e19dc3e487d30ea627543a3841309aa14e41e4837b08ce13b434c831b041d13b600082e90aa6084c27688e886f70914415837b11e9135612287f706f62182209c24511361ffc1bd421387be23dc417893d04250a4603581a902f218cc174855301ae00041ee82f7060e0a4420987eb13961a0c33b441387ba0c1c17e82450c72145445a880306f71a642af4291882622ba043c6e9014d01ae06b817905d2000431981a909ae01aa01fc6770f922754122899d0c522ed404386cb007e168205fc3c1077e216a035c69f0d4e21d40f381e10a720f04464806b115e15bc4b180df0eba068c51780bf12ba35fc4ac40bf90620e1c33982591b06) (ReplayFast.packedGroup 6 0x1844278269000221345ad80e30a7e20dc0e785491955038e428826916b6038c5ea88410d3e0cbc2e4830b00c2213c000884d1092210c3f980f1108e176408f883707821afc1768c731b02009c26184bd080a13d208fc1cf174e0f9439f87a10eba037c4bb84c3067e0fd468c40f197aa210434f85c90616213c24780f1106e0f0435f85fd0c921eec3d987471a1503c6427848f0b920c2c42488430fe6073c5d383e50f760664324811f1075038e428826916b601844278001109a212442187f310a615dc2dd817d0a7e20dc5d387a10f561eec118859508b6073c185862916fa1cfc525823f01c603c4279417d90a209a45ad830b08422f5412d883b1082047e2fe847480c319c436686810b66000442686cd0a62015c134885116b6047c4298af117aa210434f83bf08fe20ec33380611791047e428826916b6015c2bb8a410cc61ae42fe8231023e1e8442089890e8e1cec15483bf068e20dc41d82ff056e05f41ed414f8d1a17244d486070ca61e7c54f4027820604543e040178102005c013894b10aa282c4ac80650222346c4b08531137a12f4261866b07ea00cc01788ae80670f14370835a805f1724108860b14be2f22013c391109a0e44428814f0066215c1c78839070a0c1403b8027106e14fc1e384bd16aa130c541866b094e1afc4d98469006a2b643e08409005317cc0fb8a20804f0e440198857029e00a44278077070a0e3c41c83050cde0c2c0e783e30eb61d4c0bf883b078a29cc01384bd097e14ec56c8a870c320c5c196832906921f04420802f0d320e7c14782ce804f19ac253802706b505fe3ae8a2f0b92084430580611a6e16620a7c3910052213c0198857071e20e41c28117018a0d3c1a58837039e0c2c18283e30cde1614030883b029e198c25284b702c722fc35f414f939a2dc442040618ec21de43af87250b920c2c10881990ae609c4423862304762882014c3910066215c1c788390aa61b342988057078a0f1c41d88370052214202bc6bd0d82198c5db8469097500ce1c8838f07ce20e2013c22f0f81005e0408033002e252c418811100ca154c013896100c214c443a84bd0cd635dc3478893115e2564014c2ff0b920f740cc8056804f00cc04080171296009c03281111062224c6bb84bd0a121a344ac80b102b21ab40e187cd0fc626241f082f711261a341248acb12ba22bc12b82290465009e00b8d1b12b1005e0198163002e009c032811102fe20d40a78894804f019401381830052223a0c1c111087620b40a7cd77097a02c40ac856519ae2a2432f814e816301a402f8d728053009c08886a70ffa2244337846517721a14014818310f100a644087fb0d1a181c35587d913aa0914183897e804f04443468249176a223c41487e91aee1f6c25e84bf0a121ac430788ab04520d646cc832b065a1a140148792802f00cc0b1802704d202c400b811102fe20d44718af312be19bc5dc86850dca256c6ec81ab1162060e0c2818283570c2c0d4cbc90333182c108875d0ebe1d8451787250ef2166413b841b0c9105fe0c6865d13e502c60198163004e02c40bf41858cd612f425f8d7300531594014417f82221a9c185817f1a360f744ab88290eb619bc5dc899701d622ac0c183170cd6128c1b1418386ae0d341ac417f91aa233c40388dd11be2ee44bf88d2805300a40ac40b1804e02c20b1c0810066009c0b1888b08060df44a389490b6a09244a683bb078a23dc4538d5d0d6d058e46c806502c625340c6866f15e625220b1cd1b128d00ce0138081109a2154019883906fa214c0bf885709a6058c41b88410d32060c5b8884e830716bc42882d9108d05fe019883906fa214c124885082c715643bf81050a1500ce1f388570066214c3378687031a1764056c84f09b6211a030c1170a7e0f1c25e866b06ad00ce2cd8304804f020403080ad004e252c0528892804f02b40308081004e00cc05288950aae109a019c671129a06340194027864e19c46b88081015a0184353868d02c6044416589ef06ae0d6405285b3040a223c43286d10d5609243ef88910f3a17642c9834d082215d443c802716a615c20b1c88b1b5a252408ec249128d02b60308855107219c46388847015a215c2ab84db109d02b641c8851049236b44294061864e0cec040826900c202b408e894b10622584088868f05460d643bf88f70d32058c036895d00ca14c44de84c3150600d4013869503820f5c17985b10b52107c208416385fe25642dd8480823b02b41348671023a063400b411d81020184056811d064e19c46b88269129a257c08882cb13de0d5c1ac86d10b6617644ad830b08220d3405e88b1004e199c30585b10c4615cc60587b30c9628bc5fb411d864e19c46b882690b3601940c6894d02220d644ad8b6d08e602640f481311b6e0c0c45840ad81020184426885510ae02b4429830b0aae213c19384ab018a31bc1ab40c5823204143e040ad8aae213c2e088510c5219c41938ab91bda1fb43d887750ae62df441d823b078a2fcc267406182c60184036c6710c81018608e8269002e04740b1868d0d4e02040308915129620bc0bf8959061622bc2e48c8b14c61ce42b88c870af21f6422b80ad0c561432030c3271ae21a34353826917e216cc0c1811106ae0d64030895706162ee405e834d0822199c45580270c1e16c43118c0a80c3)) (q (ReplayFast.packedGroup 6 0x164a027c01d12b20074449801911c2005c00e89ab1191006600e815f0032013c4ac809b803a21540348061002e23240328531137a060c3df8251070e052c33c88af1062026c210895d07e6339c34a414b83ba203204dc01d10aa018400b88c900ca14c44de81830f7e094449b8387106221ac457842112ba01b420e8d830382026c25287cd092e2eba027c15f003200744ac885500c201942088929070e14c44de8831009e23dc34c82d912ba01b412c80250266021c003805f021e120c21181590cd616c43e682f30bfd021e3df86950b0a0f5c17985b0809f007442a8019070e0184032815f0a6220c4197804f02960f541e987cd010d013e197801d125225642e3815f0032005c464885500c2019420883870a6226f408787bf04a221ac457860b060e10844ae806d0b0a10745ff85b1038212940a186230aa2302c2b5864b090a0fba00cc04f06be007444989590b920c2c00b88c910aa0184032815f0a6226f40c187bf03da20bc48a89ed0eba1d7c4c489770e4a05f41a3833f185e09dc2cd80188307043c49d417d8fa61eec3d587a1112625642e4895d084a178c2bb8af90c8e14b42ca404f803a2564494801d1126173c00b88c900c212b449e882f122a013a0afc01d12c2005c4648855051a01920a5c6210cba12f2060c68d174e1f8c3f88a9f0d5a1444363845d0bd603043b840c7815a2322046c03507d9018600e80538102252a018c69904850076030801d00ca00c4029895b011a223c1c980e2811b014c00b801d00c20234032803112b61b3416588dd0a62031c4ab866f15e206346ec830b13da1d6c3b089970ef21fe411d80f90d361a745aa8acd029625ea07cc531130a11fc2fe86670c8a10445a940c7803a014c032803112b61b3439140538062005c00e8061011a019402983930876038c4af80c711c60c640328833123225042a788b102be21dc1fc87ab01f22a2457d892a82bf10ec1c98cb10216063c4fb8c7111ee127c49586990cad03e63148833123225041c9887707f21eac3f88af90d96103457d84d11256242c2ef80df0acd038e36685310b5e038c0c640c780ca10ec1c9867103be11540c6892b12be2bec21087a711621fac5f688f71b0621ac3e6812f02be1f0a029c017003a0184046803100ca031c02980f9112a21f444886cd0a6219bc0c6817d046a23dc34c817f01be052c4c5856d151a1cf20bfc5310d9a01dc5648b5514da24044c2417d90f22334080c963143a2c1a07cc21500ca2f5447b80ef86161c9c2e4830b11be238c36685310d3e2bc435e88d3077e06a444c405380ca12b433882cb07161a1c36685b312822464419889512be2ee4495804f861608541ee8c4d0eba1d7c3f889770e4a0cfc1a38b1f04e20c7418f8aad1412013c02982df01f2153413040c7802e0074030808d0062031c0328553084203bc44387fb1102225443c86cd046a23dc5f687f113120fe416640ef884208541858af317aa096c471889911ee17f43668aa0818f166c032867105960e2c22a86cd16da225410a830b0c522f542bd88f904760cbc258837707a611ca018c017003a0184046868d018e10ec0778827121a24d44ab810111ba00c45da87f113121d1c3a883df160e1b7440041018876255c3148935121a0e4c134868d06be19c40ef8187124a16cc207857111562ed450f85a50fe21fb43ec823b0eae1dd454f87af0c02167c30685090ca615fc4de817d11ee0e841cf84fb05b604043b8417d90d6026c02e879281df005c00e8061011a0194063843b0aa60924077415f80be043c0ac40c7802e0074030808d018e223c49a890d104e01940a7c553095a062c4f686250eb61d744ea89770fb62cd454f87af0a9618343b88c630a41031e00b801d00c202340328553029e221c3fd888110ca2a7c06387e2829f02b4046c8c500ca053c46586cd0a6202341c985af15ee038e32e865908fd0236032814f11961b3429882cb116621ec07188c70cde2bc424e85c90616019445e88b707ba1d6c3b08199132e1d4c4ea80750ef2023460b88b506421a6421683a1073e1b2411e854509fa0a542b685690e62079421c844f0935038e03286cd0596038c43d414f829e0924149414f9a3621ea071caf31165018600e80610002038c46c8905125a207c0328553128e053c4a689ab11160e4c1be85af129224843148afb0f561e9c4c483f90fd62b5c29386ca829f000412489491a3610ec44540e38002251c000838b0ce201940c6894d029e36b4071414f80020e2c3388065031a253408fc2491291038e44580ad842a053a030c01700af0204460401d802e20f4030883901c6214442b805710a6176c000884d0cde1a04366884f0a9202b441f884910861fcc08f807702be2d5425e801d0e7a1d6c1338963106e20ec0b08a7f1b61057e42488430fe614ec29f8ad9106e160c0e783f90e921fc411d84290d95047e000884d01be262c39e898313aa1d7c5ef89dd108220dc064802680af02b441f8057109e03c655c87f10fda1d443ba8801099a2be202bc57700022134056883f0d9a14c402b80f10d02197432c89f309761ae406f83f50bfa262c3a1898d0b6a1642078c5df108e108416c883b0d320efc42040ad8ce2077c1c4818d0159038e428883d02be381424487f10f5e26242ad83de80c320f41f3885710a201844d5883e80c3) (ReplayFast.packedGroup 6 0x824093c38f01c5013e133819700aa02bc208800107fe23043668017128e09c4436848b11ee1a64482892d103e09a42e382d9129219bc6d685db11b2013c2d681270e7a1d6c3cc8575038e074455b8ad70e3109c6482892d103e0fe40c687ab11b22bec6d6894884cf099c0cb808109b62512133c055071e02bc3668dc9032e00044a3894904ce0af447b42678d3e0eec19485590efe1af46e386bb19f6149406c801104c317dc1da41e790de22a45c388da80ab02bc00b805511ee079c271888511760dbc492417f97f635e406f817f1199095e00088c106de251a0f3c1e709c62214185825717ba248a12bc5570482234c5d188668487045c1e3853f199a0d6a120c5190cc634e20cbc001124101560f3824104121a7c3668cd5032e0efc32e86810b66122c2f2805501f322ec4928867047e228202ac69f00aa0dac43d405580aa0c2c1ee875f0ec21c943bc8275047603e2120c69f0776079c66a820883cf00040f3423f860e086c6e541978d9a235a06dc671032e0cbc34f853f07820ec435f83af01b62d9c65d837e84270ca4109423d81d62582118c01b077a068c1d282c8842f08c400d853d01061b9c10b423986422944346874b132e1d343aa87db0eb61fac1d08603153e1ebc4f58b3509fa1402045c08b125108d64f18b088467275c64840af802e02bc271892884630ef41978b6319fa2e82110c1bf0351085e3df81031a4907a64bb81e8833308440cc420f841e2d8c45740f583b603d2107c8af10ea05cc1074213877226ca107c3bd19fa2e8459185370106349437041ad83f60c6c346875b08c606b2104c4e309be248a103c7f1183507f642f886310d21b520fdc1cb01d22fea0d6c31b0d1a1d6c3ae875313aa25dc3ed83a1166a269c54f8a5b035a13f4070818083170f741ef83070396225c42e83bd031507d6075887883d3344c6dc80e116f5079e271892083af020444541cf824e071c0e881cd0e7a265c4ea8801067a2c120e6c83312322504687862b15ae02ac3ad418f863220d40c688770a66006c1de80d5094e1f0c08a807f14a2068c4cb81c313f106360e580e90759053e00b814f11ee1a6418d8ab70e7a265c4ea818d14a2238a0c6cdad176a257a0a7c14f11c60c6458386ef0e79053e6d6895f084222c406181a910ed039e11d8b7c815f02bc0c740d581ce12f2061c533106a035400d83bd07aa0f4c0a481db014e129c03e87c3022a068a057c18d0186005c05781cf09c6053a0d5c1cd0355073e2a984e3123a23ec36a88d2839b0fa41f588cf063236a20a7c05d124502be0a780ae837f082c10e821b039603a41ef875d12ee1f6c1a08a9f0c06144418f8220835701740c2c6d511b5053e0618017004a06ac0a784df129d053e49a890d104e053a06ac0d5030906c60818115002906ae05680c28353072c0748d4707bd066617f89928187030c0c7c08b1255030e061818d811624920c5c01b100a14cc0a484a701aa1edc08a822b00fe12bc0d0884b074d061600d814882fb120c6aa415f8652217c23b8af4829314cc4fb80e78976120c08183ec8187039c68d8025002e104412480c30296047c00b86070da237240a489508297017444640c38d1a04ac06188b3118e04a40eb87d90e09030e1c7837d105624e446f86070186324445681cb04522c54439412b90f6221c3fd887d0186219443c8c910396216469c8b15094e167208fc4df118503de19483b915e9039e68d80af8116221412484868137072c42c408b89c6005a043c68d159501e630381fd138d01762a48c58804b005c01283ff0002154c4968905129a251c02e888b049225246d6806b8daa2362030c60715a6324417e849080bb00040568946804b0174012405f8102252202ec269002e0004460881f125a25344a3868d0c0e017446c80eb114e330c47b808b0e0a2b4c64887d905fa039a02ec001129a36b408f404f8252265c055834506cd0096040894d0033251c68d888a802f006400e8855002e23240328061106200940af8531137a060c3df8783112601a44ac821b013622bc470804f11ee01744ae85dd050e293c17b87cd07ba1d6c3ae899712ee2dfc545898a80bb005c00e88c910aa0184012815f003201943c1889312b2026c10d88af009e23dc2a9893d105e24545f68bd30fe20c3417e898907f2084a027c0650a62060c4de87bf127a20bc48a8b39058e11d44ae88750bfa22fc2bb85b507f212943d08bda804b0064102801d10aa005c464806500c224f4417891512b21e0c10d821d0416224c457815f0a6226f40278afd10ea11d447b802511c20fe43f88bed067a01744cb875316fe01cc0958c3280bb1cf43ad8266804b23dc34c892910620e1c20882d912ba01b412c80250266021c003805f00ba108c14180a705ce1f3a027c61b0c320b045d04019802e0074464804f04d20064470815f10aa01942a9806b003a005c464801911c2256408088af10aa0184032815f0a6226f403c81830f7e013c0578b390b6a257203cc01d1252256400b801d1192013c134801911c2057c42a80650aa6171c057806b91ee2adc6bc873d130627543af833d00f201aa057c15f0d3e005c00e88c9009e09a400c88e100c2215403285310aa624f44178b070e7a1d0c4c1899713aa26343af87f915ae258c1ef80af115e31b41df871d0d7e03dc2fe824b03ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1de45288625009a0c8c55683250db6152c2a686df0ee2182424640e5802e0c2c07288f707ba1d6c3ae89970fb633945e388dc81cb0c2c02785d90cde005c024832901ca346c1ee88290eb61d74094899701561f6c52883670c462aac11d8509144219842c28b471505039618588dd00f217243038ce51ad6057c3f187df0c460844394879d182102de00b8139009e0124049870b08f602da00cc09b00020062049c67117ca0e1419384cf17e607dc0498bb904c5024e1c28671064e2fcc05082ef17de273a024c0930092005c07280f1023e137c46d894f0252049c4838800824f2c1c4c5821b01d222a41e4886e81e3005c04983bb11ee102c00b804901260f1c5cf83bb11ee0f1407288db11520c1c58640e5809e077c00b80e5024e137c07841278126012400b83bb078a0f1c47b840b03ce2232072c0e5011603c60498049002e22344a788c3042a32345ea8dcb11ee0f0443740e5809e024c024801707760f145f888f70bb20394205895081df102c47b40bf921224c40c2409b80022532049c0490da2013c00b80930bbe026c5788187017e1a340df81aa817f25544ad895f01e2238a04dc04f002e024c2ef80490da21a241c7811e81270124368804f002e2bc4049812712b622544af830b042a0c0c3c58dcb116223dc1de887681270124368804f002e2bc420b809311ee026c05f8a0707861c2c072829112a2356c4e040bf8dc621ea04dc6d1079e2e7c50383df05221c2a049cdd7012605d41dc826b1196231443d8dd504220992049c6d1173e024c1db8a0707be1d6c3ae89d50fb61c2c0cc8ce51155024e465806b918a09244634049809e01ac3668af1002e012404985310136177c0ef86810cba19644f984bb130a037c1fa85fd017e23dc34c827111ba237c2da85b8817f1b3419d8c2703a1026e049804f00d61b345788017009202fc47b80ef079204ec04d817e82770c2c16182151b9604ea077c0e512ae03e445640bf877e0f041b588cd0616372c05f8871084221ca049c04f00d61b3457880490002005c4a4894708c2108443688a703f60efc47b406b8126256c024806b01de053c10d88b10416087402781df11c624644a08269002e063c0c681cf11ed024e346804f01de077c134801700920cec2a981bf031623dc1e6831b035a30c415583dd024a0bf40f4870503761f64398899706ca024a0f4c8dd121a1b520ddc31b0d1a181c38287d90b7e1d4c4ea81bb1285062e0df80eb031506fe3468b91126a09d43f4418b83160ef40fe818d035223744678807037d062e44c889d0da903be027801700d60124093895b112a08541858bd51b9623dc43b83bd11620c0c077895f0ce217640cf89ec824f005c19d868d024e23dc1e6831b0556062c44387fb111e21940d6870518620f7409287d90b7e0bf437b875313aa250c39581bb955e1b1c1058c5e831702b44f689350359049e09388870ff62204447822110b20ef40fa4127826e02b44138935189a1f8c54f81bb0c1a22ac07983bd10e101ae000894d00920004482892d002e154c02781271116077c03541278d1a2414496881f002e31343f187f1153e1ebc300860d01e6148427c86c881e718044e385110eba07a43b84049846a013c02486cd15e2049c46388c50a62005c31485b501e6077c4598271015623dc3d885730aa903ce0278417002e21ec37188f7077e0f042aa885d0ae633140794127846a013c02486cd15e2005c093855704820eec1e288f701ca237c6ad8ba310e503963c58c6917a5012611a804900c3232c462868d100622f402780170e0a1f643f189970ea62624133826903be0924459818b15ae018407288f684cf1a3446287050d9e1f8a024c267009223dc00b804f04f622c41e1887713d61d6c4ea8bed12be19bc2ec8b2517e22254471830b174509ee027801704f60e3c5928bb90cba34e414889eb10e2092443942918d321d6c3ae89d50fb62fb4382895684f71a6413d828d06160f743ae87db0e0a22ac1e18870851b21641e1887884f71a64027801713d61d6c3ae89d50fb62fb4382888f12ae0c2c2ec8bf117462372133c049009e0aac1e881171a722c5c32e83f5164a0c1c1ee875d145e1f6c0dd895b112a182c2e482110b3101261dc804904ce21c43ac887680930edc00b81cb00920eac6a288aa8093005c027830707ca1d6c3ae89d50fb601241c781df17720664471895f0c5202aa0ccc68d14c62ed44ab4049809e0c1c1f287610ef21d743ed8a2f0376256c44a860b0b9208440cc86490ae6166402484850c520fd4169895e846b013c11a88f700ae09ec1e286cd0102229c5788307181109ee02b823511ee005c13d8081129a21b41e180eb114d09ee34c808113d625344a3875d04eb1f6c3824235846a0eec02b4235846a015c1db82738102229a135c26710ba0ef444b426787720edc42d4235802e00044a688c1128e0ee413581cb10d9082610d8caa832f22bc07cc21b1782258a071c327070208d2057c9530117137c00b404f809e022a02ac8db031a21ba027c0170412065c0278055015e005c36680e3071209cc07c826711ed09ce33785db0d01099e298869904e2099c46942718d9a2f1c34c89970e9a1d6c3f586c9196e0f7a133c8dd05b2237a07cc6cd0d3e122c66a83bf09c603e20e8c69f1166237423788de832f02bc02a804f002e) (ReplayFast.packedGroup 6 0x13c00c802500a614c400b81cb10620f8c3b08779000a22bc1e285150d7e224c2fe86190c3617245d08645094a18a40be895d00da2cb2002c017039600044ac83e30eba1cd40278019004a014c2988005007623da002c9590c160aac0ba83bb01c6224c108802f05660fd414784bb094a001201dc01703960f8c3ad89d5064e013c0008019004a014c298855310621a6419e8bed0d8e1b244ae806d0c4601d433684a70a9a00ec6398b4712761c5a029c5310cc62aec22c40498d3e0eec35f403b8c16072c1ef87610ef216cc2ee864911260844017899308a200ea01ec2290731006600089610032254c02e8016803300044b0801712b200644648049007a2382024c001002e2454417893d12b2258400c88c901d622bc0128049044221d401488f7002e000449e81ad07ba0f7c41780eb05fa117c39581ba809300044ac89610032031a014c5331062085c00d83d313f6076c1184019800225844ac8025002e00a445780190092224c1148b1510ea072c11940498002238401488af004a154c2568961127a245400b813904d20e64024823911ed012619483b713c61b841aa40198002256401488af004a258400b8327003223dc024889301c60e0411483c306b221d408c810513d61efc35182908093000468d8960803300940008029115e258400b83b70032038c03c88928053000411e40258002014a00cc875115e0f0c1938831003205cc1e980f506b5006643a8327041d000602780010cde009402a80490186006459280170052137c46181291002265c3ad81250e9625dc1ef890b160e2b5c0e380e101da2c62014c04f004a015402480c30052005c26f88da80ab005c0278019005200043378025164a015426f80ad0136015c18c803d029e2944105821d0e96265c4bb875b024a30c40e6403d86321a343038705037e32443ec87e30b7e071c4cb81d513121d1c4a1803d010a262a02bc01700520064000866f009e009459284df00c202b202ac02911c600a446e8019000219bc0278b25005222cc6be8a9f0fc61d1c4c488cf100e235400b83df07ba04940e382fd024e1b7a012c0170272015c0124001811601bc0278049000201ac0618029002e254446d88c3025220043a687eb009e012406188db129e1a9c00c801700aa2fb45da854f0a7e23dc34588a9027e03240b08619036201dc4db406f809e0124000806b0186005c037801880d70004014801700d6024c26f80ad92aa02fc4614093809e005c00c804900df0e3c4f18b250cbe0d5426f8d1e80d7005c0148553000201ac037893912be244446f86d5118d01be00b80290aa601ac04d809300dd026e49a895b03d22312049c06b002e092446581291002153c3a688b10fd6063c379406f91c6092446e406b809e00641348049071e01bc4f18b250cbe0d54116859d0f261d643e140018002005c09c89490126015e66e80290002236400b8129009e00642ef80490b5e1b341c7868100ae196440081eb0e9601ac4bb80e91315024e04d8001023900a602781df0033013c00b8139005200641ca8bb901250066078888f005203c4056888d01e6152400b81d30032013c072809310f61ff444087fb110e012409c8209023e21e406d885881e703bc00b40db8a7e19c42ec868701b6006c09f836901e6035208fc0e907f229843f88aac81e3022c07840f38cce19fa078c0e50ce2013c04985d90d0e02b400c80290092005c09c8825118603c44a782150a7e2f5447b80db027e1f1c1b48c731442199c06a40f1991a230c4378dcb042a253a049c0ad0032039400b80290126223410088908127022c00b8c8d12a2230c4a784210e42085445485fd17aa372c47b886f0a7e11d2014c08b002e04e4027804901ca024c05680f301e200644128c8d11b6047c1f181c3173e14fc08b824300ea12f40d1807709862d54253802d08021afc00a8029136d047e4988909104601344a740f389be2232078c0170272013c0248093015a03c40e983df0eb6275412284df10462424646894f009a236a078c95115e6236a072c3ff015b0064024804f015a030e2988cd50cc61a6c34e80b7890612ec2008990815b006402786cd15e2000400b81390092075c4a4830b0c522bcc46c809300ae095c4a3846d11ee122c0ca406b800221b200cc0b700d6255400c88cb12b6225410a80170a92074c655406b816e013c07280b7002e052c00c8001002e375c035868d015a03cc4ab8549189a081a05bc0170032013c09c80b7072a2ee408f870a816f02dc44a80f10032232c4ad830b0ce2013c00b821517aa372c47b8877018622c4210895f0bb2067c1ee40b78d1a005c07880190002018405b88870ff62204432888f153e1f643f189d513121d1c59a86c707be04942a6862b0922049e689820b0ec502de2a98017026e02b40df8827016d047e00b80f10aa6006400080611bae190c079c68d026e02b40df830b104e255c62686290fc61fc44f486c50c021ebc306854b01e61482078c01900ae026c0008017125a24142a9881f111602de62687e30fe22a7c30087af0c1a03cc29084f9166900660278019016e03963688af0809b172402640758cce16140be4019816e166c00b8139009e01240498019067601d444a812b111d01d600b80e512822464419895b11c60c2c2e483dd009b1d6c3af8761132e275405580750e4a)) (q (ReplayFast.packedGroup 6 0xd441a7885104060a3c18580310976198c2528163107608440564031897210045db866c805714c4261890307ea03944288a73107608443058598804f00a400280cd01b2035c33b87cb145e036c29880330cea1fd401384c312061014651804b09560e6c1e3835b040a00c2013c839000a19dc3e98747019a037c0138117107a269c6c38841003620ea014c0051206001406680d901ae19dc3e58a2f0fa61d1c06d853110a200a4072804b01be031441e89a706820d1c4208653040a086c41d8475005617f430d859115b20fd45614029819a036406d85310bba21440198259000a035c33b87d10ef21f4c3a38673066216146bd8623170a12ac41e802901be269c4208b390ae620ea014c0cd00ee130c200802915b217e410140d781ae001206dc00501ae215c2d3800481931a342384033800a240c06d883f1092210c3f98033024620f2025c02701c900ce41f8005019a036c3e487cb0fb619d442488430fe60cec428804b10ae038c5318317064220ec4208513007a045c0628837167200cc41c404b819a001406c80db0fa614c402580c501c9012e06687f501b214c403a8851131220fc00286750656012c074883900aa20ec59c88410d320322074c269073229bc62b404b844e0894025883a81cb12f426184a7080a244a06dc0db0009038e4cb89d505020d8a06dcd4110a10366487800481af171442840cd81022132064c3210eae1d441b0839f04762b3a000c6750001031e28883dd07be071468140c3863626ba025cbc9107100c6002885107ea291c4298673064e005c33a83811072173433b85950f9215d432589d50062089c3e084a70cda2edc20086c70c46012a01ac4a7121e14c40be4031800a214441c85cd0cee1f4c4c48c568053031c00283f5040a21443cd8853002e00d433a8397073609fc014883b018608da014c005120600d411187c1094e00141fa82050f36214c33987f5194620f433a8401005203245db8531150e12f43368ad901be03642ba83470b2e1cf42fe89d511d611d401888408193001442b85c51a39031e0028851145e3532061c3f5040a21443398d7b0c46182c2e28a330ae502b630580ad0e6e0aca05fc79913aa267457c84c9183502be1cf82dd0d8d02b62e48a248157182c12d409b84a219e2049c0430e01022e3d685b70f25021627b8852810706d409a4029921e00a442a407d8d2619dc3e487d310421f2a03dc1e500c901e62958dae80e32ea41d1828480df114c290406d8a061542035c3070c1e0f743ad875d132e1f6c6978a5080cf0c9c11481fe807b0d6c01e835680c31134008807080bb093c101404f8d42098201dc1a1033a020c03e8d84804b006c3d64017810201744538005109a013c436803b1116005c03088c1004a14e40f08947120a207c49685530b8a19dc3e487d3024627544c4874711b20f741c382fd0a4e1b2455686cb0d320d0431488ef01be1a944a4405d81020172030c3c70805013e040884d0076013c4458947120a207c496805d114e018446080050b8a0fe45a24061878a100a02ec055128d015e15682af1b15015600285c500a70c1c621404f928e2534026c019000900ee0028081035e251a019c0050b9a19dc3e9898913ce1f2c3ed868d1302180c1ef82fb0a22184c0e289fe805f00142e684f0804b01945cc4017802e001401f894d00331a342e28372802f035c4a34005800225640128001002e006401d8001002e00a40178001000a238400b8019004a013c02986bf0066232402688af0c32186c5d0807701be309a026c21b020100ce00c802f004a013c00080530d7e00144708017106204e401988af0c32186c5d084a51a7205f443a8a6f03960e641ef875b132e04a40558b7f0c5223dc59c895c80670094000800511c2005c418893d105e245418383dd0eb61d844cb877904f2257403a81290156013401983670c46224c43a823b0f9e197469c4033802e072c000800511c20c1c1ee875d0e6a1d6c4ea8997127a20bc48a8129161a02ac528804d06ce1894315862906462ab4125854b0e361cac03d876a805f000401788c9000a238400b8033031a21d201dc531005100be000800511c200641dd88f706420f1c43a8b8d002d00a626f8952800b000400288750052254c00c8025002e337c077402980321a9c01284ad00020014153887512b2013c029802f119200cc35f803b115e00a40b0861911ee2e8434c831b00ee037c4d3873d0ea627541d086c902b615143ea403b8032013c000802500a61a9c2568005054e256443a802f119200cc35f85fd002e20c409c83070436108407c895d00da23dc235803b0386015425384a5026a154436184971c05015620e814880770f9439f875d01be25dc5178b17067e0fd432985968067006400083c10792065c47b402f809e000400c802500a61a9c2568005054e21d44ac8327078e045c69c80e313661afc58b8a830cba129c44982050bfa0fd4200840500661efc2e485990c3e22bc0fb879d0be61ed40dc895d0b1631ca002c005000202ba002c04f0002006401280530a62005c0e5817512b220c409c8005119203a411f8bfb115e23dc19783bf08ea2a6c22186190c362e84252807702da120c08d80a70952036424b8563076a0afc15d81a9019a1e0c0338892800b0064000800506160c1c4498515115d00160008959064e) (ReplayFast.packedGroup 6 0xd401d811102a207843d4880f103600e4025403b8076203c40d8039100a01ac022c1230ced00d600680030016135c3eb4025804a01bc414806b00fe00d429887d10ef21f2c51787d30e8e1f244ea899700760034001800b1226024c41680450116239c023c0a9172d0116298803b0bfa02541fa84010b2215d402284bd01be04440424045808e011432e84a5125e16c204ac047008a010458e84bb0856199c2428b570b61024e3e58a2f0a621f443bc803b013e027404a8047008215dc0498ab1011617f42c883f50856121455240938f9227543e583210d322e5c26286fc811700ec407881b007201240918804810b262c402407f80d619da037c4e1102901ae2e2882880bf04441c680928077202404f805f073a01ac04e83d7007501ae037805f073a202404f809d008a0034001804300160f5c1bf866b064e201400d800d0016000c0028455101e206c01c8913070e131c03587fd0f522e9c3e9406f80de0004418800d0016000c489406f800a0034001800b002a01144048043194e201441a805f073a027c04e8095101e206c01c800d0006002c26b8a1107ae11541bf838719661ff406087a880bf202404f809d012a2ac402f800d0016000c002891300860114006800b000600140518041101e206c01c8065194e0e1c01288050ffa01ac3e98ba70f520784542406b967a1ff202fc8090ce619c402f836d10620034001800b122620c4020800d0006010c005815703860f7c3af89cb011619da02fc809007700ec338883109ca24cc33888310ce60064407881b00720034001800b0fea0e0c1c388050ffa170c33b87d3174e1ea4658801a807720243388831006b0034001800b002b137400a4025801a000c005801b81021f5a00cc03b000a0064456896700a50066072895101a600640f083bd004a006c1d287ad00fe068c299805e805f043c20340198032257c002887312722444415806e8033017c01d806b115a0efc34f80d301ca254400c88c7127224444158531137a001401a847519aa21cc30c861b12ae259c4c382e3094a048c017848311be224443587ac80c31f4c3e58747145e021201dc00511ea00ec00c88c712ae259c53b80c28077006446380050d320c6c488882b12ce19dc05687c90fa61d4c4ea874700c22ada01ac0e512a214c423a861b0c32261c1df86a7105a00d401d40d38202214a042c9af0436182c5b7407989ba0012012c0fb020e009201ac1150206009200cc05f0032254401a88ad00d701544ab40198aa600640e9806510a50066069806b12be0064024800112ba021430d8078810b01ac4af80d30032012407180850d3e0ca401540858002257408880848033034c035895f0d3e0eec19485290a7614fc4c380190232041427382a50f59038e035895f0002257430c807992ae356c4d6401981a601ac4af877f0a622544000895d00320e34042401980d6257c069877f0a62000400c8065073100b621f807902d200b46e24099821a0d6a01ac03500d6257c0698c9d0a6226f4077403581c6034c035895f0d3e0eec0008329003200f40408949006a14c408c810506a201243d6861b01d22da414d81bd07b202641728a3e81c7034c035895f000225740788539009217f40408949023a255a035c00112ba24e4488882b00d601be02589670ced01ae03788910102252407289510032034c46f88730772038c313838d00d6214a037c08101ca2544000895d01a624e4488882b06162cf42e987d30096262443983b90c4e01bc64f404b8f961f6c3e989890095034e00288f509ca214c4ab801911be034c4af833b1a821f4c4c4896307ba22b418580f91121047608e84e510a5047629889bd097a130c33583f5033622442e686770f9628bc2cc820504220d6c1e288ac806b278c0778b8f006a0d72071c9e314561eb4116811906b900d608c87ac803304740718081129200044ae8139001e20b401a89570032257a071c00112ba214c00b80a501c6224208ec05f0002257408e80f1022221cc4298d5112ad0476000895d064e0404429838306b202940778891115a255c08dc5cd0ec9040600084e512b90396000895d0aa6039207cc8c7078a0e3411481d914560d7408687ac81a724e4488882b01a6020407c40d38d260c843e487d30f96265c3a9898901e61f6c1b183a1034a0f7c4c086ad01a613ec0bd818081f31a4c190867701e61f8c35686ab08ba03d43a589970eaa1d6c1d0839f07be13ec2f6855b02f6148207ac6930cee03cc3f186ab0d5a1174190836101ea1d6c3a983a1073e13ec16d81f30bda1dac38d8b3d049503d634988890d5503ce19089890ea21d5c1ee83df06c20e7c0d282d7016a09bc522854081e3045c02f40ef845e089c3d640ed8a8619da074c32b11ca0eec02483b51a220a6c30f40e592a20194042406f8cee1f443bc87cb0fb6183c30089810d621924348855d00dd038e0d7895681c303842f340d980d2177414440d786362ff2056c31b196900ee0b481a1007601fc47e4027804e214a030c0af003e2abc1d086c70bde07c40688b888097151c0634033880a10044c74031889a004c004801107da0fc425d402b80ee12f432e806080530cac5384027800a033406c884910861fcc01980db01ae19dc3e987cb145e00a441c8027106e2e9c41e802b018a097429887f500ea0c9c339890317e6))) (q (q (ReplayFast.packedGroup 6 0xb64558005028e130c1fa879a8027051c002833b02ea09ac08b802d040a22ac25e84c3094e0fd404680030b3a07e400986770f921f2c4ea8a2f0b3216542fe864b16862d9200cc52915850036193838302220d641028111001a004e2e688aa801b26540e1830b07ba1d7c392814504ed002e01f8091011a130a004c005026602841c1832700120de4005865900860d641aa810902220204482881f1116174c436808f01320eec453894d03321a3414e87c90fa61f2c30b89d513121f6c317818480130f54004813307060034086811101021f5c44588ef0f16028a006c1b702660e0c0a9400b86ea0de4009804280130e0c099832701fa054c04b81b30259001e09c8017070e001c08780ff0f6e014404481330136002400c8005006e19d403288c50b6e15dc00688970016182c21583f50b221e743da81b880cb052c005403780320034004800701fe069409a4019801201441c38007021e03fc3db80890266026c44b8251118a010c049806f013e232431185c50c1615cc3d98a2f09c222ec0a5805f0032168c2184009811204cc003810f01fe1edc12880a70012010c037809d05e6027a004c8c500a20e1c003810f01fe1edc04481330136042c19880a7000a030400488cb012216cc0a182510156360c07188b507960b941418205006e0fd425d866300da1afc03285fd090a066a01bc8b50d3200dc46240ab918a01441c38007021e03fc3db80890266026c44b8331014e0014060800911960244128865b06e22c741fa80ab05060b8410140ab8b6608140fc827d148e0bd43ce86230f6a15ca044c051000e043c07f87b704a20cc44628387030e055c3ee83750146056c0b5865b0136080c44b8205060e02aa03dc4e10009001e0038051800a01a409a4007918a0e1c0aa858f02b204c403d80a704aa001c3db8005018200244658091098612f454183f50cba06a46c1805105e622d4102809f0d3200de05f8a468013001427088bb0492017a003c3870b1e056403d80a704aa055409888c5000e00dc102808d045634a464d84c3112e360c28480910292053c0a888b51196002416586930c2a232435787df0f3a2e0403f809e806f0e1c2c7815900f6029c12a813f033e0a0c07281a9090605240a88089059600dc4648405026906a6335865d01c504d627088ba818309541c382f105120a2c10282f7026a0b9444b80ab0086027c33480c0834b018c1c38abd085e1edc128847c830f018c03d815682ff0c6c34c87c90fa61d4c4ea898902fe1b24057818682ef1f4c3a389890f921d4c0bb41a18d3231220cfc30f1ab106764a6810f0f85005600a85f3013d058603d815b014d03be25380ee82bf129c20280ee806300c42728836807f02444de4031958e00c4064887680631a9c0ce8859158e1f2c51787d313121f244ea813909ba00fc436815f137a258c42d819f08ea058443885fd090612ec2e2803107ea2b9c04a419f8fee218456b8187172d00fe09c803e833b313c563418b80d20562074c105023203a2007c00f020d00860118021068d038618d87c90fa61d4c4c48747073e0f741ef8ab7134e038416a81f10316007c36d419b8c5232545f6416b836e05aa0cccb3d0009065e0258d4082d70bac0534099876e0ca454e8b69013205ac3eb4195864e010c33640598de201620c7c6db02d9023e040878b11dd01160478044824f023c09340f3811e03ca025c08f009503d604780f4818f023c063407d811e01f20c6c08f07f1062e0478490830f023c2934185811e18120c0c08f174d05fe0478a7482fb023c636417b811e27fa0b9c08f0ded05b604786de8083023c582401383ee0102008c0110026002400d416981221af2093c607024d02be34c80ae805b14ac01641618556145a0afc091122d01962b5806482b7077403241518aca01920a7c52300c9052e24b8064829314bc03241478a66019209fc1e100c904ee0f18064812314c4032408f926a000449e88ff08660244047881708f2171433b87c913aa072205bc6630d361a7405b413782321c3209ac311061e029a00ec675003904ae3af89cb142504a6193838106b1049e2e2867713021f2c3258a2f0fb616442c986b10a8e2114011851d067101960328004813308bc04c406580ca243a05bc24d016d048e0378043066219b208fc3c1138903061c380c0823b0e1c035801880bb04cc0534033866a0a8402e4003800600ca046c003011901c6001807081ab000c06a4075800601d2083c00302f9040e0018d768153000c054410180062d1a07dc0031ae903e600188fc81e3000c1f640ef80060fc2074c00308790396001884a81c7000c40c40a78006029a018c003095a11243d4821f180e1c5a00dc00301b21f0421e844708920194018801a81b3001409c89128063154c12680308033036400c40d38ac2006203ac0750031030e6bd8018818317fc00c40ad850e0062054c6c30031028e6018018813f1f3c00c409d828e006204acb390031024e6d68018811729ac00c408584a6006203fc631003101be2c2801880d7096400c405f8bba0062021c673003101062cd8262807716c400c40398b520062012c59b12cd00562c18018801b166c20a400b8b361782001c005001a000c0058025002900d618c8cb4804b0034001800b122600d401d805f0ffa2cf401288350006002c00680410086) (ReplayFast.packedGroup 6 0x19dc3e489d5132e038406e8bed11f1037607780050652033c1ad820502ba1e6c08f83f501ba018c6b740e181de19ac03784a711c6057407080cf06b503c600286770f92265c4ca81c301ca020c077806301fe12f4261806f094e000c20288e301e205740708085194903ee00285c512b503960e181cb0106215a021c04301f50126024888e817f094403480bf050604cc40680e506e904e60698063097903de07b8a28826f034c03184c280d705d40b8403180d600c2050c0a10061045608a8030826b14fc018412d878200c2095c3c70061049e0b38030823f0594018403d800200f208cc3eb0b0100ae5aa802a81eb040c5ae405d870e0172007c4a7001d010602080f480df198c03741178cba323a086c5d100a503ae075895a819714ec06540cf877200c2030c5c500c219da02dc34700b60cfa00fc9890e8e1d441ee83df13162c1c40087f9016a033c00f81a705ae07bc0c7410b8d1a0f74569875b0c6e2f12084c037004d005e01b8016820f0c2c33e8004820b139401340658cd60192080c4bd199a019207fc4a5029e12f207ec1a3006103ee1978de081ef14ac01840f580022322077c117006103a607480ef112a016402a888e81df03bc44084e1024e223a077c031051a18b41e388950d26223c30a849481d3000444940e7827e00c2069c10b0061031e2a380c680c7051c018405d82c205640a9806300b900f601e839901a60312070c857178e23e206cc0510d320382059c0b3012a03160888105023203640624031800200c443a40e3880a024425d40818102251a032c02906b6023c077400d80ca003206dc19f001902ce059800c8197032c00640d5826e0032069cb8f001902b6056800c812b025400640cd82c60032014c029001900f601e800c80cf019c006407180e20032060c475001902fe33c800c817b327400640af95b60032055ca73001902a615c800c814f186400640a385360032050c3c90019027e30d800c813b0efc006409b876e003204cc22b0019025e111800c8127089c006408f845e0032046c229001901ae1e1800c80431f4c3e58747145e0082032c111078a29cc005835a8047008c41e4059878a0032028c17702fd009e06d8005004e16f4028884103262fb2028c02710a201441dd83bf107a10840064051804e001442885770d3e16f40668059060e0034532805080b31a7c02785fd0b7a13a2028c091009e032c2fe8619002216441fa8018809f024435f40498ba60012020c8c50b9622ea019c321155d008e00084e51191005609188b280271a7c479400d800a003444c8081114e0054455806b113622743ff8013112e171402240158ffe00144558015116222740cb885a802b0204453808d001a2264002889d0ffe22ac6a087c90fa6265c02486b3002a187c2348023112e0c640c6885b1a5a294441d4023914e023402486b3002a187c234806b1136001433a800d0652008c42d80651a5a045c07b84c10732129c07d402380d6226c19488a7011a0124359801500f6187c234844f0d6a17f40068899000a22ac6a087cb145e1f4c37689890f92265c2e2889d00663004027887902f220ec09280510b261644102802300b20d6c06f80e9028207b40204051801a22643298a50809f00140c888aa8067072c41d802d8222130a00ac08d00921ad400288ab1a821f4c035889b0d3e22743ff844108960054016885b0a6a063444b402d802a21e4185800d113200144558d410f9628bc3e987290e8e2624035889b07c6004c44b8a49163e014409e883a802b01240468005115635043e9806b113622743ff808f112e063442d80150cd60cd401640158ffe22740068899000a22ac6a087d300d6226c0468049011e225c0c6885b063217d435986b50bfa1f2c51787470f92265c2e28b67009e06f43fc823b006600542bb859114a20fd4548883a806701ac44d800d0cba0f642c6802d040a00ca047c26908961acc35a832916ce013c0de808f001e05bc2ce8212811f129c07d89b302dd012600288ab1a821f4c035889b0d3e22743ff811f10b6063444b809100910236035889b0552216c34f8005113a1ffc4558d410fa606342aa816880d70014006889900d60c843ad899706c21d7c4e589d50ea602346ab80af155e18940f982950e5a1c7459e8072811b0014095806a81131d6c4cb875f139604ac07a406b80d622aa03ec69306422604306807c80d701ac02688b0810704441c6818a80d701ac048827280d71a6400283dd061621e403d88a104da02044538083112e1a64002800d1132017c03a88ab1a821f244cb80d300d61974647883a810700140068899113a1ffc041804480d700345e38898801b0014623800c80a31a7c00285cd023e14fc2fe8d0107ea34b2006c051115621e41c3800500f62284034800d00d6017c14582f71a9e0f72006c87900f6228403483870272001400687ff0b6e005c25686770f921f4c3e5899d13121d1c51780e71332008619f8d2b1a120c7418f80211b55020e2e288aa8027004c109406f894e1974193838101f60d640888aff020101b6048810702be130a006c081114e0034028406590b630dc4d94051907600de2728004801b225c0528005001a21e2016c53f01a9004e00980f7067605d41358117040a02f433184a701f6001433a802d028e130c10681a3027e04ec04180a90731)) (q (ReplayFast.packedGroup 6 0x272c33b801102220e3408180b10e05002e0038851039602444ad80870001001e0028001000e00260a6888e800f001c005800100120d6c067812b11e62b544ad400980120204031800e801308b41128792800f00040038039111d001e005803710a20e34195832d0f2608b41ae812b12b600041948ad511e5000600480010cf60032000c009011a0204000895900061a9c413801311e600540038129022203b44284015802623cc0048081000600044ac890d104e16cc00b801511b9005e04683270702019c09480c504a2037403880a90932070200ac6930112031c2de80f30fc5004e004808d010200044ac80b3017a21440e580251329002600089590006243441380090092012c33b40118ba6223a004c009111e020400186a7000225644138031001600a403280110f26035404788f31876001c24985d680230204018800b00ca0024196813900790026004800d90a20004272895880130c9c0408111001213ac2c380310136023c04987930262283c07f806a801703bc040400792b6243403e88dc8007005c006800312b6232c01b8857000a20cc48c800b008a238c2568011112a0e1c33b800711f226540e1812f00f624ac010818b040a086c05f819c8023001433b87cb145e1f4c3a38037042a16240c0805b07f60082005c5c50009001e4658037123220cc00280511a81000e0068003000a002c02086770fa626243e489d5100622dc4628017000e04d400988b500aa2e5c19e81130142004435f866318a604e42278027024a2d62008c0050016010433b87c913aa004c45a8b970a8a001c462805517da005c09a8997014e027c6298011094a141c25e8139024e045401387b7178e0052009c017000e04d4005812d0046034c0738083026d001e0058041002e004c04880070d3e027401d80cb05820042003c0050cee1f4c4c487c913aa1d4c4cb8803116a0cf45f689eb132a0f740be80271baa0c2c38e800700e622ca009c0530009002e01b8027000a005c04885d10cee004c030800b003600cc34f80188037024401686630271002e00b8037004e00fc048801b021e00bc2618ccd001600ac106803b015e00cc0504013800a174433b87d31312005c01b8027007e0244413890d008a014446e88f300260cbc4b1809d003200ec065801b021e00aa001c005001a005c03c8091016e011c0218037004e00fc0c1801b0032014c0028017012202dc01b8027030600fc00d801900c200942e9888f0006037c01a4003802e024401b8027030600fc00d8005004a02dc00c80610ba6223c04285b3060e01dc25e84c30cba000c0618ca500fe081402e8188806b00140308037004e0ccc4c5834711ba081408e4019813a030406685fd094a01dc00c80df07ea013c01a80250ba602544474035806a32d446e864f04da048a027c5c50cee32d43e586531a65010e0238005002e02dc04888c50b8a19dc3e487cb132e28bc02a809d018200ec06585fd0022129400c80e307ea03e42c885990aea194c2bb8205008622cc1b08a510476009c01f87b70146080a023c047009e0154462404f860e005c0488005006e0184013882711e600fc0c18bd30036258c0f6875b0eba1d4c4ea897703422e5c0898ab7134e034426282190232035a023c005002e02440278827121a231447981090d32036401f818304da19dc59e801b0b66223c0348097015a022c17b88dd07ba03cc3ad87f1132e011a027c005016e02442e286770f921f4c4cb89d51312013c45b8803116a2e5c5f6833d022615142a5854d00ae009c09289eb178e05ec05088b3089e00ec00884a501ee12a407181230f6d015e048803f03061edc1ee82f71baa01a402f80ac809f02dc0488109007e060c00d802d006705dc090402d81a6028403b80cc801b00b4006803280730534002400d800a04340028059002e00e401d801101961994006890280771a6c053804e8073005c048843f058100b6019802d00f2005c0028091016e00e40128075007601bc0ca403b802e0014082838d022201a401f80ba8073005c01c800500760eec02c88f3060e1a641ee875b132e275436484e50996009c5bf80a511b900ee00b80570076005c08880270396039201dc0910075015e048812b01de00ee0368ccd044a0d6a01cc091000a171433b87d10ef200ec09580ef00ae03dc25e8ccd04f2197401c403b800a171433b87d31312258c00285c50cee1f4c4c4809100b2040408889eb004d00b601680328073024403a84c30072000a016c109000a02ac01d802d0156005c088800509d621f408d88dc805b02ac00b811100ee001403c8091005a045c6668a83000602d401c803b829a03a201cc06d016e013c1ad85f303ee00ec20f8038816b0c1c1ee80050eb61d7c1d989cb1a82223a055c017022202ac0364033800a03ec0198c451129015e077803100c60402019c0fb0066015a041c20d01f9015e62180048067020c495800501f619dc3e58a2f0f9227543a9899704d2256c419801701ca02d4070838d022202944718a3b017205b40b9871d0e5600cc47c832901e900ce21680331aae01cc12385ef00ae0a52070c017000a03ec04180e5038619dc3e4899710ae072c03180ef01c2130410680fd060e00c2072c9950009020e07d895b002e001404180e513290376112825e8107001406e80830386265206ec0f1000a) (q (ReplayFast.packedGroup 2 0x646e800712b60004462890d104e00140648677003e042c3f182f8801b1da400680bf01b61e4c087805c801b025c04c8792801718fc4ac400981d6001e353800280030014040800b001200044288111071a040c25e40018002000c00381cb010d0026004800080171424048895b00161ebc3f187df1312) (ReplayFast.packedGroup 1 0x201340014001801200140008007006e21441c3808100d20032003c107111d001601b801d0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2236542 : (runProg 6 (evenMask 217) (s2236542,get4 s2236542 0) p2236542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h44 h56 h58 h63 h114 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2236542 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z856 65),Z1749,(R u56 Z2755 56)⟩,⟨⟨Z291,Z3985,Z291,Z291⟩,Z1012,(R u101 (R u71 Z1999 71) 101),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,Z1194,(R u101 Z2311 101),Z3395⟩,⟨(R Z675 u30 30),Z1422,Z2511,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3922,(R u1 Z44 1),(R u1 Z44 1)⟩,Z887,Z1850,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u71 Z330 71),Z4005,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1060,(R u57 (R u43 Z2067 43) 57),(R u121 Z3149 121)⟩,⟨⟨Z491,Z4105,Z491,Z491⟩,(R u57 Z1248 57),Z2351,Z3508⟩,⟨Z703,(R (R Z1470 u30 30) u31 31),(R Z2616 u59 59),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3944,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,(R u101 Z1892 101),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z365 71),Z4025,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1115,(R Z2168 u122 122),(R Z3210 u122 122)⟩,⟨⟨(R Z567 u28 28),Z4128,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2375,Z3566⟩,⟨(R u71 Z748 71),Z1536,(R u56 Z2654 56),Z3837⟩⟩,⟨⟨⟨Z182,Z3964,Z182,Z182⟩,Z964,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨Z443,Z4047,Z443,Z443⟩,(R u71 Z1158 71),(R u44 (R u43 Z2231 43) 44),Z3327⟩,⟨⟨(R Z625 u5 5),Z4165,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2459 u64 64),Z3617⟩,⟨Z797,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z2694 u114 114) u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,Z866,(R Z1761 u114 114),(R u56 Z2765 56)⟩,⟨⟨(R Z297 u69 69),Z3989,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1020,(R u56 Z2025 56),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z478,Z4089,Z478,Z478⟩,(R u32 Z1199 32),Z2329,Z3443⟩,⟨Z680,Z1429,Z2542,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3928 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,Z901,(R Z1865 u108 108),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z334,Z4010,Z334,Z334⟩,(R Z1075 u69 69),(R u121 Z2109 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u43 Z503 43),Z4111,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u121 Z1268 121),Z2361,Z3515⟩,⟨(R u7 Z714 7),Z1489,Z2642,Z3789⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,Z938,(R u101 Z1899 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4031,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1124,(R u44 (R u43 Z2175 43) 44),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z578,Z4135,Z578,Z578⟩,Z1316,(R u63 (R u43 Z2388 43) 63),Z3572⟩,⟨(R u32 Z768 32),Z1546,(R u56 Z2660 56),Z3858⟩⟩,⟨⟨⟨Z187,Z3969,Z187,Z187⟩,Z970,(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨⟨Z452,Z4053,Z452,Z452⟩,(R u71 Z1167 71),(R u44 Z2235 44),Z3335⟩,⟨Z635,Z1372,(R Z2482 u108 108),Z3632⟩,⟨(R Z808 u96 96),(R u37 (R u1 Z1677 1) 37),Z2700,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,Z877,(R Z1813 u107 107),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z315 7),Z3994,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1028,(R u56 Z2030 56),(R u57 Z3111 57)⟩,⟨⟨Z482,Z4093,Z482,Z482⟩,Z1220,Z2339,Z3452⟩,⟨Z687,Z1436,(R Z2562 u58 58),Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3934,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z912 u114 114),(R Z1870 u108 108),Z2845⟩,⟨⟨(R u7 Z340 7),Z4015,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1097 u30 30),Z2135,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,(R u121 Z1276 121),Z2367,Z3524⟩,⟨(R Z728 u31 31),Z1496,Z2646,Z3826⟩⟩,⟨⟨⟨Z158,(R Z3954 u114 114),Z158,Z158⟩,Z945,(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z392 1),Z4037,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1128,(R u43 Z2188 43),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z594 u108 108),Z4148,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1328,(R (R Z2434 u107 107) u127 127),Z3579⟩,⟨(R u32 Z775 32),(R Z1550 u96 96),(R u56 Z2664 56),Z3862⟩⟩,⟨⟨⟨Z247,(R Z3974 u114 114),Z247,Z247⟩,(R Z992 u28 28),(R u101 Z1941 101),(R u121 Z3029 121)⟩,⟨⟨Z457,Z4058,Z457,Z457⟩,(R u71 Z1174 71),(R u44 Z2239 44),Z3352⟩,⟨(R Z649 u69 69),Z1386,(R Z2486 u108 108),Z3665⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1703 65) 101),Z2722,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3918,(R u1 Z37 1),(R u1 Z37 1)⟩,Z881,(R u44 Z1829 44),Z2788⟩,⟨⟨(R u71 Z321 71),Z4000,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1051,(R Z2058 u120 120),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,(R u57 Z1239 57),Z2346,Z3495⟩,⟨Z699,(R Z1445 u96 96),(R Z2567 u58 58),Z3775⟩⟩,⟨⟨⟨Z88,Z3940,Z88,Z88⟩,(R Z916 u114 114),(R u37 (R Z1888 u5 5) 37),(R u56 Z2863 56)⟩,⟨⟨Z360,Z4021,Z360,Z360⟩,Z1104,Z2152,(R Z3205 u122 122)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,Z1282,Z2371,Z3531⟩,⟨(R u71 Z740 71),Z1532,Z2650,Z3830⟩⟩,⟨⟨⟨Z164,Z3960,Z164,Z164⟩,Z952,(R u37 Z1910 37),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z418 65),Z4041,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),(R u44 (R u43 Z2227 43) 44),Z3321⟩,⟨⟨(R Z598 u108 108),(R Z4155 u114 114),(R Z598 u108 108),(R Z598 u108 108)⟩,(R Z1338 u122 122),Z2444,Z3613⟩,⟨Z785,(R (R Z1604 u96 96) u127 127),Z2681,Z3873⟩⟩,⟨⟨⟨Z264,Z3980,Z264,Z264⟩,Z1001,(R u37 (R u7 Z1973 7) 37),Z3083⟩,⟨⟨Z462,Z4063,Z462,Z462⟩,(R u32 Z1184 32),(R u37 Z2278 37),Z3385⟩,⟨Z654,Z1390,(R u57 Z2493 57),Z3675⟩,⟨(R u65 Z843 65),Z1726,(R u101 Z2742 101),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3903,(R u65 Z19 65),(R u65 Z19 65)⟩,Z859,Z1751,Z2758⟩,⟨⟨Z293,Z3986,Z293,Z293⟩,Z1017,(R u101 (R u71 Z2000 71) 101),(R Z3100 u122 122)⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,(R u56 Z1195 56),(R u101 Z2313 101),Z3412⟩,⟨(R Z676 u30 30),Z1423,(R u121 Z2525 121),Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3925,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,Z1854,Z2806⟩,⟨⟨(R u71 Z331 71),Z4006,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1064,(R u57 (R u43 Z2080 43) 57),(R u121 Z3150 121)⟩,⟨⟨Z493,Z4107,Z493,Z493⟩,(R u57 Z1250 57),Z2356,Z3509⟩,⟨Z704,(R Z1473 u31 31),(R Z2618 u59 59),Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,(R u101 Z1895 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4027,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1120,(R (R Z2169 u108 108) u122 122),(R u63 Z3225 63)⟩,⟨⟨Z573,Z4129,Z573,Z573⟩,(R (R Z1312 u28 28) u58 58),Z2376,Z3568⟩,⟨Z758,Z1543,Z2656,Z3839⟩⟩,⟨⟨⟨Z184,Z3966,Z184,Z184⟩,Z966,(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨Z446,Z4048,Z446,Z446⟩,(R u71 Z1161 71),(R u44 (R u43 Z2232 43) 44),Z3328⟩,⟨Z628,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2471,Z3618⟩,⟨Z799,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2695 u114 114) u120 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,Z873,(R Z1763 u114 114),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z304 7),Z3990,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1021,Z2026,Z3105⟩,⟨⟨Z479,Z4090,Z479,Z479⟩,(R u56 (R u32 Z1200 32) 56),Z2332,Z3445⟩,⟨Z682,Z1430,Z2545,Z3746⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3929,(R u65 Z66 65),(R u65 Z66 65)⟩,Z902,(R Z1866 u108 108),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u7 Z335 7),(R Z4011 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1076,(R Z2112 u107 107),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u43 Z509 43),Z4112,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u121 Z1270 121),Z2362,Z3519⟩,⟨(R u7 Z716 7),Z1493,Z2643,Z3792⟩⟩,⟨⟨⟨Z153,Z3950,Z153,Z153⟩,Z940,(R u101 Z1901 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z370 71),Z4032,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1125,(R u44 (R u43 Z2177 43) 44),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z584,Z4137,Z584,Z584⟩,Z1317,(R u63 (R u43 Z2394 43) 63),Z3574⟩,⟨(R u32 Z770 32),(R Z1547 u96 96),Z2661,Z3859⟩⟩,⟨⟨⟨Z188,Z3970,Z188,Z188⟩,Z971,(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨⟨Z453,Z4054,Z453,Z453⟩,(R u71 Z1169 71),(R u44 Z2236 44),Z3337⟩,⟨Z637,Z1373,(R Z2483 u108 108),Z3633⟩,⟨(R Z809 u96 96),(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,Z878,Z1814,Z2770⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3996,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1044 u5 5),(R u56 Z2031 56),(R u57 Z3112 57)⟩,⟨⟨Z483,Z4094,Z483,Z483⟩,(R (R Z1232 u96 96) u120 120),Z2341,Z3460⟩,⟨Z690,Z1440,(R Z2563 u58 58),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z913 u114 114),(R u37 Z1873 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u7 Z341 7),Z4017,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1098 u30 30),(R Z2142 u58 58),Z3198⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,(R u121 Z1277 121),Z2368,Z3525⟩,⟨(R u71 Z733 71),Z1497,Z2647,Z3827⟩⟩,⟨⟨⟨Z160,Z3955,Z160,Z160⟩,Z947,(R u37 Z1907 37),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z398 1),Z4038,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1129,(R u44 (R u43 Z2224 43) 44),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z595 u108 108),Z4150,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1331,Z2435,Z3589⟩,⟨(R u32 Z777 32),Z1590,(R u56 Z2665 56),Z3864⟩⟩,⟨⟨⟨Z258,Z3975,Z258,Z258⟩,Z993,Z1957,(R u121 Z3040 121)⟩,⟨⟨Z458,(R Z4059 u114 114),Z458,Z458⟩,(R u71 Z1175 71),(R u44 Z2240 44),Z3359⟩,⟨(R Z651 u69 69),Z1387,(R Z2487 u108 108),Z3666⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3919,(R u1 Z38 1),(R u1 Z38 1)⟩,Z882,Z1831,Z2799⟩,⟨⟨(R u71 Z322 71),Z4001,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1054,(R Z2060 u120 120),(R u121 Z3136 121)⟩,⟨⟨Z487,Z4100,Z487,Z487⟩,(R u57 Z1242 57),Z2347,Z3500⟩,⟨Z700,(R Z1446 u96 96),Z2594,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,(R u101 Z1889 101),(R u56 Z2866 56)⟩,⟨⟨(R u71 Z361 71),Z4022,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1106,(R (R Z2164 u108 108) u122 122),(R Z3206 u122 122)⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,Z1288,Z2372,Z3534⟩,⟨(R u71 Z742 71),Z1533,Z2651,Z3832⟩⟩,⟨⟨⟨Z178,Z3961,Z178,Z178⟩,Z956,(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z424 65),Z4043,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1141 7),(R u44 (R u43 Z2228 43) 44),Z3322⟩,⟨⟨Z599,(R Z4156 u114 114),Z599,Z599⟩,(R Z1339 u122 122),(R u44 Z2448 44),Z3614⟩,⟨Z788,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),Z2682,Z3874⟩⟩,⟨⟨⟨Z267,Z3981,Z267,Z267⟩,Z1006,(R u37 (R u7 Z1974 7) 37),Z3085⟩,⟨⟨Z467,Z4079,Z467,Z467⟩,(R u32 Z1187 32),(R u37 Z2285 37),Z3386⟩,⟨Z656,Z1391,(R u57 Z2497 57),Z3677⟩,⟨(R u65 Z847 65),Z1728,Z2748,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,Z1753,Z2762⟩,⟨⟨(R Z295 u69 69),Z3987,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1018,Z2011,(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z476,Z4085,Z476,Z476⟩,(R u32 Z1196 32),(R u101 Z2320 101),Z3439⟩,⟨(R Z678 u30 30),Z1424,(R u121 Z2529 121),Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3926,(R u65 Z63 65),(R u65 Z63 65)⟩,Z892,Z1856,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u71 Z332 71),Z4007,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,(R u121 Z2096 121),(R Z3155 u127 127)⟩,⟨⟨Z496,(R Z4108 u114 114),Z496,Z496⟩,(R u57 Z1251 57),Z2358,Z3510⟩,⟨(R u7 Z707 7),Z1475,(R Z2619 u59 59),Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,(R u101 Z1896 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4028 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1121,(R u44 (R u43 Z2171 43) 44),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z574,Z4133,Z574,Z574⟩,(R (R Z1313 u30 30) u58 58),Z2382,Z3569⟩,⟨(R u32 Z761 32),Z1544,(R u56 Z2658 56),Z3841⟩⟩,⟨⟨⟨Z185,Z3967,Z185,Z185⟩,Z968,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨Z447,Z4051,Z447,Z447⟩,(R u71 Z1163 71),(R u44 (R u43 Z2233 43) 44),Z3331⟩,⟨Z631,(R (R Z1365 u28 28) u59 59),Z2477,Z3619⟩,⟨Z802,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z2696 u114 114) u120 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,Z875,Z1765,(R u56 Z2767 56)⟩,⟨⟨(R u7 Z305 7),Z3992,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1022,(R u56 Z2027 56),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z480,(R Z4091 u114 114),Z480,Z480⟩,(R u56 (R u32 Z1202 32) 56),Z2335,Z3446⟩,⟨Z683,Z1434,Z2547,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3930,(R u65 Z67 65),(R u65 Z67 65)⟩,Z904,(R Z1868 u108 108),(R u63 Z2817 63)⟩,⟨⟨(R u7 Z338 7),Z4012,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1077,Z2117,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u43 Z512 43),Z4114,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u121 Z1271 121),Z2365,Z3521⟩,⟨(R u7 Z720 7),Z1494,Z2644,Z3801⟩⟩,⟨⟨⟨Z155,Z3951,Z155,Z155⟩,Z943,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57)⟩,⟨⟨Z386,Z4034,Z386,Z386⟩,Z1126,(R u44 (R u43 Z2179 43) 44),Z3302⟩,⟨⟨Z586,Z4138,Z586,Z586⟩,Z1319,(R u63 (R u43 Z2401 43) 63),Z3575⟩,⟨(R u32 Z772 32),(R Z1548 u96 96),Z2662,Z3860⟩⟩,⟨⟨⟨Z190,Z3971,Z190,Z190⟩,Z974,(R u101 Z1939 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z454,Z4055,Z454,Z454⟩,(R u71 Z1171 71),(R u44 Z2237 44),Z3339⟩,⟨Z641,Z1374,(R Z2484 u108 108),Z3635⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z879,(R Z1817 u107 107),Z2771⟩,⟨⟨(R u71 Z319 71),Z3997,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1046 u5 5),Z2033,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z484,Z4097,Z484,Z484⟩,(R (R Z1233 u96 96) u120 120),Z2344,Z3469⟩,⟨Z691,(R Z1441 u96 96),(R Z2565 u58 58),Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3936,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z914 u114 114),(R u37 Z1876 37),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u7 Z342 7),Z4018,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1100 u30 30),Z2148,Z3199⟩,⟨⟨(R Z541 u107 107),(R Z4120 u114 114),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u121 Z1279 121),Z2369,Z3528⟩,⟨(R u71 Z736 71),Z1498,(R u56 Z2648 56),Z3828⟩⟩,⟨⟨⟨Z161,Z3957,Z161,Z161⟩,Z948,(R u37 Z1908 37),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z405 1),Z4039,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1132 7),(R u44 (R u43 Z2225 43) 44),Z3317⟩,⟨⟨(R Z596 u108 108),Z4151,(R Z596 u108 108),(R Z596 u108 108)⟩,(R Z1336 u122 122),Z2439,Z3591⟩,⟨(R u32 Z778 32),Z1591,(R u56 Z2666 56),Z3866⟩⟩,⟨⟨⟨Z261,Z3977,Z261,Z261⟩,(R Z995 u28 28),Z1958,Z3052⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,Z1177,(R u44 Z2241 44),Z3382⟩,⟨Z652,Z1388,Z2488,Z3668⟩,⟨(R u1 Z827 1),Z1712,(R u101 Z2732 101),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,Z884,(R u44 Z1833 44),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u71 Z327 71),Z4003,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1056,(R Z2061 u120 120),(R u121 Z3137 121)⟩,⟨⟨Z488,Z4103,Z488,Z488⟩,(R u57 Z1244 57),Z2348,Z3501⟩,⟨Z701,Z1447,Z2607,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,(R u101 Z1890 101),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z362 71),Z4023,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,(R (R Z2166 u108 108) u122 122),(R Z3207 u122 122)⟩,⟨⟨Z557,Z4126,Z557,Z557⟩,(R (R Z1309 u28 28) u30 30),Z2373,Z3563⟩,⟨(R u71 Z745 71),Z1534,(R u56 Z2652 56),Z3833⟩⟩,⟨⟨⟨Z179,Z3962,Z179,Z179⟩,Z958,(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨⟨Z436,(R Z4044 u114 114),Z436,Z436⟩,(R u7 Z1145 7),(R u44 (R u43 Z2229 43) 44),Z3324⟩,⟨⟨Z609,Z4159,Z609,Z609⟩,(R Z1340 u122 122),Z2450,Z3615⟩,⟨Z791,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z2683,Z3875⟩⟩,⟨⟨⟨Z287,Z3982,Z287,Z287⟩,Z1009,(R u101 (R u71 Z1988 71) 101),Z3087⟩,⟨⟨Z469,Z4080,Z469,Z469⟩,(R u56 (R u32 Z1191 32) 56),(R u37 Z2291 37),Z3388⟩,⟨Z663,Z1392,(R u57 Z2499 57),Z3689⟩,⟨(R u65 Z849 65),Z1729,Z2753,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,Z865,Z1756,(R u56 Z2764 56)⟩,⟨⟨(R Z296 u69 69),Z3988,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1019,(R u56 Z2023 56),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z477,Z4086,Z477,Z477⟩,(R u56 (R u32 Z1197 32) 56),Z2325,Z3441⟩,⟨Z679,Z1428,(R u121 Z2532 121),Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3927 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,Z1860,(R u56 Z2810 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4008,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),(R u121 Z2100 121),Z3158⟩,⟨⟨Z499,Z4109,Z499,Z499⟩,(R u121 Z1265 121),Z2359,Z3512⟩,⟨(R u7 Z710 7),Z1487,Z2641,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,(R u101 Z1898 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4029,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1123,(R u44 (R u43 Z2172 43) 44),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z575,(R Z4134 u114 114),Z575,Z575⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u63 Z2385 63),Z3570⟩,⟨(R u32 Z764 32),Z1545,(R u56 Z2659 56),Z3854⟩⟩,⟨⟨⟨Z186,Z3968,Z186,Z186⟩,Z969,(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨⟨Z450,Z4052,Z450,Z450⟩,(R u71 Z1165 71),(R u44 Z2234 44),Z3333⟩,⟨Z632,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2481,Z3620⟩,⟨(R Z805 u96 96),(R u37 (R u1 Z1666 1) 37),(R (R Z2699 u114 114) u120 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,Z876,(R u43 Z1773 43),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z306 7),(R Z3993 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1023,(R u56 Z2028 56),(R u57 Z3110 57)⟩,⟨⟨Z481,(R Z4092 u114 114),Z481,Z481⟩,Z1209,Z2336,Z3449⟩,⟨Z685,Z1435,Z2548,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3933,(R u65 Z68 65),(R u65 Z68 65)⟩,Z907,(R Z1869 u108 108),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z339 7),Z4014,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1080,Z2124,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z520,Z4115,Z520,Z520⟩,(R u121 Z1274 121),Z2366,Z3522⟩,⟨(R u7 Z723 7),Z1495,Z2645,Z3823⟩⟩,⟨⟨⟨Z157,Z3953,Z157,Z157⟩,Z944,Z1905,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z389 1),Z4036,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1127,(R u43 Z2183 43),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z593,(R Z4147 u114 114),Z593,Z593⟩,Z1326,Z2412,Z3577⟩,⟨(R u32 Z774 32),(R Z1549 u96 96),Z2663,Z3861⟩⟩,⟨⟨⟨Z191,Z3973,Z191,Z191⟩,Z977,(R u101 Z1940 101),(R u121 Z3027 121)⟩,⟨⟨Z456,Z4056,Z456,Z456⟩,(R u71 Z1172 71),(R u44 Z2238 44),Z3341⟩,⟨(R Z647 u69 69),Z1384,Z2485,Z3663⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37),Z3885⟩⟩⟩,⟨⟨⟨⟨Z35,Z3917,Z35,Z35⟩,Z880,Z1818,Z2773⟩,⟨⟨(R u71 Z320 71),Z3999,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1049 u5 5),Z2055,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z485,Z4098,Z485,Z485⟩,Z1235,Z2345,Z3488⟩,⟨Z694,(R Z1443 u96 96),(R Z2566 u58 58),Z3774⟩⟩,⟨⟨⟨Z87,Z3939,Z87,Z87⟩,(R Z915 u114 114),(R u37 Z1885 37),(R u56 Z2860 56)⟩,⟨⟨(R u7 Z343 7),Z4020,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1102 u30 30),Z2150,Z3200⟩,⟨⟨(R Z545 u107 107),(R Z4121 u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u121 Z1280 121),Z2370,Z3530⟩,⟨(R u71 Z739 71),Z1531,Z2649,Z3829⟩⟩,⟨⟨⟨Z163,Z3958,Z163,Z163⟩,Z950,(R u37 Z1909 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z415 65),Z4040,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),(R u44 (R u43 Z2226 43) 44),Z3319⟩,⟨⟨(R Z597 u108 108),(R Z4153 u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,(R Z1337 u122 122),(R u44 Z2442 44),Z3596⟩,⟨Z780,(R (R Z1603 u96 96) u127 127),Z2667,Z3868⟩⟩,⟨⟨⟨Z262,Z3978,Z262,Z262⟩,(R Z996 u28 28),(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z460,Z4062,Z460,Z460⟩,Z1182,(R u44 Z2242 44),Z3384⟩,⟨Z653,Z1389,(R u57 Z2490 57),Z3670⟩,⟨(R u65 Z840 65),Z1724,(R u101 Z2736 101),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3921,(R u1 Z43 1),(R u1 Z43 1)⟩,Z885,Z1847,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u71 Z328 71),Z4004,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1058,Z2064,(R u121 Z3138 121)⟩,⟨⟨Z490,Z4104,Z490,Z490⟩,(R u57 Z1245 57),Z2349,Z3503⟩,⟨Z702,(R (R Z1469 u30 30) u31 31),(R Z2615 u59 59),Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3943,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z921,(R u101 Z1891 101),(R u56 Z2872 56)⟩,⟨⟨(R u71 Z363 71),Z4024,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1112,(R (R Z2167 u108 108) u122 122),(R Z3209 u122 122)⟩,⟨⟨(R u44 Z559 44),Z4127,(R u44 Z559 44),(R u44 Z559 44)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2374,Z3564⟩,⟨(R u71 Z746 71),Z1535,(R u56 Z2653 56),Z3835⟩⟩,⟨⟨⟨Z181,Z3963,Z181,Z181⟩,Z961,Z1931,(R u121 Z2938 121)⟩,⟨⟨Z440,Z4045,Z440,Z440⟩,(R u7 Z1148 7),(R u44 (R u43 Z2230 43) 44),Z3325⟩,⟨⟨(R Z621 u5 5),Z4160,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1341,(R u44 Z2453 44),Z3616⟩,⟨Z795,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z2693,Z3876⟩⟩,⟨⟨⟨Z290,Z3983,Z290,Z290⟩,Z1011,(R u101 (R u71 Z1997 71) 101),Z3096⟩,⟨⟨Z470,Z4081,Z470,Z470⟩,(R u32 Z1193 32),(R u101 Z2307 101),Z3390⟩,⟨(R Z673 u30 30),Z1393,(R u57 Z2503 57),Z3690⟩,⟨(R u65 Z853 65),Z1734,(R u56 Z2754 56),Z3901⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2236542 ok2236542)
